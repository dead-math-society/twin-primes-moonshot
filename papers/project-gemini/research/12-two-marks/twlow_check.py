"""Double-mark correction to the rough lower sieve. No floating-point decisions."""
from fractions import Fraction as F
from math import factorial

B=10000
scale=10**16

def ceil(a,b):return (a+b-1)//b

def fits(p):
    # A feasible placement at endpoints gives [X,3-Z] for the short scale.
    reach = {}
    def visit(i,a,b,c):
        if i == len(p):
            reach[a] = max(reach.get(a,-1), 3*B-c)
            return
        t = p[i]
        if b+t <= 2*B:
            visit(i+1,a,b+t,c)
        if c+t <= 3*B:
            visit(i+1,a,b,c+t)
        if a+t <= 3*B//2:
            visit(i+1,a+t,b,c)
    visit(0,0,0,0)
    right = 0
    for left in sorted(reach):
        if left > right:
            break
        right = max(reach[left],right)
    return right >= 3*B//2

class Split(Exception):
    pass

def boxes(k,d,l,r,j0,j1):
    # Positions are zero based. Cubic constraints begin at index three.
    h=5*B-d
    def visit(a,b):
        b = list(b)
        for i in range(k):
            if i:
                b[i] = min(b[i],b[i-1])
            for t in range(max(i+1-i%2,3),k,2):
                if t == i:
                    cap = ceil(d-sum(a[:i]),3)
                else:
                    cap = d-sum(a[:t])+a[i]-3*a[t]
                b[i] = min(b[i],cap)
            if a[i] > b[i]:
                return 1
        if fits(b):
            return 1
        width,neg = max((b[i]-a[i],-i) for i in range(k))
        i = -neg
        if width<2:
            raise Split
        mid = (a[i]+b[i])//2
        upper = [max(x,mid) if t<=i else x for t,x in enumerate(a)]
        return visit(upper,b)+visit(a,b[:i]+[mid]+b[i+1:])
    try:
        return visit([l,j0-1]+[h]*(k-2),[r,j1,(3*B-j0)//2]+[B]*(k-3))
    except Split:
        assert j0<j1
        mid=(j0+j1)//2
        return boxes(k,d,l,r,j0,mid)+boxes(k,d,l,r,mid+1,j1)

bands=[(F(2,15),'.15',45000),('.15','.155',45600),('.155','.16',46000),
       ('.16','.1855',46500),('.1855','.19075',46000),
       ('.19075','.1944',45600),('.1944','.198',45000)]

def integrate():
    c=F('.56715')
    assert c*sum(c**k/factorial(k) for k in range(8))>1
    assert c*F(10,3)==F('1.8905')
    total=0
    for left,right,d in bands:
        L=F(left)*(d+3*B)
        R=F(right)*(d+3*B)
        l=ceil(L.numerator,L.denominator)
        r=int(R)
        assert B<=l<r<3*B//2 and r<d-3*B
        leaves=[0]*8
        subtotal=0
        for k in range(3,8):
            leaves[k]+=boxes(k,d,l,r,B+1,111*B//100)
        for j in range(B+1,111*B//100+1):
            A=2*((3*B-j)//2)
            assert r+2*j<d and 2*(d-l-j+1)<=3*A and (d-l-j+1)<2*A
            assert l+j-1+8*(5*B-d)>=d
            correction=ceil(scale*(d+3*B)*18905*(2*j-A),10000*j*A)
            for i in range(max(l,j)+1,r+1):
                v=d-i-j
                z=v-A
                assert z>0
                b2=z*z
                a2=v*v
                low=4*scale*(d+3*B)*z*(105*a2**3+35*b2*a2*a2+21*a2*b2*b2+15*b2**3)//(105*a2**4)
                if low<=correction: break  # omit any remaining cells
                subtotal+=(low-correction)//(i*j)
        print('band',left,right,d,leaves[3:],subtotal/scale,flush=True)
        total+=subtotal
    print("Gain and raised lower bound",total/scale,float(F(total,scale)+F('1.14074')))
    return F(total,scale)
def logbounds(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    lo=2*sum(z**i/i for i in range(1,21,2))
    return lo,lo+2*z**21/(21*(1-z*z))

def consequences():
    gain=F('.03139')
    for a,c,e in [('.260','.174','.2011'),('.265','.1855','.2157'),
                  ('.267','.187','.2189'),('.2675','.1877','.2200')]:
        a,c,e=map(F,(a,c,e))
        R=F('1.14074')-2*logbounds(3*a/(2-5*a))[0]
        assert (1-e)*gain>(e-c)*R
        print("new ratio target, margin",float(e),float((1-e)*gain-(e-c)*R))
    assert F('.9')*(F('.18356')+gain)-F('1.1')*F('.15188')>F('.02636')
    a,u=F('.29715'),F('.29912')
    cost=F(10,3)*logbounds(u*(1-a)/(a*(1-u)))[1]
    assert gain>cost
    print("Final semiprime subtraction", float(cost))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    assert integrate()>F('.03139')
    consequences()
