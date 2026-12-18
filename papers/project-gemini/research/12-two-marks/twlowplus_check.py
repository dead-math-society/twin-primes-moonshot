"""Wider bands for the first mark. The packing check is from tenthpacking_check.py."""
from fractions import Fraction as F
from functools import lru_cache

B = 1000  # Units per normalized exponent in the packing check
SCALE = 10**16
M = 100000

def ceil(a,b):
    return (a+b-1)//b

def fits(p):
    """Certify all m in [0,1500] by closed intervals of feasible assignments."""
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

def boxes(k,d,lo,hi):
    """Return the number of certified or empty leaves. Use zero-based indices."""
    def visit(a,b):
        b = list(b)
        for i in range(k):
            if i:
                b[i] = min(b[i],b[i-1])
            # j is the last position of an even-length prefix.
            for j in range(i+1-i%2,k,2):
                if j == i:
                    cap = ceil(d-sum(a[:i]),3)
                else:
                    cap = d-sum(a[:j])+a[i]-3*a[j]
                b[i] = min(b[i],cap)
            if a[i] > b[i]:
                return 1
        if fits(b):
            return 1
        width,neg = max((b[i]-a[i],-i) for i in range(k))
        i = -neg
        assert width >= 2, (a,b)
        mid = (a[i]+b[i])//2
        upper = [max(x,mid) if j<=i else x for j,x in enumerate(a)]
        return visit(upper,b)+visit(a,b[:i]+[mid]+b[i+1:])
    return visit([lo]+[5*B-d]*(k-1),[hi]+[B]*(k-1))


# (d, s1 lower, s1 upper), all at scale B.
extra=[(4540,1050,1480),(4560,1070,1470),(4580,1090,1470),
       (4600,1110,1450),(4620,1130,1450),(4650,1160,1440),
       (4660,1170,1440)]

def pack():
    for d,l,r in extra:
        h=5*B-d
        top=7 if d<=4600 else 9
        assert l+(top+2)*h>=d
        assert r<=3*B//2 and d<=4660
        print("pack",d,[boxes(k,d,l,r) for k in range(3,top+1)],flush=True)

def old(i):
    if i<15000 or i>=19440: return 4500
    if i<15500 or i>=19075: return 4560
    if i<16000 or i>=18550: return 4600
    return 4650

def coeff(j):
    return sum(F(1,k*2**(j-k+1)) for k in range(1,j+1))/(j+1)

cs=[(-1)**(j+1)*coeff(j) for j in range(1,17)]
@lru_cache(None)
def K(i):
    x=F(i,B*M)
    assert 0<=x<=F(3,5)
    q=0
    for c in reversed(cs):
        q=q*x+c
    lo=q*x*x
    hi=lo-cs[-1]*x**17
    return int(SCALE*lo),ceil(SCALE*hi.numerator,hi.denominator)

def gain():
    total=0
    for i in range(13900,19700):
        d=old(i)
        new=max([d]+[D for D,l,r in extra if l*M<i*(D+3*B) and (i+1)*(D+3*B)<r*M])
        if new==d:continue
        DL=d*M-(i+1)*(d+3*B)
        DR=d*M-i*(d+3*B)
        NL=new*M-(i+1)*(new+3*B)
        NR=new*M-i*(new+3*B)
        # Old residual argument at the new sifting exponent remains in [3,3.6].
        assert DL*(new+3*B)>=3*B*M*(d+3*B) and NR*5<=18*B*M
        arg=(DL*(new+3*B))//(d+3*B)-3*B*M
        lo=2*M*(d+3*B)*(SCALE+K(arg)[0])//DR
        hi=ceil(2*M*(new+3*B)*(SCALE+K(NR-3*B*M)[1]),NL)
        total+=max(0,lo-hi)//(i+1)
    return F(total,SCALE)
def logbounds(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    lo=2*sum(z**i/i for i in range(1,21,2))
    return lo,lo+2*z**21/(21*(1-z*z))

def consequences():
    gain=F('.03537')
    for a,c,e in [('.260','.174','.2044'),('.265','.1855','.2194'),
                  ('.267','.187','.2227'),('.2675','.1877','.2239')]:
        a,c,e=map(F,(a,c,e))
        R=F('1.14074')-2*logbounds(3*a/(2-5*a))[0]
        assert (1-e)*gain>(e-c)*R
        print("new ratio target, margin",float(e),float((1-e)*gain-(e-c)*R))
    assert F('.8904')*(F('.18356')+gain)-F('1.1096')*F('.15188')>F('.02636')
    a,u=F('.29715'),F('.29937')
    cost=F(10,3)*logbounds(u*(1-a)/(a*(1-u)))[1]
    assert gain>cost
    print("Final semiprime subtraction", float(cost))

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    pack()
    g=gain()
    print("First mark improvement",float(g))
    assert g>F('.00398')
    consequences()
