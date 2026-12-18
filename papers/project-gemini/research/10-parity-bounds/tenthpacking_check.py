"""Check the finite packing certificates and parity bounds using Python 3."""
from fractions import Fraction as F
from functools import lru_cache

B = 1000  # Units per normalized exponent in the packing check
SCALE = 10**16
M = 42000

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

def packing():
    for d,lo,hi,kmax in [(4560,1070,1470,7),(4600,1110,1450,7),(4650,1170,1420,9)]:
        assert lo+(kmax+2)*(5*B-d) >= d and kmax%2 == 1
        for left,right,level in bands:
            if level==d:
                assert lo < F(left)*(d+3*B) < F(right)*(d+3*B) < hi
        leaves = [boxes(k,d,lo,hi) for k in range(3,kmax+1)]
        print("Packing",d,leaves,flush=True)

def logs(x):
    assert x>=1
    z=(x-1)/(x+1)
    y=2*sum(z**i/i for i in range(1,61,2))
    return y,y+2*z**61/(61*(1-z*z))

def coeff(j):
    # Absolute coefficient of y^(j+1) in K
    return sum(F(1,k*2**(j-k+1)) for k in range(1,j+1))/(j+1)

def initial():
    J=sum((-1)**(j+k+1)*coeff(j)*F(1,2**(j+k+2)*(j+k+2)*3**(k+1))
          for j in range(1,13) for k in range(8))
    return F(10,3)*(logs(F(7,2))[0]+J)

bands=[(F(2,15),'.15',4500),('.15','.155',4560),('.155','.16',4600),
       ('.16','.1855',4650),('.1855','.19075',4600),
       ('.19075','.1944',4560),('.1944','.2',4500)]

def cost():
    K=3000000
    grid=20000
    coeffs=[(-1)**(j+1)*coeff(j) for j in range(1,12)]
    @lru_cache(None)
    def upper(i):
        assert 0<=i<=grid//2
        z=F(i,grid)
        p=0
        for t in reversed(coeffs):
            p=t+z*p
        y=p*z*z
        return ceil(y.numerator*SCALE,y.denominator)
    total=0
    for left,right,d in bands:
        l,r=F(left)*K,F(right)*K
        assert l.denominator==r.denominator==1
        for i in range(int(l),int(r)):
            rem=d*K-i*(d+3*B)
            # y=rem/(BK)-3
            y=ceil(grid*(rem-3*B*K),B*K)
            total+=ceil(2*(SCALE+upper(y))*K*(d+3*B),i*rem)
    return F(total,SCALE)

def c_grid():
    C={}
    total=0
    for i in range(M//3,M//4-1,-1):
        for j in range(i,(M-i)//2+1):
            h=max(3*M,min(5*(M-j-1),2*M+3*j),
                  min(5*(i+j),2*M+3*(M-i-j-2)))
            total+=ceil(10*M*M*SCALE,i*j*(M-i-j-2)*h)
        C[i]=F(total,SCALE)
    return C

def main():
    packing()
    A0=initial()-cost()-4*logs(F(4,3))[1]
    print("R(1/4) lower",float(A0),flush=True)
    assert A0>F('1.14074')
    A0=F('1.14074')
    C=c_grid()
    def idx(a):
        i=F(a)*M
        assert i.denominator==1
        return int(i)
    def R(i):
        return A0-2*logs(F(3*i,2*M-5*i))[1]
    for a in ['.25','.26','.265','.267','.268','.272','.281','2/7']:
        i=idx(a)
        print(a,float(R(i)),float(C[i]),float(R(i)-2*C[i]),flush=True)
    assert R(idx('.26'))-2*C[idx('.26')]>F('.1822')
    def semis(a):
        return R(idx('.281'))-C[idx('.281')]-F(10,3)*logs(719*a/(281*(1-a)))[1]
    A=semis(F(2,7))
    print('Semis',float(A),float(semis(F('.2969'))),float(F('.99')*A-F('1.01')*C[idx('2/7')]))
    assert A>F('.1817') and C[idx('2/7')]<F('.15231')
    assert F('.99')*A-F('1.01')*C[idx('2/7')]>F('.026')
    assert semis(F('.2969'))>F('.001')
    for l,r,c,target in [('.26','.272','.167','.0275'),('.265','.271','.178','.0272'),
                         ('.266','.270','.180','.0268'),('.267','.269','.181','.0267')]:
        d,i=min(((1-F(c))*R(i+1)-2*C[i],i) for i in range(idx(l),idx(r)))
        assert d>F(target)
        print(l,r,c,float(d),i,flush=True)

if __name__=='__main__':
    main()
