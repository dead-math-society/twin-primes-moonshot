"""Rational certificates for tenthweights.tex, Python 3, assertions enabled."""
from fractions import Fraction as Q

D = 7*37*25*8*3
M = 10**14
B = 2*D//7
T = 2*D*22//37

def ceil(x,y):
    return -(-x//y)

# Relative logs by midpoint and trapezoid bounds, starting at D/20.
L = [0]*(D+1)
H = L.copy()
for i in range(D//20,D):
    L[i+1] = L[i] + 2*M//(2*i+1)
    H[i+1] = H[i] + ceil((2*i+1)*M,2*i*(i+1))

def linear(a):
    # sF_0 and sf_0 at s=i/(2*a), where a/D is the first threshold.
    k = 2*a
    FU = [2*M]*(T+1)
    FL = FU.copy()
    fU = [0]*(T+1)
    fL = fU.copy()
    for i in range(2*k+1,T+1):
        fL[i] = fL[i-1]+FL[i-k-1]//(i-k)
        fU[i] = fU[i-1]+ceil(FU[i-k],i-k-1)
        if i > 3*k:
            FL[i] = FL[i-1]+fL[i-k-1]//(i-k)
            FU[i] = FU[i-1]+ceil(fU[i-k],i-k-1)
    total = 2*D*fL[T]//T
    def gap(i):
        return T-2*i if 37*i<7*D else min(D-i,2*D-5*i)
    for i in range(a,B):
        assert gap(i) > gap(i+1) >= k
        total -= ceil(D*FU[gap(i)],i*gap(i+1))
    return total

def marked(a,end,b):
    # Cost including the factor 10/3 and before the half-weight.
    assert a <= end <= D-2*b
    return sum(ceil(10*D*(H[D-i-b]-L[b]),3*i*(D-i-1)) for i in range(a,end))

def balanced():
    return sum(ceil(10*D*(H[D-2*i]-L[i]),3*i*(D-i-1)) for i in range(B,D//3))

def saving(a,start):
    total = 0
    for j in range(start,2*D//5):
        G = min(2*D+3*j,5*(D-j-1))
        log = L[D-2*(j+1)]+L[D-j-1-a]-H[a]-H[j+1]
        assert G >= 3*D and log >= 0
        total += 10*D*(G-3*D)*log//(3*G*(j+1)*(D-j))
    return total

rows = [
    # first threshold, lower K, (second threshold, upper C, biases for unit and half weight)
    (Q(3,25),12128,[(Q(73,200),6515,286,559),(Q(3,8),5005,400,639),(Q(2,5),2026,695,825)]),
    (Q(5,37),11655,[(Q(73,200),5037,380,625),(Q(3,8),3733,497,704),
                     (Q(19,50),3152,556,741),(Q(2,5),1270,783,875)])]

for alpha,k,tests in rows:
    assert (alpha*D).denominator == 1
    a = int(alpha*D)
    main = linear(a)
    C3 = ceil(marked(a,B,B)-saving(a,D//3),2)+balanced()
    C4 = ceil(5*M*D*(D-3*B-a)**3,108*a*B**3)
    K = main-C3-C4
    print('a =',alpha,'sieve, triple, quadruple, K in units of 1/M:', main,C3,C4,K)
    assert 10000*K>k*M
    aa,cc,qq,kk = ((242577,121248,198,121310) if alpha==Q(3,25)
                   else (221651,105061,7,116590))
    assert 100000*main>aa*M and 100000*C3<cc*M
    assert 1000000*C4<qq*M and 100000*K>kk*M
    for beta,c,p,q in tests:
        assert (beta*D).denominator==1 and Q(1,3)<=beta<=Q(2,5)
        b=int(beta*D)
        C = marked(a,D-2*b,b)-saving(a,b)
        print(' b =',beta,'C',C)
        assert 10000*C<c*M
        for r,h in [(p,1),(q,2)]:
            margin = Q(1000-r,1000)*Q(k,10000)-Q(1000+r,1000)*Q(c,10000*h)
            print('  bias',Q(r,1000),'margin',margin)
            assert margin>Q(26,1000)

# Uniform rectangle in Section 2.
for h,r in [(1,383),(2,628)]:
    assert (1000-r)*11655*h - (1000+r)*5005 > 260000*h

# Model comparison to the old test at 4/15.
u, v = 3*D//25, 73*D//200
cold = sum(ceil(D*(H[D-2*i]-L[i]),i*(D-i-1)) for i in range(4*D//15,D//3))
cnew = sum(D*(L[D-i-1-v]-H[v])//(2*(i+1)*(D-i)) for i in range(u,D-2*v))
assert 1000*cold < 93*M and 1000*cnew > 99*M
