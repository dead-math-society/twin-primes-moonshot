"""Integer enclosures for the complementary sign tests. Run with assertions on."""
from fractions import Fraction as Q
from array import array

M = 10**13
D = 151200
A = D // 9
T = 4*D // 7
assert D % (7*8*27*5) == 0

def ceil(x,y):
    return -(-x//y)

# s F_0(s), s f_0(s) with s=i/A.
FL = [2*M]*(T+1)
FU = FL.copy()
fL = [0]*(T+1)
fU = fL.copy()
for i in range(2*A+1, T+1):
    fL[i] = fL[i-1] + FL[i-A-1]//(i-A)
    fU[i] = fU[i-1] + ceil(FU[i-A], i-A-1)
    if i > 3*A:
        FL[i] = FL[i-1] + fL[i-A-1]//(i-A)
        FU[i] = FU[i-1] + ceil(fU[i-A], i-A-1)

def sieve(b):
    result = D*fL[T]//T
    for i in range(A,b):
        t = (T if i < T//2 else D//2) - i
        assert t-1 >= A
        result -= ceil(D*FU[t], 2*(t-1)*i)
    return result

def log_upper(x,y):
    z = ceil((x-y)*M,x+y)
    assert 0 <= 4*z <= 3*M
    # Twice the first 60 odd powers. Tail < 1 scaled unit.
    assert 2*M*3**121*16 < 4**121*121*7
    value = 1
    r = z
    for i in range(1,120,2):
        value += ceil(2*r,i)
        r = ceil(r*z*z,M*M)
    return value

def switch(b,d):
    ans = 0
    for i in range(b,(D-A)//2):
        h = min(d,D-2*i)
        log = log_upper(h*(D-i-A),A*(D-i-1-h))
        G = min(5*(D-i-1),2*D+3*i)
        ans += ceil(10*D*D*log,i*(D-i-1)*G)
    return ans

def model(jumps, c):
    # Equal-denominator Gaussian rational jumps (delay, re, im, den).
    # H starts at 1 and has H'=B/t for t>0. The four arrays enclose
    # the real and imaginary parts of H everywhere on each cell.
    rl,ru,il,iu = (array('q',[v])*A for v in [M,M,0,0])
    R,S,I,J = M,M,0,0
    for i in range(A,D+1):
        bl = bu = hl = hu = 0
        for t,x,y,k in jumps:
            if t > i:
                continue
            j = i-t
            a,b,r,s = rl[j],ru[j],il[j],iu[j]
            l0,u0 = (a,b) if x>=0 else (b,a)
            l1,u1 = (r,s) if x>=0 else (s,r)
            l2,u2 = (a,b) if y>=0 else (b,a)
            l3,u3 = (r,s) if y>=0 else (s,r)
            bl += (x*l0-y*u3)//k
            bu += ceil(x*u0-y*l3,k)
            hl += (x*l1+y*l2)//k
            hu += ceil(x*u1+y*u2,k)
        if i == D:
            p,q = c
            assert p>=0 and q>0
            return bl - ceil(p*hu,q), bu - p*hl//q
        # Integrate the interval bound for B(t)/t over this mesh cell.
        dr = bl//(i+(bl>=0))
        ds = ceil(bu,i+(bu<0))
        di = hl//(i+(hl>=0))
        dj = ceil(hu,i+(hu<0))
        rl.append(R+min(0,dr))
        ru.append(S+max(0,ds))
        il.append(I+min(0,di))
        iu.append(J+max(0,dj))
        R,S,I,J = R+dr,S+ds,I+di,J+dj

# Arithmetic check for the projected powers in the untwisted row.
x,y = Q(1),Q(0)
for j in range(10):
    w = x-Q(8,15)*y
    assert w == 1-j*Q(1,2) if j<=2 else abs(w)<=j*Q(1,2)-1
    x,y = (25*x-15*y)/34, (15*x+25*y)/34

b = 16*D//45
for d in [0,2*D//9,D//6,5*D//36]:
    if not d:
        jumps = [(A,-25,-15,34),(b,-9,15,34)]
        c = (8,15)
    else:
        b = 8*D//27
        jumps = [(A,-1,-1,2),(d,1,1,1),(b,1,-1,2),(D-d,-2,0,1)]
        c = (0,1)
    s = sieve(b)
    t = switch(b,d or b)
    low,high = model(jumps,c)
    print(Q(d,D), 'sieve',s,'switch',t,'diff',s-t,'model',low,high,'gap',s-t-high,flush=True)
    rows = {0: (2556,486,157), 2*D//9:(5819,3325,221),
            D//6: (12243,5286,667), 5*D//36:(16691,6440,996)}
    lo,hi,tol = rows[d]
    assert 10000*(s-t)>lo*M and 10000*high<hi*M
    norm = Q(1) if d else Q(17,15)
    assert Q(lo-hi,10000)-norm*Q(tol,1000)>Q(28,1000)
