"""Independent interval and rational checks for thtri.tex."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

K=336000
Q=10**16
ROOT=Path(__file__).resolve().parent
TAB=ROOT/'thtri.raw'
PAIRS=ROOT/'thtri_pair.raw'

def check_levels():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'levels'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
            '-fno-sanitize-recover=all',ROOT/'thtri_check.cpp','-o',exe],check=True)
        return subprocess.check_output([exe],input=TAB.read_text()+PAIRS.read_text(),text=True)

@lru_cache(None)
def log_up(x):
    assert 1<=x<=3
    z=(x-1)/(x+1)
    return 2*(sum(z**i/i for i in range(1,34,2))+z**35/(35*(1-z*z)))

@lru_cache(None)
def factor(a,d):
    # Sieve gain per unit of area in (t,D), both in thousandths.
    b=min(a+1,F(d,3))
    x=F(d-2*a,a)
    assert 1<x<=3
    return 2000*(1+1/x-log_up(x))/(b*(d-a)**2)

@lru_cache(None)
def gain(a,d,D):
    # D is in units of 1/5000.
    if 5*d<=D or d<=3*a:return 0
    D=F(D,5)
    b=min(a+1,F(d,3))
    u=min(b,max(a,D/3))
    area=(u-a)*(d-D)+(b-u)*(d-F(3,2)*(b+u))
    return (factor(a,d)*area*Q)//1

@lru_cache(None)
def extra(a,r,d,D):
    # [a,a+1] times [r,r+5]. D is in units of 1/5000.
    if 5*d<=D or a+4*r<625:return 0
    return (2000*(5*d-D)*Q)//((d-a-r)**2*(a+1)*(r+5))

def improvements():
    pairs={}
    for line in PAIRS.read_text().splitlines():
        i,t,*ds=map(int,line.split())
        assert len(ds)==(t-105)//5
        pairs[i,t]=ds
    saves={i:0 for i in range(260,335)}
    def psi(i):return min(5*(1000-i),2000+3*(i+1))
    count=0
    for line in TAB.read_text().splitlines():
        u,v,h,row=line.split()
        i,j,d=map(int,(u,v,h))
        levels=[600+ord(c)-65 for c in row]
        count+=sum(x>600 for x in levels)
        for k in (998-i-j,999-i-j):
            if k<j:continue
            D=max(5*d,psi(j),psi(k))
            delta=sum(gain(a,x,D) for a,x in enumerate(levels,125))
            for t in range(125,205,5):
                entries=tuple(max(z) for z in zip(*(pairs[n//2*2,t] for n in (i,j,k) if n<400)))
                for a in range(t,t+5):
                    if max(d,levels[a-125])<3*(a+1): continue
                    upper=max(D,5*levels[a-125])
                    if upper>=5*max(entries):continue
                    delta+=sum(extra(a,105+5*q,h,upper) for q,h in enumerate(entries))
            e=6 if i==k else 2 if i==j or j==k else 1
            saves[i]+=500*delta//((i+1)*(j+1)*(k+1)*e)
    print("Verified subcells",count)
    for i in range(333,259,-1):saves[i]+=saves[i+1]
    return saves

def idx(a):
    t=F(a)*K
    assert t.denominator==1
    return int(t)

def certify(output):
    rows=dict(tuple(map(int,line.split())) for line in output.splitlines())
    saves=improvements()
    C={i:F(rows[i],10**17)-F(saves[-(-i//336)],Q) for i in range(idx('.26'),K//3+1)}
    constant=F("1.18884")
    # Only need the lower bound on [0.26,0.2741]
    def lower(i):
        y=F(3*i,2*K-5*i)
        z=(y-1)/(y+1)
        assert 0<=z<1
        return constant-4*(sum(z**j/j for j in range(1,17,2))+z**17/(17*(1-z*z)))
    R={i:lower(i+1) for i in range(idx('.260'),idx('.274'))}
    for a,b in [('.26','.366526'),('.265','.316611'),('.267','.297772'),
                ('.270','.270701'),('.276','.220749'),('.281','.183253'),('2/7','.151259')]:
        i=idx(a)
        print(a,'C',float(C[i]),'saving',saves[-(-i//336)]/Q)
        assert C[i]<F(b)
    start=F('.281')
    for a,b in [('.300','.00359'),('.3002','.00041')]:
        z=constant-2*log_up(3*start/(2-5*start))-F('.183253')
        for j in range(281,301):
            u=F(j,1000)
            v=min(F(a),F(j+1,1000))
            if v<=u:continue
            d=609-(j-280)//2 if j<=297 else 600
            z-=F(2000,d)*log_up(v*(1-u)/(u*(1-v)))
        print(a,"T plus semiprimes",float(z))
        assert z>F(b)
    for l,r,*targets in [
            ('.26','.274','.2188','.2420','.2458'),
            ('.265','.268','.2342','.2604','.2647'),
            ('.267','.269','.2382','.2659','.2704'),
            ('.2675','.2685','.2391','.2671','.2717'),
            ('.269','.271','.2408','.2700','.2749'),
            ('.2695','.2705','.2412','.2709','.2758')]:
        for h,c in zip(['.02636','.00382','.00010'],targets):
            minimum=min((1-F(c))*R[i]-2*C[i] for i in range(idx(l),idx(r)))
            print(l,r,c,h,'margin',float(minimum))
            assert minimum>F(h)

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable Python assertions.")
    certify(check_levels())
