"""First cofactor prime in a lower sieve, interval and arithmetic certificate."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import thmark_check as co

K=20000
Q=10**16
def ceil(a,b):return -(-a//b)

def enclosures():
    # Lower values of U(s)=s exp(-gamma) F(s), upper values of log(s-2).
    u,lo,hi=2*Q,0,0
    table=[2*Q]
    for h in range(2*K):
        u+=2*lo//(2*K+h+1)
        lo+=Q//(K+h+1)
        hi+=ceil(Q,K+h)
        table.append(max(0,u-ceil(2*(3*K+h+1)*hi,2*K+h+1)))
    assert min(table)>0
    return table

deriv=enclosures()
def levels():
    old={int(v):[0]*11+[c if c>600 else 0 for c in a] for f in ('twpar','twselmore') for v,b,*a in [map(int,row.split()) for row in Path(f+'.raw').read_text().splitlines()]}
    marked={j:[0]*81 for j in range(110,248,2)}
    for l in Path('twbal.raw').read_text().splitlines():
        i,j,row=l.split()
        if int(i)==0 and int(j) in marked:
            marked[int(j)]=[600+ord(c)-65 for c in row]
    d0={}
    for j,v in marked.items():
        for k in range(-5,400,5):
            d0[j,k]=max(v[0],v[(k+5)//5],old[k][j//10] if k>=0 else 0, 500+(j+2)//2)
    return d0

def verify():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'check'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
            '-fno-sanitize-recover=all','thbuch_check.cpp','-o',str(exe)],check=True)
        with open("thbuch.raw") as fp: subprocess.run([exe],stdin=fp,check=True)
    table={}
    for row in Path('thbuch.raw').read_text().splitlines():
        i,j,raw=row.split()
        key=int(i),int(j)
        assert key not in table and len(raw)==81
        table[key]=[600+ord(c)-65 for c in raw]
    return table

@lru_cache(None)
def cost(i,j,d,b):
    # Gain * Q, including the single-mark weight.
    if d<=b:return 0
    w=d-j-i
    if w>5*i:return 0
    assert b>=600 and b-j-2>=2*(i+2)
    g=deriv[max(0,ceil(K*w,i)-3*K)]
    c=co.c[co.band[j]]
    return 4000*(d-b)*g*c//(co.B*w*w*(i+2)*(j+2))

def savings(V):
    L=levels()
    @lru_cache(None)
    def gain(ks):
        a=0
        for (i,j),row in V.items():
            d=max(row[(k+5)//5] for k in ks)
            b=max(L[j,k] for k in ks)
            a+=cost(i,j,d,b)
        return F(a,Q)
    semi=F('.40546')*gain((-5,))
    weighted=F('.36464')*gain((-5,))
    for k in range(0,400,5):
        g=gain((-5,k))
        if k>=275:semi+=g*F(1000*(k+5-max(k,276)),(k+5)*(995-k))
        weighted+=g*F(10,1000-k)
    trip=0
    for i in range(276,334):
        for j in range(i,(1000-i)//2+1):
            for k in (998-i-j,999-i-j):
                if k<j:continue
                ks=tuple(sorted({-5}|{q//5*5 for q in (i,j,k) if q<400}))
                mul=6 if i==k else 2 if i==j or j==k else 1
                trip+=(500*gain(ks)*Q)//((i+1)*(j+1)*(k+1)*mul)
    return semi,F(trip,Q),weighted

def check():
    from twbal_check import logbounds
    assert logbounds(F(3,2))[0]>F('.40546')
    assert 2*logbounds(F(6,5))[0]>F('.36464')
    semi,trip,weighted=savings(verify())
    print('Gain on two, three, both and weighted products',
          *(float(x) for x in (semi,trip,semi+trip,weighted)))

    assert semi>F('.00275339') and trip>F('.00014603')
    assert semi+trip>F('.00289942') and weighted>F('.00395332')
    low=F('1.18884')-2*logbounds(F(3*276,2000-5*276))[1]
    assert low>F('.61025264')
    rest=F('3.28681347')-F('.00289942')
    total=F('2.00190886')-F('.61025264')+rest
    row=F('4.401878')-F('.00395332')
    print("Rounded restoration, total and two factors",float(rest),float(total),float(row))
    assert rest<F('3.283915') and total<F('4.675571') and row<F('4.397925')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    check()
