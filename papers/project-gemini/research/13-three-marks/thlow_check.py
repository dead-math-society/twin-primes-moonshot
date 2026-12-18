"""Interval certificate and rational bounds for successive increases in the level."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


M=100000
S=10**17
N=40
def ceil(a,b):return -(-a//b)

# K(y) = int_0^y log(1+t)/(2+t) dt. Substitute z=t/(2+t).
coef=[2*sum(F(1,j) for j in range(1,n+1,2))/(n+1) for n in range(1,N+1)]
assert all(0<c<2 for c in coef)
down=[int(c*S) for c in coef]
up=[x+1 for x in down]
def K(y,b): # argument y/b
    assert 0<=y<=2*b
    den=y+2*b
    lo,hi=0,4*S
    for a,c in zip(reversed(down),reversed(up)):
        lo=a+lo*y//den
        hi=c+ceil(hi*y,den)
    return lo*y*y//(den*den),ceil(hi*y*y,den*den)

def cost(x,h):
    # x is an exact triple (lower numerator, upper numerator, denominator)
    l,r,q=x
    assert 3*h*q<=l*1000<=r*1000<=5*h*q
    a=K(l*1000-3*h*q,h*q)[0]
    b=K(r*1000-3*h*q,h*q)[1]
    return 2*q*(S+a)//r,ceil(2*q*(S+b),l)

# Old choices from twlowplus, in units of 1/1000.
extra=[(4540,1050,1480),(4560,1070,1470),(4580,1090,1470),
       (4600,1110,1450),(4620,1130,1450),(4650,1160,1440),
       (4660,1170,1440)]
def original(i):
    if i>=20000:return M-i-1,M-i,2*M
    if i<15000 or i>=19440:d=4500
    elif i<15500 or i>=19075:d=4560
    elif i<16000 or i>=18550:d=4600
    else:d=4650
    if 13900<=i<19700:
        d=max([d]+[k for k,a,b in extra if a*M<i*(k+3000) and (i+1)*(k+3000)<b*M])
    return d*M-(i+1)*(d+3000),d*M-i*(d+3000),M*(d+3000)

def witnesses():
    rows={}
    for line in Path('thlow.raw').read_text().splitlines():
        i,d,h=map(int,line.split())
        assert 134<=i<=210 and i%2==0 and 600<d<625 and 100<=h<=130
        if i not in rows:rows[i]=[]
        if rows[i]:assert d>rows[i][-1][0] and h<rows[i][-1][1]
        rows[i].append((d,h))
    return rows

def improve(rows,fine=5):
    total=0
    for t,row in sorted(rows.items()):
        subsum=0
        for i in range(100*t,100*(t+2)):
            l,r,q=original(i)
            for j in range(fine):
                x=l*fine+(r-l)*(fine-j-1),l*fine+(r-l)*(fine-j),q*fine
                for d,h in row:
                    y=((100*d-i)*fine-j-1,(100*d-i)*fine-j,M*fine)
                    if y[0]*x[2]<=x[1]*M*fine:continue # skip unless level strictly larger
                    v=cost(x,h)[0]-cost(y,h)[1]
                    if v>0:
                        subsum+=v//(i*fine+j+1)
                        x=y
        total+=subsum
        print('First exponent, gain',t,subsum/S)
    print('Successive improvements',total/S)
    return F(total,S)

def verify():
    with TemporaryDirectory() as td:
        exe=Path(td)/'interval'
        subprocess.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=all','thlow_check.cpp','-o',str(exe)],check=True)
        with open('thlow.raw') as source:
            subprocess.run([str(exe)],stdin=source,check=True)

def third(block=5,m=64):
    # Indices and intervals as in twlow_check.py.
    B=10000
    bands=[(F(2,15),'.15',45000),('.15','.155',45600),('.155','.16',46000),
           ('.16','.1855',46500),('.1855','.19075',46000),
           ('.19075','.1944',45600),('.1944','.198',45000)]
    total=0
    for left,right,d in bands:
        K=d+3*B
        l=ceil((F(left)*K).numerator,(F(left)*K).denominator)
        r=int(F(right)*K)
        for j0 in range(B+1,11101,block):
            j=min(j0+block-1,11100)
            a=2*((3*B-j0)//2)
            h=a//2
            b=2*((3*B-j)//2)
            charge=ceil(10**16*K*18905*(2*j-b),10000*j*b)
            delta=j0-1-h
            for i0 in range(max(l,j)+1,r+1,block):
                i=min(i0+block-1,r)
                v=d-i-j
                z=v-a
                if z<=0:break
                x=v*v
                w=z*z
                low=4*10**16*K*z*(105*x**3+35*w*x*x+21*w*w*x+15*w**3)//(105*x**4)
                if low<=charge:break
                # Entire block is included in the previous restoration.
                bound=0
                for k in range(1,m+1):
                    y=h*m+k*delta
                    D=min(599*K*m//1000,K*m-ceil(3*(j*m+y),2))
                    V=D-(i+j)*m-y
                    if V<j*m or 18905*V<=20000*y:break
                    bound+=S*delta*K*m*(18905*V-20000*y)//(10000*V*y*y)
                total+=bound*(i-i0+1)*(j-j0+1)//(i*j)
    return F(total,S)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    verify()
    g=improve(witnesses())
    assert g>F('.01019')
    b=third()
    print('Third mark gain',float(b))
    assert b>F('.00254')
    assert F('1.17611')+g+b>F('1.18884')
