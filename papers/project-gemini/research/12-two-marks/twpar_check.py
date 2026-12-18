"""Interval certificates and integral bounds for the switched sieves."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, factorial
from functools import lru_cache
from pathlib import Path
import twmarks_check as mc

def certify(i,j,d):
    # Slot boxes are (lo,hi] in units of 1/120000.
    G=120
    M=G*1000
    n,m=i*G,(i+5)*G
    D=d*G
    L=2*D-M
    U=(2*M-2*D)//3
    H=U-L
    assert M-D>=m and H>0
    Z=(210 if j is None else 160 if j==0 or j>=26 else 190)*G

    def cap(x,k):
        mult=2 if k%2 or (j and not k) else 3
        return (x+mult-1)//mult

    # 2 means that a pivot was reached, 1 that this prefix fits,
    # and 0 means undecided.
    def place(a,k=0,X=0,Y=0,Z0=0,y=0,z=0):
        if y>=L or z>=D-U-n: return 2
        if k==len(a): return 1
        l,h=a[k]
        status=0
        if Z0+h<=M-D-m:
            status=place(a,k+1,X,Y,Z0+h,y,z+l)
        if status<2 and Y+h<=U:
            status=max(status,place(a,k+1,X,Y+h,Z0,y+l,z))
        if status<2 and X+h<=n:
            status=max(status,place(a,k+1,X+h,Y,Z0,y,z))
        return status

    def solve(a):
        for k in range(len(a)-1,0,-1):
            a[k-1]=(max(a[k-1][0],a[k][0]),a[k-1][1])
        prefix=width=0
        for k,(lo,hi) in enumerate(a):
            hi=min(hi,cap(D-prefix,k),a[k-1][1] if k else D)
            if hi<=lo:return True
            a[k]=(lo,hi)
            prefix+=lo
            if hi-lo>width: width,at=hi-lo,k
        status=place(a)
        if status==2:return True
        new=min(Z,a[-1][1] if a else D,cap(D-prefix,len(a)))
        if status and new<=H:return True
        if status and (new-H>=width//2 or width<=1):
            return solve(a+[(H,new)])
        assert width>1
        lo,hi=a[at]
        mid=(lo+hi)//2
        return all(solve(a[:at]+[interval]+a[at+1:]) for interval in ((lo,mid),(mid,hi)))

    return solve([(10*j*G,10*(j+1)*G)] if j else [])

def levels():
    rows=Path(__file__).with_name("twpar.raw").read_text().splitlines()
    assert len(rows)==25
    for j in mc.bands:
        for i in range(mc.Z,j+1):
            if mc.pair(i,j):assert i+1<=(16 if j>=26 else 19)
    checked=0
    data={}
    for n,row in zip(range(275,400,5),rows):
        i,base,*marks=map(int,row.split())
        assert i==n and len(marks)==17
        ds=dict(zip([0,*mc.bands],[base,*marks]))
        data[n]=ds
        for j,d in ds.items():
            assert 600<=d<=624
            if d==600:
                # Use the original exponent, which may be below .6.
                if j:ds[j]=0
            else:
                assert certify(i,j,d)
                checked+=1
    print("Level boxes certified",checked)
    return data

@lru_cache(None)
def one_mark(j,d):
    # Lower integral of e^(-gamma) f(v/z)/(2zt) for z=.155.
    _,bot=mc.tables()
    R=100000
    total=0
    for t in range(max(155*R//1000,j*R//100), min(26,j+1)*R//100):
        hi=max(mc.twice_rho(t,R),d*R//500)-2*t
        lo=max(mc.twice_rho(t+1,R),d*R//500)-2*(t+1)
        total+=R*bot[lo*500*mc.Q//(155*R)]//((t+1)*hi)
    return F(total,mc.W)

def one_cost(ds):
    top,_=mc.tables()
    d=ds[0]
    return F(1000*top[mc.ceil(mc.Q*d,155)],d*mc.W)-sum(one_mark(j,ds[j]) for j in range(15,26))

def two_cost(ds):
    init=sum(w*mc.initial(b,ds[0]) for b,w in mc.weights.items())/mc.BASE
    return init+sum(mc.marked(j,ds[j]) for j in mc.bands)

def trigain(data,base2=F('3.0975287')):
    # exponents use cells [i/1000,(i+1)/1000]
    z=0
    R=10**14
    delta={}
    for i in range(276,334):
        for j in range(i,(1000-i)//2+1):
            for k in [998-i-j,999-i-j]:
                if k<j:continue
                ds=tuple(max(data[q//5*5][a] for q in (i,j,k) if q<400) for a in [0,*mc.bands])
                if ds not in delta:
                    delta[ds]=max(0,base2-two_cost(dict(zip([0,*mc.bands],ds))))
                mul=6 if i==k else 2 if i==j or j==k else 1
                z+=(500*delta[ds]*R)//((i+1)*(j+1)*(k+1)*mul)
    return F(z,R)

def pieces(seq,k,h):
    for x in product(range(h),repeat=len(seq)):
        b=h*k-sum(x)
        if 1<=b<len(seq):
            yield [h*i+j for i,j in zip(seq,x)],b


# Unmarked upper sieve levels over [0.11,0.335] in steps of .005.
VR=[606, 605, 604, 601, 600, 600, 601, 602, 603, 604, 605, 606, 607, 607, 606, 606, 603, 600, 600, 608, 608, 608, 607, 606, 605, 604, 603, 602, 602, 601, 600, 600, 603, 606, 607, 604, 602, 600, 600, 604, 604, 603, 602, 600, 600]
def reverse():
    for q,d in enumerate(VR):
        assert 600<=d<625
        if d>600: assert certify(110+5*q,None,d)
    Y=10**18
    total=0
    for r,h in ((4,4),(5,2)):
        e=count=gain=0
        for k in range(1,r):
            for seq in mc.lists(r,100-k):
                g=mc.delta(seq)
                if not g: continue
                E=prod(factorial(j) for j in Counter(seq).values())
                for vec,t in pieces(seq,k,h):
                    V=mc.volume(r,t)
                    count+=1
                    N=prod((i+1)*r-t for i in vec)
                    D=prod(i*(i+1)*r for i in vec)
                    d=300*h
                    for b in (1,2,3):
                        for subset in combinations(vec,b):
                            a=sum(subset)
                            lo=a+max(0,t-(r-b))
                            hi=a+min(t,b)
                            d=max(d,min(500*h-5*hi,200*h+3*lo))
                            lo=lo*2//h
                            hi=-(-hi*2//h)
                            if lo>=22 and hi<=len(VR)+22: d=max(d,min(VR[lo-22:hi-22])*h//2)
                    if d>300*h:gain+=1
                    e+=mc.ceil(Y*100*h*V.numerator*g*N*1000*h,mc.BASE*V.denominator*D*E*d)
        print("Groups",r,count,gain,float(F(e,Y)))
        assert F(e,Y)<F(".121868" if r==4 else ".009972")
        total+=e
    return F(total,Y)

def main():
    data=levels()
    saving1=saving2=0
    base1=F("3.133")
    base2=F("3.0975287")
    for i,ds in data.items():
        l,r=max(276,i),i+5
        a=max(0,base1-one_cost(ds))
        b=max(0,base2-two_cost(ds))
        saving1+=a*F(2*(r-l),1000-l)
        saving2+=b*F(1000*(r-l),r*(1000-r))
    print("Single mark weighted saving",float(saving1))
    print("Double mark unweighted saving",float(saving2))
    saving3=trigain(data,base2)
    print("Additional saving on triples",float(saving3))
    assert saving1>F('.010910')
    assert saving2>F('.016359')
    assert saving3>F('.002850')
    revised=reverse()
    print('Reverse correction',float(revised))
    assert revised<F('.131840')

if __name__=="__main__":
    main()
