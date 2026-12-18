"""Three marked factors. Integer integration, variable-width cells, interval proofs."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod,factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import twmarks_check as mc
import twpar_check as par
import twbal_check as bal

B=348
A=(110,120,130,140,150,160,170,180,186,190,196,200,204,210,214,220,224,230,234,240,244,250,254,260,264,270,274)
C=(52,50,48,46,44,42,40,38,34,30,30,30,29,28,28,28,28,28,26,24,24,22,18,16,14,10,8)
R=dict(zip(A,A[1:]+(280,)))
c={i:6*x for i,x in zip(A,C)}
band={x:i for i in A for x in range(i,R[i])}
triple={
 (110,110,110):(228,610),(110,110,120):(196,615),(110,110,130):(192,615),
 (110,110,140):(152,610),(110,110,150):(144,610),(110,110,160):(76,610),
 (110,120,120):(204,616),(110,120,130):(204,616),(110,120,140):(156,615),
 (110,120,150):(144,615),(110,120,160):(76,615),(110,130,130):(138,615),
 (110,130,140):(121,615),(120,120,120):(165,610),(120,120,130):(48,610)}
@lru_cache(None)
def pair(i,j):
    if 4*R[i]+2*R[j]>min(mc.twice_rho(t,1000) for t in (j,R[j])):return 0
    if i==j:assert j<200
    return max(0,c[i]+c[j]-B)

def excess(seq):
    return max(0,sum(c[i] for i in seq)-B-sum(pair(*p)for p in combinations(seq,2))
               +sum(triple.get(t,(0,0))[0] for t in combinations(seq,3)))

def patterns(prev=110,total=1000,seq=()):
    """List sorted marks and the number of unmarked factors outside the bands."""
    if seq:
        gap=sum(R[i]-i for i in seq)
        if 0<total<gap:yield seq,0
        for q in range(1,1+(total-1)//280):
            yield seq,q
    for i in A:
        if prev<=i<total:yield from patterns(i,total-i,seq+(i,))

@lru_cache(None)
def pieces(q,total,prev=280):
    """All ordered residual bins with left sum below total."""
    if q==0:return [()]
    if q==1:return [(i,)for i in range(prev,total,10)]
    return [(i,)+v for i in range(prev,total,10)for v in pieces(q-1,total-i, i)]

@lru_cache(None)
def poly(ends):
    """Coefficients of the product of (end_i - X)."""
    if not ends:return (1,)
    z=poly(ends[:-1])
    return tuple(ends[-1]*a-b for a,b in zip(z+(0,),(0,)+z))

@lru_cache(None)
def scale(r,h):
    return tuple(h**(r-1+j)*(factorial(2*r-1)//factorial(r-1+j))for j in range(r+1))

def secants(cells):
    r=len(cells)
    gap=1000-sum(a for a,b in cells)
    def rec(j,left,ends):
        if left<=0:return 0
        if j==r:
            return sum(x*y for x,y in zip(poly(ends),scale(r,left)))
        a,b=cells[j]
        return rec(j+1,left,ends+(b,))-rec(j+1,left-(b-a),ends+(a,))
    num=rec(0,gap,())
    assert num>0
    den=prod(a*b for a,b in cells)*factorial(2*r-1)
    return 1000*num,den

@lru_cache(None)
def switched(lo,hi):
    v=min(5000-5*hi,2000+3*lo) # units of 1/5000
    l=lo//5-22
    r=mc.ceil(hi,5)-22
    if 0<=l<r<=len(par.VR):
        v=max(v,5*min(par.VR[l:r]))
    return max(3000,v)

def level(cells):
    total=sum(a for a,b in cells)
    total2=sum(b for a,b in cells)
    best=3000
    if len(cells)>5:return best
    for k in (1,2,3):
        for t in combinations(cells,k):
            x=sum(a for a,b in t)
            y=sum(b for a,b in t)
            best=max(best,switched(max(x,1000-total2+y),min(y,1000-total+x)))
    return best

scaleY=10**18
def charge(cells):
    if sum(a for a,b in cells)>=1000 or sum(b for a,b in cells)<=1000:return 0,0
    n,m=secants(cells)
    return mc.ceil(scaleY*10000*n,m*level(cells)),mc.ceil(scaleY*n,m)

def refined(cells):
    if len(cells)!=4:return charge(cells)
    # Bisect each of four labeled intervals. Keep the parent symmetry divisor.
    from itertools import product
    choices=[((i,(i+j)//2),((i+j)//2,j)) for i,j in cells]
    rev=mass=0
    for child in product(*choices):
        a,b=charge(child)
        rev+=a
        mass+=b
    return rev,mass

def reverse():
    for j,d in enumerate(par.VR):
        assert 600<=d<625 and (d==600 or par.certify(110+5*j,None,d))
    stats=Counter()
    totals=Counter()
    mass=0
    for seq,q in patterns():
        g=excess(seq)
        if not g:continue
        r=len(seq)+q
        assert 3<=r<=9 and q<=2
        v=tuple((i,R[i]) for i in seq)
        for rest in pieces(q,1000-sum(seq)):
            cells=v+tuple((i,i+10) for i in rest)
            if sum(b for a,b in cells)<=1000: continue
            mult=prod(factorial(count)for count in Counter(seq+rest).values())
            stats[r]+=1
            rev,raw=refined(cells)
            totals[r]+=mc.ceil(g*rev,mult*B)
            mass+=mc.ceil(g*raw,mult*B)
    print('Cells',stats,flush=True)
    print('Excess',sorted((r,z/scaleY)for r,z in totals.items()),sum(totals.values())/scaleY,flush=True)
    print("Unswitched mass",mass/scaleY)
    return F(sum(totals.values()),scaleY),F(mass,scaleY)

@lru_cache(None)
def cell(i,j,d,M=3000):
    """Signed cost in units of 1/(8*B*W)."""
    top,bot=mc.tables()
    Q=mc.Q
    assert M%3000==0
    neg=0
    coef=c[band[j]]
    l,r=j*M//1000,(j+2)*M//1000
    def v(t):return max(mc.twice_rho(t,M),d*M//500)-2*t
    if i==0:
        for t in range(l,r):
            hi,lo=v(t),v(t+1)
            assert 22*M<=lo*50<=hi*50<=55*M
            left,right=bot[lo*50*Q//(11*M)],bot[hi*50*Q//(11*M)]
            a,b=2*t+1,hi+lo
            D=a*b
            E=a*(hi-lo)-b
            neg+=4*M*(3*(left+right)*D-(right-left)*E)//(3*D*D)
        return -8*coef*neg
    w=pair(band[i],band[j])
    assert w>0
    a,b=i*M//1000,(i+2)*M//1000
    subtotal=0
    if i==j:assert j<200
    for t in range(l,r+1):
        x=v(t)
        for u in range(a,b+1):
            H=x-2*u
            assert 11*M<=H*50<=44*M
            y=(1+(l<t<r))*(1+(a<u<b))
            subtotal+=y*mc.ceil(2*M*top[mc.ceil(H*50*Q,11*M)],t*u*H)
    return w*subtotal*(1 if i==j else 2)

def costs(base,data,old):
    """Maximize the available level separately for each signed term."""
    choices={k:[] for k in [None,*data]}
    for j in range(110,280,2):
        for i in [0,*range(110,j+1,2)]:
            if i and not pair(band[i],band[j]):continue
            key=110,i,j
            choices[None].append((i,j,base.get(key,0)))
            for k,tab in data.items():
                d=max(tab.get(key,0),old[k][j//10] if i<(160 if j>=260 else 190) else 0)
                choices[k].append((i,j,d))

    @lru_cache(None)
    def cost(indices=()):
        d=max((old[k][0] for k in indices),default=600)
        init=mc.initial(11,d)
        if not indices: terms=choices[None]
        else:
            terms=(max(group) for group in zip(*(choices[k] for k in indices)))
        return init+F(sum(cell(*t) for t in terms),8*B*mc.W)
    return cost


def triple_lower(w=80):
    """Integral lower bound on cubes of side 0.01/w."""
    with TemporaryDirectory() as td:
        exe=Path(td)/'triple'
        subprocess.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=all','thmark_check.cpp','-o',str(exe)],check=True)
        inp=''.join('%d %d %d %d\n'%(*key,d)for key,(g,d)in triple.items())
        subprocess.run([str(exe)],input=inp,text=True,check=True)
    gain=F(0)
    assert w%10==0
    for marks,(g,d) in triple.items():
        assert all(R[i]==i+10 for i in marks)
        den=prod(factorial(n) for n in Counter(marks).values())
        s=0
        aa,bb,cc=(i*w//10 for i in marks)
        for u in range(aa+1,aa+w+1):
            for v in range(bb+1,bb+w+1):
                for t in range(cc+1,cc+w+1):
                    h=d*w//10-t-u-v
                    if h<=22*w:continue
                    assert h<=33*w
                    s+=(scaleY*400*w*(h-22*w))//(t*u*v*h*h)
        gain+=F(g*s,den*B*scaleY)
    print('Triple lower multiplier',float(gain))
    return gain

def finish(base,data,old):
    extra,mass=reverse()
    gain=triple_lower()
    cost=costs(base,data,old)
    u=cost()
    semis=weighted=0
    for i in data:
        delta=max(0,u-cost((i,)))
        r=i+5
        weighted+=delta*F(10,1000-i)
        if i>=275:
            l=max(276,i)
            semis+=delta*F(1000*(r-l),r*(1000-r))
    triples=bal.triple_saving(cost)
    print('Main cost without and with triple subtraction',float(u),float(u-gain))
    print('Two and three product saving, weighted saving',float(semis),float(triples),float(weighted))
    rough=(u-gain)*F('1.032414')-semis-triples+extra
    row=2*bal.logbounds(F(2))[1]*(u-gain)-weighted+mass*F('3.46723')+F('.21')*extra
    print('Restoration, semiprimes',float(rough),float(row))
    assert u<F('3.07511049') and gain>F('.00214110')
    assert semis>F('.01121812') and triples>F('.00195314') and weighted>F('.02011947')
    assert extra<F('.12740811') and mass<F('.03899390')
    upper=F('3.07511049')-F('.00214110')
    assert rough<upper*F('1.032414')-F('.01121812')-F('.00195314')+F('.12740811')<F('3.28681347')
    assert row<upper*2*bal.logbounds(F(2))[1]-F('.02011947')+F('.03899390')*F('3.46723')+F('.21')*F('.12740811')<F('4.401878')
    low=F('1.17611')-2*bal.logbounds(F(3*276,2000-5*276))[1]
    assert low>F('.59752264')
    assert F('2.00190886')-F('.59752264')+F('3.28681347')<F('4.6912')

if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions.")
    finish(*bal.check(),bal.old_levels())
