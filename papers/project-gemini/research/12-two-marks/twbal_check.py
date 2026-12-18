"""Uniform modulus groupings and independent levels for each pair of marks."""
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from fractions import Fraction as F
import twmarks_check as mc

def check():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'levels'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
            '-fno-sanitize-recover=all','twbal_check.cpp','-o',str(exe)],check=True)
        with open('twbal.raw') as f:
            subprocess.run([str(exe)],stdin=f,check=True)
    data={k:{} for k in range(0,400,5)}
    base={}
    for line in Path('twbal.raw').read_text().splitlines():
        i,j,row=line.split()
        key=110,int(i),int(j)
        assert key not in base and len(row)==81
        ds=[0 if c=='A' else 600+ord(c)-65 for c in row]
        assert all(d==0 or 601<=d<=624 for d in ds)
        base[key]=ds[0]
        for k,d in zip(data,ds[1:]):
            data[k][key]=max(base[key],d)
    return base,data

@lru_cache(None)
def cell(i,j,d,M=3000):
    """Signed cost in units of 1/(8*BASE*W)."""
    top,bot=mc.tables()
    Q=mc.Q
    assert M%3000==0
    neg=0
    c=mc.single[j//10]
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
        return -8*c*neg
    w=mc.pair(i//10,j//10)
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
            if i and not mc.pair(i//10,j//10):continue
            key=110,i,j
            choices[None].append((i,j,base.get(key,0)))
            for k,tab in data.items():
                d=max(tab.get(key,0),old[k][j//10])
                choices[k].append((i,j,d))

    @lru_cache(None)
    def cost(indices=()):
        d=max((old[k][0] for k in indices),default=600)
        init=sum(w*mc.initial(b,d) for b,w in mc.weights.items())/mc.BASE
        if not indices: terms=choices[None]
        else:
            terms=(max(group) for group in zip(*(choices[k] for k in indices)))
        return init+F(sum(cell(*t) for t in terms),8*mc.BASE*mc.W)
    return cost

def triple_saving(cost):
    z=0
    R=10**14
    for i in range(276,334):
        for j in range(i,(1000-i)//2+1):
            for k in [998-i-j,999-i-j]:
                if k<j:continue
                indices=tuple(sorted({q//5*5 for q in (i,j,k) if q<400}))
                gain=max(0,cost()-cost(indices))
                mul=6 if i==k else 2 if i==j or j==k else 1
                z+=(500*gain*R)//((i+1)*(j+1)*(k+1)*mul)
    return F(z,R)

def logbounds(x):
    assert 1<=x<=2
    y=(x-1)/(x+1)
    l=2*sum(y**j/j for j in range(1,29,2))
    return l,l+2*y**29/(29*(1-y*y))


def old_levels():
    import twpar_check as par
    old=par.levels()
    for line in Path("twselmore.raw").read_text().splitlines():
        i,b,*ds=map(int,line.split())
        assert 0<=i<275 and i%5==0 and len(ds)==17 and i not in old
        row=dict(zip([0,*mc.bands],[b,*ds]))
        for j,d in row.items():
            assert 600<=d<625
            if d>600:assert par.certify(i,j,d)
            elif j:row[j]=0
        old[i]=row
    assert len(old)==80
    return old

def combine():
    base,data=check()
    old=old_levels()
    cost=costs(base,data,old)
    u=cost()
    print("Common multiplier",float(u),flush=True)
    semis=weighted=0
    for i in data:
        gain=max(0,u-cost((i,)))
        r=i+5
        weighted+=gain*F(10,1000-i)
        if i>=275:
            l=max(276,i)
            semis+=gain*F(1000*(r-l),r*(1000-r))
    triples=triple_saving(cost)
    print("Unweighted savings, weighted saving",float(semis),float(triples),float(weighted))
    low=F("1.17611")-2*logbounds(F(3*276,2000-5*276))[1]
    rough=u*F("1.032414")-semis-triples+F(".131840")
    total=F("2.00190886")-low+rough
    row=2*logbounds(F(2))[1]*u-weighted+F(".1349306")*F(3,10)*F("3.46723")+F(".21")*F(".131840")
    print("Lower, rough composites, full direct bound, semiprimes",float(low),float(rough),float(total),float(row))
    assert u<F('3.075930') and low>F('.597522')
    assert semis>F('.012070') and triples>F('.002091') and weighted>F('.020873')
    cap=F('3.075930')*F('1.032414')-F('.012070')-F('.002091')+F('.131840')
    assert rough<cap<F('3.293313')
    assert total<F('2.00190886')-F('.597522')+cap<F('4.6977')
    assert row<2*logbounds(F(2))[1]*F('3.075930')-F('.020873')+F('.1349306')*F(3,10)*F('3.46723')+F('.21')*F('.131840')<F('4.41131')

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable assertions.")
    combine()
