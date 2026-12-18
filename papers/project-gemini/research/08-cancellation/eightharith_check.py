"""Rational certificate for grouped switching. Run without -O."""
from fractions import Fraction as F
S=10**10
Q=10000
theta=F(62499,100000)
def down(v):return int(v*S)
def levels(d,h):
    z=theta/3-d
    assert z>F(1,5) and 0<h<3*d and z+h<F(1,4)
    x=3*d/z
    excess=(x*x/2-x**3/3+5*x**4/24)/theta
    low=F(0)
    for j in range(50):
        a,b=j*h/50,(j+1)*h/50
        assert z+b<theta/2
        def prim(y):return y*y/(2*z)-y**3/(6*z*z)
        low+=(prim(3*d-a)-prim(3*d-b))/((z+b)*(theta-z-b))
    H,G=1-3*(z+h),1-3*z
    assert 0<G<2*z and H>z+h
    J=min(1-2*G,(2-2*G)/5)
    slices=[]
    def vol(x):return (x**3-3*max(0,x-h)**3+3*max(0,x-2*h)**3)/6
    for j in range(6):
        p,b=j*h/2,(j+1)*h/2
        T=min(1-G+p,(2+3*(G-b))/5)
        R=(vol(b)-vol(p))/(6*z*z*(z+p)*(G-b))
        slices.append((int((1-T)*S)+1,int(R*S)+1))
    f=low-excess-(2/theta-F(16,5))
    return int(H*Q),int(J*Q),tuple(slices),f
rows=[]
for D in [10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,83]:
    for w in [18,20,22,24,26,28]:
        H,J,slices,f=levels(F(D,Q),F(w*D,10*Q))
        assert f<F(1,100)
        if f>0: rows.append((H,J,slices,f))
print('rows',len(rows))
from functools import lru_cache
@lru_cache(None)
def choices(au,dmax):
    return [(down(f),slices) for H,J,slices,f in rows if au<=H and dmax<=J]
def best(au,dmax,B,M):
    ans=0
    for f,slices in choices(au,dmax):
        value=f*M//S
        if value<=ans:continue
        for D,R in slices:
            if B<=D:break
            value-=1+R*S//(B-D)
            if value<=ans:break
        else:ans=value
    return ans
def z2(y):
    # primitive of 16+256(.25-y)^2
    return 16*y+256*(y-F(1,4))**3/3
def run():
    J=40
    step=20
    cols=[[],[]]
    for j in range(J):
        v0=F(2*j,J)-1
        v1=F(2*(j+1),J)-1
        total=[0,0]
        for ti in range(0,1000,step):
            t0,t1=F(ti,Q),F(ti+step,Q)
            B0=(1-t1*(1+v1))/2
            B1=(1-t0*(1+v0))/2
            for ai in range(2600,3700,step):
                a0,a1=F(ai,Q),F(ai+step,Q)
                u0=F(1,2)-a1-t1*(1-v0)/2
                u1=F(1,2)-a0-t0*(1-v1)/2
                if u0<t1:continue
                au=ai+step
                dmax=Q-ai-int(B0*Q)
                mu=(a1-a0)*(t1*t1-t0*t0)/2/(a1*u1)
                mt=down(mu)
                B=down(B0)
                cost=best(au,dmax,B,down(1/B1))
                total[0]+=cost*mt
                if ti+step>700 or ai<2850 or u0<F(1,10):continue
                y0=F(1,2)-a1-t1
                y1=F(1,2)-a0
                M=max(0,z2(y0)-z2(F(1,10)))+max(0,z2(B0/2)-z2(y1))
                cost=best(au,dmax,B,down(M))
                total[1]+=cost*mt
        for k in [0,1]:cols[k].append(F(total[k],S*S*(1+k)))
    for v,L,c in zip(cols,[23572,4849],[21230,3350]):
        print(' '.join(['%.2f'%(f*10**9) for f in v]))
        assert all(w*10**9 >= L-c*(F(2*j,J)-1) for j,w in enumerate(v))
        print('Certified intercept and slope in units of 10^(-9):',L,-c)
    assert 2*(1-2*sum(F(1,3)**j/j for j in range(1,11,2)))<F('.614')
    assert (23572+4849)*F(1,10**9)/(2*F('.614'))>F('.000023')
    assert 5 > (1+F(11,2)/94)**6
    assert F(2*10**8)*F(8,33)**50/(1-F(8,33))<F(1,10**22)
if __name__=='__main__':run()
