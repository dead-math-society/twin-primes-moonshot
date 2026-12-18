"""An upper and lower bound on the full-level semiprime cost.
The initial floating-point search only proposes positive integers.
All inequalities that certify the result are checked exactly.
"""
from fractions import Fraction as F
from math import sqrt

def propose(n):
    # Midpoint updates on a coarse mesh to approximate the switching rule.
    t=8000
    g=[1.0]*t
    for it in range(30):
        L=[0.0]
        for j,f in enumerate(g):
            L.append(L[-1]+(j+.5)*f/t**2)
        R=[0.0]
        for j,f in enumerate(reversed(g)):
            R.append(R[-1]+(j+.5)*f/t**2)
        K=[(i*L[t-i]+(t-i)*R[i])/t for i in range(t+1)]
        def sample(x):
            z=t*x
            j=min(int(z),t-1)
            k=K[j]+(z-j)*(K[j+1]-K[j])
            a=(sqrt(x)/.990000664-x+k)/(x*(1-x))
            if x>2/3:a=min(a,(x-k)/(x*(.75*x-.5)))
            return a
        g=[sample((i+.5)/t) for i in range(t)]
    h=2*n*n
    x=[i*i for i in range(n+1)]
    x+=[h-i*i for i in reversed(range(n))]
    b=[round(sample((l+r)/(2*h))*10**12) for l,r in zip(x,x[1:])]
    return b

def log2bounds():
    z=F(1,3)
    low=2*sum(z**j/j for j in range(1,31,2))
    return low,low+2*z**31/(31*(1-z*z))

def test(n):
    b=propose(n)
    assert len(b)==2*n and all(isinstance(t,int) and t>0 for t in b)
    h=2*n*n
    x=[i*i for i in range(n+1)]
    x+=[h-i*i for i in reversed(range(n))]
    Q=sum((r*r-l*l)*f for l,r,f in zip(x,x[1:],b))
    # Normalized function has value 2*h*h*f/Q. R(v)=v(1-v)f(v)+Jf(v).
    # On each cell [l/h,r/h], Jf(l/h)=j/Q with j a running integer.
    j=z=low=extra=energy=0
    A=990000664
    B=10**9
    P=10**20
    for i,f in enumerate(b):
        l,r=x[i],x[i+1]
        d=r-l
        g=b[-1-i]
        k=j+2*d*z+d*d*g
        # Lower bound for integral of min(v f/R,2/(1-v/2)).
        low+=min(2*P*r*h*f//(2*r*(h-l)*f+k),4*P*h//(2*h-l))*d
        # Upper integral of the switched excess.
        if l==0:
            extra+=d*((2*h*P+2*h-r-1)//(2*h-r))
        else:
            u=2*l*(h-r)*f+j
            s=l*h*Q*Q*B*B
            w=2*h*P*max(0,s-h*h*u*u*A*A)
            extra+=d*((w+s*(2*h-r)-1)//(s*(2*h-r)))
        # Exact energy by Simpson's rule. Integral equals energy*h/(3Q^2).
        e0=2*l*(h-l)*f+j
        e1=2*r*(h-r)*f+k
        e4=2*(l+r)*(2*h-l-r)*f+4*j+4*d*z+d*d*g
        energy+=d*f*(e0+e1+e4)
        j=k
        z+=d*g
    assert j==Q
    m,M=log2bounds()
    lo=F(low,P*h)/M
    hi=(F(A*A*h*energy,3*Q*Q*B*B)+2*F(extra,P*h))/m
    print("n, price ratio bracket",n,float(lo),float(hi))
    return lo,hi

if __name__=="__main__":
    if not __debug__:raise SystemExit('Enable assertions')
    lo,hi=test(500000)
    assert F("2.0046050")<lo<=hi<F("2.0046274")
