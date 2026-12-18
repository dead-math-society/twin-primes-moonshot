"""Rational upper bounds for a marked roughness sieve."""
from fractions import Fraction as F
from math import factorial
def logpos(x):
    y=(x-1)/(x+1)
    assert 0 <= y <= F(1,3)
    t=y*y
    acc=F(0)
    for i in reversed(range(11)):
        acc=F(2,2*i+1)+t*acc
    return y*acc
def lower(z,u,steps=20000):
    # Integrate log(v/z-1)/(tv) from z to u
    total=0
    for i in range(int(z*steps),int(u*steps)):
        lo,hi=F(i,steps),F(i+1,steps)
        def level(t):
            return max(F(3,5) if t<=F(1,5) else 0,min((1+t)/2,1-3*t/2)) - t
        vl,vh=level(lo),level(hi)
        assert 2*z <= vh <= vl <= 3*z
        total+=int(10**14*logpos(vh/z-1)/(hi*vl))
    return F(total,steps*10**14)
def upper(z,steps=20000):
    y=F(3,5)/z-3
    assert 0 <= y <=1
    total=0
    for i in range(steps):
        a,b=y*i/steps,y*(i+1)/steps
        # remaining atanh terms bounded by 2*(1/3)^23/(1-1/9) < 1e-10
        val=(logpos(1+b)+F(1,10**10))/(2+a)
        total+=1+int(10**14*val)
    return F(10,3)*(1+y*F(total,10**14*steps))
def switch(z,u,M=20000,phase=False):
    Z,U=int(z*M),int(u*M)
    assert z*M==Z and u*M==U
    scale,bits=10**10,192
    def poly(start,stop):
        c=[(scale+i-1)//i for i in range(start,stop)]
        assert sum(c)**5 < 2**bits
        return int.from_bytes(b''.join(x.to_bytes(bits//8,'little') for x in c),'little')
    Aend=267*M//1000 if phase else U
    A,B=poly(Z,Aend),poly(U,M-3*Z+1)
    def box(j,k,lo,hi):
        if j*Z+k*U>=hi:return 0
        n=j+k
        a,b=max(0,lo-n+1-j*Z-k*U),hi-j*Z-k*U
        prod=A**j * B**k
        if b<=a:return 0
        arr=((prod>>(bits*a))%(1<<(bits*(b-a)))).to_bytes((b-a)*bits//8,'little')
        return F(sum(int.from_bytes(arr[i:i+bits//8],'little') for i in range(0,len(arr),bits//8)), scale**n)
    v=0
    for r in ([4] if phase else range(4,7)):
        for j in ([2] if phase else range(3,r+1)):
            k=r-j
            if j*Z+k*U>=M:continue
            p=j*box(j-1,k,M-Aend,M-Z)
            if k:p+=k*box(j,k-1,0,M-U)
            v+=F(10,3)*(1 if phase else F(j-2,2))*p/factorial(j)/factorial(k)
    return v
if __name__=='__main__':
    z,u=F('.155'),F('.26')
    top=upper(z)
    loss=lower(z,u)
    extra=switch(z,u)
    assert top<F('3.72739') and loss>F('.59439') and extra<F('.11288')
    assert top-loss+extra<F('3.24588')
    print('Upper sieve, marked subtraction, correction, total',
          *(float(v) for v in (top,loss,extra,top-loss+extra)))
    z,a,b=F('.185'),F('.265'),F('.267')
    error=switch(z,a,10000,True)
    assert error*F(7,10)<F('.02634')
    loghi=lambda x:logpos(x)+F(1,10**10)
    assert logpos(a/z)/(b*(1-2*z))*(1+(a-z)/(1-2*b))>F('2.50')
    assert 1/(a*(1-a))-F(27,2)*(1-3*b)<F('2.45')
    m=loghi((1-b)/(2*b))+loghi(F(2))-1-F(9,4)*(1-3*b)**2
    l,h=logpos(b/z),loghi(b/z)
    trip=h*h/(2*(1-2*z))+((b-z)*h-z*l*l)/((1-2*z)*(1-2*b))
    quad=(4*b-1)**3/(144*z**4)
    assert m+trip+quad<F('.04716')
    assert F('.02634')+F('.04716')+F('.0463') < F('.16')*F('.7492')
    print('Phase correction and integer upper estimate', float(error*F(7,10)),float(m+trip+quad))
