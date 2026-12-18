"""Rational bounds for tenthmodel.tex, Python 3 without -O."""
from fractions import Fraction as F
from math import factorial
A,B,C=map(F,('.26','.272','.36'))
D=10**20
def logs(t):
    # 0 <= (t-1)/(t+1) <= 1/2
    z=(t-1)/(t+1)
    assert 0<=z<=F(1,2)
    s=2*sum(z**i/i for i in range(1,63,2))
    return s,s+2*z**63/(63*(1-z*z))
def up(a): return F(-(-D*a//1),D)
def down(a): return F((D*a)//1,D)
def integral(a,b,f,n=2000):
    # Interval bounds on each subinterval
    h=(b-a)/n
    l=u=0
    for i in range(n):
        x,y=f(a+i*h,a+(i+1)*h)
        l+=down(x)
        u+=up(y)
    return h*l,h*u
def inv(t): return 1/(t*(1-t))
def deficit(a):
    def fn(x,y):
        return (logs((1-2*y)/y)[0]*inv(y),logs((1-2*x)/x)[1]*inv(x))
    lo,hi=integral(a,F(1,3),fn)
    l,u=logs((1-a)/a)
    return 1-u+lo,1-l+hi
def kernel(x,y):
    return (1-logs((1-x-B)/B)[1])*inv(y),(1-logs((1-y-B)/B)[0])*inv(x)
da,db=deficit(A),deficit(B)
lo,hi=integral(B,C,kernel)
assert da[0]>F('.065') and db[1]<F('.094')
assert F('.39')<db[0]/hi<=db[1]/lo<F('.40')
print('D(.26), D(.272), c:',*(float(x) for x in (da[0],db[0],db[0]/hi,db[1]/lo)))
assert 1-logs((1-2*A)/A)[1]>F('.386')
assert 1-logs((1-2*B)/B)[0]<F('.484')
k0,k1=(1-B)/F('.484'),(1-A)/F('.386')
p=F('.74')
# min of v(1-v-a) over the two regions occurs at left endpoint with a=B
assert k0*(F('.39')*(C-B)/(C*(1-A-C))-p*(B-A)/(A*(1-A-B)))>1-p
assert k1*F('.40')*(C-B)/(B*(1-2*B))<1
assert k1*(B-A)/(A*(1-A-B))<F('.2')
assert F('.9')*3*p<2 and F('.9')*3*F('.4')<F('1.1')
assert 2*logs((1-B)/B)[0]-F('.9')*p*(B-A)*inv(A)>F('1.92')
assert F('.9')*p*(B-A)*inv(A)*logs((1-2*A)/A)[1]<F('.026')
assert 1-2*F('.026')/F('1.92')>F('.97')
assert 2*logs((1-A)/A)[1]+F('.094')<F('2.2')
assert logs((1-B-C)/B)[0]>F('.30')
assert -F('.065')+F('.1')*F('2.2')-F('.9')*F('.39')*(C-B)*inv(C)*F('1.30')<0
assert F(1,1)/(1-2*C)<sum(F('1.30')**i/factorial(i) for i in range(10))
assert F('1.30')+F(22,7)<F('4.5')
assert 8*F('4.5')**101/factorial(101)<F(1,10**90)
print('Profile, contraction, parity and marked tail checks passed.')
# 4 sinh(2*pi)/pi < 350 via pi in (3.14,22/7).
x=F(44,7)
assert 2*(sum(x**i/factorial(i) for i in range(31))+
          x**31/factorial(31)/(1-x/32)) < 350*F('3.14')
assert F(350,2**101)*F(4,3) < F(2,10**28)
