"""Checks for ninthfirst.tex. Run Python 3 without -O.
Use --reuse to trust the archived support profile and signed position value.
"""
import sys
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
old=here if (here/'eighthunion_check.cpp').exists() else here.parent/'08-cancellation'
sys.path.insert(0,str(old))
import seventhwalk
from fractions import Fraction as R
from math import isqrt, factorial, comb
Q=1<<96
def up(n,d): return (n+d-1)//d
def decay(p,q,upper):
    a=q<<20
    y=up(Q*a,a+p) if upper else max(0,Q*(a-p)//a)
    for i in range(20): y=up(y*y,Q) if upper else y*y//Q
    return y
def root(a,b):
    return isqrt(a*Q*Q//b)
Vcoef=[R(z) for z in ('15.38','6.49','4.99','4.34','4.02','3.83')]
def moment(m=4):
    N=64
    A=N//8; B=16*N
    J=[]; H=[]
    for i in range(2*N):
        x,y=R(i,N),R(i+1,N)
        j=2*x*x-x**4/3+4*x**6/135-x**8/630
        U=1-x*x/3+2*y**4/45
        H.append(-(-4*(root(i+1,N)+1)*U*min(4*y,R(44,7))//1))
        J.append(j*Q//1)
    out={n:0 for n in range(m,10)}
    for k in range(A,B):
        d=decay(k,N,True)
        el=decay(k+1,N,False)
        w0=root(Q-d,d)
        w1=root(Q-el,el)+1
        weight=up(decay(7*k,4*N,True)*Q**3,(Q-d)**3)
        gain=0
        for i in range(2*N):
            gain=max(gain,decay(2*i*Q,N*w0,False)*J[i]//Q)
            R0=up(Q*(k+1),N)-gain
            assert R0>0
            val=H[i]*weight*decay(2*i*Q,N*w1,True)
            for n in out:
                out[n]+=val*R0**(n-1)
    for n,t in out.items():
        gamma=R(7,4)**n/factorial(n-1)
        small=sum(R(comb(3,i),n-i)*R(A,N)**(n-i) for i in range(4))*gamma
        large=R(17,16)**3*sum(R(28)**i/factorial(i) for i in range(n))*R(decay(28,1,True),Q)
        middle=R(t,N**2*Q**(n+2))*gamma
        tail=R(1,8)*(R(36,10)+R('3.33')*R(51,50)**(n-1)*gamma)
        U=4*R('1.41422')/R('3.14159')*((small+large)*R('14.598')+middle)+tail
        print('V',n,float(U))
        assert U<Vcoef[n-4]
moment()
# 4 E_1(1) <= 2/e (1+1/e), and exp(1.96)/2 < 3.6
assert 2*R(100,271)*(1+R(100,271)) < R(51,50)
assert sum(R(1,factorial(i)) for i in range(8))>R('2.71')
assert R(decay(196,100,False),Q)*R('7.2')>1
assert R(3,1)**2 < 128*R('.26517')**2
assert (3*R(3,14))**2 < 128*R('.05683')**2
assert R('.33')*(1-R('.354'))>R('.25')-R('.11')*R('.354')
assert 8*R('.354')**2 > 1
assert R(5,16)*R(35,48)**7<R('.05')
h=seventhwalk.moments(True)
l=seventhwalk.moments(False)
def V(m):
    return R('1.2')*R(3,7)**m*(Vcoef[m-4] if m<10 else R('16.14'))
E=C=0
for m in range(4,64):
    delta=R(h[99-m]-l[100-m],seventhwalk.Q)
    extra=sum(R('.05683')*R('.26517')**(i-1)*R(m*(m+1),(m-i)*(m-i+1))*V(m-i)
               for i in range(1,m-3))
    E+=4*delta*(R('.11')*V(m)+R('.33')*extra)
    C+=R('1.55')*R('1.976832')*delta*R(3,5)**m
assert E<R('.00049018') and C<R('.00100367')
F=206126265693
B=R('1.976832')*R(F,2**40)+R('.00049018')+R('.00100367')+R('.0000005')+R(1,10**20)
print('Energy',float(B))
assert B<R('.372093')
profile=(here/'ninthfirst.raw').read_text()
patch=r"""
        if(s==90) {
            constexpr int res=128;
            static_assert(N%res==0);
            I peak=0;
            for(int i=0;i<=K;++i) {
                I n=N+i%N,b=N<<(J-i/N);
                peak=max(peak,divu(Z(U[i])*(root(n,b)+1),S));
                if(i%(N/res)==0)cout<<i/(N/res)<<" "<<peak<<'\n';
            }
            cerr<<"U90 "<<U[K]<<endl;
            return 0;
        }
"""
with TemporaryDirectory() as tmp:
    def build(source):
        exe=Path(tmp)/source.stem
        sp.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow',
                '-fno-sanitize-recover=all',source,'-o',exe],check=True)
        return exe
    if '--reuse' not in sys.argv:
        vals=sp.check_output([build(old/'sixthoptimal_check.cpp')],text=True)
        assert dict(map(int,s.split()) for s in vals.splitlines())[96]<=F
        prefix=sp.check_output([build(old/'eighthunion_pos.cpp')],
                input=(old/'eighthrank2.txt').read_text(),text=True)
        src=(old/'eighthunion_check.cpp').read_text()
        mark='        if(s>=76)cout'
        assert src.count(mark)==1
        ext=Path(tmp)/'extended.cpp'
        ext.write_text(src.replace(mark,patch+mark))
        parsed=sp.check_output([build(ext)],input=prefix,text=True)
        assert '\n'.join(parsed.splitlines()[-3073:]).split()==profile.split()
    vals=sp.check_output([build(here/'ninthfirst.cpp')],text=True,input=profile)
    print('Profile and saving',vals)
    peak,saving=map(int,vals.split())
assert peak==125108572
pi=R('3.14159')
assert 9*pi/16 > R('1.3293')**2
A=(R('.384977')*peak-R('1.3293')*saving/1024)/10**9
print('Support',float(A),'coefficient',float(8*A*B/pi)**.5)
assert saving>=1009661554 and A<R('.046853237')
assert 8*R('.046853237')*R('.372093')/pi<R('.210701')**2
