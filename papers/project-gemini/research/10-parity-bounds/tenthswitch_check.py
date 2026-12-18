"""Run the C++ interval certificate, then check the inequalities with rationals."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile

K=336000

def log_up(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    return 2*(sum(z**i/i for i in range(1,21,2))+z**21/(21*(1-z*z)))

def idx(a):
    x=F(a)*K
    assert x.denominator==1
    return int(x)

def R(i):
    return F('1.14074')-2*log_up(F(3*i,2*K-5*i))

def check(output):
    rows=dict(tuple(map(int,line.split())) for line in output.splitlines())
    C={i:F(rows[i],10**17) for i in range(K//4,K//3+1)}
    for a in ['.25','.26','.265','.266','.267','.268','.272','.281','2/7']:
        i=idx(a)
        print(a,'C',float(C[i]),'R−2C',float(R(i)-2*C[i]))
    for a,c in [('.25','.48136'),('.26','.36828'),('.267','.29899'),
                ('.281','.18398'),('2/7','.15188')]:
        assert C[idx(a)]<F(c)
    assert R(idx('.26'))-2*C[idx('.26')]>F('.18777')
    surplus=min(R(i+1)-2*C[i] for i in range(idx(".265"),idx(".267")))
    print("combined phase surplus",float(surplus))
    assert surplus > F(".1705")
    for l,r,c in [('.26','.274','.174'),('.265','.268','.1855'),
                  ('.267','.269','.187'),('.2675','.2685','.1877')]:
        d=min((1-F(c))*R(i+1)-2*C[i] for i in range(idx(l),idx(r)))
        print(l,r,c,float(d))
        assert d>F('.02636')
        if c=='.1855':
            assert d>F('.02661')
            assert d-2*(F('2.00190886')-F('1.989'))>F('.00079')
    def semis(a):
        value=R(idx('.281'))-C[idx('.281')]
        for j in range(281,298):
            v=F(j,1000)
            u=min(F(j+1,1000),F(a))
            if u>v:
                value-=F(2000,rows[j])*log_up(u*(1-v)/(v*(1-u)))
        return value
    print("semiprime levels",[rows[i] for i in range(281,298)])
    for a in ['2/7','.297','.29705','.2971','.29715','.2972']:
        print(a,float(semis(a)))
    x=semis('2/7')
    y=C[idx('2/7')]
    print('2/7 surplus',float(x-y),float((x-y-F('.02636'))/(x+y)))
    assert x>F('.18356')
    assert (1-F('.0158'))*x-(1+F('.0158'))*y>F('.02636')
    assert x-y>F('.03169')
    assert semis('.29715')>F('.00010')

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'cert'
        subprocess.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',here/'tenthswitch_check.cpp','-o',exe],check=True)
        with open(here/'tenthswitch.raw') as tab:
            output=subprocess.check_output([exe],stdin=tab,text=True)
    check(output)
