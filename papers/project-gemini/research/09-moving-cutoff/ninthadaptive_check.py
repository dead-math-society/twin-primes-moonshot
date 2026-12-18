"""Check uniform parity tests with outward rational estimates."""
from fractions import Fraction as F
from ninthparity_check import rough_start, logs, ceil_ratio, SCALE

M=84000
def c_grid():
    total=0
    values={}
    for i in range(M//3,M//4-1,-1):
        for j in range(i,(M-i)//2+1):
            h=max(3*M, min(5*(M-j-1),2*M+3*j),
                  min(5*(i+j),2*M+3*(M-i-j-2)))
            total+=ceil_ratio(10*M*M*SCALE,i*j*(M-i-j-2)*h)
        values[i]=F(total,SCALE)
    return values

def main():
    C=c_grid()
    A0=rough_start()
    def idx(a):
        i=F(a)*M
        assert i.denominator==1
        return int(i)
    def R(i):
        return A0-2*logs(F(3*i,2*M-5*i))[1]
    for a in ['.25','.26','.265','.267','.268','.272','2/7']:
        i=idx(a)
        print(a,float(R(i)),float(C[i]),float(R(i)-2*C[i]),flush=True)
    assert R(idx('.26'))-2*C[idx('.26')]>F('.1633')
    assert R(idx('2/7'))-2*C[idx('2/7')]>F('.0061')
    assert R(idx('2/7'))-C[idx('2/7')]>F('.1583')
    assert F('.1583')-F(49,3)*(F('.294')-F(2,7))>F('.0229')
    assert R(idx('.272'))>F('.635')
    for l,r,c,dmin in [('.26','.272','.15','.02736'),('.265','.268','.16','.02664'),('.266','.2675','.161','.02636')]:
        d,i=min(((1-F(c))*R(i+1)-2*C[i],i) for i in range(idx(l),idx(r)))
        print(l,r,c,float(d),i,flush=True)
        assert d>F(dmin)
if __name__=='__main__':
    main()
