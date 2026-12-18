"""Run python3 seventhunion_check.py in the directory containing both C++ files."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp
def check(out,alpha):
    pts={int(k):F(int(v),10**9) for k,v in map(str.split,out.strip().splitlines())}
    ans={160:pts[160]}
    for k in reversed(range(76,160)):
        ans[k]=(pts[k]+8*ans[min(k+2,160)])/9
    target={1:[12667942, 12629412, 12591522, 12554267, 12517618, 12481573, 12446104, 12411212, 12376865, 12343070, 12309795, 12277047, 12244794, 12213047, 12181773, 12150985, 12120647, 12090779, 12061341, 12032356, 12003783, 11975649, 11947909, 11920597, 11893661], 0:[13857048, 13814264, 13772198, 13730844, 13690169, 13650173, 13610821, 13572115, 13534021, 13496544, 13459649, 13423344, 13387592, 13352407, 13317748, 13283634, 13250023, 13216936, 13184329, 13152228, 13120586, 13089434, 13058721, 13028483, 12998666]}.get(alpha)
    assert target is not None
    for k in range(76,101):
        bound=-(-ans[k]*10**8//1)
        if target is not None: assert bound<=target[k-76]
        print(k, '0.%08d'%bound)
def main():
    with TemporaryDirectory() as tmp:
        def build(name):
            output=Path(tmp)/name
            sp.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=all',name+'.cpp','-o',output],check=True)
            return output
        import sys
        pos,maincalc=build('seventhunion_pos'),build('seventhunion_check')
        for alpha in ([int(x) for x in sys.argv[1:]] or [1,0]):
            assert alpha in [0,1]
            print('Profile',alpha,flush=True)
            inp=sp.check_output([pos,str(alpha)],text=True)
            out=sp.check_output([maincalc],input=inp,text=True)
            check(out,alpha)
if __name__=='__main__': main()
