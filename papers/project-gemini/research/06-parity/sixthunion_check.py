"""Run python3 sixthunion_check.py in the directory containing both C++ files."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp
def check(out):
    pts={int(k):F(int(v),10**9) for k,v in map(str.split,out.strip().splitlines())}
    ans={160:pts[160]}
    for k in reversed(range(76,160)):
        ans[k]=(pts[k]+8*ans[min(k+2,160)])/9
    target=[14412575, 14368266, 14324699, 14281868, 14239740, 14198313, 14157553, 14117461, 14078002, 14039181, 14000961, 13963353, 13926316, 13889866, 13853961, 13818619, 13783797, 13749518, 13715735, 13682476, 13649692, 13617415, 13585592, 13554262, 13523366]
    for k in range(76,101):
        bound=-(-ans[k]*10**8//1)
        assert bound<=target[k-76]
        print(k, '0.%08d'%bound)
def main():
    with TemporaryDirectory() as tmp:
        def build(name):
            output=Path(tmp)/name
            sp.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=all',name+'.cpp','-o',output],check=True)
            return output
        arr=sp.check_output([build('sixthunion_pos')],text=True)
        inp='600\n'+arr
        out=sp.check_output([build('sixthunion_check')],input=inp,text=True)
        check(out)
if __name__=='__main__': main()
