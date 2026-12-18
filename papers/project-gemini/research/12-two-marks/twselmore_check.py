"""Supplementary checks for the weighted term with two marks."""
from fractions import Fraction as F
from pathlib import Path
import twpar_check as pg
import twmarks_check as mc

def savings():
    rows=Path('twselmore.raw').read_text().splitlines()
    assert len(rows)==55
    low=high=0
    def gain(ds): return max(0,F('3.0975287')-pg.two_cost(ds))
    for row,i in zip(rows,range(0,275,5)):
        n,b,*marks=map(int,row.split())
        assert n==i and len(marks)==17
        ds=dict(zip([0,*mc.bands],[b,*marks]))
        for j,d in ds.items():
            assert 600<=d<=624
            if d>600:assert pg.certify(i,j,d)
            elif j:ds[j]=0
        low+=gain(ds)*F(10,1000-i)
    data=pg.levels()
    for i,ds in data.items():
        l,r=max(276,i),i+5
        high+=gain(ds)*F(2*(r-l),1000-l)
        if i==275:low+=gain(ds)*F(2,725)
    return low,high

if __name__=='__main__':
    a,b=savings()
    print('Savings, low then high',float(a),float(b))
    from twsel_check import logbound
    pre=2*logbound(F(2))[1]*F('3.0975287')+F('.1349306')*F(3,10)*F('3.46723')+F('.21')*F('.131840')
    print('Double mark semiprime cost',float(pre),float(pre-a),float(pre-a-b))
    assert a>F('.0148363') and b>F('.0112905')
    assert pre-F('.0148363')-F('.0112905')<F('4.4360')
