"""Upper bounds on the missed volume by multinomial counts. No sampling."""
from math import comb
from fractions import Fraction
def bounds(j, D=60):
    weights={(0,0):1}
    for r in range(1,D//2):
        new={}
        for (n,s),mass in weights.items():
            for h in range(j-n+1):
                score=(n+h)*(D-r)-s-h*r
                if score>7*D+2*r-min(r,D-2*r):break
                key=n+h,s+r*h
                new[key]=new.get(key,0)+mass*comb(j-n,h)
        weights=new
    return Fraction(sum(mass*(D-r)**(j-n) for (n,s),mass in weights.items()),D**j)
if __name__=="__main__":
    values={
        25: ("0.01231","3.46921"),
        48: ("0.66839","1.82901"),
        64: ("0.96667","1.08332"),
        80: ("0.99881","1.00297"),
        100: ("0.99999370","1.00001574"),
        120: ("0.9999999861","1.0000000346"),
    }
    for k,(low,high) in values.items():
        b=bounds(k-1)
        assert Fraction(low)<=1-b<=1+Fraction(5,2)*b<=Fraction(high)
        print(k,float(b),float(1-b),float(1+Fraction(5,2)*b),flush=True)
