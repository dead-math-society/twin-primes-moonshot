// Positive interval upper bounds for the seven-step transfer of the positional residual for sixthunion.tex
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
using I = long long;
using Z = __int128;
constexpr I C=100000000;
#ifndef GRID
#define GRID 600
#endif
constexpr int n=GRID;
static_assert(n%2==0 && n<=2000);
I up(Z a,Z b){assert(a>=0 && b>0); return (a+b-1)/b;}
I root_up(I a,I b){
    I lo=0,hi=2*C;
    while(lo+1<hi){
        I mid=(lo+hi)/2;
        if(Z(mid)*mid*b>=Z(C)*C*a) hi=mid; else lo=mid;
    }
    return hi;
}
I h[n][n],g[n][n],mat[n][n];
int main(){
    for(int i=0;i<n;++i)for(int l=0;l<n;++l)
        h[i][l]=up(Z(C)*n*n,Z(n+l)*(n+l))-C/4;
    const I rt=root_up(2,1);
    for(int step=1;step<=7;step++){
        I sum=0;
        for(int l=0;l<n;++l)sum+=h[n-1][l];
        cout<<up(sum,n)<<"\n";
        if(step>1)for(int i=0;i<n;++i){
            I bot=h[i][0];
            for(int l=0;l<n;l++){
                bot=min(bot,h[i][l]);
                cout<<bot<<"\n";
            }
        }
        for(int i=0;i<n;++i){
            const bool large=2*i>=n;
            const int a=large ? 2*i:n, b=large ? 2*(i+1):n;
            // n/b <= r <= n/a, w in [j/n,(j+1)/n].
            for(int j=0;j<n;++j){
                const int ilo=large ? j:2*i*j/n;
                const int ihi=large ? j:(2*(i+1)*(j+1)-1)/n;
                assert(0<=ilo && ilo<=ihi && ihi<n);
                for(int p=0;p<n;++p){
                    I hi=0;
                    for(int u=ilo;u<=ihi;++u)hi=max(hi,h[u][p]);
                    mat[j][p]=hi;
                }
            }
            for(int l=0;l<n;++l){
                I B=0;
                for(int j=0;j<n;++j){
                    I pairmax=0;
                    for(int side=0;side<2;++side){
                        const int top=side?n+l+1:n-l, bot=top-1;
                        // bounds on n*(1-r*w*(1 +/- t))
                        const int l0=n-((j+1)*top+a-1)/a, u0=n-j*bot/b;
                        const int p0=max(0,max(l0,-u0));
                        const int p1=max(u0,-l0)-1;
                        assert(p0<=p1 && p1<n);
                        I hi=0;
                        for(int p=p0;p<=p1;++p)hi=max(hi,mat[j][p]);
                        pairmax+=hi;
                    }
                    B+=(2*j+1)*pairmax;
                }
                assert(B>=0);
                I val=up(Z(3)*rt*B,Z(8)*C*n*n);
                if(large)val=up(Z(val)*n*n,a*a);
                assert(0<=val && val<=10*C);
                g[i][l]=val;
            }
        }
        for(int i=0;i<n;++i){
            const I pay=(step<7? *min_element(g[i],g[i]+n): *max_element(g[i],g[i]+n));
            cout<<pay<<"\n";
            if(step<7)for(int l=0;l<n;l++)h[i][l]=g[i][l]-pay;
        }
    }
}
