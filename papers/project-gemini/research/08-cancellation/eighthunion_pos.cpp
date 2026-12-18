#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
using I = long long;
using Z = __int128;
constexpr I C=100000000;
constexpr int n=600;
I up(Z a,Z b){assert(a>=0 && b>0); return (a+b-1)/b;}
I root_up(I a,I b){
    I lo=0,hi=2*C;
    while(lo+1<hi){
        I mid=(lo+hi)/2;
        if(Z(mid)*mid*b>=Z(C)*C*a) hi=mid; else lo=mid;
    }
    return hi;
}
I h[n][n],g[n][n],mat[n][n],pairs[n+1][n],w[n+1];
int main(){
    const I a=65,b=88,s1=75,s2=20;
    I table[20][20];
    for(auto& row:table)for(auto& elem:row){
        cin>>elem;
        assert(cin && 0<=elem && elem<=1000);
    }
    const I rt=root_up(2,1);
    cout<<n<<'\n';
    for(int j=0;j<=n;j++){
        w[j]=C*n*n/((n+j)*(n+j));
        for(int k=0;k<n;k++){
            I D=2*n*n, a=D+abs(D-(2*k+1)*(n+j)), b=D+abs(D-(2*k+1)*(n-j));
            pairs[j][k]=up(Z(C)*D*D,a*a)+up(Z(C)*D*D,b*b);
        }
    }
    for(int i=0;i<n;i++){
        auto row=table[i/(n/20)]; I alpha=row[i/(n/20)];
        I q=(a*C/100+(b-a)*C*i*i/(100*n*n));
        I lam=(1000+alpha)*q/1000;
        assert(0<lam && lam<=2*C);
        I weights[n+1],den=100*n;
        for(int p=0;p<=n;p++)weights[p]=den+(s1+(s2-s1)*i/n)*(2*p-n);
        I kl[2*n+1],ku[2*n+1],mid[n],bar[n+1];
        for(int j=0;j<=2*n;j++){
            kl[j]=2*n*max(C,root_up(4*i,2*n+j)-1)/(2*n+j);
            ku[j]=up(2*n*max(C,root_up(4*(i+1),2*n+j)),2*n+j);
            if(j<n)mid[j]=up((2*j+1)*max(C,root_up((i+1)*(2*j+1),n*n)),2*n);
        }
        Z en=0;
        for(int j=0;j<=n;j++){
            Z lin=0,lp=0,hp=0;
            for(int k=0;k<=n;k++){
                if(k<n)lin+=pairs[j][k]*mid[k];
                I z=w[max(j,k)];
                lp+=Z(weights[k])*(kl[j+k]+kl[abs(j-k)])*z;
                hp+=Z(weights[k])*(ku[j+k]+ku[abs(j-k)])*(z+1);
            }
            I p=lp/(2*(n+1)*C*den);
            en+=Z(weights[j])*up(hp,2*(n+1)*C*den);
            I J=up(lin, C*n);
            bar[j]=up(Z(3)*rt*J,4*C)-Z(3)*(rt-1)*lam*i*p/(4*Z(C)*C*n);
        }
        I E=up(en,den*(n+1));
        // For each candidate slope choose the smallest certified intercept.
        I score=10*C, slope=0, intercept=0;
        for(I L=0;L<=C/5;L+=C/2000){
            I cost=0;
            for(int k=0;k<=i/(n/20);k++){
                I t=1000+row[k];
                I low=C*t*k*(n/20)/(1000*(i+1));
                I hi=i?min(t*C/1000,up(C*t*(k+1)*(n/20),1000*i)):t*C/1000;
                I dist=max<I>({0,low-lam+3*L,lam-3*L-hi});
                Z top=(6*Z(lam)*lam*E+(9*Z(L)*L-6*Z(L)*lam-Z(dist)*dist)*C)*1000;
                if(top>0)cost=max(cost,up(top,6*Z(C)*C*t));
            }
            I trial=cost+up(Z(L)*q,C);
            if(trial<score){score=trial;slope=L;intercept=cost;}
        }
        assert(score<10*C);
        I pen=up(Z(3)*rt*(i+1)*intercept,8*Z(C)*n);
        I adj=up(Z(3)*rt*(i+1)*slope,8*Z(C)*n);
        for(int j=0;j<n;j++)h[i][j]=max(bar[j],bar[j+1])+up(10*C,n*n)+adj;
        I b=*min_element(h[i],h[i]+n);
        assert(b>=0);
        cout<<b<<' '<<pen<<'\n';
        for(int j=0;j<n;j++)h[i][j]-=b;
    }

    for(int step=2;step<=7;step++){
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
