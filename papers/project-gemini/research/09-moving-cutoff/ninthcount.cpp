// Upper bounds for the independent ratio calculation of ninthmain.tex.
#include <algorithm>
#include <iostream>
#include <string>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;
using I=int64_t; using B=__int128_t;
#ifndef GRID
#define GRID 2048
#endif
#ifndef LAYERS
#define LAYERS 192
#endif
constexpr I N=GRID, L=LAYERS, n=36,m=64;
constexpr I U=I(1)<<57, Z=N*N*N, Q=(N-1)*(N-1)*(N-1);
constexpr I G=6*N/L, cap=16*N,lim=8*N,H=32;
static_assert(N>=128 && N<=2048 && G>0);
I up(B a,B b){ assert(a>=0 && b>0);return (a+b-1)/b; }
I mul(I a,I b){return up(B(a)*b,U);}
struct Cell { I x[n+2]{}; };
vector<I> lo(cap+6),hi(cap+6),pl(cap+6),ph(cap+6);
void powers(){
    lo[0]=hi[0]=pl[0]=ph[0]=U;
    for(int i=1;i<=cap+5;i++){
        lo[i]=B(lo[i-1])*(N-1)/N; hi[i]=up(B(hi[i-1])*(N-1),N);
        pl[i]=B(pl[i-1])*Q/Z; ph[i]=up(B(ph[i-1])*Q,Z);
    }
}
int step,stop;
I down(I a,I b){assert(a>=0 && b>=0);return B(a)*b>>57;}
vector<vector<I>> sup(m+1),inf(m+1);
void survival(){
    int width=m*step+L*G;
    sup[0].assign(width+1,U);inf[0].assign(width+1,U);
    for(int k=1;k<=m;k++){
        width-=step;
        auto& a=sup[k];auto& b=inf[k];a.resize(width+1);b.resize(width+1);
        I l=0,h=0;
        for(int i=-step;i<=width;i++){
            h=up(B(Z-Q)*sup[k-1][i+step]+B(Q)*h,Z);
            l=(B(Z-Q)*inf[k-1][i+step]+B(Q)*l)/Z;
            if(i>=0){a[i]=h;b[i]=l;}
        }
    }
}
struct Interval {I l,h;};
I phi(I x){return up(B(up(B(U)*U,U+x))*U,U+x);}
I score(Interval z,Interval t,I y,bool high){
    I l=z.l+t.l,h=z.h+t.h;
    I k=max<I>({0,z.l-t.h,t.l-z.h}),j=max(z.h-t.l,t.h-z.l);
    if(high)return (l<=y?phi(l):0)+(k<=y?phi(k):0);
    return (h>=y?phi(max(y,l)):0)+(j>=y?phi(max(y,k)):0);
}
Interval absint(I x,I y){return {max<I>({0,x,-y}),max(y,-x)};}
I weight(int s,int b,int e,int idx,bool high){
    if(!idx)return 0;
    I y=high?min(U,U/H*idx+U/8192):max(I(0),U-U/H*idx-U/8192);
    Interval v={lo[2*e+2],hi[2*b]},q={lo[2*s+4],hi[2*s]};
    Interval a={U-q.h,U-q.l};
    Interval c=absint(U+q.l-2*v.h,U+q.h-2*v.l);
    I r=0;
    for(Interval z:{a,c,q,Interval{0,0},absint(a.l-y,a.h-y),absint(c.l-y,c.h-y),
                    Interval{a.l+y,a.h+y},Interval{c.l+y,c.h+y}}){
        Interval t={min(z.l,q.l),min(z.h,q.h)};
        r=max(r,up(score(a,t,y,high)+score(c,t,y,high),4));
    }
    I A=r;
    if(2*v.h>=U && 4*q.h>=U)
        A=max(A,high?up(B(y)*U,U+y):U/2-I(B(y)*U/(U+y)));
    if(2*v.l<=U && 2*q.h>=v.l){
        I R=min(U/2,v.h);
        if(high){
            I num=y-(U-2*R);
            if(num>=0)A=max(A,up(B(up(B(up(B(num)*U,U+y))*U,2*U-2*R))*U,2*R));
        }else{
            if(2*v.l>=U-y && v.l>0)
                A=max(A,up(B(U/2-I(B(y)*U/(U+y)))*U,2*v.l));
            else A=max(A,up(B(U)*U,4*(U-min(R,(U-y)/2))));
        }
    }
    return min(U,up(A+r,2));
}
struct Triple{I y[3]{};};
int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="--audit"){
        powers();
        while(2*hi[2*step]>=U)++step;
        survival();
        cout<<N<<" "<<step<<" "<<m<<"\n";
        for(int i=1;i<=m;i++)cout<<i<<" "<<inf[i][0]<<" "<<sup[i][0]<<"\n";
        return 0;
    }
    assert(argc==3);
    I den=atoll(argv[1]); bool high=atoi(argv[2])!=0;
    assert(den>=500 && den<=20000);
    powers();
    while(B(hi[2*stop])*den>=U)++stop;
    assert(stop<lim);
    while(2*hi[2*step]>=U)++step;
    assert(step<N/2);
    survival();
    vector<Cell> f(stop),g(stop);
    array<I,n+2> result{};
    vector<vector<I>> prior(lim+1);
    for(int idx=1;idx<=H;idx++){
        // threshold uses the near edge of the position bin
        I edge=high?H+idx-1:2*H-idx+1;
        vector<int> threshold(lim+n+1,cap*4);
        for(int j=0;j<stop;j++){
            auto counted=[&](int t){
                if(high)return B(mul(hi[2*j],U-lo[2*t+2]))*den*H>=B(edge)*U;
                return B(down(lo[2*j],U-hi[2*t]))*den*H>=B(edge)*U;
            };
            int l=-1,r=lim;
            if(!counted(r)){
                if(high)threshold[j]=lim;
                continue;
            }
            while(r>l+1){
                int mid=(l+r)/2;if(counted(mid))r=mid;else l=mid;
            }
            threshold[j]=r;
        }
        vector<Triple> init((lim+1)*(L+1));
        for(int s=0;s<=lim;s++){
            int cut=-1,r=s+1;
            while(r>cut+1){
                int mid=(cut+r)/2;
                if(mid+threshold[mid+(!high)]<=s)cut=mid;
                else r=mid;
            }
            I mass=up(B(up(B(ph[s])*(Z-Q),Z))*(Z-Q),Z);
            int t=0,b=0,end=-1;
            int block=0;
            I val=0;
            Triple acc;
            for(int l=1;l<=L+1;l++){
                int last=l==L+1?s:min<int>(s,step+l*G);
                while(t<=last){
                    if(t>end){
                        b=t;end=t;
                        if(s>4*N){
                            end=s;val=idx==1?U:0;
                        }else{
                            while(end<s && hi[2*b]-lo[2*end+4]<=U/256)++end;
                            if(idx==1)prior[s].push_back(0);
                            I& prev=prior[s].at(block++);
                            val=max<I>(0,weight(s,b,end,idx,high)-prev);
                            prev+=val;
                        }
                    }
                    int j=(t>=threshold[0])+(t<=cut);
                    int k=min(last,end);
                    if(t<threshold[0])k=min(k,threshold[0]-1);
                    if(t<=cut)k=min(k,cut);
                    acc.y[j]+=mul(val,mass*(k+1-t));t=k+1;
                }
                if(l==L+1 || s<=2*step+l*G)
                    init[(l-1)*(lim+1)+s]=acc;
            }
        }
        vector<vector<I>> ga(n+1),gb(n+1);
        for(int i=3;i<=n;i++){
            I a=0,b=0;
            for(int h=0;h<=i*step+L*G;h++){
                a=up(B(Z-Q)*sup[m-i][h]+B(Q)*a,Z);
                b=(B(Z-Q)*inf[m-i][h]+B(Q)*b)/Z;
                ga[i].push_back(a);gb[i].push_back(b);
            }
        }
        for(int l=1;l<=L+1;l++){
            bool free=l>L;
            I dy=free?hi[L*G]:hi[(l-1)*G]-lo[l*G];
            array<I,n+2> out{};
            int last=free?lim:min<I>(lim,2*step+l*G);
            for(int s=0;s<=last;s++){
                auto a=init[(l-1)*(lim+1)+s];
                for(int j=0;j<=2;j++){
                    if(s<stop)f[s].x[j]=a.y[j];
                    else out[j]+=mul(a.y[j],free?U:sup[m-2][2*step+l*G-s]);
                }
            }
            last=min(last,stop-1);
            for(int i=3;i<=n;i++){
                const int top=free?10*cap:i*step+l*G;
                const int end=min(stop-1,top);
                for(int s=0;s<=end;s++)
                    for(int j=0;j<=i;j++)g[s].x[j]=0;
                for(int s=0;s<=last;s++){
                    int t=threshold[s+(high?0:i-1)];
                    I left=0,right=0;
                    if(stop<=top){
                        int u=stop-s;
                        I all=mul(ph[u],free?U:ga[i][top-stop]);
                        if(t<=u)right=all;
                        else if(s+t>top || t>lim)left=all;
                        else {
                            left=all-down(pl[t],free?U:gb[i][top-s-t]);
                            right=mul(ph[t],free?U:ga[i][top-s-t]);
                        }
                    }
                    for(int j=0;j<i;j++){
                        I a=f[s].x[j];
                        if(!a)continue;
                        out[j]+=mul(a,left);
                        out[j+1]+=mul(a,right);
                        g[s].x[j]+=up(B(a)*(Z-Q),Z);
                        if(s+t<=end){
                            I b=B(a)*(Z-Q)/Z;
                            g[s+t].x[j]-=down(b,pl[t]);
                            g[s+t].x[j+1]+=mul(b+1,ph[t]);
                        }
                    }
                }
                for(int s=0;s<=end;s++)for(int j=0;j<=i;j++){
                    if(s)g[s].x[j]+=up(B(g[s-1].x[j])*Q,Z);
                    assert(g[s].x[j]>=0);
                }
                f.swap(g);last=end;
            }
            for(int s=0;s<=last;s++){
                I p=free?U:sup[m-n][n*step+l*G-s];
                for(int j=0;j<=n;j++)
                    out[high?n+1:j]+=mul(p,f[s].x[j]);
            }
            for(int j=0;j<=n+1;j++)result[j]+=mul(dy,out[j]);
        }
    }
    for(int j=0;j<=n+1;j++)cout<<j<<" "<<result[j]<<"\n";
}
