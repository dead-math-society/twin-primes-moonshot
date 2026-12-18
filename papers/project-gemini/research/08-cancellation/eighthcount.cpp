// Upper bounds for the independent ratio calculation of eighthmain.tex.
#include <algorithm>
#include <iostream>
#include <cassert>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;
using I=int64_t; using B=__int128_t;
#ifndef GRID
#define GRID 4096
#endif
#ifndef LAYERS
#define LAYERS 384
#endif
constexpr I N=GRID, L=LAYERS, n=40;
constexpr I unit=I(1)<<58, Z=N*N*N, Q=(N-1)*(N-1)*(N-1);
constexpr I G=6*N/L, cap=34*N;
static_assert(N>=128 && N<=4096 && G>0);
I ceildiv(B a,B b){ assert(a>=0 && b>0);return (a+b-1)/b; }
I mul(I a,I b){return ceildiv(B(a)*b,unit);}
struct Cell { I x[n+1]{}; };
vector<I> lo(cap+1),hi(cap+1),pl(cap+1),ph(cap+1);
void powers(){
    lo[0]=hi[0]=pl[0]=ph[0]=unit;
    for(int i=1;i<=cap;i++){
        lo[i]=B(lo[i-1])*(N-1)/N; hi[i]=ceildiv(B(hi[i-1])*(N-1),N);
        pl[i]=B(pl[i-1])*Q/Z; ph[i]=ceildiv(B(ph[i-1])*Q,Z);
    }
}
I envelope(int t){
    I v=hi[2*t];
    I w=(v<unit/2?2*(unit-v):3*unit-2*v);
    return (v<unit/2?unit/8:unit/2)+ceildiv(B(ceildiv(B(unit)*(unit/2),w))*unit,w);
}
// For a cell in the two initial arrivals
struct Interval { I l,h; };
I phi(I x){
    return ceildiv(B(ceildiv(B(unit)*unit,unit+x))*unit,unit+x);
}
I pairh(Interval z,Interval t){
    return phi(z.l+t.l)+phi(max<I>({0,z.l-t.h,t.l-z.h}));
}
struct Block {int b,e; I a,h;};
Block block(int s,int b,int e){
    Interval q={lo[2*s+4],hi[2*s]};
    Interval a={unit-q.h,unit-q.l};
    I x=unit+q.l-2*hi[2*b],y=unit+q.h-2*lo[2*e+2];
    Interval c={max<I>({0,x,-y}),max(y,-x)};
    I v=0;
    for(Interval z:{a,c,q,Interval{0,0}}){
        Interval t={min(z.l,q.l),min(z.h,q.h)};
        v=max(v,ceildiv(pairh(a,t)+pairh(c,t),4));
    }
    I h=min(envelope(b),v);
    return {b,e,min(envelope(b),max(unit/2,h)),h};
}
I mass(int s){
    return ceildiv(B(ceildiv(B(ph[s])*(Z-Q),Z))*(Z-Q),Z);
}
I layer(const Block& cell,int l){
    I r=ceildiv(B(unit)*unit,unit+lo[2*G*l]);
    I a=mul(hi[G*l],cell.h+min(cell.a,r)),h=0;
    if(l<L){
        r=B(unit)*unit/(unit+hi[2*G*(l+1)]);
        h=B(lo[G*(l+1)])*(cell.h+min(cell.a,r))/unit;
    }
    return ceildiv(a-h,2);
}
int main(int argc,char**argv){
    assert(argc==3);
    I den=atoll(argv[1]); bool high=atoi(argv[2])!=0;
    assert(den>=34000 && den<=5000000);
    powers();assert(lo[cap]==0);
    int stop=0;
    while(B(hi[2*stop])*den>=unit)++stop;
    assert(stop<10*N);
    int step=0;
    while(2*hi[2*step]>=unit)++step;
    assert(step<N/2);
    vector<int> threshold(2*cap+1,cap+1);
    for(int j=0;j<=stop;j++){
        auto counted=[&](int t){
            if(high) return B(ceildiv(B(hi[2*j])*(unit-lo[2*t+2]),unit))*den>=unit;
            return B(B(lo[2*j])*(unit-hi[2*t])/unit)*den>=2*unit;
        };
        int l=-1,r=cap/2-1;
        if(!counted(r))continue;
        while(r>l+1){
            int m=(l+r)/2;if(counted(m))r=m;else l=m;
        }
        threshold[j]=r;
    }
    vector<Cell> f(cap+2),g(cap+2);
    array<I,n+2> result{};
    vector<vector<Block>> blocks(cap+1);
    for(int s=0;s<=cap;s++){
        if(s>4*N){
            // Use unit envelope but respect the initial counts.
            int a=0;
            while(a<=s){
                int b=a>=threshold[0]?s:min(s,threshold[0]-1);
                if(a+threshold[a+(!high)]<=s){
                    int l=a,r=b+1;
                    while(l+1<r){
                        int m=(l+r)/2;
                        if(m+threshold[m+(!high)]<=s) l=m;else r=m;
                    }
                    b=l;
                }
                blocks[s].push_back({a,b,unit,unit});
                a=b+1;
            }
            continue;
        }
        int a=0;
        while(a<=s){
            int b=a;
            // group adjacent first indices with identical counts
            while(b<s && hi[2*a]-lo[2*b+4]<=unit/160 &&
                (a>=threshold[0])==(b+1>=threshold[0]) &&
                (s-a>=threshold[a+(!high)])==(s-b-1>=threshold[b+1+(!high)])) ++b;
            blocks[s].push_back(block(s,a,b));
            a=b+1;
        }
    }
    for(int l=0;l<=L;l++){
        auto end=[&](int i){return l==L ? cap : i*step+(l+1)*G;};
        int last=end(2);
        for(int s=0;s<=last;s++){
            f[s].x[0]=f[s].x[1]=f[s].x[2]=0;
            I p=mass(s);
            for(const Block &cell:blocks[s]){
                if(cell.b>end(1))break;
                int a=cell.b,b=min<int>(cell.e,end(1));
                int j=(a>=threshold[0])+(s-a>=threshold[a+(!high)]);
                f[s].x[j]+=mul(layer(cell,l),p*(b-a+1));
            }
        }
        for(int i=3;i<=n;i++){
            int top=end(i); assert(top<=cap);
            for(int k=0;k<=top;k++)for(int j=0;j<=i;j++)g[k].x[j]=0;
            for(int s=0;s<=last;s++){
                int t=threshold[s+(high?0:i-1)];
                for(int j=0;j<i;j++){
                    I a=f[s].x[j];
                    if(!a) continue;
                    g[s].x[j]+=ceildiv(B(a)*(Z-Q),Z);
                    if(s+t<=top){
                        I b=B(a)*(Z-Q)/Z;
                        g[s+t].x[j]-=B(b)*pl[t]/unit;
                        g[s+t].x[j+1]+=mul(b+1,ph[t]);
                    }
                }
            }
            for(int s=0;s<=top;s++)for(int j=0;j<=i;j++){
                if(s)g[s].x[j]+=ceildiv(B(g[s-1].x[j])*Q,Z);
                assert(g[s].x[j]>=0);
            }
            f.swap(g);last=top;
        }
        for(int s=0;s<=last;s++)for(int j=0;j<=n;j++){
            int k=high && s<stop?n+1:j;
            result[k]+=f[s].x[j];
        }
    }
    for(int j=0;j<=n+1;j++)cout<<j<<" "<<result[j]<<"\n";
}
