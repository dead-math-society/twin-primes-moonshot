// Fixed-point upper bounds for the signed position and the multiplicative minimum.
// Compile with g++ -std=c++17 -O3 -ftrapv. All divisions round upwards unless annotated.
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cmath>
using namespace std;
using I=long long;
using Big=__int128;
const I Q=I(1)<<40;
const int N=128,T=128,V=256,U=4096,S=11,K=160;
const int W=2*V;
static_assert((N&(N-1))==0 && (V&(V-1))==0 && U%N==0);
I up(Big n,Big d){
    assert(n>=0 && d>0 && n<(Big(1)<<124));
    Big r=(n+d-1)/d;
    assert(r<(Big(1)<<61));
    return I(r);
}
I root(I num,I den){
    Big n=Big(Q)*Q*num;
    I a=I(Q*sqrt((long double)num/den));
    assert(0<a && a<=2*Q);
    while(Big(a)*a*den<n) ++a;
    assert(Big(a)*a*den>=n && a<=2*Q);
    return a;
}
const I rt=root(2,1);
I mix(I low,I high,int p){
    return (low*(W-p)+high*p+W-1)/W;
}
int main(){
    assert(Big(rt-1)*(rt-1)<=Big(Q)*Q*2);
    vector<I> a(T+1);
    for(int j=0;j<=T;j++)a[j]=up(Q*T*T,(T+j)*(T+j));
    I rprev=Q;
    for(int s=1;s<=S;s++){
        vector<I> b((s*N+1)*(T+1));
        I r=up(Big(3)*rt*rprev,4*Q); // Q R^s
        I err=up(r,8*N*N)+up(Big(3)*rt*rprev,Big(Q)*8*T*T*(1<<(s-1)))
              +up(Big(2)*rt*rprev,Big(Q)*V*V);
        assert(*max_element(a.begin(),a.end())<=4*Q);
        for(int i=0;i<=s*N;i++){
            Big acc[T+1]={};
            int m=N+i%N;
            for(int l=0;l<V;l++){
                int n=2*l+1,z=n*m;
                int E=__builtin_clz(N*V)-__builtin_clz(z); // floor(log2(z/(NV)))
                assert(E<=1 && E>=-10);
                int p=(z<<(1-E))-W*N;
                assert(0<=p && p<W*N);
                int idx=(i/N-1+E)*N+p/W;
                int x=p%W;
                if(idx<0){idx=0;x=0;}
                if(idx>=(s-1)*N){idx=(s-1)*N;x=0;}
                auto lo=a.data()+idx*(T+1);
                auto hi=lo+(x ? T+1:0);
                // v=n/W, d=m/(N 2^(s-floor(i/N))).
                I factor=(z>=V*(N<<(s-i/N)))?
                    root(I(n)*(N<<(s-i/N)),W*m):root(2*n*n,W*W);
                for(int j=0;j<=T;j++){
                    I value=0;
                    for(int sign:{-1,1}){
                        int y=abs((W-n)*T+sign*n*j);
                        int h=min(y/W,T-1),f=y-W*h;
                        value+=mix(mix(lo[h],lo[h+1],f),mix(hi[h],hi[h+1],f),x);
                    }
                    acc[j]+=Big(value)*factor;
                }
            }
            for(int j=0;j<=T;j++)b[i*(T+1)+j]=up(3*acc[j],4*V*Q)+err;
        }
        a.swap(b);
        rprev=r;
    }
    vector<I> g(S*N+1);
    for(int i=0;i<=S*N;i++)g[i]=*max_element(a.begin()+i*(T+1),a.begin()+(i+1)*(T+1));
    vector<I> prev(S*U+1),next,reset(U+1);
    vector<Big> pref;
    for(int i=0;i<=S*U;i++){
        int m=U/N,j=i/m,p=i%m;
        prev[i]=up(g[j]*(m-p)+g[min(j+1,S*N)]*p,m);
    }
    for(int j=0;j<=U;j++){
        I n=U+j;
        reset[j]=root(2*U,n)-I(Big(rt-1)*U*U/(n*n)); // subtract a lower bound
        assert(0<=reset[j] && reset[j]<=Q);
    }
    for(int s=S+1;s<=K;s++){
        int L=(s-1)*U;
        assert(*max_element(prev.begin(),prev.end())<=(I(1)<<56));
        pref.resize(L+1);
        pref[0]=Big(3)*U*U*prev[0];
        for(int i=1;i<=L;i++){
            int n=U+1+(i-1)%U;
            Big z=pref[i-1]+Big(3*n-2)*prev[i-1]+Big(3*n-1)*prev[i];
            pref[i]=(i%U==0)?(z+3)/4:z;
            assert(pref[i]<(Big(1)<<83));
        }
        next.resize(s*U+1);
        for(int i=0;i<=s*U;i++){
            I n=U+i%U;
            I val=up(rt*pref[min(i,L)],Big(i==s*U?16:4)*Q*n*n);
            if(i>=L)val+=up(Big(reset[i-L])*prev[L],Q);
            next[i]=val;
        }
        prev.swap(next);
        if(s>=76)cout<<s<<" "<<prev.back()+up(Q*s,8*U*U)<<"\n";
    }
}
