// A lower bound on the terminal saving in the support calculation.
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <cassert>
using namespace std;
using I=int64_t;
using B=__int128_t;
constexpr I scale=I(1)<<60;
constexpr int G=128, L=24*G, RES=192, M=1024;
constexpr I Q=I(1)<<31;
static_assert(Q==(I(G)<<24));
I knot[L+1],peak[L+1];
I now[11*RES+1][L+1], nextrow[11*RES+1][L+1];
I upper(I a,I b){return (a+b-1)/b;}
I cube(I x){return x*x*x;}
int main(){
    for(int i=0;i<=L;i++){
        int k;
        cin>>k>>peak[i];
        assert(cin && i==k && 0<=peak[i] && peak[i]<1000000000 && (!i||peak[i]>=peak[i-1]));
        knot[i]=I(G+i%G)<<(i/G);
    }
    // x=b_1/b_2 uniform, density correction 1/(1+x/5)
    for(int i=1;i<=RES;i++)now[RES+i][L]=B(scale)*5/(5*RES+i);
    for(int k=2;k<=10;k++){
        for(int j=RES;j<=k*RES;j++){
            for(int u=1;u<=M;u++){
                int t=RES+upper(I(j)*u*u,M*M);
                I mass=cube(u)-cube(u-1);
                int ptr=12*G;
                for(int i=12*G;i<=L;i++){
                    auto val=now[j][i];
                    if(!val)continue;
                    I rhs=min(Q*t,2*knot[i]*(t-RES));
                    // The two edge pieces together have length at most the previous length.
                    I gap=k<3 ? 0 : max<I>(0,2*RES*Q-j*knot[i]);
                    rhs=min(rhs,Q*t-gap*(u-1)*(u-1)/(M*M));
                    while(knot[ptr]*t<rhs)++ptr;
                    nextrow[t][ptr]+=B(mass)*val/cube(M);
                }
            }
        }
        for(int j=RES;j<=(k+1)*RES;j++)for(int i=0;i<=L;i++){
            now[j][i]=nextrow[j][i];
            nextrow[j][i]=0;
        }
    }
    B total=0;
    for(int j=RES;j<=11*RES;j++){
        // floor Q*(RES/j)^(3/2)
        I a=0,b=Q+1;
        while(a+1<b){
            I m=(a+b)/2;
            if(B(m)*m*cube(j)<=B(Q)*Q*cube(RES))a=m;else b=m;
        }
        for(int i=0;i<=L;i++) total+=B(a)*now[j][i]*(peak[L]-peak[i]);
    }
    cout<<peak[L]<<' '<<I(total/(B(Q)*scale/1024))<<'\n';
}
