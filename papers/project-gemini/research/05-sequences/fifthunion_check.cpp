// Lower bound for interval overlaps. All arithmetic is integer.
#include <iostream>
#include <cassert>
#include <cstdint>
#include <algorithm>
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I N=4096, J=24, M=48, K=N*J, R=2*M;
constexpr I S=10000000000L, RT=14142135623L;
static_assert(Z(RT)*RT<2*Z(S)*S && Z(RT+1)*(RT+1)>2*Z(S)*S);
I divl(Z a,Z b){assert(0<=a && b>0 && a/b<INT64_MAX);return a/b;}
I divu(Z a,Z b){return divl(a+b-1,b);}
I root(I a,I b){ // floor of S*sqrt(a/b), ratio <=2
    assert(0<=a && a<=2*b);
    I l=0,h=2*S;
    while(l+1<h){
        I m=(l+h)/2;
        if(Z(m)*m*b<=Z(a)*S*S)l=m;else h=m;
    }
    return l;
}
I G[K+1],C[K+1],Gn[K+1],Cn[K+1];
Z A[K+1],B[K+1];
I EL[K+1],EU[K+1],RL[K+1],low[K+1],high[K+1];
int ij[K+1][M];
I mu[K+1][M];
I kr[M]; // lower bound on v^3/(2-1/v) for an interval of v
void prefix(const I *F,Z *P){
    P[0]=Z(N)*N*F[0];
    for(int i=1;i<=K;++i){
        int n=N+1+(i-1)%N;
        P[i]=P[i-1]+Z(2*n-1)*F[i];
        if(i%N==0)P[i]/=4;
    }
}
I H(const Z *P,int i,bool decreasing){
    if(i==0 && !decreasing)return 0;
    int n=N+i%N;
    int m=min<int>(i+N-(!decreasing),K);
    int shift=m/N-i/N;
    Z num=P[m]*3*RT,den=Z(16)*S*n*n;
    if(shift>0)num*=4;
    if(shift<0)den*=4;
    return divl(num,den);
}
int main(){
    for(I j=0;j<M;j++){
        I t=clamp<I>(2*R/3,M+j,M+j+1);
        kr[j]=divl(Z(S)*t*t*t*t,Z(R)*R*R*(2*t-R));
    }
    for(I i=0;i<=K;i++){
        cin>>C[i];
        assert(cin && 0<C[i] && C[i]<=2*S && (!i || C[i]<=C[i-1]));
        I n=N+i%N,b=N<<(J-i/N);
        I a=i==0?0:(i%N==0?2*n-1:n-1),f=(i%N==0?2*b:b);
        low[i]=a*S/f;
        high[i]=divu(Z(n)*S,b);
        if(2*a>f){
            I w=root(a,f);
            RL[i]=divl(Z(S)*S,w+1)-divu(Z(RT+1)*f*f,4*a*a);
            EL[i]=divl(Z(6)*w,5)-divu(Z(3)*(RT+1)*f*f,20*a*a);
        }
        if(2*n>b) EU[i]=divu(Z(6)*(root(n,b)+1),5)-divl(Z(3)*RT*b*b,20*n*n);
        assert(RL[i]>=0 && EU[i]>=EL[i] && EU[i]>=RL[i]);
        for(I j=0;j<M;j++){
            I k=divu(2*n*(M+j+1),R);
            I ix=i-i%N;
            if(k>2*N){k=(k+1)/2;ix+=N;}
            ij[i][j]=min<I>(K,ix+k-N);
            assert(ij[i][j]>=i);
            mu[i][j]=divl(Z(kr[j])*max<I>(S,root(2*a*(M+j),f*R)),S);
        }
    }
    constexpr I q=82; // divided by 100
    for(int s=1;s<=153;s++){
        prefix(G,A);prefix(C,B);
        for(int i=0;i<=K;i++){
            I g=H(A,i,false)+divl(Z(RL[i])*G[K],S),c=H(B,i,true);
            if(high[i]<=88*S/100 && i>0){
                I lam=INT64_MAX;
                for(int j=0;j<M;j++)
                    lam=min(lam,divl(Z(mu[i][j])*C[ij[i][j]],S));
                I d=low[i];
                I t=divl(Z(3)*RT*lam*d,16*Z(S)*S);
                // t*(X^2 + d*X^3/3), linearized in 1-X
                I inc=divl(Z(t)*(300*S*(200*q-q*q)+Z(d)*(300*q*q-2*q*q*q)),3000000*Z(S));
                I dec=divu(Z(t)*(200*q*S+d*q*q),10000*Z(S));
                I charge=divu(Z(EU[i]-RL[i])*C[K],S);
                I credit=divl(Z(EL[i])*C[K],S);
                if(g+inc>=charge && c+credit>=dec){
                    g+=inc-charge;
                    c+=credit-dec;
                }
            }
            assert(0<=g && g<=100000*S && 0<=c && c<=100000*S);
            Gn[i]=g;
            Cn[i]=(i?min(c,Cn[i-1]):c);
        }
        copy(Gn,Gn+K+1,G);copy(Cn,Cn+K+1,C);
        if(s>=69 && s%2)cout<<s+7<<" "<<G[K]<<"\n";
    }
}

