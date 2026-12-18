// Directed integer arithmetic for eighthunion.tex. Input is the grid size
// followed by the six residual blocks after the initial bound from eighthunion_pos.cpp.
#include <iostream>
#include <cassert>
#include <cstdint>
#include <algorithm>
using namespace std;
using I=int64_t;
using Z=__int128_t;
#ifndef NGRID
#define NGRID 49152
#endif
#ifndef VGRID
#define VGRID 192
#endif
constexpr I N=NGRID, J=24, M=VGRID, K=N*J, R=2*M;
constexpr I S=1000000000L, RT=1414213562L;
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
I adj[600][600];
I U[K+1],C[K+1],Un[K+1],Cn[K+1];
Z A[K+1],B[K+1];
I EL[K+1],EU[K+1],RL[K+1],RU[K+1],WL[K+1],low[K+1],high[K+1];
constexpr I G=24;
static_assert(N>=49152 && N%G==0 && M%2==0 && M>=16);
int ij[K/G+1][M];
I mu[K/G+1][M];
void prefix(const I *F,Z *P,bool upper){
    P[0]=Z(N)*N*F[0];
    for(int i=1;i<=K;++i){
        int n=N+1+(i-1)%N;
        P[i]=P[i-1]+Z(2*n-1)*F[i];
        if(i%N==0)P[i]=(P[i]+3*upper)/4;
    }
}
I H(const Z *P,int i,bool upper){
    int n=N+i%N;
    int m=min<int>(i+N,K);
    int shift=m/N-i/N;
    Z num=P[m]*3*(RT+upper),den=Z(16)*S*n*n;
    if(shift>0)num*=4;
    if(shift<0)den*=4;
    return upper? divu(num,den):divl(num,den);
}
int main(){
    for(I i=0;i<=K;i++){
        C[i]=U[i]=S/4;
        I n=N+i%N,b=N<<(J-i/N);
        I a=i==0?0:(i%N==0?2*n-1:n-1),f=(i%N==0?2*b:b);
        low[i]=divl(Z(a)*S,f);
        high[i]=divu(Z(n)*S,b);
        if(2*a>f){
            I w=root(a,f);
            RL[i]=divl(Z(S)*S,w+1)-divu(Z(RT+1)*f*f,4*a*a);
            EL[i]=divl(Z(6)*w,5)-divu(Z(3)*(RT+1)*f*f,20*a*a);
            if(4*a>3*f){
                I diff=divl(4*root(2,3),9)-divu(Z(f)*f*(root(f,2*a)+1),4*a*a);
                if(diff>0)WL[i]=divl(Z(6)*diff*S,5*(root(n,b)+1));
            }
        }
        if(2*n>b){
            EU[i]=divu(Z(6)*(root(n,b)+1),5)-divl(Z(3)*RT*b*b,20*n*n);
            RU[i]=divu(Z(S)*S,root(n,b))-divl(Z(RT)*b*b,4*n*n);
        }
        assert(RL[i]>=0 && EU[i]>=EL[i] && EU[i]>=RL[i] && RU[i]>=RL[i]);
        if(i%G==0 && i>=G)for(I j=0;j<M;j++){
            I k=divu(2*n*M,M+j);
            I ix=i-i%N;
            if(k>2*N){k=(k+1)/2;ix+=N;}
            ij[i/G][j]=min<I>(K,ix+k-N);
            assert(ij[i/G][j]>=i);
            mu[i/G][j]=max<I>(S,root(2*low[i-G+1]*M,S*(M+j+1)));
        }
    }

    int grid;cin>>grid;assert(cin && grid==600);
    I bb[600],ee[600];
    for(int j=0;j<grid;j++){
       cin>>bb[j]>>ee[j];
       assert(cin && bb[j]>=0 && ee[j]>=0);
    }
    for(int i=0;i<=K;i++){
       I n=N+i%N,b=N<<(J-i/N);
       I a=i==0?0:(i%N==0?2*n-1:n-1),f=(i%N==0?2*b:b);
       int l=a*grid/f, r=(n*grid-1)/b;
       assert(0<=l && l<=r && r<grid);
       U[i]=0;C[i]=(i?C[i-1]:10*S);
       for(int j=l;j<=r;j++){
          U[i]=max(U[i],10*(bb[j]+ee[j]));
          C[i]=min(C[i],10*bb[j]);
       }
    }
    for(int s=2;s<=160;s++){
        I paid[2000],res=0;
        if(s<=7){
            cin>>res;assert(cin && res>=0);res*=10;
            if(s>1)for(int k=0;k<grid;k++)for(int p=0;p<grid;p++){
                cin>>adj[k][p]; assert(cin && adj[k][p]>=0);
                adj[k][p]*=10;
            }
            for(int j=0;j<grid;j++){
                cin>>paid[j]; assert(cin && paid[j]>=0); paid[j]*=10;
            }
        }
        prefix(U,A,true);prefix(C,B,false);
        const bool dec=A[K]>=Z(N)*N*U[K];
        I prevGain=0,prevPlus=0;
        I first=*max_element(U,U+N+1);
        for(int i=0;i<=K;i++){
            I h=H(B,i,false),z;
            if(i==0)z=divu(Z(3)*(RT+1)*first,4*S);
            else if(i<=K-N) z=max(H(A,i,true),H(A,i-1,true));
            else z=H(A,i-1,true)+divu(Z(RU[dec? i-1:i])*U[K],S);
            I lo=0,hi=0;
            if(s<=7){
                I n=N+i%N,b=N<<(J-i/N);
                I a=i==0?0:(i%N==0?2*n-1:n-1),f=(i%N==0?2*b:b);
                int l=a*grid/f, r=(n*grid-1)/b;
                assert(0<=l && l<=r && r<grid);
                lo=*min_element(paid+l,paid+r+1);
                hi=*max_element(paid+l,paid+r+1);
                z+=divu(Z(RU[i])*res,S);
            }
            I gain=divl(Z(WL[i])*C[K]*(S-high[i]),Z(S)*S);
            I plus=divl(Z(WL[i])*C[K]*low[i],Z(S)*S);
            if(i>12*N && i<K){
              if(i%G==1){
                int end=i+G-1;
                prevGain=prevPlus=0;
                I q=65+14*low[i]/S,target=100-q;
                I L[M+1],A[M+2],P[M+1];
                int V[M+1],k=-1;
                for(int j=0;j<M;j++){
                    int idx=ij[end/G][j];
                    I F=C[idx];
                    if(s<=7 && 2*high[end]*M<(M+j)*S){
                        {
                            int a=Z(2)*low[i]*M*grid/((M+j+1)*S);
                            int b=Z(2)*high[end]*M*grid/((M+j)*S);
                            int p=min<I>(grid-1,(M-j)*grid/(M+j));
                            assert(0<=a && a<=b && b<grid && p>=0);
                            I h=INT64_MAX;
                            for(int l=a;l<=b;l++)h=min(h,adj[l][p]);
                            F+=h;
                        }
                    }
                    L[j]=divl(Z(mu[end/G][j])*F,S);
                }
                L[M]=L[M-1];
                for(int j=M-1;j>=1;j--)L[j]=min(L[j-1],L[j]);
                I top=INT64_MAX;
                for(int j=0;j<=M;j++){
                    L[j]=top=min(top,divl(Z(L[j])*M*(M*M-3),Z(M+j)*(M+j)*(M+j)));
                    while(k>0 && (L[j]-L[V[k]])*(V[k]-V[k-1])<=(L[V[k]]-L[V[k-1]])*(j-V[k]))k--;
                    V[++k]=j;
                }
                for(int t=1;t<=k;t++){
                    I a=V[t-1],b=V[t];
                    for(int j=a+1;j<b;j++)L[j]=(L[a]*(b-j)+L[b]*(j-a))/(b-a);
                }
                A[0]=0;
                for(int j=0;j<=M;j++)A[j+1]=A[j]+L[j];
                auto t=[&](int i,int k){
                    return i+1>=k ? A[i+1]-A[i+1-k] : A[i+1]+A[k-i]-A[1];
                };
                for(I beta : {25,32,40,46,52,56,60,64,68,74}){
                    I width=q*low[i];
                    I k=max<I>(1, ((M+1)*(100-beta)*width+10000*S-beta*width)/(2*(10000*S-beta*width)));
                    assert(0<k && k<=M/2);
                    I y=(M+1)*(100-beta),x=2*k*beta,z=(M+1)*x+2*k*y;
                    I tot=0,edge=0;
                    for(int j=0;j<=M/2;j++){
                        P[j]=(x*(A[j+1]+A[M-j+1]-L[0])+y*(t(j,k)+t(M-j,k)))/z;
                        tot+=P[j]*(j==M/2?1:2);
                        if(j<k)edge+=P[j];
                    }
                    I en=divl(Z(x)*tot+Z(2)*y*edge,z)+3;
                    I p=width*M/(200*S);
                    I out=P[0],center=P[M/2];
                    nth_element(P,P+p,P+M/2+1);
                    I lam=P[p], charge=0;
                    for(int l=0;l<p;l++)charge+=lam-P[l];
                    charge=divu(2*(2*charge-max<I>(0,lam-out)-max<I>(0,lam-center)),M);
                    I raw=divl(Z(2)*lam*low[i],S)-charge-divu(Z(q)*en*high[end],100*S);
                    I gain0=(raw>=0? divl(Z(3)*RT*q*raw,800*S):-divu(Z(3)*(RT+1)*q*(-raw),800*S));
                    I inc=gain0-divu(Z(EU[end]-RL[i])*C[K],S);
                    I cr=divl(Z(EL[i])*C[K],S)-divu(Z(6)*(RT+1)*q*lam*high[end],800*Z(S)*S);
                    if(100*inc+target*cr>100*prevGain+target*prevPlus){
                        prevGain=inc;
                        prevPlus=cr;
                    }
                }
              }
              I target=35-14*low[i]/S;
              if(h+lo+prevPlus>=0 && 100*prevGain+target*prevPlus>100*gain+target*plus){
                  gain=prevGain;
                  plus=prevPlus;
              }
            }
            if(i==K){
                // The reset deficit includes a quadratic complement term.
                // On the last cell it is at least 0.30(1-X)^2 - 1e-8
                // times C(1); use the tangent at 1-X = 0.12.
                gain-=divu(Z(C[K])*432001,100000000);
                plus+=divl(Z(C[K])*720,10000);
            }
            I u=z+hi-gain;
            I c=h+lo+plus;
            assert(0<=u && u<=100000*S && 0<=c && c<=100000*S);
            Un[i]=u;
            Cn[i]=(i?min(c,Cn[i-1]):c);
        }
        copy(Un,Un+K+1,U);copy(Cn,Cn+K+1,C);
        if(s>=76)cout<<s<<" "<<U[K]<<"\n";
    }
}
