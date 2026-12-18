#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using I=long long;
constexpr I M=600, P=16,T=10,S=10000000, D=1000*M;
I up(__int128 n,__int128 d){assert(n>=0&&d>0);return (n+d-1)/d;}
I plusg[2*M+1],crossg[2*M+1],H[2*M+1],N[2*M+1],Z[2*M+1],U[2*M+1],W[2*M+1],V[2*M+1];
int main(){
 constexpr I A=574*S/1000;
 for(I k=0;k<2*M;k++){
  auto e=[](I n){return max(0LL,up(__int128(n)*n*S,D*D)-A);};
  plusg[k+1]=plusg[k]+e((k+1)*623);
  crossg[k+1]=crossg[k]+e((k+2)*623+556*M);
 }
 for(I eta:{738,820})for(I j=0;j<M;j++){
  int l=0;
  auto z2=[](I a,I b){assert(a<=b);I x=max({a,-b,0LL});return (__int128(x)*x*S)/(D*D);};
  for(I s:{-1,1}){
   I hi=M+s*j+(s==1),other=2*M+1-hi;
   for(I i=0;i<hi;i++){
    I a=623*i+278*M-901*s*j;
    H[l]=z2(a-(s==1)*901,a+(s==-1)*901+623);
    I b=278*M-377*i+99*s*j;
    Z[l]=z2(b-377-(s==-1)*99,b+(s==1)*99);
    N[l]=up(plusg[i+1]+plusg[hi-i]-plusg[1]+crossg[i+other]-crossg[i],2*M);
    l++;
   }
  }
  I var=__int128(623*623*M*M+3*278*901*(M*M-(j+1)*(j+1)))*S/(3*D*D);
  I tot=0;
  for(I t=0;t<=T;t++){
   for(int i=0;i<l;i++){
    U[i]=184*(2*A-2*var-2*H[i])+up((eta-448)*N[i],3)-1560*eta*t*Z[i]/(445*T);
   }
   I best=0;
   for(I p=0;p<P;p++){
    for(int i=0;i<l;i++)V[i]=P*U[i]+184*p*(2*H[i]-A);
    int k=(2*p+1)*M/P;
    nth_element(V,V+k,V+l,greater<I>());
    I lambda=V[k];
    for(I a:{p,p+1}){
     I val=lambda*a*(2*M);
     for(int i=0;i<l;i++)val+=max(0LL,P*U[i]+184*a*(2*H[i]-A)-lambda)*P;
     best=max(best,val);
    }
   }
   tot+=best*((t==0||t==T)?1:2);
  }
  cout<<eta<<" "<<j<<" "<<tot<<" "<<2*T*P*P*2*M*1000*S<<"\n";
 }
}
