// Lower sum for the gain on the five-factor correction.
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
using Int=__int128_t;
constexpr int M=1000, b=M*14/100, t=M*47/100;
constexpr long long Q=1000000000000000LL;
int a[5], V[5]={0,1,11,11,1};
long long gain=0,cnt=0,used=0;
void cell(int k) {
    cnt++;
    int X=6, D=3*M;
    Int prod=1;
    int rep=0;
    for(int i=0;i<5;i++) {
        rep=(i && a[i-1]==a[i]) ? rep+1 : 1;
        prod*=rep*(5*a[i]+k);
        for(int j=0;j<i;j++) {
            int lo=a[i]+a[j]+max(0,k-3), hi=a[i]+a[j]+min(2,k);
            X-=(hi>M/2)+(hi>t);
            D=max(D,min(5*(M-hi),2*M+3*lo));
        }
    }
    if(X<=0 || D==3*M)return;
    used++;
    Int num=Int(Q)*M*V[k]*3125*X*10*(D-3*M);
    Int den=prod*24*3*D;
    gain+=static_cast<long long>(num/den);
}
void visit(int i,int start,int rest,int k) {
    if(i==4) { a[i]=rest;cell(k);return; }
    for(int n=start;n*(5-i)<=rest;n++) {
        a[i]=n;
        visit(i+1,n,rest-n,k);
    }
}
int main(){
    for(int k=1;k<=4;k++)visit(0,b,M-k,k);
    cout<<cnt<<" "<<used<<" "<<gain<<endl;
}
