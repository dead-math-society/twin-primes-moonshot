// Exhaustive interval certificate for thnew.tex, adapted from tenthswitch_check.cpp.
// External arithmetic uses units of 1/1000, internal units 1/120000.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std; int STEP, budget;
constexpr int M=120000, G=M/1000;
struct I { int lo,hi; };
int D,L,U,H,n,m;
long long cnt;
bool placed;
vector<I> choices;
int dep;
int Z,B;

// Current upper loads X,Y,Z and lower loads y,z. Try all assignments
// of the prefix. Return true for a pivot certifying arbitrary suffixes.
// The flag placed certifies at least a placement of this prefix.
bool rec(const vector<I>& a,int j,int X,int Y,int Z,int y,int z) {
    if(y>=L || z>=D-U-n) return true;
    if(j==dep) {placed=true;return false;}
    auto [l,h]=a[j];
    if(Z+h<=M-D-m && rec(a,j+1,X,Y,Z+h,y,z+l))return true;
    if(Y+h<=U && rec(a,j+1,X,Y+h,Z,y+l,z))return true;
    if(X+h<=n && rec(a,j+1,X+h,Y,Z,y,z))return true;
    return false;
}
int cap(int x,int j) { // j starts at zero
    int p=(j%2 ? 2 : 3);
    return j==0 && B ? (x+1)/2 : (x+p-1)/p;
}
bool solve(vector<I> a) {
    if(++cnt>budget)return false; // resource limit can only reject
    int prefix=0,lmax=0,imax=0;
    dep=int(a.size());
    for(int i=dep-1;i>=1;i--)a[i-1].lo=max(a[i-1].lo,a[i].lo);
    for(int i=0;i<dep;i++) {
        if(i)a[i].hi=min(a[i].hi,a[i-1].hi);
        a[i].hi=min(a[i].hi,cap(D-prefix,i));
        if(a[i].hi<=a[i].lo)return true; // factors are in (lo,hi]
        auto [lo,hi]=a[i];
        prefix+=lo;
        if(hi-lo>lmax)lmax=hi-lo,imax=i;
    }
    placed=false;
    for(I t:choices) {
        n=t.lo; m=t.hi;
        if(m>M-D)continue;
        if(rec(a,0,0,0,0,0,0))return true;
    }
    int next=min(a.empty()?Z:min(Z,a.back().hi),cap(D-prefix,dep));
    if(placed && next<=H)return true;
    // A placed prefix already covers an absent next prime or one <= H.
    if(placed && next>H && (next-H>=lmax/2 || lmax<=1)) {
        a.push_back({H,next});
        return solve(a);
    }
    if(lmax<=1)return false;
    int mid=(a[imax].hi+a[imax].lo)/2;
    auto b=a;
    b[imax].lo=mid;
    a[imax].hi=mid;
    return solve(b)&&solve(a);
}
bool certify(int d) {
    assert(600<d && d<625);
    D=d*G;L=2*D-M;U=(2*M-2*D)/3;H=U-L;cnt=0;
    return B?solve({{B,B+G*STEP}}):solve({});
}




int fixed_level(int k,int b,int h,int w){
    choices={{k*G,(k+w)*G}};
    STEP=h; B=b*G; Z=(b?b+h:210)*G;
    int d=600;
    while(d<624 && certify(d+1)) ++d;
    return d;
}
int main(){
    // Unmarked levels for a single prime of fixed size.
    budget=10000;
    for(int k=220;k<400;k++)cout<<fixed_level(k,0,1,1)<<" ";
    cout<<endl;
    // Common single-mark levels for all intermediate exponents.
    budget=4500;
    for(int t=140;t<208;t++){
        STEP=1; B=t*G; Z=(t+1)*G;
        int d=600;
        for(;d<624;++d){
            bool ok=true;
            for(int k=0;k<334;k+=2){
                choices={{k*G,min(M/3,(k+2)*G)}};
                if(!certify(d+1)){ok=false;break;}
            }
            if(!ok)break;
        }
        cout<<d<<" ";
    }
    cout<<endl;
    // Single-mark levels for a single prime of fixed size.
    budget=1400;
    for(int k=220;k<400;k+=2){
        for(int t=140;t<208;t+=2)cout<<fixed_level(k,t,2,2)<<" ";
        cout<<endl;
    }
}
