// Exhaustive interval certificate for the packing in tenthswitch.tex.
// External arithmetic uses units of 1/1000, internal units 1/120000.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int M=120000, G=M/1000;
struct I { int lo,hi; };
int D,L,U,H,n,m;
long long cnt;
bool placed;
vector<I> choices;
int dep;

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
    return (x+p-1)/p;
}
bool solve(vector<I> a) {
    if(++cnt>50000)return false; // resource limit can only reject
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
    int next=min(a.empty()?D:a.back().hi,cap(D-prefix,dep));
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
    return solve({});
}
int levels[400][400];
int main(){
    for(int i=250;i<=333;i++) {
        int a; char c;
        cin>>a>>c;
        assert(cin && a==i && c==':');
        for(int j=i;j<=(1000-i)/2;j++) {
            int h;cin>>h;
            assert(cin && 0<=h && h<25);
            choices={{i*G,(i+1)*G},{j*G,(j+1)*G},
                     {(998-i-j)*G,(1000-i-j)*G}};
            if(h && !certify(600+h)) {
                cerr<<"Failure on "<<i<<" "<<j<<" at "<<h<<endl;
                return 1;
            }
            levels[i][j]=600+h;
        }
    }
    // Separate single-choice check for semiprimes.
    for(int i=281;i<298;i++) {
        choices={{i*G,(i+1)*G}};
        int d=609-(i-280)/2;
        if(!certify(d))return 1;
        cout<<i<<" "<<d<<"\n";
    }
    using X=__int128;
    constexpr X S=100000000000000000LL;
    constexpr int K=336000;
    X total=0;
    for(int i=K/3;i>=K/4;i--) {
        for(int j=i;j<=(K-i)/2;j++) {
            int d=levels[i/(K/1000)][j/(K/1000)];
            assert(d>=600);
            int h=max({d*(K/200),min(5*(K-j-1),2*K+3*j),
                        min(5*(i+j),2*K+3*(K-i-j-2))});
            X den=X(i)*j*(K-i-j-2)*h;
            int quarters=(i==j ? 2 : 4);
            int t=K-i-2*j;
            if(t<3) quarters=min(quarters,t==2 ? 3 : t);
            den*=4;
            total+=(X(10)*quarters*K*K*S+den-1)/den;
        }
        assert(0<=total && total<S);
        cout<<i<<" "<<(long long)total<<"\n";
    }
}
