// Exhaustive interval certificate for marked sieve levels, adapted from volume 10.
// External arithmetic uses units of 1/1000, internal units 1/120000.
#include <algorithm>
#include <string>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int M=120000, G=M/1000;
struct I { int lo,hi; };
int z; int D,L,U,H,n,m;
long long cnt,steps;
bool placed;
vector<I> choices;
int dep;

// Current upper loads X,Y,Z and lower loads y,z. Try all assignments
// of the prefix. Return true for a pivot certifying arbitrary suffixes.
// The flag placed certifies at least a placement of this prefix.
bool rec(const vector<I>& a,int j,int X,int Y,int Z,int y,int z) {
    if(++steps>90000)return false;
    if(y>=L || z>=D-U-n) return true;
    if(j==dep) {placed=true;return false;}
    auto [l,h]=a[j];
    if(Z+h<=M-D-m && rec(a,j+1,X,Y,Z+h,y,z+l))return true;
    if(Y+h<=U && rec(a,j+1,X,Y+h,Z,y+l,z))return true;
    if(X+h<=n && rec(a,j+1,X+h,Y,Z,y,z))return true;
    return false;
}
int cap(int x,int j) { // j starts at zero
    int p=(j%2 || j==0 ? 2 : 3);
    return (x+p-1)/p;
}
bool solve(vector<I> a) {
    if(++cnt>4000||steps>90000)return false; // resource limit can only reject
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
    next=min(next,z*G);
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
bool certify(int d,vector<I> v) {
    assert(600<d && d<625);
    D=d*G;L=2*D-M;U=(2*M-2*D)/3;H=U-L;cnt=steps=0;
    return solve(v);
}





bool cover(const vector<I>& a,int d,int k){
    if(k<0){
        for(int j=0;j<334;j+=2){
            choices={{j*G,min((j+2)*G,M/3)}};
            if(!certify(d,a))return false;
        }
        return true;
    }
    choices={{k*G,(k+5)*G}};
    return certify(d,a);
}

int main(){
   int i,j,rows=0,num=0;
   string row;
   while(cin>>i>>j>>row){
       assert(70<=i && i<=108 && i%2==0 && 110<=j && j<=246 && j%2==0);
       z=i+2;
       vector<I> v={{j*G,(j+2)*G},{i*G,(i+2)*G}};
       assert(row.size()==81);
       for(int col=0;col<=80;col++){
           char ch=row[col];
           assert('A'<=ch && ch<='Y');
           if(ch!='A'){
               assert(cover(v,600+ch-'A',5*col-5));
               num++;
           }
       }
       rows++;
   }
   assert(cin.eof());
   cout<<"Verified rows and levels "<<rows<<" "<<num<<endl;
}
