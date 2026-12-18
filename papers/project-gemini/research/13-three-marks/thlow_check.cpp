// Grouping for the raised levels of the marked upper sieve.
// Intervals are open on the left. Internal units are 1/120000.
// Positions are zero-based so the cubic conditions apply at odd indices.
#include <algorithm>

#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int M=120000, G=M/1000;
struct I { int lo,hi; };
int D,L,U,H,B,zmax;
long long cnt;
int dep;

vector<I> ranges;
void rec(const vector<I>& a,int j,int X,int Y,int Z) {
    if(j==dep) {ranges.push_back({X,B-Z});return;}
    auto [l,h]=a[j];
    if(Y+h<=U)rec(a,j+1,X,Y+h,Z);
    if(Z+h+X<=B)rec(a,j+1,X,Y,Z+h);
    if(X+h<=B/2 && Z+h+X<=B)rec(a,j+1,X+h,Y,Z);
}
bool fit(vector<I>& a) {
    ranges.clear();rec(a,0,0,0,0);
    sort(ranges.begin(),ranges.end(),[](I a,I b){return a.lo<b.lo;});
    int cur=0;
    for(auto i:ranges){if(i.lo>cur)break; cur=max(cur,i.hi); if(cur>=B/2)return true;}
    return false;
}
int cap(int x,int j) {
    int p=(j%2 ? 3 : 2);
    return (x+p-1)/p;
}
bool solve(vector<I> a) {
    ++cnt;
    int prefix=0,lmax=0,imax=0;
    dep=int(a.size());
    for(int i=dep-1;i>=1;i--)a[i-1].lo=max(a[i-1].lo,a[i].lo);
    for(int j=1;j<dep;j+=2) {
        int r=D-3*a[j].lo;
        for(int i=0;i<j;i++)r-=a[i].lo;
        for(int i=0;i<j;i++)a[i].hi=min(a[i].hi,r+a[i].lo);
    }
    for(int i=0;i<dep;i++) {
        if(i)a[i].hi=min(a[i].hi,a[i-1].hi);
        a[i].hi=min(a[i].hi,cap(D-prefix,i));
        if(a[i].hi<=a[i].lo)return true;
        auto [lo,hi]=a[i];
        prefix+=lo;
        if(hi-lo>lmax)lmax=hi-lo,imax=i;
    }
    int next=min(a.empty()?D:a.back().hi,cap(D-prefix,dep));
    next=min(next,zmax*G);
    if(fit(a)){
      if(next<=H)return true;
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
int main(){
 int t,d,h,rows=0;
 cnt=0;
 while(cin>>t>>d>>h){
    assert(133<=t && t<=214 && 600<d && d<625 && 100<=h && h<=130);
    zmax=h;
    D=d*G;L=2*D-M;U=(2*M-2*D)/3;H=U-L;B=M-D;
    assert(solve({{t*G,(t+2)*G}}));
    rows++;
 }
 assert(cin.eof());
 cout<<"Level entries, interval boxes checked "<<rows<<" "<<cnt<<endl;
}
