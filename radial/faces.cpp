#include <cstdio>
/* Integer interpolation of three angular terms. The caller supplies
 lower univariate tables and a lower table for acos. */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
using i64 = int64_t;
using wide = __int128;
constexpr int G = 2048, M = 65536;
constexpr i64 S = 1LL << 28, L = 1LL << 30;
static_assert(L % M == 0);
#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using namespace std;
constexpr int K = 4;
constexpr i64 A = 1000000000000;
using u64 = uint64_t;
struct Bound {
  const i64 *T,*V,*Y,*p,*labels[3];
  const i64 den=2LL*1000000*G*G;
  int counts[3],mode,M2,sort;
  i64 tol;
  u64 leaves=0;
  i64 hint=INT64_MAX,lower=INT64_MAX;
  static i64 ceilq(wide x, i64 n) {
    assert(n > 0);
    return i64((x + (x > 0 ? n - 1 : 0)) / n);
  }
  static constexpr int stride = 8;
  i64 angle(int i, int j, int k) const {
    wide a = wide(T[i]) * den - wide(T[j]) * T[k];
    wide b = wide(V[j] + (a < 0)) * (V[k] + (a < 0));
    // Upper directed division, C++ truncates towards zero.
    wide c = (L * a + (a > 0 ? b - 1 : 0)) / b;
    assert(c >= -L && c < L);
    i64 x = i64(c) + L, span = L / M;
    i64 l = x / span, w = x % span;
    // |acos''|<1600 on [-.996,.996].
    assert(1000 * std::abs(l - M) <= 996 * M &&
           1000 * std::abs(l + 1 - M) <= 996 * M);
    return (Y[l] * (span - w) + Y[l + 1] * w) / span - 13;
  }


  i64 point(int x,int y,int z) const {
    const int idx[]={x,y,z};
    const i64 *g[]={p+stride*x,p+stride*y,p+stride*z};
    i64 length[3],hinge[3];
    for(int i=0;i<3;i++){length[i]=g[i][0];hinge[i]=g[i][1];}
    i64 score=0;
    for(int i=0;i<3;i++){
      int j=(i+1)%3,k=(i+2)%3;
      i64 q=angle(idx[i],idx[j],idx[k]);
      i64 h=(hinge[j]+hinge[k])*(mode?-1:1)+(mode?0:2);
      wide largest=-wide(A)*S*1000;
      for(int a=0;a<counts[i];a++){
        const i64 *row=labels[i]+3*a;
        largest=max(largest,wide(row[0])*S+wide(row[1])*q+wide(row[2])*h);
      }
      score+=g[i][5+i]-ceilq(largest,A);
      i64 total=length[j]*length[j]+length[k]*length[k];
      score+=g[i][2]-ceilq(wide(g[i][3])*total,1000000LL*G*G);
      if(mode&&i==0){
        i64 a=total-length[0]*length[0];
        score-=ceilq(wide(g[0][4]+(a>0))*a,length[1]*length[2]);
      }
    }
    return score;
  }
  void visit(int i,int j,int k,int n){
    if((sort&&j<k)||(sort==2&&i<j))return;
    i64 m=INT64_MAX;
    for(int x=i;x<=i+n;x+=n)
      for(int y=j;y<=j+n;y+=n)
        for(int z=k;z<=k+n;z+=n)m=min(m,point(x,y,z));
    hint=min(hint,m);
    i64 loss=ceilq(wide(M2)*((3-mode)*319*319+mode*186*186)*n*n*S,8000000LL*G*G);
    if(n==1||m-loss>=hint-tol){
       lower=min(lower,m-loss);leaves++;return;
    }
    for(int a:{0,n/2})for(int b:{0,n/2})for(int c:{0,n/2})visit(i+a,j+b,k+c,n/2);
  }
};
extern "C" i64 verify(const i64 *T,const i64 *V,const i64 *Y,const i64 *grid,
 const i64 *labels,const i64 *count,int mode,int M2,int sort,i64 tol,u64 *leaves){
 assert((mode==0||mode==1)&&M2>0&&M2<10000&&sort>=0&&sort<=2&&tol>0&&tol<S);
 Bound s{};
 s.T=T;s.V=V;s.Y=Y;s.p=grid;s.mode=mode;s.M2=M2;s.sort=sort;s.tol=tol;
 for(int k=0;k<3;k++){
   assert(0<count[k]&&count[k]<=100);
   s.labels[k]=labels;s.counts[k]=count[k];
   for(int a=0;a<count[k];a++){
     assert(labels[0]>=-64*A&&labels[0]<=64*A&&labels[1]>=-2*A&&labels[1]<=0&&labels[2]>=0&&labels[2]<=A);
     labels+=3;
   }
 }
 for(int i=0;i<2*(G+1);i++){
   const i64 *r=grid+i*Bound::stride;
   assert(r[0]>0&&r[0]<3000000);
   for(int j=1;j<8;j++)assert(r[j]>=-64*S&&r[j]<=64*S);
 }
 s.visit(mode*(G+1),0,0,G);
 assert(s.lower<INT64_MAX&&s.leaves>0);
 *leaves=s.leaves;return s.lower;
}
