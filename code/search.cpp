// search.cpp : exhaustive search for circular words (OEIS A373728).
// Fact used: take a good circular word on n letters of length L and delete all copies of a most frequent letter (c copies, c >= L/n).
// What is left is a good circular word on n-1 letters of length L-c in which every letter occurs at most c times.
// all(n,L,M) = all good words on n letters, length L, every letter at most M times, one per class (rotation, reflection, renaming).
// Test of a word: the n! orderings are tried one by one, those that failed recently first (greedy matching from every start).
// use: search n L [shard nshards]   (the shard cuts only the last level; every shard must report 0 classes to exclude length L)
#include <iostream>
#include <array>
#include <cstdlib>
#include <vector>
#include <string>
#include <set>
#include <map>
#include <tuple>
#include <numeric>
#include <algorithm>
#include <cstdint>
#include <cstring>
using namespace std;
struct Perms{ int n; vector<array<uint8_t,8>> p; vector<int> order; uint64_t asked=0;
  Perms(int n):n(n){ array<uint8_t,8> a{}; for(int i=0;i<n;i++)a[i]=i; do p.push_back(a); while(next_permutation(a.begin(),a.begin()+n)); order.resize(p.size()); iota(order.begin(),order.end(),0);}
  // next occurrence table on the doubled word: nxt[pos][letter] = first index >= pos holding the letter
  bool good(const uint8_t*w,int L){ asked++; static uint8_t nxt[130][8]; for(int a=0;a<n;a++)nxt[2*L][a]=255;
    for(int i=2*L-1;i>=0;i--){ memcpy(nxt[i],nxt[i+1],8); nxt[i][w[i%L]]=i; }
    for(size_t k=0;k<order.size();k++){ const auto&q=p[order[k]]; bool found=false;
      for(int s=0;s<L&&!found;s++){ if(w[s]!=q[0])continue; int x=s+1,j=1; for(;j<n;j++){ int y=nxt[x][q[j]]; if(y>=s+L)break; x=y+1; } found=(j==n); }
      if(!found){ if(k){ int v=order[k]; size_t t=k/2; for(size_t z=k;z>t;z--)order[z]=order[z-1]; order[t]=v; } return false; } }
    return true; } };
map<int,Perms*> PP; Perms& P(int n){ auto&x=PP[n]; if(!x)x=new Perms(n); return *x; }
string normal(const string&w){ int L=w.size(); string best; for(int r=0;r<2;r++){ string v=w; if(r)reverse(v.begin(),v.end()); v+=v;
  for(int s=0;s<L;s++){ string u=v.substr(s,L); int name[8]; fill(name,name+8,-1); int k=0; for(char&c:u){ int&z=name[(int)c]; if(z<0)z=k++; c=z; } if(best.empty()||u<best)best=u; } } return best; }
map<tuple<int,int,int>,vector<string>> done_; int SH=0,NS=1;
const vector<string>& all(int n,int L,int M,bool top=false){ auto key=make_tuple(n,L,M); auto it=done_.find(key); if(it!=done_.end())return it->second;
  set<string> S;
  if(n==1){ if(L>=1&&L<=M)S.insert(string(L,'\0')); }
  else for(int c=(L+n-1)/n;c<=min(M,L-n+1);c++){ const auto&B=all(n-1,L-c,c); int m=L-c; uint8_t w[64];
    for(size_t b=0;b<B.size();b++){ if(top&&(int)(b%NS)!=SH)continue;
      // choose the set of positions (0 = position 0 of the word is free to be the new letter) of the c new letters among L places, up to rotation of the word
      vector<int> pos(c); iota(pos.begin(),pos.end(),0);
      while(true){ { int j=0,i=0; for(int t=0;t<L;t++){ if(j<c&&pos[j]==t){w[t]=n-1;j++;} else w[t]=B[b][i++]; }
          if(w[L-1]!=n-1 && P(n).good(w,L)) S.insert(normal(string((char*)w,L))); }      // words ending in the new letter are rotations of words that do not
        int z=c-1; while(z>=0&&pos[z]==L-c+z)z--; if(z<0)break; pos[z]++; for(int y=z+1;y<c;y++)pos[y]=pos[y-1]+1; } } }
  vector<string> r(S.begin(),S.end()); cout<<"n="<<n<<" L="<<L<<" max<="<<M<<" classes="<<r.size()<<" tests="<<P(n).asked<<endl; return done_[key]=r; }
int main(int a,char**v){ int n=atoi(v[1]),L=atoi(v[2]); if(a>4){SH=atoi(v[3]);NS=atoi(v[4]);} const auto&r=all(n,L,L,true); cout<<"RESULT n="<<n<<" L="<<L<<" shard "<<SH<<"/"<<NS<<" classes "<<r.size()<<endl;
  for(size_t i=0;i<r.size()&&i<5;i++){ for(char c:r[i])cout<<char('1'+c); cout<<endl; } }
