// setcover.cpp : second exhaustive search, written separately from search.cpp by a reviewing AI agent. Instead of testing each word it
// solves a set cover: a word built from a shorter word b is good iff the gaps that receive the new letter have linear readings of b which
// together contain all (n-1)! orderings of the other letters.
// rec n L [v] : recursive search (v: every word found is tested again from the definition)
// brute n L   : plain brute force over all words up to renaming, from the definition (small n only)
// word W      : test of one word, letters 1..n
// ext W       : delete the most frequent letter of W, rebuild from that base, and see whether W is found again
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <unordered_set>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef string W;
static const int fact[9]={1,1,2,6,24,120,720,5040,40320};

// ---------- direct definition ----------
static bool subseq_rot(const W&w,int s,const int*p,int n){int L=w.size(),j=0;for(int i=0;i<L&&j<n;i++)if(w[(s+i)%L]==p[j])j++;return j==n;}
static bool good_direct(const W&w,int n){ // every permutation is a subsequence of some rotation
  static vector<vector<int>> perms[9]; static vector<int> ord[9];
  if(perms[n].empty()){vector<int>a(n);for(int i=0;i<n;i++)a[i]=i;do perms[n].push_back(a);while(next_permutation(a.begin(),a.end()));ord[n].resize(perms[n].size());for(size_t i=0;i<ord[n].size();i++)ord[n][i]=i;}
  int L=w.size(); auto&o=ord[n];
  for(size_t k=0;k<o.size();k++){const int*p=perms[n][o[k]].data();bool f=false;for(int s=0;s<L&&!f;s++)f=subseq_rot(w,s,p,n);
    if(!f){ if(k){swap(o[k],o[k/2]);} return false;}}   // reordering only; every permutation is still tried before accepting
  return true;}

// ---------- canonical form: least first-occurrence renaming over all rotations of w and of reversed w ----------
static W canon(const W&w){int L=w.size();W best,u(L,0);
  for(int d=0;d<2;d++)for(int s=0;s<L;s++){int nm[8];for(int i=0;i<8;i++)nm[i]=-1;int k=0;
    for(int i=0;i<L;i++){int x=w[d?((s-i)%L+L)%L:(s+i)%L];if(nm[x]<0)nm[x]=k++;u[i]=nm[x];}
    if(best.empty()||u<best)best=u;}
  return best;}

// ---------- recursive enumeration ----------
struct Bits{uint64_t v[12];};
static int NW; static Bits FULL;
static map<vector<int>,vector<W>> memo;
static long long nodes=0;
static int nx[64][8];
static void permdfs(int pos,int end,int used,int rem,int k,int&idx,Bits&B){
  if(!rem){B.v[idx>>6]|=1ULL<<(idx&63);idx++;return;}
  for(int a=0;a<k;a++)if(!(used>>a&1)){int y=nx[pos][a];if(y>=end)idx+=fact[rem-1];else permdfs(y+1,end,used|1<<a,rem-1,k,idx,B);}}
static bool isfull(const Bits&b){for(int i=0;i<NW;i++)if(b.v[i]!=FULL.v[i])return false;return true;}
struct Ctx{int n,L,c,m;const W*b;vector<Bits>F,Suf;int ch[32];int mult[32];unordered_set<W>*S;bool verify;};
static void emit(Ctx&C,int k){ // gaps ch[0..k-1], multiplicities mult[]
  W w;w.reserve(C.L);int j=0;for(int i=0;i<C.m;i++){if(j<k&&C.ch[j]==i){w.append(C.mult[j],(char)(C.n-1));j++;}w.push_back((*C.b)[i]);}
  if((int)w.size()!=C.L){fprintf(stderr,"length bug\n");exit(1);}
  if(C.verify&&!good_direct(w,C.n)){fprintf(stderr,"cover says good, direct says bad\n");exit(1);}
  C.S->insert(canon(w));}
static void comps(Ctx&C,int k,int i,int left){ // left copies for parts i..k-1, each >=1
  if(i==k-1){C.mult[i]=left;emit(C,k);return;}
  for(int t=1;t<=left-(k-1-i);t++){C.mult[i]=t;comps(C,k,i+1,left-t);}}
static void sub(Ctx&C,int g,int k,const Bits&cur){nodes++;
  if(k>=1&&isfull(cur))comps(C,k,0,C.c);
  if(k==C.c)return;
  for(int h=g;h<C.m;h++){ Bits t;bool ok=true;for(int i=0;i<NW;i++){t.v[i]=cur.v[i]|C.F[h].v[i];if((t.v[i]|C.Suf[h+1].v[i])!=FULL.v[i])ok=false;}
    // Suf[h+1] = union of F over gaps > h ; if even all later gaps cannot complete the cover, skip
    if(!ok){ // maybe t alone is not full but nothing later helps -> dead
      continue;}
    C.ch[k]=h;sub(C,h+1,k+1,t);}}
static void one_base(Ctx&C,const W&b){int m=C.m,k=C.n-1; C.b=&b;
      for(int a=0;a<k;a++)nx[2*m][a]=1000; for(int i=2*m-1;i>=0;i--){for(int a=0;a<k;a++)nx[i][a]=nx[i+1][a];nx[i][(int)b[i%m]]=i;}
      for(int g=0;g<m;g++){memset(&C.F[g],0,sizeof(Bits));int idx=0;permdfs(g,g+m,0,k,k,idx,C.F[g]);}
      memset(&C.Suf[m],0,sizeof(Bits));for(int g=m-1;g>=0;g--)for(int i=0;i<12;i++)C.Suf[g].v[i]=C.Suf[g+1].v[i]|C.F[g].v[i];
      NW=(fact[k]+63)/64; // (deeper gen calls above may have changed NW/FULL only before this loop)
      Bits z;memset(&z,0,sizeof z);sub(C,0,0,z);}
static const vector<W>& gen(int n,int L,int M,bool verify){vector<int>key{n,L,M};auto it=memo.find(key);if(it!=memo.end())return it->second;
  vector<W> r;
  if(n==1){if(L>=1&&L<=M)r.push_back(W(L,0));return memo[key]=r;}
  unordered_set<W>S;
  for(int c=(L+n-1)/n;c<=M&&c<=L-(n-1);c++){const vector<W>&B=gen(n-1,L-c,c,verify);int m=L-c,k=n-1;
    NW=(fact[k]+63)/64;memset(&FULL,0,sizeof FULL);for(int i=0;i<fact[k];i++)FULL.v[i>>6]|=1ULL<<(i&63);
    Ctx C;C.n=n;C.L=L;C.c=c;C.m=m;C.S=&S;C.verify=verify;C.F.resize(m);C.Suf.resize(m+1);
    for(const W&b:B) one_base(C,b);
  }
  r.assign(S.begin(),S.end());sort(r.begin(),r.end());
  printf("n=%d L=%d max<=%d classes=%zu\n",n,L,M,r.size());fflush(stdout);return memo[key]=r;}

int main(int ac,char**av){string mode=av[1];
  if(mode=="rec"){int n=atoi(av[2]),L=atoi(av[3]);bool ver=ac>4;const auto&r=gen(n,L,L,ver);printf("RESULT n=%d L=%d classes %zu nodes %lld\n",n,L,r.size(),nodes);
    for(size_t i=0;i<r.size()&&i<3;i++){for(char x:r[i])putchar('1'+x);puts("");}}
  else if(mode=="brute"){int n=atoi(av[2]),L=atoi(av[3]);unordered_map<W,int>cls;W w(L,0);long long tried=0,goodw=0;
    // all words up to renaming: restricted growth strings using exactly n letters
    vector<int>mx(L+1,0);int i=1;w[0]=0;mx[1]=1; // mx[i]=number of distinct letters in w[0..i-1]
    while(true){ if(i==L){ if(mx[L]==n){tried++;if(good_direct(w,n)){goodw++;int cnt[8]={0},m=0;for(char x:w)m=max(m,++cnt[(int)x]);cls[canon(w)]=m;}}
        // advance
        i--; while(i>0){int lim=min(mx[i],n-1); if(w[i]<lim){w[i]++;mx[i+1]=max(mx[i],w[i]+1);i++;break;} i--;} if(i==0)break; }
      else {w[i]=0;mx[i+1]=mx[i];i++;} }
    printf("BRUTE n=%d L=%d words(up to renaming)=%lld good=%lld classes=%zu\n",n,L,tried,goodw,cls.size());
    for(int M=1;M<=L;M++){int c=0;for(auto&kv:cls)if(kv.second<=M)c++;printf("n=%d L=%d max<=%d classes=%d\n",n,L,M,c);}}
  else if(mode=="word"){W w=av[2];int n=0;for(char&x:w){x-='1';n=max(n,x+1);}printf("%s n=%d L=%zu direct=%s\n",av[2],n,w.size(),good_direct(w,n)?"GOOD":"BAD");}
  else if(mode=="ext"){W w=av[2];int n=0;for(char&x:w){x-='1';n=max(n,x+1);}int L=w.size();int cnt[8]={0};for(char x:w)cnt[(int)x]++;int a=0;for(int i=0;i<n;i++)if(cnt[i]>cnt[a])a=i;
    W b;for(char x:w)if(x!=a)b.push_back(x==n-1?a:x); // delete letter a, rename letter n-1 to a
    int c=cnt[a],m=L-c,k=n-1;NW=(fact[k]+63)/64;memset(&FULL,0,sizeof FULL);for(int i=0;i<fact[k];i++)FULL.v[i>>6]|=1ULL<<(i&63);
    unordered_set<W>S;Ctx C;C.n=n;C.L=L;C.c=c;C.m=m;C.S=&S;C.verify=true;C.F.resize(m);C.Suf.resize(m+1);one_base(C,b);
    printf("ext: deleted %d copies, base length %d, classes rebuilt from this base: %zu (each re-verified by direct definition), original word among them: %s\n",c,m,S.size(),S.count(canon(w))?"YES":"NO");}
}
