// Erdos #1204: exact minimal sum S(k) of an admissible k-set (0 in S wlog).
// Branch and bound over residue classes r_q != 0 avoided mod primes q <= k.
// usage: ./s1204 k [best_start]   (proves S(k); prints one optimal witness)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define M 8192
#define WD (M/64)
typedef unsigned long long u64;
static int K, np, pr[200];
static long long best; static int bestset[400]; static long long nodes=0;
static int greedy(int k,int *out){ // greedy admissible sequence prefix
  int n=0,cnt=0; static int cls[200][300];
  memset(cls,0,sizeof cls);
  for(int x=0;cnt<k;x++){
    int ok=1;
    for(int i=0;i<np;i++){int p=pr[i]; if(p>cnt+1) break; if(!cls[i][x%p]){ int h=0; for(int c=0;c<p;c++) h+= (cls[i][c]>0)||c==x%p; if(h==p){ok=0;break;} }}
    if(ok){ out[cnt++]=x; for(int i=0;i<np;i++) cls[i][x%pr[i]]++; }
  } (void)n; return cnt;
}
static void rec(u64 *T, unsigned char *asg){
  nodes++;
  static int Lbuf[64][M]; int depth=0; for(int i=0;i<np;i++) depth+=asg[i];
  int *L=Lbuf[depth]; int nl=0;
  for(int w=0;w<WD;w++){ u64 b=T[w]; while(b){ int t=__builtin_ctzll(b); L[nl++]=w*64+t; b&=b-1; } }
  long long S=0; for(int i=0;i<K&&i<nl;i++) S+=L[i];
  if(nl<K){ S+=(long long)(K-nl)*M; if(S<best){fprintf(stderr,"window too small\n"); exit(2);} return; } // missing elements are >= M
  if(S>=best) return;
  // find violated primes and child bounds
  int bq=-1, bns=1<<30; static long long cb[64][300]; static int cc[64][300];
  long long *cbd=cb[depth]; int *ccd=cc[depth];
  long long tmpb[300]; int tmpc[300];
  for(int i=0;i<np;i++){ if(asg[i]) continue; int q=pr[i];
    static int cnt[300]; static long long sm[300];
    for(int c=0;c<q;c++){cnt[c]=0;sm[c]=0;}
    for(int j=0;j<K;j++){int c=L[j]%q; cnt[c]++; sm[c]+=L[j];}
    int hit=0; for(int c=0;c<q;c++) hit+=cnt[c]>0;
    if(hit<q) continue;
    int ns=0;
    for(int c=1;c<q;c++){
      long long nsum=S-sm[c]; int need=cnt[c]; int j=K;
      while(need>0 && j<nl){ if(L[j]%q!=c){nsum+=L[j];need--;} j++; }
      nsum+=(long long)need*M; // elements beyond the window are >= M (valid lower bound)
      if(nsum<best){ tmpb[ns]=nsum; tmpc[ns]=c; ns++; }
    }
    if(ns<bns){ bns=ns; bq=i; memcpy(cbd,tmpb,ns*sizeof(long long)); memcpy(ccd,tmpc,ns*sizeof(int)); if(ns==0) break; }
  }
  if(bq<0){ // leaf: W admissible
    best=S; for(int i=0;i<K;i++) bestset[i]=L[i];
    fprintf(stderr,"  improved %lld nodes=%lld\n",best,nodes); return; }
  if(bns==0) return;
  // order children by bound
  int ord[300]; for(int i=0;i<bns;i++) ord[i]=i;
  for(int i=1;i<bns;i++){int x=ord[i],j=i; while(j>0&&cbd[ord[j-1]]>cbd[x]){ord[j]=ord[j-1];j--;} ord[j]=x;}
  long long bnd[300]; int cls[300]; for(int i=0;i<bns;i++){bnd[i]=cbd[ord[i]]; cls[i]=ccd[ord[i]];}
  int q=pr[bq]; u64 T2[WD];
  for(int t=0;t<bns;t++){
    if(bnd[t]>=best) break;
    memcpy(T2,T,sizeof T2);
    for(int x=cls[t];x<M;x+=q) T2[x>>6]&=~(1ULL<<(x&63));
    asg[bq]=1; rec(T2,asg); asg[bq]=0;
  }
}
int main(int argc,char**argv){
  K=atoi(argv[1]);
  for(int p=2;p<=K;p++){int ok=1; for(int d=2;d*d<=p;d++) if(p%d==0){ok=0;break;} if(ok) pr[np++]=p;}
  int g[400]; greedy(K,g); long long G=0; for(int i=0;i<K;i++) G+=g[i];
  best = (argc>2)? atoll(argv[2]) : G+1;   // search for sums < best
  if(best==G+1) for(int i=0;i<K;i++) bestset[i]=g[i];
  if(g[K-1]>=M/2){fprintf(stderr,"M too small\n");return 2;}
  u64 T[WD]; memset(T,0xff,sizeof T); unsigned char asg[200]={0};
  rec(T,asg);
  printf("k=%d S=%lld G=%lld nodes=%lld set=",K,best,G,nodes);
  for(int i=0;i<K;i++) printf("%d%c",bestset[i],i+1<K?',':'\n');
  return 0;
}
