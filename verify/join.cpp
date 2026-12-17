// Exhaustive ideal and unit join. All comparisons in the quadratic field are exact.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <charconv>
#include <string_view>
#ifdef NDEBUG
#error Assertions required
#endif
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using I = __int128_t;
using U = uint64_t;
using L = int64_t;
struct Z { L a,b; };
int D,t,c,k,s,Q;
L B;
I bound;
Z eps,inv,delta;
int q0,r0;
L narrow(I a) { assert(a>=INT64_MIN && a<=INT64_MAX); return L(a); }
Z operator-(Z x){return {-x.a,-x.b};}
Z operator+(Z x,Z y){return {x.a+y.a,x.b+y.b};}
Z operator*(Z x,Z y){
    I a=x.a,b=x.b;
    return {narrow(a*y.a+c*b*y.b),narrow(a*y.b+b*y.a+t*b*y.b)};
}
Z bar(Z x){return {x.a+t*x.b,-x.b};}
I mag(I x){return x<0?-x:x;}
I norm(Z x){return mag(I(x.a)*(x.a+t*x.b)-I(c)*x.b*x.b);}
bool pos(Z x){
    I a=2*I(x.a)+t*x.b,b=x.b;
    if(!b)return a>0;
    if(!a || (a>0)==(b>0))return b>0;
    return (a*a>D*b*b)==(a>0);
}
Z abs1(Z x){return pos(x)?x:-x;}
bool secondOK(Z x){return !pos(abs1(bar(x))+Z{-B,0});}
bool lower(Z x){return !pos(abs1(bar(x))+-x);}
Z reduceUnit(Z x){
    x=abs1(x);
    while(!lower(x))x=x*eps;
    while(lower(x*inv))x=x*inv;
    return x;
}
Z cancel(Z x){
    I n=I(q0)*q0;
    Z v=x*bar(delta);
    if((delta*bar(delta)).a<0)v=-v;
    assert(v.a%n==0 && v.b%n==0);
    return {narrow(v.a/n),narrow(v.b/n)};
}
I gcd128(I a,I b){while(b){I u=a%b;a=b;b=u;}return a;}
bool coprime(Z x,Z y){
    I g=gcd128(norm(x),norm(y));
    return gcd128(gcd128(g,mag(I(x.a)*y.b-I(x.b)*y.a)),
                  mag(I(x.a)*(y.a+t*y.b)-I(c)*x.b*y.b))==1;
}
struct Prime{int q,p,r,bit;Z pi;}; // r=-1 indicates an inert prime
vector<Prime> primes;
vector<Z> anchors;
U digest=0,nodes=0;
I power(int p,int j){I z=1;while(j-->0)z*=p;return z;}
void generate(size_t start,I n,Z a,int bit){
    nodes++;
    assert(norm(a)==n*(bit?q0:1));
    if(!bit){
        Z x=a;
        while(pos(Z{B,0}+-x))x=x*eps;
        assert(secondOK(x) && pos(Z{B,0}*eps+-x));
        anchors.push_back(x);
        digest+=U(n);
    }
    for(size_t i=start;i<primes.size();i++){
        auto [q,p,r,h,g]=primes[i];
        if(power(q,k)>bound/n)break;
        I m=n;
        Z b=a;
        int state=bit;
        for(int j=1;m<=bound/q;j++){
            m*=q;
            b=b*g;
            if(state&&h)b=cancel(b);
            b=reduceUnit(b);
            state^=h;
            if(j>=k)generate(i+1,m,b,state);
        }
    }
}
L residue(I x,L n){L u=x%n;return u<0?u+n:u;}
int modpow(L a,int j,int p){
    L v=1;
    for(;j;j>>=1,a=a*a%p)if(j&1)v=v*a%p;
    return int(v);
}
void ideals(){
    vector<bool> prime(Q+1,true);
    for(int p=2;p<=Q;p++)if(prime[p])
        for(int j=p+p;j<=Q;j+=p)prime[j]=false;
    vector<vector<int>> seen(Q+1);
    // In the half-open strip, b is nonnegative, |x1|<17 sqrt(q0 Q).
    int R=1;
    while(I(R)*R<17*17*q0*Q)R++;
    for(int b=0;b<=R/3;b++)for(int a=-b;a<=2*R;a++){
        Z x{a,b};
        I normx=norm(x);
        if(normx<2||normx>q0*Q)continue;
        int bit=normx%q0==0 && (a+r0*b)%q0==0;
        int p=int(normx)/(bit?q0:1);
        if(p<2||p>Q||!prime[p]||!pos(x)||!lower(x)||lower(x*inv))continue;
        int r;
        if(b%p==0){
            assert(bit&&p==q0);
            r=residue(t-r0,p);
        }else r=residue(-I(a)*modpow(b,p-2,p),p);
        assert((I(r)*r-t*r-c)%p==0);
        auto &v=seen[p];
        assert(find(v.begin(),v.end(),r)==v.end());
        v.push_back(r);
        primes.push_back({p,p,r,bit,x});
    }
    for(int p=2;p<=Q;p++)if(prime[p]){
        int roots=D%p==0?1:p==2?(D%8==1?2:0):(modpow(D,(p-1)/2,p)==1?2:0);
        assert(int(seen[p].size())==roots);
        if(!roots && p<=Q/p)primes.push_back({p*p,p,-1,0,{p,0}});
    }
    sort(primes.begin(),primes.end(),[](Prime a,Prime b){
        return tie(a.q,a.r)<tie(b.q,b.r);});
    generate(0,1,{1,0},0);
}
// Unsigned overflow is intentional. Hashes are additive, and only reject misses.
U key(Z x){return U(x.a)*0x9e3779b97f4a7c15ULL+U(x.b)*0xd6e8feb86659fd93ULL;}
struct Item{U h;Z x;};
bool byhash(Item a,Item b){return a.h<b.h;}
struct Buckets{
    vector<Item> items;
    vector<size_t> ends;
    explicit Buckets(size_t m):ends(m+1){}
    void add(Z x, size_t i){items.push_back({U(i),x});ends[i+1]++;}
    void arrange(){
        for(size_t i=1;i<ends.size();i++)ends[i]+=ends[i-1];
        vector<size_t> ptr=ends;
        for(size_t i=0;i+1<ends.size();i++){
            while(ptr[i]<ends[i+1]){
                auto &u=items[ptr[i]];
                size_t j=u.h;
                u.h=key(u.x);
                auto at=ptr[j]++;
                if(j!=i)swap(u,items[at]);
            }
            if(ends[i+1]-ends[i]>256)
                sort(items.begin()+ends[i],items.begin()+ends[i+1],byhash);
        }
    }
};
U pairs=0,hits=0,raw=0;
vector<Item> target;
vector<uint32_t> offsets;
constexpr unsigned PAGE=20;
void check(Z x,Z y,U h){
    unsigned j=h>>(64-PAGE);
    for(size_t i=offsets[j];i<offsets[j+1];i++){
        if(target[i].h!=h)continue;
        Z z=target[i].x;
        if(x.a+y.a!=z.a||x.b+y.b!=z.b)continue;
        hits++;
        if(!coprime(x,y))continue;
        raw++;
        cout<<"hit "<<x.a<<" "<<x.b<<" "<<y.a<<" "<<y.b<<" "<<-z.a<<" "<<-z.b<<"\n";
    }
}
void match(Buckets& a,Buckets& b){
    if(target.empty())return;
    a.arrange();b.arrange();
    assert(target.size() < UINT32_MAX);
    offsets.assign((1<<PAGE)+1,0);
    sort(target.begin(),target.end(),byhash);
    for(auto &z:target)offsets[1+(z.h>>(64-PAGE))]++;
    for(size_t i=1;i<offsets.size();i++)offsets[i]+=offsets[i-1];
    // Visit short intervals of the cyclic key in order of the sum of
    // the two page indices. The carry can only move to the next page.
    constexpr int P=29,H=9,A=1<<H;
    auto secondary=[](U h){return unsigned((h>>(64-H))<<(P-H))|(unsigned(h>>9)&((1u<<(P-H))-1));};
    if(a.items.size()<2000){
        for(size_t l=0;l+1<a.ends.size();l++){
            pairs+=(a.ends[l+1]-a.ends[l])*(b.ends[l+1]-b.ends[l]);
            for(size_t i=a.ends[l];i<a.ends[l+1];i++)
                for(size_t j=b.ends[l];j<b.ends[l+1];j++)
                    check(a.items[i].x,b.items[j].x,a.items[i].h+b.items[j].h);
        }
        return;
    }
    vector<U> f(1u<<(P-6)),g(1u<<(P-6));
    for(auto &z:target){
        unsigned j=z.h>>(64-P),v=secondary(z.h);
        f[j>>6]|=1ULL<<(j&63);g[v>>6]|=1ULL<<(v&63);
    }
    vector<U> keys;
    for(auto &v:b.items)keys.push_back(v.h);
    auto scan=[&](size_t ap,size_t ae,size_t bp,size_t be){
        if(ap==ae||bp==be)return;
        for(size_t m=ap;m<ae;m++){
            U x=a.items[m].h;
            for(size_t n=bp;n<be;n++){
                U h=x+keys[n];
                unsigned p=h>>(64-P);
                if(((f[p>>6]>>(p&63))&1)==0)continue;
                unsigned q=secondary(h);
                if((g[q>>6]>>(q&63))&1)check(a.items[m].x,b.items[n].x,h);
            }
        }
    };
    vector<size_t> first,second;
    bool blocked=a.ends.size()<=1025 && a.items.size()>2000;
    auto pages=[](vector<size_t>& index,Buckets& u,size_t l){
        size_t i=u.ends[l],end=u.ends[l+1];
        if(end-i<=256)sort(u.items.begin()+i,u.items.begin()+end,byhash);
        for(unsigned j=0;j<A;j++){
            index.push_back(i);
            while(i<end && u.items[i].h>>(64-H)==j)i++;
        }
        index.push_back(end);
    };
    for(size_t l=0;l+1<a.ends.size();l++){
        size_t ap=a.ends[l],ae=a.ends[l+1],bp=b.ends[l],be=b.ends[l+1];
        pairs+=(ae-ap)*(be-bp);
        if(!blocked){scan(ap,ae,bp,be);continue;}
        pages(first,a,l);pages(second,b,l);
        for(size_t i=bp;i<be;i++)keys[i]=b.items[i].h;
    }
    if(!blocked)return;
    for(unsigned z=0;z<A;z++)for(size_t start=0;start<first.size();start+=A+1){
        if(first[start]==first[start+A])continue;
        for(unsigned j=0;j<A;j++){
            size_t x=start+j,y=start+((z-j)&(A-1));
            scan(first[x],first[x+1],second[y],second[y+1]);
        }
    }
}
bool dividesPrime(Prime P,Z x){
    if(P.r<0)return x.a%P.p==0 && x.b%P.p==0;
    return (x.a+I(P.r)*x.b)%P.p==0;
}
void branch(Prime P,const vector<Z>& left,const vector<Z>& right,const vector<Z>& sums){
    if(left.empty()||right.empty()||sums.empty())return;
    L p=P.p,r=P.r;
    L n=narrow(power(P.q,k)),d=1;
    if(r<0){d=narrow(power(p,k));r=0;}
    else if(D%p==0)d=narrow(power(p,k/2));
    else for(L m=p;m<n;m*=p){
        while((r*r-t*r-c)%(m*p))r+=m;
        assert(r<m*p);
    }
    auto slot=[&](Z x){
        return residue(x.a+I(r)*x.b,n/d)*d+residue(x.b,d);
    };
    Buckets xs(n),ys(n);
    target.clear();
    for(Z x:sums){
        auto record=[](Z z){target.push_back({key(z),z});target.push_back({key(-z),-z});};
        if(!pos(x+Z{-2*B,0}))record(x*eps);
        for(Z y=x;secondOK(y);y=y*inv)record(y);
    }
    for(Z x:left)xs.add(x,slot(x));
    for(Z x:right){
        for(Z y=x;secondOK(y);y=y*inv){
            ys.add(-y,slot(y));
            if(P.q>1)ys.add(y,slot(-y));
        }
    }
    U before=pairs;
    match(xs,ys);
    cerr<<"q="<<P.q<<" target="<<target.size()<<" pairs="<<pairs-before<<'\n';
}
// Partition by the first small prime on the support. A binary prime
// is compulsory, so the first branch alone suffices when it exists.
void search(){
    for(auto p:primes){
        if(p.q>19)break;
        vector<Z> sums;
        size_t keep=0;
        for(Z x:anchors){
            if(dividesPrime(p,x))sums.push_back(x);
            else anchors[keep++]=x;
        }
        anchors.resize(keep);
        branch(p,anchors,anchors,sums);
        if(p.q==2)return;
    }
    branch({1,1,0,0,{1,0}},anchors,anchors,anchors);
}
int number(string_view s){
    int n=0;
    auto [p,e]=from_chars(s.begin(),s.end(),n);
    if(e!=errc{} || p!=s.end())return -1;
    return n;
}
int main(int argc,char**argv){
    if(argc!=4 && argc!=5)return 2;
    D=number(argv[1]);k=number(argv[2]);s=number(argv[3]);
    if(s<1 || !((k==5 && s<=42)||(k>=2 && k<=4 && s<=9)))return 2;
    t=D%2;c=D/4;
    q0=2;r0=0;delta={2,0};
    switch(D){
       case 40:eps={3,1};break;
       case 60:eps={4,1};r0=1;break;
       case 65:eps={7,2};delta={4,1};break;
       case 85:eps={4,1};q0=3;delta={3,1};break;
       case 104:eps={5,1};break;
       default:return 2;}
    inv=bar(eps);assert(norm(eps)==1);if((eps*inv).a<0)inv=-inv;
    B=1LL<<s;bound=I(B)*B;
    Q=1;while(power(Q+1,k)<=bound)Q++;
    ideals();
    size_t total=anchors.size();
    if(argc==5){
        static_assert(sizeof(Z)==16);
        ofstream data(argv[4],ios::binary);
        data.write(reinterpret_cast<const char*>(anchors.data()),total*sizeof(Z));
        data.close();
        assert(data.good());
    }
    cerr<<"ideals="<<total<<"\n";
    search();
    cout<<"join "<<D<<" "<<k<<" "<<s<<" "<<primes.size()<<" "<<nodes<<" "<<total<<" "<<digest<<" "<<pairs<<" "<<hits<<" "<<raw<<'\n';
}
