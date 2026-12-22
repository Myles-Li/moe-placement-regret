// EF128 replay kernels. Compile as C++17. Input arrives over stdin from access_replay.py.
// The three rank dictionaries below are alternatives. Verification builds all of them.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <memory>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
using namespace std;
using Byte = uint8_t;
using Row = array<Byte,4>;
using Layout = array<Byte,64>; // device numbers on input, one-hot masks in kernels
using Blob = array<Byte,3648>;
using Dense = array<Byte,635376>;
using Ranks = array<uint32_t,2048>;
using IDs = array<Row,2048>;
using Masks = array<uint64_t,2048>;
using IDBook = array<Row,635376>;
using MaskBook = array<uint64_t,635376>;
using Boards = array<uint64_t,4>;
constexpr int K=635376;
constexpr Byte pop[16]={0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4};
constexpr int choose(int n,int k){
    int v=1;
    for(int i=1;i<=k;i++) v=v*(n+1-i)/i;
    return v;
}
constexpr auto make_binom(){
    array<array<int,64>,5> t{};
    for(int k=1;k<=4;k++) for(int i=0;i<64;i++) t[k][i]=choose(i,k);
    return t;
}
constexpr auto C=make_binom();
static_assert(choose(64,4)==K && sizeof(Row)==4);
void need(bool b){if(!b) throw runtime_error("invalid payload, input or cross-check");}
Row inverse(int r){
    Row x{};
    for(int k=4;k>1;k--){
        auto a=C[k].begin();
        int i=int(upper_bound(a,a+64,r)-a)-1;
        x[k-1]=Byte(i);
        r-=C[k][i];
    }
    x[0]=Byte(r);
    return x;
}
int cost(const Layout& l,const Row& x){
    return pop[l[x[0]]|l[x[1]]|l[x[2]]|l[x[3]]];
}
Boards boards(const Layout& l){
    Boards b{};
    for(int j=0;j<64;j++) for(int d=0;d<4;d++)
        if(l[j]==(1<<d)) b[d]|=uint64_t(1)<<j;
    return b;
}
int cost(const Boards& b,uint64_t x){
    return int(bool(x&b[0]))+int(bool(x&b[1]))+int(bool(x&b[2]))+int(bool(x&b[3]));
}
template<class F> void enumerate(F put){
    int r=0;
    for(Byte d=3;d<64;d++) for(Byte c=2;c<d;c++)
        for(Byte b=1;b<c;b++) for(Byte a=0;a<b;a++) put(r++,Row{a,b,c,d});
}
void build(IDBook& t){enumerate([&](int r,Row x){t[r]=x;});}
void build(MaskBook& t){
    enumerate([&](int r,Row x){
        uint64_t m=0;
        for(Byte e:x) m|=uint64_t(1)<<e;
        t[r]=m;
    });
}
void build(Dense& t,const Layout& l){
    enumerate([&](int r,Row x){t[r]=Byte(cost(l,x));});
}

// Stream ranks from 16 independent 228-byte blocks. Emit immediately or materialize.
template<class F> void scan(const Blob& blob,F emit){
    for(int block=0;block<16;block++){
        auto p=blob.data()+228*block;
        int i=0,prev=-1;
        for(int j=0;j<36;j++){
            unsigned v=p[192+j];
            for(int k=0;v;k++,v>>=1) if(v&1){
                need(i<128);
                int at=3*i/2;
                int low=((p[at]+256*p[at+1])>>(4*(i&1)))&4095;
                int r=((8*j+k-i)<<12)+low;
                need(prev<=r && r<K);
                prev=r;
                emit(block*128+i,r);
                i++;
            }
        }
        need(i==128);
    }
}
struct Item { Blob blob; array<Layout,19> rows; };
template<class T> void input(T& x){
    need(bool(cin.read(reinterpret_cast<char*>(x.data()),sizeof(x))));
}
void layout(Layout& l){
    input(l);
    for(int d=0;d<4;d++) need(count(l.begin(),l.end(),d)==16);
    for(auto& a:l) a=Byte(1<<a);
}
struct Books {
    unique_ptr<IDBook> id{new IDBook};
    unique_ptr<MaskBook> mask{new MaskBook};
    unique_ptr<Dense> tab{new Dense};
};
void verify(const vector<Item>& data,Books& t){
    build(*t.id); build(*t.mask);
    auto& test=data.front().rows[0];
    auto b0=boards(test);
    build(*t.tab,test);
    for(int r=0;r<K;r++){
        auto x=inverse(r);
        need(x==(*t.id)[r] && x[0]+C[2][x[1]]+C[3][x[2]]+C[4][x[3]]==r);
        uint64_t m=0;
        for(auto e:x) m|=uint64_t(1)<<e;
        need(m==(*t.mask)[r] && cost(b0,m)==(*t.tab)[r] && cost(test,x)==(*t.tab)[r]);
    }
    for(const auto& f:data){
        Ranks r{};
        scan(f.blob,[&](int i,int u){r[i]=u;});
        for(auto& l:f.rows){
            build(*t.tab,l);
            auto b=boards(l);
            array<int,16> sums{};
            scan(f.blob,[&](int i,int u){
                auto x=inverse(u);
                int v=(*t.tab)[u];
                need(u==int(r[i]) && v==cost(l,x) && v==cost(l,(*t.id)[u]) && v==cost(b,(*t.mask)[u]));
                sums[i/128]+=v;
            });
            for(auto v:sums) cout<<v<<" ";
            cout<<"\n";
        }
    }
}

#ifdef _MSC_VER
#define NOINLINE __declspec(noinline)
#else
#define NOINLINE __attribute__((noinline))
#endif
// Prevent reusing a complete score across repeated runs of the same input.
volatile uint64_t sink=0;
enum Mode {Search, Dictionary, Intersect, DenseSum};
const char* names[]={"binary","idbook","mask","dense"};
struct Cache { IDs ids; Masks masks; Ranks ranks; };
template<Mode mode> void prepare(const Blob& blob,const Books& t,Cache& c){
    scan(blob,[&](int i,int r){
        if constexpr(mode==Search) c.ids[i]=inverse(r);
        if constexpr(mode==Dictionary) c.ids[i]=(*t.id)[r];
        if constexpr(mode==Intersect) c.masks[i]=(*t.mask)[r];
        if constexpr(mode==DenseSum) c.ranks[i]=r;
    });
}
template<Mode mode> NOINLINE int query(const Cache& c,const Layout& l,const Boards& b,const Books& t){
    int s=0;
    if constexpr(mode==DenseSum) for(auto r:c.ranks) s+=(*t.tab)[r];
    if constexpr(mode==Intersect) for(auto x:c.masks) s+=cost(b,x);
    if constexpr(mode==Dictionary || mode==Search) for(auto& x:c.ids) s+=cost(l,x);
    return s;
}
template<Mode mode> NOINLINE int stream(const Blob& blob,const Layout& l,const Boards& b,const Books& t){
    int s=0;
    scan(blob,[&](int,int r){
        if constexpr(mode==Search) s+=cost(l,inverse(r));
        if constexpr(mode==Dictionary) s+=cost(l,(*t.id)[r]);
        if constexpr(mode==Intersect) s+=cost(b,(*t.mask)[r]);
        if constexpr(mode==DenseSum) s+=(*t.tab)[r];
    });
    return s;
}
struct Trial { string label; int layouts, frames; bool cached, fixed; int loops; bool rebuild=false; };
const Trial cases[]={
    {"cold1",1,1,false,false,1,true}, {"cold8",8,1,false,false,1,true},
    {"one",1,1,false,false,8}, {"eight",8,1,false,false,2},
    {"reuse12",1,12,false,false,1}, {"reuse192",1,192,false,false,1},
    {"reuse768",1,768,false,false,1},
    {"resident8",8,1,true,false,4}, {"ready",1,1,true,true,128}
};
// Each trial uses the same public bank of distinct partitions.
// All dictionaries and scratch arrays have already been allocated.
template<Mode mode>
NOINLINE int run(const Trial& a,int j,const vector<Item>& f,const array<Layout,8>& bank,
                 const vector<Cache>& cache,Books& t,const Boards& ready){
    Cache work;
    Boards b{};
    int total=0;
    int ix=j%12;
    if(a.rebuild){
        if constexpr(mode==Dictionary) build(*t.id);
        if constexpr(mode==Intersect) build(*t.mask);
    }
    if(a.layouts>1 && !a.cached) prepare<mode>(f[ix].blob,t,work);
    for(int k=0;k<a.layouts;k++){
        const auto& l=bank[a.fixed ? 0 : (j+k)%8];
        if constexpr(mode==DenseSum){if(!a.fixed) build(*t.tab,l);}
        if constexpr(mode==Intersect) b=a.fixed ? ready : boards(l);
        if(a.cached || a.layouts>1){
            total+=query<mode>(a.cached?cache[ix]:work,l,b,t);
        }else{
            for(int i=0;i<a.frames;i++)
                total+=stream<mode>(f[(ix+i)%12].blob,l,b,t);
        }
    }
    return total;
}
using Clock=chrono::steady_clock;
template<class F> double timed(int repeat,F go){
    auto start=Clock::now();
    uint64_t v=0;
    for(int i=0;i<repeat;i++) v+=go(i);
    double elapsed=chrono::duration<double,nano>(Clock::now()-start).count();
    sink+=v;
    return elapsed/repeat;
}
NOINLINE int init(Mode m,Books& t,const Layout& l,int j){
    int r=(13457*j)%K;
    if(m==Dictionary){build(*t.id); return (*t.id)[r][0];}
    if(m==Intersect){build(*t.mask); return int((*t.mask)[r]&255);}
    build(*t.tab,l);
    return (*t.tab)[r];
}
void bench(const vector<Item>& f,const array<Layout,8>& bank,Books& t){
    need(f.size()==12);
    vector<Cache> cache(12);
    build(*t.id); build(*t.mask);
    for(int i=0;i<12;i++){
        prepare<Dictionary>(f[i].blob,t,cache[i]);
        prepare<Intersect>(f[i].blob,t,cache[i]);
        prepare<DenseSum>(f[i].blob,t,cache[i]);
    }
    const auto ready=boards(bank[0]);
    decltype(&run<Search>) fn[]={run<Search>,run<Dictionary>,run<Intersect>,run<DenseSum>};
    mt19937 rng(3619);
    array<int,4> order={0,1,2,3};
    cout<<"case,method,sample,ns_per_job,frames,layouts\n";
    for(int pass=-1;pass<9;pass++){
        shuffle(order.begin(),order.end(),rng);
        for(int m:order) if(m!=0){
            double elapsed=timed(12,[&](int j){return init(Mode(m),t,bank[j%8],j);});
            if(pass>=0) cout<<"build,"<<names[m]<<","<<pass<<","<<elapsed<<",0,0\n";
        }
        for(const auto& a:cases){
            if(a.fixed) build(*t.tab,bank[0]);
            shuffle(order.begin(),order.end(),rng);
            uint64_t check=0;
            for(int m:order){
                auto before=sink;
                double elapsed=timed(a.loops*12,[&](int j){
                    return fn[m](a,j,f,bank,cache,t,ready);
                });
                if(check==0) check=sink-before;
                need(check==sink-before);
                if(pass>=0) cout<<a.label<<","<<names[m]<<","<<pass<<","<<elapsed
                                <<","<<a.frames<<","<<a.layouts<<"\n";
            }
        }
    }
}
int main(int argc,char** argv){
    try{
#ifdef _WIN32
        _setmode(_fileno(stdin),_O_BINARY);
#endif
        bool measure=argc==2 && string(argv[1])=="--bench";
        need(measure || argc==1);
        vector<Item> f;
        array<Layout,8> bank;
        if(measure) for(auto& l:bank) layout(l);
        while(cin.peek()!=EOF){
            need(f.size()<12);
            f.emplace_back();
            input(f.back().blob);
            for(auto& l:f.back().rows) layout(l);
        }
        need(!f.empty());
        Books t;
        if(measure) bench(f,bank,t); else verify(f,t);
    }catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
}
