#include "cert.hpp"
#include <array>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>

using namespace synth;
using Clock = std::chrono::steady_clock;
namespace {
Id checks = 0, failures = 0;
void test(bool ok, const char* what) {
    ++checks;
    if (!ok) { std::cerr << "FAIL " << what << '\n'; ++failures; }
}
template<class F> void rejects(F f, const char* what) {
    try { f(); test(false,what); } catch (const std::runtime_error&) { test(true,what); }
}
Input mode(Id n) {
    Input p{n,n,Matrix(n,Row(n,1)),{}};
    for (Id i = 0; i < n; ++i) p.loss[i][i] = 0;
    return p;
}
Input reject(Id n) {
    auto p = mode(n);
    p.loss.emplace_back(n, Q(1,4)); ++p.actions;
    return p;
}
// Permutations versus all binary relevance vectors. Reciprocal discount,
// or average precision divided by the nonzero number of relevant items.
enum class Metric { DCG, AP };
Input ranking(Id k, Metric metric) {
    Input p{Id(1)<<k,0,{},{}};
    V<Id> a(k); std::iota(a.begin(),a.end(),0);
    do {
        Row loss(p.n);
        for (Id y = 1; y < p.n; ++y) {
            Id hits = 0;
            for (Id r = 0; r < k; ++r) if ((y>>a[r])&1) {
                ++hits;
                loss[y] -= metric == Metric::AP ? frac(hits, (r+1)*std::popcount(y)) : frac(1,r+1);
            }
        }
        ++p.actions; p.loss.push_back(std::move(loss));
    } while (std::next_permutation(a.begin(), a.end()));
    return p;
}
Input precision(Id m, Id bits) {
    Input p{4,m,Matrix(m,Row(4)),{}};
    const Z Q0 = Z(1) << bits;
    for (Id i = 1; i < m; ++i) for (Id a = 0; a < 2; ++a) {
        const Id k = (i%2 == a) ? i : i-1;
        const Z x = Q0 + (k==i ? 1 : 0);
        p.loss[i][a] = p.loss[i-1][a] + x;
        p.loss[i][2+a] = p.loss[i-1][2+a] - x * (2*m-k);
    }
    return p;
}
Input votes(const char* file) {
    std::ifstream in(file,std::ios::binary);
    require(bool(in),"CIFAR-10H counts.npy missing");
    std::string head(128, '\0');
    in.read(head.data(),128);
    require(std::endian::native == std::endian::little && head.starts_with("\x93NUMPY\1") &&
        head.find("'descr': '<i8'") != std::string::npos && head.find("'fortran_order': False") != std::string::npos &&
        head.find("(10000, 10)") != std::string::npos && head.back() == '\n', "unexpected counts.npy layout");
    Input p{10,10,{},{}};
    long total = 0;
    for (int i = 0; i < 10000; ++i) {
        std::array<long,10> r{}; static_assert(sizeof r == 80);
        in.read(reinterpret_cast<char*>(r.data()), sizeof r);
        require(in && *std::min_element(r.begin(),r.end()) >= 0 && *std::max_element(r.begin(),r.end()) > 0,
            "bad CIFAR-10H row");
        const auto best = *std::max_element(r.begin(),r.end());
        Sample s;
        for (long w : r) { s.weights.emplace_back(w); s.mask += w == best ? '1' : '0'; total += w; }
        p.samples.push_back(std::move(s));
    }
    require(in.peek() == EOF && total == 511000, "unexpected vote count or trailing data");
    return p;
}
void abstain(Input& p) {
    ++p.actions;
    for (auto& s : p.samples) {
        const Z best = *std::max_element(s.weights.begin(),s.weights.end());
        const Z total = std::accumulate(s.weights.begin(),s.weights.end(),Z(0));
        if (4*best < 3*total) s.mask.assign(p.n,'0');
        s.mask += 4*best <= 3*total ? '1' : '0';
    }
}

// The verifier recomputes exact identities after a textual round trip. Timings
// exclude I/O: separately time solve and the complete verifier over parsed data.
void bench(const char* name, const Input& p, Id dim) {
    V<long> search,check;
    Certificate w;
    Result res;
    for (int i = 0; i < 9; ++i) {
        auto t0 = Clock::now();
        w = solve(p);
        auto t1 = Clock::now();
        res = verify(p,w);
        auto t2 = Clock::now();
        search.push_back(std::chrono::duration_cast<std::chrono::nanoseconds>(t1-t0).count());
        check.push_back(std::chrono::duration_cast<std::chrono::nanoseconds>(t2-t1).count());
    }
    std::sort(search.begin(),search.end()); std::sort(check.begin(),check.end());
    std::stringstream ss; emit(ss,w);
    const auto round = Reader{ss}.certificate(p);
    auto cert = verify(p,round);
    test(cert.dim == dim && cert.gap == res.gap, name);
    std::cout << name << '\t' << p.actions << '\t' << p.n << '\t' << p.samples.size() << '\t' << dim
              << '\t' << search[4]/1000.0 << '\t' << check[4]/1000.0 << '\t' << ss.str().size();
    if (auto c = std::get_if<Packed>(&w)) std::cout << '\t' << c->order.size() << '\t' << *res.gap;
    else std::cout << "\t-\t-";
    std::cout << std::endl;
    const auto* c = std::get_if<Square>(&round);
    if (c || std::holds_alternative<Diagonal>(round)) {
        Row q(p.n);
        for (Id i = 0; i < p.n; ++i) q[i] = frac(2*(i+1),p.n*(p.n+1));
        Row z;
        if (c) for (const auto& h : c->feature) z.push_back(dot(h,q));
        else z.assign(q.begin(),q.end()-1);
        auto e = evaluate(p,round,q,z);
        for (const auto& loss : p.loss) test(dot(p.loss[e.action],q) <= dot(loss,q),"score link at mean");
        std::fill(z.begin(),z.end(),Q(-2));
        auto a = evaluate(p,round,q,z);
        if (dot(p.loss[a.action],q) > dot(p.loss[e.action],q))
            test(e.gap && dot(e.loss,q)+*e.gap <= dot(a.loss,q),"square regret gap");
    }
}

void grid(const Input& p) {
    auto w = solve(p);
    auto c = verify(p,w);
    // Include all breakpoints (or all intersections of the Chow loss lines),
    // quarter-grid decoder boundaries, and reports outside the sites.
    V<Row> reports;
    if (c.dim == 2) {
        for (long i = -2; i <= 10; ++i) for (long j = -2; j <= 10; ++j)
            reports.push_back({frac(i,4),frac(j,4)});
    } else for (long i = -4; i <= 16; ++i) reports.push_back({frac(i,4)});
    for (long i = 0; i <= 12; ++i) for (long j = 0; j+i <= 12; ++j) {
        Row prob{frac(i,12),frac(j,12),frac(12-i-j,12)};
        Row truth;
        for (const auto& row : p.loss) truth.push_back(dot(row,prob));
        const auto best = *std::min_element(truth.begin(),truth.end());
        V<Evaluation> out;
        Row risks;
        for (const auto& u : reports) {
            out.push_back(evaluate(p,w,prob,u));
            risks.push_back(dot(prob,out.back().loss));
        }
        auto opt = *std::min_element(risks.begin(),risks.end());
        for (Id k = 0; k < out.size(); ++k) {
            const auto& x = out[k];
            test(truth[x.action] == best || (x.gap && *x.gap > 0 && risks[k] >= opt + *x.gap), "grid gap");
        }
    }
}
void regression() {
    Input chain{3,6,{{0,2,4},{1,1,1},{4,2,0},{6,9,4},{1,1,1},{2,2,2}}, {}};
    grid(chain); grid(reject(3));
    auto pathProof = std::get<Path>(solve(chain));
    test(pathProof.order.size()==3,"redundant rows");
    pathProof.scale[0] = 0;
    rejects([&]{verify(chain,pathProof);},"zero ratio");
    auto c = mode(3);
    auto sq = factor(c);
    sq.score[1][0] += 1;
    rejects([&]{verify(c,sq);},"altered score");
    sq = factor(c); sq.tie[0] = 0;
    rejects([&]{verify(c,sq);},"altered tie");
    for (Id y = 0; y < 3; ++y) c.loss[y][y] = -Q(y);
    const auto dc = solve(c);
    test(verify(c,dc).dim == 2, "weighted diagonal");
    const Row q{Q(1,3),Q(1,3),Q(1,3)};
    auto hit = evaluate(c,dc,q,{q[0],q[1]});
    auto miss = evaluate(c,dc,q,{1,0});
    test(hit.action == 2 && miss.action == 0 && miss.gap &&
        dot(hit.loss,q) + *miss.gap <= dot(miss.loss,q),"weighted diagonal regret");
    c.loss[2][1] += 1;
    rejects([&]{verify(c,dc);},"altered off-diagonal cost");
    auto abst = reject(3);
    rejects([&]{verify(abst,Chow{Q(1,3)});},"altered reject cost");
    Input t{2,2,{},{{{1,2},"10"},{{2,4},"01"}}};
    rejects([&]{solve(t);},"incompatible duplicates");
    t.samples[1].mask = "11";
    test(verify(t,solve(t)).dim == 0,"compatible duplicates");
    t.samples.push_back({{3,2},"01"});
    auto packed = std::get<Packed>(solve(t));
    test(*verify(t,packed).gap > 0,"positive packed gap");
    packed.cuts[0] = 0;
    rejects([&]{verify(t,packed);},"altered cut");
    Input lowrank{4,4,{{0,1,1,0},{1,0,1,1},{1,1,0,1},{Q(1,4),Q(1,4),Q(1,4),Q(1,4)}},{}};
    test(verify(lowrank,solve(lowrank)).dim==2,"nonpath lower bound");
    auto forced = precision(16,12);
    const auto path = std::get<Path>(solve(forced));
    for (Id i = 1; i < path.scale.size(); ++i) {
        const Q q = path.scale[i]/path.scale[i-1];
        test(q==Q(4097,4096) || q==Q(4096,4097), "forced precision");
    }
}
} // namespace
int main(int argc, char** argv) try {
    require(argc == 2,"usage: bench PATH/TO/cifar10h-counts.npy");
    std::cout << "task\tactions\toutcomes\tlaws\tdim\tsolve_us\tverify_us\tbytes\tsites\tmin_gap\n";
    bench("mode10",mode(10),9);
    bench("mode100",mode(100),99);
    bench("reject10",reject(10),2);
    bench("reject100",reject(100),2);
    bench("DCG5",ranking(5,Metric::DCG),4);
    bench("MAP5",ranking(5,Metric::AP),13);
    bench("forced32",precision(32,16),1);
    auto data = votes(argv[1]);
    bench("CIFAR10H-mode",data,1);
    abstain(data);
    bench("CIFAR10H-reject",data,1);
    regression();
    std::cerr << checks << " checks; " << failures << " failures\n";
    return failures != 0;
} catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
