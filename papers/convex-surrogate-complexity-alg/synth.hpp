// Exact scalar and structured full-simplex certificates. See SYNTHESIS.md for the proofs.
#pragma once
#include <algorithm>
#include <charconv>
#include <cmath>
#include <gmpxx.h>
#include <istream>
#include <numeric>
#include <optional>
#include <ostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace synth {
using Z = mpz_class;
using Q = mpq_class;
using Id = std::size_t;
template<class T> using V = std::vector<T>;
using Row = V<Q>;
using Matrix = V<Row>;

inline void require(bool ok, const char* what) {
    if (!ok) throw std::runtime_error(what);
}
inline Q frac(const Z& a, const Z& b) {
    require(b > 0, "nonpositive denominator");
    Q q(a, b); q.canonicalize(); return q;
}
inline Q dot(const Row& a, const Row& b) {
    Q r;
    for (Id j = 0; j < a.size(); ++j) r += a[j] * b[j];
    return r;
}
struct Sample { V<Z> weights; std::string mask; };
struct Input {
    Id n, actions;
    Matrix loss;        // Full simplex: action-major loss matrix.
    V<Sample> samples;  // Finite promise: raw weights and allowed-action masks.
    bool finite() const { return !samples.empty(); }
};
struct Constant { Id action; };
struct Packed { V<Z> feature; Row cuts; V<Id> order; };
struct Path { V<Id> order; Row scale; };
struct Square { Matrix feature, score; Row tie; };
struct Chow { Q cost; };
struct Diagonal {};
using Certificate = std::variant<Constant, Packed, Path, Square, Chow, Diagonal>;
struct Result { Id dim; std::optional<Q> gap; };

inline std::optional<Id> universal(const Input& p) {
    std::string good(p.actions, '1');
    if (p.finite()) {
        for (const auto& row : p.samples) {
            for (Id a = 0; a < p.actions; ++a) if (row.mask[a] == '0') good[a] = '0';
            if (good.find('1') == std::string::npos) return {};
        }
    } else for (Id y = 0; y < p.n; ++y) {
        Q best = p.loss[0][y];
        for (const auto& row : p.loss) if (row[y] < best) best = row[y];
        for (Id a = 0; a < p.actions; ++a) if (p.loss[a][y] != best) good[a] = '0';
    }
    const Id i = good.find('1');
    return i == std::string::npos ? std::nullopt : std::optional<Id>(i);
}

// Pack normalized laws with one mixed-radix integer numerator per row. Integer
// cross multiplication is sufficient throughout sorting. Equal laws are atomic.
struct Key { Z code, total; Id row; };
inline Key encode(const Sample& s, const V<Z>& feature, Id i) {
    Key k{0, 0, i};
    for (Id y = 0; y < feature.size(); ++y) {
        k.total += s.weights[y];
        mpz_addmul(k.code.get_mpz_t(), feature[y].get_mpz_t(), s.weights[y].get_mpz_t());
    }
    require(k.total > 0, "zero law");
    return k;
}
inline bool less(const Key& x, const Key& z) { return x.code * z.total < z.code * x.total; }
inline Q mean(const Key& k) { return frac(k.code, k.total); }
inline Packed pack(const Input& p) {
    Z high;
    for (const auto& row : p.samples)
        high = std::max(high, std::accumulate(row.weights.begin(), row.weights.end(), Z(0)));
    const Z base = high * high + 1;
    Packed c;
    for (Z f = 1; c.feature.size() < p.n; f *= base) c.feature.push_back(f);
    V<Key> keys; keys.reserve(p.samples.size());
    for (Id i = 0; i < p.samples.size(); ++i) keys.push_back(encode(p.samples[i], c.feature, i));
    std::sort(keys.begin(), keys.end(), less);
    std::string live(p.actions, '1');
    for (Id i = 0; i < keys.size();) {
        Id j = i;
        auto common = p.samples[keys[j++].row].mask;
        while (j < keys.size() && !less(keys[i], keys[j])) {
            const auto& other = p.samples[keys[j++].row].mask;
            for (Id a = 0; a < p.actions; ++a) if (other[a] == '0') common[a] = '0';
        }
        require(common.find('1') != std::string::npos, "incompatible masks at the same law: no dimension works");
        auto next = common;
        for (Id a = 0; a < p.actions; ++a) if (live[a] == '0') next[a] = '0';
        if (next.find('1') == std::string::npos) {
            c.order.push_back(live.find('1'));
            c.cuts.push_back((mean(keys[i-1]) + mean(keys[i])) / 2);
            live = std::move(common);
        } else live = std::move(next);
        i = j;
    }
    c.order.push_back(live.find('1'));
    return c;
}

// The common scalar slopes are positive multiples of successive differences.
inline Row diff(const Row& a, const Row& b) {
    Row r(a.size());
    for (Id y = 0; y < a.size(); ++y) r[y] = a[y] - b[y];
    return r;
}
inline bool mixed(const Row& r) {
    return *std::min_element(r.begin(), r.end()) < 0 && *std::max_element(r.begin(), r.end()) > 0;
}
struct Window {
    Q lo = 0;
    std::optional<Q> hi;
    // Intersect with a <= t b.
    bool constrain(const Q& a, const Q& b) {
        if (b > 0) { if (a > lo*b) lo = a/b; }
        else if (b < 0) { if (!hi || a > *hi*b) hi = a/b; }
        else if (a > 0) return false;
        return !hi || lo <= *hi;
    }
};
inline std::optional<Q> ratio(const Row& u, const Row& v) {
    Window w;
    for (Id y = 0; y < u.size(); ++y) if (!w.constrain(u[y], v[y])) return {};
    if (!w.hi || w.lo <= 0) return {};
    auto ties = [&](const Q& t) {
        Id n = 0;
        for (Id y = 0; y < u.size(); ++y) n += u[y] == t * v[y];
        return n;
    };
    return ties(w.lo) >= ties(*w.hi) ? w.lo : *w.hi;
}
// Discarded rows must dominate a point of the retained polygonal chain.
inline bool covers(const Matrix& L, const V<Id>& a) {
    V<bool> seen(L.size());
    for (Id i : a) {
        if (i >= L.size() || seen[i]) return false;
        seen[i] = true;
    }
    for (Id j = 0; j < L.size(); ++j) if (!seen[j]) {
        bool ok = false;
        for (Id i = 1; !ok && i < a.size(); ++i) {
            Window w{0, Q(1)};
            const auto& u = L[a[i-1]];
            const auto& v = L[a[i]];
            ok = true;
            for (Id y = 0; y < u.size(); ++y)
                if (!w.constrain(u[y] - L[j][y], u[y] - v[y])) { ok = false; break; }
        }
        if (!ok) return false;
    }
    return true;
}
inline std::optional<Path> stitch(const Matrix& L, V<Id> a) {
    if (a.size() < 2) return {};
    Row scale{1}, prev;
    for (Id i = 1; i < a.size(); ++i) {
        auto v = diff(L[a[i]], L[a[i-1]]);
        if (!mixed(v)) return {};
        if (i > 1) {
            auto q = ratio(prev, v);
            if (!q) return {};
            scale.push_back(scale.back() * *q);
        }
        prev = std::move(v);
    }
    if (!covers(L, a)) return {};
    return Path{std::move(a), std::move(scale)};
}

// A path is traversed in order by a generic interior segment between
// perturbations of two pure outcomes. Compute its lower envelope as a stack.
inline V<Id> envelope(const Row& l, const Row& r) {
    V<Id> index(l.size());
    std::iota(index.begin(), index.end(), 0);
    auto slope = diff(r, l);
    std::sort(index.begin(), index.end(), [&](Id i, Id j) {
        if (slope[i] != slope[j]) return slope[i] > slope[j];
        if (l[i] != l[j]) return l[i] < l[j];
        return i < j;
    });
    V<Id> lines;
    Row start;
    for (Id i : index) {
        if (!lines.empty() && slope[i] == slope[lines.back()]) continue;
        Q t = 0;
        while (!lines.empty()) {
            const Id j = lines.back();
            t = (l[i] - l[j]) / (slope[j] - slope[i]);
            if (t > start.back()) break;
            lines.pop_back(); start.pop_back();
        }
        if (lines.empty()) t = 0;
        if (t < 1) { lines.push_back(i); start.push_back(t); }
    }
    return lines;
}
inline std::optional<Path> path(const Input& p) {
    Row sums;
    for (const auto& row : p.loss) sums.push_back(std::accumulate(row.begin(), row.end(), Q(0)));
    const Q span = *std::max_element(sums.begin(), sums.end()) - *std::min_element(sums.begin(), sums.end());
    Matrix endpoint;
    for (Id y = 0; y < p.n; ++y) {
        Row values;
        for (const auto& row : p.loss) values.push_back(row[y]);
        std::sort(values.begin(), values.end());
        auto it = std::upper_bound(values.begin(), values.end(), values.front());
        if (it == values.end()) continue;
        const Q D = 1 + span / (*it - values.front());
        Row u = sums;
        for (Id i = 0; i < u.size(); ++i) u[i] += D * p.loss[i][y];
        endpoint.push_back(std::move(u));
    }
    for (Id y = 0; y < endpoint.size(); ++y) for (Id z = 0; z < y; ++z)
        if (auto s = stitch(p.loss, envelope(endpoint[y], endpoint[z]))) return s;
    return {};
}

// One preferred action per outcome, with arbitrary offsets and positive discounts.
// The weighted scores tie at inverse-discount masses and have n-1 independent differences.
inline bool diagonal(const Input& p) {
    if (p.finite() || p.actions != p.n || p.n < 2) return false;
    for (Id y = 0; y < p.n; ++y) {
        const auto& other = p.loss[y == 0][y];
        if (p.loss[y][y] >= other) return false;
        for (Id a = 0; a < p.n; ++a) if (a != y && other != p.loss[a][y]) return false;
    }
    return true;
}

inline std::optional<Chow> rejection(const Input& p) {
    if (p.n < 3 || p.actions != p.n + 1) return {};
    const Q c = p.loss.back()[0];
    if (c <= 0 || 2*c >= 1) return {};
    for (Id y = 0; y < p.n; ++y) {
        if (p.loss.back()[y] != c) return {};
        for (Id a = 0; a < p.n; ++a) if (p.loss[a][y] != int(a != y)) return {};
    }
    return Chow{c};
}

// Affine coordinates for loss differences on the simplex. Each new feature
// has pivot one and zeros at all previous pivots. Track its required mean at
// an all-action tie. Free masses start uniform; a tested witness is required.
inline Square factor(const Input& p) {
    Square s;
    V<Id> pivot;
    Row target;
    for (const auto& row : p.loss) {
        auto v = diff(row, p.loss.front());
        Row score{v[0]};
        for (auto& q : v) q -= score[0];
        Q rhs = -score[0];
        for (Id k = 0; k < pivot.size(); ++k) {
            const Q a = v[pivot[k]];
            score.push_back(a);
            if (a == 0) continue;
            rhs -= a * target[k];
            for (Id j = 0; j < p.n; ++j) v[j] -= a * s.feature[k][j];
        }
        for (Id j = 1; j < p.n; ++j) if (v[j] != 0) {
            const Q a = v[j];
            score.push_back(a);
            pivot.push_back(j);
            target.push_back(rhs/a);
            for (auto& q : v) q /= a;
            s.feature.push_back(std::move(v));
            break;
        }
        s.score.push_back(std::move(score));
    }
    for (auto& score : s.score) score.resize(1 + pivot.size());
    s.tie.assign(p.n, frac(1, p.n));
    for (Id i = pivot.size(); i-- > 0;) {
        const Q delta = target[i] - dot(s.feature[i], s.tie);
        s.tie[pivot[i]] += delta;
        s.tie[0] -= delta;
    }
    for (const auto& w : s.tie) if (w <= 0) { s.tie.clear(); break; }
    if (!s.tie.empty()) {
        const Q t = dot(p.loss.front(), s.tie);
        for (const auto& row : p.loss) if (dot(row, s.tie) != t) { s.tie.clear(); break; }
    }
    return s;
}

inline Certificate solve(const Input& p) {
    if (diagonal(p)) return Diagonal{};
    if (auto a = universal(p)) return Constant{*a};
    if (p.finite()) return pack(p);
    if (auto c = rejection(p)) return *c;
    auto s = factor(p);
    if (s.feature.size() > 1 && !s.tie.empty()) return s;
    if (auto c = path(p)) return *c;
    if (s.feature.size() == 2) return s;
    throw std::runtime_error("unsupported full simplex: no scalar path, positive tie witness or matching two-coordinate proof");
}

} // namespace synth
