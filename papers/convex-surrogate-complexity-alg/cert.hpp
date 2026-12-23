#pragma once
#include "synth.hpp"

namespace synth {
// Validate the mathematical witness, not the sequence of search decisions.
inline Result verify(const Input& p, const Certificate& witness) {
    if (std::holds_alternative<Diagonal>(witness)) {
        require(diagonal(p), "not a diagonal-discount matrix");
        return {p.n-1, {}};
    }
    const auto zero = universal(p);
    if (const auto* c = std::get_if<Constant>(&witness)) {
        require(zero && *zero == c->action, "not the first universal action");
        return {0, {}};
    }
    require(!zero, "a constant link suffices");
    if (const auto* c = std::get_if<Packed>(&witness)) {
        require(p.finite() && c->feature.size() == p.n && c->order.size() == c->cuts.size()+1
            && !c->cuts.empty(), "bad table shape");
        for (Id a : c->order) require(a < p.actions, "unknown action");
        for (Id k = 1; k < c->cuts.size(); ++k) require(c->cuts[k-1] < c->cuts[k], "unordered cuts");
        std::optional<Q> margin;
        for (const auto& s : p.samples) {
            const auto z = mean(encode(s, c->feature, 0));
            const Id k = std::lower_bound(c->cuts.begin(), c->cuts.end(), z) - c->cuts.begin();
            require(s.mask[c->order[k]] == '1', "incorrect decision in table");
            auto offer = [&](const Q& t) {
                require(t > 0, "zero margin on a tested law");
                if (!margin || t < *margin) margin = t;
            };
            if (k > 0) offer(z - c->cuts[k-1]);
            if (k < c->cuts.size()) offer(c->cuts[k] - z);
        }
        return {1, *margin / 2};
    }
    require(!p.finite(), "expected a packed or constant witness");
    if (const auto* c = std::get_if<Path>(&witness)) {
        require(c->order.size() == c->scale.size()+1 && !c->scale.empty() && covers(p.loss, c->order),
                "chain omits a possible strict winner or repeats a row");
        Row prior;
        for (Id k = 0; k < c->scale.size(); ++k) {
            require(c->scale[k] > 0, "nonpositive scale");
            auto s = diff(p.loss[c->order[k+1]], p.loss[c->order[k]]);
            require(mixed(s), "one-sided difference");
            for (Id y = 0; y < p.n; ++y) {
                s[y] *= c->scale[k];
                if (k > 0) require(prior[y] <= s[y], "decreasing slope");
            }
            prior = std::move(s);
        }
        return {1, {}};
    }
    if (const auto* c = std::get_if<Chow>(&witness)) {
        auto known = rejection(p);
        require(known && known->cost == c->cost, "not a low-cost rejection matrix");
        return {2, {}};
    }
    const auto& c = std::get<Square>(witness);
    const Id d = c.feature.size();
    require(1 <= d && d < p.n && c.score.size() == p.actions, "bad square shape");
    for (const auto& h : c.feature) require(h.size() == p.n, "wrong number of columns");
    for (Id a = 0; a < p.actions; ++a) {
        const auto& score = c.score[a];
        require(score.size() == d+1, "wrong feature count");
        for (Id y = 0; y < p.n; ++y) {
            Q q = score[0];
            for (Id j = 0; j < d; ++j) if (score[j+1] != 0) q += score[j+1] * c.feature[j][y];
            require(q == p.loss[a][y] - p.loss[0][y], "score mismatch");
        }
    }
    if (c.tie.empty()) {
        require(d == 2 && !path(p), "missing lower bound: need a tie or a non-path two-coordinate problem");
    } else {
        require(c.tie.size() == p.n && *std::min_element(c.tie.begin(), c.tie.end()) > 0
            && std::accumulate(c.tie.begin(), c.tie.end(), Q(0)) == 1, "not a positive law");
        const Q t = dot(c.tie, p.loss.front());
        // Independently eliminate the original differences, at the supplied tie.
        Matrix basis(p.n);
        Id rank = 0;
        for (const auto& row : p.loss) {
            require(dot(c.tie, row) == t, "not a tie");
            if (rank == d) continue;
            auto v = diff(row, p.loss.front());
            for (Id y = 0; y < p.n; ++y) if (v[y] != 0) {
                if (basis[y].empty()) { basis[y] = std::move(v); ++rank; break; }
                const Q mult = v[y] / basis[y][y];
                for (Id j = y+1; j < p.n; ++j) v[j] -= mult * basis[y][j];
            }
        }
        require(rank == d, "claimed rank has no independent minor");
    }
    return {d, {}};
}

// Actual loss at a report, link, and a rational pointwise lower bound on the
// wrong-report gap. A missing bound means every action emitted is correct.
struct Evaluation { Row loss; Id action; std::optional<Q> gap; };
inline Id argmin(const Row& u) { return std::min_element(u.begin(), u.end()) - u.begin(); }
inline Row scores(const Square& s, const Row& u) {
    Row out;
    for (const auto& c : s.score) {
        Q q = c[0];
        for (Id k = 0; k < u.size(); ++k) q += c[k+1] * u[k];
        out.push_back(q);
    }
    return out;
}
inline Q clipped(Q x, const Q& lo, const Q& hi) { return std::max(lo, std::min(x,hi)); }
inline Evaluation evaluate(const Input& p, const Certificate& w, const Row& prob, const Row& u) {
    require(prob.size() == p.n && *std::min_element(prob.begin(), prob.end()) >= 0
        && std::accumulate(prob.begin(), prob.end(), Q(0)) == 1, "not a law");
    Evaluation e{Row(p.n),0,{}};
    auto offer = [&](const Q& t) {
        require(t > 0, "invalid gap witness");
        if (!e.gap || t < *e.gap) e.gap = t;
    };
    if (const auto* c = std::get_if<Constant>(&w)) {
        require(u.empty(), "constant loss takes no coordinates");
        e.action = c->action;
    } else if (std::holds_alternative<Diagonal>(w)) {
        require(u.size()+1 == p.n, "wrong number of coordinates");
        Q base = dot(u,u);
        Row pred = u;
        pred.push_back(1-std::accumulate(u.begin(),u.end(),Q(0)));
        Row truth(p.n), weight(p.n);
        for (Id y = 0; y < p.n; ++y) {
            e.loss[y] = base;
            if (y < u.size()) e.loss[y] += 1-2*u[y];
            weight[y] = p.loss[y == 0][y] - p.loss[y][y];
            truth[y] = -weight[y] * prob[y];
            pred[y] *= -weight[y];
        }
        e.action = argmin(pred);
        const Id a = argmin(truth);
        for (Id y = 0; y < p.n; ++y) if (truth[y] > truth[a]) {
            const Q r = (truth[y]-truth[a])/(weight[y]+weight[a]);
            offer(r*r/(p.n-1));
        }
    } else if (const auto* c = std::get_if<Square>(&w)) {
        require(u.size() == c->feature.size(), "wrong number of coordinates");
        Row z;
        for (Id i = 0; i < u.size(); ++i) {
            z.push_back(dot(prob, c->feature[i]));
            for (Id y = 0; y < p.n; ++y) {
                const Q r = u[i]-c->feature[i][y];
                e.loss[y] += r*r;
            }
        }
        e.action = argmin(scores(*c, u));
        const Row b = scores(*c, z);
        const Id a = argmin(b);
        for (Id j = 0; j < p.actions; ++j) if (b[j] > b[a]) {
            auto v = diff(c->score[j], c->score[a]);
            v[0] = 0;
            const Q s = dot(v,v);
            if (s > 0) offer((b[j]-b[a]) * (b[j]-b[a]) / s);
        }
    } else if (const auto* c = std::get_if<Chow>(&w)) {
        require(u.size() == 2, "Chow loss takes two coordinates");
        const Q lambda = 2/(1-2*c->cost);
        e.action = p.n;
        for (Id y = 0; y < p.n; ++y) {
            const Q r = abs(u[0]-y);
            e.loss[y] = lambda*r + u[1] + (r > u[1] ? Q((r-u[1])/c->cost) : Q(0));
            if (4*r < 1 && 4*u[1] < 1) e.action = y;
            const Q m = prob[y]+c->cost-1;
            if (m < 0) offer(-m/(2*c->cost));
            else if (m > 0) offer(std::min(Q(1), Q(m/c->cost))/4);
        }
    } else {
        require(u.size() == 1, "scalar loss takes one coordinate");
        const auto* packed = std::get_if<Packed>(&w);
        const auto* chain = std::get_if<Path>(&w);
        const auto& actions = packed ? packed->order : chain->order;
        const Id last = actions.size()-1;
        Id site = 0;
        for (Id k = 0; k < last; ++k) {
            if (2*u[0] > 2*k+1) ++site;
            Q riskSlope = 0;
            const Q step = clipped(u[0]-k, 0, 1);
            for (Id y = 0; y < p.n; ++y) {
                Q slope;
                if (packed) slope = packed->cuts[k] - packed->feature[y];
                else slope = chain->scale[k] * (p.loss[actions[k+1]][y] - p.loss[actions[k]][y]);
                riskSlope += prob[y]*slope;
                // Subtract the minimum of this section to make it nonnegative.
                e.loss[y] += slope * (step - (slope < 0 ? 1 : 0));
                if (k == 0 && u[0] < 0 && slope < 0) e.loss[y] += slope*u[0];
                if (k+1 == last && u[0] > last && slope > 0) e.loss[y] += slope*(u[0]-last);
            }
            if (riskSlope != 0) offer(abs(riskSlope)/2);
            else require(!packed, "law on an uncertified packed cut");
        }
        e.action = actions[site];
    }
    return e;
}

struct Reader {
    std::istream& in;
    std::string token() {
        std::string s;
        require(bool(in >> s), "unexpected end of input");
        return s;
    }
    Id index() {
        const auto s = token();
        Id i = 0;
        const auto [ptr, err] = std::from_chars(s.data(), s.data()+s.size(), i);
        require(err == std::errc{} && ptr == s.data()+s.size(), "expected an index");
        return i;
    }
    Q rational() {
        auto s = token();
        Q t;
        require(t.set_str(s,10)==0 && t.get_den() > 0, "invalid rational number");
        t.canonicalize(); return t;
    }
    Row row(Id n) { Row r(n); for (auto& t : r) t = rational(); return r; }
    V<Z> integers(Id n) {
        V<Z> v(n);
        for (auto& t : v) require(t.set_str(token(),10)==0, "invalid integer");
        return v;
    }
    void done() { in >> std::ws; require(in.eof(), "trailing data"); }
    Input problem() {
        Input p{};
        const auto type = token();
        const Id count = index(); p.n = index();
        require(count && p.n, "empty problem");
        if (type == "matrix") {
            p.actions = count;
            for (Id i = 0; i < count; ++i) p.loss.push_back(row(p.n));
        } else {
            require(type == "table", "expected matrix or table");
            p.actions = index();
            require(p.actions > 0, "empty action set");
            for (Id i = 0; i < count; ++i) {
                Sample s{integers(p.n),token()};
                require(*std::min_element(s.weights.begin(),s.weights.end()) >= 0
                    && *std::max_element(s.weights.begin(),s.weights.end()) > 0, "bad weights");
                require(s.mask.size() == p.actions && s.mask.find_first_not_of("01") == std::string::npos
                    && s.mask.find('1') != std::string::npos, "invalid mask");
                p.samples.push_back(std::move(s));
            }
        }
        done(); return p;
    }
    Certificate certificate(const Input& p) {
        const auto tag = token();
        Certificate c;
        if (tag == "diagonal") c = Diagonal{};
        else if (tag == "constant") c = Constant{index()};
        else if (tag == "chow") c = Chow{rational()};
        else if (tag == "squares") {
            Square s;
            const Id d = index();
            require(1 <= d && d < p.n, "invalid rank");
            for (Id k = 0; k < d; ++k) s.feature.push_back(row(p.n));
            for (Id a = 0; a < p.actions; ++a) s.score.push_back(row(d+1));
            const auto kind = token();
            if (kind == "tie") s.tie = row(p.n);
            else require(kind == "nonpath", "expected tie or nonpath");
            c = std::move(s);
        } else {
            require(tag == "packed" || tag == "path", "unknown certificate");
            const Id h = index();
            require(h >= 2 && h <= (p.finite() ? p.samples.size() : p.actions), "bad site count");
            V<Id> a(h);
            for (auto& t : a) t = index();
            if (tag == "packed") c = Packed{integers(p.n),row(h-1),std::move(a)};
            else c = Path{std::move(a),row(h-1)};
        }
        done(); return c;
    }
};
inline void emit(std::ostream& out, const Certificate& w) {
    auto line = [&](const auto& v) { for (const auto& q : v) out << q << ' '; out << '\n'; };
    if (std::holds_alternative<Diagonal>(w)) out << "diagonal\n";
    else if (const auto* c = std::get_if<Constant>(&w)) out << "constant " << c->action << '\n';
    else if (const auto* c = std::get_if<Chow>(&w)) out << "chow " << c->cost << '\n';
    else if (const auto* c = std::get_if<Packed>(&w)) {
        out << "packed " << c->order.size() << '\n'; line(c->order); line(c->feature); line(c->cuts);
    } else if (const auto* c = std::get_if<Path>(&w)) {
        out << "path " << c->order.size() << '\n'; line(c->order); line(c->scale);
    } else {
        const auto& s = std::get<Square>(w);
        out << "squares " << s.feature.size() << '\n';
        for (const auto& r : s.feature) line(r);
        for (const auto& r : s.score) line(r);
        if (s.tie.empty()) out << "nonpath\n";
        else { out << "tie "; line(s.tie); }
    }
}
} // namespace synth
