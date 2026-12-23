#include "cert.hpp"
#include <fstream>
#include <iostream>

int main(int argc, char** argv) try {
    using namespace synth;
    require(argc >= 2 && argc <= 4, "usage: synth INPUT [CERTIFICATE [QUERIES]]");
    std::ifstream data(argv[1]);
    require(data.is_open(), "cannot open input");
    const auto p = Reader{data}.problem();
    auto w = [&] {
        if (argc == 2) return solve(p);
        std::ifstream proof(argv[2]);
        require(proof.is_open(), "cannot open certificate");
        return Reader{proof}.certificate(p);
    }();
    const auto r = verify(p,w);
    std::cerr << "verified dimension " << r.dim;
    if (r.gap) std::cerr << " gap >= " << *r.gap;
    std::cerr << '\n';
    if (argc == 2) emit(std::cout,w);
    if (argc == 4) {
        std::ifstream file(argv[3]);
        require(file.is_open(), "cannot open query file");
        Reader reader{file};
        for (Id m = reader.index(); m; --m) {
            const Row prob = reader.row(p.n);
            if (p.finite()) {
                bool known = false;
                for (const auto& row : p.samples) {
                    const Z mass = std::accumulate(row.weights.begin(), row.weights.end(), Z(0));
                    Id y = 0;
                    while (y < p.n && mass*prob[y] == row.weights[y]) ++y;
                    if (y == p.n) { known = true; break; }
                }
                require(known, "query law is outside the finite promise");
            }
            const auto e = evaluate(p,w,prob,reader.row(r.dim));
            std::cout << "action " << e.action << " gap ";
            if (e.gap) std::cout << *e.gap;
            else std::cout << "inf";
            std::cout << " risk " << dot(e.loss,prob) << " loss";
            for (const auto& q : e.loss) std::cout << ' ' << q;
            std::cout << '\n';
        }
        reader.done();
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
