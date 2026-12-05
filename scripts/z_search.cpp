// Fast bit-parallel local search (Simulated Annealing + Tabu / Kicked-Greedy)
// for Zarankiewicz numbers Z(m, n, s, t) with s, t in {3, 4} and n <= 64.
//
// Energy = number of K_{s,t} all-ones submatrices = sum_{S: |S|=s} C(popcount(AND_{i in S} row[i]), t).
// Flipping cell (r, c) only affects s-subsets containing row r:
//   - For s = 3: O(m^2) bitwise ops per candidate move (only pairs (i, j) != r with bit c set!).
//   - For s = 4: O(m^3) bitwise ops, pruned to only triples (i, j, k) with bit c set!
//
// Compile: g++ -O3 -march=native -std=c++20 scripts/z_search.cpp -o scripts/z_search

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;

static inline i64 comb3(int x) {
    return x < 3 ? 0 : (i64)x * (x - 1) * (x - 2) / 6;
}
static inline i64 comb4(int x) {
    return x < 4 ? 0 : (i64)x * (x - 1) * (x - 2) * (x - 3) / 24;
}
static inline i64 comb_t(int x, int t) {
    if (t == 3) return comb3(x);
    if (t == 4) return comb4(x);
    if (t == 2) return x < 2 ? 0 : (i64)x * (x - 1) / 2;
    return 0;
}
// Delta of C(x, t) when x -> x + 1 is C(x, t - 1); when x -> x - 1 is -C(x - 1, t - 1).
static inline i64 delta_inc(int x, int t) {
    if (t == 3) return x < 2 ? 0 : (i64)x * (x - 1) / 2;
    if (t == 4) return comb3(x);
    if (t == 2) return x;
    return 0;
}
static inline i64 delta_dec(int x, int t) {
    if (t == 3) return x < 3 ? 0 : -((i64)(x - 1) * (x - 2) / 2);
    if (t == 4) return -comb3(x - 1);
    if (t == 2) return -(x - 1);
    return 0;
}

struct ZState {
    int m, n, s, t;
    std::vector<u64> rows;
    int ones = 0;
    i64 energy = 0;

    ZState(int m_, int n_, int s_, int t_) : m(m_), n(n_), s(s_), t(t_), rows(m_, 0ULL) {}

    i64 compute_energy() const {
        i64 E = 0;
        if (s == 3) {
            for (int i = 0; i < m; ++i) {
                for (int j = i + 1; j < m; ++j) {
                    u64 ij = rows[i] & rows[j];
                    if (std::popcount(ij) < t) continue;
                    for (int k = j + 1; k < m; ++k) {
                        int pc = std::popcount(ij & rows[k]);
                        if (pc >= t) E += comb_t(pc, t);
                    }
                }
            }
        } else if (s == 4) {
            for (int i = 0; i < m; ++i) {
                for (int j = i + 1; j < m; ++j) {
                    u64 ij = rows[i] & rows[j];
                    if (std::popcount(ij) < t) continue;
                    for (int k = j + 1; k < m; ++k) {
                        u64 ijk = ij & rows[k];
                        if (std::popcount(ijk) < t) continue;
                        for (int l = k + 1; l < m; ++l) {
                            int pc = std::popcount(ijk & rows[l]);
                            if (pc >= t) E += comb_t(pc, t);
                        }
                    }
                }
            }
        }
        return E;
    }

    // Exact delta energy for flipping bit (r, c)
    i64 flip_delta(int r, int c) const {
        u64 bit = 1ULL << c;
        bool was_one = (rows[r] & bit) != 0;
        // Collect other rows that have bit c set
        int active[64];
        int na = 0;
        for (int i = 0; i < m; ++i) {
            if (i != r && (rows[i] & bit)) active[na++] = i;
        }
        if (na < s - 1) return 0;

        u64 rr = rows[r];
        i64 dE = 0;
        if (s == 3) {
            for (int a = 0; a < na; ++a) {
                u64 ra = rr & rows[active[a]];
                if (!was_one) {
                    if (std::popcount(ra) < t - 1) continue;
                } else {
                    if (std::popcount(ra) < t) continue;
                }
                for (int b = a + 1; b < na; ++b) {
                    int pc = std::popcount(ra & rows[active[b]]);
                    if (!was_one) dE += delta_inc(pc, t);
                    else dE += delta_dec(pc, t);
                }
            }
        } else if (s == 4) {
            for (int a = 0; a < na; ++a) {
                u64 ra = rr & rows[active[a]];
                if (std::popcount(ra) < (was_one ? t : t - 1)) continue;
                for (int b = a + 1; b < na; ++b) {
                    u64 rab = ra & rows[active[b]];
                    if (std::popcount(rab) < (was_one ? t : t - 1)) continue;
                    for (int d = b + 1; d < na; ++d) {
                        int pc = std::popcount(rab & rows[active[d]]);
                        if (!was_one) dE += delta_inc(pc, t);
                        else dE += delta_dec(pc, t);
                    }
                }
            }
        }
        return dE;
    }

    void apply_flip(int r, int c, i64 dE) {
        u64 bit = 1ULL << c;
        if (rows[r] & bit) {
            rows[r] ^= bit;
            ones--;
        } else {
            rows[r] ^= bit;
            ones++;
        }
        energy += dE;
    }

    void init_random(int target_ones, std::mt19937_64& rng) {
        std::fill(rows.begin(), rows.end(), 0ULL);
        std::vector<int> cells(m * n);
        for (int i = 0; i < m * n; ++i) cells[i] = i;
        std::shuffle(cells.begin(), cells.end(), rng);
        for (int i = 0; i < target_ones; ++i) {
            int r = cells[i] / n;
            int c = cells[i] % n;
            rows[r] |= (1ULL << c);
        }
        ones = target_ones;
        energy = compute_energy();
    }

    void print_matrix(std::ostream& out) const {
        for (int r = 0; r < m; ++r) {
            for (int c = 0; c < n; ++c) {
                out << ((rows[r] >> c) & 1);
            }
            out << "\n";
        }
    }
};

// Fixed-density Simulated Annealing with 1-0 swap moves
bool search_fixed_density(int m, int n, int s, int t, int target_ones,
                          double time_limit_sec, uint64_t seed,
                          const std::vector<u64>* init_rows,
                          std::vector<u64>& best_rows_out) {
    std::mt19937_64 rng(seed);
    ZState st(m, n, s, t);
    if (init_rows && (int)init_rows->size() == m) {
        st.rows = *init_rows;
        st.ones = 0;
        for (int r = 0; r < m; ++r) st.ones += std::popcount(st.rows[r]);
        // Adjust to target_ones randomly
        while (st.ones < target_ones) {
            int r = rng() % m, c = rng() % n;
            if (!(st.rows[r] & (1ULL << c))) {
                st.rows[r] |= (1ULL << c);
                st.ones++;
            }
        }
        while (st.ones > target_ones) {
            int r = rng() % m, c = rng() % n;
            if (st.rows[r] & (1ULL << c)) {
                st.rows[r] ^= (1ULL << c);
                st.ones--;
            }
        }
        st.energy = st.compute_energy();
    } else {
        st.init_random(target_ones, rng);
    }

    if (st.energy == 0) {
        best_rows_out = st.rows;
        return true;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::uniform_real_distribution<double> u01(0.0, 1.0);

    i64 best_E = st.energy;
    best_rows_out = st.rows;

    // Multi-restart SA with swap moves (remove a 1, add a 0)
    int restart = 0;
    while (true) {
        auto now = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(now - t0).count();
        if (elapsed >= time_limit_sec) break;

        if (restart > 0) {
            // Re-seed from best with kick, or fresh random only if stuck at high energy
            if (restart % 5 == 0 && !init_rows && best_E > 15) {
                st.init_random(target_ones, rng);
            } else {
                st.rows = best_rows_out;
                st.ones = target_ones;
                st.energy = st.compute_energy();
                int kicks = 2 + (rng() % 6);
                for (int k = 0; k < kicks; ++k) {
                    int r1, c1, r2, c2;
                    do { r1 = rng() % m; c1 = rng() % n; } while (!(st.rows[r1] & (1ULL << c1)));
                    do { r2 = rng() % m; c2 = rng() % n; } while (st.rows[r2] & (1ULL << c2));
                    st.rows[r1] ^= (1ULL << c1);
                    st.rows[r2] ^= (1ULL << c2);
                }
                st.energy = st.compute_energy();
            }
        }
        restart++;

        double T_start = 4.0;
        double T_end = 0.05;
        int steps_per_restart = (s == 3) ? 120000 : 40000;
        for (int step = 0; step < steps_per_restart; ++step) {
            if ((step & 1023) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= time_limit_sec) return false;
            }
            double frac = (double)step / steps_per_restart;
            double T = T_start * std::pow(T_end / T_start, frac);

            // Pick a 1-cell to remove and a 0-cell to add
            int r1, c1, r2, c2;
            do { r1 = rng() % m; c1 = rng() % n; } while (!(st.rows[r1] & (1ULL << c1)));
            do { r2 = rng() % m; c2 = rng() % n; } while (st.rows[r2] & (1ULL << c2));

            i64 d1 = st.flip_delta(r1, c1);
            st.apply_flip(r1, c1, d1);
            i64 d2 = st.flip_delta(r2, c2);
            i64 dE = d1 + d2;

            if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
                st.apply_flip(r2, c2, d2);
                if (st.energy < best_E) {
                    best_E = st.energy;
                    best_rows_out = st.rows;
                    if (best_E == 0) return true;
                }
            } else {
                // Revert first flip
                st.apply_flip(r1, c1, -d1);
            }
        }
    }
    return false;
}

// Fast cyclic (circulant) search for square n x n matrices (useful for K_{3,3} n=25, K_{4,4} n=14..16)
int search_cyclic(int n, int s, int t, int min_deg, int max_deg, double time_limit_sec,
                  uint64_t seed, std::vector<u64>& best_rows_out) {
    std::mt19937_64 rng(seed);
    int best_ones = 0;
    auto t0 = std::chrono::steady_clock::now();

    for (int deg = min_deg; deg <= max_deg; ++deg) {
        // SA over first-row support of size `deg`
        u64 mask = 0;
        std::vector<int> idx(n);
        for (int i = 0; i < n; ++i) idx[i] = i;
        std::shuffle(idx.begin(), idx.end(), rng);
        for (int i = 0; i < deg; ++i) mask |= (1ULL << idx[i]);

        auto eval_circ = [&](u64 row0) -> i64 {
            // Build circulant rows; by cyclic symmetry only check s-subsets containing row 0!
            u64 rows[64];
            u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
            for (int r = 0; r < n; ++r) {
                rows[r] = ((row0 << r) | (row0 >> (n - r))) & full;
            }
            i64 E = 0;
            if (s == 3) {
                for (int j = 1; j < n; ++j) {
                    u64 r0j = rows[0] & rows[j];
                    if (std::popcount(r0j) < t) continue;
                    for (int k = j + 1; k < n; ++k) {
                        int pc = std::popcount(r0j & rows[k]);
                        if (pc >= t) E += comb_t(pc, t);
                    }
                }
            } else if (s == 4) {
                for (int j = 1; j < n; ++j) {
                    u64 r0j = rows[0] & rows[j];
                    if (std::popcount(r0j) < t) continue;
                    for (int k = j + 1; k < n; ++k) {
                        u64 r0jk = r0j & rows[k];
                        if (std::popcount(r0jk) < t) continue;
                        for (int l = k + 1; l < n; ++l) {
                            int pc = std::popcount(r0jk & rows[l]);
                            if (pc >= t) E += comb_t(pc, t);
                        }
                    }
                }
            }
            return E;
        };

        i64 cur_E = eval_circ(mask);
        bool found = (cur_E == 0);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        int max_steps = 30000;
        for (int step = 0; step < max_steps && !found; ++step) {
            if ((step & 511) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= time_limit_sec) break;
            }
            double T = 3.0 * std::pow(0.05 / 3.0, (double)step / max_steps);
            int c1, c2;
            do { c1 = rng() % n; } while (!(mask & (1ULL << c1)));
            do { c2 = rng() % n; } while (mask & (1ULL << c2));
            u64 cand = mask ^ (1ULL << c1) ^ (1ULL << c2);
            i64 new_E = eval_circ(cand);
            i64 dE = new_E - cur_E;
            if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
                mask = cand;
                cur_E = new_E;
                if (cur_E == 0) found = true;
            }
        }
        if (found) {
            best_ones = n * deg;
            best_rows_out.resize(n);
            u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
            for (int r = 0; r < n; ++r) {
                best_rows_out[r] = ((mask << r) | (mask >> (n - r))) & full;
            }
        }
    }
    return best_ones;
}

static bool load_matrix(const std::string& path, int m, int n, std::vector<u64>& out_rows) {
    std::ifstream f(path);
    if (!f) return false;
    out_rows.assign(m, 0ULL);
    std::string line;
    int r = 0;
    while (r < m && std::getline(f, line)) {
        // strip whitespace
        std::string bits;
        for (char ch : line) {
            if (ch == '0' || ch == '1') bits.push_back(ch);
        }
        if (bits.empty()) continue;
        u64 mask = 0;
        for (int c = 0; c < n && c < (int)bits.size(); ++c) {
            if (bits[c] == '1') mask |= (1ULL << c);
        }
        out_rows[r++] = mask;
    }
    return r > 0;
}

int main(int argc, char** argv) {
    if (argc < 7) {
        std::cerr << "Usage: z_search <m> <n> <s> <t> <start_ones> <time_sec> [seed] [out_file] [mode: sa|cyclic] [seed_file]\n";
        return 1;
    }
    int m = std::stoi(argv[1]);
    int n = std::stoi(argv[2]);
    int s = std::stoi(argv[3]);
    int t = std::stoi(argv[4]);
    int start_ones = std::stoi(argv[5]);
    double time_sec = std::stod(argv[6]);
    uint64_t seed = (argc >= 8) ? std::stoull(argv[7]) : 42ULL;
    std::string out_file = (argc >= 9) ? argv[8] : "";
    std::string mode = (argc >= 10) ? argv[9] : "sa";
    std::string seed_file = (argc >= 11) ? argv[10] : "";

    if (mode == "cyclic") {
        if (m != n) {
            std::cerr << "cyclic mode requires m == n\n";
            return 1;
        }
        std::vector<u64> best_rows;
        int min_deg = start_ones / n;
        int max_deg = min_deg + 3;
        int best = search_cyclic(n, s, t, min_deg, max_deg, time_sec, seed, best_rows);
        std::cout << "CYCLIC Z(" << m << "," << n << "," << s << "," << t << ") >= " << best << "\n";
        if (best > 0 && !out_file.empty()) {
            std::ofstream f(out_file);
            ZState tmp(m, n, s, t);
            tmp.rows = best_rows;
            tmp.print_matrix(f);
        }
        return 0;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<u64> cur_best;
    int best_ones = 0;
    int target = start_ones;

    if (!seed_file.empty()) {
        std::vector<u64> loaded;
        if (load_matrix(seed_file, m, n, loaded)) {
            ZState chk(m, n, s, t);
            chk.rows = loaded;
            int cnt = 0;
            for (int r = 0; r < m; ++r) cnt += std::popcount(loaded[r]);
            cur_best = loaded;
            if (chk.compute_energy() == 0) {
                best_ones = cnt;
                std::cout << "[SEED_OK] Z(" << m << "," << n << "," << s << "," << t << ") >= "
                          << best_ones << " from " << seed_file << "\n" << std::flush;
                if (!out_file.empty()) {
                    std::ofstream f(out_file);
                    chk.print_matrix(f);
                }
                if (target <= best_ones) target = best_ones + 1;
            }
        }
    }

    while (true) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double rem = time_sec - elapsed;
        if (rem <= 0.1) break;

        std::vector<u64> cand_rows;
        bool ok = search_fixed_density(m, n, s, t, target, rem, seed + target * 1009ULL,
                                       cur_best.empty() ? nullptr : &cur_best, cand_rows);
        if (ok) {
            // Double check energy == 0
            ZState chk(m, n, s, t);
            chk.rows = cand_rows;
            if (chk.compute_energy() != 0) {
                std::cerr << "INTERNAL ERROR: energy mismatch!\n";
                return 2;
            }
            cur_best = cand_rows;
            best_ones = target;
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[FOUND] Z(" << m << "," << n << "," << s << "," << t << ") >= "
                      << best_ones << " (elapsed " << el << "s)\n" << std::flush;
            if (!out_file.empty()) {
                std::ofstream f(out_file);
                chk.print_matrix(f);
            }
            target++;
        } else {
            break;
        }
    }
    std::cout << "DONE Z(" << m << "," << n << "," << s << "," << t << ") best_LB=" << best_ones << "\n";
    return 0;
}

