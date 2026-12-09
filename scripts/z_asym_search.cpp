// Multi-threaded bit-parallel local search for general (non-symmetric) n x n
// K_{s,t}-free binary matrices (s, t in {3, 4}, n <= 64), seeded from symmetric witnesses.
//
// Modes:
//   asym_pen : multi-threaded variable-weight penalized SA (obj = ones - lambda * E)
//   asym_sa  : multi-threaded fixed-weight 1-0 swap SA (auto-increments target_ones)
//
// Compile:
//   g++ -O3 -std=c++20 -pthread scripts/z_asym_search.cpp -o scripts/z_asym_search.exe

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <string>
#include <thread>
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

struct AsymState {
    int n, s, t;
    std::vector<u64> rows;
    int ones = 0;
    i64 energy = 0;

    AsymState(int n_, int s_, int t_) : n(n_), s(s_), t(t_), rows(n_, 0ULL) {}

    int count_ones() const {
        int c = 0;
        for (int i = 0; i < n; ++i) c += std::popcount(rows[i]);
        return c;
    }

    int asymmetry_pairs() const {
        int diff = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (((rows[i] >> j) & 1ULL) != ((rows[j] >> i) & 1ULL)) diff++;
            }
        }
        return diff;
    }

    i64 compute_energy() const {
        i64 E = 0;
        if (s == 3) {
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    u64 ij = rows[i] & rows[j];
                    if (std::popcount(ij) < t) continue;
                    for (int k = j + 1; k < n; ++k) {
                        int pc = std::popcount(ij & rows[k]);
                        if (pc >= t) E += comb_t(pc, t);
                    }
                }
            }
        } else if (s == 4) {
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    u64 ij = rows[i] & rows[j];
                    if (std::popcount(ij) < t) continue;
                    for (int k = j + 1; k < n; ++k) {
                        u64 ijk = ij & rows[k];
                        if (std::popcount(ijk) < t) continue;
                        for (int l = k + 1; l < n; ++l) {
                            int pc = std::popcount(ijk & rows[l]);
                            if (pc >= t) E += comb_t(pc, t);
                        }
                    }
                }
            }
        }
        return E;
    }

    i64 flip_delta(int r, int c) const {
        u64 bit = 1ULL << c;
        bool was_one = (rows[r] & bit) != 0;
        int active[64];
        int na = 0;
        for (int i = 0; i < n; ++i) {
            if (i != r && (rows[i] & bit)) active[na++] = i;
        }
        if (na < s - 1) return 0;

        u64 rr = rows[r];
        i64 dE = 0;
        if (s == 3) {
            int req = was_one ? t : (t - 1);
            for (int a = 0; a < na; ++a) {
                u64 ra = rr & rows[active[a]];
                if (std::popcount(ra) < req) continue;
                for (int b = a + 1; b < na; ++b) {
                    int pc = std::popcount(ra & rows[active[b]]);
                    dE += was_one ? delta_dec(pc, t) : delta_inc(pc, t);
                }
            }
        } else if (s == 4) {
            int req = was_one ? t : (t - 1);
            for (int a = 0; a < na; ++a) {
                u64 ra = rr & rows[active[a]];
                if (std::popcount(ra) < req) continue;
                for (int b = a + 1; b < na; ++b) {
                    u64 rab = ra & rows[active[b]];
                    if (std::popcount(rab) < req) continue;
                    for (int d = b + 1; d < na; ++d) {
                        int pc = std::popcount(rab & rows[active[d]]);
                        dE += was_one ? delta_dec(pc, t) : delta_inc(pc, t);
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

    void add_best_zeros_to_target(int target_ones, std::mt19937_64& rng) {
        ones = count_ones();
        energy = compute_energy();
        while (ones < target_ones) {
            // Find min-delta 0-cell (random tie break among sampled or all)
            i64 best_d = (i64)1e18;
            std::vector<std::pair<int, int>> ties;
            for (int r = 0; r < n; ++r) {
                for (int c = 0; c < n; ++c) {
                    if ((rows[r] >> c) & 1ULL) continue;
                    i64 d = flip_delta(r, c);
                    if (d < best_d) {
                        best_d = d;
                        ties.clear();
                        ties.push_back({r, c});
                    } else if (d == best_d) {
                        ties.push_back({r, c});
                    }
                }
            }
            if (ties.empty()) break;
            auto [br, bc] = ties[rng() % ties.size()];
            apply_flip(br, bc, best_d);
        }
        while (ones > target_ones) {
            int r = rng() % n, c = rng() % n;
            if ((rows[r] >> c) & 1ULL) {
                i64 d = flip_delta(r, c);
                apply_flip(r, c, d);
            }
        }
    }

    void print_matrix(std::ostream& out) const {
        for (int r = 0; r < n; ++r) {
            for (int c = 0; c < n; ++c) {
                out << ((rows[r] >> c) & 1ULL);
            }
            out << "\n";
        }
    }
};

static bool load_matrix(const std::string& path, int n, std::vector<u64>& out_rows) {
    std::ifstream f(path);
    if (!f) return false;
    out_rows.assign(n, 0ULL);
    std::string line;
    int r = 0;
    while (r < n && std::getline(f, line)) {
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
    return r == n;
}

static bool verify_clean(const std::vector<u64>& rows, int n, int s, int t, int& out_ones, int& out_asym) {
    AsymState chk(n, s, t);
    chk.rows = rows;
    out_ones = chk.count_ones();
    out_asym = chk.asymmetry_pairs();
    return chk.compute_energy() == 0;
}

void run_asym_pen(int n, int s, int t, double time_sec, uint64_t base_seed,
                  int threads, const std::string& out_file, const std::string& seed_file) {
    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    std::vector<u64> global_best;
    int global_best_ones = 0;

    std::vector<u64> loaded;
    if (!load_matrix(seed_file, n, loaded)) {
        std::cerr << "[ERR] Failed to load seed file: " << seed_file << "\n";
        return;
    }
    int init_ones = 0, init_asym = 0;
    if (!verify_clean(loaded, n, s, t, init_ones, init_asym)) {
        std::cerr << "[ERR] Seed file is NOT K_{s,t}-free: " << seed_file << "\n";
        return;
    }
    global_best = loaded;
    global_best_ones = init_ones;
    std::cout << "[SEED_OK] Z(" << n << "," << n << "," << s << "," << t << ") >= "
              << init_ones << " (asym_pairs=" << init_asym << ") from " << seed_file << "\n" << std::flush;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 104729ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        AsymState st(n, s, t);
        double lambda = 1.05 + 0.12 * (tid % 6); // 1.05 .. 1.65 against +/-1 bit flip

        int epoch = 0;
        while (true) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= time_sec) break;

            {
                std::lock_guard<std::mutex> lk(mtx);
                st.rows = global_best;
                st.ones = st.count_ones();
                st.energy = st.compute_energy();
            }
            if (epoch > 0) {
                int kicks = (epoch % 3 == 0) ? (4 + (rng() % 5)) : (1 + (rng() % 3));
                for (int k = 0; k < kicks; ++k) {
                    int r = rng() % n, c = rng() % n;
                    i64 d = st.flip_delta(r, c);
                    st.apply_flip(r, c, d);
                }
            }
            epoch++;

            double T_start = 0.8 + 0.2 * (tid % 4);
            double T_end = 0.03;
            int steps = (s == 3) ? 250000 : 80000;
            for (int step = 0; step < steps; ++step) {
                if ((step & 1023) == 0) {
                    double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= time_sec) return;
                }
                double frac = (double)step / steps;
                double T = T_start * std::pow(T_end / T_start, frac);
                int r = rng() % n, c = rng() % n;
                int dw = ((st.rows[r] >> c) & 1ULL) ? -1 : 1;
                i64 dE = st.flip_delta(r, c);
                double d_obj = (double)dw - lambda * (double)dE;
                if (d_obj >= 0.0 || u01(rng) < std::exp(d_obj / T)) {
                    st.apply_flip(r, c, dE);
                    if (st.energy == 0 && st.ones > global_best_ones) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (st.ones > global_best_ones) {
                            int chk_ones = 0, chk_asym = 0;
                            if (verify_clean(st.rows, n, s, t, chk_ones, chk_asym)) {
                                global_best = st.rows;
                                global_best_ones = chk_ones;
                                double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "[FOUND_PEN tid=" << tid << "] Z(" << n << "," << n << "," << s << "," << t
                                          << ") >= " << global_best_ones << " (asym_pairs=" << chk_asym
                                          << ", elapsed " << now_el << "s)\n" << std::flush;
                                if (!out_file.empty()) {
                                    std::ofstream f(out_file);
                                    st.print_matrix(f);
                                }
                            } else {
                                std::cerr << "[INTERNAL ERROR] energy/verification mismatch in asym_pen!\n";
                                return;
                            }
                        }
                    }
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();
    std::cout << "DONE asym_pen best_LB=" << global_best_ones << "\n" << std::flush;
}

void run_asym_sa(int n, int s, int t, double time_sec, uint64_t base_seed,
                 int threads, const std::string& out_file, const std::string& seed_file) {
    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    std::vector<u64> loaded;
    if (!load_matrix(seed_file, n, loaded)) {
        std::cerr << "[ERR] Failed to load seed file: " << seed_file << "\n";
        return;
    }
    int init_ones = 0, init_asym = 0;
    if (!verify_clean(loaded, n, s, t, init_ones, init_asym)) {
        std::cerr << "[ERR] Seed file is NOT K_{s,t}-free: " << seed_file << "\n";
        return;
    }
    std::vector<u64> global_best = loaded;
    int global_best_ones = init_ones;
    int target = init_ones + 1;
    std::cout << "[SEED_OK] Z(" << n << "," << n << "," << s << "," << t << ") >= "
              << init_ones << " (asym_pairs=" << init_asym << ") -> searching target=" << target
              << "\n" << std::flush;

    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= time_sec - 0.1) break;

        std::atomic<bool> found{false};
        std::vector<u64> level_solution;
        std::atomic<i64> best_E_seen{1000000};

        auto worker = [&](int tid) {
            std::mt19937_64 rng(base_seed + (uint64_t)target * 10007ULL + (uint64_t)tid * 999983ULL);
            std::uniform_real_distribution<double> u01(0.0, 1.0);
            AsymState st(n, s, t);
            std::vector<u64> local_best;
            i64 local_best_E = 1000000;

            int restart = 0;
            while (!found.load(std::memory_order_relaxed)) {
                double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (now_el >= time_sec) break;

                if (restart == 0 || (restart % 4 == 0 && local_best_E > 10)) {
                    std::lock_guard<std::mutex> lk(mtx);
                    st.rows = global_best;
                    st.add_best_zeros_to_target(target, rng);
                    if (tid % 2 == 1) {
                        int swaps = 1 + (rng() % 3);
                        for (int k = 0; k < swaps; ++k) {
                            int r1, c1, r2, c2;
                            do { r1 = rng() % n; c1 = rng() % n; } while (!((st.rows[r1] >> c1) & 1ULL));
                            do { r2 = rng() % n; c2 = rng() % n; } while ((st.rows[r2] >> c2) & 1ULL);
                            i64 d1 = st.flip_delta(r1, c1); st.apply_flip(r1, c1, d1);
                            i64 d2 = st.flip_delta(r2, c2); st.apply_flip(r2, c2, d2);
                        }
                    }
                } else {
                    st.rows = local_best;
                    st.ones = target;
                    st.energy = st.compute_energy();
                    int kicks = 2 + (rng() % 5);
                    for (int k = 0; k < kicks; ++k) {
                        int r1, c1, r2, c2;
                        do { r1 = rng() % n; c1 = rng() % n; } while (!((st.rows[r1] >> c1) & 1ULL));
                        do { r2 = rng() % n; c2 = rng() % n; } while ((st.rows[r2] >> c2) & 1ULL);
                        st.rows[r1] ^= (1ULL << c1);
                        st.rows[r2] ^= (1ULL << c2);
                    }
                    st.energy = st.compute_energy();
                }

                if (st.energy < local_best_E) {
                    local_best_E = st.energy;
                    local_best = st.rows;
                    if (local_best_E < best_E_seen.load()) best_E_seen.store(local_best_E);
                }
                if (st.energy == 0) {
                    std::lock_guard<std::mutex> lk(mtx);
                    if (!found.load()) {
                        level_solution = st.rows;
                        found.store(true);
                    }
                    return;
                }

                double T_start = 2.0 + 0.5 * (tid % 4);
                double T_end = 0.03;
                int steps = (s == 3) ? 160000 : 60000;
                for (int step = 0; step < steps; ++step) {
                    if ((step & 1023) == 0) {
                        if (found.load(std::memory_order_relaxed)) return;
                        double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        if (e2 >= time_sec) return;
                    }
                    double frac = (double)step / steps;
                    double T = T_start * std::pow(T_end / T_start, frac);
                    int r1, c1, r2, c2;
                    do { r1 = rng() % n; c1 = rng() % n; } while (!((st.rows[r1] >> c1) & 1ULL));
                    do { r2 = rng() % n; c2 = rng() % n; } while ((st.rows[r2] >> c2) & 1ULL);

                    i64 d1 = st.flip_delta(r1, c1);
                    st.apply_flip(r1, c1, d1);
                    i64 d2 = st.flip_delta(r2, c2);
                    i64 dE = d1 + d2;
                    if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
                        st.apply_flip(r2, c2, d2);
                        if (st.energy < local_best_E) {
                            local_best_E = st.energy;
                            local_best = st.rows;
                            if (local_best_E < best_E_seen.load()) best_E_seen.store(local_best_E);
                            if (local_best_E == 0) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (!found.load()) {
                                    level_solution = st.rows;
                                    found.store(true);
                                }
                                return;
                            }
                        }
                    } else {
                        st.apply_flip(r1, c1, -d1);
                    }
                }
                restart++;
            }
        };

        std::vector<std::thread> pool;
        for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
        for (auto& th : pool) th.join();

        if (found.load()) {
            int chk_ones = 0, chk_asym = 0;
            if (!verify_clean(level_solution, n, s, t, chk_ones, chk_asym) || chk_ones != target) {
                std::cerr << "[INTERNAL ERROR] verification failed in asym_sa!\n";
                return;
            }
            global_best = level_solution;
            global_best_ones = chk_ones;
            double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[FOUND_SA] Z(" << n << "," << n << "," << s << "," << t << ") >= "
                      << global_best_ones << " (asym_pairs=" << chk_asym
                      << ", elapsed " << now_el << "s)\n" << std::flush;
            if (!out_file.empty()) {
                std::ofstream f(out_file);
                AsymState tmp(n, s, t);
                tmp.rows = global_best;
                tmp.print_matrix(f);
            }
            target++;
        } else {
            std::cout << "[STOP] target=" << target << " best_E_seen=" << best_E_seen.load() << "\n" << std::flush;
            break;
        }
    }
    std::cout << "DONE asym_sa best_LB=" << global_best_ones << "\n" << std::flush;
}

int main(int argc, char** argv) {
    if (argc < 10) {
        std::cerr << "Usage: z_asym_search <asym_pen|asym_sa> <n> <s> <t> <time_sec> <threads> <seed> <out_file> <seed_file>\n";
        return 1;
    }
    std::string mode = argv[1];
    int n = std::stoi(argv[2]);
    int s = std::stoi(argv[3]);
    int t = std::stoi(argv[4]);
    double time_sec = std::stod(argv[5]);
    int threads = std::stoi(argv[6]);
    uint64_t seed = std::stoull(argv[7]);
    std::string out_file = argv[8];
    std::string seed_file = argv[9];

    if (mode == "asym_pen") {
        run_asym_pen(n, s, t, time_sec, seed, threads, out_file, seed_file);
    } else if (mode == "asym_sa") {
        run_asym_sa(n, s, t, time_sec, seed, threads, out_file, seed_file);
    } else {
        std::cerr << "Unknown mode: " << mode << "\n";
        return 1;
    }
    return 0;
}
