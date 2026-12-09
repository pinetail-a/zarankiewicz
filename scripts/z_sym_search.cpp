// Fast multi-threaded bit-parallel local search for diagonally symmetric (A = A^T)
// K_{s,t}-free binary matrices (s, t in {3, 4}, n <= 64).
//
// Modes:
//   sym_sa     : multi-threaded fixed-weight SA (auto-increments target_ones when E=0 found)
//   sym_pen    : multi-threaded variable-weight penalized SA (maximizing ones - penalty * E)
//   sym_abelian: fast O(n^2) symmetric Cayley sum-matrix A[x,y] = 1[x+y in S] on Z_a x Z_b (or Z_a x Z_b x Z_c)
//   sym_block  : symmetric k-block Hankel/circulant matrix search for n = k * b
//
// Compile:
//   g++ -O3 -march=native -std=c++20 -pthread scripts/z_sym_search.cpp -o scripts/z_sym_search.exe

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
#include <sstream>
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

struct SymState {
    int n, s, t;
    std::vector<u64> rows;
    int ones = 0;
    i64 energy = 0;

    SymState(int n_, int s_, int t_) : n(n_), s(s_), t(t_), rows(n_, 0ULL) {}

    bool is_symmetric() const {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (((rows[i] >> j) & 1ULL) != ((rows[j] >> i) & 1ULL)) return false;
            }
        }
        return true;
    }

    int count_ones() const {
        int c = 0;
        for (int i = 0; i < n; ++i) c += std::popcount(rows[i]);
        return c;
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

    // Exact delta for flipping single entry (r, c)
    i64 flip_delta_single(int r, int c) const {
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

    void apply_single(int r, int c, i64 dE) {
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

    // Flip symmetric pair: if i == j flips diagonal (i,i) once; else flips (i,j) and (j,i).
    // Returns delta E and applies the move.
    i64 apply_sym_flip(int i, int j) {
        if (i == j) {
            i64 d = flip_delta_single(i, i);
            apply_single(i, i, d);
            return d;
        } else {
            i64 d1 = flip_delta_single(i, j);
            apply_single(i, j, d1);
            i64 d2 = flip_delta_single(j, i);
            apply_single(j, i, d2);
            return d1 + d2;
        }
    }

    void init_random_sym(int target_ones, std::mt19937_64& rng) {
        std::fill(rows.begin(), rows.end(), 0ULL);
        std::vector<std::pair<int, int>> off;
        std::vector<int> diag;
        for (int i = 0; i < n; ++i) {
            diag.push_back(i);
            for (int j = i + 1; j < n; ++j) off.push_back({i, j});
        }
        std::shuffle(off.begin(), off.end(), rng);
        std::shuffle(diag.begin(), diag.end(), rng);
        int cur = 0;
        int oi = 0;
        while (cur + 2 <= target_ones && oi < (int)off.size()) {
            // Keep roughly proportionate diagonal density
            if (cur == target_ones - 1) break;
            auto [i, j] = off[oi++];
            rows[i] |= (1ULL << j);
            rows[j] |= (1ULL << i);
            cur += 2;
        }
        int di = 0;
        while (cur < target_ones && di < (int)diag.size()) {
            int i = diag[di++];
            rows[i] |= (1ULL << i);
            cur++;
        }
        // If still short (odd/even edge case), convert diagonal or add off-diag
        while (cur + 2 <= target_ones && oi < (int)off.size()) {
            auto [i, j] = off[oi++];
            rows[i] |= (1ULL << j);
            rows[j] |= (1ULL << i);
            cur += 2;
        }
        ones = count_ones();
        energy = compute_energy();
    }

    void adjust_to_target_sym(int target_ones, std::mt19937_64& rng) {
        while (ones + 2 <= target_ones) {
            int i = rng() % n, j = rng() % n;
            if (i != j && !((rows[i] >> j) & 1ULL)) {
                rows[i] |= (1ULL << j);
                rows[j] |= (1ULL << i);
                ones += 2;
            } else if (i == j && !((rows[i] >> i) & 1ULL)) {
                rows[i] |= (1ULL << i);
                ones += 1;
            }
        }
        while (ones < target_ones) {
            int i = rng() % n;
            if (!((rows[i] >> i) & 1ULL)) {
                rows[i] |= (1ULL << i);
                ones += 1;
            } else {
                // Turn off a diag and turn on an off-diag pair
                int u = rng() % n, v = rng() % n;
                if (u != v && !((rows[u] >> v) & 1ULL)) {
                    rows[i] ^= (1ULL << i);
                    rows[u] |= (1ULL << v);
                    rows[v] |= (1ULL << u);
                    ones += 1;
                }
            }
        }
        while (ones - 2 >= target_ones) {
            int i = rng() % n, j = rng() % n;
            if (i != j && ((rows[i] >> j) & 1ULL)) {
                rows[i] ^= (1ULL << j);
                rows[j] ^= (1ULL << i);
                ones -= 2;
            } else if (i == j && ((rows[i] >> i) & 1ULL)) {
                rows[i] ^= (1ULL << i);
                ones -= 1;
            }
        }
        while (ones > target_ones) {
            int i = rng() % n;
            if ((rows[i] >> i) & 1ULL) {
                rows[i] ^= (1ULL << i);
                ones -= 1;
            } else {
                int u = rng() % n, v = rng() % n;
                if (u != v && ((rows[u] >> v) & 1ULL)) {
                    rows[u] ^= (1ULL << v);
                    rows[v] ^= (1ULL << u);
                    rows[i] |= (1ULL << i);
                    ones -= 1;
                }
            }
        }
        energy = compute_energy();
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
    return r > 0;
}

static bool verify_clean(const std::vector<u64>& rows, int n, int s, int t, int& out_ones) {
    SymState chk(n, s, t);
    chk.rows = rows;
    if (!chk.is_symmetric()) return false;
    out_ones = chk.count_ones();
    return chk.compute_energy() == 0;
}

// Perform a random weight-preserving symmetric swap (returns true if applied, also records delta)
static bool try_sym_swap(SymState& st, std::mt19937_64& rng, double T, std::uniform_real_distribution<double>& u01) {
    int n = st.n;
    int rtype = rng() % 100;
    if (rtype < 84) {
        // Off-diag 1-pair <-> Off-diag 0-pair
        int i1, j1, i2, j2;
        for (int tries = 0; tries < 20; ++tries) {
            i1 = rng() % n; j1 = rng() % n;
            if (i1 != j1 && ((st.rows[i1] >> j1) & 1ULL)) goto found1;
        }
        return false;
    found1:
        for (int tries = 0; tries < 20; ++tries) {
            i2 = rng() % n; j2 = rng() % n;
            if (i2 != j2 && !((st.rows[i2] >> j2) & 1ULL)) goto found2;
        }
        return false;
    found2:
        i64 d1 = st.apply_sym_flip(i1, j1);
        i64 d2 = st.apply_sym_flip(i2, j2);
        i64 dE = d1 + d2;
        if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
            return true;
        }
        st.apply_sym_flip(i2, j2);
        st.apply_sym_flip(i1, j1);
        return false;
    } else if (rtype < 94) {
        // Diag 1 <-> Diag 0
        int d1 = -1, d0 = -1;
        for (int tries = 0; tries < 15; ++tries) {
            int x = rng() % n;
            if ((st.rows[x] >> x) & 1ULL) { d1 = x; break; }
        }
        for (int tries = 0; tries < 15; ++tries) {
            int x = rng() % n;
            if (!((st.rows[x] >> x) & 1ULL)) { d0 = x; break; }
        }
        if (d1 < 0 || d0 < 0) return false;
        i64 delta1 = st.apply_sym_flip(d1, d1);
        i64 delta2 = st.apply_sym_flip(d0, d0);
        i64 dE = delta1 + delta2;
        if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
            return true;
        }
        st.apply_sym_flip(d0, d0);
        st.apply_sym_flip(d1, d1);
        return false;
    } else if (rtype < 97) {
        // Off-diag 1-pair -> 0 and 2 diag 0s -> 1
        int i1 = -1, j1 = -1, d0a = -1, d0b = -1;
        for (int tries = 0; tries < 20; ++tries) {
            int i = rng() % n, j = rng() % n;
            if (i != j && ((st.rows[i] >> j) & 1ULL)) { i1 = i; j1 = j; break; }
        }
        for (int tries = 0; tries < 20; ++tries) {
            int x = rng() % n;
            if (!((st.rows[x] >> x) & 1ULL)) {
                if (d0a < 0) d0a = x;
                else if (x != d0a) { d0b = x; break; }
            }
        }
        if (i1 < 0 || d0b < 0) return false;
        i64 da = st.apply_sym_flip(i1, j1);
        i64 db = st.apply_sym_flip(d0a, d0a);
        i64 dc = st.apply_sym_flip(d0b, d0b);
        i64 dE = da + db + dc;
        if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
            return true;
        }
        st.apply_sym_flip(d0b, d0b);
        st.apply_sym_flip(d0a, d0a);
        st.apply_sym_flip(i1, j1);
        return false;
    } else {
        // 2 diag 1s -> 0 and off-diag 0-pair -> 1
        int d1a = -1, d1b = -1, i2 = -1, j2 = -1;
        for (int tries = 0; tries < 20; ++tries) {
            int x = rng() % n;
            if ((st.rows[x] >> x) & 1ULL) {
                if (d1a < 0) d1a = x;
                else if (x != d1a) { d1b = x; break; }
            }
        }
        for (int tries = 0; tries < 20; ++tries) {
            int i = rng() % n, j = rng() % n;
            if (i != j && !((st.rows[i] >> j) & 1ULL)) { i2 = i; j2 = j; break; }
        }
        if (d1b < 0 || i2 < 0) return false;
        i64 da = st.apply_sym_flip(d1a, d1a);
        i64 db = st.apply_sym_flip(d1b, d1b);
        i64 dc = st.apply_sym_flip(i2, j2);
        i64 dE = da + db + dc;
        if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
            return true;
        }
        st.apply_sym_flip(i2, j2);
        st.apply_sym_flip(d1b, d1b);
        st.apply_sym_flip(d1a, d1a);
        return false;
    }
}

void run_sym_sa(int n, int s, int t, int start_ones, double time_sec, uint64_t base_seed,
                int threads, const std::string& out_file, const std::string& seed_file) {
    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    std::vector<u64> global_best;
    int global_best_ones = 0;
    int target = start_ones;

    if (!seed_file.empty()) {
        std::vector<u64> loaded;
        if (load_matrix(seed_file, n, loaded)) {
            int cnt = 0;
            if (verify_clean(loaded, n, s, t, cnt)) {
                global_best = loaded;
                global_best_ones = cnt;
                std::cout << "[SEED_OK] sym Z(" << n << "," << n << "," << s << "," << t << ") >= "
                          << cnt << " from " << seed_file << "\n" << std::flush;
                if (target <= cnt) target = cnt + 1;
            } else {
                std::cerr << "[WARN] Seed file invalid or not symmetric: " << seed_file << "\n";
            }
        }
    }

    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= time_sec - 0.1) break;

        std::atomic<bool> found{false};
        std::vector<u64> level_solution;
        std::atomic<i64> best_E_seen{1000000};

        auto worker = [&](int tid) {
            std::mt19937_64 rng(base_seed + (uint64_t)target * 10007ULL + (uint64_t)tid * 999983ULL);
            std::uniform_real_distribution<double> u01(0.0, 1.0);
            SymState st(n, s, t);
            std::vector<u64> local_best;
            i64 local_best_E = 1000000;

            int restart = 0;
            while (!found.load(std::memory_order_relaxed)) {
                double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (now_el >= time_sec) break;

                if (restart == 0 || (restart % 4 == 0 && tid % 2 == 1 && local_best_E > 12)) {
                    std::vector<u64> seed_copy;
                    {
                        std::lock_guard<std::mutex> lk(mtx);
                        seed_copy = global_best;
                    }
                    if (!seed_copy.empty() && (tid % 3 != 2 || restart == 0)) {
                        st.rows = seed_copy;
                        st.ones = st.count_ones();
                        st.adjust_to_target_sym(target, rng);
                    } else {
                        st.init_random_sym(target, rng);
                    }
                } else {
                    st.rows = local_best;
                    st.ones = target;
                    st.energy = st.compute_energy();
                    int kicks = 2 + (rng() % 5);
                    for (int k = 0; k < kicks; ++k) {
                        int i1 = rng() % n, j1 = rng() % n;
                        int i2 = rng() % n, j2 = rng() % n;
                        if (i1 != j1 && i2 != j2 && ((st.rows[i1] >> j1) & 1ULL) && !((st.rows[i2] >> j2) & 1ULL)) {
                            st.rows[i1] ^= (1ULL << j1); st.rows[j1] ^= (1ULL << i1);
                            st.rows[i2] |= (1ULL << j2); st.rows[j2] |= (1ULL << i2);
                        }
                    }
                    st.energy = st.compute_energy();
                }
                if (st.energy < local_best_E) {
                    local_best_E = st.energy;
                    local_best = st.rows;
                }
                if (st.energy == 0) {
                    std::lock_guard<std::mutex> lk(mtx);
                    if (!found.load()) {
                        level_solution = st.rows;
                        found.store(true);
                    }
                    return;
                }

                double T_start = 2.5 + 0.5 * (tid % 4);
                double T_end = 0.04;
                int steps = (s == 3) ? 150000 : 50000;
                for (int step = 0; step < steps; ++step) {
                    if ((step & 1023) == 0) {
                        if (found.load(std::memory_order_relaxed)) return;
                        double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        if (e2 >= time_sec) return;
                    }
                    double frac = (double)step / steps;
                    double T = T_start * std::pow(T_end / T_start, frac);
                    if (try_sym_swap(st, rng, T, u01)) {
                        if (st.energy < local_best_E) {
                            local_best_E = st.energy;
                            local_best = st.rows;
                            if (local_best_E < best_E_seen.load()) {
                                best_E_seen.store(local_best_E);
                            }
                            if (local_best_E == 0) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (!found.load()) {
                                    level_solution = st.rows;
                                    found.store(true);
                                }
                                return;
                            }
                        }
                    }
                }
                restart++;
            }
        };

        std::vector<std::thread> pool;
        for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
        for (auto& th : pool) th.join();

        if (found.load()) {
            int verified_ones = 0;
            if (!verify_clean(level_solution, n, s, t, verified_ones) || verified_ones != target) {
                std::cerr << "INTERNAL ERROR: verification failed!\n";
                return;
            }
            global_best = level_solution;
            global_best_ones = verified_ones;
            double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[FOUND] sym Z(" << n << "," << n << "," << s << "," << t << ") >= "
                      << global_best_ones << " (elapsed " << now_el << "s)\n" << std::flush;
            if (!out_file.empty()) {
                std::ofstream f(out_file);
                SymState tmp(n, s, t);
                tmp.rows = global_best;
                tmp.print_matrix(f);
            }
            target++;
        } else {
            std::cout << "[STOP] target=" << target << " best_E_seen=" << best_E_seen.load() << "\n" << std::flush;
            break;
        }
    }
    std::cout << "DONE sym_sa best_LB=" << global_best_ones << "\n";
}

// Variable-weight penalized SA: maximizes ones - penalty * E (and saves best E==0)
void run_sym_pen(int n, int s, int t, int start_ones, double time_sec, uint64_t base_seed,
                 int threads, const std::string& out_file, const std::string& seed_file) {
    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    std::vector<u64> global_best;
    int global_best_ones = 0;

    if (!seed_file.empty()) {
        std::vector<u64> loaded;
        if (load_matrix(seed_file, n, loaded)) {
            int cnt = 0;
            if (verify_clean(loaded, n, s, t, cnt)) {
                global_best = loaded;
                global_best_ones = cnt;
                std::cout << "[SEED_OK] sym Z(" << n << "," << n << "," << s << "," << t << ") >= "
                          << cnt << " from " << seed_file << "\n" << std::flush;
            }
        }
    }

    auto worker = [&](int tid) {
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 104729ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        SymState st(n, s, t);
        double pen_off = 2.0 + 0.35 * (tid % 4); // penalty per E vs 2 ones
        double pen_diag = pen_off * 0.5;       // vs 1 one
        double lambda = 2.15 + 0.25 * (tid % 6);
        (void)pen_off; (void)pen_diag;

        {
            std::lock_guard<std::mutex> lk(mtx);
            if (!global_best.empty() && tid % 2 == 0) {
                st.rows = global_best;
                st.ones = st.count_ones();
                st.energy = st.compute_energy();
            } else {
                st.init_random_sym(start_ones, rng);
            }
        }

        int epoch = 0;
        while (true) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= time_sec) break;

            if (epoch > 0) {
                std::lock_guard<std::mutex> lk(mtx);
                if (!global_best.empty() && (epoch % 3 != 2)) {
                    st.rows = global_best;
                    st.ones = st.count_ones();
                    st.energy = st.compute_energy();
                    // Small kick
                    int kicks = 2 + (rng() % 4);
                    for (int k = 0; k < kicks; ++k) {
                        int i = rng() % n, j = rng() % n;
                        st.apply_sym_flip(i, j);
                    }
                }
            }
            epoch++;

            double T_start = 1.2 + 0.2 * (tid % 3);
            double T_end = 0.04;
            int steps = 250000;
            for (int step = 0; step < steps; ++step) {
                if ((step & 1023) == 0) {
                    double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= time_sec) return;
                }
                double frac = (double)step / steps;
                double T = T_start * std::pow(T_end / T_start, frac);
                int i = rng() % n, j = rng() % n;
                if (i > j) std::swap(i, j);
                int dw = (i == j) ? (((st.rows[i] >> i) & 1ULL) ? -1 : 1)
                                  : (((st.rows[i] >> j) & 1ULL) ? -2 : 2);
                i64 dE = st.apply_sym_flip(i, j);
                double d_obj = (double)dw - lambda * (double)dE;
                if (d_obj >= 0.0 || u01(rng) < std::exp(d_obj / T)) {
                    if (st.energy == 0 && st.ones > global_best_ones) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (st.ones > global_best_ones) {
                            int chk_ones = 0;
                            if (verify_clean(st.rows, n, s, t, chk_ones)) {
                                global_best = st.rows;
                                global_best_ones = chk_ones;
                                double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "[FOUND_PEN tid=" << tid << "] sym Z(" << n << "," << n << "," << s << "," << t
                                          << ") >= " << global_best_ones << " (elapsed " << now_el << "s)\n" << std::flush;
                                if (!out_file.empty()) {
                                    std::ofstream f(out_file);
                                    st.print_matrix(f);
                                }
                            }
                        }
                    }
                } else {
                    st.apply_sym_flip(i, j);
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();
    std::cout << "DONE sym_pen best_LB=" << global_best_ones << "\n";
}

// Fast O(n^2) search over symmetric Cayley sum-matrices A[x, y] = 1[(x + y) in S]
// on finite abelian group Z_d1 x Z_d2 x Z_d3 (product == n).
void run_sym_abelian(int d1, int d2, int d3, int s, int t, int min_deg, int max_deg,
                     double time_sec, uint64_t base_seed, int threads, const std::string& out_file) {
    int n = d1 * d2 * d3;
    auto enc = [&](int a, int b, int c) { return (a * d2 + b) * d3 + c; };
    std::vector<std::vector<int>> sum_idx(n, std::vector<int>(n));
    for (int a1 = 0; a1 < d1; ++a1)
    for (int b1 = 0; b1 < d2; ++b1)
    for (int c1 = 0; c1 < d3; ++c1) {
        int x = enc(a1, b1, c1);
        for (int a2 = 0; a2 < d1; ++a2)
        for (int b2 = 0; b2 < d2; ++b2)
        for (int c2 = 0; c2 < d3; ++c2) {
            int y = enc(a2, b2, c2);
            int sidx = enc((a1 + a2) % d1, (b1 + b2) % d2, (c1 + c2) % d3);
            sum_idx[x][y] = sidx;
        }
    }

    auto build_rows = [&](u64 S) -> std::vector<u64> {
        std::vector<u64> rows(n, 0ULL);
        for (int x = 0; x < n; ++x) {
            u64 m = 0;
            for (int y = 0; y < n; ++y) {
                if ((S >> sum_idx[x][y]) & 1ULL) m |= (1ULL << y);
            }
            rows[x] = m;
        }
        return rows;
    };

    auto eval_S = [&](u64 S) -> i64 {
        auto rows = build_rows(S);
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

    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    int best_deg = 0;
    std::vector<u64> best_rows;

    for (int deg = min_deg; deg <= max_deg; ++deg) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= time_sec) break;

        std::atomic<bool> found{false};
        auto worker = [&](int tid) {
            std::mt19937_64 rng(base_seed + (uint64_t)deg * 1009ULL + (uint64_t)tid * 99991ULL);
            std::uniform_real_distribution<double> u01(0.0, 1.0);
            while (!found.load(std::memory_order_relaxed)) {
                double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (e2 >= time_sec) return;
                std::vector<int> idx(n);
                for (int i = 0; i < n; ++i) idx[i] = i;
                std::shuffle(idx.begin(), idx.end(), rng);
                u64 S = 0;
                for (int i = 0; i < deg; ++i) S |= (1ULL << idx[i]);
                i64 curE = eval_S(S);
                if (curE == 0) {
                    std::lock_guard<std::mutex> lk(mtx);
                    if (!found.load()) {
                        auto rows = build_rows(S);
                        int chk_ones = 0;
                        if (verify_clean(rows, n, s, t, chk_ones)) {
                            best_deg = deg;
                            best_rows = rows;
                            found.store(true);
                        }
                    }
                    return;
                }
                int steps = 40000;
                for (int step = 0; step < steps && !found.load(std::memory_order_relaxed); ++step) {
                    if ((step & 511) == 0) {
                        double e3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        if (e3 >= time_sec) return;
                    }
                    double T = 3.0 * std::pow(0.04 / 3.0, (double)step / steps);
                    int c1, c2;
                    do { c1 = rng() % n; } while (!(S & (1ULL << c1)));
                    do { c2 = rng() % n; } while (S & (1ULL << c2));
                    u64 cand = S ^ (1ULL << c1) ^ (1ULL << c2);
                    i64 nE = eval_S(cand);
                    i64 dE = nE - curE;
                    if (dE <= 0 || u01(rng) < std::exp(-(double)dE / T)) {
                        S = cand;
                        curE = nE;
                        if (curE == 0) {
                            std::lock_guard<std::mutex> lk(mtx);
                            if (!found.load()) {
                                auto rows = build_rows(S);
                                int chk_ones = 0;
                                if (verify_clean(rows, n, s, t, chk_ones)) {
                                    best_deg = deg;
                                    best_rows = rows;
                                    found.store(true);
                                }
                            }
                            return;
                        }
                    }
                }
            }
        };

        std::vector<std::thread> pool;
        for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
        for (auto& th : pool) th.join();

        if (found.load()) {
            double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[ABELIAN FOUND] Z_" << d1 << "xZ_" << d2 << "xZ_" << d3
                      << " deg=" << deg << " weight=" << (n * deg) << " (elapsed " << e2 << "s)\n" << std::flush;
            if (!out_file.empty()) {
                std::ofstream f(out_file);
                SymState tmp(n, s, t);
                tmp.rows = best_rows;
                tmp.print_matrix(f);
            }
        } else {
            std::cout << "[ABELIAN MISS] deg=" << deg << " (weight=" << (n * deg) << ")\n" << std::flush;
        }
    }
    std::cout << "DONE sym_abelian best_weight=" << (n * best_deg) << "\n";
}

// Symmetric k-block Hankel matrix search: n = k * b.
// Block (p, q) with p <= q has a b-bit mask S[p][q], and A[p*b + u, q*b + v] = 1[(u + v) % b in S[p][q]].
// Because (u+v) == (v+u) and S[p][q] == S[q][p], the entire matrix is strictly symmetric A = A^T.
void run_sym_block(int k, int b, int s, int t, int start_ones, double time_sec, uint64_t base_seed,
                   int threads, const std::string& out_file) {
    int n = k * b;
    std::vector<std::pair<int, int>> blocks;
    for (int p = 0; p < k; ++p)
        for (int q = p; q < k; ++q)
            blocks.push_back({p, q});
    int nb = (int)blocks.size();

    auto build_rows = [&](const std::vector<u64>& masks) -> std::vector<u64> {
        std::vector<u64> rows(n, 0ULL);
        for (int idx = 0; idx < nb; ++idx) {
            auto [p, q] = blocks[idx];
            u64 M = masks[idx];
            for (int u = 0; u < b; ++u) {
                for (int v = 0; v < b; ++v) {
                    if ((M >> ((u + v) % b)) & 1ULL) {
                        rows[p * b + u] |= (1ULL << (q * b + v));
                        rows[q * b + v] |= (1ULL << (p * b + u));
                    }
                }
            }
        }
        return rows;
    };

    auto eval_masks = [&](const std::vector<u64>& masks, int& ones_out) -> i64 {
        auto rows = build_rows(masks);
        ones_out = 0;
        for (int i = 0; i < n; ++i) ones_out += std::popcount(rows[i]);
        // Exploit cyclic shift (u -> u+1, v -> v-1 preserves (u+v) mod b in every block):
        // only need to check triples containing at least one row from {0, b, 2b, ..., (k-1)b}?!
        // Careful: simultaneous shift u -> u+1, v -> v-1 leaves A invariant, so every row r = p*b + u
        // is equivalent to p*b + 0! Thus we only need triples where min row i is in {0, b, 2b, ...}.
        i64 E = 0;
        if (s == 3) {
            for (int p = 0; p < k; ++p) {
                int i = p * b;
                for (int j = i + 1; j < n; ++j) {
                    u64 ij = rows[i] & rows[j];
                    if (std::popcount(ij) < t) continue;
                    for (int l = j + 1; l < n; ++l) {
                        int pc = std::popcount(ij & rows[l]);
                        if (pc >= t) E += comb_t(pc, t);
                    }
                }
            }
        } else {
            SymState st(n, s, t);
            st.rows = rows;
            E = st.compute_energy();
        }
        return E;
    };

    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    int global_best_ones = start_ones - 1;
    std::vector<u64> global_best_rows;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 131071ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        double lambda = 1.15 + 0.15 * (tid % 6);
        // Each bit in diag block (p==q) contributes b ones; off-diag block (p<q) contributes 2b ones.
        while (true) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= time_sec) break;

            std::vector<u64> masks(nb, 0ULL);
            for (int idx = 0; idx < nb; ++idx) {
                for (int x = 0; x < b; ++x) {
                    if (u01(rng) < (double)start_ones / (double)(n * n)) masks[idx] |= (1ULL << x);
                }
            }
            int cur_ones = 0;
            i64 curE = eval_masks(masks, cur_ones);

            int steps = 100000;
            for (int step = 0; step < steps; ++step) {
                if ((step & 511) == 0) {
                    double e2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= time_sec) return;
                }
                double T = 8.0 * std::pow(0.1 / 8.0, (double)step / steps);
                int idx = rng() % nb;
                int bit = rng() % b;
                masks[idx] ^= (1ULL << bit);
                int new_ones = 0;
                i64 newE = eval_masks(masks, new_ones);
                double d_obj = (double)(new_ones - cur_ones) - lambda * (double)(newE - curE);
                if (d_obj >= 0.0 || u01(rng) < std::exp(d_obj / T)) {
                    cur_ones = new_ones;
                    curE = newE;
                    if (curE == 0 && cur_ones > global_best_ones) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (cur_ones > global_best_ones) {
                            auto rows = build_rows(masks);
                            int chk_ones = 0;
                            if (verify_clean(rows, n, s, t, chk_ones)) {
                                global_best_ones = chk_ones;
                                global_best_rows = rows;
                                double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "[BLOCK FOUND tid=" << tid << "] " << k << "x" << b
                                          << " weight=" << global_best_ones << " (elapsed " << now_el << "s)\n" << std::flush;
                                if (!out_file.empty()) {
                                    std::ofstream f(out_file);
                                    SymState tmp(n, s, t);
                                    tmp.rows = global_best_rows;
                                    tmp.print_matrix(f);
                                }
                            }
                        }
                    }
                } else {
                    masks[idx] ^= (1ULL << bit);
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int tid = 0; tid < threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();
    std::cout << "DONE sym_block best_LB=" << global_best_ones << "\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  z_sym_search sym_sa <n> <s> <t> <start_ones> <time_sec> [threads] [seed] [out_file] [seed_file]\n"
                  << "  z_sym_search sym_pen <n> <s> <t> <start_ones> <time_sec> [threads] [seed] [out_file] [seed_file]\n"
                  << "  z_sym_search sym_abelian <d1> <d2> <d3> <s> <t> <min_deg> <max_deg> <time_sec> [threads] [seed] [out_file]\n"
                  << "  z_sym_search sym_block <k> <b> <s> <t> <start_ones> <time_sec> [threads] [seed] [out_file]\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "sym_sa" || mode == "sym_pen") {
        int n = std::stoi(argv[2]);
        int s = std::stoi(argv[3]);
        int t = std::stoi(argv[4]);
        int start_ones = std::stoi(argv[5]);
        double time_sec = std::stod(argv[6]);
        int threads = (argc >= 8) ? std::stoi(argv[7]) : 8;
        uint64_t seed = (argc >= 9) ? std::stoull(argv[8]) : 42ULL;
        std::string out_file = (argc >= 10) ? argv[9] : "";
        std::string seed_file = (argc >= 11) ? argv[10] : "";
        if (mode == "sym_sa") run_sym_sa(n, s, t, start_ones, time_sec, seed, threads, out_file, seed_file);
        else run_sym_pen(n, s, t, start_ones, time_sec, seed, threads, out_file, seed_file);
    } else if (mode == "sym_abelian") {
        int d1 = std::stoi(argv[2]), d2 = std::stoi(argv[3]), d3 = std::stoi(argv[4]);
        int s = std::stoi(argv[5]), t = std::stoi(argv[6]);
        int min_deg = std::stoi(argv[7]), max_deg = std::stoi(argv[8]);
        double time_sec = std::stod(argv[9]);
        int threads = (argc >= 11) ? std::stoi(argv[10]) : 8;
        uint64_t seed = (argc >= 12) ? std::stoull(argv[11]) : 42ULL;
        std::string out_file = (argc >= 13) ? argv[12] : "";
        run_sym_abelian(d1, d2, d3, s, t, min_deg, max_deg, time_sec, seed, threads, out_file);
    } else if (mode == "sym_block") {
        int k = std::stoi(argv[2]), b = std::stoi(argv[3]);
        int s = std::stoi(argv[4]), t = std::stoi(argv[5]);
        int start_ones = std::stoi(argv[6]);
        double time_sec = std::stod(argv[7]);
        int threads = (argc >= 9) ? std::stoi(argv[8]) : 8;
        uint64_t seed = (argc >= 10) ? std::stoull(argv[9]) : 42ULL;
        std::string out_file = (argc >= 11) ? argv[10] : "";
        run_sym_block(k, b, s, t, start_ones, time_sec, seed, threads, out_file);
    } else {
        std::cerr << "Unknown mode: " << mode << "\n";
        return 1;
    }
    return 0;
}
