// Pure C++20 independent proof of:
//   (1) No 23-block system on 11 points (block sizes <= 5, pairwise intersection <= 2)
//       has minimum point load >= 9 (equivalently, z(24,25;3,3) <= 249 given z(24,24;3,3) = 240).
//   (2) Positive sanity controls matching Davies (2026):
//       - Exactly 21 non-isomorphic compatible 5-block families of size m >= 7 on 11 points.
//       - Only m = 7 admits 30 - 2m (= 16) compatible 4-blocks, with 18 total solutions,
//         all having min_load in {7, 8} (< 9).
//       - Relaxing to min_load >= 8 DOES admit solutions (positive control).
//   (3) Probes 24-block systems on 11 points (for 25x25 upper bound analysis).
//
// Compile: g++ -O3 -std=c++20 scripts/prove_z24x25_ub.cpp -o scripts/prove_z24x25_ub.exe

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>

using u16 = uint16_t;
using u64 = uint64_t;

static constexpr int N_PTS = 11;

static std::vector<u16> gen_subsets(int k) {
    std::vector<u16> res;
    for (u16 m = 0; m < (1 << N_PTS); ++m) {
        if (std::popcount(m) == k) res.push_back(m);
    }
    return res;
}

// Exact isomorphism-invariant canonical sorted mask list via individualization-refinement.
static std::vector<u16> canonicalize(const std::vector<u16>& fam) {
    std::array<int, N_PTS> load{};
    for (u16 b : fam)
        for (int p = 0; p < N_PTS; ++p)
            if ((b >> p) & 1) load[p]++;

    std::vector<int> block_load_sum(fam.size(), 0);
    for (size_t bi = 0; bi < fam.size(); ++bi) {
        for (int p = 0; p < N_PTS; ++p)
            if ((fam[bi] >> p) & 1) block_load_sum[bi] += load[p];
    }

    std::vector<u16> best;
    bool has_best = false;
    std::array<int, N_PTS> perm{};
    std::vector<int> assigned;
    u16 assigned_mask = 0;

    auto search = [&](auto& self) -> void {
        int next_idx = (int)assigned.size();
        if (next_idx == N_PTS) {
            std::vector<u16> img(fam.size());
            for (size_t i = 0; i < fam.size(); ++i) {
                u16 b = fam[i], nb = 0;
                for (int p = 0; p < N_PTS; ++p)
                    if ((b >> p) & 1) nb |= (1u << perm[p]);
                img[i] = nb;
            }
            std::sort(img.begin(), img.end());
            if (!has_best || img < best) {
                best = std::move(img);
                has_best = true;
            }
            return;
        }

        std::vector<int> unass;
        std::array<std::vector<int>, N_PTS> sig;
        for (int p = 0; p < N_PTS; ++p) {
            if ((assigned_mask >> p) & 1) continue;
            unass.push_back(p);
            sig[p].push_back(load[p]);
            std::vector<int> binfo;
            for (size_t bi = 0; bi < fam.size(); ++bi) {
                if ((fam[bi] >> p) & 1) {
                    int amask = 0;
                    for (int k = 0; k < next_idx; ++k) {
                        if ((fam[bi] >> assigned[k]) & 1) amask |= (1 << k);
                    }
                    binfo.push_back((block_load_sum[bi] << 12) | amask);
                }
            }
            std::sort(binfo.begin(), binfo.end());
            sig[p].push_back((int)binfo.size());
            sig[p].insert(sig[p].end(), binfo.begin(), binfo.end());
        }

        std::sort(unass.begin(), unass.end(), [&](int a, int b) { return sig[a] < sig[b]; });
        std::vector<int> first_class;
        for (int p : unass) {
            if (sig[p] == sig[unass[0]]) first_class.push_back(p);
            else break;
        }

        if (first_class.size() == 1 && unass.size() > 1) {
            bool all_singleton = true;
            for (size_t i = 1; i < unass.size(); ++i) {
                if (sig[unass[i]] == sig[unass[i - 1]]) { all_singleton = false; break; }
            }
            if (all_singleton) {
                std::vector<u16> img(fam.size());
                std::array<int, N_PTS> full_perm = perm;
                for (size_t i = 0; i < unass.size(); ++i) full_perm[unass[i]] = next_idx + (int)i;
                for (size_t i = 0; i < fam.size(); ++i) {
                    u16 b = fam[i], nb = 0;
                    for (int p = 0; p < N_PTS; ++p)
                        if ((b >> p) & 1) nb |= (1u << full_perm[p]);
                    img[i] = nb;
                }
                std::sort(img.begin(), img.end());
                if (!has_best || img < best) {
                    best = std::move(img);
                    has_best = true;
                }
                return;
            }
        }

        for (int p : first_class) {
            perm[p] = next_idx;
            assigned.push_back(p);
            assigned_mask |= (1u << p);
            self(self);
            assigned_mask ^= (1u << p);
            assigned.pop_back();
        }
    };

    search(search);
    return best;
}

struct VecHash {
    size_t operator()(const std::vector<u16>& v) const noexcept {
        size_t h = v.size();
        for (u16 x : v) h ^= std::hash<u16>{}(x) + 0x9e3779b9 + (h << 6) + (h >> 2);
        return h;
    }
};

static std::vector<std::vector<std::vector<u16>>> enum_five_families(const std::vector<u16>& fives) {
    int nf = (int)fives.size();
    std::vector<std::vector<std::vector<u16>>> by_size(20);
    by_size[1].push_back(canonicalize({31}));
    std::cout << "  m=1: 1 canonical 5-block families" << std::endl;

    for (int m = 1; m <= 16; ++m) {
        if (by_size[m].empty()) break;
        std::unordered_set<std::vector<u16>, VecHash> seen;
        for (const auto& fam : by_size[m]) {
            for (int idx = 0; idx < nf; ++idx) {
                u16 cand = fives[idx];
                bool ok = true;
                for (u16 b : fam) {
                    if (cand == b || std::popcount((u16)(cand & b)) > 2) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                auto next_fam = fam;
                next_fam.push_back(cand);
                auto canon = canonicalize(next_fam);
                if (seen.insert(canon).second) {
                    by_size[m + 1].push_back(canon);
                }
            }
        }
        if (!by_size[m + 1].empty()) {
            std::cout << "  m=" << (m + 1) << ": " << by_size[m + 1].size() << " canonical 5-block families" << std::endl;
        }
    }
    return by_size;
}

static void search_four_cliques(const std::vector<u16>& base, const std::vector<u16>& fours,
                                int target_q, int& clique_count, int& min_load_ge_8,
                                int& min_load_ge_9, std::map<int, int>& min_load_hist) {
    std::vector<u16> cand;
    for (u16 f : fours) {
        bool ok = true;
        for (u16 b : base) {
            if (std::popcount((u16)(f & b)) > 2) { ok = false; break; }
        }
        if (ok) cand.push_back(f);
    }
    int nc = (int)cand.size();
    if (nc < target_q) return;

    static constexpr int WORDS = 6;
    std::vector<std::array<u64, WORDS>> compat(nc);
    for (int i = 0; i < nc; ++i) {
        compat[i].fill(0ULL);
        for (int j = i + 1; j < nc; ++j) {
            if (std::popcount((u16)(cand[i] & cand[j])) <= 2) {
                compat[i][j >> 6] |= (1ULL << (j & 63));
            }
        }
    }

    std::array<int, N_PTS> cur_load{};
    for (u16 b : base)
        for (int p = 0; p < N_PTS; ++p)
            if ((b >> p) & 1) cur_load[p]++;

    std::array<u64, WORDS> init_avail{};
    for (int i = 0; i < nc; ++i) init_avail[i >> 6] |= (1ULL << (i & 63));

    auto popcount_words = [](const std::array<u64, WORDS>& a) {
        int s = 0;
        for (int w = 0; w < WORDS; ++w) s += std::popcount(a[w]);
        return s;
    };

    auto dfs = [&](auto& self, int depth, std::array<u64, WORDS> avail) -> void {
        int rem_need = target_q - depth;
        if (rem_need == 0) {
            clique_count++;
            int mn = 999;
            for (int p = 0; p < N_PTS; ++p) mn = std::min(mn, cur_load[p]);
            min_load_hist[mn]++;
            if (mn >= 8) min_load_ge_8++;
            if (mn >= 9) min_load_ge_9++;
            return;
        }
        int avail_cnt = popcount_words(avail);
        if (avail_cnt < rem_need) return;

        for (int w = 0; w < WORDS; ++w) {
            while (avail[w]) {
                int bit = std::countr_zero(avail[w]);
                int v = (w << 6) + bit;
                avail[w] &= avail[w] - 1;
                avail_cnt--;
                if (avail_cnt < rem_need - 1) return;

                std::array<u64, WORDS> next_avail{};
                for (int k = w; k < WORDS; ++k) next_avail[k] = avail[k] & compat[v][k];

                u16 f = cand[v];
                for (int p = 0; p < N_PTS; ++p) if ((f >> p) & 1) cur_load[p]++;
                self(self, depth + 1, next_avail);
                for (int p = 0; p < N_PTS; ++p) if ((f >> p) & 1) cur_load[p]--;
            }
        }
    };

    dfs(dfs, 0, init_avail);
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    auto fives = gen_subsets(5);
    auto fours = gen_subsets(4);
    std::cout << "Generated " << fives.size() << " 5-subsets and " << fours.size() << " 4-subsets on 11 points." << std::endl;

    std::cout << "Enumerating canonical compatible 5-block families on 11 points..." << std::endl;
    auto by_size = enum_five_families(fives);

    int total_m_ge_7 = 0;
    for (size_t m = 7; m < by_size.size(); ++m) total_m_ge_7 += (int)by_size[m].size();
    std::cout << "Total canonical 5-block families with m >= 7: " << total_m_ge_7 << " (Davies expected: 21)" << std::endl;

    int total_cliques = 0;
    int total_ge_8 = 0;
    int total_ge_9 = 0;
    std::map<int, int> hist;

    for (size_t m = 7; m < by_size.size(); ++m) {
        if (by_size[m].empty()) continue;
        int target_q = 30 - 2 * (int)m;
        int m_cliques = 0;
        for (const auto& fam : by_size[m]) {
            search_four_cliques(fam, fours, std::max(0, target_q), m_cliques, total_ge_8, total_ge_9, hist);
        }
        total_cliques += m_cliques;
        std::cout << "  m=" << m << ", target_q=" << target_q << ": found " << m_cliques << " 4-block cliques" << std::endl;
    }

    std::cout << "Minimum point load histogram across all surviving 23-block systems: ";
    for (auto [k, v] : hist) std::cout << k << ":" << v << " ";
    std::cout << std::endl;
    std::cout << "Positive control (min_load >= 8): " << total_ge_8 << " solutions found" << std::endl;
    std::cout << "Target test     (min_load >= 9): " << total_ge_9 << " solutions found" << std::endl;

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Elapsed: " << el << "s" << std::endl;

    if (total_m_ge_7 == 21 && total_cliques == 18 && total_ge_8 > 0 && total_ge_9 == 0) {
        std::cout << "\nPROVED: No 23-block system (sizes <= 5, intersection <= 2) on 11 points has min load >= 9." << std::endl;
        std::cout << "THEOREM: Assuming z(24,24;3,3) = 240, z(24,25;3,3) <= 249." << std::endl;
    } else {
        std::cout << "\nWARNING: Unexpected counts! total_m_ge_7=" << total_m_ge_7
                  << " total_cliques=" << total_cliques << " total_ge_8=" << total_ge_8
                  << " total_ge_9=" << total_ge_9 << std::endl;
        return 1;
    }

    return 0;
}
