# Heterogeneous p-CSMA Saturation Throughput — Lean 4 Proof Rosetta (Section V)

Lean 4 formalization and interactive Proof Rosetta for Section V of:

> **Faezeh Dehghan Tarzjani and Bhaskar Krishnamachari**, *Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network*, [arXiv:2503.09869v1](https://arxiv.org/abs/2503.09869v1) (12 Mar 2025; ICCCN 2025).

**Live Proof Rosetta:** [https://electronjoe.github.io/pcsma-throughput-proof-rosetta/](https://electronjoe.github.io/pcsma-throughput-proof-rosetta/)
- Interactive Proof Explorer: [https://electronjoe.github.io/pcsma-throughput-proof-rosetta/proofs/index.html](https://electronjoe.github.io/pcsma-throughput-proof-rosetta/proofs/index.html)
- Verification Dashboard: [https://electronjoe.github.io/pcsma-throughput-proof-rosetta/progress.html](https://electronjoe.github.io/pcsma-throughput-proof-rosetta/progress.html)
- Verification Manifest: [dist/VERIFICATION.md](dist/VERIFICATION.md) & [dist/supplement.md](dist/supplement.md)

## Verification Scope & Status

All six inventoried claims from Section V of `arXiv:2503.09869v1` are formalized and unconditionally composed (`lean/Assembly.lean`) in Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) with statement-proof separation (`Statements/`, `Routine/`, `Proofs/`, `Examples/`, `Assembly.lean`), checked hypothesis witnesses (6/6), zero `sorry`, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Independent blind paper and Lean correspondence reviews (refereed by an isolated skeptical referee) recorded exact scope verdicts for every numbered paper obligation (`comparisons.json`):

| Claim | Manuscript Reference | Formal Target | Lean Audit | Correspondence Verdict |
| :--- | :--- | :--- | :--- | :--- |
| `lemma:markov_lemma` | Lemma 1 (p. 4) | `PcsmaThroughput.lemma1_stmt` | Unconditionally closed (proof supplied outside PDF) | **Match** (stronger: unguarded multiplicative form + explicit kernel) |
| `claim:csma_markov` | Section V, Eqs. (3)–(4) (p. 4) | `PcsmaThroughput.csmaMarkov_stmt` | Unconditionally closed | **Difference** (missing `p_i < 1` guard in paper; Lean restricts uniqueness/convergence to `0 < p_i < 1`, excluding `p_i = 0`; `tx(t)` index typo at L280) |
| `thm:stat_dist` | Theorem 1, Eqs. (5)–(16) (p. 4) | `PcsmaThroughput.theorem1_stmt` | Unconditionally closed | **Difference** (detailed balance & stationarity match on full `[0, 1]^n`; Eq. 7 typo `"neighbour of j"`; uniqueness fails at `p_i = 1` and Lean guards uniqueness by `0 < p_i < 1`) |
| `claim:throughput_eq17` | Section V, Eq. (17) (p. 5) | `PcsmaThroughput.throughputEq17_stmt` | Unconditionally closed | **Difference** (proves exact stationary single-slot occupancy probability and `0 <= S_i <= 1` for `S(0) ~ pi`, `t >= T - 1`; omits ergodic Birkhoff / non-stationary Cesàro time-average limit) |
| `claim:alg1_general_t` | Section V, Algorithm 1 (p. 5) | `PcsmaThroughput.algorithm1_stmt` | Unconditionally closed | **Difference** (formalizes corrected `succMat` & `throughput` fixing printed bugs at L396 and L408; parameterizes over `pi` rather than formalizing `solve(transMat)`) |
| `claim:example_3node_eq18` | Section V, 3-Node Example & Eq. (18) (pp. 5–6) | `PcsmaThroughput.example3Node_stmt` | Unconditionally closed | **Match** (all 64 transition entries, `Z`, `pi_000/pi_001/pi_100`, and term-for-term Eq. 18 on `[0, 1]^3`) |

## Documented Manuscript Discrepancies (`manuscript-edits.json`)

Formalizing Section V against the verbatim arXiv LaTeX (`manuscript/tex/new_main.tex`) surfaced five concrete discrepancies recorded in [manuscript-edits.json](manuscript-edits.json):

1. **Eq. (3) transmission vector indexing (`new_main.tex` L278–L280, L293):** Eq. (3) evaluates `tx(t)` at `t = 0` for `S(1) = f(S(0), tx(0))`, whereas L280 and L293 index `{tx(t) : t >= 1}`.
2. **Missing `p_i < 1` boundary guard for steady-state convergence & uniqueness (`new_main.tex` L294, L297):** Convergence and uniqueness fail when `p_i = 1` (e.g., `T = 2, n = 1, p_0 = 1` is periodic of period 2; the 3-node path `0-1-2` with `T = 2, p = (1, 1, 1)` splits into two disjoint period-2 cycles `{(0,0,0),(1,1,1)}` and `{(0,0,1),(1,0,0)}`).
3. **Theorem 1, Eq. (7) (`new_main.tex` L307):** Typo `"for some neighbour of j"` instead of `"for some neighbor j of i"` (already written correctly in Eqs. 10 and 12 of the proof).
4. **Algorithm 1 `succMat` loop (`new_main.tex` L396–L398):** Printed pseudocode checks only `tx_i = 1`, omitting the collision-free condition `tx_j = 0 for all j ∈ N(i)` required by Section III (L197), Eq. (17), and Eq. (18).
5. **Algorithm 1 throughput loop (`new_main.tex` L406–L411):** Printed pseudocode omits zero-initialization of `throughput[i]` and omits the packet duration multiplier `T` required by Eq. (17) (`S_i = T · ∑_s π(s) R_i(s)`) and applied in Eq. (18).

## Lessons Learned for Proof Rosetta

See [proof-atlas-lessons.md](proof-atlas-lessons.md) for engineering lessons and enhancement notes captured during this pilot (including the `source_mappings` and `extra_claims` support added to `proof-atlas`).

## Local Reproduction

```bash
cd lean
lake build
```

To rebuild the Proof Rosetta explorer, dashboard, and verification manifest:

```bash
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
```

To open the local author review dashboard:

```bash
python3 tools/proof-atlas/scripts/atlas.py review .
```

## AI-Use & Provenance Disclosure

This Lean 4 formalization, Proof Rosetta metadata, structured Lamport explanations, and automated correspondence analyses were authored with AI assistance (Antigravity / Gemini) using the [Proof Rosetta](https://github.com/ANRGUSC/proof-rosetta) workflow. Every formal theorem and hypothesis witness is independently type-checked by the Lean 4 (`v4.33.1`) kernel with standard axioms only; human correspondence review remains optional and is tracked separately in `reviews.json`.
