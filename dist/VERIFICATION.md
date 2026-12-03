# Formal Verification Manifest — Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network

- **Edition:** arXiv:2503.09869v1
- **Authors:** Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari
- **Resolution profile:** `thorough`
- **Proof Atlas URL:** Local-only (not publicly hosted)
- **Verification tier:** Local Lean audit (`lean_ci`: `not configured`, `lean_ci_level`: `standard`)

## Verification Summary

| Category | Total | Unconditionally closed | Conditional | Subproofs checked | Lean-supplied proof | Open | With witness | Needs confirmation | Machine verified (CI) | Author reviewed |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Headline results | 5 | 5 | 0 | 0 | 0 | 0 | 5/5 | 0 | 0/5 | 0/5 |
| Supporting results | 1 | 1 | 0 | 0 | 1 | 0 | 1/1 | 0 | 0/1 | 0/1 |
| **All stated results** | 6 | 6 | 0 | 0 | 1 | 0 | 6/6 | 0 | 0/6 | 0/6 |

## Active Scope Caveats

- **Theorem 1** (`thm:stat_dist`) — **`noncomputable` statement definitions**: `PcsmaThroughput.piT2`. Verify whether any explicit/algorithmic claim is affected.
- **Section V Example (Eq. 18)** (`claim:example_3node_eq18`) — **`noncomputable` statement definitions**: `PcsmaThroughput.piT2`. Verify whether any explicit/algorithmic claim is affected.

## Open Shortcomings & Refinement Backlog

### P3: Open weaker-conclusion and noncomputable obligations (2)

- **Theorem 1** (`thm:stat_dist`) — noncomputable: `PcsmaThroughput.piT2`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.
- **Section V Example (Eq. 18)** (`claim:example_3node_eq18`) — noncomputable: `PcsmaThroughput.piT2`. *Next:* Verify whether noncomputable definitions affect any algorithmic or explicitness claim and record author review.

### P4: Missing hypothesis witnesses and unresolved default-value flags (6)

- **Lemma 1** (`lemma:markov_lemma`) — unresolved default-value flags: `HDiv.hDiv` in `PcsmaThroughput.lemma1_stmt` [not assessed]. *Next:* Resolve 1 default-value flag(s).
- **Section V (Eqs. 3–4)** (`claim:csma_markov`) — unresolved default-value flags: `ENNReal.toReal` in `PcsmaThroughput.csmaMarkov_stmt` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_1` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_2` [not assessed]. *Next:* Resolve 4 default-value flag(s).
- **Theorem 1** (`thm:stat_dist`) — unresolved default-value flags: `HSub.hSub` in `PcsmaThroughput.nextState` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_1` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_2` [not assessed], `HDiv.hDiv` in `PcsmaThroughput.piT2` [not assessed]. *Next:* Resolve 4 default-value flag(s).
- **Section V (Eq. 17)** (`claim:throughput_eq17`) — unresolved default-value flags: `HSub.hSub` in `PcsmaThroughput.nextState` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_1` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_2` [not assessed], `ENNReal.toReal` in `PcsmaThroughput.throughputEq17_stmt` [not assessed], `HSub.hSub` in `PcsmaThroughput.throughputEq17_stmt` [not assessed]. *Next:* Resolve 5 default-value flag(s).
- **Algorithm 1** (`claim:alg1_general_t`) — unresolved default-value flags: `HSub.hSub` in `PcsmaThroughput.nextState` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_1` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_2` [not assessed]. *Next:* Resolve 3 default-value flag(s).
- **Section V Example (Eq. 18)** (`claim:example_3node_eq18`) — unresolved default-value flags: `HDiv.hDiv` in `PcsmaThroughput.example3Node_stmt` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_1` [not assessed], `HSub.hSub` in `PcsmaThroughput.nextState._proof_2` [not assessed], `HDiv.hDiv` in `PcsmaThroughput.piT2` [not assessed]. *Next:* Resolve 5 default-value flag(s).

## Pinned Environment & Statement Digests

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474` (https://github.com/leanprover-community/mathlib4.git)
- **Third-party external packages:** None
- **Aggregate axiom profile:** Standard classical axioms (Classical.choice, Quot.sound, propext)
- **Aggregate statement digest (SHA-256):** `2561cf0934cfe3b66372621a7e9f38dfaa56b3ab45c5ac0a29b925d3ec621ff5`
- **Pinned `Statements/` files:** `lean/Statements.lean` (`491c09c44e81`), `lean/Statements/Algorithm1.lean` (`8e7b2a2c2124`), `lean/Statements/CsmaMarkov.lean` (`fc2f1f5a9e5e`), `lean/Statements/Example3Node.lean` (`b6225f0736b0`), `lean/Statements/Lemma1.lean` (`093886b0b768`), `lean/Statements/Model.lean` (`fb976674f044`), `lean/Statements/Theorem1.lean` (`4150704dcdc9`), `lean/Statements/ThroughputEq17.lean` (`9fa01297a45f`)

| Claim | Tier | Resolution | Declaration | Axiom profile | Witness | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 (`lemma:markov_lemma`) | supporting | Unconditionally closed | `Assembly.lemma1` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_lemma1` | `f50afbd605bc` |
| Section V (Eqs. 3–4) (`claim:csma_markov`) | headline | Unconditionally closed | `Assembly.csma_markov` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_csmaMarkov` | `5fb51ef665ac` |
| Theorem 1 (`thm:stat_dist`) | headline | Unconditionally closed | `Assembly.theorem1` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_theorem1` | `4183f451c8de` |
| Section V (Eq. 17) (`claim:throughput_eq17`) | headline | Unconditionally closed | `Assembly.throughput_eq17` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_throughputEq17` | `7ca7462cfb3c` |
| Algorithm 1 (`claim:alg1_general_t`) | headline | Unconditionally closed | `Assembly.algorithm1` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_algorithm1` | `8b6b18ebf663` |
| Section V Example (Eq. 18) (`claim:example_3node_eq18`) | headline | Unconditionally closed | `Assembly.example_3node` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `PcsmaThroughput.Examples.witness_example3Node` | `84c0db12af89` |

## Supplied Proofs (Outside Manuscript)

The following claims are stated in the manuscript without a complete written proof (or include Lean-supplied intermediate steps); their Lean-checked derivations are supplied outside the manuscript PDF and collected in [`supplement.md`](supplement.md).

- **Lemma 1** (`lemma:markov_lemma`) (supporting) — Lean checked (proof supplied outside manuscript) — `Assembly.lemma1`

## Proof Size & Distillation Metrics

| Claim | Checked Lean LoC | Reachable local defs | Reachable local theorems | Distillation |
| :--- | :---: | :---: | :---: | :--- |
| Lemma 1 (`lemma:markov_lemma`) | 208 | 12 | 9 | Distilled |
| Section V (Eqs. 3–4) (`claim:csma_markov`) | 957 | 49 | 36 | Distilled |
| Theorem 1 (`thm:stat_dist`) | 1249 | 57 | 56 | Distilled |
| Section V (Eq. 17) (`claim:throughput_eq17`) | 1559 | 63 | 48 | Distilled |
| Algorithm 1 (`claim:alg1_general_t`) | 365 | 21 | 6 | Distilled |
| Section V Example (Eq. 18) (`claim:example_3node_eq18`) | 2158 | 82 | 79 | Distilled |

## Kernel-Extracted Dependency Grounding

- **Used in both paper & Lean proof:** 5
- **Paper-only dependency (Lean proved independently):** 2
- **Lean-only prerequisite:** 0

## Paste-Ready LaTeX Snippet

```latex
\paragraph{Formal Verification and Scope.}
We formalized results from this manuscript in Lean~4 using Proof Atlas: 5/5 headline results unconditionally closed; and 1/1 supporting results unconditionally closed, 1 with Lean-supplied proofs. For 1 claim stated without a complete manuscript proof, Lean supplies the derivation outside the PDF (collected in \texttt{supplement.md}). Current Lean checks were audited locally (no GitHub Actions CI verification receipt is attached to this revision). Active formalization scope caveats: Theorem 1 (uses classical real/measure definitions: 1 noncomputable constant); Section V Example (Eq. 18) (uses classical real/measure definitions: 1 noncomputable constant). Deferred checks and open refinement items: 22 unresolved Lean default-value flags (Lemma 1, Section V (Eqs. 3--4), Theorem 1, Section V (Eq. 17), Algorithm 1, Section V Example (Eq. 18)). Pinned verification artifacts: Lean toolchain \texttt{leanprover/lean4:v4.33.1}; Mathlib commit \texttt{0df444a360ea}; axiom profile: Standard classical axioms (Classical.choice, Quot.sound, propext); statement digest \texttt{2561cf0934cf}. The Proof Atlas is currently maintained locally. Plain-English and structured explanations, as well as any external numerical scripts, are outside Lean's kernel check.
```
