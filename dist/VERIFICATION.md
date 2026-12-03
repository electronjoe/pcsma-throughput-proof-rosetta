# Formal Verification Manifest — Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network

- **Edition:** arXiv:2503.09869v1
- **Authors:** Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari
- **Resolution profile:** `thorough`
- **Proof Atlas URL:** Local-only (not publicly hosted)
- **Verification tier:** Local Lean audit (`lean_ci`: `not configured`, `lean_ci_level`: `standard`)

## Verification Summary

| Category | Total | Unconditionally closed | Conditional | Subproofs checked | Open | With witness | Needs confirmation | Machine verified (CI) | Author reviewed |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Headline results | 5 | 0 | 0 | 0 | 5 | 0/5 | 0 | 0/5 | 0/5 |
| Supporting results | 1 | 0 | 0 | 0 | 1 | 0/1 | 0 | 0/1 | 0/1 |
| **All stated results** | 6 | 0 | 0 | 0 | 6 | 0/6 | 0 | 0/6 | 0/6 |

## Active Scope Caveats

None recorded across currently compared claims.

## Open Shortcomings & Refinement Backlog

No open shortcomings or deferred refinement items.
## Pinned Environment & Statement Digests

- **Lean toolchain:** Not yet audited
- **Mathlib commit:** Not recorded
- **Third-party external packages:** None
- **Aggregate axiom profile:** Not yet audited

| Claim | Tier | Resolution | Declaration | Axiom profile | Witness | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 (`lemma:markov_lemma`) | supporting | Open | — | — | Missing | — |
| Section V (Eqs. 3–4) (`claim:csma_markov`) | headline | Open | — | — | Missing | — |
| Theorem 1 (`thm:stat_dist`) | headline | Open | — | — | Missing | — |
| Section V (Eq. 17) (`claim:throughput_eq17`) | headline | Open | — | — | Missing | — |
| Algorithm 1 (`claim:alg1_general_t`) | headline | Open | — | — | Missing | — |
| Section V Example (Eq. 18) (`claim:example_3node_eq18`) | headline | Open | — | — | Missing | — |

## Supplied Proofs (Outside Manuscript)

The following claims are stated in the manuscript without a complete written proof (or include Lean-supplied intermediate steps); their Lean-checked derivations are supplied outside the manuscript PDF and collected in [`supplement.md`](supplement.md).

- **Lemma 1** (`lemma:markov_lemma`) (supporting) — Open (proof supplied outside manuscript)

## Paste-Ready LaTeX Snippet

```latex
\paragraph{Formal Verification and Scope.}
We formalized results from this manuscript in Lean~4 using Proof Atlas: 0/5 headline results unconditionally closed, 5 open; and 0/1 supporting results unconditionally closed, 1 open. No non-agreeing formalization scope caveats are recorded across compared statements. Pinned verification artifacts: axiom profile: Not yet audited. The Proof Atlas is currently maintained locally. Plain-English and structured explanations, as well as any external numerical scripts, are outside Lean's kernel check.
```
