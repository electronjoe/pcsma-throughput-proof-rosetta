# Supplied Proofs Supplement — Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network

- **Edition:** arXiv:2503.09869v1
- **Authors:** Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari

> **Two Homes Provenance Note:** The claims and intermediate steps collected in this supplement are stated in the manuscript without a complete written proof (for example, unproved remarks, skipped steps, or Lean-supplied intermediate steps in a step-verified proof). Their proofs were supplied and checked in Lean outside the manuscript PDF so readers never mistake a Lean-supplied argument for text present in the paper.

## Summary of Supplied Proofs

| Claim | Tier | Status | Lean declaration | Axiom profile | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [Lemma 1](#lemma-markov-lemma) (`lemma:markov_lemma`) | supporting | Lean checked (proof supplied outside manuscript) | `Assembly.lemma1` | Standard classical axioms (Classical.choice, Quot.sound, propext) | `f50afbd605bc` |

<a id="lemma-markov-lemma"></a>
## Lemma 1 (`lemma:markov_lemma`)

- **Manuscript source:** `manuscript/tex/new_main.tex`, line 255 (PDF page 4)
- **Verification badge:** Lean checked (proof supplied outside manuscript)
- **Proof basis:** `supplied` (Proof supplied outside manuscript)
- **Lean declaration:** `Assembly.lemma1` (`PcsmaThroughput.lemma1_stmt`)
- **Axiom profile:** Standard classical axioms (Classical.choice, Quot.sound, propext)
- **Proof size metrics:** 208 checked Lean LoC, 12 reachable local defs, 9 reachable local theorems
- **Scope note:** Assembled proof for lemma:markov_lemma.

### Manuscript Passage

```tex
\begin{lemma}\label{lemma:markov_lemma}
    Let \( X_0, U_1, U_2, \ldots \) be independent discrete random variables. Consider the process \( \{X_n\}_{n \geq 0} \) defined by:

\[
X_{n+1} = h_n(X_n, U_{n+1}) \quad \text{for } n \geq 0,
\]

where each \( h_n \) is a deterministic function. Then \( \{X_n\}_{n \geq 0} \) is a Markov chain.
\begin{proof}
    See~\cite{norris1998markov}.
\end{proof}
\end{lemma}
```

### Supplied Proof

**Summary:** Measure-theoretic proof of Lemma 1 (discrete Markov property for random-update recursions X_{n+1} = h_n(X_n, U_{n+1})).

**Proof idea:** Because $X_0, U_1, U_2, \dots$ are mutually independent, each state $X_k$ for $k \le n$ is a deterministic function of $(X_0, U_1, \dots, U_n)$, which is independent of the fresh innovation $U_{n+1}$. Conditioning on the entire history $(X_0, \dots, X_n) = (x_0, \dots, x_n)$ therefore leaves the conditional law of $U_{n+1}$ unchanged, so the probability that $h_n(X_n, U_{n+1}) = x_{n+1}$ depends only on $x_n$. The manuscript cites Norris [18] rather than writing out the derivation, so Lean supplies the proof directly.

# Structured Proof — Lemma 1 (Random-Update Markov Chain)

> **Provenance:** The manuscript cites Norris [18] without writing out the derivation; Lean supplies the complete measure-theoretic proof (`basis: "supplied"`).

1. **Setup.** Let $X_0, U_1, U_2, \dots$ be mutually independent discrete random variables (`iIndepFun` on countable discrete spaces $S, U$) and define $X_{n+1} = h_n(X_n, U_{n+1})$ recursively via `randomUpdate`.
2. **Independence of past history and next innovation.**
   1. Define the finite index set $I_n = \{\text{none}, \text{some } 0, \dots, \text{some } (n-1)\}$, which is disjoint from $\{\text{some } n\}$.
   2. By `iIndepFun.indepFun_finset`, the tuple of past inputs indexed by $I_n$ is independent of $U_{n+1}$.
   3. Construct the deterministic measurable map $\varphi$ reconstructing $(X_0, \dots, X_n)$ from the $I_n$-tuple (`evalStep`). By `IndepFun.comp`, $(X_0, \dots, X_n)$ and $X_n$ are each independent of $U_{n+1}$.
3. **Multiplicative Markov identity.**
   1. On the history event $H_n = \{X_0 = x_0, \dots, X_n = x_n\}$, we have $X_n = x_n$, so $\{X_{n+1} = y\} \cap H_n = H_n \cap \{h_n(x_n, U_{n+1}) = y\}$.
   2. Applying `IndepFun.measure_inter_preimage_eq_mul` yields $\mu(\{X_{n+1} = y\} \cap H_n) = \mu(\{h_n(x_n, U_{n+1}) = y\}) \cdot \mu(H_n)$.
   3. By the same argument with $\{X_n = x_n\}$, $\mu(\{X_{n+1} = y\} \cap \{X_n = x_n\}) = \mu(\{h_n(x_n, U_{n+1}) = y\}) \cdot \mu(\{X_n = x_n\})$.
4. **Conditional-probability form.** Whenever $\mu(H_n) \neq 0$, monotonicity implies $\mu(\{X_n = x_n\}) \neq 0$, and finiteness of the probability measure lets both divisions cancel cleanly to $\mu(\{h_n(x_n, U_{n+1}) = y\})$. $\blacksquare$
