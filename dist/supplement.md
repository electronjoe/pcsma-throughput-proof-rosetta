# Supplied Proofs Supplement — Computing the Saturation Throughput for Heterogeneous p-CSMA in a General Wireless Network

- **Edition:** arXiv:2503.09869v1
- **Authors:** Faezeh Dehghan Tarzjani, Bhaskar Krishnamachari

> **Two Homes Provenance Note:** The claims and intermediate steps collected in this supplement are stated in the manuscript without a complete written proof (for example, unproved remarks, skipped steps, or Lean-supplied intermediate steps in a step-verified proof). Their proofs were supplied and checked in Lean outside the manuscript PDF so readers never mistake a Lean-supplied argument for text present in the paper.

## Summary of Supplied Proofs

| Claim | Tier | Status | Lean declaration | Axiom profile | Statement SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [Lemma 1](#lemma-markov-lemma) (`lemma:markov_lemma`) | supporting | Open (proof supplied outside manuscript) | — | — | — |

<a id="lemma-markov-lemma"></a>
## Lemma 1 (`lemma:markov_lemma`)

- **Manuscript source:** `manuscript/tex/new_main.tex`, line 255 (PDF page 4)
- **Verification badge:** Open (proof supplied outside manuscript)
- **Proof basis:** `supplied` (Proof supplied outside manuscript)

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

**Summary:** Any discrete-time process updated deterministically from its previous state and an independent fresh noise variable, $X_{n+1} = h_n(X_n, U_{n+1})$, satisfies the Markov property.

**Proof idea:** Because $X_0, U_1, U_2, \dots$ are mutually independent, each state $X_k$ for $k \le n$ is a deterministic function of $(X_0, U_1, \dots, U_n)$, which is independent of the fresh innovation $U_{n+1}$. Conditioning on the entire history $(X_0, \dots, X_n) = (x_0, \dots, x_n)$ therefore leaves the conditional law of $U_{n+1}$ unchanged, so the probability that $h_n(X_n, U_{n+1}) = x_{n+1}$ depends only on $x_n$. The manuscript cites Norris [18] rather than writing out the derivation, so Lean supplies the proof directly.
