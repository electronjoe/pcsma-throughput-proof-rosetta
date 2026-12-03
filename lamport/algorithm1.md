# Structured Proof — Algorithm 1 (General-$T$ Transition Matrix and Throughput Procedure)

> **Provenance:** Formalizes Section V Algorithm 1 (lines 363–416). The transition matrix accumulation matches the printed pseudocode verbatim; the throughput accumulation includes the two corrections (neighbor-silence check at line 396 and packet-length multiplier $T$ at line 408) tracked in correspondence and `manuscript-edits.json`.

1. **Transition matrix equivalence (`alg1TransMat = transProb`).**
   1. The deterministic update `nextState G hT s tx` depends only on coordinates $i \in X(s) = \text{eligibleSet } G\, s$.
   2. Applying `Routine.sum_bernoulli_marginal` over $X(s)$ collapses the full sum over $tx \in \{0, 1\}^n$ with weight `fullTxProb p tx` to the sum over valid vectors (`validTx G s tx`) with weight `eligibleTxProb G p s tx` (`succP`).
2. **Corrected success-matrix equivalence (`alg1SuccMatCorrected = succProb`).**
   1. The predicate `succTx G s tx i` depends only on coordinates in $X(s)$.
   2. Applying `Routine.sum_bernoulli_marginal` over $X(s)$ and noting that for valid $tx$, `succTx G s tx i` is equivalent to $tx_i = 1 \land \forall j \in N(i), tx_j = 0$, yields `alg1SuccMatCorrected G p s i = succProb G p s i`.
3. **Corrected throughput equivalence (`alg1ThroughputCorrected = throughputEq17`).**
   1. Substituting the pointwise equality `alg1SuccMatCorrected = succProb` and commuting scalar factors inside the state sum yields `alg1ThroughputCorrected G p π i = throughputEq17 G p π i`. $\blacksquare$
