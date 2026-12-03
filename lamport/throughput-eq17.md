# Structured Proof — Section V Eq. (17) Saturation Throughput Formula

> **Provenance:** Formalizes Section V (lines 354–361, Eq. 17), proving the closed-form product for $R_i(s)$, the normalized bound $0 \le S_i \le 1$, and the exact steady-state $T$-slot occupancy probability identity.

1. **Closed-form expression for $R_i(s)$.**
   1. If node $i$ is ineligible in $s$, no transmission vector yields a successful transmission for $i$, so $R_i(s) = 0$.
   2. If $i \in X(s)$, `succTx G s tx i` holds iff $tx_i = 1$ and $tx_j = 0$ for all $j \in N(i) \cap X(s)$. By irreflexivity of $G$, $\{i\}$ and $N(i) \cap X(s)$ are disjoint, so `Routine.sum_bernoulli_fixed` gives $R_i(s) = p_i \prod_{j \in N(i) \cap X(s)} (1 - p_j)$.
2. **Normalized throughput bound $0 \le S_i \le 1$ for any stationary $\pi$.**
   1. Let $R_{\mathrm{avg}} = \sum_s \pi(s) R_i(s) \ge 0$ and let $M_r = \sum_{s : s_i = r} \pi(s)$ for $r \in \{0, \dots, T-1\}$.
   2. Since $R_i(s) \le 1$ when $s_i = 0$ and $R_i(s) = 0$ otherwise, $R_{\mathrm{avg}} \le M_0$.
   3. For $T \ge 2$, every successful initiation sets $s'_i = T - 1$, so stationarity gives $R_{\mathrm{avg}} \le M_{T-1}$; moreover every state with $s_i = r + 1$ ($r \ge 1$) deterministically decrements to $s'_i = r$, giving $M_1 \ge M_2 \ge \dots \ge M_{T-1} \ge R_{\mathrm{avg}}$.
   4. Summing over all $T$ counter values gives $T \cdot R_{\mathrm{avg}} \le \sum_{r=0}^{T-1} M_r = 1$.
3. **Disjointness and exact $T$-slot occupancy identity.**
   1. By induction on $d \in \{1, \dots, T-1\}$, once node $i$ transmits at slot $u$, its counter satisfies $S_i(u + d) \ge T - d > 0$, so $i$ cannot initiate another transmission during $\{u+1, \dots, u+T-1\}$. Hence the $T$ events $\{\text{succTx at } t - k\}$ ($k < T$) are pairwise disjoint.
   2. By induction on $u$, stationarity of $\pi$ and independence of $S(u)$ and $tx(u)$ imply $S(u) \sim \pi$ and $\mathbb{P}(\text{succTx at } u) = \sum_s \pi(s) R_i(s)$ for every $u$.
   3. Finite additivity over the $T$ disjoint initiation events yields $\mathbb{P}(\exists k < T, \text{succTx at } t - k) = T \sum_s \pi(s) R_i(s) = S_i$. $\blacksquare$
