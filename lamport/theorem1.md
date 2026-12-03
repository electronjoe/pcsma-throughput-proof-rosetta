# Structured Proof — Theorem 1 (Product-Form Stationary Distribution for $T = 2$)

> **Provenance:** Mirrors the three-case detailed balance proof in Section V (lines 296–352, Eqs. 5–16), adding explicit verification of $Z > 0$, probability normalization, stationarity $\pi P = \pi$, and uniqueness for $p_i \in (0, 1)$.

1. **Eligibility and next-state characterization for $T = 2$.**
   1. For $s \in \{0, 1\}^n$, node $i$ is eligible iff $i \notin \mathcal{G}_1(s)$ and $i \notin \mathcal{G}_2(s)$.
   2. In one step, $f(s, tx)_i = 1$ iff node $i$ is eligible in $s$ and $tx_i = 1$.
2. **Unnormalized detailed balance $w(s^1) P(s^1, s^2) = w(s^2) P(s^2, s^1)$.**
   1. **Case 1 ($\mathcal{G}_1^1 \cap \mathcal{G}_1^2 \neq \emptyset$):** Any common busy node is ineligible in both states, so $P(s^1, s^2) = P(s^2, s^1) = 0$.
   2. **Case 2 (neighbor conflict: $\mathcal{G}_2^1 \cap \mathcal{G}_1^2 \neq \emptyset$ or $\mathcal{G}_1^1 \cap \mathcal{G}_2^2 \neq \emptyset$):** By symmetry of $G$, these two conditions are equivalent (`conflict_symm`), and each forces an ineligible node to enter state $1$, giving $P(s^1, s^2) = P(s^2, s^1) = 0$.
   3. **Case 3 (no conflicts):** Then $\mathcal{G}_1^2 \subseteq X(s^1)$, and $f(s^1, tx) = s^2$ iff $tx \equiv 1$ on $\mathcal{G}_1^2$ and $tx \equiv 0$ on $X(s^1) \setminus \mathcal{G}_1^2$. By `Routine.sum_bernoulli_fixed`,
      $$P(s^1, s^2) = \prod_{i \in \mathcal{G}_1^2} p_i \prod_{j \in X(s^1) \setminus \mathcal{G}_1^2} (1 - p_j).$$
      Multiplying by $w(s^1)$ and using $\mathcal{G}_2^1 \cup (X(s^1) \setminus \mathcal{G}_1^2) = (\mathcal{G}_1^1 \cup \mathcal{G}_1^2)^c$ gives the manifestly symmetric product $\prod_{i \in \mathcal{G}_1^1 \cup \mathcal{G}_1^2} p_i \prod_{j \notin \mathcal{G}_1^1 \cup \mathcal{G}_1^2} (1 - p_j)$.
3. **Normalization, stationarity, and uniqueness.**
   1. Every weight $w(s) \ge 0$ and $w(\mathbf{0}) = 1$, so $Z = \sum_s w(s) \ge 1 > 0$ and $\pi_s = w(s)/Z$ is a valid probability distribution.
   2. Dividing unnormalized detailed balance by $Z$ yields $\pi_{s^1} P(s^1, s^2) = \pi_{s^2} P(s^2, s^1)$; summing over $s^1$ and using row-stochasticity (from `csmaMarkov_stmt`) gives $\pi P = \pi$.
   3. When $p_i \in (0, 1)$, uniqueness follows directly from `csmaMarkov_stmt`. $\blacksquare$
