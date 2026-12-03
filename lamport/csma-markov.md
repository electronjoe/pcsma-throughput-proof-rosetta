# Structured Proof — Section V CSMA Markov Property and Convergence

> **Provenance:** Follows Section V (lines 268–294, Eqs. 3–4), strengthening the prose steady-state convergence assertion via a constructive Doeblin minorization proof in `Routine/Doeblin.lean`.

1. **Row-stochasticity of the one-step transition kernel $P = \text{transProb}$.**
   1. For $p_i \in [0, 1]$, every full Bernoulli vector weight $\prod_i p_i^{tx_i}(1-p_i)^{1-tx_i}$ is nonnegative, so $P(s, s') \ge 0$.
   2. Summing over all $s' \in \{0, \dots, T-1\}^n$ and swapping sums assigns each $tx$ to its unique successor $f(s, tx)$, leaving $\sum_{tx} \text{fullTxProb}(p, tx) = \prod_i (p_i + (1 - p_i)) = 1$.
2. **Time-homogeneous Markov property (via Lemma 1).**
   1. Instantiate Lemma 1 with state space `State V T`, innovation space `V → Bool`, and deterministic update $h_n(s, v) = f(s, v)$ (`nextState`).
   2. Decompose $\{f(x_n, tx(n)) = y\}$ as the disjoint union over $\{v : f(x_n, v) = y\}$ of $\{tx(n) = v\}$; summing the Bernoulli laws recovers $P(x_n, y)$.
3. **Unique stationary distribution and $\ell^1$ convergence for $p_i \in (0, 1)$.**
   1. Let $c = \prod_{i \in V} (1 - p_i) > 0$. In any state $u$, choosing the all-silent vector $tx \equiv \text{false}$ decrements every counter by $1$ (clamped at $0$) with probability at least $c$.
   2. Iterating $T$ silent steps drives every state $s \in \{0, \dots, T-1\}^n$ to the all-zero state $\mathbf{0}$ with probability $P^T(s, \mathbf{0}) \ge c^T > 0$ (uniform Doeblin minorization).
   3. By `Routine.doeblin_ergodic`, $P^T$ contracts $\ell^1$ distance between probability distributions by factor $(1 - c^T) < 1$, yielding a unique stationary distribution $\pi$ and $\ell^1$ convergence of $\mu_0 P^k \to \pi$ from every initial distribution $\mu_0$. $\blacksquare$
