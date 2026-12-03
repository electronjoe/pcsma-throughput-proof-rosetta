# Structured Proof — Section V 3-Node Non-Complete Graph Worked Example (Eq. 18)

> **Provenance:** Mirrors Section V (lines 484–552, Fig. 3, and Eq. 18) for the 3-node path graph $0 - 1 - 2$ with $T = 2$.

1. **Exact $8 \times 8$ transition matrix.**
   1. Enumerate the next-state map `nextState pathGraph3` for each of the $8 \times 8$ pairs $(s, tx) \in \{0,1\}^3 \times \{0,1\}^3$ (`nextState_path3`).
   2. Sum `fullTxProb` over all 8 binary vectors (`sum_fin3_bool`) for each of the 64 matrix entries $(s, s')$ and verify polynomial equality against the printed $8 \times 8$ matrix (`printedTransMat3`).
2. **Partition function $Z$ and stationary probabilities $\pi_{000}, \pi_{001}, \pi_{100}$.**
   1. Evaluate the Theorem 1 weights $w(s)$ on all 8 states of `pathGraph3`: $1$, $q_1 p_2$, $q_0 p_1 q_2$, $q_0 p_1 p_2$, $p_0 q_1$, $p_0 q_1 p_2$, $p_0 p_1 q_2$, $p_0 p_1 p_2$.
   2. Summing all 8 weights collapses the four $s_1 = 1$ terms to $p_1$, giving $Z = 1 + q_1 p_2 + q_1 p_0 + p_1 + q_1 p_0 p_2$ (`denom3`), and dividing yields $\pi_{000}$, $\pi_{001}$, and $\pi_{100}$.
3. **Closed-form saturation throughputs $S_0, S_1, S_2$ (Eq. 18).**
   1. Instantiate Eq. (17)'s closed form for $R_i(s)$ on all 8 states and 3 nodes, identifying the nonzero contributions: $(0,0,0)$ for all three nodes, $(0,0,1)$ for node 0 ($R_0 = p_0$), and $(1,0,0)$ for node 2 ($R_2 = p_2$).
   2. Substitute $\pi_{000}, \pi_{001}, \pi_{100}$ into `throughputEq17` with $T = 2$ and verify algebraic equality with all three expressions in Eq. (18). $\blacksquare$
