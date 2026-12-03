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
