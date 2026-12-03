import Statements.Lemma1

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput

/-- Section V State Process Markov Property & Steady-State Convergence (lines 268-294, Eqs. (3)-(4)):
    For any finite conflict graph `G`, packet length `T ≥ 1`, and access probabilities `p_i ∈ [0, 1]`:
    (1) `transProb G hT p` is a row-stochastic transition matrix on `State V T`;
    (2) Any realization `S(t+1) = nextState G hT (S(t)) (tx(t))` driven by i.i.d. Bernoulli(`p`)
        transmission vectors `tx(t)` independent of `S(0)` forms a time-homogeneous Markov chain
        with transition kernel `transProb G hT p`;
    (3) When `0 < p_i < 1` for all `i`, there exists a unique stationary distribution `π`, and
        for every initial probability distribution `μ₀`, `iterDist (transProb G hT p) k μ₀`
        converges to `π` in `ℓ¹` (total variation) as `k → ∞`. -/
def csmaMarkov_stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (p : V → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (∀ s s', 0 ≤ transProb G hT p s s') ∧
    (∀ s, ∑ s', transProb G hT p s s' = 1) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [MeasurableSpace (State V T)] [DiscreteMeasurableSpace (State V T)]
      [MeasurableSpace (V → Bool)] [DiscreteMeasurableSpace (V → Bool)]
      (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool)),
      Measurable S0 →
      (∀ t, Measurable (tx t)) →
      iIndepFun (inputFamily S0 tx) μ →
      (∀ t v, (μ {ω | tx t ω = v}).toReal = fullTxProb p v) →
      let S := randomUpdate S0 tx (fun _ s v => nextState G hT s v)
      ∀ (n : ℕ) (x : Fin (n + 1) → State V T) (y : State V T),
        (μ ({ω | S (n + 1) ω = y} ∩ historyEvent S n x)).toReal =
          transProb G hT p (x (Fin.last n)) y * (μ (historyEvent S n x)).toReal) ∧
    ((∀ i, 0 < p i ∧ p i < 1) →
      ∃ π : State V T → ℝ,
        IsStationary (transProb G hT p) π ∧
        (∀ π', IsStationary (transProb G hT p) π' → π' = π) ∧
        (∀ μ0 : State V T → ℝ, IsProbDist μ0 →
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
            ∑ s : State V T, |iterDist (transProb G hT p) k μ0 s - π s| < ε))

end PcsmaThroughput
