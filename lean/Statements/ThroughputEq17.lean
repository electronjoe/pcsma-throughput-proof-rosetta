import Statements.CsmaMarkov

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput

/-- Section V Eq. (17) Saturation Throughput Formula (lines 354-361):
    For any finite conflict graph `G`, packet duration `T ≥ 1`, and access probabilities `p_i ∈ [0, 1]`:
    (1) `R_i(s) = succProb G p s i` equals `p_i * ∏_{j ∈ N(i) ∩ X(s)} (1 - p_j)` when `i ∈ X(s)`
        and `0` otherwise;
    (2) Under any stationary distribution `π` of `transProb G hT p` and any stationary trajectory
        `(S(t), tx(t))` driven by i.i.d. Bernoulli(`p`) vectors independent of `S(0)`, for every
        slot `t ≥ T - 1` and node `i`, the `T` initiation events `{succTx at t - k}` (`k < T`)
        are pairwise disjoint, and the steady-state probability that slot `t` belongs to a
        successful transmission of node `i` equals `throughputEq17 G p π i = T * ∑_s π(s) R_i(s)`;
    (3) The resulting normalized throughput satisfies `0 ≤ throughputEq17 G p π i ≤ 1`. -/
def throughputEq17_stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (p : V → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (∀ (s : State V T) (i : V),
      succProb G p s i =
        if eligible G s i then
          p i * ∏ j ∈ (eligibleSet G s).filter (G.Adj i), (1 - p j)
        else 0) ∧
    (∀ (π : State V T → ℝ),
      IsStationary (transProb G hT p) π →
      (∀ i, 0 ≤ throughputEq17 G p π i ∧ throughputEq17 G p π i ≤ 1) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MeasurableSpace (State V T)] [DiscreteMeasurableSpace (State V T)]
        [MeasurableSpace (V → Bool)] [DiscreteMeasurableSpace (V → Bool)]
        (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool)),
        Measurable S0 →
        (∀ t, Measurable (tx t)) →
        iIndepFun (inputFamily S0 tx) μ →
        (∀ s, (μ {ω | S0 ω = s}).toReal = π s) →
        (∀ t v, (μ {ω | tx t ω = v}).toReal = fullTxProb p v) →
        let S := randomUpdate S0 tx (fun _ s v => nextState G hT s v)
        ∀ (t : ℕ), T - 1 ≤ t → ∀ i : V,
          (∀ ω (k₁ k₂ : Fin T),
            succTx G (S (t - k₁.val) ω) (tx (t - k₁.val) ω) i →
            succTx G (S (t - k₂.val) ω) (tx (t - k₂.val) ω) i →
            k₁ = k₂) ∧
          (μ {ω | ∃ k : Fin T, succTx G (S (t - k.val) ω) (tx (t - k.val) ω) i}).toReal =
            throughputEq17 G p π i))

end PcsmaThroughput
