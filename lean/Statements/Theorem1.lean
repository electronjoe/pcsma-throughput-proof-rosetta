import Statements.Model

namespace PcsmaThroughput

/-- Set `𝒢₁(s) = { i : s_i = 1 }` of nodes currently busy in state `s` (for `T = 2`, Eq. (6)). -/
def setG1 {V : Type*} [Fintype V] (s : State V 2) : Finset V :=
  Finset.univ.filter (fun i => (s i).val = 1)

/-- Set `𝒢₂(s) = { i : s_i = 0 and s_j = 1 for some neighbor j of i }` (for `T = 2`, Eqs. (7),(10),(12)). -/
def setG2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : State V 2) : Finset V :=
  Finset.univ.filter (fun i => (s i).val = 0 ∧ ∃ j, G.Adj i j ∧ (s j).val = 1)

/-- Unnormalized product-form weight for `T = 2` (numerator of Eq. (5)):
    `w(s) = (∏_{i ∈ 𝒢₁(s)} p_i) * (∏_{i ∈ 𝒢₂(s)} (1 - p_i))`. -/
def weightT2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (s : State V 2) : ℝ :=
  (∏ i ∈ setG1 s, p i) * (∏ i ∈ setG2 G s, (1 - p i))

/-- Normalization constant (partition function) `Z = ∑_s w(s)` for `T = 2`. -/
def normZ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) : ℝ :=
  ∑ s : State V 2, weightT2 G p s

/-- Product-form stationary distribution `π_s = w(s) / Z` for `T = 2` (Eq. (5)). -/
noncomputable def piT2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (s : State V 2) : ℝ :=
  weightT2 G p s / normZ G p

/-- Theorem 1 (Section V, Eqs. (5)-(16)): For `T = 2` on any finite conflict graph `G`
    and access probabilities `p_i ∈ [0, 1]`, the partition function `Z` is strictly positive,
    `piT2` is a valid probability distribution satisfying detailed balance and stationarity
    for the `T = 2` p-CSMA Markov chain; moreover, when `0 < p_i < 1`, `piT2` is the unique
    stationary distribution. -/
def theorem1_stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      0 < normZ G p ∧
      IsProbDist (piT2 G p) ∧
      SatisfiesDetailedBalance (transProb G (by decide : 0 < 2) p) (piT2 G p) ∧
      IsStationary (transProb G (by decide : 0 < 2) p) (piT2 G p) ∧
      ((∀ i, 0 < p i ∧ p i < 1) →
        ∀ μ : State V 2 → ℝ, IsStationary (transProb G (by decide : 0 < 2) p) μ → μ = piT2 G p)

end PcsmaThroughput
