import Prelude

namespace PcsmaThroughput

/-- State of the p-CSMA system: each node `i : V` holds its remaining busy slots
    `a_i(t) ∈ {0, ..., T - 1}`. -/
abbrev State (V : Type*) (T : ℕ) := V → Fin T

/-- Node `i` is eligible to transmit in state `s` iff `s i = 0` and `s j = 0`
    for every neighbor `j` of `i` in the conflict graph `G`. -/
def eligible {V : Type*} (G : SimpleGraph V) {T : ℕ} (s : State V T) (i : V) : Prop :=
  (s i).val = 0 ∧ ∀ j, G.Adj i j → (s j).val = 0

instance instDecidableEligible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (s : State V T) (i : V) : Decidable (eligible G s i) :=
  inferInstanceAs (Decidable ((s i).val = 0 ∧ ∀ j, G.Adj i j → (s j).val = 0))

/-- The finite set `X(s)` of nodes eligible to transmit in state `s`. -/
def eligibleSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (s : State V T) : Finset V :=
  Finset.univ.filter (fun i => eligible G s i)

/-- A binary transmission decision vector `tx : V → Bool` is valid for state `s`
    iff only eligible nodes have `tx i = true`. -/
def validTx {V : Type*} (G : SimpleGraph V) {T : ℕ} (s : State V T) (tx : V → Bool) : Prop :=
  ∀ i, tx i = true → eligible G s i

instance instDecidableValidTx {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (s : State V T) (tx : V → Bool) : Decidable (validTx G s tx) :=
  inferInstanceAs (Decidable (∀ i, tx i = true → eligible G s i))

/-- Deterministic one-step state update function `f(s, tx)` from Eqs. (3)-(4).
    If node `i` is eligible and `tx i = true`, node `i` transmits and enters counter `T - 1`;
    otherwise its counter decrements as `max(0, s i - 1)`. -/
def nextState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (s : State V T) (tx : V → Bool) : State V T :=
  fun i =>
    if eligible G s i ∧ tx i = true then
      ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    else
      ⟨(s i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩

/-- Joint probability of a full independent Bernoulli(`p_i`) transmission vector `tx : V → Bool`. -/
def fullTxProb {V : Type*} [Fintype V] (p : V → ℝ) (tx : V → Bool) : ℝ :=
  ∏ i : V, if tx i then p i else 1 - p i

/-- Probability of a transmission decision restricted to the eligible set `X(s)`,
    matching Algorithm 1's `succP` product over `i ∈ X`. -/
def eligibleTxProb {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (p : V → ℝ) (s : State V T) (tx : V → Bool) : ℝ :=
  ∏ i ∈ eligibleSet G s, if tx i then p i else 1 - p i

/-- One-step transition probability `P(s, s')` of the p-CSMA Markov chain, defined directly
    from the i.i.d. Bernoulli transmission vector `tx` and deterministic update `f(s, tx)`. -/
def transProb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (p : V → ℝ) (s s' : State V T) : ℝ :=
  ∑ tx : V → Bool, if nextState G hT s tx = s' then fullTxProb p tx else 0

/-- Node `i` initiates a successful transmission in state `s` under transmission vector `tx`
    iff `i` transmits (`eligible G s i ∧ tx i = true`) and no neighbor `j` transmits. -/
def succTx {V : Type*} (G : SimpleGraph V) {T : ℕ} (s : State V T) (tx : V → Bool) (i : V) : Prop :=
  (eligible G s i ∧ tx i = true) ∧ ∀ j, G.Adj i j → ¬ (eligible G s j ∧ tx j = true)

instance instDecidableSuccTx {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (s : State V T) (tx : V → Bool) (i : V) : Decidable (succTx G s tx i) :=
  inferInstanceAs (Decidable ((eligible G s i ∧ tx i = true) ∧
    ∀ j, G.Adj i j → ¬ (eligible G s j ∧ tx j = true)))

/-- Steady-state conditional probability `R_i(s)` that node `i` initiates a successful
    transmission given the system is in state `s`. -/
def succProb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (p : V → ℝ) (s : State V T) (i : V) : ℝ :=
  ∑ tx : V → Bool, if succTx G s tx i then fullTxProb p tx else 0

/-- Saturation throughput formula Eq. (17): `S_i = T * ∑ s, π(s) * R_i(s)`. -/
def throughputEq17 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (p : V → ℝ) (π : State V T → ℝ) (i : V) : ℝ :=
  (T : ℝ) * ∑ s : State V T, π s * succProb G p s i

/-- Valid probability distribution on a finite state space `α`. -/
def IsProbDist {α : Type*} [Fintype α] (π : α → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

/-- One-step pushforward of a distribution `μ` by a transition kernel `P`. -/
def stepDist {α : Type*} [Fintype α] (P : α → α → ℝ) (μ : α → ℝ) : α → ℝ :=
  fun s' => ∑ s, μ s * P s s'

/-- `k`-step pushforward of a distribution `μ` by transition kernel `P`. -/
def iterDist {α : Type*} [Fintype α] (P : α → α → ℝ) : ℕ → (α → ℝ) → (α → ℝ)
  | 0, μ => μ
  | k + 1, μ => stepDist P (iterDist P k μ)

/-- Stationary distribution condition `π P = π` together with `IsProbDist π`. -/
def IsStationary {α : Type*} [Fintype α] (P : α → α → ℝ) (π : α → ℝ) : Prop :=
  IsProbDist π ∧ stepDist P π = π

/-- Detailed balance condition `π(s₁) P(s₁, s₂) = π(s₂) P(s₂, s₁)` for all states `s₁, s₂`. -/
def SatisfiesDetailedBalance {α : Type*} (P : α → α → ℝ) (π : α → ℝ) : Prop :=
  ∀ s₁ s₂, π s₁ * P s₁ s₂ = π s₂ * P s₂ s₁

/-- The all-zero idle state `0 = (0, ..., 0)`. -/
def zeroState {V : Type*} {T : ℕ} (hT : 0 < T) : State V T :=
  fun _ => ⟨0, hT⟩

end PcsmaThroughput
