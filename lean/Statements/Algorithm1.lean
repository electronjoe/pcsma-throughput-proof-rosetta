import Statements.Model

namespace PcsmaThroughput

/-- Algorithm 1's transition matrix accumulation over valid binary transmission vectors
    (Section V, Algorithm 1, lines 375-394). -/
def alg1TransMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (p : V → ℝ) (s s' : State V T) : ℝ :=
  ∑ tx : V → Bool,
    if validTx G s tx ∧ nextState G hT s tx = s' then eligibleTxProb G p s tx else 0

/-- Corrected Algorithm 1 `succMat` accumulation: adds `succP` for valid `tx` when node `i`
    transmits (`tx i = true`) AND no neighbor `j` of `i` transmits (`∀ j, G.Adj i j → tx j = false`).
    Note: the printed pseudocode at line 396 checks only `tx_i = 1`. -/
def alg1SuccMatCorrected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (p : V → ℝ) (s : State V T) (i : V) : ℝ :=
  ∑ tx : V → Bool,
    if validTx G s tx ∧ tx i = true ∧ ∀ j, G.Adj i j → tx j = false then
      eligibleTxProb G p s tx
    else 0

/-- Corrected Algorithm 1 throughput aggregation, including the packet duration factor `T`
    from Eq. (17) (omitted in printed line 408). -/
def alg1ThroughputCorrected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (p : V → ℝ) (π : State V T → ℝ) (i : V) : ℝ :=
  (T : ℝ) * ∑ s : State V T, alg1SuccMatCorrected G p s i * π s

/-- Algorithm 1 correctness for general `T ≥ 1`:
    (1) `alg1TransMat` equals the exact p-CSMA transition kernel `transProb`;
    (2) with the neighbor-silence guard and packet-length multiplier `T`, `alg1SuccMatCorrected`
        equals `succProb` (`R_i(s)`) and `alg1ThroughputCorrected` equals `throughputEq17`. -/
def algorithm1_stmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (p : V → ℝ) (π : State V T → ℝ),
    (∀ s s', alg1TransMat G hT p s s' = transProb G hT p s s') ∧
    (∀ (s : State V T) (i : V), alg1SuccMatCorrected G p s i = succProb G p s i) ∧
    (∀ i, alg1ThroughputCorrected G p π i = throughputEq17 G p π i)

end PcsmaThroughput
