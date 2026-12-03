import Statements.Algorithm1
import Routine.BernoulliSum

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

private lemma nextState_congr_eligible {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T) (s : State V T) (tx₁ tx₂ : V → Bool)
    (hagree : ∀ i ∈ eligibleSet G s, tx₁ i = tx₂ i) :
    nextState G hT s tx₁ = nextState G hT s tx₂ := by
  funext i
  unfold nextState
  by_cases hi : eligible G s i
  · have hmem : i ∈ eligibleSet G s := by simp [eligibleSet, hi]
    simp [hi, hagree i hmem]
  · simp [hi]

private lemma succTx_iff_of_agree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ} (s : State V T) (tx₁ tx₂ : V → Bool) (i : V)
    (hagree : ∀ k ∈ eligibleSet G s, tx₁ k = tx₂ k) :
    succTx G s tx₁ i ↔ succTx G s tx₂ i := by
  unfold succTx
  have hmem : ∀ k, eligible G s k → tx₁ k = tx₂ k :=
    fun k hk => hagree k (by simp [eligibleSet, hk])
  constructor
  · rintro ⟨⟨hi, htxi⟩, hnbr⟩
    refine ⟨⟨hi, (hmem i hi).symm.trans htxi⟩, ?_⟩
    intro j hij ⟨hj, htxj⟩
    exact hnbr j hij ⟨hj, (hmem j hj).trans htxj⟩
  · rintro ⟨⟨hi, htxi⟩, hnbr⟩
    refine ⟨⟨hi, (hmem i hi).trans htxi⟩, ?_⟩
    intro j hij ⟨hj, htxj⟩
    exact hnbr j hij ⟨hj, (hmem j hj).symm.trans htxj⟩

/-- Proof of Algorithm 1 correctness for general `T ≥ 1`. -/
theorem algorithm1_proof : algorithm1_stmt := by
  intro V _ _ G _ T hT p π
  have htrans : ∀ s s', alg1TransMat G hT p s s' = transProb G hT p s s' := by
    intro s s'
    unfold alg1TransMat transProb fullTxProb eligibleTxProb
    symm
    have h1 : (∑ tx : V → Bool, if nextState G hT s tx = s' then
          ∏ i : V, if tx i then p i else 1 - p i else 0) =
        ∑ tx : V → Bool, (if nextState G hT s tx = s' then (1 : ℝ) else 0) *
          ∏ i : V, if tx i then p i else 1 - p i := by
      apply Finset.sum_congr rfl; intro tx _; split_ifs <;> ring
    rw [h1]
    rw [Routine.sum_bernoulli_marginal p (eligibleSet G s)
      (fun tx => if nextState G hT s tx = s' then (1 : ℝ) else 0)
      (fun tx₁ tx₂ hagree => by rw [nextState_congr_eligible G hT s tx₁ tx₂ hagree])]
    apply Finset.sum_congr rfl
    intro tx _
    have hvalid_iff : (∀ i, tx i = true → i ∈ eligibleSet G s) ↔ validTx G s tx := by
      simp [eligibleSet, validTx]
    simp only [hvalid_iff]
    by_cases hv : validTx G s tx
    · by_cases hn : nextState G hT s tx = s'
      · simp [hv, hn]
      · simp [hv, hn]
    · simp [hv]
  have hsucc : ∀ (s : State V T) (i : V), alg1SuccMatCorrected G p s i = succProb G p s i := by
    intro s i
    unfold alg1SuccMatCorrected succProb fullTxProb eligibleTxProb
    symm
    have h1 : (∑ tx : V → Bool, if succTx G s tx i then
          ∏ k : V, if tx k then p k else 1 - p k else 0) =
        ∑ tx : V → Bool, (if succTx G s tx i then (1 : ℝ) else 0) *
          ∏ k : V, if tx k then p k else 1 - p k := by
      apply Finset.sum_congr rfl; intro tx _; split_ifs <;> ring
    rw [h1]
    rw [Routine.sum_bernoulli_marginal p (eligibleSet G s)
      (fun tx => if succTx G s tx i then (1 : ℝ) else 0)
      (fun tx₁ tx₂ hagree => by simp [succTx_iff_of_agree G s tx₁ tx₂ i hagree])]
    apply Finset.sum_congr rfl
    intro tx _
    have hvalid_iff : (∀ k, tx k = true → k ∈ eligibleSet G s) ↔ validTx G s tx := by
      simp [eligibleSet, validTx]
    simp only [hvalid_iff]
    by_cases hv : validTx G s tx
    · have hsucc_eq : succTx G s tx i ↔ tx i = true ∧ ∀ j, G.Adj i j → tx j = false := by
        unfold succTx
        constructor
        · rintro ⟨⟨_, htxi⟩, hnbr⟩
          refine ⟨htxi, fun j hij => ?_⟩
          cases htxj : tx j with
          | false => rfl
          | true => exact False.elim (hnbr j hij ⟨hv j htxj, htxj⟩)
        · rintro ⟨htxi, hnbr⟩
          refine ⟨⟨hv i htxi, htxi⟩, fun j hij ⟨_, htxj⟩ => ?_⟩
          have := hnbr j hij
          rw [htxj] at this; cases this
      simp [hv, hsucc_eq]
    · simp [hv]
  refine ⟨htrans, hsucc, ?_⟩
  intro i
  unfold alg1ThroughputCorrected throughputEq17
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [hsucc s i, mul_comm]

end PcsmaThroughput.Proofs
