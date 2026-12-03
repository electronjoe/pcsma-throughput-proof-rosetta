import Statements.Theorem1
import Statements.CsmaMarkov
import Routine.BernoulliSum

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

private lemma eligible_T2_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : State V 2) (i : V) :
    eligible G s i ↔ i ∉ setG1 s ∧ i ∉ setG2 G s := by
  unfold eligible setG1 setG2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hfin2 : ∀ x : Fin 2, x.val = 0 ∨ x.val = 1 := fun x => by omega
  constructor
  · rintro ⟨hi0, hnbr⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨_, j, hij, hj1⟩
    have := hnbr j hij
    omega
  · rintro ⟨hne1, hnot2⟩
    have hi0 : (s i).val = 0 := by rcases hfin2 (s i) with h | h; exact h; exact absurd h hne1
    refine ⟨hi0, fun j hij => ?_⟩
    rcases hfin2 (s j) with hj0 | hj1
    · exact hj0
    · exact False.elim (hnot2 ⟨hi0, j, hij, hj1⟩)

private lemma nextState_T2_val {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : State V 2) (tx : V → Bool) (i : V) :
    (nextState G (by decide : 0 < 2) s tx i).val = 1 ↔ eligible G s i ∧ tx i = true := by
  unfold nextState
  by_cases h : eligible G s i ∧ tx i = true
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hlt : (s i).val < 2 := (s i).isLt
    exact iff_false_intro (by omega)

private lemma conflict_symm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s₁ s₂ : State V 2) (hdisj1 : Disjoint (setG1 s₁) (setG1 s₂)) :
    (∃ i, i ∈ setG2 G s₁ ∧ i ∈ setG1 s₂) ↔ (∃ j, j ∈ setG1 s₁ ∧ j ∈ setG2 G s₂) := by
  constructor
  · rintro ⟨i, hi2, hi1⟩
    simp only [setG2, setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hi2 hi1
    rcases hi2 with ⟨_, j, hij, hj1⟩
    refine ⟨j, ?_, ?_⟩
    · simp [setG1, hj1]
    · have hj_not_s2 : j ∉ setG1 s₂ :=
        Finset.disjoint_left.mp hdisj1 (by simp [setG1, hj1])
      simp only [setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not_s2
      have hj0 : (s₂ j).val = 0 := by have := (s₂ j).isLt; omega
      simp only [setG2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj0, i, (G.adj_comm _ _).mp hij, hi1⟩
  · rintro ⟨j, hj1, hj2⟩
    simp only [setG2, setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rcases hj2 with ⟨_, i, hji, hi1⟩
    refine ⟨i, ?_, ?_⟩
    · have hi_not_s1 : i ∉ setG1 s₁ :=
        Finset.disjoint_right.mp hdisj1 (by simp [setG1, hi1])
      simp only [setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hi_not_s1
      have hi0 : (s₁ i).val = 0 := by have := (s₁ i).isLt; omega
      simp only [setG2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi0, j, (G.adj_comm _ _).mp hji, hj1⟩
    · simp [setG1, hi1]

private lemma transProb_T2_zero_of_not_eligible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s₁ s₂ : State V 2)
    (i : V) (hi2 : i ∈ setG1 s₂) (hnel : ¬ eligible G s₁ i) :
    transProb G (by decide : 0 < 2) p s₁ s₂ = 0 := by
  unfold transProb
  apply Finset.sum_eq_zero
  intro tx _
  rw [if_neg]
  intro heq
  have h1 : (nextState G (by decide : 0 < 2) s₁ tx i).val = 1 := by
    rw [heq]
    exact (Finset.mem_filter.mp hi2).2
  exact hnel ((nextState_T2_val G s₁ tx i).mp h1).1

private lemma transProb_T2_case3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s₁ s₂ : State V 2)
    (h11 : Disjoint (setG1 s₁) (setG1 s₂))
    (h21 : Disjoint (setG2 G s₁) (setG1 s₂)) :
    transProb G (by decide : 0 < 2) p s₁ s₂ =
      (∏ i ∈ setG1 s₂, p i) * (∏ j ∈ eligibleSet G s₁ \ setG1 s₂, (1 - p j)) := by
  unfold transProb fullTxProb
  have hsub : setG1 s₂ ⊆ eligibleSet G s₁ := by
    intro i hi
    simp only [eligibleSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eligible_T2_iff]
    exact ⟨Finset.disjoint_right.mp h11 hi, Finset.disjoint_right.mp h21 hi⟩
  have hcond : ∀ tx : V → Bool,
      (nextState G (by decide : 0 < 2) s₁ tx = s₂) ↔
      ((∀ i ∈ setG1 s₂, tx i = true) ∧ (∀ j ∈ eligibleSet G s₁ \ setG1 s₂, tx j = false)) := by
    intro tx
    constructor
    · intro heq
      constructor
      · intro i hi
        have h1 : (nextState G (by decide : 0 < 2) s₁ tx i).val = 1 := by
          rw [heq]; exact (Finset.mem_filter.mp hi).2
        exact ((nextState_T2_val G s₁ tx i).mp h1).2
      · intro j hj
        rw [Finset.mem_sdiff] at hj
        have hje : eligible G s₁ j := (Finset.mem_filter.mp hj.1).2
        cases htxj : tx j with
        | false => rfl
        | true =>
          exfalso
          have h1 : (nextState G (by decide : 0 < 2) s₁ tx j).val = 1 :=
            (nextState_T2_val G s₁ tx j).mpr ⟨hje, htxj⟩
          rw [heq] at h1
          exact hj.2 (by simp [setG1, h1])
    · rintro ⟨htrue, hfalse⟩
      funext i
      apply Fin.ext
      by_cases hi : i ∈ setG1 s₂
      · have h1 : (s₂ i).val = 1 := (Finset.mem_filter.mp hi).2
        have hje : eligible G s₁ i := (Finset.mem_filter.mp (hsub hi)).2
        have hnext1 : (nextState G (by decide : 0 < 2) s₁ tx i).val = 1 :=
          (nextState_T2_val G s₁ tx i).mpr ⟨hje, htrue i hi⟩
        rw [hnext1, h1]
      · have h0 : (s₂ i).val = 0 := by
          simp only [setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := (s₂ i).isLt; omega
        have hnext0 : (nextState G (by decide : 0 < 2) s₁ tx i).val = 0 := by
          have hne1 : (nextState G (by decide : 0 < 2) s₁ tx i).val ≠ 1 := by
            intro h1
            rcases (nextState_T2_val G s₁ tx i).mp h1 with ⟨hel, htxi⟩
            have hmem : i ∈ eligibleSet G s₁ \ setG1 s₂ :=
              Finset.mem_sdiff.mpr ⟨by simp [eligibleSet, hel], hi⟩
            have hf := hfalse i hmem
            rw [htxi] at hf; cases hf
          have := (nextState G (by decide : 0 < 2) s₁ tx i).isLt
          omega
        rw [hnext0, h0]
  have hsum : (∑ tx : V → Bool, if nextState G (by decide : 0 < 2) s₁ tx = s₂ then
        ∏ i : V, if tx i then p i else 1 - p i else 0) =
      ∑ tx : V → Bool,
        if (∀ i ∈ setG1 s₂, tx i = true) ∧ (∀ j ∈ eligibleSet G s₁ \ setG1 s₂, tx j = false) then
          ∏ i : V, if tx i then p i else 1 - p i
        else 0 := by
    apply Finset.sum_congr rfl
    intro tx _
    simp [hcond tx]
  rw [hsum]
  exact Routine.sum_bernoulli_fixed p (setG1 s₂) (eligibleSet G s₁ \ setG1 s₂)
    Finset.disjoint_sdiff

private lemma detailed_balance_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s₁ s₂ : State V 2) :
    weightT2 G p s₁ * transProb G (by decide : 0 < 2) p s₁ s₂ =
      weightT2 G p s₂ * transProb G (by decide : 0 < 2) p s₂ s₁ := by
  -- Case 1: `𝒢₁¹ ∩ 𝒢₁² ≠ ∅`
  by_cases h11 : Disjoint (setG1 s₁) (setG1 s₂)
  · -- Case 2: neighbor conflict `𝒢₂¹ ∩ 𝒢₁² ≠ ∅` (equivalently `𝒢₁¹ ∩ 𝒢₂² ≠ ∅`)
    by_cases h21 : Disjoint (setG2 G s₁) (setG1 s₂)
    · -- Case 3: no conflicts
      have h12 : Disjoint (setG1 s₁) (setG2 G s₂) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hcon := (conflict_symm G s₁ s₂ h11).mpr ⟨j, hj1, hj2⟩
        rcases hcon with ⟨i, hi2, hi1⟩
        exact Finset.disjoint_left.mp h21 hi2 hi1
      have h11' : Disjoint (setG1 s₂) (setG1 s₁) := h11.symm
      have h21' : Disjoint (setG2 G s₂) (setG1 s₁) := h12.symm
      have hprod : ∀ (a b : State V 2),
          Disjoint (setG1 a) (setG1 b) → Disjoint (setG2 G a) (setG1 b) →
          weightT2 G p a * transProb G (by decide : 0 < 2) p a b =
            (∏ i ∈ setG1 a ∪ setG1 b, p i) * (∏ j ∈ (setG1 a ∪ setG1 b)ᶜ, (1 - p j)) := by
        intro a b hab h2b
        rw [transProb_T2_case3 G p a b hab h2b]
        unfold weightT2
        have hd_g2_el : Disjoint (setG2 G a) (eligibleSet G a \ setG1 b) := by
          rw [Finset.disjoint_left]
          intro i hi2 hiel
          have hel : eligible G a i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiel).1).2
          exact ((eligible_T2_iff G a i).mp hel).2 hi2
        have hunion_compl : setG2 G a ∪ (eligibleSet G a \ setG1 b) = (setG1 a ∪ setG1 b)ᶜ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, eligibleSet,
            Finset.mem_filter, Finset.mem_univ, true_and, eligible_T2_iff]
          constructor
          · rintro (hi2 | ⟨⟨h1, _⟩, hb⟩)
            · have ha : i ∉ setG1 a := by
                simp only [setG2, setG1, Finset.mem_filter, Finset.mem_univ, true_and] at hi2 ⊢
                omega
              have hb : i ∉ setG1 b := Finset.disjoint_left.mp h2b hi2
              exact not_or.mpr ⟨ha, hb⟩
            · exact not_or.mpr ⟨h1, hb⟩
          · intro hnot
            rw [not_or] at hnot
            by_cases hi2 : i ∈ setG2 G a
            · exact Or.inl hi2
            · exact Or.inr ⟨⟨hnot.1, hi2⟩, hnot.2⟩
        calc ((∏ i ∈ setG1 a, p i) * (∏ j ∈ setG2 G a, (1 - p j))) *
              ((∏ i ∈ setG1 b, p i) * (∏ j ∈ eligibleSet G a \ setG1 b, (1 - p j)))
            = ((∏ i ∈ setG1 a, p i) * (∏ i ∈ setG1 b, p i)) *
              ((∏ j ∈ setG2 G a, (1 - p j)) * (∏ j ∈ eligibleSet G a \ setG1 b, (1 - p j))) := by
                ring
          _ = (∏ i ∈ setG1 a ∪ setG1 b, p i) *
              (∏ j ∈ setG2 G a ∪ (eligibleSet G a \ setG1 b), (1 - p j)) := by
                rw [← Finset.prod_union hab, ← Finset.prod_union hd_g2_el]
          _ = (∏ i ∈ setG1 a ∪ setG1 b, p i) * (∏ j ∈ (setG1 a ∪ setG1 b)ᶜ, (1 - p j)) := by
                rw [hunion_compl]
      rw [hprod s₁ s₂ h11 h21, hprod s₂ s₁ h11' h21', Finset.union_comm]
    · -- Case 2: neighbor conflict exists
      rw [Finset.not_disjoint_iff] at h21
      rcases h21 with ⟨i, hi2, hi1⟩
      have hnel1 : ¬ eligible G s₁ i := fun h => ((eligible_T2_iff G s₁ i).mp h).2 hi2
      have hp12 : transProb G (by decide : 0 < 2) p s₁ s₂ = 0 :=
        transProb_T2_zero_of_not_eligible G p s₁ s₂ i hi1 hnel1
      rcases (conflict_symm G s₁ s₂ h11).mp ⟨i, hi2, hi1⟩ with ⟨j, hj1, hj2⟩
      have hnel2 : ¬ eligible G s₂ j := fun h => ((eligible_T2_iff G s₂ j).mp h).2 hj2
      have hp21 : transProb G (by decide : 0 < 2) p s₂ s₁ = 0 :=
        transProb_T2_zero_of_not_eligible G p s₂ s₁ j hj1 hnel2
      rw [hp12, hp21, mul_zero, mul_zero]
  · -- Case 1: common busy node `i ∈ 𝒢₁¹ ∩ 𝒢₁²`
    rw [Finset.not_disjoint_iff] at h11
    rcases h11 with ⟨i, hi1, hi2⟩
    have hnel1 : ¬ eligible G s₁ i := fun h => ((eligible_T2_iff G s₁ i).mp h).1 hi1
    have hnel2 : ¬ eligible G s₂ i := fun h => ((eligible_T2_iff G s₂ i).mp h).1 hi2
    rw [transProb_T2_zero_of_not_eligible G p s₁ s₂ i hi2 hnel1,
        transProb_T2_zero_of_not_eligible G p s₂ s₁ i hi1 hnel2,
        mul_zero, mul_zero]

/-- Proof of Theorem 1 (product-form stationary distribution for `T = 2`),
    using `csmaMarkov_stmt` for row-stochasticity and uniqueness. -/
theorem theorem1_proof (hCsma : csmaMarkov_stmt) : theorem1_stmt := by
  intro V _ _ G _ p hp
  have hT2 : 0 < 2 := by decide
  have hcsma := hCsma G hT2 p hp
  have hrow_sum : ∀ s, ∑ s', transProb G hT2 p s s' = 1 := hcsma.2.1
  -- Positivity of `Z = normZ G p`: every weight is ≥ 0 and `w(0) = 1`.
  have hw_nonneg : ∀ s : State V 2, 0 ≤ weightT2 G p s := by
    intro s
    unfold weightT2
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i _ => (hp i).1
    · exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2
  have hw_zero : weightT2 G p (zeroState (V := V) hT2) = 1 := by
    have h1 : setG1 (zeroState (V := V) hT2) = ∅ := by
      ext i; simp [setG1, zeroState]
    have h2 : setG2 G (zeroState (V := V) hT2) = ∅ := by
      ext i; simp [setG2, zeroState]
    simp [weightT2, h1, h2]
  have hZ_pos : 0 < normZ G p := by
    have h1 : weightT2 G p (zeroState (V := V) hT2) ≤ normZ G p :=
      Finset.single_le_sum (fun s _ => hw_nonneg s) (Finset.mem_univ (zeroState (V := V) hT2))
    linarith
  have hZ_ne : normZ G p ≠ 0 := ne_of_gt hZ_pos
  -- `piT2` is a valid probability distribution.
  have hprob : IsProbDist (piT2 G p) := by
    refine ⟨fun s => div_nonneg (hw_nonneg s) (le_of_lt hZ_pos), ?_⟩
    unfold piT2
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ_ne
  -- Detailed balance for `piT2`.
  have hdb : SatisfiesDetailedBalance (transProb G hT2 p) (piT2 G p) := by
    intro s₁ s₂
    unfold piT2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, detailed_balance_weight G p s₁ s₂]
  -- Stationarity follows from detailed balance and row-stochasticity.
  have hstat : IsStationary (transProb G hT2 p) (piT2 G p) := by
    refine ⟨hprob, ?_⟩
    funext s₂
    unfold stepDist
    calc ∑ s₁, piT2 G p s₁ * transProb G hT2 p s₁ s₂
        = ∑ s₁, piT2 G p s₂ * transProb G hT2 p s₂ s₁ := by
            apply Finset.sum_congr rfl; intro s₁ _; exact hdb s₁ s₂
      _ = piT2 G p s₂ * ∑ s₁, transProb G hT2 p s₂ s₁ := by rw [← Finset.mul_sum]
      _ = piT2 G p s₂ := by rw [hrow_sum s₂, mul_one]
  -- Uniqueness when `0 < p i < 1` follows from `csmaMarkov_stmt`.
  have huniq : (∀ i, 0 < p i ∧ p i < 1) →
      ∀ μ : State V 2 → ℝ, IsStationary (transProb G hT2 p) μ → μ = piT2 G p := by
    intro hp_strict μ hμ
    rcases hcsma.2.2.2 hp_strict with ⟨π₀, _, hπ₀_uniq, _⟩
    have h1 := hπ₀_uniq μ hμ
    have h2 := hπ₀_uniq (piT2 G p) hstat
    exact h1.trans h2.symm
  exact ⟨hZ_pos, hprob, hdb, hstat, huniq⟩

end PcsmaThroughput.Proofs
