import Prelude

namespace PcsmaThroughput.Routine

/-- For any finite type `V`, real vector `p : V → ℝ`, and disjoint subsets `A, B : Finset V`,
    summing the Bernoulli product `∏ i, if tx i then p i else 1 - p i` over all binary vectors
    `tx : V → Bool` that are `true` on `A` and `false` on `B` yields
    `(∏ i ∈ A, p i) * (∏ j ∈ B, (1 - p j))`. -/
theorem sum_bernoulli_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (A B : Finset V) (hAB : Disjoint A B) :
    (∑ tx : V → Bool,
      if (∀ i ∈ A, tx i = true) ∧ (∀ j ∈ B, tx j = false) then
        ∏ i : V, if tx i then p i else 1 - p i
      else 0) =
    (∏ i ∈ A, p i) * (∏ j ∈ B, (1 - p j)) := by
  have hterm : ∀ tx : V → Bool,
      (if (∀ i ∈ A, tx i = true) ∧ (∀ j ∈ B, tx j = false) then
        ∏ i : V, if tx i then p i else 1 - p i
      else 0) =
      ∏ i : V,
        if (i ∈ A → tx i = true) ∧ (i ∈ B → tx i = false) then
          (if tx i then p i else 1 - p i)
        else 0 := by
    intro tx
    by_cases h : (∀ i ∈ A, tx i = true) ∧ (∀ j ∈ B, tx j = false)
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      have hi : (i ∈ A → tx i = true) ∧ (i ∈ B → tx i = false) :=
        ⟨fun hA => h.1 i hA, fun hB => h.2 i hB⟩
      rw [if_pos hi]
    · rw [if_neg h]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      have h' : ∃ i : V, ¬ ((i ∈ A → tx i = true) ∧ (i ∈ B → tx i = false)) := by
        by_contra hall
        push Not at hall
        exact h ⟨fun i hA => (hall i).1 hA, fun j hB => (hall j).2 hB⟩
      rcases h' with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, if_neg hi⟩
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b =>
    if (i ∈ A → b = true) ∧ (i ∈ B → b = false) then
      (if b then p i else 1 - p i)
    else 0)]
  have hfactor : ∀ i : V,
      (∑ b : Bool,
        if (i ∈ A → b = true) ∧ (i ∈ B → b = false) then
          (if b then p i else 1 - p i)
        else 0) =
      (if i ∈ A then p i else 1) * (if i ∈ B then 1 - p i else 1) := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hA : i ∈ A
    · have hB : i ∉ B := Finset.disjoint_left.mp hAB hA
      simp [hA, hB]
    · by_cases hB : i ∈ B
      · simp [hA, hB]
      · simp [hA, hB]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_mem]

/-- The full Bernoulli product probabilities sum to `1` over all `tx : V → Bool`. -/
theorem sum_bernoulli_eq_one {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    (∑ tx : V → Bool, ∏ i : V, if tx i then p i else 1 - p i) = 1 := by
  have h := sum_bernoulli_fixed p ∅ ∅ (Finset.disjoint_empty_left ∅)
  simpa using h

/-- Every full Bernoulli product is nonnegative when `p i ∈ [0, 1]` for all `i`. -/
theorem bernoulli_prod_nonneg {V : Type*} [Fintype V] (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (tx : V → Bool) :
    0 ≤ ∏ i : V, if tx i then p i else 1 - p i := by
  apply Finset.prod_nonneg
  intro i _
  cases tx i
  · simp; linarith [(hp i).2]
  · simp; exact (hp i).1

/-- Marginalization over a subset `X : Finset V`: if `g : (V → Bool) → ℝ` depends only on the
    coordinates in `X`, summing `g(tx) * fullBernoulli(tx)` over all `tx : V → Bool` equals
    summing `g(tx) * (∏ i ∈ X, ...)` over `tx` that are `false` outside `X`. -/
theorem sum_bernoulli_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (X : Finset V) (g : (V → Bool) → ℝ)
    (hg : ∀ tx₁ tx₂, (∀ i ∈ X, tx₁ i = tx₂ i) → g tx₁ = g tx₂) :
    (∑ tx : V → Bool, g tx * ∏ i : V, if tx i then p i else 1 - p i) =
    (∑ tx : V → Bool,
      if (∀ i, tx i = true → i ∈ X) then
        g tx * ∏ i ∈ X, if tx i then p i else 1 - p i
      else 0) := by
  let restrict : (V → Bool) → (V → Bool) := fun tx i => if i ∈ X then tx i else false
  have hrestrict_eq : ∀ tx, ∀ i ∈ X, restrict tx i = tx i := by
    intro tx i hi; simp [restrict, hi]
  have hrestrict_valid : ∀ tx, ∀ i, restrict tx i = true → i ∈ X := by
    intro tx i hi
    by_contra hni
    simp [restrict, hni] at hi
  -- Group the LHS by `restrict tx`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrict) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : ∀ i, v i = true → i ∈ X
  · rw [if_pos hv]
    -- Every `tx` in the fiber agrees with `v` on `X`, so `g tx = g v` and the `X`-product factors out.
    have hfiber : ∀ tx ∈ Finset.univ.filter (fun tx => restrict tx = v),
        g tx * (∏ i : V, if tx i then p i else 1 - p i) =
        (g v * ∏ i ∈ X, if v i then p i else 1 - p i) *
          (∏ i ∈ Xᶜ, if tx i then p i else 1 - p i) := by
      intro tx htx
      have hreq : restrict tx = v := (Finset.mem_filter.mp htx).2
      have hagree : ∀ i ∈ X, tx i = v i := by
        intro i hi
        have := congrFun hreq i
        simpa [restrict, hi] using this
      rw [hg tx v hagree]
      have hsplit : (∏ i : V, if tx i then p i else 1 - p i) =
          (∏ i ∈ X, if tx i then p i else 1 - p i) *
          (∏ i ∈ Xᶜ, if tx i then p i else 1 - p i) := by
        rw [← Finset.prod_mul_prod_compl X]
      rw [hsplit]
      have hXeq : (∏ i ∈ X, if tx i then p i else 1 - p i) =
          ∏ i ∈ X, if v i then p i else 1 - p i := by
        apply Finset.prod_congr rfl
        intro i hi; rw [hagree i hi]
      rw [hXeq, mul_assoc]
    rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
    -- Show the sum of `∏ i ∈ Xᶜ, ...` over the fiber equals `1`.
    let A : Finset V := X.filter (fun i => v i = true)
    let B : Finset V := X.filter (fun i => v i = false)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hA hB
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      rw [h1] at h2; cases h2
    have hsum1 : (∑ tx ∈ Finset.univ.filter (fun tx => restrict tx = v),
        ∏ i ∈ Xᶜ, if tx i then p i else 1 - p i) = 1 := by
      have h1 : (∑ tx ∈ Finset.univ.filter (fun tx => restrict tx = v),
          ∏ i ∈ Xᶜ, if tx i then p i else 1 - p i) =
        ∑ f : (↑Xᶜ → Bool), ∏ i : ↑Xᶜ, if f i then p i.1 else 1 - p i.1 := by
        apply Finset.sum_bij (fun tx _ i => tx i.1)
        · intro _ _; exact Finset.mem_univ _
        · intro tx₁ h₁ tx₂ h₂ heq
          have hr₁ : restrict tx₁ = v := (Finset.mem_filter.mp h₁).2
          have hr₂ : restrict tx₂ = v := (Finset.mem_filter.mp h₂).2
          funext i
          by_cases h : i ∈ X
          · have e₁ := congrFun hr₁ i
            have e₂ := congrFun hr₂ i
            simp only [restrict, h, ↓reduceIte] at e₁ e₂
            exact e₁.trans e₂.symm
          · exact congrFun heq ⟨i, Finset.mem_compl.mpr h⟩
        · intro f _
          refine ⟨fun i => if h : i ∈ X then v i else f ⟨i, Finset.mem_compl.mpr h⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            funext i
            by_cases h : i ∈ X
            · simp [restrict, h]
            · have hvf : v i = false := by
                cases hvi : v i with
                | false => rfl
                | true => exfalso; exact h (hv i hvi)
              simp [restrict, h, hvf]
          · funext ⟨i, hi⟩
            have hni : i ∉ X := Finset.mem_compl.mp hi
            simp [hni]
        · intro tx _
          exact (Finset.prod_coe_sort Xᶜ (fun i => if tx i then p i else 1 - p i)).symm
      rw [h1]
      exact sum_bernoulli_eq_one (fun i : ↑Xᶜ => p i.1)
    rw [hsum1, mul_one]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro tx htx
    exfalso
    have hreq : restrict tx = v := (Finset.mem_filter.mp htx).2
    rw [← hreq] at hv
    exact hv (hrestrict_valid tx)

end PcsmaThroughput.Routine
