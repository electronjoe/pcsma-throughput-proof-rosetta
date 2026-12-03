import Prelude

namespace PcsmaThroughput.Routine

/-- One-step pushforward of a real vector `μ` by a kernel `P` on a finite type `α`. -/
def stepK {α : Type*} [Fintype α] (P : α → α → ℝ) (μ : α → ℝ) : α → ℝ :=
  fun s' => ∑ s, μ s * P s s'

/-- `k`-step pushforward of `μ` by `P`. -/
def iterK {α : Type*} [Fintype α] (P : α → α → ℝ) : ℕ → (α → ℝ) → (α → ℝ)
  | 0, μ => μ
  | k + 1, μ => stepK P (iterK P k μ)

/-- `ℓ¹` distance between two vectors on a finite type `α`. -/
def l1Dist {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ :=
  ∑ s, |μ s - ν s|

lemma stepK_sub {α : Type*} [Fintype α] (P : α → α → ℝ) (μ ν : α → ℝ) (s' : α) :
    stepK P μ s' - stepK P ν s' = ∑ s, (μ s - ν s) * P s s' := by
  simp only [stepK, ← Finset.sum_sub_distrib, sub_mul]

lemma stepK_nonneg {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') {μ : α → ℝ} (hμ : ∀ s, 0 ≤ μ s) (s' : α) :
    0 ≤ stepK P μ s' :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (hP_nonneg s s')

lemma stepK_sum {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_sum : ∀ s, ∑ s', P s s' = 1) (μ : α → ℝ) :
    ∑ s', stepK P μ s' = ∑ s, μ s := by
  simp only [stepK]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, hP_sum s, mul_one]

lemma iterK_nonneg {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') {μ : α → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    ∀ k s, 0 ≤ iterK P k μ s
  | 0, s => hμ s
  | k + 1, s => stepK_nonneg P hP_nonneg (iterK_nonneg P hP_nonneg hμ k) s

lemma iterK_sum {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_sum : ∀ s, ∑ s', P s s' = 1) (μ : α → ℝ) :
    ∀ k, ∑ s, iterK P k μ s = ∑ s, μ s
  | 0 => rfl
  | k + 1 => by rw [iterK, stepK_sum P hP_sum, iterK_sum P hP_sum μ k]

lemma iterK_add {α : Type*} [Fintype α] (P : α → α → ℝ) (k₁ k₂ : ℕ) (μ : α → ℝ) :
    iterK P (k₁ + k₂) μ = iterK P k₂ (iterK P k₁ μ) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [← Nat.add_assoc, iterK, iterK, ih]

lemma iterK_fixed {α : Type*} [Fintype α] (P : α → α → ℝ) {π : α → ℝ}
    (hπ : stepK P π = π) : ∀ k, iterK P k π = π
  | 0 => rfl
  | k + 1 => by rw [iterK, iterK_fixed P hπ k, hπ]

/-- `k`-step transition kernel `P^k(s, s') := (iterK P k (Pi.single s 1)) s'`. -/
def iterKernel {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ) (k : ℕ) (s s' : α) : ℝ :=
  iterK P k (Pi.single s 1) s'

lemma stepK_linear {α : Type*} [Fintype α] (P : α → α → ℝ) (μ : α → ℝ) (c : ℝ) :
    stepK P (fun s => c * μ s) = fun s' => c * stepK P μ s' := by
  funext s'
  simp only [stepK, Finset.mul_sum, mul_assoc]

lemma stepK_add {α : Type*} [Fintype α] (P : α → α → ℝ) (μ ν : α → ℝ) :
    stepK P (fun s => μ s + ν s) = fun s' => stepK P μ s' + stepK P ν s' := by
  funext s'
  simp only [stepK, add_mul, Finset.sum_add_distrib]

lemma iterK_eq_sum_kernel {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ) :
    ∀ k (μ : α → ℝ) (s' : α), iterK P k μ s' = ∑ s, μ s * iterKernel P k s s'
  | 0, μ, s' => by
    simp [iterK, iterKernel, Pi.single_apply]
  | k + 1, μ, s' => by
    simp only [iterK, stepK, iterKernel]
    calc ∑ u, iterK P k μ u * P u s'
        = ∑ u, (∑ s, μ s * iterKernel P k s u) * P u s' := by
            apply Finset.sum_congr rfl
            intro u _
            rw [iterK_eq_sum_kernel P k μ u]
      _ = ∑ s, μ s * ∑ u, iterKernel P k s u * P u s' := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s _
            rw [← Finset.mul_sum]

lemma iterKernel_nonneg {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (k : ℕ) (s s' : α) :
    0 ≤ iterKernel P k s s' := by
  apply iterK_nonneg P hP_nonneg
  intro u
  by_cases h : u = s
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma iterKernel_sum {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_sum : ∀ s, ∑ s', P s s' = 1) (k : ℕ) (s : α) :
    ∑ s', iterKernel P k s s' = 1 := by
  unfold iterKernel
  rw [iterK_sum P hP_sum]
  simp [Pi.single_apply]

/-- One-step non-expansiveness of a row-stochastic kernel in `ℓ¹`. -/
lemma l1Dist_stepK_le {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (μ ν : α → ℝ) :
    l1Dist (stepK P μ) (stepK P ν) ≤ l1Dist μ ν := by
  unfold l1Dist
  calc ∑ s', |stepK P μ s' - stepK P ν s'|
      = ∑ s', |∑ s, (μ s - ν s) * P s s'| := by
          apply Finset.sum_congr rfl; intro s' _; rw [stepK_sub]
    _ ≤ ∑ s', ∑ s, |(μ s - ν s) * P s s'| :=
          Finset.sum_le_sum fun s' _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, ∑ s', |μ s - ν s| * P s s' := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro s' _
          rw [abs_mul, abs_of_nonneg (hP_nonneg s s')]
    _ = ∑ s, |μ s - ν s| := by
          apply Finset.sum_congr rfl
          intro s _
          rw [← Finset.mul_sum, hP_sum s, mul_one]

lemma l1Dist_iterK_le {α : Type*} [Fintype α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1) :
    ∀ k (μ ν : α → ℝ), l1Dist (iterK P k μ) (iterK P k ν) ≤ l1Dist μ ν
  | 0, _, _ => le_rfl
  | k + 1, μ, ν =>
    (l1Dist_stepK_le P hP_nonneg hP_sum _ _).trans (l1Dist_iterK_le P hP_nonneg hP_sum k μ ν)

/-- `m`-step Doeblin `ℓ¹` contraction: if `P^m(s, s₀) ≥ ε` for all `s`, then for any two
    vectors `μ, ν` with equal total mass (`∑ μ = ∑ ν`),
    `l1Dist (iterK P m μ) (iterK P m ν) ≤ (1 - ε) * l1Dist μ ν`. -/
lemma l1Dist_doeblin_contraction {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (m : ℕ) (s₀ : α) (ε : ℝ) (hDoeblin : ∀ s, ε ≤ iterKernel P m s s₀)
    {μ ν : α → ℝ} (hsum : ∑ s, μ s = ∑ s, ν s) :
    l1Dist (iterK P m μ) (iterK P m ν) ≤ (1 - ε) * l1Dist μ ν := by
  let R : α → α → ℝ := fun s s' => iterKernel P m s s' - if s' = s₀ then ε else 0
  have hR_nonneg : ∀ s s', 0 ≤ R s s' := by
    intro s s'
    dsimp only [R]
    by_cases h : s' = s₀
    · subst h; simp; exact hDoeblin s
    · simp [h]; exact iterKernel_nonneg P hP_nonneg m s s'
  have hR_sum : ∀ s, ∑ s', R s s' = 1 - ε := by
    intro s
    dsimp only [R]
    rw [Finset.sum_sub_distrib, iterKernel_sum P hP_sum m s]
    simp
  have hdiff : ∀ s', iterK P m μ s' - iterK P m ν s' = ∑ s, (μ s - ν s) * R s s' := by
    intro s'
    rw [iterK_eq_sum_kernel P m μ s', iterK_eq_sum_kernel P m ν s', ← Finset.sum_sub_distrib]
    have h0 : ∑ s, (μ s - ν s) * (if s' = s₀ then ε else 0) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, sub_self, zero_mul]
    calc ∑ s, (μ s * iterKernel P m s s' - ν s * iterKernel P m s s')
        = ∑ s, (μ s - ν s) * iterKernel P m s s' := by
            apply Finset.sum_congr rfl; intro s _; ring
      _ = ∑ s, (μ s - ν s) * iterKernel P m s s' -
          ∑ s, (μ s - ν s) * (if s' = s₀ then ε else 0) := by rw [h0, sub_zero]
      _ = ∑ s, (μ s - ν s) * R s s' := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro s _; dsimp only [R]; ring
  unfold l1Dist
  calc ∑ s', |iterK P m μ s' - iterK P m ν s'|
      = ∑ s', |∑ s, (μ s - ν s) * R s s'| := by
          apply Finset.sum_congr rfl; intro s' _; rw [hdiff]
    _ ≤ ∑ s', ∑ s, |(μ s - ν s) * R s s'| :=
          Finset.sum_le_sum fun s' _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, ∑ s', |μ s - ν s| * R s s' := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro s' _
          rw [abs_mul, abs_of_nonneg (hR_nonneg s s')]
    _ = ∑ s, |μ s - ν s| * (1 - ε) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [← Finset.mul_sum, hR_sum s]
    _ = (1 - ε) * ∑ s, |μ s - ν s| := by
          rw [← Finset.sum_mul, mul_comm]

/-- Iterated geometric `ℓ¹` contraction after `q * m` steps. -/
lemma l1Dist_doeblin_pow {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (m : ℕ) (s₀ : α) (ε : ℝ) (hε_le : ε ≤ 1) (hDoeblin : ∀ s, ε ≤ iterKernel P m s s₀)
    {μ ν : α → ℝ} (hsum : ∑ s, μ s = ∑ s, ν s) :
    ∀ q : ℕ, l1Dist (iterK P (q * m) μ) (iterK P (q * m) ν) ≤ (1 - ε) ^ q * l1Dist μ ν
  | 0 => by simp [iterK]
  | q + 1 => by
    have hsum_q : ∑ s, iterK P (q * m) μ s = ∑ s, iterK P (q * m) ν s := by
      rw [iterK_sum P hP_sum, iterK_sum P hP_sum, hsum]
    have hstep : l1Dist (iterK P ((q + 1) * m) μ) (iterK P ((q + 1) * m) ν) ≤
        (1 - ε) * l1Dist (iterK P (q * m) μ) (iterK P (q * m) ν) := by
      rw [Nat.add_mul, Nat.one_mul, iterK_add, iterK_add]
      exact l1Dist_doeblin_contraction P hP_nonneg hP_sum m s₀ ε hDoeblin hsum_q
    have hih := l1Dist_doeblin_pow P hP_nonneg hP_sum m s₀ ε hε_le hDoeblin hsum q
    have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε_le
    calc l1Dist (iterK P ((q + 1) * m) μ) (iterK P ((q + 1) * m) ν)
        ≤ (1 - ε) * ((1 - ε) ^ q * l1Dist μ ν) :=
          hstep.trans (mul_le_mul_of_nonneg_left hih h1m)
      _ = (1 - ε) ^ (q + 1) * l1Dist μ ν := by rw [pow_succ']; ring

/-- General `k`-step contraction bound: `l1Dist (iterK P k μ) (iterK P k ν) ≤ (1 - ε)^(k / m) * l1Dist μ ν`. -/
lemma l1Dist_doeblin_general {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (m : ℕ) (_hm : 0 < m) (s₀ : α) (ε : ℝ) (hε_le : ε ≤ 1)
    (hDoeblin : ∀ s, ε ≤ iterKernel P m s s₀)
    {μ ν : α → ℝ} (hsum : ∑ s, μ s = ∑ s, ν s) (k : ℕ) :
    l1Dist (iterK P k μ) (iterK P k ν) ≤ (1 - ε) ^ (k / m) * l1Dist μ ν := by
  have hk : k = (k / m) * m + k % m := by
    have := Nat.div_add_mod k m
    linarith
  conv_lhs => rw [hk, iterK_add, iterK_add]
  exact (l1Dist_iterK_le P hP_nonneg hP_sum (k % m) _ _).trans
    (l1Dist_doeblin_pow P hP_nonneg hP_sum m s₀ ε hε_le hDoeblin hsum (k / m))

lemma l1Dist_prob_le_two {α : Type*} [Fintype α] {μ ν : α → ℝ}
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s, μ s = 1)
    (hν_nn : ∀ s, 0 ≤ ν s) (hν_sum : ∑ s, ν s = 1) :
    l1Dist μ ν ≤ 2 := by
  unfold l1Dist
  calc ∑ s, |μ s - ν s|
      ≤ ∑ s, (|μ s| + |ν s|) := Finset.sum_le_sum fun s _ => abs_sub _ _
    _ = ∑ s, (μ s + ν s) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [abs_of_nonneg (hμ_nn s), abs_of_nonneg (hν_nn s)]
    _ = 2 := by rw [Finset.sum_add_distrib, hμ_sum, hν_sum]; norm_num

/-- Doeblin's ergodic theorem on a finite state space: if `P` is row-stochastic and there exist
    `m > 0`, `s₀ : α`, and `ε > 0` with `P^m(s, s₀) ≥ ε` for all `s`, then `P` has a unique
    stationary distribution `π` and every initial distribution converges to `π` in `ℓ¹`. -/
theorem doeblin_ergodic {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (m : ℕ) (hm : 0 < m) (s₀ : α) (ε : ℝ) (hε_pos : 0 < ε)
    (hDoeblin : ∀ s, ε ≤ iterKernel P m s s₀) :
    ∃ π : α → ℝ,
      ((∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ stepK P π = π) ∧
      (∀ π' : α → ℝ, (∀ s, 0 ≤ π' s) → ∑ s, π' s = 1 → stepK P π' = π' → π' = π) ∧
      (∀ μ₀ : α → ℝ, (∀ s, 0 ≤ μ₀ s) → ∑ s, μ₀ s = 1 →
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → l1Dist (iterK P k μ₀) π < δ) := by
  have hε_le : ε ≤ 1 := by
    have h1 := hDoeblin s₀
    have h2 : iterKernel P m s₀ s₀ ≤ ∑ s', iterKernel P m s₀ s' :=
      Finset.single_le_sum (fun s' _ => iterKernel_nonneg P hP_nonneg m s₀ s') (Finset.mem_univ s₀)
    rw [iterKernel_sum P hP_sum m s₀] at h2
    exact h1.trans h2
  have hq_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε_le
  have hq_lt : 1 - ε < 1 := sub_lt_self 1 hε_pos
  -- Start from the point mass at `s₀`.
  let δ₀ : α → ℝ := Pi.single s₀ 1
  have hδ₀_nn : ∀ s, 0 ≤ δ₀ s := by
    intro s; by_cases h : s = s₀ <;> simp [δ₀, h]
  have hδ₀_sum : ∑ s, δ₀ s = 1 := by simp [δ₀, Pi.single_apply]
  -- Helper: `(1 - ε)^n → 0`, so for any `r > 0` there is `Q` with `2 * (1 - ε)^Q < r`.
  have hpow_small : ∀ r : ℝ, 0 < r → ∃ Q : ℕ, 2 * (1 - ε) ^ Q < r := by
    intro r hr
    have htend : Filter.Tendsto (fun q : ℕ => (1 - ε) ^ q) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have hball := (Metric.tendsto_atTop.mp htend) (r / 2) (by linarith)
    rcases hball with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have h1 := hQ Q le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn Q)] at h1
    linarith
  -- Show each coordinate `k ↦ iterK P k δ₀ s` is a Cauchy sequence in `ℝ`.
  have hcauchy : ∀ s : α, CauchySeq (fun k => iterK P k δ₀ s) := by
    intro s
    rw [Metric.cauchySeq_iff]
    intro r hr
    rcases hpow_small r hr with ⟨Q, hQ⟩
    refine ⟨Q * m, ?_⟩
    intro a ha b hb
    rw [Real.dist_eq]
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm]; exact this b hb a ha (le_of_not_ge hab)
    have hdiff_le : |iterK P a δ₀ s - iterK P b δ₀ s| ≤
        l1Dist (iterK P a δ₀) (iterK P b δ₀) :=
      Finset.single_le_sum (f := fun u => |iterK P a δ₀ u - iterK P b δ₀ u|)
        (fun u _ => abs_nonneg _) (Finset.mem_univ s)
    have hcontract : l1Dist (iterK P a δ₀) (iterK P b δ₀) ≤ 2 * (1 - ε) ^ (a / m) := by
      have hrewrite : iterK P b δ₀ = iterK P a (iterK P (b - a) δ₀) := by
        have hba' : b = (b - a) + a := by omega
        conv_lhs => rw [hba']
        rw [iterK_add]
      rw [hrewrite]
      have hsum_ba : ∑ u, δ₀ u = ∑ u, iterK P (b - a) δ₀ u := by
        rw [iterK_sum P hP_sum]
      have h1 := l1Dist_doeblin_general P hP_nonneg hP_sum m hm s₀ ε hε_le hDoeblin hsum_ba a
      have h2 := l1Dist_prob_le_two hδ₀_nn hδ₀_sum
        (iterK_nonneg P hP_nonneg hδ₀_nn (b - a))
        (by rw [iterK_sum P hP_sum, hδ₀_sum])
      have h3 : (1 - ε) ^ (a / m) * l1Dist δ₀ (iterK P (b - a) δ₀) ≤
          (1 - ε) ^ (a / m) * 2 :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hq_nn _)
      linarith
    have hQle : Q ≤ a / m := (Nat.le_div_iff_mul_le hm).mpr ha
    have hpow_le : (1 - ε) ^ (a / m) ≤ (1 - ε) ^ Q :=
      pow_le_pow_of_le_one hq_nn (le_of_lt hq_lt) hQle
    linarith
  -- Extract coordinate-wise limits `π s`.
  have hex_lim : ∀ s : α, ∃ l : ℝ, Filter.Tendsto (fun k => iterK P k δ₀ s) Filter.atTop (nhds l) :=
    fun s => cauchySeq_tendsto_of_complete (hcauchy s)
  choose π hπ_lim using hex_lim
  -- `π` is nonnegative.
  have hπ_nn : ∀ s, 0 ≤ π s := by
    intro s
    exact ge_of_tendsto' (hπ_lim s) fun k => iterK_nonneg P hP_nonneg hδ₀_nn k s
  -- `∑ s, π s = 1`.
  have hπ_sum : ∑ s, π s = 1 := by
    have hsum_tend : Filter.Tendsto (fun k => ∑ s, iterK P k δ₀ s) Filter.atTop (nhds (∑ s, π s)) :=
      tendsto_finsetSum Finset.univ fun s _ => hπ_lim s
    have hconst : (fun k => ∑ s, iterK P k δ₀ s) = fun _ => (1 : ℝ) := by
      funext k; rw [iterK_sum P hP_sum, hδ₀_sum]
    rw [hconst] at hsum_tend
    exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
  -- `stepK P π = π`.
  have hπ_stat : stepK P π = π := by
    funext s'
    have hlhs : Filter.Tendsto (fun k => stepK P (iterK P k δ₀) s') Filter.atTop (nhds (stepK P π s')) := by
      unfold stepK
      exact tendsto_finsetSum Finset.univ fun s _ => (hπ_lim s).mul_const (P s s')
    have hrhs : Filter.Tendsto (fun k => iterK P (k + 1) δ₀ s') Filter.atTop (nhds (π s')) :=
      (hπ_lim s').comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlhs hrhs
  -- Convergence of any initial distribution `μ₀` to `π` in `ℓ¹`.
  have hconv : ∀ μ₀ : α → ℝ, (∀ s, 0 ≤ μ₀ s) → ∑ s, μ₀ s = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → l1Dist (iterK P k μ₀) π < δ := by
    intro μ₀ hμ₀_nn hμ₀_sum δ hδ
    rcases hpow_small δ hδ with ⟨Q, hQ⟩
    refine ⟨Q * m, ?_⟩
    intro k hk
    have hsum_eq : ∑ s, μ₀ s = ∑ s, π s := by rw [hμ₀_sum, hπ_sum]
    have hfixed : iterK P k π = π := iterK_fixed P hπ_stat k
    have h1 := l1Dist_doeblin_general P hP_nonneg hP_sum m hm s₀ ε hε_le hDoeblin hsum_eq k
    rw [hfixed] at h1
    have h2 := l1Dist_prob_le_two hμ₀_nn hμ₀_sum hπ_nn hπ_sum
    have hQle : Q ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr hk
    have hpow_le : (1 - ε) ^ (k / m) ≤ (1 - ε) ^ Q :=
      pow_le_pow_of_le_one hq_nn (le_of_lt hq_lt) hQle
    have h3 : (1 - ε) ^ (k / m) * l1Dist μ₀ π ≤ (1 - ε) ^ (k / m) * 2 :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg hq_nn _)
    linarith
  -- Uniqueness of stationary distribution.
  have huniq : ∀ π' : α → ℝ, (∀ s, 0 ≤ π' s) → ∑ s, π' s = 1 → stepK P π' = π' → π' = π := by
    intro π' hπ'_nn hπ'_sum hπ'_stat
    have hl1_zero : l1Dist π' π = 0 := by
      have hnn : 0 ≤ l1Dist π' π := Finset.sum_nonneg fun s _ => abs_nonneg _
      by_contra hne
      have hpos : 0 < l1Dist π' π := lt_of_le_of_ne hnn (Ne.symm hne)
      rcases hconv π' hπ'_nn hπ'_sum (l1Dist π' π) hpos with ⟨N, hN⟩
      have hlt := hN N le_rfl
      rw [iterK_fixed P hπ'_stat N] at hlt
      exact lt_irrefl _ hlt
    funext s
    have hzero : |π' s - π s| = 0 := by
      have hle : |π' s - π s| ≤ l1Dist π' π :=
        Finset.single_le_sum (f := fun u => |π' u - π u|)
          (fun u _ => abs_nonneg _) (Finset.mem_univ s)
      linarith [abs_nonneg (π' s - π s)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  exact ⟨π, ⟨hπ_nn, hπ_sum, hπ_stat⟩, huniq, hconv⟩

end PcsmaThroughput.Routine
