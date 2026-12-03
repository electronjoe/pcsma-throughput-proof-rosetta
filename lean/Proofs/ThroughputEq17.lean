import Statements.ThroughputEq17
import Routine.BernoulliSum

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

/-- After node `i` transmits at slot `u`, its counter stays at least `T - d` for `1 ≤ d ≤ T - 1`. -/
private lemma counter_lower_bound_after_tx {Ω V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T)
    (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool)) (ω : Ω) (u : ℕ) (i : V)
    (htx_i : eligible G (randomUpdate S0 tx (fun _ s v => nextState G hT s v) u ω) i ∧
      tx u ω i = true) :
    ∀ d : ℕ, 1 ≤ d → d ≤ T - 1 →
      T - d ≤ (randomUpdate S0 tx (fun _ s v => nextState G hT s v) (u + d) ω i).val := by
  intro d
  induction d with
  | zero => intro h1; omega
  | succ d ih =>
    intro _ hd_le
    cases d with
    | zero =>
      simp only [randomUpdate, nextState, htx_i, and_self, ↓reduceIte]
      omega
    | succ d' =>
      have hprev : T - (d' + 1) ≤
          (randomUpdate S0 tx (fun _ s v => nextState G hT s v) (u + (d' + 1)) ω i).val :=
        ih (by omega) (by omega)
      have heq : u + (d' + 1 + 1) = (u + (d' + 1)) + 1 := by omega
      rw [heq]
      set s_prev := randomUpdate S0 tx (fun _ s v => nextState G hT s v) (u + (d' + 1)) ω
      change T - (d' + 1 + 1) ≤ (nextState G hT s_prev (tx (u + (d' + 1)) ω) i).val
      unfold nextState
      split_ifs
      · dsimp only; omega
      · dsimp only; omega

/-- Helper: index set `{none, some 0, ..., some (u - 1)}` determining `S u`. -/
private def pastIdx (u : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.range u).image some)

private def evalState {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (u : ℕ)
    (vals : ∀ k : pastIdx u, inputType (State V T) (V → Bool) k.1) :
    ∀ k : ℕ, k ≤ u → State V T
  | 0, _ => vals ⟨none, Finset.mem_insert_self none _⟩
  | k + 1, hk =>
      nextState G hT (evalState G hT u vals k (Nat.le_of_succ_le hk))
        (vals ⟨some k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hk))⟩)

private lemma evalState_eq {Ω V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (hT : 0 < T) (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool)) (u : ℕ) (ω : Ω) :
    ∀ k (hk : k ≤ u),
      evalState G hT u (fun i : pastIdx u => inputFamily S0 tx i.1 ω) k hk =
        randomUpdate S0 tx (fun _ s v => nextState G hT s v) k ω
  | 0, _ => rfl
  | k + 1, hk => by
    change nextState G hT
        (evalState G hT u (fun i : pastIdx u => inputFamily S0 tx i.1 ω) k (Nat.le_of_succ_le hk))
        (tx k ω) =
      nextState G hT (randomUpdate S0 tx (fun _ s v => nextState G hT s v) k ω) (tx k ω)
    rw [evalState_eq G hT S0 tx u ω k (Nat.le_of_succ_le hk)]

private lemma indep_state_tx {Ω V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T)
    [MeasurableSpace Ω] (μ : Measure Ω)
    [MeasurableSpace (State V T)] [DiscreteMeasurableSpace (State V T)]
    [MeasurableSpace (V → Bool)] [DiscreteMeasurableSpace (V → Bool)]
    (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool))
    (hS0 : Measurable S0) (htx : ∀ t, Measurable (tx t))
    (hindep : iIndepFun (inputFamily S0 tx) μ) (u : ℕ) :
    IndepFun (randomUpdate S0 tx (fun _ s v => nextState G hT s v) u) (tx u) μ := by
  have hmeas_fam : ∀ k : Option ℕ, Measurable (inputFamily S0 tx k) := by
    intro k; cases k with | none => exact hS0 | some m => exact htx m
  have hdisj : Disjoint (pastIdx u) ({some u} : Finset (Option ℕ)) := by
    rw [Finset.disjoint_singleton_right]
    simp [pastIdx]
  have hindep_fin := hindep.indepFun_finset (pastIdx u) {some u} hdisj hmeas_fam
  let φ : (∀ k : pastIdx u, inputType (State V T) (V → Bool) k.1) → State V T :=
    fun vals => evalState G hT u vals u le_rfl
  let ψ : (∀ j : ({some u} : Finset (Option ℕ)), inputType (State V T) (V → Bool) j.1) → (V → Bool) :=
    fun vals => vals ⟨some u, Finset.mem_singleton_self (some u)⟩
  have hmeas_φ : Measurable φ := by
    have hrec : ∀ k (hk : k ≤ u),
        Measurable (fun vals : (∀ i : pastIdx u, inputType (State V T) (V → Bool) i.1) =>
          evalState G hT u vals k hk) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact measurable_pi_apply (⟨none, Finset.mem_insert_self none _⟩ : pastIdx u)
      | succ k ih =>
        intro hk
        have hpair : Measurable (fun vals : (∀ i : pastIdx u, inputType (State V T) (V → Bool) i.1) =>
            (evalState G hT u vals k (Nat.le_of_succ_le hk),
              vals ⟨some k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hk))⟩)) :=
          (ih (Nat.le_of_succ_le hk)).prodMk
            (measurable_pi_apply
              (⟨some k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hk))⟩ : pastIdx u))
        exact (measurable_of_countable (fun q : State V T × (V → Bool) => nextState G hT q.1 q.2)).comp hpair
    exact hrec u le_rfl
  have hmeas_ψ : Measurable ψ :=
    measurable_pi_apply (⟨some u, Finset.mem_singleton_self (some u)⟩ : ({some u} : Finset (Option ℕ)))
  have hcomp := hindep_fin.comp hmeas_φ hmeas_ψ
  have hL : (φ ∘ fun ω (i : pastIdx u) => inputFamily S0 tx i.1 ω) =
      randomUpdate S0 tx (fun _ s v => nextState G hT s v) u := by
    funext ω
    exact evalState_eq G hT S0 tx u ω u le_rfl
  have hR : (ψ ∘ fun ω (j : ({some u} : Finset (Option ℕ))) => inputFamily S0 tx j.1 ω) = tx u := rfl
  rwa [hL, hR] at hcomp

/-- Proof of Section V Eq. (17) saturation throughput formula. -/
theorem throughputEq17_proof (hCsma : csmaMarkov_stmt) : throughputEq17_stmt := by
  intro V _ _ G _ T hT p hp
  have hcsma := hCsma G hT p hp
  -- (1) Closed-form product formula for `R_i(s) = succProb G p s i`.
  have hsucc_closed : ∀ (s : State V T) (i : V),
      succProb G p s i =
        if eligible G s i then
          p i * ∏ j ∈ (eligibleSet G s).filter (G.Adj i), (1 - p j)
        else 0 := by
    intro s i
    unfold succProb fullTxProb
    by_cases hi : eligible G s i
    · rw [if_pos hi]
      let B : Finset V := (eligibleSet G s).filter (G.Adj i)
      have hdisj : Disjoint ({i} : Finset V) B := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        have hadj : G.Adj i i := (Finset.mem_filter.mp hmem).2
        exact G.loopless.irrefl i hadj
      have hiff : ∀ tx : V → Bool,
          succTx G s tx i ↔ (∀ a ∈ ({i} : Finset V), tx a = true) ∧ (∀ j ∈ B, tx j = false) := by
        intro tx
        unfold succTx
        simp only [Finset.mem_singleton, forall_eq, B, Finset.mem_filter, eligibleSet,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, htxi⟩, hnbr⟩
          refine ⟨htxi, fun j ⟨hj, hij⟩ => ?_⟩
          cases htxj : tx j with
          | false => rfl
          | true => exact False.elim (hnbr j hij ⟨hj, htxj⟩)
        · rintro ⟨htxi, hnbr⟩
          refine ⟨⟨hi, htxi⟩, fun j hij ⟨hj, htxj⟩ => ?_⟩
          have hf := hnbr j ⟨hj, hij⟩
          rw [htxj] at hf; cases hf
      have hsum_eq : (∑ tx : V → Bool, if succTx G s tx i then
            ∏ k : V, if tx k then p k else 1 - p k else 0) =
          ∑ tx : V → Bool,
            if (∀ a ∈ ({i} : Finset V), tx a = true) ∧ (∀ j ∈ B, tx j = false) then
              ∏ k : V, if tx k then p k else 1 - p k
            else 0 := by
        apply Finset.sum_congr rfl
        intro tx _
        simp [hiff tx]
      rw [hsum_eq, Routine.sum_bernoulli_fixed p {i} B hdisj, Finset.prod_singleton]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro tx _
      rw [if_neg]
      intro hsucc
      exact hi hsucc.1.1
  -- (2) Bounds and exact steady-state occupancy identity for any stationary `π`.
  refine ⟨hsucc_closed, ?_⟩
  intro π hπ
  have hR_nonneg : ∀ (s : State V T) (i : V), 0 ≤ succProb G p s i := by
    intro s i
    unfold succProb fullTxProb
    apply Finset.sum_nonneg
    intro tx _
    split_ifs
    · exact Routine.bernoulli_prod_nonneg p hp tx
    · exact le_rfl
  have hR_le_one : ∀ (s : State V T) (i : V), succProb G p s i ≤ 1 := by
    intro s i
    unfold succProb fullTxProb
    calc ∑ tx : V → Bool, (if succTx G s tx i then ∏ k : V, if tx k then p k else 1 - p k else 0)
        ≤ ∑ tx : V → Bool, ∏ k : V, if tx k then p k else 1 - p k := by
            apply Finset.sum_le_sum
            intro tx _
            split_ifs
            · exact le_rfl
            · exact Routine.bernoulli_prod_nonneg p hp tx
      _ = 1 := Routine.sum_bernoulli_eq_one p
  -- Pure algebraic proof that `0 ≤ throughputEq17 G p π i ≤ 1`.
  have hbounds : ∀ i : V, 0 ≤ throughputEq17 G p π i ∧ throughputEq17 G p π i ≤ 1 := by
    intro i
    let R_avg : ℝ := ∑ s : State V T, π s * succProb G p s i
    have hR_avg_nn : 0 ≤ R_avg :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hπ.1.1 s) (hR_nonneg s i)
    refine ⟨mul_nonneg (Nat.cast_nonneg T) hR_avg_nn, ?_⟩
    -- Define the stationary probability `M r` that node `i` has counter `r : Fin T`.
    let M : Fin T → ℝ := fun r => ∑ s : State V T, if s i = r then π s else 0
    have hM_sum : ∑ r : Fin T, M r = 1 := by
      unfold M
      rw [Finset.sum_comm]
      have h1 : ∀ s : State V T, (∑ r : Fin T, if s i = r then π s else 0) = π s := by
        intro s; simp
      simp_rw [h1]
      exact hπ.1.2
    -- `M 0 ≥ R_avg`: `succProb G p s i = 0` whenever `(s i).val ≠ 0`.
    have hM0 : R_avg ≤ M ⟨0, hT⟩ := by
      unfold R_avg M
      apply Finset.sum_le_sum
      intro s _
      by_cases h0 : s i = ⟨0, hT⟩
      · rw [if_pos h0]
        calc π s * succProb G p s i ≤ π s * 1 :=
              mul_le_mul_of_nonneg_left (hR_le_one s i) (hπ.1.1 s)
          _ = π s := mul_one _
      · rw [if_neg h0]
        have hnel : ¬ eligible G s i := by
          intro hel
          exact h0 (Fin.ext hel.1)
        rw [hsucc_closed s i, if_neg hnel, mul_zero]
    -- `M (T - 1) ≥ R_avg` when `T ≥ 2`: every successful tx sends `s' i` to `T - 1`.
    have hM_top : 2 ≤ T → R_avg ≤ M ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by
      intro hT2
      let top : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      have hstat_eq : M top = ∑ s : State V T, π s *
          ∑ s' : State V T, if s' i = top then transProb G hT p s s' else 0 := by
        unfold M
        have hrew : ∀ s' : State V T,
            (if s' i = top then π s' else 0) =
            ∑ s : State V T, π s * (if s' i = top then transProb G hT p s s' else 0) := by
          intro s'
          by_cases h : s' i = top
          · rw [if_pos h]
            simp only [if_pos h]
            exact (congrFun hπ.2 s').symm
          · simp [h]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.mul_sum]
      rw [hstat_eq]
      unfold R_avg
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hπ.1.1 s)
      -- Show `succProb G p s i ≤ ∑ s', if s' i = top then transProb G hT p s s' else 0`.
      have hrhs : (∑ s' : State V T, if s' i = top then transProb G hT p s s' else 0) =
          ∑ tx : V → Bool, if nextState G hT s tx i = top then fullTxProb p tx else 0 := by
        unfold transProb
        have h1 : ∀ s' : State V T,
            (if s' i = top then ∑ tx : V → Bool, if nextState G hT s tx = s' then fullTxProb p tx else 0 else 0) =
            ∑ tx : V → Bool, if s' i = top ∧ nextState G hT s tx = s' then fullTxProb p tx else 0 := by
          intro s'
          by_cases h : s' i = top
          · simp [h]
          · simp [h]
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro tx _
        by_cases h : nextState G hT s tx i = top
        · rw [if_pos h]
          have h2 : ∀ s' : State V T,
              (if s' i = top ∧ nextState G hT s tx = s' then fullTxProb p tx else 0) =
              if nextState G hT s tx = s' then fullTxProb p tx else 0 := by
            intro s'
            by_cases heq : nextState G hT s tx = s'
            · subst heq; simp [h]
            · simp [heq]
          simp_rw [h2]; simp
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro s' _
          rw [if_neg]
          rintro ⟨h1, h2⟩
          rw [← h2] at h1
          exact h h1
      rw [hrhs]
      unfold succProb
      apply Finset.sum_le_sum
      intro tx _
      by_cases hs : succTx G s tx i
      · have htop_eq : nextState G hT s tx i = top := by
          unfold nextState top
          rw [if_pos hs.1]
        rw [if_pos hs, if_pos htop_eq]
      · rw [if_neg hs]
        split_ifs
        · exact Routine.bernoulli_prod_nonneg p hp tx
        · exact le_rfl
    -- Monotonicity `M r ≥ M (r + 1)` for `1 ≤ r` and `r + 1 < T`.
    have hM_mono : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr_lt : r + 1 < T),
        M ⟨r + 1, hr_lt⟩ ≤ M ⟨r, by omega⟩ := by
      intro r hr1 hr_lt
      let rf : Fin T := ⟨r, by omega⟩
      let r1f : Fin T := ⟨r + 1, hr_lt⟩
      have hstat_eq : M rf = ∑ s : State V T, π s *
          ∑ s' : State V T, if s' i = rf then transProb G hT p s s' else 0 := by
        unfold M
        have hrew : ∀ s' : State V T,
            (if s' i = rf then π s' else 0) =
            ∑ s : State V T, π s * (if s' i = rf then transProb G hT p s s' else 0) := by
          intro s'
          by_cases h : s' i = rf
          · rw [if_pos h]; simp only [if_pos h]; exact (congrFun hπ.2 s').symm
          · simp [h]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _; rw [← Finset.mul_sum]
      rw [hstat_eq]
      unfold M
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s i = r1f
      · rw [if_pos hs]
        -- When `s i = r + 1 ≥ 2`, `i` is ineligible so `nextState s tx i = r` for ALL `tx`.
        have hdet : ∀ tx : V → Bool, nextState G hT s tx i = rf := by
          intro tx
          have hval : (s i).val = r + 1 := by
            have := congrArg Fin.val hs
            simpa [r1f] using this
          have hnel : ¬ eligible G s i := by
            intro hel
            have h0 := hel.1
            omega
          unfold nextState rf
          rw [if_neg (fun h => hnel h.1)]
          apply Fin.ext
          change (s i).val - 1 = r
          omega
        have hprob1 : (∑ s' : State V T, if s' i = rf then transProb G hT p s s' else 0) = 1 := by
          have hall : ∀ s' : State V T,
              (if s' i = rf then transProb G hT p s s' else 0) = transProb G hT p s s' := by
            intro s'
            by_cases h : s' i = rf
            · rw [if_pos h]
            · rw [if_neg h]
              symm
              unfold transProb
              apply Finset.sum_eq_zero
              intro tx _
              rw [if_neg]
              intro heq
              apply h
              rw [← heq]
              exact hdet tx
          simp_rw [hall]
          exact hcsma.2.1 s
        rw [hprob1, mul_one]
      · rw [if_neg hs]
        apply mul_nonneg (hπ.1.1 s)
        apply Finset.sum_nonneg
        intro s' _
        split_ifs
        · exact hcsma.1 s s'
        · exact le_rfl
    -- Deduce `R_avg ≤ M r` for EVERY `r : Fin T`!
    have hM_ge : ∀ r : Fin T, R_avg ≤ M r := by
      intro ⟨r, hr⟩
      by_cases hr0 : r = 0
      · subst hr0; exact hM0
      · have hT2 : 2 ≤ T := by omega
        -- Induction downward from `T - 1` to `r` (`1 ≤ r ≤ T - 1`).
        have hdown : ∀ k : ℕ, k ≤ T - 1 - 1 →
            R_avg ≤ M ⟨T - 1 - k, by omega⟩ := by
          intro k
          induction k with
          | zero =>
            intro _
            simpa using hM_top hT2
          | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hstep := hM_mono (T - 1 - (k + 1)) (by omega) (by omega)
            have heq : (⟨T - 1 - (k + 1) + 1, by omega⟩ : Fin T) = ⟨T - 1 - k, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [heq] at hstep
            exact hprev.trans hstep
        have hk : T - 1 - r ≤ T - 1 - 1 := by omega
        have hres := hdown (T - 1 - r) hk
        have heq : (⟨T - 1 - (T - 1 - r), by omega⟩ : Fin T) = ⟨r, hr⟩ := by
          apply Fin.ext; dsimp only; omega
        rwa [heq] at hres
    -- Sum `R_avg ≤ M r` over all `r : Fin T` to obtain `T * R_avg ≤ 1`.
    unfold throughputEq17
    calc (T : ℝ) * R_avg
        = ∑ _r : Fin T, R_avg := by simp
      _ ≤ ∑ r : Fin T, M r := Finset.sum_le_sum fun r _ => hM_ge r
      _ = 1 := hM_sum
  -- (3) Disjointness and exact occupancy probability for stationary trajectories.
  refine ⟨hbounds, ?_⟩
  intro Ω _ μ _ _ _ _ _ S0 tx hS0 htx hindep hS0_law htx_law
  dsimp only
  intro t ht i
  let S := randomUpdate S0 tx (fun _ s v => nextState G hT s v)
  -- Disjointness of `T` initiation windows ending at `t`.
  have hdisj_win : ∀ ω (k₁ k₂ : Fin T),
      succTx G (S (t - k₁.val) ω) (tx (t - k₁.val) ω) i →
      succTx G (S (t - k₂.val) ω) (tx (t - k₂.val) ω) i →
      k₁ = k₂ := by
    intro ω k₁ k₂ h1 h2
    by_contra hne
    have hne_val : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    wlog hlt : k₂.val < k₁.val generalizing k₁ k₂
    · exact this k₂ k₁ h2 h1 (Ne.symm hne) (Ne.symm hne_val) (by omega)
    let u₁ := t - k₁.val
    let d := k₁.val - k₂.val
    have hd1 : 1 ≤ d := by omega
    have hd_le : d ≤ T - 1 := by have := k₁.isLt; omega
    have hu2 : t - k₂.val = u₁ + d := by have := k₁.isLt; omega
    have hlb := counter_lower_bound_after_tx G hT S0 tx ω u₁ i h1.1 d hd1 hd_le
    rw [← hu2] at hlb
    have hzero : (S (t - k₂.val) ω i).val = 0 := h2.1.1.1
    dsimp only [S] at hzero
    omega
  -- Prove by induction on `u` that `S u` has stationary law `π`.
  have hS_law : ∀ u (s : State V T), (μ {ω | S u ω = s}).toReal = π s := by
    intro u
    induction u with
    | zero => exact hS0_law
    | succ u ih =>
      intro s'
      have hmeas_S : ∀ k, Measurable (S k) := by
        intro k
        induction k with
        | zero => exact hS0
        | succ k ihk =>
          exact (measurable_of_countable (fun q : State V T × (V → Bool) => nextState G hT q.1 q.2)).comp
            (ihk.prodMk (htx k))
      -- Decompose `{S (u + 1) = s'}` by `S u = s` and `tx u = v`.
      have hunion : {ω | S (u + 1) ω = s'} =
          ⋃ s ∈ (Finset.univ : Finset (State V T)),
            ⋃ v ∈ Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s'),
              ({ω | S u ω = s} ∩ {ω | tx u ω = v}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_univ,
          Finset.mem_filter, true_and, exists_prop]
        constructor
        · intro h; exact ⟨S u ω, tx u ω, h, rfl, rfl⟩
        · rintro ⟨s, v, heq, hs, hv⟩
          change nextState G hT (S u ω) (tx u ω) = s'
          rwa [hs, hv]
      have hind := indep_state_tx G hT μ S0 tx hS0 htx hindep u
      have hdisj_s : Set.PairwiseDisjoint ((Finset.univ : Finset (State V T)) : Set (State V T))
          (fun s => ⋃ v ∈ Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s'),
            ({ω | S u ω = s} ∩ {ω | tx u ω = v})) := by
        intro s₁ _ s₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        rcases h1 with ⟨_, _, hs1, _⟩
        rcases h2 with ⟨_, _, hs2, _⟩
        exact hne (hs1.symm.trans hs2)
      have hmeas_inner : ∀ s ∈ (Finset.univ : Finset (State V T)),
          MeasurableSet (⋃ v ∈ Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s'),
            ({ω | S u ω = s} ∩ {ω | tx u ω = v})) := by
        intro s _
        apply Finset.measurableSet_biUnion
        intro v _
        exact ((hmeas_S u) (show MeasurableSet ({s} : Set (State V T)) from MeasurableSet.of_discrete)).inter
          ((htx u) (show MeasurableSet ({v} : Set (V → Bool)) from MeasurableSet.of_discrete))
      rw [hunion, measure_biUnion_finset hdisj_s hmeas_inner,
        ENNReal.toReal_sum (fun s _ => measure_ne_top μ _)]
      have hterm : ∀ s : State V T,
          (μ (⋃ v ∈ Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s'),
            ({ω | S u ω = s} ∩ {ω | tx u ω = v}))).toReal =
          π s * transProb G hT p s s' := by
        intro s
        have hdisj_v : Set.PairwiseDisjoint
            ((Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s') : Finset (V → Bool)) : Set (V → Bool))
            (fun v => {ω | S u ω = s} ∩ {ω | tx u ω = v}) := by
          intro v₁ _ v₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2
          exact hne (h1.2.symm.trans h2.2)
        have hmeas_v : ∀ v ∈ Finset.univ.filter (fun v : V → Bool => nextState G hT s v = s'),
            MeasurableSet ({ω | S u ω = s} ∩ {ω | tx u ω = v}) :=
          fun v _ => ((hmeas_S u) (show MeasurableSet ({s} : Set (State V T)) from MeasurableSet.of_discrete)).inter
            ((htx u) (show MeasurableSet ({v} : Set (V → Bool)) from MeasurableSet.of_discrete))
        rw [measure_biUnion_finset hdisj_v hmeas_v,
          ENNReal.toReal_sum (fun v _ => measure_ne_top μ _)]
        have hprod : ∀ v : V → Bool,
            (μ ({ω | S u ω = s} ∩ {ω | tx u ω = v})).toReal = π s * fullTxProb p v := by
          intro v
          have hmul : μ ({ω | S u ω = s} ∩ {ω | tx u ω = v}) =
              μ {ω | S u ω = s} * μ {ω | tx u ω = v} := by
            have := hind.measure_inter_preimage_eq_mul ({s} : Set (State V T)) ({v} : Set (V → Bool))
              MeasurableSet.of_discrete MeasurableSet.of_discrete
            simpa [Set.preimage] using this
          rw [hmul, ENNReal.toReal_mul, ih s, htx_law u v]
        simp_rw [hprod]
        rw [← Finset.mul_sum]
        congr 1
        unfold transProb
        rw [Finset.sum_filter]
      simp_rw [hterm]
      exact congrFun hπ.2 s'
  -- Single-slot probability of initiating a successful transmission at any slot `u`.
  have hslot_prob : ∀ u : ℕ,
      (μ {ω | succTx G (S u ω) (tx u ω) i}).toReal = ∑ s : State V T, π s * succProb G p s i := by
    intro u
    have hmeas_S : ∀ k, Measurable (S k) := by
      intro k
      induction k with
      | zero => exact hS0
      | succ k ihk =>
        exact (measurable_of_countable (fun q : State V T × (V → Bool) => nextState G hT q.1 q.2)).comp
          (ihk.prodMk (htx k))
    have hind := indep_state_tx G hT μ S0 tx hS0 htx hindep u
    have hunion : {ω | succTx G (S u ω) (tx u ω) i} =
        ⋃ s ∈ (Finset.univ : Finset (State V T)),
          ⋃ v ∈ Finset.univ.filter (fun v : V → Bool => succTx G s v i),
            ({ω | S u ω = s} ∩ {ω | tx u ω = v}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_univ,
        Finset.mem_filter, true_and, exists_prop]
      constructor
      · intro h; exact ⟨S u ω, tx u ω, h, rfl, rfl⟩
      · rintro ⟨s, v, hsuc, hs, hv⟩; rwa [hs, hv]
    have hdisj_s : Set.PairwiseDisjoint ((Finset.univ : Finset (State V T)) : Set (State V T))
        (fun s => ⋃ v ∈ Finset.univ.filter (fun v : V → Bool => succTx G s v i),
          ({ω | S u ω = s} ∩ {ω | tx u ω = v})) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with ⟨_, _, hs1, _⟩
      rcases h2 with ⟨_, _, hs2, _⟩
      exact hne (hs1.symm.trans hs2)
    have hmeas_inner : ∀ s ∈ (Finset.univ : Finset (State V T)),
        MeasurableSet (⋃ v ∈ Finset.univ.filter (fun v : V → Bool => succTx G s v i),
          ({ω | S u ω = s} ∩ {ω | tx u ω = v})) := by
      intro s _
      apply Finset.measurableSet_biUnion
      intro v _
      exact ((hmeas_S u) (show MeasurableSet ({s} : Set (State V T)) from MeasurableSet.of_discrete)).inter
        ((htx u) (show MeasurableSet ({v} : Set (V → Bool)) from MeasurableSet.of_discrete))
    rw [hunion, measure_biUnion_finset hdisj_s hmeas_inner,
      ENNReal.toReal_sum (fun s _ => measure_ne_top μ _)]
    apply Finset.sum_congr rfl
    intro s _
    have hdisj_v : Set.PairwiseDisjoint
        ((Finset.univ.filter (fun v : V → Bool => succTx G s v i) : Finset (V → Bool)) : Set (V → Bool))
        (fun v => {ω | S u ω = s} ∩ {ω | tx u ω = v}) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hmeas_v : ∀ v ∈ Finset.univ.filter (fun v : V → Bool => succTx G s v i),
        MeasurableSet ({ω | S u ω = s} ∩ {ω | tx u ω = v}) :=
      fun v _ => ((hmeas_S u) (show MeasurableSet ({s} : Set (State V T)) from MeasurableSet.of_discrete)).inter
        ((htx u) (show MeasurableSet ({v} : Set (V → Bool)) from MeasurableSet.of_discrete))
    rw [measure_biUnion_finset hdisj_v hmeas_v,
      ENNReal.toReal_sum (fun v _ => measure_ne_top μ _)]
    have hprod : ∀ v : V → Bool,
        (μ ({ω | S u ω = s} ∩ {ω | tx u ω = v})).toReal = π s * fullTxProb p v := by
      intro v
      have hmul : μ ({ω | S u ω = s} ∩ {ω | tx u ω = v}) =
          μ {ω | S u ω = s} * μ {ω | tx u ω = v} := by
        have := hind.measure_inter_preimage_eq_mul ({s} : Set (State V T)) ({v} : Set (V → Bool))
          MeasurableSet.of_discrete MeasurableSet.of_discrete
        simpa [Set.preimage] using this
      rw [hmul, ENNReal.toReal_mul, hS_law u s, htx_law u v]
    simp_rw [hprod]
    rw [← Finset.mul_sum]
    congr 1
    unfold succProb
    rw [Finset.sum_filter]
  -- Combine disjointness over `k : Fin T` with `hslot_prob`.
  refine ⟨hdisj_win, ?_⟩
  have hmeas_S : ∀ k, Measurable (S k) := by
    intro k
    induction k with
    | zero => exact hS0
    | succ k ihk =>
      exact (measurable_of_countable (fun q : State V T × (V → Bool) => nextState G hT q.1 q.2)).comp
        (ihk.prodMk (htx k))
  have hunion_k : {ω | ∃ k : Fin T, succTx G (S (t - k.val) ω) (tx (t - k.val) ω) i} =
      ⋃ k ∈ (Finset.univ : Finset (Fin T)), {ω | succTx G (S (t - k.val) ω) (tx (t - k.val) ω) i} := by
    ext ω; simp
  have hdisj_k : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin T)) : Set (Fin T))
      (fun k => {ω | succTx G (S (t - k.val) ω) (tx (t - k.val) ω) i}) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (hdisj_win ω k₁ k₂ h1 h2)
  have hmeas_k : ∀ k ∈ (Finset.univ : Finset (Fin T)),
      MeasurableSet {ω | succTx G (S (t - k.val) ω) (tx (t - k.val) ω) i} := by
    intro k _
    have hpair : Measurable (fun ω => (S (t - k.val) ω, tx (t - k.val) ω)) :=
      (hmeas_S (t - k.val)).prodMk (htx (t - k.val))
    exact hpair (show MeasurableSet {q : State V T × (V → Bool) | succTx G q.1 q.2 i} from
      MeasurableSet.of_discrete)
  rw [hunion_k, measure_biUnion_finset hdisj_k hmeas_k,
    ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
  simp_rw [hslot_prob]
  unfold throughputEq17
  simp

end PcsmaThroughput.Proofs
