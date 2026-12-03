import Statements.CsmaMarkov
import Routine.BernoulliSum
import Routine.Doeblin

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

/-- Silent one-step decrement: no node transmits (`tx = fun _ => false`). -/
private def silentStep {V : Type*} {T : ℕ} (_hT : 0 < T) (s : State V T) : State V T :=
  fun i => ⟨(s i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩

private lemma nextState_all_false {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ} (hT : 0 < T) (s : State V T) :
    nextState G hT s (fun _ => false) = silentStep hT s := by
  funext i
  simp [nextState, silentStep]

/-- Iterated silent step: after `k` silent slots, each counter is `(s i).val - k`. -/
private def silentIter {V : Type*} {T : ℕ} (hT : 0 < T) : ℕ → State V T → State V T
  | 0, s => s
  | k + 1, s => silentStep hT (silentIter hT k s)

private lemma silentIter_val {V : Type*} {T : ℕ} (hT : 0 < T) (s : State V T) (i : V) :
    ∀ k, (silentIter hT k s i).val = (s i).val - k
  | 0 => rfl
  | k + 1 => by
    simp only [silentIter, silentStep]
    rw [silentIter_val hT s i k, Nat.sub_sub]

private lemma silentIter_T_eq_zero {V : Type*} {T : ℕ} (hT : 0 < T) (s : State V T) :
    silentIter hT T s = zeroState hT := by
  funext i
  apply Fin.ext
  rw [silentIter_val hT s i T]
  have hlt : (s i).val < T := (s i).isLt
  simp [zeroState]

private lemma iterDist_eq_iterK {α : Type*} [Fintype α] (P : α → α → ℝ) :
    ∀ k (μ : α → ℝ), iterDist P k μ = Routine.iterK P k μ
  | 0, _ => rfl
  | k + 1, μ => by
    rw [iterDist, Routine.iterK, iterDist_eq_iterK P k μ]
    rfl

/-- Proof of Section V CSMA Markov chain property, row-stochasticity, and Doeblin convergence. -/
theorem csmaMarkov_proof (hLemma1 : lemma1_stmt) : csmaMarkov_stmt := by
  intro V _ _ G _ T hT p hp
  -- (1) Nonnegativity of `transProb`.
  have hP_nonneg : ∀ s s' : State V T, 0 ≤ transProb G hT p s s' := by
    intro s s'
    unfold transProb fullTxProb
    apply Finset.sum_nonneg
    intro tx _
    split_ifs
    · exact Routine.bernoulli_prod_nonneg p hp tx
    · exact le_rfl
  -- (2) Row-stochasticity of `transProb`.
  have hP_sum : ∀ s : State V T, ∑ s', transProb G hT p s s' = 1 := by
    intro s
    unfold transProb fullTxProb
    rw [Finset.sum_comm]
    have hinner : ∀ tx : V → Bool,
        (∑ s' : State V T, if nextState G hT s tx = s' then
          ∏ i : V, if tx i then p i else 1 - p i else 0) =
        ∏ i : V, if tx i then p i else 1 - p i := by
      intro tx
      simp
    simp_rw [hinner]
    exact Routine.sum_bernoulli_eq_one p
  -- (3) Markov property from Lemma 1 with transition kernel `transProb`.
  have hmarkov :
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
            transProb G hT p (x (Fin.last n)) y * (μ (historyEvent S n x)).toReal := by
    intro Ω _ μ _ _ _ _ _ S0 tx hS0 htx hindep hlaw
    dsimp only
    intro n x y
    dsimp only [lemma1_stmt] at hLemma1
    have hl := (hLemma1 μ S0 tx (fun _ s v => nextState G hT s v) hS0 htx hindep n x y).1
    have htoReal := congrArg ENNReal.toReal hl
    rw [ENNReal.toReal_mul] at htoReal
    rw [htoReal]
    congr 1
    -- Express `μ {ω | nextState G hT s (tx n ω) = y}` as the finite sum over matching `v`.
    let s := x (Fin.last n)
    let F : Finset (V → Bool) := Finset.univ.filter (fun v => nextState G hT s v = y)
    have hunion : {ω | nextState G hT s (tx n ω) = y} = ⋃ v ∈ F, {ω | tx n ω = v} := by
      ext ω
      simp [F]
    have hdisj : Set.PairwiseDisjoint (F : Set (V → Bool)) (fun v => {ω | tx n ω = v}) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hmeas_v : ∀ v ∈ F, MeasurableSet {ω | tx n ω = v} :=
      fun v _ => (htx n) (show MeasurableSet ({v} : Set (V → Bool)) from MeasurableSet.of_discrete)
    rw [hunion, measure_biUnion_finset hdisj hmeas_v]
    rw [ENNReal.toReal_sum (fun v _ => measure_ne_top μ _)]
    unfold transProb
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    exact hlaw n v
  -- (4) Existence, uniqueness, and `ℓ¹` convergence via Doeblin's theorem when `0 < p i < 1`.
  have hergodic :
      (∀ i, 0 < p i ∧ p i < 1) →
      ∃ π : State V T → ℝ,
        IsStationary (transProb G hT p) π ∧
        (∀ π', IsStationary (transProb G hT p) π' → π' = π) ∧
        (∀ μ0 : State V T → ℝ, IsProbDist μ0 →
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
            ∑ s : State V T, |iterDist (transProb G hT p) k μ0 s - π s| < ε) := by
    intro hp_strict
    let P := transProb G hT p
    let c : ℝ := ∏ i : V, (1 - p i)
    have hc_pos : 0 < c :=
      Finset.prod_pos fun i _ => sub_pos.mpr (hp_strict i).2
    have hstep_silent : ∀ u : State V T, c ≤ P u (silentStep hT u) := by
      intro u
      unfold P transProb fullTxProb
      have hterm : (if nextState G hT u (fun _ => false) = silentStep hT u then
            ∏ i : V, if (fun _ : V => false) i then p i else 1 - p i else 0) ≤
          ∑ tx : V → Bool,
            if nextState G hT u tx = silentStep hT u then
              ∏ i : V, if tx i then p i else 1 - p i
            else 0 :=
        Finset.single_le_sum
          (f := fun tx : V → Bool =>
            if nextState G hT u tx = silentStep hT u then
              ∏ i : V, if tx i then p i else 1 - p i
            else 0)
          (fun tx _ => by
            split_ifs
            · exact Routine.bernoulli_prod_nonneg p hp tx
            · exact le_rfl)
          (Finset.mem_univ (fun _ : V => false))
      rw [if_pos (nextState_all_false G hT u)] at hterm
      simpa [c] using hterm
    have hiter_silent : ∀ k (s : State V T), c ^ k ≤ Routine.iterKernel P k s (silentIter hT k s) := by
      intro k
      induction k with
      | zero =>
        intro s
        simp [Routine.iterKernel, Routine.iterK, silentIter]
      | succ k ih =>
        intro s
        rw [Routine.iterKernel, Routine.iterK, Routine.stepK]
        have h1 : Routine.iterKernel P k s (silentIter hT k s) *
              P (silentIter hT k s) (silentIter hT (k + 1) s) ≤
            ∑ u, Routine.iterK P k (Pi.single s 1) u * P u (silentIter hT (k + 1) s) :=
          Finset.single_le_sum
            (f := fun u => Routine.iterKernel P k s u * P u (silentIter hT (k + 1) s))
            (fun u _ => mul_nonneg (Routine.iterKernel_nonneg P hP_nonneg k s u) (hP_nonneg u _))
            (Finset.mem_univ (silentIter hT k s))
        have h2 : c ^ k * c ≤
            Routine.iterKernel P k s (silentIter hT k s) *
              P (silentIter hT k s) (silentStep hT (silentIter hT k s)) :=
          mul_le_mul (ih s) (hstep_silent (silentIter hT k s))
            (le_of_lt hc_pos)
            (Routine.iterKernel_nonneg P hP_nonneg k s _)
        rw [pow_succ]
        exact h2.trans h1
    have hDoeblin : ∀ s : State V T, c ^ T ≤ Routine.iterKernel P T s (zeroState hT) := by
      intro s
      have h := hiter_silent T s
      rwa [silentIter_T_eq_zero hT s] at h
    rcases Routine.doeblin_ergodic P hP_nonneg hP_sum T hT (zeroState hT) (c ^ T)
      (pow_pos hc_pos T) hDoeblin with ⟨π, ⟨hπ_nn, hπ_sum, hπ_stat⟩, huniq, hconv⟩
    refine ⟨π, ⟨⟨hπ_nn, hπ_sum⟩, hπ_stat⟩, ?_, ?_⟩
    · intro π' hπ'
      exact huniq π' hπ'.1.1 hπ'.1.2 hπ'.2
    · intro μ0 hμ0 ε hε
      rcases hconv μ0 hμ0.1 hμ0.2 ε hε with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      rw [iterDist_eq_iterK P k μ0]
      exact hN k hk
  exact ⟨hP_nonneg, hP_sum, hmarkov, hergodic⟩

end PcsmaThroughput.Proofs
