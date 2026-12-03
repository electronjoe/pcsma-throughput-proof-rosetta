import Statements

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput.Examples

open PcsmaThroughput

/-- Any family of random variables on a Dirac probability space `(Unit, Measure.dirac ())`
    is mutually independent (`iIndepFun`). -/
private lemma iIndepFun_dirac {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i, Unit → β i) :
    iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, f i () ∈ sets i
  · have h1 : (⋂ i ∈ S, f i ⁻¹' sets i) = Set.univ := by
      ext u; cases u
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall
    rw [h1, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
    symm
    apply Finset.prod_eq_one
    intro i hi
    have h2 : f i ⁻¹' sets i = Set.univ := by
      ext u; cases u
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall i hi
    rw [h2, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
    rfl
  · push Not at hall
    rcases hall with ⟨i₀, hi₀, hni₀⟩
    have h1 : (⋂ i ∈ S, f i ⁻¹' sets i) = ∅ := by
      ext u; cases u
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; exact hni₀ (h i₀ hi₀)
    rw [h1, measure_empty]
    symm
    apply Finset.prod_eq_zero hi₀
    have h2 : f i₀ ⁻¹' sets i₀ = ∅ := by
      ext u; cases u; simp [hni₀]
    rw [h2, measure_empty]

/-- Helper: concrete 3-node state `(0, 0, 0)` for `T = 1`. -/
private def state3T1 : State (Fin 3) 1 := fun _ => ⟨0, by decide⟩

/-- Helper: concrete 3-node transmission vector `(true, false, false)`. -/
private def tx0Only : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

private lemma fullTxProb_p100 (v : Fin 3 → Bool) :
    fullTxProb (mkProb3 1 0 0) v = if v = tx0Only then 1 else 0 := by
  unfold fullTxProb
  rw [Fin.prod_univ_three]
  by_cases hv : v = tx0Only
  · subst hv; simp [tx0Only, mkProb3]
  · rw [if_neg hv]
    have hne : v 0 ≠ true ∨ v 1 ≠ false ∨ v 2 ≠ false := by
      by_contra h
      push Not at h
      apply hv
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rcases hne with h0 | h1 | h2
    · have hf : v 0 = false := by cases h : v 0 <;> simp_all
      simp [hf, mkProb3]
    · have ht : v 1 = true := by cases h : v 1 <;> simp_all
      simp [ht, mkProb3]
    · have ht : v 2 = true := by cases h : v 2 <;> simp_all
      simp [ht, mkProb3]

private lemma isStationary_path3_T1 :
    IsStationary (transProb pathGraph3 (by decide : 0 < 1) (mkProb3 1 0 0)) (fun _ => 1) := by
  have hunique : ∀ s : State (Fin 3) 1, s = state3T1 := by
    intro s; funext i; exact Fin.eq_zero (s i)
  have hsum_single : ∀ f : State (Fin 3) 1 → ℝ, (∑ s : State (Fin 3) 1, f s) = f state3T1 := by
    intro f
    have huniv : (Finset.univ : Finset (State (Fin 3) 1)) = {state3T1} := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hunique s
    rw [huniv, Finset.sum_singleton]
  refine ⟨⟨fun _ => by norm_num, ?_⟩, ?_⟩
  · rw [hsum_single]
  · funext s'
    unfold stepDist
    rw [hsum_single, one_mul]
    unfold transProb
    have hall : ∀ tx : Fin 3 → Bool, nextState pathGraph3 (by decide : 0 < 1) state3T1 tx = s' :=
      fun tx => (hunique _).trans (hunique s').symm
    simp only [hall, ↓reduceIte, fullTxProb_p100]
    simp

/-- Helper: stationary distribution for the 2-node edge graph (`Fin 2`, `0 - 1`) with `T = 2`
    and `p = (1/2, 1/2)`. -/
private def edgeGraph2 : SimpleGraph (Fin 2) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance instDecidableAdjEdgeGraph2 : DecidableRel edgeGraph2.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j))

private def mkState2 (a₀ a₁ : Fin 2) : State (Fin 2) 2
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ tx : Fin 2 → Bool, f tx) =
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => true) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun ⟨b0, b1⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1
      invFun := fun tx => (tx 0, tx 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun tx => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private lemma sum_state2 (f : State (Fin 2) 2 → ℝ) :
    (∑ s : State (Fin 2) 2, f s) =
      f (mkState2 0 0) + f (mkState2 0 1) + f (mkState2 1 0) + f (mkState2 1 1) := by
  let e : (Fin 2 × Fin 2) ≃ State (Fin 2) 2 :=
    { toFun := fun ⟨a0, a1⟩ => mkState2 a0 a1
      invFun := fun s => (s 0, s 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk]
  ring

private noncomputable def piEdge2Half (s : State (Fin 2) 2) : ℝ :=
  match s 0, s 1 with
  | 0, 0 => 4 / 7
  | 0, 1 => 1 / 7
  | 1, 0 => 1 / 7
  | 1, 1 => 1 / 7

private lemma nextState_edge2 (a0 a1 : Fin 2) (b0 b1 : Bool) :
    nextState edgeGraph2 (by decide : 0 < 2) (mkState2 a0 a1)
      (fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1) =
    match a0, a1 with
    | 0, 0 => mkState2 (if b0 then 1 else 0) (if b1 then 1 else 0)
    | _, _ => mkState2 0 0 := by
  fin_cases a0 <;> fin_cases a1 <;> cases b0 <;> cases b1 <;>
    (funext i; fin_cases i <;> decide)

private lemma isStationary_edge2_half :
    IsStationary (transProb edgeGraph2 (by decide : 0 < 2) (fun _ : Fin 2 => (1 / 2 : ℝ))) piEdge2Half := by
  have heq_iff : ∀ x y : State (Fin 2) 2, x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    intro x y
    exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => by funext i; fin_cases i <;> assumption⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s
    have : s = mkState2 (s 0) (s 1) := by funext i; fin_cases i <;> rfl
    rw [this]; generalize s 0 = a0, s 1 = a1
    fin_cases a0 <;> fin_cases a1 <;> norm_num [piEdge2Half, mkState2]
  · rw [sum_state2]; norm_num [piEdge2Half, mkState2]
  · funext s'
    have : s' = mkState2 (s' 0) (s' 1) := by funext i; fin_cases i <;> rfl
    rw [this]; generalize s' 0 = b0, s' 1 = b1
    fin_cases b0 <;> fin_cases b1 <;>
      (unfold stepDist; rw [sum_state2];
       unfold transProb fullTxProb;
       simp_rw [sum_fin2_bool];
       simp only [nextState_edge2, Fin.prod_univ_two, heq_iff, mkState2, piEdge2Half];
       norm_num)

/-- Non-degenerate witness for `lemma1_stmt` on `S = Fin 2`, `U = Bool`. -/
theorem witness_lemma1 :
    ∃ (Ω S U : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : MeasurableSpace S) (_ : MeasurableSpace U)
      (X0 : Ω → S) (U_seq : ℕ → Ω → U) (h : ℕ → S → U → S)
      (n : ℕ) (x : Fin (n + 1) → S) (_ : S),
      IsProbabilityMeasure μ ∧
      Countable S ∧
      DiscreteMeasurableSpace S ∧
      Countable U ∧
      DiscreteMeasurableSpace U ∧
      Measurable X0 ∧
      (∀ m, Measurable (U_seq m)) ∧
      iIndepFun (inputFamily X0 U_seq) μ ∧
      μ (historyEvent (randomUpdate X0 U_seq h) n x) ≠ 0 := by
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSpace (Fin 2) := ⊤
  let _ : MeasurableSpace Bool := ⊤
  refine ⟨Unit, Fin 2, Bool, ⊤, Measure.dirac (), ⊤, ⊤,
    fun _ => 0, fun _ _ => true, fun _ s b => if b then 1 - s else s,
    0, fun _ => 0, 1,
    inferInstance, inferInstance, ⟨fun _ => trivial⟩, inferInstance, ⟨fun _ => trivial⟩,
    measurable_const, fun _ => measurable_const, iIndepFun_dirac _, ?_⟩
  have hset : historyEvent (randomUpdate (fun _ : Unit => (0 : Fin 2)) (fun _ _ => true)
      (fun _ s b => if b then 1 - s else s)) 0 (fun _ => 0) = Set.univ := by
    ext u; cases u; simp [historyEvent, randomUpdate]
  rw [hset, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
  exact one_ne_zero

/-- Non-degenerate witness for `csmaMarkov_stmt` on `pathGraph3` (`Fin 3`) and `edgeGraph2` (`Fin 2`). -/
theorem witness_csmaMarkov :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (s s' : State V T),
      0 < T ∧ ∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (s : State V T),
      0 < T ∧ ∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : MeasurableSpace (State V T)) (_ : MeasurableSpace (V → Bool))
      (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool))
      (n : ℕ) (x : Fin (n + 1) → State V T) (y : State V T),
      0 < T ∧ (∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧
      IsProbabilityMeasure μ ∧
      DiscreteMeasurableSpace (State V T) ∧
      DiscreteMeasurableSpace (V → Bool) ∧
      Measurable S0 ∧ (∀ t, Measurable (tx t)) ∧
      iIndepFun (inputFamily S0 tx) μ ∧
      ∀ t v, (μ {ω | tx t ω = v}).toReal = fullTxProb p v) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (hT : 0 < T) (p : V → ℝ) (π' : State V T → ℝ),
      (∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧
      (∀ i : V, 0 < p i ∧ p i < 1) ∧
      IsStationary (transProb G hT p) π') ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (μ0 : State V T → ℝ) (ε : ℝ) (N k : ℕ),
      0 < T ∧ (∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i : V, 0 < p i ∧ p i < 1) ∧
      IsProbDist μ0 ∧ 0 < ε ∧ N ≤ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), mkState3 0 0 0, mkState3 0 0 1,
      by decide, fun i => by fin_cases i <;> norm_num [mkProb3]⟩
  · exact ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), mkState3 0 0 0,
      by decide, fun i => by fin_cases i <;> norm_num [mkProb3]⟩
  · let _ : MeasurableSpace Unit := ⊤
    let _ : MeasurableSpace (State (Fin 3) 1) := ⊤
    let _ : MeasurableSpace (Fin 3 → Bool) := ⊤
    refine ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 1,
      mkProb3 1 0 0, Unit, ⊤, Measure.dirac (), ⊤, ⊤,
      fun _ => state3T1, fun _ _ => tx0Only, 0, fun _ => state3T1, state3T1,
      by decide, fun i => by fin_cases i <;> norm_num [mkProb3],
      inferInstance, ⟨fun _ => trivial⟩, ⟨fun _ => trivial⟩,
      measurable_const, fun _ => measurable_const, iIndepFun_dirac _, ?_⟩
    intro t v
    rw [fullTxProb_p100 v]
    by_cases hv : v = tx0Only
    · subst hv
      have hset : {ω : Unit | tx0Only = tx0Only} = Set.univ := by ext u; simp
      rw [if_pos rfl, hset, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
      simp
    · have hset : {ω : Unit | tx0Only = v} = ∅ := by
        ext u; simp [Ne.symm hv]
      rw [if_neg hv, hset, measure_empty]
      simp
  · exact ⟨Fin 2, inferInstance, inferInstance, edgeGraph2, inferInstance, 2, by decide,
      fun _ => 1 / 2, piEdge2Half,
      fun _ => by norm_num, fun _ => by norm_num, isStationary_edge2_half⟩
  · exact ⟨Fin 2, inferInstance, inferInstance, edgeGraph2, inferInstance, 2,
      fun _ => 1 / 2, piEdge2Half, 1 / 10, 0, 1,
      by decide, fun _ => by norm_num, fun _ => by norm_num,
      isStationary_edge2_half.1, by norm_num, by decide⟩

/-- Non-degenerate witness for `theorem1_stmt` on `edgeGraph2` (`Fin 2`) with `p = (1/2, 1/2)`. -/
theorem witness_theorem1 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : V → ℝ) (μ : State V 2 → ℝ),
      (∀ i : V, 0 ≤ p i ∧ p i ≤ 1) ∧
      (∀ i : V, 0 < p i ∧ p i < 1) ∧
      IsStationary (transProb G (by decide : 0 < 2) p) μ :=
  ⟨Fin 2, inferInstance, inferInstance, edgeGraph2, inferInstance,
    fun _ => 1 / 2, piEdge2Half,
    fun _ => by norm_num, fun _ => by norm_num, isStationary_edge2_half⟩

/-- Non-degenerate witness for `throughputEq17_stmt` on `pathGraph3` (`Fin 3`). -/
theorem witness_throughputEq17 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (s : State V T) (i : V),
      0 < T ∧ ∀ j : V, 0 ≤ p j ∧ p j ≤ 1) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (hT : 0 < T) (p : V → ℝ) (π : State V T → ℝ) (i : V),
      (∀ j : V, 0 ≤ p j ∧ p j ≤ 1) ∧ IsStationary (transProb G hT p) π) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (hT : 0 < T) (p : V → ℝ) (π : State V T → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : MeasurableSpace (State V T)) (_ : MeasurableSpace (V → Bool))
      (S0 : Ω → State V T) (tx : ℕ → Ω → (V → Bool))
      (t : ℕ) (i : V) (ω : Ω) (k₁ k₂ : Fin T),
      (∀ j : V, 0 ≤ p j ∧ p j ≤ 1) ∧
      IsStationary (transProb G hT p) π ∧
      IsProbabilityMeasure μ ∧
      DiscreteMeasurableSpace (State V T) ∧
      DiscreteMeasurableSpace (V → Bool) ∧
      Measurable S0 ∧ (∀ u, Measurable (tx u)) ∧
      iIndepFun (inputFamily S0 tx) μ ∧
      (∀ s, (μ {ω' | S0 ω' = s}).toReal = π s) ∧
      (∀ u v, (μ {ω' | tx u ω' = v}).toReal = fullTxProb p v) ∧
      T - 1 ≤ t ∧
      succTx G (randomUpdate S0 tx (fun _ s v => nextState G hT s v) (t - k₁.val) ω) (tx (t - k₁.val) ω) i ∧
      succTx G (randomUpdate S0 tx (fun _ s v => nextState G hT s v) (t - k₂.val) ω) (tx (t - k₂.val) ω) i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), mkState3 0 0 0, 0,
      by decide, fun j => by fin_cases j <;> norm_num [mkProb3]⟩
  · exact ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 1, by decide,
      mkProb3 1 0 0, fun _ => 1, 0,
      fun j => by fin_cases j <;> norm_num [mkProb3], isStationary_path3_T1⟩
  · let _ : MeasurableSpace Unit := ⊤
    let _ : MeasurableSpace (State (Fin 3) 1) := ⊤
    let _ : MeasurableSpace (Fin 3 → Bool) := ⊤
    refine ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 1, by decide,
      mkProb3 1 0 0, fun _ => 1, Unit, ⊤, Measure.dirac (), ⊤, ⊤,
      fun _ => state3T1, fun _ _ => tx0Only, 0, 0, (), ⟨0, by decide⟩, ⟨0, by decide⟩,
      fun j => by fin_cases j <;> norm_num [mkProb3], isStationary_path3_T1,
      inferInstance, ⟨fun _ => trivial⟩, ⟨fun _ => trivial⟩,
      measurable_const, fun _ => measurable_const, iIndepFun_dirac _, ?_, ?_, by decide, ?_, ?_⟩
    · intro s
      have hs : state3T1 = s := by funext j; exact (Fin.eq_zero (s j)).symm
      have hset : {ω' : Unit | state3T1 = s} = Set.univ := by ext u; simp [hs]
      rw [hset, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
      simp
    · intro u v
      rw [fullTxProb_p100 v]
      by_cases hv : v = tx0Only
      · subst hv
        have hset : {ω' : Unit | tx0Only = tx0Only} = Set.univ := by ext u; simp
        rw [if_pos rfl, hset, Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_univ]
        simp
      · have hset : {ω' : Unit | tx0Only = v} = ∅ := by ext u; simp [Ne.symm hv]
        rw [if_neg hv, hset, measure_empty]
        simp
    · refine ⟨⟨⟨rfl, fun j _ => rfl⟩, rfl⟩, fun j hij ⟨_, htxj⟩ => ?_⟩
      fin_cases j <;> simp [pathGraph3, tx0Only] at hij htxj
    · refine ⟨⟨⟨rfl, fun j _ => rfl⟩, rfl⟩, fun j hij ⟨_, htxj⟩ => ?_⟩
      fin_cases j <;> simp [pathGraph3, tx0Only] at hij htxj

/-- Non-degenerate witness for `algorithm1_stmt` on `pathGraph3` (`Fin 3`) with `T = 2`. -/
theorem witness_algorithm1 :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (π : State V T → ℝ) (s s' : State V T), 0 < T) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (π : State V T → ℝ) (s : State V T) (i : V), 0 < T) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (T : ℕ) (p : V → ℝ) (π : State V T → ℝ) (i : V), 0 < T) :=
  ⟨⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), piT2 pathGraph3 (mkProb3 (1 / 2) (1 / 2) (1 / 2)),
      mkState3 0 0 0, mkState3 0 0 1, by decide⟩,
   ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), piT2 pathGraph3 (mkProb3 (1 / 2) (1 / 2) (1 / 2)),
      mkState3 0 0 0, 0, by decide⟩,
   ⟨Fin 3, inferInstance, inferInstance, pathGraph3, inferInstance, 2,
      mkProb3 (1 / 2) (1 / 2) (1 / 2), piT2 pathGraph3 (mkProb3 (1 / 2) (1 / 2) (1 / 2)),
      0, by decide⟩⟩

/-- Non-degenerate witness for `example3Node_stmt` at `(p₀, p₁, p₂) = (1/2, 1/3, 1/4)`. -/
theorem witness_example3Node :
    ∃ (p₀ p₁ p₂ : ℝ) (_ _ : State (Fin 3) 2),
      (0 ≤ p₀ ∧ p₀ ≤ 1) ∧ (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) :=
  ⟨1 / 2, 1 / 3, 1 / 4, mkState3 0 0 0, mkState3 1 0 1,
    by norm_num, by norm_num, by norm_num⟩

end PcsmaThroughput.Examples
