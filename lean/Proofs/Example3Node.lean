import Statements.Example3Node
import Statements.ThroughputEq17
import Routine.BernoulliSum

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

/-- Helper to enumerate all 8 functions `Fin 3 → Bool`. -/
private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ tx : Fin 3 → Bool, f tx) =
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true) +
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true  | ⟨2, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true  | ⟨2, _⟩ => true) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => false | ⟨2, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => false | ⟨2, _⟩ => true) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => true  | ⟨2, _⟩ => false) +
      f (fun i => match i with | ⟨0, _⟩ => true  | ⟨1, _⟩ => true  | ⟨2, _⟩ => true) := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun tx => (tx 0, tx 1, tx 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun tx => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- Helper to enumerate all 8 states `State (Fin 3) 2`. -/
private lemma sum_state3 (f : State (Fin 3) 2 → ℝ) :
    (∑ s : State (Fin 3) 2, f s) =
      f (mkState3 0 0 0) + f (mkState3 0 0 1) + f (mkState3 0 1 0) + f (mkState3 0 1 1) +
      f (mkState3 1 0 0) + f (mkState3 1 0 1) + f (mkState3 1 1 0) + f (mkState3 1 1 1) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ State (Fin 3) 2 :=
    { toFun := fun ⟨a0, a1, a2⟩ => mkState3 a0 a1 a2
      invFun := fun s => (s 0, s 1, s 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun s => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk]
  ring

private lemma state3_eq_mk (s : State (Fin 3) 2) : s = mkState3 (s 0) (s 1) (s 2) := by
  funext i; fin_cases i <;> rfl

/-- Explicit next-state evaluation on `pathGraph3` for `T = 2`. -/
private lemma nextState_path3 (a0 a1 a2 : Fin 2) (b0 b1 b2 : Bool) :
    nextState pathGraph3 (by decide : 0 < 2) (mkState3 a0 a1 a2)
      (fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2) =
    match a0, a1, a2 with
    | 0, 0, 0 => mkState3 (if b0 then 1 else 0) (if b1 then 1 else 0) (if b2 then 1 else 0)
    | 0, 0, 1 => mkState3 (if b0 then 1 else 0) 0 0
    | 1, 0, 0 => mkState3 0 0 (if b2 then 1 else 0)
    | _, _, _ => mkState3 0 0 0 := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    cases b0 <;> cases b1 <;> cases b2 <;>
    (funext i; fin_cases i <;> decide)

/-- Helper: `mkState3` equality reduces to componentwise equality. -/
private lemma mkState3_eq_iff (a0 a1 a2 b0 b1 b2 : Fin 2) :
    mkState3 a0 a1 a2 = mkState3 b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Helper to evaluate `transProb` for a single row of `pathGraph3`. -/
private lemma transProb_path3_row (p₀ p₁ p₂ : ℝ) (a0 a1 a2 : Fin 2) (s' : State (Fin 3) 2) :
    transProb pathGraph3 (by decide : 0 < 2) (mkProb3 p₀ p₁ p₂) (mkState3 a0 a1 a2) s' =
      printedTransMat3 p₀ p₁ p₂ (mkState3 a0 a1 a2) s' := by
  have hrow_all0 : ∀ (x y : State (Fin 3) 2),
      (∀ tx, nextState pathGraph3 (by decide : 0 < 2) x tx = mkState3 0 0 0) →
      transProb pathGraph3 (by decide : 0 < 2) (mkProb3 p₀ p₁ p₂) x y =
        if mkState3 0 0 0 = y then 1 else 0 := by
    intro x y hall
    unfold transProb fullTxProb
    simp_rw [hall]
    by_cases h : mkState3 0 0 0 = y
    · rw [if_pos h]; simp only [if_pos h]; exact Routine.sum_bernoulli_eq_one _
    · rw [if_neg h]; simp [h]
  have hnext_eq : ∀ (x : State (Fin 3) 2) (tx : Fin 3 → Bool),
      nextState pathGraph3 (by decide : 0 < 2) x tx =
        nextState pathGraph3 (by decide : 0 < 2) (mkState3 (x 0) (x 1) (x 2))
          (fun i => match i with | ⟨0, _⟩ => tx 0 | ⟨1, _⟩ => tx 1 | ⟨2, _⟩ => tx 2) := by
    intro x tx
    have hx : x = mkState3 (x 0) (x 1) (x 2) := state3_eq_mk x
    have htx : tx = fun i => match i with | ⟨0, _⟩ => tx 0 | ⟨1, _⟩ => tx 1 | ⟨2, _⟩ => tx 2 := by
      funext i; fin_cases i <;> rfl
    conv_lhs => rw [hx, htx]
  rw [state3_eq_mk s']
  generalize s' 0 = c0, s' 1 = c1, s' 2 = c2
  -- Case split cleanly on `(a0, a1, a2) ∈ Fin 2 × Fin 2 × Fin 2`.
  have ha0 : a0 = 0 ∨ a0 = 1 := by fin_cases a0 <;> simp
  have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
  have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
  have hc0 : c0 = 0 ∨ c0 = 1 := by fin_cases c0 <;> simp
  have hc1 : c1 = 0 ∨ c1 = 1 := by fin_cases c1 <;> simp
  have hc2 : c2 = 0 ∨ c2 = 1 := by fin_cases c2 <;> simp
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
  · -- Row (0, 0, 0): `nextState` is bijective in `tx`.
    let tx_of : State (Fin 3) 2 → (Fin 3 → Bool) := fun y i => decide ((y i).val = 1)
    have hbij : ∀ (y : State (Fin 3) 2) (tx : Fin 3 → Bool),
        nextState pathGraph3 (by decide : 0 < 2) (mkState3 0 0 0) tx = y ↔ tx = tx_of y := by
      intro y tx
      rw [hnext_eq, nextState_path3]
      constructor
      · intro h
        have h0 : (if tx 0 = true then (1 : Fin 2) else 0) = y 0 := congrFun h 0
        have h1 : (if tx 1 = true then (1 : Fin 2) else 0) = y 1 := congrFun h 1
        have h2 : (if tx 2 = true then (1 : Fin 2) else 0) = y 2 := congrFun h 2
        funext i
        fin_cases i
        · cases htx : tx 0 <;> simp [tx_of, htx] at h0 ⊢ <;> rw [← h0] <;> decide
        · cases htx : tx 1 <;> simp [tx_of, htx] at h1 ⊢ <;> rw [← h1] <;> decide
        · cases htx : tx 2 <;> simp [tx_of, htx] at h2 ⊢ <;> rw [← h2] <;> decide
      · intro h; subst h
        funext i
        have hstep : ∀ a : Fin 2, (if decide (a.val = 1) = true then (1 : Fin 2) else 0) = a := by
          intro a; fin_cases a <;> decide
        fin_cases i
        · exact hstep (y 0)
        · exact hstep (y 1)
        · exact hstep (y 2)
    unfold transProb
    simp_rw [hbij (mkState3 c0 c1 c2)]
    rw [Finset.sum_ite_eq' Finset.univ (tx_of (mkState3 c0 c1 c2)) (fun tx => fullTxProb (mkProb3 p₀ p₁ p₂) tx)]
    rw [if_pos (Finset.mem_univ _)]
    unfold fullTxProb
    rw [Fin.prod_univ_three]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      (simp [tx_of, mkState3, mkProb3, printedTransMat3]; try ring)
  · -- Row (0, 0, 1): only node 0 is eligible.
    unfold transProb fullTxProb
    rw [sum_fin3_bool]
    simp only [nextState_path3, Fin.prod_univ_three, mkProb3, ↓reduceIte, mkState3_eq_iff]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      (simp [printedTransMat3, mkState3]; try ring)
  · -- Row (0, 1, 0): deterministic to (0, 0, 0).
    rw [hrow_all0 _ _ (fun tx => by rw [hnext_eq, nextState_path3]; rfl)]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      simp [printedTransMat3, mkState3, mkState3_eq_iff]
  · -- Row (0, 1, 1): deterministic to (0, 0, 0).
    rw [hrow_all0 _ _ (fun tx => by rw [hnext_eq, nextState_path3]; rfl)]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      simp [printedTransMat3, mkState3, mkState3_eq_iff]
  · -- Row (1, 0, 0): only node 2 is eligible.
    unfold transProb fullTxProb
    rw [sum_fin3_bool]
    simp only [nextState_path3, Fin.prod_univ_three, mkProb3, ↓reduceIte, mkState3_eq_iff]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      (simp [printedTransMat3, mkState3]; try ring)
  · -- Row (1, 0, 1): deterministic to (0, 0, 0).
    rw [hrow_all0 _ _ (fun tx => by rw [hnext_eq, nextState_path3]; rfl)]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      simp [printedTransMat3, mkState3, mkState3_eq_iff]
  · -- Row (1, 1, 0): deterministic to (0, 0, 0).
    rw [hrow_all0 _ _ (fun tx => by rw [hnext_eq, nextState_path3]; rfl)]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      simp [printedTransMat3, mkState3, mkState3_eq_iff]
  · -- Row (1, 1, 1): deterministic to (0, 0, 0).
    rw [hrow_all0 _ _ (fun tx => by rw [hnext_eq, nextState_path3]; rfl)]
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
      simp [printedTransMat3, mkState3, mkState3_eq_iff]

private lemma prod_fin3_filter (A : Finset (Fin 3)) (f : Fin 3 → ℝ) :
    (∏ i ∈ A, f i) =
      (if (0 : Fin 3) ∈ A then f 0 else 1) *
      (if (1 : Fin 3) ∈ A then f 1 else 1) *
      (if (2 : Fin 3) ∈ A then f 2 else 1) := by
  symm
  calc (if (0 : Fin 3) ∈ A then f 0 else 1) *
        (if (1 : Fin 3) ∈ A then f 1 else 1) *
        (if (2 : Fin 3) ∈ A then f 2 else 1)
      = ∏ i : Fin 3, if i ∈ A then f i else 1 := by rw [Fin.prod_univ_three]
    _ = ∏ i ∈ Finset.univ ∩ A, f i := Finset.prod_ite_mem Finset.univ A f
    _ = ∏ i ∈ A, f i := by simp

private lemma weightT2_path3_eval (p₀ p₁ p₂ : ℝ) (a0 a1 a2 : Fin 2) :
    weightT2 pathGraph3 (mkProb3 p₀ p₁ p₂) (mkState3 a0 a1 a2) =
      match a0, a1, a2 with
      | 0, 0, 0 => 1
      | 0, 0, 1 => (1 - p₁) * p₂
      | 0, 1, 0 => (1 - p₀) * p₁ * (1 - p₂)
      | 0, 1, 1 => (1 - p₀) * p₁ * p₂
      | 1, 0, 0 => p₀ * (1 - p₁)
      | 1, 0, 1 => p₀ * (1 - p₁) * p₂
      | 1, 1, 0 => p₀ * p₁ * (1 - p₂)
      | 1, 1, 1 => p₀ * p₁ * p₂ := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    (unfold weightT2; rw [prod_fin3_filter, prod_fin3_filter];
     simp only [mkProb3];
     repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]);
     ring)

/-- Proof of the Section V 3-node non-complete graph worked example (lines 484-552, Eq. (18)). -/
theorem example3Node_proof (_hThm1 : theorem1_stmt) (hEq17 : throughputEq17_stmt) :
    example3Node_stmt := by
  intro p₀ p₁ p₂ hp₀ hp₁ hp₂
  dsimp only
  have hp : ∀ i : Fin 3, 0 ≤ mkProb3 p₀ p₁ p₂ i ∧ mkProb3 p₀ p₁ p₂ i ≤ 1 := by
    intro i; fin_cases i <;> simpa [mkProb3]
  have hR_formula := (hEq17 pathGraph3 (by decide : 0 < 2) (mkProb3 p₀ p₁ p₂) hp).1
  -- (1) Exact 8 × 8 transition matrix equality.
  have hmat : ∀ s s' : State (Fin 3) 2,
      transProb pathGraph3 (by decide : 0 < 2) (mkProb3 p₀ p₁ p₂) s s' =
        printedTransMat3 p₀ p₁ p₂ s s' := by
    intro s s'
    rw [state3_eq_mk s]
    exact transProb_path3_row p₀ p₁ p₂ (s 0) (s 1) (s 2) s'
  -- (2) Partition function `normZ = denom3`.
  have hZ : normZ pathGraph3 (mkProb3 p₀ p₁ p₂) = denom3 p₀ p₁ p₂ := by
    unfold normZ denom3
    rw [sum_state3]
    simp only [weightT2_path3_eval]
    ring
  -- (3) Stationary probabilities `π₀₀₀, π₀₀₁, π₁₀₀`.
  have hpi000 : piT2 pathGraph3 (mkProb3 p₀ p₁ p₂) (mkState3 0 0 0) = 1 / denom3 p₀ p₁ p₂ := by
    unfold piT2; rw [weightT2_path3_eval, hZ]
  have hpi001 : piT2 pathGraph3 (mkProb3 p₀ p₁ p₂) (mkState3 0 0 1) =
      ((1 - p₁) * p₂) / denom3 p₀ p₁ p₂ := by
    unfold piT2; rw [weightT2_path3_eval, hZ]
  have hpi100 : piT2 pathGraph3 (mkProb3 p₀ p₁ p₂) (mkState3 1 0 0) =
      (p₀ * (1 - p₁)) / denom3 p₀ p₁ p₂ := by
    unfold piT2; rw [weightT2_path3_eval, hZ]
  -- (4) Evaluate `succProb` on all 8 × 3 `(state, node)` pairs via Eq. (17)'s closed form.
  have hR_eval : ∀ (a0 a1 a2 : Fin 2) (i : Fin 3),
      succProb pathGraph3 (mkProb3 p₀ p₁ p₂) (mkState3 a0 a1 a2) i =
        match a0.val, a1.val, a2.val, i.val with
        | 0, 0, 0, 0 => p₀ * (1 - p₁) * (1 - p₂) + p₀ * (1 - p₁) * p₂
        | 0, 0, 0, 1 => (1 - p₀) * p₁ * (1 - p₂)
        | 0, 0, 0, 2 => p₀ * (1 - p₁) * p₂ + (1 - p₀) * (1 - p₁) * p₂
        | 0, 0, 1, 0 => p₀
        | 1, 0, 0, 2 => p₂
        | _, _, _, _ => 0 := by
    intro a0 a1 a2 i
    rw [hR_formula (mkState3 a0 a1 a2) i]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases i <;>
      first
      | (rw [if_neg (by decide)]; rfl)
      | (rw [if_pos (by decide), prod_fin3_filter];
         simp only [mkProb3];
         repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]);
         ring)
  -- (5) Exact closed-form throughputs `S₀, S₁, S₂` (Eq. 18).
  have hS0 : throughputEq17 pathGraph3 (mkProb3 p₀ p₁ p₂) (piT2 pathGraph3 (mkProb3 p₀ p₁ p₂)) 0 =
      2 * ((p₀ * (1 - p₁) * (1 - p₂) + p₀ * (1 - p₁) * p₂ + (1 - p₁) * p₀ * p₂) /
        denom3 p₀ p₁ p₂) := by
    unfold throughputEq17
    rw [sum_state3]
    simp only [hR_eval, hpi000, hpi001]
    norm_num
    ring
  have hS1 : throughputEq17 pathGraph3 (mkProb3 p₀ p₁ p₂) (piT2 pathGraph3 (mkProb3 p₀ p₁ p₂)) 1 =
      2 * (((1 - p₀) * p₁ * (1 - p₂)) / denom3 p₀ p₁ p₂) := by
    unfold throughputEq17
    rw [sum_state3]
    simp only [hR_eval, hpi000]
    norm_num
    ring
  have hS2 : throughputEq17 pathGraph3 (mkProb3 p₀ p₁ p₂) (piT2 pathGraph3 (mkProb3 p₀ p₁ p₂)) 2 =
      2 * ((p₀ * (1 - p₁) * p₂ + (1 - p₀) * (1 - p₁) * p₂ + p₀ * (1 - p₁) * p₂) /
        denom3 p₀ p₁ p₂) := by
    unfold throughputEq17
    rw [sum_state3]
    simp only [hR_eval, hpi000, hpi100]
    norm_num
    ring
  exact ⟨hmat, hZ, hpi000, hpi001, hpi100, hS0, hS1, hS2⟩

end PcsmaThroughput.Proofs
