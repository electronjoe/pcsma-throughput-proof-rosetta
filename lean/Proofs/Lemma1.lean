import Statements.Lemma1

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput.Proofs

open PcsmaThroughput

/-- Index set `{none, some 0, ..., some (n - 1)}` of inputs determining `(X₀, ..., X_n)`. -/
private def pastIndices (n : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.range n).image some)

private lemma none_mem_pastIndices (n : ℕ) : none ∈ pastIndices n :=
  Finset.mem_insert_self none _

private lemma some_mem_pastIndices {k n : ℕ} (hk : k < n) : some k ∈ pastIndices n :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hk))

private lemma some_n_not_mem_pastIndices (n : ℕ) : some n ∉ pastIndices n := by
  simp [pastIndices]

/-- Deterministic evaluator reconstructing `X_k` (`k ≤ n`) from the inputs indexed by `pastIndices n`. -/
private def evalStep {S U : Type} (h : ℕ → S → U → S) (n : ℕ)
    (vals : ∀ k : pastIndices n, inputType S U k.1) :
    ∀ k : ℕ, k ≤ n → S
  | 0, _ => vals ⟨none, none_mem_pastIndices n⟩
  | k + 1, hk =>
      h k (evalStep h n vals k (Nat.le_of_succ_le hk))
        (vals ⟨some k, some_mem_pastIndices hk⟩)

private lemma evalStep_eq_randomUpdate {Ω S U : Type}
    (X0 : Ω → S) (U_seq : ℕ → Ω → U) (h : ℕ → S → U → S) (n : ℕ) (ω : Ω) :
    ∀ k (hk : k ≤ n),
      evalStep h n (fun i : pastIndices n => inputFamily X0 U_seq i.1 ω) k hk =
        randomUpdate X0 U_seq h k ω
  | 0, _ => rfl
  | k + 1, hk => by
    change h k (evalStep h n (fun i : pastIndices n => inputFamily X0 U_seq i.1 ω) k (Nat.le_of_succ_le hk))
        (U_seq k ω) =
      h k (randomUpdate X0 U_seq h k ω) (U_seq k ω)
    rw [evalStep_eq_randomUpdate X0 U_seq h n ω k (Nat.le_of_succ_le hk)]

/-- Proof of Lemma 1 (discrete Markov property for `X_{n+1} = h_n(X_n, U_{n+1})`). -/
theorem lemma1_proof : lemma1_stmt := by
  dsimp only [lemma1_stmt]
  intro Ω S U _ μ _ _ _ _ _ _ _ X0 U_seq h hX0 hU hindep n x y
  let X := randomUpdate X0 U_seq h
  -- The past inputs indexed by `pastIndices n` are independent of `U_seq n` (at `some n`).
  have hmeas_fam : ∀ k : Option ℕ, Measurable (inputFamily X0 U_seq k) := by
    intro k
    cases k with
    | none => exact hX0
    | some m => exact hU m
  have hdisj : Disjoint (pastIndices n) ({some n} : Finset (Option ℕ)) := by
    rw [Finset.disjoint_singleton_right]
    exact some_n_not_mem_pastIndices n
  have hindep_fin := hindep.indepFun_finset (pastIndices n) {some n} hdisj hmeas_fam
  -- Reconstruct `(X₀, ..., X_n)` as a deterministic function of the `pastIndices n` tuple,
  -- and `U_seq n` as the projection of the `{some n}` tuple.
  let φ : (∀ i : pastIndices n, inputType S U i.1) → (Fin (n + 1) → S) :=
    fun vals k => evalStep h n vals k.val (Nat.le_of_lt_succ k.isLt)
  let ψ : (∀ j : ({some n} : Finset (Option ℕ)), inputType S U j.1) → U :=
    fun vals => vals ⟨some n, Finset.mem_singleton_self (some n)⟩
  have hmeas_φ : Measurable φ := by
    rw [measurable_pi_iff]
    intro k
    -- Show `fun vals => evalStep h n vals k.val _` is measurable by induction on `k.val`.
    have hrec : ∀ m (hm : m ≤ n),
        Measurable (fun vals : (∀ i : pastIndices n, inputType S U i.1) => evalStep h n vals m hm) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact measurable_pi_apply (⟨none, none_mem_pastIndices n⟩ : pastIndices n)
      | succ m ih =>
        intro hm
        have h1 : Measurable (fun vals : (∀ i : pastIndices n, inputType S U i.1) =>
            (evalStep h n vals m (Nat.le_of_succ_le hm),
              vals ⟨some m, some_mem_pastIndices hm⟩)) :=
          (ih (Nat.le_of_succ_le hm)).prodMk
            (measurable_pi_apply (⟨some m, some_mem_pastIndices hm⟩ : pastIndices n))
        exact (measurable_of_countable (fun p : S × U => h m p.1 p.2)).comp h1
    exact hrec k.val (Nat.le_of_lt_succ k.isLt)
  have hmeas_ψ : Measurable ψ :=
    measurable_pi_apply (⟨some n, Finset.mem_singleton_self (some n)⟩ : ({some n} : Finset (Option ℕ)))
  have hindep_hist : IndepFun (fun ω => fun k : Fin (n + 1) => X k.val ω) (U_seq n) μ := by
    have hcomp := hindep_fin.comp hmeas_φ hmeas_ψ
    have hL : (φ ∘ fun ω (i : pastIndices n) => inputFamily X0 U_seq i.1 ω) =
        fun ω (k : Fin (n + 1)) => X k.val ω := by
      funext ω k
      exact evalStep_eq_randomUpdate X0 U_seq h n ω k.val (Nat.le_of_lt_succ k.isLt)
    have hR : (ψ ∘ fun ω (j : ({some n} : Finset (Option ℕ))) => inputFamily X0 U_seq j.1 ω) =
        U_seq n := rfl
    rwa [hL, hR] at hcomp
  have hindep_last : IndepFun (X n) (U_seq n) μ := by
    have hcomp := hindep_hist.comp (measurable_pi_apply (Fin.last n)) measurable_id
    have hL : ((fun f : Fin (n + 1) → S => f (Fin.last n)) ∘ fun ω k => X k.val ω) = X n := rfl
    rwa [hL] at hcomp
  -- Measurability of singleton sets in discrete spaces.
  have hmeas_U_set : MeasurableSet {u : U | h n (x (Fin.last n)) u = y} :=
    MeasurableSet.of_discrete
  have hmeas_hist_set : MeasurableSet ({x} : Set (Fin (n + 1) → S)) :=
    MeasurableSet.singleton x
  have hmeas_last_set : MeasurableSet ({x (Fin.last n)} : Set S) :=
    MeasurableSet.of_discrete
  -- Core multiplicative identity for full history.
  have hmul_hist :
      μ ({ω | X (n + 1) ω = y} ∩ historyEvent X n x) =
        μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y} * μ (historyEvent X n x) := by
    have hset : {ω | X (n + 1) ω = y} ∩ historyEvent X n x =
        (fun ω k => X k.val ω) ⁻¹' {x} ∩ U_seq n ⁻¹' {u : U | h n (x (Fin.last n)) u = y} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        historyEvent, X, randomUpdate]
      constructor
      · rintro ⟨hy, hhist⟩
        refine ⟨funext hhist, ?_⟩
        have hlast : randomUpdate X0 U_seq h n ω = x (Fin.last n) := hhist (Fin.last n)
        rwa [hlast] at hy
      · rintro ⟨hfun, hy⟩
        have hhist : ∀ k : Fin (n + 1), randomUpdate X0 U_seq h k.val ω = x k :=
          fun k => congrFun hfun k
        have hlast : randomUpdate X0 U_seq h n ω = x (Fin.last n) := hhist (Fin.last n)
        refine ⟨?_, hhist⟩
        rw [hlast]
        exact hy
    have hpre_eq : (fun ω k => X k.val ω) ⁻¹' {x} = historyEvent X n x := by
      ext ω; simp [historyEvent, funext_iff]
    rw [hset, hindep_hist.measure_inter_preimage_eq_mul _ _ hmeas_hist_set hmeas_U_set,
      hpre_eq, mul_comm]
    rfl
  -- Core multiplicative identity for single-step condition `X_n = x_n`.
  have hmul_last :
      μ ({ω | X (n + 1) ω = y} ∩ {ω | X n ω = x (Fin.last n)}) =
        μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y} * μ {ω | X n ω = x (Fin.last n)} := by
    have hset : {ω | X (n + 1) ω = y} ∩ {ω | X n ω = x (Fin.last n)} =
        X n ⁻¹' {x (Fin.last n)} ∩ U_seq n ⁻¹' {u : U | h n (x (Fin.last n)) u = y} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        X, randomUpdate]
      constructor
      · rintro ⟨hy, hlast⟩; rw [hlast] at hy; exact ⟨hlast, hy⟩
      · rintro ⟨hlast, hy⟩; rw [hlast]; exact ⟨hy, rfl⟩
    rw [hset, hindep_last.measure_inter_preimage_eq_mul _ _ hmeas_last_set hmeas_U_set, mul_comm]
    rfl
  refine ⟨hmul_hist, ?_⟩
  intro hpos
  have hlast_pos : μ {ω | X n ω = x (Fin.last n)} ≠ 0 := by
    intro h0
    have hsub : historyEvent X n x ⊆ {ω | X n ω = x (Fin.last n)} :=
      fun ω hω => hω (Fin.last n)
    have hle : μ (historyEvent X n x) ≤ μ {ω | X n ω = x (Fin.last n)} := measure_mono hsub
    rw [h0, nonpos_iff_eq_zero] at hle
    exact hpos hle
  have hdiv1 : μ ({ω | X (n + 1) ω = y} ∩ historyEvent X n x) / μ (historyEvent X n x) =
      μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y} := by
    rw [hmul_hist, ENNReal.mul_div_cancel_right hpos (measure_ne_top μ _)]
  have hdiv2 : μ ({ω | X (n + 1) ω = y} ∩ {ω | X n ω = x (Fin.last n)}) /
      μ {ω | X n ω = x (Fin.last n)} =
      μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y} := by
    rw [hmul_last, ENNReal.mul_div_cancel_right hlast_pos (measure_ne_top μ _)]
  exact ⟨hdiv1.trans hdiv2.symm, hdiv1⟩

end PcsmaThroughput.Proofs
