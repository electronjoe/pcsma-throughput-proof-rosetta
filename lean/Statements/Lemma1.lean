import Statements.Model

open MeasureTheory ProbabilityTheory

namespace PcsmaThroughput

/-- Type family indexing the initial state `X₀ : Ω → S` (at `none`) and independent
    innovations `U_{n+1} : Ω → U` (at `some n`). -/
def inputType (S U : Type) : Option ℕ → Type
  | none => S
  | some _ => U

instance instMeasurableSpaceInputType {S U : Type} [mS : MeasurableSpace S] [mU : MeasurableSpace U] :
    ∀ k : Option ℕ, MeasurableSpace (inputType S U k)
  | none => mS
  | some _ => mU

/-- Combined family of inputs `(X₀, U₁, U₂, ...)` for expressing mutual independence via `iIndepFun`. -/
def inputFamily {Ω S U : Type} (X0 : Ω → S) (U_seq : ℕ → Ω → U) :
    ∀ k : Option ℕ, Ω → inputType S U k
  | none => X0
  | some n => U_seq n

/-- Discrete-time process defined recursively by `X₀` and `X_{n+1} = h_n(X_n, U_{n+1})`. -/
def randomUpdate {Ω S U : Type} (X0 : Ω → S) (U_seq : ℕ → Ω → U)
    (h : ℕ → S → U → S) : ℕ → Ω → S
  | 0 => X0
  | n + 1 => fun ω => h n (randomUpdate X0 U_seq h n ω) (U_seq n ω)

/-- Event that the process history `(X₀, ..., X_n)` equals `x : Fin (n + 1) → S`. -/
def historyEvent {Ω S : Type} (X : ℕ → Ω → S) (n : ℕ) (x : Fin (n + 1) → S) : Set Ω :=
  {ω | ∀ k : Fin (n + 1), X k.val ω = x k}

/-- Lemma 1 (Section V, lines 255-266): If `X₀, U₁, U₂, ...` are mutually independent discrete
    random variables and `X_{n+1} = h_n(X_n, U_{n+1})` for deterministic functions `h_n`,
    then `{X_n}_{n ≥ 0}` satisfies the discrete Markov property (both in multiplicative form
    and in conditional-probability form whenever the history event has nonzero measure). -/
def lemma1_stmt : Prop :=
  ∀ {Ω S U : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (X0 : Ω → S) (U_seq : ℕ → Ω → U) (h : ℕ → S → U → S),
    Measurable X0 →
    (∀ n, Measurable (U_seq n)) →
    iIndepFun (inputFamily X0 U_seq) μ →
    let X := randomUpdate X0 U_seq h
    ∀ (n : ℕ) (x : Fin (n + 1) → S) (y : S),
      μ ({ω | X (n + 1) ω = y} ∩ historyEvent X n x) =
        μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y} * μ (historyEvent X n x) ∧
      (μ (historyEvent X n x) ≠ 0 →
        μ ({ω | X (n + 1) ω = y} ∩ historyEvent X n x) / μ (historyEvent X n x) =
          μ ({ω | X (n + 1) ω = y} ∩ {ω | X n ω = x (Fin.last n)}) /
            μ {ω | X n ω = x (Fin.last n)} ∧
        μ ({ω | X (n + 1) ω = y} ∩ historyEvent X n x) / μ (historyEvent X n x) =
          μ {ω | h n (x (Fin.last n)) (U_seq n ω) = y})

end PcsmaThroughput
