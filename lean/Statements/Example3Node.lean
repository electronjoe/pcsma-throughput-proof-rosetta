import Statements.Theorem1

namespace PcsmaThroughput

/-- The 3-node non-complete conflict graph of Figure 1: path `0 - 1 - 2`
    (node 1 interferes with nodes 0 and 2; nodes 0 and 2 do not interfere). -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableAdjPathGraph3 : DecidableRel pathGraph3.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Helper constructor for a binary state `(a₀, a₁, a₂) : State (Fin 3) 2`. -/
def mkState3 (a₀ a₁ a₂ : Fin 2) : State (Fin 3) 2
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂

/-- Parameter vector `(p₀, p₁, p₂) : Fin 3 → ℝ`. -/
def mkProb3 (p₀ p₁ p₂ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => p₀
  | ⟨1, _⟩ => p₁
  | ⟨2, _⟩ => p₂

/-- Closed-form denominator `Z₃ = 1 + q₁ p₂ + q₁ p₀ + p₁ + q₁ p₀ p₂` from Section V (lines 538-550). -/
def denom3 (p₀ p₁ p₂ : ℝ) : ℝ :=
  1 + (1 - p₁) * p₂ + (1 - p₁) * p₀ + p₁ + (1 - p₁) * p₀ * p₂

/-- Explicit printed 8 × 8 transition matrix from Section V (lines 506-517), with `q_i = 1 - p_i`. -/
def printedTransMat3 (p₀ p₁ p₂ : ℝ) (s s' : State (Fin 3) 2) : ℝ :=
  let q₀ := 1 - p₀
  let q₁ := 1 - p₁
  let q₂ := 1 - p₂
  match s 0, s 1, s 2, s' 0, s' 1, s' 2 with
  | 0, 0, 0, 0, 0, 0 => q₀ * q₁ * q₂
  | 0, 0, 0, 0, 0, 1 => q₀ * q₁ * p₂
  | 0, 0, 0, 0, 1, 0 => q₀ * p₁ * q₂
  | 0, 0, 0, 0, 1, 1 => q₀ * p₁ * p₂
  | 0, 0, 0, 1, 0, 0 => p₀ * q₁ * q₂
  | 0, 0, 0, 1, 0, 1 => p₀ * q₁ * p₂
  | 0, 0, 0, 1, 1, 0 => p₀ * p₁ * q₂
  | 0, 0, 0, 1, 1, 1 => p₀ * p₁ * p₂
  | 0, 0, 1, 0, 0, 0 => q₀
  | 0, 0, 1, 1, 0, 0 => p₀
  | 0, 1, 0, 0, 0, 0 => 1
  | 0, 1, 1, 0, 0, 0 => 1
  | 1, 0, 0, 0, 0, 0 => q₂
  | 1, 0, 0, 0, 0, 1 => p₂
  | 1, 0, 1, 0, 0, 0 => 1
  | 1, 1, 0, 0, 0, 0 => 1
  | 1, 1, 1, 0, 0, 0 => 1
  | _, _, _, _, _, _ => 0

/-- Section V 3-Node Non-Complete Graph Worked Example (lines 484-552, Eq. (18)):
    For `pathGraph3` with `T = 2` and `p₀, p₁, p₂ ∈ [0, 1]` (writing `q_i = 1 - p_i`):
    (1) Every entry of the general transition kernel matches the printed 8 × 8 matrix;
    (2) The normalization constant `normZ` equals `denom3 p₀ p₁ p₂` and `π₀₀₀, π₀₀₁, π₁₀₀`
        match lines 538-540;
    (3) The saturation throughputs `S₀, S₁, S₂` match the closed-form formulas in Eq. (18). -/
def example3Node_stmt : Prop :=
  ∀ (p₀ p₁ p₂ : ℝ),
    (0 ≤ p₀ ∧ p₀ ≤ 1) → (0 ≤ p₁ ∧ p₁ ≤ 1) → (0 ≤ p₂ ∧ p₂ ≤ 1) →
    let p := mkProb3 p₀ p₁ p₂
    let q₀ := 1 - p₀
    let q₁ := 1 - p₁
    let q₂ := 1 - p₂
    let Z := denom3 p₀ p₁ p₂
    (∀ s s' : State (Fin 3) 2,
      transProb pathGraph3 (by decide : 0 < 2) p s s' = printedTransMat3 p₀ p₁ p₂ s s') ∧
    normZ pathGraph3 p = Z ∧
    piT2 pathGraph3 p (mkState3 0 0 0) = 1 / Z ∧
    piT2 pathGraph3 p (mkState3 0 0 1) = (q₁ * p₂) / Z ∧
    piT2 pathGraph3 p (mkState3 1 0 0) = (p₀ * q₁) / Z ∧
    throughputEq17 pathGraph3 p (piT2 pathGraph3 p) 0 =
      2 * ((p₀ * q₁ * q₂ + p₀ * q₁ * p₂ + q₁ * p₀ * p₂) / Z) ∧
    throughputEq17 pathGraph3 p (piT2 pathGraph3 p) 1 =
      2 * ((q₀ * p₁ * q₂) / Z) ∧
    throughputEq17 pathGraph3 p (piT2 pathGraph3 p) 2 =
      2 * ((p₀ * q₁ * p₂ + q₀ * q₁ * p₂ + p₀ * q₁ * p₂) / Z)

end PcsmaThroughput
