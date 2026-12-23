import NonposCharge.Defs.S02

/-!
# Definitions for Section 3

* `escape ξ f V ϱ` is `Λ_f(V,ϱ)`, Definition 3.2 (`def:escape`).
* `shellCross ξ f m z` is the crossing of the shell `C_{2^{1-m}}(z) \ C_{2^{-m}}(z)` which occurs in Lemma 3.3 (`lem:shell`).
* `betaPar d ξ`, `alphaPar K ξ`, `pPar ξ` are `β, α, p` of (3.x) in Lemma 3.7 (`lem:margins`). They are defined for all `ξ`; the text uses them
  only for `ξ > 0` and `q(ξ) ≤ 0`, so there is no division by zero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- **Definition 3.2** (`def:escape`), the escape distance `Λ_f(V,ϱ) = inf_{x ∈ V} D_f(x, ∂C_ϱ(x))`, with paths in `ℝ^d`; `inf ∅ = ∞`. The library has the
crossing distance of a fixed shell only. -/
def escape (ξ : ℝ) (f : Space d → ℝ) (V : Set (Space d)) (ϱ : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ V, weightedSetDistanceIn ξ f univ {x} (lsph x ϱ)

/-- `D_f(∂C_{2^{-m}}(z), ∂C_{2^{1-m}}(z))`, the crossing of the dyadic shell of depth `m` about `z`, with paths in `ℝ^d` (Lemma 3.3 and the events `𝒮_k` of
Section 5). For `m = 0`, `z = 0` it is `crossing ξ f` (`shellCross_zero`). -/
def shellCross (ξ : ℝ) (f : Space d → ℝ) (m : ℕ) (z : Space d) : ℝ≥0∞ :=
  weightedSetDistanceIn ξ f univ (lsph z ((2 : ℝ) ^ (-(m : ℝ)))) (lsph z ((2 : ℝ) ^ (1 - (m : ℝ))))

theorem shellCross_zero (ξ : ℝ) (f : Space d → ℝ) : shellCross ξ f 0 0 = crossing ξ f := by
  simp [shellCross, crossing]

/-- `β = √(2d) - 1/(2ξ)`, Lemma 3.7 (`lem:margins`). -/
def betaPar (d : ℕ) (ξ : ℝ) : ℝ := Real.sqrt (2 * d) - 1 / (2 * ξ)

/-- `α = q - 1/(4ξ)`, `q = q(ξ)`, Lemma 3.7 (`lem:margins`). -/
def alphaPar (K : NoiseKernel d) (ξ : ℝ) : ℝ := charge K ξ - 1 / (4 * ξ)

/-- `p = min{1/32, 1/(128 ξ²)}`, Lemma 3.7 (`lem:margins`). -/
def pPar (ξ : ℝ) : ℝ := min (1 / 32) (1 / (128 * ξ ^ 2))

theorem pPar_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < pPar ξ := by unfold pPar; positivity

theorem pPar_le (ξ : ℝ) : pPar ξ ≤ 1 / 32 := min_le_left _ _

/-- "Every path which starts in `V` and has an increment of `|·|_∞`-size at least `ϱ` from its starting point has `len_f ≥ Λ_f(V,ϱ)`": the part of the
remark after Definition 3.2 which follows from the definition alone, for paths which end on `∂C_ϱ(x)`. -/
theorem escape_le_weightedLength {ξ : ℝ} {f : Space d → ℝ} {V : Set (Space d)} {ϱ : ℝ} {P : ℝ → Space d} {x y : Space d}
    (hP : HigherDimLFPP.IsPcwC1Path P x y) (hx : x ∈ V) (hy : y ∈ lsph x ϱ) : escape ξ f V ϱ ≤ weightedLength ξ f P := by
  refine (iInf₂_le x hx).trans ((weightedSetDistanceIn_le ξ f (mem_singleton x) hy).trans ?_)
  exact iInf_le (fun Q : {Q : ℝ → Space d // HigherDimLFPP.IsPcwC1Path Q x y ∧ MapsTo Q (Icc 0 1) univ} =>
    weightedLength ξ f Q.1) ⟨P, hP, mapsTo_univ _ _⟩

end NonposCharge
