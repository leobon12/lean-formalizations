import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.Frozen.F.Defs.FaceDist
import SmallParameterAllDim.F.SegPairing
import HigherDimLQGContinuity.Param.Lipschitz
import HigherDimLQGContinuity.Norm.Rho

/-!
# The face expansion of Corollary 8.2 (packet PF-FACE of `planning/PLAN-F.md`)

F = `source/first-order-every-dimension-2026-10-26.pdf`, Corollary 8.2 (p. 20), with PLAN-F's repair D-5 of SV-F's
GAP FL1: the distance between the opposite faces `{x₁ = 0}` and `{x₁ = 1}` of the unit cube has the first-order
expansion

  `faceDist(ρ) = 1 + ξ M_d + O_{L^p}(ξ^{1+1/16})`,   `M_d = inf_{x ∈ face 0} H(x, x + e₁)`,

uniformly over strong metrics at small `ξ`, as a deterministic consequence of the spatial first-order bound
(F (5.10) in the continuum, PF-510) and the Hölder moments of the length pairing `L` (F Lemma 2.1, PF-SP3).

Route (pointwise, with `S` the spatial sup error on `B̄_d` and `Hol` the `1/8`-Hölder seminorm of `L` on `B̄_d²`):
* upper: `faceDist ≤ ρ(x, x + e₁) ≤ 1 + ξ H(x, x + e₁) + S` for every `x` in face 0;
* lower: for `x` in face 0, `y` in face 1 with transverse offset `u = |y − (x + e₁)|`, `|x − y|² = 1 + u²`, so
  `|x − y|^α ≥ 1 + u²/(16 d²)` (only `α ≥ 1/2` is used; `α = ξ Q(ξ) ≥ 1 − √(2d) ξ`), and
  `L(x, y) ≥ H(x, x + e₁) − Hol u^{1/8}`; minimizing `c u² − ξ Hol u^{1/8}` over `u` gives
  `ρ(x, y) ≥ 1 + ξ M_d − S − (16 d²)^{1/15} (ξ Hol)^{16/15}`.
Hence `|faceDist − 1 − ξ M_d| ≤ S + K ξ^{16/15} Hol^{16/15}`, and Minkowski with the moments of `S` (rate `ξ^{1+1/16}`)
and of `Hol` (every order) gives the plan's statement with `θ = 1/16`.

## Inputs not yet landed (named hypotheses, planned statements verbatim after `(hd : 2 ≤ d)`)
* `Face.FirstOrderSupLpInput d` — PF-510's `firstOrder_sup_Lp` (`F/Spatial/FirstOrderSup.lean`), with its definition
  `firstOrderErr ξ (rho D g).1 g R` unfolded; discharge `fun R p => firstOrder_sup_Lp hd R p`
  (the same text as PF-INC's `F.FirstOrderSupLpInput`; used here only at `R = d`).
* `Face.PairHolderMomentsInput d` — the second conjunct of PF-SP3's `lemma21` (`F/Pairing/Lemma21.lean`), with
  `pairHolder (fun q => segLenPairing g q.1 q.2) R (1 / 8)` unfolded; discharge `(lemma21 hd).2.1`.

Main results: `F.faceMin` (the plan's definition; `= FaceMedian.faceMin` by `rfl`) and `F.faceDist_firstOrder_Lp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-- `M_d(g) = inf_{x ∈ face 0} H(x, x + e₁)` (the variable inside `qFace d`). -/
def faceMin (d : ℕ) (g : DistRd d) : ℝ := ⨅ x : cubeFace d 0, segPairing g (x : Rd d) (x + e₁ d)

/-- The plan's `faceMin` is PF-MED's `FaceMedian.faceMin`. -/
theorem faceMin_eq_faceMedian_faceMin (d : ℕ) : faceMin d = FaceMedian.faceMin d := rfl

/-- `qFace d` is the lower median of `faceMin d`. -/
theorem qFace_eq_lowerMedian_faceMin (d : ℕ) :
    qFace d = LQGMetric.lowerMedian (normLGFLaw d) (faceMin d) := rfl

namespace Face

/-! ## The named inputs -/

/-- **Input from PF-510** (`F/Spatial/FirstOrderSup.lean`, `firstOrder_sup_Lp`, PLAN-F §3 Layer E), verbatim after
`(hd : 2 ≤ d)`, with `firstOrderErr ξ (rho D g).1 g R` unfolded. Discharged by `firstOrder_sup_Lp hd`. -/
def FirstOrderSupLpInput (d : ℕ) : Prop :=
  ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p))

/-- **Input from PF-SP3** (`F/Pairing/Lemma21.lean`, second conjunct of `lemma21`, PLAN-F §3 Layer A), verbatim after
`(hd : 2 ≤ d)`, with `pairHolder (fun q => segLenPairing g q.1 q.2) R (1 / 8)` unfolded (bound pair variables renamed
`a b` to avoid the clash with the exponent `p`): all moments of the `1/8`-Hölder seminorm of `L` on `B̄_R × B̄_R`.
Discharged by `(lemma21 hd).2.1`. -/
def PairHolderMomentsInput (d : ℕ) : Prop :=
  ∀ R p : ℝ, 0 < R → 1 ≤ p → ∃ C : ℝ,
    ∫⁻ g, (⨆ (a : Rd d × Rd d) (_ : a ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R)
      (b : Rd d × Rd d) (_ : b ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (_ : a ≠ b),
        ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ))) ^ p
      ∂(normLGFLaw d) ≤ ENNReal.ofReal C

/-! ## Cube geometry -/

theorem add_e₁_mem_face {x : Rd d} (hx : x ∈ cubeFace d 0) : x + e₁ d ∈ cubeFace d 1 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · have h1 := hx.1 i
    by_cases hi : (i : ℕ) = 0
    · simp [FaceMedian.e₁_apply, hi, hx.2 i hi]
    · simpa [FaceMedian.e₁_apply, hi] using h1
  · simp [FaceMedian.e₁_apply, hi, hx.2 i hi]

theorem nonempty_face_one : Nonempty (cubeFace d 1) :=
  ⟨⟨0 + e₁ d, add_e₁_mem_face FaceMedian.zero_mem_face⟩⟩

theorem norm_le_of_mem_face (hd : 1 ≤ d) {a : ℝ} {x : Rd d} (hx : x ∈ cubeFace d a) : ‖x‖ ≤ d := by
  rw [EuclideanSpace.norm_eq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have := hx.1 i
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [this.1, this.2]
      _ = d := by simp
      _ ≤ (d : ℝ) ^ 2 := by nlinarith
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = d := Real.sqrt_sq (by positivity)

theorem mem_ball_of_mem_face (hd : 1 ≤ d) {a : ℝ} {x : Rd d} (hx : x ∈ cubeFace d a) :
    x ∈ closedBall (0 : Rd d) d := by
  rw [mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_face hd hx

/-- Pythagoras across the cube: `|x − y|² = 1 + |y − (x + e₁)|²` for `x` in face 0, `y` in face 1. -/
theorem norm_sub_sq_face (hd : 1 ≤ d) {x y : Rd d} (hx : x ∈ cubeFace d 0) (hy : y ∈ cubeFace d 1) :
    ‖x - y‖ ^ 2 = 1 + ‖y - (x + e₁ d)‖ ^ 2 := by
  have hv : y - x = e₁ d + (y - (x + e₁ d)) := by abel
  have hinner : inner ℝ (e₁ d) (y - (x + e₁ d)) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : (i : ℕ) = 0
    · simp [FaceMedian.e₁_apply, hi, hx.2 i hi, hy.2 i hi]
    · simp [FaceMedian.e₁_apply, hi]
  rw [norm_sub_rev, hv, norm_add_sq_real, hinner, FaceMedian.norm_e₁ hd]
  ring

theorem norm_x_sub_add_e₁ (hd : 1 ≤ d) (x : Rd d) : ‖x - (x + e₁ d)‖ = 1 := by
  rw [sub_add_cancel_left, norm_neg, FaceMedian.norm_e₁ hd]

theorem segLenPairing_add_e₁ (hd : 1 ≤ d) (g : DistRd d) (x : Rd d) :
    segLenPairing g x (x + e₁ d) = segPairing g x (x + e₁ d) := by
  rw [segLenPairing, dist_eq_norm, norm_x_sub_add_e₁ hd, one_mul]

/-! ## Two real inequalities -/

/-- The transverse gain: for `1 ≤ r`, `r² ≤ D`, `α ≥ 1/2`: `(r² − 1)/(4D) ≤ r^α − 1`. -/
theorem rpow_sub_one_ge {r α D : ℝ} (hr : 1 ≤ r) (hrD : r ^ 2 ≤ D) (hα : 1 / 2 ≤ α) :
    (r ^ 2 - 1) / (4 * D) ≤ r ^ α - 1 := by
  have hr0 : 0 < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have h1 : 1 + α * Real.log r ≤ r ^ α := by
    rw [Real.rpow_def_of_pos hr0]
    have := Real.add_one_le_exp (Real.log r * α)
    linarith [mul_comm α (Real.log r)]
  have hr2 : 0 < r ^ 2 := by positivity
  have h2 : 1 - (r ^ 2)⁻¹ ≤ Real.log (r ^ 2) := Real.one_sub_inv_le_log_of_pos hr2
  rw [Real.log_pow] at h2
  have hD : 0 < D := lt_of_lt_of_le hr2 hrD
  have h3 : (r ^ 2 - 1) / (4 * D) ≤ (r ^ 2 - 1) / (4 * r ^ 2) := by
    apply div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)
  have h4 : (r ^ 2 - 1) / (4 * r ^ 2) = (1 - (r ^ 2)⁻¹) / 4 := by
    field_simp
  have h5 : Real.log r / 2 ≤ α * Real.log r := by nlinarith
  push_cast at h2
  linarith

/-- Minimizing `c w¹⁶ − a w` over `w ≥ 0`: it is at least `−a (a/c)^{1/15}`. -/
theorem neg_le_sq_sub {a c w : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hw : 0 ≤ w) :
    -(a * (a / c) ^ (1 / 15 : ℝ)) ≤ c * w ^ 16 - a * w := by
  set t := (a / c) ^ (1 / 15 : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  rcases le_or_gt w t with hwt | hwt
  · have := mul_le_mul_of_nonneg_left hwt ha
    have : 0 ≤ c * w ^ 16 := by positivity
    linarith
  · have ht15 : t ^ 15 = a / c := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h1 : a / c < w ^ 15 := by
      rw [← ht15]
      exact pow_lt_pow_left₀ hwt ht0 (by norm_num)
    have h2 : a < c * w ^ 15 := by
      rw [div_lt_iff₀ hc] at h1
      linarith
    have h3 : a * w ≤ c * w ^ 16 := by
      have := mul_le_mul_of_nonneg_right h2.le hw
      calc a * w ≤ c * w ^ 15 * w := this
        _ = c * w ^ 16 := by ring
    have : 0 ≤ a * t := mul_nonneg ha ht0
    linarith

/-! ## The deterministic face bound -/

theorem faceDist_le (F : C(Rd d × Rd d, ℝ)) (hF0 : ∀ q, 0 ≤ F q) {x y : Rd d} (hx : x ∈ cubeFace d 0)
    (hy : y ∈ cubeFace d 1) : faceDist d F ≤ F (x, y) := by
  unfold faceDist
  have hb : BddBelow (range fun x : cubeFace d 0 => ⨅ y : cubeFace d 1, F ((x : Rd d), (y : Rd d))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x', rfl⟩
    by_cases hne : Nonempty (cubeFace d 1)
    · exact le_ciInf fun y => hF0 _
    · rw [not_nonempty_iff] at hne
      simp
  refine (ciInf_le hb ⟨x, hx⟩).trans ?_
  have hb' : BddBelow (range fun y : cubeFace d 1 => F (x, (y : Rd d))) :=
    ⟨0, by rintro _ ⟨y', rfl⟩; exact hF0 _⟩
  exact ciInf_le hb' ⟨y, hy⟩

/-- **The pointwise face bound.** On the good event of `segPairing_spec`, with `s` a bound for the spatial
first-order error on `B̄_d` and `h` a `1/8`-Hölder constant of `L` across the faces:
`|faceDist(F) − 1 − ξ M_d| ≤ s + ξh (ξh / c)^{1/15}`, `c = 1/(16 d²)`. -/
theorem face_pointwise (hd : 2 ≤ d) {F : C(Rd d × Rd d, ℝ)} (hF0 : ∀ q, 0 ≤ F q) {g : DistRd d}
    (hg : FaceMedian.Good d g) {ξ α s h : ℝ} (hξ : 0 < ξ) (hα : 1 / 2 ≤ α) (hh : 0 ≤ h)
    (hS : ∀ x ∈ closedBall (0 : Rd d) d, ∀ y ∈ closedBall (0 : Rd d) d,
      |F (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y| ≤ s)
    (hH : ∀ x ∈ cubeFace d 0, ∀ y ∈ cubeFace d 1,
      |segLenPairing g x y - segLenPairing g x (x + e₁ d)| ≤ h * ‖y - (x + e₁ d)‖ ^ (1 / 8 : ℝ)) :
    |faceDist d F - 1 - ξ * faceMin d g| ≤
      s + ξ * h * (ξ * h / (1 / (16 * (d : ℝ) ^ 2))) ^ (1 / 15 : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set c : ℝ := 1 / (16 * (d : ℝ) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set E : ℝ := ξ * h * (ξ * h / c) ^ (1 / 15 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have := nonempty_face_one (d := d)
  -- the face pairings
  have hMle : ∀ x ∈ cubeFace d 0, faceMin d g ≤ segPairing g x (x + e₁ d) :=
    fun x hx => FaceMedian.faceMin_le hd1 hg hx
  have hs0 : 0 ≤ s := by
    have := hS 0 (mem_closedBall_self (by positivity)) 0 (mem_closedBall_self (by positivity))
    exact (abs_nonneg _).trans this
  refine abs_le.2 ⟨?_, ?_⟩
  · -- lower bound
    have key : 1 + ξ * faceMin d g - s - E ≤ faceDist d F := by
      unfold faceDist
      refine le_ciInf fun x => le_ciInf fun y => ?_
      have hx := x.2
      have hy := y.2
      set u : ℝ := ‖(y : Rd d) - ((x : Rd d) + e₁ d)‖ with hu
      have hu0 : 0 ≤ u := norm_nonneg _
      set r : ℝ := ‖(x : Rd d) - (y : Rd d)‖ with hr
      have hr2 : r ^ 2 = 1 + u ^ 2 := norm_sub_sq_face hd1 hx hy
      have hr1 : 1 ≤ r := by
        have : 1 ≤ r ^ 2 := by nlinarith
        nlinarith [norm_nonneg ((x : Rd d) - (y : Rd d))]
      have hrle : r ≤ 2 * d := by
        calc r ≤ ‖(x : Rd d)‖ + ‖(y : Rd d)‖ := norm_sub_le _ _
          _ ≤ d + d := add_le_add (norm_le_of_mem_face hd1 hx) (norm_le_of_mem_face hd1 hy)
          _ = 2 * d := by ring
      have hrD : r ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      have hgain : c * u ^ 2 ≤ r ^ α - 1 := by
        have := rpow_sub_one_ge hr1 hrD hα
        have e : (r ^ 2 - 1) / (4 * (4 * (d : ℝ) ^ 2)) = c * u ^ 2 := by
          rw [hr2, hc]; field_simp; ring
        linarith
      have hSx := hS x (mem_ball_of_mem_face hd1 hx) y (mem_ball_of_mem_face hd1 hy)
      have hHx := hH x hx y hy
      rw [segLenPairing_add_e₁ hd1] at hHx
      have hM := hMle x hx
      -- `w = u^{1/8}`, `u² = w¹⁶`
      set w : ℝ := u ^ (1 / 8 : ℝ) with hw
      have hw0 : 0 ≤ w := by positivity
      have hw16 : w ^ 16 = u ^ 2 := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0]
        norm_num
      have hmin := neg_le_sq_sub (mul_nonneg hξ.le hh) hc0 hw0
      rw [hw16] at hmin
      have hL : segPairing g x (x + e₁ d) - h * w ≤ segLenPairing g x y := by
        have := (abs_le.1 hHx).1
        linarith
      have hFx : ‖(x : Rd d) - (y : Rd d)‖ ^ α + ξ * segLenPairing g x y - s ≤ F (x, y) := by
        have := (abs_le.1 hSx).1
        linarith
      have hξL : ξ * (faceMin d g - h * w) ≤ ξ * segLenPairing g x y :=
        mul_le_mul_of_nonneg_left (by linarith) hξ.le
      nlinarith
    linarith
  · -- upper bound
    have key : faceDist d F - 1 - s ≤ ξ * faceMin d g := by
      have hdiv : (faceDist d F - 1 - s) / ξ ≤ faceMin d g := by
        refine le_ciInf fun x => ?_
        rw [div_le_iff₀ hξ]
        have hx := x.2
        have h1 := faceDist_le F hF0 hx (add_e₁_mem_face hx)
        have h2 := hS x (mem_ball_of_mem_face hd1 hx) (x + e₁ d)
          (mem_ball_of_mem_face hd1 (add_e₁_mem_face hx))
        rw [norm_x_sub_add_e₁ hd1, Real.one_rpow, segLenPairing_add_e₁ hd1] at h2
        have := (abs_le.1 h2).2
        linarith
      rwa [div_le_iff₀ hξ, mul_comm] at hdiv
    linarith

/-! ## Measurability of the spatial sup error -/

/-- The double supremum over `x, y ∈ B̄_R` is the supremum over the product ball. -/
theorem iSup_pair_eq (R : ℝ) (f : Rd d × Rd d → ℝ≥0∞) :
    (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R), f (x, y)) =
      ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R), f q := by
  refine le_antisymm (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) (iSup₂_le fun q hq => ?_)
  · exact le_iSup₂_of_le (f := fun q (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) => f q)
      (x, y) ⟨hx, hy⟩ le_rfl
  · exact le_iSup₂_of_le q.1 hq.1 (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall (0 : Rd d) R) => f (q.1, y))
      q.2 hq.2 le_rfl)

/-- A supremum over a set of `|F_ω(q)|`, with `F_ω` a.s. continuous and every evaluation a.e.-measurable, is
a.e.-measurable (a.s. it is the supremum over a countable dense subset). -/
theorem aemeasurable_biSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Rd d × Rd d → ℝ}
    (hc : ∀ᵐ ω ∂μ, Continuous (F ω)) (hm : ∀ q, AEMeasurable (fun ω => F ω q) μ) (K : Set (Rd d × Rd d)) :
    AEMeasurable (fun ω => ⨆ (q : Rd d × Rd d) (_ : q ∈ K), ENNReal.ofReal |F ω q|) μ := by
  obtain ⟨T, hTc, hTK, hKT⟩ := TopologicalSpace.exists_countable_dense_subset K
  have hT : AEMeasurable (fun ω => ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|) μ :=
    AEMeasurable.biSup T hTc fun q _ =>
      ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable (hm q))
  refine hT.congr ?_
  filter_upwards [hc] with ω hω
  refine le_antisymm (biSup_mono fun q hq => hTK hq) ?_
  refine iSup₂_le fun q hq => ?_
  have hcont : Continuous fun q => ENNReal.ofReal |F ω q| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp hω)
  have hclosed : IsClosed {q | ENNReal.ofReal |F ω q| ≤ ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|} :=
    isClosed_le hcont continuous_const
  have hsub : T ⊆ {q | ENNReal.ofReal |F ω q| ≤ ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|} :=
    fun q hq => le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |F ω q|) q hq
  exact hclosed.closure_subset_iff.2 hsub (hKT hq)

/-- The good event of `segPairing_spec` (PG-SP) holds a.s. under `normLGFLaw d`. -/
theorem ae_good (hd : 2 ≤ d) : ∀ᵐ g ∂(normLGFLaw d), FaceMedian.Good d g := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  filter_upwards [(segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1] with g hg
  exact ⟨hg.1, hg.2⟩

/-- The spatial sup error is a.e.-measurable. -/
theorem aemeasurable_firstOrderSup (hd : 2 ≤ d) {ξ : ℝ} (hα : 0 ≤ ξ * distExp d ξ) {D : DistRd d → ContMetric d}
    (hD : Measurable D) (R : ℝ) :
    AEMeasurable (fun g => ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|)
      (normLGFLaw d) := by
  have e : (fun g => ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) =
      fun g => ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2| :=
    funext fun g => iSup_pair_eq R (fun q : Rd d × Rd d =>
      ENNReal.ofReal |(rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2|)
  rw [e]
  refine aemeasurable_biSup (F := fun g q =>
    (rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2) ?_ (fun q => ?_) _
  · filter_upwards [ae_good hd] with g hg
    exact ((rho D g).1.continuous.sub ((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ => Or.inr hα)).sub (continuous_const.mul hg.1)
  · refine (((p2_measurable_contMetric_apply (measurable_rho hD) q).sub measurable_const).sub
      (measurable_const.mul ?_)).aemeasurable
    exact measurable_const.mul (FaceMedian.measurable_segPairing q.1 q.2)

/-! ## From the two sups to the pointwise face bound -/

/-- The ENNReal form of the face bound: a.s.,
`|faceDist(ρ) − 1 − ξ M_d| ≤ S + K ξ^{16/15} Hol^{16/15}`, `K = (16 d²)^{1/15}`. -/
theorem ae_face_bound (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hα : 1 / 2 ≤ ξ * distExp d ξ)
    (D : DistRd d → ContMetric d) :
    ∀ᵐ g ∂(normLGFLaw d), ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * faceMin d g| ≤
      (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) d) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) d),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) +
      ENNReal.ofReal ((16 * (d : ℝ) ^ 2) ^ (1 / 15 : ℝ) * ξ ^ (16 / 15 : ℝ)) *
        (⨆ (a : Rd d × Rd d) (_ : a ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d)
          (b : Rd d × Rd d) (_ : b ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d) (_ : a ≠ b),
            ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ)))
          ^ (16 / 15 : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  filter_upwards [ae_good hd] with g hg
  set S := (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) d) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) d),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) with hSdef
  set Hol := (⨆ (a : Rd d × Rd d) (_ : a ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d)
          (b : Rd d × Rd d) (_ : b ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d) (_ : a ≠ b),
            ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ)))
    with hHdef
  set K : ℝ := (16 * (d : ℝ) ^ 2) ^ (1 / 15 : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hκ0 : 0 < K * ξ ^ (16 / 15 : ℝ) := by positivity
  by_cases hS : S = ∞
  · rw [hS, top_add]; exact le_top
  by_cases hH : Hol = ∞
  · rw [hH, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simpa using hκ0), add_top]
    exact le_top
  set s := S.toReal
  set h := Hol.toReal
  have hs : S = ENNReal.ofReal s := (ENNReal.ofReal_toReal hS).symm
  have hHh : Hol = ENNReal.ofReal h := (ENNReal.ofReal_toReal hH).symm
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  -- the two sup bounds in real form
  have hSb : ∀ x ∈ closedBall (0 : Rd d) d, ∀ y ∈ closedBall (0 : Rd d) d,
      |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| ≤ s := by
    intro x hx y hy
    have : ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| ≤ S :=
      le_iSup₂_of_le x hx (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall (0 : Rd d) d) =>
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|)
        y hy le_rfl)
    rwa [hs, ENNReal.ofReal_le_ofReal_iff hs0] at this
  have hHb : ∀ x ∈ cubeFace d 0, ∀ y ∈ cubeFace d 1,
      |segLenPairing g x y - segLenPairing g x (x + e₁ d)| ≤ h * ‖y - (x + e₁ d)‖ ^ (1 / 8 : ℝ) := by
    intro x hx y hy
    by_cases hxy : y = x + e₁ d
    · subst hxy; simp
    have hab : ((x, y) : Rd d × Rd d) ≠ (x, x + e₁ d) := fun he => hxy (Prod.ext_iff.1 he).2
    have hmem : ∀ z ∈ cubeFace d 0 ∪ cubeFace d 1, z ∈ closedBall (0 : Rd d) d := by
      rintro z (hz | hz) <;> exact mem_ball_of_mem_face hd1 hz
    have hA : ((x, y) : Rd d × Rd d) ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d :=
      ⟨hmem x (Or.inl hx), hmem y (Or.inr hy)⟩
    have hB : ((x, x + e₁ d) : Rd d × Rd d) ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d :=
      ⟨hmem x (Or.inl hx), hmem _ (Or.inr (add_e₁_mem_face hx))⟩
    have hdist : dist ((x, y) : Rd d × Rd d) (x, x + e₁ d) = ‖y - (x + e₁ d)‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_eq_right (norm_nonneg _)
    have hpos : 0 < dist ((x, y) : Rd d × Rd d) (x, x + e₁ d) ^ (1 / 8 : ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.2 hab) _
    have hle : ENNReal.ofReal (|segLenPairing g x y - segLenPairing g x (x + e₁ d)| /
        dist ((x, y) : Rd d × Rd d) (x, x + e₁ d) ^ (1 / 8 : ℝ)) ≤ Hol := by
      refine le_iSup₂_of_le (x, y) hA (le_iSup₂_of_le (x, x + e₁ d) hB ?_)
      exact le_iSup_of_le (f := fun (_ : ((x, y) : Rd d × Rd d) ≠ (x, x + e₁ d)) =>
        ENNReal.ofReal (|segLenPairing g x y - segLenPairing g x (x + e₁ d)| /
          dist ((x, y) : Rd d × Rd d) (x, x + e₁ d) ^ (1 / 8 : ℝ))) hab le_rfl
    rw [hHh, ENNReal.ofReal_le_ofReal_iff hh0, div_le_iff₀ hpos, hdist] at hle
    exact hle
  have hF0 : ∀ q, 0 ≤ (rho D g).1 q := fun q => ContMetric.nonneg _ q.1 q.2
  have hpt := face_pointwise hd hF0 hg hξ hα hh0 hSb hHb
  -- identify the error term
  have hE : ξ * h * (ξ * h / (1 / (16 * (d : ℝ) ^ 2))) ^ (1 / 15 : ℝ) =
      K * ξ ^ (16 / 15 : ℝ) * h ^ (16 / 15 : ℝ) := by
    have hξh : 0 ≤ ξ * h := mul_nonneg hξ.le hh0
    rw [div_div_eq_mul_div, div_one, Real.mul_rpow hξh (by positivity)]
    have h1 : ξ * h * (ξ * h) ^ (1 / 15 : ℝ) = (ξ * h) ^ (16 / 15 : ℝ) := by
      rw [show (16 / 15 : ℝ) = 1 + 1 / 15 by norm_num, Real.rpow_add' hξh (by norm_num), Real.rpow_one]
    calc ξ * h * ((ξ * h) ^ (1 / 15 : ℝ) * (16 * (d : ℝ) ^ 2) ^ (1 / 15 : ℝ))
        = (ξ * h * (ξ * h) ^ (1 / 15 : ℝ)) * (16 * (d : ℝ) ^ 2) ^ (1 / 15 : ℝ) := by ring
      _ = _ := by rw [h1, Real.mul_rpow hξ.le hh0, hK]; ring
  rw [hE] at hpt
  calc ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * faceMin d g|
      ≤ ENNReal.ofReal (s + K * ξ ^ (16 / 15 : ℝ) * h ^ (16 / 15 : ℝ)) := ENNReal.ofReal_le_ofReal hpt
    _ = S + ENNReal.ofReal (K * ξ ^ (16 / 15 : ℝ)) * Hol ^ (16 / 15 : ℝ) := by
      rw [ENNReal.ofReal_add hs0 (by positivity), ENNReal.ofReal_mul hκ0.le, hs, hHh,
        ENNReal.ofReal_rpow_of_nonneg hh0 (by norm_num)]

end Face

/-! ## The face expansion -/

/-- **PF-FACE** (F Corollary 8.2's face distance, PLAN-F D-5): uniformly over strong metrics at small `ξ`,
`faceDist(ρ) = 1 + ξ M_d + O_{L^p}(ξ^{1+θ})` with `θ = 1/16`, for every `p ≥ 1`. The two named hypotheses are the
planned statements of PF-510 (`firstOrder_sup_Lp`) and of PF-SP3 (`lemma21`, Hölder moments). -/
theorem faceDist_firstOrder_Lp (hd : 2 ≤ d) (h510 : Face.FirstOrderSupLpInput d)
    (hHol : Face.PairHolderMomentsInput d) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * faceMin d g| ^ p ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * ξ ^ ((1 + θ) * p)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨1 / 16, by norm_num, fun p hp => ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨ξ₁, C₁, hξ₁, hC₁⟩ := h510 d p hdR hp
  obtain ⟨C₂, hC₂⟩ := hHol d (16 / 15 * p) (by linarith) (by linarith)
  set K : ℝ := (16 * (d : ℝ) ^ 2) ^ (1 / 15 : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hsq : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  refine ⟨min ξ₁ (min 1 (1 / (2 * Real.sqrt (2 * d)))),
    (2 : ℝ) ^ (p - 1) * (max C₁ 0 + K ^ p * max C₂ 0), lt_min hξ₁ (lt_min one_pos (by positivity)), ?_⟩
  intro ξ hξ D hD
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : ξ ≤ ξ₁ := hξ.2.trans (min_le_left _ _)
  have hξle1 : ξ ≤ 1 := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξs : ξ ≤ 1 / (2 * Real.sqrt (2 * d)) := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα : 1 / 2 ≤ ξ * distExp d ξ := by
    have h1 := one_sub_sqrt_mul_le_phiXi (d := d) hd hξ0.le
    rw [phiXi_of_pos hξ0] at h1
    have : Real.sqrt (2 * d) * ξ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hξs
      linarith
    linarith
  -- the two sups
  set S : DistRd d → ℝ≥0∞ := fun g => ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) d) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) d),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| with hSdef
  set Hol : DistRd d → ℝ≥0∞ := fun g => ⨆ (a : Rd d × Rd d)
      (_ : a ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d)
      (b : Rd d × Rd d) (_ : b ∈ closedBall (0 : Rd d) d ×ˢ closedBall (0 : Rd d) d) (_ : a ≠ b),
        ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ)) with hHdef
  set κ : ℝ≥0∞ := ENNReal.ofReal (K * ξ ^ (16 / 15 : ℝ)) with hκ
  have hbound := Face.ae_face_bound hd hξ0 hα D
  have hSm : AEMeasurable (fun g => S g ^ p) (normLGFLaw d) :=
    (Face.aemeasurable_firstOrderSup hd (by linarith) hD.measurable (d : ℝ)).pow_const p
  have hS1 : ∫⁻ g, S g ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal (C₁ * ξ ^ ((1 + 1 / 16) * p)) :=
    hC₁ ξ ⟨hξ0, hξ1⟩ D hD
  have hH1 : ∫⁻ g, Hol g ^ (16 / 15 * p) ∂(normLGFLaw d) ≤ ENNReal.ofReal C₂ := hC₂
  calc ∫⁻ g, ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * faceMin d g| ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ g, (S g + κ * Hol g ^ (16 / 15 : ℝ)) ^ p ∂(normLGFLaw d) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound] with g hg
        exact ENNReal.rpow_le_rpow hg hp0.le
    _ ≤ ∫⁻ g, (2 : ℝ≥0∞) ^ (p - 1) * (S g ^ p + κ ^ p * Hol g ^ (16 / 15 * p)) ∂(normLGFLaw d) := by
        refine lintegral_mono fun g => ?_
        have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (S g) (κ * Hol g ^ (16 / 15 : ℝ)) hp
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul] at h
    _ = (2 : ℝ≥0∞) ^ (p - 1) * (∫⁻ g, S g ^ p ∂(normLGFLaw d) +
          κ ^ p * ∫⁻ g, Hol g ^ (16 / 15 * p) ∂(normLGFLaw d)) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hSm,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal (C₁ * ξ ^ ((1 + 1 / 16) * p)) + κ ^ p * ENNReal.ofReal C₂) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (max C₁ 0 + K ^ p * max C₂ 0) * ξ ^ ((1 + 1 / 16) * p)) := by
        have hξp : 0 < ξ ^ ((1 + 1 / 16) * p) := Real.rpow_pos_of_pos hξ0 _
        have hexp : ξ ^ (16 / 15 * p) ≤ ξ ^ ((1 + 1 / 16) * p) :=
          Real.rpow_le_rpow_of_exponent_ge hξ0 hξle1 (by nlinarith)
        have hκp : κ ^ p = ENNReal.ofReal (K ^ p * ξ ^ (16 / 15 * p)) := by
          rw [hκ, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, Real.mul_rpow hK0.le (by positivity),
            ← Real.rpow_mul hξ0.le]
        have h2 : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
          rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [hκp, h2, ← ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (ENNReal.ofReal (C₁ * ξ ^ ((1 + 1 / 16) * p)) +
              ENNReal.ofReal (K ^ p * ξ ^ (16 / 15 * p) * C₂))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (ENNReal.ofReal (max C₁ 0 * ξ ^ ((1 + 1 / 16) * p)) +
              ENNReal.ofReal (K ^ p * ξ ^ ((1 + 1 / 16) * p) * max C₂ 0)) := by
              refine mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)) _
              · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hξp.le
              · calc K ^ p * ξ ^ (16 / 15 * p) * C₂ ≤ K ^ p * ξ ^ (16 / 15 * p) * max C₂ 0 :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
                  _ ≤ K ^ p * ξ ^ ((1 + 1 / 16) * p) * max C₂ 0 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (le_max_right _ _)
          _ = _ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring

end SmallParameterAllDim.F
