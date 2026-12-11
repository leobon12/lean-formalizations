import LBMHigherDim.Cone.Passage
import LBMHigherDim.Field.Zoom
import Mathlib

/-!
# The zoomed field at the first passage (blueprint L5, proof of Theorem D; Lemma L5.15(c))

* `sInf_drift_le_eq_firstPassage`: on sublinear paths the first entrance into `(−∞, −b]` (`zoomPassage`) is GMCTilings'
  first hitting time `firstPassage` (Definition L5.1(f)).
* `radialDist_sub_logDist`: `R⁰[X] − β log|·| = R^β[X]`.
* `zoom_eq_radialDist_add` (the identity of the proof of Theorem D): for `S` sublinear, `σ = σ_b(S)`, `r = e^{−σ}` and any `G`,
  `(R⁰[S] + G)(r ·) − β log|·| + (β − Q)σ + b = R^β[R_b S] + G(r ·)` (`Q = κ + β`), from GMCTilings' `coneMove_radialDist_add`.
* `restrictTo_radialDist_freezeAt` (Lemma L5.15(c)): on `B(0,R)`, `R^β[S]` depends on `S` only through `S|_{[−log R, ∞)}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Cone HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The first entrance of the drifted path into `(−∞, −b]` is its first hitting time of `−b`, on sublinear paths. -/
theorem sInf_drift_le_eq_firstPassage {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (b : ℝ) :
    sInf {t : ℝ | S t - κ * t + b ≤ 0} = firstPassage κ S b := by
  refine IsLeast.csInf_eq ⟨?_, fun t ht => ?_⟩
  · have := drift_firstPassage hκ hS b
    simp only [drift] at this
    show S (firstPassage κ S b) - κ * firstPassage κ S b + b ≤ 0
    linarith
  · by_contra hlt
    have := drift_gt_of_lt_firstPassage hκ hS (not_le.1 hlt)
    simp only [drift] at this
    have ht' : S t - κ * t + b ≤ 0 := ht
    linarith

/-- `R⁰[X] − β log|·| = R^β[X]` for a sublinear path `X`. -/
theorem radialDist_sub_logDist (hd : 1 ≤ d) {X : C(ℝ, ℝ)} (hX : IsSublinear X) (β : ℝ) :
    (radialDist 0 X : DistRd d) - β • logDist d 0 = radialDist β X := by
  have h0 := locallyIntegrable_radialFun (d := d) hd 0 hX
  have hβ := locallyIntegrable_radialFun (d := d) hd β hX
  have hl : LocallyIntegrable (fun x : Rd d => Real.log ‖x‖) volume := markov_locallyIntegrable_log_norm hd
  ext φ
  have e1 : ((radialDist 0 X : DistRd d) - β • logDist d 0) φ = (radialDist 0 X : DistRd d) φ - β * logDist d 0 φ := rfl
  rw [e1, logDist_apply hd, radialDist, radialDist, Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 h0),
    Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hβ)]
  have i0 : Integrable (fun x => φ x • radialValue 0 X ‖x‖) volume :=
    h0.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have il : Integrable (fun x => φ x • Real.log ‖x‖) volume :=
    hl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have il' : Integrable (fun x => β * (φ x * Real.log ‖x‖)) volume := by
    simpa [smul_eq_mul] using il.const_mul β
  simp only [sub_zero]
  rw [← integral_const_mul, ← integral_sub i0 il']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [radialValue, smul_eq_mul]
  ring

/-- **The identity of the proof of Theorem D.** -/
theorem zoom_eq_radialDist_add (hd : 1 ≤ d) {κ Q β : ℝ} (hκ : 0 < κ) (hQ : Q = κ + β) {S : C(ℝ, ℝ)}
    (hS : IsSublinear S) (b : ℝ) (G : DistRd d) :
    addConst (affineComp (Real.exp (-firstPassage κ S b)) 0 (radialDist 0 S + G) - β • logDist d 0)
        ((β - Q) * firstPassage κ S b + b) =
      radialDist β (recenter κ b S) + affineComp (Real.exp (-firstPassage κ S b)) 0 G := by
  set σ := firstPassage κ S b with hσ
  have key := coneMove_radialDist_add (α := 0) (Q := κ) hd hκ hS b (by ring) G
  rw [← hσ] at key
  have hc : (β - Q) * σ + b = κ * Real.log (Real.exp (-σ)) + b := by rw [Real.log_exp, hQ]; ring
  have e : addConst (affineComp (Real.exp (-σ)) 0 (radialDist 0 S + G) - β • logDist d 0) ((β - Q) * σ + b) =
      coneMove κ 0 (Real.exp (-σ)) b (radialDist 0 S + G) - β • logDist d 0 := by
    rw [coneMove, hc]
    set A : DistRd d := affineComp (Real.exp (-σ)) 0 (radialDist 0 S + G) with hA
    set B : DistRd d := β • logDist d 0 with hB
    ext φ
    have e1 : addConst (A - B) (κ * Real.log (Real.exp (-σ)) + b) φ =
        (A - B) φ + (κ * Real.log (Real.exp (-σ)) + b) * ∫ x, φ x := addConst_apply _ _ _
    have e2 : (addConst A (κ * Real.log (Real.exp (-σ)) + b) - B) φ =
        addConst A (κ * Real.log (Real.exp (-σ)) + b) φ - B φ := rfl
    have e3 : (A - B) φ = A φ - B φ := rfl
    rw [e1, e2, e3, addConst_apply]
    ring
  rw [e, key]
  have hR := radialDist_sub_logDist (d := d) hd (IsSublinear.recenter (κ := κ) hS b) β
  rw [← hR]
  abel

/-- `R^β[S]` and `R^β[freezeAt T S]` agree on `B(0, R)`, `T = −log R` (sublinear `S`). -/
theorem restrictTo_radialDist_freezeAt (hd : 1 ≤ d) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (β R : ℝ) :
    restrictTo (ballOpens d R) (radialDist β S : DistRd d) =
      restrictTo (ballOpens d R) (radialDist β (freezeAt (-Real.log R) S) : DistRd d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := locallyIntegrable_radialFun (d := d) hd β hS
  have h2 := locallyIntegrable_radialFun (d := d) hd β (isSublinear_freezeAt hS (-Real.log R))
  ext φ
  show (radialDist β S : DistRd d) (TestFunction.monoCLM ℝ φ) =
    (radialDist β (freezeAt (-Real.log R) S) : DistRd d) (TestFunction.monoCLM ℝ φ)
  rw [radialDist, radialDist, Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 h1),
    Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 h2)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
  by_cases hxR : x ∈ Metric.ball (0 : Rd d) R
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hlt : ‖x‖ < R := by simpa using hxR
    have hlog : -Real.log R ≤ -Real.log ‖x‖ := neg_le_neg (Real.log_le_log hpos hlt.le)
    simp only [radialValue, freezeAt_apply, max_eq_left hlog]
  · have h0 : (TestFunction.monoCLM ℝ φ : TestRd d) x = 0 := by
      have := φ.zero_on_compl (show x ∈ ((ballOpens d R : Set (Rd d)))ᶜ from hxR)
      simp only [TestFunction.monoCLM_apply] at this ⊢
      split_ifs
      · simpa using this
      · rfl
    simp only [h0, zero_smul]

end LBMHigherDim
