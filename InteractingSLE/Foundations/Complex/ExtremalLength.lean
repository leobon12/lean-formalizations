/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QuantumZipper.Proofs.Analysis.Pushforward

/-!
# Extremal length: a minimal API and the length–area comparison

Packet PROVE-EXTLEN. The extremal-length facts used by the endpoint arguments of Astra's notes (ruling R35,
R39): Lemma 3.1 of `source/external/AstraIG1/ig1_additional_proofs.txt` (L1377–L1407, the annulus estimate
(ZE.9)) and the deterministic claim "`c_h → −∞`, `d_h → ∞` uniformly" in the constant-drift `|σ| < 1`
argument of `ig1_formalization_proofs.txt` (L1474–L1484). Both arguments are the same comparison: a family
of curves joining two boundary arcs must cross a thin annulus, so its extremal length is at least
`log (π/r)/(2π)` (the annulus metric `|z − p|⁻¹`); after a conformal change of coordinates the same family
contains the image of an explicit family of segments, so its extremal length is at most an explicit
constant (averaging over the segments and Cauchy–Schwarz). Textbook: [Law] §3.7 (p. 64), [Pom] §9.2
(pp. 196–200) (`planning/BOOKS.md`).

Curves are maps `ℝ → ℂ` parametrized on `(0, 1)`; their `ρ`-length is `∫₀¹ ρ(γ t) |γ'(t)| dt` (the
Fréchet derivative; the curves used here are differentiable on `(0, 1)`). Everything is computed in
`ℝ≥0∞`, so no integrability side conditions arise. Conformal invariance enters through the area formula
`∫_{φ(P)} ρ² = ∫_P ρ(φ)² |φ'|²` for an injective holomorphic `φ` (Mathlib's
`lintegral_image_eq_lintegral_abs_det_fderiv_mul` with QuantumZipper's `abs_det_fderiv_eq_normSq`), which
is the change-of-variables proof of conformal invariance used by the source ([Law] §3.7).

## Main definitions

* `curveLength ρ γ`, `area ρ`, `extremalLength Γ` (supremum over Borel `ρ` with `0 < A(ρ) < ∞`);
* `annulusMetric p r R`: `|z − p|⁻¹` on `r < |z − p| < R`;
* `paraSeg w₀ u v s t = w₀ + s u + t v`, `parallelogram w₀ u v`, `cross u v = Im (ū v)`.

## Main results

* `extremalLength_anti` (monotonicity), `div_area_le_extremalLength`;
* `area_annulusMetric`: `∫ ρ² = 2π log (R/r)`;
* `ofReal_log_div_le_curveLength`: a curve with a point outside `|z − p| = R` and a point inside
  `|z − p| = r` has annulus length `≥ log (R/r)`;
* `ofReal_log_div_le_extremalLength`: **annulus lower bound** `λ(Γ) ≥ log (R/r)/(2π)`;
* `sq_lintegral_curveLength_le`: **length–area inequality** for a conformal image of a parallelogram;
* `extremalLength_le_of_parallelogram`: **upper bound** `λ(Γ) ≤ |v|²/|u × v|`;
* `log_div_le_of_parallelogram_crossing`: **the comparison** `log (R/r) ≤ 2π |v|²/|u × v|`.

The strip consequences ((ZE.9) and the `c_h`, `d_h` bounds) are in `ExtremalLengthStrip.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace InteractingSLE.ExtremalLength

/-! ### Curve lengths, areas and extremal length -/

/-- The `ρ`-length `∫₀¹ ρ(γ t) |γ'(t)| dt` of a curve `γ` parametrized on `(0, 1)`. -/
def curveLength (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 1, ρ (γ t) * ‖deriv γ t‖ₑ

/-- The `ρ`-area `∫ ρ² dA`. -/
def area (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ρ z ^ 2

/-- The **extremal length** of a family `Γ` of curves parametrized on `(0, 1)` (Ahlfors; [Law] §3.7,
[Pom] §9.2): the supremum over Borel metrics `ρ` with `0 < A(ρ) < ∞` of `(inf_{γ ∈ Γ} L_ρ(γ))² / A(ρ)`. -/
def extremalLength (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨆ (ρ : ℂ → ℝ≥0∞) (_ : Measurable ρ) (_ : area ρ ≠ 0) (_ : area ρ ≠ ∞),
    (⨅ γ ∈ Γ, curveLength ρ γ) ^ 2 / area ρ

theorem div_area_le_extremalLength {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (h0 : area ρ ≠ 0) (htop : area ρ ≠ ∞) :
    (⨅ γ ∈ Γ, curveLength ρ γ) ^ 2 / area ρ ≤ extremalLength Γ :=
  le_iSup_of_le ρ (le_iSup_of_le hρ (le_iSup_of_le h0 (le_iSup_of_le htop le_rfl)))

/-- **Monotonicity**: a larger family has a smaller extremal length. -/
theorem extremalLength_anti {Γ Γ' : Set (ℝ → ℂ)} (h : Γ ⊆ Γ') :
    extremalLength Γ' ≤ extremalLength Γ := by
  refine iSup_mono fun ρ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => ?_
  exact ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le (biInf_mono h) 2) _

/-! ### The annulus metric -/

/-- The annulus metric: `|z − p|⁻¹` on the open annulus `r < |z − p| < R`, and `0` elsewhere. -/
def annulusMetric (p : ℂ) (r R : ℝ) (z : ℂ) : ℝ≥0∞ :=
  {z : ℂ | r < ‖z - p‖ ∧ ‖z - p‖ < R}.indicator (fun z => ENNReal.ofReal ‖z - p‖⁻¹) z

theorem isOpen_annulus (p : ℂ) (r R : ℝ) : IsOpen {z : ℂ | r < ‖z - p‖ ∧ ‖z - p‖ < R} := by
  have hc : Continuous fun z : ℂ => ‖z - p‖ := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem measurable_annulusMetric (p : ℂ) (r R : ℝ) : Measurable (annulusMetric p r R) :=
  (Measurable.ennreal_ofReal (by fun_prop)).indicator (isOpen_annulus p r R).measurableSet

theorem annulusMetric_of_mem {p z : ℂ} {r R : ℝ} (h1 : r < ‖z - p‖) (h2 : ‖z - p‖ < R) :
    annulusMetric p r R z = ENNReal.ofReal ‖z - p‖⁻¹ :=
  indicator_of_mem (show z ∈ {z : ℂ | r < ‖z - p‖ ∧ ‖z - p‖ < R} from ⟨h1, h2⟩) _

theorem annulusMetric_add (p z : ℂ) (r R : ℝ) :
    annulusMetric p r R (z + p) = annulusMetric 0 r R z := by
  simp only [annulusMetric, indicator, mem_ofPred_eq, add_sub_cancel_right, sub_zero]

/-- `∫_r^R dx/x = log (R/r)` as a lower Lebesgue integral. -/
theorem lintegral_inv_Ioo {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ x in Ioo r R, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (Real.log (R / r)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR,
      integral_inv_of_pos hr (hr.trans_le hrR)]
  · exact (ContinuousOn.integrableOn_Icc (a := r) (b := R) (continuousOn_inv₀.mono
      (fun x hx => (hr.trans_le hx.1).ne'))).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => (inv_pos.2
      (hr.trans hx.1)).le)

/-- `∫_{r < |z| < R} |z|⁻² dA = 2π log (R/r)`. -/
theorem area_annulusMetric (p : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    area (annulusMetric p r R) = ENNReal.ofReal (2 * π * Real.log (R / r)) := by
  have htrans : area (annulusMetric p r R) = ∫⁻ z, annulusMetric 0 r R z ^ 2 := by
    rw [area, ← lintegral_add_right_eq_self _ p]
    simp only [annulusMetric_add]
  rw [htrans, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  set g : ℝ → ℝ≥0∞ := (Ioo r R).indicator fun x => ENNReal.ofReal x⁻¹ with hg
  have hpt : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal q.1 • annulusMetric 0 r R (Complex.polarCoord.symm q) ^ 2 = g q.1 := by
    rintro ⟨x, θ⟩ ⟨hx, -⟩
    have hx0 : (0 : ℝ) < x := hx
    have hn : ‖Complex.polarCoord.symm (x, θ) - 0‖ = x := by
      rw [sub_zero, Complex.norm_polarCoord_symm, abs_of_pos hx0]
    simp only [annulusMetric, indicator, mem_ofPred_eq, hn, hg, mem_Ioo, smul_eq_mul]
    split_ifs with h
    · rw [← ENNReal.ofReal_pow (inv_nonneg.2 hx0.le), ← ENNReal.ofReal_mul hx0.le]
      congr 1
      field_simp
    · simp
  have hgm : Measurable g := (Measurable.ennreal_ofReal measurable_inv).indicator measurableSet_Ioo
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun q : ℝ × ℝ => g q.1) (hgm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hg, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (show Ioo r R ⊆ Ioi (0 : ℝ) from fun x hx => lt_trans hr hx.1), lintegral_inv_Ioo hr hrR,
    ← ENNReal.ofReal_mul (Real.log_nonneg ((one_le_div hr).2 hrR))]
  congr 1
  ring

/-! ### A curve crossing an annulus has annulus length at least `log (R/r)` -/

/-- A continuous function that goes from `≥ y` down to `≤ x` (`x < y`) on `[a, b]` crosses the band
`[x, y]` on a subinterval `[α, β]`: `f α = y`, `f β = x` and `x < f < y` on `(α, β)`. -/
theorem exists_crossing_down {f : ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hxy : x < y) (ha : y ≤ f a) (hb : f b ≤ x) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ f α = y ∧ f β = x ∧ ∀ t ∈ Ioo α β, x < f t ∧ f t < y := by
  set A := Icc a b ∩ f ⁻¹' Ici y with hA
  have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hAbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set α := sSup A with hα
  have hαA : α ∈ A := hAc.csSup_mem hAne hAbdd
  have hαb : α ≤ b := hαA.1.2
  have hfα : f α = y := by
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hαb (hf.mono (Icc_subset_Icc hαA.1.1 le_rfl))
      ⟨hb.trans hxy.le, hαA.2⟩
    have hcA : c ∈ A := ⟨⟨hαA.1.1.trans hc.1, hc.2⟩, by rw [mem_preimage, hfc]; exact mem_Ici.2 le_rfl⟩
    have hcα : c = α := le_antisymm (le_csSup hAbdd hcA) hc.1
    rw [← hcα, hfc]
  set B := Icc α b ∩ f ⁻¹' Iic x with hB
  have hBc : IsClosed B := (hf.mono (Icc_subset_Icc hαA.1.1 le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  have hBne : B.Nonempty := ⟨b, ⟨hαb, le_rfl⟩, hb⟩
  have hBbdd : BddBelow B := ⟨α, fun t ht => ht.1.1⟩
  set β := sInf B with hβ
  have hβB : β ∈ B := hBc.csInf_mem hBne hBbdd
  have hfβ : f β = x := by
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hβB.1.1
      (hf.mono (Icc_subset_Icc hαA.1.1 hβB.1.2)) ⟨hβB.2, by rw [hfα]; exact hxy.le⟩
    have hcB : c ∈ B := ⟨⟨hc.1, hc.2.trans hβB.1.2⟩, by rw [mem_preimage, hfc]; exact mem_Iic.2 le_rfl⟩
    have hcβ : c = β := le_antisymm hc.2 (csInf_le hBbdd hcB)
    rw [← hcβ, hfc]
  have hαβ : α < β := lt_of_le_of_ne hβB.1.1 (fun h => by rw [h] at hfα; linarith)
  refine ⟨α, β, hαA.1.1, hαβ, hβB.1.2, hfα, hfβ, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra hle
    push Not at hle
    exact absurd (csInf_le hBbdd ⟨⟨ht.1.le, ht.2.le.trans hβB.1.2⟩, hle⟩) (not_le.2 ht.2)
  · by_contra hle
    push Not at hle
    exact absurd (le_csSup hAbdd ⟨⟨hαA.1.1.trans ht.1.le, ht.2.le.trans hβB.1.2⟩, hle⟩)
      (not_le.2 ht.1)

/-- A continuous function on `[min t₀ t₁, max t₀ t₁]` with `f t₀ ≥ y` and `f t₁ ≤ x` (`x < y`) crosses
the band `[x, y]` on a subinterval `[α, β]` whose endpoint values are `x` and `y` (in some order). -/
theorem exists_crossing {f : ℝ → ℝ} {t₀ t₁ x y : ℝ} (hf : ContinuousOn f (uIcc t₀ t₁))
    (hxy : x < y) (h₀ : y ≤ f t₀) (h₁ : f t₁ ≤ x) :
    ∃ α β, α < β ∧ Icc α β ⊆ uIcc t₀ t₁ ∧
      ((f α = y ∧ f β = x) ∨ (f α = x ∧ f β = y)) ∧ ∀ t ∈ Ioo α β, x < f t ∧ f t < y := by
  rcases le_total t₀ t₁ with h | h
  · rw [uIcc_of_le h] at hf
    obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ := exists_crossing_down h hf hxy h₀ h₁
    refine ⟨α, β, h2, ?_, Or.inl ⟨h4, h5⟩, h6⟩
    rw [uIcc_of_le h]
    exact Icc_subset_Icc h1 h3
  · rw [uIcc_of_ge h] at hf
    have hg : ContinuousOn (fun t => f (-t)) (Icc (-t₀) (-t₁)) :=
      hf.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ :=
      exists_crossing_down (neg_le_neg h) hg hxy (by simpa using h₀) (by simpa using h₁)
    refine ⟨-β, -α, neg_lt_neg h2, ?_, Or.inr ⟨h5, by simpa using h4⟩, fun t ht => ?_⟩
    · rw [uIcc_of_ge h]
      exact Icc_subset_Icc (by linarith) (by linarith)
    · have := h6 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using this

/-- **The annulus lower bound for one curve.** A curve, differentiable on `(0, 1)`, that has a point
outside the circle `|z − p| = R` and a point inside the circle `|z − p| = r` (`0 < r < R`) has annulus
length at least `log (R/r)`. -/
theorem ofReal_log_div_le_curveLength {γ : ℝ → ℂ} {p : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (hR : R ≤ ‖γ t₀ - p‖) (hr₁ : ‖γ t₁ - p‖ ≤ r) :
    ENNReal.ofReal (Real.log (R / r)) ≤ curveLength (annulusMetric p r R) γ := by
  have hsub : uIcc t₀ t₁ ⊆ Ioo 0 1 := (ordConnected_Ioo.uIcc_subset ht₀ ht₁)
  have hfc : ContinuousOn (fun t => ‖γ t - p‖) (uIcc t₀ t₁) := fun t ht =>
    (((hγ t (hsub ht)).continuousAt.sub continuousAt_const).norm).continuousWithinAt
  obtain ⟨α, β, hαβ, hIcc, hend, hmid⟩ := exists_crossing hfc hrR hR hr₁
  have hIcc01 : Icc α β ⊆ Ioo 0 1 := hIcc.trans hsub
  -- the norm is at least `r` on `[α, β]`
  have hge : ∀ t ∈ Icc α β, r ≤ ‖γ t - p‖ := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; rcases hend with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'; rcases hend with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
    exact (hmid t ⟨h, h'⟩).1.le
  have hne : ∀ t ∈ Icc α β, γ t - p ≠ 0 := fun t ht h => by
    have := hge t ht; rw [h, norm_zero] at this; linarith
  set ψ : ℝ → ℝ := fun t => ‖deriv γ t‖ / ‖γ t - p‖ with hψ
  -- the length bound restricted to `(α, β)`
  have hK : ∫⁻ t in Ioo α β, ENNReal.ofReal (ψ t) ≤ curveLength (annulusMetric p r R) γ := by
    calc ∫⁻ t in Ioo α β, ENNReal.ofReal (ψ t)
        = ∫⁻ t in Ioo α β, annulusMetric p r R (γ t) * ‖deriv γ t‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          rw [annulusMetric_of_mem (hmid t ht).1 (hmid t ht).2]
          show ENNReal.ofReal (‖deriv γ t‖ / ‖γ t - p‖) = _
          rw [div_eq_mul_inv, mul_comm,
            ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)), ofReal_norm]
      _ ≤ curveLength (annulusMetric p r R) γ :=
          lintegral_mono_set (Ioo_subset_Icc_self.trans hIcc01)
  refine le_trans ?_ hK
  by_cases htop : ∫⁻ t in Ioo α β, ENNReal.ofReal (ψ t) = ∞
  · rw [htop]; exact le_top
  -- `ψ` is integrable on `[α, β]`
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Icc α β)) := by
    have h2 : ContinuousOn (fun t => ‖γ t - p‖) (Icc α β) := hfc.mono hIcc
    exact ((measurable_deriv γ).norm.aemeasurable.div
      (h2.aemeasurable measurableSet_Icc)).aestronglyMeasurable
  have hψnn : ∀ t, 0 ≤ ψ t := fun t => div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hψi : IntegrableOn ψ (Icc α β) := by
    refine ⟨hψm, ?_⟩
    rw [HasFiniteIntegral, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    simp_rw [Real.enorm_eq_ofReal (hψnn _)]
    exact lt_top_iff_ne_top.2 htop
  -- the logarithm of the squared distance and its derivative
  set G : ℝ → ℝ := fun t => Real.log (‖γ t - p‖ ^ 2) with hG
  set G' : ℝ → ℝ := fun t => 2 * inner ℝ (γ t - p) (deriv γ t) / ‖γ t - p‖ ^ 2 with hG'
  have hGd : ∀ t ∈ Icc α β, HasDerivAt G (G' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => γ s - p) (deriv γ t) t :=
      ((hγ t (hIcc01 ht)).hasDerivAt).sub_const p
    exact h1.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne t ht)))
  have hGc : ContinuousOn G (Icc α β) := fun t ht => (hGd t ht).continuousAt.continuousWithinAt
  have hG'le : ∀ t ∈ Icc α β, |G' t| ≤ 2 * ψ t := by
    intro t ht
    have hpos : 0 < ‖γ t - p‖ := norm_pos_iff.2 (hne t ht)
    rw [hG', hψ, abs_div, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < ‖γ t - p‖ ^ 2),
      div_le_iff₀ (by positivity)]
    have := abs_real_inner_le_norm (γ t - p) (deriv γ t)
    calc 2 * |inner ℝ (γ t - p) (deriv γ t)| ≤ 2 * (‖γ t - p‖ * ‖deriv γ t‖) := by gcongr
      _ = 2 * (‖deriv γ t‖ / ‖γ t - p‖) * ‖γ t - p‖ ^ 2 := by field_simp
  have hint2 : IntegrableOn (fun t => 2 * ψ t) (Icc α β) := hψi.const_mul 2
  have hup : G β - G α ≤ ∫ t in α..β, 2 * ψ t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hαβ.le hGc
      (fun t ht => (hGd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) hint2
      (fun t ht => (le_abs_self _).trans (hG'le t (Ioo_subset_Icc_self ht)))
  have hdown : (-G) β - (-G) α ≤ ∫ t in α..β, 2 * ψ t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hαβ.le hGc.neg
      (fun t ht => (hGd t (Ioo_subset_Icc_self ht)).neg.hasDerivWithinAt) hint2
      (fun t ht => (neg_le_abs _).trans (hG'le t (Ioo_subset_Icc_self ht)))
  have hlogs : Real.log (R / r) * 2 ≤ |G β - G α| := by
    have hR0 : 0 < R := hr.trans hrR
    have hval : ∀ c : ℝ, 0 < c → Real.log (c ^ 2) = 2 * Real.log c := fun c hc => by
      rw [Real.log_pow]; push_cast; ring
    rw [Real.log_div hR0.ne' hr.ne']
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [hG, h1, h2, hval R hR0, hval r hr]
      rw [abs_sub_comm, abs_of_nonneg] <;> nlinarith [Real.log_le_log hr hrR.le]
    · simp only [hG, h1, h2, hval R hR0, hval r hr]
      rw [abs_of_nonneg] <;> nlinarith [Real.log_le_log hr hrR.le]
  have hfin : Real.log (R / r) ≤ ∫ t in α..β, ψ t := by
    have habs : |G β - G α| ≤ ∫ t in α..β, 2 * ψ t := by
      rcases le_total 0 (G β - G α) with h | h
      · rw [abs_of_nonneg h]; exact hup
      · rw [abs_of_nonpos h]; simp only [Pi.neg_apply] at hdown; linarith
    rw [intervalIntegral.integral_const_mul] at habs
    linarith
  calc ENNReal.ofReal (Real.log (R / r)) ≤ ENNReal.ofReal (∫ t in α..β, ψ t) :=
        ENNReal.ofReal_le_ofReal hfin
    _ = ∫⁻ t in Ioo α β, ENNReal.ofReal (ψ t) := by
        rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal (hψi.mono_set Ioo_subset_Icc_self)
            (ae_of_all _ hψnn)]

/-! ### The length–area inequality for a conformal image of a parallelogram -/

/-- The cross product `u × v = Im (ū v)`: the signed area of the parallelogram spanned by `u`, `v`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The affine parametrization `z ↦ w₀ + Re z • u + Im z • v` of the parallelogram. -/
def paraMap (w₀ u v : ℂ) (z : ℂ) : ℂ := w₀ + (z.re • u + z.im • v)

/-- The segment `t ↦ w₀ + s u + t v` of the parallelogram family. -/
def paraSeg (w₀ u v : ℂ) (s t : ℝ) : ℂ := w₀ + (s • u + t • v)

/-- The unit square `{0 < Re z < 1, 0 < Im z < 1}`. -/
def unitSquare : Set ℂ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

/-- The open parallelogram `{w₀ + s u + t v : s, t ∈ (0, 1)}` swept by the segments `paraSeg`. -/
def parallelogram (w₀ u v : ℂ) : Set ℂ := paraMap w₀ u v '' unitSquare

theorem hasDerivAt_paraSeg (w₀ u v : ℂ) (s t : ℝ) : HasDerivAt (paraSeg w₀ u v s) v t := by
  have := ((hasDerivAt_id t).smul_const v).const_add (s • u)
  simp only [id, one_smul] at this
  exact this.const_add w₀

theorem paraSeg_mem_parallelogram {w₀ u v : ℂ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : paraSeg w₀ u v s t ∈ parallelogram w₀ u v :=
  ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩

/-- The linear part of `paraMap`. -/
def paraLin (u v : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Complex.reLm.smulRight u + Complex.imLm.smulRight v)

theorem paraLin_apply (u v z : ℂ) : paraLin u v z = z.re • u + z.im • v := rfl

theorem det_paraLin (u v : ℂ) : (paraLin u v).det = cross u v := by
  show LinearMap.det (Complex.reLm.smulRight u + Complex.imLm.smulRight v) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, cross]
  ring

theorem hasFDerivAt_paraMap (w₀ u v z : ℂ) : HasFDerivAt (paraMap w₀ u v) (paraLin u v) z :=
  (paraLin u v).hasFDerivAt.const_add w₀

theorem injective_paraMap {w₀ u v : ℂ} (hJ : cross u v ≠ 0) : Function.Injective (paraMap w₀ u v) := by
  intro z z' h
  have h' : (z.re - z'.re) • u + (z.im - z'.im) • v = 0 := by
    simp only [paraMap, add_right_inj] at h
    rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self]
  set a := z.re - z'.re
  set b := z.im - z'.im
  have h1 := congrArg Complex.re h'
  have h2 := congrArg Complex.im h'
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at h1 h2
  have ha : a * cross u v = 0 := by unfold cross; linear_combination v.im * h1 - v.re * h2
  have hb : b * cross u v = 0 := by unfold cross; linear_combination u.re * h2 - u.im * h1
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hJ
  have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right hJ
  exact Complex.ext (sub_eq_zero.1 ha0) (sub_eq_zero.1 hb0)

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  (measurableSet_Ioo.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

/-- **Cauchy–Schwarz** on a measure of total mass at most one, in `ℝ≥0∞`. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ univ ≤ 1)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hcs
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ x, f x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ univ ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ bot_le hcs 2
    _ = (∫⁻ x, f x ^ 2 ∂μ) * μ univ := by
        rw [mul_pow, hsq, hsq]
        simp_rw [ENNReal.rpow_two]
    _ ≤ ∫⁻ x, f x ^ 2 ∂μ := by
        calc (∫⁻ x, f x ^ 2 ∂μ) * μ univ ≤ (∫⁻ x, f x ^ 2 ∂μ) * 1 := by gcongr
          _ = _ := mul_one _

/-- **The length–area inequality** (the upper half of the extremal-length comparison, [Law] §3.7,
[Pom] §9.2, with the conformal invariance built in). Let `φ` be holomorphic and injective on an open
set containing the parallelogram `P = {w₀ + s u + t v : s, t ∈ (0, 1)}`, `u × v ≠ 0`. For every Borel
metric `ρ`, the average over `s ∈ (0, 1)` of the `ρ`-lengths of the image curves
`t ↦ φ (w₀ + s u + t v)` satisfies `(∫ L_ρ)² ≤ (|v|² / |u × v|) ∫_{φ(P)} ρ²`. -/
theorem sq_lintegral_curveLength_le {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U) {w₀ u v : ℂ} (hJ : cross u v ≠ 0)
    (hP : parallelogram w₀ u v ⊆ U) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ s in Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s)) ^ 2 ≤
      ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) * ∫⁻ z in φ '' parallelogram w₀ u v, ρ z ^ 2 := by
  set P := parallelogram w₀ u v with hPdef
  set F : ℂ → ℝ≥0∞ := fun w => ρ (φ w) * ‖deriv φ w‖ₑ with hF
  have hφd : ∀ w ∈ P, DifferentiableAt ℂ φ w := fun w hw => hφ.differentiableAt (hU.mem_nhds (hP hw))
  -- the derivative of an image curve
  have hseg : ∀ s t : ℝ, HasDerivAt (paraSeg w₀ u v s) v t := hasDerivAt_paraSeg w₀ u v
  have hlen : ∀ s ∈ Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s) =
      ∫⁻ t in Ioo (0 : ℝ) 1, F (paraSeg w₀ u v s t) * ‖v‖ₑ := by
    intro s hs
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hd : HasDerivAt (φ ∘ paraSeg w₀ u v s) (deriv φ (paraSeg w₀ u v s t) * v) t :=
      (hφd _ (paraSeg_mem_parallelogram hs ht)).hasDerivAt.comp t (hseg s t)
    rw [hd.deriv, enorm_mul, hF]
    simp only [Function.comp_apply, mul_assoc]
  -- measurability on the square
  set Q' : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1 with hQ'
  set K : ℝ × ℝ → ℝ≥0∞ := fun q => F (paraSeg w₀ u v q.1 q.2) with hK
  have hseg_c : Continuous fun q : ℝ × ℝ => paraSeg w₀ u v q.1 q.2 := by
    unfold paraSeg; fun_prop
  have hKm : AEMeasurable K (volume.restrict Q') := by
    have hc : ContinuousOn (fun q : ℝ × ℝ => φ (paraSeg w₀ u v q.1 q.2)) Q' := by
      intro q hq
      have hmem := paraSeg_mem_parallelogram (w₀ := w₀) (u := u) (v := v) hq.1 hq.2
      exact ((hφd _ hmem).continuousAt.comp (x := q) hseg_c.continuousAt).continuousWithinAt
    exact (hρ.comp_aemeasurable (hc.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))).mul
      ((measurable_deriv φ).comp hseg_c.measurable).enorm.aemeasurable
  have hKm' : AEMeasurable K ((volume.restrict (Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hKm
  have hvolQ' : volume.restrict Q' univ ≤ 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hQ', Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
    norm_num
  -- Tonelli and Cauchy–Schwarz
  have hstep1 : ∫⁻ s in Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s) =
      ‖v‖ₑ * ∫⁻ q in Q', K q := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hlen, hQ', Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ hKm', ← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_congr fun t => ?_
    rw [hK, mul_comm]
  have hstep2 : (∫⁻ q in Q', K q) ^ 2 ≤ ∫⁻ q in Q', K q ^ 2 := sq_lintegral_le hvolQ' hKm
  -- transport to the unit square in `ℂ`
  have hstep3 : ∫⁻ q in Q', K q ^ 2 = ∫⁻ z in unitSquare, F (paraMap w₀ u v z) ^ 2 := by
    rw [← (Complex.volume_preserving_equiv_real_prod).setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    rfl
  -- the affine change of variables
  have hAinj : InjOn (paraMap w₀ u v) unitSquare := (injective_paraMap hJ).injOn
  have hstep4 : ∫⁻ w in P, F w ^ 2 =
      ENNReal.ofReal |cross u v| * ∫⁻ z in unitSquare, F (paraMap w₀ u v z) ^ 2 := by
    rw [hPdef, parallelogram, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_unitSquare (fun z _ => (hasFDerivAt_paraMap w₀ u v z).hasFDerivWithinAt) hAinj,
      det_paraLin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the conformal change of variables
  have hPm : MeasurableSet P := measurable_image_of_fderivWithin measurableSet_unitSquare
    (fun z _ => (hasFDerivAt_paraMap w₀ u v z).hasFDerivWithinAt) hAinj
  have hstep5 : ∫⁻ z in φ '' P, ρ z ^ 2 = ∫⁻ w in P, F w ^ 2 := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hPm
      (fun w hw => ((hφd w hw).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
      (hinj.mono hP)]
    refine setLIntegral_congr_fun hPm fun w hw => ?_
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hφd w hw), hF, mul_pow,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
  have hJpos : 0 < |cross u v| := abs_pos.2 hJ
  have hcoef : ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) =
      ‖v‖ₑ ^ 2 * (ENNReal.ofReal |cross u v|)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hJpos, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, div_eq_mul_inv]
  calc (∫⁻ s in Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s)) ^ 2
      = ‖v‖ₑ ^ 2 * (∫⁻ q in Q', K q) ^ 2 := by rw [hstep1, mul_pow]
    _ ≤ ‖v‖ₑ ^ 2 * ∫⁻ z in unitSquare, F (paraMap w₀ u v z) ^ 2 := by
        rw [← hstep3]; gcongr
    _ = ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) * ∫⁻ z in φ '' P, ρ z ^ 2 := by
        rw [hcoef, hstep5, hstep4, mul_assoc, ← mul_assoc (ENNReal.ofReal |cross u v|)⁻¹,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hJpos) ENNReal.ofReal_ne_top, one_mul]

/-! ### Extremal-length bounds and the comparison -/

/-- **Upper bound by a conformal parallelogram** ("averaging over the segments and Cauchy–Schwarz"):
if `Γ` contains the image under `φ` of every segment `t ↦ w₀ + s u + t v`, `s ∈ (0, 1)`, then
`λ(Γ) ≤ |v|² / |u × v|`. -/
theorem extremalLength_le_of_parallelogram {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U) {w₀ u v : ℂ} (hJ : cross u v ≠ 0)
    (hP : parallelogram w₀ u v ⊆ U) {Γ : Set (ℝ → ℂ)}
    (hΓ : ∀ s ∈ Ioo (0 : ℝ) 1, φ ∘ paraSeg w₀ u v s ∈ Γ) :
    extremalLength Γ ≤ ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) := by
  refine iSup_le fun ρ => iSup_le fun hρ => iSup_le fun h0 => iSup_le fun htop => ?_
  set m := ⨅ γ ∈ Γ, curveLength ρ γ
  have hm : m ≤ ∫⁻ s in Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s) := by
    calc m = ∫⁻ _ in Ioo (0 : ℝ) 1, m := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hs => biInf_le _ (hΓ s hs)
  refine ENNReal.div_le_of_le_mul ?_
  calc m ^ 2 ≤ (∫⁻ s in Ioo (0 : ℝ) 1, curveLength ρ (φ ∘ paraSeg w₀ u v s)) ^ 2 :=
        pow_le_pow_left₀ bot_le hm 2
    _ ≤ ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) * ∫⁻ z in φ '' parallelogram w₀ u v, ρ z ^ 2 :=
        sq_lintegral_curveLength_le hU hφ hinj hJ hP hρ
    _ ≤ ENNReal.ofReal (‖v‖ ^ 2 / |cross u v|) * area ρ := by
        gcongr
        exact setLIntegral_le_lintegral _ _

/-- **Lower bound by the annulus metric**: if every curve of `Γ` is differentiable on `(0, 1)` and has
a point outside the circle `|z − p| = R` and a point inside the circle `|z − p| = r`, then
`λ(Γ) ≥ log (R/r) / (2π)`. -/
theorem ofReal_log_div_le_extremalLength {Γ : Set (ℝ → ℂ)} {p : ℂ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R)
    (hΓ : ∀ γ ∈ Γ, (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, R ≤ ‖γ t - p‖) ∧ (∃ t ∈ Ioo (0 : ℝ) 1, ‖γ t - p‖ ≤ r)) :
    ENNReal.ofReal (Real.log (R / r) / (2 * π)) ≤ extremalLength Γ := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have hA := area_annulusMetric p hr hrR.le
  have hApos : 0 < 2 * π * Real.log (R / r) := by positivity
  refine le_trans ?_ (div_area_le_extremalLength (measurable_annulusMetric p r R)
    (by rw [hA]; exact ENNReal.ofReal_ne_zero_iff.2 hApos) (by rw [hA]; exact ENNReal.ofReal_ne_top))
  have hm : ENNReal.ofReal (Real.log (R / r)) ≤ ⨅ γ ∈ Γ, curveLength (annulusMetric p r R) γ :=
    le_iInf₂ fun γ hγ => by
      obtain ⟨hd, ⟨t₀, ht₀, h₀⟩, ⟨t₁, ht₁, h₁⟩⟩ := hΓ γ hγ
      exact ofReal_log_div_le_curveLength hr hrR hd ht₀ ht₁ h₀ h₁
  rw [hA]
  refine le_trans ?_ (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le hm 2) _)
  rw [← ENNReal.ofReal_pow hlog.le, ← ENNReal.ofReal_div_of_pos hApos]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **The extremal-length comparison for a conformal parallelogram crossing an annulus.** Let `φ` be
holomorphic and injective on an open set containing the parallelogram `{w₀ + s u + t v : s, t ∈ (0, 1)}`
(`u × v ≠ 0`), and suppose that for every `s ∈ (0, 1)` the image curve `t ↦ φ (w₀ + s u + t v)` has a
point outside the circle `|z − p| = R` and a point inside the circle `|z − p| = r`, `0 < r < R`. Then
`log (R/r) ≤ 2π |v|² / |u × v|`. (Lower bound `log (R/r)/(2π)` by the annulus metric, upper bound
`|v|²/|u × v|` by averaging over the segments; [Law] §3.7, [Pom] §9.2.) -/
theorem log_div_le_of_parallelogram_crossing {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U) {w₀ u v : ℂ} (hJ : cross u v ≠ 0)
    (hP : parallelogram w₀ u v ⊆ U) {p : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcross : ∀ s ∈ Ioo (0 : ℝ) 1, (∃ t ∈ Ioo (0 : ℝ) 1, R ≤ ‖φ (paraSeg w₀ u v s t) - p‖) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, ‖φ (paraSeg w₀ u v s t) - p‖ ≤ r)) :
    Real.log (R / r) ≤ 2 * π * ‖v‖ ^ 2 / |cross u v| := by
  set Γ : Set (ℝ → ℂ) := (fun s => φ ∘ paraSeg w₀ u v s) '' Ioo 0 1 with hΓ
  have hlow := ofReal_log_div_le_extremalLength (Γ := Γ) (p := p) hr hrR (by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨fun t ht => ?_, hcross s hs⟩
    exact ((hφ.differentiableAt (hU.mem_nhds (hP (paraSeg_mem_parallelogram hs ht)))).hasDerivAt.comp
      t (hasDerivAt_paraSeg w₀ u v s t)).differentiableAt)
  have hup := extremalLength_le_of_parallelogram hU hφ hinj hJ hP (Γ := Γ)
    (fun s hs => ⟨s, hs, rfl⟩)
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)
  have hJpos : 0 < |cross u v| := abs_pos.2 hJ
  rw [div_le_iff₀ (by positivity)] at hle
  rw [le_div_iff₀ hJpos]
  calc Real.log (R / r) * |cross u v| ≤ (‖v‖ ^ 2 / |cross u v| * (2 * π)) * |cross u v| :=
        mul_le_mul_of_nonneg_right hle hJpos.le
    _ = 2 * π * ‖v‖ ^ 2 := by field_simp

end InteractingSLE.ExtremalLength
