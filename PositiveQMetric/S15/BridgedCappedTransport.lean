import PositiveQMetric.S15.BridgedCappedOccupation

/-!
# The capped Lemma 13.13 at every radius (IF-11's dilation transport, with the parent cap)

IF-11 reduces `I11ParentOccupationInput` (every radius) to its radius-one form by the dilation
`τ ↦ R⁻¹ P(lτ + a)` (`Interfaces.i11_parentOccupation_of_dilation`,
`i11_parentOccupation_of_profile`). The same transport works for parents of capped length: a
radius-`R` parent of length `≤ Lcap · l` becomes a radius-one parent of length `≤ Lcap`.

* `cappedParentOccupation_of_dilation`: IF-11's deterministic dilation, with the cap.
* `I11CappedParentOccupationInput p E c AH`: Lemma 13.13 at every radius for parents of length
  at most `A_H s_R(0)`, the parents of Lemma 13.29 ("of length at most `A_H s_r`", text
  line 4195), in the raw unit of a rescaling profile `c`.
* **`i11_cappedParentOccupation_of_profile`**: it follows from the radius-one capped input
  (`I11CappedUniformOccupationInput`, proved in `BridgedCappedOccupation` from
  `I11UniformShellDensityInput`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

section Dilation

variable {d : ℕ}

/-- **Deterministic dilation of the capped occupation** (IF-11's
`i11_parentOccupation_of_dilation`, with the parent length cap). -/
theorem cappedParentOccupation_of_dilation (A A' : ExtMetric (Space d)) {R l η κ Lcap : ℝ}
    (hR : 0 < R) (hl : 0 < l) (hA : ∀ x y, A (R • x, R • y) = ENNReal.ofReal l * A' (x, y))
    (hocc : CappedParentOccupation A' 1 η κ Lcap) :
    CappedParentOccupation A R η (κ * l) (Lcap * l) := by
  intro a b P hgeo hunit hcap ha hb w hw hw1 hw2 t₁ ht₁ t₂ ht₂ hd₁ hd₂
  set e := i11Dil (d := d) R hR.ne' with he_def
  have hAe : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y) := hA
  have hab : a ≤ b := hgeo.1.1
  set L : ℝ := (b - a) / l with hL_def
  have hlL : l * L = b - a := by rw [hL_def]; field_simp
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hl.le
  -- the shifted curve and the rescaled parent
  set f : ℝ → Space d := fun t => (P (t + a) : Space d) with hf_def
  let P' : ℝ → cappedConstraint (0 : Space d) 1 := fun τ =>
    ⟨R⁻¹ • (P (l * τ + a) : Space d), i11_mem_capped_one hR (P (l * τ + a)).2⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => e.symm (f (l * τ)) := rfl
  have hP'at : ∀ τ, (P' τ : Space d) = R⁻¹ • (P (l * τ + a) : Space d) := fun _ => rfl
  have htime : ∀ t, l * ((t - a) / l) + a = t := fun t => by field_simp; ring
  -- continuity of the shifted curve on `[0, b − a]`
  have hfcont : ContinuousOn (A.pt ∘ f) (Icc (l * 0) (l * L)) := by
    rw [mul_zero, hlL]
    have hmaps : MapsTo (fun t : ℝ => t + a) (Icc 0 (b - a)) (Icc a b) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hgeo.1.2.comp (continuous_id.add continuous_const).continuousOn hmaps
  -- lengths
  have hlen : ∀ s t, s ≤ t →
      A'.len (fun τ => (P' τ : Space d)) s t =
        ENNReal.ofReal l⁻¹ * A.len (fun t => (P t : Space d)) (l * s + a) (l * t + a) := by
    intro s t hst
    rw [hP'val, i11_len_equiv A A' e hl hAe f hst]
    congr 1
    exact len_comp_add A (fun t => (P t : Space d)) a (l * s) (l * t)
  -- the rescaled parent is a constrained geodesic
  have hgeo' : ConstrainedGeodesic A' (cappedConstraint (0 : Space d) 1) P' 0 L := by
    refine ⟨⟨hL0, ?_⟩, ?_⟩
    · rw [hP'val]
      exact i11_continuousOn_equiv A A' e hl hAe f hfcont
    · rw [hlen 0 L hL0, mul_zero, zero_add, hlL, sub_add_cancel, hgeo.2]
      unfold ExtMetric.internal
      have h0 : (P a : Space d) = e (P' 0 : Space d) := by
        rw [hP'at, mul_zero, zero_add, i11_dil_apply, smul_smul, mul_inv_cancel₀ hR.ne',
          one_smul]
      have hLb : (P b : Space d) = e (P' L : Space d) := by
        rw [hP'at, hlL, sub_add_cancel, i11_dil_apply, smul_smul, mul_inv_cancel₀ hR.ne',
          one_smul]
      rw [h0, hLb, ← i11_dil_image_capped hR, i11_internal_equiv A A' e hl hAe, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one,
        one_mul]
  -- unit speed
  have hunit' : HasUnitSpeedOn (A'.pt ∘ fun t => (P' t : Space d)) (Icc 0 L) := by
    refine hasUnitSpeedOn_Icc_iff'.mpr fun s t hs hst ht => ?_
    have h1 := hlen s t hst
    unfold ExtMetric.len at h1
    rw [h1, curveLength_of_hasUnitSpeedOn_Icc hunit
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
    ring
  -- radii and distances
  have hrad : ∀ τ, cubicalRadius ((P' τ : Space d) - 0) =
      R⁻¹ * cubicalRadius ((P (l * τ + a) : Space d) - 0) := fun τ => by
    rw [hP'at, i11_cubicalRadius_inv_smul hR]
  have hdist : ∀ τ σ, dist (P' τ : Space d) (P' σ : Space d) =
      R⁻¹ * dist (P (l * τ + a) : Space d) (P (l * σ + a) : Space d) := fun τ σ => by
    rw [hP'at, hP'at, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hmem : ∀ t ∈ Icc a b, (t - a) / l ∈ Icc 0 L := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hl.le, div_le_div_of_nonneg_right (by linarith [ht.2]) hl.le⟩
  have h0 : cubicalRadius ((P' 0 : Space d) - 0) = 1 / 2 := by
    rw [hrad, mul_zero, zero_add, ha]; field_simp
  have hL : cubicalRadius ((P' L : Space d) - 0) = 3 * 1 := by
    rw [hrad, hlL, sub_add_cancel, hb]; field_simp
  have hw1' : 1 ≤ cubicalRadius ((P' ((w - a) / l) : Space d) - 0) := by
    rw [hrad, htime]
    calc (1 : ℝ) = R⁻¹ * R := by field_simp
      _ ≤ R⁻¹ * cubicalRadius ((P w : Space d) - 0) := mul_le_mul_of_nonneg_left hw1 hRi.le
  have hw2' : cubicalRadius ((P' ((w - a) / l) : Space d) - 0) ≤ 2 * 1 := by
    rw [hrad, htime]
    calc R⁻¹ * cubicalRadius ((P w : Space d) - 0) ≤ R⁻¹ * (2 * R) :=
          mul_le_mul_of_nonneg_left hw2 hRi.le
      _ = 2 * 1 := by field_simp
  have hηR : R⁻¹ * (η * R) = η * 1 := by field_simp
  have hd₁' : dist (P' ((t₁ - a) / l) : Space d) (P' ((w - a) / l)) < η * 1 := by
    rw [hdist, htime, htime, ← hηR]
    exact mul_lt_mul_of_pos_left hd₁ hRi
  have hd₂' : dist (P' ((t₂ - a) / l) : Space d) (P' ((w - a) / l)) < η * 1 := by
    rw [hdist, htime, htime, ← hηR]
    exact mul_lt_mul_of_pos_left hd₂ hRi
  have hcap' : L - 0 ≤ Lcap := by
    rw [sub_zero, hL_def, div_le_iff₀ hl]; linarith
  have key := hocc 0 L P' hgeo' hunit' hcap' h0 hL ((w - a) / l) (hmem w hw) hw1' hw2'
    ((t₁ - a) / l) (hmem t₁ ht₁) ((t₂ - a) / l) (hmem t₂ ht₂) hd₁' hd₂'
  have : (t₂ - a) / l - (t₁ - a) / l = (t₂ - t₁) / l := by ring
  rw [this, div_lt_iff₀ hl] at key
  linarith

end Dilation

variable {p : Parameters}

/-- **Lemma 13.13 at every radius for capped parents** (the parents of Lemma 13.29 have length at
most `A_H s_R(0)`), in the raw unit of the profile `c`. -/
def I11CappedParentOccupationInput (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (AH : ℝ) : Prop :=
  ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
    i11Law p {h | ¬ CappedParentOccupation (i11Metric E h) R η (κ * i11RawUnit p c R 0 h)
      (AH * i11RawUnit p c R 0 h)} ≤ ENNReal.ofReal (q / 8)

/-- **The capped occupation at every radius from its radius-one form**, for a rescaling profile
(IF-11's `i11_parentOccupation_of_profile`, with the cap). -/
theorem i11_cappedParentOccupation_of_profile (hU : I11CappedUniformOccupationInput p)
    {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {AH : ℝ} (hAH : 0 ≤ AH) :
    I11CappedParentOccupationInput p E c AH := by
  intro q κ hq hκ
  obtain ⟨η, hη, hunif⟩ := hU q κ AH hq hκ hAH
  refine ⟨η, hη, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, hE'p, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ CappedParentOccupation (i11Metric E h) R η (κ * i11RawUnit p c R 0 h)
        (AH * i11RawUnit p c R 0 h)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ CappedParentOccupation (i11Metric E' g) 1 η κ AH}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        have hl : 0 < c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) :=
          mul_pos hcR (Real.exp_pos _)
        refine cappedParentOccupation_of_dilation (i11Metric E h)
          (i11Metric E' (s19NormalizedDilation p R h)) hR hl (fun x y => ?_) hgood
        change E h (R • x, R • y) = _ * E' (s19NormalizedDilation p R h) (x, y)
        rw [hh x y, ← mul_assoc, ← ENNReal.ofReal_mul hcR.le]
        rfl
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ CappedParentOccupation (i11Metric E' g) 1 η κ AH} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ CappedParentOccupation (i11Metric E' g) 1 η κ AH} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (q / 8) := hunif E' hE'c hE'p

/-- **The capped occupation at every radius**, from XFER-1's bundle, the shell-density input and
a rescaling profile. -/
theorem i11_cappedParentOccupation (H : XferS11Inputs p) (hS : I11UniformShellDensityInput p)
    {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {AH : ℝ} (hAH : 0 ≤ AH) :
    I11CappedParentOccupationInput p E c AH :=
  i11_cappedParentOccupation_of_profile (i11_cappedUniformOccupation H hS) hc hAH

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.cappedParentOccupation_of_dilation
#print axioms PositiveQMetric.S15.i11_cappedParentOccupation_of_profile
#print axioms PositiveQMetric.S15.i11_cappedParentOccupation
