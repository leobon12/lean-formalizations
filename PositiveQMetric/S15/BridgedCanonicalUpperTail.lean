import PositiveQMetric.S15.BridgedProfileDoubling

/-!
# PR-SV-15 round 4: the canonical upper tail from Theorem 11.1(3)

`CanonicalPointUpperTailInput` holds for the transfer bundle (`canonicalPointUpperTail_of_xfer`):

* **`canonical_pair_tail`**: for points at distance `≤ δ₀` (and `> 0`) in a ball of radius `R`,
  every canonical rule satisfies `P(E'(x,y) > t) ≤ C dist(x,y)^β / t^q`. The limit metric is
  below the `liminf` of the prelimit metrics along the constant sequence (epi-convergence), so the
  bad event lies, a.s. on the coupling, in `{t^q ≤ liminf_n D_n(x,y)^q}`; Fatou and the
  prelimit moments of Theorem 11.1(3) (`pointMoment_of_internal XferS11Inputs.I3`) bound it.
* **`canonicalPointUpperTail_of_xfer`**: chain `u` to `v` through `N` equally spaced points
  (`N ≥ 2L/δ₀`), with the triangle inequality and a union bound.

Hence IF-11's rescaling profiles are comparable from XFER-1 alone
(**`profileComparable_of_rescaling_xfer`**), and IF-11's pair has its capped span envelopes with
the bundle's own common profile with no (13.2) input
(**`i11_cappedSpanEnvelope_pair_of_xfer`**, `d = 3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly

attribute [local instance] epigraphBorel

/-- **The pair tail for close points, uniformly over canonical rules** (Theorem 11.1(3) and
Fatou). -/
theorem canonical_pair_tail {p : Parameters} (H : Interfaces.XferS11Inputs p) (R : ℝ) :
    ∃ q β Cm δ₀ : ℝ, 0 < q ∧ 0 < β ∧ 0 ≤ Cm ∧ 0 < δ₀ ∧
      ∀ E' : Rule p, Canonical p E' → ∀ x y : Space p.d, ‖x‖ ≤ R → ‖y‖ ≤ R →
        0 < dist x y → dist x y ≤ δ₀ → ∀ t : ℝ, 0 < t →
          Interfaces.i11Law p {g | ENNReal.ofReal t < E' g (x, y)} ≤
            ENNReal.ofReal (Cm * dist x y ^ β) / ENNReal.ofReal t ^ q := by
  obtain ⟨q, β, Cm, δ₀, ε₀, hq, hβ, hCm, hδ₀, hε₀, hmom⟩ :=
    S11.pointMoment_of_internal H.I3 R
  refine ⟨q, β, Cm, δ₀, hq, hβ, hCm, hδ₀, fun E' hE' x y hx hy hxy0 hxyδ t ht => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hE'
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  set B : ℝ≥0∞ := ENNReal.ofReal (Cm * dist x y ^ β) with hBdef
  have hεc : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hε
  have hev : ∀ᶠ n in atTop, (ε n).1 < dist x y ∧ (ε n).1 ≤ ε₀ :=
    (hεc.eventually (gt_mem_nhds hxy0)).and (hεc.eventually (ge_mem_nhds hε₀))
  set F : ℕ → C.Ω → ℝ≥0∞ := fun n ω =>
    normalizedLFPP p (ε n) (C.fields n ω) (x, y) ^ q with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((S11.measurable_normalizedLFPP_field p _ (x, y)).comp (hfields n).1).pow_const q
  have hFint : ∀ᶠ n in atTop, ∫⁻ ω, F n ω ∂C.P ≤ B := by
    filter_upwards [hev] with n hn
    have h1 := hmom x y hx hy hxy0 hxyδ (ε n) hn.1 hn.2
    calc ∫⁻ ω, F n ω ∂C.P
        = ∫⁻ h, normalizedLFPP p (ε n) h (x, y) ^ q ∂(C.P.map (C.fields n)) := by
          rw [lintegral_map ((S11.measurable_normalizedLFPP_field p _ _).pow_const q)
            (hfields n).1]
      _ = ∫⁻ h, normalizedLFPP p (ε n) h (x, y) ^ q ∂(S11.fieldLaw p) := by
          rw [(hfields n).2]; rfl
      _ ≤ B := h1
  have hliminf : ∫⁻ ω, liminf (fun n => F n ω) atTop ∂C.P ≤ B :=
    (lintegral_liminf_le' fun n => (hFm n).aemeasurable).trans
      (liminf_le_of_frequently_le' hFint.frequently)
  -- the measurable bad set
  set T : Set (Distribution p.d) := (fun g => epi (E' g)) ⁻¹'
    Appendix.EpigraphFun.miss {(x, y)} (ENNReal.ofReal t) with hT
  have hTm : MeasurableSet T :=
    hB (Appendix.EpigraphFun.isOpen_miss isCompact_singleton _).measurableSet
  have hsub : {g | ENNReal.ofReal t < E' g (x, y)} ⊆ T := by
    intro g hg z hz
    rw [mem_singleton_iff] at hz
    subst hz
    exact hg
  have hne : ENNReal.ofReal t ^ q ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
  have hnt : ENNReal.ofReal t ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  calc Interfaces.i11Law p {g | ENNReal.ofReal t < E' g (x, y)}
      ≤ Interfaces.i11Law p T := measure_mono hsub
    _ = C.P (C.field ⁻¹' T) := by
        rw [show Interfaces.i11Law p = C.P.map C.field from hlaw.symm,
          Measure.map_apply hfield hTm]
    _ ≤ C.P {ω | ENNReal.ofReal t ^ q ≤ liminf (fun n => F n ω) atTop} := by
        refine measure_mono_ae ?_
        filter_upwards [hconv, hEC] with ω hω hEω hTω
        have h1 : ENNReal.ofReal t < C.metric ω (x, y) := by
          have h2 : ENNReal.ofReal t < epi (E' (C.field ω)) (x, y) := hTω (x, y) (mem_singleton _)
          rw [hEω] at h2
          exact h2
        have hle : C.metric ω (x, y) ≤
            liminf (fun n => normalizedLFPP p (ε n) (C.fields n ω) (x, y)) atTop :=
          hω.2.1 (fun _ => (x, y)) (x, y) tendsto_const_nhds
        have hpow : (liminf (fun n => normalizedLFPP p (ε n) (C.fields n ω) (x, y))
            atTop) ^ q = liminf (fun n => F n ω) atTop :=
          (ENNReal.monotone_rpow_of_nonneg hq.le).map_liminf_of_continuousAt _
            (ENNReal.continuous_rpow_const.continuousAt)
        change ENNReal.ofReal t ^ q ≤ liminf (fun n => F n ω) atTop
        rw [← hpow]
        exact ENNReal.rpow_le_rpow (h1.le.trans hle) hq.le
    _ ≤ (∫⁻ ω, liminf (fun n => F n ω) atTop ∂C.P) / ENNReal.ofReal t ^ q :=
        meas_ge_le_lintegral_div (Measurable.liminf hFm).aemeasurable hne hnt
    _ ≤ B / ENNReal.ofReal t ^ q := ENNReal.div_le_div_right hliminf _

/-- **The canonical upper tail from XFER-1** (chaining the pair tail). -/
theorem canonicalPointUpperTail_of_xfer {p : Parameters} (H : Interfaces.XferS11Inputs p) :
    CanonicalPointUpperTailInput p := by
  intro L q0 hq0
  have := s19_normLGFLaw_prob p
  obtain ⟨q, β, Cm, δ₀, hq, hβ, hCm, hδ₀, htail⟩ := canonical_pair_tail H L
  set L' : ℝ := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  obtain ⟨N, hN0, hNδ⟩ : ∃ N : ℕ, 0 < N ∧ 2 * L' / δ₀ ≤ N :=
    ⟨⌈2 * L' / δ₀⌉₊ + 1, by omega, by
      have := Nat.le_ceil (2 * L' / δ₀); push_cast; linarith⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  set B0 : ℝ := Cm * δ₀ ^ β with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set m : ℝ := ((N : ℝ) * B0 / q0 + 1) ^ (1 / q) with hm
  have hden : 0 < (N : ℝ) * B0 / q0 + 1 := by positivity
  have hm0 : 0 < m := Real.rpow_pos_of_pos hden _
  have hmq : m ^ q = (N : ℝ) * B0 / q0 + 1 := by
    rw [hm, ← Real.rpow_mul hden.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  refine ⟨N * m, by positivity, fun E' hE' u v hu hv => ?_⟩
  -- the chain `w_i = u + (i/N)(v - u)`
  set w : ℕ → Space p.d := fun i => u + ((i : ℝ) / N) • (v - u) with hw
  have hw0 : w 0 = u := by simp [hw]
  have hwN : w N = v := by
    simp only [hw, div_self hNr.ne', one_smul]
    abel
  have hwnorm : ∀ i, i ≤ N → ‖w i‖ ≤ L := by
    intro i hi
    set s : ℝ := (i : ℝ) / N with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hNr]; exact_mod_cast hi
    have e : w i = (1 - s) • u + s • v := by
      simp only [hw, ← hs, smul_sub, sub_smul, one_smul]
      abel
    rw [e]
    calc ‖(1 - s) • u + s • v‖ ≤ ‖(1 - s) • u‖ + ‖s • v‖ := norm_add_le _ _
      _ = (1 - s) * ‖u‖ + s * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * L + s * L := by gcongr
      _ = L := by ring
  have hwdist : ∀ i, dist (w i) (w (i + 1)) = 1 / N * ‖v - u‖ := by
    intro i
    have e : w i - w (i + 1) = (-(1 / (N : ℝ))) • (v - u) := by
      simp only [hw, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [dist_eq_norm, e, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  have hδ : 1 / N * ‖v - u‖ ≤ δ₀ := by
    have h1 : ‖v - u‖ ≤ 2 * L' := by
      have := norm_sub_le v u
      have := le_max_left L 0
      linarith
    have h2 : 2 * L' ≤ N * δ₀ := by
      rw [div_le_iff₀ hδ₀] at hNδ; linarith
    rw [one_div, inv_mul_le_iff₀ hNr]
    linarith
  -- the triangle inequality along the chain
  have hchain : ∀ g : Distribution p.d, ∀ k : ℕ, (Interfaces.i11Metric E' g) (w 0, w k) ≤
      ∑ i ∈ Finset.range k, (Interfaces.i11Metric E' g) (w i, w (i + 1)) := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        exact (ExtMetric.triangle _ _ (w k) _).trans (add_le_add ih le_rfl)
  -- the bad sets
  set bad : ℕ → Set (Distribution p.d) := fun i =>
    {g | ENNReal.ofReal m < E' g (w i, w (i + 1))} with hbad
  have hsub : {g | ENNReal.ofReal (N * m) < E' g (u, v)} ⊆ ⋃ i ∈ Finset.range N, bad i := by
    intro g hg
    by_contra hno
    simp only [mem_iUnion, not_exists, Finset.mem_range, hbad, mem_ofPred_eq, not_lt] at hno
    have hle : E' g (u, v) ≤ ENNReal.ofReal (N * m) := by
      calc E' g (u, v) = (Interfaces.i11Metric E' g) (w 0, w N) := by rw [hw0, hwN]; rfl
        _ ≤ ∑ i ∈ Finset.range N, (Interfaces.i11Metric E' g) (w i, w (i + 1)) := hchain g N
        _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal m :=
            Finset.sum_le_sum fun i hi => hno i (Finset.mem_range.mp hi)
        _ = ENNReal.ofReal (N * m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact absurd hg (not_lt.mpr hle)
  have hbadP : ∀ i, i < N → Interfaces.i11Law p (bad i) ≤ ENNReal.ofReal (B0 / m ^ q) := by
    intro i hi
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (w i) (w (i + 1))) with h0 | hpos
    · have heq : w i = w (i + 1) := dist_eq_zero.mp h0.symm
      have hempty : bad i = ∅ := by
        ext g
        simp only [hbad, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        rw [heq]
        exact (ExtMetric.self (Interfaces.i11Metric E' g) _).le.trans zero_le
      rw [hempty, measure_empty]
      exact zero_le
    · refine (htail E' hE' (w i) (w (i + 1)) (hwnorm i hi.le) (hwnorm (i + 1) hi) hpos
        ((hwdist i).trans_le hδ) m hm0).trans ?_
      rw [ENNReal.ofReal_rpow_of_pos hm0, ← ENNReal.ofReal_div_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg ((hwdist i).trans_le hδ) hβ.le) hCm
  calc Interfaces.i11Law p {g | ENNReal.ofReal (N * m) < E' g (u, v)}
      ≤ Interfaces.i11Law p (⋃ i ∈ Finset.range N, bad i) := measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range N, Interfaces.i11Law p (bad i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (B0 / m ^ q) :=
        Finset.sum_le_sum fun i hi => hbadP i (Finset.mem_range.mp hi)
    _ = ENNReal.ofReal (N * (B0 / m ^ q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal q0 := by
        apply ENNReal.ofReal_le_ofReal
        rw [hmq, ← mul_div_assoc, div_le_iff₀ hden]
        have : q0 * ((N : ℝ) * B0 / q0 + 1) = N * B0 + q0 := by field_simp
        linarith

/-- **IF-11's rescaling profiles are comparable, from XFER-1 alone.** -/
theorem profileComparable_of_rescaling_xfer {p : Parameters} (H : Interfaces.XferS11Inputs p)
    {E : Rule p} {c : ℝ → ℝ} (hc : Interfaces.I11RescalingProfile p E c) :
    ProfileComparableInput c :=
  profileComparable_of_rescaling H (canonicalPointUpperTail_of_xfer H) hc

/-- **IF-11's pair, both orders, with the bundle's own common profile, from XFER-1** (`d = 3`):
for any rescaling profile `c` of `E`, the capped span envelopes of `D` and `E` in the unit
`c_r e^{ξ h_r}` from XFER-1, S21's sublevel locality (PR-SV-21) and the annulus-box core moments
of each rule ((13.1), §10/SV-13.2). No (13.2) input and no profile hypothesis beyond the bundle's
`I11RescalingProfile`. -/
theorem i11_cappedSpanEnvelope_pair_of_xfer {p : Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hprof : Interfaces.I11RescalingProfile p E c)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E)) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev :=
  i11_cappedSpanEnvelope_pair_rescaling hd3 H (canonicalPointUpperTail_of_xfer H) hD hDpre hE
    hEpre hprof hsubD hsubE hκD hκE hmD hmE

/-- **IF-11's pair in every dimension, with the bundle's own common profile, from XFER-1**: as
`i11_cappedSpanEnvelope_pair_of_xfer`, with the field's dense unit comparison
(`CentreDenseFieldInput`, the paper's gap for `d ≥ 4`) in place of `d = 3`. -/
theorem i11_cappedSpanEnvelope_pair_of_xfer_dense {p : Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hprof : Interfaces.I11RescalingProfile p E c)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E))
    (hdense : CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev := by
  have hcmp := profileComparable_of_rescaling_xfer H hprof
  obtain ⟨AD, hAD⟩ := i11_cappedSpanEnvelope_of_denseField_cmp hγ1 hγ2 H hD hDpre hcmp hsubD hκD
    hmD hdense
  obtain ⟨AE, hAE⟩ := i11_cappedSpanEnvelope_of_denseField_cmp hγ1 hγ2 H hE hEpre hcmp hsubE hκE
    hmE hdense
  exact ⟨max AD AE, fun AUp ARev h1 h2 =>
    ⟨hAD AUp ((le_max_left _ _).trans h1), hAE ARev ((le_max_right _ _).trans h2)⟩⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.canonical_pair_tail
#print axioms PositiveQMetric.S15.canonicalPointUpperTail_of_xfer
#print axioms PositiveQMetric.S15.profileComparable_of_rescaling_xfer
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair_of_xfer
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair_of_xfer_dense
