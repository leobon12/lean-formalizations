import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.S15.BridgedCappedOccupation
import PositiveQMetric.S15.BridgedCappedTransport
import PositiveQMetric.S15.BridgedCentreComparable
import PositiveQMetric.S15.BridgedProfileDoubling
import PositiveQMetric.S15.BridgedCanonicalUpperTail
import PositiveQMetric.S15.BridgedShellDensity
import PositiveQMetric.S15.T13CDF

/-!
# T15-CONV, part A: the S15 span/occupation providers on the corrected transfer bundle

Generated A-copies (ruling Q27; generator `planning/drafts/T15-CONV/acopyT15.py`, a copy of ASM-6's
`acopy6.py` with suffix `A15`): the ten declarations of PR-SV-15 / T13-CDF that the two targets of
T15-CONV need and that mention `XferS11Inputs`, restated for `XferS11InputsA` (the allowed-cutoff
form `S11Prop112A`). Proofs are unchanged except for the renaming; the A112 copies
`i11_unitSpeedGeodesic_of_xferA`, `i11_middleCrossing_of_profileA` and `xfer_canonical_of_realization'A`
are reused. The two exports used by `S01/T15Conv.lean`:

* `S15.t13cdf_cappedSpanEnvelope_pair_of_xferA15` (from `t13cdf_cappedSpanEnvelope_pair_of_xfer`);
* `S15.i11_cappedParentOccupation_of_localA15` (from `i11_cappedParentOccupation_of_local`).
-/

/-! ### Copied from `PositiveQMetric.S15.BridgedCappedOccupation` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-- **Lemma 13.13 at radius one for capped parents, uniformly over canonical rules**, from
XFER-1's bundle (continuity of the metric points, Prop. 12.7) and the shell-density input. -/
theorem i11_cappedUniformOccupationA15 {p : Parameters} (H : XferS11InputsA p)
    (hS : I11UniformShellDensityInput p) : I11CappedUniformOccupationInput p := by
  obtain ⟨C, b, R₀, θ, hC, hb, hR₀, hbR₀, hθ, hdens⟩ := hS
  intro q κ Lcap hq hκ hL
  set qc := C / (1 + C) with hqc
  have hqc0 : 0 ≤ qc := div_nonneg hC (by linarith)
  have hqc1 : qc < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hκ (by linarith : (0 : ℝ) < Lcap + 1)) hqc1
  have hsmall : qc ^ M * Lcap < κ := by
    have h1 : qc ^ M * (Lcap + 1) < κ := by
      rwa [lt_div_iff₀ (by linarith)] at hM
    nlinarith [pow_nonneg hqc0 M]
  obtain ⟨N₀, hN₀⟩ := hdens q hq
  set N : ℕ := max N₀ ⌈(M : ℝ) / θ⌉₊ with hN
  have hMN : (M : ℝ) ≤ θ * N := by
    have h1 : (M : ℝ) / θ ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₀ ⌈(M : ℝ) / θ⌉₊)
    rwa [div_le_iff₀ hθ, mul_comm] at h1
  have hbpos : 0 < b := by linarith
  refine ⟨R₀ / b ^ N, div_pos hR₀ (pow_pos hbpos N), fun E' hE' hE'pre => ?_⟩
  have hval : ∀ᵐ h ∂i11Law p, Continuous (i11Metric E' h).val :=
    (i11_unitSpeedGeodesic_of_xferA H hE' hE'pre).mono fun h hh => hh.1
  have hgood : i11Law p {h | ¬ Continuous (i11Metric E' h).val} = 0 := ae_iff.mp hval
  have hsub : {h | ¬ CappedParentOccupation (i11Metric E' h) 1 (R₀ / b ^ N) κ Lcap} ⊆
      {h | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 →
          θ * N ≤ ((Finset.range N).filter fun k =>
            shellGood (i11Metric E' h) C b R₀ x k).card} ∪
        {h | ¬ Continuous (i11Metric E' h).val} := by
    intro h hh
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    apply hh
    refine cappedParentOccupation_of_shells hcon.2 hC hb hR₀ hbR₀ N M (fun x hx1 hx2 => ?_) hsmall
    have h1 := hcon.1 x hx1 hx2
    exact_mod_cast hMN.trans h1
  calc i11Law p {h | ¬ CappedParentOccupation (i11Metric E' h) 1 (R₀ / b ^ N) κ Lcap}
      ≤ _ := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [hgood, add_zero]
    _ ≤ ENNReal.ofReal (q / 8) := hN₀ N (le_max_left _ _) E' hE' hE'pre

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.BridgedCappedTransport` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

section Dilation

variable {d : ℕ}

end Dilation

variable {p : Parameters}

/-- **The capped occupation at every radius**, from XFER-1's bundle, the shell-density input and
a rescaling profile. -/
theorem i11_cappedParentOccupationA15 (H : XferS11InputsA p) (hS : I11UniformShellDensityInput p)
    {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {AH : ℝ} (hAH : 0 ≤ AH) :
    I11CappedParentOccupationInput p E c AH :=
  i11_cappedParentOccupation_of_profile (i11_cappedUniformOccupationA15 H hS) hc hAH

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.BridgedCentreComparable` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, in every dimension, with a
comparable profile** (in place of (13.2)), from XFER-1, S21's sublevel locality, the annulus-box
core moments and the field's dense unit comparison. -/
theorem i11_cappedSpanEnvelope_of_denseField_cmpA15 {p : Assembly.Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11InputsA p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hcmp : ProfileComparableInput cp)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D))
    (hdense : CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH := by
  have hc0 : ∀ r, 0 < r → 0 ≤ cp r := fun r hr => (hcmp.1 r hr).le
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  have hval : ∀ᵐ ω ∂(Interfaces.i11Law p), Continuous (Interfaces.i11Metric D ω).val :=
    (Interfaces.i11_unitSpeedGeodesic_of_xferA H hD hDpre).mono fun _ hh => hh.1
  have hcore := coreInputs_of_annulusMoments hκ hm
  have hunit := centreUnitData_of_centreCore (Interfaces.i11Law p) h2 id hh _ _ _ p.ξ.1 cp
    (centreCoreData_of_centreField (Interfaces.i11Law p) h2 id hh _ _ p.ξ.1 cp hc0
      (centreFieldData_of_comparable (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
        p.ξ.1 cp hcmp
        (centreProfileData_of_localRule (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
          p.ξ.1 cp _ hcore.1 (centreLocalRule_of_sublevel hsub hcore.2))))
  obtain ⟨AH₀, hAH₀0, hAH₀⟩ := perChainSpanG_of_denseData (Interfaces.i11Law p) (by omega) id hh
    (Interfaces.i11Metric D) hval (Interfaces.i11RawUnit p cp)
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d)
    (annularDenseData_of_centreUnit (Interfaces.i11Law p) id (Interfaces.i11Metric D) _ hc0
      hdense hunit)
  exact ⟨AH₀, fun AH hAH => s18CappedSpanEnvelope_of_perChainSpanG hγ1 hγ2
    _ _ _ _ hval
    (hAH₀0.trans hAH) (fun r hr _ _ => mul_nonneg (hc0 r hr) (Real.exp_pos _).le) (hAH₀ AH hAH)⟩

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.BridgedProfileDoubling` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly

/-- **Rescaling profiles are comparable**, from XFER-1 and the canonical upper tail. -/
theorem profileComparable_of_rescalingA15 {p : Parameters} (H : Interfaces.XferS11InputsA p)
    (hup : CanonicalPointUpperTailInput p) {E : Rule p} {c : ℝ → ℝ}
    (hc : Interfaces.I11RescalingProfile p E c) : ProfileComparableInput c := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have := s19_normLGFLaw_prob p
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  refine ⟨fun r hr => (hc r hr).1, fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := by linarith
  obtain ⟨e, he⟩ := exists_cubicalRadius_eq_one p
  have hsd : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  -- the three constants
  obtain ⟨aH, haH, hlow⟩ := Interfaces.i11_middleCrossing_of_profileA H hc 1 one_pos
  obtain ⟨M, hM, hupM⟩ := hup (2 * lam * Real.sqrt p.d) (1 / 8) (by norm_num)
  obtain ⟨K, hK⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le hd2 1
  set V : ℝ := Real.log lam + |K| with hV
  set w : ℝ := V * p.ξ.1 ^ 2 / 2 with hw
  set s₀ : ℝ := w + Real.log 16 with hs₀
  refine ⟨M / aH * Real.exp s₀, by positivity, fun r r' hr hr' h1 h2 => ?_⟩
  have hlogl : 0 ≤ Real.log lam := Real.log_nonneg hlam
  -- the field event
  set Z : Distribution p.d → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (p.ξ.1 *
    |HigherDimLQGMetric.sphereAvg g r 0 - HigherDimLQGMetric.sphereAvg g r' 0|)) with hZ
  have hZm : Measurable Z := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ?_))
    exact ((HigherDimLQGMetric.measurable_sphereAvg_left r 0).sub
      (HigherDimLQGMetric.measurable_sphereAvg_left r' 0)).abs
  have hmom : ∫⁻ g, Z g ∂(Interfaces.i11Law p) ≤ 2 * ENNReal.ofReal (Real.exp w) := by
    have h00 : ∀ R : ℝ, 0 < R → ‖(0 : Space p.d) - 0‖ ≤ 1 * R := fun R hR => by
      rw [sub_zero, norm_zero]; linarith
    rcases le_or_gt r r' with hle | hlt
    · have hb := hK hh hr hle 0 0 (h00 r' hr')
      have hlog : Real.log (r' / r) ≤ Real.log lam :=
        Real.log_le_log (div_pos hr' hr) ((div_le_iff₀ hr).mpr (by linarith))
      have hVar : Var[fun g => HigherDimLQGMetric.sphereAvg (id g) r 0 -
          HigherDimLQGMetric.sphereAvg (id g) r' 0; Interfaces.i11Law p] ≤ V := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        linarith
      exact lintegral_exp_abs_sphereAvg_sub_le hd2 hh hr hr' hξ.le 0 0 hVar
    · have hb := hK hh hr' hlt.le 0 0 (h00 r hr)
      have hlog : Real.log (r / r') ≤ Real.log lam :=
        Real.log_le_log (div_pos hr hr') ((div_le_iff₀ hr').mpr (by linarith))
      have hVar : Var[fun g => HigherDimLQGMetric.sphereAvg (id g) r' 0 -
          HigherDimLQGMetric.sphereAvg (id g) r 0; Interfaces.i11Law p] ≤ V := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        linarith
      have e1 : Z = fun g => ENNReal.ofReal (Real.exp (p.ξ.1 *
          |HigherDimLQGMetric.sphereAvg (id g) r' 0 - HigherDimLQGMetric.sphereAvg (id g) r 0|)) := by
        funext g; rw [hZ, abs_sub_comm]; rfl
      rw [e1]
      exact lintegral_exp_abs_sphereAvg_sub_le hd2 hh hr' hr hξ.le 0 0 hVar
  set bad3 : Set (Distribution p.d) := {g | ENNReal.ofReal (Real.exp s₀) ≤ Z g} with hbad3
  have hP3 : Interfaces.i11Law p bad3 ≤ ENNReal.ofReal (1 / 8) := by
    have hne : ENNReal.ofReal (Real.exp s₀) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    refine (meas_ge_le_lintegral_div hZm.aemeasurable hne ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (hmom.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by norm_num), hs₀, Real.exp_add, Real.exp_log (by norm_num),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- the lower crossing event at scale `r`
  set bad1 : Set (Distribution p.d) := {g | ¬ MiddleShellLowerCrossing (Interfaces.i11Metric E g)
    0 r (aH * Interfaces.i11RawUnit p c r 0 g)} with hbad1
  have hP1 : Interfaces.i11Law p bad1 ≤ ENNReal.ofReal (1 / 8) := hlow r hr
  -- the rescaling identity at scale `r'` and the upper event
  obtain ⟨hcr', E', hE'c, -, hid⟩ := hc r' hr'
  set u : Space p.d := (r / r') • e with hu
  set v : Space p.d := (2 * (r / r')) • e with hv
  have hnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * lam → ‖t • e‖ ≤ 2 * lam * Real.sqrt p.d := by
    intro t ht0 htl
    have := norm_le_sqrt_mul_cubicalRadius (t • e)
    rw [Interfaces.i11_cubicalRadius_smul, he, abs_of_nonneg ht0, mul_one] at this
    nlinarith
  have hrr : r / r' ≤ lam := (div_le_iff₀ hr').mpr (by linarith)
  have hrr0 : 0 ≤ r / r' := (div_pos hr hr').le
  set bad2 : Set (Distribution p.d) := s19NormalizedDilation p r' ⁻¹'
    {g | ENNReal.ofReal M < E' g (u, v)} with hbad2
  have hP2 : Interfaces.i11Law p bad2 ≤ ENNReal.ofReal (1 / 8) := by
    calc Interfaces.i11Law p bad2
        ≤ (Interfaces.i11Law p).map (s19NormalizedDilation p r')
            {g | ENNReal.ofReal M < E' g (u, v)} :=
          Measure.le_map_apply (s19_measurable_normalizedDilation p r').aemeasurable _
      _ = Interfaces.i11Law p {g | ENNReal.ofReal M < E' g (u, v)} := by
          rw [s19_map_normalizedDilation p hr']
      _ ≤ ENNReal.ofReal (1 / 8) :=
          hupM E' hE'c u v (hnorm _ hrr0 (by linarith)) (hnorm _ (by positivity) (by linarith))
  set bad4 : Set (Distribution p.d) := {g | ¬ ∀ x y : Space p.d,
    E g (r' • x, r' • y) = ENNReal.ofReal (c r') *
      (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
        E' (s19NormalizedDilation p r' g) (x, y))} with hbad4
  have hP4 : Interfaces.i11Law p bad4 = 0 := ae_iff.mp hid
  -- a common good point
  have htot : Interfaces.i11Law p (bad1 ∪ bad2 ∪ bad3 ∪ bad4) < 1 := by
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hP4, add_zero]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (measure_union_le _ _) hP3) ?_
    refine lt_of_le_of_lt (add_le_add (add_le_add hP1 hP2) le_rfl) ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  obtain ⟨g, hg⟩ : (bad1 ∪ bad2 ∪ bad3 ∪ bad4)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro heq
    rw [heq, measure_univ] at htot
    exact lt_irrefl _ htot
  simp only [mem_compl_iff, mem_union, not_or] at hg
  obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hg
  simp only [hbad1, mem_ofPred_eq, not_not] at hg1
  simp only [hbad2, mem_preimage, mem_ofPred_eq, not_lt] at hg2
  simp only [hbad3, mem_ofPred_eq, not_le] at hg3
  simp only [hbad4, mem_ofPred_eq, not_not] at hg4
  -- the two bounds at the pair `x₀ = r e`, `y₀ = 2 r e`
  have hx0 : cubicalRadius (r • e - 0) = r := by
    rw [sub_zero, Interfaces.i11_cubicalRadius_smul, he, abs_of_pos hr, mul_one]
  have hy0 : cubicalRadius ((2 * r) • e - 0) = 2 * r := by
    rw [sub_zero, Interfaces.i11_cubicalRadius_smul, he, abs_of_pos (by linarith), mul_one]
  have hlo := hg1 (r • e) ((2 * r) • e) hx0 hy0
  have hru : r' • u = r • e := by
    rw [hu, smul_smul, mul_div_cancel₀ _ hr'.ne']
  have hrv : r' • v = (2 * r) • e := by
    rw [hv, smul_smul]; congr 1; field_simp
  have hEq := hg4 u v
  rw [hru, hrv] at hEq
  have hA : 0 < Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0) := Real.exp_pos _
  have hB : 0 < Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) := Real.exp_pos _
  have hcr := (hc r hr).1
  have hreal : aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) ≤
      c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M := by
    have hchain : ENNReal.ofReal (aH * (c r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg g r 0))) ≤
        ENNReal.ofReal (c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M) := by
      calc ENNReal.ofReal (aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)))
          ≤ (Interfaces.i11Metric E g) (r • e, (2 * r) • e) := hlo
        _ = E g (r • e, (2 * r) • e) := rfl
        _ = ENNReal.ofReal (c r') *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
                E' (s19NormalizedDilation p r' g) (u, v)) := hEq
        _ ≤ ENNReal.ofReal (c r') *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
                ENNReal.ofReal M) := by gcongr
        _ = ENNReal.ofReal (c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c r' * Real.exp (p.ξ.1 *
              HigherDimLQGMetric.sphereAvg g r' 0)), ENNReal.ofReal_mul hcr'.le, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  -- the field term
  have hfield : Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) ≤
      Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hg3
    have h3' := Real.exp_lt_exp.mp h3
    have habs := neg_abs_le (HigherDimLQGMetric.sphereAvg g r 0 -
      HigherDimLQGMetric.sphereAvg g r' 0)
    nlinarith
  -- conclusion
  have hkey : c r * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) ≤
      (M / aH * Real.exp s₀ * c r') * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by
    have e1 : (M / aH * Real.exp s₀ * c r') *
        (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) =
        c r' * M * (Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by
      field_simp
    rw [e1]
    calc c r * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0))
        = aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by ring
      _ ≤ c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M := hreal
      _ = c r' * M * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) := by ring
      _ ≤ c r' * M * (Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) :=
          mul_le_mul_of_nonneg_left hfield (by positivity)
  exact le_of_mul_le_mul_right hkey (by positivity)

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.BridgedCanonicalUpperTail` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly

attribute [local instance] epigraphBorel

/-- **The pair tail for close points, uniformly over canonical rules** (Theorem 11.1(3) and
Fatou). -/
theorem canonical_pair_tailA15 {p : Parameters} (H : Interfaces.XferS11InputsA p) (R : ℝ) :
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
theorem canonicalPointUpperTail_of_xferA15 {p : Parameters} (H : Interfaces.XferS11InputsA p) :
    CanonicalPointUpperTailInput p := by
  intro L q0 hq0
  have := s19_normLGFLaw_prob p
  obtain ⟨q, β, Cm, δ₀, hq, hβ, hCm, hδ₀, htail⟩ := canonical_pair_tailA15 H L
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
theorem profileComparable_of_rescaling_xferA15 {p : Parameters} (H : Interfaces.XferS11InputsA p)
    {E : Rule p} {c : ℝ → ℝ} (hc : Interfaces.I11RescalingProfile p E c) :
    ProfileComparableInput c :=
  profileComparable_of_rescalingA15 H (canonicalPointUpperTail_of_xferA15 H) hc

/-- **IF-11's pair in every dimension, with the bundle's own common profile, from XFER-1**: as
`i11_cappedSpanEnvelope_pair_of_xfer`, with the field's dense unit comparison
(`CentreDenseFieldInput`, the paper's gap for `d ≥ 4`) in place of `d = 3`. -/
theorem i11_cappedSpanEnvelope_pair_of_xfer_denseA15 {p : Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11InputsA p) {D E : Rule p}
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
  have hcmp := profileComparable_of_rescaling_xferA15 H hprof
  obtain ⟨AD, hAD⟩ := i11_cappedSpanEnvelope_of_denseField_cmpA15 hγ1 hγ2 H hD hDpre hcmp hsubD hκD
    hmD hdense
  obtain ⟨AE, hAE⟩ := i11_cappedSpanEnvelope_of_denseField_cmpA15 hγ1 hγ2 H hE hEpre hcmp hsubE hκE
    hmE hdense
  exact ⟨max AD AE, fun AUp ARev h1 h2 =>
    ⟨hAD AUp ((le_max_left _ _).trans h1), hAE ARev ((le_max_right _ _).trans h2)⟩⟩

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.BridgedShellDensity` -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-- **Lemma 13.13 at every radius for parents of length `≤ A_H s_R(0)`, from the local Lemma 12.9**
(IF-11's dilation with the cap). -/
theorem i11_cappedParentOccupation_of_localA15 {p : Parameters} (H : XferS11InputsA p)
    (hL : I11LocalShellInput p) {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    {AH : ℝ} (hAH : 0 ≤ AH) : I11CappedParentOccupationInput p E c AH :=
  i11_cappedParentOccupationA15 H (i11UniformShellDensity_of_local hL) hc hAH

end PositiveQMetric.S15

end

/-! ### Copied from `PositiveQMetric.S15.T13CDF` -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open HigherDimLQGMetric

/-- **IF-11's pair in every dimension, with the bundle's own common profile, from XFER-1**: the
capped span envelopes of `D` and `E` from XFER-1, S21's sublevel locality and the annulus-box core
moments of each rule — `i11_cappedSpanEnvelope_pair_of_xfer_denseA15` with `CentreDenseFieldInput`
discharged (`γ = 1`), so the `d ≥ 4` gap of Lemma 13.14 is closed. -/
theorem t13cdf_cappedSpanEnvelope_pair_of_xferA15 {p : Assembly.Parameters}
    (H : Interfaces.XferS11InputsA p) {D E : Assembly.Rule p}
    (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    (hE : Assembly.Canonical p E) (hEpre : Assembly.PreStrong p E)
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
  i11_cappedSpanEnvelope_pair_of_xfer_denseA15 (γ := 1) (by norm_num) le_rfl H hD hDpre hE hEpre
    hprof hsubD hsubE hκD hκE hmD hmE (t13cdf_centreDenseField le_rfl)

end PositiveQMetric.S15

end

#print axioms PositiveQMetric.S15.i11_cappedParentOccupation_of_localA15
#print axioms PositiveQMetric.S15.t13cdf_cappedSpanEnvelope_pair_of_xferA15
