import PositiveQMetric.Interfaces.I11Close2
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.I11Close2` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- **SV-13.3 at radius one, uniformly over every canonical rule.** For every failure
level `q` there is `a > 0` such that each canonical rule has middle-shell crossing
`≥ a` at radius one outside probability `q/8`. Source: Theorem 11.1(2) in S11's form
(`XferS11InputsA.I2c`, owner §10), with one Markov constant for the fixed cube pair. -/
theorem i11_canonical_middleCrossing_uniformA (H : XferS11InputsA p) :
    ∀ q : ℝ, 0 < q → ∃ a : ℝ, 0 < a ∧ ∀ E' : Rule p, Canonical p E' →
      i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a} ≤
        ENNReal.ofReal (q / 8) := by
  intro q hq
  obtain ⟨K, hK, hev⟩ := H.I2c (i11InnerCube p.d) (i11OuterCube p.d) i11_inner_outer 1 one_pos
  set a : ℝ := q / (16 * (K.toReal + 1)) with ha_def
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have ha : 0 < a := by positivity
  refine ⟨a, ha, fun E' hE' => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hE'
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  -- the measurable superset defined by an open miss test of A.4
  set T : Set (Distribution p.d) := (fun h => epi (E' h)) ⁻¹'
    (Appendix.EpigraphFun.miss (i11Template p.d) (ENNReal.ofReal a))ᶜ with hT_def
  have hTm : MeasurableSet T :=
    hB ((Appendix.EpigraphFun.isOpen_miss (i11_isCompact_template p.d) _).measurableSet.compl)
  have hsub : {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a} ⊆ T := by
    intro h hh hmiss
    apply hh
    intro x y hx hy
    simp only [sub_zero, mul_one] at hx hy
    exact (hmiss (x, y) ⟨hx, hy⟩).le
  -- the prelimit events
  set A : ℕ → Set C.Ω := fun n => {ω | S11.boundaryVal p (ε n) (i11InnerCube p.d)
    (i11OuterCube p.d) (C.fields n ω) < ENNReal.ofReal (2 * a)} with hA_def
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt (((S11.measurable_boundaryVal p (ε n) _ _).comp (hfields n).1))
      measurable_const
  have hev' := hε.eventually hev
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev'
  have hbound : ∀ n, n₀ ≤ n → C.P (A n) ≤ ENNReal.ofReal (q / 8) := by
    intro n hn
    have hmom := hn₀ n hn
    have ht : ENNReal.ofReal (2 * a) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hsubA : A n ⊆ C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
        S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} := by
      intro ω hω
      simp only [mem_preimage, mem_ofPred_eq, ENNReal.rpow_neg_one]
      exact (ENNReal.inv_lt_inv.mpr hω).le
    calc C.P (A n) ≤ C.P (C.fields n ⁻¹' {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))}) :=
          measure_mono hsubA
      _ ≤ (C.P.map (C.fields n)) {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} :=
          Measure.le_map_apply (hfields n).1.aemeasurable _
      _ = HigherDimLQGMetric.normLGFLaw p.d {h | (ENNReal.ofReal (2 * a))⁻¹ ≤
          S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))} := by
          rw [(hfields n).2]
      _ ≤ (∫⁻ h, S11.boundaryVal p (ε n) (i11InnerCube p.d) (i11OuterCube p.d) h ^ (-(1 : ℝ))
            ∂HigherDimLQGMetric.normLGFLaw p.d) / (ENNReal.ofReal (2 * a))⁻¹ :=
          meas_ge_le_lintegral_div
            ((S11.measurable_boundaryVal p (ε n) _ _).pow_const _).aemeasurable
            (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr ht)
      _ ≤ K / (ENNReal.ofReal (2 * a))⁻¹ := by gcongr; exact hmom
      _ = K * ENNReal.ofReal (2 * a) := by rw [div_eq_mul_inv, inv_inv]
      _ ≤ ENNReal.ofReal (q / 8) := by
          rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hK0]
          apply ENNReal.ofReal_le_ofReal
          have h16 : (0 : ℝ) < 16 * (K.toReal + 1) := by positivity
          have : K.toReal * (2 * a) ≤ (K.toReal + 1) * (2 * a) := by nlinarith
          calc K.toReal * (2 * a) ≤ (K.toReal + 1) * (2 * a) := this
            _ = q / 8 := by rw [ha_def]; field_simp; ring
  -- almost surely, a bad limit forces the prelimit events eventually
  have hincl : ∀ᵐ ω ∂C.P, C.field ω ∈ T → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hEC] with ω hω hEω hTω
    simp only [hT_def, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, mem_ofPred_eq,
      not_forall, not_lt, exists_prop, hEω] at hTω
    obtain ⟨z, ⟨hz1, hz2⟩, hzle⟩ := hTω
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 z
    have hlt : C.metric ω z < ENNReal.ofReal (2 * a) :=
      lt_of_le_of_lt hzle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have e1 := hFz.eventually (gt_mem_nhds hlt)
    have e2 : ∀ᶠ n in atTop, cubicalRadius (zs n).1 < 5 / 4 :=
      ((i11_cubicalRadius_continuous.comp continuous_fst).continuousAt.tendsto.comp hzs).eventually
        (gt_mem_nhds (by simp only [Function.comp_apply, hz1]; norm_num))
    have e3 : ∀ᶠ n in atTop, 7 / 4 < cubicalRadius (zs n).2 :=
      ((i11_cubicalRadius_continuous.comp continuous_snd).continuousAt.tendsto.comp hzs).eventually
        (lt_mem_nhds (by simp only [Function.comp_apply, hz2]; norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    exact lt_of_le_of_lt (i11_boundaryVal_le (ε n) (C.fields n ω) h2 h3) h1
  have hmono : Monotone fun N : ℕ => ⋂ n, ⋂ (_ : N ≤ n), A n := by
    intro N N' hNN' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E' h) 0 1 a}
      ≤ i11Law p T := measure_mono hsub
    _ = C.P (C.field ⁻¹' T) := by
        rw [show i11Law p = C.P.map C.field from hlaw.symm, Measure.map_apply hfield hTm]
    _ ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
        refine measure_mono_ae (hincl.mono fun ω hω h1 => ?_)
        obtain ⟨N, hN⟩ := hω h1
        exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    _ = ⨆ N, C.P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (q / 8) := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N n₀)) :=
              measure_mono (iInter₂_subset (max N n₀) (le_max_left _ _))
          _ ≤ ENNReal.ofReal (q / 8) := hbound _ (le_max_right _ _)

/-- **`I11MiddleCrossingQuantileInput`, discharged for a rescaling profile.** The radius-`R`
middle-shell crossing of `E`, in the unit `c_R e^{ξ h_R(0)}`, is the radius-one crossing of
the canonical rule `E^{(R)}` at `T_R h`, which has the pinned law. The radius-one bound is
uniform over canonical rules. -/
theorem i11_middleCrossing_of_profileA (H : XferS11InputsA p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : I11MiddleCrossingQuantileInput p E c := by
  intro q hq
  obtain ⟨a, ha, hunif⟩ := i11_canonical_middleCrossing_uniformA H q hq
  refine ⟨a, ha, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (i11Metric E h) 0 R (a * i11RawUnit p c R 0 h)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro x y hx hy
        simp only [sub_zero] at hx hy
        have hx' : cubicalRadius (R⁻¹ • x - 0) = 1 := by
          rw [sub_zero, i11_cubicalRadius_smul, hx, abs_of_pos (inv_pos.mpr hR),
            inv_mul_cancel₀ hR.ne']
        have hy' : cubicalRadius (R⁻¹ • y - 0) = 2 * 1 := by
          rw [sub_zero, i11_cubicalRadius_smul, hy, abs_of_pos (inv_pos.mpr hR), mul_one,
            mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
        have hg := hgood (R⁻¹ • x) (R⁻¹ • y) hx' hy'
        have hxy := hh (R⁻¹ • x) (R⁻¹ • y)
        rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hxy
        change ENNReal.ofReal (a * i11RawUnit p c R 0 h) ≤ E h (x, y)
        rw [hxy, i11RawUnit,
          show a * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * a) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hg
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ MiddleShellLowerCrossing (i11Metric E' g) 0 1 a} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (q / 8) := hunif E' hE'c

end PositiveQMetric.Interfaces

