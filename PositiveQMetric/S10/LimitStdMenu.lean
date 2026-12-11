import PositiveQMetric.S11.E24SourceUnitBridge
import PositiveQMetric.S10.BridgedEndpoint
import PositiveQMetric.S08.BandGeometry
import PositiveQMetric.S11.NoiseKeepingFine
import PositiveQMetric.S11.E24SourceCoarse
import PositiveQMetric.S05.FieldLocality
import PositiveQMetric.Interfaces.I07CloseTransfer
import ConformalDimension.Field.DecoupleModulus

/-!
# PR-SV-10 round 7: the menu-point tightness of `S11StdCappedInput` from `UniformEstimates`

`S11StdCappedInput p` (PR-SV-11, `S11/E24SourceUnitBridge.lean`) asks for one positive
normalizer `b` with SV-10.14's capped menu for the source model's fine field below `1` and the
menu-point tightness `StdMenuTight p stdUnit b`. This file proves the tightness half for the
pinned normalizer `b_t = a_{2^{-t}}` (`i07cNormalizer p`), at every real cutoff `t ≥ 0`.

The source model carries the pinned field and the fine field on one space:
`srcField = srcFineAt 1 + srcCorrAt 1` for every sample, with `srcCorrAt 1` continuous. Mollifying
at any scale `ε ≤ 1` moves values by at most the supremum `Z` of `|srcCorrAt 1|` on a fixed box
(`s10m_abs_mollify_ofCont_le`): one random variable, independent of the cutoff
(`s10m_fine_pinned_close`). Constrained distances of the two fields therefore differ by at most
`e^{ξZ}` (`i07c_weightedDistanceIn_le_of_abs_le`). The pinned field has the law `normLGFLaw`
(`srcField_law`), so Theorem 11.1(3) in `UniformEstimates` (point moments at every real scale
`ε ≤ 1`, in units `a_ε`) applies to it on the connected band `1 < |·|_∞ < 6`
(`isPathConnected_s08Band`), which is the standard buffer (`s10m_buffer_eq`). Markov and the level
of `Z` give `StdMenuTight` (`s10m_stdMenuTight`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly Interfaces

/-! ### The standard buffer is the band `1 < |·|_∞ < 6` -/

theorem s10m_mem_closure_box_one {d : ℕ} {x : Space d} (hx : ∀ i, |x i| ≤ 1) :
    x ∈ closure (box (1 : ℝ) (0 : Space d)) := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        (fun n => by simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
    simpa using h1.smul_const x
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ?_)
  intro i
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hn1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul]
  rw [abs_of_nonneg (by linarith)]
  calc (1 - 1 / ((n : ℝ) + 2)) * |x i| ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
        mul_le_mul_of_nonneg_left (hx i) (by linarith)
    _ < 1 := by linarith

/-- The standard buffer is §8's band `1 < |·|_∞ < 6`. -/
theorem s10m_buffer_eq (d : ℕ) : annularBuffer (stdAnnulus d) = s08Band (d := d) 1 6 := by
  ext x
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨fun i => ?_, ?_⟩
    · have := hb i
      simp only [stdAnnulus, PiLp.zero_apply, sub_zero] at this
      linarith
    · by_contra hall
      push Not at hall
      apply hc
      rw [show ((stdAnnulus d).inner.1 / 2 : ℝ) = 1 by simp [stdAnnulus]]
      exact s10m_mem_closure_box_one hall
  · rintro ⟨hb, k, hk⟩
    exact mem_buffer_of hb hk

/-! ### Mollifying a continuous function moves values by at most its local supremum -/

theorem s10m_abs_mollify_ofCont_le {d : ℕ} (ρ : Mollifier d) {Rρ : ℝ}
    (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) (ε : Scale) (f : C(Space d, ℝ)) (x : Space d) {M : ℝ}
    (hM : ∀ y ∈ closedBall x (Rρ * ε.1), |f y| ≤ M) :
    |mollify ρ ε (HigherDimLQGMetric.ofCont f) x| ≤ M := by
  rw [mollify_ofCont_apply]
  have hsupp := tsupport_mollifierTest_subset ρ ε x hRρ
  have hpt : ∀ y, |mollifierTest ρ ε x y * f y| ≤ mollifierTest ρ ε x y * M := by
    intro y
    rw [abs_mul, abs_of_nonneg (mollifierTest_nonneg ρ ε x y)]
    by_cases hy : y ∈ closedBall x (Rρ * ε.1)
    · exact mul_le_mul_of_nonneg_left (hM y hy) (mollifierTest_nonneg ρ ε x y)
    · have h0 : mollifierTest ρ ε x y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hy (hsupp h))
      rw [h0, zero_mul, zero_mul]
  calc |∫ y, mollifierTest ρ ε x y * f y| ≤ ∫ y, |mollifierTest ρ ε x y * f y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, mollifierTest ρ ε x y * M :=
        integral_mono (integrable_mollifierTest_mul ρ ε x f).abs
          ((integrable_mollifierTest ρ ε x).mul_const M) hpt
    _ = M := by rw [integral_mul_const, integral_mollifierTest, one_mul]

/-! ### The fine field and the pinned field on the source model -/

variable (p : Parameters)

/-- The box on which the correction is controlled: it contains every `R_ρ`-ball about a point of
the standard buffer. -/
def s10mBox (Rρ : ℝ) : Set (Space p.d) := HigherDimLFPP.DGZ.cbox 0 (6 + Rρ)

/-- The single correction level: `sup |srcCorrAt 1|` on the box. -/
def s10mZ (Rρ : ℝ) (ω : SrcΩ) : ℝ :=
  ConformalDimension.Field.supAbs (s10mBox p Rρ) (srcCorrAt p.d stdUnit ω)

theorem s10m_measurable_corr :
    Measurable (srcCorrAt p.d stdUnit) :=
  (S13.srcDecomposition (P := srcP) (srcH_measurable p.d) (fun b ω => srcY_continuous p.d b ω)
    (srcY_measurable p.d) stdUnit).1

theorem s10m_measurable_Z (Rρ : ℝ) : Measurable (s10mZ p Rρ) :=
  (ConformalDimension.Field.measurable_supAbs (HigherDimLQGMetric.DGZ.isCompact_cbox _ _)).comp
    (s10m_measurable_corr p)

/-- **The fine field is uniformly close to the pinned field on the standard buffer**, at every
real cutoff, by the single level `Z`. -/
theorem s10m_fine_pinned_close {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0)
    (t : ℝ) (ω : SrcΩ) :
    ∀ x ∈ annularBuffer (stdAnnulus p.d),
      |i07cField p t (srcFineAt p.d stdUnit ω) x - i07cField p t (srcField p.d ω) x| ≤
        s10mZ p Rρ ω := by
  intro x hx
  have hε : (i07cScale t).1 ≤ 1 := by
    show (dyadicScale (Real.toNNReal t)).1 ≤ 1
    simp only [dyadicScale]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hdec : i07cField p t (srcFineAt p.d stdUnit ω) x =
      i07cField p t (srcField p.d ω) x +
        mollify p.ρ (i07cScale t) (HigherDimLQGMetric.ofCont (-srcCorrAt p.d stdUnit ω)) x := by
    unfold i07cField
    rw [srcFineAt_eq_addFun p.d stdUnit ω, mollify_addFun]
  rw [hdec, add_sub_cancel_left]
  refine s10m_abs_mollify_ofCont_le p.ρ hRρ (i07cScale t) _ x fun y hy => ?_
  have hxb : x ∈ box (6 : ℝ) (0 : Space p.d) := by
    have := hx.1
    rw [show (6 : ℝ) = 2 * 3 by norm_num]
    simpa [stdAnnulus] using this
  have hyK : y ∈ s10mBox p Rρ := by
    intro i
    have hxi := hxb i
    simp only [PiLp.zero_apply, sub_zero] at hxi
    have hyx : ‖y - x‖ ≤ Rρ := by
      rw [← dist_eq_norm]
      exact (mem_closedBall.mp hy).trans (mul_le_of_le_one_right hRρ0 hε)
    have hci : |y i - x i| ≤ ‖y - x‖ := by
      have := PiLp.norm_apply_le (p := 2) (y - x) i
      simpa using this
    show |y i - (0 : Space p.d) i| ≤ 6 + Rρ
    simp only [PiLp.zero_apply, sub_zero]
    calc |y i| = |(y i - x i) + x i| := by ring_nf
      _ ≤ |y i - x i| + |x i| := abs_add_le _ _
      _ ≤ 6 + Rρ := by linarith
  rw [ContinuousMap.neg_apply, abs_neg]
  exact ConformalDimension.Field.abs_le_supAbs (HigherDimLQGMetric.DGZ.isCompact_cbox _ _) _ hyK

/-! ### Markov for the pinned point moments -/

theorem s10m_measurable_lfppDistanceIn (ε : Scale) {U : Set (Space p.d)} (hU : IsOpen U)
    (x y : Space p.d) :
    Measurable fun h : Distribution p.d => lfppDistanceIn p.ξ.1 p.ρ ε h U x y :=
  measurable_weightedDistanceIn_of_local_values (H := fun z h => mollify p.ρ ε h z)
    (fun h => continuous_mollify p.ρ ε h) hU
    (fun z _ => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest p.ρ ε z)) p.ξ.1 x y

/-- Markov's inequality at a strict level, in the form used below. -/
theorem s10m_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    μ {ω | ENNReal.ofReal c < X ω} ≤ (∫⁻ ω, X ω ^ r ∂μ) / ENNReal.ofReal (c ^ r) := by
  have hcr : ENNReal.ofReal (c ^ r) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc r)).ne'
  refine (measure_mono fun ω (hω : ENNReal.ofReal c < X ω) => ?_).trans
    (meas_ge_le_lintegral_div (hX.pow_const r) hcr ENNReal.ofReal_ne_top)
  show ENNReal.ofReal (c ^ r) ≤ X ω ^ r
  rw [← ENNReal.ofReal_rpow_of_nonneg hc.le hr.le]
  exact ENNReal.rpow_le_rpow hω.le hr.le

/-! ### The menu-point tightness -/

theorem s10m_two_le_dim : 2 ≤ p.d := by have := p.dimension; omega

/-- **`StdMenuTight` in units of the pinned normalizer `a_{2^{-t}}`, at every real cutoff**, from
Theorem 11.1(3) in `UniformEstimates`. -/
theorem s10m_stdMenuTight (est : UniformEstimates p) :
    StdMenuTight p stdUnit (i07cNormalizer p) := by
  classical
  obtain ⟨-, -, q, β, hq, -, hmom, -⟩ := est
  obtain ⟨Rρ, hRρ0, hRρ⟩ := s10br_mollifier_support p.ρ
  set U : TopologicalSpace.Opens (Space p.d) := ⟨s08Band (d := p.d) 1 6, isOpen_s08Band 1 6⟩
    with hUdef
  have hUc : IsConnected (U : Set (Space p.d)) :=
    (isPathConnected_s08Band (s10m_two_le_dim p) zero_le_one (by norm_num)).isConnected
  have hUV : (U : Set (Space p.d)) ⊆ annularBuffer (stdAnnulus p.d) := by
    rw [s10m_buffer_eq]; exact subset_rfl
  set m0 : Space p.d := ratPt (stdQ0 p.d) with hm0def
  have hm0 : m0 ∈ (U : Set (Space p.d)) := by
    have := stdM0_mem_buffer (d := p.d) (by have := p.dimension; omega)
    rw [s10m_buffer_eq] at this; exact this
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  intro S hS pp hpp
  have hSU : ∀ x ∈ S, x ∈ (U : Set (Space p.d)) := by
    intro x hx
    have := hS hx
    rw [s10m_buffer_eq] at this; exact this
  have hC : ∀ x ∈ S, ∃ C : ℝ, 0 < C ∧ ∀ ε : Scale, ε.1 ≤ 1 →
      (∫⁻ h, (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x m0) ^ (2 * q)
        ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C :=
    fun x hx => hmom U hUc x m0 (hSU x hx) hm0
  choose! C hCpos hCbd using hC
  obtain ⟨M, hM0, hMP⟩ := i07c_exists_level (P := srcP) (s10m_measurable_Z p Rρ)
    (q := pp / 2) (by positivity)
  set Cs : ℝ := ∑ x ∈ S, C x with hCsdef
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun x hx => (hCpos x hx).le
  set K : ℝ := 2 * Cs / pp + 1 with hKdef
  have hK : 0 < K := by positivity
  have h2q : 0 < 2 * q := by positivity
  set T' : ℝ := K ^ (1 / (2 * q)) with hT'def
  have hT' : 0 < T' := Real.rpow_pos_of_pos hK _
  have hT'q : T' ^ (2 * q) = K := by
    rw [hT'def, ← Real.rpow_mul hK.le, one_div_mul_cancel h2q.ne', Real.rpow_one]
  set T : ℝ := Real.exp (p.ξ.1 * M) * T' with hTdef
  refine ⟨T, 0, by positivity, fun t ht => ?_⟩
  set b : ℝ := i07cNormalizer p t with hbdef
  have hb : 0 < b := (i01_holds p).1 _
  set ε : Scale := i07cScale t with hεdef
  have hε1 : ε.1 ≤ 1 := by
    show (dyadicScale (Real.toNNReal t)).1 ≤ 1
    simp only [dyadicScale]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  -- the pinned distances
  set Dp : Space p.d → SrcΩ → ℝ≥0∞ := fun x ω =>
    lfppDistanceIn p.ξ.1 p.ρ ε (srcField p.d ω) U x m0 with hDpdef
  have hDpm : ∀ x, Measurable (Dp x) := fun x =>
    (s10m_measurable_lfppDistanceIn p ε U.isOpen x m0).comp (srcField_measurable p.d)
  -- the inclusion
  have hsub : {ω | ∃ x ∈ S, ENNReal.ofReal (T * b) <
        stdWdi p t (srcFineAt p.d stdUnit ω) x m0} ⊆
      {ω | M < s10mZ p Rρ ω} ∪ ⋃ x ∈ S, {ω | ENNReal.ofReal (T' * b) < Dp x ω} := by
    rintro ω ⟨x, hx, hlt⟩
    by_cases hZ : M < s10mZ p Rρ ω
    · exact Or.inl hZ
    right
    push Not at hZ
    refine mem_biUnion hx ?_
    show ENNReal.ofReal (T' * b) < Dp x ω
    have hclose : ∀ y ∈ annularBuffer (stdAnnulus p.d),
        |i07cField p t (srcFineAt p.d stdUnit ω) y - i07cField p t (srcField p.d ω) y| ≤ M :=
      fun y hy => (s10m_fine_pinned_close p hRρ0.le hRρ t ω y hy).trans hZ
    have h1 := i07c_weightedDistanceIn_le_of_abs_le p.ξ.2.le hclose x m0
    have h2 : weightedDistanceIn p.ξ.1 (i07cField p t (srcField p.d ω))
        (annularBuffer (stdAnnulus p.d)) x m0 ≤ Dp x ω :=
      weightedDistanceIn_anti p.ξ.1 _ hUV x m0
    by_contra hge
    push Not at hge
    have : stdWdi p t (srcFineAt p.d stdUnit ω) x m0 ≤ ENNReal.ofReal (T * b) := by
      calc stdWdi p t (srcFineAt p.d stdUnit ω) x m0
          ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * M)) * Dp x ω := h1.trans (mul_le_mul' le_rfl h2)
        _ ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * M)) * ENNReal.ofReal (T' * b) :=
          mul_le_mul' le_rfl hge
        _ = ENNReal.ofReal (T * b) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hTdef, mul_assoc]
    exact absurd hlt (not_lt.mpr this)
  -- Markov for each point
  have hpt : ∀ x ∈ S, srcP {ω | ENNReal.ofReal (T' * b) < Dp x ω} ≤
      ENNReal.ofReal (C x) / ENNReal.ofReal K := by
    intro x hx
    set X : SrcΩ → ℝ≥0∞ := fun ω => ENNReal.ofReal b⁻¹ * Dp x ω with hXdef
    have hXm : Measurable X := measurable_const.mul (hDpm x)
    have hsub' : {ω | ENNReal.ofReal (T' * b) < Dp x ω} ⊆ {ω | ENNReal.ofReal T' < X ω} := by
      intro ω hω
      show ENNReal.ofReal T' < ENNReal.ofReal b⁻¹ * Dp x ω
      have hb0 : ENNReal.ofReal b⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hb)).ne'
      have e : ENNReal.ofReal T' = ENNReal.ofReal b⁻¹ * ENNReal.ofReal (T' * b) := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hb).le]
        congr 1; field_simp
      rw [e]
      exact ENNReal.mul_lt_mul_right hb0 ENNReal.ofReal_ne_top hω
    refine (measure_mono hsub').trans ((s10m_markov srcP hXm.aemeasurable h2q hT').trans ?_)
    rw [hT'q]
    refine ENNReal.div_le_div_right ?_ _
    have hmap := lintegral_map (μ := srcP)
      (f := fun h => (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x m0) ^ (2 * q))
      ((measurable_const.mul (s10m_measurable_lfppDistanceIn p ε U.isOpen x m0)).pow_const _)
      (srcField_measurable p.d)
    rw [hlaw] at hmap
    calc (∫⁻ ω, X ω ^ (2 * q) ∂srcP)
        = ∫⁻ h, (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x m0) ^ (2 * q)
            ∂HigherDimLQGMetric.normLGFLaw p.d := hmap.symm
      _ ≤ ENNReal.ofReal (C x) := hCbd x hx ε hε1
  -- assembling
  have htot : srcP {ω | ∃ x ∈ S, ENNReal.ofReal (T * b) <
      stdWdi p t (srcFineAt p.d stdUnit ω) x m0} ≤ ENNReal.ofReal pp := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hU' : srcP (⋃ x ∈ S, {ω | ENNReal.ofReal (T' * b) < Dp x ω}) ≤
        ∑ x ∈ S, ENNReal.ofReal (C x) / ENNReal.ofReal K :=
      (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum hpt)
    have hfin : Cs / K ≤ pp / 2 := by
      rw [div_le_iff₀ hK, hKdef]
      have : pp / 2 * (2 * Cs / pp + 1) = Cs + pp / 2 := by field_simp
      rw [this]; linarith
    have hsum : ∑ x ∈ S, ENNReal.ofReal (C x) / ENNReal.ofReal K ≤ ENNReal.ofReal (pp / 2) := by
      calc ∑ x ∈ S, ENNReal.ofReal (C x) / ENNReal.ofReal K
          = (∑ x ∈ S, ENNReal.ofReal (C x)) * (ENNReal.ofReal K)⁻¹ := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = ENNReal.ofReal Cs / ENNReal.ofReal K := by
            rw [div_eq_mul_inv, hCsdef,
              ENNReal.ofReal_sum_of_nonneg (fun x hx => (hCpos x hx).le)]
        _ = ENNReal.ofReal (Cs / K) := (ENNReal.ofReal_div_of_pos hK).symm
        _ ≤ ENNReal.ofReal (pp / 2) := ENNReal.ofReal_le_ofReal hfin
    calc srcP {ω | M < s10mZ p Rρ ω} + srcP (⋃ x ∈ S, {ω | ENNReal.ofReal (T' * b) < Dp x ω})
        ≤ ENNReal.ofReal (pp / 2) + ENNReal.ofReal (pp / 2) := add_le_add hMP (hU'.trans hsum)
      _ = ENNReal.ofReal pp := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hpp.le htot

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10m_buffer_eq
#print axioms PositiveQMetric.S11.s10m_abs_mollify_ofCont_le
#print axioms PositiveQMetric.S11.s10m_fine_pinned_close
#print axioms PositiveQMetric.S11.s10m_stdMenuTight
