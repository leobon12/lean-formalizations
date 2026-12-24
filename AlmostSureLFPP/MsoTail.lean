import AlmostSureLFPP.MsoUnit
import AlmostSureLFPP.ExqGauss
import AlmostSureLFPP.NeaSharp
import PositiveQMetric.S07.Final

/-!
# Step B5, part 5: lower tail of a cutoff field at one fixed depth

`TailF P φ`: for every `R` the infimum of `φ` over `Q_R` has an exponential lower tail. It holds for centered Gaussian fields with continuous paths (Fernique, `Exq.tail_of_gaussian`), for sums, and for mollifications.
`tailF_cut`: it holds for `W.cut o ε`, `ε ≤ 1`, in both models. The constants depend on everything (they are used for one world only).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw sphereAvg IsNormalizedLGF ofCont addConst)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- the infimum over every cube has an exponential lower tail -/
def TailF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → C(Space d, ℝ)) : Prop :=
  ∀ R : ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → P {ω | ∃ x ∈ cbox 0 R, φ ω x < -t} ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem tailF_congr {φ φ' : Ω → C(Space d, ℝ)} (h : TailF P φ) (he : ∀ᵐ ω ∂P, ∀ x, φ' ω x = φ ω x) : TailF P φ' := fun R => by
  obtain ⟨c, C, hc, hC, H⟩ := h R
  refine ⟨c, C, hc, hC, fun t ht => (measure_mono_ae ?_).trans (H t ht)⟩
  filter_upwards [he] with ω h1
  rintro ⟨x, hx, h2⟩
  exact ⟨x, hx, h1 x ▸ h2⟩

theorem tailF_add {φ φ' : Ω → C(Space d, ℝ)} (h : TailF P φ) (h' : TailF P φ') : TailF P fun ω => φ ω + φ' ω := fun R => by
  obtain ⟨c, C, hc, hC, H⟩ := h R
  obtain ⟨c', C', hc', hC', H'⟩ := h' R
  refine ⟨min c c' / 2, C + C', by positivity, by positivity, fun t ht => ?_⟩
  have e1 : ∀ c₁ : ℝ, min c c' ≤ c₁ → Real.exp (-(c₁ * (t / 2))) ≤ Real.exp (-(min c c' / 2 * t)) := fun c₁ h1 => Real.exp_le_exp.2 (by nlinarith)
  calc P {ω | ∃ x ∈ cbox 0 R, (φ ω + φ' ω) x < -t} ≤ P ({ω | ∃ x ∈ cbox 0 R, φ ω x < -(t / 2)} ∪ {ω | ∃ x ∈ cbox 0 R, φ' ω x < -(t / 2)}) := measure_mono (by
        rintro ω ⟨x, hx, h1⟩
        rw [ContinuousMap.add_apply] at h1
        by_cases h2 : φ ω x < -(t / 2)
        · exact Or.inl ⟨x, hx, h2⟩
        · exact Or.inr ⟨x, hx, by linarith⟩)
    _ ≤ ENNReal.ofReal (C * Real.exp (-(c * (t / 2)))) + ENNReal.ofReal (C' * Real.exp (-(c' * (t / 2)))) := (measure_union_le _ _).trans (add_le_add (H _ (by linarith)) (H' _ (by linarith)))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (e1 c (min_le_left _ _)) hC.le) (mul_le_mul_of_nonneg_left (e1 c' (min_le_right _ _)) hC'.le))

/-- **Fernique** -/
theorem tailF_gauss [IsProbabilityMeasure P] {φ : Ω → C(Space d, ℝ)} (hm : Measurable φ) (hG : IsGaussianProcess (fun x ω => φ ω x) P) (h0 : ∀ x, ∫ ω, φ ω x ∂P = 0) : TailF P φ := fun R => by
  let K : Compacts (Space d) := ⟨cbox 0 R, isCompact_cbox _ _⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let F : Ω → C(K, ℝ) := fun ω => (φ ω).restrict K
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_iff_eval.1 hm x.1
  obtain ⟨c, C, hc, hC, h⟩ := Exq.tail_of_gaussian F hF (hG.comp_right (fun x : K => x.1)) (fun x => h0 _)
  refine ⟨c, C * Real.exp c, hc, by positivity, fun t ht => (measure_mono ?_).trans ((h t ht).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · rintro ω ⟨x, hx, h1⟩
    have h2 := (F ω).norm_coe_le_norm ⟨x, hx⟩
    have h3 : ‖F ω ⟨x, hx⟩‖ = |φ ω x| := Real.norm_eq_abs _
    have h4 := neg_abs_le (φ ω x)
    change t ≤ ‖F ω‖
    linarith
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    nlinarith [sq_nonneg (t - 1), sq_nonneg t]

/-- one Gaussian number, as a constant field -/
theorem tailF_const [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X) (hG : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) : TailF P fun ω => ContinuousMap.const (Space d) (X ω) := by
  refine tailF_gauss (ContinuousMap.measurable_iff_eval.2 fun _ => hm) ?_ fun _ => h0
  constructor
  intro I
  exact hG.map_fun (ContinuousLinearMap.pi fun _ : I => ContinuousLinearMap.id ℝ ℝ)

theorem tailF_moll (κ : Mollifier d) (ε : Scale) {φ : Ω → C(Space d, ℝ)} (h : TailF P φ) : TailF P fun ω => mollifiedField κ ε (ofCont (φ ω)) := fun R => by
  obtain ⟨ρ, hρ⟩ := κ.1.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨c, C, hc, hC, H⟩ := h (R + ρ * ε.1)
  refine ⟨c, C, hc, hC, fun t ht => (measure_mono ?_).trans (H t ht)⟩
  rintro ω ⟨x, hx, h1⟩
  by_contra h2'
  have h2 : ∀ y ∈ cbox (0 : Space d) (R + ρ * ε.1), -t ≤ φ ω y := fun y hy => not_lt.1 fun h => h2' ⟨y, hy, h⟩
  have hc : Continuous fun y => mollifierTest κ ε x y := (mollifierTest κ ε x).contDiff.continuous
  have hi : ∀ g : Space d → ℝ, Continuous g → Integrable fun y => mollifierTest κ ε x y * g y := fun g hg =>
    (hc.mul hg).integrable_of_hasCompactSupport (mollifierTest κ ε x).hasCompactSupport.mul_right
  have e : mollifiedField κ ε (ofCont (φ ω)) x + t = ∫ y, mollifierTest κ ε x y * (φ ω y + t) := by
    change mollify κ ε (ofCont (φ ω)) x + t = _
    rw [S11.mollify_ofCont_apply]
    simp only [mul_add]
    rw [integral_add (hi _ (φ ω).continuous) (hi _ continuous_const), integral_mul_const, integral_mollifierTest, one_mul]
  have h3 : 0 ≤ ∫ y, mollifierTest κ ε x y * (φ ω y + t) := by
    refine integral_nonneg fun y => ?_
    by_cases h0 : κ.1 (ε.1⁻¹ • (x - y)) = 0
    · change 0 ≤ mollifierTest κ ε x y * _
      rw [mollifierTest_apply, h0]; simp
    · refine mul_nonneg (mollifierTest_nonneg κ ε x y) ?_
      have h4 := hρ _ (subset_tsupport _ h0)
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ε.2, inv_mul_le_iff₀ ε.2] at h4
      have h5 := h2 y fun i => by
        have k1 := hx i
        have k2 := (PiLp.norm_apply_le (x - y) i).trans h4
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at k2
        have k3 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
        rw [sub_add_sub_cancel] at k3
        linarith
      linarith
  linarith

end

/-! ### The two models -/

theorem normLGF_id (hd : 2 ≤ d) : IsNormalizedLGF (id : Distribution d → Distribution d) (normLGFLaw d) := (HigherDimLQGMetric.normLGFLaw_spec d hd).2.1

/-- all pairings of the pinned field are jointly Gaussian and centered (as `Exq.gaussian_apply`, every `d ≥ 2`) -/
theorem gaussian_apply [NeZero d] (hd : 2 ≤ d) : IsGaussianProcess (fun (φ : Test d) (h : Distribution d) => h φ) (normLGFLaw d) ∧ ∀ φ : Test d, ∫ h : Distribution d, h φ ∂normLGFLaw d = 0 := by
  let P := LQGDimension.ExistAsm.stdP
  let W := ConformalDimension.Field.stdWN d
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  let H := ConformalDimension.Chaos.hbar P W
  have hH : IsNormalizedLGF H P := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have := hW.isProbabilityMeasure
  have hlaw : P.map H = normLGFLaw d := ST.map_eq_normLGFLaw hd hH
  constructor
  · have hG : IsGaussianProcess (fun (φ : Test d) ω => H ω φ) P := by
      refine (hW.isGaussianProcess_comp (fun φ : Test d =>
        HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ) -
          (∫ x, φ x) • ConformalDimension.Chaos.sphVecLim d)).congr ?_
      intro φ
      exact (ConformalDimension.Chaos.hbar_ae hd hW φ).symm
    constructor
    intro I
    have hm : Measurable (fun h : Distribution d => I.restrict (fun φ => h φ)) :=
      measurable_pi_iff.mpr fun i => HigherDimLQGMetric.measurable_distOn_apply i.1
    refine ⟨hm.aemeasurable, ?_⟩
    rw [← hlaw, Measure.map_map hm hH.1.measurable]
    exact (hG.hasGaussianLaw I).isGaussian_map
  · intro φ
    rw [← hlaw, integral_map hH.1.measurable.aemeasurable
      (HigherDimLQGMetric.measurable_distOn_apply φ).aestronglyMeasurable]
    rw [integral_congr_ae (ConformalDimension.Chaos.hbar_ae hd hW φ), hW.integral_eq_zero]

theorem isOpen_low (R t : ℝ) : IsOpen {φ : C(Space d, ℝ) | ∃ x ∈ cbox 0 R, φ x < -t} := by
  have : {φ : C(Space d, ℝ) | ∃ x ∈ cbox 0 R, φ x < -t} = ⋃ x ∈ cbox (0 : Space d) R, {φ : C(Space d, ℝ) | φ x < -t} := by ext φ; simp
  rw [this]
  exact isOpen_biUnion fun x _ => isOpen_lt (continuous_eval_const x) continuous_const

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tailF_field (hd : 2 ≤ d) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (κ : Mollifier d) (ε : Scale) : TailF P fun ω => mollifiedField κ ε (h ω) := fun R => by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  obtain ⟨hG, h0⟩ := gaussian_apply hd
  obtain ⟨c, C, hc, hC, H⟩ := tailF_gauss (P := normLGFLaw d) (φ := mollifiedField κ ε) (measurable_mollifiedField κ ε) (hG.comp_right fun x => mollifierTest κ ε x) (fun x => h0 _) R
  refine ⟨c, C, hc, hC, fun t ht => le_trans (le_of_eq ?_) (H t ht)⟩
  exact law_h (P := P) hd (.field h hh) (S := {g | ∃ x ∈ cbox 0 R, mollifiedField κ ε g x < -t}) (measurable_mollifiedField κ ε (isOpen_low R t).measurableSet)

/-- the constant which is subtracted from the unpinned field -/
theorem tailF_pin (hd : 3 ≤ d) {K : NoiseKernel d} (S : Setup K P) : TailF P fun ω => ContinuousMap.const (Space d) (-S.pinConst .sphere ω) := by
  have h2 : 2 ≤ d := by omega
  let θ : Test d := mollifierTest (s07Mollifier d) ⟨1, one_pos⟩ 0
  have hθ : ∫ x, θ x = 1 := integral_mollifierTest _ _ _
  have hW := S.whiteNoise
  obtain ⟨hG, h0⟩ := gaussian_apply h2
  have hp := S.isNormalizedLGF_h hd
  have hlaw := ST.map_eq_normLGFLaw h2 hp
  have hmθ : Measurable fun g : Distribution d => g θ := HigherDimLQGMetric.measurable_distOn_apply θ
  have hu : Measurable fun ω => S.h ω θ := hmθ.comp hp.1.measurable
  have hu' : Measurable fun ω => -fineCoarseSum S.Hfine S.g ω θ := (hmθ.comp S.measurable_fineCoarseSum).neg
  have e1 : HasGaussianLaw (fun ω => S.h ω θ) P := by
    have h3 := hG.hasGaussianLaw_eval θ
    refine ⟨hu.aemeasurable, ?_⟩
    have h4 := h3.isGaussian_map
    rw [← hlaw, Measure.map_map hmθ hp.1.measurable] at h4
    exact h4
  have e2 : ∫ ω, S.h ω θ ∂P = 0 := by
    rw [← h0 θ, ← hlaw, integral_map hp.1.measurable.aemeasurable hmθ.aestronglyMeasurable]
  have a1 := S.isPrePinned.ae_pairing θ
  have e3 : HasGaussianLaw (fun ω => -fineCoarseSum S.Hfine S.g ω θ) P := by
    have h3 : HasGaussianLaw (S.W (prePinnedVector K θ)) P := hW.isGaussianProcess.hasGaussianLaw_eval _
    have h4 := (h3.congr a1.symm).map_fun (-ContinuousLinearMap.id ℝ ℝ)
    exact h4
  have e4 : ∫ ω, -fineCoarseSum S.Hfine S.g ω θ ∂P = 0 := by
    rw [integral_neg, integral_congr_ae a1, hW.integral_eq_zero, neg_zero]
  refine tailF_congr (tailF_add (tailF_const hu e1 e2) (tailF_const hu' e3 e4)) (Eventually.of_forall fun ω x => ?_)
  have h5 : S.h ω θ = fineCoarseSum S.Hfine S.g ω θ + -S.pinConst .sphere ω * ∫ x, θ x := by
    rw [← NonposCharge.Setup.hp_sphere, S.hp_eq, HigherDimLQGMetric.addConst_apply]
  rw [hθ, mul_one] at h5
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  linarith

theorem tailF_hcut (hd : 3 ≤ d) {K : NoiseKernel d} (S : Setup K P) (ε : ℝ) : TailF P fun ω => S.hcut .sphere ε ω := by
  have hW := S.whiteNoise
  have hg : TailF P S.g := tailF_gauss S.measurable_g (S.coarse.isGaussianProcess hW) fun x => by
    rw [integral_congr_ae (S.coarse.ae_eq x)]; exact hW.integral_eq_zero _
  have hH : TailF P (S.sharp (cutT ε)) := by
    rcases eq_or_lt_of_le (cutT ε).2 with h0 | h0
    · refine tailF_congr (φ := fun _ => 0) ?_ (Eventually.of_forall fun ω x => ?_)
      · refine fun R => ⟨1, 1, one_pos, one_pos, fun t ht => ?_⟩
        have : {ω : Ω | ∃ x ∈ cbox (0 : Space d) R, (0 : C(Space d, ℝ)) x < -t} = ∅ := eq_empty_of_forall_notMem fun ω ⟨x, _, h⟩ => by
          rw [ContinuousMap.zero_apply] at h; linarith
        rw [this, measure_empty]; exact bot_le
      · have h1 : ((cutT ε : ℝ≥0) : ℝ) = 0 := h0.symm
        rw [S.sharp_apply, h1, S.band_self]; rfl
    · have hb := S.band 0 (cutT ε) h0
      exact tailF_gauss (S.measurable_sharp _) (hb.isGaussianProcess hW) fun x => hb.integral_eq_zero hW x
  refine tailF_congr (tailF_add (tailF_add hH hg) (tailF_pin hd S)) (Eventually.of_forall fun ω x => ?_)
  change S.sharp (cutT ε) ω x + (S.g ω x - S.pinConst .sphere ω) = S.sharp (cutT ε) ω x + S.g ω x + -S.pinConst .sphere ω
  ring

/-- **The cutoff field at a fixed depth has an exponential lower tail**, in both models. -/
theorem tailF_cut (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ε : Scale) : TailF P (W.cut o ε) := by
  match W, o, ho with
  | .field h hh, some κ, _ => exact tailF_field hd hh κ ε
  | .noise h3 K S hS, none, _ => exact tailF_hcut h3 S ε.1
  | .noise h3 K S hS, some κ, _ => exact tailF_moll κ ε (tailF_hcut h3 S ε.1)

end

end AlmostSureLFPP.Mso
