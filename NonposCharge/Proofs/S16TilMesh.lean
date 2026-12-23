import PositiveQMetric.Bridges.F0.Common
import NonposCharge.Checks.S04
import NonposCharge.Proofs.S16Til
import NonposCharge.Proofs.S16TilAux

/-!
# Lemma 4.5 (`lem:palm`): tilting by two mesh points

`mesh_pair`: the tilting for a pair `(x,y)` with the bands `(0,t)` and `(k,t)`. `holder_masses`: Hölder's inequality with the negative moments
of the two masses. The theorem follows by Tonelli.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem measurable_tiltW_uncurry (b t : ℝ) : Measurable fun q : C(Space d, ℝ) × Space d => tiltW b t q.1 q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (f : C(Space d, ℝ)) => f x) (fun f => f.continuous)
    fun x => ContinuousMap.measurable_iff_eval.1 measurable_id x
  exact ((((h.comp measurable_swap).const_mul (-b)).sub_const _).exp).ennreal_ofReal

theorem measurable_tiltM_sfinite (b t : ℝ) (ν : Measure (Space d)) [SFinite ν] : Measurable (tiltM b t ν) :=
  (measurable_tiltW_uncurry b t).lintegral_prod_right'

/-- A negative shift increases the mass, `b ≥ 0`. -/
theorem tiltM_le_add {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (ν : Measure (Space d)) (f g : C(Space d, ℝ)) (hg : ∀ z, g z ≤ 0) :
    tiltM b t ν f ≤ tiltM b t ν (f + g) := by
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_nonneg hb (neg_nonneg.2 (hg u))
  rw [ContinuousMap.add_apply]; linarith

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `⟨k_{0,t,x}, k_{k,t,y}⟩ = C_{k,t}(x,y)` for `0 ≤ k ≤ t`. -/
theorem inner_bandKer_mix (S : Setup K P) {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) (x y : Space d) :
    ⟪bandKer K 0 t x, bandKer K k t y⟫ = S.bandCov k t x y := by
  rw [S.bandCov_eq_integral hkt, bandKer, bandKer, HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), max_self,
    min_eq_right (scale_le hk)]

theorem norm_tiltV_sq' (S : Setup K P) (b : ℝ) {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) (x y : Space d) :
    ‖tiltV K b k t x y‖ ^ 2 = b ^ 2 * t * Real.log 2 + b ^ 2 * (t - k) * Real.log 2 + 2 * b ^ 2 * S.bandCov k t x y := by
  have hx := bandCov_self S (hk.trans hkt) x
  have hy := bandCov_self S hkt y
  rw [S.bandCov_eq_inner (hk.trans hkt)] at hx
  rw [S.bandCov_eq_inner hkt] at hy
  rw [tiltV, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  rw [hx, hy, real_inner_comm (bandKer K 0 t x) (bandKer K k t y), inner_bandKer_mix S hk hkt]
  ring

theorem shiftB_zero (S : Setup K P) (b : ℝ) {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) (x y z : Space d) :
    shiftB K (tiltV K b k t x y) 0 t z = -b * S.bandCov 0 t z x - b * S.bandCov k t z y := by
  change ⟪tiltV K b k t x y, bandKer K 0 t z⟫ = _
  rw [tiltV, inner_add_left, inner_smul_left, inner_smul_left, S.bandCov_eq_inner (hk.trans hkt), ← inner_bandKer_mix S hk hkt,
    real_inner_comm (bandKer K 0 t z) (bandKer K 0 t x), real_inner_comm (bandKer K 0 t z) (bandKer K k t y)]
  simp only [conj_trivial]; ring

theorem shiftB_band (S : Setup K P) (b : ℝ) {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) (x y z : Space d) :
    shiftB K (tiltV K b k t x y) k t z = -b * S.bandCov k t x z - b * S.bandCov k t y z := by
  change ⟪tiltV K b k t x y, bandKer K k t z⟫ = _
  rw [tiltV, inner_add_left, inner_smul_left, inner_smul_left, inner_bandKer_mix S hk hkt, S.bandCov_eq_inner hkt y z]
  simp only [conj_trivial]; ring

/-- The tilting for one pair of points, with the bands `(0,t)` and `(k,t)`; the masses of the shifted fields are replaced by the original ones. -/
theorem mesh_pair (S : Setup K P) {b C₀ : ℝ} (hb : 0 ≤ b) {k t : ℝ} (hk : 0 ≤ k) (hkt : k ≤ t) (ν₁ ν₂ : Measure (Space d)) [SFinite ν₁] [SFinite ν₂]
    {x y : Space d} (hC : S.bandCov k t x y ≤ C₀) {F : C(Space d, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, tiltW b t (S.bandC 0 t ω) x * tiltW b (t - k) (S.bandC k t ω) y *
        (F (S.bandC 0 t ω) * (tiltM b t ν₁ (S.bandC 0 t ω) * tiltM b (t - k) ν₂ (S.bandC k t ω))⁻¹) ∂P ≤
      ENNReal.ofReal (Real.exp (b ^ 2 * C₀)) * ∫⁻ ω, F (S.bandC 0 t ω + shiftB K (tiltV K b k t x y) 0 t) *
        (tiltM b t ν₁ (S.bandC 0 t ω) * tiltM b (t - k) ν₂ (S.bandC k t ω))⁻¹ ∂P := by
  have ht := hk.trans hkt
  set v := tiltV K b k t x y with hv
  let G : C(Space d, ℝ) × C(Space d, ℝ) → ℝ≥0∞ := fun q => F q.1 * (tiltM b t ν₁ q.1 * tiltM b (t - k) ν₂ q.2)⁻¹
  have hG : Measurable G := (hF.comp measurable_fst).mul
    (((measurable_tiltM_sfinite b t ν₁).comp measurable_fst).mul ((measurable_tiltM_sfinite b (t - k) ν₂).comp measurable_snd)).inv
  have h := lintegral_tilt_band S v ht hkt hG
  have hs1 : ∀ z, shiftB K v 0 t z ≤ 0 := fun z => by
    rw [hv, shiftB_zero S b hk hkt]
    have h1 := mul_nonneg hb (bandCov_nonneg' S ht z x)
    have h2 := mul_nonneg hb (bandCov_nonneg' S hkt z y)
    linarith
  have hs2 : ∀ z, shiftB K v k t z ≤ 0 := fun z => by
    rw [hv, shiftB_band S b hk hkt]
    have h1 := mul_nonneg hb (bandCov_nonneg' S hkt x z)
    have h2 := mul_nonneg hb (bandCov_nonneg' S hkt y z)
    linarith
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (b ^ 2 * S.bandCov k t x y)) *
          (ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) * G (S.bandC 0 t ω, S.bandC k t ω)) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [W_tiltV S b ht hkt x y] with ω hω
        refine Eq.trans ?_ (mul_assoc _ _ _)
        refine congrArg₂ (· * ·) ?_ rfl
        rw [tiltW, tiltW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
          hω, norm_tiltV_sq' S b hk hkt, S.bandC_apply ht, S.bandC_apply hkt]
        congr 2; ring
    _ = ENNReal.ofReal (Real.exp (b ^ 2 * S.bandCov k t x y)) *
          ∫⁻ ω, G (S.bandC 0 t ω + shiftB K v 0 t, S.bandC k t ω + shiftB K v k t) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hC (sq_nonneg b)))) (lintegral_mono fun ω => ?_)
        exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 (mul_le_mul' (tiltM_le_add hb t ν₁ _ _ hs1) (tiltM_le_add hb (t - k) ν₂ _ _ hs2)))

/-- The distance for the shifted field is at most `e^{ξ b log 2}` times the inserted distance, `k ≤ 1`. -/
theorem dist_shift_le (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (hβ : 0 ≤ betaPar d ξ) {k : ℝ} {t : ℝ≥0} (hk : 0 ≤ k) (hk1 : k ≤ 1) (hkt : k ≤ t)
    (O : Set (Space d)) (x y : Space d) (ω : Ω) :
    weightedDistanceIn ξ (S.bandC 0 t ω + shiftB K (tiltV K (betaPar d ξ) k t x y) 0 t) O x y ≤
      ENNReal.ofReal (Real.exp (ξ * (betaPar d ξ * Real.log 2))) * weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) O x y := by
  have hc : Continuous fun z => S.inserted ξ t x y z ω := (S.insertedB (betaPar d ξ) t x y ω).continuous
  rw [← Bridges.weightedDistanceIn_add_const ξ hc]
  refine weightedDistanceIn_mono hξ (fun z => ?_) O x y
  have ht := hk.trans hkt
  rw [ContinuousMap.add_apply, S.bandC_apply ht, shiftB_zero S _ hk hkt, Setup.inserted]
  have h1 : S.bandCov 0 t z y = S.bandCov 0 k z y + S.bandCov k t z y := by
    rw [bandCov_eq_covInt S ht, bandCov_eq_covInt S hk, bandCov_eq_covInt S hkt, add_comm,
      covInt_add K _ (scale_pos _) (scale_le hkt) (scale_le hk)]
  have h2 : S.bandCov 0 k z y ≤ Real.log 2 := by
    rw [bandCov_eq_covInt S hk]
    refine (covInt_le K _ (scale_pos _) (scale_le hk)).trans ?_
    rw [log_scale_div, sub_zero]
    exact mul_le_of_le_one_left (Real.log_nonneg one_le_two) hk1
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  rw [h1]; linarith

omit [NeZero d] in
/-- Hölder's inequality with two negative moments. -/
theorem holder_masses {r u C : ℝ} (hr : 0 < r) (hru : r < u) (hC : 0 < C) {Y M₁ M₂ : Ω → ℝ≥0∞} (hY : Measurable Y) (h₁ : Measurable M₁)
    (h₂ : Measurable M₂) (hM₁ : ∫⁻ ω, M₁ ω ^ (-(2 * (u / (u - r)))) ∂P ≤ ENNReal.ofReal C)
    (hM₂ : ∫⁻ ω, M₂ ω ^ (-(2 * (u / (u - r)))) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, Y ω ^ r * (M₁ ω * M₂ ω)⁻¹ ∂P ≤ momNorm P u Y ^ r * ENNReal.ofReal ((2 * C) ^ (1 / (u / (u - r)))) := by
  have hu : 0 < u := hr.trans hru
  have hur : 0 < u - r := sub_pos.2 hru
  set s := u / (u - r) with hs
  have hs0 : 0 < s := div_pos hu hur
  have hconj : (u / r).HolderConjugate s := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div hr).2 hru, ?_⟩
    rw [hs, inv_div, inv_div]; field_simp; ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj (f := fun ω => Y ω ^ r) (g := fun ω => (M₁ ω * M₂ ω)⁻¹) (hY.pow_const r).aemeasurable
    (h₁.mul h₂).inv.aemeasurable
  refine (le_of_eq rfl).trans (h.trans (mul_le_mul' (le_of_eq ?_) ?_))
  · simp only [momNorm, ← ENNReal.rpow_mul]
    rw [show r * (u / r) = u by field_simp, show 1 / (u / r) = 1 / u * r by field_simp]
  · have hpt : ∀ a b : ℝ≥0∞, (a * b)⁻¹ ^ s ≤ a ^ (-(2 * s)) + b ^ (-(2 * s)) := by
      have key : ∀ a b : ℝ≥0∞, a ≤ b → (a * b)⁻¹ ^ s ≤ a ^ (-(2 * s)) := fun a b hab => by
        have e : a ^ (-(2 * s)) = (a * a)⁻¹ ^ s := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_mul, ENNReal.inv_rpow]
          congr 2
          rw [← sq, ← ENNReal.rpow_natCast]; norm_num
        rw [e]
        exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (mul_le_mul' le_rfl hab)) hs0.le
      intro a b
      rcases le_total a b with hab | hab
      · exact (key a b hab).trans le_self_add
      · rw [mul_comm]; exact (key b a hab).trans le_add_self
    have hsum : ∫⁻ ω, (M₁ ω * M₂ ω)⁻¹ ^ s ∂P ≤ ENNReal.ofReal (2 * C) := by
      refine (lintegral_mono fun ω => hpt (M₁ ω) (M₂ ω)).trans ?_
      rw [lintegral_add_left (h₁.pow_const _), two_mul C, ENNReal.ofReal_add hC.le hC.le]
      exact add_le_add hM₁ hM₂
    refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- `μ_t^{(k)}(U)` as a function of the field. -/
theorem mu_eq_tiltM (S : Setup K P) (ξ : ℝ) {k : ℕ} {t : ℝ≥0} (hkt : (k : ℝ) ≤ t) (ω : Ω) {U : Set (Space d)} (hU : MeasurableSet U) :
    S.mu ξ k t ω U = tiltM (betaPar d ξ) (t - k) (volume.restrict U) (S.bandC k t ω) := by
  rw [Setup.mu, withDensity_apply _ hU, tiltM]
  refine lintegral_congr fun x => ?_
  rw [tiltW, S.bandC_apply hkt]

end NonposCharge.Proofs
