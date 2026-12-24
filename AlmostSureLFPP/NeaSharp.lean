import AlmostSureLFPP.JshJoint
import NonposCharge.Defs.ABField
import PositiveQMetric.S11.NoiseKeepingFine
import HigherDimLFPP.Field.OscBlock

/-!
# J12(a): the sharp field smoothed at a smaller scale

`h_v(x) - h_v(y) = W(u_x - u_y)` with `‖u_x - u_y‖² ≤ L ‖x-y‖² 4^v`, `L` independent of `v ≥ 0` and of the place. So on a block of size `2^{-v-k}` the oscillation of `h_v` exceeds `t`
with probability at most `2 exp(-c t² 4^k)`, and a cube of size `2^{-v}` has at most `3^d 2^{dk}` such blocks.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (ofCont)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Osc (grid gridOf blockConst)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Nea
variable {d : ℕ}

/-- the oscillation bounds the error of the convolution -/
theorem abs_mollify_sub_le (ϱ : Mollifier d) (ε : Scale) {ρ : ℝ} (hρ : ∀ z ∈ tsupport ϱ.1, ‖z‖ ≤ ρ) (F : C(Space d, ℝ)) {M : ℝ} (x : Space d)
    (hF : ∀ y, ‖x - y‖ ≤ ρ * ε.1 → |F y - F x| ≤ M) : |mollify ϱ ε (ofCont F) x - F x| ≤ M := by
  have hc : Continuous fun y => mollifierTest ϱ ε x y := (mollifierTest ϱ ε x).contDiff.continuous
  have hi : ∀ g : Space d → ℝ, Continuous g → Integrable fun y => mollifierTest ϱ ε x y * g y := fun g hg =>
    (hc.mul hg).integrable_of_hasCompactSupport (mollifierTest ϱ ε x).hasCompactSupport.mul_right
  have e : mollify ϱ ε (ofCont F) x - F x = ∫ y, mollifierTest ϱ ε x y * (F y - F x) := by
    rw [S11.mollify_ofCont_apply]
    simp only [mul_sub]
    rw [integral_sub (hi _ F.continuous) (hi _ continuous_const), integral_mul_const, integral_mollifierTest, one_mul]
  rw [e]
  have h := norm_integral_le_of_norm_le (hi (fun _ => M) continuous_const) (f := fun y => mollifierTest ϱ ε x y * (F y - F x)) (Eventually.of_forall fun y => ?_)
  · rwa [integral_mul_const, integral_mollifierTest, one_mul, Real.norm_eq_abs] at h
  · change ‖mollifierTest ϱ ε x y * (F y - F x)‖ ≤ mollifierTest ϱ ε x y * M
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierTest_nonneg ϱ ε x y)]
    by_cases h0 : ϱ.1 (ε.1⁻¹ • (x - y)) = 0
    · rw [mollifierTest_apply, h0]; simp
    · refine mul_le_mul_of_nonneg_left (hF y ?_) (mollifierTest_nonneg ϱ ε x y)
      have h1 := hρ _ (subset_tsupport _ h0)
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ε.2, inv_mul_le_iff₀ ε.2] at h1
      linarith

/-- the index of `h_v(x)` in the white noise, up to a constant which does not depend on `x` -/
def idx (K : NoiseKernel d) (v : ℝ) (x : Space d) : WhiteNoiseIndex d := Jsh.sharpVec K.1 v x + coarseVector K ⟨1, zero_lt_one⟩ x

theorem exists_idx_bound (K : NoiseKernel d) : ∃ L : ℝ, 0 < L ∧ ∀ v : ℝ, 0 ≤ v → ∀ x y : Space d, ‖idx K v x - idx K v y‖ ^ 2 ≤ L * ‖x - y‖ ^ 2 / ((2 : ℝ) ^ (-v)) ^ 2 := by
  obtain ⟨L₁, h10, h1⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  obtain ⟨L₂, h20, h2⟩ := exists_norm_coarseVector_sub_sq_le K
  refine ⟨2 * L₁ + 2 * L₂ + 1, by positivity, fun v hv x y => ?_⟩
  have ha := Jsh.two_rpow_pos (-v)
  have ha1 : (2 : ℝ) ^ (-v) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have b1 := h1 _ ha 1 x y
  have b2 := h2 ⟨1, zero_lt_one⟩ x y
  simp only [one_pow, div_one] at b2
  have e : idx K v x - idx K v y = (Jsh.sharpVec K.1 v x - Jsh.sharpVec K.1 v y) + (coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y) := by
    simp only [idx]; abel
  have hq : ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 / ((2 : ℝ) ^ (-v)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ha.le ha1)
  have hq0 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  have b3 := norm_add_le (Jsh.sharpVec K.1 v x - Jsh.sharpVec K.1 v y) (coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y)
  rw [e]
  have b4 := pow_le_pow_left₀ (norm_nonneg _) b3 2
  have b5 : L₂ * ‖x - y‖ ^ 2 ≤ L₂ * (‖x - y‖ ^ 2 / ((2 : ℝ) ^ (-v)) ^ 2) := mul_le_mul_of_nonneg_left hq h20
  rw [mul_div_assoc] at b1
  rw [mul_div_assoc]
  have b1' : ‖Jsh.sharpVec K.1 v x - Jsh.sharpVec K.1 v y‖ ^ 2 ≤ L₁ * (‖x - y‖ ^ 2 / ((2 : ℝ) ^ (-v)) ^ 2) := b1
  nlinarith [sq_nonneg (‖Jsh.sharpVec K.1 v x - Jsh.sharpVec K.1 v y‖ - ‖coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y‖)]

/-- `h_v` without the pinning constant -/
def fld [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ) (x : Space d) (ω : Ω) : ℝ := S.H 0 v x ω + S.g ω x

theorem fld_ae [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {v : ℝ} (hv : 0 ≤ v) (x : Space d) : fld S v x =ᵐ[P] S.W (idx K v x) := by
  have h1 : S.H 0 v x =ᵐ[P] S.W (Jsh.sharpVec K.1 v x) := by
    rcases eq_or_lt_of_le hv with h | h
    · filter_upwards [S.whiteNoise.smul_ae 0 0] with ω hω
      rw [← h, S.band_self, Jsh.sharpVec_zero K.2]
      simpa using hω.symm
    · filter_upwards [(S.band 0 v h).ae_eq x] with ω hω
      rw [hω]
      simp only [Jsh.sharpVec, neg_zero, Real.rpow_zero]
  filter_upwards [h1, S.coarse.ae_eq x, S.whiteNoise.add_ae (Jsh.sharpVec K.1 v x) (coarseVector K ⟨1, zero_lt_one⟩ x)] with ω a b c
  rw [fld, idx, c, a, b]; rfl

theorem hcut_eq_fld [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {v : ℝ} (hv : 0 ≤ v) (x : Space d) (ω : Ω) :
    S.hcut .sphere ((2 : ℝ) ^ (-v)) ω x = fld S v x ω - S.sphereConst ω := by
  have h := S.hcut_sphere ⟨v, hv⟩ ω
  change S.hcut .sphere ((2 : ℝ) ^ (-v)) ω = _ at h
  rw [h]
  change (S.sharp _ ω + S.G ω) x = _
  change S.H 0 v x ω + (S.g ω x - S.sphereConst ω) = S.H 0 v x ω + S.g ω x - S.sphereConst ω
  ring

theorem tendsto_blocks (d : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) : Tendsto (fun k : ℕ => B * (((2 : ℝ) ^ k) ^ d * Real.exp (-(c * (4 : ℝ) ^ k)))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => c * (2 : ℝ) ^ k) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp h2).const_mul (B * (c ^ d)⁻¹)
  rw [mul_zero] at h
  refine squeeze_zero_norm (a := fun k : ℕ => |B| * (((2 : ℝ) ^ k) ^ d * Real.exp (-(c * (2 : ℝ) ^ k)))) (fun k => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ k) ^ d * Real.exp (-(c * (4 : ℝ) ^ k)))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))) (by positivity)) (abs_nonneg _)
    exact pow_le_pow_left₀ two_pos.le (by norm_num) k
  · have h' := h.abs
    rw [abs_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hc d)), abs_of_pos (by positivity : 0 < (c * (2 : ℝ) ^ k) ^ d * Real.exp (-(c * (2 : ℝ) ^ k))), mul_pow]
    field_simp

/-- **J12(a)**, one cell, uniformly in the depth `v ≥ 0` and in the place `y`. -/
theorem sharp_cell [NeZero d] (K : NoiseKernel d) (ϱ : Mollifier d) (η : ℝ) (hη : 0 < η) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : ℝ, 0 ≤ v → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (y : Space d),
    P {ω | ∃ x ∈ cbox y ((2 : ℝ) ^ (-v)), η < |mollify ϱ ⟨(2 : ℝ) ^ (-(v + k)), Real.rpow_pos_of_pos two_pos _⟩ (ofCont (S.hcut .sphere ((2 : ℝ) ^ (-v)) ω)) x - S.hcut .sphere ((2 : ℝ) ^ (-v)) ω x|} ≤ ENNReal.ofReal η := by
  obtain ⟨ρ₀, hρ₀⟩ := ϱ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  set ρ : ℝ := max ρ₀ 0 with hρdef
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ : ∀ z ∈ tsupport ϱ.1, ‖z‖ ≤ ρ := fun z hz => (mem_closedBall_zero_iff.1 (hρ₀ hz)).trans (le_max_left _ _)
  obtain ⟨L, hL, hu⟩ := exists_idx_bound K
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  set r : ℝ := √(d : ℝ) + ρ with hr
  have hr0 : 0 < r := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hd) hρ0
  set t : ℝ := η / 4 with ht
  have ht0 : 0 < t := by positivity
  set c : ℝ := t ^ 2 / (2 * (r ^ 2 * L)) with hc
  have hc0 : 0 < c := by positivity
  -- the constant of the chaining tends to zero
  have hB : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k * blockConst d L r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_const (blockConst d L r)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hB.eventually (gt_mem_nhds ht0)).and ((tendsto_blocks d hc0 (3 ^ d * 2)).eventually (gt_mem_nhds hη)))
  refine ⟨k₀, fun k hk v hv Ω _ P S y => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk₀ k hk
  set a : ℝ := (2 : ℝ) ^ (-v) with ha
  have ha0 : 0 < a := Jsh.two_rpow_pos _
  set b : ℝ := (2 : ℝ) ^ (-(v + k)) with hb
  have hb0 : 0 < b := Jsh.two_rpow_pos _
  have hab : b = a * (2 : ℝ)⁻¹ ^ k := by
    rw [hb, ha, show -(v + k) = -v + -(k : ℝ) by ring, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (k : ℝ), Real.rpow_natCast, inv_pow]
  have h2k : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  set L' : ℝ := L * ((2 : ℝ)⁻¹ ^ k) ^ 2 with hL'
  have hu' : ∀ x z : Space d, ‖idx K v x - idx K v z‖ ^ 2 ≤ L' * ‖x - z‖ ^ 2 / b ^ 2 := fun x z => by
    refine (hu v hv x z).trans (le_of_eq ?_)
    rw [hL', hab, ← ha]; field_simp
  have hbc : blockConst d L' r = (2 : ℝ)⁻¹ ^ k * blockConst d L r := by
    unfold blockConst
    rw [show L' * √(d : ℝ) * (d + 1) = ((2 : ℝ)⁻¹ ^ k) ^ 2 * (L * √(d : ℝ) * (d + 1)) by rw [hL']; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2k.le]
    ring
  have hcont : ∀ ω, Continuous fun z => fld S v z ω := fun ω => (S.continuous_H hv ω).add (S.g ω).continuous
  let E : Space d → Set Ω := fun g => {ω | ∃ z ∈ Metric.closedBall g (r * b), blockConst d L' r + t < |fld S v z ω - fld S v g ω|}
  have hE : ∀ g, P (E g) ≤ ENNReal.ofReal (2 * Real.exp (-(c * 4 ^ k))) := fun g => by
    refine (HigherDimLQGMetric.wns_block_tail S.whiteNoise hcont (fun z => fld_ae S hv z) hb0 (by positivity) hu' g hr0.le ht0.le).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 2
    have h4 : ((2 : ℝ)⁻¹ ^ k) ^ 2 * 4 ^ k = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    rw [hL', hc]
    have h5 : (4 : ℝ) ^ k = (((2 : ℝ)⁻¹ ^ k) ^ 2)⁻¹ := (eq_inv_of_mul_eq_one_right h4)
    rw [h5]
    field_simp
  have hsub : {ω | ∃ x ∈ cbox y a, η < |mollify ϱ ⟨b, hb0⟩ (ofCont (S.hcut .sphere a ω)) x - S.hcut .sphere a ω x|} ⊆ ⋃ g ∈ grid y a b, E g := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hno
    have hxb : x ∈ HigherDimLFPP.Osc.box y a := hx
    have hg := HigherDimLFPP.Osc.gridOf_mem_grid y hb0 hxb
    have hd1 := HigherDimLFPP.Osc.norm_sub_gridOf_le y hb0 hxb
    set g := gridOf y a b x
    have hn : ∀ z, ‖z - g‖ ≤ r * b → |fld S v z ω - fld S v g ω| ≤ 2 * t := fun z hz => by
      by_contra h
      refine hno (mem_biUnion hg ⟨z, by rwa [mem_closedBall_iff_norm], ?_⟩)
      rw [hbc]; linarith
    refine absurd hlt (not_lt.2 (abs_mollify_sub_le ϱ ⟨b, hb0⟩ hρ _ x fun z hz => ?_))
    have hz' : ‖x - z‖ ≤ ρ * b := hz
    rw [hcut_eq_fld S hv, hcut_eq_fld S hv]
    have h1 := hn x (hd1.trans (by rw [hr]; nlinarith))
    have h2 := hn z (by
      have : z - g = (x - g) - (x - z) := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [hr]; linarith)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, ht]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun g _ => hE g).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hk2.le)
  have hcard : ((grid y a b).card : ℝ) ≤ 3 ^ d * ((2 : ℝ) ^ k) ^ d := by
    refine (HigherDimLFPP.Osc.card_grid_le y ha0.le hb0).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have : 2 * a / b = 2 * 2 ^ k := by rw [hab, inv_pow]; field_simp
    rw [this]; linarith
  calc _ ≤ 3 ^ d * ((2 : ℝ) ^ k) ^ d * (2 * Real.exp (-(c * 4 ^ k))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end AlmostSureLFPP.Nea
