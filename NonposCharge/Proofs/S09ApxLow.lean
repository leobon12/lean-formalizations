import NonposCharge.Proofs.S09ApxRed
import NonposCharge.Proofs.S08CloRat

/-!
# Proposition 9.9 (`prop:certapprox`), part 2: the lower bound (C2)

`lower_zero`: at a good level `k` the distance `d_t(x,y)`, `|x-y|_∞ ≥ 3·2^{-k}`, is at least `c 2^{14k/1000} u_k(x)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

variable {d : ℕ}

/-- A nearest point of `r ℤ^d`. -/
theorem exists_nearest {r : ℝ} (hr : 0 < r) (x : Space d) : ∃ n : Zd d, x ∈ cbox (latPt r n) (r / 2) := by
  refine ⟨fun i => round (x i / r), fun i => ?_⟩
  rw [HigherDimLFPP.DGZ.latPt_apply]
  have e : x i - r * (round (x i / r) : ℤ) = r * (x i / r - (round (x i / r) : ℤ)) := by field_simp
  rw [e, abs_mul, abs_of_pos hr]
  nlinarith [abs_sub_round (x i / r)]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- One arm, as in Proposition 5.10, for points at distance `3·2^{-k}`. -/
theorem dist_lower (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
    {D : DepthParam d} (hP₀ : IsRoutePoly d D.P₀) {t : ℝ≥0} {k : ℕ} (hkt : (k : ℝ≥0) ≤ t) {ω : Ω}
    (hsplit : ∀ x : Space d, S.H 0 t x ω = S.H 0 k x ω + S.H k t x ω)
    (hS : S.eventS ξ D t k ω) (hO : S.eventO ξ D t k ω) {x y : Space d} (hxD : x ∈ D.geo.dom)
    (hy : y ∉ obox x (3 * (2 : ℝ) ^ (-(k : ℝ)))) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 100) * (k : ℝ)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k x ω)) ≤
      weightedDistanceIn ξ (S.sharp t ω) univ x y := by
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  set r : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 k.cast_nonneg)
  obtain ⟨n, hxn⟩ := exists_nearest hr x
  set z := latPt r n with hz
  have h2r : (2 : ℝ) ^ (1 - (k : ℝ)) = 2 * r := by rw [hrdef, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hzD : z ∈ D.geo.domPlus := ⟨x, hxD, fun i => by rw [abs_sub_comm]; linarith [hxn i]⟩
  have hxD' : x ∈ D.geo.domPlus := ⟨x, hxD, fun i => by simp⟩
  refine le_iInf fun Q' => ?_
  obtain ⟨Q, hQ, -⟩ := Q'
  have hyz : y ∉ obox z (2 * r) := fun h => hy fun i => by
    have h1 := abs_lt.1 (h i)
    have h2 := abs_le.1 (hxn i)
    exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  obtain ⟨u, hu, v, hv, harm⟩ := exists_arm hQ.continuousOn z hr (by linarith : r < 2 * r)
    ⟨0, left_mem_Icc.2 zero_le_one, fun j => by rw [hQ.source]; exact (hxn j).trans (by linarith)⟩
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [hQ.target]; exact hyz⟩
  have hcont : Continuous fun y => S.H k t y ω := S.continuous_H hkt' ω
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k)) ≤
      ∫⁻ s in Icc u v, lenDensity ξ (fun y => S.H k t y ω) Q s := by
    refine (hS n hzD).trans ?_
    rw [shellCross, h2r]
    exact setDistance_le_arm ξ hcont hQ hu.1 hv.2 harm
  set δ : ℝ := Real.log 2 / (200 * ξ) * k with hδ
  set c : ℝ := Real.exp (ξ * (S.H 0 k x ω - δ)) with hc
  have hP16 : 128 ≤ D.P₀.eval (k : ℝ) := by
    have h1 := hP₀.le_eval k k.cast_nonneg
    have h2 : 0 ≤ rOne d := by unfold rOne rZero; positivity
    linarith
  have hdens : ∀ s ∈ Icc u v, ENNReal.ofReal c * lenDensity ξ (fun y => S.H k t y ω) Q s ≤ lenDensity ξ (S.sharp t ω) Q s := by
    intro s hs
    have hsz := (harm.2.1 s hs).1
    have hdist : ∀ j, |x j - Q s j| ≤ 5 / 2 * r := fun j => by
      have h1 := abs_le.1 (hsz j)
      have h2 := abs_le.1 (hxn j)
      exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hsD : Q s ∈ D.geo.domPlus := ⟨x, hxD, fun j => by rw [abs_sub_comm]; linarith [hdist j]⟩
    have hosc := (abs_le.1 (hO.1 x hxD' (Q s) hsD fun j => (hdist j).trans (by nlinarith))).2
    rw [lenDensity, lenDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, S.sharp_apply, hsplit]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hξ.le
  have hconst : (2 : ℝ) ^ (-(1 + 1 / 100) * (k : ℝ)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k x ω) =
      c * ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k)) := by
    have h1 : c = Real.exp (ξ * S.H 0 k x ω) * (2 : ℝ) ^ (-((k : ℝ) / 200)) := by
      rw [hc, Real.rpow_def_of_pos two_pos, ← Real.exp_add, hδ]
      congr 1
      field_simp
      ring
    have h2 : (2 : ℝ) ^ (-(1 + 1 / 100) * (k : ℝ)) = (2 : ℝ) ^ (-((k : ℝ) / 200)) * (2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h1, h2]; ring
  rw [hconst, ENNReal.ofReal_mul (Real.exp_pos _).le]
  change _ ≤ weightedLength ξ (S.sharp t ω) Q
  rw [weightedLength_eq_lenDensity]
  calc ENNReal.ofReal c * ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k))
      ≤ ENNReal.ofReal c * ∫⁻ s in Icc u v, lenDensity ξ (fun y => S.H k t y ω) Q s := by gcongr
    _ = ∫⁻ s in Icc u v, ENNReal.ofReal c * lenDensity ξ (fun y => S.H k t y ω) Q s :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Icc u v, lenDensity ξ (S.sharp t ω) Q s := setLIntegral_mono' measurableSet_Icc hdens
    _ ≤ _ := lintegral_mono_set (Icc_subset_Icc hu.1 hv.2)

/-- (9.5): the numbers `a_{t-k}/a_t`. -/
theorem ratio_bounds (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k : ℕ), (k : ℝ≥0) ≤ t →
      C⁻¹ * (2 : ℝ) ^ ((chi K ξ - δ) * k) * S.a ξ t ≤ S.a ξ (t - k) ∧ S.a ξ (t - k) ≤ C * (2 : ℝ) ^ ((chi K ξ + δ) * k) * S.a ξ t := by
  obtain ⟨C, hC, h⟩ := Clo.exists_ratio hd K hξ hq hδ
  refine ⟨max C 1, le_max_right _ _, fun {Ω _ P} S t k hk => ?_⟩
  have h1 := h S (t - k) k
  rw [tsub_add_cancel_of_le hk, NNReal.coe_natCast, le_div_iff₀ (S.a_pos hξ _), div_le_iff₀ (S.a_pos hξ _), neg_mul, neg_mul, Real.rpow_neg two_pos.le,
    Real.rpow_neg two_pos.le] at h1
  obtain ⟨h1, h2⟩ := h1
  have hE : 0 < (2 : ℝ) ^ ((chi K ξ + δ) * k) := Real.rpow_pos_of_pos two_pos _
  have hE' : 0 < (2 : ℝ) ^ ((chi K ξ - δ) * k) := Real.rpow_pos_of_pos two_pos _
  have hM : C ≤ max C 1 := le_max_left _ _
  have hat := S.a_pos hξ t
  have hak := S.a_pos hξ (t - k)
  generalize (2 : ℝ) ^ ((chi K ξ + δ) * k) = E at *
  generalize (2 : ℝ) ^ ((chi K ξ - δ) * k) = E' at *
  constructor
  · calc (max C 1)⁻¹ * E' * S.a ξ t ≤ C⁻¹ * E' * S.a ξ t := by gcongr
      _ ≤ C⁻¹ * E' * (C * E'⁻¹ * S.a ξ (t - k)) := by gcongr
      _ = _ := by field_simp
  · calc S.a ξ (t - k) = C * E * (C⁻¹ * E⁻¹ * S.a ξ (t - k)) := by field_simp
      _ ≤ C * E * S.a ξ t := by gcongr
      _ ≤ _ := by gcongr

/-- **(C2)** for `d_t`. -/
theorem lower_zero (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : DepthParam d), IsRoutePoly d D.P₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (t : ℝ≥0),
      ∀ᵐ ω ∂P, ∀ l : ℕ, X.depth D t ω ≤ l → (l : ℝ≥0) ≤ t → ∀ x ∈ D.geo.dom, ∀ y, y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
        ENNReal.ofReal (c * (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * uFun ξ (charge K ξ) (S.levels ω) l x) ≤ S.dMet ξ t ω (x, y) := by
  obtain ⟨C, hC, hr⟩ := ratio_bounds hd K hξ hq (δ := 1 / 1000) (by norm_num)
  refine ⟨C⁻¹, inv_pos.2 (by linarith), fun D hP₀ {Ω _ P S} X t => ?_⟩
  filter_upwards [ae_band_split hd S t] with ω hsplit l hl hlt x hx y hy
  obtain ⟨-, -, hS, hO⟩ := goodLevel_of_depth_le X D t ω hl hlt
  have h1 := dist_lower hξ hP₀ hlt (hsplit l hlt) hS hO hx hy
  rw [S.dMet_apply hξ]
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  have ha := S.a_pos hξ t
  rw [← ENNReal.ofReal_mul (inv_pos.2 ha).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := (hr S t l hlt).1
  have e : (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * (2 : ℝ) ^ (-(ξ * charge K ξ + 1 / 40) * (l : ℝ)) =
      (2 : ℝ) ^ (-(1 + 1 / 100) * (l : ℝ)) * (2 : ℝ) ^ ((chi K ξ - 1 / 1000) * (l : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, chi]
    congr 1; ring
  have h3 : 0 < (2 : ℝ) ^ (-(1 + 1 / 100) * (l : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hexp := Real.exp_pos (ξ * S.H 0 l x ω)
  calc C⁻¹ * (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * uFun ξ (charge K ξ) (S.levels ω) l x
      = C⁻¹ * ((2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * (2 : ℝ) ^ (-(ξ * charge K ξ + 1 / 40) * (l : ℝ))) * Real.exp (ξ * S.H 0 l x ω) := by
        simp only [uFun, Setup.levels]; ring
    _ = (S.a ξ t)⁻¹ * ((2 : ℝ) ^ (-(1 + 1 / 100) * (l : ℝ)) * (C⁻¹ * (2 : ℝ) ^ ((chi K ξ - 1 / 1000) * (l : ℝ)) * S.a ξ t) * Real.exp (ξ * S.H 0 l x ω)) := by
        rw [e]; field_simp
    _ ≤ _ := by gcongr

end NonposCharge.Proofs.Apx
