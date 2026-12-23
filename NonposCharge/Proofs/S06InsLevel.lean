import NonposCharge.Proofs.S06InsArm
import NonposCharge.Proofs.S02Band
import NonposCharge.Proofs.S02PathArm

/-!
# Proposition 5.10 (`prop:level`): the level inequality
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- All levels `k` with `M_t ≤ k ≤ t` are good, and `k ≥ m₀`. -/
theorem goodLevel_of_depth_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
    (D : DepthParam d) (t : ℝ≥0) (ω : Ω) {k : ℕ} (hk : X.depth D t ω ≤ k) (hkt : (k : ℝ≥0) ≤ t) :
    D.m₀ ≤ k ∧ X.GoodLevel D t k ω := by
  by_contra hcon
  have h : ((k + 1 : ℕ) : ℕ∞) ≤ X.depth D t ω := by
    refine le_iInf₂ fun m hm => ?_
    by_contra hlt
    have hmk : m ≤ k := by
      have := not_le.1 hlt
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    exact hcon ⟨hm.1.trans hmk, hm.2.2 k hmk hkt⟩
  have h2 : k + 1 ≤ k := by exact_mod_cast h.trans hk
  omega

/-- Almost surely `H_t = H_k + H_{k,t}` for all integers `k ≤ t` at all points. -/
theorem ae_band_split (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, (k : ℝ≥0) ≤ t → ∀ x : Space d, S.H 0 t x ω = S.H 0 k x ω + S.H k t x ω := by
  refine ae_all_iff.2 fun k => ?_
  by_cases hkt : (k : ℝ≥0) ≤ t
  swap
  · exact Eventually.of_forall fun ω h => absurd h hkt
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Eventually.of_forall fun ω _ x => by simp [S.band_self]
  rcases hkt'.eq_or_lt with h | h
  · exact Eventually.of_forall fun ω _ x => by rw [← h, S.band_self, add_zero]
  · filter_upwards [(band_field_smooth hd S (by exact_mod_cast hk : (0 : ℝ) < k) h).2.2] with ω hω _ using hω

/-- The lower bound for one arm: `z ∈ 2^{-k}ℤ^d` and `x ∈ Ω`, `|x - z|_∞ ≤ ½ 2^{-k}`; the path contains `x` and a point at distance at least `8·2^{-k}` from `x`. -/
theorem arm_lower_bound (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
    {D : DepthParam d} (hP₀ : IsRoutePoly d D.P₀) {t : ℝ≥0} {k : ℕ} (hkt : (k : ℝ≥0) ≤ t) {ω : Ω}
    (hsplit : ∀ x : Space d, S.H 0 t x ω = S.H 0 k x ω + S.H k t x ω)
    (hS : S.eventS ξ D t k ω) (hO : S.eventO ξ D t k ω) {Q : ℝ → Space d} {q q' : Space d}
    (hQ : HigherDimLFPP.IsPcwC1Path Q q q') {x : Space d} (hxQ : x ∈ Q '' Icc 0 1) (hxD : x ∈ D.geo.dom) {n : Zd d}
    (hxn : x ∈ cbox (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) ((2 : ℝ) ^ (-(k : ℝ)) / 2))
    (hfar : ∃ y ∈ Q '' Icc 0 1, ∃ i, 8 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |y i - x i|) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) *
        ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k x ω)) ≤
      ∫⁻ s in Icc (0 : ℝ) 1 ∩ Q ⁻¹' cbox (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) (2 * (2 : ℝ) ^ (-(k : ℝ))),
        lenDensity ξ (S.sharp t ω) Q s := by
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  set r : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 k.cast_nonneg)
  set z := latPt r n with hz
  have h2r : (2 : ℝ) ^ (1 - (k : ℝ)) = 2 * r := by rw [hrdef, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hzD : z ∈ D.geo.domPlus := ⟨x, hxD, fun i => by rw [abs_sub_comm]; linarith [hxn i]⟩
  have hxD' : x ∈ D.geo.domPlus := ⟨x, hxD, fun i => by simp⟩
  -- the arm
  obtain ⟨sx, hsx, rfl⟩ := hxQ
  obtain ⟨_, ⟨sy, hsy, rfl⟩, i, hi⟩ := hfar
  obtain ⟨u, hu, v, hv, harm⟩ := exists_arm hQ.continuousOn z hr (by linarith : r < 2 * r)
    ⟨sx, hsx, fun j => (hxn j).trans (by linarith)⟩
    ⟨sy, hsy, fun h => by
      have h1 := abs_lt.1 (h i)
      have h2 := abs_le.1 (hxn i)
      have h3 : |Q sy i - Q sx i| < 8 * r := abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      linarith⟩
  have hcont : Continuous fun y => S.H k t y ω := S.continuous_H hkt' ω
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k)) ≤
      ∫⁻ s in Icc u v, lenDensity ξ (fun y => S.H k t y ω) Q s := by
    refine (hS n hzD).trans ?_
    rw [shellCross, h2r]
    exact setDistance_le_arm ξ hcont hQ hu.1 hv.2 harm
  -- the coarse field on the arm
  set δ : ℝ := Real.log 2 / (200 * ξ) * k with hδ
  set c : ℝ := Real.exp (ξ * (S.H 0 k (Q sx) ω - δ)) with hc
  have hP16 : 128 ≤ D.P₀.eval (k : ℝ) := by
    have h1 := hP₀.le_eval k k.cast_nonneg
    have h2 : 0 ≤ rOne d := by unfold rOne rZero; positivity
    linarith
  have hdens : ∀ s ∈ Icc u v, ENNReal.ofReal c * lenDensity ξ (fun y => S.H k t y ω) Q s ≤ lenDensity ξ (S.sharp t ω) Q s := by
    intro s hs
    have hsz := (harm.2.1 s hs).1
    have hdist : ∀ j, |Q sx j - Q s j| ≤ 5 / 2 * r := fun j => by
      have h1 := abs_le.1 (hsz j)
      have h2 := abs_le.1 (hxn j)
      exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hsD : Q s ∈ D.geo.domPlus := ⟨Q sx, hxD, fun j => by rw [abs_sub_comm]; linarith [hdist j]⟩
    have hosc := (abs_le.1 (hO.1 (Q sx) hxD' (Q s) hsD fun j => (hdist j).trans (by nlinarith))).2
    rw [lenDensity, lenDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, S.sharp_apply, hsplit]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hξ.le
  have hconst : r * ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k (Q sx) ω)) =
      c * ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k)) := by
    have h1 : c = Real.exp (ξ * S.H 0 k (Q sx) ω) * (2 : ℝ) ^ (-((k : ℝ) / 200)) := by
      rw [hc, Real.rpow_def_of_pos two_pos, ← Real.exp_add, hδ]
      congr 1
      field_simp
      ring
    have h2 : r * (2 : ℝ) ^ (-((k : ℝ) / 100)) = (2 : ℝ) ^ (-((k : ℝ) / 200)) * (2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) := by
      rw [hrdef, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h1]
    linear_combination (S.a ξ (t - k) * Real.exp (ξ * S.H 0 k (Q sx) ω)) * h2
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 ∩ Q ⁻¹' cbox z (2 * r) := fun s hs =>
    ⟨⟨hu.1.trans hs.1, hs.2.trans hv.2⟩, (harm.2.1 s hs).1⟩
  rw [← ENNReal.ofReal_mul hr.le, hconst, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc ENNReal.ofReal c * ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k))
      ≤ ENNReal.ofReal c * ∫⁻ s in Icc u v, lenDensity ξ (fun y => S.H k t y ω) Q s := by gcongr
    _ = ∫⁻ s in Icc u v, ENNReal.ofReal c * lenDensity ξ (fun y => S.H k t y ω) Q s :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Icc u v, lenDensity ξ (S.sharp t ω) Q s := setLIntegral_mono' measurableSet_Icc hdens
    _ ≤ _ := lintegral_mono_set hsub

/-- **Proposition 5.10** (`prop:level`). -/
theorem level_inequality (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
      ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (a b : ℝ) (x : ℝ → Space d),
        HigherDimLFPP.IsPcwC1Path Q q q' → IsSection φ Q G.rad a b x → (∀ τ ∈ Icc a b, x τ ∈ G.dom) →
        ∀ k : ℕ, X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ k → (k : ℝ≥0) ≤ t →
          ∫⁻ τ in Icc a b, ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k (x τ) ω)) ≤
            5 ^ d * weightedLength ξ (S.sharp t ω) Q := by
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (div_pos G.rad_pos (by norm_num : (0 : ℝ) < 9)) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m₁, fun m₀ hm₀ {Ω} _ {P} {S} X Θ B _ t _ => ?_⟩
  filter_upwards [ae_band_split hd S t] with ω hsplit φ Q q q' a b x hQ hx hxD k hk hkt
  obtain ⟨hmk, -, hS, hO⟩ := goodLevel_of_depth_le X _ t ω hk hkt
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hrad : 9 * (2 : ℝ) ^ (-(k : ℝ)) < G.rad := by
    have h1 : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2 : ℝ) ^ k := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm₀.trans hmk)
    rw [h1]; linarith
  rw [weightedLength_eq_lenDensity]
  refine section_lintegral_le hx hQ.continuousOn hr
    (aemeasurable_lenDensity ξ (S.sharp t ω).continuous hQ.continuousOn) fun τ hτ n hn => ?_
  refine arm_lower_bound hξ (D := ⟨G, C₀, P₀, m₀, B⟩) hP₀ hkt (hsplit k hkt) hS hO hQ (hx.mem τ hτ) (hxD τ hτ) hn ?_
  obtain ⟨y, hy, hφy⟩ := hx.subset (show τ + G.rad ∈ Icc (a - G.rad) (b + G.rad) from
    ⟨by linarith [hτ.1, G.rad_pos], by linarith [hτ.2]⟩)
  refine ⟨y, hy, ?_⟩
  by_contra hcon
  push Not at hcon
  have h := hx.lipschitz y (x τ) _ fun i => (hcon i).le
  rw [hφy, hx.eq τ hτ, add_sub_cancel_left, abs_of_pos G.rad_pos] at h
  linarith

end NonposCharge.Proofs
