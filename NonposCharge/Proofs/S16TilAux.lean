import NonposCharge.Checks.S04
import NonposCharge.Proofs.S04Neg
import NonposCharge.Proofs.S04AcoStep

/-!
# Lemma 4.5 (`lem:palm`): preparations

* `measurable_distG`: joint measurability of `(f,x,y) ↦ D_f(x,y;O)^r` on `C(ℝ^d) × U₁ × U₂`, `O` compact and convex (Carathéodory function).
* `exists_ball_moment`: negative moments of `μ_t^{(k)}(B(c,ρ₀2^{-k}))`, `k ≤ 1`, from Lemma 4.4 by a similarity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `D_f(·,·;O)` is continuous on `O × O`, `O` compact and convex. -/
theorem continuous_dist_compact (ξ : ℝ) {O : Set (Space d)} (hO : IsCompact O) (hOc : Convex ℝ O) (f : C(Space d, ℝ)) :
    Continuous fun p : O × O => weightedDistanceIn ξ f O p.1 p.2 := by
  obtain ⟨m, hm⟩ := hO.bddAbove_image (continuous_const.mul f.continuous : Continuous fun z => ξ * f z).continuousOn
  have hj : ∀ {x y : Space d}, x ∈ O → y ∈ O → HigherDimLFPP.PcwJoined O x y := fun hx hy => HigherDimLFPP.PcwJoined.of_convex hOc hx hy
  have hb : ∀ {x y : Space d}, x ∈ O → y ∈ O → HigherDimLFPP.lfppDistOn ξ f O x y ≤ Real.exp m * dist x y := fun {x y} hx hy => by
    rw [dist_comm, dist_eq_norm]
    exact HigherDimLFPP.lfppDistOn_le_of_segment f.continuous (HigherDimLFPP.mapsTo_segPath hOc hx hy) fun u hu =>
      Real.exp_le_exp.2 (hm ⟨_, HigherDimLFPP.mapsTo_segPath hOc hx hy hu, rfl⟩)
  have hL : LipschitzWith (2 * (Real.exp m).toNNReal) fun p : O × O => HigherDimLFPP.lfppDistOn ξ f O p.1 p.2 := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h := HigherDimLQGMetric.DGZ.abs_lfppDistOn_sub_le (ξ := ξ) (V := O) f.continuous (x := p.1) (y := p.2) (x₀ := q.1) (y₀ := q.2)
      fun a ha b hb => by
        have hs : ∀ a ∈ ({(p.1 : Space d), (p.2 : Space d), (q.1 : Space d), (q.2 : Space d)} : Set (Space d)), a ∈ O := by
          intro a ha
          simp only [mem_insert_iff, mem_singleton_iff] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> exact Subtype.coe_prop _
        exact hj (hs a ha) (hs b hb)
    have h1 : dist (q.1 : Space d) p.1 ≤ dist p q := by rw [dist_comm]; exact le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h2 : dist (q.2 : Space d) p.2 ≤ dist p q := by rw [dist_comm]; exact le_max_right (dist p.1 q.1) (dist p.2 q.2)
    have he := Real.exp_pos m
    rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ he.le, NNReal.coe_ofNat]
    have h3 := (hb q.1.2 p.1.2).trans (mul_le_mul_of_nonneg_left h1 he.le)
    have h4 := (hb q.2.2 p.2.2).trans (mul_le_mul_of_nonneg_left h2 he.le)
    linarith
  refine (ENNReal.continuous_ofReal.comp hL.continuous).congr fun p => ?_
  exact (weightedDistanceIn_eq_ofReal ξ f.continuous (hj p.1.2 p.2.2)).symm

theorem measurable_dist_joint (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {O : Set (Space d)} (hO : IsCompact O) (hOc : Convex ℝ O)
    (hOi : (interior O).Nonempty) : Measurable fun q : C(Space d, ℝ) × (O × O) => weightedDistanceIn ξ q.1 O q.2.1 q.2.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (p : O × O) (f : C(Space d, ℝ)) => weightedDistanceIn ξ f O p.1 p.2)
    (fun f => continuous_dist_compact ξ hO hOc f) fun p => by
      have h1 := measurable_dist_sub hd hξ (U := O) (Or.inr ⟨hO.isClosed, hOc, hOi⟩) (m := fun _ => 0) continuous_const p.1.2 p.2.2
      simpa only [sub_zero] using h1
  exact h.comp measurable_swap

open Classical in
/-- `D_f(x,y;O)^r` for `x ∈ U₁`, `y ∈ U₂`, and `∞` otherwise. -/
def distG (ξ r : ℝ) (O U₁ U₂ : Set (Space d)) (q : C(Space d, ℝ) × (Space d × Space d)) : ℝ≥0∞ :=
  if q.2.1 ∈ U₁ ∧ q.2.2 ∈ U₂ then weightedDistanceIn ξ q.1 O q.2.1 q.2.2 ^ r else ∞

theorem measurable_distG (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) {O U₁ U₂ : Set (Space d)} (hO : IsCompact O) (hOc : Convex ℝ O)
    (hOi : (interior O).Nonempty) (h₁ : MeasurableSet U₁) (h₂ : MeasurableSet U₂) (h₁' : U₁ ⊆ O) (h₂' : U₂ ⊆ O) :
    Measurable (distG ξ r O U₁ U₂) := by
  let s : Set (C(Space d, ℝ) × (Space d × Space d)) := {q | q.2.1 ∈ U₁ ∧ q.2.2 ∈ U₂}
  have hs : MeasurableSet s := ((measurable_fst.comp measurable_snd) h₁).inter ((measurable_snd.comp measurable_snd) h₂)
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have e : s.domRestrict (distG ξ r O U₁ U₂) = fun q : s => (fun q : C(Space d, ℝ) × (O × O) => weightedDistanceIn ξ q.1 O q.2.1 q.2.2 ^ r)
        (q.1.1, (⟨q.1.2.1, h₁' q.2.1⟩, ⟨q.1.2.2, h₂' q.2.2⟩)) := funext fun q => by
      have hq : q.1.2.1 ∈ U₁ ∧ q.1.2.2 ∈ U₂ := q.2
      simp only [domRestrict_apply, distG, hq, and_self, ite_true]
    rw [e]
    have hv : Measurable fun q : s => (q : C(Space d, ℝ) × (Space d × Space d)) := measurable_subtype_coe
    exact ((measurable_dist_joint hd hξ hO hOc hOi).pow_const r).comp (hv.fst.prodMk ((hv.snd.fst.subtype_mk).prodMk (hv.snd.snd.subtype_mk)))
  · have e : sᶜ.domRestrict (distG ξ r O U₁ U₂) = fun _ => ∞ := funext fun q => by
      have hq : ¬ (q.1.2.1 ∈ U₁ ∧ q.1.2.2 ∈ U₂) := q.2
      simp only [domRestrict_apply, distG, hq, ite_false]
    rw [e]; exact measurable_const

/-- Change of variables `x = c + s y` in a ball. -/
theorem lintegral_ball_sim (c : Space d) {s ρ : ℝ} (hs : 0 < s) {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Metric.closedBall c (ρ * s), g x = ENNReal.ofReal (s ^ d) * ∫⁻ y in Metric.closedBall 0 ρ, g (c + s • y) := by
  have hφ : Measurable fun y : Space d => c + s • y := (measurable_const_smul s).const_add c
  have hmap : (volume : Measure (Space d)).map (fun y => c + s • y) = ENNReal.ofReal ((s ^ d)⁻¹) • volume := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (Space d)) hs.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h1
    have h2 : (fun y : Space d => c + s • y) = (fun y => c + y) ∘ fun y => s • y := rfl
    rw [h2, ← Measure.map_map (measurable_const_add c) (measurable_const_smul s), h1, Measure.map_smul, (measurePreserving_add_left volume c).map_eq]
    exact (measurable_const_add c).aemeasurable
  have hpre : (fun y : Space d => c + s • y) ⁻¹' Metric.closedBall c (ρ * s) = Metric.closedBall 0 ρ := by
    ext y
    simp only [mem_preimage, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, sub_zero]
    rw [mul_comm ρ s]; exact mul_le_mul_iff_right₀ hs
  have h := setLIntegral_map (μ := (volume : Measure (Space d))) (s := Metric.closedBall c (ρ * s)) Metric.isClosed_closedBall.measurableSet hg hφ
  rw [hpre, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

variable [NeZero d] {K : NoiseKernel d}

theorem measurable_mu_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ a : ℝ) {k t : ℝ} (hkt : k ≤ t) (ω : Ω) :
    Measurable fun x => ENNReal.ofReal (Real.exp (-betaPar d ξ * S.H k t x ω - a)) :=
  (Real.continuous_exp.comp ((continuous_const.mul (S.continuous_H hkt ω)).sub continuous_const)).measurable.ennreal_ofReal

/-- The mass of a ball of level `k` is `2^{-dk}` times the mass of `B(0,ρ₀)` for another noise on the same space. -/
theorem exists_mass_sim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) {k : ℕ} {t : ℝ≥0} (hkt : (k : ℝ≥0) ≤ t)
    (c : Space d) : ∃ S' : Setup K P, ∀ᵐ ω ∂P, S.mu ξ k t ω (Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(k : ℝ)))) =
      ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℝ))) ^ d) * S'.mu ξ 0 (t - k) ω (Metric.closedBall 0 rhoZero) := by
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  have hc : ((t - k : ℝ≥0) : ℝ) = t - k := by rw [NNReal.coe_sub hkt, NNReal.coe_natCast]
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_simL2 O c (scale_pos (-(k : ℝ)))) K
  refine ⟨S', ?_⟩
  have h1 := (S.band_le hkt').comp_sim K.2 O c (scale_pos (-(k : ℝ))) (scale_pos _)
  have h2 := S'.band_le (sub_nonneg.2 hkt')
  have e1 : (2 : ℝ) ^ (-((t : ℝ) - k)) = (2 : ℝ) ^ (-(t : ℝ)) / (2 : ℝ) ^ (-(k : ℝ)) := by rw [← Real.rpow_sub two_pos]; congr 1; ring
  have e2 : (2 : ℝ) ^ (-(0 : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) / (2 : ℝ) ^ (-(k : ℝ)) := by rw [div_self (scale_pos _).ne', neg_zero, Real.rpow_zero]
  rw [e1, e2, hS'] at h2
  filter_upwards [h1.ae_eq_forall h2] with ω h
  rw [Setup.mu, Setup.mu, withDensity_apply _ Metric.isClosed_closedBall.measurableSet, withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
    lintegral_ball_sim c (scale_pos _) (measurable_mu_weight S ξ _ hkt' ω)]
  congr 1
  refine lintegral_congr fun y => ?_
  have hy : S.H k t (c + (2 : ℝ) ^ (-(k : ℝ)) • y) ω = S'.H 0 (t - k) y ω := h y
  rw [hy, hc, Nat.cast_zero, sub_zero]

/-- Negative moments of the masses of all balls of level `0` and `1`. -/
theorem exists_ball_moment (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k : ℕ), k ≤ 1 → (k : ℝ≥0) ≤ t → ∀ c : Space d,
      ∫⁻ ω, (S.mu ξ k t ω (Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(k : ℝ))))) ^ (-v) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := mesh_mass_negative_moments hd K hξ hq hv
  refine ⟨((1 / 2 : ℝ) ^ d) ^ (-v) * C, by positivity, fun {Ω _ P} S t k hk hkt c => ?_⟩
  obtain ⟨S', hS'⟩ := exists_mass_sim S ξ hkt c
  have hs : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hk))
  have hs0 : (0 : ℝ) < ((2 : ℝ) ^ (-(k : ℝ))) ^ d := pow_pos (scale_pos _) d
  have hpow : ∀ᵐ ω ∂P, (S.mu ξ k t ω (Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-(k : ℝ))))) ^ (-v) =
      ENNReal.ofReal ((((2 : ℝ) ^ (-(k : ℝ))) ^ d) ^ (-v)) * (S'.mu ξ 0 (t - k) ω (Metric.closedBall 0 rhoZero)) ^ (-v) := by
    filter_upwards [hS'] with ω hω
    have h0 := (S'.mu_closedBall_pos ξ (k := 0) (t := t - k) (by simp) ω 0 (show (0 : ℝ) < rhoZero by norm_num [rhoZero])).ne'
    rw [hω, ← ENNReal.ofReal_rpow_of_pos hs0, ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 hs0).ne' h0]
  rw [lintegral_congr_ae hpow, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_left₀ (by norm_num) hs d) (by linarith)))
    (h S' (t - k))

end NonposCharge.Proofs
