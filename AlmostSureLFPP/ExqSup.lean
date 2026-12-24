import AlmostSureLFPP.ExqGauss
import LQGMetric.Papers.DFGPS.L2_6
import LQGMetric.Papers.DFGPS.L2_8GenHeat
import HigherDimLFPP.Field.OscBlock

/-!
# The exponent in the plane, part 4: a mollifier against the heat kernel

`sup_tail`: for `2^{-n-1} ≤ ε ≤ 2^{-n}`, `sup |h ∗ ϱ_ε - h ∗ p_{δ²/2}|`, `δ = 2^{-n}`, over the unit square is at most `C √n` up to a small probability.
Proof: on a ball of radius `2δ` the difference has, by scaling, the law of the difference at scale one, which has a Gaussian tail; then a union over `9 · 4^n` balls.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open LQGMetric (heatMollify)
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- The rescaled, recentered field. -/
def resc (r : ℝ) (z : Space 2) (h : Distribution 2) : Distribution 2 := HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r z h) (-sphereAvg h r z)

theorem measurable_resc (r : ℝ) (z : Space 2) : Measurable (resc r z) :=
  HigherDimLQGMetric.measurable_addConst.comp ((HigherDimLQGMetric.measurable_affineComp r z).prodMk (HigherDimLQGMetric.measurable_sphereAvg_left r z).neg)

theorem map_resc {r : ℝ} (hr : 0 < r) (z : Space 2) : (normLGFLaw 2).map (resc r z) = normLGFLaw 2 := by
  have := isNormalizedLGF_id.map_affineComp_sub_sphereAvg le_rfl hr z
  rw [Measure.map_id] at this
  exact this

theorem prob_resc_le {r : ℝ} (hr : 0 < r) (z : Space 2) (E : Set (Distribution 2)) : normLGFLaw 2 (resc r z ⁻¹' E) ≤ normLGFLaw 2 E := by
  conv_rhs => rw [← map_resc hr z]
  exact Measure.le_map_apply (measurable_resc r z).aemeasurable E

theorem mollify_resc (ϱ : Mollifier 2) (ε r : Scale) (z x : Space 2) (h : Distribution 2) :
    mollify ϱ ε h (r.1 • x + z) = mollify ϱ (S11.divScale ε r) (resc r.1 z h) x + sphereAvg h r.1 z := by
  rw [S11.mollify_affine, resc, mollify_addConst]; ring

/-- Almost surely, the heat mollification of the rescaled field, at all points. -/
theorem heat_resc {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (z : Space 2) :
    ∀ᵐ h ∂normLGFLaw 2, ∀ w : ℂ, heatMollify δ (toC h) (iso.symm z + r * w) = heatMollify (δ / r) (toC (resc r z h)) w + sphereAvg h r z := by
  have hh := isWholePlaneGFF_toC isNormalizedLGF_id.1
  have hk : LQGMetric.IsWholePlaneGFF (fun h : Distribution 2 => LQGMetric.affineComp r (iso.symm z) (toC h)) (normLGFLaw 2) := hh.affineComp hr _
  have hn : δ / r ≠ 0 := (div_pos hδ hr).ne'
  filter_upwards [LQGMetric.DFGPS.ae_heatMollify_affineComp_trans hh hδ.ne' hr (iso.symm z), hk.ae_tendstoLocallyUniformly_heatMollify (δ / r) hn] with h h1 h2 w
  have h3 := LQGMetric.DFGPS.heatMollify_addConst_of_tendsto hn ((tendstoLocallyUniformlyOn_univ.2 h2.1).tendsto_at (mem_univ w)) (-sphereAvg h r z)
  have h4 : toC (resc r z h) = LQGMetric.addConst (LQGMetric.affineComp r (iso.symm z) (toC h)) (-sphereAvg h r z) := by
    rw [resc, toC_addConst, ← toC_affineComp hr, iso.apply_symm_apply]
  have h5 := h1 w
  simp only [id_eq] at h5
  rw [h4, h3, h5]
  ring

theorem tail_sphereAvg : ∃ v : ℝ, 0 < v ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → ∀ T : ℝ, 0 ≤ T →
    normLGFLaw 2 {h | T < |sphereAvg h u 0|} ≤ ENNReal.ofReal (2 * Real.exp (-T ^ 2 / (2 * v))) := by
  let V := ConformalDimension.Chaos.sphVarConst 2 0
  have hV : 0 ≤ V := ConformalDimension.Chaos.sphVarConst_nonneg le_rfl
  refine ⟨Real.log 2 + V, by have := Real.log_pos one_lt_two; linarith, fun u hu hu1 T hT => ?_⟩
  have hu0 : 0 < u := by linarith
  have hvar := ConformalDimension.Chaos.variance_sphereAvg_le le_rfl isNormalizedLGF_id hu0 hu1 (z := 0) (R := 0) (by simp)
  have hl : -Real.log u ≤ Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) (by rw [inv_le_comm₀ hu0 two_pos]; linarith)
  have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg le_rfl isNormalizedLGF_id hu0 (0 : Space 2)
  have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw (by have := Real.log_pos one_lt_two; linarith : 0 < Real.log 2 + V)
    ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le (hvar.trans (by change _ + V ≤ _; linarith))) hT
  refine (measure_mono fun h hh => ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal ht))
  exact le_of_lt (show T < _ from hh)

/-- The tail at scale one, uniform in the ratio `u` of the two scales. -/
theorem tail_one (ϱ : Mollifier 2) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : Scale, 1 / 2 ≤ u.1 → u.1 ≤ 1 → ∀ T : ℝ, 0 ≤ T →
    normLGFLaw 2 {h | ∃ x : Space 2, ‖x‖ ≤ 2 ∧ T < |mollify ϱ u h x - heatMollify 1 (toC h) (iso.symm x)|} ≤ ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := tail_mollify ϱ 4
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := tail_heat 2
  obtain ⟨v, hv, h₃⟩ := tail_sphereAvg
  set c := min (min c₁ c₂) (1 / (2 * v)) / 9 with hc
  have hm : 0 < min (min c₁ c₂) (1 / (2 * v)) := lt_min (lt_min hc₁ hc₂) (by positivity)
  refine ⟨c, C₁ + C₂ + 2, by positivity, by positivity, fun u hu hu1 T hT => ?_⟩
  have hT3 : 0 ≤ T / 3 := by positivity
  let E₁ := resc u.1 0 ⁻¹' {h | ∃ x : Space 2, ‖x‖ ≤ 4 ∧ T / 3 < |mollify ϱ ⟨1, one_pos⟩ h x|}
  let E₂ : Set (Distribution 2) := {h | ∃ z : ℂ, ‖z‖ ≤ 2 ∧ T / 3 < |heatMollify 1 (toC h) z|}
  let E₃ : Set (Distribution 2) := {h | T / 3 < |sphereAvg h u.1 0|}
  have hsub : {h | ∃ x : Space 2, ‖x‖ ≤ 2 ∧ T < |mollify ϱ u h x - heatMollify 1 (toC h) (iso.symm x)|} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro h ⟨x, hx, hlt⟩
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨n1, n2⟩, n3⟩ := hno
    have hu0 := u.2
    have e : u.1 • (u.1⁻¹ • x) + 0 = x := by rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul, add_zero]
    have hy : ‖u.1⁻¹ • x‖ ≤ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0)]
      have : u.1⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 two_pos]; linarith
      nlinarith [norm_nonneg x, inv_pos.2 hu0]
    have hs : S11.divScale u u = ⟨1, one_pos⟩ := Subtype.ext (div_self hu0.ne')
    have h1 := mollify_resc ϱ u u 0 (u.1⁻¹ • x) h
    rw [e, hs] at h1
    have a1 : |mollify ϱ ⟨1, one_pos⟩ (resc u.1 0 h) (u.1⁻¹ • x)| ≤ T / 3 := not_lt.1 fun hl => n1 ⟨_, hy, hl⟩
    have a2 : |heatMollify 1 (toC h) (iso.symm x)| ≤ T / 3 := not_lt.1 fun hl => n2 ⟨_, by rwa [iso.symm.norm_map], hl⟩
    have a3 : |sphereAvg h u.1 0| ≤ T / 3 := not_lt.1 fun hl => n3 hl
    rw [h1] at hlt
    rw [abs_le] at a1 a2 a3
    refine absurd hlt (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hexp : ∀ c', min (min c₁ c₂) (1 / (2 * v)) ≤ c' → Real.exp (-c' * (T / 3) ^ 2) ≤ Real.exp (-c * T ^ 2) := fun c' hc' => by
    refine Real.exp_le_exp.2 ?_
    have : c * T ^ 2 = min (min c₁ c₂) (1 / (2 * v)) * (T / 3) ^ 2 := by rw [hc]; ring
    have h2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg (T / 3))
    linarith
  have b1 := (prob_resc_le u.2 0 _).trans (h₁ (T / 3) hT3)
  have b2 := h₂ (T / 3) hT3
  have b3 := h₃ u.1 hu hu1 (T / 3) hT3
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add b1 b2)) b3).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := hexp c₁ ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hexp c₂ ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hexp (1 / (2 * v)) (min_le_right _ _)
  rw [show -(T / 3) ^ 2 / (2 * v) = -(1 / (2 * v)) * (T / 3) ^ 2 by ring]
  nlinarith

/-- The tail on a ball of radius `2δ`, uniform in the centre and the scale. -/
theorem tail_local (ϱ : Mollifier 2) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε δ : Scale, δ.1 / 2 ≤ ε.1 → ε.1 ≤ δ.1 → ∀ z : Space 2, ∀ T : ℝ, 0 ≤ T →
    normLGFLaw 2 {h | ∃ x : Space 2, ‖x - z‖ ≤ 2 * δ.1 ∧ T < |mollify ϱ ε h x - heatMollify δ.1 (toC h) (iso.symm x)|} ≤ ENNReal.ofReal (C * Real.exp (-c * T ^ 2)) := by
  obtain ⟨c, C, hc, hC, H⟩ := tail_one ϱ
  refine ⟨c, C, hc, hC, fun ε δ h1 h2 z T hT => ?_⟩
  have hδ := δ.2
  have hb := H (S11.divScale ε δ) (by change _ ≤ ε.1 / δ.1; rw [le_div_iff₀ hδ]; linarith) (by change ε.1 / δ.1 ≤ 1; rw [div_le_one hδ]; exact h2) T hT
  refine (measure_mono_ae ?_).trans ((prob_resc_le hδ z _).trans hb)
  filter_upwards [heat_resc hδ hδ z] with h hh
  rintro ⟨x, hx, hlt⟩
  have e : δ.1 • (δ.1⁻¹ • (x - z)) + z = x := by rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, sub_add_cancel]
  refine ⟨δ.1⁻¹ • (x - z), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), inv_mul_le_iff₀ hδ]; linarith
  · have a1 := mollify_resc ϱ ε δ z (δ.1⁻¹ • (x - z)) h
    rw [e] at a1
    have a2 := hh (iso.symm (δ.1⁻¹ • (x - z)))
    have e2 : iso.symm z + δ.1 * iso.symm (δ.1⁻¹ • (x - z)) = iso.symm x := by
      conv_rhs => rw [← e]
      rw [map_add, map_smul iso.symm δ.1, Complex.real_smul, add_comm]
    rw [e2, div_self hδ.ne'] at a2
    rw [a1, a2] at hlt
    simpa using hlt

/-- **The comparison**: over the unit square `|h ∗ ϱ_ε - h ∗ p_{δ²/2}| ≤ C √n` for `δ = 2^{-n}`, `δ/2 ≤ ε ≤ δ`, up to a probability that tends to zero with `n`. -/
theorem sup_tail (ϱ : Mollifier 2) : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ n / 2 ≤ ε.1 → ε.1 ≤ (2 : ℝ)⁻¹ ^ n →
    normLGFLaw 2 {h | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space 2) 1, C * √n < |mollify ϱ ε h x - heatMollify ((2 : ℝ)⁻¹ ^ n) (toC h) (iso.symm x)|} ≤ ENNReal.ofReal ζ := by
  obtain ⟨c, B, hc, hB, H⟩ := tail_local ϱ
  refine ⟨√(3 / c), Real.sqrt_pos.2 (by positivity), fun ζ hζ => ?_⟩
  have hlim : Tendsto (fun n : ℕ => 9 * B * (Real.exp (-1)) ^ n) atTop (𝓝 (9 * B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul _
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hζ)] with n hn ε h1 h2
  let δ : Scale := ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
  have hδ1 : δ.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let G := HigherDimLFPP.Osc.grid (0 : Space 2) 1 δ.1
  let T := √(3 / c) * √n
  have hT : 0 ≤ T := by positivity
  let E : Space 2 → Set (Distribution 2) := fun z => {h | ∃ x : Space 2, ‖x - z‖ ≤ 2 * δ.1 ∧ T < |mollify ϱ ε h x - heatMollify δ.1 (toC h) (iso.symm x)|}
  have hsub : {h | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space 2) 1, T < |mollify ϱ ε h x - heatMollify δ.1 (toC h) (iso.symm x)|} ⊆ ⋃ z ∈ G, E z := by
    rintro h ⟨x, hx, hl⟩
    refine mem_biUnion (HigherDimLFPP.Osc.gridOf_mem_grid (0 : Space 2) δ.2 hx) ⟨x, (HigherDimLFPP.Osc.norm_sub_gridOf_le (0 : Space 2) δ.2 hx).trans ?_, hl⟩
    refine mul_le_mul_of_nonneg_right ?_ δ.2.le
    rw [Real.sqrt_le_left two_pos.le]; norm_num
  have hsum := (measure_mono hsub).trans ((measure_biUnion_finset_le (μ := normLGFLaw 2) G E).trans (Finset.sum_le_sum fun z _ => H ε δ h1 h2 z T hT))
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg G.card)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hn.le)
  have hinv : 1 / δ.1 = 2 ^ n := by simp [δ]
  have hcard : (G.card : ℝ) ≤ 9 * 4 ^ n := by
    refine (HigherDimLFPP.Osc.card_grid_le (0 : Space 2) zero_le_one δ.2).trans ?_
    have h3 : 2 * 1 / δ.1 + 1 ≤ 3 * 2 ^ n := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [mul_div_assoc, hinv]; linarith
    calc (2 * 1 / δ.1 + 1) ^ 2 ≤ (3 * 2 ^ n : ℝ) ^ 2 := pow_le_pow_left₀ (by have := δ.2; positivity) h3 2
      _ = 9 * 4 ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hT2 : -c * T ^ 2 = n * (-3) := by
    simp only [T]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have h4 : 4 * Real.exp (-3) ≤ Real.exp (-1) := by
    have h5 : (4 : ℝ) ≤ Real.exp 2 := by
      have h6 := Real.add_one_le_exp (1 : ℝ)
      have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc 4 * Real.exp (-3) ≤ Real.exp 2 * Real.exp (-3) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  calc (G.card : ℝ) * (B * Real.exp (-c * T ^ 2)) ≤ 9 * 4 ^ n * (B * Real.exp (-c * T ^ 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 9 * B * (4 * Real.exp (-3)) ^ n := by rw [hT2, Real.exp_nat_mul, mul_pow]; ring
    _ ≤ 9 * B * Real.exp (-1) ^ n := by gcongr

end AlmostSureLFPP.Exq
