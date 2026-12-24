import AlmostSureLFPP.MsoTail

/-!
# Step B5, part 6: one site

* `le_cr_path`: if `φ ≥ -t` on `Q_2`, the shell `A_1(0)` costs at least `a⁻¹ e^{-ψt}` for `a⁻¹ D^φ`.
* `sph_tail`: `P(h_{2^{-j}}(z) < -β m) ≤ 2 e^{-β² m/V}` for `j ≤ m`, `|z| ≤ 2^{m+1}`; `V` depends on `d` only.
* `cr_level`: what the package at `(z,2^{-j})` says about the crossing costs of `D` and `T`, with the free unit factor `c`.
* `site_low`: at a good level the factor `c` is not much smaller than `h_r(z) + inf_{Q_2}` of the zoomed cutoff field, because the cost of `T` is at most `Λ s_T e^{ψc}`; so `D` has a lower bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw sphereAvg IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

theorem le_cr_path {ψ a t : ℝ} (hψ : 0 < ψ) (ha : 0 < a) {φ : C(Space d, ℝ)} (hφ : ∀ x ∈ cbox 0 2, -t ≤ φ x) : ENNReal.ofReal (a⁻¹ * Real.exp (-(ψ * t))) ≤ cr (pathMet ψ (nfld ψ a φ)) 0 1 := by
  refine le_trans ?_ (cross_le_cr (F := pathMet ψ (nfld ψ a φ)) (NonposCharge.pathMet_isLength ψ _) (eucCont_T ψ _) (z := 0) one_pos)
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨Q, s, u, hQ, hs, hu, hV, hL⟩ := exists_curve_set hc
  have hc' : ContinuousOn Q (Icc s u) := eucCont_T ψ _ Q s u hQ hL.ne_top
  refine lt_of_le_of_lt ?_ hL
  rw [pathMet_len ψ _ hc', HigherDimLQGMetric.weightedLength]
  refine le_trans ?_ (HigherDimLQGMetric.le_partitionSup_single hQ.1)
  have h1 : (1 : ℝ≥0∞) ≤ edist (Q s) (Q u) := by
    by_contra h
    rw [not_le, ← ENNReal.ofReal_one, edist_lt_ofReal, dist_eq_norm] at h
    refine hu.2 fun i => ?_
    have k1 := (PiLp.norm_apply_le (Q s - Q u) i).trans_lt h
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at k1
    have k2 := hs.1 i
    have k3 := abs_add_le (Q u i - Q s i) (Q s i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at k3
    linarith
  refine le_trans (by rw [mul_one]) (mul_le_mul' (HigherDimLQGMetric.le_infAlong fun r hr => ?_) (h1.trans (eVariationOn.edist_le Q (left_mem_Icc.2 hQ.1) (right_mem_Icc.2 hQ.1))))
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Q r ∈ cbox (0 : Space d) 2 := fun i => ((hV (mem_image_of_mem Q hr)).1 i).trans (by norm_num)
  have h3 := hφ _ h2
  simp only [expW, nfld, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [mul_sub, mul_div_cancel₀ _ hψ.ne', Real.exp_sub, Real.exp_log ha, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (inv_pos.2 ha).le

theorem sph_tail (hd : 2 ≤ d) : ∃ V : ℝ, 0 < V ∧ ∀ (m j : ℕ) (z : Space d), 1 ≤ m → j ≤ m → z ∈ cbox 0 ((2 : ℝ) ^ (m + 1)) → ∀ β : ℝ, 0 ≤ β →
    normLGFLaw d {g | sphereAvg g (rad j) z < -(β * m)} ≤ ENNReal.ofReal (2 * Real.exp (-(β ^ 2 * m / V))) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  let V₀ : ℝ := 3 + 3 * 2 ^ d + 2 * Real.log (2 * d + 2) + |HigherDimLQGMetric.sphEnergy d|
  have hlog : 0 ≤ Real.log (2 * d + 2) := Real.log_nonneg (by linarith)
  have hV₀ : 0 < V₀ := by positivity
  refine ⟨2 * V₀, by positivity, fun m j z hm hj hz β hβ => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hL : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hz' : ‖z‖ ≤ d * 2 ^ (m + 1) := by
    have h1 := norm_toLp_le_sqrt_dim_mul_norm (WithLp.ofLp z)
    have h2 : ‖WithLp.ofLp z‖ ≤ 2 ^ (m + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simpa using hz i
    have h3 : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    exact h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
  have hvar := ConformalDimension.Chaos.variance_sphereAvg_le hd (normLGF_id hd) (rad j).2 (Low.rad_le_one j) hz'
  have hlaw := ConformalDimension.Chaos.hasLaw_sphereAvg hd (normLGF_id hd) (rad j).2 z
  have e1 : -Real.log (rad j : ℝ) = j * Real.log 2 := by
    change -Real.log ((2 : ℝ) ^ (-(j : ℝ))) = _
    rw [Real.log_rpow two_pos]; ring
  have e2 : Real.log ((d : ℝ) * 2 ^ (m + 1) + 2) ≤ Real.log (2 * d + 2) + m := by
    have h1 : (d : ℝ) * 2 ^ (m + 1) + 2 ≤ (2 * d + 2) * 2 ^ m := by rw [pow_succ]; nlinarith
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    nlinarith
  have hv : Var[fun g : Distribution d => sphereAvg (id g) (rad j) z; normLGFLaw d] ≤ V₀ * m := by
    refine hvar.trans ?_
    rw [e1, ConformalDimension.Chaos.sphVarConst]
    have h1 : (0 : ℝ) ≤ 3 * 2 ^ d + 2 * Real.log (2 * d + 2) + |HigherDimLQGMetric.sphEnergy d| := by positivity
    have h2 : (3 * 2 ^ d + 2 * Real.log (2 * d + 2) + |HigherDimLQGMetric.sphEnergy d|) * 1 ≤ (3 * 2 ^ d + 2 * Real.log (2 * d + 2) + |HigherDimLQGMetric.sphEnergy d|) * m := mul_le_mul_of_nonneg_left hm1 h1
    have h3 : (j : ℝ) * Real.log 2 ≤ m := by nlinarith
    simp only [V₀]
    nlinarith
  have ht := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw (by positivity : 0 < V₀ * m) ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le hv) (by positivity : 0 ≤ β * m)
  refine (measure_mono fun g hg => ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (ht.trans (le_of_eq ?_))))
  · have h1 : sphereAvg g (rad j) z < -(β * m) := hg
    have h2 := neg_abs_le (sphereAvg g (rad j) z)
    change β * m ≤ |sphereAvg g (rad j) z|
    linarith
  · congr 2; field_simp

/-! ### The package at one level -/

theorem le_of_aff {F : ExtMetric (Space d)} (hF : F.IsLength) (hE : EucCont F) {u ϱ : PosReal} {z : Space d} {x : ℝ} (h : ENNReal.ofReal x ≤ intSetDist (affMet u⁻¹ ϱ z F) (shl 0 1) (lsph 0 1) (lsph 0 2)) : ENNReal.ofReal (x * u) ≤ cr F z ϱ := by
  have h0 : affE ϱ z 0 = z := by rw [affE_apply, smul_zero, add_zero]
  have hS : ∀ t : ℝ, affE ϱ z '' lsph 0 t = lsph z (ϱ * t) := fun t => Set.ext fun y => by
    obtain ⟨w, rfl⟩ := (affE ϱ z).surjective y
    have h1 := Skel.affE_mem_lsph (ϱ := ϱ) (z := z) (w := 0) (x := w) (t := t)
    rw [h0] at h1
    rw [(affE ϱ z).injective.mem_set_image, h1]
  rw [intSetDist_aff, image_shl, hS, hS, h0, mul_one, mul_comm (ϱ : ℝ) 2] at h
  exact ofReal_le_inv_mul u.2 (h.trans (mul_le_mul_right (cross_le_cr hF hE ϱ.2) _))

theorem ge_of_aff {F : ExtMetric (Space d)} {u ϱ : PosReal} {z : Space d} {x : ℝ} (h : intSetDist (affMet u⁻¹ ϱ z F) (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal x) : cr F z ϱ ≤ ENNReal.ofReal (x * u) := by
  have hu : (0 : ℝ) < u := u.2
  have h1 := cr_le_cross (F := affMet u⁻¹ ϱ z F) 0 (r := 1)
  rw [mul_one, cr_aff] at h1
  have h2 : ENNReal.ofReal (u : ℝ) * (ENNReal.ofReal ((u⁻¹ : PosReal) : ℝ) * cr F z ϱ) = cr F z ϱ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le]
    change ENNReal.ofReal ((u : ℝ) * (u : ℝ)⁻¹) * _ = _
    rw [mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]
  rw [mul_comm, ENNReal.ofReal_mul hu.le, ← h2]
  exact mul_le_mul_right (h1.trans h) _

/-- **The package at `(z,2^{-j})`**: both costs are in the units with one common factor `c`. -/
theorem cr_level {ψ q v Λ : ℝ} {a : Scale → ℝ} {D T : ExtMetric (Space d)} (h1 : D.IsLength) (h2 : EucCont D) (h3 : T.IsLength) (h4 : EucCont T) {z : Space d} {j : ℕ} (h : (Tst.pkg Λ).At ψ q a v D T z j) :
    ∃ c : ℝ, ENNReal.ofReal (Λ⁻¹ * uD ψ q j c) ≤ cr D z (rad j) ∧ cr D z (rad j) ≤ ENNReal.ofReal (Λ * uD ψ q j c) ∧ ENNReal.ofReal (Λ⁻¹ * uT ψ a v j c) ≤ cr T z (rad j) ∧ cr T z (rad j) ≤ ENNReal.ofReal (Λ * uT ψ a v j c) := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, le_of_aff h1 h2 h.half_D.cross_lower, ge_of_aff h.half_D.cross_upper, le_of_aff h3 h4 h.half_T.cross_lower, ge_of_aff h.half_T.cross_upper⟩

theorem uD_val (ψ q : ℝ) (j : ℕ) (c : ℝ) : (uD ψ q j c : ℝ) = (2 : ℝ) ^ (-(ψ * q * j)) * Real.exp (ψ * c) := by
  change ((2 : ℝ) ^ (-(j : ℝ))) ^ (ψ * q) * _ = _
  rw [← Real.rpow_mul two_pos.le]; congr 2; ring

/-- **Lower bound for `D` at one good level.** `x₀` is a lower bound of the cost of the zoomed `T`. -/
theorem site_low {ψ q v Λ x₀ c₀ : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hΛ : 0 < Λ) {D T T' : ExtMetric (Space d)} (h1 : D.IsLength) (h2 : EucCont D) (h3 : T.IsLength) (h4 : EucCont T) {z : Space d} {j : ℕ} (h : (Tst.pkg Λ).At ψ q a v D T z j)
    (hT : affMet (uT ψ a v j c₀)⁻¹ (rad j) z T = T') (hx : ENNReal.ofReal x₀ ≤ cr T' 0 1) : ENNReal.ofReal (Λ⁻¹ * Λ⁻¹ * x₀ * ((2 : ℝ) ^ (-(ψ * q * j)) * Real.exp (ψ * c₀))) ≤ cr D z (rad j) := by
  obtain ⟨c, k1, -, -, k4⟩ := cr_level h1 h2 h3 h4 h
  rw [← hT, cr_aff] at hx
  have k5 := (ofReal_le_inv_mul (uT ψ a v j c₀).2 hx).trans k4
  have hu : 0 < Λ * (uT ψ a v j c : ℝ) := mul_pos hΛ (uT ψ a v j c).2
  have k6 := (ENNReal.ofReal_le_ofReal_iff hu.le).1 k5
  rw [uT_val ha, uT_val ha] at k6
  have hs := sT_pos ha v j
  have k7 : x₀ * Real.exp (ψ * c₀) ≤ Λ * Real.exp (ψ * c) := le_of_mul_le_mul_left (by linarith) hs
  refine (ENNReal.ofReal_le_ofReal ?_).trans k1
  rw [uD_val]
  have hp : (0 : ℝ) < 2 ^ (-(ψ * q * j)) := by positivity
  calc Λ⁻¹ * Λ⁻¹ * x₀ * ((2 : ℝ) ^ (-(ψ * q * j)) * Real.exp (ψ * c₀)) = Λ⁻¹ * Λ⁻¹ * 2 ^ (-(ψ * q * j)) * (x₀ * Real.exp (ψ * c₀)) := by ring
    _ ≤ Λ⁻¹ * Λ⁻¹ * 2 ^ (-(ψ * q * j)) * (Λ * Real.exp (ψ * c)) := mul_le_mul_of_nonneg_left k7 (by positivity)
    _ = _ := by field_simp

end AlmostSureLFPP.Mso
