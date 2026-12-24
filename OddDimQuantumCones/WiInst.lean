import OddDimQuantumCones.WiDensity
import OddDimQuantumCones.WiKernel
import LBMHigherDim.Frozen.CopyQd

/-!
# The Wiener integrals of Theorem 7.3

`isWienerIntegral_Mt` is (7.6), `isWienerIntegral_Mt_add` is (7.7) and `isWienerIntegral_Sd_add` is (7.8), for the pathwise
`M_t(r) = Mt d (B ω) t r` and with the integrands as they are written in the statement of Theorem 7.3. (7.7) and (7.8) follow from
(7.6), from the formula for `S_t`, by linearity and the shift; no pathwise evolution identity is needed.
`isWienerIntegral_pwzH` and `isWienerIntegral_Lam` are the two integrals of the evolution from an initial state.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open GMCTilings (Kd qd Hd Mt Sd Lam)

namespace OddDimQuantumCones.Wi

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω} {d : ℕ}

/-! ### (7.6) and the moving average `S_t` -/

lemma setIntegral_comp_add_left_Ioi (f : ℝ → ℝ) (a r : ℝ) : ∫ v in Ioi a, f (r + v) = ∫ v in Ioi (r + a), f v := by
  have h := (measurePreserving_add_left volume r).setIntegral_preimage_emb (measurableEmbedding_addLeft r) f
    (Ioi (r + a))
  have e : (fun v => r + v) ⁻¹' Ioi (r + a) = Ioi a := by ext v; simp
  rwa [e] at h

/-- **(7.6)**: `M_t(r) = −∫_{−∞}^t H_d(r + t − s) dB_s`. -/
theorem isWienerIntegral_Mt (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsWienerIntegral B (fun s => -(Iic t).indicator (fun s => 1 - Kd d (r + t - s)) s)
      (fun ω => Mt d (B ω) t r) P := by
  have hi : IntegrableOn (fun v => qd d (r + v) * (1 + |(t - v) - t|)) (Ioi 0) := by
    refine (integrableOn_qd_linear hd hr).congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv' : (0 : ℝ) < v := hv
    simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hv']
  refine (isWienerIntegral_incr hB (ν := volume.restrict (Ioi 0)) (k := fun v => qd d (r + v)) (x := fun v => t - v)
    (y := fun _ => t) (GMCTilings.measurable_qd.comp (by fun_prop)) (by fun_prop) measurable_const hi).congr
    (ae_of_all _ fun s => ?_) (ae_eq_refl _)
  have e1 : ∀ v ∈ Ioi (0 : ℝ), qd d (r + v) * (stepFn (t - v) s - stepFn t s) =
      -(Iic t).indicator (fun _ => (Ioi (t - s)).indicator (fun v => qd d (r + v)) v) s := by
    intro v hv
    have hv' : (0 : ℝ) < v := hv
    have h := stepFn_sub_of_le (show t - v ≤ t by linarith) s
    have h' : stepFn (t - v) s - stepFn t s = -(Ioc (t - v) t).indicator (fun _ => (1 : ℝ)) s := by linarith
    rw [h']
    simp only [indicator_apply, mem_Ioc, mem_Iic, mem_Ioi]
    split_ifs <;> first | (exfalso; grind) | ring
  simp only
  rw [setIntegral_congr_fun measurableSet_Ioi e1]
  by_cases hs : s ≤ t
  · have hts : 0 ≤ t - s := by linarith
    simp only [indicator_of_mem (show s ∈ Iic t from hs)]
    rw [integral_neg, setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi hts)]
    have := setIntegral_comp_add_left_Ioi (qd d) (t - s) r
    rw [this, integral_qd_Ioi hd (by linarith)]
    congr 3; ring
  · simp [hs]

/-- The function of which `S_t` is the Wiener integral: `K_d((t−s)⁺) − K_d((−s)⁺)`. -/
theorem isWienerIntegral_Sd (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) (t : ℝ) :
    IsWienerIntegral B (fun s => Kd d (max (t - s) 0) - Kd d (max (-s) 0)) (fun ω => Sd d (B ω) t) P := by
  have hq := GMCTilings.integrableOn_qd (d := d) hd
  have hi : IntegrableOn (fun v => qd d v * (1 + |(t - v) - (-v)|)) (Ioi 0) := by
    refine (hq.mul_const (1 + |t|)).congr (ae_of_all _ fun v => ?_)
    simp only [sub_neg_eq_add, sub_add_cancel]
  refine (isWienerIntegral_incr hB (ν := volume.restrict (Ioi 0)) (k := qd d) (x := fun v => t - v)
    (y := fun v => -v) GMCTilings.measurable_qd (by fun_prop) (by fun_prop) hi).congr
    (ae_of_all _ fun s => ?_) (ae_eq_refl _)
  have e0 : ∀ a : ℝ, ∫ v in Ioi (0 : ℝ), (Iic a).indicator (qd d) v = Kd d (max a 0) := by
    intro a
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    rcases le_total 0 a with h | h
    · rw [integral_qd_Ioc hd le_rfl h, GMCTilings.Kd_zero hd, max_eq_left h, sub_zero]
    · rw [Ioc_eq_empty (not_lt.2 h), max_eq_right h, GMCTilings.Kd_zero hd]; simp
  have e1 : ∀ v : ℝ, qd d v * (stepFn (t - v) s - stepFn (-v) s) =
      (Iic (t - s)).indicator (qd d) v - (Iic (-s)).indicator (qd d) v := by
    intro v
    rw [stepFn_eq, stepFn_eq]
    simp only [indicator_apply, mem_Ici, mem_Iic]
    split_ifs <;> first | (exfalso; grind) | ring
  simp only [e1]
  rw [integral_sub (hq.indicator measurableSet_Iic) (hq.indicator measurableSet_Iic), e0, e0]

/-! ### (7.7) and (7.8) -/

/-- **(7.7)**: `∫_0^u H_d(r + u − v) dW_v = M_t(r + u) − M_{t+u}(r)` with `W = θ_t B`. -/
theorem isWienerIntegral_Mt_add (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) (t : ℝ) {u r : ℝ} (hu : 0 ≤ u)
    (hr : 0 ≤ r) :
    IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω)) ((Icc 0 u).indicator fun v => 1 - Kd d (r + u - v))
      (fun ω => Mt d (B ω) t (r + u) - Mt d (B ω) (t + u) r) P := by
  refine isWienerIntegral_pathShift (((isWienerIntegral_Mt hd hB t (add_nonneg hr hu)).sub
    (isWienerIntegral_Mt hd hB (t + u) hr)).congr ?_ (ae_eq_refl _))
  filter_upwards [Measure.ae_ne volume t] with s hs
  have e : r + u - (s - t) = r + u + t - s := by ring
  have e' : r + (t + u) - s = r + u + t - s := by ring
  simp only [indicator_apply, mem_Icc, mem_Iic, e, e']
  split_ifs <;> first | (exfalso; grind) | ring

/-- **(7.8)**: `∫_0^u K_d(u − v) dW_v = S_{t+u} − S_t − M_t(u) + M_t(0)` with `W = θ_t B`. -/
theorem isWienerIntegral_Sd_add (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω)) ((Icc 0 u).indicator fun v => Kd d (u - v))
      (fun ω => Sd d (B ω) (t + u) - Sd d (B ω) t - Mt d (B ω) t u + Mt d (B ω) t 0) P := by
  refine isWienerIntegral_pathShift (((((isWienerIntegral_Sd hd hB (t + u)).sub (isWienerIntegral_Sd hd hB t)).sub
    (isWienerIntegral_Mt hd hB t hu)).add (isWienerIntegral_Mt hd hB t le_rfl)).congr ?_ (ae_eq_refl _))
  filter_upwards [Measure.ae_ne volume t] with s hs
  have e : u - (s - t) = u + t - s := by ring
  have e' : t + u - s = u + t - s := by ring
  simp only [indicator_apply, mem_Icc, mem_Iic, e, e', zero_add]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [max_eq_left (by linarith : 0 ≤ u + t - s), max_eq_left (by linarith : 0 ≤ t - s), ite_eq_left h.le,
      ite_eq_left h.le, ite_eq_right (by rintro ⟨h1, -⟩; linarith)]
    ring
  · rw [max_eq_right (by linarith : t - s ≤ 0), ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), GMCTilings.Kd_zero hd]
    by_cases h2 : s ≤ t + u
    · rw [max_eq_left (by linarith : 0 ≤ u + t - s), ite_eq_left ⟨by linarith, by linarith⟩]; ring
    · rw [max_eq_right (by linarith : u + t - s ≤ 0), ite_eq_right (by rintro ⟨-, h1⟩; linarith), GMCTilings.Kd_zero hd]
      ring

/-! ### The evolution from an initial state -/

/-- The common computation: `∫_0^u q_d(r + u − v) W_v dv` is the Wiener integral of `1_{(0,u]}(s) (K(r+u−s) − K(r))`. -/
theorem isWienerIntegral_window (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) {u r : ℝ} (hu : 0 ≤ u)
    (hr : 0 ≤ r) :
    IsWienerIntegral B ((Ioc 0 u).indicator fun s => Kd d (r + u - s) - Kd d r)
      (fun ω => ∫ v in (0 : ℝ)..u, qd d (r + u - v) * B ω v) P := by
  have hi : IntegrableOn (fun v => qd d (r + u - v) * (1 + |v|)) (Ioc 0 u) := by
    refine ((integrable_qd_window (d := d) hd (u := u) hr).mul_const (1 + u)).mono'
      (((GMCTilings.measurable_qd.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [Measure.ae_ne volume u] with v hvu hv
    have hlt : v < u := lt_of_le_of_ne hv.2 hvu
    have hq := GMCTilings.qd_nonneg_of_pos (d := d) hd (show 0 < r + u - v by linarith)
    rw [norm_mul, Real.norm_of_nonneg hq, Real.norm_of_nonneg (by positivity), abs_of_pos hv.1]
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  refine (isWienerIntegral_density hB (ν := volume.restrict (Ioc 0 u)) (k := fun v => qd d (r + u - v))
    (GMCTilings.measurable_qd.comp (by fun_prop)) hi).congr ?_
    (ae_of_all _ fun ω => (intervalIntegral.integral_of_le hu).symm)
  filter_upwards [Measure.ae_ne volume 0] with s hs0
  have e1 : ∀ v ∈ Ioc (0 : ℝ) u, qd d (r + u - v) * stepFn v s =
      (Ioi (0 : ℝ)).indicator (fun _ => (Ici s).indicator (fun v => qd d (r + u - v)) v) s := by
    intro v hv
    have := hv.1
    rw [stepFn_eq]
    simp only [indicator_apply, mem_Ici, mem_Iic, mem_Ioi]
    split_ifs <;> first | (exfalso; grind) | ring
  rw [setIntegral_congr_fun measurableSet_Ioc e1]
  by_cases h0 : 0 < s
  · simp only [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h0)]
    rw [setIntegral_indicator measurableSet_Ici]
    have e2 : Ioc 0 u ∩ Ici s = Icc s u := by
      ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h0.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [e2, integral_Icc_eq_integral_Ioc]
    by_cases hsu : s ≤ u
    · rw [integral_qd_window hd hr hsu, indicator_of_mem (show s ∈ Ioc 0 u from ⟨h0, hsu⟩)]
    · rw [Ioc_eq_empty (fun h => hsu h.le), indicator_of_notMem (fun h => hsu h.2)]; simp
  · rw [indicator_of_notMem (fun h : s ∈ Ioc 0 u => h0 h.1)]
    simp [h0]

/-- **(7.8) from an initial state**: `∫_0^u K_d(u − v) dW_v = Λ_u(W)`. -/
theorem isWienerIntegral_Lam (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) {u : ℝ} (hu : 0 ≤ u) :
    IsWienerIntegral B ((Icc 0 u).indicator fun v => Kd d (u - v)) (fun ω => Lam d u (B ω)) P := by
  refine (isWienerIntegral_window hd hB hu le_rfl).congr ?_ (ae_of_all _ fun ω => ?_)
  · filter_upwards [Measure.ae_ne volume 0] with s hs
    simp only [indicator_apply, mem_Icc, mem_Ioc, zero_add, GMCTilings.Kd_zero hd, sub_zero]
    exact if_congr ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 hs.symm, h.2⟩⟩ rfl rfl
  · simp [Lam]

/-- **(7.7) from an initial state**: `∫_0^u H_d(r + u − v) dW_v = H_d(r) W_u − ∫_0^u q_d(r + u − v) W_v dv`. -/
theorem isWienerIntegral_pwzH (hd : 3 ≤ d) (hB : LBMHigherDim.Copy.IsBMPath B P) {u r : ℝ} (hu : 0 ≤ u)
    (hr : 0 ≤ r) :
    IsWienerIntegral B ((Icc 0 u).indicator fun v => 1 - Kd d (r + u - v))
      (fun ω => Hd d r * B ω u - ∫ v in (0 : ℝ)..u, qd d (r + u - v) * B ω v) P := by
  refine (((isWienerIntegral_stepFn hB u).const_mul (Hd d r)).sub (isWienerIntegral_window hd hB hu hr)).congr ?_
    (ae_eq_refl _)
  filter_upwards [Measure.ae_ne volume 0] with s hs
  simp only [stepFn, indicator_apply, mem_Icc, mem_Ioc, Hd]
  split_ifs <;> first | (exfalso; grind) | ring

end OddDimQuantumCones.Wi
