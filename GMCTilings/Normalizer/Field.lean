import GMCTilings.Normalizer.Laplace
import GMCTilings.Normalizer.Mecke

/-!
# The field of Definition 4.A, insertions, and the named input of Lemma 4.D

`covKer`, `qDens` are `C(x,y)`, `q_β(x)` of T3 Definition 4.A and Lemma 4.C(b), written with W4's `sphPot` and `κ_σ`; `insF β z` is the Cameron–Martin shift `β C(z,·)`.

**Named input.** `InsertionInput d β` is T3's (4.b), (4.c), for `T = D₀`: Lemma 4.D, proved by block D as `GMCTilings.insertionInput`, which is why that block imports this file. (D2) on open sets replaces its shift rule (see `gmc_insF_ball_ge`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `C(x,y) = -log|x-y| + ℓ(x) + ℓ(y) - c₀`. -/
noncomputable def covKer (d : ℕ) (x y : Rd d) : ℝ := -Real.log ‖x - y‖ - sphPot d x - sphPot d y + kappaSphere d

/-- `q_β(x) = exp{β²(ℓ(x) - c₀)}`. -/
noncomputable def qDens (β : ℝ) (x : Rd d) : ℝ := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * sphPot d x)

/-- The insertion `β C(z,·)`. -/
noncomputable def insFun (d : ℕ) (β : ℝ) (z y : Rd d) : ℝ := β * covKer d z y

/-- The insertion, as a distribution. -/
noncomputable def insF (β : ℝ) (z : Rd d) : DistRd d := distOfFun (insFun d β z)

/-- `D₀ = B(0,1/4)`. -/
abbrev D0 (d : ℕ) : Set (Euc d) := ball 0 (1 / 4)

lemma measurableSet_D0 : MeasurableSet (D0 d) := measurableSet_ball

lemma measurable_covKer (hd : 2 ≤ d) : Measurable fun p : Rd d × Rd d => covKer d p.1 p.2 := by
  unfold covKer
  have h1 := (continuous_sphPot (d := d) hd).measurable
  exact (((measurable_fst.sub measurable_snd).norm.log.neg.sub (h1.comp measurable_fst)).sub (h1.comp measurable_snd)).add_const _

lemma measurable_insFun (hd : 2 ≤ d) (β : ℝ) (z : Rd d) : Measurable (insFun d β z) :=
  ((measurable_covKer hd).comp (measurable_const.prodMk measurable_id)).const_mul β

lemma locallyIntegrable_insFun (hd : 2 ≤ d) (β : ℝ) (z : Rd d) : LocallyIntegrable (insFun d β z) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := locallyIntegrable_logIns hd1 1 z
  have hc : LocallyIntegrable fun y : Rd d => -sphPot d z - sphPot d y + kappaSphere d :=
    (by have := continuous_sphPot (d := d) hd; fun_prop : Continuous fun y : Rd d => -sphPot d z - sphPot d y + kappaSphere d).locallyIntegrable
  have h2 := (h1.add hc).smul β
  refine h2.congr (ae_of_all _ fun y => ?_)
  simp only [insFun, covKer, logIns, Pi.smul_apply, Pi.add_apply, smul_eq_mul, norm_sub_rev z y]
  ring

lemma continuousOn_insFun (hd : 2 ≤ d) (β : ℝ) (z : Rd d) : ContinuousOn (insFun d β z) {z}ᶜ := by
  have hc := continuous_sphPot (d := d) hd
  unfold insFun covKer
  refine continuousOn_const.mul ?_
  refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.neg ?_) continuousOn_const) hc.continuousOn) continuousOn_const
  refine ContinuousOn.log (by fun_prop) fun y hy => ?_
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hy))

/-- The shift is jointly measurable. -/
theorem measurable_add_insF (hd : 2 ≤ d) (β : ℝ) {P : Type*} [MeasurableSpace P] {G : P → DistRd d} (hG : Measurable G) {Z : P → Rd d}
    (hZ : Measurable Z) : Measurable fun p => G p + insF β (Z p) := by
  rw [measurable_distOn_iff]
  intro φ
  simp only [add_apply, insF]
  refine ((measurable_distOn_apply φ).comp hG).add ?_
  have e : ∀ p, distOfFun (insFun d β (Z p)) φ = ∫ y, φ y * insFun d β (Z p) y := fun p =>
    distOfFun_apply (locallyIntegrable_insFun hd β _) φ
  simp_rw [e]
  have hj : Measurable fun q : Rd d × Rd d => φ q.2 * insFun d β q.1 q.2 :=
    ((φ.continuous.comp continuous_snd).measurable).mul ((measurable_covKer hd).const_mul β)
  have hsm := hj.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))
  exact hsm.measurable.comp hZ

/-- **T3 (4.b), (4.c)** for `T = D₀`: Lemma 4.D of block D. -/
structure InsertionInput (d : ℕ) (β : ℝ) : Prop where
  one : ∀ F : DistRd d → Euc d → ℝ≥0∞, Measurable (fun p : DistRd d × Euc d => F p.1 p.2) →
    ∫⁻ g, ∫⁻ z in D0 d, F g z ∂gmc β g ∂normLGFLaw d =
      ∫⁻ z in D0 d, ENNReal.ofReal (qDens β z) * ∫⁻ g, F (g + insF β z) z ∂normLGFLaw d
  two : ∀ F : DistRd d → Euc d → Euc d → ℝ≥0∞, Measurable (fun p : DistRd d × Euc d × Euc d => F p.1 p.2.1 p.2.2) →
    ∫⁻ g, ∫⁻ v in D0 d, ∫⁻ w in D0 d, F g v w ∂gmc β g ∂gmc β g ∂normLGFLaw d =
      ∫⁻ v in D0 d, ∫⁻ w in D0 d, ENNReal.ofReal (qDens β v * qDens β w * Real.exp (β ^ 2 * covKer d v w)) *
        ∫⁻ g, F (g + insF β v + insF β w) v w ∂normLGFLaw d

/-! ### The bound on the covariance kernel on `D₀` -/

/-- The bound `A_H` on `ℓ(x) + ℓ(y) - c₀`, for `x, y ∈ B(0,1)`. -/
noncomputable def cAH (d : ℕ) : ℝ := 2 * (2 ^ d + Real.log 2) + |kappaSphere d|

lemma cAH_nonneg (d : ℕ) : 0 ≤ cAH d := by
  unfold cAH
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  positivity

lemma abs_sphPot_le_of_lt_one (hd : 2 ≤ d) {x : Rd d} (hx : ‖x‖ ≤ 1) : |sphPot d x| ≤ 2 ^ d + Real.log 2 := by
  refine (abs_sphPot_le hd x).trans ?_
  have := Real.log_le_log (by positivity) (by linarith : ‖x‖ + 1 ≤ 2)
  linarith

lemma abs_covKer_add_log_le (hd : 2 ≤ d) {x y : Rd d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |covKer d x y + Real.log ‖x - y‖| ≤ cAH d := by
  have h1 := abs_le.1 (abs_sphPot_le_of_lt_one hd hx)
  have h2 := abs_le.1 (abs_sphPot_le_of_lt_one hd hy)
  have h3 := abs_le.1 (le_refl |kappaSphere d|)
  unfold cAH covKer
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma qDens_le (hd : 2 ≤ d) (β : ℝ) {x : Rd d} (hx : ‖x‖ ≤ 1) : qDens β x ≤ Real.exp (β ^ 2 * cAH d) := by
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (abs_sphPot_le_of_lt_one hd hx)
  have h3 := le_abs_self (kappaSphere d)
  have hβ := sq_nonneg β
  have : kappaSphere d - sphPot d x ≤ cAH d := by
    unfold cAH
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have : (0:ℝ) ≤ 2 ^ d := by positivity
    linarith [h1.1]
  nlinarith

lemma qDens_pos (β : ℝ) (x : Rd d) : 0 < qDens β x := Real.exp_pos _

lemma le_qDens (hd : 2 ≤ d) (β : ℝ) {x : Rd d} (hx : ‖x‖ ≤ 1) : Real.exp (-(β ^ 2 * cAH d)) ≤ qDens β x := by
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (abs_sphPot_le_of_lt_one hd hx)
  have h3 := neg_abs_le (kappaSphere d)
  have hβ := sq_nonneg β
  have : -cAH d ≤ kappaSphere d - sphPot d x := by
    unfold cAH
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have : (0:ℝ) ≤ 2 ^ d := by positivity
    linarith [h1.2]
  nlinarith

/-- `q_β(v) q_β(w) e^{β²C(v,w)} ≤ A |v-w|^{-β²}` on `B(0,1)`. -/
lemma q_mul_q_mul_exp_le (hd : 2 ≤ d) (β : ℝ) {v w : Rd d} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hvw : v ≠ w) :
    qDens β v * qDens β w * Real.exp (β ^ 2 * covKer d v w) ≤ Real.exp (3 * (β ^ 2 * cAH d)) * ‖w - v‖ ^ (-β ^ 2) := by
  have hr : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw.symm)
  have h1 := abs_le.1 (abs_covKer_add_log_le hd hv hw)
  have hβ := sq_nonneg β
  have e : ‖w - v‖ ^ (-β ^ 2) = Real.exp (β ^ 2 * -Real.log ‖v - w‖) := by
    rw [Real.rpow_def_of_pos hr, norm_sub_rev w v]
    congr 1
    ring
  have h2 : Real.exp (β ^ 2 * covKer d v w) ≤ Real.exp (β ^ 2 * cAH d) * ‖w - v‖ ^ (-β ^ 2) := by
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : covKer d v w ≤ cAH d + -Real.log ‖v - w‖ := by linarith [h1.2]
    nlinarith
  have h3 := qDens_le hd β hv
  have h4 := qDens_le hd β hw
  have hq0 := qDens_pos β v
  have hq1 := qDens_pos β w
  have hexp : Real.exp (3 * (β ^ 2 * cAH d)) = Real.exp (β ^ 2 * cAH d) * Real.exp (β ^ 2 * cAH d) * Real.exp (β ^ 2 * cAH d) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc qDens β v * qDens β w * Real.exp (β ^ 2 * covKer d v w)
      ≤ (Real.exp (β ^ 2 * cAH d) * Real.exp (β ^ 2 * cAH d)) * (Real.exp (β ^ 2 * cAH d) * ‖w - v‖ ^ (-β ^ 2)) :=
        mul_le_mul (mul_le_mul h3 h4 hq1.le (Real.exp_pos _).le) h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-! ### (4.e) -/

/-- The inner ball: `B(y₀, R/16) ⊂ B(y, R/4) ∩ D₀`. -/
lemma exists_inner_ball {y : Euc d} (hy : ‖y‖ < 1 / 4) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 1 / 2) :
    ∃ y₀ : Euc d, ‖y₀‖ ≤ 1 ∧ ball y₀ (R / 16) ⊆ ball y (R / 4) ∩ D0 d := by
  by_cases hc : R / 8 ≤ ‖y‖
  · have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hc
    set t : ℝ := 1 - (R / 8) / ‖y‖ with ht
    have ht0 : 0 ≤ t := by
      rw [ht, sub_nonneg, div_le_one hy0]
      exact hc
    have ht1 : t ≤ 1 := by
      rw [ht]
      have : 0 ≤ (R / 8) / ‖y‖ := by positivity
      linarith
    have hn : ‖t • y‖ = ‖y‖ - R / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht0, ht, sub_mul, one_mul, div_mul_cancel₀ _ hy0.ne']
    have hd2 : ‖y - t • y‖ = R / 8 := by
      have : y - t • y = ((R / 8) / ‖y‖) • y := by
        rw [ht, sub_smul, one_smul]
        abel
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
    refine ⟨t • y, by linarith, fun z hz => ?_⟩
    have hz' : ‖z - t • y‖ < R / 16 := by rwa [mem_ball, dist_eq_norm] at hz
    constructor
    · rw [mem_ball, dist_eq_norm]
      have : z - y = (z - t • y) - (y - t • y) := by abel
      rw [this]
      have := norm_sub_le (z - t • y) (y - t • y)
      linarith
    · rw [mem_ball_zero_iff]
      have : z = (z - t • y) + t • y := by abel
      rw [this]
      have := norm_add_le (z - t • y) (t • y)
      linarith
  · rw [not_le] at hc
    refine ⟨0, by simp, fun z hz => ?_⟩
    have hz' : ‖z‖ < R / 16 := by rwa [mem_ball_zero_iff] at hz
    constructor
    · rw [mem_ball, dist_eq_norm]
      have := norm_sub_le z y
      linarith
    · rw [mem_ball_zero_iff]
      linarith

/-- The constant of (4.e). -/
noncomputable def cE (d : ℕ) (β : ℝ) : ℝ := (5 / 4 : ℝ) ^ (-2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * cAH d))

lemma cE_pos (d : ℕ) (β : ℝ) : 0 < cE d β := by
  unfold cE
  positivity

/-- **(4.e)**: the mass of a ball at the shifted field, from (D2) on the inner ball. -/
theorem gmc_insF_ball_ge (hd : 2 ≤ d) {β : ℝ} {g : DistRd d} {v w y y₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hvR : ‖y - v‖ = R) (hwR : ‖y - w‖ = R)
    (hy₀ : ball y₀ (R / 16) ⊆ ball y (R / 4) ∩ D0 d)
    (hg : IsGMCLimit β g (gmc β g)) (hg' : IsGMCLimit β (g + insF β v + insF β w) (gmc β (g + insF β v + insF β w))) :
    ENNReal.ofReal (cE d β * R ^ (-2 * β ^ 2)) * gmc β g (ball y₀ (R / 16)) ≤
      gmc β (g + insF β v + insF β w) (ball y R ∩ D0 d) := by
  set U := ball y₀ (R / 16) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUm : MeasurableSet U := measurableSet_ball
  have hclose : ∀ z ∈ U, ∀ {a : Euc d}, ‖y - a‖ = R → 3 * R / 4 ≤ ‖a - z‖ ∧ ‖a - z‖ ≤ 5 * R / 4 := by
    intro z hz a ha
    have h1 : ‖z - y‖ < R / 4 := by
      have := (hy₀ hz).1
      rwa [mem_ball, dist_eq_norm] at this
    have e : a - z = (a - y) + (y - z) := by abel
    have e2 : y - a = (y - z) + (z - a) := by abel
    have h2 : ‖y - z‖ = ‖z - y‖ := norm_sub_rev _ _
    have h3 : ‖a - y‖ = R := by rw [norm_sub_rev, ha]
    constructor
    · have := norm_sub_norm_le (y - a) (y - z)
      have e3 : y - a - (y - z) = z - a := by abel
      rw [e3, ha, h2, norm_sub_rev z a] at this
      linarith
    · rw [e]
      have := norm_add_le (a - y) (y - z)
      linarith
  have hne : ∀ {a : Euc d}, ‖y - a‖ = R → U ⊆ {a}ᶜ := fun {a} ha z hz => by
    intro hza
    have h1 := (hclose z hz ha).1
    rw [mem_singleton_iff] at hza
    rw [hza, sub_self, norm_zero] at h1
    linarith
  have h1 := ((hg.isGMCLimitOn U).addFun hUo (measurable_insFun hd β v) (locallyIntegrable_insFun hd β v)
    ((continuousOn_insFun hd β v).mono (hne hvR))).addFun hUo (measurable_insFun hd β w) (locallyIntegrable_insFun hd β w)
    ((continuousOn_insFun hd β w).mono (hne hwR))
  have h2 := hg'.isGMCLimitOn U
  have hres := IsGMCLimitOn.restrict_eq hUo h1 h2
  have hmU : gmc β (g + insF β v + insF β w) U = ∫⁻ z in U, ENNReal.ofReal (Real.exp (β * insFun d β w z)) * ENNReal.ofReal (Real.exp (β * insFun d β v z)) ∂gmc β g := by
    have e1 : gmc β (g + insF β v + insF β w) U = (((gmc β g).withDensity fun z => ENNReal.ofReal (Real.exp (β * insFun d β v z))).withDensity
        fun z => ENNReal.ofReal (Real.exp (β * insFun d β w z))) U := by
      have e2 := congrArg (fun m : Measure (Rd d) => m U) hres
      simp only [Measure.restrict_apply_self] at e2
      exact e2.symm
    rw [e1, withDensity_apply _ hUm, setLIntegral_withDensity_eq_setLIntegral_mul _ (by
      have := measurable_insFun (d := d) hd β v
      fun_prop) (by
      have := measurable_insFun (d := d) hd β w
      fun_prop) hUm]
    refine setLIntegral_congr_fun hUm fun z _ => ?_
    simp only [Pi.mul_apply]
    ring
  have hsub : U ⊆ ball y R ∩ D0 d := fun z hz => by
    refine ⟨ball_subset_ball (by linarith) (hy₀ hz).1, (hy₀ hz).2⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [hmU, ← setLIntegral_const]
  refine setLIntegral_mono' hUm fun z hz => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the kernel on `U`
  have hzn : ‖z‖ ≤ 1 := by
    have := (hy₀ hz).2
    rw [mem_ball_zero_iff] at this
    linarith
  have hker : ∀ {a : Euc d}, ‖a‖ ≤ 1 → ‖y - a‖ = R → Real.exp (β * insFun d β a z) ≥ Real.exp (β ^ 2 * (-Real.log (5 * R / 4) - cAH d)) := by
    intro a ha haR
    obtain ⟨h3, h4⟩ := hclose z hz haR
    have hpos : 0 < ‖a - z‖ := by linarith
    have hl := Real.log_le_log hpos h4
    have hb := abs_le.1 (abs_covKer_add_log_le hd ha hzn)
    refine Real.exp_le_exp.2 ?_
    have hc : -Real.log (5 * R / 4) - cAH d ≤ covKer d a z := by linarith [hb.1]
    have hβ := sq_nonneg β
    unfold insFun
    nlinarith
  have hmul := mul_le_mul (hker hw hwR) (hker hv hvR) (Real.exp_pos _).le (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) hmul
  have hR5 : 0 < 5 * R / 4 := by positivity
  rw [← Real.exp_add]
  unfold cE
  have e1 : (5 / 4 : ℝ) ^ (-2 * β ^ 2) * R ^ (-2 * β ^ 2) = (5 * R / 4) ^ (-2 * β ^ 2) := by
    rw [← Real.mul_rpow (by norm_num) hR.le]
    congr 1
    ring
  have e2 : (5 * R / 4) ^ (-2 * β ^ 2) = Real.exp (Real.log (5 * R / 4) * (-2 * β ^ 2)) := Real.rpow_def_of_pos hR5 _
  calc (5 / 4 : ℝ) ^ (-2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * cAH d)) * R ^ (-2 * β ^ 2)
      = (5 * R / 4) ^ (-2 * β ^ 2) * Real.exp (-(2 * β ^ 2 * cAH d)) := by rw [← e1]; ring
    _ = _ := by
        rw [e2, ← Real.exp_add]
        congr 1
        ring

end GMCTilings.Normalizer
