import ConformalDimension.Marks.Moments
import ConformalDimension.Chaos.NormCov
import ConformalDimension.Radial.AnchorsMain

/-!
# Moments of the environment marks: (M2) for the environment, Lemma B6.3 (packet PB7)

* Level moments: `E₀ e^{λ|h₁(0)|} < ∞` for `h = P(w − a·) + g` (`lintegral_exp_abs_sphereAvg_envField_lt_top`),
  because under the white-noise realization `h₁(0) = W(sphVecLim) − W(wnsPt 1 0)` a.s. (PC1, PB5).
* Weyl comparison of marks (`markOf_le_of_weyl`).
* **(M2) for the unit mark**: `E_{μ₂} 𝔐^q < ∞` (`lintegral_unitMark_rpow_lt_top`); the blueprint's normalized form
  `E 𝔐(L_{h−h₁(0)})^q ≤ C` for every whole-space LGF (`lintegral_markOf_normalized_rpow_le`).
* **Lemma B6.3 (a)**: `E_{μ_G} (M^⊥)^q < ∞` (`lintegral_resMark_rpow_lt_top`).
* **Lemma B6.3 (b)**: under `P_*`, `E_* M(t(u))^q = E_* M(0)^q < ∞` and `E_* (sup_{v∈[0,1]} M(t(u) + v))^q < ∞`
  (`lintegral_envMark_uClock_rpow_eq`, `lintegral_envMark_zero_rpow_lt_top`, `lintegral_iSup_envMark_rpow_lt_top`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Radial (envSpace envFlow goodSet distDilate envLaw₀ wienerDriftLaw circleLaw)
open ConformalDimension.Field (envField residualLaw LinGrowth)

variable {d : ℕ}

/-! ### Gaussian levels -/

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lintegral_exp_mul_of_hasLaw {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P = ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (P.map X) := by
    rw [hX.map_eq]; exact integrable_exp_mul_gaussianReal t
  rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop) hX.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (Real.exp_pos _).le), hX.map_eq]
  have := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)) t
  simp only [mgf, id] at this
  rw [this, zero_mul, zero_add]

theorem lintegral_exp_abs_le_of_hasLaw {X : Ω → ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P ≤ 2 * ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  have hm : ∀ s : ℝ, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (s * X ω))) P := fun s =>
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal.comp_aemeasurable hX.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (t * X ω)) + ENNReal.ofReal (Real.exp (-t * X ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 (X ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-t * X ω)]
        · rw [abs_of_nonpos h, show t * -X ω = -t * X ω by ring]; linarith [Real.exp_pos (t * X ω)]
    _ = ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) + ENNReal.ofReal (Real.exp (v * (-t) ^ 2 / 2)) := by
        rw [lintegral_add_left' (hm t), lintegral_exp_mul_of_hasLaw hX, lintegral_exp_mul_of_hasLaw hX]
    _ = 2 * ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by rw [neg_sq, two_mul]

end Gauss

theorem hasLaw_wn_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (u v : WN d) : HasLaw (fun ω => W u ω - W v ω) (gaussianReal 0 (‖u - v‖ ^ 2).toNNReal) P := by
  have h := hW.hasLaw ![u, v] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, one_smul,
    neg_smul, ← sub_eq_add_neg] at h
  exact h


/-! ### The level of the environment field -/

section Level

variable [NeZero d]

/-- Under a white noise, `(h^{(3.1)})₁(0) = W(sphVecLim) − W(wnsPt 1 0)` a.s. -/
theorem ae_sphereAvg_field31 (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, sphereAvg (Field.field31 P W ω) 1 0 =
      W (Chaos.sphVecLim d) ω - W (HigherDimLQGMetric.wnsPt 1 (0 : Rd d)) ω := by
  have hh := Field.isWholeSpaceLGF_lgfReal hW
  filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd one_pos 0, Chaos.sphereAvg_lgfReal_ae hd hW] with ω hω h1
  obtain ⟨a, ha⟩ := hω
  rw [Field.field31, sphereAvg_addConst_of_tendsto (by omega) ha, h1, Field.pinConst, ← sub_eq_add_neg]

theorem lintegral_exp_abs_sphereAvg_field31_le (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |sphereAvg (Field.field31 P W ω) 1 0|)) ∂P ≤
      2 * ENNReal.ofReal (Real.exp ((‖Chaos.sphVecLim d - HigherDimLQGMetric.wnsPt 1 (0 : Rd d)‖ ^ 2).toNNReal *
        t ^ 2 / 2)) := by
  rw [lintegral_congr_ae (by filter_upwards [ae_sphereAvg_field31 hd hW] with ω hω; rw [hω])]
  exact lintegral_exp_abs_le_of_hasLaw (hasLaw_wn_sub hW _ _) t

/-- **Level moments**: `E₀ e^{t|h₁(0)|} < ∞` for the environment field `h = P(w − a·) + g`. -/
theorem lintegral_exp_abs_sphereAvg_envField_lt_top (hd : 2 ≤ d) (a t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |sphereAvg (envField a ω) 1 0|)) ∂(envLaw₀ d a (residualLaw d)) < ⊤ := by
  have hW := Field.isWhiteNoise_stdWN (d := d)
  set F : DistRd d → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (t * |sphereAvg h 1 0|)) with hFdef
  have hF : Measurable F :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left 1 0).abs)).ennreal_ofReal
  have e1 : ∫⁻ ω, F (envField a ω) ∂(envLaw₀ d a (residualLaw d)) =
      ∫⁻ q, F (Field.field31 LQGDimension.ExistAsm.stdP (Field.stdWN d) q.1)
        ∂(LQGDimension.ExistAsm.stdP.prod circleLaw) := by
    have hm : Measurable fun ω => F (envField a ω) := hF.comp (Field.measurable_envField a)
    rw [← Field.map_envMap hW a, lintegral_map hm (Field.measurable_envMap hW a)]
    refine lintegral_congr fun q => ?_
    simp only [Field.envField_envMap]
  have e2 : ∫⁻ q, F (Field.field31 LQGDimension.ExistAsm.stdP (Field.stdWN d) q.1)
        ∂(LQGDimension.ExistAsm.stdP.prod circleLaw) =
      ∫⁻ x, F (Field.field31 LQGDimension.ExistAsm.stdP (Field.stdWN d) x) ∂LQGDimension.ExistAsm.stdP := by
    have hm : Measurable fun x => F (Field.field31 LQGDimension.ExistAsm.stdP (Field.stdWN d) x) :=
      hF.comp (Field.measurable_field31 hW)
    rw [← lintegral_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [e1, e2]
  exact (lintegral_exp_abs_sphereAvg_field31_le hd hW t).trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

end Level


/-! ### Weyl comparison of marks -/

/-- **Weyl comparison of marks**: if `D₁ = e^{ξf}·D₂` (length metrics) and `|ξ f| ≤ c` on the mark domains, then
`𝔐(D₁) ≤ e^c 𝔐(D₂)` and `𝔐(D₂) ≤ e^c 𝔐(D₁)`. -/
theorem markOf_le_of_weyl {D₁ D₂ : ContMetric d} (h₁ : D₁.IsLength) (h₂ : D₂.IsLength) {ξ : ℝ} {f : C(Rd d, ℝ)}
    (hw : ∀ x y, ENNReal.ofReal (D₁.1 (x, y)) = weylScale ξ f D₂ x y) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ V, IsMarkDomain V → ∀ x ∈ V, |ξ * f x| ≤ c) :
    markOf D₁ ≤ ENNReal.ofReal (Real.exp c) * markOf D₂ ∧ markOf D₂ ≤ ENNReal.ofReal (Real.exp c) * markOf D₁ := by
  rw [markOf_eq_markInt h₁, markOf_eq_markInt h₂, markInt, markInt]
  have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp c) := ENNReal.one_le_ofReal.2 (Real.one_le_exp hc)
  have hI : ∀ V, IsMarkDomain V → ∀ u v, ENNReal.ofReal (Real.exp (-c)) * D₂.internal V u v ≤ D₁.internal V u v ∧
      D₁.internal V u v ≤ ENNReal.ofReal (Real.exp c) * D₂.internal V u v :=
    fun V hV u v => internal_mem_Icc_of_le D₁ hw hV.isOpen (fun x hx => (abs_le.1 (hf V hV x hx)).1)
      (fun x hx => (abs_le.1 (hf V hV x hx)).2) u v
  have h21 : ∀ V, IsMarkDomain V → ∀ u v, D₂.internal V u v ≤ ENNReal.ofReal (Real.exp c) * D₁.internal V u v := by
    intro V hV u v
    calc D₂.internal V u v = ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (Real.exp (-c)) * D₂.internal V u v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right (hI V hV u v).1 _
  exact ⟨markRaw_le_mul_dom hc1 ENNReal.ofReal_ne_top (fun V hV u v => (hI V hV u v).2) h21,
    markRaw_le_mul_dom hc1 ENNReal.ofReal_ne_top h21 (fun V hV u v => (hI V hV u v).2)⟩

/-- `c_w = |γ| (|log(ρ/20)| + |log(3ρe⁴)|) + |a c_K|` bounds the weight on the mark region. -/
def weightConst [NeZero d] (γ a : ℝ) : ℝ :=
  |γ| * (|Real.log (2 * cutR)| + |Real.log (3 * shellR 4)|) + |a * Field.cK d|

theorem abs_weightCut_le [NeZero d] (γ a : ℝ) {V : Set (Rd d)} (hV : IsMarkDomain V) {x : Rd d} (hx : x ∈ V) :
    |weightCut γ a x| ≤ weightConst (d := d) γ a := by
  obtain ⟨h1, h2⟩ := hV.norm_bounds hx
  have hc := cutR_pos
  have hpos : 0 < 2 * cutR := by positivity
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hpos h1
  have hlog1 := Real.log_le_log hpos h1
  have hlog2 := Real.log_le_log hx0 h2
  have hlog : |Real.log ‖x‖| ≤ |Real.log (2 * cutR)| + |Real.log (3 * shellR 4)| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log (2 * cutR)), abs_nonneg (Real.log (3 * shellR 4))]
    · linarith [le_abs_self (Real.log (3 * shellR 4)), abs_nonneg (Real.log (2 * cutR))]
  have e : weightCut γ a x = -γ * Real.log ‖x‖ - a * Field.cK d := by
    simp only [weightCut, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.const_apply,
      logCut_of_le (show cutR ≤ ‖x‖ by linarith)]
  rw [e, weightConst]
  calc |-γ * Real.log ‖x‖ - a * Field.cK d| ≤ |-γ * Real.log ‖x‖| + |a * Field.cK d| := abs_sub _ _
    _ = |γ| * |Real.log ‖x‖| + |a * Field.cK d| := by rw [abs_mul, abs_neg]
    _ ≤ _ := by gcongr


/-! ### (M2) for the environment, B6.3 (a) -/

section Env

variable [NeZero d] {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- Level moments under `μ₂`. -/
theorem lintegral_exp_abs_sphereAvg_envField2_lt_top (hd : 2 ≤ d) (a t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * |sphereAvg (envField a (ofEnv2 p)) 1 0|)) ∂(envLaw2 d a) < ⊤ := by
  have hF : Measurable fun p : Env2 d => ENNReal.ofReal (Real.exp (t * |sphereAvg (envField a (ofEnv2 p)) 1 0|)) :=
    (Real.measurable_exp.comp (measurable_const.mul ((measurable_sphereAvg_left 1 0).comp
      ((Field.measurable_envField a).comp measurable_ofEnv2)).abs)).ennreal_ofReal
  rw [← map_env2_envLaw₀, lintegral_map hF measurable_env2]
  simp only [envField_ofEnv2_env2]
  exact lintegral_exp_abs_sphereAvg_envField_lt_top hd a t

/-- `Ξ_0` has all exponential moments under `μ₂` (`a ≥ 0`; PB48). -/
theorem lintegral_exp_markXi_lt_top {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (β * (markXi p.1 0).toReal)) ∂(envLaw2 d a) < ⊤ := by
  have hF : Measurable fun V : C(NNReal, ℝ) => ENNReal.ofReal (Real.exp (β * (Radial.xiE (Radial.extF V) 0).toReal)) :=
    (Real.measurable_exp.comp (measurable_const.mul (Radial.measurable_xiE_uncurry.comp
      (Radial.measurable_extF.prodMk measurable_const)).ennreal_toReal)).ennreal_ofReal
  have hF' : Measurable fun p : Env2 d => ENNReal.ofReal (Real.exp (β * (markXi p.1 0).toReal)) := by
    have e : (fun p : Env2 d => ENNReal.ofReal (Real.exp (β * (markXi p.1 0).toReal))) =
        fun p => ENNReal.ofReal (Real.exp (β * (Radial.xiE (Radial.extF (Radial.fwdPath p.1)) 0).toReal)) := by
      funext p; rw [markXi_eq_xiE, Radial.xiE_extF_fwdPath p.1 le_rfl]
    rw [e]; exact hF.comp (Radial.measurable_fwdPath.comp measurable_fst)
  rw [← map_env2_envLaw₀, lintegral_map hF' measurable_env2]
  have e2 : (fun ω : envSpace d => ENNReal.ofReal (Real.exp (β * (markXi (env2 ω).1 0).toReal))) =
      fun ω => ENNReal.ofReal (Real.exp (β * (Radial.xiE (Radial.extF (Radial.fwdPath ω.1)) 0).toReal)) := by
    funext ω; rw [markXi_eq_xiE, Radial.xiE_extF_fwdPath ω.1 le_rfl]; rfl
  have hm : Measurable fun ω : envSpace d => Radial.fwdPath ω.1 := Radial.measurable_fwdPath.comp measurable_fst
  rw [e2, ← lintegral_map hF hm, Radial.map_fwdPath_envLaw₀]
  exact Radial.lintegral_exp_xiE_lt_top ha β

/-- **(M2) for the unit mark**: `E_{μ₂} 𝔐^q < ∞` (`q ≥ 1`). -/
theorem lintegral_unitMark_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ) {q : ℝ}
    (hq : 1 ≤ q) : ∫⁻ p, unitMark L a γ p ^ q ∂(envLaw2 d a) < ⊤ := by
  obtain ⟨C, hC, hM2⟩ := lintegral_markOf_rpow_le hd hξ hQ hD hL hq
  have hh := isWholeSpaceLGF_envField2 (d := d) a
  have hq0 : 0 ≤ q := by linarith
  set c : ℝ := ξ * weightConst (d := d) γ a with hc
  have hc0 : 0 ≤ c := mul_nonneg hξ.le (by unfold weightConst; positivity)
  have hbd : ∀ᵐ p ∂(envLaw2 d a), unitMark L a γ p ≤
      ENNReal.ofReal (Real.exp c) * markOf (L (envField a (ofEnv2 p))) := by
    filter_upwards [hL.ae_weylScale hD (envLaw2 d a) hh.isLGFPlusCont (f := fun _ => weightCut γ a) measurable_const,
      hL.ae_isLength hD (envLaw2 d a) hh.isLGFPlusCont,
      hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_unitField a γ)] with p hw hl1 hl2
    refine (markOf_le_of_weyl hl2 hl1 (fun x y => (hw x y).symm) hc0 fun V hV x hx => ?_).1
    rw [abs_mul, abs_of_pos hξ, hc]
    exact mul_le_mul_of_nonneg_left (abs_weightCut_le γ a hV hx) hξ.le
  calc ∫⁻ p, unitMark L a γ p ^ q ∂(envLaw2 d a)
      ≤ ∫⁻ p, (ENNReal.ofReal (Real.exp c) * markOf (L (envField a (ofEnv2 p)))) ^ q ∂(envLaw2 d a) :=
        lintegral_mono_ae (by filter_upwards [hbd] with p hp; exact ENNReal.rpow_le_rpow hp hq0)
    _ = ENNReal.ofReal (Real.exp c) ^ q * ∫⁻ p, markOf (L (envField a (ofEnv2 p))) ^ q ∂(envLaw2 d a) := by
        have hm : Measurable fun p : Env2 d => markOf (L (envField a (ofEnv2 p))) ^ q :=
          (measurable_markOf.comp (hL.measurable.comp hh.measurable)).pow_const q
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        rw [lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (Real.exp c) ^ q * (C * (1 + ∫⁻ p, ENNReal.ofReal (Real.exp (4 * q * ξ *
          |sphereAvg (envField a (ofEnv2 p)) 1 0|)) ∂(envLaw2 d a))) :=
        mul_le_mul_right (hM2 (envLaw2 d a) _ hh) _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
          (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩))
        exact lintegral_exp_abs_sphereAvg_envField2_lt_top hd a _

omit [NeZero d] in
/-- **(M2), blueprint form**: the mark of the normalized field `h − h₁(0)` has `E 𝔐^p ≤ 2C` for every whole-space
LGF `h` (`p ≥ 1`, `C` independent of `h`). -/
theorem lintegral_markOf_normalized_rpow_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∫⁻ ω, markOf (L (HigherDimLQGMetric.addConst (h ω) (-sphereAvg (h ω) 1 0))) ^ p ∂P ≤ 2 * C := by
  obtain ⟨C, hC, hM2⟩ := lintegral_markOf_rpow_le hd hξ hQ hD hL hp
  refine ⟨C, hC, fun {Ω} _ P _ h hh => ?_⟩
  have hh' := hh.addConst (c := fun ω => -sphereAvg (h ω) 1 0)
    ((measurable_sphereAvg_left 1 0).comp hh.measurable).neg
  refine (hM2 P _ hh').trans (le_of_eq ?_)
  have hlev : ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * ξ *
      |sphereAvg (HigherDimLQGMetric.addConst (h ω) (-sphereAvg (h ω) 1 0)) 1 0|)) ∂P = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1) ?_, lintegral_const, measure_univ, one_mul]
    filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd one_pos 0] with ω hω
    obtain ⟨b, hb⟩ := hω
    rw [sphereAvg_addConst_of_tendsto (by omega) hb, add_neg_cancel, abs_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one]
  rw [hlev, mul_comm, one_add_one_eq_two]

/-- Reverse Weyl at scale `1`: `μ₂`-a.s. `𝔐^⊥(p) ≤ e^{|ξ| C_R Ξ_0(w)} 𝔐(p)`. -/
theorem ae_resMarkEnv_le (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ) :
    ∀ᵐ p ∂(envLaw2 d a), resMarkEnv L a γ p ≤
      ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal))) * unitMark L a γ p := by
  have hf : Measurable fun p : Env2 d => (radialCorr p.1 : C(Rd d, ℝ)) := measurable_radialCorr.comp measurable_fst
  filter_upwards [hL.ae_weylScale hD (envLaw2 d a) (isLGFPlusCont_resField a γ) hf,
    hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_resField a γ),
    hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_unitField a γ), ae_goodSet2 (d := d) a] with p hw hl1 hl2 hg
  have hlin : LinGrowth p.1 := Field.linGrowth_fst_of_mem_goodSet hg
  have hw' : ∀ x y, ENNReal.ofReal ((L (unitField a γ p)).1 (x, y)) =
      weylScale ξ (radialCorr p.1) (L (resField a γ p)) x y := fun x y => by
    rw [hw x y, unitField_eq_addFun]
  refine (markOf_le_of_weyl hl2 hl1 hw' (mul_nonneg (abs_nonneg _) (mul_nonneg markRadialConst_nonneg
    ENNReal.toReal_nonneg)) fun V hV x hx => ?_).2
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_radialCorr_le hlin hg.1 (hV.norm_bounds hx)) (abs_nonneg _)

/-- **Lemma B6.3 (a)**: `E_{μ_G} (M^⊥)^q < ∞` (`q ≥ 1`, `a ≥ 0`). -/
theorem lintegral_resMark_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    {q : ℝ} (hq : 1 ≤ q) : ∫⁻ g, resMark hL hD a γ g ^ q ∂(residualLaw d) < ⊤ := by
  have hq0 : 0 ≤ q := by linarith
  have hmR : Measurable fun g => resMark hL hD a γ g ^ q := (measurable_resMark hL hD a γ).pow_const q
  have hmap : (envLaw2 d a).map Prod.snd = residualLaw d := by
    rw [envLaw2, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hmap, lintegral_map hmR measurable_snd]
  set X : Env2 d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal)))
  have hXm : Measurable X := by
    have h1 : Measurable fun p : Env2 d => (markXi p.1 0).toReal := by
      have e : (fun p : Env2 d => (markXi p.1 0).toReal) = fun p => (Radial.xiE p.1 0).toReal := by
        funext p; rw [markXi_eq_xiE]
      rw [e]
      exact (Radial.measurable_xiE_uncurry.comp (measurable_fst.prodMk measurable_const)).ennreal_toReal
    exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul h1))).ennreal_ofReal
  have hUm : Measurable fun p => unitMark L a γ p := measurable_unitMark hL.measurable a γ
  calc ∫⁻ p, resMark hL hD a γ p.2 ^ q ∂(envLaw2 d a)
      = ∫⁻ p, resMarkEnv L a γ p ^ q ∂(envLaw2 d a) :=
        lintegral_congr_ae (by filter_upwards [ae_resMarkEnv_eq hL hD a γ] with p hp; rw [hp])
    _ ≤ ∫⁻ p, X p ^ q * unitMark L a γ p ^ q ∂(envLaw2 d a) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_resMarkEnv_le hL hD a γ] with p hp
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact ENNReal.rpow_le_rpow hp hq0
    _ ≤ (∫⁻ p, (X p ^ q) ^ (2 : ℝ) ∂(envLaw2 d a)) ^ (1 / 2 : ℝ) *
          (∫⁻ p, (unitMark L a γ p ^ q) ^ (2 : ℝ) ∂(envLaw2 d a)) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_sqrt (hXm.pow_const q).aemeasurable (hUm.pow_const q).aemeasurable
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
        · have e : ∀ p, (X p ^ q) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * q * |ξ| * markRadialConst d) *
              (markXi p.1 0).toReal)) := fun p => by
            simp only [X]
            rw [ofReal_exp_rpow _ hq0, ofReal_exp_rpow _ (by norm_num)]
            congr 2; ring
          simp_rw [e]
          exact (lintegral_exp_markXi_lt_top ha _).ne
        · simp_rw [← ENNReal.rpow_mul]
          exact (lintegral_unitMark_rpow_lt_top hd hξ hQ hL hD a γ (by nlinarith)).ne

end Env


/-! ### Lemma B6.3 (b): moments under `P_*` -/

section Palm

variable [NeZero d] {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- Under `P_*` the residual at a phase-determined scale has law `μ_G`: for measurable `F` and `s : 𝕋 → ℝ`,
`E_* F(g(e^{s(ϑ)} ·)) = E_{μ_G} F` (the density of `P_*` depends on `w` only; `μ_G` is dilation invariant). -/
theorem lintegral_palmLaw_distDilate (hξ : 0 < ξ) {a : ℝ} (ha : 0 < a) {F : DistRd d → ℝ≥0∞} (hF : Measurable F)
    {s : UnitAddCircle → ℝ} (hs : Measurable s) :
    ∫⁻ ω, F (distDilate (s ω.2.2) ω.2.1) ∂(Radial.palmLaw d a ξ (residualLaw d)) = ∫⁻ g, F g ∂(residualLaw d) := by
  set c : ℝ := ∫ ω', Radial.qProc ξ ω' 0 ∂(envLaw₀ d a (residualLaw d)) with hc
  set ρ : C(ℝ, ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (Radial.qProc ξ ((w, (0, 0)) : envSpace d) 0 / c) with hρ
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp (((Radial.measurable_qProc ξ 0).comp
    (measurable_id.prodMk measurable_const)).div_const _)
  set G : DistRd d × UnitAddCircle → ℝ≥0∞ := fun y => F (distDilate (s y.2) y.1) with hG
  have hDm := Radial.measurable_distDilate_uncurry (d := d)
  have hGm : Measurable G := hF.comp (hDm.comp ((hs.comp measurable_snd).prodMk measurable_fst))
  have hP := Radial.isProbabilityMeasure_palmLaw (d := d) (μG := residualLaw d) hξ ha
  have h1 : ∫⁻ w, ρ w ∂(wienerDriftLaw a) = 1 := by
    have h := Radial.lintegral_palmLaw (a := a) (ξ := ξ) (μG := residualLaw d) (Φ := fun _ => (1 : ℝ≥0∞))
      measurable_const
    rw [lintegral_const, measure_univ, one_mul] at h
    have e : ∫⁻ z, ρ z.1 * (fun _ => (1 : ℝ≥0∞)) z.2 ∂((wienerDriftLaw a).prod ((residualLaw d).prod circleLaw)) =
        ∫⁻ w, ρ w ∂(wienerDriftLaw a) := by
      rw [lintegral_prod_mul hρm.aemeasurable aemeasurable_const]
      simp
    refine e.symm.trans (Eq.trans ?_ h.symm)
    rfl
  have h2 : ∫⁻ y, G y ∂((residualLaw d).prod circleLaw) = ∫⁻ g, F g ∂(residualLaw d) := by
    rw [lintegral_prod_symm _ hGm.aemeasurable]
    have hin : ∀ c : UnitAddCircle, ∫⁻ g, G (g, c) ∂(residualLaw d) = ∫⁻ g, F g ∂(residualLaw d) := by
      intro c
      have hmap := Field.isDilationInvariant_residualLaw (d := d) (s c)
      show ∫⁻ g, F (distDilate (s c) g) ∂(residualLaw d) = _
      rw [← lintegral_map hF (Radial.measurable_distDilate (s c)), hmap]
    simp_rw [hin]
    rw [lintegral_const, measure_univ, mul_one]
  have hΦ : Measurable fun ω : envSpace d => F (distDilate (s ω.2.2) ω.2.1) :=
    hF.comp (hDm.comp ((hs.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)))
  rw [Radial.lintegral_palmLaw hΦ, ← h2, ← one_mul (∫⁻ y, G y ∂((residualLaw d).prod circleLaw)), ← h1,
    ← lintegral_prod_mul hρm.aemeasurable hGm.aemeasurable]
  rfl


/-- `M(t + v)(ω) = M(v)(θ_t ω)`. -/
theorem envMark_add (L : DistRd d → ContMetric d) (a γ ξ t v : ℝ) (ω : envSpace d) :
    envMark L a γ ξ (t + v) ω = envMark L a γ ξ v (envFlow t ω) := by
  rw [← envMark_envFlow L a γ ξ v (envFlow t ω), ← Radial.envFlow_add, envMark_envFlow, add_comm]

/-- The anchor of `0` as a function of the circle coordinate. -/
def anchor0 (c : UnitAddCircle) : ℝ := ⌈0 - circPhase c⌉ + circPhase c

omit [NeZero d] in
theorem cellAnchor_zero_eq (ω : envSpace d) : cellAnchor 0 ω = anchor0 ω.2.2 := rfl

theorem measurable_anchor0 : Measurable anchor0 :=
  ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp
    (measurable_const.sub measurable_circPhase))).add measurable_circPhase

omit [NeZero d] in
theorem markWindowConst_nonneg : 0 ≤ markWindowConst d := by
  have := markRadialConst_nonneg (d := d)
  unfold markWindowConst; positivity

/-- `E_* e^{β Ξ_0} < ∞` (PB48's Lemma B7.1 at the stopping time `0`). -/
theorem lintegral_exp_radialXi_palm_lt_top (hξ : 0 < ξ) {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * Radial.radialXi ω.1 0)) ∂(Radial.palmLaw d a ξ (residualLaw d)) < ⊤ := by
  obtain ⟨K, -, hK⟩ := Radial.anchors_exp_moment (d := d) (μG := residualLaw d) hξ ha hβ
  have h := hK 1 (fun _ _ => 0) (fun _ => isStoppingTime_const _ 0) (fun _ => ae_of_all _ fun _ => ENNReal.zero_ne_top)
    (fun n hn => by omega)
  simp only [Finset.sum_range_one, ENNReal.toReal_zero] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- **Lemma B6.3 (b)**, stationarity: `E_* M(t(u))^q = E_* M(0)^q`. -/
theorem lintegral_envMark_uClock_rpow_eq (hξ : 0 < ξ) {a : ℝ} (ha : 0 < a) (hLm : Measurable L) (γ q u : ℝ) :
    ∫⁻ ω, envMark L a γ ξ (Radial.tClock ξ a ω u) ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) =
      ∫⁻ ω, envMark L a γ ξ 0 ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) := by
  have hmp := Radial.measurePreserving_uShift (d := d) (μG := residualLaw d) hξ ha
    Field.isDilationInvariant_residualLaw u
  have hm0 : Measurable fun ω => envMark L a γ ξ 0 ω ^ q :=
    ((measurable_envMark hLm a γ ξ).comp (measurable_const.prodMk measurable_id)).pow_const q
  have e : ∀ ω, envMark L a γ ξ (Radial.tClock ξ a ω u) ω = envMark L a γ ξ 0 (Radial.uShift ξ a u ω) :=
    fun ω => (envMark_envFlow L a γ ξ _ ω).symm
  simp_rw [e]
  exact hmp.lintegral_comp hm0

/-- The residual-mark factors under `P_*`: `E_* M^⊥(g(e^{a(0) + j}·))^r = E_{μ_G} (M^⊥)^r`. -/
theorem lintegral_resMark_anchor_palm (hξ : 0 < ξ) {a : ℝ} (ha : 0 < a)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ r j : ℝ) :
    ∫⁻ ω, resMark hL hD a γ (distDilate (cellAnchor 0 ω + j) ω.2.1) ^ r ∂(Radial.palmLaw d a ξ (residualLaw d)) =
      ∫⁻ g, resMark hL hD a γ g ^ r ∂(residualLaw d) :=
  lintegral_palmLaw_distDilate hξ ha ((measurable_resMark hL hD a γ).pow_const r)
    (s := fun c => anchor0 c + j) (measurable_anchor0.add measurable_const)

/-- **Lemma B6.3 (b)**, finiteness: `E_* M(0)^q < ∞` (`q ≥ 1`). -/
theorem lintegral_envMark_zero_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {a : ℝ} (ha : 0 < a) (γ : ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ ω, envMark L a γ ξ 0 ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) < ⊤ := by
  have hP := Radial.isProbabilityMeasure_palmLaw (d := d) (μG := residualLaw d) hξ ha
  have hq0 : 0 ≤ q := by linarith
  set X : envSpace d → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (|ξ| * markWindowConst d * Radial.radialXi ω.1 0)) with hX
  set R : envSpace d → ℝ≥0∞ := fun ω => resMark hL hD a γ (distDilate (cellAnchor 0 ω) ω.2.1) with hR
  have hXm : Measurable X := (Real.measurable_exp.comp (measurable_const.mul
    (Radial.measurable_radialXi_uncurry.comp (measurable_fst.prodMk measurable_const)))).ennreal_ofReal
  have hRm : Measurable R := (measurable_resMark hL hD a γ).comp (Radial.measurable_distDilate_uncurry.comp
    ((measurable_anchor0.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)))
  have hbd : ∀ᵐ ω ∂(Radial.palmLaw d a ξ (residualLaw d)), envMark L a γ ξ 0 ω ≤ X ω * R ω := by
    filter_upwards [ae_envMark_le_window_palm hL hD a γ ξ] with ω hω
    exact hω 0 0 ⟨le_rfl, by norm_num⟩
  calc ∫⁻ ω, envMark L a γ ξ 0 ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d))
      ≤ ∫⁻ ω, X ω ^ q * R ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd] with ω hω
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact ENNReal.rpow_le_rpow hω hq0
    _ ≤ (∫⁻ ω, (X ω ^ q) ^ (2 : ℝ) ∂(Radial.palmLaw d a ξ (residualLaw d))) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, (R ω ^ q) ^ (2 : ℝ) ∂(Radial.palmLaw d a ξ (residualLaw d))) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_sqrt (hXm.pow_const q).aemeasurable (hRm.pow_const q).aemeasurable
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
        · have e : ∀ ω, (X ω ^ q) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * q * |ξ| * markWindowConst d) *
              Radial.radialXi ω.1 0)) := fun ω => by
            simp only [hX]
            rw [ofReal_exp_rpow _ hq0, ofReal_exp_rpow _ (by norm_num)]
            congr 2; ring
          simp_rw [e]
          exact (lintegral_exp_radialXi_palm_lt_top hξ ha (by
            have := markWindowConst_nonneg (d := d); positivity)).ne
        · simp_rw [← ENNReal.rpow_mul]
          have e := lintegral_resMark_anchor_palm hξ ha hL hD γ (q * 2) 0
          simp only [add_zero] at e
          simp only [hR]
          rw [e]
          exact (lintegral_resMark_rpow_lt_top hd hξ hQ hL hD ha.le γ (by nlinarith)).ne


/-- **Lemma B6.3 (b)**, cell suprema: `E_* (sup_{v∈[0,1]} M(t(u) + v))^q < ∞` (`q ≥ 1`). -/
theorem lintegral_iSup_envMark_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {a : ℝ} (ha : 0 < a) (γ : ℝ)
    {q : ℝ} (hq : 1 ≤ q) (u : ℝ) :
    ∫⁻ ω, (⨆ v ∈ Icc (0 : ℝ) 1, envMark L a γ ξ (Radial.tClock ξ a ω u + v) ω) ^ q
      ∂(Radial.palmLaw d a ξ (residualLaw d)) < ⊤ := by
  have hP := Radial.isProbabilityMeasure_palmLaw (d := d) (μG := residualLaw d) hξ ha
  have hq0 : 0 ≤ q := by linarith
  have hmp := Radial.measurePreserving_uShift (d := d) (μG := residualLaw d) hξ ha
    Field.isDilationInvariant_residualLaw u
  set X : envSpace d → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (|ξ| * markWindowConst d * Radial.radialXi ω.1 0)) with hX
  set R : ℝ → envSpace d → ℝ≥0∞ := fun j ω => resMark hL hD a γ (distDilate (cellAnchor 0 ω + j) ω.2.1) with hR
  set B : envSpace d → ℝ≥0∞ := fun ω => X ω * (R 0 ω + R 1 ω) with hB
  have hXm : Measurable X := (Real.measurable_exp.comp (measurable_const.mul
    (Radial.measurable_radialXi_uncurry.comp (measurable_fst.prodMk measurable_const)))).ennreal_ofReal
  have hRm : ∀ j, Measurable (R j) := fun j => (measurable_resMark hL hD a γ).comp
    (Radial.measurable_distDilate_uncurry.comp (((measurable_anchor0.comp (measurable_snd.comp measurable_snd)).add
      measurable_const).prodMk (measurable_fst.comp measurable_snd)))
  have hBm : Measurable B := hXm.mul ((hRm 0).add (hRm 1))
  -- the pathwise cell bound
  have hbd : ∀ᵐ ω ∂(Radial.palmLaw d a ξ (residualLaw d)), ⨆ v ∈ Icc (0 : ℝ) 1, envMark L a γ ξ v ω ≤ B ω := by
    filter_upwards [ae_envMark_le_window_palm hL hD a γ ξ] with ω hω
    refine iSup₂_le fun v hv => ?_
    have h1 := hω 0 v (by simpa using hv)
    refine h1.trans (mul_le_mul_right ?_ _)
    rcases cellAnchor_eq_or ω (S := 0) (t := v) (by simpa using hv) with h | h
    · rw [h]; exact le_add_right (le_of_eq (by simp only [hR, add_zero]))
    · rw [h]; exact le_add_left le_rfl
  have hbd' := hmp.quasiMeasurePreserving.ae hbd
  have e : ∀ ω, (⨆ v ∈ Icc (0 : ℝ) 1, envMark L a γ ξ (Radial.tClock ξ a ω u + v) ω) =
      ⨆ v ∈ Icc (0 : ℝ) 1, envMark L a γ ξ v (Radial.uShift ξ a u ω) := fun ω => by
    simp_rw [envMark_add]; rfl
  calc ∫⁻ ω, (⨆ v ∈ Icc (0 : ℝ) 1, envMark L a γ ξ (Radial.tClock ξ a ω u + v) ω) ^ q
        ∂(Radial.palmLaw d a ξ (residualLaw d))
      ≤ ∫⁻ ω, B (Radial.uShift ξ a u ω) ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd'] with ω hω
        rw [e]; exact ENNReal.rpow_le_rpow hω hq0
    _ = ∫⁻ ω, B ω ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) := hmp.lintegral_comp (hBm.pow_const q)
    _ = ∫⁻ ω, X ω ^ q * (R 0 ω + R 1 ω) ^ q ∂(Radial.palmLaw d a ξ (residualLaw d)) := by
        simp_rw [hB, ENNReal.mul_rpow_of_nonneg _ _ hq0]
    _ ≤ (∫⁻ ω, (X ω ^ q) ^ (2 : ℝ) ∂(Radial.palmLaw d a ξ (residualLaw d))) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, ((R 0 ω + R 1 ω) ^ q) ^ (2 : ℝ) ∂(Radial.palmLaw d a ξ (residualLaw d))) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_sqrt (hXm.pow_const q).aemeasurable (((hRm 0).add (hRm 1)).pow_const q).aemeasurable
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
        · have e : ∀ ω, (X ω ^ q) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * q * |ξ| * markWindowConst d) *
              Radial.radialXi ω.1 0)) := fun ω => by
            simp only [hX]
            rw [ofReal_exp_rpow _ hq0, ofReal_exp_rpow _ (by norm_num)]
            congr 2; ring
          simp_rw [e]
          exact (lintegral_exp_radialXi_palm_lt_top hξ ha (by
            have := markWindowConst_nonneg (d := d); positivity)).ne
        · have h2q : 1 ≤ q * 2 := by nlinarith
          have hle : ∀ ω, ((R 0 ω + R 1 ω) ^ q) ^ (2 : ℝ) ≤ 2 ^ (q * 2 - 1) * (R 0 ω ^ (q * 2) + R 1 ω ^ (q * 2)) :=
            fun ω => by rw [← ENNReal.rpow_mul]; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h2q
          refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
          have hm01 : Measurable fun ω => R 0 ω ^ (q * 2) + R 1 ω ^ (q * 2) :=
            ((hRm 0).pow_const _).add ((hRm 1).pow_const _)
          have hm0 : Measurable fun ω => R 0 ω ^ (q * 2) := (hRm 0).pow_const _
          rw [lintegral_const_mul _ hm01, lintegral_add_left hm0]
          have e0 := lintegral_resMark_anchor_palm hξ ha hL hD γ (q * 2) 0
          have e1 := lintegral_resMark_anchor_palm hξ ha hL hD γ (q * 2) 1
          simp only [hR]
          rw [e0, e1]
          have hfin := (lintegral_resMark_rpow_lt_top hd hξ hQ hL hD ha.le γ h2q).ne
          exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
            (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)

end Palm

end ConformalDimension.Marks
