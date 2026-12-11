import ConformalDimension.Marks.Unit
import ConformalDimension.Radial.AnchorsXi

/-!
# The residual mark `M^⊥` and Lemma B6.2 (packet PB7)

* The `(w, g)`-law `μ₂ = μ_W ⊗ μ_G` (`envLaw2`), under which `h(w, g) = P(w − a·) + g` is a whole-space LGF
  (`isWholeSpaceLGF_envField2`) and which every shift `shift2 s` preserves (`measurePreserving_shift2`).
* Field identity on the mark region: `h(p) + weightCut − χ P(w) = g − Q log|·|` there (`restrictTo_resField`).
* **The residual mark** `resMark hL hD a γ : DistRd d → [0, ∞]`, a measurable function of the residual alone, built
  from the locality functionals of `L` (`IsCovariantVersion.locality`) on the mark annuli:
  `μ₂`-a.s. `resMarkEnv L a γ p = resMark … p.2` (`ae_resMarkEnv_eq`).
* Weyl at scale `1`: `μ₂`-a.s. `unitMark p ≤ e^{|ξ| C_R Ξ_0(w)} resMarkEnv p` (`ae_unitMark_le`).
* Transport to all anchors (`ae_forall_shift_cell`) and **Lemma B6.2**: `P₀`-a.s., for every `t`,
  `M(t) ≤ exp(|ξ| |w(t) − w(s)| + |ξ| C_R Ξ_s(w)) · M^⊥(g(e^s ·))`, `s = cellAnchor t ω` (`ae_envMark_le`); window
  form for every real `S` and `t ∈ [S, S + 1]`: `M(t) ≤ e^{|ξ| C₃ Ξ_S} M^⊥(g(e^s ·))`, `s ∈ {a(S), a(S) + 1}`
  (`ae_envMark_le_window`, `_palm`); `Ξ` is PB48's `xiE`/`radialXi` (`markXi_eq_xiE`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Radial (envSpace envFlow goodSet distDilate envLaw₀ wienerDriftLaw circleLaw)
open GMCTilings (pathShift)
open ConformalDimension.Field (projP envField LinGrowth residualLaw)

variable {d : ℕ}

/-! ### `Ξ` along shifts and its finiteness -/

theorem winOsc_pathShift (w : C(ℝ, ℝ)) (s α β : ℝ) : winOsc (pathShift s w) α β = winOsc w (s + α) (s + β) := by
  unfold winOsc
  congr 1
  ext y
  simp only [mem_image, mem_prod, mem_Icc, Prod.exists, Radial.pathShift_apply']
  constructor
  · rintro ⟨u, v, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, rfl⟩
    exact ⟨s + u, s + v, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by congr 1; ring⟩
  · rintro ⟨u, v, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, rfl⟩
    refine ⟨u - s, v - s, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    simp only [add_sub_cancel]
    congr 1; ring

theorem markXi_pathShift (w : C(ℝ, ℝ)) (s : ℝ) : markXi (pathShift s w) 0 = markXi w s := by
  unfold markXi
  refine tsum_congr fun l => ?_
  simp only [winOsc_pathShift, zero_add, add_assoc]

/-- `Ξ_s < ∞` for paths of linear growth. -/
theorem markXi_lt_top {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) : markXi w s < ⊤ := by
  obtain ⟨A, hA0, hA⟩ := hw.exists_nonneg
  set c : ℝ := 2 * A * (2 + |s|) with hc
  have hosc : ∀ l : ℕ, winOsc w (s + l) (s + l + 1) ≤ c + 2 * A * l := by
    intro l
    refine Real.sSup_le (fun y hy => ?_) (by positivity)
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hy
    have hu' : |u| ≤ |s| + l + 1 := abs_le.2 ⟨by linarith [neg_abs_le s, hu.1, (Nat.cast_nonneg l : (0:ℝ) ≤ l)],
      by linarith [le_abs_self s, hu.2]⟩
    have hv' : |v| ≤ |s| + l + 1 := abs_le.2 ⟨by linarith [neg_abs_le s, hv.1, (Nat.cast_nonneg l : (0:ℝ) ≤ l)],
      by linarith [le_abs_self s, hv.2]⟩
    calc |w u - w v| ≤ |w u| + |w v| := abs_sub _ _
      _ ≤ A * (1 + |u|) + A * (1 + |v|) := add_le_add (hA u) (hA v)
      _ ≤ A * (2 + |s| + l) + A * (2 + |s| + l) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA0) (mul_le_mul_of_nonneg_left (by linarith) hA0)
      _ = c + 2 * A * l := by rw [hc]; ring
  have hsum : Summable fun l : ℕ => Real.exp (-(l : ℝ)) * (c + 2 * A * l) := by
    have h1 : Summable fun l : ℕ => Real.exp (-(l : ℝ)) := by
      simpa using Real.summable_exp_nat_mul_iff.2 (by norm_num : (-1 : ℝ) < 0)
    have h2 : Summable fun l : ℕ => (l : ℝ) ^ 1 * Real.exp (-1 * l) := Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos
    refine ((h1.mul_left c).add (h2.mul_left (2 * A))).congr fun l => ?_
    simp only [pow_one, neg_mul, one_mul]; ring
  calc markXi w s ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * (c + 2 * A * l)) :=
        ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hosc l) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (∑' l : ℕ, Real.exp (-(l : ℝ)) * (c + 2 * A * l)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (Real.exp_pos _).le (by positivity)) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### The `(w, g)`-law -/

variable [NeZero d]

/-- `μ₂ = μ_W ⊗ μ_G`, the law of the `(w, g)`-part of an environment under `P₀`. -/
def envLaw2 (d : ℕ) [NeZero d] (a : ℝ) : Measure (Env2 d) := (wienerDriftLaw a).prod (residualLaw d)

instance (a : ℝ) : IsProbabilityMeasure (envLaw2 d a) := by unfold envLaw2; infer_instance

omit [NeZero d] in
theorem mem_goodSet_iff (a : ℝ) (ω : envSpace d) : ω ∈ goodSet d a ↔ ofEnv2 (env2 ω) ∈ goodSet d a := Iff.rfl

omit [NeZero d] in
theorem envField_ofEnv2_env2 (a : ℝ) (ω : envSpace d) : envField a (ofEnv2 (env2 ω)) = envField a ω := by
  unfold envField Field.envRadial
  by_cases hω : ω ∈ goodSet d a
  · rw [indicator_of_mem hω, indicator_of_mem ((mem_goodSet_iff a ω).1 hω)]; rfl
  · rw [indicator_of_notMem hω, indicator_of_notMem (fun h => hω ((mem_goodSet_iff a ω).2 h))]; rfl

theorem map_env2_envLaw₀ (a : ℝ) : (envLaw₀ d a (residualLaw d)).map env2 = envLaw2 d a := by
  have e : (env2 : envSpace d → Env2 d) = Prod.map id Prod.fst := rfl
  rw [e, envLaw₀, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

/-- `h(w, g)` is a whole-space LGF under `μ₂`. -/
theorem isWholeSpaceLGF_envField2 (a : ℝ) :
    IsWholeSpaceLGF (fun p : Env2 d => envField a (ofEnv2 p)) (envLaw2 d a) := by
  rw [← map_env2_envLaw₀]
  refine Field.IsWholeSpaceLGF.of_comp measurable_env2 ((Field.measurable_envField a).comp measurable_ofEnv2) ?_
  simp_rw [envField_ofEnv2_env2]
  exact Field.isWholeSpaceLGF_envField a

theorem ae_goodSet2 (a : ℝ) : ∀ᵐ p ∂(envLaw2 d a), ofEnv2 p ∈ goodSet d a := by
  have h := Radial.ae_goodSet (d := d) a (residualLaw d)
  rw [← map_env2_envLaw₀, ae_map_iff measurable_env2.aemeasurable
    ((Radial.measurableSet_goodSet a).preimage measurable_ofEnv2)]
  filter_upwards [h] with ω hω
  exact (mem_goodSet_iff a ω).1 hω

theorem measurePreserving_shift2 (a s : ℝ) : MeasurePreserving (shift2 s) (envLaw2 d a) (envLaw2 d a) := by
  refine ⟨measurable_shift2_uncurry.comp (measurable_const.prodMk measurable_id), ?_⟩
  have e : (shift2 s : Env2 d → Env2 d) = Prod.map (pathShift s) (distDilate s) := rfl
  rw [e, envLaw2, ← Measure.map_prod_map _ _ (GMCTilings.Cone.measurable_pathShift s)
    (Radial.measurable_distDilate s), Radial.map_pathShift_wienerDriftLaw, Field.isDilationInvariant_residualLaw s]

theorem isLGFPlusCont_addFun2 (a : ℝ) {f : Env2 d → C(Rd d, ℝ)} (hf : Measurable f) :
    IsLGFPlusCont (fun p : Env2 d => addFun (envField a (ofEnv2 p)) (f p)) (envLaw2 d a) := by
  refine ⟨((Field.measurable_envField a).comp measurable_ofEnv2).addFun hf, f, hf, ?_⟩
  have e : (fun p : Env2 d => addFun (envField a (ofEnv2 p)) (f p) - ofCont (f p)) =
      fun p => envField a (ofEnv2 p) := by
    funext p; simp [addFun]
  rw [e]
  exact isWholeSpaceLGF_envField2 a

theorem isLGFPlusCont_unitField (a γ : ℝ) : IsLGFPlusCont (unitField (d := d) a γ) (envLaw2 d a) :=
  isLGFPlusCont_addFun2 a (f := fun _ => weightCut γ a) measurable_const

theorem isLGFPlusCont_resField (a γ : ℝ) : IsLGFPlusCont (resField (d := d) a γ) (envLaw2 d a) :=
  isLGFPlusCont_addFun2 a (f := fun p => weightCut γ a - radialCorr p.1)
    (measurable_const.sub (measurable_radialCorr.comp measurable_fst))

/-! ### The field identity on the mark region -/

/-- Pointwise: `P(w − a·) + weightCut − χ P(w) = −(a + γ) log|x|` for `|x| ≥ ρ/20`. -/
theorem projP_add_weightCut_sub_radialCorr {a γ : ℝ} {w : C(ℝ, ℝ)} (hw : LinGrowth w) {x : Rd d}
    (hx : 2 * cutR ≤ ‖x‖) :
    projP (Radial.driftAdd (-a) w) x + weightCut γ a x - radialCorr w x = psiQ d (a + γ) x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith [cutR_pos]
  have hcut : cutR ≤ ‖x‖ := by linarith [cutR_pos]
  have e : (Radial.driftAdd (-a) w : ℝ → ℝ) = fun t => w t + (-a) * t := rfl
  rw [e, Field.projP_add hw (Field.linGrowth_const_mul_id (-a)) w.continuous.measurable
    (measurable_const.mul measurable_id), Field.projP_const_mul_id (-a) hx0, radialCorr_apply hw,
    chiCut_of_ge hx, one_mul]
  simp only [weightCut, psiQ, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
    smul_eq_mul, logCut_of_le hcut]
  ring

/-- **The residual-normalized unit field on the mark region**: for `U ⊆ {|x| ≥ ρ/20}`,
`(h + weightCut − χ P(w))|_U = (g − Q log|·|)|_U` (`Q = a + γ`). -/
theorem restrictTo_resField (a γ : ℝ) {p : Env2 d} (hp : ofEnv2 p ∈ goodSet d a) (U : TopologicalSpace.Opens (Rd d))
    (hU : ∀ x ∈ U, 2 * cutR ≤ ‖x‖) :
    restrictTo U (resField a γ p) = restrictTo U (addFun p.2 (psiQ d (a + γ))) := by
  have hd : 1 ≤ d := Field.one_le_of_neZero
  have hv := Field.linGrowth_of_mem_goodSet hp
  have hw : LinGrowth p.1 := Field.linGrowth_fst_of_mem_goodSet hp
  have hvm : Measurable (Radial.driftAdd (-a) p.1 : ℝ → ℝ) := (Radial.driftAdd (-a) p.1).continuous.measurable
  ext φ
  rw [restrictTo_apply, restrictTo_apply, resField, addFun_apply, addFun_apply]
  have hrad : envField a (ofEnv2 p) (testIncl U φ) = (∫ x, testIncl U φ x * projP (Radial.driftAdd (-a) p.1) x) +
      p.2 (testIncl U φ) := by
    rw [envField, Field.envRadial, indicator_of_mem hp, add_apply,
      Field.projPDist_apply hd hv hvm]
    rfl
  rw [hrad, add_right_comm, add_comm (p.2 _)]
  congr 1
  have hi1 : Integrable fun x => testIncl U φ x * projP (Radial.driftAdd (-a) p.1) x :=
    Field.integrable_mul_projP hd hv hvm (testIncl U φ)
  have hi2 : Integrable fun x => testIncl U φ x * (weightCut γ a - radialCorr (d := d) p.1 : C(Rd d, ℝ)) x :=
    ((testIncl U φ).continuous.mul (weightCut γ a - radialCorr (d := d) p.1).continuous).integrable_of_hasCompactSupport
      ((testIncl U φ).hasCompactSupport.mul_right)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hφx : testIncl U φ x = 0
  · simp [hφx]
  have hxU : x ∈ U := by
    have h1 : x ∈ tsupport (testIncl U φ : Rd d → ℝ) := subset_tsupport _ hφx
    rw [coe_testIncl] at h1
    exact (φ.tsupport_subset h1 : _)
  simp only [ContinuousMap.sub_apply]
  rw [← projP_add_weightCut_sub_radialCorr hw (hU x hxU)]
  ring

/-! ### Mark domains -/

omit [NeZero d] in
/-- The open sets read by the unit mark. -/
def IsMarkDomain (V : Set (Rd d)) : Prop :=
  V = annA d ∨ V = annB1 d ∨ V = annB2 d ∨ V = annC1 d ∨ V = annC2 d ∨ ∃ f ∈ coverF d, V = annE f

omit [NeZero d] in
theorem IsMarkDomain.isOpen {V : Set (Rd d)} (hV : IsMarkDomain V) : IsOpen V := by
  rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, -, rfl⟩
  exacts [isOpen_annA, isOpen_annB1, isOpen_annB2, isOpen_annC1, isOpen_annC2, isOpen_annE f]

omit [NeZero d] in
theorem exp_bounds : (2.7 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.8 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

omit [NeZero d] in
/-- Mark domains lie in `{ρ/20 ≤ |x| ≤ 3ρe⁴}`. -/
theorem IsMarkDomain.norm_bounds {V : Set (Rd d)} (hV : IsMarkDomain V) {x : Rd d} (hx : x ∈ V) :
    2 * cutR ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * shellR 4 := by
  have hρ := shellRho_pos
  have he := exp_bounds
  set ρ := shellRho with hρdef
  have hR : ∀ i : ℤ, shellR i = ρ * Real.exp i := fun i => rfl
  have hE1 : Real.exp ((1 : ℤ) : ℝ) = Real.exp 1 := by norm_num
  have hE2 : Real.exp ((2 : ℤ) : ℝ) = Real.exp 2 := by norm_num
  have hE3 : Real.exp ((3 : ℤ) : ℝ) = Real.exp 3 := by norm_num
  have hE4 : Real.exp ((4 : ℤ) : ℝ) = Real.exp 4 := by norm_num
  have hE0 : Real.exp ((0 : ℤ) : ℝ) = 1 := by norm_num
  have hEm : Real.exp ((-1 : ℤ) : ℝ) = (Real.exp 1)⁻¹ := by rw [← Real.exp_neg]; norm_num
  have h12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
  have h23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have h34 : Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
  have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
  -- products with `ρ`
  have p1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.exp 1 by linarith) hρ.le
  have p12 := mul_le_mul_of_nonneg_left h12 hρ.le
  have p23 := mul_le_mul_of_nonneg_left h23 hρ.le
  have p34 := mul_le_mul_of_nonneg_left h34 hρ.le
  have pinv := mul_le_mul_of_nonneg_left hinv.le hρ.le
  have hc : 2 * cutR = ρ / 20 := by rw [cutR]; ring
  rw [hc]
  rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
  · simp only [annA, ann, mem_ofPred_eq, sub_zero, hR, hEm, hE0] at hx
    rw [hR, hE4]; constructor <;> linarith [hx.1, hx.2]
  · simp only [annB1, ann, mem_ofPred_eq, sub_zero, hR, hE0, hE2] at hx
    rw [hR, hE4]; constructor <;> linarith [hx.1, hx.2]
  · simp only [annB2, ann, mem_ofPred_eq, sub_zero, hR, hE2, hE4] at hx
    rw [hR, hE4]; constructor <;> linarith [hx.1, hx.2]
  · simp only [annC1, ann, mem_ofPred_eq, sub_zero, hR, hE1, hE2] at hx
    rw [hR, hE4]; constructor <;> linarith [hx.1, hx.2]
  · simp only [annC2, ann, mem_ofPred_eq, sub_zero, hR, hE2, hE3] at hx
    rw [hR, hE4]; constructor <;> linarith [hx.1, hx.2]
  · simp only [annE, ann, mem_ofPred_eq] at hx
    have hf1 := norm_coverF_ge hf
    have hf2 := norm_coverF_le hf
    have hA : markA = ρ / 2 := rfl
    have hnf : ‖markA • f‖ = markA * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos markA_pos]
    have htri1 : ‖markA • f‖ ≤ ‖x - markA • f‖ + ‖x‖ := by
      calc ‖markA • f‖ = ‖x - (x - markA • f)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - markA • f‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have htri2 : ‖x‖ ≤ ‖x - markA • f‖ + ‖markA • f‖ := by
      calc ‖x‖ = ‖(x - markA • f) + markA • f‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hβ : markBeta = 4 * Real.exp 2 := rfl
    rw [hnf, hA] at htri1 htri2
    rw [hA] at hx
    rw [hβ] at hf2
    have q1 := mul_le_mul_of_nonneg_left hf1 (show 0 ≤ ρ / 2 by positivity)
    have q2 := mul_le_mul_of_nonneg_left hf2 (show 0 ≤ ρ / 2 by positivity)
    rw [hR, hE4]
    constructor <;> nlinarith [hx.1, hx.2]
omit [NeZero d] in
/-- Comparison on mark domains only suffices for the mark comparison. -/
theorem markRaw_le_mul_dom {I J : Set (Rd d) → Rd d → Rd d → ℝ≥0∞} {a : ℝ≥0∞} (ha1 : 1 ≤ a) (ha : a ≠ ⊤)
    (hJ : ∀ V, IsMarkDomain V → ∀ u v, J V u v ≤ a * I V u v)
    (hI : ∀ V, IsMarkDomain V → ∀ u v, I V u v ≤ a * J V u v) :
    markRaw J ≤ a * markRaw I := by
  classical
  set I' : Set (Rd d) → Rd d → Rd d → ℝ≥0∞ := fun V => if IsMarkDomain V then I V else fun _ _ => 1
  set J' : Set (Rd d) → Rd d → Rd d → ℝ≥0∞ := fun V => if IsMarkDomain V then J V else fun _ _ => 1
  have eI : markRaw I = markRaw I' := markRaw_congr fun V hV => by simp only [I', show IsMarkDomain V from hV, ↓reduceIte]
  have eJ : markRaw J = markRaw J' := markRaw_congr fun V hV => by simp only [J', show IsMarkDomain V from hV, ↓reduceIte]
  rw [eI, eJ]
  refine markRaw_le_mul ha1 ha (fun V u v => ?_) (fun V u v => ?_)
  · by_cases hV : IsMarkDomain V
    · simp only [I', J', hV, ↓reduceIte]; exact hJ V hV u v
    · simp only [I', J', hV, ↓reduceIte]; exact le_mul_of_one_le_left zero_le ha1
  · by_cases hV : IsMarkDomain V
    · simp only [I', J', hV, ↓reduceIte]; exact hI V hV u v
    · simp only [I', J', hV, ↓reduceIte]; exact le_mul_of_one_le_left zero_le ha1

/-! ### The residual mark through locality -/

omit [NeZero d] in
/-- `F(z, w)` for `z, w ∈ U`, `∞` otherwise. -/
def maskIn (U : Set (Rd d)) (F : Rd d → Rd d → ℝ≥0∞) (z w : Rd d) : ℝ≥0∞ :=
  open Classical in if z ∈ U ∧ w ∈ U then F z w else ⊤

omit [NeZero d] in
theorem internal_eq_maskIn (Dm : ContMetric d) {U : Set (Rd d)} {F : Rd d → Rd d → ℝ≥0∞}
    (h : ∀ z ∈ U, ∀ w ∈ U, Dm.internal U z w = F z w) : Dm.internal U = maskIn U F := by
  funext z w
  unfold maskIn
  split_ifs with hzw
  · exact h z hzw.1 w hzw.2
  · rcases not_and_or.1 hzw with hz | hw
    · exact Dm.internal_eq_top_of_notMem_left hz
    · exact Dm.internal_eq_top_of_notMem_right hw

variable {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- The locality functional of `L` on `U` for the residual-normalized unit field (a choice). -/
def locFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ)
    (U : TopologicalSpace.Opens (Rd d)) : DistOn U → (Rd d → Rd d → ℝ≥0∞) :=
  (hL.locality hD (envLaw2 d a) (isLGFPlusCont_resField a γ) U).choose

theorem measurable_locFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ : ℝ) (U : TopologicalSpace.Opens (Rd d)) : Measurable (locFun hL hD a γ U) :=
  (hL.locality hD (envLaw2 d a) (isLGFPlusCont_resField a γ) U).choose_spec.1

theorem ae_internal_eq_locFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ : ℝ) (U : TopologicalSpace.Opens (Rd d)) :
    ∀ᵐ p ∂(envLaw2 d a), ∀ z ∈ U, ∀ w ∈ U,
      (L (resField a γ p)).internal U z w = locFun hL hD a γ U (restrictTo U (resField a γ p)) z w :=
  (hL.locality hD (envLaw2 d a) (isLGFPlusCont_resField a γ) U).choose_spec.2

open Classical in
/-- The internal-metric data of the residual mark of `g`. -/
def resData (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ)
    (g : DistRd d) (V : Set (Rd d)) : Rd d → Rd d → ℝ≥0∞ :=
  if hV : IsOpen V then
    maskIn V (locFun hL hD a γ ⟨V, hV⟩ (restrictTo ⟨V, hV⟩ (addFun g (psiQ d (a + γ)))))
  else fun _ _ => ⊤

/-- **The residual mark** `M^⊥(g)`: the unit mark of the field `g − Q log|·|` on the mark annuli, through the
locality functionals of `L` (a measurable function of the residual `g` alone). -/
def resMark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ)
    (g : DistRd d) : ℝ≥0∞ :=
  markRaw (resData hL hD a γ g)

theorem measurable_resMark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ : ℝ) : Measurable (resMark hL hD a γ) := by
  refine measurable_markRaw fun V u v => ?_
  classical
  by_cases hV : IsOpen V
  · simp only [resData, dite_eq_left hV, maskIn]
    split_ifs
    · have h1 : Measurable fun g : DistRd d => restrictTo ⟨V, hV⟩ (addFun g (psiQ d (a + γ))) :=
        (measurable_restrictTo _).comp (measurable_id.addFun measurable_const)
      exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
        ((measurable_locFun hL hD a γ ⟨V, hV⟩).comp h1))
    · exact measurable_const
  · simp only [resData, dite_eq_right hV]; exact measurable_const

/-- **`μ₂`-a.s. identification**: the residual-normalized unit mark is the residual mark of `g`. -/
theorem ae_resMarkEnv_eq (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ : ℝ) : ∀ᵐ p ∂(envLaw2 d a), resMarkEnv L a γ p = resMark hL hD a γ p.2 := by
  have hdom : ∀ V : Set (Rd d), IsMarkDomain V → ∀ᵐ p ∂(envLaw2 d a),
      (L (resField a γ p)).internal V = resData hL hD a γ p.2 V := by
    intro V hV
    have hVo := hV.isOpen
    filter_upwards [ae_internal_eq_locFun hL hD a γ ⟨V, hVo⟩, ae_goodSet2 (d := d) a] with p hp hgood
    rw [resData, dite_eq_left hVo]
    rw [← restrictTo_resField a γ hgood ⟨V, hVo⟩ (fun x hx => (hV.norm_bounds hx).1)]
    exact internal_eq_maskIn _ hp
  have hE : ∀ᵐ p ∂(envLaw2 d a), ∀ f ∈ coverF d,
      (L (resField a γ p)).internal (annE f) = resData hL hD a γ p.2 (annE f) :=
    (coverF d).eventually_all.2 fun f hf => hdom _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩)))))
  filter_upwards [hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_resField a γ),
    hdom _ (Or.inl rfl), hdom _ (Or.inr (Or.inl rfl)), hdom _ (Or.inr (Or.inr (Or.inl rfl))),
    hdom _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hdom _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hE]
    with p hlen hA hB1 hB2 hC1 hC2 hEp
  rw [resMarkEnv, markOf_eq_markInt hlen, markInt, resMark]
  refine markRaw_congr fun V hV => ?_
  rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
  exacts [hA, hB1, hB2, hC1, hC2, hEp f hf]

/-! ### Weyl at scale `1`: removing the smooth radial component -/

/-- `C_R = C_k (3ρe⁴)² (1 − e^{−1})⁻¹`: `|R_s(x)| ≤ C_R Ξ_s` on the mark region. -/
def markRadialConst (d : ℕ) : ℝ := kdotC d * (3 * shellR 4) ^ 2 * (1 - Real.exp (-1))⁻¹

omit [NeZero d] in
theorem markRadialConst_nonneg : 0 ≤ markRadialConst d := by
  have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have := kdotC_nonneg (d := d)
  unfold markRadialConst
  have : 0 < (1 - Real.exp (-1))⁻¹ := inv_pos.2 (by linarith)
  positivity

omit [NeZero d] in
theorem two_le_two_mul_cutR : (2 : ℝ) ≤ 2 * cutR := by
  have he := exp_bounds
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have : (40 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he.1.le 4
    norm_num at this ⊢; linarith
  unfold cutR shellRho; linarith

omit [NeZero d] in
/-- **B6.1 on the mark region**: `|χ P(w)| ≤ C_R Ξ_0(w)` there (`w(0) = 0`, linear growth). -/
theorem abs_radialCorr_le {w : C(ℝ, ℝ)} (hw : LinGrowth w) (hw0 : w 0 = 0) {x : Rd d}
    (hx : 2 * cutR ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * shellR 4) :
    |radialCorr (d := d) w x| ≤ markRadialConst d * (markXi w 0).toReal := by
  have h2 : (2 : ℝ) ≤ ‖x‖ := two_le_two_mul_cutR.trans hx.1
  have he : (fun t => w (0 + t) - w 0) = (w : ℝ → ℝ) := by funext t; simp [hw0]
  rw [radialCorr_apply hw, chiCut_of_ge hx.1, one_mul]
  have hB := ofReal_abs_radial_le_markXi (d := d) hw 0 h2
  rw [he] at hB
  have hfin := markXi_lt_top hw 0
  have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hC : kdotC d * ‖x‖ ^ 2 * (1 - Real.exp (-1))⁻¹ ≤ markRadialConst d := by
    unfold markRadialConst
    have := kdotC_nonneg (d := d)
    have hinv : 0 ≤ (1 - Real.exp (-1))⁻¹ := (inv_pos.2 (by linarith)).le
    have hsq : ‖x‖ ^ 2 ≤ (3 * shellR 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    have := mul_le_mul_of_nonneg_left hsq this
    exact mul_le_mul_of_nonneg_right this hinv
  have hB' := hB.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul markRadialConst_nonneg] at hB'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg markRadialConst_nonneg ENNReal.toReal_nonneg)).1 hB'

theorem unitField_eq_addFun (a γ : ℝ) (p : Env2 d) :
    unitField a γ p = addFun (resField a γ p) (radialCorr p.1) := by
  rw [unitField, resField, addFun_addFun, sub_add_cancel]

/-- **Weyl at scale `1`**: `μ₂`-a.s. `𝔐(p) ≤ e^{|ξ| C_R Ξ_0(w)} 𝔐^⊥(p)`. -/
theorem ae_unitMark_le (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ) :
    ∀ᵐ p ∂(envLaw2 d a), unitMark L a γ p ≤
      ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal))) * resMarkEnv L a γ p := by
  have hf : Measurable fun p : Env2 d => (radialCorr p.1 : C(Rd d, ℝ)) := measurable_radialCorr.comp measurable_fst
  filter_upwards [hL.ae_weylScale hD (envLaw2 d a) (isLGFPlusCont_resField a γ) hf,
    hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_resField a γ),
    hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_unitField a γ), ae_goodSet2 (d := d) a] with p hw hl1 hl2 hg
  set c : ℝ := |ξ| * (markRadialConst d * (markXi p.1 0).toReal) with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) (mul_nonneg markRadialConst_nonneg ENNReal.toReal_nonneg)
  have hD' : ∀ x y, ENNReal.ofReal ((L (unitField a γ p)).1 (x, y)) = weylScale ξ (radialCorr p.1) (L (resField a γ p)) x y := by
    intro x y; rw [hw x y, unitField_eq_addFun]
  have hlin : LinGrowth p.1 := Field.linGrowth_fst_of_mem_goodSet hg
  have hbound : ∀ V, IsMarkDomain V → ∀ x ∈ V, |ξ * radialCorr (d := d) p.1 x| ≤ c := by
    intro V hV x hx
    rw [abs_mul, hc]
    exact mul_le_mul_of_nonneg_left (abs_radialCorr_le hlin hg.1 (hV.norm_bounds hx)) (abs_nonneg _)
  rw [unitMark, resMarkEnv, markOf_eq_markInt hl2, markOf_eq_markInt hl1, markInt, markInt]
  have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp c) := ENNReal.one_le_ofReal.2 (Real.one_le_exp hc0)
  refine markRaw_le_mul_dom hc1 ENNReal.ofReal_ne_top (fun V hV u v => ?_) (fun V hV u v => ?_)
  · exact (internal_mem_Icc_of_le (L (unitField a γ p)) hD' hV.isOpen
      (fun x hx => (abs_le.1 (hbound V hV x hx)).1) (fun x hx => (abs_le.1 (hbound V hV x hx)).2) u v).2
  · have h := (internal_mem_Icc_of_le (L (unitField a γ p)) hD' hV.isOpen
      (fun x hx => (abs_le.1 (hbound V hV x hx)).1) (fun x hx => (abs_le.1 (hbound V hV x hx)).2) u v).1
    calc (L (resField a γ p)).internal V u v
        = ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (Real.exp (-c)) * (L (resField a γ p)).internal V u v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp c) * (L (unitField a γ p)).internal V u v := mul_le_mul_right h _

/-! ### Transport to the cell starts -/

omit [NeZero d] in
/-- The phase of a point of the circle (`envPhase ω = circPhase ω.2.2`). -/
def circPhase (c : UnitAddCircle) : ℝ := ((AddCircle.equivIco (1 : ℝ) 0 c : Ico (0 : ℝ) (0 + 1)) : ℝ)

omit [NeZero d] in
theorem measurable_circPhase : Measurable circPhase :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

/-- **Transport**: a `μ₂`-a.s. property of the `(w, g)`-part holds `P₀`-a.s. simultaneously at all shifts by the cell
starts `k + Θ` (`k ∈ ℤ`). Proof: `(env2 ω, ϑ)` has law `μ₂ ⊗ Leb`, every `shift2 u` preserves `μ₂`, Fubini. -/
theorem ae_forall_shift_cell (a : ℝ) {P : Env2 d → Prop} (hP : ∀ᵐ p ∂(envLaw2 d a), P p) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ k : ℤ, P (shift2 (k + envPhase ω) (env2 ω)) := by
  obtain ⟨N, hPN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  rw [ae_all_iff]
  intro k
  set S : Set (Env2 d × UnitAddCircle) := {q | shift2 (k + circPhase q.2) q.1 ∈ N} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable fun q : Env2 d × UnitAddCircle => shift2 (k + circPhase q.2) q.1 :=
      measurable_shift2_uncurry.comp
        ((measurable_const.add (measurable_circPhase.comp measurable_snd)).prodMk measurable_fst)
    exact hm hNm
  have hS0 : ((envLaw2 d a).prod circleLaw) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have h0 : ∀ c : UnitAddCircle, (envLaw2 d a) ((fun p => (p, c)) ⁻¹' S) = 0 := by
      intro c
      have e : (fun p : Env2 d => (p, c)) ⁻¹' S = shift2 (k + circPhase c) ⁻¹' N := rfl
      rw [e, (measurePreserving_shift2 a _).measure_preimage hNm.nullMeasurableSet]
      exact hN0
    simp only [h0, lintegral_zero]
  have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc (α := C(ℝ, ℝ)) (β := DistRd d)
      (γ := UnitAddCircle)).symm (envLaw₀ d a (residualLaw d)) ((envLaw2 d a).prod circleLaw) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc (wienerDriftLaw a) (residualLaw d) circleLaw)
  have h0 : envLaw₀ d a (residualLaw d) ((MeasurableEquiv.prodAssoc (α := C(ℝ, ℝ)) (β := DistRd d)
      (γ := UnitAddCircle)).symm ⁻¹' S) = 0 := by
    rw [hmp.measure_preimage hSm.nullMeasurableSet]; exact hS0
  rw [ae_iff]
  exact measure_mono_null (fun ω hω => hPN hω) h0

/-- The scale-`1` facts used at every anchor. -/
theorem ae_anchor_facts (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ) :
    ∀ᵐ p ∂(envLaw2 d a), (L (unitField a γ p)).IsLength ∧ LinGrowth p.1 ∧
      unitMark L a γ p ≤ ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal))) *
        resMark hL hD a γ p.2 := by
  filter_upwards [hL.ae_isLength hD (envLaw2 d a) (isLGFPlusCont_unitField a γ), ae_unitMark_le hL hD a γ,
    ae_resMarkEnv_eq hL hD a γ, ae_goodSet2 (d := d) a] with p h1 h2 h3 h4
  exact ⟨h1, Field.linGrowth_fst_of_mem_goodSet h4, h3 ▸ h2⟩

/-- **Lemma B6.2 ((4.5), anchored form)**: `P₀`-a.s., for every `t`, with `s = cellAnchor t ω ∈ [t, t + 1)` and
`(w, g) = (ω.1, ω.2.1)`: `M(t) ≤ exp(|ξ| |w(t) − w(s)| + |ξ| C_R Ξ_s(w)) · M^⊥(g(e^s ·))`. -/
theorem ae_envMark_le (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (a γ : ℝ) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), LinGrowth ω.1 ∧ ∀ t : ℝ,
      envMark L a γ ξ t ω ≤ ENNReal.ofReal (Real.exp (|ξ| * |ω.1 t - ω.1 (cellAnchor t ω)| +
        |ξ| * (markRadialConst d * (markXi ω.1 (cellAnchor t ω)).toReal))) *
        resMark hL hD a γ (distDilate (cellAnchor t ω) ω.2.1) := by
  filter_upwards [ae_forall_shift_cell a (ae_anchor_facts hL hD a γ),
    Radial.ae_goodSet (d := d) a (residualLaw d)] with ω hω hg
  refine ⟨Field.linGrowth_fst_of_mem_goodSet hg, fun t => ?_⟩
  obtain ⟨hlen, -, hle⟩ := hω ⌈t - envPhase ω⌉
  have hs : ((⌈t - envPhase ω⌉ : ℤ) : ℝ) + envPhase ω = cellAnchor t ω := rfl
  rw [hs] at hlen hle
  refine (envMark_le_unitMark a γ ξ t ω hlen).trans ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have e1 : (shift2 (cellAnchor t ω) (env2 ω)).1 = pathShift (cellAnchor t ω) ω.1 := rfl
  have e2 : (shift2 (cellAnchor t ω) (env2 ω)).2 = distDilate (cellAnchor t ω) ω.2.1 := rfl
  rw [e1, e2, markXi_pathShift] at hle
  exact hle

/-! ### `Ξ` is PB48's `xiE`; windows -/

omit [NeZero d] in
theorem winOsc_eq_oscR (w : C(ℝ, ℝ)) (α β : ℝ) : winOsc w α β = Radial.oscR w α β := by
  refine le_antisymm (Real.sSup_le ?_ (Radial.oscR_nonneg _ _ _))
    (Radial.oscR_le (winOsc_nonneg _ _ _) fun s hs s' hs' => abs_sub_le_winOsc w hs hs')
  rintro y ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact Radial.abs_sub_le_oscR w hu hv

omit [NeZero d] in
/-- `Ξ_s` of B6.1 is PB48's `xiE` (so B7.1/B7.2 apply to it). -/
theorem markXi_eq_xiE (w : C(ℝ, ℝ)) (s : ℝ) : markXi w s = Radial.xiE w s := by
  unfold markXi Radial.xiE
  simp only [winOsc_eq_oscR]

omit [NeZero d] in
theorem ofReal_oscR_le_xiE (w : C(ℝ, ℝ)) (S : ℝ) : ENNReal.ofReal (Radial.oscR w S (S + 1)) ≤ Radial.xiE w S := by
  unfold Radial.xiE
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  simp

omit [NeZero d] in
theorem xiE_succ_le (w : C(ℝ, ℝ)) (S : ℝ) :
    Radial.xiE w (S + 1) ≤ ENNReal.ofReal (Real.exp 1) * Radial.xiE w S := by
  unfold Radial.xiE
  rw [← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (f := fun l : ℕ => l + 1) (add_left_injective 1) _)
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  rw [← mul_assoc, ← Real.exp_add]
  congr 1
  · congr 1; ring
  · congr 1 <;> ring

omit [NeZero d] in
theorem xiE_le_of_mem_Icc (w : C(ℝ, ℝ)) {S s : ℝ} (hs : s ∈ Icc S (S + 1)) :
    Radial.xiE w s ≤ ENNReal.ofReal (1 + Real.exp 1) * Radial.xiE w S := by
  have hsplit : ∀ l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (s + l) (s + l + 1)) ≤
      ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (S + l) (S + l + 1)) +
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-((l + 1 : ℕ) : ℝ)) *
        Radial.oscR w (S + (l + 1 : ℕ)) (S + (l + 1 : ℕ) + 1)) := by
    intro l
    have h1 : Radial.oscR w (s + l) (s + l + 1) ≤ Radial.oscR w (S + l) (S + l + 2) :=
      Radial.oscR_mono w (by linarith [hs.1]) (by linarith [hs.2])
    have h2 := Radial.oscR_le_add w (show S + l ≤ S + l + 1 by linarith) (show S + l + 1 ≤ S + l + 2 by linarith)
    have e1 : S + ((l + 1 : ℕ) : ℝ) = S + l + 1 := by push_cast; ring
    have e2 : S + ((l + 1 : ℕ) : ℝ) + 1 = S + l + 2 := by push_cast; ring
    have e3 : Real.exp 1 * Real.exp (-((l + 1 : ℕ) : ℝ)) = Real.exp (-(l : ℝ)) := by
      rw [← Real.exp_add]; push_cast; congr 1; ring
    rw [e2, e1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, e3,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Radial.oscR_nonneg _ _ _))
        (mul_nonneg (Real.exp_pos _).le (Radial.oscR_nonneg _ _ _)), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le)
  unfold Radial.xiE
  calc ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (s + l) (s + l + 1))
      ≤ ∑' l : ℕ, (ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (S + l) (S + l + 1)) +
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-((l + 1 : ℕ) : ℝ)) *
          Radial.oscR w (S + (l + 1 : ℕ)) (S + (l + 1 : ℕ) + 1))) := ENNReal.tsum_le_tsum hsplit
    _ = ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (S + l) (S + l + 1)) +
        ENNReal.ofReal (Real.exp 1) * ∑' l : ℕ, ENNReal.ofReal (Real.exp (-((l + 1 : ℕ) : ℝ)) *
          Radial.oscR w (S + (l + 1 : ℕ)) (S + (l + 1 : ℕ) + 1)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (S + l) (S + l + 1)) +
        ENNReal.ofReal (Real.exp 1) * ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) *
          Radial.oscR w (S + l) (S + l + 1)) := by
        exact add_le_add le_rfl (mul_le_mul_right
          (ENNReal.tsum_comp_le_tsum_of_injective (f := fun l : ℕ => l + 1) (add_left_injective 1)
          (fun l : ℕ => ENNReal.ofReal (Real.exp (-(l : ℝ)) * Radial.oscR w (S + l) (S + l + 1)))) _)
    _ = ENNReal.ofReal (1 + Real.exp 1) * ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) *
          Radial.oscR w (S + l) (S + l + 1)) := by
        rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one, add_mul, one_mul]

omit [NeZero d] in
/-- `Ξ_s ≤ (e + e²) Ξ_S` for `s ∈ [S, S + 2]`. -/
theorem xiE_le_of_mem_Icc_two (w : C(ℝ, ℝ)) {S s : ℝ} (hs : s ∈ Icc S (S + 2)) :
    Radial.xiE w s ≤ ENNReal.ofReal ((1 + Real.exp 1) * Real.exp 1) * Radial.xiE w S := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases le_total s (S + 1) with h | h
  · refine (xiE_le_of_mem_Icc w ⟨hs.1, h⟩).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    nlinarith
  · refine (xiE_le_of_mem_Icc w (S := S + 1) ⟨h, by linarith [hs.2]⟩).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (xiE_succ_le w S) _

omit [NeZero d] in
/-- `|w(t) − w(s)| ≤ (1 + e) Ξ_S` for `t, s ∈ [S, S + 2]`. -/
theorem ofReal_abs_sub_le_xiE (w : C(ℝ, ℝ)) {S s t : ℝ} (hs : s ∈ Icc S (S + 2)) (ht : t ∈ Icc S (S + 2)) :
    ENNReal.ofReal |w t - w s| ≤ ENNReal.ofReal (1 + Real.exp 1) * Radial.xiE w S := by
  have h1 : |w t - w s| ≤ Radial.oscR w S (S + 1) + Radial.oscR w (S + 1) (S + 1 + 1) := by
    refine (Radial.abs_sub_le_oscR w ht hs).trans ?_
    have := Radial.oscR_le_add w (show S ≤ S + 1 by linarith) (show S + 1 ≤ S + 1 + 1 by linarith)
    rwa [show S + 1 + 1 = S + 2 by ring] at this ⊢
  have h2 := ofReal_oscR_le_xiE w S
  have h3 := (ofReal_oscR_le_xiE w (S + 1)).trans (xiE_succ_le w S)
  calc ENNReal.ofReal |w t - w s| ≤ ENNReal.ofReal (Radial.oscR w S (S + 1)) +
        ENNReal.ofReal (Radial.oscR w (S + 1) (S + 1 + 1)) :=
        (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
    _ ≤ Radial.xiE w S + ENNReal.ofReal (Real.exp 1) * Radial.xiE w S := add_le_add h2 h3
    _ = ENNReal.ofReal (1 + Real.exp 1) * Radial.xiE w S := by
        rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one, add_mul, one_mul]

/-! ### Lemma B6.2, window form (every real `S`) -/

omit [NeZero d] in
theorem le_mul_toReal_of_ofReal_le {x c : ℝ} {Y : ℝ≥0∞} (hc : 0 ≤ c) (hY : Y ≠ ⊤)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal c * Y) : x ≤ c * Y.toReal := by
  have h1 : x ≤ (ENNReal.ofReal x).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
  refine h1.trans ?_
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

omit [NeZero d] in
/-- The anchor of `t ∈ [S, S + 1]` lies in `[S, S + 2]`. -/
theorem cellAnchor_mem_Icc (ω : envSpace d) {S t : ℝ} (ht : t ∈ Icc S (S + 1)) : cellAnchor t ω ∈ Icc S (S + 2) :=
  ⟨ht.1.trans (le_cellAnchor t ω), (cellAnchor_lt_add_one t ω).le.trans (by linarith [ht.2])⟩

omit [NeZero d] in
/-- The anchor of `t ∈ [S, S + 1]` is one of the two anchors `cellAnchor S ω`, `cellAnchor S ω + 1`. -/
theorem cellAnchor_eq_or (ω : envSpace d) {S t : ℝ} (ht : t ∈ Icc S (S + 1)) :
    cellAnchor t ω = cellAnchor S ω ∨ cellAnchor t ω = cellAnchor S ω + 1 := by
  have h1 : ⌈S - envPhase ω⌉ ≤ ⌈t - envPhase ω⌉ := Int.ceil_mono (by linarith [ht.1])
  have h2 : ⌈t - envPhase ω⌉ ≤ ⌈S - envPhase ω⌉ + 1 := by
    rw [← Int.ceil_add_one]; exact Int.ceil_mono (by linarith [ht.2])
  rcases (show ⌈t - envPhase ω⌉ = ⌈S - envPhase ω⌉ ∨ ⌈t - envPhase ω⌉ = ⌈S - envPhase ω⌉ + 1 by omega) with h | h
  · left; unfold cellAnchor; rw [h]
  · right; unfold cellAnchor; rw [h]; push_cast; ring

/-- `C₃ = (1 + e) + C_R (1 + e) e`. -/
def markWindowConst (d : ℕ) : ℝ := (1 + Real.exp 1) + markRadialConst d * ((1 + Real.exp 1) * Real.exp 1)

omit [NeZero d] in
/-- Pathwise: `|ξ| |w(t) − w(s)| + |ξ| C_R Ξ_s ≤ |ξ| C₃ Ξ_S` for `t, s ∈ [S, S + 2]` (`w` of linear growth). -/
theorem anchor_exponent_le {w : C(ℝ, ℝ)} (hw : LinGrowth w) {S s t : ℝ} (hs : s ∈ Icc S (S + 2))
    (ht : t ∈ Icc S (S + 2)) (ξ : ℝ) :
    |ξ| * |w t - w s| + |ξ| * (markRadialConst d * (markXi w s).toReal) ≤
      |ξ| * markWindowConst d * Radial.radialXi w S := by
  have hfin : Radial.xiE w S ≠ ⊤ := by rw [← markXi_eq_xiE]; exact (markXi_lt_top hw S).ne
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 : |w t - w s| ≤ (1 + Real.exp 1) * (Radial.xiE w S).toReal :=
    le_mul_toReal_of_ofReal_le (by positivity) hfin (ofReal_abs_sub_le_xiE w hs ht)
  have h2 : (markXi w s).toReal ≤ ((1 + Real.exp 1) * Real.exp 1) * (Radial.xiE w S).toReal := by
    rw [markXi_eq_xiE]
    have hle := xiE_le_of_mem_Icc_two w hs
    have hs_fin : Radial.xiE w s ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
    refine le_mul_toReal_of_ofReal_le (by positivity) hfin ?_
    rwa [ENNReal.ofReal_toReal hs_fin]
  have hC := markRadialConst_nonneg (d := d)
  rw [Radial.radialXi_eq_toReal, markWindowConst]
  have := mul_le_mul_of_nonneg_left h2 hC
  have hξ := abs_nonneg ξ
  nlinarith [mul_le_mul_of_nonneg_left h1 hξ, mul_le_mul_of_nonneg_left this hξ]

/-- **Lemma B6.2 ((4.5), window form)**: `P₀`-a.s., for every real `S` and every `t ∈ [S, S + 1]`:
`M(t) ≤ exp(|ξ| C₃ Ξ_S) · M^⊥(g(e^s ·))` with `s = cellAnchor t ω ∈ {cellAnchor S ω, cellAnchor S ω + 1}`
(`cellAnchor_eq_or`), `Ξ_S = radialXi w S` (PB48). -/
theorem ae_envMark_le_window (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ : ℝ) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ S t : ℝ, t ∈ Icc S (S + 1) →
      envMark L a γ ξ t ω ≤ ENNReal.ofReal (Real.exp (|ξ| * markWindowConst d * Radial.radialXi ω.1 S)) *
        resMark hL hD a γ (distDilate (cellAnchor t ω) ω.2.1) := by
  filter_upwards [ae_envMark_le hL hD a γ] with ω hω S t ht
  refine (hω.2 t).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  exact anchor_exponent_le hω.1 (cellAnchor_mem_Icc ω ht) ⟨ht.1, by linarith [ht.2]⟩ ξ

/-- **Lemma B6.2 under `P_*`** (the Palm law is absolutely continuous w.r.t. `P₀`). -/
theorem ae_envMark_le_window_palm (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (a γ ξ' : ℝ) :
    ∀ᵐ ω ∂(Radial.palmLaw d a ξ' (residualLaw d)), ∀ S t : ℝ, t ∈ Icc S (S + 1) →
      envMark L a γ ξ t ω ≤ ENNReal.ofReal (Real.exp (|ξ| * markWindowConst d * Radial.radialXi ω.1 S)) *
        resMark hL hD a γ (distDilate (cellAnchor t ω) ω.2.1) :=
  Radial.palmLaw_absolutelyContinuous (ae_envMark_le_window hL hD a γ)

end ConformalDimension.Marks
