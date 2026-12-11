import ConformalDimension.Marks.Residual

/-!
# (M3): the local mark is a cell mark of the environment's metric (packet PB7, blueprint B §B6)

By the exact dilation covariance of `L` on its good set (PD3 `eq_dilate`) and the field identity (3.8)
(`envField(θ_s ω) = h(ω)(e^s ·) + a s − w(s)`, from PB5's `envH_envFlow`/`envH_eq`):

* `P₀`-a.s., for every `t`, with `s = cellAnchor t ω = k + Θ`:
  `M(t) = cellMark (L(h(ω) + weightAt s)) Θ k (−ξ w(t))` (`ae_envMark_eq_cellMark`), where
  `weightAt γ a s = −γ log max(|x|, e^s ρ/40) − a c_K` is the log weight of ruling C10 cut off inside the cell's mark
  region (`e^s·{|x| ≥ ρ/20}`), so that `e^{−ℓ} = e^{ξ w(t)} = Z(t)`.
* `cellMark` only reads internal metrics on `e^s·(mark domains)` (`cellMark_congr`): any metric `D'` agreeing with
  `L(h + weightAt s)` there (e.g. the rooted metric of part C, ruling C10) has the same cell mark
  (`ae_envMark_eq_cellMark_of_agree`), and **(M3)** for `D'` is Domination (a)–(d) at `ℓ = −ξ w(t)`
  (`M3_cross`, `M3_lam_around`, `M3_thin`, `M3_lowMark`, `M3_dDiam`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Pointwise

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Radial (envSpace envFlow goodSet distDilate envLaw₀)
open GMCTilings (pathShift)
open ConformalDimension.Field (projP envField LinGrowth residualLaw)

variable {d : ℕ} [NeZero d]

/-! ### The cut-off log weight at scale `e^s` -/

/-- `−γ log max(|x|, e^s ρ/40) − a c_K` (ruling C10's weight, cut off inside `e^s·{|x| ≥ ρ/20}`). -/
def weightAt (γ a s : ℝ) : C(Rd d, ℝ) :=
  ⟨fun x => -γ * Real.log (max ‖x‖ (Real.exp s * cutR)) - a * Field.cK d, by
    have hpos : ∀ x : Rd d, max ‖x‖ (Real.exp s * cutR) ≠ 0 := fun x =>
      (lt_max_of_lt_right (mul_pos (Real.exp_pos s) cutR_pos)).ne'
    exact (continuous_const.mul ((continuous_norm.max continuous_const).log hpos)).sub continuous_const⟩

theorem weightAt_apply (γ a s : ℝ) (x : Rd d) :
    weightAt γ a s x = -γ * Real.log (max ‖x‖ (Real.exp s * cutR)) - a * Field.cK d := rfl

/-- `weightAt s (e^s x) = weightCut(x) − γ s`. -/
theorem weightAt_comp (γ a s : ℝ) :
    (weightAt (d := d) γ a s).comp (affinePt (Real.exp s) 0) =
      weightCut γ a - ContinuousMap.const (Rd d) (γ * s) := by
  ext x
  simp only [ContinuousMap.comp_apply, affinePt_apply, add_zero, weightAt_apply, ContinuousMap.sub_apply,
    weightCut, ContinuousMap.smul_apply, logCut_apply, ContinuousMap.const_apply, smul_eq_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), ← mul_max_of_nonneg _ _ (Real.exp_pos s).le,
    Real.log_mul (Real.exp_pos s).ne' (lt_max_of_lt_right cutR_pos).ne', Real.log_exp]
  ring

theorem measurable_weightAt_comp (γ a : ℝ) {Ω : Type*} [MeasurableSpace Ω] {s : Ω → ℝ} (hs : Measurable s) :
    Measurable fun ω => weightAt (d := d) γ a (s ω) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  simp only [weightAt_apply]
  exact (measurable_const.mul (Real.measurable_log.comp (measurable_const.max
    ((Real.measurable_exp.comp hs).mul measurable_const)))).sub measurable_const

/-! ### The field identity (3.8) for `h` and the unit field -/

/-- **(3.8) for `h = P(w − a·) + g`**: `h(θ_s ω) = h(ω)(e^s ·) + a s − w(s)` on `Ω_good`. -/
theorem envField_envFlow {a : ℝ} (s : ℝ) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    envField a (envFlow s ω) = addConst (distDilate s (envField a ω)) (a * s - ω.1 s) := by
  have h1 := Field.envH_envFlow (a := a) a s hω
  rw [Field.envH_eq a (Radial.envFlow_mem_goodSet hω s), Field.envH_eq a hω, sub_self, zero_smul, sub_zero,
    sub_zero, Field.distDilate_addConst, addConst_addConst, addConst_eq_iff, addConst_addConst] at h1
  rw [h1]
  congr 1
  ring

/-- `unitField(θ_s ω) = (h(ω) + weightAt s)(e^s ·) + Q s − w(s)`, `Q = a + γ`. -/
theorem unitField_shift2_eq {a : ℝ} (γ s : ℝ) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    unitField a γ (shift2 s (env2 ω)) =
      addConst (affineComp (Real.exp s) 0 (addFun (envField a ω) (weightAt γ a s))) ((a + γ) * s - ω.1 s) := by
  rw [unitField, ← env2_envFlow, envField_ofEnv2_env2, envField_envFlow s hω, affineComp_addFun (Real.exp_pos s),
    weightAt_comp, addFun_addConst, addConst_addFun, addConst_addFun]
  show addFun (affineComp (Real.exp s) 0 (envField a ω)) _ = addFun (affineComp (Real.exp s) 0 (envField a ω)) _
  congr 1
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-! ### The link -/

theorem isLGFPlusCont_addFun_env (a : ℝ) {F : envSpace d → C(Rd d, ℝ)} (hF : Measurable F) :
    IsLGFPlusCont (fun ω => addFun (envField a ω) (F ω)) (envLaw₀ d a (residualLaw d)) := by
  refine ⟨(Field.measurable_envField a).addFun hF, F, hF, ?_⟩
  have e : (fun ω => addFun (envField a ω) (F ω) - ofCont (F ω)) = fun ω => envField a ω := by
    funext ω; simp [addFun]
  rw [e]
  exact Field.isWholeSpaceLGF_envField a

/-- The cell field `h(ω) + weightAt (k + Θ)`. -/
def cellField (a γ : ℝ) (k : ℤ) (ω : envSpace d) : DistRd d :=
  addFun (envField a ω) (weightAt γ a (k + envPhase ω))

theorem isLGFPlusCont_cellField (a γ : ℝ) (k : ℤ) :
    IsLGFPlusCont (cellField (d := d) a γ k) (envLaw₀ d a (residualLaw d)) :=
  isLGFPlusCont_addFun_env a (measurable_weightAt_comp γ a (measurable_const.add measurable_envPhase))

variable {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- The scaling constant: `e^{s(−ξQ')} e^{ξ(Q's − w(s))} e^{ξ(w(s) − w(t))} = e^{−ξ w(t)}`. -/
theorem link_const (ξ Q' s ws wt : ℝ) :
    Real.exp (ξ * (ws - wt)) * (Real.exp s ^ (-(ξ * Q')) * Real.exp (ξ * (Q' * s - ws))) = Real.exp (-ξ * wt) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **(M3) link**: `P₀`-a.s., for every `t`, `M(t) = cellMark (L(h(ω) + weightAt s)) Θ k (−ξ w(t))` with
`s = cellAnchor t ω = k + Θ`, `k = ⌈t − Θ⌉` (`γ = Q − a`); moreover `L(h(ω) + weightAt s)` is a length metric. -/
theorem ae_envMark_eq_cellMark (a γ : ℝ) (hQ : a + γ = Q) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ t : ℝ,
      (L (cellField a γ ⌈t - envPhase ω⌉ ω)).IsLength ∧
      envMark L a γ ξ t ω = cellMark (L (cellField a γ ⌈t - envPhase ω⌉ ω)) (envPhase ω) ⌈t - envPhase ω⌉
        (-ξ * ω.1 t) := by
  have hgood : ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ k : ℤ,
      cellField a γ k ω ∈ hL.goodSet ∧ (L (cellField a γ k ω)).IsLength :=
    ae_all_iff.2 fun k => (hL.ae_mem_goodSet _ (isLGFPlusCont_cellField a γ k)).and
      (hL.ae_isLength hD _ (isLGFPlusCont_cellField a γ k))
  filter_upwards [hgood, Radial.ae_goodSet (d := d) a (residualLaw d)] with ω hω hg t
  obtain ⟨hgk, hlen⟩ := hω ⌈t - envPhase ω⌉
  refine ⟨hlen, ?_⟩
  have hU := unitField_shift2_eq γ (cellAnchor t ω) hg
  have hcf : cellField a γ ⌈t - envPhase ω⌉ ω = addFun (envField a ω) (weightAt γ a (cellAnchor t ω)) := rfl
  rw [← hcf, hQ] at hU
  have hcov := hL.eq_dilate hgk (Real.exp_pos (cellAnchor t ω)) (Q * cellAnchor t ω - ω.1 (cellAnchor t ω))
  rw [← hU] at hcov
  unfold envMark
  rw [hcov, cellMark, cellMetric, ← markOf_eq_markInt (isLength_normMetric hlen _ _)]
  congr 1
  apply Subtype.ext
  ext ⟨x, y⟩
  simp only [ContMetric.smul_apply, ContMetric.affine_apply, normMetric_apply, add_zero]
  rw [← mul_assoc, link_const]
  rfl

/-! ### Cell marks only read the cell's mark domains -/

omit [NeZero d] in
theorem cellMark_congr {D₁ D₂ : ContMetric d} (Θ : ℝ) (k : ℤ) (ℓ : ℝ)
    (h : ∀ V : Set (Rd d), IsMarkDomain V →
      D₁.internal (cellScale Θ k • V) = D₂.internal (cellScale Θ k • V)) :
    cellMark D₁ Θ k ℓ = cellMark D₂ Θ k ℓ := by
  unfold cellMark markInt
  refine markRaw_congr fun V hV => ?_
  funext x y
  rw [cellMetric, cellMetric, internal_normMetric, internal_normMetric, h V hV]

omit [NeZero d] in
/-- Mark domains at scale `σ` are open and lie in `{|x| ≥ σ ρ/20}`. -/
theorem IsMarkDomain.smul {V : Set (Rd d)} (hV : IsMarkDomain V) {σ : ℝ} (hσ : 0 < σ) :
    IsOpen (σ • V) ∧ σ • V ⊆ {x | σ * (2 * cutR) ≤ ‖x‖} := by
  refine ⟨hV.isOpen.smul₀ hσ.ne', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  exact mul_le_mul_of_nonneg_left (hV.norm_bounds hx).1 hσ.le

/-- **(M3) link for any metric agreeing with `L(h + weightAt s)` away from the root** (e.g. the rooted metric of
part C, ruling C10): `P₀`-a.s., for every `t`, `M(t) = cellMark (D' ω) Θ k (−ξ w(t))`. -/
theorem ae_envMark_eq_cellMark_of_agree (a γ : ℝ) (hQ : a + γ = Q) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (D' : envSpace d → ContMetric d)
    (hagree : ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ (s : ℝ) (V : Set (Rd d)), IsOpen V →
      V ⊆ {x | Real.exp s * (2 * cutR) ≤ ‖x‖} →
      (D' ω).internal V = (L (addFun (envField a ω) (weightAt γ a s))).internal V) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ t : ℝ,
      envMark L a γ ξ t ω = cellMark (D' ω) (envPhase ω) ⌈t - envPhase ω⌉ (-ξ * ω.1 t) := by
  filter_upwards [ae_envMark_eq_cellMark a γ hQ hL hD, hagree] with ω hω hag t
  rw [(hω t).2]
  refine cellMark_congr _ _ _ fun V hV => ?_
  have hσ := cellScale_pos (envPhase ω) ⌈t - envPhase ω⌉
  obtain ⟨ho, hsub⟩ := hV.smul hσ
  exact (hag (⌈t - envPhase ω⌉ + envPhase ω) _ ho hsub).symm

/-! ### (M3) in the form of blueprint B §B6 (`Z(t) = e^{ξ w(t)}`) -/

omit [NeZero d] in
/-- **(M3), crossing lower bound** `L_{k−1} ≥ Z(t)/M(t)`: `e^{ξ w(t)} ≤ M(t) · cross(k − 1, k)`. -/
theorem M3_cross (hd : 2 ≤ d) {D' : ContMetric d} (hL' : D'.IsLength) {M : ℝ≥0∞} {Θ wt : ℝ} {k : ℤ}
    (heq : M = cellMark D' Θ k (-ξ * wt)) :
    ENNReal.ofReal (Real.exp (ξ * wt)) ≤ M * ENNReal.ofReal (Hull.cross D' 0 (physR Θ (k - 1)) (physR Θ k)) := by
  have h := ofReal_exp_neg_le_cellMark_mul_cross hd hL' Θ k (-ξ * wt)
  rw [heq]
  rwa [show -(-ξ * wt) = ξ * wt by ring] at h

omit [NeZero d] in
/-- **(M3), crossing and around costs** `C_{k+2} + 2U_{k+2} ≤ Z(t) M(t)`. -/
theorem M3_lam_around (hd : 2 ≤ d) {D' : ContMetric d} (hL' : D'.IsLength) {M : ℝ≥0∞} {Θ wt : ℝ} {k : ℤ}
    (heq : M = cellMark D' Θ k (-ξ * wt)) :
    ENNReal.ofReal (physLam D' Θ (k + 2) + 2 * physU D' Θ (k + 2)) ≤ ENNReal.ofReal (Real.exp (ξ * wt)) * M := by
  have h := ofReal_physLam_add_le hd hL' Θ k (-ξ * wt)
  rw [heq]
  rwa [show -(-ξ * wt) = ξ * wt by ring] at h

omit [NeZero d] in
/-- **(M3), connection costs**: `D'(x, y) ≤ Z(t) M(t)` on the thin set of the cell. -/
theorem M3_thin (hd : 2 ≤ d) {D' : ContMetric d} (hL' : D'.IsLength) {M : ℝ≥0∞} {Θ wt : ℝ} {k : ℤ}
    (heq : M = cellMark D' Θ k (-ξ * wt)) {x y : Rd d} (hx : x ∈ thinSet D' Θ k) (hy : y ∈ thinSet D' Θ k) :
    ENNReal.ofReal (D'.1 (x, y)) ≤ ENNReal.ofReal (Real.exp (ξ * wt)) * M := by
  have h := ofReal_apply_le_of_mem_thinSet hd hL' Θ k (-ξ * wt) hx hy
  rw [heq]
  rwa [show -(-ξ * wt) = ξ * wt by ring] at h

omit [NeZero d] in
/-- **(M3), lower marks** `ℓ_k ≥ Z(t)/M(t)`. -/
theorem M3_lowMark (hd : 2 ≤ d) {D' : ContMetric d} (hL' : D'.IsLength) {M : ℝ≥0∞} {Θ wt : ℝ} {k : ℤ}
    (heq : M = cellMark D' Θ k (-ξ * wt)) :
    ENNReal.ofReal (Real.exp (ξ * wt)) ≤
      M * ENNReal.ofReal (Hull.lowMark D' 0 (physR Θ k / 2) (2 * physR Θ (k + 2))) := by
  have h := ofReal_exp_neg_le_cellMark_mul_lowMark hd hL' Θ k (-ξ * wt)
  rw [heq]
  rwa [show -(-ξ * wt) = ξ * wt by ring] at h

omit [NeZero d] in
/-- **(M3), hull-sphere diameters**: `e^{ξ w(t)} ≤ M(t) · diam(∂B_v)` for hull spheres meeting the thin set. -/
theorem M3_dDiam (hd : 2 ≤ d) {D' : ContMetric d} (hL' : D'.IsLength) [ProperSpace D'.Space] {M : ℝ≥0∞}
    {Θ wt : ℝ} {k : ℤ} (heq : M = cellMark D' Θ k (-ξ * wt)) {v : ℝ} (hv : 0 < v)
    (hne : (thinSet D' Θ k ∩ Hull.hullSphere D' 0 v).Nonempty) :
    ENNReal.ofReal (Real.exp (ξ * wt)) ≤ M * ENNReal.ofReal (Hull.dDiam D' (Hull.hullSphere D' 0 v)) := by
  have h := ofReal_exp_neg_le_cellMark_mul_dDiam hd hL' Θ k (-ξ * wt) hv hne
  rw [heq]
  rwa [show -(-ξ * wt) = ξ * wt by ring] at h

end ConformalDimension.Marks
