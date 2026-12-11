import ConformalDimension.Marks.EnvMoments
import ConformalDimension.Field.DecoupleMark

/-!
# The residual mark, decoupling-ready (Lemma B6.3 (a), split form; packet PB7)

On any white noise `(P, W)`, with `G = residual P W = G^f_t + G^c_t` (PB6's split at cutoff `r₀ e^t`,
`r₀ = fineCutoff = 1/4`) and the closed annulus `A_t = {ρ₁e^t ≤ |x| ≤ ρ₂e^t}` (`ρ₁ = ρ/20`, `ρ₂ = 3ρe⁴`, which contains
`e^t·`(mark region)), for every `t` there is a *fine mark* `Y_t` with

* `M^⊥(G(e^t·)) ≤ e^{ξ sup_{A_t} |G^c_t|} · Y_t` a.s.;
* `Y_t` is a.s. equal to a `fieldSigmaOn (G^f_t) A_t`-measurable variable;
* `E Y_t^q ≤ C_q` with `C_q` independent of `t`, `P`, `W`

(`resMark_fine_decomp`): exactly the hypotheses of PB6's `residual_decoupling_rv` (B5.4), which B8 Step 6 consumes.
`Y_t` is the mark of `L` at the LGF-plus-continuous field `h(θ_t) + weightCut − χP(w(t+·)) − G^c_t(e^t·)`, whose restriction
to the mark annuli is `G^f_t(e^t·) − Q log|·|` (locality of `L`).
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
open ConformalDimension.Field (envField residualLaw LinGrowth residual fineField coarseField closedAnnulus supAbs
  fineCutoff)

variable {d : ℕ} [NeZero d]

/-- Inner radius `ρ/20` of the mark region. -/
def markRhoIn : ℝ := 2 * cutR
/-- Outer radius `3ρe⁴` of the mark region. -/
def markRhoOut : ℝ := 3 * shellR 4

theorem markRhoIn_pos : 0 < markRhoIn := by unfold markRhoIn; linarith [cutR_pos]

omit [NeZero d] in
theorem IsMarkDomain.subset_closedAnnulus {V : Set (Rd d)} (hV : IsMarkDomain V) :
    V ⊆ closedAnnulus markRhoIn markRhoOut := fun _ hx => hV.norm_bounds hx

section WN

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The `(w, g)`-pair of the white-noise realization: `(B + a·, G)`. -/
def wnPair (P : Measure Ω) (W : WN d → Ω → ℝ) (a : ℝ) (ω : Ω) : Env2 d :=
  (Radial.driftAdd a (Field.radialBM P W ω), residual P W ω)

theorem measurable_wnPair (hW : IsWhiteNoise P W) (a : ℝ) : Measurable (wnPair P W a) :=
  ((Radial.measurable_driftAdd a).comp (Field.measurable_radialBM hW)).prodMk (Field.measurable_residual hW)

theorem map_wnPair (hW : IsWhiteNoise P W) (a : ℝ) : P.map (wnPair P W a) = envLaw2 d a := by
  have := hW.isProbabilityMeasure
  have h1 := Field.map_envMap hW a
  have e : (fun q : Ω × UnitAddCircle => env2 (Field.envMap P W a q)) = fun q => wnPair P W a q.1 := rfl
  rw [← map_env2_envLaw₀, ← h1, Measure.map_map measurable_env2 (Field.measurable_envMap hW a)]
  change P.map (wnPair P W a) = (P.prod circleLaw).map (fun q => env2 (Field.envMap P W a q))
  rw [e]
  have e2 : (fun q : Ω × UnitAddCircle => wnPair P W a q.1) = wnPair P W a ∘ Prod.fst := rfl
  rw [e2, ← Measure.map_map (measurable_wnPair hW a) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem measurePreserving_wnPair_shift (hW : IsWhiteNoise P W) (a t : ℝ) :
    MeasurePreserving (fun ω => shift2 t (wnPair P W a ω)) P (envLaw2 d a) :=
  (measurePreserving_shift2 a t).comp ⟨measurable_wnPair hW a, map_wnPair hW a⟩

theorem isLGFPlusCont_comp {h : Env2 d → DistRd d} {a : ℝ} (hh : IsLGFPlusCont h (envLaw2 d a))
    {f : Ω → Env2 d} (hf : MeasurePreserving f P (envLaw2 d a)) : IsLGFPlusCont (fun ω => h (f ω)) P := by
  obtain ⟨hm, g, hg, hG⟩ := hh
  refine ⟨hm.comp hf.measurable, fun ω => g (f ω), hg.comp hf.measurable, ?_⟩
  rw [← hf.map_eq] at hG
  exact Field.IsWholeSpaceLGF.comp_of_map hf.measurable hG

end WN


/-! ### Measurability for the pairings with tests supported in an annulus -/

omit [NeZero d] in
theorem tsupport_testIncl_subset (U : TopologicalSpace.Opens (Rd d)) (φ : TestOn U) :
    tsupport (testIncl U φ : Rd d → ℝ) ⊆ U := fun x hx => by
  rw [coe_testIncl] at hx
  exact (φ.tsupport_subset hx : _)

omit [NeZero d] in
/-- Pairings with tests supported in `A` are `fieldSigmaOn id A`-measurable. -/
theorem measurable_apply_fieldSigmaOn {A : Set (Rd d)} {χ : TestRd d} (hχ : tsupport (χ : Rd d → ℝ) ⊆ A) :
    Measurable[fieldSigmaOn (fun g : DistRd d => g) A] fun g : DistRd d => g χ := by
  have h : Measurable[fieldSigmaOn (fun g : DistRd d => g) A]
      fun g : DistRd d => fun ψ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ A} => g ψ.1 :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨χ, hχ⟩ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ A})).comp h

omit [NeZero d] in
/-- `g ↦ (g(e^t ·) + ψ)|_V` is measurable for the pairings with tests supported in `e^t·A` (`V ⊆ A`). -/
theorem measurable_restrictTo_dilate {V : TopologicalSpace.Opens (Rd d)} {ρ₁ ρ₂ : ℝ}
    (hV : (V : Set (Rd d)) ⊆ closedAnnulus ρ₁ ρ₂) (t : ℝ) (ψ : C(Rd d, ℝ)) :
    Measurable[fieldSigmaOn (fun g : DistRd d => g) (closedAnnulus (ρ₁ * Real.exp t) (ρ₂ * Real.exp t))]
      fun g : DistRd d => restrictTo V (addFun (distDilate t g) ψ) := by
  have hdil := Field.measurable_distDilate_fieldSigmaOn (d := d) t (closedAnnulus ρ₁ ρ₂)
  rw [Field.preimage_closedAnnulus] at hdil
  refine (@measurable_distOn_iff d V (DistRd d)
    (fieldSigmaOn (fun g : DistRd d => g) (closedAnnulus (ρ₁ * Real.exp t) (ρ₂ * Real.exp t))) _).2 fun φ => ?_
  simp only [restrictTo_apply, addFun_apply]
  refine Measurable.add_const ?_ _
  exact (measurable_apply_fieldSigmaOn ((tsupport_testIncl_subset V φ).trans hV)).comp hdil

/-! ### The fine mark functional -/

/-- Locality data: a functional on `DistOn V` for every mark domain `V`. -/
abbrev LocData (d : ℕ) : Type :=
  ∀ V : {V : Set (Rd d) // IsMarkDomain V}, DistOn ⟨V.1, V.2.isOpen⟩ → (Rd d → Rd d → ℝ≥0∞)

open Classical in
/-- The unit mark read through locality functionals `F` from the field `g(e^t ·) + ψ` on the mark annuli. -/
def fineFun (F : LocData d) (t : ℝ) (ψ : C(Rd d, ℝ)) (g : DistRd d) : ℝ≥0∞ :=
  markRaw fun V => if hV : IsMarkDomain V then
    maskIn V (F ⟨V, hV⟩ (restrictTo ⟨V, hV.isOpen⟩ (addFun (distDilate t g) ψ))) else fun _ _ => ⊤

omit [NeZero d] in
theorem measurable_fineFun {F : LocData d} (hF : ∀ V, Measurable (F V)) (t : ℝ) (ψ : C(Rd d, ℝ)) :
    Measurable[fieldSigmaOn (fun g : DistRd d => g) (closedAnnulus (markRhoIn * Real.exp t) (markRhoOut * Real.exp t))]
      (fineFun F t ψ) := by
  refine @measurable_markRaw d (DistRd d)
    (fieldSigmaOn (fun g : DistRd d => g) (closedAnnulus (markRhoIn * Real.exp t) (markRhoOut * Real.exp t))) _
    fun V u v => ?_
  by_cases hV : IsMarkDomain V
  · simp only [hV, ↓reduceDIte, maskIn]
    split_ifs
    · exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp ((hF ⟨V, hV⟩).comp
        (measurable_restrictTo_dilate (V := ⟨V, hV.isOpen⟩) hV.subset_closedAnnulus t ψ)))
    · exact measurable_const
  · simp only [hV, ↓reduceDIte]; exact measurable_const


/-! ### The fine field -/

section FineField

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem fineCutoff_mul_pos (t : ℝ) : 0 < fineCutoff * Real.exp t := by unfold fineCutoff; positivity

/-- The dilated coarse field `G^c_t(e^t ·)` (cutoff `r₀ e^t`). -/
def coarseDil (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (ω : Ω) : C(Rd d, ℝ) :=
  (coarseField P W (fineCutoff * Real.exp t) ω).comp (affinePt (Real.exp t) 0)

omit [NeZero d] in
theorem measurable_coarseDil (hW : IsWhiteNoise P W) (t : ℝ) : Measurable (coarseDil P W t) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  exact (continuous_eval_const (affinePt (Real.exp t) 0 x)).measurable.comp
    (Field.measurable_coarseField hW (fineCutoff_mul_pos t))

/-- `G(e^t ·) = G^f_t(e^t ·) + G^c_t(e^t ·)` (every `ω`). -/
theorem distDilate_residual_eq (t : ℝ) (ω : Ω) :
    distDilate t (residual P W ω) =
      distDilate t (fineField P W (fineCutoff * Real.exp t) ω) + ofCont (coarseDil P W t ω) := by
  rw [Field.residual_eq_fineField_add (fineCutoff * Real.exp t) ω, Field.distDilate_add]
  congr 1
  exact affineComp_ofCont (Real.exp_pos t) 0 _

/-- The field of the fine mark: `h(θ_t) + weightCut − χP(w(t + ·)) − G^c_t(e^t ·)`. -/
def fineMarkField (P : Measure Ω) (W : WN d → Ω → ℝ) (a γ t : ℝ) (ω : Ω) : DistRd d :=
  addFun (resField a γ (shift2 t (wnPair P W a ω))) (-coarseDil P W t ω)

theorem addFun_fineMarkField (a γ t : ℝ) (ω : Ω) :
    addFun (fineMarkField P W a γ t ω) (coarseDil P W t ω) = resField a γ (shift2 t (wnPair P W a ω)) := by
  rw [fineMarkField, addFun_addFun, neg_add_cancel, addFun_zero]

/-- On the mark annuli the fine-mark field is `G^f_t(e^t ·) − Q log|·|`. -/
theorem restrictTo_fineMarkField (a γ t : ℝ) {ω : Ω} (hg : ofEnv2 (shift2 t (wnPair P W a ω)) ∈ goodSet d a)
    {V : Set (Rd d)} (hV : IsMarkDomain V) :
    restrictTo ⟨V, hV.isOpen⟩ (fineMarkField P W a γ t ω) =
      restrictTo ⟨V, hV.isOpen⟩ (addFun (distDilate t (fineField P W (fineCutoff * Real.exp t) ω)) (psiQ d (a + γ))) := by
  have h1 := restrictTo_resField a γ hg ⟨V, hV.isOpen⟩ (fun x hx => (hV.norm_bounds hx).1)
  have e2 : (shift2 t (wnPair P W a ω)).2 = distDilate t (residual P W ω) := rfl
  rw [fineMarkField, addFun, restrictTo_add, h1, ← restrictTo_add, e2, distDilate_residual_eq]
  congr 1
  rw [addFun, addFun, ofCont_neg]
  abel

end FineField

omit [NeZero d] in
theorem finite_markDomains : {V : Set (Rd d) | IsMarkDomain V}.Finite := by
  have h : {V : Set (Rd d) | IsMarkDomain V} ⊆
      ({annA d, annB1 d, annB2 d, annC1 d, annC2 d} : Set (Set (Rd d))) ∪ annE '' (coverF d : Set (Rd d)) := by
    intro V hV
    rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨f, hf, rfl⟩
  exact ((Set.toFinite _).union ((coverF d).finite_toSet.image _)).subset h

omit [NeZero d] in
instance : Countable {V : Set (Rd d) // IsMarkDomain V} :=
  (finite_markDomains (d := d)).countable.to_subtype


/-! ### Lemma B6.3 (a), split form -/

section Decomp

variable {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- `Z = e^{|ξ| C_R Ξ_0} 𝔐`, the majorant of the residual-normalized mark at scale `1`. -/
def resMajor (L : DistRd d → ContMetric d) (ξ a γ : ℝ) (p : Env2 d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal))) * unitMark L a γ p

theorem measurable_resMajor (hLm : Measurable L) (ξ a γ : ℝ) : Measurable (resMajor (d := d) L ξ a γ) := by
  have h1 : Measurable fun p : Env2 d => (markXi p.1 0).toReal := by
    have e : (fun p : Env2 d => (markXi p.1 0).toReal) = fun p => (Radial.xiE p.1 0).toReal := by
      funext p; rw [markXi_eq_xiE]
    rw [e]
    exact (Radial.measurable_xiE_uncurry.comp (measurable_fst.prodMk measurable_const)).ennreal_toReal
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul h1))).ennreal_ofReal.mul
    (measurable_unitMark hLm a γ)

theorem lintegral_resMajor_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    {r : ℝ} (hr : 1 ≤ r) : ∫⁻ p, resMajor L ξ a γ p ^ r ∂(envLaw2 d a) < ⊤ := by
  have hr0 : 0 ≤ r := by linarith
  set X : Env2 d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (|ξ| * (markRadialConst d * (markXi p.1 0).toReal)))
  have hXm : Measurable X := by
    have h1 : Measurable fun p : Env2 d => (markXi p.1 0).toReal := by
      have e : (fun p : Env2 d => (markXi p.1 0).toReal) = fun p => (Radial.xiE p.1 0).toReal := by
        funext p; rw [markXi_eq_xiE]
      rw [e]
      exact (Radial.measurable_xiE_uncurry.comp (measurable_fst.prodMk measurable_const)).ennreal_toReal
    exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul h1))).ennreal_ofReal
  have hUm : Measurable fun p => unitMark L a γ p := measurable_unitMark hL.measurable a γ
  have e : ∀ p, resMajor L ξ a γ p ^ r = X p ^ r * unitMark L a γ p ^ r := fun p =>
    ENNReal.mul_rpow_of_nonneg _ _ hr0
  simp_rw [e]
  refine (lintegral_mul_le_sqrt (hXm.pow_const r).aemeasurable (hUm.pow_const r).aemeasurable).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
  · have e2 : ∀ p, (X p ^ r) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * r * |ξ| * markRadialConst d) *
        (markXi p.1 0).toReal)) := fun p => by
      simp only [X]
      rw [ofReal_exp_rpow _ hr0, ofReal_exp_rpow _ (by norm_num)]
      congr 2; ring
    simp_rw [e2]
    exact (lintegral_exp_markXi_lt_top ha _).ne
  · simp_rw [← ENNReal.rpow_mul]
    exact (lintegral_unitMark_rpow_lt_top hd hξ hQ hL hD a γ (by nlinarith)).ne

/-- **Lemma B6.3 (a), split form** (the hypotheses of PB6's `residual_decoupling_rv`): for every `q ≥ 1` there is `C < ∞`
such that on every white noise `(P, W)` and at every scale `t` there is a fine mark `Y_t` with
`M^⊥(G(e^t ·)) ≤ e^{ξ sup_{A_t}|G^c_t|} Y_t` a.s., `Y_t` a.s. equal to a `fieldSigmaOn (G^f_t) A_t`-measurable variable,
and `E Y_t^q ≤ C` (`G^c_t, G^f_t` at cutoff `r₀e^t`, `A_t = {ρ₁e^t ≤ |x| ≤ ρ₂e^t}`). -/
theorem resMark_fine_decomp (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ t : ℝ, ∃ Y : Ω → ℝ≥0∞,
        (∃ Y' : Ω → ℝ≥0∞, Measurable[fieldSigmaOn (fineField P W (fineCutoff * Real.exp t))
          (closedAnnulus (markRhoIn * Real.exp t) (markRhoOut * Real.exp t))] Y' ∧ Y =ᵐ[P] Y') ∧
        (∀ᵐ ω ∂P, resMark hL hD a γ (distDilate t (residual P W ω)) ≤
          ENNReal.ofReal (Real.exp (ξ * supAbs (closedAnnulus (markRhoIn * Real.exp t) (markRhoOut * Real.exp t))
            (coarseField P W (fineCutoff * Real.exp t) ω))) * Y ω) ∧
        ∫⁻ ω, Y ω ^ q ∂P ≤ C := by
  have hq0 : 0 ≤ q := by linarith
  have h2q : 0 < 2 * q * ξ := by positivity
  have hρ : 0 < markRhoOut / fineCutoff := by
    have := shellR_pos 4; unfold markRhoOut fineCutoff; positivity
  set K₁ : ℝ≥0∞ := ∫⁻ p, resMajor L ξ a γ p ^ (2 * q) ∂(envLaw2 d a) with hK₁
  set K₂ : ℝ≥0∞ := ENNReal.ofReal (3 * Real.exp (Field.bandKappa d * (2 * q * ξ * (markRhoOut / fineCutoff)) +
    16 * Field.bandL d * (2 * q * ξ * (markRhoOut / fineCutoff)) ^ 2)) with hK₂
  have hK₁fin : K₁ ≠ ⊤ := (lintegral_resMajor_rpow_lt_top hd hξ hQ hL hD ha γ (by linarith)).ne
  refine ⟨K₂ ^ (1 / 2 : ℝ) * K₁ ^ (1 / 2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK₁fin), fun {Ω} _ {P} {W} hW t => ?_⟩
  have hP := hW.isProbabilityMeasure
  set b : ℝ := fineCutoff * Real.exp t with hb
  set A : Set (Rd d) := closedAnnulus (markRhoIn * Real.exp t) (markRhoOut * Real.exp t) with hA
  have hmp := measurePreserving_wnPair_shift hW a t
  have hRes : IsLGFPlusCont (fun ω => resField a γ (shift2 t (wnPair P W a ω))) P :=
    isLGFPlusCont_comp (isLGFPlusCont_resField a γ) hmp
  have hcm := measurable_coarseDil hW t
  have hΦ : IsLGFPlusCont (fineMarkField P W a γ t) P := hRes.addFun hcm.neg
  choose F hFm hF using fun V : {V : Set (Rd d) // IsMarkDomain V} => hL.locality hD P hΦ ⟨V.1, V.2.isOpen⟩
  have hFall := ae_all_iff.2 hF
  have hgood := hmp.quasiMeasurePreserving.ae (ae_goodSet2 (d := d) a)
  have hlen := hL.ae_isLength hD P hΦ
  have hlenR := hL.ae_isLength hD P hRes
  have hweyl := hL.ae_weylScale hD P hΦ hcm
  have hresEq := hmp.quasiMeasurePreserving.ae (ae_resMarkEnv_eq hL hD a γ)
  have hresLe := hmp.quasiMeasurePreserving.ae (ae_resMarkEnv_le hL hD a γ)
  -- the Weyl bound on the mark domains
  have hcb : ∀ ω, ∀ V : Set (Rd d), IsMarkDomain V → ∀ x ∈ V,
      |ξ * coarseDil P W t ω x| ≤ ξ * supAbs A (coarseField P W b ω) := by
    intro ω V hV x hx
    rw [abs_mul, abs_of_pos hξ]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    have hmem : affinePt (Real.exp t) 0 x ∈ A := by
      obtain ⟨h1, h2⟩ := hV.norm_bounds hx
      simp only [hA, Field.closedAnnulus, mem_ofPred_eq, affinePt_apply, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t)]
      constructor
      · have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le; unfold markRhoIn; linarith
      · have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos t).le; unfold markRhoOut; linarith
    show |coarseField P W b ω (affinePt (Real.exp t) 0 x)| ≤ _
    exact Field.abs_le_supAbs (Field.isCompact_closedAnnulus _ _) (coarseField P W b ω) hmem
  have hsup0 : ∀ ω, 0 ≤ ξ * supAbs A (coarseField P W b ω) := fun ω =>
    mul_nonneg hξ.le (Field.supAbs_nonneg _ _)
  -- the two-sided Weyl comparison
  have hcmp : ∀ᵐ ω ∂P,
      markOf (L (resField a γ (shift2 t (wnPair P W a ω)))) ≤
        ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) * markOf (L (fineMarkField P W a γ t ω)) ∧
      markOf (L (fineMarkField P W a γ t ω)) ≤
        ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) *
          markOf (L (resField a γ (shift2 t (wnPair P W a ω)))) := by
    filter_upwards [hweyl, hlen, hlenR] with ω hw hl hlR
    have hw' : ∀ x y, ENNReal.ofReal ((L (resField a γ (shift2 t (wnPair P W a ω)))).1 (x, y)) =
        weylScale ξ (coarseDil P W t ω) (L (fineMarkField P W a γ t ω)) x y := fun x y => by
      rw [hw x y, addFun_fineMarkField]
    exact markOf_le_of_weyl hlR hl hw' (hsup0 ω) (hcb ω)
  refine ⟨fun ω => markOf (L (fineMarkField P W a γ t ω)),
    ⟨fun ω => fineFun F t (psiQ d (a + γ)) (fineField P W b ω),
      Field.measurable_comp_fieldSigmaOn (measurable_fineFun hFm t _) _, ?_⟩, ?_, ?_⟩
  · -- `Y = Y'` a.s. (locality)
    filter_upwards [hFall, hgood, hlen] with ω hω hg hl
    rw [markOf_eq_markInt hl, markInt, fineFun]
    refine markRaw_congr fun V hV => ?_
    have hV' : IsMarkDomain V := hV
    simp only [hV', ↓reduceDIte]
    have h := internal_eq_maskIn (L (fineMarkField P W a γ t ω)) (U := V)
      (F := F ⟨V, hV'⟩ (restrictTo ⟨V, hV'.isOpen⟩ (fineMarkField P W a γ t ω)))
      (fun z hz w hw => hω ⟨V, hV'⟩ z hz w hw)
    rw [h, restrictTo_fineMarkField a γ t hg hV']
  · -- `M^⊥(G(e^t·)) ≤ e^{ξ sup |G^c|} Y`
    filter_upwards [hresEq, hcmp] with ω h1 h2
    have e : (shift2 t (wnPair P W a ω)).2 = distDilate t (residual P W ω) := rfl
    rw [← e, ← h1]
    exact h2.1
  · -- moments
    have hbound : ∀ᵐ ω ∂P, markOf (L (fineMarkField P W a γ t ω)) ≤
        ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) *
          resMajor L ξ a γ (shift2 t (wnPair P W a ω)) := by
      filter_upwards [hcmp, hresLe] with ω h2 h3
      exact h2.2.trans (mul_le_mul_right h3 _)
    have hE : Measurable fun ω => ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) :=
      (Real.measurable_exp.comp (measurable_const.mul ((Field.measurable_supAbs (Field.isCompact_closedAnnulus _ _)).comp
        (Field.measurable_coarseField hW (fineCutoff_mul_pos t))))).ennreal_ofReal
    have hZ : Measurable fun ω => resMajor L ξ a γ (shift2 t (wnPair P W a ω)) :=
      (measurable_resMajor hL.measurable ξ a γ).comp hmp.measurable
    calc ∫⁻ ω, markOf (L (fineMarkField P W a γ t ω)) ^ q ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) ^ q *
            resMajor L ξ a γ (shift2 t (wnPair P W a ω)) ^ q ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbound] with ω hω
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0]
          exact ENNReal.rpow_le_rpow hω hq0
      _ ≤ (∫⁻ ω, (ENNReal.ofReal (Real.exp (ξ * supAbs A (coarseField P W b ω))) ^ q) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, (resMajor L ξ a γ (shift2 t (wnPair P W a ω)) ^ q) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
          lintegral_mul_le_sqrt (hE.pow_const q).aemeasurable (hZ.pow_const q).aemeasurable
      _ ≤ K₂ ^ (1 / 2 : ℝ) * K₁ ^ (1 / 2 : ℝ) := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (le_of_eq ?_)
          · -- the coarse field: Gaussian sup bound of PB6 (B5.2)
            have hball : A ⊆ closedBall (0 : Rd d) (markRhoOut / fineCutoff * b) := by
              have e : markRhoOut / fineCutoff * b = markRhoOut * Real.exp t := by
                rw [hb]; unfold fineCutoff; field_simp
              rw [e]; exact Field.closedAnnulus_subset_closedBall _ _
            have hB := Field.lintegral_exp_supAbs_bandField_le (P := P) (W := W) hW measurableSet_Ici
              (fineCutoff_mul_pos t) subset_rfl hρ h2q
            refine le_trans (lintegral_mono fun ω => ?_) hB
            rw [ofReal_exp_rpow _ hq0, ofReal_exp_rpow _ (by norm_num)]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hmono := Field.supAbs_mono (isCompact_closedBall _ _) hball (coarseField P W b ω)
            rw [Field.bandField_eq_coarseField]
            have : 0 ≤ 2 * q * ξ := h2q.le
            calc 2 * (q * (ξ * supAbs A (coarseField P W b ω))) = 2 * q * ξ * supAbs A (coarseField P W b ω) := by ring
              _ ≤ 2 * q * ξ * supAbs (closedBall 0 (markRhoOut / fineCutoff * b)) (coarseField P W b ω) :=
                mul_le_mul_of_nonneg_left hmono this
          · simp_rw [← ENNReal.rpow_mul]
            rw [hK₁, ← hmp.lintegral_comp ((measurable_resMajor hL.measurable ξ a γ).pow_const _)]
            simp_rw [mul_comm q 2]

end Decomp

end ConformalDimension.Marks
