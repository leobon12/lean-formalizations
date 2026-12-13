import CriticalCase.CD.Rooting.RootedField
import CriticalCase.CD.Rooting.RootedTransfer
import CriticalCase.CD.Rooting.RootedTopology
import CriticalCase.CD.Relax.Prop11
import CriticalCase.CD.Radial.Lemma71Plug
import ConformalDimension.Rooting.RootLocality
import ConformalDimension.Rooting.SingularWeylIdent
import LBMHigherDim.DMS.RealWiener

/-!
# The local Weyl model at the rooted field (PLAN-CD-ENDGAME step RLW)

Source: CD l. 1176–1180 (the rooted metric is the Weyl scaling off the root); plan `planning/PLAN-CD-ENDGAME.md` step RLW
(ruling CR28), normative statement `planning/drafts/PLAN-CD-ENDGAME/Probe.lean` (`-- STEP RLW`); CDL template
`ConformalDimension/Rooting/RootIdentification.lean` (`ae_ae_rooted_isLocalWeylModel`). Report:
`planning/reports/P-CD-E-RLW.md`.

* **Linear growth of the shift path** (`rlw_ae_rootPath_linGrowth`): for every root `x`, `P ⊗ Q_L`-a.s.
  `|ζ_s| ≤ C(1 + |s|)`, `ζ = rootPath P W x q`. The band path at `x` has the Wiener law (`map_pathE`) and is sublinear
  (`ae_tendsto_div_realWiener`); the inward path is `Q_L`-a.s. of linear growth because `Q_L ≪ P_*^-` (R3d,
  `lemma71_crit`) and the explicit past path `B − (2/ξ) log(1 ∨ (1 + q A))` of (7.4) has linear growth whenever `B`
  is sublinear (`rlw_linGrowth_critPast`). Hence `ψ_ζ` is locally integrable a.s. (`rlw_locallyIntegrable_rootFieldDens`)
  and the rooted field `h̄ + distOfFun ψ_ζ` is not the junk value of `distOfFun`.
* **The cut-off density** `rlwCutDens P W n x q = χ_n(· − x) ψ_ζ ∈ C(ℝ^d, ℝ)` (`χ_n = 0` near `0`, `= 1` off
  `B(0, 1/(n+1))`), jointly measurable in `(x, q)` (`rlw_measurable_cutDens`, through the parametric integral
  `rlw_rootFieldDens_eq_integral`).
* **One locality version** (`rlw_exists_locality`) for the normalized LGF law AND the perturbed fields
  `h(q.1) + Ψ(x, q)` (perturbation correlated with the field: the mixture is taken on
  `(ℝ^d ⊕ Unit) × ((Ω × C(ℝ≥0, ℝ)) × 𝒟')`, the field being `h(q.1) + Ψ(x, q)` on `inl x` and the canonical LGF on `inr`).
* **Headline** `ae_ae_rootedField_isLocalWeylModel_of` (early start, rule D-6): the RLW statement verbatim, under TR's
  probe statement `RootedTransferStatement`. TR itself has landed only conditionally on FS (`ae_ae_rooted_of_ae_of`,
  `RootedTransfer.lean`), so `ae_ae_rootedField_isLocalWeylModel_of_fieldRooting` gives RLW under FS's probe statement
  `FieldRootingStatement` alone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ}

/-! ## 1. Linear growth of the shift path -/

/-- A continuous path on `ℝ≥0` with `w_t / t → 0` has linear growth. -/
theorem rlw_linGrowth_of_tendsto {w : C(ℝ≥0, ℝ)}
    (hw : Tendsto (fun t : ℝ => w t.toNNReal / t) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, |w s| ≤ C * (1 + s) := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hw) 1 one_pos
  set T' : ℝ := max T 1 with hT'
  have hT'0 : (0 : ℝ) ≤ T' := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T'.toNNReal)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun s => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  by_cases hs : (s : ℝ) ≤ T'
  · have h1 := hM s ⟨(zero_le : (0 : ℝ≥0) ≤ s), (Real.le_toNNReal_iff_coe_le hT'0).2 hs⟩
    rw [Real.norm_eq_abs] at h1
    nlinarith [le_max_left M 1]
  · push Not at hs
    have hsT : T ≤ (s : ℝ) := le_trans (le_max_left _ _) hs.le
    have hspos : (0 : ℝ) < s := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hs.le)
    have h1 := hT s hsT
    rw [Real.dist_eq, sub_zero, Real.toNNReal_coe, abs_div, abs_of_pos hspos, div_lt_one hspos] at h1
    nlinarith

/-- **The band path at a fixed point has linear growth**, `P`-a.s. (Wiener law `map_pathE`, sublinearity
`ae_tendsto_div_realWiener`). -/
theorem rlw_ae_bandField_linGrowth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (x : Rd d) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, |ConformalDimension.Chaos.bandField P W s x ω| ≤ C * (1 + s) := by
  have hm : Measurable fun ω => CriticalCase.Chaos.Rooting.pathE x (CriticalCase.Chaos.Rooting.bandE P W ω) :=
    ContinuousMap.measurable_iff_eval.2 fun u => MinkowskiContent.Field.measurable_bandField (u : ℝ) x
  have h := ae_of_ae_map hm.aemeasurable
    (by rw [CriticalCase.Chaos.Rooting.map_pathE hW x]; exact LBMHigherDim.DMS.ae_tendsto_div_realWiener)
  filter_upwards [h] with ω hω
  exact rlw_linGrowth_of_tendsto hω

/-- The past path `X = B − (2/ξ) log(1 ∨ (1 + q A))` of (7.4) has linear growth when `B` has. -/
theorem rlw_linGrowth_critPast {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) {B : C(ℝ≥0, ℝ)} {C : ℝ} (hC0 : 0 ≤ C)
    (hB : ∀ s : ℝ≥0, |B s| ≤ C * (1 + s)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s : ℝ≥0, |CriticalCase.CD.Radial.critPast ξ q B s| ≤ C' * (1 + s) := by
  refine ⟨C + 2 / ξ * (|q| + 1 + ξ * C), by positivity, fun s => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := s.2
  set A : ℝ := fwdA ξ B s with hA
  have hAle : |A| ≤ Real.exp (ξ * (C * (1 + s))) * s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (s : ℝ))
      (C := Real.exp (ξ * (C * (1 + s)))) (f := fun u : ℝ => Real.exp (ξ * B u.toNNReal)) (fun u hu => by
        rw [uIoc_of_le hs0] at hu
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)
        have hu0 : (0 : ℝ) ≤ u := hu.1.le
        have h1 := hB u.toNNReal
        rw [Real.coe_toNNReal u hu0] at h1
        calc B u.toNNReal ≤ |B u.toNNReal| := le_abs_self _
          _ ≤ C * (1 + u) := h1
          _ ≤ C * (1 + s) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hC0)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at h
    exact h
  set Y : ℝ := max 1 (1 + q * A) with hY
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hYle : Y ≤ (1 + |q|) * ((1 + s) * Real.exp (ξ * (C * (1 + s)))) := by
    have he1 : 1 ≤ Real.exp (ξ * (C * (1 + s))) := Real.one_le_exp (by positivity)
    have hqA : q * A ≤ |q| * |A| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |q| * |A| ≤ |q| * (Real.exp (ξ * (C * (1 + s))) * s) :=
      mul_le_mul_of_nonneg_left hAle (abs_nonneg q)
    have hE1 : 1 ≤ (1 + (s : ℝ)) * Real.exp (ξ * (C * (1 + s))) :=
      one_le_mul_of_one_le_of_one_le (by linarith) he1
    have hq1 : (1 : ℝ) ≤ 1 + |q| := by linarith [abs_nonneg q]
    refine max_le (one_le_mul_of_one_le_of_one_le hq1 hE1) ?_
    have h3 : |q| * (Real.exp (ξ * (C * (1 + s))) * s) ≤
        |q| * ((1 + s) * Real.exp (ξ * (C * (1 + s)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
      nlinarith [Real.exp_pos (ξ * (C * (1 + s)))]
    nlinarith
  have hlogle : Real.log Y ≤ |q| + 1 * s + ξ * (C * (1 + s)) := by
    have hpos : 0 < (1 + |q|) * ((1 + s) * Real.exp (ξ * (C * (1 + s)))) := by positivity
    calc Real.log Y ≤ Real.log ((1 + |q|) * ((1 + s) * Real.exp (ξ * (C * (1 + s))))) :=
          Real.log_le_log (by linarith) hYle
      _ = Real.log (1 + |q|) + (Real.log (1 + s) + ξ * (C * (1 + s))) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_exp]
      _ ≤ |q| + 1 * s + ξ * (C * (1 + s)) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |q|)
          have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + s)
          linarith
  have hX : CriticalCase.CD.Radial.critPast ξ q B s = B s - 2 / ξ * Real.log Y := rfl
  rw [hX]
  have hBs := hB s
  have h2ξ : 0 ≤ 2 / ξ := by positivity
  have hL1 : 2 / ξ * Real.log Y ≤ 2 / ξ * (|q| + 1 * s + ξ * (C * (1 + s))) :=
    mul_le_mul_of_nonneg_left hlogle h2ξ
  have hL0 : 0 ≤ 2 / ξ * Real.log Y := mul_nonneg h2ξ hlog0
  have hfin : 2 / ξ * (|q| + 1 * s + ξ * (C * (1 + s))) ≤ 2 / ξ * (|q| + 1 + ξ * C) * (1 + s) := by
    have : |q| + 1 * s + ξ * (C * (1 + s)) ≤ (|q| + 1 + ξ * C) * (1 + s) := by
      nlinarith [abs_nonneg q, mul_nonneg hξ.le hC0]
    calc 2 / ξ * (|q| + 1 * s + ξ * (C * (1 + s))) ≤ 2 / ξ * ((|q| + 1 + ξ * C) * (1 + s)) :=
          mul_le_mul_of_nonneg_left this h2ξ
      _ = 2 / ξ * (|q| + 1 + ξ * C) * (1 + s) := by ring
  calc |B s - 2 / ξ * Real.log Y| ≤ |B s| + |2 / ξ * Real.log Y| := abs_sub _ _
    _ ≤ C * (1 + s) + 2 / ξ * (|q| + 1 + ξ * C) * (1 + s) := by
        rw [abs_of_nonneg hL0]; linarith
    _ = (C + 2 / ξ * (|q| + 1 + ξ * C)) * (1 + s) := by ring

/-- The set of paths of linear growth is measurable (a countable union of closed sets). -/
theorem rlw_measurableSet_linGrowth :
    MeasurableSet {X : C(ℝ≥0, ℝ) | ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, |X s| ≤ C * (1 + s)} := by
  have e : {X : C(ℝ≥0, ℝ) | ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, |X s| ≤ C * (1 + s)} =
      ⋃ n : ℕ, {X : C(ℝ≥0, ℝ) | ∀ s : ℝ≥0, |X s| ≤ n * (1 + s)} := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨C, -, hC⟩
      refine ⟨⌈C⌉₊, fun s => (hC s).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
    · rintro ⟨n, hn⟩
      exact ⟨n, Nat.cast_nonneg n, hn⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_le (continuous_abs.comp (continuous_eval_const s)) continuous_const

/-- **The inward path of `Q_L` has linear growth**, `Q_L`-a.s. (`Q_L ≪ P_*^-` by R3d, and (7.4)). -/
theorem rlw_ae_isQL_linGrowth {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    ∀ᵐ X ∂Q, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, |X s| ≤ C * (1 + s) := by
  obtain ⟨c, -, N, -, -, -, -, -, -, hQL⟩ :=
    CriticalCase.CD.Radial.lemma71_crit (d := 2) (μG := Measure.dirac (0 : DistRd 2)) one_pos
  have hQeq := (hQL L hL Q hQ).1
  have hac : Q ≪ CriticalCase.CD.Radial.critPastLaw 1 := by
    rw [hQeq]; exact withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  set f : ℝ × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun p => CriticalCase.CD.Radial.critPast 1 p.1 p.2 with hf
  have hfm : Measurable f := CriticalCase.CD.Radial.measurable_critPast 1
  have := CriticalCase.CD.Radial.isProbabilityMeasure_qLaw (one_pos : (0 : ℝ) < 1)
  show ∀ᵐ X ∂(((CriticalCase.CD.Radial.qLaw 1).prod BouRabeeGwynne.realWienerLaw).map f), _
  rw [ae_map_iff hfm.aemeasurable rlw_measurableSet_linGrowth]
  have hW := CriticalCase.CD.Rooting.ae_prod_of_ae_snd (μ := CriticalCase.CD.Radial.qLaw 1)
    LBMHigherDim.DMS.ae_tendsto_div_realWiener
  filter_upwards [hW] with p hp
  obtain ⟨C, hC0, hC⟩ := rlw_linGrowth_of_tendsto hp
  exact rlw_linGrowth_critPast one_pos p.1 hC0 hC

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω]

omit [NeZero d] in
/-- The shift path is continuous, for every `q`. -/
theorem rlw_continuous_rootPath (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    Continuous (rootPath P W x q) := by
  unfold rootPath
  exact ((continuous_const.mul continuous_id).add (q.2.continuous.comp continuous_real_toNNReal)).sub
    ((MinkowskiContent.Field.continuous_bandField q.1).comp (continuous_id.prodMk continuous_const))

omit [NeZero d] in
/-- **The shift path has linear growth**, `P ⊗ Q_L`-a.s., for every root. -/
theorem rlw_ae_rootPath_linGrowth {P : Measure Ω} [IsProbabilityMeasure P] {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    (x : Rd d) :
    ∀ᵐ q ∂(P.prod Q), ∃ C : ℝ, ∀ s, |rootPath P W x q s| ≤ C * (1 + |s|) := by
  have := hQ.1
  filter_upwards [CriticalCase.CD.Rooting.ae_prod_of_ae_fst (ν := Q) (rlw_ae_bandField_linGrowth hW x),
    CriticalCase.CD.Rooting.ae_prod_of_ae_snd (μ := P) (rlw_ae_isQL_linGrowth hL hQ)] with q h1 h2
  obtain ⟨C₁, hC₁0, hC₁⟩ := h1
  obtain ⟨C₂, hC₂0, hC₂⟩ := h2
  have hγ : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
  refine ⟨Real.sqrt (2 * d) + C₁ + C₂, fun s => ?_⟩
  unfold rootPath
  rcases le_or_gt s 0 with hs | hs
  · have hs0 : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs
    rw [hs0, ConformalDimension.Chaos.bandField_of_nonpos hs, sub_zero]
    have h2 := hC₂ 0
    simp only [NNReal.coe_zero, add_zero, mul_one] at h2
    have habs : |s| = -s := abs_of_nonpos hs
    calc |Real.sqrt (2 * d) * s + q.2 0| ≤ |Real.sqrt (2 * d) * s| + |q.2 0| := abs_add_le _ _
      _ ≤ Real.sqrt (2 * d) * |s| + C₂ := by rw [abs_mul, abs_of_nonneg hγ]; linarith
      _ ≤ (Real.sqrt (2 * d) + C₁ + C₂) * (1 + |s|) := by nlinarith [abs_nonneg s]
  · have hcoe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
    have h1 := hC₁ s.toNNReal
    have h2 := hC₂ s.toNNReal
    rw [hcoe] at h1 h2
    have habs : |s| = s := abs_of_pos hs
    calc |Real.sqrt (2 * d) * s + q.2 s.toNNReal - ConformalDimension.Chaos.bandField P W s x q.1|
        ≤ |Real.sqrt (2 * d) * s| + |q.2 s.toNNReal| + |ConformalDimension.Chaos.bandField P W s x q.1| :=
          by
            have h3 := abs_sub (Real.sqrt (2 * d) * s + q.2 s.toNNReal)
              (ConformalDimension.Chaos.bandField P W s x q.1)
            have h4 := abs_add_le (Real.sqrt (2 * d) * s) (q.2 s.toNNReal)
            linarith
      _ ≤ Real.sqrt (2 * d) * s + C₂ * (1 + s) + C₁ * (1 + s) := by
          rw [abs_mul, abs_of_nonneg hγ, habs]; linarith
      _ ≤ (Real.sqrt (2 * d) + C₁ + C₂) * (1 + |s|) := by rw [habs]; nlinarith

omit [NeZero d] in
/-- `ψ_ζ` is continuous off the root for every continuous `ζ` (no growth or boundary condition needed). -/
theorem rlw_continuousOn_rootFieldDens (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    ContinuousOn (rootFieldDens x ζ) {y | y ≠ x} := by
  by_cases hB : IntegrableOn (fun s => sphD x s * ζ s) (Ioi 0)
  · rw [show rootFieldDens x ζ = fun y => cX x ζ - psiA x ζ y from
      funext (rootFieldDens_eq_of_integrableOn x hζ hB)]
    exact continuousOn_const.sub (continuousOn_psiA x hζ)
  · rw [show rootFieldDens x ζ = fun _ => 0 from funext (rootFieldDens_eq_zero_of_not_integrableOn x hζ hB)]
    exact continuousOn_const

/-- `ψ_ζ` is locally integrable for a continuous `ζ` of linear growth (`d ≥ 2`). -/
theorem rlw_locallyIntegrable_rootFieldDens (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) : LocallyIntegrable (rootFieldDens x ζ) := by
  rw [show rootFieldDens x ζ = fun y => cX x ζ - psiA x ζ y from
    funext (rootFieldDens_eq_of_integrableOn x hζ (integrableOn_sphD_mul hd x hζ hζg))]
  exact (locallyIntegrable_const _).sub (integrable_psiA x hζ hζg).locallyIntegrable


/-! ## 2. The cut-off rooted density and its joint measurability -/

omit [NeZero d] in
/-- `ψ_ζ` as a parametric integral (`∂²_s cTY = kDer − sphD` for `s > 0`, `deriv_deriv_cTY`). -/
theorem rlw_rootFieldDens_eq_integral (x : Rd d) (ζ : ℝ → ℝ) (y : Rd d) :
    rootFieldDens x ζ y = -∫ s in Ioi (0 : ℝ), (kDer (y - x) s - sphD x s) * ζ s := by
  unfold rootFieldDens
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [deriv_deriv_cTY (mem_Ioi.1 hs)]

omit [NeZero d] in
theorem rlw_measurable_sphD : Measurable fun p : Rd d × ℝ => sphD p.1 p.2 := by
  have hc : Continuous fun r : (Rd d × ℝ) × Rd d => kDer (r.2 - r.1.1) r.1.2 :=
    continuous_kDer.comp ((continuous_snd.sub (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))
  exact (hc.measurable.stronglyMeasurable.integral_prod_right'
    (ν := HigherDimLQGMetric.unitSphereProb d)).measurable

omit [NeZero d] in
/-- The shift path is jointly measurable in `((x, q), s)`. -/
theorem rlw_measurable_rootPath (P : Measure Ω) (W : WN d → Ω → ℝ) :
    Measurable fun r : (Rd d × (Ω × C(ℝ≥0, ℝ))) × ℝ => rootPath P W r.1.1 r.1.2 r.2 := by
  have hB : Measurable fun r : (ℝ × Rd d) × Ω => ConformalDimension.Chaos.bandField P W r.1.1 r.1.2 r.2 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (p : ℝ × Rd d) (ω : Ω) => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
      (fun ω => MinkowskiContent.Field.continuous_bandField ω)
      (fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2)
  have hE : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  unfold rootPath
  refine ((measurable_const.mul measurable_snd).add ?_).sub ?_
  · exact hE.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  · exact hB.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))

omit [NeZero d] in
/-- `ψ_ζ(y)`, `ζ = rootPath P W x q`, is jointly measurable in `(x, q)`. -/
theorem rlw_measurable_rootFieldDens (P : Measure Ω) (W : WN d → Ω → ℝ) (y : Rd d) :
    Measurable fun p : Rd d × (Ω × C(ℝ≥0, ℝ)) => rootFieldDens p.1 (rootPath P W p.1 p.2) y := by
  simp only [rlw_rootFieldDens_eq_integral]
  refine Measurable.neg ?_
  have hf : Measurable fun r : (Rd d × (Ω × C(ℝ≥0, ℝ))) × ℝ =>
      (kDer (y - r.1.1) r.2 - sphD r.1.1 r.2) * rootPath P W r.1.1 r.1.2 r.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (rlw_measurable_rootPath P W)
    · exact continuous_kDer.measurable.comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    · exact rlw_measurable_sphD.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

omit [NeZero d] in
/-- The cut-off `χ_n(w) = 1 ∧ (0 ∨ (2(n+1)|w| − 1))`: `0` on `B(0, 1/(2(n+1)))`, `1` off `B(0, 1/(n+1))`. -/
def rlwCut (n : ℕ) (w : Rd d) : ℝ := min 1 (max 0 (2 * ((n : ℝ) + 1) * ‖w‖ - 1))

omit [NeZero d] in
theorem continuous_rlwCut (n : ℕ) : Continuous (rlwCut (d := d) n) := by
  unfold rlwCut
  exact continuous_const.min (continuous_const.max ((continuous_const.mul continuous_norm).sub continuous_const))

omit [NeZero d] in
theorem rlwCut_eq_one {n : ℕ} {w : Rd d} (hw : 1 / ((n : ℝ) + 1) ≤ ‖w‖) : rlwCut n w = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ ((n : ℝ) + 1) * ‖w‖ := by rwa [div_le_iff₀ hn, mul_comm] at hw
  unfold rlwCut
  exact min_eq_left (le_max_of_le_right (by nlinarith))

omit [NeZero d] in
theorem rlwCut_eq_zero {n : ℕ} {w : Rd d} (hw : ‖w‖ < 1 / (2 * ((n : ℝ) + 1))) : rlwCut n w = 0 := by
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h1 : 2 * ((n : ℝ) + 1) * ‖w‖ < 1 := by rwa [lt_div_iff₀ hn, mul_comm] at hw
  unfold rlwCut
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

omit [NeZero d] in
/-- `χ_n(· − x) ψ_ζ` is continuous on all of `ℝ^d` (it vanishes near the root). -/
theorem rlw_continuous_cut_mul (n : ℕ) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    Continuous fun y => rlwCut n (y - x) * rootFieldDens x ζ y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = x
  · rw [hy]
    have hr : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    show (0 : ℝ) = rlwCut n (z - x) * rootFieldDens x ζ z
    rw [rlwCut_eq_zero (by rw [← dist_eq_norm]; exact hz), zero_mul]
  · exact (((continuous_rlwCut n).comp (continuous_id.sub continuous_const)).continuousAt).mul
      ((rlw_continuousOn_rootFieldDens x hζ).continuousAt (isOpen_ne.mem_nhds hy))

omit [NeZero d] in
/-- **The cut-off rooted density** `χ_n(· − x) ψ_ζ`, `ζ = rootPath P W x q`, as a continuous function. -/
def rlwCutDens (P : Measure Ω) (W : WN d → Ω → ℝ) (n : ℕ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) : C(Rd d, ℝ) :=
  ⟨fun y => rlwCut n (y - x) * rootFieldDens x (rootPath P W x q) y,
    rlw_continuous_cut_mul n x (rlw_continuous_rootPath P W x q)⟩

omit [NeZero d] in
theorem rlwCutDens_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (n : ℕ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ))
    (y : Rd d) : rlwCutDens P W n x q y = rlwCut n (y - x) * rootFieldDens x (rootPath P W x q) y := rfl

omit [NeZero d] in
/-- **Joint measurability of the cut-off rooted density** in `(x, q)`. -/
theorem rlw_measurable_cutDens (P : Measure Ω) (W : WN d → Ω → ℝ) (n : ℕ) :
    Measurable fun p : Rd d × (Ω × C(ℝ≥0, ℝ)) => rlwCutDens P W n p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun y => ?_
  simp only [rlwCutDens_apply]
  exact ((continuous_rlwCut n).measurable.comp (measurable_const.sub measurable_fst)).mul
    (rlw_measurable_rootFieldDens P W y)

omit [NeZero d] in
/-- Away from the root the cut-off density is `ψ_ζ`. -/
theorem rlwCutDens_eq {P : Measure Ω} {W : WN d → Ω → ℝ} {n : ℕ} {x u : Rd d} (q : Ω × C(ℝ≥0, ℝ))
    (hu : 1 / ((n : ℝ) + 1) ≤ ‖x - u‖) : rlwCutDens P W n x q u = rootFieldDens x (rootPath P W x q) u := by
  rw [rlwCutDens_apply, rlwCut_eq_one (by rwa [norm_sub_rev]), one_mul]

omit [NeZero d] in
/-- On an open `U` on which a continuous `ψ'` equals a locally integrable `ψ`, `(g + ψ)|_U = (g + ψ')|_U`. -/
theorem rlw_restrictTo_add_distOfFun (U : TopologicalSpace.Opens (Rd d)) (g : DistRd d) {ψ : Rd d → ℝ}
    (hψ : LocallyIntegrable ψ) {ψ' : C(Rd d, ℝ)} (h : ∀ u ∈ U, ψ' u = ψ u) :
    restrictTo U (g + GMCTilings.distOfFun ψ) = restrictTo U (addFun g ψ') := by
  ext φ
  simp only [restrictTo_apply, add_apply, addFun_apply, GMCTilings.distOfFun_apply hψ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ U
  · simp only [h y hy]
  · have h0 : (testIncl U φ) y = 0 := by
      rw [testIncl_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
    simp only [h0, zero_mul]

/-! ## 3. One locality version for the normalized LGF and the correlated perturbed fields -/

omit [NeZero d] in
/-- **One locality version** `F` (open `U`) serving both the normalized LGF law and, for Lebesgue-a.e. root
`x ∈ B(0, k+1)`, the perturbed fields `h(q.1) + Ψ(x, q)` under `P ⊗ Q`, where the perturbation `Ψ` may depend on
`q` jointly with the field (it is only required to be jointly measurable). Locality (II) applied on
`(ℝ^d ⊕ Unit) × ((Ω × C(ℝ≥0, ℝ)) × 𝒟'(ℝ^d))` to the field equal to `h(q.1) + Ψ(x, q)` on `inl x` and to the canonical
LGF on `inr ()`; both components have the normalized LGF law, so the field is an LGF plus a continuous function. -/
theorem rlw_exists_locality (hd : 2 ≤ d) {ξ Q₀ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q₀ D) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure Q] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    (U : TopologicalSpace.Opens (Rd d)) (Ψ : Rd d → Ω × C(ℝ≥0, ℝ) → C(Rd d, ℝ))
    (hΨ : Measurable fun p : Rd d × (Ω × C(ℝ≥0, ℝ)) => Ψ p.1 p.2) (k : ℕ) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ U, ∀ w ∈ U, (D g).internal U z w = F (restrictTo U g) z w) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Rd d) (k + 1))), ∀ᵐ q ∂(P.prod Q),
        ∀ z ∈ U, ∀ w ∈ U, (D (addFun (h q.1) (Ψ x q))).internal U z w =
          F (restrictTo U (addFun (h q.1) (Ψ x q))) z w := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have : IsProbabilityMeasure ((P.prod Q).prod (normLGFLaw d)) := inferInstance
  have : IsProbabilityMeasure
      ((ConformalDimension.Rooting.cutMix d k).prod ((P.prod Q).prod (normLGFLaw d))) := inferInstance
  set e := MeasurableEquiv.sumProdDistrib (Rd d) Unit ((Ω × C(ℝ≥0, ℝ)) × DistRd d) with he
  set base : (Rd d ⊕ Unit) × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) → DistRd d :=
    fun p => Sum.elim (fun r : Rd d × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) => h r.2.1.1)
      (fun r : Unit × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) => r.2.2) (e p) with hbase
  set pert : (Rd d ⊕ Unit) × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) → C(Rd d, ℝ) :=
    fun p => Sum.elim (fun r : Rd d × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) => Ψ r.1 r.2.1)
      (fun _ : Unit × ((Ω × C(ℝ≥0, ℝ)) × DistRd d) => (0 : C(Rd d, ℝ))) (e p) with hpert
  have hbm : Measurable base :=
    (Measurable.sumElim (hh.1.measurable.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)).comp e.measurable
  have hpm : Measurable pert :=
    (Measurable.sumElim (hΨ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      measurable_const).comp e.measurable
  have hbl : ∀ x r, base (Sum.inl x, r) = h r.1.1 := fun _ _ => rfl
  have hbr : ∀ u r, base (Sum.inr u, r) = r.2 := fun _ _ => rfl
  have hpl : ∀ x r, pert (Sum.inl x, r) = Ψ x r.1 := fun _ _ => rfl
  have hpr : ∀ u r, pert (Sum.inr u, r) = 0 := fun _ _ => rfl
  have hmap : ((ConformalDimension.Rooting.cutMix d k).prod ((P.prod Q).prod (normLGFLaw d))).map base =
      normLGFLaw d := by
    ext A hA
    rw [Measure.map_apply hbm hA, Measure.prod_apply (hbm hA)]
    have hsl : ∀ θ, ((P.prod Q).prod (normLGFLaw d)) (Prod.mk θ ⁻¹' (base ⁻¹' A)) = normLGFLaw d A := by
      rintro (x | u)
      · have e1 : Prod.mk (Sum.inl x) ⁻¹' (base ⁻¹' A) = ((h ⁻¹' A) ×ˢ (univ : Set C(ℝ≥0, ℝ))) ×ˢ (univ : Set (DistRd d)) := by
          ext r; simp only [mem_preimage, hbl, mem_prod, mem_univ, and_true]
        rw [e1, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one,
          ← Measure.map_apply hh.1.measurable hA, hh.map_eq_normLGFLaw hd]
      · have e1 : Prod.mk (Sum.inr u) ⁻¹' (base ⁻¹' A) = (univ : Set (Ω × C(ℝ≥0, ℝ))) ×ˢ A := by
          ext r; simp only [mem_preimage, hbr, mem_prod, mem_univ, true_and]
        rw [e1, Measure.prod_prod, measure_univ, one_mul]
    simp only [hsl, lintegral_const, measure_univ, mul_one]
  have hLGF : IsWholeSpaceLGF base ((ConformalDimension.Rooting.cutMix d k).prod ((P.prod Q).prod (normLGFLaw d))) :=
    (normLGFLaw_spec d hd).2.1.1.comp_of_map_eq hbm hmap
  obtain ⟨F, hFm, hF⟩ := hD.locality _ _ (hLGF.isLGFPlusCont.addFun hpm) U
  have hF' := Measure.ae_ae_of_ae_prod hF
  have : (ae (P.prod Q)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have : (ae (normLGFLaw d)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  refine ⟨F, hFm, ?_, ?_⟩
  · have h2 := (ae_add_measure_iff.1 hF').2
    rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)] at h2
    have h3 : ∀ᵐ r ∂((P.prod Q).prod (normLGFLaw d)), ∀ z ∈ U, ∀ w ∈ U,
        (D (addFun (base (Sum.inr (), r)) (pert (Sum.inr (), r)))).internal U z w =
          F (restrictTo U (addFun (base (Sum.inr (), r)) (pert (Sum.inr (), r)))) z w := by
      by_contra hcon
      have hmem : (Sum.inr () : Rd d ⊕ Unit) ∈ {θ : Rd d ⊕ Unit | ¬ ∀ᵐ r ∂((P.prod Q).prod (normLGFLaw d)),
          ∀ z ∈ U, ∀ w ∈ U, (D (addFun (base (θ, r)) (pert (θ, r)))).internal U z w =
            F (restrictTo U (addFun (base (θ, r)) (pert (θ, r)))) z w} := hcon
      exact one_ne_zero ((Measure.dirac_apply_of_mem hmem).symm.trans (ae_iff.1 h2))
    simp only [hbr, hpr, addFun_zero] at h3
    obtain ⟨_, hg⟩ := (Measure.ae_ae_of_ae_prod h3).exists
    exact hg
  · have h1 := (ae_add_measure_iff.1 hF').1
    rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)] at h1
    have h1' := ae_of_ae_map measurable_inl.aemeasurable h1
    rw [Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 (ConformalDimension.Rooting.cutMix_ball_ne_top k))] at h1'
    filter_upwards [h1'] with x hx
    simp only [hbl, hpl] at hx
    filter_upwards [Measure.ae_ae_of_ae_prod hx] with q hq
    obtain ⟨_, hg⟩ := hq.exists
    exact hg


/-! ## 4. Step RLW -/

/-- TR's probe statement (`ae_ae_rooted_of_ae`, `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`, `-- STEP TR`) copied
verbatim as a proposition, the probe's section variables `{d} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P} {W}` bound in
front. Early-start hypothesis (rule D-6); plug once TR lands:
`by intro d _ Ω _ P W _ hd hW L hL Q hQ E hE hEP; exact ae_ae_rooted_of_ae hd hW hL hQ hE hEP`. -/
def RootedTransferStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (_hd : 2 ≤ d) (_hW : IsWhiteNoise P W)
    {L : ℝ} (_hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (_hQ : CriticalCase.Prob.IsQL L Q)
    {E : Rd d → (ℝ × Rd d → ℝ) → DistRd d → Prop}
    (_hE : MeasurableSet {p : Rd d × (ℝ × Rd d → ℝ) × DistRd d | E p.1 p.2.1 p.2.2})
    (_hEP : ∀ᵐ ω ∂P, ∀ x, E x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
      (ConformalDimension.Chaos.hbar P W ω)),
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), E x (rootedBand P W x q) (rootedField P W x q)

section Main

variable {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- **Step RLW** (CD l. 1176–1180), early-start form under TR (`RootedTransferStatement`). For Lebesgue-a.e. root `x`,
`P ⊗ Q_L`-almost surely, the metric of the rooted field `h̄ + ψ_ζ` is a proper length metric and, away from `x`, is
locally the Weyl scaling of `D(h̄)` by `e^{ξ ψ_ζ}` (`IsLocalWeylModel`). Statement otherwise verbatim from the probe
(`-- STEP RLW`). -/
theorem ae_ae_rootedField_isLocalWeylModel_of (hTR : RootedTransferStatement) [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
      (D (rootedField P W x q)).IsLength ∧ ProperSpace (D (rootedField P W x q)).Space ∧
      ConformalDimension.Rooting.IsLocalWeylModel ξ
        (CriticalCase.CD.Rooting.rootFieldDens x (rootPath P W x q)) x
        (D (ConformalDimension.Chaos.hbar P W q.1)) (D (rootedField P W x q)) := by
  have := hQ.1
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have hh := ConformalDimension.Chaos.isNormalizedLGF_hbar (P := P) (W := W) hd hW
  have hloc := fun i j n k : ℕ => rlw_exists_locality (Q := Q) hd hD hh (ConformalDimension.Rooting.ratBall d i j)
    (fun x q => rlwCutDens P W n x q) (rlw_measurable_cutDens P W n) k
  choose F _ hF0 hF1 using hloc
  -- (a) length, properness and locality with the chosen versions hold `normLGFLaw`-a.s.; TR moves them to the rooted
  -- field (through a measurable null set, so that TR's `E` is measurable)
  set p : DistRd d → Prop := fun g => ((D g).IsLength ∧ ProperSpace (D g).Space) ∧
    ∀ i j n k : ℕ, ∀ z ∈ ConformalDimension.Rooting.ratBall d i j, ∀ w ∈ ConformalDimension.Rooting.ratBall d i j,
      (D g).internal (ConformalDimension.Rooting.ratBall d i j) z w =
        F i j n k (restrictTo (ConformalDimension.Rooting.ratBall d i j) g) z w with hpdef
  have hp : ∀ᵐ g ∂(normLGFLaw d), p g := by
    filter_upwards [(prop11_crit hd hξ hD).2.1 (normLGFLaw d) id (normLGFLaw_spec d hd).2.1.1,
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun k => hF0 i j n k]
      with g h1 h2
    exact ⟨h1, h2⟩
  set N := toMeasurable (normLGFLaw d) {g | ¬ p g} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hA : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), rootedField P W x q ∉ N := by
    have h0 : P (ConformalDimension.Chaos.hbar P W ⁻¹' N) = 0 := by
      rw [← Measure.map_apply hh.1.measurable hNm, hh.map_eq_normLGFLaw hd, hNdef, measure_toMeasurable]
      exact ae_iff.1 hp
    refine hTR hd hW hL hQ (E := fun _ _ h => h ∉ N) ?_ ?_
    · exact hNm.compl.preimage (measurable_snd.comp measurable_snd)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω x using hω
  -- (b) locality of the cut-off perturbed fields with the same versions
  have hC' : ∀ i j n k : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), x ∈ Metric.ball (0 : Rd d) (k + 1) →
      ∀ᵐ q ∂(P.prod Q), ∀ z ∈ ConformalDimension.Rooting.ratBall d i j,
        ∀ w ∈ ConformalDimension.Rooting.ratBall d i j,
          (D (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q))).internal
              (ConformalDimension.Rooting.ratBall d i j) z w =
            F i j n k (restrictTo (ConformalDimension.Rooting.ratBall d i j)
              (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q))) z w := by
    intro i j n k
    have h1 := hF1 i j n k
    rwa [ae_restrict_iff' measurableSet_ball] at h1
  have hC : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q), ∀ i j n k : ℕ,
      x ∈ Metric.ball (0 : Rd d) (k + 1) → ∀ z ∈ ConformalDimension.Rooting.ratBall d i j,
        ∀ w ∈ ConformalDimension.Rooting.ratBall d i j,
          (D (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q))).internal
              (ConformalDimension.Rooting.ratBall d i j) z w =
            F i j n k (restrictTo (ConformalDimension.Rooting.ratBall d i j)
              (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q))) z w := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n =>
      ae_all_iff.2 fun k => hC' i j n k] with x hx
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    by_cases hxb : x ∈ Metric.ball (0 : Rd d) (k + 1)
    · filter_upwards [hx i j n k hxb] with q hq _ using hq
    · exact Eventually.of_forall fun q hxb' => absurd hxb' hxb
  -- (c) Weyl scaling at the unrooted field
  have hB : ∀ᵐ q ∂(P.prod Q), ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ f (D (ConformalDimension.Chaos.hbar P W q.1)) z w =
        ENNReal.ofReal ((D (addFun (ConformalDimension.Chaos.hbar P W q.1) f)).1 (z, w)) :=
    CriticalCase.CD.Rooting.ae_prod_of_ae_fst (hD.weyl P _ hh.1.isLGFPlusCont)
  -- (d) the rooted density is locally integrable (so the rooted field is `h̄ + ψ_ζ` as a distribution)
  have hG : ∀ x, ∀ᵐ q ∂(P.prod Q), LocallyIntegrable (rootFieldDens x (rootPath P W x q)) := fun x => by
    filter_upwards [rlw_ae_rootPath_linGrowth hW hL hQ x] with q hq
    exact rlw_locallyIntegrable_rootFieldDens hd x (rlw_continuous_rootPath P W x q) hq
  -- assembly
  filter_upwards [hA, hC] with x hAx hCx
  filter_upwards [hAx, hCx, hB, hG x] with q hAq hCq hBq hGq
  have hpq : p (rootedField P W x q) := by
    by_contra hcon
    exact hAq (subset_toMeasurable _ _ hcon)
  simp only [hpdef] at hpq
  obtain ⟨⟨hlen, hprop⟩, hlocR⟩ := hpq
  refine ⟨hlen, hprop, fun y hy => ?_⟩
  obtain ⟨i, j, n, hyU, hU⟩ := ConformalDimension.Rooting.exists_ratBall hy
  have hxk : x ∈ Metric.ball (0 : Rd d) (⌈‖x‖⌉₊ + 1) := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hψU : ∀ u ∈ ConformalDimension.Rooting.ratBall d i j,
      rlwCutDens P W n x q u = rootFieldDens x (rootPath P W x q) u :=
    fun u hu => rlwCutDens_eq q (hU u hu)
  have hxU : x ∉ (ConformalDimension.Rooting.ratBall d i j : Set (Rd d)) := fun hx => by
    have h1 := hU x hx
    rw [sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  have hres : restrictTo (ConformalDimension.Rooting.ratBall d i j) (rootedField P W x q) =
      restrictTo (ConformalDimension.Rooting.ratBall d i j)
        (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q)) :=
    rlw_restrictTo_add_distOfFun _ _ hGq hψU
  refine ⟨ConformalDimension.Rooting.ratBall d i j, rlwCutDens P W n x q,
    D (addFun (ConformalDimension.Chaos.hbar P W q.1) (rlwCutDens P W n x q)),
    (ConformalDimension.Rooting.ratBall d i j).isOpen, hyU, hxU, hψU, fun a b => (hBq _ a b).symm,
    fun a ha b hb => ?_⟩
  rw [hlocR i j n ⌈‖x‖⌉₊ a ha b hb, hres, ← hCq i j n ⌈‖x‖⌉₊ hxk a ha b hb]


/-- TR's probe statement from FS's probe statement, through TR's landed early-start form `ae_ae_rooted_of_ae_of`. -/
theorem rootedTransferStatement_of_fieldRooting (hFS : FieldRootingStatement) : RootedTransferStatement := by
  intro d _ Ω _ P W _ hd hW L hL Q hQ E hE hEP
  exact ae_ae_rooted_of_ae_of hFS hd hW hL hQ hE hEP

/-- **Step RLW** under FS's probe statement only (`FieldRootingStatement`, via TR's landed `ae_ae_rooted_of_ae_of`).
Statement otherwise verbatim from the probe (`-- STEP RLW`). -/
theorem ae_ae_rootedField_isLocalWeylModel_of_fieldRooting (hFS : FieldRootingStatement)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
      (D (rootedField P W x q)).IsLength ∧ ProperSpace (D (rootedField P W x q)).Space ∧
      ConformalDimension.Rooting.IsLocalWeylModel ξ
        (CriticalCase.CD.Rooting.rootFieldDens x (rootPath P W x q)) x
        (D (ConformalDimension.Chaos.hbar P W q.1)) (D (rootedField P W x q)) :=
  ae_ae_rootedField_isLocalWeylModel_of (rootedTransferStatement_of_fieldRooting hFS) hd hξ hD hW hL hQ

end Main

end CriticalCase.CD.Rooting
