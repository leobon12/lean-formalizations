import AllChargeCovariance.SkeOpt
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S14SysC
import NonposCharge.Proofs.S14Ax
import NonposCharge.Proofs.S12Glo
import NonposCharge.Proofs.S13Gdf

/-!
# `D_η ≤ M` for every admissible field `η`

`le_addFun`: the inequality is stable under adding a random continuous function. `le_adm`: it passes from the fields `S.Hfine` to all admissible fields, by the law of `S.h` and one Borel function `Φ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Ske

attribute [local instance] cylinder

variable {d : ℕ}

/-- `E ≤ D` in terms of the internal metrics on polycubes. -/
theorem le_iff_fam {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) :
    (∀ (F : Polycube d) (q : F.1 × F.1), E.fam F q ≤ D.fam F q) ↔ ∀ x y, E (x, y) ≤ D (x, y) := by
  constructor
  · intro h x y
    rw [← famInf_fam hE, ← famInf_fam hD]
    exact iInf_mono fun F => iInf_mono fun h1 => iInf_mono fun h2 => h F _
  · exact fun h F q => Nor.epiOn_mono F.1 (fun x => Nor.internal_mono h F x) q

theorem measurableSet_fam_le {α : Type*} [MeasurableSpace α] {f g : α → FamLSC d} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | ∀ (F : Polycube d) (q : F.1 × F.1), g a F q ≤ f a F q} := by
  have h : {a | ∀ (F : Polycube d) (q : F.1 × F.1), g a F q ≤ f a F q} = ⋂ F : Polycube d, (fun a => (f a F, g a F)) ⁻¹' {q : LSCOn F.1 × LSCOn F.1 | ∀ p, q.2 p ≤ q.1 p} := by
    ext a; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  refine MeasurableSet.iInter fun F => ?_
  have := Nor.secondCountable_lscOn (d := d) F.1
  exact (((measurable_pi_apply F).comp hf).prodMk ((measurable_pi_apply F).comp hg)) (Nor.isClosed_le_lscOn F.1).measurableSet

variable [NeZero d] {K : NoiseKernel d} {ξ q : ℝ} {X : Distribution d → LSCMetric (Space d)}

omit [NeZero d] in
theorem ae_weylMet_adm (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ q X) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {η : Ω → Distribution d}
    (hη : IsLGFPlusCont η P) : ∀ᵐ ω ∂P, IsLocallyRegular (X (η ω)).toExtMetric ∧
      ∀ f : C(Space d, ℝ), (X (addFun (η ω) f)).toExtMetric = weylMet (X (η ω)).toExtMetric fun x => Real.exp (ξ * f x) := by
  filter_upwards [hX.weyl P _ hη, axioms_locallyRegular hd hξ hX P _ hη] with ω h1 h2
  refine ⟨h2, fun f => ExtMetric.ext fun ⟨x, y⟩ => ?_⟩
  rw [h2.weylMet_apply (by fun_prop) (fun x => Real.exp_pos _)]
  exact h1 f x y

/-- Adding a random continuous function. -/
theorem le_addFun (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ q X) (T : Pul.PullTheory ξ q X) {p : Space d} (hp : p ≠ 0) (hp' : 64 * (d : ℝ) ≤ ‖p‖)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {η : Ω → Distribution d} (hη : IsLGFPlusCont η P) {f : Ω → C(Space d, ℝ)} (hf : Measurable f)
    {M M' : Ω → ExtMetric (Space d)} (hM : IsChartMet X q hp P η M) (hle : ∀ᵐ ω ∂P, ∀ x y : Space d, X (η ω) (x, y) ≤ M ω (x, y))
    (hM' : IsChartMet X q hp P (fun ω => addFun (η ω) (f ω)) M') : ∀ᵐ ω ∂P, ∀ x y : Space d, X (addFun (η ω) (f ω)) (x, y) ≤ M' ω (x, y) := by
  have hU := Cha.isPreconnected_away (d := d) (by omega) p
  have hW := win_sub_away (d := d) (by omega) hp'
  have hη' : IsAdmissible (E := Space d) η P := (ST.isAdmissible_iff_LGF _ P).2 hη
  have hηf : IsAdmissible (E := Space d) (fun ω => addFun (η ω) (f ω)) P := (ST.isAdmissible_iff_LGF _ P).2 (hη.addFun hf)
  filter_upwards [hle, ae_weylMet_adm hd hξ hX P hη, ae_regular hd T hη' hp hp' hM,
    T.unique (Cha.chart hp) hU isCompact_win hW P _ hηf _ _ (T.weyl (Cha.chart hp) hU isCompact_win hW P η hη' f hf M hM) hM'] with ω h1 h2 h3 h4 x y
  rw [← h4]
  change (X (addFun (η ω) (f ω))).toExtMetric (x, y) ≤ _
  rw [h2.2]
  exact Nor.weylMet_mono h3 h2.1 h1 (by fun_prop) (fun x => Real.exp_pos _) x y

/-- An admissible field with its probability space. -/
structure FieldOn (d : ℕ) where
  Ω : Type
  m : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  η : Ω → Distribution d
  adm : IsAdmissible (E := Space d) η P

omit [NeZero d] in
/-- One Borel function for two fields on two spaces. -/
theorem functional_two (T : Pul.PullTheory ξ q X) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) {W : Set (Space d)} (hWc : IsCompact W) (hW : W ⊆ U)
    {Ω₁ Ω₂ : Type} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [h₁ : IsProbabilityMeasure P₁] [h₂ : IsProbabilityMeasure P₂]
    {η₁ : Ω₁ → Distribution d} {η₂ : Ω₂ → Distribution d} (a₁ : IsAdmissible (E := Space d) η₁ P₁) (a₂ : IsAdmissible (E := Space d) η₂ P₂) :
    ∃ Φ : 𝓓'(U, ℝ) → ExtMetric (Space d), Measurable Φ ∧ (∀ T, IsLocallyRegular (Φ T)) ∧ Pul.IsPullMet X q φ W P₁ η₁ (fun ω => Φ (restr U (η₁ ω))) ∧
      Pul.IsPullMet X q φ W P₂ η₂ fun ω => Φ (restr U (η₂ ω)) := by
  let F : Bool → FieldOn d := fun b => cond b ⟨Ω₁, m₁, P₁, h₁, η₁, a₁⟩ ⟨Ω₂, m₂, P₂, h₂, η₂, a₂⟩
  obtain ⟨Φ, h1, h2, h3⟩ := @Pul.PullTheory.functional d ξ q X T U V φ hU W hWc hW Bool _ (fun b => (F b).Ω) (fun b => (F b).m) (fun b => (F b).P) (fun b => (F b).prob) (fun b => (F b).η) fun b => (F b).adm
  exact ⟨Φ, h1, h2, h3 true, h3 false⟩

/-- **`D_η ≤ M` for every admissible field.** -/
theorem le_adm (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (h1 : LeAll K ξ X R₀ 1)
    {p : Space d} (hp : p ≠ 0) (hpR : R₀ ≤ ‖p‖) (hp' : 64 * (d : ℝ) ≤ ‖p‖) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {η : Ω → Distribution d}
    (hη : IsAdmissible (E := Space d) η P) {M : Ω → ExtMetric (Space d)} (hM : IsChartMet X (charge K ξ) hp P η M) : ∀ᵐ ω ∂P, ∀ x y : Space d, X (η ω) (x, y) ≤ M ω (x, y) := by
  have hU := Cha.isPreconnected_away (d := d) (by omega) p
  have hW := win_sub_away (d := d) (by omega) hp'
  have hXs : IsStrongExpMetric ξ (charge K ξ) X := hX.strong
  obtain ⟨Ω₀, _, P₀, ⟨S⟩⟩ := Setup.exists_probabilitySpace (by omega) K
  have := S.isProbabilityMeasure
  obtain ⟨h', f, hh, hlaw, hf, he⟩ := (isLGFPlusCont_iff hd S η).1 ((ST.isAdmissible_iff_LGF _ P).1 hη)
  have hSh : IsLGFPlusCont S.h P₀ := (isLGFPlusCont_Hfine hd S).addFun (Glo12.measurable_G S)
  have hh' : IsLGFPlusCont h' P := (isLGFPlusCont_iff hd S h').2 ⟨h', fun _ => 0, hh, hlaw, measurable_const, fun ω => (Gdf13.addFun_zero' _).symm⟩
  obtain ⟨Φ, hΦ, hreg, k₁, k₂⟩ := functional_two T (Cha.chart hp) hU isCompact_win hW P₀ P ((ST.isAdmissible_iff_LGF _ P₀).2 hSh) ((ST.isAdmissible_iff_LGF _ P).2 hh')
  -- the metric of `S.Hfine`
  have g₁ : ∀ᵐ ω ∂P₀, ∀ x y : Space d, X (S.h ω) (x, y) ≤ Φ (restr (Cha.away p) (S.h ω)) (x, y) := by
    obtain ⟨Φ', -, -, hp0⟩ := T.functional (Cha.chart hp) hU isCompact_win hW (ι := Unit) (fun _ => P₀) (fun _ => S.Hfine) fun _ => isAdmissible_Hfine hd S
    refine le_addFun hd hξ hXs T hp hp' P₀ (isLGFPlusCont_Hfine hd S) (Glo12.measurable_G S) (hp0 ()) ?_ k₁
    filter_upwards [h1 S hp hpR hp' _ (hp0 ())] with ω h x y
    have := h x y
    rwa [ENNReal.ofReal_one, one_mul] at this
  -- the same law
  have hms : MeasurableSet {T : Distribution d | ∀ (F : Polycube d) (q : F.1 × F.1), (X T).toExtMetric.fam F q ≤ (Φ (restr (Cha.away p) T)).fam F q} :=
    measurableSet_fam_le ((measurable_fam.comp hΦ).comp (ST.measurable_restr _ measurable_id)) (measurable_pi_iff.2 fun F => (measurable_fam_lsc F).comp hXs.measurable)
  have g₂ : ∀ᵐ T ∂(P₀.map S.h), ∀ (F : Polycube d) (q : F.1 × F.1), (X T).toExtMetric.fam F q ≤ (Φ (restr (Cha.away p) T)).fam F q := by
    refine (ae_map_iff hSh.measurable.aemeasurable hms).2 ?_
    filter_upwards [g₁, axioms_locallyRegular hd hξ hXs P₀ _ hSh] with ω h2 h3
    exact (le_iff_fam (hreg _) h3).2 h2
  rw [← hlaw] at g₂
  have g₃ : ∀ᵐ ω ∂P, ∀ x y : Space d, X (h' ω) (x, y) ≤ Φ (restr (Cha.away p) (h' ω)) (x, y) := by
    filter_upwards [ae_of_ae_map hh.aemeasurable g₂, axioms_locallyRegular hd hξ hXs P _ hh'] with ω h2 h3
    exact (le_iff_fam (hreg _) h3).1 h2
  have e : η = fun ω => addFun (h' ω) (f ω) := funext he
  subst e
  exact le_addFun hd hξ hXs T hp hp' P hh' hf k₂ g₃ hM

end AllChargeCovariance.Ske
