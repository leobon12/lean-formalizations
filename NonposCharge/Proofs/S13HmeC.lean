import NonposCharge.Proofs.S13HmeB

/-!
# Proposition 13.4 (`prop:hmeas`), third part: the function `Φ₀` and the sequence `(e_n)` for one setup

`limit_data`: for a setup on the space of noises. The lower limit `M_*` is a Borel function of `h` and of the tail of `(η*_{t_n})`, so `M_* = M₀(h)` almost surely; `Φ₀ = D^♯(M₀)`. As a random element of the locally
regular metrics `𝖣 = inf_F M₀^F(h)` is a Borel function `E(h)` of `h`, so (13.2) is an event for `((η*_{t_n})_n, h)`, whose law is a product.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Hme13
open S10Loc S10Lim Glo12

variable {d : ℕ}

/-- `g ∈ 𝔇` as a continuous function. -/
def polyC (g : MvPolynomial (Fin d) ℚ) : C(Space d, ℝ) :=
  ⟨polyFun g, by
    unfold polyFun
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    fun_prop⟩

/-- `ρ` for a fixed metric of `∏_F LSC(F)`. -/
def rho (M : FamLSC d) (C : Set (FamLSC d)) : ℝ :=
  have := metrizableSpace_famLSC (d := d)
  @Metric.infDist _ (metrizableSpaceMetric (FamLSC d)).toPseudoMetricSpace M C

theorem tendsto_nhdsSet_iff_rho {C : Set (FamLSC d)} (hC : IsCompact C) (hne : C.Nonempty) {x : ℕ → FamLSC d} :
    Tendsto x atTop (𝓝ˢ C) ↔ Tendsto (fun i => rho (x i) C) atTop (𝓝 0) := by
  have := metrizableSpace_famLSC (d := d)
  let _ := metrizableSpaceMetric (FamLSC d)
  exact tendsto_nhdsSet_iff_infDist hC hne

/-- (13.2) in terms of distances. -/
theorem tendstoSandwich_iff {ξ : ℝ} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (Dn : ℕ → ExtMetric (Space d)) :
    TendstoSandwich ξ Dn D ↔ ∀ g : MvPolynomial (Fin d) ℚ, Tendsto (fun n => rho (tiltMet ξ (polyC g) (Dn n)).fam (sandwichSet (tiltMet ξ (polyC g) D))) atTop (𝓝 0) := by
  refine forall_congr' fun g => ?_
  have h : IsLocallyRegular (tiltMet ξ (polyC g) D) := weylMet_isLocallyRegular hD (ew_cont (ξ • polyC g)) (ew_pos (ξ • polyC g))
  exact tendsto_nhdsSet_iff_rho (isCompact_sandwichSet h) ⟨_, fam_mem_sandwichSet h⟩

theorem tilt_path (ξ : ℝ) (c : PosReal) (u g : C(Space d, ℝ)) : tiltMet ξ g (smulMet c (pathMet ξ u)) = smulMet c (pathMet ξ (u + g)) := by
  rw [tiltMet, Nor.weylMet_smulMet, pathMet_add]

/-- The lower limit of a sequence which satisfies (13.2) is in `𝒦(D)`. -/
theorem lowerLim_mem {ξ : ℝ} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {Dn : ℕ → ExtMetric (Space d)} (hn : ∀ n, IsLocallyRegular (Dn n))
    (h : TendstoSandwich ξ Dn D) : lowerLim (fun n => (Dn n).fam) ∈ sandwichSet D := by
  have := metrizableSpace_famLSC (d := d)
  have h0 := h 0
  simp only [weylMet_polyZero hD, weylMet_polyZero (hn _)] at h0
  exact sandwich_lowerLim fun M hM => mem_of_mapClusterPt (isCompact_sandwichSet hD) h0 hM

/-- A Borel version of `q ↦ inf_F M₀(q)^F`, with values in the locally regular metrics. -/
theorem exists_regular_version {Q : Type*} [MeasurableSpace Q] {μ : Measure Q} {M₀ : Q → FamLSC d} (hM : Measurable M₀)
    (h : ∀ᵐ q ∂μ, IsLocallyRegular (famMet (M₀ q)) ∧ (famMet (M₀ q)).fam = psi (M₀ q)) :
    ∃ E : Q → ExtMetric (Space d), Measurable E ∧ (∀ q, IsLocallyRegular (E q)) ∧ ∀ᵐ q ∂μ, E q = famMet (M₀ q) := by
  classical
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hr : ∀ q, IsLocallyRegular (if q ∈ B then pathMet 1 0 else famMet (M₀ q)) := fun q => by
    by_cases hq : q ∈ B
    · rw [ite_eq_left hq]; exact pathMet_isLocallyRegular 1 0
    · rw [ite_eq_right hq]; exact (not_not.1 fun h' => hq (hB h')).1
  refine ⟨fun q => if q ∈ B then pathMet 1 0 else famMet (M₀ q), measurable_extMetric_of_regular hr ?_, hr, ?_⟩
  · have h1 : (fun q => (if q ∈ B then pathMet 1 0 else famMet (M₀ q)).fam) = fun q => if q ∈ B then (pathMet 1 0).fam else psi (M₀ q) := by
      funext q
      by_cases hq : q ∈ B
      · rw [ite_eq_left hq, ite_eq_left hq]
      · rw [ite_eq_right hq, ite_eq_right hq]; exact (not_not.1 fun h' => hq (hB h')).2
    rw [h1]
    exact Measurable.ite hBm measurable_const (measurable_psi.comp hM)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with q hq
    rw [ite_eq_right hq]

/-- The event (13.2) as an event for `(u,q) = ((η*_{t_n})_n, h)`: it passes from the joint law to the product of the marginals, also if it is known only up to null sets. -/
theorem ae_ae_tendsto {Ω Q U : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Q] [MeasurableSpace U] {η : Ω → U} {X : Ω → Q}
    (hη : Measurable η) (hX : Measurable X) (hind : IndepFun η X P) {I : Type*} [Countable I] {f : I → ℕ → U × Q → ℝ}
    (hf : ∀ i n, AEMeasurable (f i n) ((P.map η).prod (P.map X))) (h : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i n (η ω, X ω)) atTop (𝓝 0)) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i n (η ω₀, X ω)) atTop (𝓝 0) := by
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hη.aemeasurable hX.aemeasurable).1 hind
  rw [← hlaw] at hf
  have hp : AEMeasurable (fun ω => (η ω, X ω)) P := (hη.prodMk hX).aemeasurable
  have h1 : ∀ᵐ p ∂(P.map fun ω => (η ω, X ω)), ∀ i n, f i n p = (hf i n).mk _ p := ae_all_iff.2 fun i => ae_all_iff.2 fun n => (hf i n).ae_eq_mk
  have h2 : ∀ᵐ p ∂(P.map fun ω => (η ω, X ω)), ∀ i, Tendsto (fun n => (hf i n).mk _ p) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun i => ?_
    have hm : MeasurableSet {p | Tendsto (fun n => (hf i n).mk _ p) atTop (𝓝 (0 : ℝ))} :=
      measurableSet_tendsto_fun (fun n => (hf i n).measurable_mk) measurable_const
    refine (ae_map_iff hp hm).2 ?_
    filter_upwards [h, ae_of_ae_map hp h1] with ω h3 h4
    exact (h3 i).congr fun n => h4 i n
  have h3 : ∀ᵐ p ∂(P.map fun ω => (η ω, X ω)), ∀ i, Tendsto (fun n => f i n p) atTop (𝓝 0) := by
    filter_upwards [h1, h2] with p h4 h5 i
    exact (h5 i).congr fun n => (h4 i n).symm
  rw [hlaw] at h3
  filter_upwards [ae_of_ae_map hη.aemeasurable (Measure.ae_ae_of_ae_prod h3)] with ω₀ h4
  exact ae_of_ae_map hX.aemeasurable h4

/-- If `Φ(u,q) = M₀ q` for almost every `u`, for every `q`, then `Φ(η,X) = M₀(X)` almost surely for independent `η, X`. -/
theorem ae_eq_of_indep {Ω Q U G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Q] [MeasurableSpace U]
    [MeasurableSpace G] [StandardBorelSpace G] {η : Ω → U} {X : Ω → Q} (hη : Measurable η) (hX : Measurable X) (hind : IndepFun η X P) {Φ : U × Q → G}
    (hΦ : Measurable Φ) {M₀ : Q → G} (hM : Measurable M₀) (h : ∀ q, ∀ᵐ ω ∂P, Φ (η ω, q) = M₀ q) : ∀ᵐ ω ∂P, Φ (η ω, X ω) = M₀ (X ω) := by
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hη.aemeasurable hX.aemeasurable).1 hind
  have hs : MeasurableSet {p : U × Q | Φ p = M₀ p.2} := measurableSet_eq_fun hΦ (hM.comp measurable_snd)
  have h1 : ∀ᵐ p ∂((P.map η).prod (P.map X)), Φ p = M₀ p.2 := by
    refine ae_iff.2 ?_
    change ((P.map η).prod (P.map X)) {p : U × Q | Φ p = M₀ p.2}ᶜ = 0
    rw [Measure.prod_apply_symm hs.compl]
    refine (lintegral_congr fun q => ?_).trans lintegral_zero
    rw [Measure.map_apply hη (measurable_prodMk_right hs.compl)]
    exact ae_iff.1 (h q)
  rw [← hlaw] at h1
  exact ae_of_ae_map (hη.prodMk hX).aemeasurable h1

end NonposCharge.Proofs.Hme13
