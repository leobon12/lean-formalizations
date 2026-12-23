import NonposCharge.Proofs.S16CntGeo
import NonposCharge.Proofs.S16Esp
import NonposCharge.Proofs.S16Red
import NonposCharge.Proofs.S16Roo
import NonposCharge.Proofs.S16SmaLev
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S12Loc

/-!
# Proposition 16.23 (`prop:continua`): continua have finite distance if `-√2 < q ≤ 0`

For each time the averages of Proposition 16.21 give points on the two continua. For one outcome in the good events for infinitely many times, a subsequence of the points and of the internal metrics converges, and the limit of the metrics is in
`𝒦(𝖣)`. The distances are taken in a polycube `F ⊆ U`: there the weights of Lemma 16.2 are bounded.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S16Cnt
open S10Loc S10Lim Glo12 S16Esp

variable {d : ℕ}

/-- The set `𝒫` of the proof is invariant. -/
theorem finite_weylMet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (F : Polycube d) {K₁ K₂ : Set (Space d)} (h : intSetDist D F K₁ K₂ < ∞)
    {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) : intSetDist (weylMet D w) F K₁ K₂ < ∞ := by
  obtain ⟨B, hB⟩ := (isCompact_polycube F).bddAbove_image hw.continuousOn
  exact (intSetDist_weylMet_le_mul hD hw hpos (B := max B 1) (by positivity) fun z hz => (hB (mem_image_of_mem w hz)).trans (le_max_left _ _)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- Points with a small cost, from the average. No measurability. -/
theorem exists_pair {ν₁ ν₂ : Measure (Space d)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {K₁ K₂ : Set (Space d)} (h₁ : ν₁ K₁ᶜ = 0) (h₂ : ν₂ K₂ᶜ = 0)
    {f : Space d → Space d → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞) (h : ∫⁻ x, ∫⁻ y, f x y ∂ν₂ ∂ν₁ ≤ B) : ∃ x ∈ K₁, ∃ y ∈ K₂, f x y ≤ B + 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᵐ x ∂ν₁, x ∈ K₁ := mem_ae_iff.2 h₁
  have h2 : ∀ᵐ y ∂ν₂, y ∈ K₂ := mem_ae_iff.2 h₂
  have h3 : B + 1 ≤ ∫⁻ x, ∫⁻ y, f x y ∂ν₂ ∂ν₁ := by
    calc B + 1 = ∫⁻ _x, ∫⁻ _y, (B + 1) ∂ν₂ ∂ν₁ := by simp
      _ ≤ _ := lintegral_mono_ae (h1.mono fun x hx => lintegral_mono_ae (h2.mono fun y hy => (hcon x hx y hy).le))
  exact absurd (h3.trans h) (not_le.2 (ENNReal.lt_add_right hB one_ne_zero))

variable [NeZero d]

omit [NeZero d] in
/-- **The limit** for one outcome. -/
theorem limit_pair {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} {E : ExtMetric (Space d)} (hreg : ∀ n, IsLocallyRegular (D n))
    (hlim : Tendsto (fun n => (D n).fam) atTop (𝓝 M)) (hM : M ∈ sandwichSet E) (F : Polycube d) {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {R : ℝ≥0∞} (hR : R < ∞) (h : ∀ n, ∃ x ∈ K₁, ∃ y ∈ K₂, intDist (D n) F x y ≤ R) : intSetDist E F K₁ K₂ < ∞ := by
  choose x hx y hy hxy using h
  obtain ⟨x₀, hx₀, φ, hφ, hxφ⟩ := hK₁.tendsto_subseq hx
  obtain ⟨y₀, hy₀, ψ, hψ, hyψ⟩ := hK₂.tendsto_subseq fun n => hy (φ n)
  have h1 : ev M F x₀ y₀ ≤ R :=
    ev_le_of_filter (D := fun n => D (φ (ψ n))) (fun n => hreg _) (tendsto_pi_nhds.1 (hlim.comp (hφ.comp hψ).tendsto_atTop)) le_rfl
      (hxφ.comp hψ.tendsto_atTop) hyψ hR fun c hc => Eventually.of_forall fun n => (hxy _).trans hc.le
  obtain ⟨h2, h3⟩ := ev_mem (h1.trans_lt hR)
  have h4 := hM.1 F (⟨x₀, h2⟩, ⟨y₀, h3⟩)
  rw [← ev_eq M (F := F) (⟨x₀, h2⟩, ⟨y₀, h3⟩)] at h4
  exact ((iInf₂_le x₀ hx₀).trans (iInf₂_le y₀ hy₀)).trans_lt ((h4.trans h1).trans_lt hR)

variable {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The costs in a polycube are measurable. -/
theorem measurable_costF (hξ : 0 < ξ) (S : Setup K P) (t : ℝ≥0) (F : Polycube d) (x y : Space d) :
    Measurable fun ω => intDist (S.dTilde ξ t ω) F x y := by
  by_cases h : x ∈ (F : Set (Space d)) ∧ y ∈ (F : Set (Space d))
  · have h1 : Measurable fun ω => (S.dTilde ξ t ω).fam F := by
      simp only [dTilde_eq]
      exact (measurable_pi_apply F).comp (measurable_weyl_fam hξ S t (measurable_G S))
    have h2 : Measurable fun m : LSCOn F.1 => m (⟨x, h.1⟩, ⟨y, h.2⟩) :=
      ((Appendix.epigraph_topology (F.1 × F.1)).2.2.1.comp (Continuous.prodMk_left _)).measurable
    refine (congrArg Measurable (funext fun ω => ?_)).mp (h2.comp h1)
    exact (Cnf12.dTilde_isLocallyRegular S ξ t ω).fam_apply F (⟨x, h.1⟩, ⟨y, h.2⟩)
  · refine (congrArg Measurable (funext fun ω => ?_)).mp (measurable_const (a := (∞ : ℝ≥0∞)))
    by_contra hn
    exact h (intDist_mem (lt_top_iff_ne_top.2 (Ne.symm hn)))

/-- The costs in the closed set are at most those of the paths in `Ω`. -/
theorem cost_le (S : Setup K P) (hξ : 0 < ξ) (t : ℝ≥0) (ω : Ω) {F O : Set (Space d)} (h : O ⊆ F) (x y : Space d) :
    intDist (S.dTilde ξ t ω) F x y ≤ ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.ht t ω) O x y := by
  have e : ENNReal.ofReal (((toPos (S.a ξ t))⁻¹ : PosReal) : ℝ) = ENNReal.ofReal (S.a ξ t)⁻¹ := by
    rw [Positive.coe_inv, coe_toPos (S.a_pos hξ t)]
  refine (Bind.intDist_anti _ h x y).trans ?_
  rw [Setup.dTilde, Apx.intDist_smulMet, e]
  exact mul_le_mul' le_rfl (S16Esc.intDist_pathMet_le _ _ _ _ _)

/-- The average cost. -/
def avgF (S : Setup K P) (ξ b r : ℝ) (F : Set (Space d)) (t : ℝ≥0) (ν₁ ν₂ : Measure (Space d)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, intDist (S.dTilde ξ t ω) F x y ^ r ∂(ν₂.tilted fun u => -b * S.ht t ω u) ∂(ν₁.tilted fun u => -b * S.ht t ω u)

theorem measurable_avgF (hξ : 0 < ξ) (S : Setup K P) (b r : ℝ) (F : Polycube d) (t : ℝ≥0) {I₁ I₂ : Finset (Fin d)} {A : ℝ} {ν₁ ν₂ : Measure (Space d)}
    (h₁ : IsSpread I₁ A t ν₁) (h₂ : IsSpread I₂ A t ν₂) : Measurable (avgF S ξ b r F t ν₁ ν₂) := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  obtain ⟨F₁, hF₁⟩ := h₁.finite_support
  obtain ⟨F₂, hF₂⟩ := h₂.finite_support
  exact measurable_average hF₁ hF₂ b (measurable_ht S t) fun x y => (measurable_costF hξ S t F x y).pow_const r

/-- Points for one outcome and one time. -/
theorem exists_points (S : Setup K P) {b r : ℝ} (hr : 0 < r) {F : Set (Space d)} {t : ℝ≥0} {I₁ I₂ : Finset (Fin d)} {A : ℝ} {ν₁ ν₂ : Measure (Space d)}
    (h₁ : IsSpread I₁ A t ν₁) (h₂ : IsSpread I₂ A t ν₂) {K₁ K₂ : Set (Space d)} (hK₁ : ν₁ K₁ᶜ = 0) (hK₂ : ν₂ K₂ᶜ = 0) {ω : Ω} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : avgF S ξ b r F t ν₁ ν₂ ω ≤ B) : ∃ x ∈ K₁, ∃ y ∈ K₂, intDist (S.dTilde ξ t ω) F x y ≤ (B + 1) ^ r⁻¹ := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  obtain ⟨F₁, hF₁⟩ := h₁.finite_support
  obtain ⟨F₂, hF₂⟩ := h₂.finite_support
  have := isProbabilityMeasure_tilted (integrable_exp_finsupp hF₁ b (S.ht t ω))
  have := isProbabilityMeasure_tilted (integrable_exp_finsupp hF₂ b (S.ht t ω))
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair (tilted_absolutelyContinuous _ _ hK₁) (tilted_absolutelyContinuous _ _ hK₂) hB h
  refine ⟨x, hx, y, hy, ?_⟩
  have h3 := ENNReal.rpow_le_rpow hxy (inv_pos.2 hr).le
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one] at h3

/-- **The case of the metric `𝖣`.** -/
theorem metD_finite (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hq2 : -√2 < charge K ξ) {Dinf : Noise d → ExtMetric (Space d)}
    (hDinf : IsLocalLimitMetric K ξ Dinf) (F : Polycube d) (Ge : Geometry d) (hF : Ge.dom ⊆ (F : Set (Space d))) {K₁ K₂ : Set (Space d)}
    (h₁ : IsContinuum K₁) (h₂ : IsContinuum K₂) (hK₁ : K₁ ⊆ Ge.core) (hK₂ : K₂ ⊆ Ge.core) (hdisj : Disjoint K₁ K₂) (S : Setup K P) :
    ∀ᵐ ω ∂P, intSetDist (S.metD ξ Dinf ω) F K₁ K₂ < ∞ := by
  -- the constants
  obtain ⟨i₁, A₁, hA₁, hν₁⟩ := exists_spread_on_continuum h₁
  obtain ⟨i₂, A₂, hA₂, hν₂⟩ := exists_spread_on_continuum h₂
  set A := max A₁ A₂ with hA
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  set b := (√2 - charge K ξ) / 2 with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  obtain ⟨r, hr, C, hC, hmom⟩ := tilted_average_distance hd hξ hq Ge h₁.compact h₂.compact hK₁ hK₂ hdisj (I₁ := {i₁}) (I₂ := {i₂})
    (Finset.singleton_nonempty _) (by simp) (b := b) hb0 (by rw [hb]; linarith) (by rw [Finset.card_singleton, hb]; push_cast; nlinarith)
    (A := A) (hA₁.trans (le_max_left _ _))
  -- the times and the measures
  let s : ℕ → ℝ≥0 := fun n => (n : ℝ≥0)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, hcl⟩ := exists_limit_subseq hd hξ hq hDinf S hs
  set t : ℕ → ℝ≥0 := fun n => s (φ n) with htdef
  have ht : Tendsto t atTop atTop := hs.comp hφ.tendsto_atTop
  choose ν₁ hsp₁ hc₁ using fun n => hν₁ (t n)
  choose ν₂ hsp₂ hc₂ using fun n => hν₂ (t n)
  have hsp₁ := fun n => S16Roo.IsSpread.mono (le_max_left A₁ A₂) (hsp₁ n)
  have hsp₂ := fun n => S16Roo.IsSpread.mono (le_max_right A₁ A₂) (hsp₂ n)
  have havg : ∀ n, ∫⁻ ω, avgF S ξ b r F (t n) (ν₁ n) (ν₂ n) ω ∂P ≤ ENNReal.ofReal C := fun n =>
    (lintegral_mono fun ω => lintegral_mono fun x => lintegral_mono fun y => ENNReal.rpow_le_rpow (cost_le S hξ (t n) ω hF x y) hr.1.le).trans
      (hmom r ⟨hr.1, le_rfl⟩ S (t n) (ν₁ n) (ν₂ n) (hsp₁ n) (hsp₂ n) (hc₁ n) (hc₂ n))
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  have hδ : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
  have hδ2 := ENNReal.half_pos hδ.ne'
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 with hδdef
  have hδ' : δ ≠ ∞ := (ENNReal.half_lt_self hδ.ne' ENNReal.coe_ne_top).ne_top
  obtain ⟨G, hG, hgood⟩ := exists_good_events hd hξ hq S ht hδ2
  set B : ℝ≥0∞ := (ENNReal.ofReal C + 1) / δ with hB
  have hB1 : B ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩) hδ2.ne'
  have hB0 : B ≠ 0 := (ENNReal.div_pos (by simp) hδ').ne'
  have hAn : ∀ n, P (G n ∩ {ω | avgF S ξ b r F (t n) (ν₁ n) (ν₂ n) ω ≤ B})ᶜ ≤ ε := fun n => by
    rw [compl_inter, ← ENNReal.add_halves (ε : ℝ≥0∞)]
    refine (measure_union_le _ _).trans (add_le_add (hG n) ?_)
    have hm := measurable_avgF hξ S b r F (t n) (hsp₁ n) (hsp₂ n)
    have h3 : {ω | avgF S ξ b r F (t n) (ν₁ n) (ν₂ n) ω ≤ B}ᶜ ⊆ {ω | B ≤ avgF S ξ b r F (t n) (ν₁ n) (ν₂ n) ω} := fun ω hω => by
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hω
      exact hω.le
    refine (measure_mono h3).trans ((meas_ge_le_lintegral_div hm.aemeasurable hB0 hB1).trans ?_)
    have h4 : δ * B = ENNReal.ofReal C + 1 := ENNReal.mul_div_cancel hδ2.ne' hδ'
    refine ENNReal.div_le_of_le_mul ((havg n).trans ?_)
    rw [← hδdef, h4]
    exact le_self_add
  refine le_trans (measure_mono_ae ?_) (measure_eventually_le hAn)
  filter_upwards [hcl] with ω hω hnot hfr
  refine hnot ?_
  obtain ⟨χ, hχ, hχA⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ψ, -, M, hM, hlim⟩ := exists_weyl_limit (hgood ω χ hχ fun n => (hχA n).1) (hDinf.regular fun v => S.W v ω)
    (fun χ' M hχ' hM => hω (fun n => χ (χ' n)) M (hχ.comp hχ') hM) (ξ • S.G ω)
  have hlim' : Tendsto (fun n => (S.dTilde ξ (t (χ (ψ n))) ω).fam) atTop (𝓝 M) := by
    simp only [dTilde_eq]; exact hlim
  exact limit_pair (E := S.metD ξ Dinf ω) (fun n => Cnf12.dTilde_isLocallyRegular S ξ _ ω) hlim' hM F h₁.compact h₂.compact
    (ENNReal.rpow_lt_top_of_nonneg (inv_pos.2 hr.1).le (ENNReal.add_ne_top.2 ⟨hB1, ENNReal.one_ne_top⟩))
    fun n => exists_points S hr.1 (hsp₁ _) (hsp₂ _) (hc₁ _) (hc₂ _) hB1 (hχA (ψ n)).2

end S16Cnt

open S16Cnt in
/-- **Proposition 16.23** (`prop:continua`), continua have finite distance if `-√2 < q ≤ 0`, for every admissible input. -/
theorem continua_finite {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hq2 : -√2 < charge K ξ)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ContinuaFinite P₁ fun ω => (X (η ω)).toExtMetric := by
  intro U hU K₁ K₂ h₁ h₂ hK₁ hK₂ hdisj
  obtain ⟨F, Ge, hFU, hF, hG₁, hG₂⟩ := exists_poly_geometry U.isOpen hU h₁ h₂ hK₁ hK₂
  obtain ⟨Dinf, hDinf⟩ := (local_convergence (K := K) hd hξ hq).1
  have key := reduce_to_metD hd hξ hq hDinf {D | IsLocallyRegular D ∧ intSetDist D F K₁ K₂ < ∞} (fun D hD => hD.1)
    (fun D hD w hw hpos => ⟨weylMet_isLocallyRegular hD.1 hw hpos, finite_weylMet hD.1 F hD.2 hw hpos⟩)
    (fun S => (metD_finite hd hξ hq hq2 hDinf F Ge hF h₁ h₂ hG₁ hG₂ hdisj S).mono fun ω h => ⟨Glo12.weyl_Dinf_regular hDinf S (S.G ω) ω, h⟩)
    hX P₁ η hη
  filter_upwards [key] with ω hω
  exact (iInf₂_mono fun x _ => iInf₂_mono fun y _ => Bind.intDist_anti _ hFU x y).trans_lt hω.2

end NonposCharge.Proofs
