import NonposCharge.Proofs.S12GloA
import NonposCharge.Proofs.S12GloB
import NonposCharge.Proofs.S13Bor
import NonposCharge.Proofs.S11WinA

/-!
# Theorem 12.10 (`thm:global`), third part: measurability, and the subsequence for `(d_t^F)_F`

* `hullE M`: the lower semicontinuous hull of `inf_F M^F`, a Borel map `∏_F LSC(F) → LSC`; it gives `D` if `M = (D(·,·;F))_F` and `D` is lsc.
* `aemeasurable_dist_sandwich`: `ρ(M, 𝒦(E))` is measurable for random `M`, `E`.
* `exists_limit_subseq`: every sequence `t_n → ∞` has a subsequence along which, almost surely, all limits of `(d_{t_n}^F)_F` are in `𝒦(D_∞(W))`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Glo12
open S10Loc S10Lim

variable {d : ℕ}

/-! ### The hull -/

/-- The lower semicontinuous hull of `inf_F M^F`. -/
def hullE (M : FamLSC d) : LSC d :=
  ⟨fun p => ⨆ (O : Set (Space d × Space d)) (_ : IsOpen O ∧ p ∈ O), ⨅ q ∈ O, famInf M q, by
    intro p c hc
    obtain ⟨O, hO⟩ := lt_iSup_iff.1 hc
    obtain ⟨⟨hO1, hO2⟩, hO⟩ := lt_iSup_iff.1 hO
    filter_upwards [hO1.mem_nhds hO2] with q hq
    exact hO.trans_le (le_iSup₂_of_le (f := fun (O : Set (Space d × Space d)) (_ : IsOpen O ∧ q ∈ O) => ⨅ q ∈ O, famInf M q) O ⟨hO1, hq⟩ le_rfl)⟩

theorem hullE_apply (M : FamLSC d) (p : Space d × Space d) :
    hullE M p = ⨆ (O : Set (Space d × Space d)) (_ : IsOpen O ∧ p ∈ O), ⨅ q ∈ O, famInf M q := rfl

theorem hullE_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hlsc : LowerSemicontinuous fun p : Space d × Space d => D p) (p : Space d × Space d) :
    hullE D.fam p = D p := by
  rw [hullE_apply]
  simp only [Loc12.famInf_fam hD]
  refine le_antisymm (iSup₂_le fun O hO => iInf₂_le p hO.2) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨c', hc', hc''⟩ := exists_between hc
  exact hc'.trans_le (le_iSup₂_of_le (f := fun (O : Set (Space d × Space d)) (_ : IsOpen O ∧ p ∈ O) => ⨅ q ∈ O, D q) {q | c' < D q}
    ⟨hlsc.isOpen_preimage c', hc''⟩ (le_iInf₂ fun q hq => (le_of_lt hq)))

theorem measurable_iInf_famInf {O : Set (Space d × Space d)} (hO : IsOpen O) : Measurable fun M : FamLSC d => ⨅ q ∈ O, famInf M q := by
  have h : ∀ M : FamLSC d, ⨅ q ∈ O, famInf M q = ⨅ (F : Polycube d), ⨅ p ∈ {p : F.1 × F.1 | ((p.1 : Space d), (p.2 : Space d)) ∈ O}, M F p := fun M => by
    refine le_antisymm (le_iInf fun F => le_iInf₂ fun p hp => ?_) (le_iInf₂ fun q hq => le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 => ?_)
    · exact (iInf₂_le (f := fun (q : Space d × Space d) (_ : q ∈ O) => famInf M q) ((p.1 : Space d), (p.2 : Space d)) hp).trans
        (iInf_le_of_le F (iInf_le_of_le p.1.2 (iInf_le _ p.2.2)))
    · exact iInf_le_of_le F (iInf₂_le (f := fun (p : F.1 × F.1) (_ : p ∈ {p : F.1 × F.1 | ((p.1 : Space d), (p.2 : Space d)) ∈ O}) => M F p)
        (⟨q.1, h1⟩, ⟨q.2, h2⟩) hq)
  simp only [h]
  refine Measurable.iInf fun F => ?_
  have h1 : IsOpen {p : F.1 × F.1 | ((p.1 : Space d), (p.2 : Space d)) ∈ O} :=
    hO.preimage (f := fun p : F.1 × F.1 => ((p.1 : Space d), (p.2 : Space d))) (by fun_prop)
  exact (measurable_iInf_open h1).comp (measurable_pi_apply F)

theorem measurable_hullE : @Measurable _ _ _ (borel _) (hullE : FamLSC d → LSC d) := by
  refine measurable_epigraph_of_open hullE (fun M O => ⨅ q ∈ O, famInf M q) (fun O hO => measurable_iInf_famInf hO)
    (fun M O O' h => le_iInf₂ fun q hq => iInf₂_le q (h hq)) (fun M a t V h => ?_) (fun M O hO p hp => ?_) fun M p a ha => ?_
  · refine le_iInf₂ fun q hq => ?_
    obtain ⟨x, hx, hxq⟩ := mem_iUnion₂.1 hq
    exact (h x hx).le.trans (iInf₂_le q hxq)
  · exact le_iSup₂_of_le (f := fun (O : Set (Space d × Space d)) (_ : IsOpen O ∧ p ∈ O) => ⨅ q ∈ O, famInf M q) O ⟨hO, hp⟩ le_rfl
  · obtain ⟨O, hO⟩ := lt_iSup_iff.1 ha
    obtain ⟨⟨hO1, hO2⟩, hO⟩ := lt_iSup_iff.1 hO
    exact ⟨O, hO1, hO2, hO⟩

/-! ### The distance to `𝒦(E)` -/

/-- The families of the locally regular metrics. -/
def regFam (d : ℕ) : Set (FamLSC d) := {M | ∃ D : ExtMetric (Space d), IsLocallyRegular D ∧ D.fam = M}

theorem sandwich_nonempty : ∀ a ∈ regFam d, (sandwichSet (famMet a)).Nonempty := by
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨_, by rw [Loc12.famMet_of_fam hD]; exact fam_mem_sandwichSet hD⟩

theorem sandwich_compact : ∀ a ∈ regFam d, IsCompact (sandwichSet (famMet a)) := by
  rintro _ ⟨D, hD, rfl⟩
  rw [Loc12.famMet_of_fam hD]; exact isCompact_sandwichSet hD

theorem sandwich_closed (a : ℕ → FamLSC d) (a₀ : FamLSC d) (y : ℕ → FamLSC d) (y₀ : FamLSC d) (ha : ∀ k, a k ∈ regFam d) (ha₀ : a₀ ∈ regFam d)
    (hy : ∀ k, y k ∈ sandwichSet (famMet (a k))) (h : Tendsto a atTop (𝓝 a₀)) (h' : Tendsto y atTop (𝓝 y₀)) : y₀ ∈ sandwichSet (famMet a₀) := by
  choose D hD hDa using ha
  obtain ⟨D₀, hD₀, rfl⟩ := ha₀
  have e : ∀ k, famMet (a k) = D k := fun k => by rw [← hDa k, Loc12.famMet_of_fam (hD k)]
  simp only [e] at hy
  have h : Tendsto (fun k => (D k).fam) atTop (𝓝 D₀.fam) := h.congr fun k => (hDa k).symm
  rw [Loc12.famMet_of_fam hD₀]
  exact sandwich_limit hD₀ hD hy (tendsto_pi_nhds.1 h) (tendsto_pi_nhds.1 h')

theorem aemeasurable_dist_sandwich (m : MetricSpace (FamLSC d)) (hm : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) {Y : Type*}
    [MeasurableSpace Y] {μ : Measure Y} {E : Y → ExtMetric (Space d)} {x : Y → FamLSC d} (hE : AEMeasurable E μ) (hr : ∀ y, IsLocallyRegular (E y))
    (hx : AEMeasurable x μ) : AEMeasurable (fun y => @Metric.infDist _ m.toPseudoMetricSpace (x y) (sandwichSet (E y))) μ := by
  have := compactSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have h : AEMeasurable (fun y => @Metric.infDist _ m.toPseudoMetricSpace (x y) (sandwichSet (famMet (E y).fam))) μ :=
    aemeasurable_infDist_compatible m hm sandwich_nonempty sandwich_compact sandwich_closed (measurable_fam.comp_aemeasurable hE) hx
    fun y => ⟨E y, hr y, rfl⟩
  have e : ∀ y, famMet (E y).fam = E y := fun y => Loc12.famMet_of_fam (hr y)
  simp only [e] at h
  exact h

/-! ### The subsequence -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_limit_subseq (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf)
    (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ (χ : ℕ → ℕ) (M : FamLSC d),
      StrictMono χ → Tendsto (fun n => (S.dMet ξ (t (φ (χ n))) ω).fam) atTop (𝓝 M) → M ∈ sandwichSet (Dinf fun v => S.W v ω) := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  let _ := metrizableSpaceMetric (FamLSC d)
  have hmeas := fun s : ℝ≥0 => measurable_dMet_fam S hξ.le s
  obtain ⟨φ, hφ, ν, -, hlim⟩ := exists_subseq S (f := fun n ω => (S.dMet ξ (t n) ω).fam) fun n => hmeas (t n)
  have htφ := ht.comp hφ.tendsto_atTop
  have h1 := hDinf.eq_limit S (fun n => t (φ n)) ν htφ hlim
  have h2 : ∀ᵐ p ∂ν.toMeasure, p.2 ∈ sandwichSet (Dinf p.1) := by
    filter_upwards [h1, ae_good hd K hξ hq S htφ (fun n => hmeas (t (φ n))) hlim (g := id) continuous_id measurable_id] with p hp hp'
    obtain ⟨n, ω, hG, h⟩ := hp'
    rw [← hp]
    exact good_mem_sandwichSet hG h
  have hCm : ∀ c : FamLSC d, Measurable fun w => Metric.infDist c (sandwichSet (Dinf w)) := fun c => by
    have h : Measurable fun w => Metric.infDist c (sandwichSet (famMet (Dinf w).fam)) := measurable_infDist sandwich_nonempty sandwich_compact sandwich_closed (measurable_fam.comp hDinf.measurable) (measurable_const (a := c))
      fun w => ⟨Dinf w, hDinf.regular w, rfl⟩
    have e : ∀ w, famMet (Dinf w).fam = Dinf w := fun w => Loc12.famMet_of_fam (hDinf.regular w)
    simp only [e] at h
    exact h
  have h3 : TendstoInMeasure P (fun n ω => Metric.infDist (S.dMet ξ (t (φ n)) ω).fam (sandwichSet (Dinf fun v => S.W v ω))) atTop fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
    have h4 := tendsto_infDist_of_law S (fun n => hmeas (t (φ n))) hlim hCm h2 (by positivity : 0 < ε / 3)
    refine h4.congr fun n => congrArg P (ext fun ω => ?_)
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    rw [mul_div_cancel₀ _ (three_ne_zero)]
  obtain ⟨ψ, hψ, h4⟩ := h3.exists_seq_tendsto_ae
  refine ⟨fun n => φ (ψ n), hφ.comp hψ, h4.mono fun ω hω χ M hχ hM => ?_⟩
  have hK := hDinf.regular fun v => S.W v ω
  refine ((isCompact_sandwichSet hK).isClosed.mem_iff_infDist_zero ⟨_, fam_mem_sandwichSet hK⟩).2 ?_
  exact tendsto_nhds_unique (((Metric.continuous_infDist_pt _).tendsto M).comp hM) (hω.comp hχ.tendsto_atTop)

end NonposCharge.Proofs.Glo12
