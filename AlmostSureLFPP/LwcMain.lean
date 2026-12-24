import AlmostSureLFPP.LwcCore
import AlmostSureLFPP.DirLaw
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.SkelC3

/-!
# Step C5 (`Lwc`): the lower comparison

`core`: `LowRow` from `Cmp` (the comparison field is the convolution plus an independent micro-noise), the convergence of the comparison family and `S_∞`.
`main_a_ch : StC5ac d` (`q` the charge); `main_b : StC5b` (the plane).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ} [NeZero d]

/-- the unit `m`, with the value `1` where it is `0` -/
def pos1 (m : Scale → ℝ) (ε : Scale) : ℝ := if 0 < m ε then m ε else 1

omit [NeZero d] in
theorem convP_pos1 (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {m : Scale → ℝ} {φ : Scale → Ω → C(Space d, ℝ)}
    (H : ConvP P ψ m φ fun ω => D (h ω)) : ConvP P ψ (pos1 m) φ fun ω => D (h ω) := by
  intro ε hε
  obtain ⟨s, hs, h1⟩ := H ε hε
  have hm : ∀ᶠ n in atTop, 0 < m (ε (s n)) := by
    obtain ⟨ω, h2, p, hp, -⟩ := (h1.and (Dir.ae_fin hd hD P h hh)).exists
    obtain ⟨z, -, hz⟩ := h2.2 p
    filter_upwards [hz.eventually (isOpen_ne.mem_nhds hp)] with n hn
    by_contra hcon
    refine hn ?_
    change ENNReal.ofReal (m (ε (s n)))⁻¹ * _ = 0
    rw [ENNReal.ofReal_of_nonpos (inv_nonpos.2 (not_lt.1 hcon)), zero_mul]
  refine ⟨s, hs, h1.mono fun ω h2 => epi_congr h2 (hm.mono fun n hn => ?_)⟩
  simp only [pos1, ite_eq_left hn]

local instance lwmMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance lwmBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

omit [NeZero d] in
/-- `e^{ψf}·D(h)` is measurable -/
theorem aemeasurable_ewLSC {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (f : C(Space d, ℝ)) :
    AEMeasurable (fun ω => ewLSC ψ f (D (h ω))) P := by
  have h1 : Measurable fun ω => (D (addFun (h ω) f)).toEpigraph :=
    LSCMetric.isEmbedding_toEpigraph.continuous.measurable.comp ((Lim.measurable_D hD).comp ((HigherDimLQGMetric.measurable_addFun_left f).comp hh.1.measurable))
  refine h1.aemeasurable.congr ?_
  filter_upwards [Dir.ae_weyl hD hh] with ω hω
  have e : expWeight ψ f (D (h ω)) = ((D (addFun (h ω) f)).toEpigraph : Space d × Space d → ℝ≥0∞) := funext fun p => (hω f p).symm
  have hl : LowerSemicontinuous (expWeight ψ f (D (h ω))) := by rw [e]; exact (D (addFun (h ω) f)).toEpigraph.2
  exact Subtype.ext (funext fun p => ((Lim.ewLSC_apply hl p).trans (congrFun e p)).symm)

/-- **the lower comparison** -/
theorem core (hd : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hS : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W' : World (d := d) P') (o' : Option (Mollifier d)) {ρ₀ : ℝ} (ho : W'.Adm o' ρ₀) {ϱ : Mollifier d} {L σ : ℝ} (hC : Cmp W' o' L ϱ σ)
    (hW : ConvP P' ψ (W'.med o' ψ s) (W'.cut o') fun ω => D (W'.h ω)) : LowRow ψ s D ϱ W' o' L := by
  have hψ := Dir.pos_of_isLQGMetric hD
  intro B hB
  refine ⟨Real.exp (ψ * (Real.log B / ψ)) * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)), by positivity, fun {Ω} _ P _ h hh v b hv hb hvb f hf => ⟨Eventually.of_forall fun n => ?_, fun U hU hKU => ?_⟩⟩
  · exact (ContinuousMap.measurable_iff_eval.2 fun x => ((measurable_eval x).comp ((measurable_mollifiedField ϱ _).comp hh.1.measurable)).sub_const _).aemeasurable
  obtain ⟨Ω₂, _, P₂, _, N, hN, hlaw, hcm, hpair⟩ := hC
  have hW1 := convP_pos1 hd hD W'.isNormalizedLGF hW
  have ha : ∀ ε, 0 < pos1 (W'.med o' ψ s) ε := fun ε => by unfold pos1; split_ifs with h; exacts [h, one_pos]
  have hvb' : ∀ᶠ n in atTop, Real.log (b n) / ψ ≤ Real.log B / ψ + Real.log (pos1 (W'.med o' ψ s) (dep (v n + L))) / ψ := hvb.mono fun n hn => by
    have h1 : 0 < W'.med o' ψ s (dep (v n + L)) := pos_of_mul_pos_right ((hb n).trans_le hn) hB.le
    rw [pos1, ite_eq_left h1, ← add_div, ← Real.log_mul hB.ne' h1.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (hb n) hn) hψ.le
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hv.comp hns).eventually_gt_atTop 0)
  set m : ℕ → ℕ := fun k => ns (k + n₀) with hm
  have hmt : Tendsto m atTop atTop := hns.comp (tendsto_add_atTop_nat n₀)
  obtain ⟨g, hg, t, ht, H⟩ := conv hd hD W' o' ho ha hW1 hN hh (fun v hv => hlaw v hv P h hh) hcm hpair (v := fun k => v (m k)) (fun k => hn₀ _ (Nat.le_add_left _ _)) (hv.comp hmt)
  have H2 := conv_all hd hD (v := fun k => v (m (t k))) (l := fun k => Real.log (pos1 (W'.med o' ψ s) (dep (v (m (t k)) + L))) / ψ) hh (hS P h hh) hg H
  have hmt' : Tendsto (fun k => m (t k)) atTop atTop := hmt.comp ht.tendsto_atTop
  have hr : Tendsto (fun k => (2 : ℝ) ^ v (m (t k))) atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (hv.comp hmt')
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := inferInstance
  refine ⟨fun k => t k + n₀, Ner.tendsto_measure_zero (fun k => ?_) ?_⟩
  · have hT : ∀ i, AEMeasurable (fun ω => pLSC ψ (nfld ψ (b (m (t k))) (mollifiedField ϱ (dep (v (m (t k)))) (h ω)) + f i)) P := fun i => (Ner.measurable_pLSC ψ).comp_aemeasurable
      (ContinuousMap.measurable_iff_eval.2 fun x => (((measurable_eval x).comp ((measurable_mollifiedField ϱ _).comp hh.1.measurable)).sub_const _).add_const _).aemeasurable
    have h1 : AEMeasurable (fun ω i => (ewLSC ψ (f i) (D (h ω)), pLSC ψ (nfld ψ (b (m (t k))) (mollifiedField ϱ (dep (v (m (t k)))) (h ω)) + f i))) P := AEMeasurable.of_eval fun i => (aemeasurable_ewLSC hD hh (f i)).prodMk (hT i)
    exact h1.nullMeasurableSet_preimage hU.measurableSet.compl
  · filter_upwards [H2, hS P h hh, ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h1 h2 h3 h4
    have h5 := cluster hN hψ h3 (eucCont_of h4) h2 (X := fun k => mollifiedField ϱ (dep (v (m (t k)))) (h ω)) (lb := fun k => Real.log (b (m (t k))) / ψ) hr (hmt'.eventually hvb') h1 hf hU hKU
    exact h5.mono fun k hk hk' => hk' hk

omit [NeZero d] in
theorem exists_radius (κ : Mollifier d) : ∃ ρ₀ : ℝ, tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ := κ.1.hasCompactSupport.isCompact.isBounded.subset_closedBall 0

/-- **Step C5a for characteristic charges**, with no hypothesis -/
theorem main_a_ch (h3 : 3 ≤ d) (ϱ : Mollifier d) : ∃ (K : NoiseKernel d) (L : ℕ), ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
    ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'), W'.ker = some K → ConvP P' ψ (W'.med none ψ s) (W'.cut none) (fun ω => D (W'.h ω)) → LowRow ψ s D ϱ W' none L := by
  obtain ⟨K, L, σ, H⟩ := cmp_sharp h3 ϱ
  refine ⟨K, L, fun ψ q D s _ hc hD _ _ _ Ω' _ P' _ W' hk hW => core (by omega) hD (fun P _ h hh => Shl.main_ch d (by omega) ψ q D hc hD P h hh) W' none (ρ₀ := 0) ?_ (H P' W' hk) hW⟩
  cases W' with
  | field => simp [World.ker] at hk
  | noise => exact trivial

/-- **Step C5b** -/
theorem main_b : Skel.StC5b := by
  intro ϱ κ L hκ ψ q D s _ hD _ _ _ Ω' _ P' _ W' hk hW
  obtain ⟨σ, H⟩ := cmp_mol le_rfl ϱ κ L hκ
  obtain ⟨ρ₀, hρ₀⟩ := exists_radius κ
  refine core le_rfl hD (fun P _ h hh => Shl.main_two le_rfl ψ q D hD P h hh) W' (some κ) (ρ₀ := ρ₀) ?_ (H P' W' hk) hW
  cases W' <;> exact hρ₀

end AlmostSureLFPP.Lwc
