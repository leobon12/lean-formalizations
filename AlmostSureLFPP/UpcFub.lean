import AlmostSureLFPP.UpcNear
import AlmostSureLFPP.UpcNoise
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.LmtReg
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.MdnTight
import AlmostSureLFPP.NerNear

/-!
# C4: closeness to `KUp` for the comparison family with the added noise

`near_prod`: on the product of the world `W'` and the space of the noise the pairs `(e^{ψg_i}·D(h'), path metric of the normalized `W'.cut + V(2^w·)` with the weight g_i)` are close to `KUp d (2Be^{ψ²σ²/2})` with probability `→ 1`. From J20 along subsequences, `near_fix` for almost every realization, and Fubini.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

local instance upcMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance upcBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

/-- Fubini and dominated convergence for null measurable sets -/
theorem prod_tendsto {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {S : ℕ → Set (Ω₁ × Ω₂)} (hS : ∀ n, NullMeasurableSet (S n) (P₁.prod P₂))
    (h : ∀ᵐ ω ∂P₁, Tendsto (fun n => P₂ (Prod.mk ω ⁻¹' S n)) atTop (𝓝 0)) : Tendsto (fun n => (P₁.prod P₂) (S n)) atTop (𝓝 0) := by
  have h1 : ∀ᵐ ω ∂P₁, ∀ n, P₂ (Prod.mk ω ⁻¹' toMeasurable (P₁.prod P₂) (S n)) = P₂ (Prod.mk ω ⁻¹' S n) := ae_all_iff.2 fun n =>
    (Measure.ae_ae_of_ae_prod (hS n).toMeasurable_ae_eq).mono fun ω hω => measure_congr hω
  have h2 : ∀ n, (P₁.prod P₂) (S n) = ∫⁻ ω, P₂ (Prod.mk ω ⁻¹' toMeasurable (P₁.prod P₂) (S n)) ∂P₁ := fun n => by
    rw [← measure_toMeasurable (S n), Measure.prod_apply (measurableSet_toMeasurable _ _)]
  simp only [h2]
  have h3 := tendsto_lintegral_of_dominated_convergence (μ := P₁) (F := fun n ω => P₂ (Prod.mk ω ⁻¹' toMeasurable (P₁.prod P₂) (S n))) (f := fun _ => 0) (fun _ => 1) (fun n => measurable_measure_prodMk_left (measurableSet_toMeasurable _ _))
    (fun n => Eventually.of_forall fun ω => prob_le_one) (by simp) (by
      filter_upwards [h, h1] with ω h h1
      simpa only [h1] using h)
  simpa using h3

theorem ae_ew {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), LowerSemicontinuous (expWeight ψ f (D (h ω))) ∧ (∀ p, ewLSC ψ f (D (h ω)) p = expWeight ψ f (D (h ω)) p) ∧ ewLSC ψ f (D (h ω)) = (D (addFun (h ω) f)).toEpigraph := by
  filter_upwards [Dir.ae_weyl hD hh, Lmt.ae_lsc hD P h hh] with ω h1 h2 f
  have h3 : ewLSC ψ f (D (h ω)) = ⟨expWeight ψ f (D (h ω)), h2 f⟩ := dite_eq_left (h2 f)
  refine ⟨h2 f, fun p => by rw [h3], ?_⟩
  rw [h3]
  exact lsc_ext fun p => (h1 f p).symm

theorem measurable_epi {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (f : C(Space d, ℝ)) : Measurable fun g => (D (addFun g f)).toEpigraph :=
  (LSCMetric.isEmbedding_toEpigraph.continuous.borel_measurable).comp ((Lim.measurable_D hD).comp (HigherDimLQGMetric.measurable_addFun_left f))

theorem measurable_nfld (ψ a : ℝ) : Measurable (nfld (d := d) ψ a) := ContinuousMap.measurable_iff_eval.2 fun x => (measurable_eval x).sub_const _

/-- the change of the unit -/
theorem nfld_unit {ψ a b B : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (hb : 0 < b) (h : a ≤ B * b) (Y X : C(Space d, ℝ)) (p : Space d × Space d) : pathMet ψ (nfld ψ b Y + X) p ≤ ENNReal.ofReal B * pathMet ψ (nfld ψ a Y + X) p := by
  have e : ∀ c, nfld ψ c Y + X = nfld ψ c (Y + X) := fun c => by unfold nfld; abel
  have hB : 0 ≤ B := by
    by_contra h'
    have := mul_neg_of_neg_of_pos (not_le.1 h') hb
    linarith
  rw [e, e, pathMet_nfld hψ ha, pathMet_nfld hψ hb, ← mul_assoc, ← ENNReal.ofReal_mul hB]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [← div_eq_mul_inv, le_div_iff₀ ha, inv_mul_le_iff₀ hb]
  linarith

theorem near_prod [NeZero d] (hd : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W' : World (d := d) P') (κ : Mollifier d)
    (hN : ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω))) {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {V : Ω₂ → C(Space d, ℝ)} {σ : ℝ} (hV : Micro P₂ V σ)
    {w b : ℕ → ℝ} (hw : Tendsto w atTop atTop) (hb : ∀ n, 0 < b n) {B : ℝ} (hB : 0 < B) (hbB : ∀ᶠ n in atTop, W'.med (some κ) ψ s (dep (w n)) ≤ B * b n) (g : ℕ → C(Space d, ℝ)) :
    Nr (P'.prod P₂) (KUp d (B * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)))) fun n p i =>
      (ewLSC ψ (g i) (D (W'.h p.1)), pLSC ψ (nfld ψ (b n) (W'.cut (some κ) (dep (w n)) p.1 + dil ((2 : ℝ) ^ (w n)) (V p.2)) + g i)) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : SecondCountableTopology (LSC d) := inferInstance
  have hψ := Lmt.psi_pos hD
  have hh := W'.isNormalizedLGF
  obtain ⟨ρ₀, hρ₀⟩ := HigherDimLQGMetric.l2b_exists_test_support_radius κ.1
  have hadm : W'.Adm (some κ) ρ₀ := by
    have hsupp : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ := closure_minimal (fun x hx => mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (hρ₀ x h))) Metric.isClosed_closedBall
    cases W' with
    | field _ _ => exact hsupp
    | noise _ _ _ _ => exact hsupp
  set a := W'.med (some κ) ψ s
  have ha : ∀ ε, 0 < a ε := (Mdn.main_a d hd ψ s hs P' W' (some κ) ρ₀ hadm).1
  obtain ⟨f, hf⟩ := Dir.main_g d hd W'.ker
  intro U hU hKU
  have hmeas : ∀ n, NullMeasurableSet {p : Ω' × Ω₂ | (fun i => (ewLSC ψ (g i) (D (W'.h p.1)), pLSC ψ (nfld ψ (b n) (W'.cut (some κ) (dep (w n)) p.1 + dil ((2 : ℝ) ^ (w n)) (V p.2)) + g i))) ∉ U} (P'.prod P₂) := fun n => by
    refine (AEMeasurable.of_eval fun i => ?_ : AEMeasurable (fun p : Ω' × Ω₂ => fun i => (ewLSC ψ (g i) (D (W'.h p.1)), pLSC ψ (nfld ψ (b n) (W'.cut (some κ) (dep (w n)) p.1 + dil ((2 : ℝ) ^ (w n)) (V p.2)) + g i))) (P'.prod P₂)).nullMeasurableSet_preimage hU.measurableSet.compl
    refine AEMeasurable.prodMk ?_ (Measurable.aemeasurable ?_)
    · refine ⟨fun p => (D (addFun (W'.h p.1) (g i))).toEpigraph, ((measurable_epi hD (g i)).comp hh.1.measurable).comp measurable_fst, ?_⟩
      exact Measure.quasiMeasurePreserving_fst.ae ((ae_ew hD hh).mono fun ω h1 => (h1 (g i)).2.2)
    · refine (Ner.measurable_pLSC ψ).comp (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
      exact ((((measurable_eval x).comp ((measurable_cut W' κ _).comp measurable_fst)).add ((measurable_eval _).comp (hV.gauss.measurable.comp measurable_snd))).sub_const _).add_const _
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hε : Tendsto (fun n => dep (w (ns n))) atTop Assembly.smallScales := ST.tendsto_smallScales.2 (tendsto_dep (hw.comp hns))
  obtain ⟨t, ht, H⟩ := (Dir.main d hd W'.ker f hf ψ q D hD P' W' rfl (some κ) ρ₀ hadm a ha).1 hN _ hε
  refine ⟨t, prod_tendsto (fun n => hmeas _) ?_⟩
  filter_upwards [H, Lmt.ae_good hD f P' W'.h hh, ae_ew hD hh] with ω h1 h2 h3
  have hns' := hns.comp ht.tendsto_atTop
  have hLim : Lim ψ 1 f (D (W'.h ω)) fun n => nfld ψ (a (dep (w (ns (t n))))) (W'.cut (some κ) (dep (w (ns (t n)))) ω) :=
    ⟨hψ, le_rfl, hf.dir, h2.length, h2.cont, fun i => ewLSC ψ (f i) (D (W'.h ω)), fun i => Ner.tendsto_ewLSC (h1 i), fun i p => by
      rw [inv_one, ENNReal.ofReal_one, one_mul, (h3 (f i)).2.1]; exact ⟨le_rfl, le_rfl⟩⟩
  have h4 := near_fix hd hLim hV (tendsto_two_rpow (hw.comp hns')) g (A := fun i => ewLSC ψ (g i) (D (W'.h ω))) (fun i p => by rw [(h3 (g i)).2.1, Lcz.W_apply _ (Lcz.reg hLim)]) hB
    (φ' := fun n => nfld ψ (b (ns (t n))) (W'.cut (some κ) (dep (w (ns (t n)))) ω)) ((hns'.eventually hbB).mono fun n hn X p => nfld_unit hψ (ha _) (hb _) hn _ X p) U hU hKU
  refine h4.congr fun n => ?_
  congr 1
  ext ω₂
  have e : ∀ i, nfld ψ (b (ns (t n))) (W'.cut (some κ) (dep (w (ns (t n)))) ω + dil ((2 : ℝ) ^ (w (ns (t n)))) (V ω₂)) + g i = nfld ψ (b (ns (t n))) (W'.cut (some κ) (dep (w (ns (t n)))) ω) + dil ((2 : ℝ) ^ (w (ns (t n)))) (V ω₂) + g i := fun i => by unfold nfld; abel
  simp only [mem_ofPred_eq, mem_preimage, e, Function.comp_apply]

end AlmostSureLFPP.Upc
