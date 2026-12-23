import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S15Tra
import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.Bridges.F0.Common

/-!
# Lemma 15.10 (`lem:pin`): change of the pinning

`tendstoInProb_of_seq`: the subsequence argument, for a function which is continuous along the given sequences only. The convergence for the sphere pinning is transferred to every probability space with the law of `(h_t, h)`
(`law_cut_field`); then `h^p_t = h_t - Z`, `h^p = h - Z` with the same `Z`, and `(c,D) ↦ cD` is continuous.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

local instance pinMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance pinBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

/-- Convergence in probability by almost sure subsequences. `X_i → X₀` in probability, and almost surely `Φ_{u_n} → Φ₀` for every sequence `u_n` with `X_{u_n} → X₀`. The `X_i` need not be measurable, the `Φ_i` are. -/
theorem tendstoInProb_of_seq {ι Ω E E' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    [TopologicalSpace E] [CompactSpace E] [MetrizableSpace E]
    [TopologicalSpace E'] [CompactSpace E'] [MetrizableSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    {X : ι → Ω → E} {X₀ : Ω → E} (h : TendstoInProb P X l X₀) {Φ : ι → Ω → E'} {Φ₀ : Ω → E'} (hm : ∀ i, Measurable (Φ i))
    (hΦ : ∀ᵐ ω ∂P, ∀ u : ℕ → ι, Tendsto u atTop l → Tendsto (fun n => X (u n) ω) atTop (𝓝 (X₀ ω)) → Tendsto (fun n => Φ (u n) ω) atTop (𝓝 (Φ₀ ω))) :
    TendstoInProb P Φ l Φ₀ := by
  let _ : MetricSpace E := metrizableSpaceMetric E
  let _ : MetricSpace E' := metrizableSpaceMetric E'
  intro U hU hdiag
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have h1 : TendstoInMeasure P (fun n => X (u n)) atTop X₀ :=
    (tendstoInProb_iff P _ _ _).1 fun V hV hV' => (h V hV hV').comp hu
  obtain ⟨ns, hns, h2⟩ := h1.exists_seq_tendsto_ae
  have h3 : ∀ᵐ ω ∂P, Tendsto (fun n => Φ (u (ns n)) ω) atTop (𝓝 (Φ₀ ω)) := by
    filter_upwards [hΦ, h2] with ω hω h2
    exact hω (fun n => u (ns n)) (hu.comp hns.tendsto_atTop) h2
  exact ⟨ns, (tendstoInProb_iff P _ _ _).2 (tendstoInMeasure_of_tendsto_ae (fun n => (hm _).aestronglyMeasurable) h3) U hU hdiag⟩

theorem tendsto_cutT_S15Pin : Tendsto cutT (𝓝[>] 0) atTop := by
  refine tendsto_real_toNNReal_atTop.comp ?_
  simp only [one_div]
  exact (Real.tendsto_logb_atTop one_lt_two).comp tendsto_inv_nhdsGT_zero

/-- `D_f` as an element of `LSC`. -/
def plE (ξ : ℝ) (f : C(Space d, ℝ)) : LSC d := ⟨fun p => plDist ξ f p.1 p.2, (continuous_plDist ξ f.continuous).lowerSemicontinuous⟩

/-- `f ↦ D_f` is a Borel map from the continuous functions to `LSC`. -/
theorem measurable_plE (ξ : ℝ) : Measurable (plE (d := d) ξ) := by
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K _ => ?_
  obtain ⟨t, hts, htc, hst⟩ := (IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have h : ∀ f : C(Space d, ℝ), ⨅ p ∈ K, plE ξ f p = ⨅ p ∈ t, plDist ξ f p.1 p.2 := fun f => by
    refine le_antisymm (le_iInf₂ fun p hp => iInf₂_le p (hts hp)) (le_iInf₂ fun p hp => ?_)
    have hcl : IsClosed {q : Space d × Space d | ⨅ p ∈ t, plDist ξ f p.1 p.2 ≤ plDist ξ f q.1 q.2} :=
      isClosed_le continuous_const (continuous_plDist ξ f.continuous)
    exact closure_minimal (fun q hq => iInf₂_le (f := fun (p : Space d × Space d) (_ : p ∈ t) => plDist ξ f p.1 p.2) q hq) hcl (hst hp)
  simp only [h]
  refine Measurable.biInf t htc fun p _ => ?_
  simp only [fun f : C(Space d, ℝ) => plDist_eq_ofReal ξ f.continuous p.1 p.2]
  exact (HigherDimLFPP.measurable_lfppDistOn_continuousMap isOpen_univ ξ p.1 p.2).ennreal_ofReal

theorem continuous_scaleE_right {c : ℝ} (hc : 0 < c) : Continuous (scaleE (d := d) c) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_scaleE hc tendsto_const_nhds tendsto_id

variable [NeZero d] {K : NoiseKernel d}

theorem approxP_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (ω : Ω) :
    S.approxP pin ξ ε ω = scaleE (S.a ξ (cutT ε))⁻¹ (plE ξ (S.hcut pin ε ω)) := rfl

theorem inv_a_pos {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) : 0 < (S.a ξ t)⁻¹ :=
  inv_pos.2 (S.a_pos hξ t)

/-- `a_t^{-1} D_{h^p_t}` is a random element of `LSC`. -/
theorem measurable_approxP {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ε : ℝ) :
    Measurable (S.approxP pin ξ ε) :=
  (continuous_scaleE_right (inv_a_pos hξ S _)).measurable.comp ((measurable_plE ξ).comp (S.measurable_hcut pin ε))

/-- The convergence for the sphere pinning, on every probability space. -/
theorem sphere_convergence (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLimitMetric K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    TendstoInProb P (fun ε : ℝ => S.approxP .sphere ξ ε) (𝓝[>] 0) (fun ω => (D (S.hp .sphere ω)).toEpigraph) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := inferInstance
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  intro U hU hdiag
  refine ((hD.2 S₀ U hU hdiag).comp tendsto_cutT_S15Pin).congr fun ε => ?_
  let F : C(Space d, ℝ) × Distribution d → LSC d × LSC d := fun q => (scaleE (S.a ξ (cutT ε))⁻¹ (plE ξ q.1), (D q.2).toEpigraph)
  have hF : Measurable F := ((continuous_scaleE_right (inv_a_pos hξ S _)).measurable.comp ((measurable_plE ξ).comp measurable_fst)).prodMk
    ((LSCMetric.measurable_toEpigraph.comp hD.1.measurable).comp measurable_snd)
  have hs : MeasurableSet (F ⁻¹' Uᶜ) := hF hU.measurableSet.compl
  have h := congrArg (fun μ => μ (F ⁻¹' Uᶜ)) (law_cut_field hd S₀ S .sphere ε)
  rw [Measure.map_apply ((S₀.measurable_hcut _ _).prodMk (S₀.measurable_hp _)) hs, Measure.map_apply ((S.measurable_hcut _ _).prodMk (S.measurable_hp _)) hs] at h
  refine Eq.trans (congrArg P₀ (ext fun ω => ?_)) h
  have he : S₀.approx ξ (cutT ε) ω = scaleE (S.a ξ (cutT ε))⁻¹ (plE ξ (S₀.hcut .sphere ε ω)) := by
    refine Appendix.EpigraphFun.ext fun p => ?_
    rw [S.a_eq S₀, Setup.approx_apply, ← plDist_eq ξ (S₀.ht (cutT ε) ω).continuous]
    rfl
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, F, he]
  rfl

/-- `Z` with `h^p_t = h_t - Z` and `h^p = h - Z`. -/
def pinZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ω : Ω) : ℝ := S.pinConst pin ω - S.pinConst .sphere ω

theorem hcut_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ε : ℝ) (ω : Ω) (x : Space d) :
    S.hcut pin ε ω x = S.hcut .sphere ε ω x + -pinZ S pin ω := by
  change S.sharp (cutT ε) ω x + (S.g ω x - S.pinConst pin ω) = S.sharp (cutT ε) ω x + (S.g ω x - S.pinConst .sphere ω) + -(S.pinConst pin ω - S.pinConst .sphere ω)
  ring

theorem hp_eq_addConst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ω : Ω) :
    S.hp pin ω = addConst (S.hp .sphere ω) (-pinZ S pin ω) := by
  rw [S.hp_eq pin, S.hp_eq .sphere, addConst_addConst]
  congr 1
  rw [pinZ]; ring

theorem approxP_eq_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (ω : Ω) :
    S.approxP pin ξ ε ω = scaleE (Real.exp (ξ * -pinZ S pin ω)) (S.approxP .sphere ξ ε ω) := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  change _ * plDist ξ (S.hcut pin ε ω) p.1 p.2 = _ * (_ * plDist ξ (S.hcut .sphere ε ω) p.1 p.2)
  rw [plDist_eq ξ (S.hcut pin ε ω).continuous, plDist_eq ξ (S.hcut .sphere ε ω).continuous,
    show (S.hcut pin ε ω : Space d → ℝ) = fun x => S.hcut .sphere ε ω x + -pinZ S pin ω from funext (hcut_eq_sub S pin ε ω),
    Bridges.weightedDistanceIn_add_const ξ (S.hcut .sphere ε ω).continuous, mul_left_comm]

/-- **Lemma 15.10** (`lem:pin`): `a_t^{-1} D_{h^p_t} → D_{h^p}` in probability in `LSC`, for every pinning `p` and on every probability space. -/
theorem pinned_convergence (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLimitMetric K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    TendstoInProb P (fun ε : ℝ => S.approxP pin ξ ε) (𝓝[>] 0) (fun ω => (D (S.hp pin ω)).toEpigraph) := by
  have := S.isProbabilityMeasure
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  refine tendstoInProb_of_seq (sphere_convergence hd hξ hD S) (measurable_approxP hξ S pin) ?_
  have h2 : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (S.hp .sphere ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (S.hp .sphere ω) (x, y) :=
    IsLGFPlusCont.of_type hd K (fun η => ∀ (c : ℝ) (x y : Space d), D (addConst η c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D η (x, y))
      (fun P _ η hη => hD.1.addConst P η hη) P _ (S.isLGFPlusCont_hp .sphere)
  filter_upwards [h2] with ω hω u _ hlim
  have he : (D (S.hp pin ω)).toEpigraph = scaleE (Real.exp (ξ * -pinZ S pin ω)) (D (S.hp .sphere ω)).toEpigraph :=
    Appendix.EpigraphFun.ext fun p => by rw [hp_eq_addConst S pin ω]; exact hω _ p.1 p.2
  rw [he]
  simp only [approxP_eq_scale S pin]
  exact tendsto_scaleE (Real.exp_pos _) tendsto_const_nhds hlim

end NonposCharge.Proofs
