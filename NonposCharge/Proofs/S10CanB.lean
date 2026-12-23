import NonposCharge.Checks.S10
import NonposCharge.Proofs.S10Loc
import NonposCharge.Proofs.S10Lim

/-!
# Proposition 10.5 (`prop:canonsystem`): the laws `P_ω` are laws of regular pairs, measurability

The criteria `null_of_fam`, `map_apply_null`, `null_eq`, `measurable_law_iff` and the fields `canon_noise`, `canon_borel`, `canon_measurable_law` are proved here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

theorem std : StandardBorelSpace (FamLSC d) := by
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).1
  have := fun F : Polycube d => (lscOn_compact_metrizable F.1).2
  have hs : ∀ F : Polycube d, SecondCountableTopology (LSCOn F.1) := fun F => by
    let _ := metrizableSpaceMetric (LSCOn F.1); infer_instance
  have : CompactSpace (FamLSC d) := inferInstance
  have : MetrizableSpace (FamLSC d) := inferInstance
  have : BorelSpace (FamLSC d) := inferInstance
  infer_instance

/-- `(W, (D^F), (E^F))`. -/
def trip (p : Triple d) : Noise d × FamLSC d × FamLSC d := (p.1, p.2.1.fam, p.2.2.fam)

theorem measurable_trip : Measurable (trip (d := d)) :=
  measurable_fst.prodMk ((measurable_fam.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_fam.comp (measurable_snd.comp measurable_snd)))

/-- Criterion 1: a set which on regular pairs is given by a universally measurable set of families is null measurable for every law of regular pairs. -/
theorem null_of_fam {μ : Measure (Triple d)} [IsFiniteMeasure μ] (hr : ∀ᵐ p ∂μ, IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2)
    {Q : Set (Triple d)} {T : Set (Noise d × FamLSC d × FamLSC d)} (hT : IsUniversallyMeasurable T)
    (hQ : ∀ p : Triple d, IsLocallyRegular p.2.1 → IsLocallyRegular p.2.2 → (p ∈ Q ↔ trip p ∈ T)) : NullMeasurableSet Q μ := by
  have := Measure.isFiniteMeasure_map μ (trip (d := d))
  have h : NullMeasurableSet (trip ⁻¹' T) μ := (hT (μ.map trip)).preimage ⟨measurable_trip, Measure.AbsolutelyContinuous.rfl⟩
  refine h.congr ?_
  filter_upwards [hr] with p hp
  exact propext (hQ p hp.1 hp.2).symm

/-- Criterion 2: on an image law such a set has the measure of its preimage (no excess of the outer measure). -/
theorem map_apply_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Triple d} (hf : AEMeasurable f P)
    (hr : ∀ᵐ ω ∂P, IsLocallyRegular (f ω).2.1 ∧ IsLocallyRegular (f ω).2.2)
    {Q : Set (Triple d)} {T : Set (Noise d × FamLSC d × FamLSC d)} (hT : IsUniversallyMeasurable T)
    (hQ : ∀ p : Triple d, IsLocallyRegular p.2.1 → IsLocallyRegular p.2.2 → (p ∈ Q ↔ trip p ∈ T)) : P.map f Q = P (f ⁻¹' Q) := by
  have hm : MeasurableSet {p : Triple d | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2} :=
    ((measurable_fst.comp measurable_snd) measurableSet_isLocallyRegular).inter ((measurable_snd.comp measurable_snd) measurableSet_isLocallyRegular)
  have := Measure.isFiniteMeasure_map P f
  exact Measure.map_apply₀ hf (null_of_fam ((ae_map_iff hf hm).2 hr) hT hQ)

/-- `{D = E}`, used in 11.1, 12.1, 12.3 and in `IsUnequal`. -/
theorem null_eq {μ : Measure (Triple d)} [IsFiniteMeasure μ] (hr : ∀ᵐ p ∂μ, IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2) :
    NullMeasurableSet {p : Triple d | p.2.1 = p.2.2} μ := by
  have := std (d := d)
  have hT : MeasurableSet {t : Noise d × FamLSC d × FamLSC d | t.2.1 = t.2.2} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  refine null_of_fam hr (T := {t | t.2.1 = t.2.2}) (fun ν _ => hT.nullMeasurableSet) fun p h1 h2 => ⟨fun h => congrArg ExtMetric.fam h, fun h => ?_⟩
  have h' : p.2.1.fam = p.2.2.fam := h
  change p.2.1 = p.2.2
  rw [← famMet_fam h1, h', famMet_fam h2]

/-- With the corrected σ-algebra every measurable set of triples is, on the regular pairs, given by a Borel set of families: nothing else has become measurable there. -/
theorem exists_borel {s : Set (Triple d)} (hs : MeasurableSet s) : ∃ C : Set (Noise d × FamLSC d × FamLSC d), MeasurableSet C ∧
    ∀ p : Triple d, IsLocallyRegular p.2.1 → IsLocallyRegular p.2.2 → (p ∈ s ↔ trip p ∈ C) := by
  let R : Set (Triple d) := {p | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2}
  let j : R → Triple d := Subtype.val
  have ext1 : ∀ t : Set (ExtMetric (Space d)), MeasurableSet t → ∃ B : Set (FamLSC d), MeasurableSet B ∧ ∀ D, IsLocallyRegular D → (D ∈ t ↔ D.fam ∈ B) := by
    rintro t ⟨u, hu, rfl⟩
    exact ⟨{M | (M, True) ∈ u}, measurable_prodMk_right hu, fun D hD => by simp [hD]⟩
  have key : MeasurableSpace.comap j inferInstance ≤ MeasurableSpace.comap (trip ∘ j) inferInstance := by
    rw [← measurable_iff_comap_le]
    let _ : MeasurableSpace R := MeasurableSpace.comap (trip ∘ j) inferInstance
    have h0 : Measurable (trip ∘ j) := comap_measurable _
    have g1 : Measurable fun p : R => (trip (j p)).1 := measurable_fst.comp h0
    have g2 : Measurable fun p : R => (trip (j p)).2.1 := (measurable_fst.comp measurable_snd).comp h0
    have g3 : Measurable fun p : R => (trip (j p)).2.2 := (measurable_snd.comp measurable_snd).comp h0
    refine Measurable.prodMk g1 (Measurable.prodMk (f := fun p : R => (j p).2.1) (g := fun p : R => (j p).2.2) (fun t ht => ?_) fun t ht => ?_)
    · obtain ⟨B, hB, h⟩ := ext1 t ht
      have e : (fun p : R => (j p).2.1) ⁻¹' t = (fun p => ((trip ∘ j) p).2.1) ⁻¹' B := Set.ext fun p => h _ p.2.1
      rw [e]; exact g2 hB
    · obtain ⟨B, hB, h⟩ := ext1 t ht
      have e : (fun p : R => (j p).2.2) ⁻¹' t = (fun p => ((trip ∘ j) p).2.2) ⁻¹' B := Set.ext fun p => h _ p.2.2
      rw [e]; exact g3 hB
  obtain ⟨C, hC, h⟩ := key _ ⟨s, hs, rfl⟩
  exact ⟨C, hC, fun p h1 h2 => (Set.ext_iff.1 h ⟨p, h1, h2⟩).symm⟩

/-- So the field `measurable_law` of `IsScaleSystem` is the condition of the text: `ω ↦` law of `(W, (D^F), (E^F))` is Borel. -/
theorem measurable_law_iff {O : Type*} [MeasurableSpace O] {A : O → Measure (Triple d)}
    (hr : ∀ ω, ∀ᵐ p ∂A ω, IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2) : Measurable A ↔ Measurable fun ω => (A ω).map trip := by
  refine ⟨fun h => (Measure.measurable_map _ measurable_trip).comp h, fun h => Measure.measurable_of_measurable_coe _ fun s hs => ?_⟩
  obtain ⟨C, hC, hsC⟩ := exists_borel hs
  have e : (fun ω => A ω s) = fun ω => (A ω).map trip C := funext fun ω => by
    rw [Measure.map_apply measurable_trip hC]
    exact measure_congr ((hr ω).mono fun p hp => propext (hsC p hp.1 hp.2))
  rw [e]; exact (Measure.measurable_coe hC).comp h

/-- Measurability of a family of laws of `(W,X)` from the test integrals which define the topology of `NoiseLaw`. -/
theorem measurable_toMeasure {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ν : Z → NoiseLaw d X} [∀ a, IsProbabilityMeasure (ν a).toMeasure]
    (h : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × X →ᵇ ℝ), Measurable fun a => ∫ p, Φ (fun i => p.1 (v i), p.2) ∂(ν a).toMeasure) :
    Measurable fun a => (ν a).toMeasure := by
  let _ := metrizableSpaceMetric X
  have h1 : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (F : Set ((Fin m → ℝ) × X)), IsClosed F → Measurable fun a => (ν a).toMeasure.map (co v) F := by
    intro m v F hF
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) a => ∫⁻ q, (thickenedIndicator (hpos n) F q : ℝ≥0∞) ∂(ν a).toMeasure.map (co v)) (fun n => ?_) ?_
    · let Φ : (Fin m → ℝ) × X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun q => (thickenedIndicator (hpos n) F q : ℝ))
        (NNReal.continuous_coe.comp (thickenedIndicator (hpos n) F).continuous) 1 fun q => by
          rw [Real.norm_of_nonneg NNReal.zero_le_coe]; exact_mod_cast thickenedIndicator_le_one (hpos n) F q
      have e : (fun a => ∫⁻ q, (thickenedIndicator (hpos n) F q : ℝ≥0∞) ∂(ν a).toMeasure.map (co v)) =
          fun a => ENNReal.ofReal (∫ p, Φ (fun i => p.1 (v i), p.2) ∂(ν a).toMeasure) := funext fun a => by
        have : IsProbabilityMeasure ((ν a).toMeasure.map (co v)) := (Measure.isProbabilityMeasure_map_iff (measurable_co v).aemeasurable).2 inferInstance
        have e1 : ∫ p, Φ (fun i => p.1 (v i), p.2) ∂(ν a).toMeasure = ∫ q, Φ q ∂(ν a).toMeasure.map (co v) :=
          (integral_map (measurable_co v).aemeasurable Φ.continuous.aestronglyMeasurable).symm
        rw [e1, ofReal_integral_eq_lintegral_ofReal (Φ.integrable _) (ae_of_all _ fun q => NNReal.zero_le_coe)]
        refine lintegral_congr fun q => ?_
        change _ = ENNReal.ofReal ((thickenedIndicator (hpos n) F q : ℝ≥0) : ℝ)
        rw [ENNReal.ofReal_coe_nnreal]
      rw [e]; exact ENNReal.measurable_ofReal.comp (h m v Φ)
    · refine tendsto_pi_nhds.2 fun a => ?_
      have : IsProbabilityMeasure ((ν a).toMeasure.map (co v)) := (Measure.isProbabilityMeasure_map_iff (measurable_co v).aemeasurable).2 inferInstance
      exact tendsto_lintegral_thickenedIndicator_of_isClosed _ hF hpos tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d), Measurable fun a => (ν a).toMeasure.map (co v) := fun m v => by
    have : ∀ a, IsProbabilityMeasure ((ν a).toMeasure.map (co v)) := fun a => (Measure.isProbabilityMeasure_map_iff (measurable_co v).aemeasurable).2 inferInstance
    exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun F hF => h1 m v F hF
  have hs : IsCountablySpanning (measurableCylinders fun _ : WhiteNoiseIndex d => ℝ) :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, iUnion_const _⟩
  have ht : IsCountablySpanning {t : Set X | MeasurableSet t} := ⟨fun _ => univ, fun _ => MeasurableSet.univ, iUnion_const _⟩
  have hgen := generateFrom_prod_eq hs ht
  rw [generateFrom_measurableCylinders, MeasurableSpace.generateFrom_measurableSet] at hgen
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen (isPiSystem_measurableCylinders.prod MeasurableSpace.isPiSystem_measurableSet) ?_
  rintro _ ⟨c, hc, t, ht, rfl⟩
  obtain ⟨s, A, hA, rfl⟩ := (mem_measurableCylinders _).1 hc
  let e := s.equivFin
  have hm : Measurable fun (y : Fin s.card → ℝ) (i : s) => y (e i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hB := (hm hA).prod ht
  have h3 := (Measure.measurable_coe hB).comp (h2 s.card fun i => (e.symm i : WhiteNoiseIndex d))
  have h4 : (co fun i => (e.symm i : WhiteNoiseIndex d)) ⁻¹' (((fun (y : Fin s.card → ℝ) (i : s) => y (e i)) ⁻¹' A) ×ˢ t) = cylinder s A ×ˢ t := by
    ext p
    simp only [co, mem_preimage, mem_prod, mem_cylinder, Equiv.symm_apply_apply]
    rfl
  have h5 : (fun a => (ν a).toMeasure (cylinder s A ×ˢ t)) = fun a => (ν a).toMeasure.map (co fun i => (e.symm i : WhiteNoiseIndex d))
      (((fun (y : Fin s.card → ℝ) (i : s) => y (e i)) ⁻¹' A) ×ˢ t) := funext fun a => by rw [Measure.map_apply (measurable_co _) hB, h4]
  rw [h5]; exact h3

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- Properties of the limit law `𝐏_j(ω)`. -/
theorem ae_limit_law.{u} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {e : Env d} (he : e ∈ S.limitSet ξ) : ∀ᵐ p ∂(e.2.2 0).toMeasure,
      (IsLocallyRegular (famMet p.2.1) ∧ (famMet p.2.1).fam = psi p.2.1) ∧ IsLocallyRegular (famMet p.2.2) ∧ (famMet p.2.2).fam = psi p.2.2 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  obtain ⟨t, s, ht, hs, h⟩ := he
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (e.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hX : ∀ n, Measurable fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam) := fun n =>
    (measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))
  filter_upwards [ae_good hd K hξ hq S ht hX h0 (g := Prod.fst) continuous_fst measurable_fst,
    ae_good hd K hξ hq S hs hX h0 (g := Prod.snd) continuous_snd measurable_snd] with p h1 h2
  obtain ⟨n, ω, hD, hlim⟩ := h1
  obtain ⟨n', ω', hD', hlim'⟩ := h2
  have hM := tendsto_pi_nhds.1 hlim
  have hM' := tendsto_pi_nhds.1 hlim'
  exact ⟨⟨hD.isLocallyRegular hM, S10Loc.famMet_fam (hD.isLocallyRegular hM) (hD.isOuterLimit hM)⟩,
    hD'.isLocallyRegular hM', S10Loc.famMet_fam (hD'.isLocallyRegular hM') (hD'.isOuterLimit hM')⟩

/-- The map which defines `P_ω` is almost everywhere measurable, so `P_ω` is a probability measure. -/
theorem aemeasurable_canon (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {e : Env d} (he : e ∈ S.limitSet ξ) :
    AEMeasurable (fun p : Noise d × FamLSC d × FamLSC d => ((p.1, famMet p.2.1, famMet p.2.2) : Triple d)) (e.2.2 0).toMeasure := by
  have h := ae_limit_law hd hξ hq S he
  exact measurable_fst.aemeasurable.prodMk ((aemeasurable_famMet (measurable_fst.comp measurable_snd) (h.mono fun p hp => hp.1)).prodMk
    (aemeasurable_famMet (measurable_snd.comp measurable_snd) (h.mono fun p hp => hp.2)))

/-- The field `regular` of `IsScaleFamily` for the canonical scale family. -/
theorem canon_regular (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ω : S.limitSet ξ) : ∀ᵐ p ∂(S.canon ξ).law ω, IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2 := by
  have hm : MeasurableSet {p : Triple d | IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2} :=
    ((measurable_fst.comp measurable_snd) measurableSet_isLocallyRegular).inter
      ((measurable_snd.comp measurable_snd) measurableSet_isLocallyRegular)
  exact (ae_map_iff (aemeasurable_canon hd hξ hq S ω.2) hm).2 ((ae_limit_law hd hξ hq S ω.2).mono fun p hp => ⟨hp.1.1, hp.2.1⟩)

/-- The field `measurable_law` of `IsScaleSystem` for the canonical family. -/
theorem canon_measurable_law (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) : Measurable (S.canon ξ).law := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have := secondCountable_of_compact (FamLSC d)
  refine (measurable_law_iff fun ω => canon_regular hd hξ hq S ω).2 ?_
  have hg : Measurable fun p : Noise d × FamLSC d × FamLSC d => (p.1, psi p.2.1, psi p.2.2) :=
    measurable_fst.prodMk ((measurable_psi.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_psi.comp (measurable_snd.comp measurable_snd)))
  have e : (fun ω => ((S.canon ξ).law ω).map trip) = fun ω : S.limitSet ξ => (ω.1.2.2 0).toMeasure.map fun p => (p.1, psi p.2.1, psi p.2.2) := funext fun ω => by
    change ((ω.1.2.2 0).toMeasure.map _).map trip = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_trip.aemeasurable (aemeasurable_canon hd hξ hq S ω.2)]
    refine Measure.map_congr ?_
    filter_upwards [ae_limit_law hd hξ hq S ω.2] with p hp
    exact Prod.ext rfl (Prod.ext hp.1.2 hp.2.2)
  rw [e]
  have hγ : IsProbabilityMeasure (noiseLaw S) := inferInstance
  have hp : ∀ ω : S.limitSet ξ, IsProbabilityMeasure (ω.1.2.2 0).toMeasure := fun ω => isProbabilityMeasure_of_mem (snd_mem_of_mem_limitSet S hξ.le ω.2 0)
  have := (limitSet_compact hd hξ hq S).2.2.2.1
  refine (Measure.measurable_map _ hg).comp (measurable_toMeasure (ν := fun ω : S.limitSet ξ => ω.1.2.2 0) fun m v Φ => Continuous.measurable ?_)
  have hc : Continuous fun ω : S.limitSet ξ => ω.1.2.2 0 := (continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  exact continuous_iff_continuousAt.2 fun ω => noiseLaw_tendsto_iff.1 (hc.tendsto ω) m v Φ

/-- The field `noise` for the canonical family. -/
theorem canon_noise (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ) : IsWhiteNoise ((S.canon ξ).law ω) fun v p => p.1 v := by
  have hf := aemeasurable_canon hd hξ hq S ω.2
  have hW : Measurable fun ω v => S.W v ω := measurable_pi_iff.2 S.whiteNoise.measurable
  refine ⟨fun f => (measurable_pi_apply f).comp measurable_fst, fun {ι} _ f c => ?_⟩
  have hs : Measurable fun w : Noise d => ∑ i, c i * w (f i) := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply (f i))
  refine ⟨(hs.comp measurable_fst).aemeasurable, ?_⟩
  have h1 : ((S.canon ξ).law ω).map Prod.fst = P.map fun ω v => S.W v ω := by
    change ((ω.1.2.2 0).toMeasure.map _).map Prod.fst = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hf]
    exact snd_mem_of_mem_limitSet S hξ.le ω.2 0
  have h2 : ((S.canon ξ).law ω).map (fun p => ∑ i, c i * p.1 (f i)) = (((S.canon ξ).law ω).map Prod.fst).map fun w => ∑ i, c i * w (f i) :=
    (Measure.map_map hs measurable_fst).symm
  rw [h2, h1, Measure.map_map hs hW]
  exact (S.whiteNoise.hasLaw f c).map_eq

/-- The field `borel` for the canonical family. -/
theorem canon_borel (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) : StandardBorelSpace (S.limitSet ξ) := by
  obtain ⟨-, h1, h2, h3, -⟩ := limitSet_compact hd hξ hq S
  have := secondCountable_of_compact (S.limitSet ξ)
  let _ := metrizableSpaceMetric (S.limitSet ξ)
  have : PolishSpace (S.limitSet ξ) := inferInstance
  exact standardBorel_of_polish

end NonposCharge.Proofs.S10Can
