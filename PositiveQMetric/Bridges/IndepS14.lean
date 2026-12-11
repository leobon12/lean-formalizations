import PositiveQMetric.Bridges.IndepCanonical
import PositiveQMetric.S14.BridgedDensity
import PositiveQMetric.S14.BridgedLabels
import PositiveQMetric.S14.ArmEvents

/-!
# INDEP-1: §13.2's two independence inputs for the canonical limit

* `FineMixedFailureIndependenceInput` (`S14/BridgedDensity.lean`, SV-14.18 via
  Lemma 2.9): fine mixed-success failures `e24FineFailure` of annuli with
  pairwise disjoint fine footprints are independent.
  `FineMixedFailureIndependenceInput_holds` proves it from canonical fine blocks
  carrying these labels (`FineMixedFailureBlocksInput`), exactly as for E-24's
  labels.
* `SeparatedLabelIndependence` (`S14/BridgedLabels.lean`, SV-14.11's
  `ProductBound`, Lemma 13.7 item 1, text lines 3054–3060): the literal good and
  nice labels of lattice sites at mutual `ℓ^∞` distance `> R` are independent.
  `SeparatedLabelIndependence_holds` proves the exact hypothesis `hind` of
  `S14.meshCoreEventBound_of_literal_labels`, for every threshold `T`, annulus
  and level, and every `R ≥ 2ρ`, from canonical fine blocks of the lattice
  sites (`SeparatedEdgeBlocksInput`). The block of site `a` at level `m` has
  footprint `siteBox z r m ρ a`, the sup-norm box of radius `ρ r 2^{-m}` around
  its node, and carries the signed fine edge distances of `a` at level `m` and
  of the sites `w` with `|w - 2a|∞ ≤ 6` at level `m+1` ("for the two levels, use
  the larger fine-noise cutoff: the additional half-band needed for the finer
  metric remains in the same bounded spatial footprint", text lines 3057–3059).
  The literal labels are then read off the blocks (`reads_literalGood_compl`,
  `reads_niceEvent_compl`), and separated sites have disjoint boxes
  (`siteBox_disjoint`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLFPP HigherDimLFPP.Perc S14

/-! ### Universally measurable labels are read off the blocks -/

/-- SV-14.16 → `Reads`: a label that is (a.e.) the preimage of a universally
measurable set of block codes (the form produced by
`S14.allArm_success_universallyMeasurable`, Lemma A.8) is read off the blocks:
under the law of the limiting block it has a Borel version
(`S14.allArm_success_local_version`). -/
theorem CanonicalFineBlocks.reads_of_uMeasurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*} {foot : ι → Set (Rd d)} {cut : ι → ℝ}
    (B : CanonicalFineBlocks P foot cut) {bad : ι → Set Ω} (S : ι → Set FineBlockCode)
    (hS : ∀ i, LQGMetric.UMeasurableSet (S i)) (hbad : ∀ i, bad i =ᵐ[P] B.Y i ⁻¹' S i) :
    B.Reads bad := by
  intro i
  obtain ⟨A, hA, hpre, -⟩ :=
    S14.allArm_success_local_version P (B.Y i) (B.measurable_Y i) (hS i)
  exact ⟨A, hA, (hbad i).trans hpre⟩

/-! ### `FineMixedFailureIndependenceInput` -/

/-- **Named input (producers SV-11.2 + SV-12.13 + SV-14.15–16).** The pair
`(D, E)` carries one canonical fine block per annulus `(z, r)` with footprint
`e24Footprint U δ z r`, and for all coefficients the SV-14.17 fine label
`e24FineFailure` of the annulus is, up to a null set, a measurable function of
its own limiting block code. -/
def FineMixedFailureBlocksInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → LSCMetric (Fin d → ℝ))
    (hvalD : ∀ ω, Continuous (D ω).toExtMetric.val)
    (hvalE : ∀ ω, Continuous (E ω).toExtMetric.val) (ξ : ℝ)
    (G : Scale → Rd d → Rd d → Ω → ℝ) (hGc : ∀ r z ω, Continuous fun x => G r z x ω)
    (cD cE : ℝ → ℝ) (U : Set (Rd d)) (δ : ℝ) : Prop :=
  ∃ (cut : Rd d × Scale → ℝ)
    (B : CanonicalFineBlocks P (fun a : Rd d × Scale => e24Footprint U δ a.1 a.2) cut),
    ∀ ε' K' : ℝ, B.Reads fun a => e24FineFailure D E hvalD hvalE ξ G hGc cD cE ε' K' a.2 a.1

/-- **`FineMixedFailureIndependenceInput` holds for the canonical limit.** -/
theorem FineMixedFailureIndependenceInput_holds {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D E : Ω → LSCMetric (Fin d → ℝ)}
    {hvalD : ∀ ω, Continuous (D ω).toExtMetric.val}
    {hvalE : ∀ ω, Continuous (E ω).toExtMetric.val} {ξ : ℝ}
    {G : Scale → Rd d → Rd d → Ω → ℝ} {hGc : ∀ r z ω, Continuous fun x => G r z x ω}
    {cD cE : ℝ → ℝ} {U : Set (Rd d)} {δ : ℝ}
    (h : FineMixedFailureBlocksInput P D E hvalD hvalE ξ G hGc cD cE U δ) :
    FineMixedFailureIndependenceInput P D E hvalD hvalE ξ G hGc cD cE U δ := by
  obtain ⟨cut, B, hread⟩ := h
  intro ε' K' N r z hS
  exact B.iIndepSet (hread ε' K') (fun i => (z i, r i)) hS

/-! ### `SeparatedLabelIndependence` -/

/-- The spatial footprint of the lattice site `a` at level `m` of the annulus
`(z, r)`: the sup-norm box of radius `ρ r 2^{-m}` around its node. -/
def siteBox {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (ρ : ℝ) (a : Zd d) : Set (Rd d) :=
  {y | ‖WithLp.ofLp y - latNode z r m a‖ < ρ * (r * rscale m)}

/-- Sites at mutual `ℓ^∞` distance `> R ≥ 2ρ` have disjoint boxes. -/
theorem siteBox_disjoint {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {R : ℕ} (hR : 2 * ρ ≤ R) {a b : Zd d} (hab : ¬ WithinInf (R : ℤ) a b) :
    Disjoint (siteBox z r m ρ a) (siteBox z r m ρ b) := by
  rw [Set.disjoint_left]
  intro y ha hb
  simp only [siteBox, mem_ofPred_eq] at ha hb
  unfold WithinInf at hab
  push Not at hab
  obtain ⟨i, hi⟩ := hab
  set s : ℝ := r * rscale m with hs
  have hpos : 0 < ρ * s := lt_of_le_of_lt (norm_nonneg _) ha
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hspos : 0 < s := pos_of_mul_pos_right hpos hρ
  have hai : |WithLp.ofLp y i - latNode z r m a i| < ρ * s :=
    (norm_le_pi_norm (WithLp.ofLp y - latNode z r m a) i).trans_lt ha
  have hbi : |WithLp.ofLp y i - latNode z r m b i| < ρ * s :=
    (norm_le_pi_norm (WithLp.ofLp y - latNode z r m b) i).trans_lt hb
  have hdiff : latNode z r m a i - latNode z r m b i = s * ((a i : ℝ) - (b i : ℝ)) := by
    simp only [latNode, HigherDimLFPP.DGZ.latPt_apply, hs]
    ring
  have hint : (R : ℝ) + 1 ≤ |(a i : ℝ) - (b i : ℝ)| := by
    have h1 : (R : ℤ) + 1 ≤ |a i - b i| := hi
    have h2 : ((R : ℤ) + 1 : ℝ) ≤ ((|a i - b i| : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have htri : |latNode z r m a i - latNode z r m b i| < 2 * (ρ * s) := by
    have := abs_sub_le (latNode z r m a i) (WithLp.ofLp y i) (latNode z r m b i)
    rw [abs_sub_comm (latNode z r m a i) (WithLp.ofLp y i)] at this
    linarith
  rw [hdiff, abs_mul, abs_of_pos hspos] at htri
  have : s * ((R : ℝ) + 1) < s * (2 * ρ) := by
    calc s * ((R : ℝ) + 1) ≤ s * |(a i : ℝ) - (b i : ℝ)| :=
          mul_le_mul_of_nonneg_left hint hspos.le
      _ < 2 * (ρ * s) := htri
      _ = s * (2 * ρ) := by ring
  have h' := lt_of_mul_lt_mul_left this hspos.le
  linarith

/-- **Named input (producers SV-11.2 + SV-12.13 + SV-14.10 coordinates).** For
every annulus `(z, r)` and level `m`, canonical fine blocks indexed by the
lattice sites, with footprints `siteBox z r m ρ a`, carry every signed fine
edge distance (`fineEdgeNorm`) of the site `a` at level `m`, and of every site
`w` with `|w - 2a|∞ ≤ 6` at level `m + 1`, each as a measurable function of the
block code up to a null set. -/
def SeparatedEdgeBlocksInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ (z : Fin d → ℝ) (r : ℝ) (m : ℕ), ∃ (cut : Zd d → ℝ)
    (B : CanonicalFineBlocks P (siteBox z r m ρ) cut),
    (∀ a i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      fineEdgeNorm E ξ G cE z r m a i neg =ᵐ[P] fun ω => f (B.Y a ω)) ∧
    (∀ a w, WithinInf 6 w (2 • a) → ∀ i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      fineEdgeNorm E ξ G cE z r (m + 1) w i neg =ᵐ[P] fun ω => f (B.Y a ω))

/-- The code-space form of one literal good label. -/
theorem measurableSet_goodCode {d : ℕ} (insp : Prop) (f : Fin d → Bool → FineBlockCode → ℝ≥0∞)
    (hf : ∀ i neg, Measurable (f i neg)) (T : ℝ≥0∞) :
    MeasurableSet {c : FineBlockCode | ¬ insp ∨ ∀ i neg, f i neg c ≤ T} := by
  have : {c : FineBlockCode | ¬ insp ∨ ∀ i neg, f i neg c ≤ T} =
      {_c | ¬ insp} ∪ ⋂ i, ⋂ neg, f i neg ⁻¹' Iic T := by
    ext c; simp only [mem_ofPred_eq, mem_union, mem_iInter, mem_preimage, mem_Iic]
  rw [this]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun neg => hf i neg measurableSet_Iic)

/-- The literal good labels are read off blocks that carry their fine edges. -/
theorem reads_literalGood {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {foot : Zd d → Set (Rd d)} {cut : Zd d → ℝ} (B : CanonicalFineBlocks P foot cut)
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ)
    (h : ∀ a i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r m a i neg =ᵐ[P] fun ω => f (B.Y a ω)) :
    B.Reads fun a => literalGood Y T z r m a := by
  intro a
  choose f hf hYf using h a
  refine ⟨_, measurableSet_goodCode (WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0) f hf T, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ i neg, Y z r m a i neg ω = f i neg (B.Y a ω) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun neg => hYf i neg
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [hall] with ω hω
  simp only [literalGood, mem_ofPred_eq, mem_preimage, hω]

theorem reads_literalGood_compl {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {foot : Zd d → Set (Rd d)} {cut : Zd d → ℝ} (B : CanonicalFineBlocks P foot cut)
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ)
    (h : ∀ a i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r m a i neg =ᵐ[P] fun ω => f (B.Y a ω)) :
    B.Reads fun a => (literalGood Y T z r m a)ᶜ :=
  B.reads_compl (reads_literalGood B Y T z r m h)

/-- The nice labels (two consecutive levels) are read off blocks that carry
the fine edges of `a` at level `m` and of the sites near `2a` at level `m+1`. -/
theorem reads_niceEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {foot : Zd d → Set (Rd d)} {cut : Zd d → ℝ} (B : CanonicalFineBlocks P foot cut)
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ)
    (h0 : ∀ a i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r m a i neg =ᵐ[P] fun ω => f (B.Y a ω))
    (h1 : ∀ a w, WithinInf 6 w (2 • a) → ∀ i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r (m + 1) w i neg =ᵐ[P] fun ω => f (B.Y a ω)) :
    B.Reads fun a => niceEvent (literalGood Y T z r) m a := by
  intro a
  choose f hf hYf using h0 a
  choose g hg hYg using h1 a
  set A0 : Set FineBlockCode :=
    {c | ¬ WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0 ∨ ∀ i neg, f i neg c ≤ T} with hA0
  set A1 : Zd d → Set FineBlockCode := fun w =>
    ⋂ hw : WithinInf 6 w (2 • a),
      {c | ¬ WithinInf ((3 * 2 ^ (m + 1) : ℕ) : ℤ) w 0 ∨ ∀ i neg, g w hw i neg c ≤ T} with hA1
  have hm0 : MeasurableSet A0 := measurableSet_goodCode _ f hf T
  have hm1 : ∀ w, MeasurableSet (A1 w) := fun w =>
    MeasurableSet.iInter fun hw => measurableSet_goodCode _ (g w hw) (hg w hw) T
  refine ⟨A0 ∩ ⋂ w, A1 w, hm0.inter (MeasurableSet.iInter hm1), ?_⟩
  have hall0 : ∀ᵐ ω ∂P, ∀ i neg, Y z r m a i neg ω = f i neg (B.Y a ω) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun neg => hYf i neg
  have hall1 : ∀ᵐ ω ∂P, ∀ w (hw : WithinInf 6 w (2 • a)) i neg,
      Y z r (m + 1) w i neg ω = g w hw i neg (B.Y a ω) :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun hw =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun neg => hYg w hw i neg
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [hall0, hall1] with ω h0ω h1ω
  simp only [niceEvent, NiceSitesOf, literalGood, mem_ofPred_eq, mem_preimage, mem_inter_iff,
    mem_iInter, hA0, hA1, h0ω]
  refine and_congr Iff.rfl (forall_congr' fun w => forall_congr' fun hw => ?_)
  simp only [h1ω w hw]

theorem reads_niceEvent_compl {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {foot : Zd d → Set (Rd d)} {cut : Zd d → ℝ} (B : CanonicalFineBlocks P foot cut)
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ)
    (h0 : ∀ a i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r m a i neg =ᵐ[P] fun ω => f (B.Y a ω))
    (h1 : ∀ a w, WithinInf 6 w (2 • a) → ∀ i neg, ∃ f : FineBlockCode → ℝ≥0∞, Measurable f ∧
      Y z r (m + 1) w i neg =ᵐ[P] fun ω => f (B.Y a ω)) :
    B.Reads fun a => (niceEvent (literalGood Y T z r) m a)ᶜ :=
  B.reads_compl (reads_niceEvent B Y T z r m h0 h1)

/-- **`SeparatedLabelIndependence` holds for the canonical limit**, in exactly
the form of the hypothesis `hind` of `S14.meshCoreEventBound_of_literal_labels`:
for every separation `R ≥ 2ρ`, every threshold `T`, annulus `(z, r)` and level
`m`, the bad events of the literal good labels and of the nice labels at
`R`-separated sites are independent. -/
theorem SeparatedLabelIndependence_holds {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → LSCMetric (Fin d → ℝ)} {ξ : ℝ}
    {G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ} {cE : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : SeparatedEdgeBlocksInput P E ξ G cE ρ) (R : ℕ) (hR : 2 * ρ ≤ R) :
    ∀ T z r m,
      SeparatedLabelIndependence P
        (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R := by
  intro T z r m
  obtain ⟨cut, B, h0, h1⟩ := h z r m
  have hdisj : ∀ S : Finset (Zd d), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (R : ℤ) x y) →
      Pairwise fun j k : S => Disjoint (siteBox z r m ρ j.1) (siteBox z r m ρ k.1) :=
    fun S hS j k hjk => siteBox_disjoint z r m hρ hR
      (hS j.1 j.2 k.1 k.2 fun h => hjk (Subtype.ext h))
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · exact B.iIndepSet (reads_literalGood_compl B _ T z r m h0) (fun x : S => x.1) (hdisj S hS)
  · exact B.iIndepSet (reads_niceEvent_compl B _ T z r m h0 h1) (fun x : S => x.1)
      (hdisj S hS)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.CanonicalFineBlocks.reads_of_uMeasurable
#print axioms PositiveQMetric.Bridges.FineMixedFailureIndependenceInput_holds
#print axioms PositiveQMetric.Bridges.siteBox_disjoint
#print axioms PositiveQMetric.Bridges.reads_literalGood_compl
#print axioms PositiveQMetric.Bridges.reads_niceEvent_compl
#print axioms PositiveQMetric.Bridges.SeparatedLabelIndependence_holds
