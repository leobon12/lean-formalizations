import PositiveQMetric.Bridges.IndepIntrinsicOpen
import PositiveQMetric.Bridges.IndepRepaired
import PositiveQMetric.S12.EnvelopeRegularization

/-!
# INDEP-1: the repaired input from rational arrays on open sets (`ArrayBlocks`)

An enhanced limit identifies internal distances on **open** sets at **rational** pairs
(Proposition 12.11 / SV-12.4; on the noise-keeping coupling, PR-SV-11's `ae_code`). Proposition
12.11's reconstruction ((12.6), `bridged_weighted_intrinsic_eq_rationalEnvelope`) recovers the
internal metric at every pair of points of the open set as the lower envelope of these values.

`ArrayBlocks P fineD fineE U δ` is the repaired named input in exactly this form. Per rational
annulus it gives:
* a fine block (`FineBlockLimit` on the footprints `e24Footprint U δ z r`);
* open sets `U0 ⊇ testBand` and `Uj ⊇ workingExhaustion j` inside the working annulus;
* measurable decoders from the block code to rational-pair arrays;
* almost surely, the lower envelopes of the decoded arrays (`envArr`, S12's `arrayLowerEnvelope`
  on `(Fin d → ℝ)²`) equal the internal metrics of the fine metrics on `U0` and `Uj`.

The test data are decoded by envelopes and Lipschitz regularizations (`decA`, `decK`; S12's
`lipschitzEnvelope`), plus a continuous penalty forcing connector endpoints into the compact
`workingExhaustion j`. They satisfy the inequality-form sandwich of `IndepIntrinsicOpen.lean`:
* `ArrayBlocks.mixedSuccess_of_test` (I');
* `ArrayBlocks.test_of_mixedSuccess` (S');
* `ArrayBlocks.iIndepSet_bad`: intrinsic failures (with their null sets) of disjoint rational
  annuli are independent.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open HigherDimLFPP S14

variable {d : ℕ}

/-! ### Rational arrays and their envelopes on `(Fin d → ℝ)²` -/

abbrev RatPair (d : ℕ) : Type := (Fin d → ℚ) × (Fin d → ℚ)

/-- Rational-pair arrays. -/
abbrev RatArr (d : ℕ) : Type := RatPair d → ℝ≥0∞

/-- The rational pair as a point pair. -/
def qPair (pq : RatPair d) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => (pq.1 i : ℝ), fun i => (pq.2 i : ℝ))

/-- The lower envelope of an array. -/
def envArr (a : RatArr d) (x y : Fin d → ℝ) : ℝ≥0∞ := S12.arrayLowerEnvelope qPair a (x, y)

/-- The Lipschitz regularizations of an array. -/
def lipArr (a : RatArr d) (k : ℕ) (x y : Fin d → ℝ) : ℝ≥0∞ :=
  S12.lipschitzEnvelope qPair a k (x, y)

theorem envArr_eq_iSup (a : RatArr d) (x y : Fin d → ℝ) : envArr a x y = ⨆ k, lipArr a k x y :=
  S12.arrayLowerEnvelope_eq_iSup_lipschitzEnvelope _ _ _

theorem continuous_lipArr (a : RatArr d) (k : ℕ) :
    Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => lipArr a k xy.1 xy.2) :=
  S12.continuous_lipschitzEnvelope qPair a k

theorem monotone_lipArr (a : RatArr d) (x y : Fin d → ℝ) : Monotone (fun k => lipArr a k x y) :=
  S12.monotone_lipschitzEnvelope qPair a (x, y)

theorem lowerSemicontinuous_envArr (a : RatArr d) :
    LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => envArr a xy.1 xy.2) := by
  have h : (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => envArr a xy.1 xy.2) =
      fun xy => ⨆ k, lipArr a k xy.1 xy.2 := funext fun xy => envArr_eq_iSup a xy.1 xy.2
  rw [h]
  exact lowerSemicontinuous_iSup fun k => (continuous_lipArr a k).lowerSemicontinuous

theorem measurable_lipArr (k : ℕ) :
    Measurable (fun p : RatArr d × ((Fin d → ℝ) × (Fin d → ℝ)) => lipArr p.1 k p.2.1 p.2.2) := by
  unfold lipArr S12.lipschitzEnvelope
  refine Measurable.min measurable_const (Measurable.iInf fun i => ?_)
  refine ((measurable_pi_apply i).comp measurable_fst).add (measurable_const.mul ?_)
  have hc : Continuous fun p : RatArr d × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      edist (p.2.1, p.2.2) (qPair i) :=
    (continuous_snd.fst.prodMk continuous_snd.snd).edist continuous_const
  exact hc.measurable

theorem measurable_envArr :
    Measurable (fun p : RatArr d × ((Fin d → ℝ) × (Fin d → ℝ)) => envArr p.1 p.2.1 p.2.2) := by
  have h : (fun p : RatArr d × ((Fin d → ℝ) × (Fin d → ℝ)) => envArr p.1 p.2.1 p.2.2) =
      fun p => ⨆ k, lipArr p.1 k p.2.1 p.2.2 := funext fun p => envArr_eq_iSup _ _ _
  rw [h]
  exact Measurable.iSup fun k => measurable_lipArr k

/-! ### The compact penalty -/

/-- Continuous approximants of the penalty that is `⊤` off `K × K`. -/
def penK (K : Set (Fin d → ℝ)) (k : ℕ) (x y : Fin d → ℝ) : ℝ≥0∞ :=
  (k : ℝ≥0∞) * Metric.infEDist (x, y) (K ×ˢ K)

theorem continuous_penK (K : Set (Fin d → ℝ)) (k : ℕ) :
    Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => penK K k xy.1 xy.2) := by
  unfold penK
  exact (ENNReal.continuous_const_mul (by simp)).comp Metric.continuous_infEDist

theorem monotone_penK (K : Set (Fin d → ℝ)) (x y : Fin d → ℝ) :
    Monotone (fun k => penK K k x y) := fun k l hkl =>
  mul_le_mul' (by exact_mod_cast hkl) le_rfl

theorem iSup_penK_of_mem {K : Set (Fin d → ℝ)} {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ⨆ k, penK K k x y = 0 := by
  have h0 : Metric.infEDist (x, y) (K ×ˢ K) = 0 := Metric.infEDist_zero_of_mem ⟨hx, hy⟩
  simp [penK, h0]

theorem iSup_penK_of_not_mem {K : Set (Fin d → ℝ)} (hK : IsClosed K) {x y : Fin d → ℝ}
    (hxy : ¬ (x ∈ K ∧ y ∈ K)) : ⨆ k, penK K k x y = ⊤ := by
  have hpos : Metric.infEDist (x, y) (K ×ˢ K) ≠ 0 := by
    intro h0
    have hcl : (x, y) ∈ closure (K ×ˢ K) := Metric.mem_closure_iff_infEDist_zero.mpr h0
    rw [(hK.prod hK).closure_eq] at hcl
    exact hxy hcl
  refine top_unique (le_of_forall_lt fun c hc => ?_)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c < (k : ℝ≥0∞) * Metric.infEDist (x, y) (K ×ˢ K) := by
    have : Tendsto (fun k : ℕ => (k : ℝ≥0∞) * Metric.infEDist (x, y) (K ×ˢ K)) atTop (𝓝 ⊤) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ≥0∞)) atTop (𝓝 ⊤) := ENNReal.tendsto_nat_nhds_top
      have h2 := ENNReal.Tendsto.mul_const h1 (Or.inl ENNReal.top_ne_zero)
        (b := Metric.infEDist (x, y) (K ×ˢ K))
      rwa [ENNReal.top_mul hpos] at h2
    exact (this.eventually (lt_mem_nhds hc)).exists
  exact lt_of_lt_of_le hk (le_iSup (fun k => penK K k x y) k)

/-! ### The decoded test data -/

/-- Decoded arm metric. -/
def decA (a : RatArr d) : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ := fun x y => envArr a x y

/-- Decoded connector approximants on the `j`-th set, penalized off `K j`. -/
def decK (arr : ℕ → RatArr d) (K : ℕ → Set (Fin d → ℝ)) :
    ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ :=
  fun j k x y => lipArr (arr j) k x y + penK (K j) k x y

theorem eKlim_decK (arr : ℕ → RatArr d) (K : ℕ → Set (Fin d → ℝ)) (j : ℕ) (x y : Fin d → ℝ) :
    eKlim (decK arr K) j x y = envArr (arr j) x y + ⨆ k, penK (K j) k x y := by
  unfold eKlim decK
  rw [envArr_eq_iSup]
  exact (ENNReal.iSup_add_iSup_of_monotone (monotone_lipArr _ x y) (monotone_penK _ x y)).symm

/-! ### The named input -/

/-- **The repaired named input, array form.** -/
structure ArrayBlocks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fineD fineE : RatAnnulus d → Ω → ExtMetric (Fin d → ℝ)) (U : Set (Rd d)) (δ : ℝ) where
  blocks : FineBlockLimit P (fun a : RatAnnulus d => e24Footprint U δ a.center a.radius)
  U0 : RatAnnulus d → Set (Fin d → ℝ)
  Uj : RatAnnulus d → ℕ → Set (Fin d → ℝ)
  band_sub : ∀ a, testBand (WithLp.ofLp a.center) a.radius ⊆ U0 a
  U0_sub : ∀ a, U0 a ⊆ workingAnnulus (WithLp.ofLp a.center) a.radius
  K_sub : ∀ a j, workingExhaustion (WithLp.ofLp a.center) a.radius j ⊆ Uj a j
  Uj_sub : ∀ a j, Uj a j ⊆ workingAnnulus (WithLp.ofLp a.center) a.radius
  ΦD0 : RatAnnulus d → FineBlockCode → RatArr d
  ΦE0 : RatAnnulus d → FineBlockCode → RatArr d
  ΦE : RatAnnulus d → ℕ → FineBlockCode → RatArr d
  meas_ΦD0 : ∀ a, Measurable (ΦD0 a)
  meas_ΦE0 : ∀ a, Measurable (ΦE0 a)
  meas_ΦE : ∀ a j, Measurable (ΦE a j)
  ident : ∀ a : RatAnnulus d, ∀ᵐ ω ∂P,
    (∀ x ∈ U0 a, ∀ y ∈ U0 a, envArr (ΦD0 a (blocks.Y a ω)) x y =
      internalEDist ((fineD a ω).pt '' U0 a) ((fineD a ω).pt x) ((fineD a ω).pt y)) ∧
    (∀ x ∈ U0 a, ∀ y ∈ U0 a, envArr (ΦE0 a (blocks.Y a ω)) x y =
      internalEDist ((fineE a ω).pt '' U0 a) ((fineE a ω).pt x) ((fineE a ω).pt y)) ∧
    (∀ j, ∀ x ∈ Uj a j, ∀ y ∈ Uj a j, envArr (ΦE a j (blocks.Y a ω)) x y =
      internalEDist ((fineE a ω).pt '' Uj a j) ((fineE a ω).pt x) ((fineE a ω).pt y))

namespace ArrayBlocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {fineD fineE : RatAnnulus d → Ω → ExtMetric (Fin d → ℝ)} {U : Set (Rd d)} {δ : ℝ}

/-- The compact exhaustion of a rational annulus. -/
def Kex (_I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (j : ℕ) : Set (Fin d → ℝ) :=
  workingExhaustion (WithLp.ofLp a.center) a.radius j

theorem isClosed_Kex (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (j : ℕ) :
    IsClosed (I.Kex a j) := by
  unfold Kex workingExhaustion
  exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

/-- Decoded test data of a code. -/
def dA (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (c : FineBlockCode) :=
  decA (I.ΦD0 a c)
def eA (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (c : FineBlockCode) :=
  decA (I.ΦE0 a c)
def eK (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (c : FineBlockCode) :=
  decK (fun j => I.ΦE a j c) (I.Kex a)

/-- The identification event of one annulus. -/
def Ident (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (ω : Ω) : Prop :=
  (∀ x ∈ I.U0 a, ∀ y ∈ I.U0 a, envArr (I.ΦD0 a (I.blocks.Y a ω)) x y =
      internalEDist ((fineD a ω).pt '' I.U0 a) ((fineD a ω).pt x) ((fineD a ω).pt y)) ∧
    (∀ x ∈ I.U0 a, ∀ y ∈ I.U0 a, envArr (I.ΦE0 a (I.blocks.Y a ω)) x y =
      internalEDist ((fineE a ω).pt '' I.U0 a) ((fineE a ω).pt x) ((fineE a ω).pt y)) ∧
    (∀ j, ∀ x ∈ I.Uj a j, ∀ y ∈ I.Uj a j, envArr (I.ΦE a j (I.blocks.Y a ω)) x y =
      internalEDist ((fineE a ω).pt '' I.Uj a j) ((fineE a ω).pt x) ((fineE a ω).pt y))

theorem ae_ident (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) :
    ∀ᵐ ω ∂P, I.Ident a ω := I.ident a

/-- The intrinsic failure of a rational annulus, with the null event of failed identification. -/
def bad (I : ArrayBlocks P fineD fineE U δ) (ε A C : ℝ) (a : RatAnnulus d) : Set Ω :=
  {ω | ¬ IntrinsicSuccess (I.dA a (I.blocks.Y a ω)) (I.eA a (I.blocks.Y a ω))
      (I.eK a (I.blocks.Y a ω)) ε A C (WithLp.ofLp a.center) a.radius} ∪
    {ω | ¬ I.Ident a ω}

/-- Universal measurability of the decoded intrinsic failure set in the code. -/
theorem uMeasurableSet_failure (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d)
    (ε A C : ℝ) : LQGMetric.UMeasurableSet {c : FineBlockCode | ¬ IntrinsicSuccess (I.dA a c)
      (I.eA a c) (I.eK a c) ε A C (WithLp.ofLp a.center) a.radius} := by
  have hdec : ∀ (Φ : FineBlockCode → RatArr d), Measurable Φ →
      Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        decA (Φ p.1) p.2.1 p.2.2) := by
    intro Φ hΦ
    have hm : Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) => (Φ p.1, p.2)) :=
      (hΦ.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_envArr (d := d)).comp hm
    exact h
  have hAt : ∀ c, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
      I.dA a c xy.1 xy.2) := fun c => lowerSemicontinuous_envArr _
  have hAm : Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      I.dA a p.1 p.2.1 p.2.2) := hdec _ (I.meas_ΦD0 a)
  have hEt : ∀ c, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
      I.eA a c xy.1 xy.2) := fun c => lowerSemicontinuous_envArr _
  have hEm : Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      I.eA a p.1 p.2.1 p.2.2) := hdec _ (I.meas_ΦE0 a)
  have hKt : ∀ c j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) =>
      I.eK a c j n xy.1 xy.2) := fun c j n =>
    (continuous_lipArr _ n).add (continuous_penK _ n)
  have hKm : ∀ j n, Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      I.eK a p.1 j n p.2.1 p.2.2) := by
    intro j n
    have h1 : Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        lipArr (I.ΦE a j p.1) n p.2.1 p.2.2) :=
      (measurable_lipArr n).comp (((I.meas_ΦE a j).comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun p : FineBlockCode × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        penK (I.Kex a j) n p.2.1 p.2.2) :=
      (continuous_penK _ n).measurable.comp measurable_snd
    exact h1.add h2
  have hKmono : ∀ c j x y, Monotone (fun n => I.eK a c j n x y) := fun c j x y =>
    (monotone_lipArr _ x y).add (monotone_penK _ x y)
  exact uMeasurableSet_intrinsicFailure (I.dA a) (I.eA a) (I.eK a) hAt hAm hEt hEm hKt hKm hKmono
    ε A C _ _

/-- **Independence of the intrinsic fine labels on disjoint footprints.** -/
theorem iIndepSet_bad [IsProbabilityMeasure P] (I : ArrayBlocks P fineD fineE U δ)
    (ε A C : RatAnnulus d → ℝ) {N : ℕ} (κ : Fin N → RatAnnulus d)
    (hdisj : Pairwise fun j k => Disjoint (e24Footprint U δ (κ j).center (κ j).radius)
      (e24Footprint U δ (κ k).center (κ k).radius)) :
    ProbabilityTheory.iIndepSet (fun j => I.bad (ε (κ j)) (A (κ j)) (C (κ j)) (κ j)) P := by
  refine I.blocks.iIndepSet_of_uMeasurable κ hdisj _
    (fun j => {c : FineBlockCode | ¬ IntrinsicSuccess (I.dA (κ j) c) (I.eA (κ j) c) (I.eK (κ j) c)
      (ε (κ j)) (A (κ j)) (C (κ j)) (WithLp.ofLp (κ j).center) (κ j).radius})
    (fun j => I.uMeasurableSet_failure (κ j) (ε (κ j)) (A (κ j)) (C (κ j))) fun j => ?_
  have hnull : {ω | ¬ I.Ident (κ j) ω} =ᵐ[P] (∅ : Set Ω) := by
    rw [ae_eq_empty]
    exact measure_mono_null (fun ω hω => hω) (ae_iff.mp (I.ae_ident (κ j)))
  unfold ArrayBlocks.bad
  refine (EventuallyEqSet.union EventuallyEq.rfl hnull).trans ?_
  rw [union_empty]
  exact EventuallyEq.rfl

/-- **(I') on the array input.** -/
theorem mixedSuccess_of_test (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (ω : Ω)
    (hid : I.Ident a ω) (hvalD : Continuous (fineD a ω).val) (hvalE : Continuous (fineE a ω).val)
    {ε A C : ℝ} (h : IntrinsicSuccess (I.dA a (I.blocks.Y a ω)) (I.eA a (I.blocks.Y a ω))
      (I.eK a (I.blocks.Y a ω)) ε A C (WithLp.ofLp a.center) a.radius) :
    MixedSuccess (fineD a ω) (fineE a ω) ε A C (WithLp.ofLp a.center) a.radius := by
  obtain ⟨hD, hE, hK⟩ := hid
  refine mixedSuccess_of_intrinsic' _ _ hvalD hvalE a.radius.2 (I.Uj a) (I.Uj_sub a) _ _ _
    (fun x hx y hy => ?_) (fun x hx y hy => ?_) (fun j x y => ?_) h
  · change envArr _ x y ≤ _
    rw [hD x (I.band_sub a hx) y (I.band_sub a hy)]
    exact internalEDist_anti (image_mono (I.band_sub a)) _ _
  · change envArr _ x y ≤ _
    rw [hE x (I.band_sub a hx) y (I.band_sub a hy)]
    exact internalEDist_anti (image_mono (I.band_sub a)) _ _
  · change _ ≤ eKlim (decK _ _) j x y
    rw [eKlim_decK]
    by_cases hxy : x ∈ I.Kex a j ∧ y ∈ I.Kex a j
    · rw [iSup_penK_of_mem hxy.1 hxy.2, add_zero,
        hK j x (I.K_sub a j hxy.1) y (I.K_sub a j hxy.2)]
    · rw [iSup_penK_of_not_mem (I.isClosed_Kex a j) hxy, add_top]
      exact le_top

/-- **(S') on the array input.** -/
theorem test_of_mixedSuccess (I : ArrayBlocks P fineD fineE U δ) (a : RatAnnulus d) (ω : Ω)
    (hid : I.Ident a ω) (hvalE : Continuous (fineE a ω).val) (hEL : (fineE a ω).IsLength)
    {ε ε' A A' C : ℝ} (hε : ε' ≤ ε) (hA0 : 0 ≤ A') (hA : A' < A) (hC : 3 ≤ C)
    (h : MixedSuccess (fineD a ω) (fineE a ω) ε' A' C (WithLp.ofLp a.center) a.radius) :
    IntrinsicSuccess (I.dA a (I.blocks.Y a ω)) (I.eA a (I.blocks.Y a ω))
      (I.eK a (I.blocks.Y a ω)) ε A C (WithLp.ofLp a.center) a.radius := by
  obtain ⟨hD, hE, hK⟩ := hid
  refine intrinsic_of_mixedSuccess' _ _ hvalE hEL a.radius.2 (I.Kex a)
    (exists_workingExhaustion _ a.radius.2) _ _ _ (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    (fun j x hx y hy => ?_) hε hA0 hA hC h
  · change _ ≤ envArr _ x y
    rw [hD x (I.band_sub a hx) y (I.band_sub a hy)]
    exact edist_le_internalEDist _ ((fineD a ω).pt x) ((fineD a ω).pt y)
  · change _ ≤ envArr _ x y
    rw [hE x (I.band_sub a hx) y (I.band_sub a hy)]
    exact edist_le_internalEDist _ ((fineE a ω).pt x) ((fineE a ω).pt y)
  · change eKlim (decK _ _) j x y ≤ _
    rw [eKlim_decK, iSup_penK_of_mem hx hy, add_zero,
      hK j x (I.K_sub a j hx) y (I.K_sub a j hy)]
    exact internalEDist_anti (image_mono (I.K_sub a j)) _ _

end ArrayBlocks

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.lowerSemicontinuous_envArr
#print axioms PositiveQMetric.Bridges.measurable_envArr
#print axioms PositiveQMetric.Bridges.iSup_penK_of_not_mem
#print axioms PositiveQMetric.Bridges.ArrayBlocks.iIndepSet_bad
#print axioms PositiveQMetric.Bridges.ArrayBlocks.mixedSuccess_of_test
#print axioms PositiveQMetric.Bridges.ArrayBlocks.test_of_mixedSuccess
