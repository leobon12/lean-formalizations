import PositiveQMetric.S20.B_22
import PositiveQMetric.S20.B_23
import PositiveQMetric.S01.Scaling
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# SV-20.24: finite deterministic families

Proposition 13.42, paper p. 94, lines 4945–4956. This module proves
the finite-subfamily and common-threshold assembly using the explicitly
named SV-20.22–SV-20.23 inputs. There is one common baseline reserve,
fixed before the inactive budget, so taking a finite subfamily does not
create a circular choice of that budget. Completion measurability is
retained throughout. Exact-law transport is stated separately below.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S20

variable {X : Type*}

theorem ActiveWithOwnCharge.mono_threshold {E : ExtMetric X} {w : X → ℝ}
    {W : Set X} {c b b' : ℝ} {P : ℝ → X} {μ : Measure ℝ}
    (h : ActiveWithOwnCharge E w W c b P μ) (hb : b' ≤ b) :
    ActiveWithOwnCharge E w W c b' P μ := by
  obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost, u, v,
    hau, huv, hvt, hW, hcharge⟩ := h
  exact ⟨a, t, ha, hat, ht, haW, htW,
    (ENNReal.ofReal_le_ofReal hb).trans_lt hmass, hcost, u, v,
    hau, huv, hvt, hW, (ENNReal.ofReal_le_ofReal hb).trans_lt hcharge⟩

theorem LocalActiveWithOwnCharge.mono_threshold {E : ExtMetric X} {w : X → ℝ}
    {U W : Set X} {c b b' : ℝ} {P : ℝ → X} {μ : Measure ℝ}
    (h : LocalActiveWithOwnCharge E w U W c b P μ) (hb : b' ≤ b) :
    LocalActiveWithOwnCharge E w U W c b' P μ := by
  obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, u, v,
    hau, huv, hvt, hW, hcharge⟩ := h
  exact ⟨a, t, ha, hat, ht, haU, htU,
    (ENNReal.ofReal_le_ofReal hb).trans_lt hmass, hcost, u, v,
    hau, huv, hvt, hW, (ENNReal.ofReal_le_ofReal hb).trans_lt hcharge⟩

theorem ProfileWorks.mono_threshold {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    {E D : Ω → ExtMetric (Space d)} {ξ : ℝ} {U W : Set (Space d)}
    {crossing : (ℝ → Space d) → Prop} {f : PureProfile O}
    {g c b b' ε : ℝ} {ω : Ω}
    (h : ProfileWorks E D ξ U W crossing f g c b ε ω) (hb : b' ≤ b) :
    ProfileWorks E D ξ U W crossing f g c b' ε ω := by
  refine ⟨h.1, ?_⟩
  intro P μ hc hμ h0 h1 hvis
  exact (h.2 P μ hc hμ h0 h1 hvis).imp
    (fun ha => ha.mono_threshold hb) id

/-- The active alternative for the actual weighted arclength measure.
All three length tests are actual weighted lengths, including the own-region
subinterval. -/
def ActualActiveWithOwnCharge (E D : ExtMetric X) (w : X → ℝ)
    (W : Set X) (c b : ℝ) (P : ℝ → X) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ W ∧ P t ∈ W ∧
    ENNReal.ofReal b < D.weightedLen w P a t ∧
    E.weightedDistOn w W (P a, P t) < ENNReal.ofReal c * D.weightedLen w P a t ∧
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ t ∧ MapsTo P (Icc u v) W ∧
      ENNReal.ofReal b < D.weightedLen w P u v

/-- The ordinary contract is the literal arclength specialization.
The parameter `ν` is the actual finite nonatomic arclength measure, supplied
with its interval characterization; arbitrary chronological measures are
never substituted for it. -/
theorem chronological_contract_actual [TopologicalSpace X]
    {E D : ExtMetric X} {w f : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : ChronologicalContract E D w f U W c b ε)
    (P : ℝ → X) (ν : Measure ℝ)
    (hν : ∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ 1 →
      ν (Icc a t) = D.weightedLen w P a t)
    (hc : ContinuousOn P (Icc (0 : ℝ) 1))
    (hadm : ChronologicalAdmissible D w U P ν)
    (h0 : P 0 ∉ W) (h1 : P 1 ∉ W)
    (hvis : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s)) :
    ActualActiveWithOwnCharge E D w W c b P ∨ InactiveRestore E W f ε P := by
  rcases h P ν hc hadm h0 h1 hvis with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost, u, v,
      hau, huv, hvt, hW, hcharge⟩ := ha
    rw [hν a t ha hat.le ht] at hmass hcost
    rw [hν u v (ha.trans hau) huv (hvt.trans ht)] at hcharge
    exact ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost,
      u, v, hau, huv, hvt, hW, hcharge⟩
  · exact Or.inr hi

/-- The chronological contract depends on the weight only inside its
working region, which contains the annular length-testing buffer. -/
theorem chronological_contract_congr_weight [TopologicalSpace X]
    {E D : ExtMetric X} {w v f : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : ChronologicalContract E D w f U W c b ε) (hUW : U ⊆ W)
    (hwv : ∀ x ∈ W, w x = v x) :
    ChronologicalContract E D v f U W c b ε := by
  intro P μ hc hμ h0 h1 hvis
  have hadm : ChronologicalAdmissible D w U P μ := by
    refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
    intro a t ha hat ht hPU
    rw [D.weightedLen_congr_weight (fun s hs => hwv (P s) (hUW (hPU hs)))]
    exact hμ.2.2.2 a t ha hat ht hPU
  rcases h P μ hc hadm h0 h1 hvis with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost, hcharge⟩ := ha
    rw [E.weightedDistOn_congr_weight W hwv] at hcost
    exact ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost, hcharge⟩
  · exact Or.inr hi

/-- Further discounts supported in disjoint working regions equal one on
the target region. Their exterior values do not affect this contract. -/
theorem chronological_contract_other_discounts [TopologicalSpace X]
    {E D : ExtMetric X} {w f v : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : ChronologicalContract E D w f U W c b ε) (hUW : U ⊆ W)
    (hv : ∀ x ∈ W, v x = 1) :
    ChronologicalContract E D (fun x => w x * v x) f U W c b ε :=
  chronological_contract_congr_weight h hUW (fun x hx => by rw [hv x hx, mul_one])

/-- The local contract depends on the weight only inside its working region. -/
theorem local_contract_congr_weight [TopologicalSpace X]
    {E D : ExtMetric X} {w v f : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : LocalChronologicalContract E D w f U W c b ε) (hUW : U ⊆ W)
    (hwv : ∀ x ∈ W, w x = v x) :
    LocalChronologicalContract E D v f U W c b ε := by
  intro P μ hc hμ h0 h1 hvis
  have hadm : ChronologicalAdmissible D w U P μ := by
    refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
    intro a t ha hat ht hPU
    rw [D.weightedLen_congr_weight (fun s hs => hwv (P s) (hUW (hPU hs)))]
    exact hμ.2.2.2 a t ha hat ht hPU
  rcases h P μ hc hadm h0 h1 hvis with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, hcharge⟩ := ha
    rw [E.weightedDistOn_congr_weight W hwv] at hcost
    exact ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, hcharge⟩
  · exact Or.inr hi

/-- Further discounts supported in disjoint working regions equal one on the
target region; the local contract is unchanged (uniformity over other
discounts, Proposition 13.42 and XR-1 row SV-21.9–.10). -/
theorem local_contract_other_discounts [TopologicalSpace X]
    {E D : ExtMetric X} {w f v : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : LocalChronologicalContract E D w f U W c b ε) (hUW : U ⊆ W)
    (hv : ∀ x ∈ W, v x = 1) :
    LocalChronologicalContract E D (fun x => w x * v x) f U W c b ε :=
  local_contract_congr_weight h hUW (fun x hx => by rw [hv x hx, mul_one])

/-- Continuity from below supplies a finite subfamily of a countable cover.
No disjointness or independence is used. -/
theorem finite_subfamily_of_measure_iUnion_gt {Ω I : Type*}
    [MeasurableSpace Ω] [Countable I] (law : Measure Ω)
    (A : I → Set Ω) {p : ℝ≥0∞} (hp : p < law (⋃ i, A i)) :
    ∃ S : Finset I, p < law {ω | ∃ i ∈ S, ω ∈ A i} := by
  classical
  let finiteUnion : Finset I → Set Ω := fun S => {ω | ∃ i ∈ S, ω ∈ A i}
  have hdir : Directed (· ⊆ ·) finiteUnion := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · rintro ω ⟨i, hi, hω⟩
      exact ⟨i, Finset.mem_union_left T hi, hω⟩
    · rintro ω ⟨i, hi, hω⟩
      exact ⟨i, Finset.mem_union_right S hi, hω⟩
  have heq : (⋃ S : Finset I, finiteUnion S) = ⋃ i, A i := by
    ext ω
    simp only [mem_iUnion, finiteUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨S, i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hi⟩
  have hsup : p < ⨆ S : Finset I, law (finiteUnion S) := by
    rw [← hdir.measure_iUnion, heq]
    exact hp
  exact lt_iSup_iff.mp hsup

/-- A finite set of positive bounds has a common positive lower bound,
including the harmless empty-family case. -/
theorem finite_common_positive {I : Type*} (S : Finset I) (b : I → ℝ)
    (hb : ∀ i ∈ S, 0 < b i) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ i ∈ S, b₀ ≤ b i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨b₀, hb₀, hle⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    refine ⟨min (b i) b₀, lt_min (hb i (Finset.mem_insert_self i S)) hb₀, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

/-- SV-20.24, normalized assembly. The earlier local construction supplies
`construction` with probability strictly greater than the requested target;
SV-20.23 supplies its countable cover by working profiles. The inactive
budget `ε` is an input, never selected after the finite family. -/
theorem finite_pure_discount_family {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {O : Set (Space d)} (law : Measure Ω) (E D : Ω → ExtMetric (Space d))
    (ξ : ℝ) (U W : Set (Space d)) (crossing : (ℝ → Space d) → Prop)
    (construction : Set Ω) (constructed : Ω → PureProfile O)
    (g₀ c ε : ℝ) (hg₀ : 0 < g₀)
    (_hε : 0 < ε) (p : ℝ≥0∞) (hp : p < law construction)
    (hmeas : ProfileSuccessMeasurableInput (O := O) law E D ξ U W crossing)
    (hcatalog : CountablePureProfilesInput E D ξ U W crossing construction constructed g₀ c ε) :
    ∃ (profiles : Finset (PureProfile O)) (g b : ℝ) (A : Set Ω),
      g = g₀ / 2 ∧ 0 < g ∧ 0 < b ∧ NullMeasurableSet A law ∧ p < law A ∧
      ∀ ω ∈ A, ∃ f ∈ profiles, ProfileWorks E D ξ U W crossing f g c b ε ω := by
  classical
  obtain ⟨F, hFc, hF⟩ := hcatalog
  have : _root_.Countable ↥F := hFc.to_subtype
  let I := ↥F × {q : ℚ // 0 < q}
  let works : I → Set Ω := fun i =>
    {ω | ProfileWorks E D ξ U W crossing i.1.1 (g₀ / 2) c (i.2.1 : ℝ) ε ω}
  have hcover : construction ⊆ ⋃ i : I, works i := by
    intro ω hω
    obtain ⟨f, hf, _, b, hb, hwork⟩ := hF ω hω
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
    exact mem_iUnion.mpr ⟨(⟨f, hf⟩, ⟨q, by exact_mod_cast hq⟩),
      hwork.mono_threshold hqb.le⟩
  have hpcover : p < law (⋃ i : I, works i) := hp.trans_le (measure_mono hcover)
  obtain ⟨S, hS⟩ := finite_subfamily_of_measure_iUnion_gt law works hpcover
  obtain ⟨b, hb, hble⟩ := finite_common_positive S (fun i => (i.2.1 : ℝ))
    (fun i _ => by exact_mod_cast i.2.2)
  let A : Set Ω := {ω | ∃ i ∈ S, ω ∈ works i}
  have hA : NullMeasurableSet A law := by
    have heq : A = ⋃ i ∈ S, works i := by
      ext ω
      simp only [A, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [heq]
    exact NullMeasurableSet.iUnion (fun i =>
      NullMeasurableSet.iUnion (fun _ => hmeas _ _ _ _ _))
  refine ⟨S.image (fun i => i.1.1), g₀ / 2, b, A, rfl, half_pos hg₀, hb, hA, hS, ?_⟩
  rintro ω ⟨i, hi, hω⟩
  exact ⟨i.1.1, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
    hω.mono_threshold (hble i hi)⟩

/-- SV-20.22–SV-20.24 composed (Proposition 13.42, normalized form). The local
metric data `E, D : S → LSCMetric` on a standard Borel code space are read on a
local probability space through an a.e.-measurable data map; `E ≤ C·D` holds
almost surely (Corollary 13.9, the existing named input `S21UpperComparisonInput`). The construction event of SV-20.15–SV-20.21
(probability `> p`) supplies the baseline plateau/lower crossing bound and the
fixed-depth local contract (named inputs). Then a finite deterministic family
of pure profiles with common gain `g = (1-a₀)a/2`, ratio `c₁`, threshold `b>0`
and the prescribed inactive budget `ε` works on a completed-local event of
probability `> p`. The remaining named input of another part is the weighted
intrinsic Borel evaluation (SV-12.13) of the profile weights. -/
theorem finite_pure_discount_family_of_construction {d : ℕ} {S Ω : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace Ω] {O : Set (Space d)}
    (law : Measure Ω) [IsFiniteMeasure law] (E D : S → LSCMetric (Space d))
    (hE : Measurable E) (hD : Measurable D) (localData : Ω → S)
    (hdata : AEMeasurable localData law)
    (hcmp : S21UpperComparisonInput law (fun ω => (D (localData ω)).toExtMetric)
      (fun ω => (E (localData ω)).toExtMetric)) {ξ : ℝ} (hξ : 0 < ξ)
    {U W : Set (Space d)} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    (hWc : IsCompact (closure W)) {K : Set C(unitInterval, Space d)} (hK : MeasurableSet K)
    (hIE : ∀ f : PureProfile O, S17.WeightedInternalEvaluationInput E (discount ξ f.1) W)
    (construction : Set Ω) (constructed : Ω → PureProfile O)
    (a a₀ cA c₁ ε : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hcA : 0 < cA) (hcc : cA < c₁) (hε : 0 < ε) (p : ℝ≥0∞) (hp : p < law construction)
    (hbaseline : BaselinePlateauInput (fun ω => (D (localData ω)).toExtMetric) ξ
      (CodedCrossing K) construction constructed a a₀)
    (hcontract : FixedDepthChronologicalInput (fun ω => (E (localData ω)).toExtMetric)
      (fun ω => (D (localData ω)).toExtMetric) ξ U W construction constructed cA ε) :
    ∃ (profiles : Finset (PureProfile O)) (g b : ℝ) (A : Set Ω),
      g = (1 - a₀) * a / 2 ∧ 0 < g ∧ 0 < b ∧ NullMeasurableSet A law ∧ p < law A ∧
      ∀ ω ∈ A, ∃ f ∈ profiles, ProfileWorks (fun ω => (E (localData ω)).toExtMetric)
        (fun ω => (D (localData ω)).toExtMetric) ξ U W (CodedCrossing K) f g c₁ b ε ω := by
  have hcat := countable_pure_profiles (fun ω => (E (localData ω)).toExtMetric)
    (fun ω => (D (localData ω)).toExtMetric) ξ hξ U W (CodedCrossing K) construction
    constructed a a₀ cA c₁ ε ha ha₀ ha₁ hcA hcc hε hbaseline hcontract
  obtain ⟨C, -, hae⟩ := comparisonEvent_ae_of_upperComparison E D localData hcmp
  have hmeas := profileSuccessMeasurableInput_of_local (O := O) law E D hE hD localData hdata
    C hae hξ.le hU hW hUW hWc hK hIE
  exact finite_pure_discount_family law _ _ ξ U W (CodedCrossing K) construction constructed
    ((1 - a₀) * a) c₁ ε (mul_pos (sub_pos.mpr ha₁) ha) hε p hp hmeas hcat

/-- The working event of the composed family implies the contract with
witnesses anywhere in the working region, as stated in Proposition 13.42. -/
theorem ProfileWorks.chronologicalContract {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    {E D : Ω → ExtMetric (Space d)} {ξ : ℝ} {U W : Set (Space d)}
    {crossing : (ℝ → Space d) → Prop} {f : PureProfile O} {g c b ε : ℝ} {ω : Ω}
    (h : ProfileWorks E D ξ U W crossing f g c b ε ω) (hUW : U ⊆ W) :
    InsertionGain (D ω) (discount ξ f.1) crossing g ∧
      ChronologicalContract (E ω) (D ω) (discount ξ f.1) f.1 U W c b ε :=
  ⟨h.1, h.2.toChronologicalContract hUW⟩

/-! ### Every deterministic center and scale

At center `z` and scale `r` the actual metrics are the normalized ones moved by
the affine homeomorphism `A x = z + r x` and multiplied by the local unit
`s = s_r(z) > 0` (strong covariance and Weyl scaling, Definition 1.1). The
transported contract below is purely deterministic; the probabilities are
transported by the exact law identity `exact_law_working_probability`. -/

section Transport
variable {X : Type*}

/-- The normalized metric seen at another center and scale:
`E'(x', y') = s · E(A⁻¹ x', A⁻¹ y')`. -/
def transportMetric (E : ExtMetric X) (A : X ≃ X) (s : ℝ) (hs : 0 < s) : ExtMetric X where
  dist p := (E.scale s hs) (A.symm p.1, A.symm p.2)
  isExtMetric := ⟨fun _ => (E.scale s hs).isExtMetric.1 _,
    fun _ _ h => A.symm.injective ((E.scale s hs).isExtMetric.2.1 _ _ h),
    fun _ _ => (E.scale s hs).isExtMetric.2.2.1 _ _,
    fun _ _ _ => (E.scale s hs).isExtMetric.2.2.2 _ _ _⟩

theorem transportMetric_apply (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s) (x y : X) :
    transportMetric E A s hs (x, y) = ENNReal.ofReal s * E (A.symm x, A.symm y) := rfl

/-- The comparison map between the two metric spaces, scaling every distance
by `s`. -/
def transportMap (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s) :
    E.Space → (transportMetric E A s hs).Space :=
  fun x => (transportMetric E A s hs).pt (A (E.val x))

theorem edist_transportMap (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (x y : E.Space) :
    edist (transportMap E A hs x) (transportMap E A hs y) =
      ENNReal.ofReal s * edist x y := by
  change ENNReal.ofReal s * E (A.symm (A (E.val x)), A.symm (A (E.val y))) =
    ENNReal.ofReal s * E (E.val x, E.val y)
  rw [A.symm_apply_apply, A.symm_apply_apply]

theorem transportMap_lipschitz (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s) :
    LipschitzWith (Real.toNNReal s) (transportMap E A hs) := fun x y => by
  rw [edist_transportMap]
  rfl

theorem transport_len (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (P : ℝ → X) (a b : ℝ) :
    (transportMetric E A s hs).len (A ∘ P) a b = ENNReal.ofReal s * E.len P a b :=
  LQGMetric.MetricGeometry.curveLength_comp_of_edist_eq (f := transportMap E A hs)
    (edist_transportMap E A hs) (E.pt ∘ P) a b

theorem transport_weightedLen (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (w : X → ℝ) (P : ℝ → X) (a b : ℝ) :
    (transportMetric E A s hs).weightedLen (w ∘ A.symm) (A ∘ P) a b =
      ENNReal.ofReal s * E.weightedLen w P a b := by
  change HigherDimLQGMetric.partitionSup (fun u v =>
      HigherDimLQGMetric.infAlong ((w ∘ A.symm) ∘ (transportMetric E A s hs).val)
        ((transportMetric E A s hs).pt ∘ (A ∘ P)) u v *
        (transportMetric E A s hs).len (A ∘ P) u v) a b =
    ENNReal.ofReal s * HigherDimLQGMetric.partitionSup (fun u v =>
      HigherDimLQGMetric.infAlong (w ∘ E.val) (E.pt ∘ P) u v * E.len P u v) a b
  rw [← HigherDimLQGMetric.partitionSup_const_mul]
  congr 1
  funext u v
  rw [transport_len]
  have hinf : HigherDimLQGMetric.infAlong ((w ∘ A.symm) ∘ (transportMetric E A s hs).val)
      ((transportMetric E A s hs).pt ∘ (A ∘ P)) u v =
      HigherDimLQGMetric.infAlong (w ∘ E.val) (E.pt ∘ P) u v := by
    unfold HigherDimLQGMetric.infAlong
    refine iInf_congr fun t => iInf_congr fun _ => ?_
    change ENNReal.ofReal (w (A.symm (A (P t)))) = ENNReal.ofReal (w (P t))
    rw [A.symm_apply_apply]
  rw [hinf]
  ac_rfl

theorem transport_weightedLen' (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (w : X → ℝ) (P' : ℝ → X) (a b : ℝ) :
    (transportMetric E A s hs).weightedLen (w ∘ A.symm) P' a b =
      ENNReal.ofReal s * E.weightedLen w (A.symm ∘ P') a b := by
  have hP : P' = A ∘ (A.symm ∘ P') := by
    funext t
    simp
  conv_lhs => rw [hP]
  exact transport_weightedLen E A hs w _ a b

theorem transport_len' (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (P' : ℝ → X) (a b : ℝ) :
    (transportMetric E A s hs).len P' a b = ENNReal.ofReal s * E.len (A.symm ∘ P') a b := by
  have hP : P' = A ∘ (A.symm ∘ P') := by
    funext t
    simp
  conv_lhs => rw [hP]
  exact transport_len E A hs _ a b

/-- Transported paths bound the transported weighted distance. -/
theorem transport_weightedDistOn_le (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (w : X → ℝ) (W : Set X) (x y : X) :
    (transportMetric E A s hs).weightedDistOn (w ∘ A.symm) (A '' W) (A x, A y) ≤
      ENNReal.ofReal s * E.weightedDistOn w W (x, y) := by
  rw [(transportMetric E A s hs).weightedDistOn_eq_iInf_weightedLen,
    E.weightedDistOn_eq_iInf_weightedLen]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hW => ?_
  refine (iInf_le _ (A ∘ P)).trans ?_
  refine (iInf_le _ ?_).trans ?_
  · exact (transportMap_lipschitz E A hs).continuous.comp_continuousOn hc
  refine (iInf_le _ (by simp [h0])).trans ?_
  refine (iInf_le _ (by simp [h1])).trans ?_
  refine (iInf_le _ (fun t ht => ⟨P t, hW ht, rfl⟩)).trans ?_
  rw [transport_weightedLen]

theorem transport_internal_le (E : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    (W : Set X) {x y : X} (hx : A x ∈ A '' W) (hy : A y ∈ A '' W) (hx' : x ∈ W)
    (hy' : y ∈ W) :
    (transportMetric E A s hs).internal (A '' W) (⟨A x, hx⟩, ⟨A y, hy⟩) ≤
      ENNReal.ofReal s * E.internal W (⟨x, hx'⟩, ⟨y, hy'⟩) := by
  rw [internal_eq_weightedDistOn_one, internal_eq_weightedDistOn_one]
  exact transport_weightedDistOn_le E A hs (fun _ => 1) W x y

/-- SV-20.24, center/scale transport of the local contract: the normalized
contract for `(E, D, w, f, U, W)` gives the contract for the transported
metrics, weight and profile, with ratio `c` unchanged and threshold and
inactive budget multiplied by the local unit `s`. -/
theorem localContract_transport [TopologicalSpace X] (E D : ExtMetric X) (A : X ≃ₜ X)
    {s : ℝ} (hs : 0 < s) {w f : X → ℝ} {U W : Set X} {c b ε : ℝ}
    (h : LocalChronologicalContract E D w f U W c b ε) :
    LocalChronologicalContract (transportMetric E A.toEquiv s hs)
      (transportMetric D A.toEquiv s hs) (w ∘ A.symm) (f ∘ A.symm) (A '' U) (A '' W)
      c (s * b) (s * ε) := by
  intro P' μ' hc' hadm' h0' h1' hvis'
  obtain ⟨hfin', hnull', hcompl', hdom'⟩ := hadm'
  set P : ℝ → X := A.symm ∘ P' with hPdef
  have hPP' : ∀ t, A (P t) = P' t := fun t => A.apply_symm_apply _
  have hmemU : ∀ t, P' t ∈ A '' U ↔ P t ∈ U := fun t => by
    rw [← hPP' t]
    exact A.injective.mem_set_image
  have hmemW : ∀ t, P' t ∈ A '' W ↔ P t ∈ W := fun t => by
    rw [← hPP' t]
    exact A.injective.mem_set_image
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hst : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
  set μ : Measure ℝ := (ENNReal.ofReal s)⁻¹ • μ' with hμdef
  have hμ' : ∀ S, μ' S = ENNReal.ofReal s * μ S := fun S => by
    rw [hμdef, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hs0 hst, one_mul]
  have hadm : ChronologicalAdmissible D w U P μ := by
    refine ⟨⟨?_⟩, ⟨fun x => ?_⟩, ?_, ?_⟩
    · rw [hμdef, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hs))
        (measure_lt_top μ' _)
    · rw [hμdef, Measure.smul_apply, measure_singleton, smul_zero]
    · rw [hμdef, Measure.smul_apply, hcompl', smul_zero]
    · intro a b ha hab hb hPU
      have hPU' : MapsTo P' (Icc a b) (A '' U) := fun t ht => (hmemU t).mpr (hPU ht)
      have h1 := hdom' a b ha hab hb hPU'
      have h2 : (transportMetric D A.toEquiv s hs).weightedLen (w ∘ A.symm) P' a b =
          ENNReal.ofReal s * D.weightedLen w P a b := transport_weightedLen' D A.toEquiv hs w P' a b
      rw [h2, hμ'] at h1
      exact (ENNReal.mul_le_mul_iff_right hs0 hst).mp h1
  have hc : ContinuousOn P (Icc (0 : ℝ) 1) := A.symm.continuous.comp_continuousOn hc'
  have h0 : P 0 ∉ W := fun h => h0' ((hmemW 0).mpr h)
  have h1 : P 1 ∉ W := fun h => h1' ((hmemW 1).mpr h)
  have hvis : ∃ t ∈ Icc (0 : ℝ) 1, 0 < f (P t) := hvis'
  rcases h P μ hc hadm h0 h1 hvis with hA | hI
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, u, v, hau, huv, hvt, hWuv, hcharge⟩ := hA
    refine ⟨a, t, ha, hat, ht, (hmemU a).mpr haU, (hmemU t).mpr htU, ?_, ?_,
      u, v, hau, huv, hvt, fun r hr => (hmemW r).mpr (hWuv hr), ?_⟩
    · rw [ENNReal.ofReal_mul hs.le, hμ']
      exact (ENNReal.mul_lt_mul_iff_right hs0 hst).mpr hmass
    · have hle := transport_weightedDistOn_le E A.toEquiv hs w W (P a) (P t)
      rw [show A.toEquiv (P a) = P' a from hPP' a, show A.toEquiv (P t) = P' t from hPP' t]
        at hle
      calc _ ≤ _ := hle
        _ < ENNReal.ofReal s * (ENNReal.ofReal c * μ (Icc a t)) :=
            (ENNReal.mul_lt_mul_iff_right hs0 hst).mpr hcost
        _ = ENNReal.ofReal c * μ' (Icc a t) := by rw [hμ']; ring
    · rw [ENNReal.ofReal_mul hs.le, hμ']
      exact (ENNReal.mul_lt_mul_iff_right hs0 hst).mpr hcharge
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hbr, hcost⟩ := hI
    refine ⟨a, t, ha, hat, ht, (hmemU a).mpr haU, (hmemU t).mpr htU,
      (hmemW a).mpr haW, (hmemW t).mpr htW, fun r hr hfr => hbr r hr hfr, ?_⟩
    rw [internal_eq_weightedDistOn_one]
    rw [internal_eq_weightedDistOn_one] at hcost
    have hle := transport_weightedDistOn_le E A.toEquiv hs (fun _ => 1) W (P a) (P t)
    rw [show A.toEquiv (P a) = P' a from hPP' a, show A.toEquiv (P t) = P' t from hPP' t]
      at hle
    calc _ ≤ _ := hle
      _ < ENNReal.ofReal s * ENNReal.ofReal ε := (ENNReal.mul_lt_mul_iff_right hs0 hst).mpr hcost
      _ = ENNReal.ofReal (s * ε) := (ENNReal.ofReal_mul hs.le).symm

/-- Center/scale transport of the insertion gain: gain multiplied by `s`, for
the transported crossing class. -/
theorem insertionGain_transport (D : ExtMetric X) (A : X ≃ X) {s : ℝ} (hs : 0 < s)
    {w : X → ℝ} {crossing : (ℝ → X) → Prop} {g : ℝ}
    (h : InsertionGain D w crossing g) :
    InsertionGain (transportMetric D A s hs) (w ∘ A.symm)
      (fun P' => crossing (A.symm ∘ P')) (s * g) := by
  intro P' hP' hfin
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [transport_len'] at hfin ⊢
  rw [transport_weightedLen', ENNReal.ofReal_mul hs.le, ← mul_add]
  have hfin' : D.len (A.symm ∘ P') 0 1 < ∞ := by
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.mul_top hs0] at hfin
    exact lt_irrefl _ hfin
  exact mul_le_mul' le_rfl (h _ hP' hfin')

end Transport

/-- The noncircular reserve needed by SV-21: a prescribed budget below
`C*g₀/32` is below `C*g/16` for the retained gain `g=g₀/2`. -/
theorem inactive_budget_reserve {C g₀ ε : ℝ} (h : ε < C * g₀ / 32) :
    ε < C * (g₀ / 2) / 16 := by
  nlinarith

/-- Exact stationarity/scaling in law preserves the success probability
also for completed-local events. `normalize` is the normalized field map
of Lemma 2.1; its law identity, not an independence assertion, is used. -/
theorem exact_law_working_probability {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {law : Measure Ω} {law' : Measure Ω'} (normalize : Ω' → Ω)
    (h : MeasurePreserving normalize law' law) {A : Set Ω}
    (hA : NullMeasurableSet A law) :
    NullMeasurableSet (normalize ⁻¹' A) law' ∧ law' (normalize ⁻¹' A) = law A :=
  ⟨hA.preimage h.quasiMeasurePreserving, h.measure_preimage hA⟩

/-- Multiplying costs, threshold and chronological masses by the same
strictly positive finite local unit preserves each strict comparison.
Infinite distances remain extended real throughout. -/
theorem common_unit_comparisons {s : ℝ} (hs : 0 < s)
    (cost mass : ℝ≥0∞) (c b ε : ℝ) :
    (ENNReal.ofReal s * cost < ENNReal.ofReal c * (ENNReal.ofReal s * mass) ↔
      cost < ENNReal.ofReal c * mass) ∧
    (ENNReal.ofReal (b * s) < ENNReal.ofReal s * mass ↔ ENNReal.ofReal b < mass) ∧
    (ENNReal.ofReal s * cost < ENNReal.ofReal (ε * s) ↔ cost < ENNReal.ofReal ε) := by
  have hs₀ := (ENNReal.ofReal_pos.mpr hs).ne'
  have hst := ENNReal.ofReal_ne_top (r := s)
  constructor
  · rw [mul_left_comm (ENNReal.ofReal c)]
    exact ENNReal.mul_lt_mul_iff_right hs₀ hst
  constructor
  · rw [mul_comm b s, ENNReal.ofReal_mul hs.le]
    exact ENNReal.mul_lt_mul_iff_right hs₀ hst
  · rw [mul_comm ε s, ENNReal.ofReal_mul hs.le]
    exact ENNReal.mul_lt_mul_iff_right hs₀ hst

/-- SV-20.24 at a deterministic center and scale (Proposition 13.42, last
sentence). `normalize` is the normalized-field map of Lemma 2.1 (a law
identity, `MeasurePreserving`), `A x = z + r x`, and almost surely the actual
metrics at `(z,r)` are the transported normalized metrics with the random
local unit `s_r(z) > 0` (strong covariance and Weyl scaling, Definition 1.1).
The transported weight `discount ξ f ∘ A⁻¹` is literally `discount ξ (f ∘ A⁻¹)`,
the Weyl discount of the moved profile `f_{z,r}`.
Then the same finite family works at `(z,r)` with the same ratio, insertion
gain, threshold and inactive budget multiplied by the local unit, on a
completed-local event of the same probability `> p`. -/
theorem finite_family_at_center_scale {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {O : Set (Space d)} {law : Measure Ω} {law' : Measure Ω'}
    (normalize : Ω' → Ω) (hnorm : MeasurePreserving normalize law' law)
    (A : Space d ≃ₜ Space d) (unit : Ω' → ℝ) (hunit : ∀ ω, 0 < unit ω)
    (E D : Ω → ExtMetric (Space d)) (E' D' : Ω' → ExtMetric (Space d))
    (hcov : ∀ᵐ ω ∂law', E' ω = transportMetric (E (normalize ω)) A.toEquiv (unit ω) (hunit ω) ∧
      D' ω = transportMetric (D (normalize ω)) A.toEquiv (unit ω) (hunit ω))
    {ξ : ℝ} {U W : Set (Space d)} {crossing : (ℝ → Space d) → Prop}
    {profiles : Finset (PureProfile O)} {g c b ε : ℝ} {p : ℝ≥0∞} {Ev : Set Ω}
    (hEv : NullMeasurableSet Ev law) (hp : p < law Ev)
    (hworks : ∀ ω ∈ Ev, ∃ f ∈ profiles, ProfileWorks E D ξ U W crossing f g c b ε ω) :
    ∃ Ev' : Set Ω', NullMeasurableSet Ev' law' ∧ p < law' Ev' ∧
      ∀ ω ∈ Ev', ∃ f ∈ profiles,
        InsertionGain (D' ω) (discount ξ f.1 ∘ A.toEquiv.symm)
            (fun P' => crossing (A.toEquiv.symm ∘ P')) (unit ω * g) ∧
          LocalChronologicalContract (E' ω) (D' ω) (discount ξ f.1 ∘ A.symm)
            (f.1 ∘ A.symm) (A '' U) (A '' W) c (unit ω * b) (unit ω * ε) := by
  obtain ⟨hpre, hlaw⟩ := exact_law_working_probability normalize hnorm hEv
  let Ev' : Set Ω' := {ω | ω ∈ normalize ⁻¹' Ev ∧
    E' ω = transportMetric (E (normalize ω)) A.toEquiv (unit ω) (hunit ω) ∧
      D' ω = transportMetric (D (normalize ω)) A.toEquiv (unit ω) (hunit ω)}
  have hae : Ev' =ᵐ[law'] normalize ⁻¹' Ev := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hcov] with ω hω
    exact ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  refine ⟨Ev', hpre.congr hae.symm, ?_, ?_⟩
  · rw [measure_congr hae, hlaw]
    exact hp
  · rintro ω ⟨hω, hE', hD'⟩
    obtain ⟨f, hf, hgain, hcon⟩ := hworks _ hω
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hD']
      exact insertionGain_transport _ A.toEquiv (hunit ω) hgain
    · rw [hE', hD']
      exact localContract_transport _ _ A (hunit ω) hcon

end PositiveQMetric.S20

#print axioms PositiveQMetric.S20.finite_pure_discount_family
#print axioms PositiveQMetric.S20.finite_pure_discount_family_of_construction
#print axioms PositiveQMetric.S20.localContract_transport
#print axioms PositiveQMetric.S20.insertionGain_transport
#print axioms PositiveQMetric.S20.finite_family_at_center_scale
#print axioms PositiveQMetric.S20.finite_subfamily_of_measure_iUnion_gt
#print axioms PositiveQMetric.S20.exact_law_working_probability
#print axioms PositiveQMetric.S20.common_unit_comparisons
#print axioms PositiveQMetric.S20.chronological_contract_actual
#print axioms PositiveQMetric.S20.chronological_contract_other_discounts
#print axioms PositiveQMetric.S20.local_contract_other_discounts
