import PositiveQMetric.S17.RestorationAssembly
import PositiveQMetric.S17.B_21
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.S12.RationalPolycube

/-!
# SV-17.21 on the actual metric carrier: the named inputs discharged

Lemma 13.26, paper pp. 75–76, text lines 4009–4053; blueprint SV-17.21.

`B_21.lean` proves the strict restoration and finite hybrid Borel theorems
from three named SV-17.20 inputs (`B_Inputs.lean`). Here all three are
discharged on the actual local metric carrier, namely Appendix A.4's
epigraph carrier `LSCMetric X` (any measurable map `E : S → LSCMetric X`):

* `LocalIntrinsicEvaluationInput` — from the landed Appendix A.2 theorem
  `Appendix.lemmaA2_bounded_open_internal_measurable` for open buffers with
  compact closure, with A.4's joint lower semicontinuity of evaluation. This is
  exactly the scope of A.2 after XR-1 finding XR-F07 (bounded / compact-closure
  domains, not the unrestricted open-distance claim). Every allowed buffer of
  the source is a rational open polycube, which has compact closure
  (`RationalPolycube.isCompact_closure`).
* `LocalEndpointContinuityInput` — from the forward worker's
  `localEndpointContinuity_of_localRectifiable` (SV-17.20, `RestorationAssembly`).
* `LocalAdmissibilityBorelInput` — any Borel code domain on which the codes are
  locally rectifiable in the data buffer; the source's local admissibility
  domain is Borel by `measurableSet_localPathAdmissible` /
  `measurableSet_localRectifiableIn` (SV-17.20, `RestorationAssembly`).

The events remain the strict/local sufficient events of ruling Q7 C2
(XR-F15); nothing here identifies them with the exact source event.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Appendix A.2's tested metric model of a shared extended metric: the same
points, carrying the extended metric of `D` (the `EMetricSpace` of `D.Space`). -/
abbrev testedModel {X : Type*} (D : ExtMetric X) : EMetricSpace X :=
  (inferInstance : EMetricSpace D.Space)

/-- The restoration endpoint cost is literally A.2's tested internal distance,
including endpoints outside the buffer and the empty-path value `∞`. -/
theorem restorationEndpointCost_eq_testedInternalDistance {X : Type*}
    (D : ExtMetric X) (U : Set X) (x y : X) :
    restorationEndpointCost D U x y =
      Appendix.testedInternalDistance (testedModel D) U x y := by
  unfold restorationEndpointCost Appendix.testedInternalDistance
  have hU : D.pt '' U = (show Set D.Space from U) := by
    ext z
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨z, h, rfl⟩⟩
  rw [hU]
  rfl

section Evaluation
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Lemma A.4 (joint lower semicontinuity of evaluation on the epigraph
carrier), in A.2's tested-model notation. -/
theorem lowerSemicontinuous_lscMetric_tested :
    LowerSemicontinuous (fun p : LSCMetric X × (X × X) =>
      Appendix.testedDistance (testedModel p.1.toExtMetric) p.2.1 p.2.2) :=
  Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
    (LSCMetric.isEmbedding_toEpigraph.continuous.prodMap continuous_id)

/-- SV-17.21 / Proposition 12.11 via Appendix A.2: actual intrinsic endpoint
costs in open buffers with compact closure are jointly Borel in the metric
data and both endpoints. This discharges `LocalIntrinsicEvaluationInput`. -/
theorem localIntrinsicEvaluationInput_of_compactClosure
    (E : S → LSCMetric X) (hE : Measurable E) (buffers : ℕ → Set X)
    (hopen : ∀ k, IsOpen (buffers k)) (hcl : ∀ k, IsCompact (closure (buffers k))) :
    LocalIntrinsicEvaluationInput (fun s => (E s).toExtMetric) buffers := by
  intro k
  have : LocallyCompactSpace (buffers k) := (hopen k).locallyCompactSpace
  have hA2 : Measurable (fun p : LSCMetric X × (X × X) =>
      Appendix.testedInternalDistance (testedModel p.1.toExtMetric) (buffers k) p.2.1 p.2.2) :=
    Appendix.lemmaA2_bounded_open_internal_measurable
      (S := LSCMetric X) (X := X) (fun D => testedModel D.toExtMetric)
      lowerSemicontinuous_lscMetric_tested (hcl k) (CompactExhaustion.choice (buffers k))
  have hdata : Measurable (fun z : S × (X × X) => (E z.1, z.2)) :=
    (hE.comp measurable_fst).prodMk measurable_snd
  have heq : (fun z : S × (X × X) =>
        restorationEndpointCost (E z.1).toExtMetric (buffers k) z.2.1 z.2.2) =
      (fun p : LSCMetric X × (X × X) => Appendix.testedInternalDistance
        (testedModel p.1.toExtMetric) (buffers k) p.2.1 p.2.2) ∘
        (fun z : S × (X × X) => (E z.1, z.2)) := by
    funext z
    exact restorationEndpointCost_eq_testedInternalDistance _ _ _ _
  show Measurable (fun z : S × (X × X) =>
    restorationEndpointCost (E z.1).toExtMetric (buffers k) z.2.1 z.2.2)
  rw [heq]
  exact hA2.comp hdata

/-- The unit-weight case of the forward worker's `WeightedInternalEvaluationInput`
is likewise a consequence of Appendix A.2 for buffers with compact closure. -/
theorem weightedInternalEvaluationInput_one_of_compactClosure
    (E : S → LSCMetric X) (hE : Measurable E) {U : Set X} (hU : IsOpen U)
    (hcl : IsCompact (closure U)) :
    WeightedInternalEvaluationInput E (fun _ => 1) U := by
  have h := localIntrinsicEvaluationInput_of_compactClosure E hE (fun _ => U)
    (fun _ => hU) (fun _ => hcl) 0
  unfold WeightedInternalEvaluationInput
  have heq : (fun zxy : S × (X × X) =>
        (E zxy.1).toExtMetric.weightedDistOn (fun _ => 1) U zxy.2) =
      (fun zxy : S × (X × X) =>
        restorationEndpointCost (E zxy.1).toExtMetric U zxy.2.1 zxy.2.2) := by
    funext zxy
    exact weightedDistOn_one_eq_restorationEndpointCost _ _ _ _
  rw [heq]
  exact h

omit [MeasurableSpace S] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
/-- SV-17.21 rationalization on locally rectifiable codes, with no named input:
the real-time strict restoration existential equals its countable rational
test. Buffers are open subsets of the data buffer `B`. -/
theorem strictRestoration_iff_rational_of_localRectifiable
    (E : S → LSCMetric X) {B : Set X} (buffers : ℕ → Set X)
    (hopen : ∀ k, IsOpen (buffers k)) (hsub : ∀ k, buffers k ⊆ B)
    {z : S × C(unitInterval, X)}
    (hz : LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2))
    {f : X → ℝ} {r : ℝ≥0∞} :
    StrictRestoration (E z.1).toExtMetric f buffers r z.2 ↔
      RationalStrictRestoration (E z.1).toExtMetric f buffers r z.2 :=
  strictRestoration_iff_rational
    (localEndpointContinuity_of_localRectifiable E B buffers hopen hsub
      {z | LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2)}
      (fun _ hz => hz)) hz

/-- SV-17.21, unconditional on the actual carrier: strict restoration (budget
`ε₀` for the inactive case or `r_rest` for general restoration) is Borel on
any Borel code domain of codes locally rectifiable in the data buffer `B`. -/
theorem measurableSet_strictRestoration_of_compactClosure
    (E : S → LSCMetric X) (hE : Measurable E) {f : X → ℝ} (hf : Continuous f)
    {B : Set X} (buffers : ℕ → Set X) (hopen : ∀ k, IsOpen (buffers k))
    (hcl : ∀ k, IsCompact (closure (buffers k))) (hsub : ∀ k, buffers k ⊆ B)
    {admissible : Set (S × C(unitInterval, X))} (hadm : MeasurableSet admissible)
    (hloc : ∀ z ∈ admissible,
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2))
    (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) | z ∈ admissible ∧
      StrictRestoration (E z.1).toExtMetric f buffers r z.2} :=
  measurableSet_strictRestoration (fun s => (E s).toExtMetric) hf buffers
    (localIntrinsicEvaluationInput_of_compactClosure E hE buffers hopen hcl) hadm
    (localEndpointContinuity_of_localRectifiable E B buffers hopen hsub admissible hloc) r

/-- The maximal such domain: all codes locally rectifiable in `B`. -/
theorem measurableSet_localRectifiable_strictRestoration
    (E : S → LSCMetric X) (hE : Measurable E) {f : X → ℝ} (hf : Continuous f)
    {B : Set X} (hB : IsOpen B) (buffers : ℕ → Set X) (hopen : ∀ k, IsOpen (buffers k))
    (hcl : ∀ k, IsCompact (closure (buffers k))) (hsub : ∀ k, buffers k ⊆ B)
    (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) |
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2) ∧
      StrictRestoration (E z.1).toExtMetric f buffers r z.2} :=
  measurableSet_strictRestoration_of_compactClosure E hE hf buffers hopen hcl hsub
    (measurableSet_localRectifiableIn E hE hB) (fun _ hz => hz) r

/-- SV-17.21 for finite hybrid codes, unconditional on the actual carrier. The
assembled curve must be locally rectifiable in the target connection region
`B` on the Borel domain `admissible`; inserted images lie in the open regions
`other i`. -/
theorem measurableSet_hybridRestoration_of_compactClosure {n : ℕ}
    (E : S → LSCMetric X) (hE : Measurable E) {f : X → ℝ} (hf : Continuous f)
    {B : Set X} (buffers : ℕ → Set X) (hopen : ∀ k, IsOpen (buffers k))
    (hcl : ∀ k, IsCompact (closure (buffers k))) (hsub : ∀ k, buffers k ⊆ B)
    {admissible : Set (S × C(unitInterval, X))} (hadm : MeasurableSet admissible)
    (hloc : ∀ z ∈ admissible,
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2))
    {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i)) (r : ℝ≥0∞) :
    MeasurableSet {z : S × FiniteHybridCode X n |
      HybridStrictRestoration (fun s => (E s).toExtMetric) f buffers other admissible r z} :=
  measurableSet_hybridRestoration (fun s => (E s).toExtMetric) hf buffers
    (localIntrinsicEvaluationInput_of_compactClosure E hE buffers hopen hcl) hadm
    (localEndpointContinuity_of_localRectifiable E B buffers hopen hsub admissible hloc)
    hother r

end Evaluation

section HybridLocal
variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- On an inserted slot the assembled hybrid curve lies in that slot's region. -/
lemma hybridAssembled_mem_other {other : Fin n → Set X} {c : FiniteHybridCode X n}
    (hinc : HybridIncidences c) (hconf : HybridConfined other c) (i : Fin n) {v : ℝ}
    (hv1 : (2 * (i : ℝ) + 1) / (2 * n + 1) ≤ v)
    (hv2 : v ≤ (2 * (i : ℝ) + 2) / (2 * n + 1)) :
    IccExtend zero_le_one (hybridAssembled c) v ∈ other i := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [div_le_iff₀ hN] at hv1
  rw [le_div_iff₀ hN] at hv2
  have hu0 : 0 ≤ (2 * n + 1) * v - (2 * (i : ℝ) + 1) := by linarith
  have hu1 : (2 * n + 1) * v - (2 * (i : ℝ) + 1) ≤ 1 := by linarith
  have hv : v = (2 * (i : ℝ) + 1 + ((2 * n + 1) * v - (2 * (i : ℝ) + 1))) / (2 * n + 1) := by
    rw [eq_div_iff hN.ne']
    ring
  have heq : IccExtend zero_le_one (hybridAssembled c) v =
      hybridInserted c i ⟨_, hu0, hu1⟩ :=
    (congrArg (IccExtend zero_le_one (hybridAssembled c)) hv).trans
      (hinc.2.2.2.2.2.2 i ⟨_, hu0, hu1⟩)
  rw [heq]
  exact hconf i (mem_univ _)

/-- On an original slot the assembled hybrid curve is the original curve read
through the affine clock of its retained interval. -/
lemma hybridAssembled_eq_original {c : FiniteHybridCode X n} (hinc : HybridIncidences c)
    (i : Fin (n + 1)) {v : ℝ} (hv1 : 2 * (i : ℝ) / (2 * n + 1) ≤ v)
    (hv2 : v ≤ (2 * (i : ℝ) + 1) / (2 * n + 1)) :
    IccExtend zero_le_one (hybridAssembled c) v =
      IccExtend zero_le_one (hybridOriginal c) (hybridStart c i +
        ((2 * n + 1) * v - 2 * (i : ℝ)) * (hybridStop c i - hybridStart c i)) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [div_le_iff₀ hN] at hv1
  rw [le_div_iff₀ hN] at hv2
  have hu0 : 0 ≤ (2 * n + 1) * v - 2 * (i : ℝ) := by linarith
  have hu1 : (2 * n + 1) * v - 2 * (i : ℝ) ≤ 1 := by linarith
  have hv : v = (2 * (i : ℝ) + ((2 * n + 1) * v - 2 * (i : ℝ))) / (2 * n + 1) := by
    rw [eq_div_iff hN.ne']
    ring
  have hslot := hinc.2.2.2.2.2.1 i ⟨_, hu0, hu1⟩
  calc IccExtend zero_le_one (hybridAssembled c) v
      = IccExtend zero_le_one (hybridAssembled c)
          ((2 * (i : ℝ) + ((2 * n + 1) * v - 2 * (i : ℝ))) / (2 * n + 1)) := by
        rw [← hv]
    _ = _ := hslot

/-- SV-17.21, hybrid rationalization in the original parameter: if the inserted
images lie in regions disjoint from the target buffer `Bt`, then every compact
time interval of the assembled curve inside `Bt` is an affine reading of one
retained original piece. Hence local rectifiability of the ORIGINAL code in `Bt`
gives that of the assembled hybrid. No length of an inserted curve is used. -/
theorem localRectifiableIn_hybridAssembled (D : ExtMetric X) {Bt : Set X}
    {other : Fin n → Set X} (hdisj : ∀ i, Disjoint Bt (other i))
    {c : FiniteHybridCode X n} (hinc : HybridIncidences c) (hconf : HybridConfined other c)
    (horig : LocalRectifiableIn D Bt (IccExtend zero_le_one (hybridOriginal c))) :
    LocalRectifiableIn D Bt (IccExtend zero_le_one (hybridAssembled c)) := by
  intro a b ha hab hb hPB
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hnot : ∀ (j : Fin n) (v : ℝ), v ∈ Icc a b →
      (2 * (j : ℝ) + 1) / (2 * n + 1) ≤ v → v ≤ (2 * (j : ℝ) + 2) / (2 * n + 1) → False :=
    fun j v hv h1 h2 => Set.disjoint_left.mp (hdisj j) (hPB hv)
      (hybridAssembled_mem_other hinc hconf j h1 h2)
  obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin (n + 1),
      2 * (i : ℝ) / (2 * n + 1) ≤ a ∧ b ≤ (2 * (i : ℝ) + 1) / (2 * n + 1) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(2 * n + 1) * a / 2⌋₊ := ⟨_, rfl⟩
    have hk1 : (k : ℝ) ≤ (2 * n + 1) * a / 2 := hk ▸ Nat.floor_le (by positivity)
    have hk2 : (2 * n + 1) * a / 2 < k + 1 := hk ▸ Nat.lt_floor_add_one _
    have hNa : (2 * n + 1) * a ≤ 2 * n + 1 := by nlinarith
    have hkn : k ≤ n := by
      have hlt : (k : ℝ) < n + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    by_cases hcase : (2 * n + 1) * a < 2 * k + 1
    · refine ⟨⟨k, Nat.lt_succ_of_le hkn⟩, ?_, ?_⟩
      · show 2 * (k : ℝ) / (2 * n + 1) ≤ a
        rw [div_le_iff₀ hN]
        linarith
      · show b ≤ (2 * (k : ℝ) + 1) / (2 * n + 1)
        by_contra hbig
        replace hbig := lt_of_not_ge hbig
        rcases lt_or_eq_of_le hkn with hkn' | hkn'
        · apply hnot ⟨k, hkn'⟩ ((2 * k + 1) / (2 * n + 1))
          · refine ⟨?_, hbig.le⟩
            rw [le_div_iff₀ hN]
            linarith
          · exact le_rfl
          · exact div_le_div_of_nonneg_right (by linarith) hN.le
        · rw [hkn', div_self hN.ne'] at hbig
          linarith
    · replace hcase := le_of_not_gt hcase
      rcases lt_or_eq_of_le hkn with hkn' | hkn'
      · exfalso
        apply hnot ⟨k, hkn'⟩ a ⟨le_rfl, hab⟩
        · show (2 * (k : ℝ) + 1) / (2 * n + 1) ≤ a
          rw [div_le_iff₀ hN]
          linarith
        · show a ≤ (2 * (k : ℝ) + 2) / (2 * n + 1)
          rw [le_div_iff₀ hN]
          linarith
      · rw [hkn'] at hcase
        have ha1 : 1 ≤ a := by nlinarith
        refine ⟨Fin.last n, ?_, ?_⟩
        · rw [Fin.val_last, div_le_iff₀ hN]
          nlinarith
        · rw [Fin.val_last, div_self hN.ne']
          exact hb
  have hst := hinc.1 i
  let φ : ℝ → ℝ := fun v => hybridStart c i +
    ((2 * n + 1) * v - 2 * (i : ℝ)) * (hybridStop c i - hybridStart c i)
  have hdiff : 0 ≤ hybridStop c i - hybridStart c i := by linarith [hst.2.1]
  have hφmono : Monotone φ := by
    intro x y hxy
    have h1 : (2 * n + 1) * x - 2 * (i : ℝ) ≤ (2 * n + 1) * y - 2 * (i : ℝ) := by
      have := mul_le_mul_of_nonneg_left hxy hN.le
      linarith
    have := mul_le_mul_of_nonneg_right h1 hdiff
    simp only [φ]
    linarith
  have hφcont : Continuous φ := by fun_prop
  have heqOn : EqOn (IccExtend zero_le_one (hybridAssembled c))
      (IccExtend zero_le_one (hybridOriginal c) ∘ φ) (Icc a b) := fun v hv =>
    hybridAssembled_eq_original hinc i (hi1.trans hv.1) (hv.2.trans hi2)
  rw [div_le_iff₀ hN] at hi1
  rw [le_div_iff₀ hN] at hi2
  have ha' : 0 ≤ φ a := by
    have h1 : 0 ≤ (2 * n + 1) * a - 2 * (i : ℝ) := by linarith
    have := mul_nonneg h1 hdiff
    simp only [φ]
    linarith [hst.1]
  have hb' : φ b ≤ 1 := by
    have h1 : (2 * n + 1) * b - 2 * (i : ℝ) ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right h1 hdiff
    simp only [φ]
    linarith [hst.2.2]
  have hmaps : MapsTo (IccExtend zero_le_one (hybridOriginal c)) (Icc (φ a) (φ b)) Bt := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hab hφcont.continuousOn hw
    have := heqOn hv
    simp only [Function.comp_apply] at this
    rw [← this]
    exact hPB hv
  have hfin := horig (φ a) (φ b) ha' (hφmono hab) hb' hmaps
  calc D.len (IccExtend zero_le_one (hybridAssembled c)) a b
      = eVariationOn ((D.pt ∘ IccExtend zero_le_one (hybridOriginal c)) ∘ φ) (Icc a b) :=
        eVariationOn.eq_of_eqOn fun v hv => congrArg D.pt (heqOn hv)
    _ ≤ eVariationOn (D.pt ∘ IccExtend zero_le_one (hybridOriginal c)) (Icc (φ a) (φ b)) :=
        eVariationOn.comp_le_of_monotoneOn _ φ (hφmono.monotoneOn _)
          (fun v hv => ⟨hφmono hv.1, hφmono hv.2⟩)
    _ < ⊤ := hfin

end HybridLocal

section HybridOriginal
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- SV-17.21 for finite hybrid codes in the blueprint's form: admissibility is
imposed on the ORIGINAL code only (local rectifiability in the data buffer `B`),
and the other working regions are open and disjoint from `B`. The strict
restoration is that of the literally assembled hybrid curve. No named input. -/
theorem measurableSet_hybridRestoration_original {n : ℕ}
    (E : S → LSCMetric X) (hE : Measurable E) {f : X → ℝ} (hf : Continuous f)
    {B : Set X} (hB : IsOpen B) (buffers : ℕ → Set X) (hopen : ∀ k, IsOpen (buffers k))
    (hcl : ∀ k, IsCompact (closure (buffers k))) (hsub : ∀ k, buffers k ⊆ B)
    {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i))
    (hdisj : ∀ i, Disjoint B (other i))
    {admissible : Set (S × C(unitInterval, X))} (hadm : MeasurableSet admissible)
    (hloc : ∀ z ∈ admissible,
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2))
    (r : ℝ≥0∞) :
    MeasurableSet {z : S × FiniteHybridCode X n |
      HybridIncidences z.2 ∧ HybridConfined other z.2 ∧
        (z.1, hybridOriginal z.2) ∈ admissible ∧
        StrictRestoration (E z.1).toExtMetric f buffers r (hybridAssembled z.2)} := by
  have hH := measurableSet_hybridRestoration_of_compactClosure E hE hf buffers hopen hcl
    hsub (admissible := {z : S × C(unitInterval, X) |
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2)})
    (measurableSet_localRectifiableIn E hE hB) (fun _ hz => hz) hother r
  have horig : Measurable (fun z : S × FiniteHybridCode X n => (z.1, hybridOriginal z.2)) :=
    measurable_fst.prodMk (by fun_prop)
  convert hH.inter (hadm.preimage horig) using 1
  ext z
  simp only [HybridStrictRestoration, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hi, hc, ho, hr⟩
    exact ⟨⟨hi, hc, localRectifiableIn_hybridAssembled _ hdisj hi hc (hloc _ ho), hr⟩, ho⟩
  · rintro ⟨⟨hi, hc, -, hr⟩, ho⟩
    exact ⟨hi, hc, ho, hr⟩

/-- Under the comparison (13.14) of SV-17.1, local rectifiability in a buffer is
the same for the two actual metrics. -/
theorem localRectifiableIn_iff_of_comparable {Y : Type*} {D E : ExtMetric Y} {c C : ℝ}
    (h : MetricComparable D E c C) (B : Set Y) (P : ℝ → Y) :
    LocalRectifiableIn D B P ↔ LocalRectifiableIn E B P :=
  ⟨fun hD a b ha hab hb hPB => (h.finiteLength_iff P a b).mp (hD a b ha hab hb hPB),
    fun hE a b ha hab hb hPB => (h.finiteLength_iff P a b).mpr (hE a b ha hab hb hPB)⟩

/-- SV-17.21 exactly on step 20's local admissible domain (local `D`-budget and
local `D`-rectifiability in the data buffer `B`, endpoints outside `W`), with
the actual `E` restoration costs and the comparison (13.14). No named input. -/
theorem measurableSet_localPathAdmissible_strictRestoration
    (D E : S → LSCMetric X) (hD : Measurable D) (hE : Measurable E) {c C : ℝ}
    (hcmp : ∀ s, MetricComparable (D s).toExtMetric (E s).toExtMetric c C)
    (w : C(X, ℝ)) {B W : Set X} (hB : IsOpen B) (hW : IsOpen W) (A : ℝ)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (hopen : ∀ k, IsOpen (buffers k)) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (hsub : ∀ k, buffers k ⊆ B) (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) |
      z ∈ {z : S × C(unitInterval, X) | LocalPathAdmissible (D z.1).toExtMetric w B W A
        (IccExtend zero_le_one z.2)} ∧
      StrictRestoration (E z.1).toExtMetric f buffers r z.2} :=
  measurableSet_strictRestoration_of_compactClosure E hE hf buffers hopen hcl hsub
    (measurableSet_localPathAdmissible D hD w hB hW A)
    (fun z hz => (localRectifiableIn_iff_of_comparable (hcmp z.1) B _).mp hz.1) r

/-- SV-17.21 finite hybrid restoration on step 20's local admissible domain of
the ORIGINAL code, with other working regions disjoint from the data buffer. -/
theorem measurableSet_hybridRestoration_localPathAdmissible {n : ℕ}
    (D E : S → LSCMetric X) (hD : Measurable D) (hE : Measurable E) {c C : ℝ}
    (hcmp : ∀ s, MetricComparable (D s).toExtMetric (E s).toExtMetric c C)
    (w : C(X, ℝ)) {B W : Set X} (hB : IsOpen B) (hW : IsOpen W) (A : ℝ)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (hopen : ∀ k, IsOpen (buffers k)) (hcl : ∀ k, IsCompact (closure (buffers k)))
    (hsub : ∀ k, buffers k ⊆ B) {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i))
    (hdisj : ∀ i, Disjoint B (other i)) (r : ℝ≥0∞) :
    MeasurableSet {z : S × FiniteHybridCode X n |
      HybridIncidences z.2 ∧ HybridConfined other z.2 ∧
        (z.1, hybridOriginal z.2) ∈ {z : S × C(unitInterval, X) |
          LocalPathAdmissible (D z.1).toExtMetric w B W A (IccExtend zero_le_one z.2)} ∧
        StrictRestoration (E z.1).toExtMetric f buffers r (hybridAssembled z.2)} :=
  measurableSet_hybridRestoration_original E hE hf hB buffers hopen hcl hsub hother hdisj
    (measurableSet_localPathAdmissible D hD w hB hW A)
    (fun z hz => (localRectifiableIn_iff_of_comparable (hcmp z.1) B _).mp hz.1) r

end HybridOriginal

section Polycube
variable {d : ℕ} {S : Type*} [MeasurableSpace S]

/-- The source's allowed connection buffers: any sequence of rational open
polycubes (in particular an enumeration of the countable catalog). The input is
discharged with no compact-closure side condition left to the caller. -/
theorem localIntrinsicEvaluationInput_rationalPolycube
    (E : S → LSCMetric (Space d)) (hE : Measurable E) (V : ℕ → RationalPolycube d) :
    LocalIntrinsicEvaluationInput (fun s => (E s).toExtMetric)
      (fun k => (V k).openSet) :=
  localIntrinsicEvaluationInput_of_compactClosure E hE _
    (fun k => (V k).isOpen) (fun k => (V k).isCompact_closure)

end Polycube

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.restorationEndpointCost_eq_testedInternalDistance
#print axioms PositiveQMetric.S17.localIntrinsicEvaluationInput_of_compactClosure
#print axioms PositiveQMetric.S17.weightedInternalEvaluationInput_one_of_compactClosure
#print axioms PositiveQMetric.S17.strictRestoration_iff_rational_of_localRectifiable
#print axioms PositiveQMetric.S17.measurableSet_strictRestoration_of_compactClosure
#print axioms PositiveQMetric.S17.measurableSet_localRectifiable_strictRestoration
#print axioms PositiveQMetric.S17.measurableSet_hybridRestoration_of_compactClosure
#print axioms PositiveQMetric.S17.localIntrinsicEvaluationInput_rationalPolycube
#print axioms PositiveQMetric.S17.localRectifiableIn_hybridAssembled
#print axioms PositiveQMetric.S17.measurableSet_hybridRestoration_original
#print axioms PositiveQMetric.S17.localRectifiableIn_iff_of_comparable
#print axioms PositiveQMetric.S17.measurableSet_localPathAdmissible_strictRestoration
#print axioms PositiveQMetric.S17.measurableSet_hybridRestoration_localPathAdmissible
