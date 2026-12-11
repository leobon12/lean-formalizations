import PositiveQMetric.S12.B_Inputs
import PositiveQMetric.S12.FineBlocks
import Mathlib.Probability.Independence.Conditional
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# SV-12.17: conditional products of actual intrinsic metrics on disjoint open sets

Proposition 12.17, paper pp. 49–50, text lines 2621–2657: "For pairwise
disjoint deterministic open sets `U_i`, the limiting intrinsic coordinates
`D^{U_i}` are conditionally independent given the entire `W`. ... Use countably
many rational inner buffers and exhaust each `U_i`. For any finite number of
coordinates in such an exhaustion, one deterministic scale `s` separates their
footprints. The buffered reconstruction and rational envelope recover the
actual intrinsic metrics. Their finite-dimensional conditional laws hence
factor. This proves the assertion for a finite collection of open sets,
including touching boundaries, and then for a countable collection."

* `kernel_iIndepFun_of_antitone_limit`: for ANY kernel and ANY index set,
  mutual independence of countable `ℝ≥0∞`-valued codes passes to their
  antitone pointwise limits (π-system of strict sublevel cylinders, continuity
  of measures from below). In particular conditional independence given a
  σ-field (`iCondIndepFun_of_antitone_limit`).
* `intrinsicRationalArray_eq_iInf_exhaustion`: the actual intrinsic rational
  code of `D^U` is the decreasing limit of the codes `D^{V_k}` along any
  increasing open exhaustion `V_k ↑ U` (Euclidean-compact path images).
* `positive_separation_of_disjoint_open`: stage buffers with compact closures in
  pairwise disjoint open sets have positive separation, even when the open sets
  touch (so SV-12.16 applies at every finite stage).
* `intrinsic_iCondIndepFun`: the actual intrinsic codes `D^{U_i}` of disjoint
  open sets (finite or countable family) are conditionally independent given
  the noise σ-field, from the finite-stage conditional products (SV-12.16 +
  SV-12.15).
* `intrinsic_iCondIndepFun_tuples`: the same for compatible tuples (vector
  valued codes), retained jointly from the start.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace PositiveQMetric

/-- Finite strict-sublevel cylinders `{a | ∀ c ∈ S, a c < t c}` of countable
`ℝ≥0∞`-valued codes. -/
def sublevelCylinders (C : Type*) : Set (Set (C → ℝ≥0∞)) :=
  {B | ∃ (S : Finset C) (t : C → ℝ≥0∞), B = {a | ∀ c ∈ S, a c < t c}}

theorem isPiSystem_sublevelCylinders (C : Type*) : IsPiSystem (sublevelCylinders C) := by
  classical
  rintro _ ⟨S₁, t₁, rfl⟩ _ ⟨S₂, t₂, rfl⟩ _
  refine ⟨S₁ ∪ S₂, fun c => min (if c ∈ S₁ then t₁ c else ⊤) (if c ∈ S₂ then t₂ c else ⊤), ?_⟩
  ext a
  simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_union, lt_min_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ c hc
    constructor
    · by_cases hc₁ : c ∈ S₁
      · rw [if_pos hc₁]; exact h₁ c hc₁
      · rw [if_neg hc₁]
        exact (h₂ c (hc.resolve_left hc₁)).trans_le le_top
    · by_cases hc₂ : c ∈ S₂
      · rw [if_pos hc₂]; exact h₂ c hc₂
      · rw [if_neg hc₂]
        exact (h₁ c (hc.resolve_right hc₂)).trans_le le_top
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · simpa [if_pos hc] using (h c (Or.inl hc)).1
    · simpa [if_pos hc] using (h c (Or.inr hc)).2

theorem measurableSet_of_mem_sublevelCylinders {C : Type*} [Countable C] {B : Set (C → ℝ≥0∞)}
    (hB : B ∈ sublevelCylinders C) : MeasurableSet B := by
  obtain ⟨S, t, rfl⟩ := hB
  have : {a : C → ℝ≥0∞ | ∀ c ∈ S, a c < t c} = ⋂ c ∈ S, (fun a => a c) ⁻¹' Iio (t c) := by
    ext a; simp
  rw [this]
  exact Finset.measurableSet_biInter S fun c _ => measurableSet_Iio.preimage (measurable_pi_apply c)

/-- The strict sublevel cylinders generate the product σ-field. -/
theorem generateFrom_sublevelCylinders (C : Type*) [Countable C] :
    generateFrom (sublevelCylinders C) = MeasurableSpace.pi := by
  apply le_antisymm
  · exact generateFrom_le fun B hB => measurableSet_of_mem_sublevelCylinders hB
  · refine iSup_le fun c => ?_
    rw [BorelSpace.measurable_eq (α := ℝ≥0∞), borel_eq_generateFrom_Iio, comap_generateFrom]
    apply generateFrom_mono
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨{c}, fun _ => t, by ext a; simp⟩

/-- **Generic monotone-limit principle.** For any kernel `κ` and any index set,
mutual independence of countable `ℝ≥0∞`-valued codes is preserved under
antitone pointwise limits. -/
theorem kernel_iIndepFun_of_antitone_limit {α Ω ι C : Type*} [MeasurableSpace α]
    [mΩ : MeasurableSpace Ω] [Countable C] {κ : Kernel α Ω} [IsFiniteKernel κ]
    {μ : Measure α}
    (Yk : ℕ → ι → Ω → C → ℝ≥0∞) (Y : ι → Ω → C → ℝ≥0∞)
    (_hYk : ∀ k i, Measurable (Yk k i)) (hY : ∀ i, Measurable (Y i))
    (hanti : ∀ i ω c, Antitone fun k => Yk k i ω c)
    (hlim : ∀ i ω c, Tendsto (fun k => Yk k i ω c) atTop (𝓝 (Y i ω c)))
    (hind : ∀ k, Kernel.iIndepFun (Yk k) κ μ) : Kernel.iIndepFun Y κ μ := by
  classical
  let π : ι → Set (Set Ω) := fun i => {s | ∃ B ∈ sublevelCylinders C, Y i ⁻¹' B = s}
  apply Kernel.iIndepSets.iIndep (fun i => MeasurableSpace.comap (Y i) MeasurableSpace.pi)
    (fun i => (hY i).comap_le) π (fun i => (isPiSystem_sublevelCylinders C).comap (Y i))
    (fun i => by rw [← generateFrom_sublevelCylinders C, comap_generateFrom]; rfl)
  intro s f hf
  choose! B hB hfB using hf
  choose! S t hSt using fun i hi => hB i hi
  -- the stage sets
  let F : ℕ → ι → Set Ω := fun k i => Yk k i ⁻¹' B i
  have hFmono : ∀ i ∈ s, Monotone fun k => F k i := by
    intro i hi k k' hkk' ω hω
    change Yk k' i ω ∈ B i
    have hω' : Yk k i ω ∈ B i := hω
    rw [hSt i hi] at hω' ⊢
    exact fun c hc => (hanti i ω c hkk').trans_lt (hω' c hc)
  have hFunion : ∀ i ∈ s, f i = ⋃ k, F k i := by
    intro i hi
    rw [← hfB i hi]
    ext ω
    simp only [mem_preimage, mem_iUnion, F]
    rw [hSt i hi]
    simp only [mem_setOf_eq]
    constructor
    · intro hω
      have hev : ∀ᶠ k in atTop, ∀ c ∈ S i, Yk k i ω c < t i c :=
        (Filter.eventually_all_finset (S i)).mpr fun c hc =>
          (hlim i ω c).eventually (gt_mem_nhds (hω c hc))
      obtain ⟨k, hk⟩ := hev.exists
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩ c hc
      exact ((hanti i ω c).le_of_tendsto (hlim i ω c) k).trans_lt (hk c hc)
  have hFmeas : ∀ k, ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (Yk k i) MeasurableSpace.pi]
      (F k i) := by
    intro k i hi
    exact ⟨B i, by rw [hSt i hi]; exact measurableSet_of_mem_sublevelCylinders ⟨S i, t i, rfl⟩,
      rfl⟩
  have hstage : ∀ k, ∀ᵐ a ∂μ, κ a (⋂ i ∈ s, F k i) = ∏ i ∈ s, κ a (F k i) := by
    intro k
    exact (hind k) s (fun i hi => hFmeas k i hi)
  filter_upwards [ae_all_iff.mpr hstage] with a ha
  have hinter : (⋂ i ∈ s, f i) = ⋃ k, ⋂ i ∈ s, F k i := by
    ext ω
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro h
      have : ∀ i ∈ s, ∃ k, ω ∈ F k i := fun i hi => by
        have := h i hi
        rw [hFunion i hi] at this
        exact mem_iUnion.mp this
      choose! K hK using this
      refine ⟨s.sup K, fun i hi => hFmono i hi (Finset.le_sup hi) (hK i hi)⟩
    · rintro ⟨k, hk⟩ i hi
      rw [hFunion i hi]
      exact mem_iUnion.mpr ⟨k, hk i hi⟩
  have hmonoInter : Monotone fun k => ⋂ i ∈ s, F k i := by
    intro k k' hkk'
    exact iInter₂_mono fun i hi => hFmono i hi hkk'
  have hL : Tendsto (fun k => κ a (⋂ i ∈ s, F k i)) atTop (𝓝 (κ a (⋂ i ∈ s, f i))) := by
    rw [hinter]
    exact tendsto_measure_iUnion_atTop hmonoInter
  have hR : Tendsto (fun k => ∏ i ∈ s, κ a (F k i)) atTop (𝓝 (∏ i ∈ s, κ a (f i))) := by
    apply ENNReal.tendsto_finsetProd_of_ne_top
    · intro i hi
      rw [hFunion i hi]
      exact tendsto_measure_iUnion_atTop (hFmono i hi)
    · intro i _
      exact measure_ne_top _ _
  exact tendsto_nhds_unique hL (hR.congr fun k => (ha k).symm)

/-- **Conditional form.** Conditional independence given a σ-field passes to
antitone pointwise limits of countable `ℝ≥0∞`-valued codes. -/
theorem iCondIndepFun_of_antitone_limit {Ω ι C : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Countable C] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Yk : ℕ → ι → Ω → C → ℝ≥0∞) (Y : ι → Ω → C → ℝ≥0∞)
    (hYk : ∀ k i, Measurable (Yk k i)) (hY : ∀ i, Measurable (Y i))
    (hanti : ∀ i ω c, Antitone fun k => Yk k i ω c)
    (hlim : ∀ i ω c, Tendsto (fun k => Yk k i ω c) atTop (𝓝 (Y i ω c)))
    (m' : MeasurableSpace Ω) (hm' : m' ≤ mΩ)
    (hind : ∀ k, iCondIndepFun m' hm' (Yk k) μ) : iCondIndepFun m' hm' Y μ :=
  @kernel_iIndepFun_of_antitone_limit Ω Ω ι C m' mΩ _ (@condExpKernel Ω mΩ _ μ _ m') _
    (@Measure.trim Ω m' mΩ μ hm')
    Yk Y hYk hY hanti hlim hind

/-- Monotonicity of the intrinsic rational code in the domain. -/
theorem intrinsicRationalArray_anti {d : ℕ} (D : ExtMetric (Space d)) {V U : Set (Space d)}
    (hVU : V ⊆ U) (pq : (Fin d → ℚ) × (Fin d → ℚ)) :
    S12.Backward.intrinsicRationalArray D U pq ≤ S12.Backward.intrinsicRationalArray D V pq := by
  unfold S12.Backward.intrinsicRationalArray
  refine le_iInf fun hp => le_iInf fun hq => ?_
  exact (iInf_le_of_le (hVU hp) (iInf_le_of_le (hVU hq) le_rfl)).trans
    (D.internal_anti hVU ⟨_, hp⟩ ⟨_, hq⟩)

/-- **Exhaustion identity.** Along an increasing open exhaustion `V_k ↑ U`,
the actual intrinsic code of `D^U` is the infimum (decreasing limit) of the
codes of `D^{V_k}`; only Euclidean continuity of the metric points is used. -/
theorem intrinsicRationalArray_eq_iInf_exhaustion {d : ℕ} (D : ExtMetric (Space d))
    (hD : Continuous D.val) {U : Set (Space d)} (V : ℕ → Set (Space d))
    (hV : ∀ k, IsOpen (V k)) (hmono : Monotone V) (hVU : ⋃ k, V k = U)
    (pq : (Fin d → ℚ) × (Fin d → ℚ)) :
    S12.Backward.intrinsicRationalArray D U pq =
      ⨅ k, S12.Backward.intrinsicRationalArray D (V k) pq := by
  apply le_antisymm
  · exact le_iInf fun k => intrinsicRationalArray_anti D (hVU ▸ subset_iUnion V k) pq
  · unfold S12.Backward.intrinsicRationalArray
    refine le_iInf fun hp => le_iInf fun hq => ?_
    rw [D.internal_eq_iInf_len]
    refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hPU => le_iInf fun hPa => le_iInf fun hPb => ?_
    have hcont : ContinuousOn P (Icc a b) := hD.comp_continuousOn hP.2
    have hcpt : IsCompact (P '' Icc a b) := isCompact_Icc.image_of_continuousOn hcont
    have hcover : P '' Icc a b ⊆ ⋃ k, V k := by
      rw [hVU]; rintro _ ⟨t, ht, rfl⟩; exact hPU ht
    obtain ⟨k, hk⟩ := hcpt.elim_directed_cover V hV hcover hmono.directed_le
    have hPk : MapsTo P (Icc a b) (V k) := fun t ht => hk ⟨t, ht, rfl⟩
    have ha' := hPk (left_mem_Icc.mpr hP.1)
    have hb' := hPk (right_mem_Icc.mpr hP.1)
    have hpk : HigherDimLFPP.ratPt pq.1 ∈ V k := by
      have : P a = HigherDimLFPP.ratPt pq.1 := hPa
      rw [← this]; exact ha'
    have hqk : HigherDimLFPP.ratPt pq.2 ∈ V k := by
      have : P b = HigherDimLFPP.ratPt pq.2 := hPb
      rw [← this]; exact hb'
    refine iInf_le_of_le k (iInf_le_of_le hpk (iInf_le_of_le hqk ?_))
    have h := D.internal_le_len (V k) hP hPk
    have e1 : (⟨P a, ha'⟩ : V k) = ⟨HigherDimLFPP.ratPt pq.1, hpk⟩ := Subtype.ext hPa
    have e2 : (⟨P b, hb'⟩ : V k) = ⟨HigherDimLFPP.ratPt pq.2, hqk⟩ := Subtype.ext hPb
    rw [← e1, ← e2]
    exact h

/-- **Touching boundaries.** Stage buffers whose closures are compact subsets
of pairwise disjoint open sets are positively separated. -/
theorem positive_separation_of_disjoint_open {d : ℕ} {U₁ U₂ K₁ K₂ : Set (Space d)}
    (hdisj : Disjoint U₁ U₂) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁U : K₁ ⊆ U₁) (hK₂U : K₂ ⊆ U₂) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, Δ ≤ dist x y := by
  obtain ⟨r, hr, hrK⟩ := Metric.exists_pos_forall_lt_edist hK₁ hK₂.isClosed
    (hdisj.mono hK₁U hK₂U)
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have h := hrK x hx y hy
  rw [edist_dist] at h
  have : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
  rw [this] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp h |>.le

/-- **SV-12.17 (Proposition 12.17).** For a (finite or countable) family of
deterministic open sets `U_i` with increasing open exhaustions `V_{i,k} ↑ U_i`,
if at every finite stage `k` the actual intrinsic codes of `D^{V_{i,k}}` are
conditionally independent given the noise σ-field `m'` (the finite-stage
conclusion of SV-12.16 + SV-12.15, available because the closures of the stage
buffers are positively separated, `positive_separation_of_disjoint_open`),
then the actual intrinsic codes of `D^{U_i}` are conditionally independent
given `m'`. -/
theorem intrinsic_iCondIndepFun {d : ℕ} {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → ExtMetric (Space d)) (hD : ∀ ω, Continuous (D ω).val)
    (U : ι → Set (Space d)) (V : ι → ℕ → Set (Space d))
    (hVopen : ∀ i k, IsOpen (V i k)) (hVmono : ∀ i, Monotone (V i))
    (hVU : ∀ i, ⋃ k, V i k = U i)
    (hmeasV : ∀ i k, Measurable fun ω => S12.Backward.intrinsicRationalArray (D ω) (V i k))
    (hmeasU : ∀ i, Measurable fun ω => S12.Backward.intrinsicRationalArray (D ω) (U i))
    (m' : MeasurableSpace Ω) (hm' : m' ≤ mΩ)
    (hstage : ∀ k, iCondIndepFun m' hm'
      (fun i ω => S12.Backward.intrinsicRationalArray (D ω) (V i k)) μ) :
    iCondIndepFun m' hm' (fun i ω => S12.Backward.intrinsicRationalArray (D ω) (U i)) μ := by
  have hanti : ∀ i ω c, Antitone fun k =>
      S12.Backward.intrinsicRationalArray (D ω) (V i k) c := by
    intro i ω c k k' hkk'
    exact intrinsicRationalArray_anti (D ω) (hVmono i hkk') c
  have hlim : ∀ i ω c, Tendsto (fun k => S12.Backward.intrinsicRationalArray (D ω) (V i k) c)
      atTop (𝓝 (S12.Backward.intrinsicRationalArray (D ω) (U i) c)) := by
    intro i ω c
    rw [intrinsicRationalArray_eq_iInf_exhaustion (D ω) (hD ω) (V i) (hVopen i) (hVmono i)
      (hVU i) c]
    exact tendsto_atTop_iInf (hanti i ω c)
  exact @iCondIndepFun_of_antitone_limit Ω ι _ mΩ _ _ μ _
    (fun k i ω => S12.Backward.intrinsicRationalArray (D ω) (V i k))
    (fun i ω => S12.Backward.intrinsicRationalArray (D ω) (U i))
    (fun k i => hmeasV i k) hmeasU hanti hlim m' hm' hstage

/-- **SV-12.17, compatible tuples.** For finitely many metrics `D j` retained
jointly from one compatible enhanced limit, the vector-valued intrinsic codes
`(D_j^{U_i})_j` are conditionally independent across the spatial index `i`,
from the same finite-stage products for the joint tuples. -/
theorem intrinsic_iCondIndepFun_tuples {d : ℕ} {Ω ι J : Type*} [Countable J]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : J → Ω → ExtMetric (Space d)) (hD : ∀ j ω, Continuous (D j ω).val)
    (U : ι → Set (Space d)) (V : ι → ℕ → Set (Space d))
    (hVopen : ∀ i k, IsOpen (V i k)) (hVmono : ∀ i, Monotone (V i))
    (hVU : ∀ i, ⋃ k, V i k = U i)
    (hmeasV : ∀ i k, Measurable fun ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
      S12.Backward.intrinsicRationalArray (D c.1 ω) (V i k) c.2)
    (hmeasU : ∀ i, Measurable fun ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
      S12.Backward.intrinsicRationalArray (D c.1 ω) (U i) c.2)
    (m' : MeasurableSpace Ω) (hm' : m' ≤ mΩ)
    (hstage : ∀ k, iCondIndepFun m' hm'
      (fun i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
        S12.Backward.intrinsicRationalArray (D c.1 ω) (V i k) c.2) μ) :
    iCondIndepFun m' hm'
      (fun i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
        S12.Backward.intrinsicRationalArray (D c.1 ω) (U i) c.2) μ := by
  have hanti : ∀ i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))), Antitone fun k =>
      S12.Backward.intrinsicRationalArray (D c.1 ω) (V i k) c.2 := by
    intro i ω c k k' hkk'
    exact intrinsicRationalArray_anti (D c.1 ω) (hVmono i hkk') c.2
  have hlim : ∀ i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))),
      Tendsto (fun k => S12.Backward.intrinsicRationalArray (D c.1 ω) (V i k) c.2)
      atTop (𝓝 (S12.Backward.intrinsicRationalArray (D c.1 ω) (U i) c.2)) := by
    intro i ω c
    rw [intrinsicRationalArray_eq_iInf_exhaustion (D c.1 ω) (hD c.1 ω) (V i) (hVopen i)
      (hVmono i) (hVU i) c.2]
    exact tendsto_atTop_iInf (hanti i ω c)
  exact @iCondIndepFun_of_antitone_limit Ω ι _ mΩ _ _ μ _
    (fun k i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
      S12.Backward.intrinsicRationalArray (D c.1 ω) (V i k) c.2)
    (fun i ω (c : J × ((Fin d → ℚ) × (Fin d → ℚ))) =>
      S12.Backward.intrinsicRationalArray (D c.1 ω) (U i) c.2)
    (fun k i => hmeasV i k) hmeasU hanti hlim m' hm' hstage

end PositiveQMetric

#print axioms PositiveQMetric.kernel_iIndepFun_of_antitone_limit
#print axioms PositiveQMetric.intrinsicRationalArray_eq_iInf_exhaustion
#print axioms PositiveQMetric.positive_separation_of_disjoint_open
#print axioms PositiveQMetric.intrinsic_iCondIndepFun
#print axioms PositiveQMetric.intrinsic_iCondIndepFun_tuples
