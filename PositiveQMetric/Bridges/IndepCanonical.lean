import PositiveQMetric.Bridges.IndepCore

/-!
# INDEP-1: fine-block independence for the canonical limit

Proposition 12.17 (paper pp. 49–50, text lines 2621–2657), in the form used by
Lemma 2.9 (§2.4, text lines 591–616) and §13.2 (Lemma 13.7, Corollary 13.9,
text lines 3054–3060, 3213–3223): "Before taking limits the complete blocks
`(W|A_i, fine-field metric coordinates in V_i)` are independent of one another
… Their joint limit retains this independence … The kernels of the fine
coordinates depend only on their indicated restrictions of W."

`CanonicalFineBlocks` records what the enhanced extraction (SV-11.2) retains
for a family of fine labels: one fine block per label, with its OWN spatial
footprint and its OWN scale cutoff (per-annulus cutoffs `γ r_i`, or per-level
cutoffs for lattice sites), prelimit codes that are functions of the white
noise on `footprint × (0, cutoff]`, and almost-sure convergence of every
block code. The code space `FineBlockCode = ℕ → ℝ≥0∞` holds countably many
coordinates, so one block can carry both fine metrics (D and E) at once.

Main result, `CanonicalFineBlocks.iIndepFun`: for every finite family of labels
whose footprints are pairwise disjoint, the LIMITING block codes are mutually
independent. The scale intervals may overlap; only the spatial footprints need
to be disjoint. `CanonicalFineBlocks.iIndepSet` then gives the independence
of any labels that are (up to null sets) measurable functions of their own
limiting blocks (`CanonicalFineBlocks.Reads`).

Nothing here assumes that the limiting metric is a function of the field: the
blocks are those of the enhanced coupling, before field determination, and the
same statement covers conditional canonical samples (a constant sequence of
codes is allowed, which is also the after-determination case).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric.Bridges

/-- The code space of one fine block: countably many extended-real
coordinates (for instance the rational-pair internal distances of both fine
metrics on the rational polycubes of the buffer, interleaved). It is Polish. -/
abbrev FineBlockCode : Type := ℕ → ℝ≥0∞

/-- **The enhanced canonical limit with retained fine blocks** (SV-11.2 for the
blocks of Proposition 12.17), for a family `ι` of fine labels; label `i` has
spatial footprint `foot i` and scale cutoff `cut i`.

* `W n`: the white noise driving stage `n` (a common `W` is the constant
  sequence; Skorokhod copies are allowed).
* `Yn n i`: the prelimit block code of label `i` at stage `n`. For all large
  `n` it is measurable for the completed σ-field of `W n` on
  `foot i × (0, cut i]` (Proposition 12.17: "for sufficiently small convolution
  cutoffs the fine field `H_(0,s) ∗ ρ_ε` on `V_i` depends only on `W|A_i`";
  for the actual fine LFPP coordinates this is
  `IsFineVersion.measurable_lfppDistanceIn_fineBlock`).
* `Y i`: the limiting block code, measurable; `tendsto`: SV-11.2, the retained
  coordinates converge almost surely. -/
structure CanonicalFineBlocks {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (foot : ι → Set (HigherDimLFPP.Rd d)) (cut : ι → ℝ) where
  W : ℕ → HigherDimLFPP.WN d → Ω → ℝ
  whiteNoise : ∀ n, HigherDimLFPP.IsWhiteNoise P (W n)
  Yn : ℕ → ι → Ω → FineBlockCode
  Y : ι → Ω → FineBlockCode
  noise_local : ∀ i, ∀ᶠ n in atTop,
    Measurable[HigherDimLQGMetric.wnsSigma P (W n) (foot i) (cut i)] (Yn n i)
  measurable_Y : ∀ i, Measurable (Y i)
  tendsto : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => Yn n i ω) atTop (𝓝 (Y i ω))

namespace CanonicalFineBlocks

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type*} {foot : ι → Set (HigherDimLFPP.Rd d)} {cut : ι → ℝ}

/-- **Fine-block independence for the canonical limit.** For every finite
family of labels with pairwise disjoint spatial footprints, the limiting fine
block codes are mutually independent. -/
theorem iIndepFun [IsProbabilityMeasure P] (B : CanonicalFineBlocks P foot cut)
    {J : Type*} [Fintype J] (κ : J → ι)
    (hdisj : Pairwise fun j k => Disjoint (foot (κ j)) (foot (κ k))) :
    ProbabilityTheory.iIndepFun (fun j => B.Y (κ j)) P := by
  have hev : ∀ᶠ n in atTop, ∀ j, Measurable[HigherDimLQGMetric.wnsSigma P (B.W n)
      (foot (κ j)) (cut (κ j))] (B.Yn n (κ j)) :=
    eventually_all.mpr fun j => B.noise_local (κ j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hloc : ∀ n j, Measurable[HigherDimLQGMetric.wnsSigma P (B.W (n + N))
      (foot (κ j)) (cut (κ j))] (B.Yn (n + N) (κ j)) :=
    fun n => hN (n + N) (Nat.le_add_left N n)
  refine iIndepFun_of_ae_tendsto (Xn := fun n j => B.Yn (n + N) (κ j))
    (fun n j => measurable_of_noise_local (hloc n j)) (fun j => B.measurable_Y (κ j))
    (Eventually.of_forall fun n => iIndepFun_of_noise_local (B.whiteNoise (n + N))
      (fun j => foot (κ j)) hdisj (fun j => cut (κ j)) _ (hloc n)) fun j => ?_
  filter_upwards [B.tendsto (κ j)] with ω hω
  exact hω.comp (tendsto_add_atTop_nat N)

/-- A family of events is read off the limiting fine blocks: each event is,
up to a null set, a measurable function of its own limiting block code. -/
def Reads (B : CanonicalFineBlocks P foot cut) (bad : ι → Set Ω) : Prop :=
  ∀ i, ∃ A : Set FineBlockCode, MeasurableSet A ∧ bad i =ᵐ[P] B.Y i ⁻¹' A

/-- **Fine-label independence for the canonical limit.** Labels read off the
limiting fine blocks are mutually independent on every finite family with
pairwise disjoint footprints. -/
theorem iIndepSet [IsProbabilityMeasure P] (B : CanonicalFineBlocks P foot cut)
    {bad : ι → Set Ω} (hread : B.Reads bad)
    {J : Type*} [Fintype J] (κ : J → ι)
    (hdisj : Pairwise fun j k => Disjoint (foot (κ j)) (foot (κ k))) :
    ProbabilityTheory.iIndepSet (fun j => bad (κ j)) P := by
  choose A hA hbad using hread
  exact iIndepSet_of_ae_preimage (B.iIndepFun κ hdisj) (fun j => bad (κ j))
    (fun j => A (κ j)) (fun j => hA (κ j)) fun j => hbad (κ j)

/-- Reading is stable under taking complements, finite intersections and
a.e. modifications; the basic case is a measurable function of the block. -/
theorem reads_of_fun (B : CanonicalFineBlocks P foot cut) {bad : ι → Set Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (f : ∀ i, FineBlockCode → β i)
    (hf : ∀ i, Measurable (f i)) (S : ∀ i, Set (β i)) (hS : ∀ i, MeasurableSet (S i))
    (hbad : ∀ i, bad i =ᵐ[P] (fun ω => f i (B.Y i ω)) ⁻¹' S i) : B.Reads bad :=
  fun i => ⟨f i ⁻¹' S i, hf i (hS i), hbad i⟩

theorem reads_compl (B : CanonicalFineBlocks P foot cut) {bad : ι → Set Ω}
    (h : B.Reads bad) : B.Reads fun i => (bad i)ᶜ := by
  intro i
  obtain ⟨A, hA, hbad⟩ := h i
  exact ⟨Aᶜ, hA.compl, hbad.compl⟩

end CanonicalFineBlocks

/-- Named input form: a family of fine labels is carried by canonical fine
blocks with the footprints `foot` (some cutoffs, some enhanced coupling). -/
def CanonicalLocalLabels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (foot : ι → Set (HigherDimLFPP.Rd d)) (bad : ι → Set Ω) : Prop :=
  ∃ (cut : ι → ℝ) (B : CanonicalFineBlocks P foot cut), B.Reads bad

/-- Labels carried by canonical fine blocks are independent on disjoint
footprints. -/
theorem CanonicalLocalLabels.iIndepSet {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    {foot : ι → Set (HigherDimLFPP.Rd d)} {bad : ι → Set Ω}
    (h : CanonicalLocalLabels P foot bad) {J : Type*} [Fintype J] (κ : J → ι)
    (hdisj : Pairwise fun j k => Disjoint (foot (κ j)) (foot (κ k))) :
    ProbabilityTheory.iIndepSet (fun j => bad (κ j)) P := by
  obtain ⟨cut, B, hread⟩ := h
  exact B.iIndepSet hread κ hdisj

/-- **The field-measurable case** (a strong competitor, or any metric already
known to be local: "For a strong competitor its actual intrinsic locality gives
the same dependence", text lines 3223–3224). Labels measurable for the
completed white-noise σ-field of their own footprint and cutoff are carried by
canonical fine blocks: the constant sequence of their indicator codes. This is
E-24's first permitted alternative (`E24PermittedLabels`). -/
theorem canonicalLocalLabels_of_noise_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    {ι : Type*} (foot : ι → Set (HigherDimLFPP.Rd d)) (cut : ι → ℝ) (bad : ι → Set Ω)
    (hbad : ∀ i, MeasurableSet[HigherDimLQGMetric.wnsSigma P W (foot i) (cut i)] (bad i)) :
    CanonicalLocalLabels P foot bad := by
  classical
  let code : ι → Ω → FineBlockCode := fun i ω _ => (bad i).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hloc : ∀ i, Measurable[HigherDimLQGMetric.wnsSigma P W (foot i) (cut i)] (code i) :=
    fun i => @measurable_pi_iff _ _ _ (HigherDimLQGMetric.wnsSigma P W (foot i) (cut i)) _ _
      |>.mpr fun _ => (measurable_const.indicator (hbad i))
  refine ⟨cut, ⟨fun _ => W, fun _ => hW, fun _ => code, code,
    fun i => Eventually.of_forall fun _ => hloc i,
    fun i => measurable_of_noise_local (hloc i), fun i => ae_of_all _ fun _ => tendsto_const_nhds⟩,
    fun i => ⟨{c | c 0 = 1}, measurableSet_eq_fun (measurable_pi_apply 0) measurable_const,
      Filter.EventuallyEq.of_eq ?_⟩⟩
  ext ω
  by_cases h : ω ∈ bad i <;> simp [code, h]

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.canonicalLocalLabels_of_noise_measurable
#print axioms PositiveQMetric.Bridges.CanonicalFineBlocks.iIndepFun
#print axioms PositiveQMetric.Bridges.CanonicalFineBlocks.iIndepSet
#print axioms PositiveQMetric.Bridges.CanonicalLocalLabels.iIndepSet
