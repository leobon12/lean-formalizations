import GMCTilings.Voronoi.LocalGeometry
import GMCTilings.Poisson.Kernel
import GMCTilings.Frozen.IsCoxGiven

/-!
# Poisson processes given the field: Borel–Cantelli for every joint law (packet PW2-G, Proposition 8.10)

Proposition 8.10 of the revised paper takes, for each `m ∈ ℕ`, a Poisson point process `Λ_m` with intensity `m µ_{h,γ}`
conditional on `h` (GMCTilings' frozen `IsCoxGiven h Λ_m (m • µ_·)`), and the joint law of `(Λ_m)_m` is not specified. Its
almost sure "for all sufficiently large `m`" therefore needs per-`m` failure probabilities, summable for almost every field:

* `ae_eventually_notMem_of_isCoxGiven`: **conditional Borel–Cantelli**. For measurable events `B m` of configurations with
  `∑_m P_{I_m(f)}(B m) < ∞` for almost every field value `f = h ω`, almost surely `Λ_m ∉ B m` for all large `m`, for every
  joint law of the `Λ_m` (only the conditional laws given `h` enter).
* `pairCount s N`: the number of ordered pairs of distinct atoms of a finite configuration at distance `< s`, a measurable
  functional (`measurable_pairCount`); `lintegral_pairCount_restrict` (two-point Mecke formula): its mean under a Poisson law
  restricted to `A` is `∫_A ∫_A 1{0 < |x − y| < s} M(dy) M(dx)`; `one_le_pairCount`: two distinct atoms at distance `< s`
  give `pairCount ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalkGMC

open GMCTilings GMCTilings.Poisson

/-! ### Conditional Borel–Cantelli -/

section Cox

variable {Ω F X : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Conditional Borel–Cantelli for Poisson processes given a random intensity.** If, for each `m`, `N m` is a Poisson
process with intensity `I m (h ω)` conditional on `h` (`IsCoxGiven`), the events `B m` are measurable, the conditional
probabilities `f ↦ P_{I m f}(B m)` are measurable, and their sum is finite for almost every `ω`, then almost surely
`N m ω ∉ B m` for all large `m`. No assumption is made on the joint law of the `N m`. -/
theorem ae_eventually_notMem_of_isCoxGiven {h : Ω → F} (hh : Measurable h) {N : ℕ → Ω → Config X}
    {I : ℕ → F → Measure X} (hC : ∀ m, IsCoxGiven h (N m) (I m) P) {B : ℕ → Set (Config X)}
    (hB : ∀ m, MeasurableSet (B m)) (hmeas : ∀ m, Measurable fun f => pppLaw (I m f) (B m))
    (hsum : ∀ᵐ ω ∂P, ∑' m, pppLaw (I m (h ω)) (B m) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, N m ω ∉ B m := by
  set s : F → ℝ≥0∞ := fun f => ∑' m, pppLaw (I m f) (B m) with hs
  have hsm : Measurable s := Measurable.tsum hmeas
  have hK : ∀ K : ℕ, ∀ᵐ ω ∂P, s (h ω) ≤ K → ∀ᶠ m in atTop, N m ω ∉ B m := by
    intro K
    set A : Set F := {f | s f ≤ K} with hA
    have hAm : MeasurableSet A := hsm measurableSet_Iic
    set E : ℕ → Set Ω := fun m => h ⁻¹' A ∩ N m ⁻¹' B m with hE
    have hEm : ∀ m, P (E m) = ∫⁻ ω in h ⁻¹' A, pppLaw (I m (h ω)) (B m) ∂P := fun m =>
      (hC m).joint A (B m) hAm (hB m)
    have hsumE : ∑' m, P (E m) ≠ ⊤ := by
      simp_rw [hEm]
      rw [← lintegral_tsum (f := fun m ω => pppLaw (I m (h ω)) (B m)) (μ := P.restrict (h ⁻¹' A))
        fun m => ((hmeas m).comp hh).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in h ⁻¹' A, (K : ℝ≥0∞) ∂P) ?_ ?_
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (measure_ne_top _ _)
      · refine setLIntegral_mono' (hh hAm) fun ω hω => ?_
        exact hω
    filter_upwards [ae_eventually_notMem hsumE] with ω hω hsK
    filter_upwards [hω] with m hm hNm
    exact hm ⟨hsK, hNm⟩
  filter_upwards [ae_all_iff.2 hK, hsum] with ω hω hfin
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hfin
  exact hω K hK.le

end Cox

/-! ### The pair count -/

section Pair

variable {d : ℕ}

open BouRabeeGwynne

/-- The indicator of ordered pairs of distinct points at distance `< s`. -/
noncomputable def pairInd (s : ℝ) : Euc d × Euc d → ℝ≥0∞ :=
  ({p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d)).indicator 1

theorem measurableSet_pairSet (s : ℝ) :
    MeasurableSet ({p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d)) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet.diff isClosed_diagonal.measurableSet

theorem measurable_pairInd (s : ℝ) : Measurable (pairInd (d := d) s) :=
  measurable_one.indicator (measurableSet_pairSet s)

/-- **The pair count** of a configuration: `∫∫ 1{0 < |x − y| < s} N(dy) N(dx)` for finite `N` (the number of ordered pairs of
distinct atoms at distance `< s` of a point measure), and `0` for infinite `N`. -/
noncomputable def pairCount (s : ℝ) (N : Config (Euc d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, pairInd s (x, y) ∂finPart N ∂finPart N

theorem measurable_pairCount (s : ℝ) : Measurable (pairCount (d := d) s) := by
  have hFm : Measurable fun p : Euc d × Euc d × Config (Euc d) => pairInd s (p.1, p.2.1) :=
    (measurable_pairInd s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hGin : Measurable fun p : Euc d × Config (Euc d) => ∫⁻ y, pairInd s (p.1, y) ∂finPart p.2 :=
    measurable_lintegral_finPart_param (F := fun x y _ => pairInd s (x, y)) hFm
  exact measurable_lintegral_finPart hGin

/-- **Two-point Mecke formula for the pair count**: under a Poisson law with intensity `M`, the mean pair count of the
restriction to a set `A` of finite mass is `∫_A ∫_A 1{0 < |x − y| < s} M(dy) M(dx)`. -/
theorem lintegral_pairCount_restrict {M : Measure (Euc d)} {L : Measure (Config (Euc d))} (hL : IsPoissonLaw M L)
    {A : Set (Euc d)} (hA : MeasurableSet A) (hfin : M A ≠ ⊤) (s : ℝ) :
    ∫⁻ N, pairCount s (N.restrict A) ∂L = ∫⁻ x in A, ∫⁻ y in A, pairInd s (x, y) ∂M ∂M := by
  have hF : IsFiniteMeasure (M.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hlaw := (hL.restrict hA).eq_finiteLaw
  have hmr := measurable_config_restrict (X := Euc d) hA
  have hFm : Measurable fun p : Euc d × Euc d × Config (Euc d) => pairInd s (p.1, p.2.1) :=
    (measurable_pairInd s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hFd : ∀ (x : Euc d) (N : Config (Euc d)), pairInd s (x, x) = 0 := fun x _ =>
    indicator_of_notMem (fun hm => hm.2 rfl) _
  have hmecke := lintegral_mecke_two (M.restrict A) (F := fun x y _ => pairInd s (x, y)) hFm hFd
  simp only [lintegral_const, measure_univ, mul_one] at hmecke
  rw [← lintegral_map (measurable_pairCount s) hmr, hlaw, ← hmecke]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finiteLaw_univ_ne_top (M.restrict A)] with N hN
  simp only [pairCount, finPart_of_ne_top hN]

/-- **Markov for the pair count**: the probability that the restriction to `A` has pair count `≥ 1` is at most
`∫_A ∫_A 1{0 < |x − y| < s} M(dy) M(dx)`. -/
theorem measure_one_le_pairCount_le {M : Measure (Euc d)} {L : Measure (Config (Euc d))} (hL : IsPoissonLaw M L)
    {A : Set (Euc d)} (hA : MeasurableSet A) (hfin : M A ≠ ⊤) (s : ℝ) :
    L {N | 1 ≤ pairCount s (N.restrict A)} ≤ ∫⁻ x in A, ∫⁻ y in A, pairInd s (x, y) ∂M ∂M := by
  rw [← lintegral_pairCount_restrict hL hA hfin s]
  have hm : Measurable fun N : Config (Euc d) => pairCount s (N.restrict A) :=
    (measurable_pairCount s).comp (measurable_config_restrict hA)
  have := mul_meas_ge_le_lintegral (μ := L) hm 1
  simpa using this

/-- **Two distinct atoms at distance `< s` give pair count `≥ 1`** (for a point measure). -/
theorem one_le_pairCount {N : Config (Euc d)} (hN : IsPointMeasure N) {s : ℝ} {x y : Euc d} (hxy : x ≠ y)
    (hdist : dist x y < s) (hx : N {x} ≠ 0) (hy : N {y} ≠ 0) : 1 ≤ pairCount s N := by
  obtain ⟨n, z, hz⟩ := hN
  have hfinN : N univ ≠ ⊤ := by
    rw [hz]
    simp [Measure.finsetSum_apply]
  have hatom : ∀ a : Euc d, N {a} ≠ 0 → ∃ i, z i = a := by
    intro a ha
    by_contra hcon
    push Not at hcon
    apply ha
    rw [hz, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton a)]
    simp [hcon i]
  obtain ⟨i, rfl⟩ := hatom x hx
  obtain ⟨j, rfl⟩ := hatom y hy
  simp only [pairCount, finPart_of_ne_top hfinN]
  rw [hz, lintegral_finsetSum_measure]
  have hg := measurable_pairInd (d := d) s
  have hgm : ∀ x : Euc d, Measurable fun y => pairInd s (x, y) := fun x => hg.comp measurable_prodMk_left
  have hin : Measurable fun x => ∫⁻ y, pairInd s (x, y) ∂(∑ k, Measure.dirac (z k) : Config (Euc d)) := by
    simp_rw [lintegral_finsetSum_measure]
    exact Finset.measurable_sum _ fun k _ => by
      simp_rw [lintegral_dirac' _ (hgm _)]
      exact hg.comp (measurable_id.prodMk measurable_const)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [lintegral_dirac' _ hin, lintegral_finsetSum_measure]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  rw [lintegral_dirac' _ (hgm _)]
  have hmem : (z i, z j) ∈ {p : Euc d × Euc d | dist p.1 p.2 < s} \ diagonal (Euc d) := ⟨hdist, hxy⟩
  simp [pairInd, hmem]

end Pair

end ParameterizedWalkGMC
