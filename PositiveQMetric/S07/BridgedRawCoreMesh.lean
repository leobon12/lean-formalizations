import PositiveQMetric.S03.Source

/-!
# SV-04.14 (second prover PR-SV-04-B3): §3's good-mesh event with a cube-uniform threshold


Adopted by §7 (PR-SV-07, 2026-12-10): copied unchanged from PR-SV-04-B3's withdrawn draft
(`planning/drafts/PR-SV-04-B3/withdrawn/`), with declarations renamed `b3_…` → `s07rc_…`
(and `s04RawCoreConstructionInput_*` → `s07_s04RawCoreConstructionInput_*`), so that it cannot
clash with a later §4 landing of the same proof.

Proposition 3.3, (3.4), paper p. 16, source text lines 794–827; used by Lemma 4.5
(text lines 1148–1171, blueprint step SV-04.14).

§3's `good_mesh_event` (`S03/SourceProbability.lean`) states its high-quantile threshold
`q₀` *after* the working cube `B̄_R(z)`: `∀ z R, ∃ q₀ c C B, …`. Its proof, however, chooses
`q₀` from the finite dependence range `R* = ⌈2 max(R_g, 3 + R_g/2)⌉ + 2`,
`R_g = 2 + R_K + R_ρ`, which does not depend on the cube. The random-core statement of
SV-04.14 consumed by §7 (`S04RawCoreConstructionInput`) fixes the threshold before the
buffered family (hence before the working cube), so the uniform order is needed:
`∃ q₀, ∀ z R, ∃ c C B, …`.

This file re-proves the two §3 statements with the quantifiers in that order, by the same
proof (no §3 file is edited):

* `s07rc_fine_mesh_label_properties_uniform` (from `fine_mesh_label_properties`,
  `S03/MeshProbability.lean:362`);
* `s07rc_good_mesh_event_uniform` (from `good_mesh_event`, `S03/SourceProbability.lean:113`);
* `s07rc_good_mesh_event_uniform_source`: the actual fields of §3's `SourceBridge`, no inputs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox nbr)
open HigherDimLQGMetric.DGZ (SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- Copy of the private `peierls_properties_univ` of `S03/SourceProbability.lean`. -/
theorem s07rc_peierls_properties_univ {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R N m : ℕ) (ε : ℝ≥0∞) :
    (∀ v : Zd d, MeasurableSet (univ : Set Ω)) ∧
      (∀ v : Zd d, P (univ : Set Ω)ᶜ ≤ ε) ∧
      ProductBound P (fun _ : Zd d => (univ : Set Ω)ᶜ) R ∧
      ∀ ω, {v : Zd d | ω ∉ (univ : Set Ω)} ⊆
        (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d)) := by
  refine ⟨fun _ => MeasurableSet.univ, fun _ => by simp, ?_,
    fun _ _ h => False.elim (h (mem_univ _))⟩
  intro S _
  by_cases hS : S = ∅
  · subst S
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have he : (⋂ a ∈ S, (univ : Set Ω)ᶜ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (mem_iInter.mp (mem_iInter.mp hω v) hv) (mem_univ ω)
    rw [he, measure_empty]
    exact bot_le

/-- `fine_mesh_label_properties` with the dependence range `R*` chosen before the
working cube (it depends only on `R_K` and `R_ρ`). -/
theorem s07rc_fine_mesh_label_properties_uniform {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) :
    ∃ Rstar : ℕ, ∀ (z : Space d) (R : ℝ), ∃ N : ℕ, ∀ ξ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
      let Good : (m : ℕ) → m ≤ n → Zd d → Set Ω := fun m hmn =>
        meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
          (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R)
      let pbad : ℝ≥0∞ := (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q))
      (∀ (m : ℕ) (hmn : m ≤ n), (∀ v, MeasurableSet (Good m hmn v)) ∧
        (∀ v, P (Good m hmn v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Good m hmn v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Good m hmn v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) ∧
      (∀ (m : ℕ) (hmn : m < n),
        let Nice := meshNice (Good m hmn.le) (Good (m + 1) hmn)
        (∀ v, MeasurableSet (Nice v)) ∧ (∀ v, P (Nice v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Nice v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Nice v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) := by
  let Rg := 2 + R_K + Rρ
  let Rn := max Rg (3 + Rg / 2)
  let Rstar : ℕ := ⌈2 * Rn⌉₊ + 2
  have hstar : 2 * Rn ≤ ((Rstar : ℤ) : ℝ) := by
    have h := Nat.le_ceil (2 * Rn)
    dsimp only [Rstar]
    push_cast
    linarith
  have hstarg : 2 * Rg ≤ ((Rstar : ℤ) : ℝ) :=
    (by linarith [le_max_left Rg (3 + Rg / 2)] : 2 * Rg ≤ 2 * Rn).trans hstar
  refine ⟨Rstar, fun z R => ?_⟩
  let N₀ : ℕ := ⌈‖z‖ + R⌉₊ + 1
  let N : ℕ := 2 * N₀ + 6
  have hN₀ : ‖z‖ + R ≤ (N₀ : ℝ) := by
    have h := Nat.le_ceil (‖z‖ + R)
    dsimp only [N₀]
    push_cast
    linarith
  have hN : ‖z‖ + R ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ (N₀ : ℝ))]
  refine ⟨N, ?_⟩
  intro ξ q hq0 hq1 n
  dsimp only
  constructor
  · intro m hmn
    have hlocal := meshGood_noise_local P W hloc hmn ξ
      (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R)
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · intro v
      have hg := meshGood_failure hd P h210 hsym hX ξ q hq0 hq1 hmn (cbox z R) v
      apply hg.trans
      calc 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) =
          1 * (2 * d * (1 - ENNReal.ofReal q)) := by simp
        _ ≤ (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) := by
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0∞) ≤ (13 : ℝ≥0∞) ^ d))
            (by positivity)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstarg
        (fun v => (hlocal v).compl)
    · exact meshGood_bad_dyadic_boxF ξ _ m _ (Subset.refl _) hN
  · intro m hmn
    have hlocal := meshNice_noise_local P W hloc hmn ξ
      (pointQuantile P (fun k => X k) ξ q (n - m))
      (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) (cbox z R)
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · exact meshNice_failure_quantile hd P h210 hsym hX ξ q hq0 hq1 hmn (cbox z R)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstar
        (fun v => (hlocal v).compl)
    · exact meshNice_bad_dyadic_boxF ξ _ _ m _ _ (Subset.refl _) hN₀

/-- SV-03.8 / (3.4) with the high-quantile threshold `q₀` uniform over all working cubes
`B̄_R(z)` (same proof as `good_mesh_event`). -/
theorem s07rc_good_mesh_event_uniform {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ (z : Space d) (R : ℝ),
      ∃ c C : ℝ, ∃ B : ℕ, 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ H X F ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ H X F ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox z R) M n,
          ω ∈ regularSplitEvent P ρ H X F ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  obtain ⟨Rstar, hRstar⟩ := s07rc_fine_mesh_label_properties_uniform hd P hW h210 hsym hX hloc
  obtain ⟨q₀, hq₀pos, hq₀one, ε, θ, hθ, hεθ, h3, hqε⟩ :=
    high_quantile_peierls_constants d Rstar
  refine ⟨q₀, hq₀pos, hq₀one, fun z R => ?_⟩
  obtain ⟨N, hprops⟩ := hRstar z R
  refine ⟨Real.log 2, 2 * (2 * (N : ℝ) + 1) ^ d, 2,
    Real.log_pos (by norm_num), by positivity, by omega, ?_⟩
  intro ξ q hq hq1 M n _hMn
  have hq0 : 0 < q := hq₀pos.trans hq
  have hpbad := hqε q hq hq1
  obtain ⟨hg, hn⟩ := hprops ξ q hq0 hq1 n
  let Good : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffGoodLabels P X F ξ q (cbox z R) n m v else univ
  let Nice : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffNiceLabels P X F ξ q (cbox z R) n m v else univ
  let Props := fun (Label : Zd d → Set Ω) (m : ℕ) =>
    (∀ v, MeasurableSet (Label v)) ∧ (∀ v, P (Label v)ᶜ ≤ ε) ∧
      ProductBound P (fun v => (Label v)ᶜ) Rstar ∧
      ∀ ω, {v | ω ∉ Label v} ⊆ (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))
  have hG : ∀ m, Props (Good m) m := by
    intro m
    by_cases hm : m < n
    · have hgm := hg m hm.le
      have hge : Good m = fineGoodLabel P X F ξ q (cbox z R) m n hm.le := by
        funext v
        simp only [Good, if_pos hm, cutoffGoodLabels_eq P X F ξ q (cbox z R) hm.le]
      rw [hge]
      exact ⟨hgm.1, fun v => (hgm.2.1 v).trans hpbad, hgm.2.2.1, hgm.2.2.2⟩
    · simpa only [Props, Good, if_neg hm] using s07rc_peierls_properties_univ P Rstar N m ε
  have hN : ∀ m, Props (Nice m) m := by
    intro m
    by_cases hm : m < n
    · have hnm := hn m hm
      have hne : Nice m = fineNiceLabel P X F ξ q (cbox z R) m n hm := by
        funext v
        simp only [Nice, if_pos hm, cutoffNiceLabels_eq P X F ξ q (cbox z R) hm]
      rw [hne]
      exact ⟨hnm.1, fun v => (hnm.2.1 v).trans hpbad, hnm.2.2.1, hnm.2.2.2⟩
    · simpa only [Props, Nice, if_neg hm] using s07rc_peierls_properties_univ P Rstar N m ε
  have hprob := good_mesh_event_of_peierls P (regularSplitEvent P ρ H X F)
    (measurableSet_regularSplitEvent P ρ H X F) (regularSplitEvent_compl_null h210)
    Good Nice (fun m => (hG m).1) (fun m => (hN m).1) Rstar N ε θ hθ hεθ h3
    (fun m => (hG m).2.1) (fun m => (hN m).2.1)
    (fun m => (hG m).2.2.1) (fun m => (hN m).2.2.1)
    (fun m v ω hv => mem_boxF.mp ((hG m).2.2.2 ω hv))
    (fun m v ω hv => mem_boxF.mp ((hN m).2.2.2 ω hv)) M n
  have hevent : goodMeshEvent (regularSplitEvent P ρ H X F) Good Nice M n =
      sourceGoodMeshEvent P ρ H X F ξ q (cbox z R) M n := by
    ext ω
    simp only [sourceGoodMeshEvent, goodMeshEvent, mem_inter_iff, mem_setOf_eq]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro m
    apply forall_congr'
    intro hm
    have hmn := (Finset.mem_Ico.mp hm).2
    simp only [Good, Nice, if_pos hmn]
  rw [hevent] at hprob
  refine ⟨hprob.1, ?_, ?_⟩
  · simpa only [meshTailWeight] using hprob.2
  · intro ω hω
    exact hω

/-- (3.4) for the actual fields (F-0's sharp, stationary and fine fields), with a
threshold `q₀` uniform over all working cubes, and no named input. -/
theorem s07rc_good_mesh_event_uniform_source {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ (z : Space d) (R : ℝ),
      ∃ c C : ℝ, ∃ B : ℕ, 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n,
          ω ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) ∧
          ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  have := hW.isProbabilityMeasure
  exact s07rc_good_mesh_event_uniform hd P hW (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (fun t => measurable_sourceStationary ρ hF.measurable t)
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ)

end PositiveQMetric

#print axioms PositiveQMetric.s07rc_good_mesh_event_uniform_source
