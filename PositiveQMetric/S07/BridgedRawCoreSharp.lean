import PositiveQMetric.S07.BridgedRawCore
import PositiveQMetric.S03.Sharp

/-!
# SV-04.14 in the sharp model (second prover PR-SV-04-B3)


Adopted by §7 (PR-SV-07, 2026-12-10): copied unchanged from PR-SV-04-B3's withdrawn draft
(`planning/drafts/PR-SV-04-B3/withdrawn/`), with declarations renamed `b3_…` → `s07rc_…`
(and `s04RawCoreConstructionInput_*` → `s07_s04RawCoreConstructionInput_*`), so that it cannot
clash with a later §4 landing of the same proof.

Lemma 4.5, text lines 1148–1171; blueprint SV-04.14 ("for a fixed model"). §7's sharp-model
wrappers (`S07/SharpModel.lean`, `S07/BridgedSharp.lean`) take
`S04RawCoreConstructionInput P H H ξ Q` with the sharp field `H` as both coarse and terminal
field. This file proves it for F-0's sharp field with no named input:
`s07_s04RawCoreConstructionInput_sharp_source`.

Ingredients:
* §3's sharp model (`S03/Sharp.lean`): labels with the exact split `H_n = H_r + H_{r,n}`
  (`sharp_split`), (3.3) `meshGood_failure_sharp` and the finite noise footprint
  `meshGood_noise_local_sharp`, the event `sharpGoodMeshEvent`;
* the threshold `q₀` made uniform over working cubes, as for the convolution model
  (`s07rc_good_mesh_event_of_uniform`: same proof as §3's `good_mesh_event_of`, quantifiers
  reordered; the dependence range `R*` depends only on `R_g = 2 + R_K`);
* the sharp chain bound `s07rc_sharp_macroscopic_chain_bound`: the forward prover's
  `macroscopic_chain_bound` with the convolution edge cost replaced by the sharp one
  (`s07rc_sharp_paid_edge_cost`, a copy of §3's private `sharp_paid_edge_cost`) and the core
  coarse field `H_r` itself (no mollifier, so the coarse supremum is over the domain);
* the depth, tail and constants exactly as in `s07_s04RawCoreConstructionInput_source`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (SmallClusters)

namespace PositiveQMetric

/-! ### (3.4) with a cube-uniform threshold, for any labels with (3.3) and a finite footprint -/

theorem s07rc_rscale_succ_half (m : ℕ) : rscale (m + 1) = rscale m / 2 := by
  simp only [rscale, pow_succ, div_eq_mul_inv]

/-- `fine_mesh_label_properties_of` (`S03/Sharp.lean:191`) with the dependence range chosen
before the working region. -/
theorem s07rc_fine_mesh_label_properties_of_uniform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)} {Rg : ℝ}
    (hfail : ∀ (Wplus : Set (Space d)) (ξ q : ℝ), 0 < q → q < 1 →
      ∀ (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      P (meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
        (pointQuantile P (fun k => X k) ξ q (n - m)) Wplus v)ᶜ ≤
        2 * d * (1 - ENNReal.ofReal q))
    (hloc : ∀ (Wplus : Set (Space d)) (ξ b : ℝ) (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rg * rscale m)) (rscale m)]
        (meshGood ξ (F (natCutoffs m n hmn)) (rscale m) b Wplus v)) :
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
  let Rn := max Rg (3 + Rg / 2)
  let Rstar : ℕ := ⌈2 * Rn⌉₊ + 2
  have hstar : 2 * Rn ≤ ((Rstar : ℤ) : ℝ) := by
    have h := Nat.le_ceil (2 * Rn)
    dsimp only [Rstar]
    push_cast
    linarith
  have hstarg : 2 * Rg ≤ ((Rstar : ℤ) : ℝ) :=
    (by linarith [le_max_left Rg (3 + Rg / 2)] : 2 * Rg ≤ 2 * Rn).trans hstar
  have hpb : ∀ q : ℝ, 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) ≤
      (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) := fun q => by
    calc 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) =
        1 * (2 * d * (1 - ENNReal.ofReal q)) := by simp
      _ ≤ (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0∞) ≤ (13 : ℝ≥0∞) ^ d))
          (by positivity)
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
    have hlocal := hloc (cbox z R) ξ (pointQuantile P (fun k => X k) ξ q (n - m)) m n hmn
    refine ⟨(fun v => (hlocal v).1),
      fun v => (hfail (cbox z R) ξ q hq0 hq1 m n hmn v).trans (hpb q), ?_, ?_⟩
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstarg
        (fun v => (hlocal v).compl)
    · exact meshGood_bad_dyadic_boxF ξ _ m _ (Subset.refl _) hN
  · intro m hmn
    have hlocal : ∀ v, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rn * rscale m)) (rscale m)]
        (meshNice (meshGood ξ (F (natCutoffs m n hmn.le)) (rscale m)
          (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R))
          (meshGood ξ (F (natCutoffs (m + 1) n hmn)) (rscale (m + 1))
          (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) (cbox z R)) v) := by
      apply meshNice_noise_local_of_local P W _ _ (rscale_pos m)
        (le_max_left _ _) (le_max_right _ _)
        (hloc (cbox z R) ξ (pointQuantile P (fun k => X k) ξ q (n - m)) m n hmn.le)
      intro w
      have h := hloc (cbox z R) ξ (pointQuantile P (fun k => X k) ξ q (n - (m + 1)))
        (m + 1) n hmn w
      rw [s07rc_rscale_succ_half] at h
      exact h
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · exact meshNice_failure P _ _ (hfail (cbox z R) ξ q hq0 hq1 m n hmn.le)
        (hfail (cbox z R) ξ q hq0 hq1 (m + 1) n hmn)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstar
        (fun v => (hlocal v).compl)
    · exact meshNice_bad_dyadic_boxF ξ _ _ m _ _ (Subset.refl _) hN₀

/-- `good_mesh_event_of` (`S03/Sharp.lean:301`) with the threshold uniform over cubes. -/
theorem s07rc_good_mesh_event_of_uniform {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)} (Reg : Set Ω) (hReg : MeasurableSet Reg)
    (hReg0 : P Regᶜ = 0) {Rg : ℝ}
    (hfail : ∀ (Wplus : Set (Space d)) (ξ q : ℝ), 0 < q → q < 1 →
      ∀ (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      P (meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
        (pointQuantile P (fun k => X k) ξ q (n - m)) Wplus v)ᶜ ≤
        2 * d * (1 - ENNReal.ofReal q))
    (hloc : ∀ (Wplus : Set (Space d)) (ξ b : ℝ) (m n : ℕ) (hmn : m ≤ n) (v : Zd d),
      MeasurableSet[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt (rscale m) v) (Rg * rscale m)) (rscale m)]
        (meshGood ξ (F (natCutoffs m n hmn)) (rscale m) b Wplus v)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ (z : Space d) (R : ℝ),
      ∃ c C : ℝ, ∃ B : ℕ, 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n) ∧
        (P (goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
          (cutoffNiceLabels P X F ξ q (cbox z R) n) M n,
          ω ∈ Reg ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  obtain ⟨Rstar, hRstar⟩ := s07rc_fine_mesh_label_properties_of_uniform P hW hfail hloc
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
  have hprob := good_mesh_event_of_peierls P Reg hReg hReg0
    Good Nice (fun m => (hG m).1) (fun m => (hN m).1) Rstar N ε θ hθ hεθ h3
    (fun m => (hG m).2.1) (fun m => (hN m).2.1)
    (fun m => (hG m).2.2.1) (fun m => (hN m).2.2.1)
    (fun m v ω hv => mem_boxF.mp ((hG m).2.2.2 ω hv))
    (fun m v ω hv => mem_boxF.mp ((hN m).2.2.2 ω hv)) M n
  have hevent : goodMeshEvent Reg Good Nice M n =
      goodMeshEvent Reg (cutoffGoodLabels P X F ξ q (cbox z R) n)
        (cutoffNiceLabels P X F ξ q (cbox z R) n) M n := by
    ext ω
    simp only [goodMeshEvent, mem_inter_iff, mem_setOf_eq]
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

/-- (3.4), sharp model, with the threshold uniform over working cubes. -/
theorem s07rc_good_mesh_event_sharp_uniform {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ (z : Space d) (R : ℝ),
      ∃ c C : ℝ, ∃ B : ℕ, 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n) ∧
        (P (sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox z R) M n,
          ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P (sourceSharp Hs fun k => (hH k).continuous)
              (sharpFine Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P (sourceSharp Hs fun k => (hH k).continuous)
              (sharpFine Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, h1, h2, h⟩ := s07rc_good_mesh_event_of_uniform P hW univ MeasurableSet.univ
    (by simp) (X := sourceSharp Hs fun k => (hH k).continuous)
    (F := sharpFine Hs fun k => (hH k).continuous) (Rg := 2 + R_K)
    (fun Wplus ξ q hq0 hq1 m n hmn v => meshGood_failure_sharp hd hW K hH ξ q hq0 hq1 hmn Wplus v)
    (fun Wplus ξ b m n hmn v => meshGood_noise_local_sharp hW K hH hK hmn ξ b Wplus v)
  refine ⟨q₀, h1, h2, fun z R => ?_⟩
  obtain ⟨c, C, B, h3, h4, h5, h'⟩ := h z R
  refine ⟨c, C, B, h3, h4, h5, fun ξ q hq hq1 M n hMn => ?_⟩
  obtain ⟨hm, hp, hω⟩ := h' ξ q hq hq1 M n hMn
  exact ⟨hm, hp, fun ω hmem => (hω ω hmem).2⟩

/-! ### The sharp chain bound -/

/-- Copy of §3's private `sharp_paid_edge_cost`: a genuine good edge costs at most
`r_j b exp(ξ sup_{T_j} H_j)`, because `H_n = H_j + H_{j,n}`. -/
theorem s07rc_sharp_paid_edge_cost {d : ℕ} {j : ℕ} (ξ : ℝ) (hξ : 0 ≤ ξ) (φ f G : C(Space d, ℝ))
    {b : ℝ} {S U Wplus : Set (Space d)} (hS : Bornology.IsBounded S)
    (hfit : tube (rawTubeConstant 0) j S ⊆ U ∩ Wplus)
    {x : Space d} (hx : x ∈ S) {a v : Zd d}
    (ha : latPt (rscale j) a ∈ cbox x (15 * (1 + (j : ℝ)) ^ 2 * rscale j))
    (hgood : latPt (rscale j) a ∉ Wplus ∨ ∀ v, LAdj a v →
      lfppDistOn ξ f (obox (latPt (rscale j) a) (2 * rscale j))
        (latPt (rscale j) a) (latPt (rscale j) v) ≤ rscale j * b)
    (hav : LAdj a v) (hsplit : ∀ w, φ w = G w + f w) :
    weightedDistanceIn ξ φ U (latPt (rscale j) a) (latPt (rscale j) v) ≤
      ENNReal.ofReal (rscale j * b * Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S)) := by
  have hedge : obox (latPt (rscale j) a) (2 * rscale j) ⊆ tube (rawTubeConstant 0) j S :=
    fun z hz => s04_paid_buffer_point_mem_tube le_rfl (le_refl j) hx ha hz
      (fun i => by simp)
  have haT : latPt (rscale j) a ∈ tube (rawTubeConstant 0) j S :=
    hedge (HigherDimLFPP.DGZ.mem_obox_self _ (by nlinarith [rscale_pos j]))
  have hactual := hgood.resolve_left (not_not.mpr (hfit haT).2)
  refine (weightedDistanceIn_anti ξ φ (fun z hz => (hfit (hedge hz)).1) _ _).trans ?_
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (edge_pcwJoined (rscale_pos j) hav)]
  apply ENNReal.ofReal_le_ofReal
  have he : ∀ z ∈ obox (latPt (rscale j) a) (2 * rscale j),
      Real.exp (ξ * φ z) ≤
        Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * Real.exp (ξ * f z) := by
    intro z hz
    rw [hsplit z, mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_tubeSup G _ j hS (hedge hz)) hξ)) (Real.exp_pos _).le
  calc lfppDistOn ξ φ _ _ _ ≤
        Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * lfppDistOn ξ f _ _ _ :=
      lfppDistOn_le_mul_of_exp_le φ.continuous f.continuous (Real.exp_pos _).le he
    _ ≤ Real.exp (ξ * tubeSup G (rawTubeConstant 0) j S) * (rscale j * b) :=
      mul_le_mul_of_nonneg_left (hactual v hav) (Real.exp_pos _).le
    _ = _ := by ring

/-- SV-04.14, deterministic half, sharp model: on §3's sharp good-mesh event from level `r`,
the distance between the endpoints is at most the starting core (coarse field `H_r`, bounded
by `S` on the domain) plus the two endpoint chains and terminal segments (the sharp analogue
of `macroscopic_chain_bound`). -/
theorem s07rc_sharp_macroscopic_chain_bound {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    {ξ q : ℝ} (hξ : 0 < ξ) (hq0 : 0 < q) (hq1 : q < 1)
    {Wplus : Set (Space d)} {zplus : Space d} {Rplus : ℝ}
    (hWplus : Wplus ⊆ cbox zplus Rplus) {r n : ℕ} (hrn : r < n) {ω : Ω}
    (hω : ω ∈ sharpGoodMeshEvent P Hs hc ξ q Wplus r n)
    {x y : Space d} {V U : Set (Space d)} {R : ℝ}
    (hVo : IsOpen V) (hV : V ⊆ cbox 0 R) (hjoin : JoinedIn V x y)
    (hxV : cbox x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hyV : cbox y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ V)
    (hbuffer : ∀ w ∈ V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ U)
    (hUW : U ⊆ Wplus) {S : ℝ} (hS : ∀ z ∈ U, sourceSharp Hs hc r ω z ≤ S)
    (hfitx : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j {x} ⊆ U ∩ Wplus)
    (hfity : ∀ j ∈ Finset.Icc r n, tube (rawTubeConstant 0) j {y} ⊆ U ∩ Wplus) :
    weightedDistanceIn ξ (sourceSharp Hs hc n ω) U x y ≤ ENNReal.ofReal (
      (((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
          Real.exp (ξ * S) *
            (rscale r * pointQuantile P (fun k => sourceSharp Hs hc k) ξ q (n - r)) +
      (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
          pointQuantile P (fun k => sourceSharp Hs hc k) ξ q (n - j) *
          (Real.exp (ξ * tubeSup (sourceSharp Hs hc j ω) (rawTubeConstant 0) j {x}) +
           Real.exp (ξ * tubeSup (sourceSharp Hs hc j ω) (rawTubeConstant 0) j {y})) +
      15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
        (Real.exp (ξ * tubeSup (sourceSharp Hs hc n ω) (rawTubeConstant 0) n {x}) +
         Real.exp (ξ * tubeSup (sourceSharp Hs hc n ω) (rawTubeConstant 0) n {y}))) := by
  classical
  set X := sourceSharp Hs hc with hXdef
  set F := sharpFine Hs hc with hFdef
  have hX : ∀ t, Measurable (X t) := fun t => Bridges.measurable_sourceSharp hc hm t
  set φ := X n ω with hφdef
  set b := pointQuantile P (fun k => X k) ξ q with hbdef
  set A := rawTubeConstant 0 with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; unfold rawTubeConstant; linarith
  have hb : ∀ k, 0 ≤ b k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  let Good : ℕ → Set (Zd d) := fun j => {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n j v}
  have hf : ∀ j, (Good j)ᶜ.Finite := fun j => cutoffGoodLabels_bad_finite P X F ξ q hWplus n j ω
  have hgood : ∀ j, r ≤ j → j < n → SmallClusters (Good j) (2 * (1 + j) ^ 2) :=
    fun j hj hjn => (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).1
  have hnice : ∀ j, r ≤ j → j < n →
      SmallClusters (NiceSitesOf (Good j) (Good (j + 1))) (2 * (1 + j) ^ 2) := by
    intro j hj hjn
    have hh := (hω.2 j (Finset.mem_Ico.mpr ⟨by omega, hjn⟩)).2
    change SmallClusters {v | ω ∈ meshNice
      (cutoffGoodLabels P X F ξ q Wplus n j)
      (cutoffGoodLabels P X F ξ q Wplus n (j + 1)) v} _ at hh
    rw [meshNice_sites] at hh
    exact hh
  -- the starting core, from the generic macroscopic mesh core
  have hfine : ∀ a ∈ Good r, latPt (rscale r) a ∈ U → ∀ a', LAdj a a' →
      lfppDistOn ξ (F (natCutoffs r n hrn.le) ω)
        (obox (latPt (rscale r) a) (2 * rscale r))
        (latPt (rscale r) a) (latPt (rscale r) a') ≤ rscale r * b (n - r) := by
    intro a ha haU
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n r a at ha
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hrn.le] at ha
    exact ha.resolve_left (not_not.mpr (hUW haU))
  obtain ⟨sx, sy, hsx, hsy, hcost⟩ := exists_macroscopic_mesh_core hd 2 Good hf hrn
    (hgood r le_rfl hrn) hnice hVo hV hjoin (by convert hxV using 1 <;> norm_num)
    (by convert hyV using 1 <;> norm_num) hbuffer hξ.le (hb (n - r))
    (F (natCutoffs r n hrn.le) ω).continuous (X r ω).continuous hfine hS
  have hcore : weightedDistanceIn ξ φ U (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) ≤
      ENNReal.ofReal ((((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) :
        ℝ) * Real.exp (ξ * S) * (rscale r * b (n - r))) := by
    convert hcost using 3 with z
    rw [hφdef, hXdef, hFdef, sharp_split Hs hc ω r n hrn.le z]
    ring
  let D := HigherDimLQGMetric.diagPatch (weightedDistanceIn ξ φ U)
  have hzero : ∀ z, D z z = 0 := HigherDimLQGMetric.diagPatch_self _
  have hsym : ∀ z w, D z w = D w z := diagPatch_comm (weightedDistanceIn_comm ξ φ.continuous U)
  have htri : ∀ z w v, D z v ≤ D z w + D w v :=
    HigherDimLQGMetric.diagPatch_triangle (weightedDistanceIn_triangle ξ φ.continuous U)
  let Ez : Space d → ℕ → ℝ := fun z j =>
    rscale j * b (n - j) * Real.exp (ξ * tubeSup (X j ω) A j {z})
  have hE : ∀ z j, 0 ≤ Ez z j := fun z j =>
    mul_nonneg (mul_nonneg (rscale_pos j).le (hb _)) (Real.exp_pos _).le
  have hfit : ∀ z ∈ ({x, y} : Set (Space d)), ∀ j ∈ Finset.Icc r n,
      tube A j {z} ⊆ U ∩ Wplus := by
    intro z hz j hj
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hfitx j hj
    · exact hfity j hj
  have hedge : ∀ z ∈ ({x, y} : Set (Space d)), ∀ j ∈ Finset.Icc r n, ∀ a ∈ Good j,
      latPt (rscale j) a ∈ cbox z (((3 * 2 + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
      ∀ v, LAdj a v → D (latPt (rscale j) a) (latPt (rscale j) v) ≤ ENNReal.ofReal (Ez z j) := by
    intro z hz j hj a hagood hanear v hav
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hag := hagood
    change ω ∈ cutoffGoodLabels P X F ξ q Wplus n j a at hag
    rw [cutoffGoodLabels_eq P X F ξ q Wplus hjn] at hag
    have hsplit : ∀ w, φ w = X j ω w + F (natCutoffs j n hjn) ω w := fun w => by
      rw [hφdef, hXdef, hFdef]; exact sharp_split Hs hc ω j n hjn w
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s07rc_sharp_paid_edge_cost ξ hξ.le φ (F (natCutoffs j n hjn) ω) (X j ω)
        (Bornology.isBounded_singleton) (hfit z hz j hj) (mem_singleton z)
        (by simpa using hanear) hag hav hsplit)
  -- one endpoint chain, from level `r` to level `n-1`
  have hchain : ∀ z ∈ ({x, y} : Set (Space d)), ∀ sz : ℕ → Zd d,
      MeshRepresentatives 2 Good r n z sz →
      D (latPt (rscale r) (sz r)) (latPt (rscale (n - 1)) (sz (n - 1))) ≤
        ∑ j ∈ Finset.Ico r n,
          ENNReal.ofReal ((47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez z j) := by
    intro z hz sz hsz
    let Af : ℕ → ℝ≥0∞ := fun j =>
      ENNReal.ofReal ((47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez z j)
    have hstep : ∀ m, r ≤ m → m < n - 1 →
        D (latPt (rscale m) (sz m)) (latPt (rscale (m + 1)) (sz (m + 1))) ≤ Af (m + 1) := by
      intro m hrm hmn
      obtain ⟨γ, hγ⟩ := mesh_representatives_successive_route hd 2 Good hrm (by omega)
        (hf (m + 1)) (hgood (m + 1) (by omega) (by omega)) hsz
      have hh := skeletonRoute_cost hγ D hzero htri (hE z (m + 1)) (by
        intro a ha c _ hac
        obtain ⟨hagood, hanear, -⟩ := hγ.2.2.2.2.2 a ha
        exact hedge z hz (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) a hagood hanear c hac)
      rw [show latPt (rscale (m + 1)) (2 • sz m) = latPt (rscale m) (sz m) from
        HigherDimLQGMetric.DGZ.latPt_two_smul m (sz m)] at hh
      refine hh.trans (le_of_eq ?_)
      dsimp only [Af]
      congr 1
    have hle := distance_le_Ico_sum D hzero hsym htri (fun m => latPt (rscale m) (sz m))
      (show r ≤ n - 1 by omega) (fun m => Af (m + 1)) hstep
    have hlast : n - 1 + 1 = n := by omega
    rw [Finset.sum_Ico_add', hlast] at hle
    exact hle.trans (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.le_succ r)))
  -- terminal segments
  have hterm : ∀ z ∈ ({x, y} : Set (Space d)), ∀ sz : ℕ → Zd d,
      MeshRepresentatives 2 Good r n z sz →
      D z (latPt (rscale (n - 1)) (sz (n - 1))) ≤ ENNReal.ofReal
        (15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
          Real.exp (ξ * tubeSup φ A n {z})) := by
    intro z hz sz hsz
    obtain ⟨hin, hlen⟩ := mesh_representatives_terminal 2 Good hrn hsz
    exact (HigherDimLQGMetric.diagPatch_le _ _ _).trans
      (s04_terminal_cost (by omega) le_rfl ξ hξ.le φ Bornology.isBounded_singleton
        (fun w hw => (hfit z hz n (by simp [hrn.le]) hw).1) (mem_singleton z)
        (by simpa using hin) (by simpa using hlen))
  -- combine
  have hxU : x ∈ U := (hfitx r (by simp [hrn.le]) (subset_tube A hA r {x} rfl)).1
  have hrec : weightedDistanceIn ξ φ U x y ≤ D x y :=
    HigherDimLQGMetric.le_diagPatch (fun _ => weightedDistanceIn_self ξ φ hxU)
  have hcoreD : D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) ≤ ENNReal.ofReal
      ((((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ) *
        Real.exp (ξ * S) * (rscale r * b (n - r))) :=
    (HigherDimLQGMetric.diagPatch_le _ _ _).trans hcore
  have hx2 : x ∈ ({x, y} : Set (Space d)) := by simp
  have hy2 : y ∈ ({x, y} : Set (Space d)) := by simp
  have h1 := hterm x hx2 sx hsx
  have h2 := hchain x hx2 sx hsx
  have h3 := hchain y hy2 sy hsy
  have h4 := hterm y hy2 sy hsy
  have hD : D x y ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
      D (latPt (rscale r) (sx r)) (latPt (rscale (n - 1)) (sx (n - 1))) +
      D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) +
      D (latPt (rscale r) (sy r)) (latPt (rscale (n - 1)) (sy (n - 1))) +
      D y (latPt (rscale (n - 1)) (sy (n - 1))) := by
    calc D x y ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          D (latPt (rscale (n - 1)) (sx (n - 1))) y := htri _ _ _
      _ ≤ D x (latPt (rscale (n - 1)) (sx (n - 1))) +
          (D (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)) +
            (D (latPt (rscale r) (sx r)) (latPt (rscale r) (sy r)) +
              (D (latPt (rscale r) (sy r)) (latPt (rscale (n - 1)) (sy (n - 1))) +
                D (latPt (rscale (n - 1)) (sy (n - 1))) y))) := by
          gcongr
          exact (htri _ _ _).trans (add_le_add le_rfl
            ((htri _ _ _).trans (add_le_add le_rfl (htri _ _ _))))
      _ = _ := by
          rw [hsym (latPt (rscale (n - 1)) (sx (n - 1))) (latPt (rscale r) (sx r)),
            hsym (latPt (rscale (n - 1)) (sy (n - 1))) y]
          ring
  have hsumx : 0 ≤ ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hE x j)
  have hsumy : 0 ≤ ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez y j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hE y j)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hE x j))] at h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hE y j))] at h3
  have htot := hrec.trans (hD.trans (add_le_add (add_le_add (add_le_add (add_le_add h1 h2)
    hcoreD) h3) h4))
  refine htot.trans (le_of_eq ?_)
  have hcnt : (0 : ℝ) ≤ (((2 * ⌈R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d :
      ℕ) : ℝ) * Real.exp (ξ * S) * (rscale r * b (n - r)) := by
    have := rscale_pos r; have := hb (n - r); positivity
  have ht : ∀ z, (0 : ℝ) ≤ 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      Real.exp (ξ * tubeSup φ A n {z}) := fun z => by have := rscale_pos n; positivity
  rw [← ENNReal.ofReal_add (ht x) hsumx, ← ENNReal.ofReal_add (add_nonneg (ht x) hsumx) hcnt,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (ht x) hsumx) hcnt) hsumy,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (ht x) hsumx) hcnt) hsumy) (ht y)]
  congr 1
  have hsplit : ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez x j +
      ∑ j ∈ Finset.Ico r n, (47 : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * Ez y j =
      (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
        (Real.exp (ξ * tubeSup (X j ω) A j {x}) + Real.exp (ξ * tubeSup (X j ω) A j {y})) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [Ez]
    ring
  linear_combination hsplit

/-- **SV-04.14 (Lemma 4.5, text lines 1148–1171), sharp model, actual sharp field, no named
input.** §7's `S04RawCoreConstructionInput P H H ξ Q` with `H` F-0's sharp field at integer
cutoffs as both the coarse and the terminal field. Same construction as
`s07_s04RawCoreConstructionInput_source`; the core's coarse supremum is over `B̄_R(0)` (no
mollifier buffer in the sharp model). -/
theorem s07_s04RawCoreConstructionInput_sharp_source {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {ξ : ℝ} (hξ : 0 < ξ) (Qp : ℝ) :
    S04RawCoreConstructionInput P
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) (n : ℝ≥0))
      (fun n : ℕ => sourceSharp Hs (fun k => (hH k).continuous) (n : ℝ≥0)) ξ Qp := by
  haveI := hW.isProbabilityMeasure
  intro _hQ
  obtain ⟨q₀, hq₀, hq₀1, hev⟩ := s07rc_good_mesh_event_sharp_uniform hd hW K hH hK
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 ι Γ => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  obtain ⟨cm, Cm, B, hcm, hCm, _hB, hmesh⟩ := hev 0 Γ.R
  set Hn := sourceSharp Hs (fun k => (hH k).continuous) with hHn
  have hmH : ∀ k x, Measurable (Hs k x) := fun k x => (hH k).measurable x
  have hX : ∀ t, Measurable (Hn t) := fun t =>
    Bridges.measurable_sourceSharp (fun k => (hH k).continuous) hmH t
  set A := rawTubeConstant 0 with hAdef
  have hA0 : 0 < A := by rw [hAdef]; unfold rawTubeConstant; linarith
  obtain ⟨j₀, hj₀⟩ := s07rc_exists_depth_rad A (s07rcBeta_pos Γ)
  obtain ⟨C₁, hC₁, hser⟩ := mesh_series_gaussian d hcm
  obtain ⟨C₀, hC₀, hweight⟩ := gaussian_le_goodDepth_weight (c := cm) (C := Cm * C₁) hcm
    (by positivity) (j₀ + 1)
  -- the candidate events and the selected depth
  let E' : ℕ → ℕ → Set Ω := fun n j =>
    if j ≤ n then sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox 0 Γ.R) j n else univ
  have hE'm : ∀ n j, MeasurableSet (E' n j) := by
    intro n j
    by_cases hjn : j ≤ n
    · simp only [E', hjn, if_true]; exact (hmesh ξ q hq hq1 j n hjn).1
    · simp only [E', hjn, if_false]; exact MeasurableSet.univ
  let M : ℕ → Ω → ℕ := fun n => firstGoodDepth j₀ n (E' n)
  have hMm : ∀ n, Measurable (M n) := fun n => measurable_firstGoodDepth j₀ n (hE'm n)
  have hfail : ∀ n i : ℕ, 1 ≤ i → i ≤ n → P (E' n i)ᶜ ≤
      ENNReal.ofReal (Cm * C₁ * Real.exp (-(cm / 2) * ((i : ℝ) - 1) ^ 2)) := by
    intro n i hi hin
    have hE : E' n i = sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox 0 Γ.R) i n := by
      simp only [E', hin, if_true]
    rw [hE]
    have hm := (hmesh ξ q hq hq1 i n hin).2.1
    have hs := hser (i - 1)
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi]; push_cast; ring
    rw [hcast] at hs
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    calc _ ≤ _ := hm
      _ ≤ Cm * (C₁ * Real.exp (-(cm / 2) * ((i : ℝ) - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hs hCm.le
      _ = _ := by ring
  have htail : ∀ n j : ℕ, P {ω | j ≤ M n ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(cm / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) :=
    fun n j => s07rc_firstGoodDepth_tail P hweight (hfail n) j
  let T : ℕ → ι → Ω → ℕ := fun n _ ω => if M n ω < n then M n ω else n + 1
  -- constants
  set Rc : ℝ := Γ.R with hRcdef
  have hR0 := Γ.R_pos
  have hRc : 0 < Rc := by rw [hRcdef]; linarith
  have hR11 : 0 ≤ (2 * Γ.R + 11) ^ d := by positivity
  have hlog4 : 0 ≤ (d : ℝ) * Real.log 4 := by positivity
  have hsd : 0 ≤ 15 * Real.sqrt d := by positivity
  have h47 : (0 : ℝ) ≤ 47 ^ d := by positivity
  set C : ℝ := (2 * Γ.R + 11) ^ d + d * Real.log 4 + 47 ^ d + 15 * Real.sqrt d + C₀ + 1
    with hCdef
  have hC : 0 < C := by rw [hCdef]; linarith
  have hCcnt : (2 * Γ.R + 11) ^ d ≤ C := by rw [hCdef]; linarith
  have hClog : (d : ℝ) * Real.log 4 ≤ C := by rw [hCdef]; linarith
  have hC47 : (47 : ℝ) ^ d ≤ C := by rw [hCdef]; linarith
  have hCsd : 15 * Real.sqrt d ≤ C := by rw [hCdef]; linarith
  have hC0 : C₀ ≤ C := by rw [hCdef]; linarith
  refine ⟨C, A, ((2 * d : ℕ) : ℝ), Rc, cm / 8, hC, hA0, Nat.cast_nonneg _, hRc, by positivity,
    0, T, ?_, ?_, ?_, ?_⟩
  · -- measurability
    intro n g
    exact Measurable.ite ((hMm n) (MeasurableSet.of_discrete : MeasurableSet (Iio n)))
      (hMm n) measurable_const
  · -- range
    intro n g ω
    show (if M n ω < n then M n ω else n + 1) ≤ n + 1
    split_ifs with h
    · omega
    · exact le_rfl
  · -- uniform tail
    intro n g r _hr
    have hsub : {ω | r < T n g ω} ⊆ {ω | r ≤ M n ω} := by
      intro ω hω
      have hω' : r < (if M n ω < n then M n ω else n + 1) := hω
      show r ≤ M n ω
      split_ifs at hω' with h
      · omega
      · omega
    have h1 := (measure_mono (μ := P) hsub).trans (htail n r)
    rw [Measure.real]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    exact mul_le_mul_of_nonneg_right hC0 (Real.exp_pos _).le
  · -- the pathwise bound
    intro n g ω hT
    have hMn : M n ω < n := by
      by_contra h
      have : T n g ω = n + 1 := if_neg h
      omega
    have hTeq : T n g ω = M n ω := if_pos hMn
    rw [hTeq, if_pos hMn]
    beta_reduce
    have hgood := firstGoodDepth_good (j₀ := j₀) (n := n) (E := E' n) (ω := ω)
      (show M n ω ≤ n by omega)
    have hj₀r : j₀ ≤ M n ω := hgood.1
    have hE : ω ∈ sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox 0 Γ.R) (M n ω) n := by
      have h := hgood.2
      change ω ∈ (if M n ω ≤ n then
        sharpGoodMeshEvent P Hs (fun k => (hH k).continuous) ξ q (cbox 0 Γ.R) (M n ω) n else univ) at h
      rw [if_pos (by omega)] at h
      exact h
    set r := M n ω with hrdef
    set G := s07rcGeometry Γ g with hGdef
    obtain ⟨hxV, hyV, hbuf, htube⟩ := s07rc_fits_geom G hA0.le (r := r)
      (fun m hm => hj₀ m (hj₀r.trans hm))
    have hfitx : ∀ j ∈ Finset.Icc r n, tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R :=
      fun j hj => (htube j (Finset.mem_Icc.mp hj).1).1
    have hfity : ∀ j ∈ Finset.Icc r n, tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R :=
      fun j hj => (htube j (Finset.mem_Icc.mp hj).1).2
    have hS : ∀ z ∈ G.U, Hn r ω z ≤ s07_globalSup (Hn r ω) Γ.R := by
      letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) Γ.R) :=
        isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
      intro z hz
      have hzbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) Γ.R := by
        intro i
        simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using
          (PiLp.norm_apply_le z i).trans (Γ.bounded g z hz)
      exact le_ciSup ((isCompact_range ((Hn r ω).continuous.comp continuous_subtype_val :
        Continuous (fun w : HigherDimLFPP.Osc.box (0 : Space d) Γ.R => Hn r ω w))).bddAbove)
        ⟨z, hzbox⟩
    have hbound := s07rc_sharp_macroscopic_chain_bound hd P Hs (fun k => (hH k).continuous) hmH
      hξ hq0 hq1 (Wplus := cbox 0 G.R) (zplus := 0) (Rplus := G.R) le_rfl hMn hE
      (V := G.V) (U := G.U) (R := G.R) G.isOpen_V G.V_sub G.joined
      hxV hyV hbuf G.U_sub hS hfitx hfity
    set b := pointQuantile P (fun k : ℕ => Hn k) ξ q with hbdef
    have hb : ∀ k, 0 < b k :=
      point_quantile_pos hd P (fun k => Hn k) (fun k => hX k) ξ q hq0 hq1
    have hrs : ∀ k, 0 < rscale k := rscale_pos
    -- the real form of the chain bound
    set cnt : ℝ := (((2 * ⌈Γ.R / rscale r + ((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 2⌉₊ + 1) ^ d : ℕ) : ℝ)
      with hcntdef
    set core₀ : ℝ := cnt * Real.exp (ξ * s07_globalSup (Hn r ω) Γ.R) *
      (rscale r * b (n - r)) with hcore₀
    set chain₀ : ℝ := (47 : ℝ) ^ d * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j *
      b (n - j) * (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
        Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) with hchain₀
    set term₀ : ℝ := 15 * Real.sqrt d * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
      (Real.exp (ξ * tubeSup (Hn n ω) A n {Γ.x g}) +
        Real.exp (ξ * tubeSup (Hn n ω) A n {Γ.y g})) with hterm₀
    have hcore0 : 0 ≤ core₀ := by
      have := hrs r; have := hb (n - r); positivity
    have hchain0 : 0 ≤ chain₀ := by
      apply mul_nonneg h47
      apply Finset.sum_nonneg; intro j _
      have := hrs j; have := hb (n - j); positivity
    have hterm0 : 0 ≤ term₀ := by have := hrs n; positivity
    have hj : PcwJoined (Γ.domain g) (Γ.x g) (Γ.y g) :=
      (buffered_family_distance_le_sup Γ hξ.le (Hn n ω) g).1
    have hw : weightedDistanceIn ξ (Hn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) =
        ENNReal.ofReal (lfppDistOn ξ (Hn n ω) (Γ.domain g) (Γ.x g) (Γ.y g)) :=
      weightedDistanceIn_eq_ofReal ξ (Hn n ω).continuous hj
    have hbound' : weightedDistanceIn ξ (Hn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤
        ENNReal.ofReal (core₀ + chain₀ + term₀) := hbound
    rw [hw] at hbound'
    have hreal : lfppDistOn ξ (Hn n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤ core₀ + chain₀ + term₀ :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hbound'
    -- core
    have hcnt : cnt ≤ C * Real.exp (C * r) := by
      have h := macroscopic_good_core_count_le hR0.le 2 d r
      have h4 : (4 : ℝ) ^ (d * r) = Real.exp (d * Real.log 4 * r) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
      have hexp : Real.exp (d * Real.log 4 * r) ≤ Real.exp (C * r) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hClog (Nat.cast_nonneg r))
      calc cnt ≤ (2 * Γ.R + 2 * ((2 : ℕ) : ℝ) + 7) ^ d * (4 : ℝ) ^ (d * r) := h
        _ = (2 * Γ.R + 11) ^ d * Real.exp (d * Real.log 4 * r) := by
          rw [h4]; norm_num; ring_nf
        _ ≤ C * Real.exp (C * r) := mul_le_mul hCcnt hexp (Real.exp_pos _).le hC.le
    have hcore : core₀ ≤ C * Real.exp (C * r) * rscale r * b (n - r) *
        Real.exp (ξ * s07_globalSup (Hn r ω) Rc) := by
      have hcnt0 : 0 ≤ cnt := by positivity
      calc core₀ ≤ (C * Real.exp (C * r)) * Real.exp (ξ * s07_globalSup (Hn r ω) Rc) *
            (rscale r * b (n - r)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hrs r).le (hb _).le)
            exact mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
        _ = _ := by ring
    -- chains
    have hchain : chain₀ ≤ C * ∑ k ∈ Finset.range n, (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) *
        rscale k * b (n - k) *
        (Real.exp (ξ * s07_localSup (Hn k ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) k) +
          Real.exp (ξ * s07_localSup (Hn k ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) k)) := by
      have hterm : ∀ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
            Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) ≤
          (1 + (j : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale j * b (n - j) *
          (Real.exp (ξ * s07_localSup (Hn j ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) j) +
            Real.exp (ξ * s07_localSup (Hn j ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) j)) := by
        intro j _
        rw [Real.rpow_natCast]
        have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (s07rc_tubeSup_le_localSup (by omega) (Hn j ω) hA0.le j (Γ.x g)) hξ.le)
        have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (s07rc_tubeSup_le_localSup (by omega) (Hn j ω) hA0.le j (Γ.y g)) hξ.le)
        have h0 : 0 ≤ (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) := by
          have := hrs j; have := hb (n - j); positivity
        exact mul_le_mul_of_nonneg_left (add_le_add hx hy) h0
      have hnn : ∀ k ∈ Finset.range n, 0 ≤ (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale k *
          b (n - k) *
          (Real.exp (ξ * s07_localSup (Hn k ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) k) +
            Real.exp (ξ * s07_localSup (Hn k ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) k)) := by
        intro k _
        have := hrs k; have := hb (n - k)
        have : 0 ≤ (1 + (k : ℝ)) ^ ((2 * d : ℕ) : ℝ) := Real.rpow_nonneg (by positivity) _
        positivity
      have hsub : Finset.Ico r n ⊆ Finset.range n := by
        intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
          (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
            Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) := by
        apply Finset.sum_nonneg; intro j _
        have := hrs j; have := hb (n - j); positivity
      calc chain₀ ≤ C * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * rscale j * b (n - j) *
            (Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.x g}) +
              Real.exp (ξ * tubeSup (Hn j ω) A j {Γ.y g})) :=
            mul_le_mul_of_nonneg_right hC47 hsum0
        _ ≤ C * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale j *
            b (n - j) *
            (Real.exp (ξ * s07_localSup (Hn j ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) j) +
              Real.exp (ξ * s07_localSup (Hn j ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) j)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)) hC.le
    -- terminal terms
    have hterm : term₀ ≤ C * (1 + (n : ℝ)) ^ ((2 * d : ℕ) : ℝ) * rscale n *
        (Real.exp (ξ * s07_localSup (Hn n ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) n) +
          Real.exp (ξ * s07_localSup (Hn n ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) n)) := by
      rw [Real.rpow_natCast]
      have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (s07rc_tubeSup_le_localSup (by omega) (Hn n ω) hA0.le n (Γ.x g)) hξ.le)
      have hy := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (s07rc_tubeSup_le_localSup (by omega) (Hn n ω) hA0.le n (Γ.y g)) hξ.le)
      have h0 : 0 ≤ (1 + (n : ℝ)) ^ (2 * d) * rscale n := by have := hrs n; positivity
      calc term₀ = (15 * Real.sqrt d) * ((1 + (n : ℝ)) ^ (2 * d) * rscale n) *
            (Real.exp (ξ * tubeSup (Hn n ω) A n {Γ.x g}) +
              Real.exp (ξ * tubeSup (Hn n ω) A n {Γ.y g})) := by rw [hterm₀]; ring
        _ ≤ C * ((1 + (n : ℝ)) ^ (2 * d) * rscale n) *
            (Real.exp (ξ * s07_localSup (Hn n ω) (Γ.x g) A ((2 * d : ℕ) : ℝ) n) +
              Real.exp (ξ * s07_localSup (Hn n ω) (Γ.y g) A ((2 * d : ℕ) : ℝ) n)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCsd h0) (add_le_add hx hy)
              (by positivity) (by positivity)
        _ = _ := by ring
    exact hreal.trans (add_le_add (add_le_add hcore hchain) hterm)

end PositiveQMetric

#print axioms PositiveQMetric.s07_s04RawCoreConstructionInput_sharp_source
