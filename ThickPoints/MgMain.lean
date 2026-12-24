import ThickPoints.MgCore
import ThickPoints.MgGeom
import ThickPoints.HaZero
import HigherDimLFPP.Field.Version
import Mathlib

/-!
# Step H12: Theorem 11.1, the graphs

`main_H12_of`: from H9 (the graph for an abstract system of bands), H10 (the bands of the white noise), H11 (the smoothed field is `H_n + o(n)`). H0 is used in the proved form `Ha.ae_map_of_ae`.
* `ae_every_field`: an almost sure property of one field on the standard space `(ℕ → ℝ, stdP)`, not depending on the additive constant, holds almost surely for every field; no measurability.
* `ae_graphs_white`: the graphs for the field made from a white noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst sphereAvg)
open ThickPoints.RT7

namespace ThickPoints.Mg

variable {d : ℕ}

/-- The conclusion of H12 for one realization. -/
def Graphs (ρ : SmoothDensity d) (k : ℕ) (α : ℝ) (g : Distribution d) : Prop :=
  ∀ U : Set (Space d), IsOpen U → U.Nonempty →
    ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
      ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ g α ∩ U

theorem graphs_addConst (ρ : SmoothDensity d) (k : ℕ) (α : ℝ) (g : Distribution d) (c : ℝ) : Graphs ρ k α (addConst g c) ↔ Graphs ρ k α g := by
  simp only [Graphs, ST.thick_addConst]

/-- **From one realization to every field**, without measurability. -/
theorem ae_every_field (hd : 2 ≤ d) {Φ : Distribution d → Prop} (hinv : ∀ h c, Φ (addConst h c) ↔ Φ h)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h₀ : X → Distribution d} (hh₀ : IsLogField h₀ μ)
    (h : ∀ᵐ x ∂μ, Φ (h₀ x)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h' : Ω → Distribution d} (hh : IsLogField h' P) :
    ∀ᵐ ω ∂P, Φ (h' ω) := by
  refine ST.ae_field hd (fun g c hg => (hinv g c).1 hg) ?_ hh
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh₀).1
  rw [← AlmostSureLFPP.ST.map_eq_normLGFLaw hd hn]
  exact Ha.ae_map_of_ae hn.1.measurable (h.mono fun x hx => (hinv _ _).2 hx)

/-- The bands exist. -/
theorem exists_bands {K : Space d → ℝ} (hK : HigherDimLFPP.IsLFPPKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) : ∃ H : ℕ → Space d → Ω → ℝ, IsBandSequence P W K H := by
  have h : ∀ n : ℕ, ∃ H : Space d → Ω → ℝ, IsBand P W K 0 n H := fun n =>
    HigherDimLFPP.exists_isBandVersion hK hW (Real.rpow_pos_of_pos two_pos _) _
  choose H hH using h
  exact ⟨H, hH⟩

/-- `ℓ₀ = 2^{-J(i+1)}/√d` tends to `0` as `i → ∞`. -/
theorem exists_small (d : ℕ) {J : ℕ} (hJ : 1 ≤ J) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ i : ℕ, (2 : ℝ)⁻¹ ^ (J * (i + 1)) / √d * (R + 1) < δ := by
  have h1 : Tendsto (fun i : ℕ => (2 : ℝ)⁻¹ ^ (J * (i + 1)) / √d * (R + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i : ℕ => J * (i + 1)) atTop atTop :=
      tendsto_atTop_mono (fun i => (show i ≤ 1 * (i + 1) by omega).trans (Nat.mul_le_mul_right _ hJ)) tendsto_id
    have h3 := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).comp h2).div_const √d).mul_const (R + 1)
    simpa only [zero_div, zero_mul, Function.comp_def] using h3
  exact (h1.eventually (Iio_mem_nhds hδ)).exists

/-- One realization: the conclusions of H9, H10, H11 give the graphs. -/
theorem graphs_of_events (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ d) {ρ : SmoothDensity d} {g : Distribution d} {H : ℕ → Space d → ℝ} (hHc : ∀ n, Continuous (H n))
    (hsm : ∀ r C : ℝ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / n) atTop (𝓝 0) ∧ ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n →
      ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) → |smoothed ρ ε g x - H n y| ≤ e n)
    {hor : Space k →ₗᵢ[ℝ] Space d} {ver : Space (d - k) →ₗᵢ[ℝ] Space d} (hs : IsSplit hor ver) {J : ℕ} (hJ : 1 ≤ J) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α * (J * Real.log 2) < β)
    (hev : ∀ i₀ j : ℕ, ∃ Y : Space k → Space (d - k), ContinuousOn Y (box k) ∧ (∀ v ∈ box k, ‖Y v‖ ≤ (2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v ∈ box k, ∃ v₀ ∈ box k,
        ‖(TopologicalSpace.denseSeq (Space d) j + ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) • hor v + ver (Y v)) -
          (TopologicalSpace.denseSeq (Space d) j + ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) • hor v₀ + ver (Y v₀))‖ ≤ 2 * ell J ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) n ∧
        β * n ≤ H (J * (i₀ + n)) (TopologicalSpace.denseSeq (Space d) j + ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) • hor v₀ + ver (Y v₀)) -
          H (J * i₀) (TopologicalSpace.denseSeq (Space d) j + ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) • hor v₀ + ver (Y v₀))) :
    Graphs ρ k α g := by
  intro U hU hne
  have hd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  obtain ⟨R, hR⟩ := (isCompact_box k).isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (Space d)).exists_mem_open hU hne
  set c := TopologicalSpace.denseSeq (Space d) j with hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU c hj
  obtain ⟨i₀, hi⟩ := exists_small d hJ R hδ
  obtain ⟨Y, hY1, hY2, n₀, hY3⟩ := hev i₀ j
  set ℓ := (2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ (2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) := div_le_self (by positivity) hd1
  have hX : ∀ v ∈ box k, ‖ℓ • hor v + ver (Y v)‖ ≤ ℓ * (R + 1) := fun v hv => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hℓ0.le, hor.norm_map, ver.norm_map]
    nlinarith [hR v hv, hY2 v hv]
  have hXr : ∀ v ∈ box k, ‖c + ℓ • hor v + ver (Y v)‖ ≤ ‖c‖ + ℓ * (R + 1) := fun v hv => by
    rw [add_assoc]; exact (norm_add_le _ _).trans (by gcongr; exact hX v hv)
  refine graph_of_section hk hs c hℓ0 hY1 fun v hv => ⟨?_, ?_⟩
  · -- the point is thick
    obtain ⟨e, he1, he2⟩ := hsm (‖c‖ + ℓ * (R + 1)) 2
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) (‖c‖ + ℓ * (R + 1))).exists_bound_of_continuousOn (hHc (J * i₀)).continuousOn
    refine mem_thick_of_bands (B := B) (i₀ := i₀) (n₀ := n₀) zero_le_two he1 he2 (hXr v hv) hJ hα hαβ fun n hn => ?_
    obtain ⟨v₀, hv₀, h1, h2⟩ := hY3 n hn v hv
    refine ⟨_, h1.trans ?_, ?_⟩
    · have h3 : ell J ℓ n ≤ (2 : ℝ)⁻¹ ^ (J * (i₀ + n)) := by
        calc ell J ℓ n ≤ (2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) * (2 : ℝ)⁻¹ ^ (J * n) := by unfold ell; gcongr
          _ = (2 : ℝ)⁻¹ ^ (J * (i₀ + 1) + J * n) := (pow_add _ _ _).symm
          _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
      linarith
    · have h4 := (abs_le.1 (hB _ (mem_closedBall_zero_iff.2 (hXr v₀ hv₀)))).1
      linarith
  · -- the point lies in `U`
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    exact (hX v hv).trans_lt hi

/-- **H12, Theorem 11.1, the graphs.** -/
theorem main_H12_of (h9 : StH9) (h10 : StH10) (h11 : StH11) : StH12 := by
  obtain ⟨σ₀, σ₁, M, hσ₀, hσ₁, hM, h10⟩ := h10
  obtain ⟨J, η, c₀, hJ, hη, hc₀, hc₀', h9⟩ := h9 σ₀ σ₁ M hσ₀ hσ₁ hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨c₀, η / (2 * (J * Real.log 2)), hc₀, by linarith, by positivity, fun d Ω _ P _ h hh ρ k hk1 hk => ?_⟩
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkd4 : 4 * (k : ℝ) ≤ d := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hkd4' : 4 * k ≤ d := by exact_mod_cast hkd4
  have hd2 : 2 ≤ d := by omega
  have hkd : k ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨K, hK, h10⟩ := h10 d (by omega)
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := exists_bands hK hW
  obtain ⟨h₀, hh₀, hsm⟩ := h11 d hd2 K hK (ℕ → ℝ) _ W hW H hH
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  obtain ⟨hor, ver, hs⟩ := exists_split hkd
  refine ae_every_field hd2 (Φ := Graphs ρ k (η / (2 * (J * Real.log 2)) * √d)) (graphs_addConst ρ k _) hh₀ ?_ hh
  have hev : ∀ i₀ : ℕ, ∃ Z : ℕ → Space d → (ℕ → ℝ) → ℝ, (∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, ∀ n x, ∑ i ∈ Finset.range n, Z i x ω = H (J * (i₀ + n)) x ω - H (J * i₀) x ω) ∧
      ∀ j : ℕ, ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, ∃ Y : Space k → Space (d - k), ContinuousOn Y (box k) ∧ (∀ v ∈ box k, ‖Y v‖ ≤ (2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) ∧
        let X := fun v => TopologicalSpace.denseSeq (Space d) j + ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) • hor v + ver (Y v)
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v ∈ box k, ∃ v₀ ∈ box k, ‖X v - X v₀‖ ≤ 2 * ell J ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) n ∧
          η * n * √(d - k : ℕ) ≤ ∑ i ∈ Finset.range n, Z i (X v₀) ω := fun i₀ => by
    obtain ⟨σ, hσ, Z, g, hsys, hsum⟩ := h10 (ℕ → ℝ) _ W hW H hH k J i₀ ver hJ
    exact ⟨Z, hsum, fun j => h9 d k hk1 hk (ℕ → ℝ) _ hor ver _ σ Z g (by positivity) hσ hsys _⟩
  choose Z hsum hY using hev
  filter_upwards [hsm ρ, ae_all_iff.2 hsum, ae_all_iff.2 fun i₀ => ae_all_iff.2 (hY i₀)] with ω h1 h2 h3
  refine graphs_of_events (by omega) hkd (H := fun n x => H n x ω) (fun n => (hH n).continuous ω) h1 hs hJ (β := η * √(d - k : ℕ)) (by positivity) ?_ fun i₀ j => ?_
  · have h4 : √(d : ℝ) < 2 * √((d - k : ℕ) : ℝ) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_lt_sqrt hdpos.le ?_
      rw [Nat.cast_sub hkd]; linarith
    calc η / (2 * (J * Real.log 2)) * √d * (J * Real.log 2) = η * (√d / 2) := by field_simp
      _ < _ := by gcongr; linarith
  · obtain ⟨Y, hY1, hY2, n₀, hY3⟩ := h3 i₀ j
    refine ⟨Y, hY1, hY2, n₀, fun n hn v hv => ?_⟩
    obtain ⟨v₀, hv₀, h5, h6⟩ := hY3 n hn v hv
    refine ⟨v₀, hv₀, h5, ?_⟩
    rw [h2 i₀] at h6
    linarith

end ThickPoints.Mg
