import MinkowskiContent.Endgame.Local
import MinkowskiContent.Endgame.Dyadic

/-!
# Deterministic endgame (packet MA-5): Weyl perturbations of dyadic content (node A14.1)

`hasContent_weyl`: let `D₀, D₁` be length metrics on `ℝ^d` and `g` continuous with the local comparison
`e^a D₀^U ≤ D₁^U ≤ e^b D₀^U` whenever `a ≤ g ≤ b` on the open set `U` (for `D₁ = e^{ξ f}·D₀` this is HDM's
`internal_mem_Icc_of_le` with `g = ξ f`). Let `µ₀` be locally finite with null dyadic hyperplanes, and assume
`ε^Δ N_ε(C; D₀) → c µ₀(C)` for all dyadic cubes and all their cores (depth `≥ 2`) of mesh `≥ m₀`. Then for every finite
union `A` of dyadic cubes, `ε^Δ N_ε(A; D₁) → c µ(A)` with `µ = e^{Δ g} µ₀`.

Proof (blueprint A14.1, organized to avoid internal covering numbers): fix `η > 0` and refine `A` into dyadic cubes
`C_k` so small that `g` oscillates by `< η` on the `ρ`-neighbourhood `U_k` of each (`exists_fine_partition`); with
`v_k := g(corner)`, `v_k - η ≤ g ≤ v_k + η` on `U_k`.
* Upper: `N_ε(A; D₁) ≤ Σ_k N_ε(C_k; D₁) ≤ Σ_k N_{ε e^{-(v_k+η)}}(C_k; D₀)` for small `ε` (local transfer lemma), and
  `ε^Δ N_{ε e^{-b}}(C; D₀) → e^{Δ b} c µ₀(C)`; finally `e^{Δ(v_k+η)} µ₀(C_k) ≤ e^{2Δη} µ(C_k)` and
  `Σ_k µ(C_k) = µ(A)` (null hyperplanes).
* Lower: the cores `K_k ⊆ C_k` of depth `p` are disjoint compact sets, hence at positive `D₁`-distance, so for small
  `ε`, `N_ε(A; D₁) ≥ Σ_k N_ε(K_k; D₁) ≥ Σ_k N_{ε e^{-(v_k-η)}}(K_k; D₀)`; the limit is
  `Σ_k e^{Δ(v_k-η)} c µ₀(K_k) → Σ_k e^{Δ(v_k-η)} c µ₀(C_k) ≥ e^{-2Δη} c µ(A)` as `p → ∞`.
Letting `η → 0` (through the order characterization of `Tendsto` in `ℝ≥0∞`) gives the limit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Endgame

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Small helpers -/

theorem toENNReal_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ S, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ S, (f i : ℝ≥0∞) :=
  map_sum ENat.toENNRealRingHom f S

/-- For `x < y` with `x` finite, `e^{κ η} x < y` for some `η > 0`. -/
theorem exists_pos_ofReal_exp_mul_lt {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hxy : x < y) (κ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (Real.exp (κ * η)) * x < y := by
  have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (κ * η))) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun η : ℝ => ENNReal.ofReal (Real.exp (κ * η)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (κ * η)) * x) (𝓝 0) (𝓝 x) := by
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hx)
  obtain ⟨η, h3, h4⟩ := (((h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hxy)).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  exact ⟨η, h4, h3⟩

theorem le_ofReal_exp_neg_mul {a : ℝ} {x y : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp a) * x ≤ y) :
    x ≤ ENNReal.ofReal (Real.exp (-a)) * y := by
  calc x = ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * y := mul_le_mul_right h _

theorem measurable_ofReal_exp_mul {g : Rd d → ℝ} (hg : Continuous g) (Δ : ℝ) :
    Measurable fun x => ENNReal.ofReal (Real.exp (Δ * g x)) :=
  (Real.continuous_exp.comp (continuous_const.mul hg)).measurable.ennreal_ofReal

/-- `e^{Δ a} µ₀(C) ≤ µ(C)` when `a ≤ g` on `C` (`µ = e^{Δ g} µ₀`, `Δ ≥ 0`). -/
theorem ofReal_exp_mul_le_withDensity {μ₀ : Measure (Rd d)} {g : Rd d → ℝ} (hg : Continuous g)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Set (Rd d)} (hC : MeasurableSet C) {a : ℝ} (ha : ∀ x ∈ C, a ≤ g x) :
    ENNReal.ofReal (Real.exp (Δ * a)) * μ₀ C ≤
      (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) C := by
  rw [withDensity_apply _ hC, ← setLIntegral_const]
  refine setLIntegral_mono (measurable_ofReal_exp_mul hg Δ) fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ha x hx) hΔ))

/-- `µ(C) ≤ e^{Δ b} µ₀(C)` when `g ≤ b` on `C` (`µ = e^{Δ g} µ₀`, `Δ ≥ 0`). -/
theorem withDensity_le_ofReal_exp_mul {μ₀ : Measure (Rd d)} {g : Rd d → ℝ}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Set (Rd d)} (hC : MeasurableSet C) {b : ℝ} (hb : ∀ x ∈ C, g x ≤ b) :
    (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) C ≤
      ENNReal.ofReal (Real.exp (Δ * b)) * μ₀ C := by
  rw [withDensity_apply _ hC, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb x hx) hΔ))

/-! ### Fine partitions -/

/-- Refine a dyadic union into cubes on whose `ρ`-neighbourhoods a continuous `g` oscillates by at most `2η`. -/
theorem exists_fine_partition {g : Rd d → ℝ} (hg : Continuous g) {η : ℝ} (hη : 0 < η) (j N : ℕ)
    (S : Finset (Fin d → ℤ)) :
    ∃ m, N ≤ m ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ (S' : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → ℝ),
      ⋃ k ∈ S, dyCube j k = ⋃ k ∈ S', dyCube m k ∧
      ∀ k ∈ S', ∀ x ∈ Metric.thickening ρ (dyCube m k), v k - η ≤ g x ∧ g x ≤ v k + η := by
  have hAc : IsCompact (⋃ k ∈ S, dyCube j k) := S.isCompact_biUnion fun k _ => isCompact_dyCube j k
  obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
  have hB : IsCompact (Metric.closedBall (0 : Rd d) (R + 1)) := isCompact_closedBall 0 (R + 1)
  obtain ⟨δ, hδ, hgδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hB.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  obtain ⟨m, hm, hjm⟩ := (((tendsto_div_two_pow (Real.sqrt d + 1)).eventually
    (gt_mem_nhds (lt_min hδ one_pos))).and (eventually_ge_atTop (max j N))).exists
  obtain ⟨S', hS'⟩ := exists_refine (le_of_max_le_left hjm) S
  refine ⟨m, le_of_max_le_right hjm, 1 / 2 ^ m, by positivity, S', fun k => g (dyCorner m k), hS',
    fun k hk x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
  have hzA : z ∈ ⋃ k ∈ S, dyCube j k := by rw [hS']; exact Set.mem_iUnion₂.2 ⟨k, hk, hz⟩
  have hcA : dyCorner m k ∈ ⋃ k ∈ S, dyCube j k := by
    rw [hS']; exact Set.mem_iUnion₂.2 ⟨k, hk, dyCorner_mem m k⟩
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hm1 : 1 / 2 ^ m ≤ (Real.sqrt d + 1) / 2 ^ m :=
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (d : ℝ)]) h2.le
  have hdist : dist x (dyCorner m k) < δ :=
    calc dist x (dyCorner m k) ≤ dist x z + dist z (dyCorner m k) := dist_triangle _ _ _
      _ < 1 / 2 ^ m + Real.sqrt d / 2 ^ m :=
          add_lt_add_of_lt_of_le hxz (dist_le_of_mem_dyCube hz (dyCorner_mem m k))
      _ = (Real.sqrt d + 1) / 2 ^ m := by ring
      _ < min δ 1 := hm
      _ ≤ δ := min_le_left _ _
  have hxB : x ∈ Metric.closedBall (0 : Rd d) (R + 1) := by
    rw [Metric.mem_closedBall]
    have hz0 := hR hzA
    rw [Metric.mem_closedBall] at hz0
    calc dist x 0 ≤ dist x z + dist z 0 := dist_triangle _ _ _
      _ ≤ 1 + R := add_le_add (hxz.le.trans (hm1.trans (hm.le.trans (min_le_right _ _)))) hz0
      _ = R + 1 := add_comm _ _
  have hcB : dyCorner m k ∈ Metric.closedBall (0 : Rd d) (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) (hR hcA)
  have h := hgδ x hxB _ hcB hdist
  rw [Real.dist_eq, abs_lt] at h
  exact ⟨by linarith, by linarith⟩

/-! ### Comparison of covering numbers under local metric comparison -/

/-- **Upper comparison.** If `D₁^U ≤ e^{b_i} D₀^U` on the `ρ`-neighbourhood `U` of each compact `C_i`, then for
small `ε`, `N_ε(⋃ C_i; D₁) ≤ Σ_i N_{ε e^{-b_i}}(C_i; D₀)`. -/
theorem eventually_coverNum_biUnion_le {D₀ D₁ : ContMetric d} (hL₀ : D₀.IsLength) {ι : Type*}
    (S : Finset ι) (C : ι → Set (Rd d)) (hC : ∀ i ∈ S, IsCompact (C i)) {ρ : ℝ} (hρ : 0 < ρ)
    (b : ι → ℝ)
    (hcmp : ∀ i ∈ S, ∀ z ∈ Metric.thickening ρ (C i), ∀ w ∈ Metric.thickening ρ (C i),
      D₁.internal (Metric.thickening ρ (C i)) z w ≤
        ENNReal.ofReal (Real.exp (b i)) * D₀.internal (Metric.thickening ρ (C i)) z w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      coverNum D₁ ε (⋃ i ∈ S, C i) ≤ ∑ i ∈ S, coverNum D₀ (ε * Real.exp (-b i)) (C i) := by
  have hev : ∀ i ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      coverNum D₁ ε (C i) ≤ coverNum D₀ (ε * Real.exp (-b i)) (C i) := by
    intro i hi
    obtain ⟨r, hr, hrad⟩ := exists_pos_forall_dist_lt D₀ (hC i hi) hρ
    have hball : ∀ x ∈ C i, ∀ y, D₀.1 (x, y) < r → y ∈ Metric.thickening ρ (C i) :=
      fun x hx y hy => Metric.mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact hrad x hx y hy⟩
    have h0 : Tendsto (fun ε : ℝ => ε * Real.exp (-b i)) (𝓝[>] 0) (𝓝 0) := by
      have h00 : Tendsto (fun ε : ℝ => ε * Real.exp (-b i)) (𝓝 0) (𝓝 (0 * Real.exp (-b i))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h00
      exact h00.mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with ε hε hε0
    have h := coverNum_le_of_internal_le hL₀ hball (hcmp i hi)
      (mul_pos (Set.mem_Ioi.1 hε0) (Real.exp_pos _)).le hε
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  filter_upwards [(Filter.eventually_all_finset S).2 hev] with ε hε
  exact (coverNum_biUnion_le D₁ ε S C).trans (Finset.sum_le_sum hε)

/-- **Lower comparison.** If the compact sets `K_i` are pairwise disjoint and `D₀^U ≤ e^{-a_i} D₁^U` on the
`ρ`-neighbourhood `U` of each `K_i`, then for small `ε`, `Σ_i N_{ε e^{-a_i}}(K_i; D₀) ≤ N_ε(⋃ K_i; D₁)`. -/
theorem eventually_sum_le_coverNum_biUnion {D₀ D₁ : ContMetric d} (hL₁ : D₁.IsLength) {ι : Type*}
    (S : Finset ι) (K : ι → Set (Rd d)) (hK : ∀ i ∈ S, IsCompact (K i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (K i) (K j)) {ρ : ℝ} (hρ : 0 < ρ) (a : ι → ℝ)
    (hcmp : ∀ i ∈ S, ∀ z ∈ Metric.thickening ρ (K i), ∀ w ∈ Metric.thickening ρ (K i),
      D₀.internal (Metric.thickening ρ (K i)) z w ≤
        ENNReal.ofReal (Real.exp (-a i)) * D₁.internal (Metric.thickening ρ (K i)) z w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i ∈ S, coverNum D₀ (ε * Real.exp (-a i)) (K i) ≤ coverNum D₁ ε (⋃ i ∈ S, K i) := by
  have hev : ∀ i ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      coverNum D₀ (ε * Real.exp (-a i)) (K i) ≤ coverNum D₁ ε (K i) := by
    intro i hi
    obtain ⟨r, hr, hrad⟩ := exists_pos_forall_dist_lt D₁ (hK i hi) hρ
    have hball : ∀ x ∈ K i, ∀ y, D₁.1 (x, y) < r → y ∈ Metric.thickening ρ (K i) :=
      fun x hx y hy => Metric.mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact hrad x hx y hy⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact coverNum_le_of_internal_le hL₁ hball (hcmp i hi) hε.1.le hε.2
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ K i, ∀ y ∈ K j, 2 * ε < D₁.1 (x, y) := by
    intro i hi j hj hij
    obtain ⟨δ, hδ, hδK⟩ := exists_pos_le_apply_of_disjoint D₁ (hK i hi) (hK j hj) (hdisj i hi j hj hij)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε x hx y hy
    linarith [hδK x hx y hy, hε.2]
  have hsep' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ x ∈ K i, ∀ y ∈ K j, 2 * ε < D₁.1 (x, y) := by
    refine (Filter.eventually_all_finset S).2 fun i hi => (Filter.eventually_all_finset S).2
      fun j hj => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ε h => absurd hij h
    · exact (hsep i hi j hj hij).mono fun ε h _ => h
  filter_upwards [(Filter.eventually_all_finset S).2 hev, hsep', self_mem_nhdsWithin] with ε h1 h2 h3
  exact (Finset.sum_le_sum h1).trans (sum_le_coverNum_biUnion D₁ (le_of_lt h3) S h2)

/-! ### A14.1 -/

/-- **A14.1 (Weyl perturbation of dyadic content).** See the module docstring. The content hypotheses are needed
only for the dyadic cubes and their cores (depth `p ≥ 2`) of mesh `≥ m₀`. -/
theorem hasContent_weyl {D₀ D₁ : ContMetric d} (hL₀ : D₀.IsLength) (hL₁ : D₁.IsLength)
    {Δ c : ℝ} (hΔ : 0 < Δ) {μ₀ : Measure (Rd d)} [IsLocallyFiniteMeasure μ₀]
    (hplane : ∀ i j m, μ₀ (dyPlane i j m) = 0) {g : Rd d → ℝ} (hg : Continuous g)
    (hcmp : ∀ U : Set (Rd d), IsOpen U → ∀ a b : ℝ, (∀ x ∈ U, a ≤ g x) → (∀ x ∈ U, g x ≤ b) →
      ∀ z w, ENNReal.ofReal (Real.exp a) * D₀.internal U z w ≤ D₁.internal U z w ∧
        D₁.internal U z w ≤ ENNReal.ofReal (Real.exp b) * D₀.internal U z w)
    (m₀ : ℕ) (hcube : ∀ m, m₀ ≤ m → ∀ k, HasContent D₀ Δ c μ₀ (dyCube m k))
    (hcore : ∀ m, m₀ ≤ m → ∀ k p, 2 ≤ p → HasContent D₀ Δ c μ₀ (dyCore m k p))
    {A : Set (Rd d)} (hA : IsDyadicUnion A) :
    HasContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) A := by
  classical
  obtain ⟨j, S, hAeq⟩ := hA
  have hμplane : ∀ i j m, (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x)))
      (dyPlane i j m) = 0 := fun i j m => withDensity_absolutelyContinuous _ _ (hplane i j m)
  have : IsLocallyFiniteMeasure (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp (continuous_const.mul hg))
  have hAc : IsCompact A := hAeq ▸ S.isCompact_biUnion fun k _ => isCompact_dyCube j k
  have hLfin : ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAc.measure_lt_top.ne
  unfold HasContent
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    obtain ⟨η, hη, hηa⟩ := exists_pos_ofReal_exp_mul_lt (ne_top_of_lt ha) ha (2 * Δ)
    obtain ⟨m, hm, ρ, hρ, S', v, hAS', hosc⟩ := exists_fine_partition hg hη j m₀ S
    have hA' : A = ⋃ k ∈ S', dyCube m k := hAeq.trans hAS'
    have hsub : ∀ k : Fin d → ℤ, dyCube m k ⊆ Metric.thickening ρ (dyCube m k) :=
      fun k => Metric.self_subset_thickening hρ _
    set X := ∑ k ∈ S', ENNReal.ofReal (Real.exp (Δ * (v k - η))) *
      (ENNReal.ofReal c * μ₀ (dyCube m k)) with hXdef
    have hLX : ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) A ≤
        ENNReal.ofReal (Real.exp (2 * Δ * η)) * X := by
      rw [hA', hXdef, Finset.mul_sum]
      calc ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x)))
            (⋃ k ∈ S', dyCube m k)
          ≤ ENNReal.ofReal c * ∑ k ∈ S', (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x)))
            (dyCube m k) := mul_le_mul_right (measure_biUnion_finset_le _ _) _
        _ = ∑ k ∈ S', ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x)))
            (dyCube m k) := Finset.mul_sum _ _ _
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := withDensity_le_ofReal_exp_mul (μ₀ := μ₀) (g := g) hΔ.le (measurableSet_dyCube m k)
            (b := v k + η) fun x hx => (hosc k hk x (hsub k hx)).2
          calc ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x)))
                (dyCube m k)
              ≤ ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (Δ * (v k + η))) * μ₀ (dyCube m k)) :=
                mul_le_mul_right h1 _
            _ = ENNReal.ofReal (Real.exp (2 * Δ * η)) * (ENNReal.ofReal (Real.exp (Δ * (v k - η))) *
                (ENNReal.ofReal c * μ₀ (dyCube m k))) := by
                rw [show Δ * (v k + η) = 2 * Δ * η + Δ * (v k - η) by ring, Real.exp_add,
                  ENNReal.ofReal_mul (Real.exp_pos _).le]
                ring
    have haX : a < X := lt_of_mul_lt_mul_left' (hηa.trans_le hLX)
    have hXp : Tendsto (fun p => ∑ k ∈ S', ENNReal.ofReal (Real.exp (Δ * (v k - η))) *
        (ENNReal.ofReal c * μ₀ (dyCore m k p))) atTop (𝓝 X) :=
      tendsto_finsetSum _ fun k _ => ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (tendsto_measure_dyCore hplane m k) (Or.inr ENNReal.ofReal_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨p, hpX, hp2⟩ := ((hXp.eventually (lt_mem_nhds haX)).and (eventually_ge_atTop 2)).exists
    have hG : Tendsto (fun ε : ℝ => ∑ k ∈ S', ENNReal.ofReal (ε ^ Δ) *
        (coverNum D₀ (ε * Real.exp (-(v k - η))) (dyCore m k p) : ℝ≥0∞)) (𝓝[>] 0)
        (𝓝 (∑ k ∈ S', ENNReal.ofReal (Real.exp (Δ * (v k - η))) *
          (ENNReal.ofReal c * μ₀ (dyCore m k p)))) :=
      tendsto_finsetSum _ fun k _ => (hcore m hm k p hp2).tendsto_mul_exp (v k - η)
    have hcmpK : ∀ k ∈ S', ∀ z ∈ Metric.thickening ρ (dyCore m k p),
        ∀ w ∈ Metric.thickening ρ (dyCore m k p),
        D₀.internal (Metric.thickening ρ (dyCore m k p)) z w ≤
          ENNReal.ofReal (Real.exp (-(v k - η))) *
            D₁.internal (Metric.thickening ρ (dyCore m k p)) z w := by
      intro k hk z _ w _
      have hU : Metric.thickening ρ (dyCore m k p) ⊆ Metric.thickening ρ (dyCube m k) :=
        Metric.thickening_subset_of_subset ρ (dyCore_subset_dyCube m k p)
      exact le_ofReal_exp_neg_mul (hcmp _ Metric.isOpen_thickening (v k - η) (v k + η)
        (fun x hx => (hosc k hk x (hU hx)).1) (fun x hx => (hosc k hk x (hU hx)).2) z w).1
    have hGF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∑ k ∈ S', ENNReal.ofReal (ε ^ Δ) *
        (coverNum D₀ (ε * Real.exp (-(v k - η))) (dyCore m k p) : ℝ≥0∞)) ≤
        ENNReal.ofReal (ε ^ Δ) * (coverNum D₁ ε A : ℝ≥0∞) := by
      filter_upwards [eventually_sum_le_coverNum_biUnion hL₁ S' (fun k => dyCore m k p)
        (fun k _ => isCompact_dyCore m k p) (fun k _ k' _ hkk' => disjoint_dyCore hkk' p) hρ
        (fun k => v k - η) hcmpK] with ε hε
      rw [← Finset.mul_sum, ← toENNReal_sum]
      refine mul_le_mul_right (ENat.toENNReal_le.2 (hε.trans (coverNum_mono_set D₁ ε ?_))) _
      rw [hA']
      exact Set.iUnion₂_mono fun k _ => dyCore_subset_dyCube m k p
    filter_upwards [hG.eventually (lt_mem_nhds hpX), hGF] with ε h1 h2
    exact h1.trans_le h2
  · -- upper bound
    obtain ⟨η, hη, hηb⟩ := exists_pos_ofReal_exp_mul_lt hLfin hb (2 * Δ)
    obtain ⟨m, hm, ρ, hρ, S', v, hAS', hosc⟩ := exists_fine_partition hg hη j m₀ S
    have hA' : A = ⋃ k ∈ S', dyCube m k := hAeq.trans hAS'
    have hsub : ∀ k : Fin d → ℤ, dyCube m k ⊆ Metric.thickening ρ (dyCube m k) :=
      fun k => Metric.self_subset_thickening hρ _
    set Y := ∑ k ∈ S', ENNReal.ofReal (Real.exp (Δ * (v k + η))) *
      (ENNReal.ofReal c * μ₀ (dyCube m k)) with hYdef
    have hY : Y ≤ ENNReal.ofReal (Real.exp (2 * Δ * η)) *
        (ENNReal.ofReal c * (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) A) := by
      rw [hA', measure_biUnion_dyCube hμplane m S', Finset.mul_sum, Finset.mul_sum, hYdef]
      refine Finset.sum_le_sum fun k hk => ?_
      have h1 := ofReal_exp_mul_le_withDensity (μ₀ := μ₀) hg hΔ.le (measurableSet_dyCube m k)
        (a := v k - η) fun x hx => (hosc k hk x (hsub k hx)).1
      calc ENNReal.ofReal (Real.exp (Δ * (v k + η))) * (ENNReal.ofReal c * μ₀ (dyCube m k))
          = ENNReal.ofReal (Real.exp (2 * Δ * η)) * (ENNReal.ofReal c *
              (ENNReal.ofReal (Real.exp (Δ * (v k - η))) * μ₀ (dyCube m k))) := by
            rw [show Δ * (v k + η) = 2 * Δ * η + Δ * (v k - η) by ring, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
        _ ≤ ENNReal.ofReal (Real.exp (2 * Δ * η)) * (ENNReal.ofReal c *
              (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * g x))) (dyCube m k)) := by
            gcongr
    have hG : Tendsto (fun ε : ℝ => ∑ k ∈ S', ENNReal.ofReal (ε ^ Δ) *
        (coverNum D₀ (ε * Real.exp (-(v k + η))) (dyCube m k) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 Y) :=
      tendsto_finsetSum _ fun k _ => (hcube m hm k).tendsto_mul_exp (v k + η)
    have hcmpC : ∀ k ∈ S', ∀ z ∈ Metric.thickening ρ (dyCube m k),
        ∀ w ∈ Metric.thickening ρ (dyCube m k),
        D₁.internal (Metric.thickening ρ (dyCube m k)) z w ≤
          ENNReal.ofReal (Real.exp (v k + η)) * D₀.internal (Metric.thickening ρ (dyCube m k)) z w :=
      fun k hk z _ w _ => (hcmp _ Metric.isOpen_thickening (v k - η) (v k + η)
        (fun x hx => (hosc k hk x hx).1) (fun x hx => (hosc k hk x hx).2) z w).2
    have hFG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (ε ^ Δ) * (coverNum D₁ ε A : ℝ≥0∞) ≤
        ∑ k ∈ S', ENNReal.ofReal (ε ^ Δ) *
          (coverNum D₀ (ε * Real.exp (-(v k + η))) (dyCube m k) : ℝ≥0∞) := by
      filter_upwards [eventually_coverNum_biUnion_le hL₀ S' (fun k => dyCube m k)
        (fun k _ => isCompact_dyCube m k) hρ (fun k => v k + η) hcmpC] with ε hε
      rw [← Finset.mul_sum, ← toENNReal_sum]
      refine mul_le_mul_right (ENat.toENNReal_le.2 ?_) _
      rw [hA']
      exact hε
    filter_upwards [hG.eventually (gt_mem_nhds (hY.trans_lt hηb)), hFG] with ε h1 h2
    exact h2.trans_lt h1

end MinkowskiContent.Endgame
