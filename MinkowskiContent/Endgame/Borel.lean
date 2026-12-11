import MinkowskiContent.Endgame.Weyl
import HigherDimLQGMetric.Metric.WeylMetric

/-!
# Deterministic endgame (packet MA-5): continuity sets, open balls, and `det14`

* **A14.2** `hasContent_of_isBounded`: if `ε^Δ N_ε(A'; D) → c µ(A')` for every finite union `A'` of dyadic cubes (`µ`
  locally finite), then the same holds for every bounded `A` with `µ(∂A) = 0` (no measurability of `A` is needed).
  Proof: `µ(Ā) = µ(A) = µ(int A)`; outer regularity and a dyadic neighbourhood give a dyadic union `A⁺ ⊇ A` with
  `c µ(A⁺)` close to `c µ(A)` from above, inner regularity on `int A` gives a dyadic union `A⁻ ⊆ A` close from below,
  and `N_ε(A⁻) ≤ N_ε(A) ≤ N_ε(A⁺)`.
* **A14.4** `HasContent.hasOpenContent`: closed-ball content implies open-ball content, by
  `N_ε ≤ N^open_ε ≤ N_{ε e^{-η}}` and `e^{Δη} → 1`.
* **`det14`** (A14.1 + A14.2 + A14.4, blueprint `## Draft statements`): for a length metric `D₀` with content on dyadic
  unions w.r.t. a locally finite `µ₀` with null dyadic hyperplanes, and `D₁ = e^{ξ f}·D₀` (`weylScale`), closed- and
  open-ball content of `D₁` w.r.t. `µ_f = e^{ξΔ f} µ₀` holds for every bounded continuity set of `µ_f`.
* **A13.10 (deterministic part)** `hasContent_dyadicUnion_of_ratCube`: content for all rational cubes of side `< 1`
  implies content for all finite unions of dyadic cubes; `det14_of_ratCube` combines it with `det14`.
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

/-! ### ENNReal helpers -/

/-- If `a < k x` with `k` finite, then `a < k r` for some `r < x`. -/
theorem exists_lt_lt_mul {k x a : ℝ≥0∞} (hk : k ≠ ⊤) (h : a < k * x) : ∃ r < x, a < k * r := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact (ENNReal.not_lt_zero h).elim
  have ht : Tendsto (fun r => k * r) (𝓝[<] x) (𝓝 (k * x)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr hk)).mono_left nhdsWithin_le_nhds
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hx⟩
  obtain ⟨r, hr1, hr2⟩ := ((ht.eventually (lt_mem_nhds h)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr2, hr1⟩

/-- If `k x < b` with `k, x` finite, then `k r < b` for some `r > x`. -/
theorem exists_gt_mul_lt {k x b : ℝ≥0∞} (hk : k ≠ ⊤) (hx : x ≠ ⊤) (h : k * x < b) :
    ∃ r, x < r ∧ k * r < b := by
  have ht : Tendsto (fun r => k * r) (𝓝[>] x) (𝓝 (k * x)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr hk)).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.2 hx⟩
  obtain ⟨r, hr1, hr2⟩ := ((ht.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr2, hr1⟩

/-! ### A14.2: bounded continuity sets -/

/-- **A14.2.** Content on all dyadic unions implies content on every bounded set whose frontier is `µ`-null. -/
theorem hasContent_of_isBounded {D : ContMetric d} {Δ c : ℝ} {μ : Measure (Rd d)}
    [IsLocallyFiniteMeasure μ] (hdy : ∀ A, IsDyadicUnion A → HasContent D Δ c μ A)
    {A : Set (Rd d)} (hA : Bornology.IsBounded A) (hfr : μ (frontier A) = 0) :
    HasContent D Δ c μ A := by
  have hcl : IsCompact (closure A) := hA.isCompact_closure
  have hint : μ A ≤ μ (interior A) :=
    calc μ A ≤ μ (closure A) := measure_mono subset_closure
      _ = μ (interior A ∪ frontier A) := by rw [closure_eq_interior_union_frontier]
      _ ≤ μ (interior A) + μ (frontier A) := measure_union_le _ _
      _ = μ (interior A) := by rw [hfr, add_zero]
  have hμint : μ (interior A) = μ A := le_antisymm (measure_mono interior_subset) hint
  have hμcl : μ (closure A) = μ A := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc μ (closure A) = μ (interior A ∪ frontier A) := by rw [closure_eq_interior_union_frontier]
      _ ≤ μ (interior A) + μ (frontier A) := measure_union_le _ _
      _ = μ (interior A) := by rw [hfr, add_zero]
      _ ≤ μ A := measure_mono interior_subset
  unfold HasContent
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [← hμint] at ha
    obtain ⟨r, hr, har⟩ := exists_lt_lt_mul ENNReal.ofReal_ne_top ha
    obtain ⟨K, hKA, hK, hrK⟩ := isOpen_interior.exists_lt_isCompact hr
    obtain ⟨B, hB, hKB, hBA⟩ := exists_isDyadicUnion_between hK isOpen_interior hKA
    have hlt : a < ENNReal.ofReal c * μ B :=
      har.trans_le (mul_le_mul_right (hrK.le.trans (measure_mono hKB)) _)
    filter_upwards [(hdy B hB).eventually (lt_mem_nhds hlt)] with ε h1
    exact h1.trans_le (mul_le_mul_right (ENat.toENNReal_le.2
      (coverNum_mono_set D ε (hBA.trans interior_subset))) _)
  · rw [← hμcl] at hb
    obtain ⟨r, hr, hrb⟩ := exists_gt_mul_lt ENNReal.ofReal_ne_top hcl.measure_lt_top.ne hb
    obtain ⟨U, hUA, hU, hUr⟩ := Set.exists_isOpen_lt_of_lt (closure A) r hr
    obtain ⟨B, hB, hAB, hBU⟩ := exists_isDyadicUnion_between hcl hU hUA
    have hlt : ENNReal.ofReal c * μ B < b :=
      lt_of_le_of_lt (mul_le_mul_right ((measure_mono hBU).trans hUr.le) _) hrb
    filter_upwards [(hdy B hB).eventually (gt_mem_nhds hlt)] with ε h1
    exact (mul_le_mul_right (ENat.toENNReal_le.2
      (coverNum_mono_set D ε (subset_closure.trans hAB))) _).trans_lt h1

/-! ### A14.4: open balls -/

/-- **A14.4.** Closed-ball content implies open-ball content (finite limit). -/
theorem HasContent.hasOpenContent {D : ContMetric d} {Δ c : ℝ} {μ : Measure (Rd d)}
    {A : Set (Rd d)} (h : HasContent D Δ c μ A) (hfin : μ A ≠ ⊤) : HasOpenContent D Δ c μ A := by
  unfold HasOpenContent
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h.eventually (lt_mem_nhds ha)] with ε h1
    exact h1.trans_le (mul_le_mul_right (ENat.toENNReal_le.2 (coverNum_le_openCoverNum D ε A)) _)
  · obtain ⟨η, hη, hηb⟩ :=
      exists_pos_ofReal_exp_mul_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb Δ
    filter_upwards [(h.tendsto_mul_exp η).eventually (gt_mem_nhds hηb), self_mem_nhdsWithin]
      with ε h1 h2
    have hε : 0 < ε := h2
    have hlt : ε * Real.exp (-η) < ε :=
      mul_lt_of_lt_one_right hε (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hη))
    exact (mul_le_mul_right (ENat.toENNReal_le.2 (openCoverNum_le_coverNum D hε hlt A)) _).trans_lt h1

/-! ### `det14` -/

/-- **A14.1 in Weyl-scaling form.** Let `D₀` be a length metric, `µ₀` locally finite with null dyadic hyperplanes and
`ε^Δ N_ε(A; D₀) → c µ₀(A)` for every finite union `A` of dyadic cubes. If `D₁ = e^{ξ f}·D₀` (`weylScale`), then
`ε^Δ N_ε(A; D₁) → c µ_f(A)` for every finite union `A` of dyadic cubes, `µ_f := e^{ξΔ f} µ₀`. -/
theorem hasContent_weylScale {ξ Δ c : ℝ} (hΔ : 0 < Δ) {D₀ : ContMetric d} (hL : D₀.IsLength)
    {μ₀ : Measure (Rd d)} [IsLocallyFiniteMeasure μ₀]
    (hplane : ∀ i j m, μ₀ (dyPlane i j m) = 0)
    (hdy : ∀ A : Set (Rd d), IsDyadicUnion A → HasContent D₀ Δ c μ₀ A)
    (f : C(Rd d, ℝ)) {D₁ : ContMetric d}
    (hW : ∀ z w, weylScale ξ f D₀ z w = ENNReal.ofReal (D₁.1 (z, w)))
    {A : Set (Rd d)} (hA : IsDyadicUnion A) :
    HasContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) A := by
  have hW' : ∀ x y : Rd d, ENNReal.ofReal (D₁.1 (x, y)) = weylScale ξ f D₀ x y :=
    fun x y => (hW x y).symm
  have hL₁ : D₁.IsLength := isLength_of_eq_weylScale D₁ hW'
  have hμeq : (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) =
      μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (Δ * (ξ * f x))) := by
    congr 1
    funext x
    ring_nf
  rw [hμeq]
  exact hasContent_weyl hL hL₁ hΔ hplane (g := fun x => ξ * f x) (by fun_prop)
    (fun U hU a b ha hb z w => internal_mem_Icc_of_le D₁ hW' hU ha hb z w) 0
    (fun m _ k => hdy _ (isDyadicUnion_dyCube m k))
    (fun m _ k p hp => hdy _ (isDyadicUnion_dyCore m k hp)) hA

/-- **`det14`** (blueprint A, nodes A14.1 + A14.2 + A14.4). Let `D₀` be a length metric, `µ₀` a locally finite measure
with null dyadic hyperplanes, and assume `ε^Δ N_ε(A; D₀) → c µ₀(A)` for every finite union `A` of dyadic cubes. Let
`f` be continuous and `D₁ = e^{ξ f}·D₀`, `µ_f := e^{ξΔ f} µ₀`. Then for every bounded `A` with `µ_f(∂A) = 0`:
`ε^Δ N_ε(A; D₁) → c µ_f(A)` and `ε^Δ N^open_ε(A; D₁) → c µ_f(A)`. -/
theorem det14 {ξ Δ c : ℝ} (hΔ : 0 < Δ) {D₀ : ContMetric d} (hL : D₀.IsLength)
    {μ₀ : Measure (Rd d)} [IsLocallyFiniteMeasure μ₀]
    (hplane : ∀ i j m, μ₀ (dyPlane i j m) = 0)
    (hdy : ∀ A : Set (Rd d), IsDyadicUnion A → HasContent D₀ Δ c μ₀ A)
    (f : C(Rd d, ℝ)) {D₁ : ContMetric d}
    (hW : ∀ z w, weylScale ξ f D₀ z w = ENNReal.ofReal (D₁.1 (z, w)))
    {A : Set (Rd d)} (hA : Bornology.IsBounded A)
    (hfr : (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) (frontier A) = 0) :
    HasContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) A ∧
      HasOpenContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) A := by
  have : IsLocallyFiniteMeasure
      (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  have h1 := hasContent_of_isBounded
    (fun B hB => hasContent_weylScale hΔ hL hplane hdy f hW hB) hA hfr
  refine ⟨h1, h1.hasOpenContent ?_⟩
  exact ne_top_of_le_ne_top hA.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)

/-! ### A13.10 (deterministic part) -/

/-- **A13.10.** If `ε^Δ N_ε(C; D) → c µ(C)` for every cube `C` with rational corner and rational side `s ∈ (0, 1)`,
`D` a length metric and `µ` locally finite with null dyadic hyperplanes, then the same holds for every finite union
of dyadic cubes. -/
theorem hasContent_dyadicUnion_of_ratCube {D : ContMetric d} (hL : D.IsLength) {Δ c : ℝ}
    (hΔ : 0 < Δ) {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ]
    (hplane : ∀ i j m, μ (dyPlane i j m) = 0)
    (hcube : ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      HasContent D Δ c μ (cube (fun i => (a i : ℝ)) (s : ℝ)))
    {A : Set (Rd d)} (hA : IsDyadicUnion A) : HasContent D Δ c μ A := by
  have hcmp : ∀ U : Set (Rd d), IsOpen U → ∀ a b : ℝ, (∀ x ∈ U, a ≤ (fun _ : Rd d => (0 : ℝ)) x) →
      (∀ x ∈ U, (fun _ : Rd d => (0 : ℝ)) x ≤ b) →
      ∀ z w, ENNReal.ofReal (Real.exp a) * D.internal U z w ≤ D.internal U z w ∧
        D.internal U z w ≤ ENNReal.ofReal (Real.exp b) * D.internal U z w := by
    intro U _ a b ha hb z w
    rcases U.eq_empty_or_nonempty with hU | ⟨x, hx⟩
    · subst hU
      rw [ContMetric.internal_empty]
      exact ⟨le_top, by rw [ENNReal.mul_top (by simp [Real.exp_pos])]⟩
    · have ha' : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 (ha x hx)
      have hb' : 1 ≤ Real.exp b := Real.one_le_exp_iff.2 (hb x hx)
      refine ⟨?_, ?_⟩
      · calc ENNReal.ofReal (Real.exp a) * D.internal U z w ≤ 1 * D.internal U z w := by
              gcongr
              exact ENNReal.ofReal_le_one.2 ha'
          _ = D.internal U z w := one_mul _
      · calc D.internal U z w = 1 * D.internal U z w := (one_mul _).symm
          _ ≤ ENNReal.ofReal (Real.exp b) * D.internal U z w := by
              gcongr
              exact ENNReal.one_le_ofReal.2 hb'
  have h := hasContent_weyl hL hL hΔ hplane continuous_const hcmp 1
    (fun m hm k => by
      rw [dyCube_eq_cube]
      refine hcube _ _ (by positivity) ?_
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega))
    (fun m hm k p hp => by
      rw [dyCore_eq_cube]
      have h4 : (4 : ℚ) ≤ 2 ^ p :=
        calc (4 : ℚ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
      refine hcube _ _ (div_pos (by linarith) (by positivity)) ?_
      rw [div_lt_one (by positivity)]
      calc (2 : ℚ) ^ p - 2 < 2 ^ p := by linarith
        _ ≤ 2 ^ (m + p) := pow_le_pow_right₀ (by norm_num) (by omega))
    hA
  have hone : (fun x : Rd d => ENNReal.ofReal (Real.exp (Δ * (fun _ : Rd d => (0 : ℝ)) x))) = 1 := by
    funext x
    simp
  rwa [hone, withDensity_one] at h

/-- **`det14` from rational cubes** (A13.10 + A14.1 + A14.2 + A14.4): the form used on the white-noise space, where the
input is content for rational cubes of side `< 1` (blueprint A13.9). -/
theorem det14_of_ratCube {ξ Δ c : ℝ} (hΔ : 0 < Δ) {D₀ : ContMetric d} (hL : D₀.IsLength)
    {μ₀ : Measure (Rd d)} [IsLocallyFiniteMeasure μ₀]
    (hplane : ∀ i j m, μ₀ (dyPlane i j m) = 0)
    (hcube : ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      HasContent D₀ Δ c μ₀ (cube (fun i => (a i : ℝ)) (s : ℝ)))
    (f : C(Rd d, ℝ)) {D₁ : ContMetric d}
    (hW : ∀ z w, weylScale ξ f D₀ z w = ENNReal.ofReal (D₁.1 (z, w)))
    {A : Set (Rd d)} (hA : Bornology.IsBounded A)
    (hfr : (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) (frontier A) = 0) :
    HasContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) A ∧
      HasOpenContent D₁ Δ c (μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (ξ * Δ * f x))) A :=
  det14 hΔ hL hplane (fun _ hB => hasContent_dyadicUnion_of_ratCube hL hΔ hplane hcube hB) f hW hA hfr

end MinkowskiContent.Endgame
