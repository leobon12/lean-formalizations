import PositiveQMetric.S05.CenterBarrier

/-!
# Tame-point attachment to a deterministic center

SV-05.15, Lemma 5.5 and equation (5.12), paper text lines 1335–1351
(PDF p. 25). For every `ε₁ > 0` there is `η_p,0 > 0` such that whenever
`0 < η_p ≤ η_p,0`, for every probability tolerance there is `M` such that for
all `m ≥ M`, `n ≥ m` and every deterministic center `z`, a measurable event of
probability at least `1 - tolerance` carries, simultaneously for all nearby
`x` and all real `u ≥ 0`,
`Z_(m,n,z)(x) ≤ u ⇒ D_n(x,z;U) ≤ B_n exp(-(ξQ_p log 2 - ε₁) m + ξu)`.

The quantifier `∀ z` precedes `∃ E`: the event is center-specific (the
deterministic-center bounds of SV-05.14 are not unioned over a mesh).

Inputs: (4.12) as `RawChainInput` (SV-04.17), the tube oscillation (2.14) as
`TubeOscillationInput` (SV-02.6), and the §2 point/band laws used by SV-05.14.
The source's restriction `ε₁ < ξQ_p log 2 / 2` is not needed for the proof.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PositiveQMetric

theorem geom_partial_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun j _ => pow_nonneg h0 j)

/-- One term of the raw chain after inserting the barrier, tube and center
bounds. -/
theorem tame_term_bound {xi Qp θ γ a₀ alpha L u S : ℝ} {m j : ℕ} (hxi : 0 ≤ xi)
    (hS : S ≤ 2 * a₀ * m + alpha * j * L + u + γ * ((m : ℝ) + j)) :
    Real.exp (-(xi * Qp - θ) * ((m + j : ℕ) : ℝ) * L) * Real.exp (xi * S) ≤
      Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) *
        Real.exp (-(xi * (Qp - alpha) * L - θ * L - xi * γ)) ^ j := by
  rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hS hxi
  push_cast
  linarith

/-- The center bounds give the bound on the tube supremum at every depth. -/
theorem tame_tube_bound {Hkx Hkz Hmz S alpha L u a₀ γ : ℝ} {m j : ℕ}
    (hu : 0 ≤ u) (ha₀m : 0 ≤ a₀ * m) (hx : Hkx ≤ Hmz + alpha * j * L + u)
    (hz : Hkz - Hmz - alpha * j * L ≤ a₀ * m) (hHm : Hmz ≤ a₀ * m)
    (hS : S ≤ max Hkx Hkz + γ * ((m + j : ℕ) : ℝ)) :
    S ≤ 2 * a₀ * m + alpha * j * L + u + γ * ((m : ℝ) + j) := by
  have hmax : max Hkx Hkz ≤ Hmz + alpha * j * L + u + a₀ * m :=
    max_le (by linarith) (by linarith)
  push_cast at hS
  linarith

/-- **SV-05.15 (Lemma 5.5, (5.12)).** -/
theorem tame_points_attach_deterministic_center {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Space d → Ω → ℝ}
    (hpt : CenterPointLawInput P H) (hband : CenterBandLawInput P H)
    {Dn : ℕ → Ω → Space d → Space d → ℝ} {Bn : ℝ → ℕ → ℝ} (hBn : ∀ e n, 0 ≤ Bn e n)
    {S : ℕ → Ω → Space d → Space d → ℝ} {near : ℕ → Space d → Space d → Prop}
    {xi Qp alpha eps1 : ℝ} (hxi : 0 < xi) (halpha : 0 < alpha) (halphaQ : alpha < Qp)
    (heps1 : 0 < eps1)
    (hchain : RawChainInput P Dn Bn S near xi Qp) (htube : TubeOscillationInput P H S near) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP : ℝ, 0 < etaP → etaP ≤ etaP0 →
      ∀ pe : ℝ, 0 < pe → ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∀ z : Space d,
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ x, near m x z → ∀ u : ℝ, 0 ≤ u →
            barrier alpha m n (fun k y => H k y ω) z x ≤ u →
              Dn n ω x z ≤ Bn etaP n *
                Real.exp (-(xi * Qp * Real.log 2 - eps1) * m + xi * u) := by
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  set g₀ := xi * (Qp - alpha) * L with hg₀
  have hg₀0 : 0 < g₀ := by have : 0 < Qp - alpha := by linarith
                           positivity
  set b := min (eps1 / 6) (g₀ / 3) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  set θ := b / L with hθ
  have hθ0 : 0 < θ := by positivity
  set γ := b / xi with hγ
  have hγ0 : 0 < γ := by positivity
  set a₀ := eps1 / (12 * xi) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hθL : θ * L = b := by rw [hθ]; field_simp
  have hxγ : xi * γ = b := by rw [hγ]; field_simp
  have hxa : 2 * xi * a₀ = eps1 / 6 := by rw [ha₀]; field_simp; ring
  set d₀ := xi * (Qp - alpha) * L - θ * L - xi * γ with hd₀
  have hd₀0 : 0 < d₀ := by
    have : b ≤ g₀ / 3 := min_le_right _ _
    rw [hd₀, hθL, hxγ]; linarith
  set r := Real.exp (-d₀) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨etaP0, hetaP0, hchainθ⟩ := hchain θ hθ0
  refine ⟨etaP0, hetaP0, fun etaP he1 he2 pe hpe => ?_⟩
  obtain ⟨Cθ, hCθ, hchainE⟩ := hchainθ etaP he1 he2
  obtain ⟨M₁, hM₁⟩ := hchainE (pe / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := htube γ hγ0 (pe / 3) (by positivity)
  obtain ⟨M₃, hM₃⟩ := center_bounds_linear_threshold hpt hband halpha ha₀0 (pe / 6)
    (by positivity)
  set Kθ := Cθ / (1 - r) with hKθ
  have hKθ0 : 0 < Kθ := div_pos hCθ (by linarith)
  set M₄ : ℕ := ⌈2 * |Real.log Kθ| / eps1⌉₊ with hM₄
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun m hm n hn z => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hm)
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hm)
  have hm3 : M₃ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_right hm)
  have hm4 : M₄ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_right hm)
  obtain ⟨E₁, hE₁m, hE₁P, hE₁⟩ := hM₁ m hm1 n hn
  obtain ⟨E₂, hE₂m, hE₂P, hE₂⟩ := hM₂ m hm2 n hn
  obtain ⟨hc1, hc2⟩ := hM₃ m hm3 z
  set Bad := {ω | a₀ * m < |H m z ω|} ∪
    {ω | ∃ j : ℕ, a₀ * m < H (m + j) z ω - H m z ω - alpha * j * Real.log 2} with hBad
  have hBadP : P.real Bad ≤ pe / 3 :=
    (measureReal_union_le _ _).trans (by linarith)
  set F := (toMeasurable P Bad)ᶜ with hF
  have hFm : MeasurableSet F := (measurableSet_toMeasurable _ _).compl
  have hFP : P.real Fᶜ ≤ pe / 3 := by
    rw [hF, compl_compl]
    simpa only [measureReal_def, measure_toMeasurable] using hBadP
  refine ⟨E₁ ∩ E₂ ∩ F, (hE₁m.inter hE₂m).inter hFm, ?_, ?_⟩
  · have hc : (E₁ ∩ E₂ ∩ F)ᶜ = E₁ᶜ ∪ E₂ᶜ ∪ Fᶜ := by
      simp only [compl_inter]
    have hle : P.real (E₁ ∩ E₂ ∩ F)ᶜ ≤ P.real E₁ᶜ + P.real E₂ᶜ + P.real Fᶜ := by
      rw [hc]
      exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    rw [probReal_compl_eq_one_sub ((hE₁m.inter hE₂m).inter hFm),
      probReal_compl_eq_one_sub hE₁m, probReal_compl_eq_one_sub hE₂m] at hle
    linarith
  · rintro ω ⟨⟨hω₁, hω₂⟩, hω₃⟩ x hxz u hu hbar
    have hnotBad : ω ∉ Bad := fun h => hω₃ (subset_toMeasurable P Bad h)
    simp only [hBad, mem_union, mem_ofPred_eq, not_or, not_lt, not_exists] at hnotBad
    obtain ⟨hHm, hHz⟩ := hnotBad
    have hHm' : H m z ω ≤ a₀ * m := (le_abs_self _).trans hHm
    have hxk := (barrier_le_iff alpha m n (fun k y => H k y ω) z x hu).mp hbar
    have hchainω := hE₁ ω hω₁ x z hxz
    have htubeω := hE₂ ω hω₂ x z hxz
    have ha₀m : 0 ≤ a₀ * m := by positivity
    -- reindex and bound the chain sum
    have hsum : ∑ k ∈ Finset.Icc m n, Real.exp (-(xi * Qp - θ) * k * Real.log 2) *
          Real.exp (xi * S k ω x z) ≤
        Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) *
          (1 / (1 - r)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      calc ∑ j ∈ Finset.range (n + 1 - m), Real.exp (-(xi * Qp - θ) * ((m + j : ℕ) : ℝ) *
            Real.log 2) * Real.exp (xi * S (m + j) ω x z)
          ≤ ∑ j ∈ Finset.range (n + 1 - m),
              Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) *
                r ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjn : j ≤ n - m := by have := Finset.mem_range.mp hj; omega
            have hS := tame_tube_bound (m := m) (j := j) (L := L) hu ha₀m (hxk j hjn)
              (hHz j) hHm' (htubeω (m + j) (by omega) (by omega))
            exact tame_term_bound (L := L) hxi.le hS
        _ = Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) *
              ∑ j ∈ Finset.range (n + 1 - m), r ^ j := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (geom_partial_le hr0.le hr1 _) (Real.exp_pos _).le
    have hK : Kθ ≤ Real.exp (eps1 * m / 2) := by
      rw [← Real.exp_log hKθ0]
      apply Real.exp_le_exp.mpr
      have h1 := Nat.le_ceil (2 * |Real.log Kθ| / eps1)
      have h2 : 2 * |Real.log Kθ| / eps1 ≤ m := h1.trans (by exact_mod_cast hm4)
      have h3 := (div_le_iff₀ heps1).mp h2
      have := le_abs_self (Real.log Kθ)
      linarith
    have hexpo : -(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u ≤
        -(xi * Qp * L) * m + eps1 * m / 2 + xi * u := by
      have hbe : b ≤ eps1 / 6 := min_le_left _ _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e1 : θ * m * L = b * m := by rw [← hθL]; ring
      have e2 : xi * γ * m = b * m := by rw [hxγ]
      have e3 : 2 * xi * a₀ * m = eps1 / 6 * m := by rw [hxa]
      nlinarith
    calc Dn n ω x z
        ≤ Bn etaP n * Cθ * ∑ k ∈ Finset.Icc m n,
            Real.exp (-(xi * Qp - θ) * k * Real.log 2) * Real.exp (xi * S k ω x z) := hchainω
      _ ≤ Bn etaP n * Cθ *
            (Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) *
              (1 / (1 - r))) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (hBn _ _) hCθ.le)
      _ = Bn etaP n * Kθ *
            Real.exp (-(xi * Qp - θ) * m * L + 2 * xi * a₀ * m + xi * γ * m + xi * u) := by
          rw [hKθ]; ring
      _ ≤ Bn etaP n * Real.exp (eps1 * m / 2) *
            Real.exp (-(xi * Qp * L) * m + eps1 * m / 2 + xi * u) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hK (hBn _ _))
            (Real.exp_le_exp.mpr hexpo) (Real.exp_pos _).le
          exact mul_nonneg (hBn _ _) (Real.exp_pos _).le
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

end PositiveQMetric

#print axioms PositiveQMetric.tame_points_attach_deterministic_center
