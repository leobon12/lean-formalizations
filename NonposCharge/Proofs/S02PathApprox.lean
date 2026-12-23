import HigherDimLFPP.Paths.Measurable

/-!
# Polygonal approximation near a path (for Lemma 2.21, `lem:polygonal`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open HigherDimLFPP

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- **Polygonal approximation near a path**: a variant of `HigherDimLFPP.exists_polygonPath_le` (whose proof is copied). The interior vertices
lie in a set `S` which is dense near the path only, and all edges are in the closed `r`-neighbourhood of the path. -/
theorem exists_polygonPath_near {S : Set (Rd d)} {ζ : ℝ} {φ : Rd d → ℝ} (hφ : Continuous φ) {γ : ℝ → Rd d} {x y : Rd d}
    (hγ : IsPcwC1Path γ x y) (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure S) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (p : ℕ → Rd d), 0 < N ∧ p 0 = x ∧ p N = y ∧ (∀ i, 0 < i → i < N → p i ∈ S) ∧
      (∀ i < N, ∀ u ∈ Icc (0 : ℝ) 1, segPath (p i) (p (i + 1)) u ∈ Metric.cthickening r (γ '' Icc 0 1)) ∧
      lfppLength ζ φ (polygonPath p N) ≤ lfppLength ζ φ γ + η := by
  classical
  -- the compact trace of `γ` and a compact neighbourhood
  set K := γ '' Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  set K' := Metric.cthickening r K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  have hγK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun t ht => ⟨t, ht, rfl⟩
  -- the weight and its bound on `K'`
  set w : Rd d → ℝ := fun z => Real.exp (ζ * φ z) with hwdef
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hφ)
  obtain ⟨W, hW⟩ := hK'.exists_bound_of_continuousOn hw.continuousOn
  have hWw : ∀ z ∈ K', w z ≤ W := fun z hz =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hW z hz)
  have hW0 : 0 ≤ W :=
    (Real.exp_pos _).le.trans (hWw (γ 0) (hKK' (hγK 0 ⟨le_rfl, zero_le_one⟩)))
  -- the constants
  set ℓ := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ with hℓdef
  have hℓ : 0 ≤ ℓ := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  set ϖ := η / (4 * (ℓ + 1)) with hϖdef
  have hϖ : 0 < ϖ := by positivity
  obtain ⟨ρ, hρ, hwρ⟩ := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous hw.continuousOn) ϖ hϖ
  set ρ₁ := min ρ r with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hρ hr
  have hρ₁ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁r : ρ₁ ≤ r := min_le_right _ _
  obtain ⟨δ, hδ, hγδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn) (ρ₁ / 4) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := n + 1 with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  have hNinv : 1 / (N : ℝ) < δ := by
    have : ((n : ℝ) + 1) = (N : ℝ) := by push_cast [hNdef]; ring
    rwa [this] at hn
  set δ' := min (ρ₁ / 8) (η / (4 * N * (W + ϖ + 1))) with hδ'def
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'ρ : δ' ≤ ρ₁ / 8 := min_le_left _ _
  have hδ'η : δ' ≤ η / (4 * N * (W + ϖ + 1)) := min_le_right _ _
  -- the mesh and the vertices
  set t : ℕ → ℝ := fun i => (i : ℝ) / N with htdef
  have ht0 : t 0 = 0 := by simp [htdef]
  have htN : t N = 1 := by simp only [htdef]; exact div_self hNpos.ne'
  have ht_mem : ∀ i ≤ N, t i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact_mod_cast hi
  have ht_succ : ∀ i, t (i + 1) - t i = 1 / N := by
    intro i; simp only [htdef]; push_cast; ring
  have ht_le : ∀ i, t i ≤ t (i + 1) := fun i => by
    have := ht_succ i; have : (0 : ℝ) < 1 / N := by positivity
    linarith
  have hpt : ∀ i : ℕ, ∃ s, i ≤ N → s ∈ S ∧ dist (γ (t i)) s < δ' := fun i => by
    by_cases hi : i ≤ N
    · obtain ⟨s, h1, h2⟩ := Metric.mem_closure_iff.1 (hS (t i) (ht_mem i hi)) δ' hδ'
      exact ⟨s, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose s hs using hpt
  set p : ℕ → Rd d := fun i => if i = 0 then x else if i < N then s i else y with hpdef
  have hp0 : p 0 = x := by simp [hpdef]
  have hpN : p N = y := by
    simp only [hpdef]; rw [ite_eq_right (by omega : N ≠ 0), ite_eq_right (lt_irrefl N)]
  have hpS : ∀ i, 0 < i → i < N → p i ∈ S := by
    intro i hi hiN
    simp only [hpdef]; rw [ite_eq_right (by omega : i ≠ 0), ite_eq_left hiN]; exact (hs i hiN.le).1
  -- (P1) the vertices are close to the path
  have hP1 : ∀ i ≤ N, ‖p i - γ (t i)‖ ≤ δ' := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hp0, ht0, hγ.source, sub_self, norm_zero]; exact hδ'.le
    rcases hi.lt_or_eq with hiN | rfl
    · have hpi : p i = s i := by
        simp only [hpdef]; rw [ite_eq_right (by omega : i ≠ 0), ite_eq_left hiN]
      rw [hpi, ← dist_eq_norm, dist_comm]; exact (hs i hi).2.le
    · rw [hpN, htN, hγ.target, sub_self, norm_zero]; exact hδ'.le
  -- (P2) the path stays close to its value at the left end of each piece
  have hP2 : ∀ i < N, ∀ u ∈ Icc (t i) (t (i + 1)), dist (γ u) (γ (t i)) < ρ₁ / 4 := by
    intro i hi u hu
    have hti := ht_mem i hi.le
    have hti' := ht_mem (i + 1) hi
    refine hγδ u ⟨hti.1.trans hu.1, hu.2.trans hti'.2⟩ (t i) hti ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have := ht_succ i
    linarith [hu.2]
  -- (P4) the edges stay close to the path
  have hP4 : ∀ i < N, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (segPath (p i) (p (i + 1)) u) (γ (t i)) < ρ₁ := by
    intro i hi u hu
    have h1 := hP1 i hi.le
    have h2 := hP1 (i + 1) hi
    have h3 := hP2 i hi (t (i + 1)) ⟨ht_le i, le_rfl⟩
    rw [dist_eq_norm] at h3 ⊢
    have hseg := norm_segPath_sub (p i) (p (i + 1)) hu
    have hedge : ‖p (i + 1) - p i‖ ≤ ‖p (i + 1) - γ (t (i + 1))‖ +
        ‖γ (t (i + 1)) - γ (t i)‖ + ‖γ (t i) - p i‖ := by
      have e : p (i + 1) - p i = (p (i + 1) - γ (t (i + 1))) + (γ (t (i + 1)) - γ (t i)) +
          (γ (t i) - p i) := by abel
      rw [e]; exact norm_add₃_le
    have h1' : ‖γ (t i) - p i‖ ≤ δ' := by rw [norm_sub_rev]; exact h1
    have e2 : segPath (p i) (p (i + 1)) u - γ (t i) =
        (segPath (p i) (p (i + 1)) u - p i) + (p i - γ (t i)) := by abel
    calc ‖segPath (p i) (p (i + 1)) u - γ (t i)‖
        ≤ ‖segPath (p i) (p (i + 1)) u - p i‖ + ‖p i - γ (t i)‖ := by
          rw [e2]; exact norm_add_le _ _
      _ < ρ₁ := by linarith
  -- per-edge estimate
  have hedge : ∀ i ∈ Finset.range N, lfppLength ζ φ (segPath (p i) (p (i + 1))) ≤
      (∫ u in t i..t (i + 1), lfppIntegrand ζ φ γ u) +
        2 * ϖ * (∫ u in t i..t (i + 1), ‖deriv γ u‖) + 2 * δ' * (W + ϖ) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hti := ht_mem i hiN.le
    have hti' := ht_mem (i + 1) hiN
    have hγti : γ (t i) ∈ K' := hKK' (hγK _ hti)
    have hw_le : w (γ (t i)) ≤ W := hWw _ hγti
    refine (lfppLength_segPath_le_piece hφ hγ hti.1 (ht_le i) hti'.2 (hP1 i hiN.le)
      (hP1 (i + 1) hiN) (ϖ := ϖ) ?_ ?_).trans ?_
    · intro u hu
      have hd := hP4 i hiN u hu
      have hz : segPath (p i) (p (i + 1)) u ∈ K' :=
        Metric.mem_cthickening_of_dist_le _ (γ (t i)) r K (hγK _ hti) (hd.le.trans hρ₁r)
      have := hwρ _ hz _ hγti (hd.trans_le hρ₁ρ)
      rw [Real.dist_eq] at this
      have := (le_abs_self _).trans this.le
      show w (segPath (p i) (p (i + 1)) u) ≤ w (γ (t i)) + ϖ
      linarith
    · intro u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hti.1.trans hu.1, hu.2.trans hti'.2⟩
      have hd := hP2 i hiN u hu
      have := hwρ _ (hKK' (hγK _ hu01)) _ hγti (hd.trans_le (by linarith))
      rw [Real.dist_eq] at this
      have := (neg_le_abs (w (γ u) - w (γ (t i)))).trans this.le
      show w (γ (t i)) - ϖ ≤ w (γ u)
      linarith
    · have : 2 * δ' * (w (γ (t i)) + ϖ) ≤ 2 * δ' * (W + ϖ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  -- summing the edges
  have hI := hγ.intervalIntegrable_lfppIntegrand hφ ζ
  have hD := hγ.intervalIntegrable_deriv.norm
  have hsum1 : ∑ i ∈ Finset.range N, ∫ u in t i..t (i + 1), lfppIntegrand ζ φ γ u =
      lfppLength ζ φ γ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
      intervalIntegrable_of_sub hI (ht_mem k hk.le).1 (ht_le k) (ht_mem (k + 1) hk).2,
      ht0, htN, lfppLength_eq_integral]
  have hsum2 : ∑ i ∈ Finset.range N, ∫ u in t i..t (i + 1), ‖deriv γ u‖ = ℓ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
      intervalIntegrable_of_sub hD (ht_mem k hk.le).1 (ht_le k) (ht_mem (k + 1) hk).2,
      ht0, htN]
  refine ⟨N, p, Nat.succ_pos n, hp0, hpN, hpS, ?_, ?_⟩
  · intro i hi u hu
    exact Metric.mem_cthickening_of_dist_le _ (γ (t i)) r K (hγK _ (ht_mem i hi.le))
      ((hP4 i hi u hu).le.trans hρ₁r)
  · rw [lfppLength_polygonPath hφ]
    have hstep := Finset.sum_le_sum hedge
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, ← Finset.mul_sum, hsum2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep
    have hA : 2 * ϖ * ℓ ≤ η / 2 := by
      have e : ϖ * (ℓ + 1) = η / 4 := by
        rw [hϖdef]; field_simp
      nlinarith
    have hB : (N : ℝ) * (2 * δ' * (W + ϖ)) ≤ η / 2 := by
      have e : δ' * (4 * N * (W + ϖ + 1)) ≤ η := by
        have hpos : 0 < 4 * (N : ℝ) * (W + ϖ + 1) := by positivity
        calc δ' * (4 * N * (W + ϖ + 1)) ≤ η / (4 * N * (W + ϖ + 1)) * (4 * N * (W + ϖ + 1)) :=
              mul_le_mul_of_nonneg_right hδ'η hpos.le
          _ = η := div_mul_cancel₀ η hpos.ne'
      nlinarith
    linarith

end NonposCharge.Proofs
