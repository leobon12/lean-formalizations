import PositiveQMetric.S15.Diagonal
import PositiveQMetric.S15.Inputs

/-!
# Essential enhanced closure, Proposition 13.11 (SV-15.7, SV-15.9)

Proposition 13.11, paper pp. 62–63, text lines 3330–3369.

* SV-15.7 (`diagonal_lfpp_pair_tendsto`): if each weak assignment pair
  `(D_j, E_j)` is the in-probability limit, on the same original space, of its
  own defining LFPP approximants (SV-15.6 / A.7), then deterministic cutoffs
  `(cutD j, cutE j)`, chosen late (`j ≤ cut j`) and separately for the two
  coordinates, give a diagonal LFPP pair sequence with the same limiting joint
  law, including every retained coordinate in the value space. The failure
  probabilities `1/(j+1)` are not summed (no Borel–Cantelli).
* SV-15.9 (`enhanced_closure_of_diagonal`): every property `Class` of laws
  enjoyed by all enhanced limits of such diagonal normalized LFPP sequences —
  the §12 construction's rational consistency (12.3), buffered recovery
  (12.8), simultaneous Weyl scaling (12.16), local conditional kernels (12.17)
  and field determination (13.10 via SV-15.1–SV-15.6) — is enjoyed by the
  enhanced limit of the original weak sequence. This is the paper's route
  ("the uniform estimates and original rational-consistency argument apply
  to diagonal LFPP", lines 3342–3347); no scalar uniqueness theorem (13.31)
  and no forward Lemma 13.21 is used. `Class` is a parameter, so the theorem
  applies to whatever predicate the §12 packets export.
* SV-15.9, profile clause (`profile_limit_bounds`): the retained raw profiles
  of the weak sequence, normalized at a fixed reference radius, have limits
  that are positive and finite at every retained radius and satisfy the
  inherited ratio bounds of (13.2) — no exact power law is asserted.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace PositiveQMetric.S15

/-- A late deterministic cutoff with prescribed error and failure budget. -/
theorem exists_late_approximation_cutoff {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] (μ : Measure Ω) {X : ℕ → Ω → T} {D : Ω → T}
    (h : TendstoInMeasure μ X atTop D) (N : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ n : ℕ, N ≤ n ∧ μ {ω | ε ≤ dist (X n ω) (D ω)} < ENNReal.ofReal η := by
  have ht := (tendstoInMeasure_iff_dist.mp h) ε hε
  obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))).exists
  exact ⟨n, hn1, hn2⟩

/-- SV-15.7: deterministic, late, separately chosen LFPP cutoffs for the two
coordinates of each weak pair; the diagonal pair sequence has the same weak
limit as the weak pairs, jointly with any retained coordinates included in
the value spaces `T`, `S`. -/
theorem diagonal_lfpp_pair_tendsto {Ω Ω' T S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [PseudoMetricSpace T] [PseudoMetricSpace S]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → ℕ → Ω → T) (Y : ℕ → ℕ → Ω → S) (D : ℕ → Ω → T) (E : ℕ → Ω → S)
    (hX : ∀ j, TendstoInMeasure μ (X j) atTop (D j))
    (hY : ∀ j, TendstoInMeasure μ (Y j) atTop (E j))
    (hXm : ∀ j n, AEMeasurable (X j n) μ) (hYm : ∀ j n, AEMeasurable (Y j n) μ)
    (Z : Ω' → T × S)
    (hweak : TendstoInDistribution (fun j ω => (D j ω, E j ω)) atTop Z (fun _ => μ) ν) :
    ∃ cutD cutE : ℕ → ℕ, (∀ j, j ≤ cutD j) ∧ (∀ j, j ≤ cutE j) ∧
      (∀ j, μ {ω | (1 : ℝ) / (j + 1) ≤
        dist (X j (cutD j) ω, Y j (cutE j) ω) (D j ω, E j ω)} ≤
          ENNReal.ofReal ((1 : ℝ) / (j + 1))) ∧
      TendstoInDistribution (fun j ω => (X j (cutD j) ω, Y j (cutE j) ω)) atTop Z
        (fun _ => μ) ν := by
  classical
  have hε (j : ℕ) : 0 < (1 : ℝ) / (j + 1) := by positivity
  have hη (j : ℕ) : 0 < (1 : ℝ) / (2 * (j + 1)) := by positivity
  choose n hnj hn using fun j =>
    exists_late_approximation_cutoff μ (hX j) j (hε j) (hη j)
  choose m hmj hm using fun j =>
    exists_late_approximation_cutoff μ (hY j) j (hε j) (hη j)
  have hbound : ∀ j, μ {ω | (1 : ℝ) / (j + 1) ≤
      dist (X j (n j) ω, Y j (m j) ω) (D j ω, E j ω)} ≤
        ENNReal.ofReal ((1 : ℝ) / (j + 1)) := by
    intro j
    have hsub : {ω | (1 : ℝ) / (j + 1) ≤
        dist (X j (n j) ω, Y j (m j) ω) (D j ω, E j ω)} ⊆
        {ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} ∪
        {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Prod.dist_eq] at hω
      rcases le_max_iff.mp hω with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc μ {ω | (1 : ℝ) / (j + 1) ≤
          dist (X j (n j) ω, Y j (m j) ω) (D j ω, E j ω)}
        ≤ μ ({ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} ∪
          {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)}) := measure_mono hsub
      _ ≤ μ {ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} +
          μ {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)} := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((1 : ℝ) / (2 * (j + 1))) +
          ENNReal.ofReal ((1 : ℝ) / (2 * (j + 1))) := add_le_add (hn j).le (hm j).le
      _ = ENNReal.ofReal ((1 : ℝ) / (j + 1)) := by
        rw [← ENNReal.ofReal_add (hη j).le (hη j).le]
        congr 1
        field_simp
        ring
  refine ⟨n, m, hnj, hmj, hbound, ?_⟩
  have herr := diagonal_error_in_probability μ
    (fun j ω => (X j (n j) ω, Y j (m j) ω)) (fun j ω => (D j ω, E j ω)) hbound
  apply weak_limit_of_error_in_probability μ ν (fun j ω => (D j ω, E j ω)) _ Z hweak
    (fun j => (hXm j (n j)).prodMk (hYm j (m j)))
  simpa only [dist_comm] using herr

/-- SV-15.9: essential enhanced closure. A property of limit laws shared by
all enhanced limits of late diagonal LFPP pair sequences is inherited by the
enhanced limit of the original weak pairs. -/
theorem enhanced_closure_of_diagonal {Ω Ω' T S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [PseudoMetricSpace T] [PseudoMetricSpace S]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → ℕ → Ω → T) (Y : ℕ → ℕ → Ω → S) (D : ℕ → Ω → T) (E : ℕ → Ω → S)
    (hX : ∀ j, TendstoInMeasure μ (X j) atTop (D j))
    (hY : ∀ j, TendstoInMeasure μ (Y j) atTop (E j))
    (hXm : ∀ j n, AEMeasurable (X j n) μ) (hYm : ∀ j n, AEMeasurable (Y j n) μ)
    (Z : Ω' → T × S)
    (hweak : TendstoInDistribution (fun j ω => (D j ω, E j ω)) atTop Z (fun _ => μ) ν)
    (Class : Measure (T × S) → Prop)
    (hclass : ∀ cutD cutE : ℕ → ℕ, (∀ j, j ≤ cutD j) → (∀ j, j ≤ cutE j) →
      TendstoInDistribution (fun j ω => (X j (cutD j) ω, Y j (cutE j) ω)) atTop Z
        (fun _ => μ) ν → Class (ν.map Z)) :
    Class (ν.map Z) := by
  obtain ⟨cutD, cutE, hD, hE, -, hlim⟩ :=
    diagonal_lfpp_pair_tendsto μ ν X Y D E hX hY hXm hYm Z hweak
  exact hclass cutD cutE hD hE hlim

/-- SV-15.9, profile clause: with the reference normalization `c j r₀ = 1`
retained, uniform (13.2) ratio bounds of the weak sequence's raw profiles
pass to their limits at the retained radii; these limits are positive and
finite (zero or infinite limits are excluded) and satisfy the same bounds. -/
theorem profile_limit_bounds {c : ℕ → ℝ → ℝ} {climit : ℝ → ℝ} {Rset : Set ℝ}
    {ξ Q r₀ : ℝ} (hr₀ : r₀ ∈ Rset) (hpos : ∀ r ∈ Rset, 0 < r)
    (hnorm : ∀ j, c j r₀ = 1) (hcpos : ∀ j, ∀ r ∈ Rset, 0 < c j r)
    (hratio : ∀ η > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ j, ∀ r ∈ Rset, ∀ R ∈ Rset, r ≤ R →
      C⁻¹ * (r / R) ^ (ξ * Q + η) ≤ c j r / c j R ∧
        c j r / c j R ≤ C * (r / R) ^ (ξ * Q - η))
    (hlim : ∀ r ∈ Rset, Tendsto (fun j => c j r) atTop (𝓝 (climit r))) :
    (∀ r ∈ Rset, 0 < climit r) ∧
    ∀ η > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Rset, ∀ R ∈ Rset, r ≤ R →
      C⁻¹ * (r / R) ^ (ξ * Q + η) ≤ climit r / climit R ∧
        climit r / climit R ≤ C * (r / R) ^ (ξ * Q - η) := by
  obtain ⟨C1, hC1, hb1⟩ := hratio 1 one_pos
  have hC1pos : 0 < C1 := lt_of_lt_of_le one_pos hC1
  have hclim : ∀ r ∈ Rset, 0 < climit r := by
    intro r hr
    rcases le_total r r₀ with hle | hle
    · -- c j r = c j r / c j r₀ ≥ C1⁻¹ (r/r₀)^(ξQ+1)
      have hlow : ∀ j, C1⁻¹ * (r / r₀) ^ (ξ * Q + 1) ≤ c j r := fun j => by
        simpa only [hnorm j, div_one] using (hb1 j r hr r₀ hr₀ hle).1
      have hl := ge_of_tendsto' (hlim r hr) hlow
      have hp : 0 < C1⁻¹ * (r / r₀) ^ (ξ * Q + 1) :=
        mul_pos (inv_pos.mpr hC1pos)
          (Real.rpow_pos_of_pos (div_pos (hpos r hr) (hpos r₀ hr₀)) _)
      exact lt_of_lt_of_le hp hl
    · -- c j r₀ / c j r = 1 / c j r ≤ C1 (r₀/r)^(ξQ-1), so c j r ≥ (C1 (r₀/r)^..)⁻¹
      have hup : ∀ j, (C1 * (r₀ / r) ^ (ξ * Q - 1))⁻¹ ≤ c j r := fun j => by
        have h := (hb1 j r₀ hr₀ r hr hle).2
        rw [hnorm j] at h
        have hcj := hcpos j r hr
        have hq : 0 < C1 * (r₀ / r) ^ (ξ * Q - 1) :=
          mul_pos hC1pos (Real.rpow_pos_of_pos (div_pos (hpos r₀ hr₀) (hpos r hr)) _)
        rw [inv_le_comm₀ hq hcj]
        simpa only [one_div] using h
      have hl := ge_of_tendsto' (hlim r hr) hup
      have hp : 0 < (C1 * (r₀ / r) ^ (ξ * Q - 1))⁻¹ :=
        inv_pos.mpr (mul_pos hC1pos
          (Real.rpow_pos_of_pos (div_pos (hpos r₀ hr₀) (hpos r hr)) _))
      exact lt_of_lt_of_le hp hl
  refine ⟨hclim, fun η hη => ?_⟩
  obtain ⟨C, hC, hb⟩ := hratio η hη
  refine ⟨C, hC, fun r hr R hR hrR => ?_⟩
  have hdiv : Tendsto (fun j => c j r / c j R) atTop (𝓝 (climit r / climit R)) :=
    (hlim r hr).div (hlim R hR) (hclim R hR).ne'
  exact ⟨ge_of_tendsto' hdiv fun j => (hb j r hr R hR hrR).1,
    le_of_tendsto' hdiv fun j => (hb j r hr R hR hrR).2⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.diagonal_lfpp_pair_tendsto
#print axioms PositiveQMetric.S15.enhanced_closure_of_diagonal
#print axioms PositiveQMetric.S15.profile_limit_bounds
