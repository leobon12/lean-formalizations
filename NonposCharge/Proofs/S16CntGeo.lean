import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import NonposCharge.Proofs.S04LawCube
import NonposCharge.Proofs.S08OccSur
import NonposCharge.Proofs.S09StaMark
import NonposCharge.Proofs.S10SysC

/-!
# The geometry of Proposition 16.23 (`prop:continua`)

Two continua in a connected open set `U` are in the core of a geometry whose domain is the interior of a polycube in `U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Cnt

variable {d : ℕ}

/-- Two compact connected sets in a connected open set `U` are in one such set. -/
theorem exists_join {U K₁ K₂ : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (h₁ : IsCompact K₁) (h₁' : IsConnected K₁) (h₂ : IsCompact K₂)
    (h₂' : IsConnected K₂) (hK₁ : K₁ ⊆ U) (hK₂ : K₂ ⊆ U) : ∃ C : Set (Space d), IsCompact C ∧ IsConnected C ∧ C ⊆ U ∧ K₁ ⊆ C ∧ K₂ ⊆ C := by
  obtain ⟨x, hx⟩ := h₁'.nonempty
  obtain ⟨y, hy⟩ := h₂'.nonempty
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 hUc).joinedIn x (hK₁ hx) y (hK₂ hy)
  refine ⟨K₁ ∪ (range γ ∪ K₂), h₁.union ((isCompact_range γ.continuous).union h₂), ?_, union_subset hK₁ (union_subset (range_subset_iff.2 hγ) hK₂),
    subset_union_left, subset_union_right.trans subset_union_right⟩
  exact h₁'.union ⟨x, hx, Or.inl ⟨0, γ.source⟩⟩ ((isConnected_range γ.continuous).union ⟨y, ⟨1, γ.target⟩, hy⟩ h₂')

/-- A compact connected set in a bounded connected open set `O` is in the core of a geometry with domain `O`. -/
theorem exists_geometry {C O : Set (Space d)} (hC : IsCompact C) (hCc : IsConnected C) (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hOc : IsConnected O)
    (hCO : C ⊆ O) : ∃ G : Geometry d, G.dom = O ∧ C ⊆ G.core := by
  classical
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO hCO
  -- a uniform radius
  obtain ⟨ρ, hρ, hρ1, hbox⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ C, cbox x (3 * ρ) ⊆ O := by
    refine ⟨min (1 / 2) (δ / (6 * (√d + 1))), lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), fun x hx y hy => ?_⟩
    refine hδO (Metric.mem_thickening_iff.2 ⟨x, hx, ?_⟩)
    set ρ := min (1 / 2) (δ / (6 * (√d + 1)))
    have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
    have h1 : ρ * (6 * (√d + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : dist y x ≤ √d * (3 * ρ) := by
      rw [EuclideanSpace.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ i, dist (y i) (x i) ^ 2 ≤ ∑ _i : Fin d, (3 * ρ) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow (√d) (3 * ρ), Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith [Real.sqrt_nonneg (d : ℝ), mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hρ.le]
  -- finitely many cubes
  obtain ⟨T, hTC, hT⟩ := hC.elim_nhds_subcover (fun x => cbox x ρ) fun x _ => by
    refine mem_of_superset ((HigherDimLFPP.DGZ.isOpen_obox x ρ).mem_nhds fun i => by simpa using hρ) (HigherDimLFPP.DGZ.obox_subset_cbox _ _)
  have hself : ∀ x : Space d, x ∈ cbox x ρ := fun x i => by simpa using hρ.le
  have hsub : (⋃ x ∈ T, cbox x ρ) ⊆ O := iUnion₂_subset fun x hx y hy => hbox x (hTC x hx) fun i => (hy i).trans (by linarith)
  refine ⟨⟨⋃ x ∈ T, cbox x ρ, O, ρ, hO, hOb, hOc, ⟨T.image fun x => (x, ρ), ?_, ?_⟩, ?_, hsub, hρ, hρ1, ?_⟩, rfl, hT⟩
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact hρ
  · simp
  · have h := Occ.isConnected_star hCc T (A := fun x => cbox x ρ) (fun x _ => (Sys.isConnected_cbox x hρ.le).isPreconnected)
      fun x hx => ⟨x, hTC x hx, hself x⟩
    rwa [union_eq_self_of_subset_left hT] at h
  · intro x hx y hy
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    by_contra hcon
    push Not at hcon
    refine hy (hbox c (hTC c hc) fun i => ?_)
    have h1 := hcon i
    rw [abs_sub_comm] at h1
    calc |y i - c i| ≤ |y i - x i| + |x i - c i| := abs_sub_le _ _ _
      _ ≤ 3 * ρ := by linarith [hxc i]

/-- **The geometry**: a polycube `F` in `U` and a geometry with domain `int F`, whose core contains both continua. -/
theorem exists_poly_geometry {U K₁ K₂ : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (h₁ : IsContinuum K₁) (h₂ : IsContinuum K₂)
    (hK₁ : K₁ ⊆ U) (hK₂ : K₂ ⊆ U) :
    ∃ (F : Polycube d) (G : Geometry d), (F : Set (Space d)) ⊆ U ∧ G.dom ⊆ (F : Set (Space d)) ∧ K₁ ⊆ G.core ∧ K₂ ⊆ G.core := by
  obtain ⟨C, hC, hCc, hCU, h1, h2⟩ := exists_join hU hUc h₁.compact h₁.connected h₂.compact h₂.connected hK₁ hK₂
  obtain ⟨F, hCF, hFU, -⟩ := exists_polycube hC hCc hU hCU
  obtain ⟨G, hG, hGC⟩ := exists_geometry hC hCc isOpen_interior ((isCompact_polycube F).isBounded.subset interior_subset) F.2.2 hCF
  exact ⟨F, G, hFU, hG ▸ interior_subset, h1.trans hGC, h2.trans hGC⟩

end NonposCharge.Proofs.S16Cnt
