import ThickPoints.LbDefs
import HigherDimLQGMetric.DGZ.CompareDisc
import HigherDimLQGMetric.DGZ.Functionals

/-! # L2a: a good geometry around a compact connected set -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ

namespace ThickPoints.Lb

variable {d : ℕ}

theorem dist_le_of_coord {x y : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i - y i| ≤ r) : dist x y ≤ (d + 1) * r := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * r ^ 2 := by simp
    _ ≤ ((d + 1) * r) ^ 2 := by nlinarith [sq_nonneg r, (Nat.cast_nonneg d : (0 : ℝ) ≤ d), mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (sq_nonneg r), mul_nonneg (mul_self_nonneg (d : ℝ)) (sq_nonneg r)]

/-- A compact connected set in an open set `U` lies in the core of a good geometry inside `U`. -/
theorem exists_geometry {U Γ : Set (Space d)} (hU : IsOpen U) (hΓ : IsCompact Γ) (hc : IsConnected Γ) (hΓU : Γ ⊆ U) :
    ∃ G : Geometry d, Γ ⊆ G.core ∧ G.dom ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hΓ.exists_thickening_subset_open hU hΓU
  have hd : (0 : ℝ) < d + 1 := by positivity
  obtain ⟨ρ, hρ, hρ1, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (d + 1) * (4 * ρ) < δ := by
    refine ⟨min (1 / 2) (δ / (8 * (d + 1))), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc (d + 1) * (4 * min (1 / 2) (δ / (8 * (d + 1)))) ≤ (d + 1) * (4 * (δ / (8 * (d + 1)))) := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp; norm_num
      _ < δ := half_lt_self hδ
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have mem_o : ∀ (c : Space d) {r : ℝ}, 0 < r → c ∈ obox c r := fun c r hr i => by simpa using hr
  have mem_c : ∀ (c : Space d) {r : ℝ}, 0 ≤ r → c ∈ cbox c r := fun c r hr i => by simpa using hr
  obtain ⟨F, hFΓ, hF⟩ := hΓ.elim_nhds_subcover (fun c => obox c ρ) fun c _ => (HigherDimLFPP.DGZ.isOpen_obox c ρ).mem_nhds (mem_o c hρ)
  set core : Set (Space d) := ⋃ c ∈ F, cbox c ρ with hcore
  have hΓc : Γ ⊆ core := fun z hz => by
    obtain ⟨c, hcF, h⟩ := mem_iUnion₂.1 (hF hz)
    exact mem_iUnion₂.2 ⟨c, hcF, fun i => (h i).le⟩
  have hcc : IsConnected core := by
    refine ⟨⟨x₀, hΓc hx₀⟩, isPreconnected_of_forall x₀ fun z hz => ?_⟩
    obtain ⟨c, hcF, h⟩ := mem_iUnion₂.1 hz
    exact ⟨Γ ∪ cbox c ρ, union_subset hΓc fun w hw => mem_iUnion₂.2 ⟨c, hcF, hw⟩, .inl hx₀, .inr h,
      hc.isPreconnected.union c (hFΓ c hcF) (mem_c c hρ.le) (cmp_convex_cbox c ρ).isPreconnected⟩
  set dom : Set (Space d) := ⋃ c ∈ core, obox c (3 * ρ) with hdom
  have h3 : 0 < 3 * ρ := by positivity
  have hcd : core ⊆ dom := fun z hz => mem_iUnion₂.2 ⟨z, hz, mem_o z h3⟩
  have hnear : ∀ z ∈ dom, ∃ c ∈ F, ∀ i, |z i - c i| ≤ 4 * ρ := fun z hz => by
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 hz
    obtain ⟨c, hcF, h'⟩ := mem_iUnion₂.1 hw
    refine ⟨c, hcF, fun i => ?_⟩
    have h1 : |z i - w i| < 3 * ρ := h i
    have h2 : |w i - c i| ≤ ρ := h' i
    linarith [abs_sub_le (z i) (w i) (c i)]
  refine ⟨{ core := core, dom := dom, rad := ρ
            isOpen_dom := isOpen_biUnion fun c _ => HigherDimLFPP.DGZ.isOpen_obox c _
            isBounded_dom := ?_
            isConnected_dom := ⟨⟨x₀, hcd (hΓc hx₀)⟩, isPreconnected_of_forall x₀ fun z hz => ?_⟩
            core_eq := ?_
            isConnected_core := hcc
            core_subset := hcd
            rad_pos := hρ
            rad_lt_one := hρ1
            dist_core := fun x hx y hy => ?_ }, hΓc, fun z hz => ?_⟩
  · refine ((Bornology.isBounded_biUnion_finset F).2 fun c _ => (NonposCharge.isCompact_cbox c (4 * ρ)).isBounded).subset fun z hz => ?_
    obtain ⟨c, hcF, h⟩ := hnear z hz
    exact mem_iUnion₂.2 ⟨c, hcF, h⟩
  · obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 hz
    exact ⟨core ∪ obox w (3 * ρ), union_subset hcd fun v hv => mem_iUnion₂.2 ⟨w, hw, hv⟩, .inl (hΓc hx₀), .inr h,
      hcc.isPreconnected.union w hw (mem_o w h3) (HigherDimLFPP.DGZ.convex_obox w _).isPreconnected⟩
  · classical
    refine ⟨F.image fun c => (c, ρ), fun c hc => ?_, ?_⟩
    · obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hc
      exact hρ
    · rw [hcore]; ext z; simp
  · by_contra! hcon
    exact hy (mem_iUnion₂.2 ⟨x, hx, fun i => by rw [abs_sub_comm]; linarith [hcon i]⟩)
  · obtain ⟨c, hcF, h⟩ := hnear z hz
    exact hδU (Metric.mem_thickening_iff.2 ⟨c, hFΓ c hcF, (dist_le_of_coord (by positivity) h).trans_lt hρδ⟩)

/-- L2a in every dimension (also `d = 0`). -/
theorem exists_geometry_two {U : Set (Space d)} (hU : IsOpen U) (hc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ G : Geometry d, x ∈ G.core ∧ y ∈ G.core ∧ G.dom ⊆ U := by
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 hc).joinedIn x hx y hy
  obtain ⟨G, h1, h2⟩ := exists_geometry hU (isCompact_range γ.continuous) (isConnected_range γ.continuous) (range_subset_iff.2 hγ)
  exact ⟨G, h1 ⟨0, γ.source⟩, h1 ⟨1, γ.target⟩, h2⟩

/-- **L2a.** -/
theorem main_L2a : StL2a := fun _ _ hU hc _ hx _ hy => exists_geometry_two hU hc hx hy

end ThickPoints.Lb
