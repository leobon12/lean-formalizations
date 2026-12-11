import PositiveQMetric.S20.B2_Surgery
import PositiveQMetric.S16.TreeRoutes

/-!
# SV-20.10: the subdivided protected tree and (13.35)

Paper p. 92, text lines 4827–4844. "On the preceding event, for every nonempty connected open
`U`, finite set of nonsingular ports in `U`, and `δ > 0`, there is a compact embedded finite
`E`-rectifiable tree through the ports, with strict marks, such that every route containing
no full protected middle has length `< 2δ/5`, hence endpoint distance `E^U < δ`."

The proof has two paragraphs. The first connects the ports inside `U` by a finite tree whose
edges are made of canonical geodesic pieces (`S20PortCaterpillar`: the tree in caterpillar
form, ports as leaves, geodesic-dense spine, short pendants). The second (`exists_marked`,
`B2_Surgery`) inserts the protected replacements of SV-20.9 densely along the spine; the result
is turned into the `S20MarkedTree` consumed by SV-20.20 (`exists_markedTree`, `B2_MarkedTree`).
`s20_exists_protected_tree` composes the second paragraph with the interface; the ports, the
compactness of the tree, the finite route budget `L_T` of `S20BracketData.hroutes` and every
tree-side hypothesis of `s20_exists_fixed_choices` are part of the output.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The first paragraph of SV-20.10: a finite tree through the ports, inside `U`, in
caterpillar form, whose spine is geodesic-dense and whose pendants are shorter than `g`. -/
structure S20PortCaterpillar {d : ℕ} (E : ExtMetric (Space d)) (U : Set (Space d))
    (ports : Finset (Space d)) (g : ℝ) where
  ι : Type
  fin : Fintype ι
  dec : DecidableEq ι
  C : S20Caterpillar E ι
  hTU : C.T ⊆ U
  hports : ∀ x ∈ ports, x ∈ C.T
  hshort : ∀ j, C.μ j (C.ℓ j) < g
  hgeo : ∀ a b, 0 ≤ a → a < b → b ≤ C.L →
    ∃ c e, a ≤ c ∧ e ≤ b ∧ S20GeodesicPiece E C.γ c e
  /-- with at least one port the spine is nondegenerate -/
  hLpos : ports.Nonempty → 0 < C.L

namespace S20Caterpillar

variable {X : Type*} [MetricSpace X] {E : ExtMetric X} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (C : S20Caterpillar E ι)

/-- The tree distance is bounded on the tree by the spine length plus two pendant bounds. -/
theorem dT_le_budget {g : ℝ} (hg : 0 < g) (hshort : ∀ j, C.μ j (C.ℓ j) < g) {x y : X}
    (hx : x ∈ C.T) (hy : y ∈ C.T) : C.dT x y ≤ (C.Λ C.L - C.Λ 0) + 2 * g := by
  have hle := s20dZ_le_split C.A (C.tc x) (C.tc y)
  have h1 := C.hgt_lt hg hshort hx
  have h2 := C.hgt_lt hg hshort hy
  obtain ⟨bx, hbx, hbxe, -⟩ := C.exists_spinePar hx
  obtain ⟨by', hby, hbye, -⟩ := C.exists_spinePar hy
  rw [hbxe, hbye] at hle
  have h0L : (0 : ℝ) ∈ Icc 0 C.L := ⟨le_rfl, C.hL⟩
  have hLL : C.L ∈ Icc 0 C.L := ⟨C.hL, le_rfl⟩
  have a1 := C.hΛm h0L hbx hbx.1
  have a2 := C.hΛm hbx hLL hbx.2
  have a3 := C.hΛm h0L hby hby.1
  have a4 := C.hΛm hby hLL hby.2
  have : |C.Λ bx - C.Λ by'| ≤ C.Λ C.L - C.Λ 0 := by
    rw [abs_le]
    constructor <;> linarith
  simp only [dT]
  linarith

/-- The finite route budget `L_T` (`S20BracketData.hroutes`). -/
theorem carrierRoutes {g : ℝ} (hg : 0 < g) (hshort : ∀ j, C.μ j (C.ℓ j) < g) :
    S16CarrierRoutes E C.T (ENNReal.ofReal ((C.Λ C.L - C.Λ 0) + 2 * g)) := by
  intro x hx y hy
  obtain ⟨Q, hQT, hQl⟩ := C.routes hx hy
  exact ⟨Q, hQT, hQl.trans (ENNReal.ofReal_le_ofReal (C.dT_le_budget hg hshort hx hy))⟩

end S20Caterpillar

/-- **SV-20.10.** On a sample where SV-20.9's conclusion holds and `E` is lower
semicontinuous, a port caterpillar in an open `U` becomes a protected tree `T ⊆ U` through the
ports, compact, with a finite route budget; for every region `V ⊇ T` (in particular the path
buffer of SV-20.20) it is an `S20MarkedTree` for `E^V` with tree budget `δtree ≥ 3g` ((13.35):
`E^V < δtree` on unmarked routes) and every tree-side hypothesis of `s20_exists_fixed_choices`. -/
theorem s20_exists_protected_tree {d : ℕ} {E D : ExtMetric (Space d)} {c₀ g δtree : ℝ}
    (hrep : S20SmallReplacements E D c₀)
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p))
    {U : Set (Space d)} (hU : IsOpen U) {ports : Finset (Space d)}
    (P : S20PortCaterpillar E U ports g) (hg : 0 < g) (hδ : 3 * g ≤ δtree) :
    ∃ T : Set (Space d),
      (∀ x ∈ ports, x ∈ T) ∧ IsCompact T ∧ T ⊆ U ∧
      (∃ LT : ℝ, S16CarrierRoutes E T (ENNReal.ofReal LT)) ∧
      (ports.Nonempty → ∀ x ∈ T, E.Nonsingular x) ∧
      ∀ V : Set (Space d), T ⊆ V → ∃ MT : S20MarkedTree E D V T c₀ δtree,
      (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
      (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
      (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
      (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
      (∀ i, MT.Lu i ∪ MT.Ru i = T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = T) := by
  classical
  letI := P.fin
  letI := P.dec
  set C := P.C
  -- spine parameters of the ports lying on the spine are kept
  set keep : Finset ℝ := ports.image (fun x =>
    if h : ∃ a ∈ Icc 0 C.L, C.γ a = x then h.choose else 0) with hkeep
  obtain ⟨n, M, hMU, hL, hℓ, hψ, hτ, hμ, hkept⟩ :=
    C.exists_marked (D := D) (c₀ := c₀) hg P.hshort hrep P.hgeo hU P.hTU keep
  have hshortM : ∀ j, M.μ j (M.ℓ j) < g := M.hshort
  refine ⟨M.T, ?_, M.isCompact_T, hMU, ⟨_, M.carrierRoutes hg hshortM⟩,
    fun hne x hx => M.nonsingular_of_L_pos (by rw [hL]; exact P.hLpos hne) hx, fun V hV => ?_⟩
  swap
  · obtain ⟨MT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
      M.exists_markedTree hElsc hV hδ
    exact ⟨MT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  intro x hx
  rcases C.mem_T_cases (P.hports x hx) with ⟨a, ha, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · have hex : ∃ b ∈ Icc 0 C.L, C.γ b = C.γ a := ⟨a, ha, rfl⟩
    have hmem : hex.choose ∈ keep := Finset.mem_image.mpr ⟨C.γ a, hx, by rw [dif_pos hex]⟩
    have hb := hex.choose_spec
    refine Or.inl ⟨hex.choose, ?_, ?_⟩
    · rw [hL]
      exact hb.1
    · rw [hkept _ hmem]
      exact hb.2
  · refine Or.inr (mem_iUnion.mpr ⟨j, σ, ?_, ?_⟩)
    · rw [hℓ]
      exact Ioc_subset_Icc_self hσ
    · rw [hψ]

end PositiveQMetric
