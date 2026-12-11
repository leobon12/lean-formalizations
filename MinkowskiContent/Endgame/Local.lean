import MinkowskiContent.Endgame.CoverNum

/-!
# Deterministic endgame (packet MA-5): localization of covering numbers (node A13.6)

For a continuous metric `D` on `ℝ^d` (inducing the Euclidean topology):

* `exists_pos_forall_dist_lt`: on a compact set `K`, small `D`-distance forces small Euclidean distance uniformly
  (Lebesgue number lemma in `(ℝ^d, D)`);
* `exists_pos_le_apply_of_disjoint`: disjoint compact sets are at positive `D`-distance;
* **A13.6** (`internalCoverNum_eq_coverNum`, `exists_internalCoverNum_eq_coverNum`,
  `exists_internalCoverNum_tripleCube_eq`): for a length metric, ambient covering numbers and internal covering
  numbers of any open set containing a fixed Euclidean neighbourhood agree for small radii, uniformly over a compact
  family of sets (cubes of side `≥ L₁` with their open concentric triples, any larger box, any subset such as a free
  core);
* `HasContent.tendsto_internalCoverNum`: a content limit for `D` is also one for `D^V`, `V ⊇ C` open (A13.10, second
  clause).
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

/-- **Uniform Euclidean control on compacts**: for `K` compact and `ρ > 0` there is `r > 0` such that
`D(x, y) < r` implies `|x - y| < ρ` for all `x ∈ K` and all `y`. -/
theorem exists_pos_forall_dist_lt (D : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∀ x ∈ K, ∀ y, D.1 (x, y) < r → dist x y < ρ := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (D.isCompact_image_pt hK)
    (c := fun z : Rd d => D.pt '' Metric.ball z (ρ / 2))
    (fun z => D.isOpen_image_pt Metric.isOpen_ball)
    (fun _ ⟨x, _, hx⟩ => Set.mem_iUnion.2 ⟨x, hx ▸ ⟨x, Metric.mem_ball_self (half_pos hρ), rfl⟩⟩)
  refine ⟨δ, hδ, fun x hx y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hleb (D.pt x) ⟨x, hx, rfl⟩
  have hy : D.pt y ∈ D.pt '' Metric.ball z (ρ / 2) := hz (by
    rw [Metric.mem_ball, ContMetric.dist_pt, D.apply_comm]
    exact hxy)
  have hx' : D.pt x ∈ D.pt '' Metric.ball z (ρ / 2) := hz (Metric.mem_ball_self hδ)
  rw [D.mem_image_pt, Metric.mem_ball] at hy hx'
  calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
    _ < ρ / 2 + ρ / 2 := add_lt_add hx' (by rw [dist_comm]; exact hy)
    _ = ρ := add_halves ρ

/-- Disjoint compact sets are at positive `D`-distance. -/
theorem exists_pos_le_apply_of_disjoint (D : ContMetric d) {K L : Set (Rd d)} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : Disjoint K L) : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ L, δ ≤ D.1 (x, y) := by
  rcases (K ×ˢ L).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx y hy => ?_⟩
    have : (x, y) ∈ K ×ˢ L := Set.mk_mem_prod hx hy
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := (hK.prod hL).exists_isMinOn h D.continuous_apply.continuousOn
    refine ⟨D.1 p, D.apply_pos fun he => Set.disjoint_left.1 hKL hp.1 (he ▸ hp.2), fun x hx y hy => ?_⟩
    exact hmin (Set.mk_mem_prod hx hy)

/-- **A13.6, one set.** If `D` is a length metric and every point `D`-closer than `r > 0` to a point of `C` lies in
`U`, then `N_ε(C; D^U) = N_ε(C; D)` for every `ε < r`. -/
theorem internalCoverNum_eq_coverNum {D : ContMetric d} (hD : D.IsLength) {C U : Set (Rd d)}
    {r ε : ℝ} (hr : 0 < r) (hball : ∀ x ∈ C, ∀ y, D.1 (x, y) < r → y ∈ U) (hε : ε < r) :
    internalCoverNum D U ε C = coverNum D ε C := by
  apply le_antisymm
  · -- an ambient cover: its centres near `C` lie in `U`, and there `D^U = D`
    refine le_iInf₂ fun N hN => ?_
    let S : Set (Rd d) := D.unpt '' N ∩ U
    have hS : ∀ x ∈ C, ∃ c ∈ S, D.internal U x c ≤ ENNReal.ofReal ε := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := hN ⟨x, hx, rfl⟩
      have hxc' : edist (D.pt x) (D.pt (D.unpt c)) ≤ ENNReal.ofReal ε := hxc
      rw [ContMetric.edist_pt] at hxc'
      have hlt : D.1 (x, D.unpt c) < r := by
        rcases (ENNReal.ofReal_le_ofReal_iff').1 hxc' with h | h
        · exact h.trans_lt hε
        · exact h.trans_lt hr
      refine ⟨D.unpt c, ⟨⟨c, hc, rfl⟩, hball x hx _ hlt⟩, ?_⟩
      rw [ContMetric.internal_eq_of_ball_subset D hD (hball x hx) hlt]
      exact hxc'
    calc internalCoverNum D U ε C ≤ S.encard :=
          iInf_le_of_le S (iInf_le_of_le Set.inter_subset_right (iInf_le_of_le hS le_rfl))
      _ ≤ (D.unpt '' N).encard := Set.encard_le_encard Set.inter_subset_left
      _ ≤ N.encard := Set.encard_image_le _ _
  · -- an internal cover is an ambient cover (`D ≤ D^U`)
    refine le_iInf fun S => le_iInf fun _ => le_iInf fun hS => ?_
    refine (Metric.IsCover.externalCoveringNumber_le_encard (C := D.pt '' S) ?_).trans
      (Set.encard_image_le _ _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hS x hx
    refine ⟨D.pt c, ⟨c, hc, rfl⟩, ?_⟩
    show edist (D.pt x) (D.pt c) ≤ ENNReal.ofReal ε
    rw [ContMetric.edist_pt]
    exact (ContMetric.ofReal_le_internal D U x c).trans hxc

/-- **A13.6, uniform version.** For a length metric `D`, a compact `K` and `ρ > 0` there is `ε₀ > 0` such that
`N_ε(C; D^U) = N_ε(C; D)` for every `ε < ε₀`, every `C ⊆ K` and every `U` containing the Euclidean `ρ`-balls
around the points of `C`. -/
theorem exists_internalCoverNum_eq_coverNum {D : ContMetric d} (hD : D.IsLength) {K : Set (Rd d)}
    (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₀ > 0, ∀ C U : Set (Rd d), C ⊆ K → (∀ x ∈ C, Metric.ball x ρ ⊆ U) →
      ∀ ε < ε₀, internalCoverNum D U ε C = coverNum D ε C := by
  obtain ⟨r, hr, hrad⟩ := exists_pos_forall_dist_lt D hK hρ
  refine ⟨r, hr, fun C U hCK hCU ε hε => internalCoverNum_eq_coverNum hD hr (fun x hx y hy => ?_) hε⟩
  refine hCU x hx (Metric.mem_ball.2 ?_)
  rw [dist_comm]
  exact hrad x (hCK hx) y hy

/-- The open concentric triple of a cube contains the Euclidean balls of radius the side around its points. -/
theorem ball_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} {x : Rd d} (hx : x ∈ cube a s) :
    Metric.ball x s ⊆ tripleCube a s := by
  intro y hy i
  have h1 : |y i - x i| < s := by
    have h2 : ‖(y - x).ofLp i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    rw [Real.norm_eq_abs] at h2
    have h3 : ‖y - x‖ < s := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy
    have h4 : (y - x).ofLp i = y i - x i := rfl
    rw [h4] at h2
    exact h2.trans_lt h3
  obtain ⟨hx1, hx2⟩ := hx i
  rw [abs_lt] at h1
  constructor <;> linarith

/-- **A13.6 for cubes and their triples.** For a length metric `D`, a compact `K` and `L₁ > 0` there is `ε₀ > 0`
with `N_ε(C; D^{3C}) = N_ε(C; D)` for every cube `C ⊆ K` of side `≥ L₁` and every `ε < ε₀`. -/
theorem exists_internalCoverNum_tripleCube_eq {D : ContMetric d} (hD : D.IsLength)
    {K : Set (Rd d)} (hK : IsCompact K) {L₁ : ℝ} (hL₁ : 0 < L₁) :
    ∃ ε₀ > 0, ∀ (a : Fin d → ℝ) (s : ℝ), L₁ ≤ s → cube a s ⊆ K → ∀ ε < ε₀,
      internalCoverNum D (tripleCube a s) ε (cube a s) = coverNum D ε (cube a s) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_internalCoverNum_eq_coverNum hD hK hL₁
  exact ⟨ε₀, hε₀, fun a s hs hK' ε hε => h _ _ hK'
    (fun x hx => (Metric.ball_subset_ball hs).trans (ball_subset_tripleCube hx)) ε hε⟩

/-- **A13.10, internal boxes.** A content limit for `D` on a compact `C` is also a content limit for the internal
covering numbers `N_ε(C; D^V)` of any open `V ⊇ C`. -/
theorem HasContent.tendsto_internalCoverNum {D : ContMetric d} (hD : D.IsLength) {Δ c : ℝ}
    {μ : Measure (Rd d)} {C V : Set (Rd d)} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V)
    (h : HasContent D Δ c μ C) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (internalCoverNum D V ε C : ℝ≥0∞)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c * μ C)) := by
  obtain ⟨ρ, hρ, hρV⟩ := hC.exists_thickening_subset_open hV hCV
  obtain ⟨r, hr, hrad⟩ := exists_pos_forall_dist_lt D hC hρ
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  rw [internalCoverNum_eq_coverNum hD hr (fun x hx y hy => hρV (Metric.mem_thickening_iff.2
    ⟨x, hx, by rw [dist_comm]; exact hrad x hx y hy⟩)) hε.2]

end MinkowskiContent.Endgame
