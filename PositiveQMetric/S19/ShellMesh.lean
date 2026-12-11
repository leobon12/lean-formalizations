import HigherDimLQGMetric.DGZ.NiceBoxShell
import HigherDimLFPP.Paths.Measurable
import PositiveQMetric.Field.WhiteNoise
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# SV-19.13: a deterministic hollow-shell mesh with clearance

Lemma 13.36, paper p. 87, text lines 4622–4648 (geometry of the thin shells):
"Fix nested cubes with radii `r_j ↑ r_∞` and gaps `r_{j+1} − r_j ≍ 2^{−j}`, all
inside one annular working region." The blueprint step `SV-19.13` asks, for every
`j`, for finitely many buffered annular patches about a mesh near the midpoint
cube boundary, with local scales comparable to `2^{−j}`, such that

* every continuous crossing arm of the closed `j`th shell contains a subarm
  crossing one patch annulus;
* the patches have rational anchors and a connected finite nearest-neighbour
  anchor graph, every edge admitting a buffered small-box route strictly inside
  the shell `S_j`;
* the total number of vertices is at most `K 2^{(d−1)j}` (edges: at most `3^d`
  per vertex).

All geometry is in normalized coordinates (`z = 0`, `ρ = 1`) with the paper's
sup-norm cubes (`linfDist 0`), as the blueprint prescribes ("Only normalized
rational coordinates are needed").

Construction. For a shell `r₁ < |x|_∞ < r₂` with gap `g = r₂ − r₁` and a rational
mesh `η > 0` with `16η ≤ g`, let `m = (r₁+r₂)/2` and `K = ⌊m/η⌋`. The anchors are
the grid points `η n`, `n ∈ ℤ^d`, with `|n|_∞ = K` (`s19Layer`): they lie on the
sup-sphere of radius `Kη ∈ (m−η, m]`. The patch at an anchor `p` is the cubical
annulus `η ≤ |x−p|_∞ ≤ 2η` with buffer `|x−p|_∞ ≤ 4η`; an edge joins anchors at
sup-distance `≤ η` and is routed in the small box `|x−p|_∞ < 2η`. Since the
sup-norm radius is 1-Lipschitz, all buffers stay at sup-distance `≥ g/2 − 5η > 0`
from both shell boundaries, also at faces and corners (`s19_mesh_clearance`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

variable {d : ℕ}

/-! ## Grid points and the layer of anchors -/

/-- The grid point `η n`. -/
def s19GridPt (η : ℝ) (n : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => η * (n i : ℝ))

theorem s19GridPt_apply (η : ℝ) (n : Fin d → ℤ) (i : Fin d) :
    s19GridPt η n i = η * (n i : ℝ) := rfl

/-- Rational anchors: for a rational mesh the grid points are rational points. -/
theorem s19GridPt_rat (η : ℚ) (n : Fin d → ℤ) :
    s19GridPt (η : ℝ) n = HigherDimLFPP.ratPt (fun i => η * (n i : ℚ)) := by
  unfold s19GridPt HigherDimLFPP.ratPt
  congr 1
  funext i
  push_cast
  ring

/-- The anchor index set: integer points on the boundary of the cube `[−K,K]^d`. -/
def s19Layer (d K : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) K).filter
    (fun n => ∃ i, |n i| = (K : ℤ))

theorem mem_s19Layer {K : ℕ} {n : Fin d → ℤ} :
    n ∈ s19Layer d K ↔ (∀ i, |n i| ≤ (K : ℤ)) ∧ ∃ i, |n i| = (K : ℤ) := by
  simp only [s19Layer, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Sup-norm of a vector as a pi norm. -/
theorem s19_linfDist_eq (c z : Space d) : linfDist c z = ‖(WithLp.ofLp (z - c) : Fin d → ℝ)‖ :=
  rfl

theorem s19_linfDist_triangle (a b c : Space d) : linfDist a c ≤ linfDist a b + linfDist b c := by
  rw [s19_linfDist_eq, s19_linfDist_eq, s19_linfDist_eq]
  have : (WithLp.ofLp (c - a) : Fin d → ℝ) =
      (WithLp.ofLp (b - a) : Fin d → ℝ) + WithLp.ofLp (c - b) := by
    rw [← WithLp.ofLp_add]; congr 1; abel
  rw [this]
  exact norm_add_le _ _

theorem s19_linfDist_comm (a b : Space d) : linfDist a b = linfDist b a := by
  rw [s19_linfDist_eq, s19_linfDist_eq, ← norm_neg, ← WithLp.ofLp_neg, neg_sub]

theorem s19_linfDist_le_of_forall {c z : Space d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |z i - c i| ≤ r) : linfDist c z ≤ r := by
  rw [s19_linfDist_eq, pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  exact h i

/-- Anchors lie on the sup-sphere of radius `ηK`. -/
theorem s19_linfDist_gridPt {η : ℝ} (hη : 0 ≤ η) {K : ℕ} {n : Fin d → ℤ}
    (hn : n ∈ s19Layer d K) : linfDist 0 (s19GridPt η n) = η * K := by
  obtain ⟨hle, i₀, hi₀⟩ := mem_s19Layer.mp hn
  apply le_antisymm
  · apply s19_linfDist_le_of_forall (by positivity)
    intro i
    rw [s19GridPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_nonneg hη]
    have h := hle i
    have h' : ((|n i| : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast h
    rw [Int.cast_abs] at h'
    gcongr
    simpa using h'
  · have h := HigherDimLQGMetric.DGZ.abs_sub_le_linfDist (0 : Space d) (s19GridPt η n) i₀
    rw [s19GridPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_nonneg hη] at h
    have : |(n i₀ : ℝ)| = K := by exact_mod_cast hi₀
    rw [this] at h
    exact h

theorem s19_round_mono {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_le_floor (by linarith)

/-- Rounding a point of the sup-sphere of radius `ηK` to the nearest anchor. -/
theorem s19_exists_near_anchor {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K) {y : Space d}
    (hy : linfDist 0 y = η * K) :
    ∃ n ∈ s19Layer d K, linfDist (s19GridPt η n) y ≤ η / 2 := by
  set n : Fin d → ℤ := fun i => round (y i / η)
  have hcoord : ∀ i, |y i| ≤ η * K := fun i => by
    have := HigherDimLQGMetric.DGZ.abs_sub_le_linfDist (0 : Space d) y i
    rwa [PiLp.zero_apply, sub_zero, hy] at this
  have hround_le : ∀ i, |n i| ≤ (K : ℤ) := by
    intro i
    have hx : |y i / η| ≤ K := by
      rw [abs_div, abs_of_pos hη, div_le_iff₀ hη]; linarith [hcoord i]
    rw [abs_le] at hx ⊢
    constructor
    · have := s19_round_mono (show (-(K : ℝ)) ≤ y i / η from hx.1)
      have e : round (-(K : ℝ)) = -(K : ℤ) := by
        rw [show (-(K : ℝ)) = ((-(K : ℤ) : ℤ) : ℝ) by push_cast; ring, round_intCast]
      rw [e] at this; exact this
    · have := s19_round_mono (show y i / η ≤ (K : ℝ) from hx.2)
      rw [round_natCast] at this; exact this
  have hexists : ∃ i, |y i| = η * K := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ i, |y i| < η * K := fun i => lt_of_le_of_ne (hcoord i) (hcon i)
    have : linfDist 0 y < η * K := by
      rw [s19_linfDist_eq, pi_norm_lt_iff (by positivity)]
      intro i
      rw [PiLp.sub_apply, PiLp.zero_apply, sub_zero, Real.norm_eq_abs]
      exact hlt i
    linarith
  obtain ⟨i₀, hi₀⟩ := hexists
  refine ⟨n, mem_s19Layer.mpr ⟨hround_le, i₀, ?_⟩, ?_⟩
  · have hval : y i₀ / η = K ∨ y i₀ / η = -(K : ℝ) := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ η * K) |>.mp hi₀ with h | h
      · left; rw [h]; field_simp
      · right; rw [h]; field_simp
    rcases hval with h | h
    · simp only [n, h, round_natCast]
      exact abs_of_nonneg (by positivity)
    · simp only [n, h]
      rw [show (-(K : ℝ)) = ((-(K : ℤ) : ℤ) : ℝ) by push_cast; ring, round_intCast, abs_neg]
      exact abs_of_nonneg (by positivity)
  · apply s19_linfDist_le_of_forall (by positivity)
    intro i
    rw [s19GridPt_apply]
    have hni : (n i : ℝ) = (round (y i / η) : ℝ) := rfl
    have h := abs_sub_round (y i / η)
    have e : y i - η * (n i : ℝ) = η * (y i / η - (round (y i / η) : ℝ)) := by
      rw [hni]; field_simp
    rw [e, abs_mul, abs_of_pos hη]
    calc η * |y i / η - (round (y i / η) : ℝ)| ≤ η * (1 / 2) := by gcongr
      _ = η / 2 := by ring

/-! ## One-dimensional first/last hitting -/

/-- A continuous function going from `≤ α` to `≥ β` (`α < β`) has a subinterval
on which it goes from exactly `α` to exactly `β` and stays in `[α,β]`. -/
theorem s19_exists_crossing_subinterval {f : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hαβ : α < β) (ha : f a ≤ α) (hb : β ≤ f b) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b ∧ f t₁ = α ∧ f t₂ = β ∧
      ∀ u ∈ Icc t₁ t₂, α ≤ f u ∧ f u ≤ β := by
  -- first hitting time of `{β ≤ f}`
  set S := Icc a b ∩ f ⁻¹' Ici β
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := β))
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hb⟩
  have hSbdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  set t₂ := sInf S
  have ht₂S : t₂ ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSbdd
  have ht₂a : a ≤ t₂ := ht₂S.1.1
  have ht₂b : t₂ ≤ b := ht₂S.1.2
  have hbefore : ∀ u ∈ Ico a t₂, f u < β := by
    intro u hu
    by_contra hcon
    exact absurd (csInf_le hSbdd ⟨⟨hu.1, hu.2.le.trans ht₂b⟩, not_lt.mp hcon⟩) (not_le.mpr hu.2)
  have hft₂ : f t₂ = β := by
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht₂a (hf.mono (Icc_subset_Icc le_rfl ht₂b))
      ⟨ha.trans hαβ.le, ht₂S.2⟩
    have hcS : c ∈ S := ⟨⟨hc.1, hc.2.trans ht₂b⟩, by rw [mem_preimage, hfc]; exact Set.mem_Ici.mpr le_rfl⟩
    have := csInf_le hSbdd hcS
    have hct : c = t₂ := le_antisymm hc.2 this
    rw [← hct, hfc]
  -- last time `≤ α` before `t₂`
  set T := Icc a t₂ ∩ f ⁻¹' Iic α
  have hTc : IsClosed T := (hf.mono (Icc_subset_Icc le_rfl ht₂b)).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_Iic (a := α))
  have haT : a ∈ T := ⟨⟨le_rfl, ht₂a⟩, ha⟩
  have hTbdd : BddAbove T := ⟨t₂, fun u hu => hu.1.2⟩
  set t₁ := sSup T
  have ht₁T : t₁ ∈ T := hTc.csSup_mem ⟨a, haT⟩ hTbdd
  have hafter : ∀ u ∈ Ioc t₁ t₂, α < f u := by
    intro u hu
    by_contra hcon
    exact absurd (le_csSup hTbdd ⟨⟨ht₁T.1.1.trans hu.1.le, hu.2⟩, not_lt.mp hcon⟩)
      (not_le.mpr hu.1)
  have hft₁ : f t₁ = α := by
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht₁T.1.2
      (hf.mono (Icc_subset_Icc ht₁T.1.1 ht₂b)) ⟨ht₁T.2, by rw [hft₂]; exact hαβ.le⟩
    have hcT : c ∈ T := ⟨⟨ht₁T.1.1.trans hc.1, hc.2⟩, by rw [mem_preimage, hfc]; exact Set.mem_Iic.mpr le_rfl⟩
    have hct : c = t₁ := le_antisymm (le_csSup hTbdd hcT) hc.1
    rw [← hct, hfc]
  refine ⟨t₁, t₂, ht₁T.1.1, ht₁T.1.2, ht₂b, hft₁, hft₂, fun u hu => ⟨?_, ?_⟩⟩
  · rcases hu.1.lt_or_eq with h | h
    · exact (hafter u ⟨h, hu.2⟩).le
    · rw [← h, hft₁]
  · rcases hu.2.lt_or_eq with h | h
    · exact (hbefore u ⟨ht₁T.1.1.trans hu.1, h⟩).le
    · rw [h, hft₂]

/-! ## The mesh of one shell -/

/-- Data of one normalized shell `r₁ < |x|_∞ < r₂` and its rational mesh size. -/
structure S19ShellMeshData where
  r₁ : ℝ
  r₂ : ℝ
  η : ℚ
  r₁_pos : 0 < r₁
  η_pos : 0 < (η : ℝ)
  gap : 16 * (η : ℝ) ≤ r₂ - r₁

namespace S19ShellMeshData

variable (M : S19ShellMeshData)

/-- Midpoint radius. -/
def mid : ℝ := (M.r₁ + M.r₂) / 2

/-- Layer index `K = ⌊m/η⌋`. -/
def K : ℕ := ⌊M.mid / (M.η : ℝ)⌋₊

/-- The anchor `η n`. -/
def anchor (n : Fin d → ℤ) : Space d := s19GridPt (M.η : ℝ) n

theorem Kη_le : (M.η : ℝ) * M.K ≤ M.mid := by
  have hm : 0 ≤ M.mid / (M.η : ℝ) := by
    unfold mid; have := M.r₁_pos; have := M.gap; have := M.η_pos
    exact div_nonneg (by linarith) this.le
  have := Nat.floor_le hm
  unfold K
  rw [mul_comm, ← le_div_iff₀ M.η_pos]
  exact this

theorem mid_lt_Kη_add : M.mid < (M.η : ℝ) * M.K + M.η := by
  have := Nat.lt_floor_add_one (M.mid / (M.η : ℝ))
  unfold K
  have h := (div_lt_iff₀ M.η_pos).mp this
  linarith

theorem K_pos : 0 < M.K := by
  by_contra h
  have hK : M.K = 0 := by omega
  have hlt := M.mid_lt_Kη_add
  rw [hK] at hlt
  have hg := M.gap; have h1 := M.r₁_pos; have h2 := M.η_pos
  unfold mid at hlt
  push_cast at hlt
  linarith

/-- Clearance: the closed sup-box of radius `4η` about an anchor lies strictly
inside the shell, at faces and corners alike. -/
theorem s19_mesh_clearance {n : Fin d → ℤ} (hn : n ∈ s19Layer d M.K) {x : Space d}
    (hx : linfDist (M.anchor n) x ≤ 4 * M.η) :
    M.r₁ < linfDist 0 x ∧ linfDist 0 x < M.r₂ := by
  have hp := s19_linfDist_gridPt M.η_pos.le hn
  have h1 := s19_linfDist_triangle 0 (M.anchor n) x
  have h2 := s19_linfDist_triangle 0 x (M.anchor n)
  rw [s19_linfDist_comm x (M.anchor n)] at h2
  unfold anchor at h1 h2 hx
  rw [hp] at h1 h2
  have := M.Kη_le; have := M.mid_lt_Kη_add; have := M.gap; have := M.η_pos
  unfold mid at *
  constructor <;> linarith

/-- Patch covering: every continuous path from the inner closed cube
`|x|_∞ ≤ r₁` to `|x|_∞ ≥ r₂` contains a subarm crossing one patch annulus
`η ≤ |x−p|_∞ ≤ 2η` from its inner to its outer boundary. -/
theorem s19_patch_covering {P : ℝ → Space d} {s t : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hs : linfDist 0 (P s) ≤ M.r₁)
    (ht : M.r₂ ≤ linfDist 0 (P t)) :
    ∃ n ∈ s19Layer d M.K, ∃ t₁ t₂, s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t ∧
      linfDist (M.anchor n) (P t₁) = M.η ∧ linfDist (M.anchor n) (P t₂) = 2 * M.η ∧
      ∀ u ∈ Icc t₁ t₂, (M.η : ℝ) ≤ linfDist (M.anchor n) (P u) ∧
        linfDist (M.anchor n) (P u) ≤ 2 * M.η := by
  have hKη1 := M.Kη_le; have hKη2 := M.mid_lt_Kη_add; have hg := M.gap; have hη := M.η_pos
  have hr₁ : M.r₁ ≤ (M.η : ℝ) * M.K := by unfold mid at *; linarith
  have hr₂ : (M.η : ℝ) * M.K ≤ M.r₂ := by unfold mid at *; linarith
  have hcont : ContinuousOn (fun u => linfDist 0 (P u)) (Icc s t) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0).comp_continuousOn hP
  obtain ⟨u₀, hu₀, hu₀eq⟩ := intermediate_value_Icc hst hcont
    ⟨hs.trans hr₁, hr₂.trans ht⟩
  obtain ⟨n, hn, hnear⟩ := s19_exists_near_anchor M.η_pos M.K_pos hu₀eq
  have hf : ContinuousOn (fun u => linfDist (M.anchor n) (P u)) (Icc u₀ t) :=
    ((HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hP).mono
      (Icc_subset_Icc hu₀.1 le_rfl)
  have hfu₀ : linfDist (M.anchor n) (P u₀) ≤ M.η := by
    unfold anchor; linarith
  have hft : 2 * (M.η : ℝ) ≤ linfDist (M.anchor n) (P t) := by
    have htri := s19_linfDist_triangle 0 (M.anchor n) (P t)
    unfold anchor at htri ⊢
    rw [s19_linfDist_gridPt M.η_pos.le hn] at htri
    unfold mid at *
    linarith
  obtain ⟨t₁, t₂, h1, h2, h3, h4, h5, h6⟩ := s19_exists_crossing_subinterval hu₀.2 hf
    (by linarith) hfu₀ hft
  exact ⟨n, hn, t₁, t₂, hu₀.1.trans h1, h2, h3, h4, h5, h6⟩

/-- Patch covering for arms traversed from the outer to the inner boundary. -/
theorem s19_patch_covering_rev {P : ℝ → Space d} {s t : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hs : M.r₂ ≤ linfDist 0 (P s))
    (ht : linfDist 0 (P t) ≤ M.r₁) :
    ∃ n ∈ s19Layer d M.K, ∃ t₁ t₂, s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t ∧
      linfDist (M.anchor n) (P t₁) = 2 * M.η ∧ linfDist (M.anchor n) (P t₂) = M.η ∧
      ∀ u ∈ Icc t₁ t₂, (M.η : ℝ) ≤ linfDist (M.anchor n) (P u) ∧
        linfDist (M.anchor n) (P u) ≤ 2 * M.η := by
  set Q : ℝ → Space d := fun u => P (s + t - u)
  have hQ : ContinuousOn Q (Icc s t) :=
    hP.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  obtain ⟨n, hn, t₁, t₂, h1, h2, h3, h4, h5, h6⟩ :=
    M.s19_patch_covering hst hQ (by simpa [Q] using ht) (by simpa [Q] using hs)
  refine ⟨n, hn, s + t - t₂, s + t - t₁, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · simpa [Q] using h5
  · simpa [Q] using h4
  · intro u hu
    have := h6 (s + t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa [Q] using this

/-- Patch annuli and their buffers lie in the shell. -/
theorem s19_patch_in_shell {n : Fin d → ℤ} (hn : n ∈ s19Layer d M.K) {x : Space d}
    (hx : linfDist (M.anchor n) x ≤ 4 * M.η) : M.r₁ < linfDist 0 x ∧ linfDist 0 x < M.r₂ :=
  M.s19_mesh_clearance hn hx

/-- Edge routes: adjacent anchors lie in the small open box `|x−p|_∞ < 2η` about
either endpoint, whose `4η` buffer lies strictly inside the shell. -/
theorem s19_edge_route {n n' : Fin d → ℤ} (hn : n ∈ s19Layer d M.K)
    (hadj : ∀ i, |n i - n' i| ≤ 1) :
    linfDist (M.anchor n) (M.anchor n') ≤ M.η ∧
      ∀ x, linfDist (M.anchor n) x ≤ 4 * M.η → M.r₁ < linfDist 0 x ∧ linfDist 0 x < M.r₂ := by
  refine ⟨?_, fun x hx => M.s19_mesh_clearance hn hx⟩
  apply s19_linfDist_le_of_forall M.η_pos.le
  intro i
  unfold anchor
  rw [s19GridPt_apply, s19GridPt_apply, ← mul_sub, abs_mul, abs_of_pos M.η_pos]
  have : |(n' i : ℝ) - n i| ≤ 1 := by
    have h := hadj i
    rw [abs_sub_comm] at h
    exact_mod_cast h
  calc (M.η : ℝ) * |(n' i : ℝ) - n i| ≤ M.η * 1 :=
        mul_le_mul_of_nonneg_left this M.η_pos.le
    _ = M.η := mul_one _

end S19ShellMeshData

/-! ## Connectivity of the anchor graph -/

/-- Nearest-neighbour adjacency within the layer (king moves). -/
def s19Adj (d K : ℕ) (n n' : Fin d → ℤ) : Prop :=
  n ∈ s19Layer d K ∧ n' ∈ s19Layer d K ∧ ∀ i, |n i - n' i| ≤ 1

theorem s19_step_up {K : ℕ} {n : Fin d → ℤ} (hn : n ∈ s19Layer d K) (l i₀ : Fin d)
    (hl : n l < K) (hi₀ : |n i₀| = K) (hli : l ≠ i₀) :
    s19Adj d K n (Function.update n l (n l + 1)) := by
  obtain ⟨hle, -⟩ := mem_s19Layer.mp hn
  refine ⟨hn, mem_s19Layer.mpr ⟨fun i => ?_, i₀, ?_⟩, fun i => ?_⟩
  · by_cases h : i = l
    · subst h; rw [Function.update_self]
      have := hle i; rw [abs_le] at this ⊢; constructor <;> omega
    · rw [Function.update_of_ne h]; exact hle i
  · rw [Function.update_of_ne hli.symm]; exact hi₀
  · by_cases h : i = l
    · subst h; rw [Function.update_self]; simp
    · rw [Function.update_of_ne h]; simp

/-- From a layer point with some coordinate equal to `+K`, the corner `(K,…,K)`
is reachable by adjacent layer steps. -/
theorem s19_reach_corner_of_top {K : ℕ} :
    ∀ (m : ℕ) (n : Fin d → ℤ), n ∈ s19Layer d K →
      (∃ i₀, n i₀ = K) → (∑ i, ((K : ℤ) - n i)).toNat = m →
        Relation.ReflTransGen (s19Adj d K) n (fun _ => (K : ℤ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hn ⟨i₀, hi₀⟩ hm
    obtain ⟨hle, -⟩ := mem_s19Layer.mp hn
    by_cases hall : ∀ i, n i = K
    · have : n = fun _ => (K : ℤ) := funext hall
      rw [this]
    · push_neg at hall
      obtain ⟨l, hl⟩ := hall
      have hlK : n l < K := lt_of_le_of_ne (le_of_abs_le (hle l)) hl
      have hli : l ≠ i₀ := fun h => hl (h ▸ hi₀)
      set n' := Function.update n l (n l + 1)
      have hstep := s19_step_up hn l i₀ hlK (by rw [hi₀]; simp) hli
      have hsum : (∑ i, ((K : ℤ) - n' i)) = (∑ i, ((K : ℤ) - n i)) - 1 := by
        have hsplit := Finset.sum_update_of_mem (Finset.mem_univ l)
          (fun i => (K : ℤ) - n i) ((K : ℤ) - (n l + 1))
        have e : (fun i => (K : ℤ) - n' i) =
            Function.update (fun i => (K : ℤ) - n i) l ((K : ℤ) - (n l + 1)) := by
          funext i
          by_cases h : i = l
          · subst h; simp [n']
          · simp [n', Function.update_of_ne h]
        rw [e, hsplit]
        have h2 := Finset.sum_erase_add (s := Finset.univ) (fun i => (K : ℤ) - n i)
          (Finset.mem_univ l)
        rw [Finset.sdiff_singleton_eq_erase]
        linarith
      have hnonneg : ∀ i, 0 ≤ (K : ℤ) - n i := fun i => by
        have := hle i; rw [abs_le] at this; omega
      have hpos : 0 < ∑ i, ((K : ℤ) - n i) :=
        lt_of_lt_of_le (by omega : (0 : ℤ) < (K : ℤ) - n l)
          (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ l))
      have hm' : (∑ i, ((K : ℤ) - n' i)).toNat < m := by
        rw [hsum, ← hm]; omega
      exact Relation.ReflTransGen.head hstep
        (ih _ hm' n' hstep.2.1 ⟨i₀, by simp [n', Function.update_of_ne hli.symm, hi₀]⟩ rfl)

/-- Raising one coordinate to `+K` while another coordinate stays at `−K`. -/
theorem s19_reach_top_of_bottom {K : ℕ} (i l : Fin d) (hil : i ≠ l) :
    ∀ (m : ℕ) (n : Fin d → ℤ), n ∈ s19Layer d K → n i = -(K : ℤ) →
      ((K : ℤ) - n l).toNat = m →
        ∃ n', Relation.ReflTransGen (s19Adj d K) n n' ∧ n' ∈ s19Layer d K ∧ n' l = K := by
  intro m
  induction m with
  | zero =>
    intro n hn _ hm
    obtain ⟨hle, -⟩ := mem_s19Layer.mp hn
    refine ⟨n, Relation.ReflTransGen.refl, hn, ?_⟩
    have := hle l; rw [abs_le] at this; omega
  | succ m ih =>
    intro n hn hi hm
    obtain ⟨hle, -⟩ := mem_s19Layer.mp hn
    have hlK : n l < K := by omega
    have hstep := s19_step_up hn l i hlK (by rw [hi]; simp) hil.symm
    obtain ⟨n', h1, h2, h3⟩ := ih (Function.update n l (n l + 1)) hstep.2.1
      (by rw [Function.update_of_ne hil]; exact hi) (by rw [Function.update_self]; omega)
    exact ⟨n', Relation.ReflTransGen.head hstep h1, h2, h3⟩

/-- Every layer point reaches the corner `(K,…,K)` (`d ≥ 2`). -/
theorem s19_reach_corner (hd : 2 ≤ d) {K : ℕ} {n : Fin d → ℤ} (hn : n ∈ s19Layer d K) :
    Relation.ReflTransGen (s19Adj d K) n (fun _ => (K : ℤ)) := by
  obtain ⟨_, i, hi⟩ := mem_s19Layer.mp hn
  rcases abs_eq (by positivity : (0 : ℤ) ≤ K) |>.mp hi with h | h
  · exact s19_reach_corner_of_top _ n hn ⟨i, h⟩ rfl
  · obtain ⟨l, hl⟩ : ∃ l : Fin d, l ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h0 h'.symm⟩
    obtain ⟨n', h1, h2, h3⟩ := s19_reach_top_of_bottom i l (Ne.symm hl) _ n hn h rfl
    exact h1.trans (s19_reach_corner_of_top _ n' h2 ⟨l, h3⟩ rfl)

/-- **SV-19.13, connectivity.** The nearest-neighbour anchor graph on the layer
is connected: any two anchors are joined by a finite chain of adjacent anchors. -/
theorem s19_layer_connected (hd : 2 ≤ d) {K : ℕ} {n n' : Fin d → ℤ}
    (hn : n ∈ s19Layer d K) (hn' : n' ∈ s19Layer d K) :
    Relation.ReflTransGen (s19Adj d K) n n' := by
  have hsymm : ∀ a b, s19Adj d K a b → s19Adj d K b a := fun a b h =>
    ⟨h.2.1, h.1, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩
  have hrev : ∀ {a b}, Relation.ReflTransGen (s19Adj d K) a b →
      Relation.ReflTransGen (s19Adj d K) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  exact (s19_reach_corner hd hn).trans (hrev (s19_reach_corner hd hn'))

/-! ## Counting -/

/-- A face of the cube: coordinate `i` fixed to `c`. -/
def s19Face (d K : ℕ) (i : Fin d) (c : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (Function.update (fun _ : Fin d => Finset.Icc (-(K : ℤ)) K) i {c})

theorem s19Face_card (K : ℕ) (i : Fin d) (c : ℤ) :
    (s19Face d K i c).card = (2 * K + 1) ^ (d - 1) := by
  unfold s19Face
  rw [Fintype.card_piFinset]
  have e : (fun j => (Function.update (fun _ : Fin d => Finset.Icc (-(K : ℤ)) K) i {c} j).card) =
      Function.update (fun _ : Fin d => 2 * K + 1) i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h, Int.card_Icc]; omega
  rw [e, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.prod_const,
    Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- **SV-19.13, counting.** The layer has at most `2d(2K+1)^{d−1}` anchors. -/
theorem s19_layer_card_le (K : ℕ) :
    (s19Layer d K).card ≤ 2 * d * (2 * K + 1) ^ (d - 1) := by
  have hsub : s19Layer d K ⊆
      (Finset.univ ×ˢ ({(K : ℤ), -(K : ℤ)} : Finset ℤ)).biUnion
        (fun ic => s19Face d K ic.1 ic.2) := by
    intro n hn
    obtain ⟨hle, i, hi⟩ := mem_s19Layer.mp hn
    rw [Finset.mem_biUnion]
    refine ⟨(i, n i), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases abs_eq (by positivity : (0 : ℤ) ≤ K) |>.mp hi with h | h
      · left; exact h
      · right; exact h
    · unfold s19Face
      rw [Fintype.mem_piFinset]
      intro j
      by_cases h : j = i
      · subst h; simp
      · rw [Function.update_of_ne h, Finset.mem_Icc]
        have := hle j; rw [abs_le] at this; exact this
  calc (s19Layer d K).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ ic ∈ (Finset.univ ×ˢ ({(K : ℤ), -(K : ℤ)} : Finset ℤ)), (s19Face d K ic.1 ic.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ic ∈ (Finset.univ ×ˢ ({(K : ℤ), -(K : ℤ)} : Finset ℤ)), (2 * K + 1) ^ (d - 1) := by
        apply Finset.sum_le_sum; intro ic _; rw [s19Face_card]
    _ ≤ 2 * d * (2 * K + 1) ^ (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ,
          Fintype.card_fin]
        have h2 : d * ({(K : ℤ), -(K : ℤ)} : Finset ℤ).card ≤ 2 * d := by
          have := Finset.card_le_two (a := (K : ℤ)) (b := -(K : ℤ)); nlinarith
        exact Nat.mul_le_mul_right _ h2

/-- Each anchor has at most `3^d` neighbours. -/
theorem s19_neighbours_card_le (K : ℕ) (n : Fin d → ℤ) :
    ((s19Layer d K).filter (fun n' => ∀ i, |n i - n' i| ≤ 1)).card ≤ 3 ^ d := by
  have hsub : (s19Layer d K).filter (fun n' => ∀ i, |n i - n' i| ≤ 1) ⊆
      Fintype.piFinset (fun i => Finset.Icc (n i - 1) (n i + 1)) := by
    intro n' hn'
    rw [Finset.mem_filter] at hn'
    rw [Fintype.mem_piFinset]
    intro i
    have := hn'.2 i
    rw [abs_le] at this
    rw [Finset.mem_Icc]; constructor <;> omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = 3 ^ d := by
        rw [Fintype.card_piFinset]
        have h3 : ∀ x, (Finset.Icc (n x - 1) (n x + 1)).card = 3 := fun x => by
          rw [Int.card_Icc]; omega
        simp only [h3]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace S19ShellMeshData

variable (M : S19ShellMeshData)

/-- Vertex count of one shell mesh in terms of an outer radius bound `R`. -/
theorem card_le {R : ℝ} (hR : M.r₂ ≤ R) :
    ((s19Layer d M.K).card : ℝ) ≤ 2 * d * (2 * R / M.η + 1) ^ (d - 1) := by
  have hcard := s19_layer_card_le (d := d) M.K
  have hK : (M.K : ℝ) ≤ R / M.η := by
    have h1 : (M.K : ℝ) ≤ M.mid / M.η := Nat.floor_le (by
      unfold mid; have := M.r₁_pos; have := M.gap; have := M.η_pos
      exact div_nonneg (by linarith) M.η_pos.le)
    have h2 : M.mid / (M.η : ℝ) ≤ R / M.η := by
      apply div_le_div_of_nonneg_right _ M.η_pos.le
      unfold mid; have := M.gap; have := M.η_pos; linarith
    exact h1.trans h2
  calc ((s19Layer d M.K).card : ℝ) ≤ ((2 * d * (2 * M.K + 1) ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = 2 * d * (2 * (M.K : ℝ) + 1) ^ (d - 1) := by push_cast; ring
    _ ≤ 2 * d * (2 * R / M.η + 1) ^ (d - 1) := by
        gcongr
        rw [mul_div_assoc]
        linarith

end S19ShellMeshData

/-! ## The family of thin shells -/

/-- The mesh of the `j`th shell with dyadic mesh size `η_j = 2^{−(j+n₀)}`. -/
def s19ShellMesh (r : ℕ → ℝ) (n₀ j : ℕ) (hr : 0 < r j)
    (hgap : 16 * (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) ≤ r (j + 1) - r j) : S19ShellMeshData :=
  ⟨r j, r (j + 1), (1 / 2 : ℚ) ^ (j + n₀), hr, by positivity, hgap⟩

/-- **SV-19.13, family form.** For shells with gaps `≥ a 2^{−j}`, inner radius
`r_0 > 0` and outer radii `≤ R`, choose `n₀` with `16·2^{−n₀} ≤ a`. Then the
`j`th mesh has mesh size `2^{−n₀}·2^{−j}` (comparable to `2^{−j}`), all the
properties above, and at most `2d(2R2^{n₀}+1)^{d−1}·2^{(d−1)j}` anchors. -/
theorem s19_shell_mesh_family {r : ℕ → ℝ} {a R : ℝ} (n₀ : ℕ)
    (hr0 : 0 < r 0) (hmono : Monotone r) (hR : ∀ j, r j ≤ R)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
    (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a) (j : ℕ) :
    ∃ M : S19ShellMeshData, M.r₁ = r j ∧ M.r₂ = r (j + 1) ∧
      (M.η : ℝ) = (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j ∧
      ((s19Layer d M.K).card : ℝ) ≤
        2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1) * ((2 : ℝ) ^ j) ^ (d - 1) := by
  have hrj : 0 < r j := lt_of_lt_of_le hr0 (hmono (Nat.zero_le j))
  have hη : (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) = (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j := by
    push_cast; rw [pow_add]; ring
  have hgapj : 16 * (((1 / 2 : ℚ) ^ (j + n₀) : ℚ) : ℝ) ≤ r (j + 1) - r j := by
    rw [hη]
    calc 16 * ((1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j) = (16 * (1 / 2 : ℝ) ^ n₀) * (1 / 2 : ℝ) ^ j := by
          ring
      _ ≤ a * (1 / 2 : ℝ) ^ j := by gcongr
      _ ≤ r (j + 1) - r j := hgap j
  set M := s19ShellMesh r n₀ j hrj hgapj
  refine ⟨M, rfl, rfl, hη, ?_⟩
  have hcard := M.card_le (d := d) (hR (j + 1))
  have hηM : (M.η : ℝ) = (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j := hη
  have hR0 : 0 ≤ R := le_trans hr0.le (hR 0)
  have hbase : 2 * R / (M.η : ℝ) + 1 ≤ (2 * R * 2 ^ n₀ + 1) * 2 ^ j := by
    rw [hηM]
    have e : 2 * R / ((1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ j) = 2 * R * 2 ^ n₀ * 2 ^ j := by
      rw [show (1 / 2 : ℝ) ^ n₀ = ((2 : ℝ) ^ n₀)⁻¹ by rw [one_div, inv_pow],
        show (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ by rw [one_div, inv_pow]]
      field_simp
    rw [e]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  calc ((s19Layer d M.K).card : ℝ) ≤ 2 * d * (2 * R / M.η + 1) ^ (d - 1) := hcard
    _ ≤ 2 * d * ((2 * R * 2 ^ n₀ + 1) * 2 ^ j) ^ (d - 1) := by
        gcongr
        have := M.η_pos
        positivity
    _ = 2 * d * (2 * R * 2 ^ n₀ + 1) ^ (d - 1) * ((2 : ℝ) ^ j) ^ (d - 1) := by
        rw [mul_pow]; ring

end PositiveQMetric

#print axioms PositiveQMetric.s19_exists_near_anchor
#print axioms PositiveQMetric.s19_exists_crossing_subinterval
#print axioms PositiveQMetric.S19ShellMeshData.s19_mesh_clearance
#print axioms PositiveQMetric.S19ShellMeshData.s19_patch_covering
#print axioms PositiveQMetric.S19ShellMeshData.s19_patch_covering_rev
#print axioms PositiveQMetric.S19ShellMeshData.s19_edge_route
#print axioms PositiveQMetric.s19_layer_connected
#print axioms PositiveQMetric.s19_layer_card_le
#print axioms PositiveQMetric.s19_neighbours_card_le
#print axioms PositiveQMetric.s19_shell_mesh_family
