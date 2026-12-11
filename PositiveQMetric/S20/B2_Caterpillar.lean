import PositiveQMetric.Metric.Length
import LQGMetric.Metric.LengthSpace
import Mathlib.Tactic

/-!
# The protected tree as a caterpillar: coordinates, routes and the tree distance

SV-20.10 (paper p. 92, text lines 4827–4844), the deterministic tree part.

The ports are leaves of the tree (paper: "Stop a new port path at its first contact with the
current tree"). We use the tree in caterpillar form: a simple finite `E` arc `γ` on `[0,L]`
(the spine) and finitely many simple finite `E` arcs `ψ j` on `[0,ℓ j]` (the pendants),
`ψ j 0 = γ (τ j)`, whose other points are off the spine and pairwise distinct.
Lengths are measured by explicit length functions `Λ` (spine) and `μ j` (pendants).

The tree distance `dT` is the length of the unique route, computed in tree coordinates:
a spine point has coordinate `(none, Λ a)`, an off-spine pendant point `(some j, μ j σ)`.
This file proves: the coordinate formulas, the triangle inequality, actual routes of
length `≤ dT` inside the tree, the near-diagonal continuity of `dT`, and the inverse
modulus (13.36) (SV-20.12 in this form) from lower semicontinuity of `E` and compactness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

section dZ
variable {ι : Type*} [DecidableEq ι]

/-- The tree distance in caterpillar coordinates. `A j` is the spine coordinate of the
attachment point of pendant `j`. -/
def s20dZ (A : ι → ℝ) : Option ι × ℝ → Option ι × ℝ → ℝ
  | (some j, H), (some k, H') => if j = k then |H - H'| else |H| + |A j - A k| + |H'|
  | (some j, H), (none, B) => |H| + |A j - B|
  | (none, B), (some k, H') => |B - A k| + |H'|
  | (none, B), (none, B') => |B - B'|

/-- Spine coordinate of a tree coordinate. -/
def s20base (A : ι → ℝ) : Option ι × ℝ → ℝ
  | (some j, _) => A j
  | (none, B) => B

/-- Height of a tree coordinate. -/
def s20hgt : Option ι × ℝ → ℝ
  | (some _, H) => |H|
  | (none, _) => 0

theorem s20dZ_nonneg (A : ι → ℝ) (z z' : Option ι × ℝ) : 0 ≤ s20dZ A z z' := by
  obtain ⟨_ | j, a⟩ := z <;> obtain ⟨_ | k, b⟩ := z' <;> simp only [s20dZ] <;>
    (try split_ifs) <;> positivity

theorem s20dZ_self (A : ι → ℝ) (z : Option ι × ℝ) : s20dZ A z z = 0 := by
  obtain ⟨_ | j, a⟩ := z <;> simp [s20dZ]

theorem s20dZ_comm (A : ι → ℝ) (z z' : Option ι × ℝ) : s20dZ A z z' = s20dZ A z' z := by
  obtain ⟨_ | j, a⟩ := z <;> obtain ⟨_ | k, b⟩ := z' <;> simp only [s20dZ]
  · exact abs_sub_comm _ _
  · rw [abs_sub_comm]; ring
  · rw [abs_sub_comm]; ring
  · by_cases h : j = k
    · subst h; simp [abs_sub_comm]
    · rw [if_neg h, if_neg (Ne.symm h), abs_sub_comm (A j)]; ring

/-- Off the same pendant the distance splits into heights and the spine part. -/
theorem s20dZ_eq_split (A : ι → ℝ) (z z' : Option ι × ℝ)
    (h : ¬ ∃ j, z.1 = some j ∧ z'.1 = some j) :
    s20dZ A z z' = s20hgt z + |s20base A z - s20base A z'| + s20hgt z' := by
  obtain ⟨_ | j, a⟩ := z <;> obtain ⟨_ | k, b⟩ := z' <;> simp only [s20dZ, s20hgt, s20base]
  · ring
  · ring
  · ring
  · rw [if_neg]
    rintro rfl
    exact h ⟨j, rfl, rfl⟩

theorem s20dZ_le_split (A : ι → ℝ) (z z' : Option ι × ℝ) :
    s20dZ A z z' ≤ s20hgt z + |s20base A z - s20base A z'| + s20hgt z' := by
  by_cases h : ∃ j, z.1 = some j ∧ z'.1 = some j
  · obtain ⟨j, h1, h2⟩ := h
    obtain ⟨z1, a⟩ := z
    obtain ⟨z1', b⟩ := z'
    simp only at h1 h2
    subst h1; subst h2
    simp only [s20dZ, s20hgt, s20base, if_true, sub_self, abs_zero, add_zero]
    exact abs_sub _ _
  · exact (s20dZ_eq_split A z z' h).le

theorem s20dZ_triangle (A : ι → ℝ) (x y z : Option ι × ℝ) :
    s20dZ A x z ≤ s20dZ A x y + s20dZ A y z := by
  obtain ⟨_ | i, a⟩ := x <;> obtain ⟨_ | j, b⟩ := y <;> obtain ⟨_ | k, c⟩ := z <;>
    simp only [s20dZ]
  · exact abs_sub_le a b c
  · linarith [abs_sub_le a b (A k), abs_nonneg c]
  · linarith [abs_sub_le a (A j) c, abs_nonneg b]
  · by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      linarith [abs_sub_abs_le_abs_sub c b, abs_nonneg b, abs_sub_comm b c]
    · rw [if_neg hjk]
      linarith [abs_sub_le a (A j) (A k), abs_nonneg b]
  · linarith [abs_sub_le (A i) b c, abs_nonneg a]
  · by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      linarith [abs_sub a c, abs_nonneg (A i - b), abs_nonneg (b - A i)]
    · rw [if_neg hik]
      linarith [abs_sub_le (A i) b (A k)]
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      linarith [abs_sub_abs_le_abs_sub a b]
    · rw [if_neg hij]
      linarith [abs_sub_le (A i) (A j) c, abs_nonneg b]
  · by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        exact abs_sub_le a b c
      · simp only [hik, ↓reduceIte]
        linarith [abs_sub_abs_le_abs_sub a b]
    · by_cases hjk : j = k
      · subst hjk
        simp only [hij, ↓reduceIte]
        linarith [abs_sub_abs_le_abs_sub c b, abs_sub_comm b c]
      · by_cases hik : i = k
        · subst hik
          simp only [hij, hjk, ↓reduceIte]
          linarith [abs_sub a c, abs_nonneg b, abs_nonneg (A i - A j), abs_nonneg (A j - A i)]
        · simp only [hij, hjk, hik, ↓reduceIte]
          linarith [abs_sub_le (A i) (A j) (A k), abs_nonneg b]

end dZ

/-- The inverse of a continuous injective curve on a compact interval is continuous at
each point: nearby image points have nearby parameters. -/
theorem s20_inverse_near {X : Type*} [MetricSpace X] {P : ℝ → X} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hinj : InjOn P (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ t ∈ Icc a b, dist (P t) (P s) < θ → |t - s| < ε := by
  set K : Set ℝ := Icc a b \ Ioo (s - ε) (s + ε)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have hPK : IsClosed (P '' K) := (hK.image_of_continuousOn (hP.mono sdiff_subset)).isClosed
  have hsK : P s ∉ P '' K := by
    rintro ⟨t, ht, hts⟩
    have := hinj ht.1 hs hts
    subst this
    exact ht.2 ⟨by linarith, by linarith⟩
  obtain ⟨θ, hθ, hball⟩ := Metric.isOpen_iff.mp hPK.isOpen_compl (P s) hsK
  refine ⟨θ, hθ, fun t ht hd => ?_⟩
  by_contra hts
  apply hball (mem_ball.mpr hd)
  refine ⟨t, ⟨ht, fun h => hts ?_⟩, rfl⟩
  rw [abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A point outside a compact set has a ball missing it. -/
theorem s20_exists_ball_avoid {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {x : X} (hx : x ∉ K) : ∃ θ > 0, ∀ y ∈ K, θ ≤ dist y x := by
  obtain ⟨θ, hθ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
  refine ⟨θ, hθ, fun y hy => ?_⟩
  by_contra h
  exact hball (mem_ball.mpr (lt_of_not_ge h)) hy

/-- The caterpillar: a spine arc and finitely many pendant arcs attached to it. -/
structure S20Caterpillar {X : Type*} [MetricSpace X] (E : ExtMetric X) (ι : Type*) where
  L : ℝ
  γ : ℝ → X
  Λ : ℝ → ℝ
  ℓ : ι → ℝ
  ψ : ι → ℝ → X
  μ : ι → ℝ → ℝ
  τ : ι → ℝ
  hL : 0 ≤ L
  hγc : ContinuousOn γ (Icc 0 L)
  hγi : InjOn γ (Icc 0 L)
  hγcurve : E.IsCurve γ 0 L
  hΛ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → E.len γ a b = ENNReal.ofReal (Λ b - Λ a)
  hΛm : MonotoneOn Λ (Icc 0 L)
  hΛc : ContinuousOn Λ (Icc 0 L)
  hℓ : ∀ j, 0 ≤ ℓ j
  hψc : ∀ j, ContinuousOn (ψ j) (Icc 0 (ℓ j))
  hψi : ∀ j, InjOn (ψ j) (Icc 0 (ℓ j))
  hψcurve : ∀ j, E.IsCurve (ψ j) 0 (ℓ j)
  hμ : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ ℓ j → E.len (ψ j) a b = ENNReal.ofReal (μ j b - μ j a)
  hμ0 : ∀ j, μ j 0 = 0
  hμm : ∀ j, MonotoneOn (μ j) (Icc 0 (ℓ j))
  hμc : ∀ j, ContinuousOn (μ j) (Icc 0 (ℓ j))
  hτ : ∀ j, τ j ∈ Icc 0 L
  hψ0 : ∀ j, ψ j 0 = γ (τ j)
  hoff : ∀ j, ∀ σ ∈ Ioc 0 (ℓ j), ∀ a ∈ Icc 0 L, ψ j σ ≠ γ a
  hdisj : ∀ j k, j ≠ k → ∀ σ ∈ Ioc 0 (ℓ j), ∀ σ' ∈ Ioc 0 (ℓ k), ψ j σ ≠ ψ k σ'

namespace S20Caterpillar

variable {X : Type*} [MetricSpace X] {E : ExtMetric X} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (C : S20Caterpillar E ι)

/-- The carrier of the tree. -/
def T : Set X := C.γ '' Icc 0 C.L ∪ ⋃ j, C.ψ j '' Icc 0 (C.ℓ j)

/-- Attachment coordinates. -/
def A (j : ι) : ℝ := C.Λ (C.τ j)

open Classical in
/-- Tree coordinates of a point. -/
def tc (x : X) : Option ι × ℝ :=
  if h : ∃ p : ι × ℝ, p.2 ∈ Ioc 0 (C.ℓ p.1) ∧ C.ψ p.1 p.2 = x then
    (some h.choose.1, C.μ h.choose.1 h.choose.2)
  else if h' : ∃ a ∈ Icc 0 C.L, C.γ a = x then (none, C.Λ h'.choose) else (none, 0)

/-- The tree distance. -/
def dT (x y : X) : ℝ := s20dZ C.A (C.tc x) (C.tc y)

theorem tc_pend {j : ι} {σ : ℝ} (hσ : σ ∈ Ioc 0 (C.ℓ j)) :
    C.tc (C.ψ j σ) = (some j, C.μ j σ) := by
  classical
  have h : ∃ p : ι × ℝ, p.2 ∈ Ioc 0 (C.ℓ p.1) ∧ C.ψ p.1 p.2 = C.ψ j σ := ⟨(j, σ), hσ, rfl⟩
  have key : ∀ p : ι × ℝ, p.2 ∈ Ioc 0 (C.ℓ p.1) → C.ψ p.1 p.2 = C.ψ j σ → p = (j, σ) := by
    rintro ⟨k, s⟩ hs hψ
    simp only at hs hψ
    have hk : k = j := by
      by_contra hne
      exact C.hdisj _ _ hne _ hs _ hσ hψ
    subst hk
    rw [C.hψi k (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self hσ) hψ]
  unfold tc
  rw [dif_pos h, key _ h.choose_spec.1 h.choose_spec.2]

theorem tc_spine {a : ℝ} (ha : a ∈ Icc 0 C.L) : C.tc (C.γ a) = (none, C.Λ a) := by
  classical
  have h : ¬ ∃ p : ι × ℝ, p.2 ∈ Ioc 0 (C.ℓ p.1) ∧ C.ψ p.1 p.2 = C.γ a := by
    rintro ⟨⟨j, σ⟩, hσ, hψ⟩
    exact C.hoff j σ hσ a ha hψ
  have h' : ∃ b ∈ Icc 0 C.L, C.γ b = C.γ a := ⟨a, ha, rfl⟩
  unfold tc
  rw [dif_neg h, dif_pos h']
  have := C.hγi h'.choose_spec.1 ha h'.choose_spec.2
  rw [this]

theorem tc_some {x : X} {j : ι} {H : ℝ} (hx : C.tc x = (some j, H)) :
    ∃ σ ∈ Ioc 0 (C.ℓ j), C.ψ j σ = x ∧ H = C.μ j σ := by
  classical
  unfold tc at hx
  split_ifs at hx with h h'
  · simp only [Prod.mk.injEq, Option.some.injEq] at hx
    obtain ⟨hj, hH⟩ := hx
    have hp := h.choose_spec
    refine ⟨h.choose.2, hj ▸ hp.1, hj ▸ hp.2, ?_⟩
    rw [← hH, hj]
  · simp at hx
  · simp at hx

/-- Points of the tree are spine points or off-spine pendant points. -/
theorem mem_T_cases {x : X} (hx : x ∈ C.T) :
    (∃ a ∈ Icc 0 C.L, x = C.γ a) ∨ ∃ j, ∃ σ ∈ Ioc 0 (C.ℓ j), x = C.ψ j σ := by
  rcases hx with ⟨a, ha, rfl⟩ | hx
  · exact Or.inl ⟨a, ha, rfl⟩
  · obtain ⟨j, ⟨σ, hσ, rfl⟩⟩ := mem_iUnion.mp hx
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · subst h0
      exact Or.inl ⟨C.τ j, C.hτ j, C.hψ0 j⟩
    · exact Or.inr ⟨j, σ, ⟨hpos, hσ.2⟩, rfl⟩

theorem spine_mem_T {a : ℝ} (ha : a ∈ Icc 0 C.L) : C.γ a ∈ C.T :=
  Or.inl ⟨a, ha, rfl⟩

theorem pend_mem_T {j : ι} {σ : ℝ} (hσ : σ ∈ Icc 0 (C.ℓ j)) : C.ψ j σ ∈ C.T :=
  Or.inr (mem_iUnion.mpr ⟨j, σ, hσ, rfl⟩)

theorem isCompact_T : IsCompact C.T :=
  (isCompact_Icc.image_of_continuousOn C.hγc).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (C.hψc j))

theorem dT_nonneg (x y : X) : 0 ≤ C.dT x y := s20dZ_nonneg _ _ _

theorem dT_comm (x y : X) : C.dT x y = C.dT y x := s20dZ_comm _ _ _

theorem dT_self (x : X) : C.dT x x = 0 := s20dZ_self _ _

theorem dT_triangle (x y z : X) : C.dT x z ≤ C.dT x y + C.dT y z := s20dZ_triangle _ _ _ _

theorem μ_nonneg {j : ι} {σ : ℝ} (hσ : σ ∈ Icc 0 (C.ℓ j)) : 0 ≤ C.μ j σ := by
  have := C.hμm j ⟨le_rfl, C.hℓ j⟩ hσ hσ.1
  rwa [C.hμ0 j] at this

theorem dT_spine {a b : ℝ} (ha : a ∈ Icc 0 C.L) (hb : b ∈ Icc 0 C.L) :
    C.dT (C.γ a) (C.γ b) = |C.Λ a - C.Λ b| := by
  simp only [dT, C.tc_spine ha, C.tc_spine hb, s20dZ]

/-! ### Actual routes -/

/-- An actual route in the tree of original length at most `r`. -/
def Route (x y : X) (r : ℝ) : Prop :=
  ∃ Q : Path (E.pt x) (E.pt y), (∀ t, E.val (Q t) ∈ C.T) ∧ pathLength Q ≤ ENNReal.ofReal r

theorem Route.trans {x y z : X} {r r' : ℝ} (h : C.Route x y r) (h' : C.Route y z r')
    (hr : 0 ≤ r) (hr' : 0 ≤ r') : C.Route x z (r + r') := by
  obtain ⟨P, hPT, hPl⟩ := h
  obtain ⟨Q, hQT, hQl⟩ := h'
  refine ⟨P.trans Q, ?_, ?_⟩
  · intro t
    have ht : (P.trans Q) t ∈ range (P.trans Q) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu ▸ hPT u
    · exact hu ▸ hQT u
  · rw [pathLength_trans, ENNReal.ofReal_add hr hr']
    exact add_le_add hPl hQl

theorem Route.symm {x y : X} {r : ℝ} (h : C.Route x y r) : C.Route y x r := by
  obtain ⟨P, hPT, hPl⟩ := h
  exact ⟨P.symm, fun t => hPT _, by rw [pathLength_symm]; exact hPl⟩

theorem Route.mono {x y : X} {r r' : ℝ} (h : C.Route x y r) (hrr : r ≤ r') : C.Route x y r' := by
  obtain ⟨P, hPT, hPl⟩ := h
  exact ⟨P, hPT, hPl.trans (ENNReal.ofReal_le_ofReal hrr)⟩

theorem route_spine {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.L) :
    C.Route (C.γ a) (C.γ b) (C.Λ b - C.Λ a) := by
  obtain ⟨Q, hQl, hQr⟩ := exists_path_of_curve (P := E.pt ∘ C.γ) hab
    (C.hγcurve.2.mono (Icc_subset_Icc ha hb))
  refine ⟨Q, fun t => ?_, ?_⟩
  · obtain ⟨u, hu, hQu⟩ := hQr (mem_range_self t)
    rw [← hQu]
    exact C.spine_mem_T ⟨ha.trans hu.1, hu.2.trans hb⟩
  · rw [hQl]
    exact (C.hΛ a b ha hab hb).le

theorem route_spine' {a b : ℝ} (ha : a ∈ Icc 0 C.L) (hb : b ∈ Icc 0 C.L) :
    C.Route (C.γ a) (C.γ b) |C.Λ a - C.Λ b| := by
  rcases le_total a b with hab | hba
  · have h := C.route_spine ha.1 hab hb.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (C.hΛm ha hb hab))]
    exact h
  · have h := (C.route_spine hb.1 hba ha.2).symm
    rw [abs_of_nonneg (sub_nonneg.mpr (C.hΛm hb ha hba))]
    exact h

theorem route_pend (j : ι) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.ℓ j) :
    C.Route (C.ψ j a) (C.ψ j b) (C.μ j b - C.μ j a) := by
  obtain ⟨Q, hQl, hQr⟩ := exists_path_of_curve (P := E.pt ∘ C.ψ j) hab
    ((C.hψcurve j).2.mono (Icc_subset_Icc ha hb))
  refine ⟨Q, fun t => ?_, ?_⟩
  · obtain ⟨u, hu, hQu⟩ := hQr (mem_range_self t)
    rw [← hQu]
    exact C.pend_mem_T ⟨ha.trans hu.1, hu.2.trans hb⟩
  · rw [hQl]
    exact (C.hμ j a b ha hab hb).le

theorem route_pend' (j : ι) {a b : ℝ} (ha : a ∈ Icc 0 (C.ℓ j)) (hb : b ∈ Icc 0 (C.ℓ j)) :
    C.Route (C.ψ j a) (C.ψ j b) |C.μ j a - C.μ j b| := by
  rcases le_total a b with hab | hba
  · have h := C.route_pend j ha.1 hab hb.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((C.hμm j) ha hb hab))]
    exact h
  · have h := (C.route_pend j hb.1 hba ha.2).symm
    rw [abs_of_nonneg (sub_nonneg.mpr ((C.hμm j) hb ha hba))]
    exact h

/-- From an off-spine pendant point down to its attachment point. -/
theorem route_down {j : ι} {σ : ℝ} (hσ : σ ∈ Ioc 0 (C.ℓ j)) :
    C.Route (C.ψ j σ) (C.γ (C.τ j)) |C.μ j σ| := by
  have h := (C.route_pend j le_rfl hσ.1.le hσ.2).symm
  rw [C.hψ0 j, C.hμ0 j, sub_zero] at h
  rw [abs_of_nonneg (C.μ_nonneg (Ioc_subset_Icc_self hσ))]
  exact h

/-- Every two tree points are joined by an actual route of length at most `dT`. -/
theorem routes {x y : X} (hx : x ∈ C.T) (hy : y ∈ C.T) : C.Route x y (C.dT x y) := by
  have hAτ : ∀ j, C.τ j ∈ Icc 0 C.L := C.hτ
  rcases C.mem_T_cases hx with ⟨a, ha, rfl⟩ | ⟨j, σ, hσ, rfl⟩ <;>
    rcases C.mem_T_cases hy with ⟨b, hb, rfl⟩ | ⟨k, σ', hσ', rfl⟩
  · rw [C.dT_spine ha hb]
    exact C.route_spine' ha hb
  · simp only [dT, C.tc_spine ha, C.tc_pend hσ', s20dZ, A]
    exact Route.trans C (C.route_spine' ha (hAτ k)) (Route.symm C (C.route_down hσ')) (abs_nonneg _)
      (abs_nonneg _)
  · simp only [dT, C.tc_spine hb, C.tc_pend hσ, s20dZ, A]
    exact Route.trans C (C.route_down hσ) (C.route_spine' (hAτ j) hb) (abs_nonneg _) (abs_nonneg _)
  · simp only [dT, C.tc_pend hσ, C.tc_pend hσ', s20dZ, A]
    split_ifs with hjk
    · subst hjk
      exact C.route_pend' j (Ioc_subset_Icc_self hσ) (Ioc_subset_Icc_self hσ')
    · exact Route.trans C (Route.trans C (C.route_down hσ) (C.route_spine' (hAτ j) (hAτ k))
        (abs_nonneg _) (abs_nonneg _)) (Route.symm C (C.route_down hσ')) (by positivity)
        (abs_nonneg _)

/-- The internal distance in any region containing the tree is at most `dT`. -/
theorem internal_le_dT {U : Set X} (hTU : C.T ⊆ U) {x y : X} (hx : x ∈ C.T) (hy : y ∈ C.T) :
    E.internal U (⟨x, hTU hx⟩, ⟨y, hTU hy⟩) ≤ ENNReal.ofReal (C.dT x y) := by
  obtain ⟨Q, hQT, hQl⟩ := C.routes hx hy
  refine le_trans ?_ hQl
  exact internalEDist_le_pathLength Q fun t => ⟨E.val (Q t), hTU (hQT t), rfl⟩

/-! ### Near-diagonal continuity -/

/-- Tree points near an off-spine pendant point lie on the same pendant, away from its
attachment. -/
theorem near_pend_local {j : ι} {σ : ℝ} (hσ : σ ∈ Ioc 0 (C.ℓ j)) :
    ∃ θ > 0, ∀ y ∈ C.T, dist y (C.ψ j σ) < θ →
      ∃ σ' ∈ Ioc (σ / 2) (C.ℓ j), y = C.ψ j σ' := by
  set F : Set X := C.γ '' Icc 0 C.L ∪ (⋃ k ∈ ({j}ᶜ : Set ι), C.ψ k '' Icc 0 (C.ℓ k)) ∪
    C.ψ j '' Icc 0 (σ / 2)
  have hF : IsCompact F := by
    refine ((isCompact_Icc.image_of_continuousOn C.hγc).union ?_).union
      (isCompact_Icc.image_of_continuousOn ((C.hψc j).mono
        (Icc_subset_Icc le_rfl (by linarith [hσ.1, hσ.2]))))
    exact (Set.toFinite _).isCompact_biUnion fun k _ =>
      isCompact_Icc.image_of_continuousOn (C.hψc k)
  have hxF : C.ψ j σ ∉ F := by
    rintro ((⟨a, ha, h⟩ | h) | ⟨σ', hσ', h⟩)
    · exact C.hoff j σ hσ a ha h.symm
    · obtain ⟨k, hk, σ', hσ', h⟩ := by simpa only [mem_iUnion, exists_prop] using h
      rcases eq_or_lt_of_le hσ'.1 with h0 | hpos
      · subst h0
        rw [C.hψ0 k] at h
        exact C.hoff j σ hσ _ (C.hτ k) h.symm
      · exact C.hdisj k j hk _ ⟨hpos, hσ'.2⟩ σ hσ h
    · have := C.hψi j ⟨hσ'.1, hσ'.2.trans (by linarith [hσ.1, hσ.2])⟩
        (Ioc_subset_Icc_self hσ) h
      linarith [hσ'.2, hσ.1]
  obtain ⟨θ, hθ, hfar⟩ := s20_exists_ball_avoid hF hxF
  refine ⟨θ, hθ, fun y hy hyd => ?_⟩
  have hyF : y ∉ F := fun h => absurd (hfar y h) (not_le.mpr hyd)
  rcases hy with hy | hy
  · exact absurd (Or.inl (Or.inl hy)) hyF
  · obtain ⟨k, ⟨σ', hσ', rfl⟩⟩ := mem_iUnion.mp hy
    by_cases hkj : k = j
    · subst hkj
      refine ⟨σ', ⟨?_, hσ'.2⟩, rfl⟩
      by_contra hle
      exact hyF (Or.inr ⟨σ', ⟨hσ'.1, not_lt.mp hle⟩, rfl⟩)
    · exact absurd (Or.inl (Or.inr (by
        simp only [mem_iUnion, exists_prop]
        exact ⟨k, hkj, σ', hσ', rfl⟩))) hyF

/-- Tree points near a spine point are spine points or lie on pendants attached there. -/
theorem near_spine_local {a : ℝ} (ha : a ∈ Icc 0 C.L) :
    ∃ θ > 0, ∀ y ∈ C.T, dist y (C.γ a) < θ →
      (∃ b ∈ Icc 0 C.L, y = C.γ b) ∨ ∃ k, C.τ k = a ∧ ∃ σ ∈ Ioc 0 (C.ℓ k), y = C.ψ k σ := by
  set F : Set X := ⋃ (k : ι) (_ : C.τ k ≠ a), C.ψ k '' Icc 0 (C.ℓ k)
  have hF : IsCompact F := isCompact_iUnion fun k => isCompact_iUnion fun _ =>
    isCompact_Icc.image_of_continuousOn (C.hψc k)
  have hxF : C.γ a ∉ F := by
    intro h
    obtain ⟨k, hk, σ, hσ, h⟩ := mem_iUnion₂.mp h
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · subst h0
      rw [C.hψ0 k] at h
      exact hk (C.hγi (C.hτ k) ha h)
    · exact C.hoff k σ ⟨hpos, hσ.2⟩ a ha h
  obtain ⟨θ, hθ, hfar⟩ := s20_exists_ball_avoid hF hxF
  refine ⟨θ, hθ, fun y hy hyd => ?_⟩
  rcases C.mem_T_cases hy with h | ⟨k, σ, hσ, rfl⟩
  · exact Or.inl h
  · by_cases hk : C.τ k = a
    · exact Or.inr ⟨k, hk, σ, hσ, rfl⟩
    · exact absurd (hfar _ (mem_iUnion₂.mpr ⟨k, hk, σ, Ioc_subset_Icc_self hσ, rfl⟩))
        (not_le.mpr hyd)

/-- Continuity of `Λ` at a point, in parameter form. -/
theorem Λ_near {a : ℝ} (ha : a ∈ Icc 0 C.L) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ b ∈ Icc 0 C.L, dist (C.γ b) (C.γ a) < θ → |C.Λ b - C.Λ a| < ε := by
  obtain ⟨δ, hδ, hΛ⟩ := Metric.continuousOn_iff.mp C.hΛc a ha ε hε
  obtain ⟨θ, hθ, hinv⟩ := s20_inverse_near C.hγc C.hγi ha hδ
  refine ⟨θ, hθ, fun b hb hd => ?_⟩
  have := hΛ b hb (by rw [Real.dist_eq]; exact hinv b hb hd)
  rwa [Real.dist_eq] at this

theorem μ_near (j : ι) {σ : ℝ} (hσ : σ ∈ Icc 0 (C.ℓ j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ σ' ∈ Icc 0 (C.ℓ j), dist (C.ψ j σ') (C.ψ j σ) < θ →
      |C.μ j σ' - C.μ j σ| < ε := by
  obtain ⟨δ, hδ, hμ⟩ := Metric.continuousOn_iff.mp (C.hμc j) σ hσ ε hε
  obtain ⟨θ, hθ, hinv⟩ := s20_inverse_near (C.hψc j) (C.hψi j) hσ hδ
  refine ⟨θ, hθ, fun b hb hd => ?_⟩
  have := hμ b hb (by rw [Real.dist_eq]; exact hinv b hb hd)
  rwa [Real.dist_eq] at this

/-- Near-diagonal continuity of the tree distance. -/
theorem near (x : X) (hx : x ∈ C.T) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ y ∈ C.T, dist y x < θ → C.dT y x < ε := by
  classical
  rcases C.mem_T_cases hx with ⟨a, ha, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · obtain ⟨θ₁, hθ₁, hloc⟩ := C.near_spine_local ha
    obtain ⟨θ₂, hθ₂, hΛ⟩ := C.Λ_near ha hε
    have hk : ∀ k, ∃ θ > 0, C.τ k = a → ∀ σ' ∈ Icc 0 (C.ℓ k),
        dist (C.ψ k σ') (C.ψ k 0) < θ → |C.μ k σ' - C.μ k 0| < ε :=
      fun k => by
        obtain ⟨θ, hθ, h⟩ := C.μ_near k ⟨le_rfl, C.hℓ k⟩ hε
        exact ⟨θ, hθ, fun _ => h⟩
    choose θk hθk hθkp using hk
    obtain ⟨θ₃, hθ₃, hθ₃le⟩ : ∃ θ₃ > 0, ∀ k, θ₃ ≤ θk k := by
      rcases isEmpty_or_nonempty ι with h | h
      · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
      · obtain ⟨k₀, hk₀⟩ := Finite.exists_min θk
        exact ⟨θk k₀, hθk k₀, hk₀⟩
    refine ⟨min θ₁ (min θ₂ θ₃), lt_min hθ₁ (lt_min hθ₂ hθ₃), fun y hy hyd => ?_⟩
    rcases hloc y hy (hyd.trans_le (min_le_left _ _)) with ⟨b, hb, rfl⟩ | ⟨k, hka, σ', hσ', rfl⟩
    · rw [C.dT_spine hb ha]
      exact hΛ b hb (hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · simp only [dT, C.tc_pend hσ', C.tc_spine ha, s20dZ, A, hka, sub_self, abs_zero, add_zero]
      have := hθkp k hka σ' (Ioc_subset_Icc_self hσ') (by
        rw [C.hψ0 k, hka]
        exact hyd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (hθ₃le k))))
      rwa [C.hμ0 k, sub_zero] at this
  · obtain ⟨θ₁, hθ₁, hloc⟩ := C.near_pend_local hσ
    obtain ⟨θ₂, hθ₂, hμ⟩ := C.μ_near j (Ioc_subset_Icc_self hσ) hε
    refine ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, fun y hy hyd => ?_⟩
    obtain ⟨σ', hσ', rfl⟩ := hloc y hy (hyd.trans_le (min_le_left _ _))
    have hσ'' : σ' ∈ Ioc 0 (C.ℓ j) := ⟨by linarith [hσ'.1, hσ.1], hσ'.2⟩
    simp only [dT, C.tc_pend hσ'', C.tc_pend hσ, s20dZ, if_true]
    exact hμ σ' (Ioc_subset_Icc_self hσ'') (hyd.trans_le (min_le_right _ _))

end S20Caterpillar

/-- The inverse modulus (13.36) for any tree distance with the triangle inequality and
near-diagonal continuity on a compact carrier, from lower semicontinuity and separation
of `E`. -/
theorem s20_modulus_of_near {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (hElsc : LowerSemicontinuous (fun p : X × X => E p)) {T : Set X} (hT : IsCompact T)
    (dT : X → X → ℝ) (hcomm : ∀ x y, dT x y = dT y x)
    (htri : ∀ x y z, dT x z ≤ dT x y + dT y z)
    (hnear : ∀ x ∈ T, ∀ ε > 0, ∃ θ > 0, ∀ y ∈ T, dist y x < θ → dT y x < ε) :
    ∀ ε > 0, ∃ ζ > 0, ∀ x ∈ T, ∀ y ∈ T, E (x, y) < ENNReal.ofReal ζ → dT x y < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ p : X × X, p ∈ T ×ˢ T ∧
      E p < ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ ε ≤ dT p.1 p.2 := by
    intro n
    obtain ⟨x, hx, y, hy, hE, hd⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), ⟨hx, hy⟩, hE, hd⟩
  choose p hpT hpE hpd using hseq
  obtain ⟨q, hqT, φ, hφ, hlim⟩ := (hT.prod hT).tendsto_subseq hpT
  -- the limit is on the diagonal
  have hdiag : q.1 = q.2 := by
    by_contra hne
    have hpos : 0 < E q := by
      rw [pos_iff_ne_zero]
      intro h0
      exact hne ((E.eq_zero_iff _ _).mp h0)
    obtain ⟨c, hc0, hcq⟩ := exists_between hpos
    have hev : ∀ᶠ n in atTop, c < E (p (φ n)) := hlim.eventually (hElsc q c hcq)
    have hsmall : ∀ᶠ n in atTop, ENNReal.ofReal (1 / ((φ n : ℝ) + 1)) < c := by
      have hc' : c ≠ 0 := hc0.ne'
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ENNReal.ofReal (1 / ((N : ℝ) + 1)) < c := by
        rcases eq_or_ne c ⊤ with htop | htop
        · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · have hcr : 0 < c.toReal := ENNReal.toReal_pos hc' htop
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hcr
          refine ⟨N, ?_⟩
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hcr).mpr hN
      filter_upwards [eventually_ge_atTop N] with n hn
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hN
      have hφn : (N : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨n, h1, h2⟩ := (hev.and hsmall).exists
    exact absurd ((hpE (φ n)).trans h2) (not_lt.mpr h1.le)
  obtain ⟨θ, hθ, hθn⟩ := hnear q.1 hqT.1 (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ n in atTop, dist (p (φ n)).1 q.1 < θ :=
    ((continuous_fst.tendsto q).comp hlim).eventually (Metric.ball_mem_nhds _ hθ)
  have h2 : ∀ᶠ n in atTop, dist (p (φ n)).2 q.1 < θ := by
    have := ((continuous_snd.tendsto q).comp hlim).eventually (Metric.ball_mem_nhds _ hθ)
    rw [← hdiag] at this
    exact this
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hA := hθn _ (hpT (φ n)).1 hn1
  have hB := hθn _ (hpT (φ n)).2 hn2
  have := htri (p (φ n)).1 q.1 (p (φ n)).2
  rw [hcomm q.1] at this
  have := hpd (φ n)
  linarith

end PositiveQMetric
