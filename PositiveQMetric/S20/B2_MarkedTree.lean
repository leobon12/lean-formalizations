import PositiveQMetric.S20.B2_Caterpillar
import PositiveQMetric.S20.FixedChoices

/-!
# The protected tree of SV-20.10 as an `S20MarkedTree`

SV-20.10 (paper p. 92, text lines 4827–4844), statement (13.35), and the interface
`S20MarkedTree` consumed by SV-20.20 (`exists_depth_uniform_restoration`) and by
`s20_exists_fixed_choices`.

A *marked caterpillar* is a caterpillar (`S20Caterpillar`) with finitely many protected
middles `γ([s m, t m])` on its spine, away from every attachment point, satisfying the
strict mark tests `Λ(t) - Λ(s) < c₀ a`, `a < D(γ s, γ t)`, short pendants (`< g`), and the
spine gap bound: a spine interval containing no full middle has length `< g`.

Every mark is used in both orientations (index `κ ⊕ κ`): the branch form of (13.35) in
`S20MarkedTree.unmarked` is oriented, and a route from `x` to `y` containing a full middle
traversed backwards must be excluded too. With these marks, a route containing no full
middle has length `< 3g` (two pendant pieces and a spine piece meeting at most two
gaps), hence internal distance `< δtree` whenever `3g ≤ δtree`.

The output includes every side condition of `s20_exists_fixed_choices` that concerns the
tree: compact branches, `Lu ∩ Ru ⊆ {u}`, `v ∉ Lu`, `u ≠ v`, and the near property of `dT`
at the cuts in sup-norm boxes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- A caterpillar with protected marks on its spine. -/
structure S20MarkedCaterpillar {d : ℕ} (E D : ExtMetric (Space d)) (ι : Type*) (κ : Type)
    (c₀ g : ℝ) extends S20Caterpillar E ι where
  s : κ → ℝ
  t : κ → ℝ
  a : κ → ℝ
  hs : ∀ m, 0 ≤ s m
  hst : ∀ m, s m < t m
  ht : ∀ m, t m ≤ L
  hτm : ∀ j m, τ j ∉ Icc (s m) (t m)
  hmark_len : ∀ m, Λ (t m) - Λ (s m) < c₀ * a m
  hmark_low : ∀ m, ENNReal.ofReal (a m) < D (γ (s m), γ (t m))
  ha : ∀ m, 0 < a m
  hg : 0 < g
  hgap : ∀ b₁ b₂, 0 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ L → (∀ m, ¬ (b₁ ≤ s m ∧ t m ≤ b₂)) →
    Λ b₂ - Λ b₁ < g
  hshort : ∀ j, μ j (ℓ j) < g

namespace S20Caterpillar

variable {X : Type*} [MetricSpace X] {E : ExtMetric X} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (C : S20Caterpillar E ι)

/-- The branch of the tree over a set `S` of spine parameters. -/
def Br (S : Set ℝ) : Set X :=
  C.γ '' (Icc 0 C.L ∩ S) ∪ ⋃ (j : ι) (_ : C.τ j ∈ S), C.ψ j '' Icc 0 (C.ℓ j)

theorem Br_sub_T (S : Set ℝ) : C.Br S ⊆ C.T := by
  rintro x (⟨b, hb, rfl⟩ | hx)
  · exact C.spine_mem_T hb.1
  · obtain ⟨j, -, σ, hσ, rfl⟩ := mem_iUnion₂.mp hx
    exact C.pend_mem_T hσ

theorem Br_mono {S S' : Set ℝ} (h : S ⊆ S') : C.Br S ⊆ C.Br S' := by
  rintro x (⟨b, hb, rfl⟩ | hx)
  · exact Or.inl ⟨b, ⟨hb.1, h hb.2⟩, rfl⟩
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨j, h hj, hxj⟩)

theorem isCompact_Br {S : Set ℝ} (hS : IsClosed S) : IsCompact (C.Br S) :=
  ((isCompact_Icc.inter_right hS).image_of_continuousOn (C.hγc.mono inter_subset_left)).union
    (isCompact_iUnion fun j => isCompact_iUnion fun _ =>
      isCompact_Icc.image_of_continuousOn (C.hψc j))

theorem spine_mem_Br {S : Set ℝ} {b : ℝ} (hb : b ∈ Icc 0 C.L) (hbS : b ∈ S) :
    C.γ b ∈ C.Br S := Or.inl ⟨b, ⟨hb, hbS⟩, rfl⟩

/-- A spine point lies in a branch only over its own parameter. -/
theorem mem_Br_spine {S : Set ℝ} {b : ℝ} (hb : b ∈ Icc 0 C.L) (h : C.γ b ∈ C.Br S) : b ∈ S := by
  rcases h with ⟨b', hb', hγ⟩ | hx
  · rw [← C.hγi hb'.1 hb hγ]
    exact hb'.2
  · obtain ⟨j, hj, σ, hσ, hψ⟩ := mem_iUnion₂.mp hx
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · subst h0
      rw [C.hψ0 j] at hψ
      rw [← C.hγi (C.hτ j) hb hψ]
      exact hj
    · exact absurd hψ (C.hoff j σ ⟨hpos, hσ.2⟩ b hb)

/-- An off-spine pendant point lies in a branch only over its attachment parameter. -/
theorem mem_Br_some {S : Set ℝ} {x : X} (hx : x ∈ C.Br S) {j : ι} {H : ℝ}
    (htc : C.tc x = (some j, H)) : C.τ j ∈ S := by
  obtain ⟨σ, hσ, rfl, -⟩ := C.tc_some htc
  rcases hx with ⟨b, hb, hγ⟩ | hx
  · exact absurd hγ.symm (C.hoff j σ hσ b hb.1)
  · obtain ⟨k, hk, σ', hσ', hψ⟩ := mem_iUnion₂.mp hx
    rcases eq_or_lt_of_le hσ'.1 with h0 | hpos
    · subst h0
      rw [C.hψ0 k] at hψ
      exact absurd hψ.symm (C.hoff j σ hσ _ (C.hτ k))
    · by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact absurd hψ (C.hdisj k j hkj σ' ⟨hpos, hσ'.2⟩ σ hσ)

/-- The spine coordinate of a branch point is the `Λ`-value of a parameter in the branch. -/
theorem mem_Br_base {S : Set ℝ} {x : X} (hx : x ∈ C.Br S) :
    ∃ b ∈ Icc 0 C.L ∩ S, s20base C.A (C.tc x) = C.Λ b := by
  rcases hx with ⟨b, hb, rfl⟩ | hx
  · exact ⟨b, hb, by rw [C.tc_spine hb.1]; rfl⟩
  · obtain ⟨j, hj, σ, hσ, rfl⟩ := mem_iUnion₂.mp hx
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · subst h0
      refine ⟨C.τ j, ⟨C.hτ j, hj⟩, ?_⟩
      rw [C.hψ0 j, C.tc_spine (C.hτ j)]
      rfl
    · exact ⟨C.τ j, ⟨C.hτ j, hj⟩, by rw [C.tc_pend ⟨hpos, hσ.2⟩]; rfl⟩

/-- Every tree point has a spine parameter: its base, and it lies in every branch over a
set containing that parameter. -/
theorem exists_spinePar {x : X} (hx : x ∈ C.T) :
    ∃ b ∈ Icc 0 C.L, s20base C.A (C.tc x) = C.Λ b ∧ ∀ S : Set ℝ, b ∈ S → x ∈ C.Br S := by
  rcases C.mem_T_cases hx with ⟨b, hb, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · exact ⟨b, hb, by rw [C.tc_spine hb]; rfl, fun S hS => C.spine_mem_Br hb hS⟩
  · exact ⟨C.τ j, C.hτ j, by rw [C.tc_pend hσ]; rfl, fun S hS =>
      Or.inr (mem_iUnion₂.mpr ⟨j, hS, σ, Ioc_subset_Icc_self hσ, rfl⟩)⟩

/-- Heights are below the pendant bound. -/
theorem hgt_lt {g : ℝ} (hg : 0 < g) (hshort : ∀ j, C.μ j (C.ℓ j) < g) {x : X} (hx : x ∈ C.T) :
    s20hgt (C.tc x) < g := by
  rcases C.mem_T_cases hx with ⟨b, hb, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · rw [C.tc_spine hb]
    exact hg
  · rw [C.tc_pend hσ]
    simp only [s20hgt]
    rw [abs_of_nonneg (C.μ_nonneg (Ioc_subset_Icc_self hσ))]
    exact lt_of_le_of_lt (C.hμm j (Ioc_subset_Icc_self hσ) ⟨C.hℓ j, le_rfl⟩ hσ.2) (hshort j)

/-- Tails through a cut are dominated by the whole route (ordered version). -/
theorem cut_mono_le {c : ℝ} (hc : c ∈ Icc 0 C.L) (hτc : ∀ j, C.τ j ≠ c)
    {x y : X} (hx : x ∈ C.Br (Iic c)) (hy : y ∈ C.Br (Ici c)) :
    C.dT x (C.γ c) ≤ C.dT x y := by
  have hns : ¬ ∃ j, (C.tc x).1 = some j ∧ (C.tc y).1 = some j := by
    rintro ⟨j, h1, h2⟩
    have e1 : C.tc x = (some j, (C.tc x).2) := Prod.ext h1 rfl
    have e2 : C.tc y = (some j, (C.tc y).2) := Prod.ext h2 rfl
    have := le_antisymm (mem_Iic.mp (C.mem_Br_some hx e1)) (mem_Ici.mp (C.mem_Br_some hy e2))
    exact hτc j this
  have hns' : ¬ ∃ j, (C.tc x).1 = some j ∧ (C.tc (C.γ c)).1 = some j := by
    rintro ⟨j, -, h2⟩
    rw [C.tc_spine hc] at h2
    simp at h2
  simp only [dT]
  rw [s20dZ_eq_split _ _ _ hns, s20dZ_eq_split _ _ _ hns', C.tc_spine hc]
  obtain ⟨b₁, hb₁, hb₁e⟩ := C.mem_Br_base hx
  obtain ⟨b₂, hb₂, hb₂e⟩ := C.mem_Br_base hy
  rw [hb₁e, hb₂e]
  have e0 : s20base C.A ((none, C.Λ c) : Option ι × ℝ) = C.Λ c := rfl
  have e1 : s20hgt ((none, C.Λ c) : Option ι × ℝ) = 0 := rfl
  rw [e0, e1]
  have h1 : C.Λ b₁ ≤ C.Λ c := C.hΛm hb₁.1 hc hb₁.2
  have h2 : C.Λ c ≤ C.Λ b₂ := C.hΛm hc hb₂.1 hb₂.2
  have : |C.Λ b₁ - C.Λ c| ≤ |C.Λ b₁ - C.Λ b₂| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hh : 0 ≤ s20hgt (C.tc y) := by
    rcases C.tc y with ⟨_ | _, _⟩ <;> simp [s20hgt]
  linarith

/-- Tails through a cut are dominated by the whole route (reversed version). -/
theorem cut_mono_ge {c : ℝ} (hc : c ∈ Icc 0 C.L) (hτc : ∀ j, C.τ j ≠ c)
    {x y : X} (hx : x ∈ C.Br (Ici c)) (hy : y ∈ C.Br (Iic c)) :
    C.dT x (C.γ c) ≤ C.dT x y := by
  have hns : ¬ ∃ j, (C.tc x).1 = some j ∧ (C.tc y).1 = some j := by
    rintro ⟨j, h1, h2⟩
    have e1 : C.tc x = (some j, (C.tc x).2) := Prod.ext h1 rfl
    have e2 : C.tc y = (some j, (C.tc y).2) := Prod.ext h2 rfl
    have := le_antisymm (mem_Iic.mp (C.mem_Br_some hy e2)) (mem_Ici.mp (C.mem_Br_some hx e1))
    exact hτc j this
  have hns' : ¬ ∃ j, (C.tc x).1 = some j ∧ (C.tc (C.γ c)).1 = some j := by
    rintro ⟨j, -, h2⟩
    rw [C.tc_spine hc] at h2
    simp at h2
  simp only [dT]
  rw [s20dZ_eq_split _ _ _ hns, s20dZ_eq_split _ _ _ hns', C.tc_spine hc]
  obtain ⟨b₁, hb₁, hb₁e⟩ := C.mem_Br_base hx
  obtain ⟨b₂, hb₂, hb₂e⟩ := C.mem_Br_base hy
  rw [hb₁e, hb₂e]
  have e0 : s20base C.A ((none, C.Λ c) : Option ι × ℝ) = C.Λ c := rfl
  have e1 : s20hgt ((none, C.Λ c) : Option ι × ℝ) = 0 := rfl
  rw [e0, e1]
  have h1 : C.Λ c ≤ C.Λ b₁ := C.hΛm hc hb₁.1 hb₁.2
  have h2 : C.Λ b₂ ≤ C.Λ c := C.hΛm hb₂.1 hc hb₂.2
  have : |C.Λ b₁ - C.Λ c| ≤ |C.Λ b₁ - C.Λ b₂| := by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hh : 0 ≤ s20hgt (C.tc y) := by
    rcases C.tc y with ⟨_ | _, _⟩ <;> simp [s20hgt]
  linarith

/-- Two branches over complementary closed half-lines at a non-attachment parameter meet
only at the cut. -/
theorem Br_inter {c : ℝ} (hc : c ∈ Icc 0 C.L) (hτc : ∀ j, C.τ j ≠ c) :
    C.Br (Iic c) ∩ C.Br (Ici c) ⊆ {C.γ c} := by
  rintro x ⟨hx1, hx2⟩
  rcases C.mem_T_cases (C.Br_sub_T _ hx1) with ⟨b, hb, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · have h1 := C.mem_Br_spine hb hx1
    have h2 := C.mem_Br_spine hb hx2
    rw [le_antisymm (mem_Iic.mp h1) (mem_Ici.mp h2)]
    rfl
  · have e := C.tc_pend hσ
    exact absurd (le_antisymm (mem_Iic.mp (C.mem_Br_some hx1 e)) (mem_Ici.mp (C.mem_Br_some hx2 e)))
      (hτc j)

/-- The two branches at a cut meet exactly in the cut. -/
theorem Br_inter_eq {c : ℝ} (hc : c ∈ Icc 0 C.L) (hτc : ∀ j, C.τ j ≠ c) :
    C.Br (Iic c) ∩ C.Br (Ici c) = {C.γ c} :=
  (C.Br_inter hc hτc).antisymm (singleton_subset_iff.mpr
    ⟨C.spine_mem_Br hc (le_refl c), C.spine_mem_Br hc (le_refl c)⟩)

/-- The two branches at a cut cover the tree. -/
theorem Br_union (c : ℝ) : C.Br (Iic c) ∪ C.Br (Ici c) = C.T := by
  refine (union_subset (C.Br_sub_T _) (C.Br_sub_T _)).antisymm fun x hx => ?_
  obtain ⟨b, -, -, hbS⟩ := C.exists_spinePar hx
  rcases le_total b c with h | h
  · exact Or.inl (hbS _ h)
  · exact Or.inr (hbS _ h)

/-- With a nondegenerate spine, every tree point is nonsingular. -/
theorem nonsingular_of_L_pos (hL : 0 < C.L) {x : X} (hx : x ∈ C.T) : E.Nonsingular x := by
  rcases C.mem_T_cases hx with ⟨a, ha, rfl⟩ | ⟨j, σ, hσ, rfl⟩
  · by_cases ha0 : a = 0
    · subst ha0
      refine ⟨C.γ C.L, fun h => ?_, ?_⟩
      · have := C.hγi ⟨C.hL, le_rfl⟩ ⟨le_rfl, C.hL⟩ h
        linarith
      · change E (C.γ 0, C.γ C.L) < ⊤
        refine lt_of_le_of_lt (E.le_len C.γ C.hL) ?_
        rw [C.hΛ 0 C.L le_rfl C.hL le_rfl]
        exact ENNReal.ofReal_lt_top
    · refine ⟨C.γ 0, fun h => ha0 (C.hγi ha ⟨le_rfl, C.hL⟩ h.symm), ?_⟩
      change E (C.γ a, C.γ 0) < ⊤
      rw [E.comm]
      refine lt_of_le_of_lt (E.le_len C.γ ha.1) ?_
      rw [C.hΛ 0 a le_rfl ha.1 ha.2]
      exact ENNReal.ofReal_lt_top
  · refine ⟨C.ψ j 0, fun h => ?_, ?_⟩
    · have := C.hψi j ⟨le_rfl, C.hℓ j⟩ (Ioc_subset_Icc_self hσ) h
      linarith [hσ.1]
    · change E (C.ψ j σ, C.ψ j 0) < ⊤
      rw [E.comm]
      refine lt_of_le_of_lt (E.le_len (C.ψ j) hσ.1.le) ?_
      rw [C.hμ j 0 σ le_rfl hσ.1.le hσ.2]
      exact ENNReal.ofReal_lt_top

end S20Caterpillar

namespace S20MarkedCaterpillar

variable {d : ℕ} {E D : ExtMetric (Space d)} {ι : Type*} {κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] {c₀ g : ℝ}
variable (M : S20MarkedCaterpillar E D ι κ c₀ g)

theorem s_mem (m : κ) : M.s m ∈ Icc 0 M.L := ⟨M.hs m, (M.hst m).le.trans (M.ht m)⟩
theorem t_mem (m : κ) : M.t m ∈ Icc 0 M.L := ⟨(M.hs m).trans (M.hst m).le, M.ht m⟩

theorem τ_ne_s (j : ι) (m : κ) : M.τ j ≠ M.s m := fun h =>
  M.hτm j m (by rw [h]; exact ⟨le_rfl, (M.hst m).le⟩)
theorem τ_ne_t (j : ι) (m : κ) : M.τ j ≠ M.t m := fun h =>
  M.hτm j m (by rw [h]; exact ⟨(M.hst m).le, le_rfl⟩)

/-- Cut points. -/
def u : κ ⊕ κ → Space d
  | Sum.inl m => M.γ (M.s m)
  | Sum.inr m => M.γ (M.t m)

def v : κ ⊕ κ → Space d
  | Sum.inl m => M.γ (M.t m)
  | Sum.inr m => M.γ (M.s m)

/-- Branches. -/
def Lu : κ ⊕ κ → Set (Space d)
  | Sum.inl m => M.Br (Iic (M.s m))
  | Sum.inr m => M.Br (Ici (M.t m))

def Ru : κ ⊕ κ → Set (Space d)
  | Sum.inl m => M.Br (Ici (M.s m))
  | Sum.inr m => M.Br (Iic (M.t m))

def Lv : κ ⊕ κ → Set (Space d)
  | Sum.inl m => M.Br (Iic (M.t m))
  | Sum.inr m => M.Br (Ici (M.s m))

def Rv : κ ⊕ κ → Set (Space d)
  | Sum.inl m => M.Br (Ici (M.t m))
  | Sum.inr m => M.Br (Iic (M.s m))

def aR : κ ⊕ κ → ℝ
  | Sum.inl m => M.a m
  | Sum.inr m => M.a m

/-- The unmarked-route bound: a route containing no full middle has `dT < 3g`. -/
theorem dT_lt_of_unmarked {x y : Space d} (hx : x ∈ M.T) (hy : y ∈ M.T)
    (hno : ∀ i, ¬ (x ∈ M.Lu i ∧ y ∈ M.Rv i)) : M.dT x y < 3 * g := by
  obtain ⟨bx, hbx, hbxe, hbxS⟩ := M.exists_spinePar hx
  obtain ⟨by', hby, hbye, hbyS⟩ := M.exists_spinePar hy
  have hspine : |M.Λ bx - M.Λ by'| < g := by
    rcases le_total bx by' with hle | hle
    · have hgapv := M.hgap bx by' hbx.1 hle hby.2 (fun m hm =>
        hno (Sum.inl m) ⟨hbxS _ (show bx ∈ Iic (M.s m) from hm.1),
          hbyS _ (show by' ∈ Ici (M.t m) from hm.2)⟩)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (M.hΛm hbx hby hle))]
      exact hgapv
    · have hgapv := M.hgap by' bx hby.1 hle hbx.2 (fun m hm =>
        hno (Sum.inr m) ⟨hbxS _ (show bx ∈ Ici (M.t m) from hm.2),
          hbyS _ (show by' ∈ Iic (M.s m) from hm.1)⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr (M.hΛm hby hbx hle))]
      exact hgapv
  have h1 := M.hgt_lt M.hg M.hshort hx
  have h2 := M.hgt_lt M.hg M.hshort hy
  have hle := s20dZ_le_split M.A (M.tc x) (M.tc y)
  rw [hbxe, hbye] at hle
  simp only [S20Caterpillar.dT]
  linarith

/-- The marked tree consumed by SV-20.20. -/
def toMarkedTree {U : Set (Space d)} {δtree : ℝ}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p))
    (hTU : M.T ⊆ U) (hδ : 3 * g ≤ δtree) : S20MarkedTree E D U M.T c₀ δtree where
  dT := M.dT
  ι := κ ⊕ κ
  fin := inferInstance
  u := M.u
  v := M.v
  Lu := M.Lu
  Ru := M.Ru
  Lv := M.Lv
  Rv := M.Rv
  aR := M.aR
  T_sub_U := hTU
  routes := fun x hx y hy => M.routes hx hy
  modulus := by
    intro ε hε
    obtain ⟨ζ, hζ, hmod⟩ := s20_modulus_of_near E hElsc M.isCompact_T M.dT M.dT_comm
      M.dT_triangle (fun x hx ε hε => M.near x hx hε) ε hε
    exact ⟨ζ, hζ, fun x y hx hy hxT hyT hint =>
      hmod x hxT y hyT ((E.le_internal U (⟨x, hx⟩, ⟨y, hy⟩)).trans_lt hint)⟩
  u_mem := by
    rintro (m | m)
    · exact M.spine_mem_T (M.s_mem m)
    · exact M.spine_mem_T (M.t_mem m)
  v_mem := by
    rintro (m | m)
    · exact M.spine_mem_T (M.t_mem m)
    · exact M.spine_mem_T (M.s_mem m)
  v_in_Ru := by
    rintro (m | m)
    · exact M.spine_mem_Br (M.t_mem m) (show M.s m ≤ M.t m from (M.hst m).le)
    · exact M.spine_mem_Br (M.s_mem m) (show M.s m ≤ M.t m from (M.hst m).le)
  Lu_sub_T := by rintro (m | m) <;> exact M.Br_sub_T _
  Rv_sub_T := by rintro (m | m) <;> exact M.Br_sub_T _
  Lv_sub_T := by rintro (m | m) <;> exact M.Br_sub_T _
  Ru_sub_T := by rintro (m | m) <;> exact M.Br_sub_T _
  Lu_sub_Lv := by
    rintro (m | m)
    · exact M.Br_mono (Iic_subset_Iic.mpr (M.hst m).le)
    · exact M.Br_mono (Ici_subset_Ici.mpr (M.hst m).le)
  cut_mono_u := by
    rintro (m | m) x hx y hy
    · exact M.cut_mono_le (M.s_mem m) (fun j => M.τ_ne_s j m) hx hy
    · exact M.cut_mono_ge (M.t_mem m) (fun j => M.τ_ne_t j m) hx hy
  cut_mono_v := by
    rintro (m | m) x hx y hy
    · exact M.cut_mono_le (M.t_mem m) (fun j => M.τ_ne_t j m) hx hy
    · exact M.cut_mono_ge (M.s_mem m) (fun j => M.τ_ne_s j m) hx hy
  dT_nonneg := M.dT_nonneg
  aR_pos := by rintro (m | m) <;> exact M.ha m
  mark_len := by
    rintro (m | m)
    · change M.dT (M.γ (M.s m)) (M.γ (M.t m)) < c₀ * M.a m
      rw [M.dT_spine (M.s_mem m) (M.t_mem m), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (M.hΛm (M.s_mem m) (M.t_mem m) (M.hst m).le))]
      exact M.hmark_len m
    · change M.dT (M.γ (M.t m)) (M.γ (M.s m)) < c₀ * M.a m
      rw [M.dT_spine (M.t_mem m) (M.s_mem m),
        abs_of_nonneg (sub_nonneg.mpr (M.hΛm (M.s_mem m) (M.t_mem m) (M.hst m).le))]
      exact M.hmark_len m
  mark_lower := by
    rintro (m | m)
    · exact M.hmark_low m
    · change ENNReal.ofReal (M.a m) < D (M.γ (M.t m), M.γ (M.s m))
      rw [D.comm]
      exact M.hmark_low m
  unmarked := by
    intro x y hx hy hxT hyT hno
    have hlt := M.dT_lt_of_unmarked hxT hyT hno
    have hpos : 0 < δtree := by linarith [M.hg]
    calc E.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ ENNReal.ofReal (M.dT x y) :=
          M.internal_le_dT hTU hxT hyT
      _ < ENNReal.ofReal δtree := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)

/-- Near property of `dT` in sup-norm boxes. -/
theorem near_obox {x : Space d} (hx : x ∈ M.T) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ y ∈ M.T, y ∈ obox x θ → M.dT y x < ε := by
  obtain ⟨θ, hθ, h⟩ := M.near x hx hε
  refine ⟨θ / ((d : ℝ) + 2), by positivity, fun y hy hyb => h y hy ?_⟩
  have := s20_dist_le_of_mem_obox (by positivity) hyb
  calc dist y x ≤ ((d : ℝ) + 1) * (θ / ((d : ℝ) + 2)) := this
    _ < θ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **SV-20.10 (tree interface).** A marked caterpillar gives the marked tree of
SV-20.20 together with all the tree-side hypotheses of `s20_exists_fixed_choices`. -/
theorem exists_markedTree {U : Set (Space d)} {δtree : ℝ}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p))
    (hTU : M.T ⊆ U) (hδ : 3 * g ≤ δtree) :
    ∃ MT : S20MarkedTree E D U M.T c₀ δtree,
      (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
      (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
      (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
      (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ M.T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ M.T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
      (∀ i, MT.Lu i ∪ MT.Ru i = M.T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = M.T) ∧
      (∀ i, MT.aR i ∈ Set.range M.a) := by
  refine ⟨M.toMarkedTree hElsc hTU hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (m | m)
    · exact M.isCompact_Br isClosed_Iic
    · exact M.isCompact_Br isClosed_Ici
  · rintro (m | m)
    · exact M.isCompact_Br isClosed_Ici
    · exact M.isCompact_Br isClosed_Iic
  · rintro (m | m)
    · exact M.isCompact_Br isClosed_Iic
    · exact M.isCompact_Br isClosed_Ici
  · rintro (m | m)
    · exact M.isCompact_Br isClosed_Ici
    · exact M.isCompact_Br isClosed_Iic
  · rintro (m | m)
    · exact M.Br_inter_eq (M.s_mem m) (fun j => M.τ_ne_s j m)
    · exact (inter_comm _ _).trans (M.Br_inter_eq (M.t_mem m) (fun j => M.τ_ne_t j m))
  · rintro (m | m)
    · exact M.Br_inter_eq (M.t_mem m) (fun j => M.τ_ne_t j m)
    · exact (inter_comm _ _).trans (M.Br_inter_eq (M.s_mem m) (fun j => M.τ_ne_s j m))
  · rintro (m | m) h
    · exact absurd (M.mem_Br_spine (M.t_mem m) h) (not_le.mpr (M.hst m))
    · exact absurd (M.mem_Br_spine (M.s_mem m) h) (not_le.mpr (M.hst m))
  · rintro (m | m) h
    · exact (M.hst m).ne (M.hγi (M.s_mem m) (M.t_mem m) h)
    · exact (M.hst m).ne' (M.hγi (M.t_mem m) (M.s_mem m) h)
  · rintro (m | m) ε hε
    · exact M.near_obox (M.spine_mem_T (M.s_mem m)) hε
    · exact M.near_obox (M.spine_mem_T (M.t_mem m)) hε
  · rintro (m | m) ε hε
    · exact M.near_obox (M.spine_mem_T (M.t_mem m)) hε
    · exact M.near_obox (M.spine_mem_T (M.s_mem m)) hε
  · rintro (m | m)
    · exact M.Br_union _
    · exact (union_comm _ _).trans (M.Br_union _)
  · rintro (m | m)
    · exact M.Br_union _
    · exact (union_comm _ _).trans (M.Br_union _)
  · rintro (m | m) <;> exact ⟨m, rfl⟩

end S20MarkedCaterpillar

end PositiveQMetric
