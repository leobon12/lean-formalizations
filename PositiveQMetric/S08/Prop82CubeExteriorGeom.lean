import PositiveQMetric.S08.OrthantBranch
import PositiveQMetric.S08.OrthantFallback
import PositiveQMetric.S08.ClipCoreExcess

/-!
# P2b-Corner: geometry of the clipped exterior of a cube (QAUDIT-9 §F1.2)

The near-face clips of field 2 whose working set meets two or more faces of the inner cube, including the
reflex edges and corners (`s08_nearFace_reflex`), are the regions
`band ∩ orthant ∩ s08CubeExterior z' ρ'`, the closed exterior of the open cube `obox z' ρ'`.

* `s08CubeExterior`, its membership criterion and monotonicity; a point of the exterior with margin `a`
  carries its whole closed `a`-box inside the exterior (`cbox_subset_s08CubeExterior`).
* `S08CubeFaceConfig T z' ρ'`: no two opposite faces of the cube inside the open box `obox 0 T`
  (QAUDIT-9 §F1.2(3)); it is monotone (`S08CubeFaceConfig.mono`).
* `s08OrthantOpen clipped sg κ`: the open orthant enlarged by `κ` (an open neighbourhood of the closed
  orthant `s08Orthant clipped sg`).
* **`fold_obox_subset_cubeExterior`**: the inward fold of a lattice site near a point `w` of the enlarged
  orthant lying outside the closed cube `cbox z' (ρ' + a)` has its fine-edge domain inside the exterior
  `s08CubeExterior z' ρ'` (the fold moves the site by at most `2κ + (2K+16)h`). This is what lets the
  landed orthant core (`orthant_good_core`, routes for the reflected labels folded back) avoid the cube.
* **`S08CubeExtPathConnected d`** (proved for `d ≥ 3` in `Prop82CubeExteriorPC`): the open band, intersected with
  the enlarged open orthant and the complement of a closed cube in configuration, is path-connected when
  nonempty (`d ≥ 3`). It is F1.2's half-space cover in Euclidean form: inside `obox 0 R` the complement
  of the cube is the union of at most `d` open half-spaces; each piece `band ∩ orthant ∩ half-space` is a
  box minus the hole, path-connected because at least two coordinate directions other than the piece's
  face stay free (`d ≥ 3`), and two pieces overlap through a third free direction.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The closed exterior of the open cube `obox z' ρ'`. -/
def s08CubeExterior (z' : Space d) (ρ' : ℝ) : Set (Space d) := (obox z' ρ')ᶜ

theorem mem_s08CubeExterior {z' x : Space d} {ρ' : ℝ} :
    x ∈ s08CubeExterior z' ρ' ↔ ∃ i, ρ' ≤ |x i - z' i| := by
  unfold s08CubeExterior
  simp only [mem_compl_iff, HigherDimLFPP.DGZ.obox, mem_setOf_eq, not_forall, not_lt]

theorem isClosed_s08CubeExterior (z' : Space d) (ρ' : ℝ) : IsClosed (s08CubeExterior z' ρ') :=
  (HigherDimLFPP.DGZ.isOpen_obox z' ρ').isClosed_compl

theorem s08CubeExterior_anti (z' : Space d) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    s08CubeExterior z' ρ₂ ⊆ s08CubeExterior z' ρ₁ := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_s08CubeExterior.mp hx
  exact mem_s08CubeExterior.mpr ⟨i, h.trans hi⟩

/-- A point of the exterior with margin `a` carries its closed `a`-box inside the exterior. -/
theorem cbox_subset_s08CubeExterior {z' x : Space d} {ρ' a : ℝ}
    (hx : x ∈ s08CubeExterior z' (ρ' + a)) : cbox x a ⊆ s08CubeExterior z' ρ' := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_s08CubeExterior.mp hx
  refine mem_s08CubeExterior.mpr ⟨i, ?_⟩
  have h1 := hy i
  have h2 := abs_sub_abs_le_abs_sub (x i - z' i) (y i - z' i)
  have e : x i - z' i - (y i - z' i) = -(y i - x i) := by ring
  rw [e, abs_neg] at h2
  linarith

/-- The complement of a closed cube lies in the closed exterior of the open cube. -/
theorem compl_cbox_subset_s08CubeExterior (z' : Space d) (ρ : ℝ) :
    (cbox z' ρ)ᶜ ⊆ s08CubeExterior z' ρ := by
  intro x hx
  simp only [mem_compl_iff, HigherDimLFPP.DGZ.cbox, mem_setOf_eq, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  exact mem_s08CubeExterior.mpr ⟨i, hi.le⟩

/-- A point of the exterior with margin `b` has its closed `r`-box outside the closed cube of margin
`a`, for `r < b - a`. -/
theorem cbox_subset_compl_cbox_of_mem {z' x : Space d} {ρ' a b r : ℝ}
    (hx : x ∈ s08CubeExterior z' (ρ' + b)) (hr : r < b - a) :
    cbox x r ⊆ (cbox z' (ρ' + a))ᶜ := by
  intro y hy hyc
  obtain ⟨i, hi⟩ := mem_s08CubeExterior.mp hx
  have h1 := hy i
  have h2 := hyc i
  have h3 := abs_sub_le (x i) (y i) (z' i)
  rw [abs_sub_comm (x i) (y i)] at h3
  linarith

/-- **QAUDIT-9 §F1.2(3).** No two opposite faces of the cube `obox z' ρ'` lie inside the open box
`obox 0 T`: in every direction at least one face is outside (on its own side). -/
def S08CubeFaceConfig (T : ℝ) (z' : Space d) (ρ' : ℝ) : Prop :=
  ∀ i, z' i - ρ' ≤ -T ∨ T ≤ z' i + ρ'

theorem S08CubeFaceConfig.mono {T T' : ℝ} {z' : Space d} {ρ' ρ'' : ℝ}
    (h : S08CubeFaceConfig T z' ρ') (hT : T' ≤ T) (hρ : ρ' ≤ ρ'') :
    S08CubeFaceConfig T' z' ρ'' := by
  intro i
  rcases h i with h1 | h1
  · left; linarith
  · right; linarith

/-- The open orthant enlarged by `κ`. -/
def s08OrthantOpen (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (κ : ℝ) : Set (Space d) :=
  {x | ∀ i ∈ clipped, -κ < (sg i : ℝ) * x i}

theorem isOpen_s08OrthantOpen (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (κ : ℝ) :
    IsOpen (s08OrthantOpen (d := d) clipped sg κ) := by
  have : s08OrthantOpen (d := d) clipped sg κ =
      ⋂ i ∈ clipped, {x : Space d | -κ < (sg i : ℝ) * x i} := by
    ext x; simp [s08OrthantOpen]
  rw [this]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const (continuous_const.mul (by fun_prop))

theorem s08Orthant_subset_open (clipped : Finset (Fin d)) (sg : Fin d → ℤ) {κ : ℝ} (hκ : 0 < κ) :
    s08Orthant (d := d) clipped sg ⊆ s08OrthantOpen clipped sg κ := fun x hx i hi => by
  have := hx i hi; linarith

/-- **Folding into the exterior.** The inward fold of a lattice site within `K h` of a point `w` of the
`κ`-enlarged orthant lying outside the closed cube `cbox z' (ρ' + a)` has its fine-edge domain inside the
closed exterior `s08CubeExterior z' ρ'`, provided `2κ + (3K + 20) h ≤ a`. -/
theorem fold_obox_subset_cubeExterior {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) {h : ℝ} (hh : 0 < h) {κ K ρ' a : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    {z' : Space d} {y : Zd d} {w : Space d}
    (hwO : w ∈ s08OrthantOpen clipped s κ) (hwE : w ∉ cbox z' (ρ' + a))
    (hy : latPt h y ∈ obox w (K * h)) (hsmall : 2 * κ + (3 * K + 20) * h ≤ a) :
    obox (latPt h (inwardFold clipped s (orthB s) y)) (2 * h) ⊆ s08CubeExterior z' ρ' := by
  intro z hz
  simp only [HigherDimLFPP.DGZ.cbox, mem_setOf_eq, not_forall, not_le] at hwE
  obtain ⟨i, hi⟩ := hwE
  refine mem_s08CubeExterior.mpr ⟨i, ?_⟩
  have h1 := hz i
  have h2 := hy i
  rw [HigherDimLFPP.DGZ.latPt_apply] at h1 h2
  -- the fold moves coordinate `i` by at most `2κ + (2K + 16) h`
  have hdisp : |h * (inwardFold clipped s (orthB s) y i : ℝ) - h * (y i : ℝ)| ≤
      2 * κ + (2 * K + 16) * h := by
    by_cases hic : i ∈ clipped
    · have hw := hwO i hic
      have h2' := abs_lt.mp h2
      rcases hs i hic with hsi | hsi
      · rw [hsi] at hw; push_cast at hw
        rcases le_or_gt (8 : ℤ) (y i) with hy8 | hy8
        · have hf : inwardFold clipped s (orthB s) y i = y i := by
            simp only [inwardFold, hic, if_true, orthB, hsi]
            rw [abs_of_nonneg (by omega)]; ring
          rw [hf, sub_self, abs_zero]; positivity
        · have hf : inwardFold clipped s (orthB s) y i = 16 - y i := by
            simp only [inwardFold, hic, if_true, orthB, hsi]
            rw [abs_of_neg (by omega)]; ring
          have hy8' : (y i : ℝ) < 8 := by exact_mod_cast hy8
          have hp : 0 < h * (8 - (y i : ℝ)) := mul_pos hh (by linarith)
          rw [hf]; push_cast; rw [abs_le]; constructor <;> nlinarith
      · rw [hsi] at hw; push_cast at hw
        rcases le_or_gt (y i) (-8 : ℤ) with hy8 | hy8
        · have hf : inwardFold clipped s (orthB s) y i = y i := by
            simp only [inwardFold, hic, if_true, orthB, hsi]
            rw [abs_of_nonpos (by omega)]; ring
          rw [hf, sub_self, abs_zero]; positivity
        · have hf : inwardFold clipped s (orthB s) y i = -16 - y i := by
            simp only [inwardFold, hic, if_true, orthB, hsi]
            rw [abs_of_pos (by omega)]; ring
          have hy8' : (-8 : ℝ) < (y i : ℝ) := by exact_mod_cast hy8
          have hp : 0 < h * ((y i : ℝ) + 8) := mul_pos hh (by linarith)
          rw [hf]; push_cast; rw [abs_le]; constructor <;> nlinarith
    · simp only [inwardFold, hic, if_false, sub_self, abs_zero]
      positivity
  have t1 := abs_sub_abs_le_abs_sub (w i - z' i) (z i - z' i)
  have e : w i - z' i - (z i - z' i) =
      (w i - h * (y i : ℝ)) + (h * (y i : ℝ) - h * (inwardFold clipped s (orthB s) y i : ℝ)) +
        (h * (inwardFold clipped s (orthB s) y i : ℝ) - z i) := by ring
  rw [e] at t1
  have t2 := abs_add_three (w i - h * (y i : ℝ))
    (h * (y i : ℝ) - h * (inwardFold clipped s (orthB s) y i : ℝ))
    (h * (inwardFold clipped s (orthB s) y i : ℝ) - z i)
  have e2 : |w i - h * (y i : ℝ)| = |h * (y i : ℝ) - w i| := abs_sub_comm _ _
  have e3 : |h * (y i : ℝ) - h * (inwardFold clipped s (orthB s) y i : ℝ)| =
      |h * (inwardFold clipped s (orthB s) y i : ℝ) - h * (y i : ℝ)| := abs_sub_comm _ _
  have e4 : |h * (inwardFold clipped s (orthB s) y i : ℝ) - z i| =
      |z i - h * (inwardFold clipped s (orthB s) y i : ℝ)| := abs_sub_comm _ _
  linarith

/-- **The path-connectedness input of P2b-Corner (QAUDIT-9 §F1.2, Euclidean form; proved for `d ≥ 3` as
`s08CubeExtPathConnected_holds`).** The open band
`s08Band r R`, intersected with the `κ`-enlarged open orthant and with the complement of a closed cube
having no two opposite faces inside `obox 0 R`, is path-connected when it is nonempty. -/
def S08CubeExtPathConnected (d : ℕ) : Prop :=
  ∀ (r R κ : ℝ) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (z' : Space d) (ρ : ℝ),
    0 < r → r < R → 0 < κ → IsSignVec clipped sg → S08CubeFaceConfig R z' ρ →
    (s08Band r R ∩ s08OrthantOpen clipped sg κ ∩ (cbox z' ρ)ᶜ).Nonempty →
    IsPathConnected (s08Band r R ∩ s08OrthantOpen clipped sg κ ∩ (cbox z' ρ)ᶜ)

/-- Tubes of chains about a point of the exterior with margin `η` stay in the exterior. -/
theorem tube_subset_s08CubeExterior {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {η ρ' : ℝ} {ℓ : ℕ} {z' : Space d}
    (hsmallℓ : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4) (hη : 0 < η)
    {x : Space d} (hx : x ∈ s08CubeExterior z' (ρ' + η)) :
    tube (chainTubeConstant Rρ) ℓ {x} ⊆ s08CubeExterior z' ρ' := by
  refine (s08_tube_singleton_subset_cbox _ ℓ x).trans ?_
  intro y hy
  apply cbox_subset_s08CubeExterior hx
  intro i
  refine (hy i).trans ?_
  have hs := rscale_pos ℓ
  have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by positivity
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have : chainTubeConstant Rρ * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
      s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    unfold s08Lambda; linarith
  linarith

/-- Monotonicity of the set-to-set internal distance in the constraint set. -/
theorem internalSetDist_mono_set (D : ExtMetric (Space d)) {U V : Set (Space d)} (hUV : U ⊆ V)
    (A B : Set (Space d)) :
    D.internalSetDist V {y | (y : Space d) ∈ A} {y | (y : Space d) ∈ B} ≤
      D.internalSetDist U {y | (y : Space d) ∈ A} {y | (y : Space d) ∈ B} := by
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  exact (D.internalSetDist_le V (x := ⟨x, hUV x.2⟩) (y := ⟨y, hUV y.2⟩) hx hy).trans
    (D.internal_anti hUV x y)

end PositiveQMetric

#print axioms PositiveQMetric.fold_obox_subset_cubeExterior
#print axioms PositiveQMetric.tube_subset_s08CubeExterior
#print axioms PositiveQMetric.internalSetDist_mono_set
