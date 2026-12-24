import ThickPoints.SkelRT1
import ThickPoints.SkelRT5

/-!
# Step D15a: the trace of the field on a rational coordinate plane

* `slope_eq_levels`: the lower slope at `x` is the supremum of the levels `α ∈ ℝ` with `x ∈ T_α`, in `[-∞,∞]`. So a property of all thick sets together is the same as a property of the slope function.
* `StTrace`, `trace_slope`: for every affine isometry `ι : ℝ^j → ℝ^d`, `2 ≤ j ≤ d`: an almost sure property of the slope function on `ℝ^j` holds almost surely for `slope ρ g ∘ ι`. It is the form of F10b with slopes (`trace_iff`).
* `planeIso e q`: `Dc.planeMap e q` as an affine isometry, for real `q`.
* `main_D15a`: the step, from F10b.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)

namespace ThickPoints.Oq

variable {d j : ℕ}

/-! ### The slope from the thick sets -/

/-- The function `x ↦ sup {α ∈ ℝ : x ∈ T α}` of a family of sets, with values in `[-∞,∞]`. -/
def levels (T : ℝ → Set (Space d)) (x : Space d) : EReal := ⨆ (α : ℝ) (_ : x ∈ T α), (α : EReal)

theorem levels_eq (s : EReal) : (⨆ (α : ℝ) (_ : (α : EReal) ≤ s), (α : EReal)) = s :=
  le_antisymm (iSup₂_le fun _ h => h)
    (EReal.ge_of_forall_gt_iff_ge.1 fun α h => le_iSup₂ (f := fun (α : ℝ) (_ : (α : EReal) ≤ s) => (α : EReal)) α h.le)

/-- Also at the points of slope `-∞` (no level) and `∞` (all levels). -/
theorem slope_eq_levels (ρ : SmoothDensity d) (g : Distribution d) (x : Space d) : levels (thick ρ g) x = slope ρ g x :=
  levels_eq (slope ρ g x)

/-! ### Affine isometries -/

/-- The trace on an affine plane, with slopes. -/
def StTrace : Prop :=
  ∀ {d j : ℕ} (ι : Space j →ᵃⁱ[ℝ] Space d) (ρ : SmoothDensity d) (ρ' : SmoothDensity j), 2 ≤ j → j ≤ d → ∀ Φ : (Space j → EReal) → Prop,
    (∀ᵐ g ∂normLGFLaw j, Φ (slope ρ' g)) → ∀ᵐ g ∂normLGFLaw d, Φ fun u => slope ρ g (ι u)

theorem trace_slope (h : RT1.StF10b) : StTrace := by
  intro d j ι ρ ρ' h2 hj Φ hΦ
  have key := h ι ρ ρ' h2 hj (fun T => Φ (levels T)) (hΦ.mono fun g hg => by
    rwa [show levels (thick ρ' g) = slope ρ' g from funext (slope_eq_levels ρ' g)])
  exact key.mono fun g hg => by
    rwa [show levels (fun α => ι ⁻¹' thick ρ g α) = fun u => slope ρ g (ι u) from funext fun u => slope_eq_levels ρ g (ι u)] at hg

/-- Nothing is lost: the form with slopes and the form F10b with thick sets are equivalent. -/
theorem trace_iff : StTrace ↔ RT1.StF10b :=
  ⟨fun h _ _ ι ρ ρ' h2 hj Φ hΦ => h ι ρ ρ' h2 hj (fun s => Φ fun α => {x | (α : EReal) ≤ s x}) hΦ, trace_slope⟩

/-! ### Coordinate planes -/

/-- The coordinate plane which puts `u_k` at the place `e k` and `q_i` at the other places, `q` real. -/
def planeFun (e : Fin j ↪ Fin d) (q : Fin d → ℝ) (u : Space j) : Space d := WithLp.toLp 2 (Function.extend e (fun k => u k) q)

theorem planeFun_apply (e : Fin j ↪ Fin d) (q : Fin d → ℝ) (u : Space j) (k : Fin j) : planeFun e q u (e k) = u k :=
  e.injective.extend_apply _ _ k

theorem planeFun_apply_of_notMem (e : Fin j ↪ Fin d) (q : Fin d → ℝ) (u : Space j) {i : Fin d} (hi : i ∉ range e) : planeFun e q u i = q i :=
  Function.extend_apply' _ _ _ hi

/-- The linear part. -/
def planeLin (e : Fin j ↪ Fin d) : Space j →ₗᵢ[ℝ] Space d where
  toFun := planeFun e 0
  map_add' u v := by
    ext i
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi; simp [planeFun_apply]
    · simp [planeFun_apply_of_notMem e _ _ hi]
  map_smul' c u := by
    ext i
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi; simp [planeFun_apply]
    · simp [planeFun_apply_of_notMem e _ _ hi]
  norm_map' u := by
    change ‖planeFun e 0 u‖ = ‖u‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun i _ hi => by
      rw [planeFun_apply_of_notMem e _ _ (fun ⟨k, hk⟩ => hi (by simp [← hk]))]; simp), Finset.sum_map]
    simp [planeFun_apply]

/-- The coordinate plane as an affine isometry. -/
def planeIso (e : Fin j ↪ Fin d) (q : Fin d → ℝ) : Space j →ᵃⁱ[ℝ] Space d where
  toFun := planeFun e q
  linear := (planeLin e).toLinearMap
  map_vadd' u v := by
    ext i
    change planeFun e q (v + u) i = planeFun e 0 v i + planeFun e q u i
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi; simp [planeFun_apply]
    · simp [planeFun_apply_of_notMem e _ _ hi]
  norm_map := (planeLin e).norm_map

theorem coe_planeIso (e : Fin j ↪ Fin d) (q : Fin d → ℚ) : ⇑(planeIso e fun i => (q i : ℝ)) = Dc.planeMap e q := rfl

/-- `Dc.planeMap e q` keeps distances. -/
theorem isometry_planeMap (e : Fin j ↪ Fin d) (q : Fin d → ℚ) : Isometry (Dc.planeMap e q) := (planeIso e fun i => (q i : ℝ)).isometry

/-- D15a for a coordinate plane with real `q`. -/
theorem trace_plane (h : RT1.StF10b) (h2 : 2 ≤ j) (hj : j ≤ d) (e : Fin j ↪ Fin d) (q : Fin d → ℝ) (ρ : SmoothDensity d) (ρ' : SmoothDensity j)
    {Φ : (Space j → EReal) → Prop} (hΦ : ∀ᵐ g ∂normLGFLaw j, Φ (slope ρ' g)) : ∀ᵐ g ∂normLGFLaw d, Φ fun u => slope ρ g (planeFun e q u) :=
  trace_slope h (planeIso e q) ρ ρ' h2 hj Φ hΦ

/-- **Step D15a**, from F10b. -/
theorem main_D15a (h : RT1.StF10b) : RT5.StD15a := fun h2 hj e q ρ ρ' Φ hΦ =>
  trace_slope h (planeIso e fun i => (q i : ℝ)) ρ ρ' h2 hj Φ hΦ

/-- All rational coordinate planes at once (they are countably many), as D15 needs it. -/
theorem trace_all (h : RT1.StF10b) (h2 : 2 ≤ j) (hj : j ≤ d) (ρ : SmoothDensity d) (ρ' : SmoothDensity j) {Φ : (Space j → EReal) → Prop}
    (hΦ : ∀ᵐ g ∂normLGFLaw j, Φ (slope ρ' g)) : ∀ᵐ g ∂normLGFLaw d, ∀ (e : Fin j ↪ Fin d) (q : Fin d → ℚ), Φ fun u => slope ρ g (Dc.planeMap e q u) :=
  ae_all_iff.2 fun e => ae_all_iff.2 fun q => main_D15a h h2 hj e q ρ ρ' Φ hΦ

end ThickPoints.Oq
