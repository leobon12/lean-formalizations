import MinkowskiContent.Toll.Defs

/-!
# Lemma 9.1 (a), (c) for cubes: the localization cap (blueprint B §5.1; packet MB-3)

Source: [MC] §9, Lemma 9.1; blueprint `blueprint/B.md` §5.1.

For a cube `C = cube b t` (`t > 0`, `d ≥ 1`), any set `U` and any continuous metric `D` (length for the finiteness
statements), with `n_r = N_r(C; D^U)`, `n^in_r = N_r(C; D^{3C})`:

* `cubeCross_pos`, `cubeCross_lt_top`: `0 < Z_C < ∞` (`Z_C = D^{3C}(∂(2C), ∂((5/2)C))`; finiteness for length metrics:
  `3C` is convex, hence preconnected);
* `capB_ne_top`: the cap `B_C = N_{Z_C/4}(∂(2C); D^{3C})` is finite (length metrics);
* **Lemma 9.1 (a)** `lemma91a`: `n^in_r ≤ n_r + B_C` for every `r` (so `ℓ_r = n^in_r − n_r ≤ B_C`);
* **Lemma 9.1 (c)** `lemma91c`: `n^in_{(1+η)r} ≤ n_r + 2 K_{ηr/4}(∂(2C); D^{3C})` for `r, η > 0`.

(b) (moments of `B_C`) is `Toll/CapMoment.lean`. Neither (a) nor (c) needs `3C ⊆ U`; that inclusion only gives
`ℓ_r ≥ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (isCompact_cube isOpen_tripleCube cube_subset_tripleCube)

variable {d : ℕ}

theorem convex_openCube (b : Fin d → ℝ) (t : ℝ) : Convex ℝ (openCube b t) := by
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ i
  obtain ⟨hx1, hx2⟩ := hx i
  obtain ⟨hy1, hy2⟩ := hy i
  show b i < (θ₁ • x + θ₂ • y) i ∧ (θ₁ • x + θ₂ • y) i < b i + t
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hθ₁.eq_or_lt with h | h
  · subst h
    have : θ₂ = 1 := by linarith
    subst this
    constructor <;> linarith
  · have hb : b i = θ₁ * b i + θ₂ * b i := by rw [← add_mul, hθ, one_mul]
    have h1 := mul_pos h (sub_pos.2 hx1)
    have h2 := mul_nonneg hθ₂ (sub_pos.2 hy1).le
    have h3 := mul_pos h (sub_pos.2 hx2)
    have h4 := mul_nonneg hθ₂ (sub_pos.2 hy2).le
    constructor <;> nlinarith

theorem isPreconnected_tripleCube (b : Fin d → ℝ) (t : ℝ) : IsPreconnected (tripleCube b t) :=
  (convex_openCube _ _).isPreconnected

theorem cubeCross_pos (D : ContMetric d) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) : 0 < cubeCross D b t :=
  setDistIn_frontier_pos D ht

theorem cubeCross_lt_top [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) :
    cubeCross D b t < ⊤ := by
  obtain ⟨x, hx⟩ := frontier_dblCube_nonempty b ht.le
  obtain ⟨y, hy⟩ := frontier_fhCube_nonempty b ht.le
  calc cubeCross D b t ≤ D.internal (tripleCube b t) x y := iInf₂_le_of_le x hx (iInf₂_le y hy)
    _ < ⊤ := lt_top_iff_ne_top.2 (D.internal_ne_top_of_isPreconnected hD (isOpen_tripleCube b t)
        (isPreconnected_tripleCube b t) (frontier_dblCube_subset ht hx) (frontier_fhCube_subset ht hy))

theorem cubeCross_toReal_pos [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ}
    (ht : 0 < t) : 0 < (cubeCross D b t).toReal :=
  ENNReal.toReal_pos (cubeCross_pos D ht).ne' (cubeCross_lt_top hD ht).ne

theorem capB_ne_top [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) :
    capB D b t ≠ ⊤ := by
  have h := internalCoverNum_ne_top hD (isOpen_tripleCube b t) (isCompact_frontier_dblCube b t)
    (frontier_dblCube_subset ht) (r := (cubeCross D b t).toReal / 4)
    (by have := cubeCross_toReal_pos hD (b := b) ht; positivity)
  simpa [capB] using h

/-- **Lemma 9.1 (a)** for cubes: `N_r(C; D^{3C}) ≤ N_r(C; D^U) + B_C` (every `r`, every `U`, `D` length). -/
theorem lemma91a [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t)
    (U : Set (Rd d)) (r : ℝ) :
    (internalCoverNum D (tripleCube b t) r (cube b t) : ℝ≥0∞) ≤ internalCoverNum D U r (cube b t) + capB D b t := by
  have hz := cubeCross_toReal_pos hD (b := b) ht
  have h := internalCoverNum_le_add_cap D (U := U) (isClosed_dblCube b t) (isClosed_fhCube b t)
    (cube_subset_interior_dblCube ht) (dblCube_subset_interior_fhCube ht) (fhCube_subset_tripleCube ht) hz
    (by rw [ENNReal.ofReal_toReal (cubeCross_lt_top hD ht).ne]; rfl) r
  have := ENat.toENNReal_le.2 h
  rwa [ENat.toENNReal_add] at this

/-- **Lemma 9.1 (c)** for cubes: `N_{(1+η)r}(C; D^{3C}) ≤ N_r(C; D^U) + 2 K_{ηr/4}(∂(2C); D^{3C})` (`r, η > 0`, every `U`,
every continuous metric). -/
theorem lemma91c [NeZero d] (D : ContMetric d) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) (U : Set (Rd d)) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    (internalCoverNum D (tripleCube b t) ((1 + η) * r) (cube b t) : ℝ≥0∞) ≤
      internalCoverNum D U r (cube b t) + 2 * coverExcess D (tripleCube b t) (frontier (dblCube b t)) (η * r / 4) :=
  internalCoverNum_mul_le D (isClosed_dblCube b t) (cube_subset_interior_dblCube ht) (dblCube_subset_tripleCube ht)
    (frontier_dblCube_nonempty b ht.le) hr hη

end MinkowskiContent.Toll
