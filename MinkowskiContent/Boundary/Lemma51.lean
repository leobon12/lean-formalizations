import MinkowskiContent.Boundary.Cubes

/-!
# Lemma 5.1 as printed (blueprint A §A5.1–A5.3; packet MA-4)

Source: [MC] §5, Lemma 5.1: "Let `S` be a fixed finite connected union of compact coordinate `(d−1)`-rectangles, and let
`U` be a fixed bounded connected open neighborhood of `S`. Then `E[diam(S; D_X^U)^q] < ∞`. For every translated copy at
scale `0 < r ≤ 1`, with the corresponding scaled internal domain, `E[diam(z + rS; D_X^{z+rU})^q] ≤ C r^{χ(q)}` (5.2).
Writing `K_ε(S; D_X^U) = N_ε(S; D_X^U) − 1`, one has `E[K_ε(S; D_X^U)^P] ≤ C min{ε^{−Pα}, ε^{−q}}`, `ε > 0` (5.3)."

Here `S = ⋃_{j ∈ J} box (b j) (ℓ j)` is any finite family of coordinate boxes with preconnected union; `U` is any open set
containing `S` (neither boundedness nor connectedness of `U` is needed): a compact set inside an open set has a uniform
box margin (`exists_margin`), which reduces the statements to `Boundary/Diam.lean` and `Boundary/Excess.lean`.

* `lintegral_diamIn_union_rpow_lt_top` — first claim (rectangles of any dimensions `k_j` with `χ(q) > k_j`);
* `exists_lintegral_diamIn_union_image_le` — (5.2) for `z + rS` in `z + rU`, uniform in `z ∈ ℝ^d`, `r ∈ (0, 1]`;
* `exists_lintegral_coverExcess_union_le_min` — (5.3) for `(d−1)`-rectangles (more generally `≤ d − 1`), for every
  exponent `p ∈ [1, P]` with the parameters of A5.0.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn)
open MinkowskiContent.Endgame (internalCoverNum)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Field (fieldX)

namespace MinkowskiContent.Boundary

variable {d : ℕ}

/-- **A uniform margin**: finitely many boxes inside an open set `U` have margin-`R` neighbourhoods inside `U` for some
`R > 0`. -/
theorem exists_margin {ι : Type*} (J : Finset ι) (b ℓ : ι → Fin d → ℝ) (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) {U : Set (Rd d)}
    (hU : IsOpen U) (hSU : (⋃ j ∈ J, box (b j) (ℓ j)) ⊆ U) : ∃ R : ℝ, 0 < R ∧ ∀ j ∈ J, nbhd (b j) (ℓ j) R ⊆ U := by
  obtain ⟨δ, hδ, hth⟩ := (J.isCompact_biUnion fun j _ => isCompact_box (b j) (ℓ j)).exists_thickening_subset_open
    hU hSU
  refine ⟨δ / (d + 1), by positivity, fun j hj x hx => hth (mem_thickening_iff.2 ?_)⟩
  set R := δ / (d + 1) with hRdef
  set y : Rd d := rpt fun i => max (b j i) (min (x i) (b j i + ℓ j i)) with hydef
  have hℓj : ∀ i, 0 ≤ ℓ j i := fun i => hℓ j hj i
  have hy : y ∈ box (b j) (ℓ j) := fun i => by
    simp only [hydef, rpt_apply]
    exact ⟨le_max_left _ _, max_le (by linarith [hℓj i]) (min_le_right _ _)⟩
  refine ⟨y, mem_iUnion₂.2 ⟨j, hj, hy⟩, ?_⟩
  have hR0 : 0 < R := by positivity
  have hcoord : ∀ i, |x i - y i| < R := fun i => by
    have h := hx i
    simp only [hydef, rpt_apply]
    rw [abs_lt]
    constructor
    · rcases le_total (x i) (b j i + ℓ j i) with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (b j i) (x i) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith [h.1]
      · rw [min_eq_right h1, max_eq_right (by linarith [hℓj i])]; linarith [h.2]
    · rcases le_total (x i) (b j i + ℓ j i) with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (b j i) (x i) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
      · rw [min_eq_right h1, max_eq_right (by linarith [hℓj i])]; linarith [h.2]
  have hsq : ∑ i, dist (x i) (y i) ^ 2 ≤ d * R ^ 2 := by
    calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq]
          have := hcoord i
          nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
      _ = d * R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdR : (d : ℝ) * R ^ 2 < δ ^ 2 := by
    rw [hRdef, div_pow]
    have hd1 : (0 : ℝ) < (d + 1) ^ 2 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hd1]
    have : (d : ℝ) < (d + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg δ, mul_lt_mul_of_pos_right this (by positivity : (0 : ℝ) < δ ^ 2)]
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ]
  exact lt_of_le_of_lt hsq hdR

theorem image_nbhd_affine {r : ℝ} (hr : 0 < r) (z b ℓ : Fin d → ℝ) (R : ℝ) :
    (fun x => r • x + rpt z) '' nbhd b ℓ R = nbhd (z + r • b) (r • ℓ) (r * R) := by
  rw [image_nbhd hr]
  congr 1
  funext i; simp only [rpt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Lemma 5.1, first claim** (generalized to rectangles of any dimensions): for a finite family of coordinate boxes
with preconnected union `S` and an open `U ⊇ S`, `E[diam(S; D_X^U)^q] < ∞` whenever `0 < q < 2Q/ξ` and `χ(q)` exceeds the
dimension of every box. -/
theorem lintegral_diamIn_union_rpow_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ι : Type*} [DecidableEq ι] (J : Finset ι) (b ℓ : ι → Fin d → ℝ)
    (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) (hconn : IsPreconnected (⋃ j ∈ J, box (b j) (ℓ j))) {q : ℝ} (hq : 0 < q)
    (hq' : q < 2 * Q / ξ) (hk : ∀ j ∈ J, (boxDim (ℓ j) : ℝ) < chi ξ Q q) {U : Set (Rd d)} (hU : IsOpen U)
    (hSU : (⋃ j ∈ J, box (b j) (ℓ j)) ⊆ U) :
    ∫⁻ ω, diamIn (D (fieldX P W ω)) U (⋃ j ∈ J, box (b j) (ℓ j)) ^ q ∂P < ⊤ := by
  obtain ⟨R, hR, hRU⟩ := exists_margin J b ℓ hℓ hU hSU
  obtain ⟨C, -, hC⟩ := exists_lintegral_diamIn_union_le hd hξ hD hW J b ℓ hℓ hR hconn hq hq' hk
  have h := hC 0 1 one_pos le_rfl U fun j hj => by simpa using hRU j hj
  simp only [zero_add, one_smul] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- **(5.2) as printed**: `E[diam(z + rS; D_X^{z+rU})^q] ≤ C r^{χ(q)}` for every `z ∈ ℝ^d` and `r ∈ (0, 1]`. -/
theorem exists_lintegral_diamIn_union_image_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ι : Type*} [DecidableEq ι] (J : Finset ι) (b ℓ : ι → Fin d → ℝ)
    (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) (hconn : IsPreconnected (⋃ j ∈ J, box (b j) (ℓ j))) {q : ℝ} (hq : 0 < q)
    (hq' : q < 2 * Q / ξ) (hk : ∀ j ∈ J, (boxDim (ℓ j) : ℝ) < chi ξ Q q) {U : Set (Rd d)} (hU : IsOpen U)
    (hSU : (⋃ j ∈ J, box (b j) (ℓ j)) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Rd d) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) ((fun x => r • x + z) '' U)
          ((fun x => r • x + z) '' ⋃ j ∈ J, box (b j) (ℓ j)) ^ q ∂P ≤ ENNReal.ofReal (C * r ^ chi ξ Q q) := by
  obtain ⟨R, hR, hRU⟩ := exists_margin J b ℓ hℓ hU hSU
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_diamIn_union_le hd hξ hD hW J b ℓ hℓ hR hconn hq hq' hk
  refine ⟨C, hC0, fun z r hr hr1 => ?_⟩
  have hS : (fun x => r • x + z) '' ⋃ j ∈ J, box (b j) (ℓ j) =
      ⋃ j ∈ J, box ((fun i => z i) + r • b j) (r • ℓ j) := by
    rw [image_iUnion₂]
    exact iUnion₂_congr fun j _ => image_box_affine hr (fun i => z i) (b j) (ℓ j)
  rw [hS]
  refine hC (fun i => z i) r hr hr1 _ fun j hj => ?_
  have h := image_mono (f := fun x => r • x + z) (hRU j hj)
  rwa [show (fun x => r • x + z) = (fun x => r • x + rpt fun i => z i) from rfl, image_nbhd_affine hr] at h

/-- **(5.3) as printed**: for a finite family of boxes of dimension `≤ d − 1` with preconnected union `S`, an open
`U ⊇ S`, and exponents `p ≥ 1`, `α > 0` with `(d−1)q < χ(q)α`, `pα ≤ q`, `(d−1)p < χ(q)`:
`E[(N_ε(S; D_X^U) − 1)^p] ≤ C min(ε^{−pα}, ε^{−q})` for every `ε > 0`. -/
theorem exists_lintegral_coverExcess_union_le_min (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ι : Type*} [DecidableEq ι] (J : Finset ι) (hJ : J.Nonempty) (b ℓ : ι → Fin d → ℝ)
    (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) (hconn : IsPreconnected (⋃ j ∈ J, box (b j) (ℓ j)))
    (hk : ∀ j ∈ J, boxDim (ℓ j) ≤ d - 1) {U : Set (Rd d)} (hU : IsOpen U) (hSU : (⋃ j ∈ J, box (b j) (ℓ j)) ⊆ U)
    {q p α : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p) (hα0 : 0 < α) (hpα : p * α ≤ q)
    (hα : ((d : ℝ) - 1) * q < chi ξ Q q * α) (hpχ : ((d : ℝ) - 1) * p < chi ξ Q q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) U ε (⋃ j ∈ J, box (b j) (ℓ j)) : ℝ≥0∞) - 1) ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * α))) (ε ^ (-q))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨R, hR, hRU⟩ := exists_margin J b ℓ hℓ hU hSU
  have hk' : (((d - 1 : ℕ) : ℕ) : ℝ) = (d : ℝ) - 1 := natCast_sub_one (by omega)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lintegral_coverExcess_le hd hξ hD hW J hJ b ℓ hℓ hR hconn hk hq hq' hp
    (mul_pos hp0 hα0) hpα (by rw [hk']; nlinarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_lintegral_coverExcess_le hd hξ hD hW J hJ b ℓ hℓ hR hconn hk hq hq' hp hq le_rfl
    (by rw [hk']; nlinarith)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun ε hε => ?_⟩
  have hU' : ∀ j ∈ J, nbhd (0 + (1 : ℝ) • b j) ((1 : ℝ) • ℓ j) (1 * R) ⊆ U := fun j hj => by
    simpa using hRU j hj
  have h₁ := hC₁ 0 1 one_pos le_rfl U hU' ε hε
  have h₂ := hC₂ 0 1 one_pos le_rfl U hU' ε hε
  simp only [zero_add, one_smul, Real.one_rpow, mul_one] at h₁ h₂
  exact le_ofReal_max_mul_min (by positivity) (by positivity) h₁ h₂

end Field

end MinkowskiContent.Boundary
