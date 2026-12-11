import MinkowskiContent.Toll.Lemma91
import MinkowskiContent.Moments.Annulus
import MinkowskiContent.Field.MetricScaling

/-!
# The localization cap: Borel versions and Weyl comparison (blueprint B §5.1 (b), first steps; packet MB-3)

Source: [MC] §9, Lemma 9.1 (b); blueprint `blueprint/B.md` §5.1 (proof of (b)) and §1.1 (I-A3: Borel versions for every
perturbed metric on one event).

For `C = cube b t` (`t > 0`, `d ≥ 1`), `V = 3C`, `S' = ∂(2C)`, `T = ∂((5/2)C)`:

* `crossB`, `countB`, `capBB`: Borel functions of the metric (MA-3's `setDistInB`, MA-2's `internalCoverNumB`) agreeing on
  length metrics with `Z_C = D^V(S', T)`, `N_ρ(S'; D^V)` and the cap `B_C` (`capB_eq_capBB`);
* `aemeasurable_capB_addFun`: for the fine field `X` and every continuous `g`, `ω ↦ B_C(D_{X+g})` is a.e.-measurable;
* **Weyl comparison of the cap** `capB_le_of_internal_le` (deterministic): if `e^{lo} D₀^V ≤ D₁^V ≤ e^{hi} D₀^V` and `D₀`
  is a length metric, then `B_C(D₁) ≤ N_{e^{−(hi−lo)} Z_C(D₀)/4}(S'; D₀^V)` (constant factors cancel between the crossing
  distance and the covering radius, N6); `ae_capB_addFun_le`: the same a.s. for all `g` with `lo ≤ ξ g ≤ hi` on `3C`,
  `D₁ = D_{X+g}`, `D₀ = D_X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn setDistIn addFun weylScale)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (isCompact_cube isOpen_tripleCube cube_subset_tripleCube)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-! ## Borel versions -/

/-- Borel version of the crossing distance `Z_C = D^{3C}(∂(2C), ∂((5/2)C))`. -/
def crossB (b : Fin d → ℝ) (t : ℝ) (D : ContMetric d) : ℝ≥0∞ :=
  MinkowskiContent.Moments.setDistInB (tripleCube b t) (frontier (dblCube b t)) (frontier (fhCube b t)) D

/-- Borel version of `N_ρ(∂(2C); D^{3C})`. -/
def countB (b : Fin d → ℝ) (t : ℝ) (D : ContMetric d) (ρ : ℝ) : ℝ≥0∞ :=
  (MinkowskiContent.Coarse.internalCoverNumB (tripleCube b t) (frontier (dblCube b t)) (D, ρ) : ℝ≥0∞)

/-- Borel version of the cap `B_C = N_{Z_C/4}(∂(2C); D^{3C})`. -/
def capBB (b : Fin d → ℝ) (t : ℝ) (D : ContMetric d) : ℝ≥0∞ := countB b t D ((crossB b t D).toReal / 4)

theorem measurable_crossB (b : Fin d → ℝ) (t : ℝ) : Measurable (crossB (d := d) b t) :=
  MinkowskiContent.Moments.measurable_setDistInB _ _ _

theorem measurable_countB (b : Fin d → ℝ) (t : ℝ) (ρ : ℝ) : Measurable fun D : ContMetric d => countB b t D ρ :=
  measurable_from_top.comp ((MinkowskiContent.Coarse.measurable_internalCoverNumB _ _).comp
    (measurable_id.prodMk measurable_const))

theorem measurable_capBB (b : Fin d → ℝ) (t : ℝ) : Measurable (capBB (d := d) b t) :=
  measurable_from_top.comp ((MinkowskiContent.Coarse.measurable_internalCoverNumB _ _).comp
    (measurable_id.prodMk (((measurable_crossB b t).ennreal_toReal).div_const 4)))

theorem cubeCross_eq_crossB [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) :
    cubeCross D b t = crossB b t D :=
  MinkowskiContent.Moments.setDistIn_eq_setDistInB hD (isOpen_tripleCube b t) (frontier_dblCube_subset ht)
    (frontier_fhCube_subset ht) (frontier_dblCube_nonempty b ht.le) (frontier_fhCube_nonempty b ht.le)

theorem internalCoverNum_eq_countB {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t)
    (ρ : ℝ) : (internalCoverNum D (tripleCube b t) ρ (frontier (dblCube b t)) : ℝ≥0∞) = countB b t D ρ := by
  rw [MinkowskiContent.Coarse.internalCoverNum_eq_B D hD (isOpen_tripleCube b t) (frontier_dblCube_subset ht) ρ]
  rfl

theorem capB_eq_capBB [NeZero d] {D : ContMetric d} (hD : D.IsLength) {b : Fin d → ℝ} {t : ℝ} (ht : 0 < t) :
    capB D b t = capBB b t D := by
  rw [capB, capBB, ← cubeCross_eq_crossB hD ht, internalCoverNum_eq_countB hD ht]

/-! ## Weyl comparison of the cap -/

/-- **Weyl comparison of the cap** (deterministic): if `e^{lo} D₀^V ≤ D₁^V ≤ e^{hi} D₀^V` on `V = 3C` and `D₀` is a length
metric, then `B_C(D₁) ≤ N_{e^{−(hi−lo)} Z_C(D₀)/4}(∂(2C); D₀^V)`. -/
theorem capB_le_of_internal_le [NeZero d] {D₀ D₁ : ContMetric d} (hD₀ : D₀.IsLength) {b : Fin d → ℝ} {t : ℝ}
    (ht : 0 < t) {lo hi : ℝ}
    (hlo : ∀ z w, ENNReal.ofReal (Real.exp lo) * D₀.internal (tripleCube b t) z w ≤ D₁.internal (tripleCube b t) z w)
    (hhi : ∀ z w, D₁.internal (tripleCube b t) z w ≤ ENNReal.ofReal (Real.exp hi) * D₀.internal (tripleCube b t) z w) :
    capB D₁ b t ≤ (internalCoverNum D₀ (tripleCube b t) (Real.exp (-(hi - lo)) * (cubeCross D₀ b t).toReal / 4)
      (frontier (dblCube b t)) : ℝ≥0∞) := by
  have hZ0 := cubeCross_lt_top hD₀ (b := b) ht
  have hZ1top : cubeCross D₁ b t ≠ ⊤ := by
    have h := MinkowskiContent.Moments.setDistIn_le_mul (A := frontier (dblCube b t)) (B := frontier (fhCube b t))
      (by simp [Real.exp_pos hi]) ENNReal.ofReal_ne_top hhi
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ0.ne) h
  -- `e^{lo} Z(D₀) ≤ Z(D₁)`
  have hlow : ENNReal.ofReal (Real.exp lo) * cubeCross D₀ b t ≤ cubeCross D₁ b t := by
    have h := MinkowskiContent.Moments.setDistIn_le_mul (D₁ := D₀) (D₂ := D₁) (V := tripleCube b t)
      (A := frontier (dblCube b t)) (B := frontier (fhCube b t)) (c := ENNReal.ofReal (Real.exp (-lo)))
      (by simp [Real.exp_pos (-lo)]) ENNReal.ofReal_ne_top fun z w => by
        calc D₀.internal (tripleCube b t) z w
            = ENNReal.ofReal (Real.exp (-lo)) * (ENNReal.ofReal (Real.exp lo) * D₀.internal (tripleCube b t) z w) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
                ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (Real.exp (-lo)) * D₁.internal (tripleCube b t) z w := mul_le_mul_right (hlo z w) _
    calc ENNReal.ofReal (Real.exp lo) * cubeCross D₀ b t
        ≤ ENNReal.ofReal (Real.exp lo) * (ENNReal.ofReal (Real.exp (-lo)) * cubeCross D₁ b t) :=
          mul_le_mul_right h _
      _ = cubeCross D₁ b t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
  have hreal : Real.exp lo * (cubeCross D₀ b t).toReal ≤ (cubeCross D₁ b t).toReal := by
    have := ENNReal.toReal_mono hZ1top hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  -- radius comparison, then N6 with the factor `e^{hi}`
  have h1 : internalCoverNum D₁ (tripleCube b t) ((cubeCross D₁ b t).toReal / 4) (frontier (dblCube b t)) ≤
      internalCoverNum D₁ (tripleCube b t) (Real.exp lo * (cubeCross D₀ b t).toReal / 4) (frontier (dblCube b t)) :=
    MinkowskiContent.Coarse.internalCoverNum_anti_radius D₁ _ _ (by linarith)
  have h2 := MinkowskiContent.Coarse.internalCoverNum_le_of_internal_le (D₁ := D₁) (D₂ := D₀)
    (frontier_dblCube_subset ht) (Real.exp_pos hi) (fun x _ y _ => hhi x y)
    (Real.exp lo * (cubeCross D₀ b t).toReal / 4)
  have hrad : Real.exp lo * (cubeCross D₀ b t).toReal / 4 / Real.exp hi =
      Real.exp (-(hi - lo)) * (cubeCross D₀ b t).toReal / 4 := by
    rw [show -(hi - lo) = lo - hi by ring, Real.exp_sub]; field_simp
  rw [hrad] at h2
  exact ENat.toENNReal_le.2 (h1.trans h2)

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The cap of `D_{X+g}` is a.e.-measurable (it agrees a.s. with the Borel `capBB` of a measurable metric). -/
theorem aemeasurable_capB_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (b : Fin d → ℝ) {t : ℝ} (ht : 0 < t) : AEMeasurable (fun ω => capB (D (addFun (fieldX P W ω) g)) b t) P := by
  have hP := hW.isProbabilityMeasure
  have hm : Measurable fun ω => D (addFun (fieldX P W ω) g) :=
    hD.measurable.comp ((HigherDimLQGMetric.measurable_addFun_left g).comp (MinkowskiContent.Field.measurable_fieldX hW))
  refine ((measurable_capBB b t).comp hm).aemeasurable.congr ?_
  filter_upwards [MinkowskiContent.Coarse.ae_forall_isLength_addFun hD P (MinkowskiContent.Field.isLGFPlusCont_fieldX hW)]
    with ω hω
  exact (capB_eq_capBB (hω g) ht).symm

/-- **Weyl comparison of the cap, a.s.**: a.s., for every continuous `g` with `lo ≤ ξ g ≤ hi` on `3C`,
`B_C(D_{X+g}) ≤ N_{e^{−(hi−lo)} Z_C(D_X)/4}(∂(2C); D_X^{3C})`. -/
theorem ae_capB_addFun_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (b : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (lo hi : ℝ), (∀ x ∈ tripleCube b t, lo ≤ ξ * g x) →
      (∀ x ∈ tripleCube b t, ξ * g x ≤ hi) →
        capB (D (addFun (fieldX P W ω) g)) b t ≤
          (internalCoverNum (D (fieldX P W ω)) (tripleCube b t)
            (Real.exp (-(hi - lo)) * (cubeCross (D (fieldX P W ω)) b t).toReal / 4) (frontier (dblCube b t)) : ℝ≥0∞) := by
  filter_upwards [MinkowskiContent.Field.ae_weylScale_fieldX hD hW, MinkowskiContent.Field.ae_isLength_fieldX hD hW]
    with ω hω hL g lo hi hlo hhi
  have hcmp := fun z w => HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g))
    (fun x y => (hω g x y).symm) (isOpen_tripleCube b t) hlo hhi z w
  exact capB_le_of_internal_le hL ht (fun z w => (hcmp z w).1) (fun z w => (hcmp z w).2)

end Field

end MinkowskiContent.Toll
