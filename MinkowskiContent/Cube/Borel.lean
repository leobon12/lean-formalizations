import MinkowskiContent.Cube.Scaling
import MinkowskiContent.Cube.Weights

/-!
# Cube assembly (packet MA-6): Borel versions and translation averages

* `exists_measurable_scount`: a.s., `(a, s, ε) ↦ N̄_ε(cube a s; D_X^{3C})` (`s > 0`) is a section of a Borel function of
  `(ω, a, s, ε)` (from MA-2's `exists_measurable_internalCoverNum_addFun`); `chiBarB` is the induced Borel version of
  `χ̄` (`chiBar_eq_chiBarB`).
* `integral_sum_desc_eq` / `lintegral_sum_desc_eq` (**(13.3)**): `∫_{Z₀} Σ_{κ ∈ D_n} G(z + r_n κ) dz =
  ∫ r_n^{-d} w_n(x) G(x) dx`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-! ## Borel versions -/

/-- `χ̄` computed from a function `SB` standing for the smoothed counts. -/
def chiBarB {α : Type*} (SB : α × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞) (m : ℕ) (ω : α) (a : Fin d → ℝ) (s ε : ℝ) : ℝ :=
  ((SB (ω, a, s, ε)).toReal - 1) -
    ∑ κ ∈ descIdx d m 1, ((SB (ω, descCorner a s m 1 κ, s / m ^ 1, ε)).toReal - 1)

theorem measurable_descCorner (s : ℝ) (m n : ℕ) (κ : Fin d → ℕ) :
    Measurable fun a : Fin d → ℝ => descCorner a s m n κ :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _

theorem measurable_chiBarB {α : Type*} [MeasurableSpace α] {SB : α × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞}
    (hSB : Measurable SB) (m : ℕ) (s ε : ℝ) :
    Measurable fun p : α × (Fin d → ℝ) => chiBarB SB m p.1 p.2 s ε := by
  unfold chiBarB
  refine ((hSB.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).ennreal_toReal.sub_const _).sub
    (Finset.measurable_sum _ fun κ _ => ?_)
  exact (hSB.comp (measurable_fst.prodMk (((measurable_descCorner s m 1 κ).comp measurable_snd).prodMk
    measurable_const))).ennreal_toReal.sub_const _

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem image_affine_unit_tripleCube {s : ℝ} (hs : 0 < s) (a : Fin d → ℝ) :
    (fun x : Rd d => s • x + WithLp.toLp 2 a) '' tripleCube 0 1 = tripleCube a s := by
  rw [image_affine_tripleCube hs]
  congr 1
  · funext i; simp
  · ring

omit [NeZero d] in
theorem image_affine_unit_cube {s : ℝ} (hs : 0 < s) (a : Fin d → ℝ) :
    (fun x : Rd d => s • x + WithLp.toLp 2 a) '' cube 0 1 = cube a s := by
  rw [image_affine_cube hs]
  congr 1
  · funext i; simp
  · ring

/-- A.s., the internal counts of `D_X` of all cubes are sections of one Borel function. -/
theorem exists_measurable_tcount (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∃ TB : Ω × (Fin d → ℝ) × ℝ × ℝ → ℕ∞, Measurable TB ∧
      ∀ᵐ ω ∂P, ∀ (a : Fin d → ℝ) (s ε : ℝ), 0 < s → tcount (D (fieldX P W ω)) a s ε = TB (ω, a, s, ε) := by
  have := hW.isProbabilityMeasure
  obtain ⟨F, hF, hFae⟩ := Coarse.exists_measurable_internalCoverNum_addFun hD P (Field.isLGFPlusCont_fieldX hW)
    (Scale.isOpen_tripleCube (0 : Fin d → ℝ) 1) (Scale.cube_subset_tripleCube one_pos)
  have hL : Measurable fun a : Fin d → ℝ => (WithLp.toLp 2 a : Rd d) :=
    WithLp.measurable_toLp 2 _
  refine ⟨fun q => F ((q.1, 0), WithLp.toLp 2 q.2.1, q.2.2.1, q.2.2.2), ?_, ?_⟩
  · exact hF.comp ((measurable_fst.prodMk measurable_const).prodMk ((hL.comp measurable_snd.fst).prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))
  filter_upwards [hFae] with ω hω a s ε hs
  have h := hω 0 (WithLp.toLp 2 a) s ε hs.ne'
  rw [addFun_zero, image_affine_unit_tripleCube hs, image_affine_unit_cube hs] at h
  exact h

/-- A.s., the smoothed counts of `D_X` of all cubes are sections of one Borel function. -/
theorem exists_measurable_scount (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) :
    ∃ SB : Ω × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞, Measurable SB ∧
      ∀ᵐ ω ∂P, ∀ (a : Fin d → ℝ) (s ε : ℝ), 0 < s → scount ρ (D (fieldX P W ω)) a s ε = SB (ω, a, s, ε) := by
  obtain ⟨TB, hTB, hTBae⟩ := exists_measurable_tcount hD hW
  have h1 := Coarse.measurable_lintegral_radius (α := Ω × (Fin d → ℝ) × ℝ)
    (F := fun q => TB (q.1.1, q.1.2.1, q.1.2.2, q.2))
    (hTB.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk
      measurable_snd)))) hρ.ennreal_ofReal
  refine ⟨fun q => ∫⁻ v, ENNReal.ofReal (ρ v) * (TB (q.1, q.2.1, q.2.2.1, v * q.2.2.2) : ℝ≥0∞), ?_, ?_⟩
  · exact h1.comp ((measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd)
  filter_upwards [hTBae] with ω hω a s ε hs
  unfold scount
  simp only [hω _ _ _ hs]

theorem chiBar_eq_chiBarB {ρ : ℝ → ℝ} {m : ℕ} (hm : 0 < m) {SB : Ω × (Fin d → ℝ) × ℝ × ℝ → ℝ≥0∞} {ω : Ω}
    (hω : ∀ (a : Fin d → ℝ) (s ε : ℝ), 0 < s → scount ρ (D (fieldX P W ω)) a s ε = SB (ω, a, s, ε))
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    chiBar ρ m (D (fieldX P W ω)) a s ε = chiBarB SB m ω a s ε := by
  unfold chiBar vbar chiBarB
  rw [hω a s ε hs]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [hω _ _ ε (by positivity)]

end MinkowskiContent.Cube
