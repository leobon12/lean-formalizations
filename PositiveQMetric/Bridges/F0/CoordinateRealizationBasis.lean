import PositiveQMetric.Field.WhiteNoise
import QuantumZipper.Proofs.GFF.Existence.GaussianSeries

/-!
# An ℕ-indexed complete orthonormal family of the white-noise index space (packet COORD-1)

`S02CoordinateRealizationInput` asks for an orthonormal sequence `v : ℕ → WhiteNoiseIndex d`.
We take a Hilbert basis of `L²(ℝ × ℝ^d)`: it is countable because the space is separable
(`QuantumZipper.GFFExist.gs_countable_of_orthonormal`), and infinite because it can be chosen to
contain the normalized indicators of the disjoint cells `(i, i+1] × B(0,1)`
(`Orthonormal.exists_hilbertBasis_extension`). Reindexing by `ℕ` gives `coordBasis d`, with the
expansion `x = ∑ᵢ ⟪x, vᵢ⟫ vᵢ` of every vector (`hasSum_coordBasis`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PositiveQMetric.Bridges

variable {d : ℕ}

/-- The unit cell `(i, i+1] × B(0,1)` of the white-noise base space. -/
def coordCell (d : ℕ) (i : ℕ) : Set (ℝ × Space d) :=
  Ioc (i : ℝ) (i + 1) ×ˢ Metric.ball (0 : Space d) 1

theorem measurableSet_coordCell (i : ℕ) : MeasurableSet (coordCell d i) :=
  measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet

theorem volume_coordCell (i : ℕ) :
    volume (coordCell d i) = volume (Metric.ball (0 : Space d) 1) := by
  rw [coordCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  simp

theorem volume_coordCell_ne_top (i : ℕ) : volume (coordCell d i) ≠ ⊤ := by
  rw [volume_coordCell]
  exact measure_ball_lt_top.ne

theorem coordCell_inter_eq_empty {i j : ℕ} (hij : i ≠ j) :
    coordCell d i ∩ coordCell d j = ∅ := by
  ext x
  simp only [coordCell, mem_inter_iff, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨h1, h2⟩, -⟩, ⟨⟨h3, h4⟩, -⟩⟩
  have hij' : (i : ℝ) < j + 1 := h1.trans_le h4
  have hji' : (j : ℝ) < i + 1 := h3.trans_le h2
  have a1 : i < j + 1 := by exact_mod_cast hij'
  have a2 : j < i + 1 := by exact_mod_cast hji'
  omega

/-- The (positive) volume of the unit ball of `ℝ^d`. -/
def coordBallVol (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Space d) 1)

theorem coordBallVol_pos : 0 < coordBallVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space d) one_pos).ne'
    measure_ball_lt_top.ne

/-- The normalized indicator of the `i`-th cell. -/
def coordCellVec (d : ℕ) (i : ℕ) : WhiteNoiseIndex d :=
  (Real.sqrt (coordBallVol d))⁻¹ •
    indicatorConstLp 2 (measurableSet_coordCell i) (volume_coordCell_ne_top i) (1 : ℝ)

theorem orthonormal_coordCellVec : Orthonormal ℝ (coordCellVec d) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hc := coordBallVol_pos (d := d)
  rw [coordCellVec, coordCellVec, real_inner_smul_left, real_inner_smul_right,
    L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_coordCell i)
      (measurableSet_coordCell j) (volume_coordCell_ne_top i) (volume_coordCell_ne_top j)]
  have h11 : (inner ℝ (1 : ℝ) (1 : ℝ)) = 1 := by simp
  rw [h11, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [inter_self, measureReal_def, volume_coordCell]
    change (Real.sqrt (coordBallVol d))⁻¹ * ((Real.sqrt (coordBallVol d))⁻¹ * coordBallVol d) = 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp only [hij, ↓reduceIte]
    rw [coordCell_inter_eq_empty hij, measureReal_empty, mul_zero, mul_zero]

/-- A complete orthonormal sequence: orthonormal, with the expansion of every vector. -/
theorem exists_coordBasis (d : ℕ) :
    ∃ v : ℕ → WhiteNoiseIndex d, Orthonormal ℝ v ∧
      ∀ x : WhiteNoiseIndex d, HasSum (fun i => ⟪x, v i⟫ • v i) x := by
  have hu := orthonormal_coordCellVec (d := d)
  have hinj : Function.Injective (coordCellVec d) := hu.linearIndependent.injective
  have hs : Orthonormal ℝ (Subtype.val : range (coordCellVec d) → WhiteNoiseIndex d) :=
    (orthonormal_subtype_range hinj).2 hu
  obtain ⟨w, b, hsw, hb⟩ := hs.exists_hilbertBasis_extension
  have hcount : Countable w := QuantumZipper.GFFExist.gs_countable_of_orthonormal b.orthonormal
  have hinf : Infinite w := ((infinite_range_of_injective hinj).mono hsw).to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable w
  let e : w ≃ ℕ := Denumerable.eqv w
  refine ⟨fun i => b (e.symm i), b.orthonormal.comp _ e.symm.injective, fun x => ?_⟩
  have h := (e.symm.hasSum_iff (f := fun i => b.repr x i • b i)).2 (b.hasSum_repr x)
  simp only [Function.comp_def, HilbertBasis.repr_apply_apply] at h
  simpa only [real_inner_comm] using h

/-- The fixed complete orthonormal sequence of `WhiteNoiseIndex d` used for the coordinates. -/
def coordBasis (d : ℕ) : ℕ → WhiteNoiseIndex d := Classical.choose (exists_coordBasis d)

theorem orthonormal_coordBasis : Orthonormal ℝ (coordBasis d) :=
  (Classical.choose_spec (exists_coordBasis d)).1

theorem hasSum_coordBasis (x : WhiteNoiseIndex d) :
    HasSum (fun i => ⟪x, coordBasis d i⟫ • coordBasis d i) x :=
  (Classical.choose_spec (exists_coordBasis d)).2 x

end PositiveQMetric.Bridges
