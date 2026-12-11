import PositiveQMetric.Bridges.F0.CoordinateRealization

/-!
# The canonical white noise on coordinate space (packet COORD-1)

For an orthonormal sequence `v` in which every vector expands (`HasCoordExpansion v`, e.g.
`coordBasis d`), the coordinate-series values `coordLim v` form a white noise on `(Coord, stdP)`
(`isWhiteNoise_coordLim`) whose `v`-coordinates are exactly the identity
(`coordLim_basis : coordLim v (v i) y = y i` for every `y`). The coordinate fields
`coordField v (sharpKernelMap K k)` are sharp versions for this white noise
(`isSharpVersion_coordField`). So the fields of `S02CoordinateRealizationInput` can be read
directly on the coordinate space: the realization map is the field of the canonical white noise.
This is the form the §9 block presentation asks for ("the coarse field a band version of a
coordinate white noise on `Coord`").
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace PositiveQMetric.Bridges

open GaussianLQG GaussianLQG.GaussLp

variable {d : ℕ}

/-- The coordinate partial sum of a basis vector is the coordinate itself once it is long enough. -/
theorem coordPartial_basis {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v) {i M : ℕ}
    (hiM : i < M) (y : Coord) : coordPartial (coordCoeff v (v i)) M y = y i := by
  rw [coordPartial, Finset.sum_eq_single i]
  · rw [coordCoeff, real_inner_self_eq_norm_sq, hv.norm_eq_one, one_pow, mul_one]
  · intro l _ hli
    rw [coordCoeff, hv.inner_eq_zero (Ne.symm hli), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hiM) h

/-- The `v`-coordinates of the canonical white noise are the identity, for every `y`. -/
theorem coordLim_basis {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v) (i : ℕ) (y : Coord) :
    coordLim v (v i) y = y i := by
  have h : Tendsto (fun m => coordPartial (coordCoeff v (v i)) (coordSubseq v (v i) m) y) atTop
      (𝓝 (y i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with m hm
    exact (coordPartial_basis hv (Nat.lt_of_succ_le (hm.trans (le_coordSubseq v (v i) m))) y).symm
  exact h.limsup_eq

theorem coordLim_coords {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v) (y : Coord) :
    (fun i => coordLim v (v i) y) = y :=
  funext fun i => coordLim_basis hv i y

/-- On any white-noise space, the coordinate-series value at the white-noise coordinates is the
white-noise value, almost surely. -/
theorem ae_coordLim_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {v : ℕ → WhiteNoiseIndex d}
    (hvs : HasCoordExpansion v) (g : WhiteNoiseIndex d) :
    ∀ᵐ ω ∂P, coordLim v g (fun i => W (v i) ω) = W g ω := by
  filter_upwards [ae_tendsto_coordSubseq hW hvs g] with ω h
  exact h.limsup_eq

/-- **The canonical white noise on coordinate space.** `g ↦ coordLim v g` is an isonormal process
on `(Coord, stdP)`. -/
theorem isWhiteNoise_coordLim {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v)
    (hvs : HasCoordExpansion v) : IsWhiteNoise stdP (coordLim v) := by
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise d
  have hΦ := PositiveQMetric.Lit.whiteNoise_orthonormal_hasLaw hW₀ hv
  have hΦm : Measurable (fun ω : Coord => fun i => W₀ (v i) ω) :=
    measurable_pi_iff.2 fun i => hW₀.measurable _
  refine ⟨measurable_coordLim v, ?_⟩
  intro ι _ f c
  have hhm : Measurable (fun y : Coord => ∑ j, c j * coordLim v (f j) y) :=
    Finset.measurable_sum _ fun j _ => (measurable_coordLim v (f j)).const_mul (c j)
  have hlaw := hW₀.hasLaw f c
  have hae : (fun ω : Coord => ∑ j, c j * coordLim v (f j) (fun i => W₀ (v i) ω)) =ᵐ[stdP]
      fun ω => ∑ j, c j * W₀ (f j) ω := by
    have hall : ∀ᵐ ω ∂stdP, ∀ j, coordLim v (f j) (fun i => W₀ (v i) ω) = W₀ (f j) ω :=
      ae_all_iff.2 fun j => ae_coordLim_eq hW₀ hvs (f j)
    filter_upwards [hall] with ω hω
    simp only [hω]
  refine ⟨hhm.aemeasurable, ?_⟩
  change stdP.map (fun y : Coord => ∑ j, c j * coordLim v (f j) y) = _
  rw [← hΦ.map_eq, Measure.map_map hhm hΦm]
  have he : ((fun y : Coord => ∑ j, c j * coordLim v (f j) y) ∘ fun ω i => W₀ (v i) ω) =
      fun ω : Coord => ∑ j, c j * coordLim v (f j) (fun i => W₀ (v i) ω) := rfl
  rw [he, Measure.map_congr hae]
  exact hlaw.map_eq

/-- **The coordinate fields are sharp versions for the canonical white noise.** -/
theorem isSharpVersion_coordField {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v)
    (hvs : HasCoordExpansion v) (K : NoiseKernel d) (k : ℕ) :
    IsSharpVersion stdP (coordLim v) K (k : ℝ≥0)
      (fun z y => coordField v (sharpKernelMap K k) y z) := by
  have hWv := isWhiteNoise_coordLim hv hvs
  obtain ⟨H', hH'⟩ := exists_sharpVersion hWv K (k : ℝ≥0)
  let F : Coord → C(Space d, ℝ) := fun y => ⟨fun z => H' z y, hH'.continuous y⟩
  have hF : ∀ z, (fun y => F y z) =ᵐ[stdP] coordLim v (sharpKernelMap K k z) := by
    intro z
    rw [sharpKernelMap_apply, bandVector_eq_bandVec]
    exact hH'.ae_eq z
  have hreal := ae_coordField_eq hWv hvs (sharpKernelMap K k) F hF
  simp only [coordLim_coords hv] at hreal
  refine ⟨fun y => (coordField v (sharpKernelMap K k) y).continuous, fun z =>
    (ContinuousMap.measurable_eval z).comp (measurable_coordField v _), fun z => ?_⟩
  have h1 : (fun y => coordField v (sharpKernelMap K k) y z) =ᵐ[stdP] fun y => F y z := by
    filter_upwards [hreal] with y hy
    rw [hy.2]
  have h2 := hF z
  rw [sharpKernelMap_apply, bandVector_eq_bandVec] at h2
  exact h1.trans h2

end PositiveQMetric.Bridges
