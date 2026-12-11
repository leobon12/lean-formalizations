import PositiveQMetric.Bridges.F0.CoordinateRealizationBasis
import HigherDimLFPP.Field.WhiteNoise
import GaussianLQG.Core.Defs

/-!
# Almost-sure convergence of the white-noise coordinate series along a subsequence (COORD-1)

For a vector `g` of the white-noise index space and a sequence `v` in which every vector expands
(`HasCoordExpansion v`, e.g. `v = coordBasis d`), the coordinate partial sums
`Sₘ(y) = ∑_{i<m} yᵢ ⟪g, vᵢ⟫` evaluated at the white-noise coordinates
`yᵢ = W(vᵢ)` differ from `W(g)` by a centered Gaussian of variance `‖∑_{i<m} ⟪g,vᵢ⟫vᵢ - g‖²`
(`hasLaw_coordPartial_sub`, directly from the isonormal law of finite combinations). Along the
deterministic subsequence `coordSubseq g` (chosen with variances `≤ 8⁻ᵐ`), Chebyshev and
Borel–Cantelli give almost-sure convergence to `W(g)` (`ae_tendsto_coordSubseq`), on any
probability space carrying white noise. No martingale or Itô–Nisio theorem is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace PositiveQMetric.Bridges

open GaussianLQG

variable {d : ℕ}

/-- The coordinate partial sum `∑_{i<M} yᵢ aᵢ`. -/
def coordPartial (a : ℕ → ℝ) (M : ℕ) (y : Coord) : ℝ := ∑ i ∈ Finset.range M, y i * a i

theorem measurable_coordPartial (a : ℕ → ℝ) (M : ℕ) : Measurable (coordPartial a M) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _

/-- Every vector is the sum of its expansion in `v` (a complete orthonormal sequence when `v` is
orthonormal); `coordBasis d` is one (`hasSum_coordBasis`). -/
def HasCoordExpansion (v : ℕ → WhiteNoiseIndex d) : Prop :=
  ∀ x : WhiteNoiseIndex d, HasSum (fun i => ⟪x, v i⟫ • v i) x

theorem hasCoordExpansion_coordBasis : HasCoordExpansion (coordBasis d) := hasSum_coordBasis

/-- The coefficients `⟪g, vᵢ⟫` of a vector in the sequence `v`. -/
def coordCoeff (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (i : ℕ) : ℝ := ⟪g, v i⟫

/-- The squared distance from `g` to its `M`-th partial expansion. -/
def coordRem (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (M : ℕ) : ℝ :=
  ‖∑ i ∈ Finset.range M, coordCoeff v g i • v i - g‖ ^ 2

theorem tendsto_coordRem {v : ℕ → WhiteNoiseIndex d} (hvs : HasCoordExpansion v)
    (g : WhiteNoiseIndex d) : Tendsto (coordRem v g) atTop (𝓝 0) := by
  have h1 := (hvs g).tendsto_sum_nat
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

theorem exists_coordSubseq_index {v : ℕ → WhiteNoiseIndex d} (hvs : HasCoordExpansion v)
    (g : WhiteNoiseIndex d) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ coordRem v g M ≤ ((1 : ℝ) / 8) ^ m :=
  ((eventually_ge_atTop m).and ((tendsto_coordRem hvs g).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ((1 : ℝ) / 8) ^ m)))).exists

/-- The deterministic subsequence along which the coordinate series of `g` converges a.s.:
an index `M ≥ m` with remainder `≤ 8⁻ᵐ` (when the expansion converges; always `≥ m`). -/
def coordSubseq (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (m : ℕ) : ℕ :=
  max m (Classical.epsilon fun M : ℕ => m ≤ M ∧ coordRem v g M ≤ ((1 : ℝ) / 8) ^ m)

theorem le_coordSubseq (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (m : ℕ) :
    m ≤ coordSubseq v g m :=
  le_max_left _ _

theorem coordRem_coordSubseq_le {v : ℕ → WhiteNoiseIndex d} (hvs : HasCoordExpansion v)
    (g : WhiteNoiseIndex d) (m : ℕ) :
    coordRem v g (coordSubseq v g m) ≤ ((1 : ℝ) / 8) ^ m := by
  have h := Classical.epsilon_spec (exists_coordSubseq_index hvs g m)
  rw [coordSubseq, max_eq_right h.1]
  exact h.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The error of a coordinate partial sum is a centered Gaussian with the remainder variance. -/
theorem hasLaw_coordPartial_sub (hW : IsWhiteNoise P W) (v : ℕ → WhiteNoiseIndex d)
    (g : WhiteNoiseIndex d) (M : ℕ) :
    HasLaw (fun ω => coordPartial (coordCoeff v g) M (fun i => W (v i) ω) - W g ω)
      (gaussianReal 0 (coordRem v g M).toNNReal) P := by
  let f : Option (Fin M) → WhiteNoiseIndex d := fun o => o.elim g fun i => v i
  let c : Option (Fin M) → ℝ := fun o => o.elim (-1) fun i => coordCoeff v g i
  have h := HigherDimLFPP.IsWhiteNoise.hasLaw_fintype hW f c
  have hfun : (fun ω => ∑ o, c o * W (f o) ω) =
      fun ω => coordPartial (coordCoeff v g) M (fun i => W (v i) ω) - W g ω := by
    funext ω
    rw [Fintype.sum_option]
    simp only [c, f, Option.elim, coordPartial]
    rw [Fin.sum_univ_eq_sum_range (fun i => coordCoeff v g i * W (v i) ω) M]
    simp only [mul_comm (coordCoeff v g _)]
    ring
  have hvar : ‖∑ o, c o • f o‖ ^ 2 = coordRem v g M := by
    rw [Fintype.sum_option]
    simp only [c, f, Option.elim, coordRem]
    rw [Fin.sum_univ_eq_sum_range (fun i => coordCoeff v g i • v i) M, neg_one_smul,
      neg_add_eq_sub]
  rw [hfun, hvar] at h
  exact h

/-- **Almost-sure convergence along the subsequence**: the coordinate partial sums of `g` at the
white-noise coordinates converge to `W(g)` almost surely along `coordSubseq g`. -/
theorem ae_tendsto_coordSubseq (hW : IsWhiteNoise P W) {v : ℕ → WhiteNoiseIndex d}
    (hvs : HasCoordExpansion v) (g : WhiteNoiseIndex d) :
    ∀ᵐ ω ∂P, Tendsto (fun m => coordPartial (coordCoeff v g) (coordSubseq v g m)
      (fun i => W (v i) ω)) atTop (𝓝 (W g ω)) := by
  have hP : IsProbabilityMeasure P := HigherDimLFPP.IsWhiteNoise.isProbabilityMeasure hW
  set D : ℕ → Ω → ℝ := fun m ω =>
    coordPartial (coordCoeff v g) (coordSubseq v g m) (fun i => W (v i) ω) - W g ω
    with hD_def
  set s : ℕ → Set Ω := fun m => {ω | ((1 : ℝ) / 2) ^ m ≤ |D m ω|} with hs_def
  have hsb : ∀ m, P (s m) ≤ ENNReal.ofReal (1 / 2) ^ m := by
    intro m
    refine (QuantumZipper.GFFExist.gs_meas_ge_le
      (hasLaw_coordPartial_sub hW v g (coordSubseq v g m))
      (by positivity : (0 : ℝ) < (1 / 2) ^ m)).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv0 : (0 : ℝ) ≤ coordRem v g (coordSubseq v g m) := sq_nonneg _
    rw [Real.coe_toNNReal _ hv0, div_le_iff₀ (by positivity)]
    calc coordRem v g (coordSubseq v g m) ≤ ((1 : ℝ) / 8) ^ m := coordRem_coordSubseq_le hvs g m
      _ = (1 / 2) ^ m * ((1 / 2) ^ m) ^ 2 := by
          rw [← pow_mul, ← pow_add, show m + m * 2 = 3 * m by ring, pow_mul]; norm_num
  have hsum : ∑' m, P (s m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsb)
    exact (tsum_geometric_lt_top.2 (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
        (by norm_num))).ne
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hbd : ∀ᶠ m in atTop, ‖D m ω‖ ≤ ((1 : ℝ) / 2) ^ m := by
    filter_upwards [hω] with m hm
    simp only [hs_def, mem_ofPred_eq, not_le] at hm
    rw [Real.norm_eq_abs]
    exact hm.le
  have hD : Tendsto (fun m => D m ω) atTop (𝓝 0) :=
    squeeze_zero_norm' hbd (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := hD.add_const (W g ω)
  simp only [hD_def, sub_add_cancel, zero_add] at h
  exact h

end PositiveQMetric.Bridges
