import PositiveQMetric.S09.BridgedNetAffine
import PositiveQMetric.S09.BridgedNetTransport
import PositiveQMetric.Field.StationaryRealization
import PositiveQMetric.Field.StationaryScaling

/-!
# Proposition 8.2 at the scale of a cell, for the convolution density (bridged)

On any probability space with a white noise `W`, a fine version `Fd` (cutoff `1`) and a sharp version
`H_K`, around any centre `z` at scale `r = 2^{-K}`:

* `convolutionVector_cell`: the fine convolution vector at `z + r y` is the rescaled (`simL2`) unit-scale
  vector `q_{n-K}(y)` (F-0's `convolutionVector_scale`);
* `ae_cell_fine_eq_ref`: a.s., for every `y`, the fine remainder of (2.10) at `z + r y` equals the
  reference convolution field at depth `n - K` read at the coordinate map of the cell noise
  `W ∘ simL2(z, r)` (`cellNoise`);
* `srcX_cell_split`: hence `X_n(z + r y) = (H_K * ρ_{2^{-n}})(z + r y) + X^{ref}_{n-K}(y_z ω)(y)`;
* `s08_reference_net`: §8 (`proposition_8_2_net_actual`) once on the reference space;
* `cell_net_of_reference`: §8's net data for the actual density `e^{ξ X_n}` at the cell, with the
  reference constants, core `y ↦ z + r y` image of the reference core at `y_z ω`, coefficient
  `3 C R 2^{-cL} · e^{2ξG}` and core budget `r e^{ξ(c+G)} B Y(y_z ω)`, whenever the coarse convolution
  stays within `G` of a level `c` on the unit working region.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (simL2)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The white noise of a cell: `W` rescaled around `z` by `2^{-K}`. -/
def cellNoise {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ) (z : Space d) (K : ℕ) :
    WhiteNoiseIndex d → Ω → ℝ :=
  fun g => W (simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z (dyadicScale (K : ℝ≥0)).2 g)

omit [NeZero d] in
theorem isWhiteNoise_cellNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (z : Space d) (K : ℕ) :
    IsWhiteNoise P (cellNoise W z K) :=
  hW.comp_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z (dyadicScale (K : ℝ≥0)).2

/-- **The fine convolution vector of a cell is the rescaled unit-scale vector.** -/
theorem convolutionVector_cell (Kn : NoiseKernel d) (ρ : Mollifier d) {K n : ℕ} (hKn : K ≤ n)
    (z y : Space d) :
    convolutionVector Kn (dyadicScale (K : ℝ≥0)) ρ (dyadicScale (n : ℝ≥0))
        (z + (dyadicScale (K : ℝ≥0)).1 • y) =
      simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z (dyadicScale (K : ℝ≥0)).2
        (convKernelMap Kn ρ (n - K) y) := by
  have h := convolutionVector_scale Kn ρ (dyadicScale (K : ℝ≥0)) ⟨1, zero_lt_one⟩
    (dyadicScale ((n - K : ℕ) : ℝ≥0)) z y
  rw [convKernelMap_apply]
  refine Eq.trans ?_ h
  have e1 : dyadicScale (K : ℝ≥0) =
      ⟨(dyadicScale (K : ℝ≥0)).1 * (⟨1, zero_lt_one⟩ : Scale).1,
        mul_pos (dyadicScale (K : ℝ≥0)).2 (⟨1, zero_lt_one⟩ : Scale).2⟩ :=
    Subtype.ext (mul_one _).symm
  have e2 : dyadicScale (n : ℝ≥0) =
      ⟨(dyadicScale (K : ℝ≥0)).1 * (dyadicScale ((n - K : ℕ) : ℝ≥0)).1,
        mul_pos (dyadicScale (K : ℝ≥0)).2 (dyadicScale ((n - K : ℕ) : ℝ≥0)).2⟩ := by
    apply Subtype.ext
    change (dyadicScale (n : ℝ≥0)).1 =
      (dyadicScale (K : ℝ≥0)).1 * (dyadicScale ((n - K : ℕ) : ℝ≥0)).1
    have hc : (((n - K : ℕ) : ℝ≥0)) = (n : ℝ≥0) - (K : ℝ≥0) := Nat.cast_tsub n K
    rw [hc]
    exact (dyadicScale_mul_sub _ _ (by exact_mod_cast hKn)).symm
  rw [← e1, ← e2]

/-- **Pathwise identification of the fine field of a cell.** -/
theorem ae_cell_fine_eq_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {K n : ℕ} (hKn : K ≤ n) {HK : Space d → Ω → ℝ} (hHK : IsSharpVersion P W Kn (K : ℝ≥0) HK)
    (z : Space d) :
    ∀ᵐ ω ∂P, ∀ y, srcX ρ (refFine Kn) (n - K) (wnCoordMap (cellNoise W z K) ω) y =
      stationaryField ρ (n : ℝ≥0) (fineBelow (Fd ω) ⟨fun u => HK u ω, hHK.continuous ω⟩)
        (z + (dyadicScale (K : ℝ≥0)).1 • y) := by
  refine ae_refX_wnCoordMap_eq (isWhiteNoise_cellNoise hW z K) Kn ρ (n - K)
    (Xf := fun ω y => stationaryField ρ (n : ℝ≥0)
      (fineBelow (Fd ω) ⟨fun u => HK u ω, hHK.continuous ω⟩) (z + (dyadicScale (K : ℝ≥0)).1 • y))
    (fun ω => (continuous_stationaryField ρ _ _).comp
      (continuous_const.add (continuous_const_smul _))) fun y => ?_
  have h := stationaryFine_ae_eq hW Kn hF ρ (K : ℝ≥0) (n : ℝ≥0) hHK
    (z + (dyadicScale (K : ℝ≥0)).1 • y)
  refine h.trans (Filter.EventuallyEq.of_eq ?_)
  funext ω
  change W (convolutionVector Kn (dyadicScale (K : ℝ≥0)) ρ (dyadicScale (n : ℝ≥0))
    (z + (dyadicScale (K : ℝ≥0)).1 • y)) ω = cellNoise W z K (convKernelMap Kn ρ (n - K) y) ω
  rw [convolutionVector_cell Kn ρ hKn z y]
  rfl

/-- **(2.10) at a cell.** A.s., for every `y`, the convolution field at `z + r y` is the coarse
convolution plus the pulled-back reference field. -/
theorem srcX_cell_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {K n : ℕ} (hKn : K ≤ n) {HK : Space d → Ω → ℝ} (hHK : IsSharpVersion P W Kn (K : ℝ≥0) HK)
    (z : Space d) :
    ∀ᵐ ω ∂P, ∀ y, srcX ρ Fd n ω (z + (dyadicScale (K : ℝ≥0)).1 • y) =
      coarseMollification ρ (n : ℝ≥0) ⟨fun u => HK u ω, hHK.continuous ω⟩
          (z + (dyadicScale (K : ℝ≥0)).1 • y) +
        srcX ρ (refFine Kn) (n - K) (wnCoordMap (cellNoise W z K) ω) y := by
  filter_upwards [ae_cell_fine_eq_ref hW Kn hF ρ hKn hHK z] with ω hω y
  rw [hω y]
  exact stationaryField_split ρ (n : ℝ≥0) (Fd ω) ⟨fun u => HK u ω, hHK.continuous ω⟩ _

omit [NeZero d] in
/-- **Oscillation of a mollification.** If `H` stays within `G` of `c` on the box of radius `Rρ ε`
around `x`, so does its mollification at `x`. -/
theorem abs_coarseMollification_sub_le (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (t : ℝ≥0) (H : C(Space d, ℝ)) (x : Space d)
    {c G : ℝ} (hG : ∀ u ∈ cbox x (Rρ * (dyadicScale t).1), |H u - c| ≤ G) :
    |coarseMollification ρ t H x - c| ≤ G := by
  set m := mollifierTest ρ (dyadicScale t) x with hm
  have hsupp := mollifierTest_tsupport_subset_cbox ρ hρ (dyadicScale t) x
  have hcpt : HasCompactSupport m := m.hasCompactSupport
  have hmc : Continuous m := m.contDiff.continuous
  have hmi : Integrable m := hmc.integrable_of_hasCompactSupport hcpt
  have hmH : Integrable fun u => m u * H u :=
    (hmc.mul H.continuous).integrable_of_hasCompactSupport (hcpt.mul_right)
  have h1 : ∫ u, m u = 1 := integral_mollifierTest ρ (dyadicScale t) x
  have heq : coarseMollification ρ t H x - c = ∫ u, m u * (H u - c) := by
    rw [coarseMollification_eq_integral]
    have : (fun u => m u * (H u - c)) = fun u => m u * H u - m u * c := by
      funext u; ring
    rw [this, integral_sub hmH (hmi.mul_const c), integral_mul_const, h1, one_mul]
  rw [heq]
  have hbound : ∀ u, ‖m u * (H u - c)‖ ≤ m u * G := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierTest_nonneg ρ _ x u)]
    by_cases hu : u ∈ tsupport m
    · exact mul_le_mul_of_nonneg_left (hG u (hsupp hu)) (mollifierTest_nonneg ρ _ x u)
    · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul, zero_mul]
  calc |∫ u, m u * (H u - c)| = ‖∫ u, m u * (H u - c)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, m u * G := norm_integral_le_of_norm_le (hmi.mul_const G) (Filter.Eventually.of_forall hbound)
    _ = G := by rw [integral_mul_const, h1, one_mul]

/-- **§8's net at a cell, from the reference net.** On the event of (2.10) at the cell (a.s.), whenever
the coarse convolution stays within `G` of a level `c` on `z + r · cbox 0 (r₁ + η)`, the reference net
data at the cell coordinates `y_z ω` transport to a net for the actual density `e^{ξ X_n}` at the cell,
with coefficient multiplied by `e^{2ξG}` and core budget by `r e^{ξ(c+G)}`. -/
theorem cell_net_of_reference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {K n : ℕ} (hKn : K ≤ n) {HK : Space d → Ω → ℝ} (hHK : IsSharpVersion P W Kn (K : ℝ≥0) HK)
    (z : Space d) {ξ r₀ r₁ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {coreR : Coord → PolygonalTrace (Space d)} {coefR budR : Coord → ℝ≥0∞}
    (hnet : ∀ y : Coord, NetAttaches
      (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) y x)))
      (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (coreR y) (coefR y) (budR y)) :
    ∀ᵐ ω ∂P, ∀ c G : ℝ,
      (∀ y ∈ cbox (0 : Space d) (r₁ + η),
        |coarseMollification ρ (n : ℝ≥0) ⟨fun u => HK u ω, hHK.continuous ω⟩
          (z + (dyadicScale (K : ℝ≥0)).1 • y) - c| ≤ G) →
      NetAttaches (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ Fd n ω x))) z
          ((dyadicScale (K : ℝ≥0)).1 * r₀) ((dyadicScale (K : ℝ≥0)).1 * r₁)
          (blockHomothety z (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => z + x) '' s08Band (r₀ - η) (r₁ + η)))
          (((coreR (wnCoordMap (cellNoise W z K) ω)).s09translate z).homothety z
            (dyadicScale (K : ℝ≥0)).2.ne')
          (coefR (wnCoordMap (cellNoise W z K) ω) * ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (ENNReal.ofReal (Real.exp (ξ * (c - G))))⁻¹)
          (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (ξ * (c + G))) * budR (wnCoordMap (cellNoise W z K) ω))) ∧
      (((coreR (wnCoordMap (cellNoise W z K) ω)).s09translate z).homothety z
          (dyadicScale (K : ℝ≥0)).2.ne').mass
          (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ Fd n ω x))) ≤
        ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
          (ENNReal.ofReal (Real.exp (ξ * (c + G))) *
            (coreR (wnCoordMap (cellNoise W z K) ω)).mass
              (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K)
                (wnCoordMap (cellNoise W z K) ω) x)))) := by
  filter_upwards [srcX_cell_split hW Kn hF ρ hKn hHK z] with ω hω c G hosc
  set yz := wnCoordMap (cellNoise W z K) ω
  set r := (dyadicScale (K : ℝ≥0)).1
  have hband : s08Band (r₀ - η) (r₁ + η) ⊆ cbox (0 : Space d) (r₁ + η) := by
    intro x hx i
    simpa using (hx.1 i).le
  have hbandW : cbox (0 : Space d) r₁ \ obox (0 : Space d) r₀ ⊆ cbox (0 : Space d) (r₁ + η) := by
    intro x hx i
    exact (hx.1 i).trans (by linarith)
  have hlo : ∀ y ∈ cbox (0 : Space d) (r₁ + η),
      ENNReal.ofReal (Real.exp (ξ * (c - G))) *
          ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) yz y)) ≤
        ENNReal.ofReal (Real.exp (ξ * srcX ρ Fd n ω (z + r • y))) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hω y]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := (abs_le.mp (hosc y hy)).1
    nlinarith
  have hhi : ∀ y ∈ cbox (0 : Space d) (r₁ + η),
      ENNReal.ofReal (Real.exp (ξ * srcX ρ Fd n ω (z + r • y))) ≤
        ENNReal.ofReal (Real.exp (ξ * (c + G))) *
          ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) (n - K) yz y)) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hω y]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have := (abs_le.mp (hosc y hy)).2
    nlinarith
  exact netAttaches_of_unit_affine z (dyadicScale (K : ℝ≥0)).2 (hnet yz) hband hbandW hlo hhi
    (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

omit [NeZero d] in
/-- Moments of a reference variable read at the cell coordinates equal its reference moments. -/
theorem lintegral_comp_wnCoordMap_cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (z : Space d) (K : ℕ)
    {Y : Coord → ℝ≥0∞} (hY : Measurable Y) :
    ∫⁻ ω, Y (wnCoordMap (cellNoise W z K) ω) ∂P = ∫⁻ y, Y y ∂stdP :=
  (measurePreserving_wnCoordMap (isWhiteNoise_cellNoise hW z K)).lintegral_comp hY

end PositiveQMetric

#print axioms PositiveQMetric.convolutionVector_cell
#print axioms PositiveQMetric.ae_cell_fine_eq_ref
#print axioms PositiveQMetric.srcX_cell_split
#print axioms PositiveQMetric.abs_coarseMollification_sub_le
#print axioms PositiveQMetric.cell_net_of_reference
#print axioms PositiveQMetric.lintegral_comp_wnCoordMap_cell
