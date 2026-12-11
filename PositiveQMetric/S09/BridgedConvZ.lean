import PositiveQMetric.S09.BridgedNetFubini
import PositiveQMetric.S05.B_ConvSteps

/-!
# The cell crossing variable `Z_S` of the convolution objective (bridged)

The inverse-crossing variable of a cell, `Z_S = C_{n-K} / across(X^{ref}_{n-K}(y_S))` (§5's Lemma 5.2 at
cell scale), for the convolution field. As for the core budget (`BridgedNetFubini`), the reference field at
the cell coordinates `y_S(h, ω)` does not depend on the coarse coordinate `h` (a.s.), so its average over
`h` is an `h`-free version, now **equal** to `Z_S` a.s. (the crossing is a function of the field only):

* `ae_ae_cellRef_eq`: a.s. in `(h, ω)`, for a.e. `h'`, the reference fields at `y_S(h', ω)` and
  `y_S(h, ω)` coincide;
* `refZ` (the reference inverse-crossing variable), `cellZconv` (its `h`-average),
  `ae_refZ_eq_cellZconv`;
* `cellZconv_moment`: §5's `crossing_inverse_moment_conv` (no named input) on the reference space gives
  `∫ cellZconv^s ≤ M_s`, uniformly in the depths, the cell and the block structure.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (acrossDist measurable_acrossDist)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **The reference field at the cell coordinates does not depend on the coarse coordinate.** -/
theorem ae_ae_cellRef_eq (Kn : NoiseKernel d) (ρ : Mollifier d) {K Mb n : ℕ} (hKn : K ≤ n)
    (z : Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), ∀ᵐ h' ∂stdP,
      srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2)) =
        srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) := by
  set r := (dyadicScale (K : ℝ≥0)).1
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  let Good : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → Prop := fun p =>
    (∀ u ∈ coordDense d, copyDiff Kn ρ K Mb n p (z + r • u) =
      cellRemainder Kn ρ K Mb n (z + r • u) p.2) ∧
    (∀ u, srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p) u =
      copyDiff Kn ρ K Mb n p (z + r • u))
  have hGood : ∀ᵐ p ∂μ, Good p := by
    have h1 : ∀ᵐ p ∂μ, ∀ u ∈ coordDense d, copyDiff Kn ρ K Mb n p (z + r • u) =
        cellRemainder Kn ρ K Mb n (z + r • u) p.2 := by
      rw [ae_ball_iff (coordDense_countable (d := d))]
      intro u _
      exact ae_copyDiff_eq_cellRemainder Kn ρ K Mb n (z + r • u)
    filter_upwards [h1, ae_cell_ref_eq_copyDiff (Mb := Mb) Kn ρ hKn z] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  set N' := toMeasurable μ {p | ¬ Good p} with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : μ N' = 0 := by
    rw [hN', measure_toMeasurable]
    exact ae_iff.1 hGood
  have hslice : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
      stdP ((fun h => (h, ω)) ⁻¹' N') = 0 := by
    have h := Measure.prod_apply_symm (μ := stdP)
      (ν := copyLaw (fun _ : CellIdx d K Mb => stdP)) hN'm
    rw [← hμ, hN'0] at h
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hN'm)).1 h.symm
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hslice' : ∀ᵐ p ∂μ, stdP ((fun h => (h, p.2)) ⁻¹' N') = 0 :=
    ae_of_ae_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact hslice)
  filter_upwards [hGood, hslice'] with p hp hsl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsl] with h' hh'N
  have hp' : Good (h', p.2) := by
    by_contra hc
    exact hh'N (subset_toMeasurable μ {p | ¬ Good p} hc)
  have heq : EqOn (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2)) : Space d → ℝ)
      (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p)) (coordDense d) := by
    intro u hu
    rw [hp'.2 u, hp'.1 u hu, ← hp.1 u hu, ← hp.2 u]
  exact ContinuousMap.ext fun u => congrFun
    ((srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z (h', p.2))).continuous.ext_on
      (coordDense_dense (d := d)) (srcX ρ (refFine Kn) (n - K) (cellPoint K Mb z p)).continuous
      heq) u

/-- The reference inverse-crossing variable at depth `N` (§5's Lemma 5.2 quantity). -/
def refZ (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta : ℝ) (zA : Space d)
    (ρo ρi : ℝ) (N : ℕ) (y : Coord) : ℝ :=
  crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R) (chiA - eta) N /
    acrossDist ξ (srcX ρ (refFine Kn) N y) zA ρo ρi

theorem measurable_refZ (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta : ℝ)
    (zA : Space d) (ρo ρi : ℝ) (N : ℕ) : Measurable (refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi N) := by
  have hX := measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0)
  have hm : Measurable fun y : Coord => acrossDist ξ (fun x => srcX ρ (refFine Kn) N y x) zA ρo ρi :=
    measurable_acrossDist (H := fun x y => srcX ρ (refFine Kn) N y x)
      (fun y => (srcX ρ (refFine Kn) N y).continuous)
      (fun x => (ContinuousMap.measurable_eval x).comp hX) ξ zA ρo ρi
  exact measurable_const.div hm

/-- The `h`-free cell crossing variable. -/
def cellZconv (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta : ℝ)
    (zA : Space d) (ρo ρi : ℝ) (K Mb n : ℕ) (z : Space d)
    (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  ∫ h', refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K) (cellPoint K Mb z (h', ω)) ∂stdP

/-- **The cell crossing variable is `h`-free.** -/
theorem ae_refZ_eq_cellZconv (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ)
    (chiA eta : ℝ) (zA : Space d) (ρo ρi : ℝ) {K Mb n : ℕ} (hKn : K ≤ n) (z : Space d) :
    ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K) (cellPoint K Mb z p) =
        cellZconv Kn ρ ξ p₀ R chiA eta zA ρo ρi K Mb n z p.2 := by
  filter_upwards [ae_ae_cellRef_eq (Mb := Mb) Kn ρ hKn z] with p hp
  have hc : (fun h' => refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K) (cellPoint K Mb z (h', p.2)))
      =ᵐ[stdP] fun _ => refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K) (cellPoint K Mb z p) := by
    filter_upwards [hp] with h' hh'
    unfold refZ
    rw [hh']
  unfold cellZconv
  rw [integral_congr_ae hc]
  simp

theorem measurable_cellZconv (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ)
    (chiA eta : ℝ) (zA : Space d) (ρo ρi : ℝ) (K Mb n : ℕ) (z : Space d) :
    Measurable (cellZconv Kn ρ ξ p₀ R chiA eta zA ρo ρi K Mb n z) := by
  have hm : Measurable fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K) (cellPoint K Mb z p) :=
    (measurable_refZ Kn ρ ξ p₀ R chiA eta zA ρo ρi (n - K)).comp (measurable_cellPoint K Mb z)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

/-- **Moments of the cell crossing variable** (§5, no named input), uniform in the depths, the block
structure and the cell. -/
theorem cellZconv_moment (Kn : NoiseKernel d) (ρ : Mollifier d) {R_K : ℝ} (hRK0 : 0 ≤ R_K)
    (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0) {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (zA : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox zA ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ (K Mb n : ℕ), K ≤ n → ∀ z : Space d,
      Integrable (fun ω => cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z ω ^ s)
        (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z ω ^ s
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Mmom := by
  obtain ⟨Mmom, hMpos, hmom⟩ := crossing_inverse_moment_conv stdP isWhiteNoise_canonical Kn
    (refSharp_spec Kn) (refFine_spec Kn) ρ hRK0 hK hRρ0 hRρ hxi hR hp₀ hp₁ htheta hcount hsmall hM
    zA hρi hρ hA chiA eta hs
  refine ⟨Mmom, hMpos, fun K Mb n hKn z => ?_⟩
  obtain ⟨hint, hle⟩ := hmom (n - K)
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  set f : Coord → ℝ := fun y => refZ Kn ρ xi p₀ R chiA eta zA ρo ρi (n - K) y ^ s with hf
  have hfm : Measurable f :=
    (measurable_refZ Kn ρ xi p₀ R chiA eta zA ρo ρi (n - K)).pow_const s
  have hcp := measurePreserving_cellPoint (d := d) K Mb z
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hgm : Measurable fun ω => cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z ω ^ s :=
    (measurable_cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z).pow_const s
  -- the two integrands agree a.s. on the product
  have hae : (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z p.2 ^ s) =ᵐ[μ]
      fun p => f (cellPoint K Mb z p) := by
    filter_upwards [ae_refZ_eq_cellZconv (Mb := Mb) Kn ρ xi p₀ R chiA eta zA ρo ρi hKn z] with p hp
    simp only [hf, hp]
  have hint' : Integrable f stdP := hint
  have hintμ : Integrable (fun p => f (cellPoint K Mb z p)) μ := by
    have := (integrable_map_measure hfm.aestronglyMeasurable hcp.measurable.aemeasurable).1
      (by rw [hcp.map_eq]; exact hint')
    exact this
  have hintμ' : Integrable (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z p.2 ^ s) μ :=
    hintμ.congr hae.symm
  have hintω : Integrable (fun ω => cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z ω ^ s)
      (copyLaw (fun _ : CellIdx d K Mb => stdP)) := by
    have := (integrable_map_measure hgm.aestronglyMeasurable hsnd.measurable.aemeasurable).2
      hintμ'
    rwa [hsnd.map_eq] at this
  refine ⟨hintω, ?_⟩
  have e1 : ∫ ω, cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z ω ^ s
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) =
      ∫ p, cellZconv Kn ρ xi p₀ R chiA eta zA ρo ρi K Mb n z p.2 ^ s ∂μ := by
    rw [← hsnd.map_eq, integral_map hsnd.measurable.aemeasurable hgm.aestronglyMeasurable]
  have e2 : ∫ p, f (cellPoint K Mb z p) ∂μ = ∫ y, f y ∂stdP := by
    rw [← hcp.map_eq, integral_map hcp.measurable.aemeasurable hfm.aestronglyMeasurable]
  rw [e1, integral_congr_ae hae, e2]
  exact hle

end PositiveQMetric

#print axioms PositiveQMetric.ae_ae_cellRef_eq
#print axioms PositiveQMetric.ae_refZ_eq_cellZconv
#print axioms PositiveQMetric.measurable_cellZconv
#print axioms PositiveQMetric.cellZconv_moment
