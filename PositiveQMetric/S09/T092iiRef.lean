import PositiveQMetric.S09.T092iiTail
import PositiveQMetric.S09.T092iiDepth
import PositiveQMetric.S09.T092iiShellConv
import PositiveQMetric.S09.BridgedConsumers
import PositiveQMetric.S09.BridgedNetTransport

/-!
# T09-2ii (5): Lemma 9.1 in the reference model of the convolution field (SV-09.3/09.4/09.5)

The reference model is the canonical white noise `coordLim (coordBasis d)` on `(Coord, stdP)`, its
sharp fields `H_j = coordField (coordBasis d) (sharpKernelMap Kn j)` and its convolution field
`X_N = convField ρ (refFine Kn) N` (`= srcX ρ (refFine Kn) N`). `t092iiRefH` extends the sharp fields
to real depths by a chosen version (only natural depths are ever read).

`t092ii_ref_level_tail`: there are a first good depth `M_N` (measurable, `≤ N+1`, with the
superexponential tail `S05FirstGoodDepthTailInput`), the correction `Z*_N = T_{N,M_N}` (the sharp-field
suprema of SV-09.4 through the first good depth; every fixed exponential moment uniformly in `N`), and a
constant `C0`, such that **on every outcome**, for every `N`, every connected polygonal core `A` in the
shell-center set and in the box, whose projection covers a window `Ioo (c₀-r) (c₀+r)` and whose
`D_N`-mass is at most `L`, carries a section `s` of the window with
`|{t : v < max_{j≤N} (H_j(s t) - αj log 2)^+}| ≤ |J| min(1, (1 + C0 L/C_N) e^{cZ*_N} e^{-cv})`,
`C_N` the §5 crossing envelope. No input.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The reference sharp fields at every real depth: the canonical coordinate fields at natural depths,
a chosen version elsewhere. -/
def t092iiRefH (Kn : NoiseKernel d) (k : ℝ≥0) : Space d → Coord → ℝ :=
  if (⌊k⌋₊ : ℝ≥0) = k then fun x y => coordField (coordBasis d) (sharpKernelMap Kn ⌊k⌋₊) y x
  else Classical.choose (exists_sharpVersion (isWhiteNoise_canonical (d := d)) Kn k)

theorem t092iiRefH_nat (Kn : NoiseKernel d) (j : ℕ) :
    t092iiRefH Kn (j : ℝ≥0) = fun x y => coordField (coordBasis d) (sharpKernelMap Kn j) y x := by
  unfold t092iiRefH
  rw [Nat.floor_natCast, if_pos rfl]

theorem t092iiRefH_isSharpVersion (Kn : NoiseKernel d) (k : ℝ≥0) :
    IsSharpVersion stdP (coordLim (coordBasis d)) Kn k (t092iiRefH Kn k) := by
  unfold t092iiRefH
  split_ifs with h
  · have := isSharpVersion_coordField orthonormal_coordBasis hasCoordExpansion_coordBasis Kn ⌊k⌋₊
    rwa [h] at this
  · exact Classical.choose_spec (exists_sharpVersion (isWhiteNoise_canonical (d := d)) Kn k)

theorem t092ii_ref_isBandVersion (Kn : NoiseKernel d) (j : ℕ) :
    IsBandVersion stdP (coordLim (coordBasis d)) Kn.1 ((2 : ℝ) ^ (-(j : ℝ))) 1
      (fun x y => coordField (coordBasis d) (sharpKernelMap Kn j) y x) := by
  have h := isSharpVersion_coordField orthonormal_coordBasis hasCoordExpansion_coordBasis Kn j
  have e : ((dyadicScale (j : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := by simp [dyadicScale]
  unfold IsSharpVersion at h
  rwa [e] at h

/-- The reference correction `Z*_N = T_{N,M_N}` (SV-09.4 with `C* = 0`). -/
def t092iiRefZ (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sbox : ℝ) (N : ℕ) (y : Coord) : ℝ :=
  coareaCorrection 0 Mdep
    (depthSupMax (fun j x y => coordField (coordBasis d) (sharpKernelMap Kn j) y x) 0 Sbox) N y

theorem t092iiRefZ_nonneg (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sbox : ℝ) (N : ℕ)
    (y : Coord) : 0 ≤ t092iiRefZ Kn Mdep Sbox N y := by
  unfold t092iiRefZ coareaCorrection depthSupMax
  rw [zero_mul, zero_add]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j => ⨆ z : Osc.box (0 : Space d) Sbox,
      |coordField (coordBasis d) (sharpKernelMap Kn j) y z|)
  rw [hj]
  exact Real.iSup_nonneg fun _ => abs_nonneg _

/-- Early depths are dominated by the correction. -/
theorem t092iiRefZ_early (Kn : NoiseKernel d) {Mdep : ℕ → Coord → ℕ} (hMr : ∀ N y, Mdep N y ≤ N + 1)
    (Sbox : ℝ) (N : ℕ) (y : Coord) {j : ℕ} (hj : j < Mdep N y) {x : Space d}
    (hx : x ∈ Osc.box (0 : Space d) Sbox) :
    coordField (coordBasis d) (sharpKernelMap Kn j) y x ≤ t092iiRefZ Kn Mdep Sbox N y := by
  unfold t092iiRefZ coareaCorrection depthSupMax
  rw [zero_mul, zero_add]
  have hjr : j ∈ Finset.range (min (Mdep N y) N + 1) := by
    have := hMr N y
    exact Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.le_sup' (fun j => ⨆ z : Osc.box (0 : Space d) Sbox,
      |coordField (coordBasis d) (sharpKernelMap Kn j) y z|) hjr)
  have hbdd : BddAbove (range fun z : Osc.box (0 : Space d) Sbox =>
      |coordField (coordBasis d) (sharpKernelMap Kn j) y z|) := by
    have hc : IsCompact (Osc.box (0 : Space d) Sbox) := Osc.isCompact_box _ _
    obtain ⟨B, hB⟩ := hc.bddAbove_image
      ((coordField (coordBasis d) (sharpKernelMap Kn j) y).continuous.abs.continuousOn)
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hB ⟨z.1, z.2, rfl⟩
  exact (le_abs_self _).trans (le_ciSup hbdd ⟨x, hx⟩)

/-- **Lemma 9.1 in the reference model of the convolution field.** -/
theorem t092ii_ref_level_tail (Kn : NoiseKernel d) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {Mo : ℕ} (hMo : 1 ≤ Mo)
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) Mo)
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK) (hKc : Kc ⊆ cbox (0 : Space d) RK)
    {Rt At : ℝ} (hRt : 0 ≤ Rt) (hAt : 0 ≤ At) (Tpoly : ℕ → Space d → Set (Space d))
    (hT : ∀ k x, Tpoly k x ⊆ cbox x (Rt * (1 + (k : ℝ)) ^ At * rscale k))
    (Qa : ℝ) {delta alpha r c : ℝ} (hdelta : 0 < delta) (hα : 0 ≤ alpha)
    (hγ : 0 < 1 + xi * alpha - xi * Qa - delta) (hr : a₂ < r) (hc : 0 < c) (hcξ : c ≤ xi)
    (Sbox : ℝ) (hSbox : 0 ≤ Sbox) :
    ∀ eta : ℝ, 0 < eta → eta ≤ delta / 3 →
      ∃ (Mdep : ℕ → Coord → ℕ) (C0 : ℝ), 1 ≤ C0 ∧ (∀ N, Measurable (Mdep N)) ∧
        (∀ N y, Mdep N y ≤ N + 1) ∧ S05FirstGoodDepthTailInput stdP Mdep ∧
        (∀ N, Measurable (t092iiRefZ Kn Mdep Sbox N)) ∧
        (∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
          Integrable (fun y => Real.exp (q * t092iiRefZ Kn Mdep Sbox N y)) stdP ∧
          (∫ y, Real.exp (q * t092iiRefZ Kn Mdep Sbox N y) ∂stdP) ≤ Dq) ∧
        ∀ (N : ℕ) (y : Coord) (Lm : ℝ) (A : PolygonalTrace (Space d)) (i : Fin d) (c₀ : ℝ),
          0 ≤ Lm → IsPreconnected A.trace → A.trace ⊆ Kc → A.trace ⊆ Osc.box (0 : Space d) Sbox →
          A.mass (fun x => ENNReal.ofReal (Real.exp (xi * convField ρ (refFine Kn) N y x))) ≤
            ENNReal.ofReal Lm →
          Ioo (c₀ - r) (c₀ + r) ⊆ (fun x : Space d => x i) '' A.trace →
          ∃ s : ℝ → Space d, (∀ t ∈ Ioo (c₀ - r) (c₀ + r), s t ∈ A.trace ∧ s t i = t) ∧
            ∀ v : ℝ, 0 ≤ v →
              volume.real {t | t ∈ Ioo (c₀ - r) (c₀ + r) ∧ v < finiteBarrier N
                  (fun j t => coordField (coordBasis d) (sharpKernelMap Kn j) y (s t) -
                    alpha * j * Real.log 2) t} ≤
                volume.real (Ioo (c₀ - r) (c₀ + r)) *
                  min 1 (crossingBarrierAmplitude C0 c
                    (Lm / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R)
                      (1 - xi * Qa - eta) N)
                    (t092iiRefZ Kn Mdep Sbox N y) * Real.exp (-c * v)) := by
  have hW := isWhiteNoise_canonical (d := d)
  have hF := refFine_spec Kn
  have hshell := t092ii_shell_lower_depth_conv stdP hW Kn
    (t092iiRefH_isSharpVersion Kn) hF ρ hRK0 hK hRρ0 hRρ hxi hR hp₀ hp₁ htheta hcount hsmall hMo
    ha₁ hκ hgap hA Kc hRK hKc hRt hAt Tpoly hT Qa hdelta
  intro eta heta heta1
  obtain ⟨Cw, cw, k₁, hCw, hcw, hev⟩ := hshell eta heta heta1
  choose E hEm hE using hev
  set Mdep : ℕ → Coord → ℕ := t092iiDepth E with hMdep
  have hMm : ∀ N, Measurable (Mdep N) := measurable_t092iiDepth hEm
  have hMr : ∀ N y, Mdep N y ≤ N + 1 := t092iiDepth_le E
  have hdepth : S05FirstGoodDepthTailInput stdP Mdep :=
    t092ii_firstGoodDepthTail stdP d hCw hcw (fun k N hkN => (hE k N hkN).1)
  obtain ⟨C0, hC0, hdet⟩ := t092ii_level_tail_det (d := d) hxi hα hγ ha₁
    (by linarith) hr hc hcξ
  have hHm : ∀ j z, Measurable
      ((fun j x y => coordField (coordBasis d) (sharpKernelMap Kn j) y x) j z) :=
    fun j z => (t092ii_ref_isBandVersion Kn j).measurable z
  have hHc : ∀ j y, Continuous
      (fun z => (fun j x y => coordField (coordBasis d) (sharpKernelMap Kn j) y x) j z y) :=
    fun j y => (coordField (coordBasis d) (sharpKernelMap Kn j) y).continuous
  refine ⟨Mdep, C0, hC0, hMm, hMr, hdepth, fun N => ?_, ?_, ?_⟩
  · exact measurable_coareaCorrection 0 hMm (fun N m => measurable_depthSupMax hHm hHc _ _ N m) N
  · exact correction_exp_moment_sharp Kn.2 hW (t092ii_ref_isBandVersion Kn) 0 hSbox hMm hMr
      hdepth 0
  intro N y Lm A i c₀ hLm hpre hAK hAB hmass hcov
  have hc' : ∀ n, 0 < lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R n :=
    fun n => lowCrossingQuantile_pos (Nat.pos_of_ne_zero (NeZero.ne d)) stdP _
      (measurable_convField hF ρ) xi hp₀ hp₁ hR n
  have hCn := crossingEnvelope_pos hc' (1 - xi * Qa - eta) N
  refine hdet (convField ρ (refFine Kn) N y)
    (fun j x => coordField (coordBasis d) (sharpKernelMap Kn j) y x) Kc (Osc.box (0 : Space d) Sbox)
    N (Mdep N y) (t092iiRefZ Kn Mdep Sbox N y) _ Lm A i c₀ (t092iiRefZ_nonneg Kn Mdep Sbox N y)
    hCn hLm ?_ ?_ hpre hAK hAB hmass hcov
  · intro k hMk hkN
    have hgood := (hE k N hkN).2 y (t092iiDepth_good hMk hkN)
    have e := t092iiRefH_nat Kn k
    rw [e] at hgood
    exact hgood.1
  · intro k hk x hx
    exact t092iiRefZ_early Kn hMr Sbox N y hk hx

end PositiveQMetric

#print axioms PositiveQMetric.t092iiRefH_isSharpVersion
#print axioms PositiveQMetric.t092ii_ref_level_tail
