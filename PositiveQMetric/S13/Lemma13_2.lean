import PositiveQMetric.S13.GoodShellLaw
import PositiveQMetric.S13.B_17

/-!
# Lemma 13.2 for an arbitrary strong assignment

Blueprint SV-13.12–SV-13.17, paper Lemma 13.2, text lines 2817–2853.
The forward steps SV-13.12 (own-scale law and finite-range fine labels) and
SV-13.13 (a good microscopic shell in every macroscopic crossing) are proved
in `FineScaling`, `FineMetricLaw`, `FineLabels` and `GoodShellLaw`; the
backward steps SV-13.14–SV-13.16 are the checked theorems of `B_14`–`B_16`,
assembled in `B_17.lemmas13_1_13_2_of_predecessors`. This file discharges
all predecessor predicates of that assembly except the three §2 field facts:

* `FineDecompositionInput` ((2.1)–(2.3)): `h = F s + G s` with `G s`
  continuous, for the actual fine versions `F s` on the same white noise;
* `SmoothCorrectionGaussianInput` (Lemmas 2.1/2.4/2.5): Gaussian lower tail
  of the compact infimum of the depth-`m` smooth correction;
* `SmoothCorrectionMomentInput` (Lemma 2.1): exponential moments of the
  compact supremum of the scale-one smooth correction.

The five strong clauses are taken at arbitrary positive `Q`. No canonicality,
upper moment, field-determination or independence of the coarse field is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.S13

local instance (p : Assembly.Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩

/-- The actual compact supremum `sup_W f` of a continuous function. -/
def compactSup {d : ℕ} (f : C(Space d, ℝ)) (W : Set (Space d)) : ℝ := sSup (f '' W)

theorem le_compactSup {d : ℕ} (f : C(Space d, ℝ)) {W : Set (Space d)} (hW : IsCompact W)
    {x : Space d} (hx : x ∈ W) : f x ≤ compactSup f W :=
  le_csSup (hW.image f.continuous).bddAbove ⟨x, hx, rfl⟩

/-- SV-13.15's smooth comparison factor `exp(ξ sup_W G_0)` has every positive
moment, from the exponential moments of Lemma 2.1. -/
theorem lemma21Smooth_of_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Scale → Ω → C(Space d, ℝ)) (hmom : SmoothCorrectionMomentInput P G)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R) :
    Lemma21SmoothInput P
      (fun ω => ENNReal.ofReal (Real.exp (ξ * compactSup (G ⟨1, one_pos⟩ ω) (cbox 0 R)))) := by
  obtain ⟨hm, hexp⟩ := hmom R hR
  refine ⟨ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hm.const_mul ξ)),
    fun ω => ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩, fun q hq => ?_⟩
  have he : ∀ ω, ENNReal.ofReal (Real.exp (ξ * compactSup (G ⟨1, one_pos⟩ ω) (cbox 0 R))) ^ q =
      ENNReal.ofReal (Real.exp (q * ξ * sSup ((G ⟨1, one_pos⟩ ω) '' cbox 0 R))) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
    congr 2
    simp only [compactSup]
    ring
  simp_rw [he]
  exact hexp (q * ξ) (mul_pos hq hξ)

/-- SV-13.15's scale-one comparison: the base crossing is at most
`exp(ξ sup_{cbox 0 b} G_1)` times the unpinned fine crossing at scale one. -/
theorem fineComparison_of_decomposition (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d) (hFm : ∀ s, Measurable (F s))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    SV13_11FineComparisonInput P D h F
      (fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * compactSup (G ⟨1, one_pos⟩ ω) (cbox 0 b))))
      a b := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  have hcov : ∀ r : Scale, ∀ᵐ g ∂μ, ∀ x y : Space p.d,
      D g (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 g)
        (Q * Real.log r.1)) (x, y) := by
    intro r
    simpa only [id_eq, add_zero] using hc μ id hbase.1.isLGFPlusCont r 0
  have hmap : P.map h = μ := wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hplus := fine_isLGFPlusCont_of_decomposition P h hh.1 F hFm G hdec ⟨1, one_pos⟩
  have hgeo := ae_comp_of_map_eq hh.1.measurable.aemeasurable hmap
    (ae_strong_geometry p D hD hQ hcov)
  have hb : 0 < b := ha.trans hab
  filter_upwards [hgeo, (hdec ⟨1, one_pos⟩).2, hD.weyl P h hh.1.isLGFPlusCont,
    hD.weyl P (F ⟨1, one_pos⟩) hplus, hD.length P (F ⟨1, one_pos⟩) hplus] with ω hg hdc hwh hwF hLF
  set G1 := G ⟨1, one_pos⟩ ω
  have hval : Continuous (D (h ω)).toExtMetric.val := by
    apply (D (h ω)).continuous_val_of_bounded_balls
    intro x
    refine (hg.2.1 x 1 ENNReal.one_lt_top).subset fun y hy => ?_
    change D (h ω) (x, y) ≤ 1
    exact (le_of_eq ((D (h ω)).toExtMetric.comm x y)).trans hy
  have hFval : Continuous (D (F ⟨1, one_pos⟩ ω)).toExtMetric.val := by
    have heq : ∀ x y, D (F ⟨1, one_pos⟩ ω) (x, y) = (D (h ω)).toExtMetric.weightedDistOn
        (fun z => Real.exp (p.ξ.1 * (-G1) z)) univ (x, y) := by
      intro x y
      have e : addFun (h ω) (-G1) = F ⟨1, one_pos⟩ ω := by rw [hdc]; exact addFun_neg _ _
      have := hwh (-G1) x y
      rwa [e] at this
    exact continuous_val_of_weighted (D (h ω)) (D (F ⟨1, one_pos⟩ ω)) hval _
      (Real.continuous_exp.comp (continuous_const.mul (-G1).continuous))
      (fun _ => Real.exp_pos _) heq
  have hheq : ∀ x y, D (h ω) (x, y) = (D (F ⟨1, one_pos⟩ ω)).toExtMetric.weightedDistOn
      (fun z => Real.exp (p.ξ.1 * G1 z)) univ (x, y) := by
    intro x y
    rw [hdc]
    exact hwF G1 x y
  exact weyl_cross_upper (D (F ⟨1, one_pos⟩ ω)) (D (h ω)) hFval hLF
    (fun z => Real.exp (p.ξ.1 * G1 z))
    (Real.continuous_exp.comp (continuous_const.mul G1.continuous))
    (fun _ => Real.exp_pos _) hheq 0 hab (cbox 0 b) diff_subset (Real.exp_pos _)
    (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_compactSup G1 (HigherDimLQGMetric.DGZ.isCompact_cbox 0 b) hx) p.ξ.2.le))

/-- SV-13.12: the unpinned fine crossing at any scale and center is positive
and finite almost surely (separation, lower semicontinuity and continuum
finiteness applied to the shifted field `h - G s`). -/
theorem fine_cross_pos_finite (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d) (hFm : ∀ s, Measurable (F s))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G)
    (s : Scale) (z : Space p.d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂P, 0 < cross (D (F s ω)).toExtMetric z a b ∧
      cross (D (F s ω)).toExtMetric z a b < ⊤ :=
  ae_cross_pos_finite p D hD P (F s)
    (fine_isLGFPlusCont_of_decomposition P h hh.1 F hFm G hdec s) z ha hab

/-- **Lemma 13.2** (with Lemma 13.1), paper text lines 2817–2853, for every
strong assignment at arbitrary positive `Q`: all finite components are complete
and geodesic, finite curves are Euclidean continuous, metric-bounded sets are
Euclidean bounded, fixed shell crossings are positive, finite and locally
determined (`SV13_11Input`); for every annular template the normalized
crossings `X_r(z)/(r^{ξQ} e^{ξ h_r(z)})` and the own-scale unpinned fine
crossings have every negative moment uniformly in `r, z` (`SV13_15Input`); and
the identity from `D` to the Euclidean metric is inverse Hölder on compact sets
with a deterministic positive exponent, on one event for all compact sets
(`SV13_16Input`). The probability space carries the white noise `W`, the source
field `h` and its actual fine versions `F s`; the three named §2 field inputs
are the only hypotheses beyond the five strong clauses. -/
theorem lemma13_2 (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d)
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d) (hF : ∀ s, IsFineVersion P W K s (F s))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G)
    (hgauss : SmoothCorrectionGaussianInput P G)
    (hmom : SmoothCorrectionMomentInput P G) :
    SV13_11Input P (fun ω => D (h ω)) h ∧
    (∀ a b : ℝ, 0 < a → a < b → SV13_15Input P D h F p.ξ.1 Q a b) ∧
    SV13_16Input P (fun ω => D (h ω)) := by
  refine lemmas13_1_13_2_of_predecessors p D hD hQ hc P h hh F ?_ ?_ ?_
  · intro a b _ _ s z
    exact normalized_fine_cross_identDistrib p D hD Q hc P W hW K h hh F hF G hdec s z a b
  · intro a b ha hab
    refine ⟨fun m ω => compactInf (G (depthScale m) ω) (cbox 0 (b + 2)),
      goodShell_lowerBound p D hD hQ hc P W hW K h hh F hF G hdec ha hab, ?_⟩
    obtain ⟨C₀, C₂, hC₀, hC₂, hbd⟩ := hgauss (b + 2) (by linarith)
    exact ⟨C₀, C₂, hC₀, hC₂, hbd⟩
  · intro a b ha hab
    exact ⟨_, lemma21Smooth_of_moments P G hmom p.ξ.2 (ha.trans hab),
      fineComparison_of_decomposition p D hD hQ hc P h hh F (fun s => (hF s).measurable) G
        hdec ha hab⟩

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.lemma21Smooth_of_moments
#print axioms PositiveQMetric.S13.fineComparison_of_decomposition
#print axioms PositiveQMetric.S13.fine_cross_pos_finite
#print axioms PositiveQMetric.S13.lemma13_2
