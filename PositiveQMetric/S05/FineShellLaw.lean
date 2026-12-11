import PositiveQMetric.S05.Quantiles
import PositiveQMetric.S05.FineIndependence
import PositiveQMetric.S05.BadChains
import PositiveQMetric.S05.PathCosts
import HigherDimLQGMetric.DGZ.FunctionalsLaw

/-!
# Fine wide-shell laws, including depth zero

SV-05.4, proof of Lemma 5.2, paper text lines 1237–1242 (PDF p. 23).
Scaling uses the same reference wide shell as the low quantile. The strict
bad event is essential when the cutoff-zero crossing has an atom.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox)
open scoped ENNReal

namespace PositiveQMetric

/-- The literal bad label at a translated fine wide shell. -/
def fineShellBad {d : ℕ} {Ω : Type*} (xi : ℝ) (F : Ω → C(Space d, ℝ))
    (s c : ℝ) (R : ℕ) (v : Zd d) : Set Ω :=
  {ω | acrossDist xi (F ω) (latPt s v) (2 * R * s) (R * s) < s * c}

/-- Exact fine scaling and the lower strict-quantile inequality give the
bad-site marginal, without atomlessness and without any subcritical premise. -/
theorem fineShellBad_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(Space d, ℝ))
    (hX : ∀ n, Measurable (X n)) (F : Ω → C(Space d, ℝ))
    (xi : ℝ) {p₀ s : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hs : 0 < s)
    (R n : ℕ) (v : Zd d)
    (hlaw : IdentDistrib (fun ω => fieldPullback s (latPt s v) (F ω)) (X n) P P) :
    P (fineShellBad xi F s (lowCrossingQuantile P X xi p₀ R n) R v) ≤ ENNReal.ofReal p₀ := by
  have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist xi φ 0 (2 * R) R) :=
    measurable_acrossDist (fun φ => φ.continuous)
      (fun z => ContinuousMap.measurable_eval z) xi 0 _ _
  have hid := hlaw.comp hm
  have heq := hid.measure_mem_eq (measurableSet_Iio (a := lowCrossingQuantile P X xi p₀ R n))
  have hsets : fineShellBad xi F s (lowCrossingQuantile P X xi p₀ R n) R v =
      {ω | acrossDist xi (fieldPullback s (latPt s v) (F ω)) 0 (2 * R) R <
        lowCrossingQuantile P X xi p₀ R n} := by
    ext ω
    have hsc := acrossDist_smul_add (latPt s v) xi (F ω) hs (0 : Space d) (2 * R) R
    simp only [smul_zero, add_zero] at hsc
    simp only [fineShellBad, mem_ofPred_eq]
    rw [show 2 * (R : ℝ) * s = s * (2 * R) by ring,
      show (R : ℝ) * s = s * R by ring, hsc]
    exact mul_lt_mul_iff_right₀ hs
  rw [hsets]
  exact (show P {ω | acrossDist xi (fieldPullback s (latPt s v) (F ω)) 0 (2 * R) R <
      lowCrossingQuantile P X xi p₀ R n} =
      P {ω | acrossDist xi (X n ω) 0 (2 * R) R < lowCrossingQuantile P X xi p₀ R n}
      from heq).trans_le (lowCrossingQuantile_strict_lower P X hX xi hp₀ hp₁ R n)

/-- The full product bound for these same bad labels, with the support
enlargement kept explicit. -/
theorem fineShellBad_productBound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (F : Ω → C(Space d, ℝ)) (xi : ℝ) {s B : ℝ} (hs : 0 < s)
    (c : ℝ) {R : ℕ} (hR : 0 < R)
    (hloc : ∀ v : Zd d, ∀ x ∈ cbox (latPt s v) (2 * R * s),
      Measurable[HigherDimLQGMetric.wnsSigma P W (cbox (latPt s v) (B * s)) s]
        (fun ω => F ω x)) :
    ProductBound P (fineShellBad xi F s c R) (⌈2 * B⌉₊ : ℕ) := by
  apply s05_productBound_of_noise_local hW hs
  intro v
  exact fine_crossing_event_local P W F xi (latPt s v) (by positivity)
    (by have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR; nlinarith) (hloc v)

/-- Measurable fine-shell detection, with the exact finite-mesh Peierls
bound before the geometric constants are converted to exponential notation.
The marginal and product bounds are supplied by the preceding two lemmas;
the split is the exact independent coarse/fine decomposition of (4.1). -/
theorem fine_shell_detection_of_mesh_bounds {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hbridge : FiniteCutoffDistanceInput d)
    (X G F : Ω → C(Space d, ℝ)) (hF : Measurable F)
    (hsplit : ∀ᵐ ω ∂P, X ω = G ω + F ω)
    {xi s c w : ℝ} (hxi : 0 ≤ xi) (hs : 0 < s) (hc : 0 < c) (hw : 0 < w)
    (R N L range : ℕ) (hR : 0 < R) (hN : 1 ≤ N)
    (hsmall₁ : ((L : ℝ) + 2) * s < w / 3)
    (hsmall₂ : (2 * (R : ℝ) + 1) * s < 2 * w / 3)
    (p₀ theta : ℝ≥0∞)
    (hmarginal : ∀ v, P (fineShellBad xi F s c R v) ≤ p₀)
    (hproduct : ProductBound P (fineShellBad xi F s c R) range)
    (htheta : theta ≤ 1) (hsmall : p₀ ≤ theta ^ ((range + 1) ^ d))
    (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P Eᶜ ≤ (2 * (N : ℝ≥0∞) + 1) ^ d * (2⁻¹ : ℝ≥0∞) ^ L ∧
      ∀ ω ∈ E, ∀ m : ℝ,
        (∀ x ∈ HigherDimLFPP.DGZ.obox (latPt s (0 : Zd d)) (s * N), m ≤ G ω x) →
        ∀ (path : ℝ → Space d) (a b : ℝ), a ≤ b →
        ContinuousOn path (Icc a b) →
        MapsTo path (Icc a b) (HigherDimLFPP.DGZ.obox (latPt s (0 : Zd d)) (s * N)) →
        (∃ i, w ≤ |path b i - path a i|) →
        ENNReal.ofReal (s * c * Real.exp (xi * m)) ≤
          HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X ω) univ) path a b := by
  let bad := fineShellBad xi F s c R
  have hbad : ∀ v, MeasurableSet (bad v) := fun v =>
    measurableSet_lt
      (measurable_acrossDist (fun ω => (F ω).continuous)
        (fun x => (ContinuousMap.measurable_eval x).comp hF) xi _ _ _) measurable_const
  let B := spanningBadChain bad (boxF (0 : Zd d) N) L
  let Reg := (toMeasurable P {ω | X ω ≠ G ω + F ω})ᶜ
  have hReg : MeasurableSet Reg := (measurableSet_toMeasurable _ _).compl
  have hReg0 : P Regᶜ = 0 := by
    simp only [Reg, compl_compl, measure_toMeasurable]
    exact ae_iff.mp hsplit
  have hB : MeasurableSet B := measurableSet_spanningBadChain hbad _ _
  let E := Reg ∩ Bᶜ
  refine ⟨E, hReg.inter hB.compl, ?_, ?_⟩
  · have hprob := spanningBadChain_probability P bad range p₀ theta hmarginal hproduct
      htheta hsmall hcount (boxF (0 : Zd d) N) L
    rw [card_boxF_ennreal] at hprob
    have heq : Eᶜ = Regᶜ ∪ B := by simp only [E, compl_inter, compl_compl]
    rw [heq]
    exact (measure_union_le _ _).trans (by rwa [hReg0, zero_add])
  · intro ω hω m hm path a b hab hpath hbox hmacro
    have hsplitω : X ω = G ω + F ω := by
      by_contra h
      exact hω.1 (subset_toMeasurable P _ h)
    have hno : ¬ ∃ x ∈ boxF (0 : Zd d) N,
        ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
          (∀ y ∈ γ, ω ∈ bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x := hω.2
    obtain ⟨z, u, v, hzgood, hau, huv, hvb, hstart, hstop, -⟩ :=
      macroscopic_good_wide_shell hs (by exact_mod_cast hR) hw hab hpath hbox hN
        (fun z => ω ∈ bad z) hmacro hsmall₁ hsmall₂ hno
    have hcross : s * c ≤ acrossDist xi (F ω) (latPt s z) (2 * R * s) (R * s) :=
      not_lt.mp hzgood
    have hsub := Icc_subset_Icc hau hvb
    have hcost := (ENNReal.ofReal_le_ofReal hcross).trans
      (fine_crossing_le_weightedLength hbridge xi (F ω) huv.le
        (hpath.mono hsub) (latPt s z) hstart hstop)
    have hscaled := mul_le_mul_right hcost (ENNReal.ofReal (Real.exp (xi * m)))
    have hrestore := coarse_factor_weightedLength xi hxi (G ω) (F ω) hau huv.le hvb
      (fun t ht => hm _ (hbox (hsub ht)))
    rw [finiteCutoff_curveLength_eq hbridge xi (X ω) hpath, hsplitω]
    rw [ENNReal.ofReal_mul (mul_pos hs hc).le, mul_comm]
    exact hscaled.trans hrestore

end PositiveQMetric

#print axioms PositiveQMetric.fineShellBad_probability
#print axioms PositiveQMetric.fineShellBad_productBound
#print axioms PositiveQMetric.fine_shell_detection_of_mesh_bounds
