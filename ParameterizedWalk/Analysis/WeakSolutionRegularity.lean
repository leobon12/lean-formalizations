import ParameterizedWalk.Analysis.WeylRegularity
import ParameterizedWalk.Frozen.HasBoundedDensity
import ParameterizedWalk.Frozen.HasBoundedSignedDensity
import ParameterizedWalk.Tiling.DecayMeasure

/-!
# Regularity of weak solutions with bounded densities (frozen-anchor form of Paper Cor 9.7.A)

For §5 (Thm 5.5, request Q12/R2-W3#06): if `u ∈ C¹(D)` solves `-Δu + uμ = ν₁ - ν₂` in the sense of the
frozen anchor `IsWeakSolution`, with `μ = b dx` (`HasBoundedDensity`) and `ν₁ - ν₂ = f dx`
(`HasBoundedSignedDensity`), then `u ∈ C^{1,α}_loc(D)` for every `α < 1`
(`isC1HolderOn_of_isWeakSolution_of_hasBoundedDensity`): `-Δu = (f - bu) dx` in `𝒟'(D)` with a density
bounded on compact subsets of `D`, and Cor 9.7.A (density case) applies.

`integral_sub_integral_eq_of_hasSignedDensity`: the set identity `ν₁(s) - ν₂(s) = ∫_{s∩D} f` (bounded `s`)
gives `∫ φ dν₁ - ∫ φ dν₂ = ∫_D f φ` for continuous compactly supported `φ`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal ENNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A bounded measurable function on a set of finite measure is integrable there. -/
theorem integrableOn_of_bound {s : Set (Euc d)} {ρ : Measure (Euc d)} (hs : ρ s ≠ ⊤) {g : Euc d → ℝ}
    (hg : AEStronglyMeasurable g (ρ.restrict s)) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    IntegrableOn g s ρ := by
  have : IsFiniteMeasure (ρ.restrict s) := isFiniteMeasure_restrict.2 hs
  exact Integrable.mono' (integrable_const M) hg (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

/-- `ν₁(t) + ∫_{t∩D} f⁻ = ν₂(t) + ∫_{t∩D} f⁺` as measures on bounded sets ⇒ integral identity. -/
theorem integral_sub_integral_eq_of_hasSignedDensity {D : Set (Euc d)} (hD : MeasurableSet D)
    {ν₁ ν₂ : Measure (Euc d)} (hν₁ : ∀ s, Bornology.IsBounded s → ν₁ s ≠ ⊤)
    (hν₂ : ∀ s, Bornology.IsBounded s → ν₂ s ≠ ⊤) {f : Euc d → ℝ} (hf : Measurable f) {M : ℝ}
    (hfM : ∀ x, |f x| ≤ M)
    (hν : ∀ s, MeasurableSet s → Bornology.IsBounded s → (ν₁ s).toReal - (ν₂ s).toReal = ∫ x in s ∩ D, f x)
    {φ : Euc d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ = ∫ x in D, f x * φ x := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Euc d)
  set B := closedBall (0 : Euc d) R with hBdef
  have hBb : Bornology.IsBounded B := isBounded_closedBall
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hφB : ∀ x ∉ B, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  set P : Measure (Euc d) := (volume.restrict D).withDensity fun x => ENNReal.ofReal (f x) with hP
  set N : Measure (Euc d) := (volume.restrict D).withDensity fun x => ENNReal.ofReal (-f x) with hN
  -- the two parts on a bounded measurable set
  have hpart : ∀ (g : Euc d → ℝ), Measurable g → (∀ x, |g x| ≤ M) → ∀ t, MeasurableSet t →
      Bornology.IsBounded t → (volume.restrict D).withDensity (fun x => ENNReal.ofReal (g x)) t =
        ENNReal.ofReal (∫ x in t ∩ D, max (g x) 0) := by
    intro g hg hgM t ht htb
    rw [withDensity_apply _ ht, Measure.restrict_restrict ht]
    have hfin : volume (t ∩ D) ≠ ⊤ :=
      ((htb.subset inter_subset_left).measure_lt_top).ne
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun (ht.inter hD) fun x _ => ?_
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · refine integrableOn_of_bound (M := M) hfin (hg.max measurable_const).aestronglyMeasurable
        fun x => ?_
      rw [abs_le]
      constructor
      · linarith [le_max_right (g x) 0, abs_nonneg (g x), hgM x]
      · exact max_le (abs_le.1 (hgM x)).2 ((abs_nonneg _).trans (hgM x))
    · exact Eventually.of_forall fun x => le_max_right _ _
  have hfM' : ∀ x, |-f x| ≤ M := fun x => by rw [abs_neg]; exact hfM x
  have hPt : ∀ t, MeasurableSet t → Bornology.IsBounded t →
      P t = ENNReal.ofReal (∫ x in t ∩ D, max (f x) 0) := fun t ht htb => hpart f hf hfM t ht htb
  have hNt : ∀ t, MeasurableSet t → Bornology.IsBounded t →
      N t = ENNReal.ofReal (∫ x in t ∩ D, max (-f x) 0) := fun t ht htb =>
    hpart (fun x => -f x) hf.neg hfM' t ht htb
  -- measures agree on `B`
  have heq : (ν₁ + N).restrict B = (ν₂ + P).restrict B := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.add_apply, Measure.add_apply]
    have htb : Bornology.IsBounded (s ∩ B) := hBb.subset inter_subset_right
    have ht : MeasurableSet (s ∩ B) := hs.inter hBm
    rw [hNt _ ht htb, hPt _ ht htb]
    have h1 := hν _ ht htb
    have hI : ∫ x in s ∩ B ∩ D, f x =
        (∫ x in s ∩ B ∩ D, max (f x) 0) - ∫ x in s ∩ B ∩ D, max (-f x) 0 := by
      have hfin : volume (s ∩ B ∩ D) ≠ ⊤ :=
        ((htb.subset inter_subset_left).measure_lt_top).ne
      have hb1 : ∀ x, |max (f x) 0| ≤ M := fun x => by
        rw [abs_le]; constructor
        · linarith [le_max_right (f x) 0, abs_nonneg (f x), hfM x]
        · exact max_le (abs_le.1 (hfM x)).2 ((abs_nonneg _).trans (hfM x))
      have hb2 : ∀ x, |max (-f x) 0| ≤ M := fun x => by
        rw [abs_le]; constructor
        · linarith [le_max_right (-f x) 0, abs_nonneg (f x), hfM x]
        · exact max_le (by linarith [(abs_le.1 (hfM x)).1]) ((abs_nonneg _).trans (hfM x))
      have hI1 : IntegrableOn (fun x => max (f x) 0) (s ∩ B ∩ D) :=
        integrableOn_of_bound hfin (hf.max measurable_const).aestronglyMeasurable hb1
      have hI2 : IntegrableOn (fun x => max (-f x) 0) (s ∩ B ∩ D) :=
        integrableOn_of_bound hfin (hf.neg.max measurable_const).aestronglyMeasurable hb2
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hI] at h1
    have hp1 : 0 ≤ ∫ x in s ∩ B ∩ D, max (f x) 0 :=
      setIntegral_nonneg (ht.inter hD) fun x _ => le_max_right _ _
    have hp2 : 0 ≤ ∫ x in s ∩ B ∩ D, max (-f x) 0 :=
      setIntegral_nonneg (ht.inter hD) fun x _ => le_max_right _ _
    rw [← ENNReal.ofReal_toReal (hν₁ _ htb), ← ENNReal.ofReal_toReal (hν₂ _ htb),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hp2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hp1]
    congr 1
    linarith
  -- integrate `φ`
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hφC : ∀ x, |φ x| ≤ C := fun x => by rw [← Real.norm_eq_abs]; exact hC x
  have hNfin : N B ≠ ⊤ := by
    rw [hNt _ hBm hBb]; exact ENNReal.ofReal_ne_top
  have hPfin : P B ≠ ⊤ := by
    rw [hPt _ hBm hBb]; exact ENNReal.ofReal_ne_top
  have hint : ∀ ρ : Measure (Euc d), ρ B ≠ ⊤ → Integrable φ (ρ.restrict B) := fun ρ hρ =>
    integrableOn_of_bound hρ hφ.aestronglyMeasurable hφC
  have hsplit : ∀ ρ σ : Measure (Euc d), ρ B ≠ ⊤ → σ B ≠ ⊤ →
      ∫ x, φ x ∂((ρ + σ).restrict B) = (∫ x, φ x ∂ρ) + ∫ x, φ x ∂σ := by
    intro ρ σ hρ hσ
    rw [Measure.restrict_add, integral_add_measure (hint ρ hρ) (hint σ hσ),
      setIntegral_eq_integral_of_forall_compl_eq_zero hφB,
      setIntegral_eq_integral_of_forall_compl_eq_zero hφB]
  have key := congrArg (fun ρ => ∫ x, φ x ∂ρ) heq
  rw [hsplit _ _ (hν₁ B hBb) hNfin, hsplit _ _ (hν₂ B hBb) hPfin] at key
  -- the density integrals
  have hdens : ∀ g : Euc d → ℝ, Measurable g →
      ∫ x, φ x ∂((volume.restrict D).withDensity fun x => ENNReal.ofReal (g x)) =
        ∫ x in D, max (g x) 0 * φ x := by
    intro g hg
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [hdens (fun x => -f x) hf.neg, hdens f hf] at key
  have hIf : ∀ g : Euc d → ℝ, Measurable g → (∀ x, |g x| ≤ M) →
      Integrable (fun x => max (g x) 0 * φ x) (volume.restrict D) := by
    intro g hg hgM
    refine Integrable.bdd_mul (c := M) ((hφ.integrable_of_hasCompactSupport hφc).restrict)
      (hg.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor
    · linarith [le_max_right (g x) 0, abs_nonneg (g x), hgM x]
    · exact max_le (abs_le.1 (hgM x)).2 ((abs_nonneg _).trans (hgM x))
  have hsub : ∫ x in D, f x * φ x =
      (∫ x in D, max (f x) 0 * φ x) - ∫ x in D, max (-f x) 0 * φ x := by
    have hJ1 : Integrable (fun x => max (f x) 0 * φ x) (volume.restrict D) := hIf f hf hfM
    have hJ2 : Integrable (fun x => max (-f x) 0 * φ x) (volume.restrict D) :=
      hIf (fun x => -f x) hf.neg hfM'
    rw [← integral_sub hJ1 hJ2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hsub]
  linarith

/-- **Paper Cor 9.7.A in the frozen-anchor form, bounded densities** (used by the proof of Thm 5.5):
if `u ∈ C¹(D)` is a weak solution (`IsWeakSolution`) of `-Δu + uμ = ν₁ - ν₂` with `μ = b dx`,
`ν₁ - ν₂ = f dx` (`b, f` bounded) and `ν₁, ν₂` finite on bounded sets, then `u ∈ C^{1,α}_loc(D)` for
every `α < 1`. -/
theorem isC1HolderOn_of_isWeakSolution_of_hasBoundedDensity (hd : 2 ≤ d) {D : Set (Euc d)}
    (hD : IsOpen D) {μ ν₁ ν₂ : Measure (Euc d)} (hν₁ : ∀ s, Bornology.IsBounded s → ν₁ s ≠ ⊤)
    (hν₂ : ∀ s, Bornology.IsBounded s → ν₂ s ≠ ⊤) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hsol : IsWeakSolution D μ ν₁ ν₂ u) (hμ : HasBoundedDensity D μ)
    (hν : HasBoundedSignedDensity D ν₁ ν₂) {α : ℝ≥0} (hα : α < 1) : IsC1HolderOn u D α := by
  obtain ⟨b, hbm, hb0, ⟨Mb, hMb⟩, rfl⟩ := hμ
  obtain ⟨f, hfm, ⟨Mf, hMf⟩, hνf⟩ := hν
  have huc : ContinuousOn u D := hu.continuousOn
  have hum : Measurable (D.indicator u) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    exact huc.measurable_piecewise continuousOn_const hD.measurableSet
  refine isC1HolderOn_of_integral_eq hd hD huc (g := fun x => D.indicator f x - b x * D.indicator u x)
    ((hfm.indicator hD.measurableSet).sub (hbm.mul hum)) ?_ ?_ hα
  · intro K hKD hK
    obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn (huc.mono hKD)
    refine ⟨Mf + Mb * Mu, fun y hy => ?_⟩
    have hyD : y ∈ D := hKD hy
    rw [indicator_of_mem hyD, indicator_of_mem hyD]
    have h1 : |b y * u y| ≤ Mb * Mu := by
      rw [abs_mul, abs_of_nonneg (hb0 y)]
      exact mul_le_mul (hMb y) (by rw [← Real.norm_eq_abs]; exact hMu y hy) (abs_nonneg _)
        ((hb0 y).trans (hMb y))
    calc |f y - b y * u y| ≤ |f y| + |b y * u y| := abs_sub _ _
      _ ≤ Mf + Mb * Mu := add_le_add (hMf y) h1
  · intro φ hφ hφc hφD
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have h0 := hsol φ hφ hφc hφD
    have hgreen := integral_mul_laplacian_eq_neg_integral_inner hD hu hφ2 hφc hφD
    have hset : ∫ x in D, ⟪gradient u x, gradient φ x⟫_ℝ = ∫ x, ⟪gradient u x, gradient φ x⟫_ℝ := by
      rw [← integral_indicator hD.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have : x ∉ tsupport φ := fun h' => hx (hφD h')
        simp only [gradient_eq_zero_of_notMem_tsupport this, inner_zero_right]
    have hμt : ∫ x, u x * φ x ∂((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) =
        ∫ x in D, b x * (u x * φ x) := by
      rw [integral_withDensity_eq_integral_toReal_smul hbm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofReal (hb0 x), smul_eq_mul]
    have hνt := integral_sub_integral_eq_of_hasSignedDensity hD.measurableSet hν₁ hν₂ hfm hMf hνf
      hφ.continuous hφc
    rw [hset, hμt, hνt] at h0
    -- integrability on `D`
    have huφ : Integrable fun x => u x * φ x :=
      integrable_mul_of_continuousOn hD huc hφ.continuous hφc hφD
    have hI1 : Integrable (fun x => f x * φ x) (volume.restrict D) :=
      (Integrable.bdd_mul (c := Mf) (hφ.continuous.integrable_of_hasCompactSupport hφc)
        hfm.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hMf x)).restrict
    have hI2 : Integrable (fun x => b x * (u x * φ x)) (volume.restrict D) :=
      (Integrable.bdd_mul (c := Mb) huφ hbm.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb0 x)]; exact hMb x)).restrict
    have hR : ∫ x, (D.indicator f x - b x * D.indicator u x) * φ x =
        (∫ x in D, f x * φ x) - ∫ x in D, b x * (u x * φ x) := by
      rw [← integral_sub hI1 hI2, ← integral_indicator hD.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D
      · simp only [indicator_of_mem hx]; ring
      · simp [indicator_of_notMem hx]
    rw [hR, show (fun x => u x * -Δ φ x) = fun x => -(u x * Δ φ x) by funext x; ring, integral_neg,
      hgreen, neg_neg]
    linarith

/-- The same, with the hypotheses of Paper Thm 1.13: `D` bounded, `ν₁, ν₂` living on `D` with the decay
condition (1.14) (which makes them finite). -/
theorem isC1HolderOn_of_isWeakSolution_of_decayCondition (hd : 2 ≤ d) {D : Set (Euc d)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {μ ν₁ ν₂ : Measure (Euc d)} {δ C : ℝ}
    (hν₁D : ν₁ Dᶜ = 0) (hν₂D : ν₂ Dᶜ = 0) (hν₁ : DecayCondition D ν₁ δ C)
    (hν₂ : DecayCondition D ν₂ δ C) {u : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hsol : IsWeakSolution D μ ν₁ ν₂ u) (hμ : HasBoundedDensity D μ)
    (hν : HasBoundedSignedDensity D ν₁ ν₂) {α : ℝ≥0} (hα : α < 1) : IsC1HolderOn u D α := by
  have hfin : ∀ ν : Measure (Euc d), ν Dᶜ = 0 → DecayCondition D ν δ C →
      ∀ s, Bornology.IsBounded s → ν s ≠ ⊤ := by
    intro ν hνD hν s _
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ s))
    refine ne_top_of_le_ne_top ?_ (measure_univ_le_add_compl D)
    rw [hνD, add_zero]
    exact (measure_lt_top_of_isBounded hν hDb).ne
  exact isC1HolderOn_of_isWeakSolution_of_hasBoundedDensity hd hD (hfin ν₁ hν₁D hν₁)
    (hfin ν₂ hν₂D hν₂) hu hsol hμ hν hα

end ParameterizedWalk
