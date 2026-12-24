import SubcriticalLimit.SkelJoinT1
import SubcriticalLimit.SkelT2
import SubcriticalLimit.B05Epigraph

/-!
# Median normalization (Section 10)

`StB04 d → StB06 d`, with `B05Epigraph` and the convergence of medians (`Cn2Full.lean`). `Dhat c` is a finite continuous metric by its type.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open HigherDimLFPP (e₁)
open scoped ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

theorem countable_ratBelow (d : ℕ) : (ratBelow d).Countable := (countable_range _).mono inter_subset_left

/-- near `c` a rational number below `c` lies in `[c-a, c)` -/
theorem eventually_ratIn {a : ℝ} (ha : 0 < a) : ∀ᶠ ζ in ratF d, ζ ∈ ratIn d a := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (sub_lt_self (zetaC d) ha))] with ζ h1 h2 using ⟨h1.1, h2, h1.2⟩

/-- `D = m · Dhat` almost surely, for every strong metric -/
theorem eq_med_mul (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D)
    {Dhat : ℝ → Distribution d → ContMetric d} (hm : IsModification d Dhat) :
    0 < (Cn2.med D).toReal ∧ ∀ᵐ g ∂normLGFLaw d, ∀ x y : Space d, D g (x, y) = ENNReal.ofReal ((Cn2.med D).toReal * (Dhat ζ g).1 (x, y)) := by
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have h1 := Cn2.med_mem hd hζ hD
  have h2 := ENNReal.toReal_pos h1.1.ne' h1.2.ne
  obtain ⟨E, hE, he⟩ := ST.exists_scale hD (inv_pos.2 h2)
  have h3 : ENNReal.ofReal (Cn2.med D).toReal⁻¹ = (Cn2.med D)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_toReal h1.2.ne]
  have hE1 : IsMedianMetric d ζ E := by
    refine ⟨hE, ?_⟩
    have : (fun g => E g (0, e₁ d)) = fun g => ENNReal.ofReal (Cn2.med D).toReal⁻¹ * D g (0, e₁ d) := funext fun g => he g _
    rw [MedianOne, this, lowerMed_mul (by rw [h3]; exact ENNReal.inv_ne_zero.2 h1.2.ne) ENNReal.ofReal_ne_top, h3]
    exact ENNReal.inv_mul_cancel h1.1.ne' h1.2.ne
  refine ⟨h2, ?_⟩
  filter_upwards [hm.eq_metric ζ hζ E hE1 (normLGFLaw d) id (ST.isNormalizedLGF_law (by omega))] with g hg x y
  have h4 := hg x y
  rw [id, he, h3] at h4
  rw [ENNReal.ofReal_mul h2.le, ← h4, ENNReal.ofReal_toReal h1.2.ne, ← mul_assoc, ENNReal.mul_inv_cancel h1.1.ne' h1.2.ne, one_mul]

/-- the bound of `StB04` in the form of `B05Epigraph` -/
theorem ae_commonModulus [NeZero d] (hd : 3 ≤ d) (h04 : StB04 d) {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : EpiFam D) :
    ∀ᵐ g ∂normLGFLaw d, B05.CommonModulus (fun ζ => D ζ g) (ratF d) := by
  obtain ⟨θ, hθ⟩ := ST.thetaRange_nonempty (d := d) (by omega)
  obtain ⟨a, ha, -, h⟩ := h04 D hD θ hθ
  filter_upwards [h] with g hg
  refine B05.CommonModulus.of_log hθ.1 fun R => ?_
  obtain ⟨R', hR⟩ := exists_nat_ge R
  obtain ⟨C, hC⟩ := hg R'
  exact ⟨C, (eventually_ratIn ha).mono fun ζ hζ x y hx hy => hC ζ hζ x y (hx.trans hR) (hy.trans hR)⟩

/-- **`StB06`, normalization**, from `StB04` -/
theorem join_B06 [NeZero d] (hd : 3 ≤ d) (h04 : StB04 d) : StB06 d := by
  intro D hD Dhat hm
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have : (ratF d).IsCountablyGenerated := inferInstance
  have hc : zetaC d ∈ Ioc 0 (zetaC d) := ⟨ST.zetaC_pos (by omega), le_rfl⟩
  have h1 := Cn2.med_mem hd hc (hD.strong _ hc)
  have hcm := ae_commonModulus hd h04 hD
  have hin : ∀ᶠ ζ in ratF d, ζ ∈ ratBelow d ∩ Ioc 0 (zetaC d) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc.1)] with ζ h1 h2 using ⟨h1, h2, h1.2.le⟩
  have hlim : Tendsto (fun ζ => Cn2.med (D ζ)) (ratF d) (𝓝 (Cn2.med (D (zetaC d)))) := by
    refine Cn2.lowerMed_tendsto_of_ae (hin.mono fun ζ hζ => (ST.measurable_unit (hD.strong ζ hζ.2).strong.measurable).aemeasurable)
      (ST.measurable_unit (hD.strong _ hc).strong.measurable) (Cn2.fullSupport hd hc (hD.strong _ hc)) ?_
    filter_upwards [hD.conv, hcm] with g h2 h3
    exact (B05.tendsto_joint h2 h3 (0, e₁ d)).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hlim' := (ENNReal.tendsto_toReal h1.2.ne).comp hlim
  have h5 := fun ζ (hζ : ζ ∈ Ioc 0 (zetaC d)) => eq_med_mul hd hζ (hD.strong ζ hζ) hm
  refine ⟨(h5 _ hc).1, hlim', h5, ?_⟩
  have h6 : ∀ᵐ g ∂normLGFLaw d, ∀ ζ ∈ ratBelow d ∩ Ioc 0 (zetaC d), ∀ x y : Space d, D ζ g (x, y) = ENNReal.ofReal ((Cn2.med (D ζ)).toReal * (Dhat ζ g).1 (x, y)) :=
    (ae_ball_iff ((countable_ratBelow d).mono inter_subset_left)).2 fun ζ hζ => (h5 ζ hζ.2).2
  filter_upwards [hD.conv, hcm, (h5 _ hc).2, h6] with g h2 h3 h4 h7 K hK
  exact B05.epigraph_modulus_uniform_scaled h2 h3 hlim' (h5 _ hc).1 (hin.mono h7) h4 hK

end SubcriticalLimit.Skel
