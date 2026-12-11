import PositiveQMetric.S12.PrelimitWeyl
import PositiveQMetric.S12.WeightedReconstruction
import PositiveQMetric.S12.OriginalSpaceExtraction
import PositiveQMetric.S12.B_Inputs

/-!
# Pathwise weighted buffered reconstruction on the original space

SV-12.18, last assertion of Proposition 12.18, paper p. 50, text lines
2668–2677 and 2682–2694: "These coordinates suffice for the pathwise
reconstruction. ... The rational-link argument of Lemma 12.8 and the weighted
buffered reconstruction now apply on this original-space event, using only
the global metric and global rational array just retained." and
"On the common original-space event just obtained, weighted buffered
reconstruction identifies, simultaneously for every continuous f,
`F_U(h + f; p, q) = (e^{ξf} · D_h)(p, q; U)`."

The theorem below is deterministic, for one base field `h` on the
original-space event: its hypotheses are the epigraph convergence of the
normalized prelimit metrics of `h` itself, convergence of the global rational
array (12.4), the Proposition 12.7 properties of the limit, and the
deterministic rational-link recovery of Lemma 12.8 (`RationalLinkRecoveryInput`).
Compact extraction is proved from epigraph convergence
(`compactPathExtractionInput_of_epigraph`); the exact prelimit Weyl
identity (`normalizedApproximation_weighted_internal`) identifies the
weighted buffered prelimit coordinates with the literal LFPP formula at
`h + f`. The conclusion is the exact predicate
`S12.Backward.OriginalSpaceWeightedBufferedInput` consumed by SV-12.21.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- The normalized prelimit metric is Euclidean-continuous in its points:
its distance is a constant multiple of the continuous LFPP distance. -/
theorem continuous_normalizedApproximation_pt {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε c : Scale) (h : Distribution d) :
    Continuous (normalizedApproximation ξ ρ ε c h).pt := by
  let N := normalizedApproximation ξ ρ ε c h
  rw [continuous_iff_continuousAt]
  intro x₀
  change Tendsto N.pt (𝓝 x₀) (𝓝 (N.pt x₀))
  rw [EMetric.tendsto_nhds]
  intro η hη
  have hcont : Continuous fun x : Space d => lfppDistance ξ ρ ε h x x₀ :=
    (continuous_lfppDistance ξ ρ ε h).comp (continuous_id.prodMk continuous_const)
  have hzero : lfppDistance ξ ρ ε h x₀ x₀ = 0 := by
    have := normalizedApproximation_apply ξ ρ ε c h x₀ x₀
    rw [ExtMetric.self] at this
    have hne : ENNReal.ofReal c.1⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr c.2)).ne'
    exact (mul_eq_zero.mp this.symm).resolve_left hne
  have hlim : Tendsto (fun x : Space d => ENNReal.ofReal c.1⁻¹ * lfppDistance ξ ρ ε h x x₀)
      (𝓝 x₀) (𝓝 (ENNReal.ofReal c.1⁻¹ * 0)) := by
    have h0 := hcont.tendsto x₀
    rw [hzero] at h0
    exact ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with x hx
  change N (x, x₀) < η
  rw [normalizedApproximation_apply]
  exact hx

/-- Exponential weights converge locally uniformly when their exponents do:
`e^{ξ (f∗ρ_ε)} → e^{ξ f}` on every compact set. -/
theorem tendstoUniformlyOn_exp_perturbationMollified {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (f : C(Space d, ℝ)) (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n z => Real.exp (ξ * perturbationMollified ρ (ε n) f z))
      (fun z => Real.exp (ξ * f z)) atTop K := by
  have hconv := tendstoUniformlyOn_perturbationMollified ρ f ε hε hK
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ K, |f z| ≤ M := by
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn f.continuous.continuousOn).isBounded.exists_norm_le
    exact ⟨M, fun z hz => by simpa only [Real.norm_eq_abs] using hM (f z) ⟨z, hz, rfl⟩⟩
  let s : Set ℝ := Icc (-(M + 1)) (M + 1)
  have hg : UniformContinuousOn (fun t : ℝ => Real.exp (ξ * t)) s :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
  have hF : ∀ᶠ n in atTop, ∀ z ∈ K, perturbationMollified ρ (ε n) f z ∈ s := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv 1 one_pos] with n hn z hz
    have h1 := hn z hz
    have h2 := hM z hz
    rw [Real.dist_eq, abs_lt] at h1
    rw [abs_le] at h2
    constructor <;> linarith
  have hf : ∀ z ∈ K, f z ∈ s := by
    intro z hz
    have h2 := hM z hz
    rw [abs_le] at h2
    constructor <;> linarith
  exact hg.comp_tendstoUniformlyOn_eventually hF hf hconv

/-- **SV-12.18, original-space weighted buffered reconstruction.** For one
base field `h` on the original-space event, the literal buffered LFPP formula
at every input `h + f` equals the actual intrinsic distance of `e^{ξ f} · D`,
simultaneously for every continuous `f`, every open `U` and all rational
endpoints in `U`. -/
theorem originalSpaceWeightedBuffered_of_epigraph {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (h : Distribution d) (D : LSCMetric (Space d))
    (hD : Continuous D.toExtMetric.val)
    (hlen : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hdens : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hepi : EpigraphConvergenceInput
      (fun n => normalizedApproximation ξ ρ (ε n) (b n) h) D.toExtMetric)
    (hrat : ∀ p q : Fin d → ℚ,
      D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ ∧
      Tendsto (fun n => normalizedApproximation ξ ρ (ε n) (b n) h
          (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))))
    (hlink : RationalLinkRecoveryInput d) :
    S12.Backward.OriginalSpaceWeightedBufferedInput ξ ρ ε b h D hD := by
  intro f U hU pq hp hq
  let Dn : ℕ → ExtMetric (Space d) := fun n => normalizedApproximation ξ ρ (ε n) (b n) h
  have hvaln : ∀ n, Continuous (Dn n).val := fun n =>
    continuous_normalizedApproximation_val ξ ρ (ε n) (b n) h
  have hptn : ∀ n, Continuous (Dn n).pt := fun n =>
    continuous_normalizedApproximation_pt ξ ρ (ε n) (b n) h
  have hlenn : ∀ n, LengthMetricInput (Dn n) := fun n =>
    normalizedApproximation_isLength ξ ρ (ε n) (b n) h
  have hextract := compactPathExtractionInput_of_epigraph D Dn hvaln hepi
  have hrec := hlink Dn D hvaln hptn hlenn hepi hrat hlen hb hdens
  let w : Space d → ℝ := fun z => Real.exp (ξ * f z)
  let wn : ℕ → Space d → ℝ := fun n z => Real.exp (ξ * perturbationMollified ρ (ε n) f z)
  have hw : Continuous w := by fun_prop
  have hwn : ∀ n, Continuous (wn n) := fun n =>
    Real.continuous_exp.comp (continuous_const.mul (perturbationMollified ρ (ε n) f).continuous)
  have hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K :=
    fun K hK => tendstoUniformlyOn_exp_perturbationMollified ξ ρ f ε hε hK
  have hmain := (weighted_intrinsic_eq_buffered_limits D Dn hlen hb hvaln hlenn hepi hextract
    hrec w wn hw hwn (fun _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) hlimw hU
    pq.1 pq.2 hp hq).2
  change _ = (D.toExtMetric.weighted w (hw.comp hD) (fun _ => Real.exp_pos _)).internal U _
  have hW : D.toExtMetric.weighted w (hw.comp hD) (fun _ => Real.exp_pos _) =
      D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) (fun _ => Real.exp_pos _) :=
    rfl
  rw [hW, hmain]
  unfold S12.Backward.bufferedLFPP
  apply iInf_congr
  intro V
  congr 1
  funext n
  unfold bufferedIntrinsicCoordinate
  exact (normalizedApproximation_weighted_internal ξ ρ (ε n) (b n) h f V.1.isOpen
    ⟨HigherDimLFPP.ratPt pq.1, V.2.2.1⟩ ⟨HigherDimLFPP.ratPt pq.2, V.2.2.2.1⟩).symm

end PositiveQMetric

#print axioms PositiveQMetric.continuous_normalizedApproximation_pt
#print axioms PositiveQMetric.tendstoUniformlyOn_exp_perturbationMollified
#print axioms PositiveQMetric.originalSpaceWeightedBuffered_of_epigraph
