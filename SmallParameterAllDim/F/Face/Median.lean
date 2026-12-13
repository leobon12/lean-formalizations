import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.Assembly.CommonField
import SmallParameterAllDim.Frozen.F.Defs.FaceDist
import HigherDimLQGContinuity.Norm.Rho
import GaussianLQG.Probability.Medians

/-!
# The face median of Corollary 8.2 (packet PF-FMED of `planning/PLAN-F.md`)

F = `source/first-order-every-dimension-2026-10-26.pdf`, Corollary 8.2 (p. 20), with PLAN-F's repair D-5 of SV-F's
GAP FL1. For strong metrics `D` at small `ξ`, the lower median `m(D)` of the face distance
`faceDist(ρ)` (`ρ = rho D`, the log-mean normalization) satisfies

  `(m(D) − 1)/ξ → q_d = qFace d`   as `ξ ↓ 0`, uniformly over the strong metrics at `ξ`.

Route: PF-FACE's expansion `faceDist(ρ) = 1 + ξ M_d + O_{L^p}(ξ^{1+θ})` (used only at `p = 1`) and Markov give
`(faceDist(ρ) − 1)/ξ → M_d` in probability along the filter `ξ ↓ 0` on pairs `(ξ, D)` (`D` strong at `ξ`); `M_d`
has the unique median `q_d` (PF-MED `faceMin_median_unique`, with its hypothesis discharged by PG-SP's
`F.segPairing_spec`); GaussianLQG's `tendsto_of_isMedian_of_tendstoInMeasure` (blueprint Lemma `lem:medians` (b))
then gives convergence of medians along that filter, which is exactly the uniform statement. The median of the
affine image `(faceDist − 1)/ξ` is `(m − 1)/ξ` by `GaussianLQG.IsMedian.map_comp_monotone`. No contradiction
argument over sequences is needed: the uniformity is built into the filter (index type `ℝ × (DistRd d → ContMetric d)`,
filter `comap Prod.fst (𝓝[>] 0) ⊓ 𝓟 {strong pairs}`).

## Input not yet landed (named hypothesis, planned statement verbatim after `(hd : 2 ≤ d)`)
* `FMed.FaceFirstOrderLpInput d` — PF-FACE's `faceDist_firstOrder_Lp` (`F/Face/Expansion.lean`), with the plan's
  `faceMin d g` written `FaceMedian.faceMin d g` (PF-FACE's `F.faceMin` is the same term:
  `F.faceMin_eq_faceMedian_faceMin` is `rfl`). Discharge: `faceDist_firstOrder_Lp hd` (applied to PF-FACE's own
  named inputs while those are open).

Main result: `SmallParameterAllDim.F.faceMedian_expansion`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set
open scoped ENNReal
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

namespace FMed

/-- **Input from PF-FACE** (`F/Face/Expansion.lean`, `faceDist_firstOrder_Lp`, PLAN-F §3 Layer G), verbatim after
`(hd : 2 ≤ d)`; `faceMin` is PF-MED's `FaceMedian.faceMin` (definitionally PF-FACE's `F.faceMin`). Discharged by
`faceDist_firstOrder_Lp hd`. -/
def FaceFirstOrderLpInput (d : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * FaceMedian.faceMin d g| ^ p ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * ξ ^ ((1 + θ) * p))

/-- The face distance of the normalized metric is a measurable function of the field. -/
theorem measurable_faceDist_rho {D : DistRd d → ContMetric d} (hD : Measurable D) :
    Measurable fun g => faceDist d (rho D g).1 :=
  (continuous_faceDist d).measurable.comp (measurable_subtype_coe.comp (measurable_rho hD))

/-- **Markov step.** If `E|faceDist(ρ) − 1 − ξ M_d| ≤ C ξ^{1+θ}`, then
`P[|(faceDist(ρ) − 1)/ξ − M_d| ≥ δ] ≤ C ξ^θ / δ`. -/
theorem prob_dev_le {D : DistRd d → ContMetric d} (hD : Measurable D)
    (hZ : AEMeasurable (FaceMedian.faceMin d) (normLGFLaw d)) {ξ θ C δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hb : ∫⁻ g, ENNReal.ofReal |faceDist d (rho D g).1 - 1 - ξ * FaceMedian.faceMin d g| ^ (1 : ℝ)
      ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + θ) * 1))) :
    normLGFLaw d {g | δ ≤ dist ((faceDist d (rho D g).1 - 1) / ξ) (FaceMedian.faceMin d g)} ≤
      ENNReal.ofReal (C * ξ ^ θ / δ) := by
  set Fd : DistRd d → ℝ := fun g => faceDist d (rho D g).1 with hFd
  set Z : DistRd d → ℝ := FaceMedian.faceMin d with hZdef
  set f : DistRd d → ℝ≥0∞ := fun g => ENNReal.ofReal |Fd g - 1 - ξ * Z g| with hf
  have hfm : AEMeasurable f (normLGFLaw d) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      ((((measurable_faceDist_rho hD).aemeasurable.sub_const 1)).sub (hZ.const_mul ξ)))
  have hb' : ∫⁻ g, f g ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ (1 + θ)) := by
    simpa only [ENNReal.rpow_one, mul_one] using hb
  have hsub : {g | δ ≤ dist ((Fd g - 1) / ξ) (Z g)} ⊆ {g | ENNReal.ofReal (δ * ξ) ≤ f g} := by
    intro g hg
    simp only [mem_ofPred_eq] at hg ⊢
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq] at hg
    have h1 : (Fd g - 1) / ξ - Z g = (Fd g - 1 - ξ * Z g) / ξ := by
      field_simp
    rw [h1, abs_div, abs_of_pos hξ, le_div_iff₀ hξ] at hg
    exact hg
  have hmark := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal (δ * ξ))
  have hpos : (0 : ℝ) < δ * ξ := mul_pos hδ hξ
  have hle : ENNReal.ofReal (δ * ξ) * normLGFLaw d {g | δ ≤ dist ((Fd g - 1) / ξ) (Z g)} ≤
      ENNReal.ofReal (C * ξ ^ (1 + θ)) :=
    (le_trans (by gcongr) hmark).trans hb'
  have hdiv : normLGFLaw d {g | δ ≤ dist ((Fd g - 1) / ξ) (Z g)} ≤
      ENNReal.ofReal (C * ξ ^ (1 + θ)) / ENNReal.ofReal (δ * ξ) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle
  refine hdiv.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hpos]
  congr 1
  rw [Real.rpow_add hξ, Real.rpow_one]
  field_simp

end FMed

open FMed

/-- **The face median expansion (F Corollary 8.2, PLAN-F PF-FMED).** For `d ≥ 2`, uniformly over strong metrics `D`
at `ξ`, the lower median `m` of the face distance of `ρ = rho D` satisfies `(m − 1)/ξ → q_d` as `ξ ↓ 0`.
The one open input is PF-FACE's `faceDist_firstOrder_Lp` (`hface`). -/
theorem faceMedian_expansion (hd : 2 ≤ d) (hface : FMed.FaceFirstOrderLpInput d) :
    ∀ ε : ℝ, 0 < ε → ∃ ξ₃ : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        |(LQGMetric.lowerMedian (normLGFLaw d) (fun g => faceDist d (rho D g).1) - 1) / ξ - qFace d| ≤ ε := by
  intro ε hε
  have := FaceMedian.prob_normLGFLaw hd
  obtain ⟨hZm, -, -, -, huniq⟩ := faceMin_median_unique F.segPairing_spec d hd
  obtain ⟨θ, hθ, hLp⟩ := hface
  obtain ⟨ξ₃, C, hξ₃, hbound⟩ := hLp 1 le_rfl
  -- the index type, the strong pairs and the filter `ξ ↓ 0` on strong pairs
  let S : Set (ℝ × (DistRd d → ContMetric d)) :=
    {i | i.1 ∈ Ioc (0 : ℝ) ξ₃ ∧ IsStrongExpMetric d i.1 (distExp d i.1) i.2}
  let L : Filter (ℝ × (DistRd d → ContMetric d)) := comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 S
  have hS : ∀ᶠ i in L, i ∈ S := mem_inf_of_right (mem_principal_self S)
  let Fd : ℝ × (DistRd d → ContMetric d) → DistRd d → ℝ := fun i g => faceDist d (rho i.2 g).1
  let X : ℝ × (DistRd d → ContMetric d) → DistRd d → ℝ := fun i g => (Fd i g - 1) / i.1
  let m : ℝ × (DistRd d → ContMetric d) → ℝ := fun i =>
    (LQGMetric.lowerMedian (normLGFLaw d) (Fd i) - 1) / i.1
  have hFm : ∀ i ∈ S, Measurable (Fd i) := fun i hi => measurable_faceDist_rho hi.2.measurable
  -- measurability of `X i`
  have hX : ∀ᶠ i in L, AEMeasurable (X i) (normLGFLaw d) :=
    hS.mono fun i hi => (((hFm i hi).sub_const 1).div_const i.1).aemeasurable
  -- `m i` is a median of `X i`
  have hm : ∀ᶠ i in L, LQGMetric.IsMedian ((normLGFLaw d).map (X i)) (m i) := by
    refine hS.mono fun i hi => ?_
    have hFi : AEMeasurable (Fd i) (normLGFLaw d) := (hFm i hi).aemeasurable
    have h1 : LQGMetric.IsMedian ((normLGFLaw d).map (Fd i)) (LQGMetric.lowerMedian (normLGFLaw d) (Fd i)) := by
      have hq : LQGMetric.lowerMedian (normLGFLaw d) (Fd i) =
          LQGMetric.lowerMedianLaw ((normLGFLaw d).map (Fd i)) :=
        LQGMetric.lowerMedian_eq_lowerMedianLaw hFi
      rw [hq]
      exact LQGMetric.isMedian_lowerMedianLaw
    have hmono : Monotone fun t : ℝ => (t - 1) / i.1 := fun a b hab => by
      dsimp only
      exact div_le_div_of_nonneg_right (by linarith) hi.1.1.le
    exact GaussianLQG.IsMedian.map_comp_monotone hFi h1 hmono
  -- convergence in probability `X i → M_d` along `L`
  have hfst : Tendsto Prod.fst L (𝓝[>] (0 : ℝ)) := tendsto_comap.mono_left inf_le_left
  have hconv : TendstoInMeasure (normLGFLaw d) X L (FaceMedian.faceMin d) := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    have hbd : ∀ᶠ i in L, normLGFLaw d {g | δ ≤ dist (X i g) (FaceMedian.faceMin d g)} ≤
        ENNReal.ofReal (C * i.1 ^ θ / δ) :=
      hS.mono fun i hi => prob_dev_le hi.2.measurable hZm hi.1.1 hδ (hbound i.1 hi.1 i.2 hi.2)
    have h0 : Tendsto (fun x : ℝ => C * x ^ θ / δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => C * x ^ θ / δ) 0 :=
        (continuousAt_const.mul (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le))).div_const δ
      have := hc.tendsto
      rw [Real.zero_rpow hθ.ne', mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun i : ℝ × (DistRd d → ContMetric d) => ENNReal.ofReal (C * i.1 ^ θ / δ)) L (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (h0.comp hfst)
      rwa [ENNReal.ofReal_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => bot_le) hbd
  -- convergence of medians along `L`
  have hlim : Tendsto m L (𝓝 (qFace d)) :=
    GaussianLQG.tendsto_of_isMedian_of_tendstoInMeasure hconv hX hZm huniq hm
  have hev : {i | |m i - qFace d| < ε} ∈ L := by
    have := Metric.tendsto_nhds.1 hlim ε hε
    filter_upwards [this] with i hi
    rwa [Real.dist_eq] at hi
  rw [mem_inf_principal, mem_comap] at hev
  obtain ⟨t, ht, hts⟩ := hev
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
  refine ⟨min (u / 2) ξ₃, lt_min (half_pos hu) hξ₃, fun ξ hξ D hD => ?_⟩
  have hξu : ξ ∈ t := hut ⟨hξ.1, lt_of_le_of_lt (hξ.2.trans (min_le_left _ _)) (half_lt_self hu)⟩
  have hiS : ((ξ, D) : ℝ × (DistRd d → ContMetric d)) ∈ S := ⟨⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩, hD⟩
  exact (hts (show (ξ, D).1 ∈ t from hξu) hiS).le

end SmallParameterAllDim.F
