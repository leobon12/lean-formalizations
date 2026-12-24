import SubcriticalLimit.Bridge
import SubcriticalLimit.StatementCheckMetric

/-!
# Epigraph convergence at `c`

The continuity in the parameter at `c`. It takes the place of the marginal estimates and of the comparison in Sections 5 to 8 of the paper.

* `of_B00`: `Skel.StB01 d` from the two statements `Skel.StB00a`, `Skel.StB00`.
* `main`: `Skel.StB01 d`.
* `exists_kappa`: the form for given strong metrics `E ζ`, `ζ ∈ (0, c]`: there are deterministic factors `κ ζ > 0` such that the family `κ ζ · E ζ` is an `EpiFam`.
* `ae_tendsto`: the convergence for every normalized field on every probability space.
* `ratF_neBot`: a test, the limit in `EpiFam.conv` is not empty.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open AllChargeCovariance (IsStrongMetric setCharge)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open scoped ENNReal

namespace SubcriticalLimit.B01
open Skel

variable {d : ℕ}

/-! ### The topology -/

theorem tendsto_of_lscConverges {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} (h : CC.LscConverges Dn D) : Tendsto Dn atTop (𝓝 D) := by
  refine (LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ⟨fun p q hp => h.lower q.1 q.2 (fun n => (p n).1) (fun n => (p n).2) hp.fst_nhds hp.snd_nhds, fun q => ?_⟩
  obtain ⟨xn, yn, hx, hy, h⟩ := h.recovery q.1 q.2
  exact ⟨fun n => (xn n, yn n), hx.prodMk_nhds hy, h⟩

theorem continuousOn_of_lscContinuous {M : ℝ → LSCMetric (Space d)} (h : CC.LscContinuous M) : ContinuousOn M (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u a hu
  exact tendsto_of_lscConverges (h (fun n => (u n : ℝ)) a (fun n => (u n).2) a.2 (continuous_subtype_val.continuousAt.tendsto.comp hu))

/-! ### The parameters -/

theorem countable_ratBelow (d : ℕ) : (ratBelow d).Countable := (countable_range _).mono inter_subset_left

theorem eventually_ratF (hc : 0 < zetaC d) : ∀ᶠ ζ in ratF d, ζ ∈ ratBelow d ∩ Ioc 0 (zetaC d) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc)] with ζ h1 h2 using ⟨h1, h2, h1.2.le⟩

/-- Test: `c` is a limit of rational numbers below `c`. -/
theorem ratF_neBot (d : ℕ) : (ratF d).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (zetaC d) hε)
  exact ⟨q, ⟨⟨q, rfl⟩, h2⟩, by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h2)]; linarith⟩

/-- Two families which agree almost surely for each `ζ ∈ (0, c]` have the same limits at `c`. -/
theorem conv_congr (hc : 0 < zetaC d) {D E : ℝ → Distribution d → LSCMetric (Space d)}
    (h : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ᵐ g ∂normLGFLaw d, ∀ x y : Space d, E ζ g (x, y) = D ζ g (x, y))
    (hD : ∀ᵐ g ∂normLGFLaw d, Tendsto (fun ζ => D ζ g) (ratF d) (𝓝 (D (zetaC d) g))) :
    ∀ᵐ g ∂normLGFLaw d, Tendsto (fun ζ => E ζ g) (ratF d) (𝓝 (E (zetaC d) g)) := by
  have h' : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ᵐ g ∂normLGFLaw d, D ζ g = E ζ g := fun ζ hζ => (h ζ hζ).mono fun g hg => Subtype.ext (funext fun p => (hg p.1 p.2).symm)
  have h1 : ∀ᵐ g ∂normLGFLaw d, ∀ ζ ∈ ratBelow d ∩ Ioc 0 (zetaC d), D ζ g = E ζ g := (ae_ball_iff ((countable_ratBelow d).mono inter_subset_left)).2 fun ζ hζ => h' ζ hζ.2
  filter_upwards [h1, h' _ ⟨hc, le_rfl⟩, hD] with g a b c
  rw [← b]
  exact c.congr' ((eventually_ratF hc).mono fun ζ hζ => a ζ hζ)

/-! ### The statement -/

/-- **`StB01` from `StB00`.** -/
theorem of_B00 (hd : 3 ≤ d) (h0a : StB00a d) (h0 : StB00 d) : StB01 d := by
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  obtain ⟨D, hD⟩ := h0a K
  obtain ⟨Dhat, hm⟩ := h0 K D (fun ψ hψ => (hD ψ hψ).1) fun ψ hψ => (hD ψ hψ).2
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have hn := ST.isNormalizedLGF_law (d := d) (by omega)
  refine ⟨D, fun ζ hζ => (ST.strong_iff hd K hζ _).2 (hD ζ hζ.1).1, ?_⟩
  refine conv_congr hc (D := fun ζ g => Dhat g ζ) (fun ζ hζ => (hm.modification _ id hn ζ hζ.1).mono fun g hg x y => (hg x y).symm) ?_
  filter_upwards [hm.continuous _ id hn] with g hg
  exact ((continuousOn_of_lscContinuous hg).continuousAt (Ioi_mem_nhds hc)).tendsto.mono_left nhdsWithin_le_nhds

/-- **`StB01`, epigraph convergence at `c`.** -/
theorem main (hd : 3 ≤ d) : StB01 d :=
  have : NeZero d := ⟨by omega⟩
  of_B00 hd (B00Bridge.stB00a hd fun h => ChargeContinuity.Proofs.exists_canonical_normalized h)
    (B00Bridge.stB00 hd fun h => ChargeContinuity.Proofs.canonical_continuous_modification h)

/-! ### Other forms -/

/-- **The form for given metrics**: for every family `E` of strong metrics there are deterministic factors `κ ζ > 0` such that `κ ζ · E ζ`, `ζ ∈ (0, c]`, is a family with epigraph convergence at `c`. -/
theorem exists_kappa (hd : 3 ≤ d) (h : StB01 d) {E : ℝ → Distribution d → LSCMetric (Space d)} (hE : ∀ ζ ∈ Ioc 0 (zetaC d), IsStrongMetric ζ (Q d ζ) (E ζ)) :
    ∃ (κ : ℝ → ℝ) (B : ℝ → Distribution d → LSCMetric (Space d)), (∀ ζ, 0 < κ ζ) ∧ (∀ ζ ∈ Ioc 0 (zetaC d), ∀ g p, B ζ g p = ENNReal.ofReal (κ ζ) * E ζ g p) ∧ EpiFam B := by
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  obtain ⟨D, hD⟩ := h
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have hn := ST.isLGFPlusCont (ST.isNormalizedLGF_law (d := d) (by omega))
  have key : ∀ ζ : ℝ, ∃ (k : ℝ) (B : Distribution d → LSCMetric (Space d)), 0 < k ∧ (ζ ∈ Ioc 0 (zetaC d) → (∀ g p, B g p = ENNReal.ofReal k * E ζ g p) ∧
      IsStrongMetric ζ (Q d ζ) B ∧ ∀ᵐ g ∂normLGFLaw d, ∀ x y : Space d, B g (x, y) = D ζ g (x, y)) := fun ζ => by
    by_cases hζ : ζ ∈ Ioc 0 (zetaC d)
    · obtain ⟨k, hk, hu⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hζ.1 ((ST.strong_iff hd K hζ _).1 (hE ζ hζ)) ((ST.strong_iff hd K hζ _).1 (hD.strong ζ hζ))
      obtain ⟨B, hB, he⟩ := ST.exists_scale (hE ζ hζ) hk
      exact ⟨k, B, hk, fun _ => ⟨he, hB, (hu _ id hn).mono fun g hg x y => (he g _).trans (hg x y).symm⟩⟩
    · exact ⟨1, E ζ, one_pos, fun h => absurd h hζ⟩
  choose κ B hκ hB using key
  exact ⟨κ, B, hκ, fun ζ hζ => (hB ζ hζ).1, fun ζ hζ => (hB ζ hζ).2.1, conv_congr (ST.zetaC_pos (by omega)) (fun ζ hζ => (hB ζ hζ).2.2) hD.conv⟩

/-- The convergence for every normalized field, on every probability space. -/
theorem ae_tendsto (hd : 2 ≤ d) {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : EpiFam D) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, Tendsto (fun ζ => D ζ (h ω)) (ratF d) (𝓝 (D (zetaC d) (h ω))) := by
  have h1 := hD.conv
  rw [← ST.map_eq_normLGFLaw hd hh] at h1
  exact ae_of_ae_map hh.1.measurable.aemeasurable h1

end SubcriticalLimit.B01
