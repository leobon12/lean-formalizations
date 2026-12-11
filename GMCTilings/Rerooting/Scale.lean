import GMCTilings.Rerooting.Transport

/-!
# The clock under the dilation flow, at a fixed scale (block F)

For a measure `ν` whose clocks from `0` are full, and a fixed `r > 0`, almost surely in the path:
`clkR (S_{0,r} ν) (scaleR r w) s = clkR ν w (r² s)`, so the pair `(S_{0,r} ν, scaleR r w)` is good and its LBM is `r⁻¹ X`. This is the only step where the limit along `r 2^{-k}` is compared with the dyadic limit (T5 Lemma 6.F(e)),
and it holds for each fixed `r`, which is all the suspension needs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The two branches of a two-sided path have the law `bm2`. -/
noncomputable def splitR (w : PathR d) : BrownianPath d × BrownianPath d := (posR w, negR w)

theorem measurable_splitR : Measurable (splitR (d := d)) := measurable_posR.prodMk measurable_negR

theorem ae_splitR_glueR : ∀ᵐ x ∂bm2 d, splitR (glueR x) = x := by
  have h1 : ∀ᵐ x ∂bm2 d, x.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae ae_zero_wiener
  have h2 : ∀ᵐ x ∂bm2 d, x.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae ae_zero_wiener
  filter_upwards [h1, h2] with x hx1 hx2
  exact Prod.ext (posR_glueR hx1 hx2) (negR_glueR hx1 hx2)

theorem map_splitR_bmR : (bmR d).map splitR = bm2 d := by
  rw [← map_glueR_bm2, Measure.map_map measurable_splitR measurable_glueR]
  conv_rhs => rw [← Measure.map_id (μ := bm2 d)]
  exact Measure.map_congr ae_splitR_glueR

/-- A statement for a.e. Wiener path holds for both branches of a.e. two-sided path. -/
theorem ae_branches {p : BrownianPath d → Prop} (h : ∀ᵐ ω ∂euclideanWienerLaw d, p ω) : ∀ᵐ w ∂bmR d, p (posR w) ∧ p (negR w) := by
  have h1 : ∀ᵐ x ∂bm2 d, p x.1 := Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ x ∂bm2 d, p x.2 := Measure.quasiMeasurePreserving_snd.ae h
  have h3 : ∀ᵐ x ∂(bmR d).map splitR, p x.1 ∧ p x.2 := by
    rw [map_splitR_bmR]
    filter_upwards [h1, h2] with x a b using ⟨a, b⟩
  exact ae_of_ae_map measurable_splitR.aemeasurable h3

/-- The good clock from a pointwise limit. -/
theorem isGoodClock_of_tendsto {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d} {G : ℝ → ℝ}
    (hlim : ∀ s, Tendsto (fun k => approxR ν (dya k) w s) atTop (𝓝 (G s))) (hc : Continuous G) (hs : StrictMono G)
    (hsj : Function.Surjective G) : IsGoodClock ν w ∧ clkR ν w = G := by
  have he : clkR ν w = G := funext fun s => (hlim s).limsup_eq
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · rw [he]
    exact tendstoLocallyUniformly_of_monotone (fun k => monotone_approxR (dya_pos k) w) hc hlim
  · rwa [he]
  · rwa [he]

/-- The two-sided clock from the two branches. -/
noncomputable def glueClock (A B : ℝ≥0 → ℝ≥0) (s : ℝ) : ℝ := if 0 ≤ s then (A s.toNNReal : ℝ) else -(B (-s).toNNReal : ℝ)

section Glue

variable {A B : ℝ≥0 → ℝ≥0} (hA : IsFullClock A) (hB : IsFullClock B)
include hA hB

theorem glueClock_of_nonneg {s : ℝ} (hs : 0 ≤ s) : glueClock A B s = A s.toNNReal := ite_eq_left_iff.2 fun h => absurd hs h

theorem glueClock_of_neg {s : ℝ} (hs : s < 0) : glueClock A B s = -(B (-s).toNNReal : ℝ) := ite_eq_right_iff.2 fun h => absurd h (not_le.2 hs)

theorem continuous_glueClock : Continuous (glueClock A B) := by
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact NNReal.continuous_coe.comp (hA.cont.comp continuous_real_toNNReal)
  · exact (NNReal.continuous_coe.comp (hB.cont.comp (continuous_real_toNNReal.comp continuous_neg))).neg
  · intro t ht
    subst ht
    simp [hA.zero, hB.zero]

theorem strictMono_glueClock : StrictMono (glueClock A B) := by
  intro a b hab
  rcases lt_or_ge a 0 with ha | ha
  · rw [glueClock_of_neg hA hB ha]
    rcases lt_or_ge b 0 with hb | hb
    · rw [glueClock_of_neg hA hB hb]
      have : (B (-b).toNNReal : ℝ) < B (-a).toNNReal := by
        have h1 : (-b).toNNReal < (-a).toNNReal := by
          rw [Real.toNNReal_lt_toNNReal_iff (by linarith)]
          linarith
        exact_mod_cast hB.strict h1
      linarith
    · rw [glueClock_of_nonneg hA hB hb]
      have h1 : (0 : ℝ≥0) < (-a).toNNReal := by simpa using ha
      have h2 : (0 : ℝ) < B (-a).toNNReal := by
        have := hB.strict h1
        rw [hB.zero] at this
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ A b.toNNReal := NNReal.coe_nonneg _
      linarith
  · rw [glueClock_of_nonneg hA hB ha, glueClock_of_nonneg hA hB (ha.trans hab.le)]
    have h1 : a.toNNReal < b.toNNReal := by
      rw [Real.toNNReal_lt_toNNReal_iff (by linarith)]
      exact hab
    exact_mod_cast hA.strict h1

theorem surjective_glueClock : Function.Surjective (glueClock A B) := by
  intro U
  rcases le_or_gt 0 U with hU | hU
  · obtain ⟨s, hs⟩ := hA.surjective U.toNNReal
    refine ⟨s, ?_⟩
    rw [glueClock_of_nonneg hA hB s.coe_nonneg, Real.toNNReal_coe, hs, Real.coe_toNNReal _ hU]
  · obtain ⟨s, hs⟩ := hB.surjective (-U).toNNReal
    have hs0 : 0 < s := by
      by_contra hle
      have : s = 0 := le_antisymm (not_lt.1 hle) zero_le
      rw [this, hB.zero] at hs
      have h2 : (0 : ℝ≥0) < (-U).toNNReal := by simpa using hU
      rw [← hs] at h2
      exact lt_irrefl _ h2
    refine ⟨-(s : ℝ), ?_⟩
    have hneg : -(s : ℝ) < 0 := by
      have : (0 : ℝ) < s := by exact_mod_cast hs0
      linarith
    rw [glueClock_of_neg hA hB hneg, neg_neg, Real.toNNReal_coe, hs, Real.coe_toNNReal _ (by linarith)]
    ring

end Glue

/-- The limit along a scale of `approxR`, from the two branches. -/
theorem tendsto_approxR_of_branches {ν : Measure (Euc d)} {w : PathR d} {c : ℝ} {A B : ℝ≥0 → ℝ≥0}
    (hA : ∀ t, Tendsto (fun k : ℕ => clockApprox ν (c * (1 / 2) ^ k) (posR w) t) atTop (𝓝 (A t : ℝ)))
    (hB : ∀ t, Tendsto (fun k : ℕ => clockApprox ν (c * (1 / 2) ^ k) (negR w) t) atTop (𝓝 (B t : ℝ))) (s : ℝ) :
    Tendsto (fun k : ℕ => approxR ν (c * (1 / 2) ^ k) w s) atTop (𝓝 (glueClock A B s)) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [glueClock, ite_eq_left_iff.2 fun h => absurd hs h]
    have h1 := hA s.toNNReal
    have e : ∀ k : ℕ, clockApprox ν (c * (1 / 2) ^ k) (posR w) s.toNNReal = approxR ν (c * (1 / 2) ^ k) w s := fun k => by
      rw [clockApprox_posR', Real.coe_toNNReal _ hs]
    simpa only [e] using h1
  · rw [glueClock, ite_eq_right_iff.2 fun h => absurd h (not_le.2 hs)]
    have h1 := (hB (-s).toNNReal).neg
    have e : ∀ k : ℕ, -clockApprox ν (c * (1 / 2) ^ k) (negR w) (-s).toNNReal = approxR ν (c * (1 / 2) ^ k) w s := fun k => by
      rw [clockApprox_negR', Real.coe_toNNReal _ (by linarith), neg_neg, neg_neg]
    simpa only [e] using h1

/-- `approxR` under the scaling. -/
theorem approxR_scale (ν : Measure (Euc d)) (r : Ioi (0 : ℝ)) {ε : ℝ} (hε : 0 < ε) (w : PathR d) (s : ℝ) :
    approxR (scaleMeasure 0 (r : ℝ) ν) ε (scaleR r w) s = approxR ν ((r : ℝ) * ε) w ((r : ℝ) ^ 2 * s) := by
  have hr : (0 : ℝ) < r := r.2
  have e : ∀ u : ℝ, mollDens (scaleMeasure 0 (r : ℝ) ν) ε (scaleR r w u) = (r : ℝ) ^ 2 * mollDens ν ((r : ℝ) * ε) (w ((r : ℝ) ^ 2 * u)) := fun u => by
    have := mollDens_scaleMeasure ν hr hε (0 : Euc d) (w ((r : ℝ) ^ 2 * u))
    simpa [scaleR_apply] using this
  simp only [approxR, e]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := s)
    (fun v => mollDens ν ((r : ℝ) * ε) (w v)) (c := (r : ℝ) ^ 2) (by positivity)
  rw [mul_zero] at h2
  rw [h2, smul_eq_mul]
  have : (r : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp

/-- The almost sure data of one branch. -/
structure BranchData (ν : Measure (Euc d)) (r : ℝ) (ω : BrownianPath d) : Prop where
  exists_ : ClockExists ν ω
  full : IsFullClock (clock ν ω)
  scaled : ∀ t : ℝ≥0, Tendsto (fun k : ℕ => clockApprox ν (r * (1 / 2) ^ k) ω t) atTop (𝓝 (clock ν ω t : ℝ))

/-- **The clock under the scaling.** -/
theorem good_and_scale {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d} {r : Ioi (0 : ℝ)} [IsLocallyFiniteMeasure (scaleMeasure 0 (r : ℝ) ν)]
    (hp : BranchData ν r (posR w)) (hn : BranchData ν r (negR w)) :
    IsGoodClock ν w ∧ IsGoodClock (scaleMeasure 0 (r : ℝ) ν) (scaleR r w) ∧
      ∀ s, clkR (scaleMeasure 0 (r : ℝ) ν) (scaleR r w) s = clkR ν w ((r : ℝ) ^ 2 * s) := by
  have hr : (0 : ℝ) < r := r.2
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  set G := glueClock (clock ν (posR w)) (clock ν (negR w)) with hG
  have hGc : Continuous G := continuous_glueClock hp.full hn.full
  have hGs : StrictMono G := strictMono_glueClock hp.full hn.full
  have hGj : Function.Surjective G := surjective_glueClock hp.full hn.full
  have hlim1 : ∀ s, Tendsto (fun k => approxR ν (dya k) w s) atTop (𝓝 (G s)) := by
    intro s
    have := tendsto_approxR_of_branches (ν := ν) (w := w) (c := 1) (A := clock ν (posR w)) (B := clock ν (negR w))
      (fun t => by simpa only [one_mul] using hp.exists_.tendsto t) (fun t => by simpa only [one_mul] using hn.exists_.tendsto t) s
    simpa only [one_mul, dya] using this
  obtain ⟨hgood, hclk⟩ := isGoodClock_of_tendsto hlim1 hGc hGs hGj
  have hlimr : ∀ s, Tendsto (fun k => approxR ν ((r : ℝ) * dya k) w s) atTop (𝓝 (G s)) := fun s =>
    tendsto_approxR_of_branches (ν := ν) (w := w) (c := r) (A := clock ν (posR w)) (B := clock ν (negR w)) hp.scaled hn.scaled s
  have hlim2 : ∀ s, Tendsto (fun k => approxR (scaleMeasure 0 (r : ℝ) ν) (dya k) (scaleR r w) s) atTop (𝓝 (G ((r : ℝ) ^ 2 * s))) := by
    intro s
    refine (hlimr ((r : ℝ) ^ 2 * s)).congr fun k => ?_
    rw [approxR_scale ν r (dya_pos k)]
  have hG'c : Continuous fun s => G ((r : ℝ) ^ 2 * s) := hGc.comp (continuous_const.mul continuous_id)
  have hG's : StrictMono fun s => G ((r : ℝ) ^ 2 * s) := fun a b hab => hGs (by nlinarith)
  have hG'j : Function.Surjective fun s => G ((r : ℝ) ^ 2 * s) := by
    intro U
    obtain ⟨v, hv⟩ := hGj U
    refine ⟨((r : ℝ) ^ 2)⁻¹ * v, ?_⟩
    simp only
    rw [mul_inv_cancel_left₀ hr2.ne', hv]
  obtain ⟨hgood', hclk'⟩ := isGoodClock_of_tendsto hlim2 hG'c hG's hG'j
  refine ⟨hgood, hgood', fun s => ?_⟩
  rw [hclk', hclk]

/-- The inverse under the scaling, and so the LBM path. -/
theorem invR_scale {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν'] {w w' : PathR d} {r : ℝ} (hr : 0 < r) (hg : IsGoodClock ν w) (hg' : IsGoodClock ν' w')
    (h : ∀ s, clkR ν' w' s = clkR ν w (r ^ 2 * s)) (t : ℝ) : invR ν' w' t = (r ^ 2)⁻¹ * invR ν w t := by
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have e : clkR ν' w' ((r ^ 2)⁻¹ * invR ν w t) = t := by
    rw [h, mul_inv_cancel_left₀ hr2, (hg.invR_spec t).1]
  have h2 := (hg'.invR_spec 0).2 ((r ^ 2)⁻¹ * invR ν w t)
  rwa [e] at h2

end Rerooting
end GMCTilings
