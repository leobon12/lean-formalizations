import PositiveQMetric.S05.ShellSimultaneous
import PositiveQMetric.S05.AveragedBarrier

/-!
# Lemma 5.4: the averaged barrier on one event

SV-05.13, Lemma 5.4 and (5.10), paper text lines 1301–1333 (PDF pp. 24–25).
Fix `L, ε > 0` and a barrier slope `α ≥ 0` with `β₀ = 1 + ξα - ξQ_a > 0`.
With `δ = min(β₀/2, ξε/(8 log 2))` and `ζ = ξε/8`, for every envelope slack
`0 < η ≤ η₀` (from SV-05.7 for this `δ`) and every probability tolerance
there is `M` such that for all `m ≥ M` and `n ≥ m` a measurable event of
probability at least `1 - tolerance` has the universal property: every
buffered arm satisfying the cheap bound (5.7) at a target-mesh center `z`
obeys `|I|⁻¹ ∫_I Z_(m,n,z)(s(t)) dt ≤ εm` for every measurable section `s`.

The event is the intersection of the SV-05.7 shell event and the SV-05.12
initial-scale event; the arms themselves are supplied by SV-05.9
(`weighted_short_arms`), whose event is independent of the cutoff.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-05.13 (Lemma 5.4, (5.10)).** -/
theorem averaged_barrier_cheap_arms {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    (H : ℕ → Space d → Ω → ℝ) (hHc : ∀ k ω, Continuous (fun x => H k x ω))
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK)
    (hKc : Kc ⊆ cbox (0 : Space d) RK) (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G Kc a₂ Tpoly)
    {mesh : ℕ → Finset (Space d)} {T : ℕ → Space d → Set (Space d)} {C0 : ℕ}
    (hcell : CellOscillationTailInput P H mesh T C0) {Cm : ℝ}
    (hmesh : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cm * (2 : ℝ) ^ (d * m))
    {cI bI : ℝ} (hcI : 0 < cI) (hC0 : a₂ * rscale C0 < bI)
    {Qa alpha L eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∃ eta0 : ℝ, 0 < eta0 ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ eta0 → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ z ∈ mesh m, ∀ (Pp : ℝ → Space d) (a b : ℝ),
            ContinuousOn Pp (Icc a b) → MapsTo Pp (Icc a b) Kc → MapsTo Pp (Icc a b) (T m z) →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp a b ≠ ⊤ →
            (HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp a b).toReal ≤
              L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m z ω) * Real.exp (zeta * m) →
            ∀ (i : Fin d) (t₀ t₁ : ℝ), cI * rscale m ≤ t₁ - t₀ →
              (∃ τ ∈ Icc a b, Pp τ i ≤ t₀ - bI * rscale m) →
              (∃ τ ∈ Icc a b, t₁ + bI * rscale m ≤ Pp τ i) →
              ∀ s : ℝ → Space d, AEMeasurable s (volume.restrict (Icc t₀ t₁)) →
                (∀ t ∈ Icc t₀ t₁, s t ∈ Pp '' Icc a b ∧ s t i = t) →
                (∫ t in Icc t₀ t₁, barrier alpha m n (fun k x => H k x ω) z (s t)) /
                  (t₁ - t₀) ≤ eps * m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set beta0 := 1 + xi * alpha - xi * Qa with hbeta0
  set delta := min (beta0 / 2) (xi * eps / (8 * Real.log 2)) with hdelta
  have hdelta0 : 0 < delta := lt_min (by positivity) (by positivity)
  have hdβ : delta < beta0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδlog : delta * Real.log 2 ≤ xi * eps / 8 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (beta0 / 2) (xi * eps / (8 * Real.log 2)))
      hlog2.le
    rwa [show xi * eps / (8 * Real.log 2) * Real.log 2 = xi * eps / 8 by field_simp] at this
  set zeta := xi * eps / 8 with hzeta
  have hzeta0 : 0 < zeta := by positivity
  obtain ⟨eta0, heta0, hshell⟩ := simultaneous_shell_lower hd P hW X hX G F hsplit hbridge hxi
    hR hp₀ hp₁ htheta hcount hsmall hM hcoarse ha₁ hκ hgap hA H Kc hRK hKc Tpoly hshellosc Qa
    hdelta0
  refine ⟨delta, hdelta0, zeta, hzeta0, eta0, heta0, fun eta heta heta1 pe hpe => ?_⟩
  obtain ⟨err, -, herr, hevent⟩ := hshell eta heta heta1
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (herr.eventually_le_const (show 0 < pe / 2 by positivity))
  obtain ⟨M₂, hM₂⟩ := initial_barrier_scales_sublinear hcell hmesh (show 0 < eps / 4 by positivity)
    (pe / 2) (by positivity)
  set Ncol : ℕ := ⌈2 * a₂⌉₊ + 2
  obtain ⟨M₃, hM₃⟩ := averaged_barrier_slack_le (AL := cheapArmConst Ncol cI L beta0 delta)
    hxi heps hδlog (le_refl zeta)
  refine ⟨max (max M₁ M₂) M₃, fun m hm n hmn => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hm)
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hm)
  have hm3 : M₃ ≤ m := le_of_max_le_right hm
  obtain ⟨Gev, hGm, hGP, hGgood⟩ := hevent m n hmn
  obtain ⟨Ei, hEim, hEiP, hEigood⟩ := hM₂ m hm2
  refine ⟨Gev ∩ Ei, hGm.inter hEim, ?_, ?_⟩
  · have h1 := hM₁ m hm1
    have hc : (Gev ∩ Ei)ᶜ = Gevᶜ ∪ Eiᶜ := compl_inter _ _
    have hle : P.real (Gev ∩ Ei)ᶜ ≤ P.real Gevᶜ + P.real Eiᶜ := hc ▸ measureReal_union_le _ _
    rw [probReal_compl_eq_one_sub (hGm.inter hEim), probReal_compl_eq_one_sub hGm,
      probReal_compl_eq_one_sub hEim] at hle
    linarith
  · rintro ω ⟨hωG, hωI⟩ z hz Pp a b hPp hPK hPT hfin hcheap i t₀ t₁ hI hbuf₁ hbuf₂ s hsm hs
    have hCn := crossingEnvelope_pos
      (fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n) (1 - xi * Qa - eta) n
    have hbuf : ∀ j : ℕ, C0 ≤ j → a₂ * rscale (m + j) < bI * rscale m := by
      intro j hj
      have hmj : rscale (m + j) = rscale m * rscale j := by
        simp only [rscale, pow_add]
      have hj' : rscale j ≤ rscale C0 := rscale_antitone hj
      rw [hmj]
      have := rscale_pos m
      have hpos : 0 < a₂ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hj' hpos.le]
    have hbound := averaged_barrier_arm_bound (weightedDistanceIn xi (X n ω) univ) Kc hPp hPK
      hfin i hcI hI hbuf₁ hbuf₂ s hsm hs ha₁ (by linarith) hbuf (fun k x => H k x ω)
      (fun k => hHc k ω) z hxi halpha hCn hL hzeta0.le hdelta0.le heps.le hdβ
      (fun j (_ : C0 ≤ j) (hjn : j ≤ n - m) =>
        (hGgood ω hωG (m + j) (Nat.le_add_right m j) (by omega)).1)
      (fun x hx j hj => (hEigood ω hωI z hz x (hPT.image_subset hx) j hj).trans
        (le_of_eq (by ring)))
      (by simpa only [mul_assoc] using hcheap)
    exact hbound.trans (hM₃ m hm3)

end PositiveQMetric

#print axioms PositiveQMetric.averaged_barrier_cheap_arms
