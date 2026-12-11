import PositiveQMetric.S14.BridgedGuardedLabels
import PositiveQMetric.Interfaces.I15Close
import PositiveQMetric.Prelim.E24I11Density

/-!
# PR-SV-14 round 7: IF-15's R1 (SV-14.18/SV-14.21 for a strong competitor against a canonical rule)

R1 is `∀ Ecan, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
I15StrongProfileDenseInput p Ecan (i15PowerProfile p)`: for every strong competitor `D`, SV-14.18's
comparison `Ecan ≤ C_δ R_* D` under the pinned law at the power profile `r^{ξQ}` for both rules.

* `strongPair_geometry`: the a.s. geometry R1 needs, for any two strong rules: lower
  semicontinuity, finite geodesics and deterministic germ inverse-Hölder exponents. Proved from §13
  (`strong_ae_geometry`), with no input. This covers the competitor's SV-13.16 law transfer that
  IF-15 left open, and makes IF-11's canonical-only bound unnecessary here.
* `PowerPairSrcMoments p D E`: the source-model analytic inputs at the power profile, with the
  fine-edge moments at `r > 0` only (round 6's unguarded form is unsatisfiable, F21,
  BridgedGuardedLabels). The profile conditions (13.2) are discharged (`powerProfile_hprofE`,
  `powerProfile_hprofR`); BridgedStrongInv/Shell/Hind discharge everything but the E-side
  fine-edge moments.
* `strongPair_fullMixed`: SV-14.14 on the pinned law for (strong `D`, strong `E`) at ratio `1`.
* `i15_R1_of_src`: **R1** from `PowerPairSrcMoments` for (competitor, canonical) and the locality
  sandwich `E24MixedSuccessLocalTestInput` for the same pair (Lemma 2.9's density mechanism).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

variable {p : Parameters}

/-- **R1's geometry for two strong rules**, from §13 with no input. -/
theorem strongPair_geometry {D E : Rule p} (hD : Strong p D) (hE : Strong p E) :
    ∃ αD αE : ℝ, 0 < αD ∧ 0 < αE ∧ ∀ᵐ ω ∂i15Law p,
      LowerSemicontinuous ((E (id ω)).toExtMetric.comapEquiv (coordEquiv p.d)).dist ∧
      FiniteGeodesics ((D (id ω)).toExtMetric.comapEquiv (coordEquiv p.d)) ∧
      FiniteGeodesics ((E (id ω)).toExtMetric.comapEquiv (coordEquiv p.d)) ∧
      GermInverseHolder ((D (id ω)).toExtMetric.comapEquiv (coordEquiv p.d)) αD ∧
      GermInverseHolder ((E (id ω)).toExtMetric.comapEquiv (coordEquiv p.d)) αE := by
  obtain ⟨αD, hαD, gD⟩ := strong_ae_geometry hD
  obtain ⟨αE, hαE, gE⟩ := strong_ae_geometry hE
  refine ⟨αD, αE, hαD, hαE, ?_⟩
  filter_upwards [gD, gE] with ω h1 h2
  exact ⟨lowerSemicontinuous_comapEquiv _ (E ω).2.2, finiteGeodesics_toFin (D ω) h1.2.1 h1.1,
    finiteGeodesics_toFin (E ω) h2.2.1 h2.1, h1.2.2, h2.2.2⟩

/-- (13.2)'s first condition for the power profile, with `Q = Q p` and `C₀ = 1`. -/
theorem powerProfile_hprofE (p : Parameters) (s r : ℝ) (hs : 0 < s) (hsr : s ≤ r) :
    i15PowerProfile p s / i15PowerProfile p r ≤ 1 * (s / r) ^ (p.ξ.1 * Q p - 1) := by
  have hr : 0 < r := hs.trans_le hsr
  unfold i15PowerProfile
  rw [← Real.div_rpow hs.le hr.le, one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hs hr) ((div_le_one hr).mpr hsr) (by linarith)

/-- (13.2)'s second condition for the power profile in both rules, with `Cprof = 1`. -/
theorem powerProfile_hprofR (p : Parameters) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (hr : 0 < r) (ℓ : ℕ) :
    i15PowerProfile p (r * rscale (ℓ + 1)) / i15PowerProfile p (r * rscale (ℓ + 1)) ≤
      1 * (i15PowerProfile p r / i15PowerProfile p r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
  have h1 := i15PowerProfile_pos p (mul_pos hr (rscale_pos (ℓ + 1)))
  have h2 := i15PowerProfile_pos p hr
  rw [div_self h1.ne', div_self h2.ne', one_mul, one_mul]
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- **The source-model analytic inputs for an ordered pair at the power profile** (both
profiles `r^{ξQ}`): SV-14.10's fine-edge moments of `E`'s pin-free labels, their separated
independence, the inverse moments of both rules' fine shell crossings, and Theorem 11.1(2)'s
inverse crossing input for `D`, for the pin-free versions `ruleVerPF` on `srcP`. -/
structure PowerPairSrcMoments (p : Parameters) [NeZero p.d] (D E : Rule p) where
  τ : ℝ
  a : ℝ
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable
    (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p) z r m b i neg)
  hmomY : ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d)
    (i15PowerProfile p) z r m b i neg ω ^ pm ∂srcP) ≤ Cm
  R : ℕ
  hind : ∀ T z r, RatDyadic z r → ∀ m,
    SeparatedLabelIndependence srcP (fun b => (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)) T z r m b)ᶜ) R ∧
    SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
      (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)) T z r) m b)ᶜ) R
  Cinv : ℝ≥0∞
  hCinv : Cinv ≠ ⊤
  Lm : ℕ
  hY : ∀ z r, RatDyadic z r → ∀ (m : Bool) ℓ v, AEMeasurable (fun ω =>
    (ENNReal.ofReal (cond m (i15PowerProfile p (r * rscale (ℓ + 1)))
      (i15PowerProfile p (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a) srcP
  hmom : ∀ z r, RatDyadic z r → 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
    (ENNReal.ofReal (cond m (i15PowerProfile p (r * rscale (ℓ + 1)))
      (i15PowerProfile p (r * rscale (ℓ + 1)))) /
      shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
        (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP) ≤ Cinv
  hinv : DInverseCrossingInput srcP (ruleVerPF D)
    (fun z r ω => i15PowerProfile p r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z)))

/-- The power-profile moments with (13.2) discharged give `PairSrcInputsG`. -/
def PowerPairSrcMoments.toPairSrcInputsG [NeZero p.d] {D E : Rule p} (hQ : 0 < Q p)
    (M : PowerPairSrcMoments p D E) :
    PairSrcInputsG p D E (i15PowerProfile p) (i15PowerProfile p) where
  Q := Q p
  τ := M.τ
  a := M.a
  C₀ := 1
  Cprof := 1
  hQ := hQ
  hτ := M.hτ
  hτ5 := M.hτ5
  ha := M.ha
  hdecay := M.hdecay
  hC₀ := one_pos
  hCprof := le_rfl
  hprofE := powerProfile_hprofE p
  hprofR := powerProfile_hprofR p M.hτ
  pm := M.pm
  hpm := M.hpm
  Cm := M.Cm
  hCm := M.hCm
  hYm := M.hYm
  hmomY := M.hmomY
  R := M.R
  hind := M.hind
  Cinv := M.Cinv
  hCinv := M.hCinv
  Lm := M.Lm
  hY := M.hY
  hmom := M.hmom
  hinv := M.hinv

/-- **SV-14.14 on the pinned law for two strong rules at the power profile** (ratio `1`), from the
source-model moments; no locality or transfer input. -/
theorem strongPair_fullMixed [NeZero p.d] {D E : Rule p} (hD : Strong p D) (hE : Strong p E)
    (M : PowerPairSrcMoments p D E) :
    FullMixedEventBoundOn RatDyadic (i11Law p) (fun h => LSCMetric.toFin (D h))
      (fun h => LSCMetric.toFin (E h))
      (fun r => i15PowerProfile p r / i15PowerProfile p r) :=
  (M.toPairSrcInputsG hD.1).fullMixed_law (ballsAE_of_strong hD) (ballsAE_of_strong hE)
    (fun _ hr => i15PowerProfile_pos p hr) (fun _ hr => i15PowerProfile_pos p hr)

/-- **IF-15's R1** in exactly its form, from the power-profile moments for every (strong
competitor, canonical) pair and the locality sandwich for the same pair. -/
theorem i15_R1_of_src (p : Parameters)
    (hin : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ D : Rule p, Strong p D →
        (∀ _ : NeZero p.d, Nonempty (PowerPairSrcMoments p D Ecan)) ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D Ecan a b) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) := by
  intro Ecan hCan hE hN
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  apply strongProfileDense_of_density p (i15Law p) id Ecan (i15PowerProfile p) p.dimension
  intro D hD
  obtain ⟨hM, a, b, ha, hab, hloc⟩ := hin Ecan hCan hE hN D hD
  obtain ⟨M⟩ := hM hNZ
  obtain ⟨αD, αE, hαD, hαE, hgeo⟩ := strongPair_geometry hD hE
  have hfull := strongPair_fullMixed hD hE M
  have hdens := e24_i11DensityInput_of_localTest p hfull ha hab hloc
  exact ⟨αD, αE, hαD, hαE, hgeo, hdens⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.strongPair_geometry
#print axioms PositiveQMetric.S14.powerProfile_hprofE
#print axioms PositiveQMetric.S14.strongPair_fullMixed
#print axioms PositiveQMetric.S14.i15_R1_of_src
