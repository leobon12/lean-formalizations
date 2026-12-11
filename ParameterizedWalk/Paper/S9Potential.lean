import ParameterizedWalk.Domain.C2Domain
import ParameterizedWalk.Domain.GreenBound
import ParameterizedWalk.Domain.DecayLemmas
import ParameterizedWalk.Domain.GreenPotential

/-!
# The numbered entries of §9.1, part 1 (packet PW2-P1): Lemmas 9.1–9.6, Proposition 9.7

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §9.1 "PDEs involving Measures",
PDF pp. 55–57 (text lines 3490–3678). Rulings W30–W38 (track T3, W34).

**Standing setting of §9.1** (PDF p. 55): `G_U` is the Dirichlet Green function of `-Δ` on a bounded domain `U`;
`µ` is a measure on `ℝ^d` with constants `A > 0`, `0 < δ < 1` satisfying (9.1) `µ(B_r(z)) ≤ A r^{d-δ}` for all
`z ∈ ℝ^d`, `r > 0` (`Section91Setting µ A δ`); `B` is the Brownian motion and `A^µ` the PCAF of `µ` under the Revuz
correspondence; `d ≥ 2` (§1.3). Bindings (the doc comments of the entries repeat them):

* `G_U = domainGreen U`: `G_U(x,y) = Γ(x - y) - E_x[Γ(B_{T_U} - y)]` for the speed-2 Brownian motion `B` of
  ruling W8 (generator `Δ`, so this is the Green function of `-Δ`); it is a Green function in the frozen sense
  `IsGreenFunction` (occupation density, `isGreenFunction_domainGreen`), and every such function equals it off the
  pole (`IsGreenFunction.eq_ofReal_domainGreen`);
* the PCAF of `µ` is the frozen `IsRevuzPCAF D µ` (ruling W17) for a bounded open `D ⊇ U`;
* bounded domain = `IsBoundedDomain`; bounded `C²` domain = `IsBoundedC2Domain` (`C²` local defining function with
  nonvanishing gradient on `∂U`, `Domain/C2Domain.lean`);
* `a ≲ b` = `a ≤ C b` for some `C > 0` chosen after the quantities the constant may depend on.

The standing hypotheses are stated in every entry even where its proof does not need them, so the unused-variable
linter is switched off in this file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-- The standing assumptions of Paper §9.1 on the measure (PDF p. 55): constants `A > 0`, `0 < δ < 1`, and (9.1)
`µ(B_r(z)) ≤ A r^{d-δ}` for all `z ∈ ℝ^d` and `r > 0` (`HasDecayBound µ δ A`). -/
structure Section91Setting (μ : Measure (Euc d)) (A δ : ℝ) : Prop where
  A_pos : 0 < A
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  decay : HasDecayBound μ δ A

/-! ## Lemma 9.1 -/

/-- **Lemma 9.1**. Revised paper, PDF p. 55.
Printed: `ν` a measure on `ℝ^d` with `ν(ℝ^d ∖ D) = 0`; if there exist `s, A > 0` with `ν(B_r(x)) ≤ A r^s` for all
`0 < r < 1` and `x ∈ D`, then there is `C > 0` with `ν(B_r(x)) ≤ C r^s` for all `x ∈ ℝ^d`, `r > 0`.
Lean: literal, with `D` the bounded open set of §1.3 (the hypothesis "there exist `s, A`" is taken as given `s, A`,
which the conclusion reuses); `C = 2^s max(A, ν(D))`. Proof: `measure_ball_le_of_local` (the printed proof; `ν(D) < ∞`
by a finite cover of `D` by radius-`1/2` balls). -/
theorem lemma_9_1 {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ν : Measure (Euc d)}
    (hν : ν Dᶜ = 0) {s A : ℝ} (hs : 0 < s) (hA : 0 < A)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ D, ν (ball x r) ≤ ENNReal.ofReal (A * r ^ s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Euc d, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  obtain ⟨-, hbound⟩ := measure_ball_le_of_local hDb hν hs h
  exact ⟨2 ^ s * max A (ν D).toReal,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_of_lt_of_le hA (le_max_left _ _)), hbound⟩

/-! ## Lemma 9.2 -/

/-- **Lemma 9.2** (Green function bound on a bounded `C²` domain). Revised paper, PDF p. 55.
Printed: `U` a bounded `C²` domain with Green's function `G_U` ⇒ `G_U(x,y) ≲ |x - y|^{1-d} d(x, ∂U)` (9.4); cited to
[GW82, Thm 3.3(ii)] for `d ≥ 3` and [CZ95, Thm 6.23] for `d = 2`.
Lean: encoding: `G_U = domainGreen U` (see the module header; for an arbitrary Green function in the frozen sense see
`lemma_9_2_of_isGreenFunction`); bounded `C²` domain = `IsBoundedC2Domain`; `d(x, ∂U) = infDist x (frontier U)`;
`x ≠ y` (the pole); the constant depends on `d` and `U` only. The cited results are not used. Proof (blueprint W5
Lemma 9.2): `C²` ⇒ uniform exterior balls (`IsBoundedC2Domain.exists_hasExteriorBalls`), Kelvin barrier and Dynkin's
formula (`ballGreenCorrector_le_exitPotential`), three-case estimate (`domainGreen_le_of_hasExteriorBalls`). -/
theorem lemma_9_2 (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      domainGreen U x y ≤ C * ‖x - y‖ ^ (1 - (d : ℝ)) * infDist x (frontier U) :=
  domainGreen_le_of_isBoundedC2Domain hd hU

/-- Lemma 9.2 for every Green function `G` of `U` in the frozen sense (`IsGreenFunction U G`, values in `[0, ∞]`):
`G(x,y) ≤ C |x - y|^{1-d} d(x, ∂U)` for `x ≠ y` in `U`. -/
theorem lemma_9_2_of_isGreenFunction (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : Euc d → Euc d → ℝ≥0∞, IsGreenFunction U G → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      G x y ≤ ENNReal.ofReal (C * ‖x - y‖ ^ (1 - (d : ℝ)) * infDist x (frontier U)) := by
  obtain ⟨C, hC, hbound⟩ := lemma_9_2 hd hU
  refine ⟨C, hC, fun G hG x hx y hy hxy => ?_⟩
  rw [hG.eq_ofReal_domainGreen hd hU.toIsBoundedDomain.isOpen hU.toIsBoundedDomain.isBounded hx hy
    (Ne.symm hxy)]
  exact ENNReal.ofReal_le_ofReal (hbound x hx y hy hxy)

/-! ## Lemma 9.3 -/

/-- **Lemma 9.3** (Proposition 3.2(3) in [Bro70]). Revised paper, PDF p. 56.
Printed: `(A^µ_t)` the PCAF of Brownian motion corresponding to `µ` under the Revuz correspondence and
`T = inf{t : B_t ∉ U}`; then `E_x[A^µ_T] = ∫_U G_U(x,y) dµ(y)` for all `x ∈ U` (9.5).
Lean: encoding (ruling W17): "the PCAF of `µ`" is the frozen `IsRevuzPCAF D µ` (strict PCAF of `B` killed on
leaving `D`, with Revuz measure `µ`) for any bounded open `D ⊇ U`; the first conjunct is its existence under (9.1)
(`measurePCAF (µ|_D) D`; uniqueness up to indistinguishability is `IsRevuzPCAF.ae_eq_measurePCAF`);
`E_x[A_T]` is `brownianLIntegral x (fun f => valueUpTo (A f) (pathExitTime U f))`; `G_U = domainGreen U`. The
citation is not used. Proof: `exists_isRevuzPCAF_of_hasDecayBound` (`isRevuzPCAF_measurePCAF_of_decayCondition`),
the `revuz` field of `IsRevuzPCAF` with `isGreenFunction_domainGreen`. -/
theorem lemma_9_3 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedDomain U) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : U ⊆ D) :
    (∃ Aμ : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ Aμ) ∧
      ∀ Aμ : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ Aμ → ∀ x ∈ U,
        brownianLIntegral x (fun f => valueUpTo (Aμ f) (pathExitTime U f)) =
          ∫⁻ y in U, ENNReal.ofReal (domainGreen U x y) ∂μ := by
  refine ⟨exists_isRevuzPCAF_of_hasDecayBound hd hS.decay hS.δ_pos hS.δ_lt_one hS.A_pos hD hDb,
    fun Aμ hA x hx => ?_⟩
  exact hA.revuz U hU.isOpen hUD _ (isGreenFunction_domainGreen hd hU.isOpen hU.isBounded) x hx

/-- Lemma 9.3 with a finite right-hand side: `E_x[A^µ_T] = ∫_U G_U(x,y) dµ(y)` as a real (Bochner) integral, which
exists by Proposition 9.7 (`G_U(x,·) ≥ 0` off the pole and `µ` has no atoms). -/
theorem lemma_9_3_eq_ofReal (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedDomain U) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : U ⊆ D) {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ Aμ) {x : Euc d} (hx : x ∈ U) :
    brownianLIntegral x (fun f => valueUpTo (Aμ f) (pathExitTime U f)) =
      ENNReal.ofReal (∫ y in U, domainGreen U x y ∂μ) := by
  rw [(lemma_9_3 hd hS hU hD hDb hUD).2 Aμ hA x hx]
  have hint := integrableOn_domainGreen hd hU.isOpen hU.isBounded (hS.decay.restrict U) hS.δ_lt_one
    hS.A_pos.le hx
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hatom : μ {x} = 0 := hS.decay.measure_singleton (by linarith [hS.δ_lt_one]) x
  have hne : ∀ᵐ y ∂μ.restrict U, y ≠ x := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using hatom
  have hnonneg : 0 ≤ᵐ[μ.restrict U] domainGreen U x := by
    filter_upwards [hne, ae_restrict_mem hU.isOpen.measurableSet] with y hy hyU
    exact domainGreen_nonneg hd hU.isOpen hU.isBounded hx hyU hy
  exact (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm

/-! ## Lemma 9.4 -/

/-- **Lemma 9.4**. Revised paper, PDF p. 56.
Printed: for all `d ≥ 2`, `R > 0`: `G_{B_R(0)}(x,y) ≲ |x - y|^{1-d} (R - |x|)` (9.6).
Lean: literal, with `G_{B_R(0)} = domainGreen (ball 0 R)` and `x ≠ y` in `B_R(0)`; the constant is `4/σ_d`, which
depends on `d` only and is uniform in `R` (as the printed scaling argument shows). Proof: `domainGreen_ball_le`
(`domainGreen_ball_eq`: Kakutani on a ball, `integral_fundamentalSolution_exit_ball`; `ballGreen_le`). -/
theorem lemma_9_4 (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x ∈ ball (0 : Euc d) R, ∀ y ∈ ball (0 : Euc d) R, x ≠ y →
      domainGreen (ball (0 : Euc d) R) x y ≤ C * ‖x - y‖ ^ (1 - (d : ℝ)) * (R - ‖x‖) := by
  refine ⟨4 / unitSphereArea d, div_pos (by norm_num) (unitSphereArea_pos (by omega)),
    fun R hR x hx y hy hxy => ?_⟩
  have := domainGreen_ball_le hd hR hx hy hxy
  rwa [sub_zero] at this

/-! ## Lemma 9.5 -/

/-- **Lemma 9.5**. Revised paper, PDF p. 56.
Printed: for `δ > 0` define `u^δ(x) = ∫_{B_{1+δ}(0)} G_{B_{1+δ}(0)}(x,y) dµ(y)` on `B_{1+δ}(0)`; then
`lim_{δ→0} sup_{z ∈ B_{1+δ}(0) ∖ B_1(0)} |u^δ(z)| = 0` (9.8).
Lean: literal, with the radius increment renamed `η` (the paper reuses the letter `δ` of (9.1)); `η → 0⁺`, and the
supremum is taken in `[0, ∞]`; standing setting of §9.1. Proof: `abs_ballPotential_le_of_shell`
(`|u^η(z)| ≤ K η` on the shell for `η ≤ 1`, from `abs_measureBallGreenPotential_le_of_shell`). -/
theorem lemma_9_5 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ) :
    Tendsto (fun η : ℝ => ⨆ z ∈ ball (0 : Euc d) (1 + η) \ ball (0 : Euc d) 1,
      ENNReal.ofReal |∫ y in ball (0 : Euc d) (1 + η), domainGreen (ball (0 : Euc d) (1 + η)) z y ∂μ|)
      (𝓝[>] 0) (𝓝 0) := by
  set K := measureBallGreenConst d δ A 2 with hK
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (K * η)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => K * η) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    simpa using (ENNReal.tendsto_ofReal this).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with η hη
  refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_
  exact abs_ballPotential_le_of_shell hd hS.decay hS.δ_lt_one hS.A_pos.le hη.1 hη.2 hz

/-! ## Lemma 9.6 -/

/-- **Lemma 9.6**. Revised paper, PDF pp. 56–57.
Printed: for any `ε > 0`, `x ∈ ℝ^d` and `α < d - δ`, `∫_{B_ε(x)} |x - y|^{-α} dµ(y) ≲_α ε^{d-δ-α}` (9.10); for any
`α > d - δ`, `∫_{ℝ^d ∖ B_ε(x)} |x - y|^{-α} dµ(y) ≲_α ε^{d-δ-α}` (9.11).
Lean: literal, as lower integrals in `[0, ∞]` (so finiteness is part of the claim); the constant depends on
`α, d, δ, A`; the integrand is `ofReal (‖x - y‖^{-α})` (real power), whose value at `y = x` is immaterial since `µ`
has no atoms (`HasDecayBound.measure_singleton`); standing setting of §9.1. Proof:
`HasDecayBound.lintegral_ball_rpow_le` (`0 ≤ α`), `HasDecayBound.lintegral_ball_rpow_le_of_nonpos` (`α ≤ 0`),
`HasDecayBound.lintegral_compl_ball_rpow_le` (dyadic annuli, the printed proof with the exponent of (9.13)
corrected). -/
theorem lemma_9_6 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ) :
    (∀ α : ℝ, α < (d : ℝ) - δ → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Euc d,
      ∫⁻ y in ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ ≤ ENNReal.ofReal (C * ε ^ ((d : ℝ) - δ - α))) ∧
    (∀ α : ℝ, (d : ℝ) - δ < α → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Euc d,
      ∫⁻ y in (ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C * ε ^ ((d : ℝ) - δ - α))) := by
  have hA := hS.A_pos
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · by_cases hα0 : 0 ≤ α
    · have hq : (2 : ℝ) ^ (-((d : ℝ) - δ - α)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      refine ⟨2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))), div_pos (mul_pos
        (Real.rpow_pos_of_pos (by norm_num) _) hA) (by linarith), fun ε hε x => ?_⟩
      exact hS.decay.lintegral_ball_rpow_le hA.le hα0 hα x hε
    · exact ⟨A, hA, fun ε hε x =>
        hS.decay.lintegral_ball_rpow_le_of_nonpos (le_of_lt (not_le.mp hα0)) x hε⟩
  · have hα0 : 0 ≤ α := by have := hS.δ_lt_one; linarith
    have hq : (2 : ℝ) ^ ((d : ℝ) - δ - α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine ⟨2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ ((d : ℝ) - δ - α)), div_pos (mul_pos
      (Real.rpow_pos_of_pos (by norm_num) _) hA) (by linarith), fun ε hε x => ?_⟩
    exact hS.decay.lintegral_compl_ball_rpow_le hA.le hα0 hα x hε

/-! ## Proposition 9.7 -/

/-- **Proposition 9.7**. Revised paper, PDF p. 57.
Printed: (`U` a bounded domain, no regularity assumed) define `u(x) := ∫_U G_U(x,y) dµ(y)`; then
`u ∈ C^{1,1-δ}_loc(U)`.
Lean: literal, with `G_U = domainGreen U` and `C^{1,1-δ}_loc(U)` the frozen `IsC1HolderOn u U (1 - δ)` (`C¹` on `U`,
derivative `(1-δ)`-Hölder on every compact subset); the first conjunct says that the integral defining `u(x)` exists
(`y ↦ G_U(x,y)` is `µ`-integrable on `U`); standing setting of §9.1. Proof: `isC1HolderOn_domainGreenPotential`:
`u = Γ * (µ|_U) - p` on `U` with `p(x) = E_x[w(B_T)]`, `w = Γ * (µ|_U)` (Fubini, `domainGreen_integrable_and_eq`);
`p` is continuous and weakly harmonic in `U` (`continuousOn_exitExpectation`: strong Feller property;
`isWeaklyHarmonicOn_exitExpectation`: strong Markov property and BRG's harmonic polynomial approximation on spheres);
`isC1HolderOn_measureNewtonPotential` and Weyl's lemma (`isC1HolderOn_of_isWeaklyHarmonicOn_sub`). This replaces the
printed step "`H_U` is strongly harmonic, so `∫_U H_U(·,y) dµ(y)` is" (blueprint W5#11). -/
theorem proposition_9_7 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedDomain U) :
    (∀ x ∈ U, IntegrableOn (fun y => domainGreen U x y) U μ) ∧
      IsC1HolderOn (fun x => ∫ y in U, domainGreen U x y ∂μ) U (1 - δ).toNNReal :=
  ⟨fun _ hx => integrableOn_domainGreen hd hU.isOpen hU.isBounded (hS.decay.restrict U) hS.δ_lt_one
      hS.A_pos.le hx,
    isC1HolderOn_domainGreenPotential hd hU.isOpen hU.isBounded (hS.decay.restrict U) hS.δ_pos
      hS.δ_lt_one hS.A_pos.le⟩

end ParameterizedWalk.Paper
