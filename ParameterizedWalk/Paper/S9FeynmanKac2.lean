import ParameterizedWalk.Paper.S9FeynmanKac
import ParameterizedWalk.Domain.P3ExitLaw
import ParameterizedWalk.Brownian.FeynmanKacBoundary
import ParameterizedWalk.Revised.FullSupport

/-!
# The numbered entries of §9.1, part 3 (packet PW2-P3): Corollaries 9.12, 9.13, Lemma 9.14

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §9.1 "PDEs involving Measures",
PDF p. 60 (text lines 3790–3888). Rulings W30–W40 (track T3, W34).

Standing setting of §9.1 as in `Paper/S9Potential.lean` (packet PW2-P1): `Section91Setting µ A δ` (`A > 0`,
`0 < δ < 1`, (9.1)), `2 ≤ d`, bounded `C²` domain = `IsBoundedC2Domain`, "the PCAF of `µ`" = any `A^µ` with the frozen
`IsRevuzPCAF D µ` for a bounded open `D` containing the closed domains involved (ruling W17, as in Lemmas 9.3, 9.10).
`T = inf{t ≥ 0 : B_t ∉ U}` is `pathExitTime U`, `P_z` and `E_z` are the law `euclideanWienerLaw d` of the speed-2
Brownian motion started at `z` (`startAt z`), and the law of `(B_T, A^µ_T)` under `P_z` is `pcafExitLaw A^µ U z`. In
Lemma 9.14, which evaluates the PCAF at starts outside `D`, it also satisfies `A^µ_0 = 0` a.s. from every start (W44).

The standing hypotheses are stated in every entry even where its proof does not need them, so the unused-variable
linter is switched off in this file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology ContDiff

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Corollary 9.12 -/

/-- **Corollary 9.12** (Continuity of Joint Measure). Revised paper, PDF p. 60.
Printed: in the setup of Lemma 9.10 (`U` a bounded `C²` domain, `T` its exit time, `A^µ` the PCAF of `µ`), if `µ_z`
denotes the law of `(B_T, A^µ_T)` started from `z`, the map `z ↦ µ_z` is continuous on `U`.
Lean: encoding: of the setup of Lemma 9.10 only the objects the statement uses are kept (the standing setting, the
bounded `C²` domain `U`, and the PCAF `A^µ` = any `IsRevuzPCAF D µ A^µ` with `D ⊇ Ū` bounded open, W17; the data
`g, ν, A^ν` of Lemma 9.10 play no role); `µ_z = pcafExitLaw A^µ U z`; the first conjunct says that `µ_z` is a probability
measure for `z ∈ Ū`; continuity is for the Prokhorov metric (Notation 9.17), `levyProkhorovEDist`, within `Ū` at every
point of `Ū`, which is stronger than the printed continuity on `U` (`Ū` is a neighbourhood of every point of `U`).
Proof (the printed one): tightness from `sup_{Ū} E_z[A_T] < ∞` (Lemmas 9.3, 9.9: `exists_lintegral_exit_le`) and
`B_T ∈ ∂U`; the Laplace transforms `E_z[e^{-l·B_T} e^{-s A_T}]` are continuous on `Ū` by Lemma 9.10 with `ν = 0` and
the PCAF `s A^µ` of `sµ` (here: the `g`-term of Lemma 9.10 with constant `s`,
`P3.continuousOn_closure_feynmanKacValue_of_isRevuzPCAF`); Lemma 9.15/9.16 (`tendsto_levyProkhorovEDist_of_laplace`);
`P3.tendsto_nhdsWithin_levyProkhorovEDist_pcafExitLaw`. -/
theorem corollary_9_12 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) :
    (∀ z ∈ closure U, IsProbabilityMeasure (pcafExitLaw Aμ U z)) ∧
      ∀ z ∈ closure U, Tendsto (fun y => levyProkhorovEDist (pcafExitLaw Aμ U y) (pcafExitLaw Aμ U z))
        (𝓝[closure U] z) (𝓝 0) := by
  obtain ⟨r, hEB⟩ := hU.exists_hasExteriorBalls
  have hU' := hU.toIsBoundedDomain
  exact ⟨fun z hz => P3.isProbabilityMeasure_pcafExitLaw hU'.isOpen hUD hAμ hz, fun z hz =>
    P3.tendsto_nhdsWithin_levyProkhorovEDist_pcafExitLaw hd hU'.isOpen hU'.isBounded hEB hD hDb hUD hS.decay
      hS.δ_pos hS.δ_lt_one hS.A_pos hAμ hz⟩

/-! ## Corollary 9.13 -/

/-- **Corollary 9.13** (Uniform Exit Time Control), with "`µ` admissible" read as the frozen `IsAdmissible` (rulings
W38, W39; the form with the printed Definition 1.3 is `corollary_9_13`, track T7). Revised paper, PDF p. 60.
Printed: in the setup of Lemma 9.10, under the additional assumption that `µ` is admissible, for any compact `K ⊂ U`,
`lim_{ε → 0} sup_{z ∈ K} P_z[A^µ_T ≤ ε] = 0` (9.29).
Lean: encoding: setup as in `corollary_9_12` (bounded `C²` domain `U`, any PCAF `A^µ` of `µ` on a bounded open
`D ⊇ Ū`, W17); "`µ` admissible" = `IsAdmissible D µ` (Definition 1.3 on `D`: `µ` vanishes off `D`, decay condition,
and — in the old encoding, W38/W39 — a PCAF with full support); `ε → 0⁺`, the supremum in `[0, ∞]`. The full support of
the given `A^µ` is derived (`Revised.hasFullSupport_of_isAdmissible`, uniqueness of the PCAF), not assumed (W39).
Proof: the printed one with `f_ε` replaced by the exponentials `e^{-n a}`: `z ↦ E_z[e^{-n A_T}]` is continuous on `Ū`
(Lemma 9.10's `g`-term with constant `n`, as in Corollary 9.12), decreases in `n` and tends to `0` on `U` because
`A_T > 0` a.s. (full support, `T > 0`); Dini's theorem on `K`, then `P_z[A_T ≤ r] ≤ e^{nr} E_z[e^{-n A_T}]`
(`P3.tendsto_iSup_measure_pcafExitTime_le`). -/
theorem corollary_9_13_of_isAdmissible (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ}
    (hS : Section91Setting μ A δ) {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) (hadm : IsAdmissible D μ) {K : Set (Euc d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun ε : ℝ => ⨆ z ∈ K, euclideanWienerLaw d
      {w | (Aμ (startAt z w) (pathExitTime U (startAt z w)).toNNReal : ℝ) ≤ ε}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hEB⟩ := hU.exists_hasExteriorBalls
  have hU' := hU.toIsBoundedDomain
  have hf : HasFullSupport D Aμ := Revised.hasFullSupport_of_isAdmissible hd hD hDb hadm hAμ
  exact P3.tendsto_iSup_measure_pcafExitTime_le hd hU'.isOpen hU'.isBounded hEB hD hDb hUD hS.decay hS.δ_pos
    hS.δ_lt_one hS.A_pos hAμ hf hK hKU

/-! ## Lemma 9.14 -/

/-- Off both sets, the two Feynman–Kac values coincide (both exit times vanish). -/
theorem lemma_9_14_eq_of_notMem {A' : BrownianPath d → ℝ≥0 → ℝ≥0} {c : ℝ} {g : Euc d → ℝ}
    {W W' : Set (Euc d)} {z : Euc d} (hW : z ∉ W) (hW' : z ∉ W') :
    feynmanKacValue A' c g W z = feynmanKacValue A' c g W' z := by
  refine integral_congr_ae ?_
  filter_upwards [ae_startAt_zero z] with w h0
  have h1 : pathExitTime W (startAt z w) = 0 := pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hW)
  have h2 : pathExitTime W' (startAt z w) = 0 := pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hW')
  simp [h1, h2]

/-- Off `W`, the Feynman–Kac value of a functional that vanishes at time `0` (a.s. from `z`) is `g(z)`: the exit time
from `W` vanishes. -/
theorem lemma_9_14_eq_self_of_notMem {A' : BrownianPath d → ℝ≥0 → ℝ≥0} {c : ℝ} {g : Euc d → ℝ}
    {W : Set (Euc d)} {z : Euc d} (hW : z ∉ W) (hA0 : ∀ᵐ w ∂euclideanWienerLaw d, A' (startAt z w) 0 = 0) :
    feynmanKacValue A' c g W z = g z := by
  have h : feynmanKacValue A' c g W z = ∫ _w, g z ∂euclideanWienerLaw d := by
    refine integral_congr_ae ?_
    filter_upwards [ae_startAt_zero z, hA0] with w h0 hA
    have h1 : pathExitTime W (startAt z w) = 0 := pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hW)
    simp [h1, h0, hA]
  rw [h, integral_const]
  simp

/-- Lemma 9.14 in `ε`-`η₀` form for any PCAF of `µ` on `D ⊇ B̄_1(0)`: for every `ε > 0` there is `η₀ > 0` such that for
`0 < η ≤ η₀`, `|u_η(z) - g(z)| ≤ ε` for `z ∈ D ∖ B_1(0)` and `|u_η(z) - u(z)| ≤ ε` for every `z ∈ ℝ^d`. -/
theorem lemma_9_14_eps (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hBD : closedBall (0 : Euc d) 1 ⊆ D)
    {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0} (hAμ : IsRevuzPCAF D μ Aμ) {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (∀ z ∈ D \ ball (0 : Euc d) 1, |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - g z| ≤ ε) ∧
      ∀ z : Euc d, |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - feynmanKacValue Aμ 1 g (ball 0 1) z| ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hS.decay hS.δ_pos hS.δ_lt_one hS.A_pos
  have hAD : IsRevuzPCAF D (μ.restrict D) Aμ := isRevuzPCAF_restrict_iff.mpr hAμ
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨η₁, hη₁, hη₁b⟩ := exists_abs_feynmanKacValue_sub_le_of_isRevuzPCAF hd hD hDb hμD h hAD zero_le_one
    hg2 hgc (q := 0) one_pos hBD hε
  obtain ⟨ρ₀, hρ₀, -, hsub⟩ := exists_closedBall_add_subset (q := (0 : Euc d)) hD hBD
  refine ⟨min η₁ ρ₀, lt_min hη₁ hρ₀, fun η hη hηle => ⟨fun z hz => ?_, fun z => ?_⟩⟩
  · exact (hη₁b η hη (hηle.trans (min_le_left _ _))).2 z hz.1 hz.2
  · by_cases hzD : z ∈ D
    · exact (hη₁b η hη (hηle.trans (min_le_left _ _))).1 z hzD
    · have hball : ball (0 : Euc d) (1 + η) ⊆ D := (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hηle.trans (min_le_right _ _)]))).trans hsub
      have h1 : z ∉ ball (0 : Euc d) (1 + η) := fun hz => hzD (hball hz)
      have h2 : z ∉ ball (0 : Euc d) 1 := fun hz => hzD (hBD (ball_subset_closedBall hz))
      rw [lemma_9_14_eq_of_notMem h1 h2, sub_self, abs_zero]
      exact hε.le

/-- **Lemma 9.14**. Revised paper, PDF p. 60.
Printed: fix `g ∈ C_c^∞(ℝ^d)`; `T`, `T_δ` the exit times of `B_1(0)`, `B_{1+δ}(0)`; `u(z) := E_z[g(B_T) e^{-A^µ_T}]`
(9.33) and `u_δ(z) := E_z[g(B_{T_δ}) e^{-A^µ_{T_δ}}]` (9.34); then
`lim_{δ → 0} sup_{z ∈ ℝ^d ∖ B_1(0)} |u_δ(z) - g(z)| = 0` (9.35) and `lim_{δ → 0} sup_{z ∈ ℝ^d} |u_δ(z) - u(z)| = 0` (9.36).
Lean: encoding: the radius increment is renamed `η` (the paper reuses the letter `δ` of (9.1)), `η → 0⁺`, suprema in
`[0, ∞]`; `u = feynmanKacValue A^µ 1 g (ball 0 1)` and `u_η = feynmanKacValue A^µ 1 g (ball 0 (1 + η))`, which unfold to
the printed (9.33), (9.34) (`E_z[g(B_T) e^{-1·A_T}]`); "the PCAF of `µ`", an additive functional of the Brownian motion
started anywhere in `ℝ^d`, is every `A^µ` with `IsRevuzPCAF D µ A^µ` (`D` bounded open with `B̄_1(0) ⊆ D`, W17; `D` then
contains `B̄_{1+η}(0)` for small `η`) and the normalization "`A^µ_0 = 0` a.s. from every start `z ∈ ℝ^d`" (ruling W44: part
of the printed object, every additive functional vanishes at time `0`; the frozen `IsRevuzPCAF D µ` states it only for
starts in `D`). (9.35) is over `ℝ^d ∖ B_1(0) = (ball 0 1)ᶜ` and (9.36) over `ℝ^d`, as printed. The hypotheses are satisfied
by the mollifier-limit PCAF `measurePCAF (µ|_D) D` (`lemma_9_14_measurePCAF_hyp`), to which the entry applies
(`lemma_9_14_measurePCAF`), so it is not vacuous. Without the normalization, (9.35) holds over `D ∖ B_1(0)`
(`lemma_9_14_of_mem`). Standing setting of §9.1.
Proof: for starts in `D`, `exists_abs_feynmanKacValue_sub_le_of_isRevuzPCAF` (the √η bound (9.37)–(9.39), with (9.38) for the
speed-2 motion, and the comparison (9.40), done probabilistically by the strong Markov property at `T` instead of the
maximum principle), through `lemma_9_14_eps`; for `z ∉ D`, `|z| ≥ 1 + η` for small `η`, so `T_η = 0` and `u_η(z) = g(z)` by
the normalization (`lemma_9_14_eq_self_of_notMem`). -/
theorem lemma_9_14 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hBD : closedBall (0 : Euc d) 1 ⊆ D)
    {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0} (hAμ : IsRevuzPCAF D μ Aμ)
    (hA0 : ∀ z : Euc d, ∀ᵐ w ∂euclideanWienerLaw d, Aμ (startAt z w) 0 = 0) {g : Euc d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Tendsto (fun η : ℝ => ⨆ z ∈ (ball (0 : Euc d) 1)ᶜ,
        ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - g z|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun η : ℝ => ⨆ z : Euc d,
        ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - feynmanKacValue Aμ 1 g (ball 0 1) z|)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ₀, hρ₀, -, hsub⟩ := exists_closedBall_add_subset (q := (0 : Euc d)) hD hBD
  have key : ∀ ε' : ℝ≥0∞, 0 < ε' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ z ∈ (ball (0 : Euc d) 1)ᶜ, ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - g z| ≤ ε') ∧
      ∀ z : Euc d, ENNReal.ofReal
        |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - feynmanKacValue Aμ 1 g (ball 0 1) z| ≤ ε' := by
    intro ε' hε'
    obtain ⟨ε, hε, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε' := by
      by_cases htop : ε' = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨η₀, hη₀, hb⟩ := lemma_9_14_eps hd hS hD hDb hBD hAμ hg hgc hε
    filter_upwards [Ioc_mem_nhdsGT (lt_min hη₀ hρ₀)] with η hη
    obtain ⟨h1, h2⟩ := hb η hη.1 (hη.2.trans (min_le_left _ _))
    refine ⟨fun z hz => ?_, fun z => (ENNReal.ofReal_le_ofReal (h2 z)).trans hεε'⟩
    by_cases hzD : z ∈ D
    · exact (ENNReal.ofReal_le_ofReal (h1 z ⟨hzD, hz⟩)).trans hεε'
    · have hball : ball (0 : Euc d) (1 + η) ⊆ D := (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hη.2.trans (min_le_right _ _)]))).trans hsub
      rw [lemma_9_14_eq_self_of_notMem (fun h => hzD (hball h)) (hA0 z), sub_self, abs_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  refine ⟨ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_, ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_⟩
  · filter_upwards [key ε' hε'] with η hη
    exact iSup₂_le hη.1
  · filter_upwards [key ε' hε'] with η hη
    exact iSup_le hη.2

/-- Lemma 9.14 for starts in `D`, without the normalization of the PCAF at starts outside `D` (the form of `lemma_9_14`
before ruling W44): for every `A^µ` with `IsRevuzPCAF D µ A^µ`, (9.35) holds with the supremum over `D ∖ B_1(0)`, and (9.36)
holds as printed, over all of `ℝ^d` (off `D` both exit times vanish, `lemma_9_14_eq_of_notMem`). The frozen PCAF is
constrained only for starts in `D`; at a start `z ∉ D` (then `|z| ≥ 1 + η` for small `η`) the printed (9.35) is the
identity `A^µ_0 = 0`, which `lemma_9_14` takes as a hypothesis. -/
theorem lemma_9_14_of_mem (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hBD : closedBall (0 : Euc d) 1 ⊆ D)
    {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0} (hAμ : IsRevuzPCAF D μ Aμ) {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun η : ℝ => ⨆ z ∈ D \ ball (0 : Euc d) 1,
        ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - g z|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun η : ℝ => ⨆ z : Euc d,
        ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - feynmanKacValue Aμ 1 g (ball 0 1) z|)
        (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ ε' : ℝ≥0∞, 0 < ε' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ z ∈ D \ ball (0 : Euc d) 1, ENNReal.ofReal |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - g z| ≤ ε') ∧
      ∀ z : Euc d, ENNReal.ofReal
        |feynmanKacValue Aμ 1 g (ball 0 (1 + η)) z - feynmanKacValue Aμ 1 g (ball 0 1) z| ≤ ε' := by
    intro ε' hε'
    obtain ⟨ε, hε, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε' := by
      by_cases htop : ε' = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨η₀, hη₀, hb⟩ := lemma_9_14_eps hd hS hD hDb hBD hAμ hg hgc hε
    filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
    obtain ⟨h1, h2⟩ := hb η hη.1 hη.2
    exact ⟨fun z hz => (ENNReal.ofReal_le_ofReal (h1 z hz)).trans hεε',
      fun z => (ENNReal.ofReal_le_ofReal (h2 z)).trans hεε'⟩
  refine ⟨ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_, ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_⟩
  · filter_upwards [key ε' hε'] with η hη
    exact iSup₂_le hη.1
  · filter_upwards [key ε' hε'] with η hη
    exact iSup_le hη.2

/-- The hypotheses of `lemma_9_14` on the PCAF are satisfiable: the mollifier-limit PCAF `measurePCAF (µ|_D) D` is a PCAF
of `µ` on `D` (`IsRevuzPCAF D µ`; Lemma 9.3, `isRevuzPCAF_measurePCAF_of_decayCondition`) and vanishes at time `0` on every
path (`measurePCAF_zero`), in particular a.s. from every start `z ∈ ℝ^d`. -/
theorem lemma_9_14_measurePCAF_hyp (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    IsRevuzPCAF D μ (measurePCAF (μ.restrict D) D) ∧
      ∀ z : Euc d, ∀ᵐ w ∂euclideanWienerLaw d, measurePCAF (μ.restrict D) D (startAt z w) 0 = 0 := by
  refine ⟨isRevuzPCAF_restrict_iff.mp (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb ?_
    (hS.decay.decayCondition hS.δ_pos hS.δ_lt_one hS.A_pos D)), fun z => Eventually.of_forall fun w => ?_⟩
  · rw [Measure.restrict_apply' hD.measurableSet, compl_inter_self, measure_empty]
  · exact measurePCAF_zero _ _ _

/-- Lemma 9.14 for the mollifier-limit PCAF `measurePCAF (µ|_D) D`, with the supremum in (9.35) over all of
`ℝ^d ∖ B_1(0)`, as printed: `lemma_9_14` applied to it (`lemma_9_14_measurePCAF_hyp`), so the entry is not vacuous. -/
theorem lemma_9_14_measurePCAF (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hBD : closedBall (0 : Euc d) 1 ⊆ D)
    {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Tendsto (fun η : ℝ => ⨆ z ∈ (ball (0 : Euc d) 1)ᶜ,
        ENNReal.ofReal |feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g (ball 0 (1 + η)) z - g z|)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hA, hA0⟩ := lemma_9_14_measurePCAF_hyp hd hS hD hDb
  exact (lemma_9_14 hd hS hD hDb hBD hA hA0 hg hgc).1

end ParameterizedWalk.Paper
