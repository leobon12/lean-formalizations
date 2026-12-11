import ParameterizedWalkGMC.S8GMCSetting
import ParameterizedWalkGMC.S8GMCS00
import ParameterizedWalk.Paper.S1Admissible
import ParameterizedWalk.Capacity.MarkovUpgrade
import ParameterizedWalk.Glue.PCAFStrictMono
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Revised.FullSupport
import ParameterizedWalk.Brownian.PCAFRevuz

/-!
# Remark 1.5 of the revised paper (packet PW2-G)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §1.3, PDF p. 4 (text lines 180–194). Rulings W30–W39.
This entry lives in the downstream workspace (ruling W37) because its GMC claim needs LBMHigherDim.

Printed: "Note that (1.15) implies that `µ ∈ S₀₀` (finite measures of finite energy integral with bounded 1-potential) in the
language of [FOT11]. Thus, by Theorem 5.1.6 in [FOT11] there exists a unique strict positive continuous additive functional
(PCAF) `(A_t)_{t≥0}` associated to `µ` under the Revuz correspondence. Let `P_x` be the law of speed-2 Brownian motion `B`
started at `x ∈ D` (generator `∆`), with the PCAF taken for `B` killed at `τ_D = inf{t ≥ 0 : B_t ∉ D}`. By full quasi-support and
Theorem 5.1.5 in [FOT11], `A` is almost surely strictly increasing on `[0, τ_D)` for quasi-every starting point, hence for every
starting point by the Markov property at positive rational times and the absolute continuity of the killed Brownian transition
law. Note in particular that the above conditions hold for Gaussian multiplicative chaos (GMC) measures in all dimensions `d`
with `γ < √(2d) − √(2d−2)`, as discussed further in section 8.2. We now define the time change of Brownian motion `(B_t)_{t≥0}`
by the PCAF `A`. Define `τ_t := inf{s ≥ 0 : A_s > t} ∧ τ_D` to be the continuous inverse of `A_t`. The desired time-changed
process is `X_t := B_{τ_t}`, held at the exit position `B_{τ_D}` after `A_{τ_D}`. Note that because, for all `x ∈ D`,
`(A_t)_{t≥0}` is continuous and strictly increasing on `[0, τ_D)` `P_x`-almost surely, `X` is continuous `P_x`-almost surely."

The claims, stated and proved (`remark_1_5` is their conjunction):
* (i) `remark_1_5_S00`: (1.15) implies `µ ∈ S₀₀` (`IsS00`, `ParameterizedWalkGMC/S8GMCS00.lean`);
* (ii) `remark_1_5_pcaf`: existence and uniqueness of the strict PCAF of `µ` (`IsRevuzPCAF`; `measurePCAF`);
* (iii) `remark_1_5_quasiEvery`: for admissible `µ` (printed Definition 1.3) every PCAF is a.s. strictly increasing on
  `[0, τ_D)` for quasi-every start (the exceptional set has Brownian 1-capacity `0`);
* (iv) `remark_1_5_markov`: the "hence for every starting point": for every PCAF of any measure, if the exceptional set has
  capacity `0` it is empty (Markov property at positive rational times and absolute continuity, PW2-C1's
  `hasFullSupport_of_brownianCapacity_eq_zero`); `remark_1_5_strictMono`: for admissible `µ`, strict increase from every start;
* (v) `remark_1_5_gmc`: the conditions of Definition 1.3 hold almost surely for `µ_{h,γ}` (§8.2) on every bounded open `D`,
  `d ≥ 2`, `γ < √(2d) − √(2d−2)`;
* (vi) `remark_1_5_timeChange`: for admissible `µ` and every PCAF `A`, from every `x ∈ D`, almost surely `τ_t` is a continuous
  inverse of `A` (`A_{τ_t} = t` for `t ≤ A_{τ_D}`), `X_t = B_{τ_t}` is continuous, `X_t = B_{τ_D}` for `t ≥ A_{τ_D}`, and the
  library's `timeChangedPath` is `X`.
The convention "`P_x` = law of speed-2 Brownian motion from `x`, killed at `τ_D`" is the library's: `startAt x ω = x + ω(2·)`
under the Wiener law (generator `∆`, ruling W8), `pathExitTime D`, and the killing inside `IsRevuzPCAF`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk.Paper

open BouRabeeGwynne HigherDimLQGMetric ParameterizedWalkGMC

variable {d : ℕ}

/-- The starting points from which `A` fails to be almost surely strictly increasing on `[0, τ_D)`. -/
def remark_1_5_strictFailSet (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Set (Euc d) :=
  {x | x ∈ D ∧ ¬ ∀ᵐ ω ∂euclideanWienerLaw d,
    StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)}}

/-! ### (i) `S₀₀` -/

/-- **Remark 1.5 (i)**: the decay condition (1.15) implies `µ ∈ S₀₀` of [FOT11] (finite measure, finite energy integral,
bounded 1-potential), for speed-2 Brownian motion killed outside `D`. -/
theorem remark_1_5_S00 (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {μ : Measure (Euc d)}
    (hμ : μ Dᶜ = 0) (hdec : definition_1_3_decayCondition D μ) : IsS00 D μ := by
  obtain ⟨δ, C, h⟩ := hdec
  exact isS00_of_decayCondition hd hD hDb hμ h

/-! ### (ii) the unique strict PCAF -/

/-- **Remark 1.5 (ii)**: under (1.15) there is a unique strict PCAF associated with `µ` under the Revuz correspondence: one
`A` with `IsRevuzPCAF D µ A` (strict: from every start in `D`), and every other is indistinguishable from it under every
`P_x`, `x ∈ D`. -/
theorem remark_1_5_pcaf (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {μ : Measure (Euc d)}
    (hμ : μ Dᶜ = 0) (hdec : definition_1_3_decayCondition D μ) :
    ∃ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A ∧
      ∀ A' : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A' → ∀ x ∈ D,
        ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A' (startAt x ω) t = A (startAt x ω) t := by
  obtain ⟨δ, C, h⟩ := hdec
  exact ⟨measurePCAF μ D, isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h,
    fun A' hA' x hx => IsRevuzPCAF.ae_eq_measurePCAF hd hD hDb hμ h hA' hx⟩

/-! ### (iii), (iv) strict increase -/

/-- Strict increase on `[0, τ_D)` from every start, for a PCAF with full support. -/
theorem remark_1_5_ae_strictMonoOn (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)} := by
  filter_upwards [hA.ae_path_properties (by omega) hF hD hDb hx] with ω hω s hs t ht hst
  exact hω.2.2.2.1 s t hst (le_of_lt ht)

/-- **Remark 1.5, the "hence for every starting point"** (Markov property at positive rational times and absolute continuity
of the killed transition law): for every PCAF `A` of any measure on a bounded open `D`, if `A` is almost surely strictly
increasing on `[0, τ_D)` for quasi-every start (exceptional set of Brownian 1-capacity `0`), then it is so for every start. -/
theorem remark_1_5_markov {D : Set (Euc d)} (hd : 1 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hcap : brownianCapacity D (remark_1_5_strictFailSet D A) = 0) :
    ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
      StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)} := by
  -- the positivity failures are strict-increase failures
  have hsub : {y | y ∈ D ∧ ¬ ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t → 0 < A (startAt y ω) t} ⊆
      remark_1_5_strictFailSet D A := by
    rintro y ⟨hyD, hy⟩
    refine ⟨hyD, fun hstrict => hy ?_⟩
    filter_upwards [hstrict, hA.pathwise y hyD, ae_startAt_zero y] with ω hω hpath h0 t ht
    obtain ⟨t₀, ht₀, hle⟩ := exists_pos_le_pathExitTime hD (f := startAt y ω) (by rw [h0]; exact hyD)
    set s : ℝ≥0 := min t (t₀ / 2) with hs
    have hs0 : 0 < s := lt_min ht (by positivity)
    have hsτ : (s : ℝ≥0∞) < pathExitTime D (startAt y ω) := by
      refine lt_of_lt_of_le ?_ hle
      rw [ENNReal.coe_lt_coe]
      exact (min_le_right _ _).trans_lt (half_lt_self ht₀)
    have h0τ : ((0 : ℝ≥0) : ℝ≥0∞) < pathExitTime D (startAt y ω) := lt_of_le_of_lt (by simp) hsτ
    have h1 : A (startAt y ω) 0 < A (startAt y ω) s := hω h0τ hsτ hs0
    rw [hpath.1] at h1
    exact h1.trans_le (hpath.2.1 (min_le_left _ _))
  have hcap' : brownianCapacity D {y | y ∈ D ∧ ¬ ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t →
      0 < A (startAt y ω) t} = 0 := le_antisymm (hcap ▸ brownianCapacity_mono hsub) bot_le
  have hF : HasFullSupport D A := hasFullSupport_of_brownianCapacity_eq_zero hD hA hcap'
  intro x hx
  filter_upwards [hA.ae_path_properties hd hF hD hDb hx] with ω hω s hs t ht hst
  exact hω.2.2.2.1 s t hst (le_of_lt ht)

/-- **Remark 1.5, strict increase from every start** for admissible `µ` (printed Definition 1.3) and every PCAF of `µ`. -/
theorem remark_1_5_strictMono (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : definition_1_3 D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
      StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)} := fun _ hx =>
  remark_1_5_ae_strictMonoOn hd hD hDb hA
    (Revised.hasFullSupport_of_isAdmissible hd hD hDb (hμ.isAdmissible hd hD hDb) hA) hx

/-- **Remark 1.5 (iii)**: for admissible `µ` (full quasi-support), every PCAF `A` of `µ` is almost surely strictly
increasing on `[0, τ_D)` for quasi-every starting point: the exceptional starting points have Brownian 1-capacity `0`. -/
theorem remark_1_5_quasiEvery (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : definition_1_3 D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    brownianCapacity D (remark_1_5_strictFailSet D A) = 0 := by
  have hempty : remark_1_5_strictFailSet D A = ∅ := by
    ext x
    simp only [remark_1_5_strictFailSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hx => remark_1_5_strictMono hd hD hDb hμ hA x hx
  rw [hempty, brownianCapacity_empty]

/-! ### (v) GMC -/

/-- **Remark 1.5 (v)**: the conditions of Definition 1.3 (decay condition (1.15) and full quasi-support) hold almost surely
for the γ-GMC `µ_{h,γ}` of §8.2 on every bounded open `D`, in every dimension `d ≥ 2` with `0 < γ < √(2d) − √(2d−2)` (`h` a
whole-space log-correlated Gaussian field with `h_1(0) = 0`). -/
theorem remark_1_5_gmc (hd : 2 ≤ d) {γ : ℝ} (hγ : InGMCRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D → definition_1_3 D (gmcOn γ (h ω) D) :=
  ae_definition_1_3 hd hγ hh

/-! ### (vi) the time change -/

/-- **Remark 1.5 (vi)**: for admissible `µ` and every PCAF `A` of `µ`, from every `x ∈ D`, almost surely: `τ_D < ∞`;
`t ↦ τ_t = inverseTime D A B t` (`= inf{s : A_s > t} ∧ τ_D`) is continuous and finite, and `A_{τ_t} = t` for `t ≤ A_{τ_D}`
(the continuous inverse); `X_t = B_{τ_t}` is continuous; `X_t = B_{τ_D}` for `t ≥ A_{τ_D}` (held at the exit position); and the
library's `timeChangedPath D A B` is `X`. -/
theorem remark_1_5_timeChange (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : definition_1_3 D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
      pathExitTime D (startAt x ω) ≠ ⊤ ∧
      (∀ t, inverseTime D A (startAt x ω) t ≠ ⊤) ∧
      Continuous (fun t => (inverseTime D A (startAt x ω) t).toNNReal) ∧
      (∀ t, t ≤ A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal →
        A (startAt x ω) (inverseTime D A (startAt x ω) t).toNNReal = t) ∧
      Continuous (fun t => startAt x ω (inverseTime D A (startAt x ω) t).toNNReal) ∧
      (∀ t, A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal ≤ t →
        startAt x ω (inverseTime D A (startAt x ω) t).toNNReal =
          startAt x ω (pathExitTime D (startAt x ω)).toNNReal) ∧
      ∀ t, timeChangedPath D A (startAt x ω) t = startAt x ω (inverseTime D A (startAt x ω) t).toNNReal := by
  intro x hx
  have hF : HasFullSupport D A := Revised.hasFullSupport_of_isAdmissible hd hD hDb (hμ.isAdmissible hd hD hDb) hA
  filter_upwards [ae_isClock (by omega) hD hDb hA hF hx] with ω hω
  obtain ⟨hT, hc⟩ := hω
  set f := startAt x ω with hf
  set T := (pathExitTime D f).toNNReal with hTdef
  have hinv : ∀ t, inverseTime D A f t = (clockTime (A f) T t : ℝ≥0∞) := fun t => by
    rw [inverseTime_eq_clockInverse hT, hc.coe_clockTime]
  have hinv' : ∀ t, (inverseTime D A f t).toNNReal = clockTime (A f) T t := fun t => by
    rw [hinv t, ENNReal.toNNReal_coe]
  refine ⟨hT, fun t => by rw [hinv t]; exact ENNReal.coe_ne_top, ?_, fun t ht => ?_, ?_, fun t ht => ?_, fun t => ?_⟩
  · simp_rw [hinv']
    exact hc.continuous_clockTime
  · rw [hinv']
    exact hc.clock_clockTime ht
  · simp_rw [hinv']
    exact f.continuous.comp hc.continuous_clockTime
  · rw [hinv']
    congr 1
    refine le_antisymm (hc.clockTime_le t) ?_
    calc T = clockTime (A f) T (A f T) := (hc.clockTime_clock le_rfl).symm
      _ ≤ clockTime (A f) T t := hc.monotone_clockTime ht
  · rw [timeChangedPath_apply_of_isClock hT hc, hinv']

/-! ### Remark 1.5 -/

/-- **Remark 1.5**. Revised paper, PDF p. 4 (with the paragraph defining the time change, text lines 180–194).
Printed: (1.15) implies `µ ∈ S₀₀` of [FOT11], so there is a unique strict PCAF `A` of `µ` under the Revuz correspondence (for
speed-2 Brownian motion `B` killed at `τ_D`); by full quasi-support `A` is a.s. strictly increasing on `[0, τ_D)` for
quasi-every start, hence for every start; these conditions hold for GMC with `γ < √(2d) − √(2d−2)`; `τ_t = inf{s : A_s > t} ∧ τ_D`
is the continuous inverse of `A`, and `X_t = B_{τ_t}`, held at `B_{τ_D}` after `A_{τ_D}`, is `P_x`-a.s. continuous for `x ∈ D`.
Lean: encoding, the conjunction of its claims in the setting of §1.3 (`d ≥ 2`, `D` bounded open; the Lipschitz domain `U` plays no role
and is left out): (i) (1.15) ⇒ `µ ∈ S₀₀` ([FOT11] class for speed-2 Brownian motion killed outside `D`; encoding of `S₀₀` with
the core `C_c^∞(D)` and the dual form of the bounded 1-potential, `ParameterizedWalkGMC.IsS00`); (ii) existence and uniqueness of
the strict PCAF of `µ` (`IsRevuzPCAF`, indistinguishability from every start); (iii) for admissible `µ` (printed
Definition 1.3) the starting points from which a PCAF fails to be a.s. strictly increasing on `[0, τ_D)` have capacity `0`;
(iv) for every PCAF of any measure, capacity-`0` failure implies strict increase from every start ("hence for every starting
point"), and for admissible `µ` strict increase from every start; (v) a.s. `µ_{h,γ}` satisfies Definition 1.3 on every bounded
open `D`, `γ < √(2d) − √(2d−2)`; (vi) for admissible `µ`, every PCAF and every start, a.s. `τ_t` is the continuous inverse of
`A`, `X_t = B_{τ_t}` is continuous and held at `B_{τ_D}` after `A_{τ_D}`. [FOT11] Theorems 5.1.5, 5.1.6 are not assumed: (ii)
is PW's construction and uniqueness (`measurePCAF`, `IsRevuzPCAF.ae_eq_measurePCAF`), (iii)–(iv) are bridge B1 (PW2-C1) and
the Markov upgrade `hasFullSupport_of_brownianCapacity_eq_zero`, (v) is `lbm_a1`, `lbm_a4` with bridge B2.
Proof: `remark_1_5_S00`, `remark_1_5_pcaf`, `remark_1_5_quasiEvery`, `remark_1_5_markov`, `remark_1_5_strictMono`,
`remark_1_5_gmc`, `remark_1_5_timeChange`. -/
theorem remark_1_5 (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    -- (i)
    (∀ μ : Measure (Euc d), μ Dᶜ = 0 → definition_1_3_decayCondition D μ → IsS00 D μ) ∧
    -- (ii)
    (∀ μ : Measure (Euc d), μ Dᶜ = 0 → definition_1_3_decayCondition D μ →
      ∃ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A ∧
        ∀ A' : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A' → ∀ x ∈ D,
          ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A' (startAt x ω) t = A (startAt x ω) t) ∧
    -- (iii)
    (∀ μ : Measure (Euc d), definition_1_3 D μ → ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A →
      brownianCapacity D (remark_1_5_strictFailSet D A) = 0) ∧
    -- (iv)
    (∀ (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0), IsRevuzPCAF D μ A →
      brownianCapacity D (remark_1_5_strictFailSet D A) = 0 → ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
        StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)}) ∧
    (∀ μ : Measure (Euc d), definition_1_3 D μ → ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A →
      ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
        StrictMonoOn (A (startAt x ω)) {t : ℝ≥0 | (t : ℝ≥0∞) < pathExitTime D (startAt x ω)}) ∧
    -- (v)
    (∀ γ : ℝ, InGMCRange d γ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, definition_1_3 D (gmcOn γ (h ω) D)) ∧
    -- (vi)
    (∀ μ : Measure (Euc d), definition_1_3 D μ → ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A →
      ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
        pathExitTime D (startAt x ω) ≠ ⊤ ∧
        (∀ t, inverseTime D A (startAt x ω) t ≠ ⊤) ∧
        Continuous (fun t => (inverseTime D A (startAt x ω) t).toNNReal) ∧
        (∀ t, t ≤ A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal →
          A (startAt x ω) (inverseTime D A (startAt x ω) t).toNNReal = t) ∧
        Continuous (fun t => startAt x ω (inverseTime D A (startAt x ω) t).toNNReal) ∧
        (∀ t, A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal ≤ t →
          startAt x ω (inverseTime D A (startAt x ω) t).toNNReal =
            startAt x ω (pathExitTime D (startAt x ω)).toNNReal) ∧
        ∀ t, timeChangedPath D A (startAt x ω) t = startAt x ω (inverseTime D A (startAt x ω) t).toNNReal) :=
  ⟨fun _ hμ hdec => remark_1_5_S00 hd hD hDb hμ hdec,
    fun _ hμ hdec => remark_1_5_pcaf hd hD hDb hμ hdec,
    fun _ hμ _ hA => remark_1_5_quasiEvery hd hD hDb hμ hA,
    fun _ _ hA hcap => remark_1_5_markov (by omega) hD hDb hA hcap,
    fun _ hμ _ hA => remark_1_5_strictMono hd hD hDb hμ hA,
    fun _ hγ _ _ _ _ _ hh => by
      filter_upwards [remark_1_5_gmc hd hγ hh] with ω hω
      exact hω D hD hDb,
    fun _ hμ _ hA => remark_1_5_timeChange hd hD hDb hμ hA⟩

end ParameterizedWalk.Paper
