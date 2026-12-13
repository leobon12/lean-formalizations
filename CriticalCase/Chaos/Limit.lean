import CriticalCase.Chaos.KilledPlug
import CriticalCase.Chaos.Vague
import CriticalCase.Chaos.Barrier
import MinkowskiContent.Chaos.Approx

/-!
# Theorem 10.2 at `δ = 0`: the critical derivative measure (packet CH-EX, plan `planning/PACKETS-MK.md`)

Source: MK (`source/minkowski-content-2026-11-24.pdf`) Theorem 10.2 (statement l. 1422–1437, `δ = 0` proof
l. 1471–1490); blueprint `blueprint/CHAOS.md` §4.8. Graph nodes (`planning/graph/MK/DEPGRAPH.md`): `MK:thm10.2` and its
steps `#additive-martingale`, `#additive-vanishes`, `#derivative-limit`, `#killed-heights-agree`, `#local-finiteness`,
`#monotone-limit-MX`, `#null-sets`, `#positivity`, `#restriction-identity`, `#survival-bound`.

Early start (plan rule D-6, orchestrator decision CR16): the predecessors CH-NU (`exists_barrierLimit`,
`CriticalCase/Chaos/KilledPlug.lean`) and P-CT (`CriticalCase/Prob/ContMart.lean`) have landed and are imported; the only
predecessor that is not proved yet is BAR, whose plan headline `prob_barrier_compl_le` enters every theorem below that
needs the barrier as the binder `hBAR` (copied verbatim from the plan, the section variable `d` bound). The unconditional
headline `exists_critMeasure` is **not** stated here; the plug-in is one line once BAR lands.

* **Part A (pathwise, no probability).** For a field path `F` with `F t` continuous, integer barrier levels on every ball,
  barrier limits `ν n` at the levels `n + 1` and the vanishing of the killed additive masses along a subsequence:
  `isVagueNull_of_bar` (`A_t → 0`) and `isCritLimit_vagueLim_of_bar` (`D_t → M` with `M` the vague limit of the positive
  parts `D⁺_k`); the identities `critDens = barDens^a − a·addDens`, `addDens = barDens^{a+1} − barDens^a` on the barrier.
* **Part B (the survival bound).** `lintegral_killedAddDens_eq` (`E[1{t < τ_a} e^{βX_t − dt}] = P_a(τ > t)`, the
  tilted height is a driftless Brownian motion: F4 of MinkowskiContent + K2 (a)), `lintegral_killedDens_le`
  (`P_a(τ > t) ≤ min(1, 2a/√t)`), `ae_liminf_killedAdd_eq_zero` (Fatou).
* **Part C (the headline, conditional on BAR).** `exists_critMeasure_of`.
* **Part D (the node contracts).** Every almost-sure statement is for an arbitrary family `M` with
  `hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)` and arbitrary almost-sure barrier limits.
  - D.1–D.2 (deterministic): `IsBarrierLimit.mono`, `measure_le_of_integral_le`, `restrict_ball_eq_of_bar`,
    `le_of_bar`, `tendsto_measure_of_bar`, `exists_bar_measure_eq_of_isCompact`, `setIntegral_barDens_sub_of_bar`.
  - D.3 (unconditional): `ae_tendsto_integral_mul_barDens` (Lemma 10.1 at a fixed Borel test),
    `ae_integral_eq_harmLim_of_isBarrierLimit`, `ae_killedHeights_agree` (`#killed-heights-agree`).
  - D.4 (conditional on BAR): `ae_isVagueNull_of` (`#additive-vanishes`), `ae_barrierLimit_le_of`,
    `ae_monotone_limit_of` (`#monotone-limit-MX`), `ae_localFinite_of` (`#local-finiteness`),
    `ae_restrict_eq_of_mem_barrier_of` and `ae_integral_eq_harmLim_of_mem_barrier_of` (`#restriction-identity`),
    `ae_integral_eq_of_mem_barrier_of` (`eq105`), `ae_measure_null_of` (`#null-sets`, `null`),
    `prob_pos_lintegral_of` (`#positivity`, `pos`), `ae_vague_of_isCritLimit` (`vague`),
    `ae_existsUnique_isCritLimit_of` (`#derivative-limit`).
  - D.5 (unconditional): `additive_martingale` (`#additive-martingale`), `lintegral_killedAddDens_le`
    (`#survival-bound`).
  - D.6: `thm10_2_of` (`MK:thm10.2`, conditional on BAR).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open LBMHigherDim (vagueLim)
open GMCTilings (cutoffBall vagueFam)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-! ## Part A: pathwise statements -/

section Pathwise

variable {β : ℝ} {F : ℝ → Rd d → ℝ}

open Classical in
/-- `1{t < τ_a(x)} e^{βF_t(x) − dt}`: the density of the killed additive measure `1{t < τ_a} A_t(dx)` (MK l. 1471). -/
def killedAddDens (d : ℕ) (β a : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) (x : Rd d) : ℝ :=
  if ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x then addDens d β F t x else 0

theorem killedAddDens_nonneg (a t : ℝ) (x : Rd d) : 0 ≤ killedAddDens d β a F t x := by
  unfold killedAddDens; split_ifs
  · exact (addDens_pos t x).le
  · exact le_rfl

theorem killedAddDens_le_addDens (a t : ℝ) (x : Rd d) : killedAddDens d β a F t x ≤ addDens d β F t x := by
  unfold killedAddDens; split_ifs
  · exact le_rfl
  · exact (addDens_pos t x).le

theorem alive_of_bar {a : ℝ} {K : Set (Rd d)} (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) {x : Rd d}
    (hx : x ∈ K) (t : ℝ) : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x := fun s hs => hb x hx s hs.1

theorem bar_mono {a b : ℝ} (hab : a ≤ b) {K : Set (Rd d)} (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) :
    ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < b + β * t - F t x := fun x hx t ht => by linarith [hb x hx t ht]

/-- On the barrier, a test supported in `K` sees `barDens^a = critDens + a·addDens`. -/
theorem mul_barDens_eq_of_bar {a : ℝ} {K : Set (Rd d)} (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x)
    {φ : Rd d → ℝ} (hφK : ∀ x ∉ K, φ x = 0) (t : ℝ) (x : Rd d) :
    φ x * barDens d β a F t x = φ x * critDens d β F t x + a * (φ x * addDens d β F t x) := by
  by_cases hx : x ∈ K
  · rw [barDens_eq_critDens_add (alive_of_bar hb hx t)]; ring
  · simp [hφK x hx]

/-- On the barrier, a test supported in `K` sees `addDens = barDens^{a+1} − barDens^a` (MK l. 1478–1480). -/
theorem mul_addDens_eq_of_bar {a : ℝ} {K : Set (Rd d)} (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x)
    {φ : Rd d → ℝ} (hφK : ∀ x ∉ K, φ x = 0) (t : ℝ) (x : Rd d) :
    φ x * addDens d β F t x = φ x * barDens d β (a + 1) F t x - φ x * barDens d β a F t x := by
  by_cases hx : x ∈ K
  · rw [addDens_eq_barDens_sub (alive_of_bar hb hx t)]; ring
  · simp [hφK x hx]

/-- On the barrier the killed and unkilled additive densities agree on `K` (MK l. 1477). -/
theorem killedAddDens_eq_of_bar {a : ℝ} {K : Set (Rd d)} (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x)
    {x : Rd d} (hx : x ∈ K) (t : ℝ) : killedAddDens d β a F t x = addDens d β F t x := by
  unfold killedAddDens
  exact ite_eq_left_of_eq_true _ _ (eq_true (alive_of_bar hb hx t))

/-- The negative part of the derivative density is at most `a·addDens` where the height stays positive. -/
theorem negPart_critDens_le {a : ℝ} (ha : 0 ≤ a) {t : ℝ} {x : Rd d} (h : 0 < a + β * t - F t x) :
    max (-critDens d β F t x) 0 ≤ a * addDens d β F t x := by
  have hA := addDens_pos (β := β) (F := F) t x
  refine max_le ?_ (mul_nonneg ha hA.le)
  have e : critDens d β F t x = (β * t - F t x) * addDens d β F t x := by unfold critDens addDens; ring
  rw [e]
  have : -(β * t - F t x) ≤ a := by linarith
  nlinarith

theorem integrable_mul_critDens (hF : ∀ t, Continuous (F t)) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (t : ℝ) : Integrable fun x => φ x * critDens d β F t x :=
  integrable_cc_mul hφ hφc (continuous_critDens (hF t))

theorem integrable_mul_addDens (hF : ∀ t, Continuous (F t)) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (t : ℝ) : Integrable fun x => φ x * addDens d β F t x :=
  integrable_cc_mul hφ hφc (continuous_addDens (hF t))

/-- `∫ φ barDens^a_t = ∫ φ critDens_t + a ∫ φ addDens_t` for tests supported under the barrier. -/
theorem integral_mul_barDens_eq_of_bar (hF : ∀ t, Continuous (F t)) {a : ℝ} {K : Set (Rd d)}
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφK : ∀ x ∉ K, φ x = 0) (t : ℝ) :
    ∫ x, φ x * barDens d β a F t x = (∫ x, φ x * critDens d β F t x) + a * ∫ x, φ x * addDens d β F t x := by
  simp_rw [mul_barDens_eq_of_bar hb hφK t]
  rw [integral_add (integrable_mul_critDens hF hφ hφc t) ((integrable_mul_addDens hF hφ hφc t).const_mul a),
    integral_const_mul]

/-- **Derivative limit under one barrier** (MK l. 1485–1487): if `K ⊇ supp φ` lies under the barrier at level `a`,
`ν^a_t → ν` and `A_t → 0`, then `∫ φ D_t → ∫ φ dν`. -/
theorem tendsto_integral_mul_critDens_of_bar (hF : ∀ t, Continuous (F t)) {a : ℝ} {K : Set (Rd d)}
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) {ν : Measure (Rd d)} (hν : IsBarrierLimit d β a F ν)
    (hN : IsVagueNull d β F) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφK : ∀ x ∉ K, φ x = 0) :
    Tendsto (fun t => ∫ x, φ x * critDens d β F t x) atTop (𝓝 (∫ x, φ x ∂ν)) := by
  have h := (hν.2 φ hφ hφc).sub ((hN φ hφ hφc).const_mul a)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun t => ?_
  rw [integral_mul_barDens_eq_of_bar hF hb hφ hφc hφK t]; ring

/-- `tendsto_integral_mul_critDens_of_bar` with the limit of `∫ φ barDens^a_t` given directly (e.g. by Lemma 10.1). -/
theorem tendsto_integral_mul_critDens_of_bar' (hF : ∀ t, Continuous (F t)) {a : ℝ} {K : Set (Rd d)}
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) (hN : IsVagueNull d β F) {φ : Rd d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφK : ∀ x ∉ K, φ x = 0) {L : ℝ}
    (hL : Tendsto (fun t => ∫ x, φ x * barDens d β a F t x) atTop (𝓝 L)) :
    Tendsto (fun t => ∫ x, φ x * critDens d β F t x) atTop (𝓝 L) := by
  have h := hL.sub ((hN φ hφ hφc).const_mul a)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun t => ?_
  rw [integral_mul_barDens_eq_of_bar hF hb hφ hφc hφK t]; ring

/-- Under one barrier the negative parts of the derivative densities vanish vaguely. -/
theorem tendsto_integral_mul_negPart_of_bar (hF : ∀ t, Continuous (F t)) {a : ℝ} (ha : 0 ≤ a) {K : Set (Rd d)}
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) (hN : IsVagueNull d β F) {φ : Rd d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφK : ∀ x ∉ K, φ x = 0) :
    Tendsto (fun t => ∫ x, φ x * max (-critDens d β F t x) 0) atTop (𝓝 0) := by
  have hN' := (hN (fun x => |φ x|) hφ.abs (hφc.comp_left (g := abs) abs_zero)).const_mul a
  rw [mul_zero] at hN'
  refine squeeze_zero_norm' ?_ hN'
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi : Integrable fun x => a * (|φ x| * addDens d β F t x) :=
    (integrable_mul_addDens hF hφ.abs (hφc.comp_left (g := abs) abs_zero) t).const_mul a
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (-critDens d β F t x) 0)]
  by_cases hx : x ∈ K
  · calc |φ x| * max (-critDens d β F t x) 0 ≤ |φ x| * (a * addDens d β F t x) :=
          mul_le_mul_of_nonneg_left (negPart_critDens_le ha (hb x hx t ht)) (abs_nonneg _)
      _ = a * (|φ x| * addDens d β F t x) := by ring
  · simp [hφK x hx]

/-- A compactly supported function vanishes outside some closed ball `closedBall 0 j`, `j ∈ ℕ`. -/
theorem exists_nat_forall_notMem_closedBall {φ : Rd d → ℝ} (hφc : HasCompactSupport φ) :
    ∃ j : ℕ, ∀ x ∉ closedBall (0 : Rd d) j, φ x = 0 := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨j, hj⟩ := exists_nat_ge R
  refine ⟨j, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx ?_⟩
  exact closedBall_subset_closedBall hj (hR h)

/-- **`A_t → 0` (pathwise)** (node `MK:thm10.2#additive-vanishes`, MK l. 1477–1478; route CHAOS S3). Hypotheses:
every ball `closedBall 0 j` lies under an integer barrier, `ν n` is the barrier limit at level `n + 1`, and along the
integers the killed additive masses of the balls have `liminf = 0`. -/
theorem isVagueNull_of_bar (hF : ∀ t, Continuous (F t)) (ν : ℕ → Measure (Rd d))
    (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    (hsurv : ∀ j n : ℕ, liminf (fun k : ℕ => ∫⁻ x in closedBall (0 : Rd d) j,
      ENNReal.ofReal (killedAddDens d β ((n : ℝ) + 1) F k x)) atTop = 0) :
    IsVagueNull d β F := by
  -- Step 1: the cutoffs
  have hcut : ∀ j : ℕ, Tendsto (fun t => ∫ x, cutoffBall d j x * addDens d β F t x) atTop (𝓝 0) := by
    intro j
    obtain ⟨n, hn⟩ := hbar (j + 1)
    set χ := cutoffBall d j with hχdef
    have hχ : Continuous χ := GMCTilings.continuous_cutoffBall j
    have hχc : HasCompactSupport χ := GMCTilings.hasCompactSupport_cutoffBall j
    have hχK : ∀ x ∉ closedBall (0 : Rd d) ((j + 1 : ℕ) : ℝ), χ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (by
        have := GMCTilings.tsupport_cutoffBall (d := d) j h
        push_cast; exact ball_subset_closedBall this)
    have hn' : ∀ x ∈ closedBall (0 : Rd d) ((j + 1 : ℕ) : ℝ), ∀ t : ℝ, 0 ≤ t →
        0 < (((n + 1 : ℕ) : ℝ) + 1) + β * t - F t x := bar_mono (by push_cast; linarith) hn
    have hlim := (hν (n + 1) |>.2 χ hχ hχc).sub (hν n |>.2 χ hχ hχc)
    have he : ∀ t, ∫ x, χ x * addDens d β F t x =
        (∫ x, χ x * barDens d β (((n + 1 : ℕ) : ℝ) + 1) F t x) - ∫ x, χ x * barDens d β ((n : ℝ) + 1) F t x := by
      intro t
      rw [integral_mul_barDens_eq_of_bar hF hn' hχ hχc hχK t, integral_mul_barDens_eq_of_bar hF hn hχ hχc hχK t]
      push_cast; ring
    set L := (∫ x, χ x ∂(ν (n + 1))) - ∫ x, χ x ∂(ν n) with hL
    have hT : Tendsto (fun t => ∫ x, χ x * addDens d β F t x) atTop (𝓝 L) := hlim.congr fun t => (he t).symm
    have hnn : ∀ t, 0 ≤ ∫ x, χ x * addDens d β F t x := fun t =>
      integral_nonneg fun x => mul_nonneg (GMCTilings.cutoffBall_nonneg j x) (addDens_pos t x).le
    have hL0 : 0 ≤ L := ge_of_tendsto' hT hnn
    have hLle : ENNReal.ofReal L ≤ 0 := by
      have hTn : Tendsto (fun k : ℕ => ENNReal.ofReal (∫ x, χ x * addDens d β F k x)) atTop
          (𝓝 (ENNReal.ofReal L)) := ENNReal.tendsto_ofReal (hT.comp tendsto_natCast_atTop_atTop)
      rw [← hsurv (j + 1) n, ← hTn.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_addDens hF hχ hχc k)
        (Eventually.of_forall fun x => mul_nonneg (GMCTilings.cutoffBall_nonneg j x) (addDens_pos _ x).le),
        ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Rd d) ((j + 1 : ℕ) : ℝ)
      · rw [indicator_of_mem hx, killedAddDens_eq_of_bar hn hx]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (addDens_pos _ x).le (GMCTilings.cutoffBall_le_one j x))
      · rw [indicator_of_notMem hx, hχK x hx, zero_mul, ENNReal.ofReal_zero]
    have hL' : L = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hLle)) hL0
    rwa [hL'] at hT
  -- Step 2: domination by the cutoffs
  intro φ hφ hφc
  obtain ⟨j, hj⟩ := exists_nat_forall_notMem_closedBall hφc
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have h := (hcut j).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun t => ?_) h
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_mul_addDens hF (GMCTilings.continuous_cutoffBall j)
    (GMCTilings.hasCompactSupport_cutoffBall j) t).const_mul C) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (addDens_pos t x).le]
  by_cases hx : x ∈ closedBall (0 : Rd d) j
  · rw [GMCTilings.cutoffBall_eq_one hx]
    nlinarith [hC x, (addDens_pos (β := β) (F := F) t x).le]
  · rw [hj x hx, norm_zero, zero_mul]
    exact mul_nonneg ((norm_nonneg _).trans (hC x))
      (mul_nonneg (GMCTilings.cutoffBall_nonneg j x) (addDens_pos t x).le)

/-- The positive part of the derivative density, `(βt − F_t)⁺ e^{βF_t − dt}`. -/
theorem continuous_max_critDens (hF : ∀ t, Continuous (F t)) (t : ℝ) :
    Continuous fun x => max (critDens d β F t x) 0 :=
  (continuous_critDens (hF t)).max continuous_const

/-- **The derivative limit (pathwise)** (node `MK:thm10.2#derivative-limit`, MK l. 1484–1487): under the hypotheses
of `isVagueNull_of_bar` (with `A_t → 0` given), `D_t = (βt − F_t) e^{βF_t − dt} dx` converges vaguely (real `t`) to
LBMHigherDim's vague limit of the positive parts `D⁺_k`, `k ∈ ℕ`. -/
theorem isCritLimit_vagueLim_of_bar (hF : ∀ t, Continuous (F t)) (ν : ℕ → Measure (Rd d))
    (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    (hN : IsVagueNull d β F) :
    IsCritLimit d β F (vagueLim fun k : ℕ => volume.withDensity fun x => ENNReal.ofReal (max (critDens d β F k x) 0)) := by
  have hneg : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, φ x * max (-critDens d β F t x) 0) atTop (𝓝 0) := by
    intro φ hφ hφc
    obtain ⟨j, hj⟩ := exists_nat_forall_notMem_closedBall hφc
    obtain ⟨n, hn⟩ := hbar j
    exact tendsto_integral_mul_negPart_of_bar hF (by positivity) hn hN hφ hφc hj
  have hcrit : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∃ L, Tendsto (fun t => ∫ x, φ x * critDens d β F t x) atTop (𝓝 L) := by
    intro φ hφ hφc
    obtain ⟨j, hj⟩ := exists_nat_forall_notMem_closedBall hφc
    obtain ⟨n, hn⟩ := hbar j
    exact ⟨_, tendsto_integral_mul_critDens_of_bar hF hn (hν n) hN hφ hφc hj⟩
  have hsplit : ∀ (φ : Rd d → ℝ), Continuous φ → HasCompactSupport φ → ∀ t,
      ∫ x, φ x * max (critDens d β F t x) 0 =
        (∫ x, φ x * critDens d β F t x) + ∫ x, φ x * max (-critDens d β F t x) 0 := by
    intro φ hφ hφc t
    rw [← integral_add (integrable_mul_critDens hF hφ hφc t)
      (integrable_cc_mul (g := fun x => max (-critDens d β F t x) 0) hφ hφc
        ((continuous_critDens (hF t)).neg.max continuous_const))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_add]
    congr 1
    rcases le_total 0 (critDens d β F t x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hplus : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∃ L, Tendsto (fun t => ∫ x, φ x * max (critDens d β F t x) 0) atTop (𝓝 L) := by
    intro φ hφ hφc
    obtain ⟨L, hL⟩ := hcrit φ hφ hφc
    have h := hL.add (hneg φ hφ hφc)
    rw [add_zero] at h
    exact ⟨L, h.congr fun t => (hsplit φ hφ hφc t).symm⟩
  have hV := isVagueLimAt_vagueLim (ρ := fun t x => max (critDens d β F t x) 0)
    (fun t _ x => le_max_right _ _) (fun t _ => (continuous_max_critDens hF t).measurable)
    (fun t _ => IsLocallyFiniteMeasure.withDensity_ofReal (continuous_max_critDens hF t))
    (fun n => hplus _ (GMCTilings.continuous_cutoffBall n) (GMCTilings.hasCompactSupport_cutoffBall n))
    (fun n k => hplus _ (GMCTilings.continuous_vagueFam n k) (GMCTilings.hasCompactSupport_vagueFam n k))
  refine ⟨hV.1, fun φ hφ hφc => ?_⟩
  have h := (hV.2 φ hφ hφc).sub (hneg φ hφ hφc)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  simp only
  rw [hsplit φ hφ hφc t]; ring

end Pathwise

/-! ## Part B: the survival bound (node `MK:thm10.2#survival-bound`) -/

section Survival

open MinkowskiContent.Filtration
open MinkowskiContent.Killed (killedDens heatDens killedDriftDens)

/-- **Driftless survival bound** (`ext:bm-reflection` at `δ = 0`): `P_a(τ > t) = ∫_0^∞ p⁺_t(a, z) dz ≤ 2a/√t`
(`t > 0`, `a ≥ 0`). Split at `R = √t`: `p⁺_t(a, z) ≤ (2πt)^{-1/2} 2aR/t` for `z ≤ R`, and `∫_R^∞ p⁺ ≤ R⁻¹ ∫ z p⁺ = a/R`. -/
theorem lintegral_killedDens_le {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z) ≤ ENNReal.ofReal (2 * a / √t) := by
  set R := √t with hRdef
  have hR0 : 0 < R := Real.sqrt_pos.2 ht
  have hRR : R * R = t := Real.mul_self_sqrt ht.le
  set c : ℝ := (√(2 * Real.pi * t))⁻¹ * (2 * a * R / t) with hcdef
  have hpt : ∀ z ∈ Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z) ≤
      (Iic R).indicator (fun _ => ENNReal.ofReal c) z + ENNReal.ofReal (z * killedDens t a z / R) := by
    intro z hz
    have hz0 : 0 ≤ z := le_of_lt hz
    have hk0 : 0 ≤ killedDens t a z := MinkowskiContent.Killed.killedDens_nonneg t ha hz0
    by_cases hzR : z ≤ R
    · rw [indicator_of_mem (show z ∈ Iic R from hzR)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      refine (CriticalCase.MK.Filtration.killedDens_le_mul ht ha hz0).trans ?_
      rw [hcdef]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
      exact div_le_div_of_nonneg_right (by nlinarith) ht.le
    · rw [indicator_of_notMem (show z ∉ Iic R from hzR), zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hR0]
      push Not at hzR
      nlinarith
  have hint : IntegrableOn (fun z => z * killedDens t a z / R) (Ioi 0) :=
    (CriticalCase.MK.Filtration.integrableOn_mul_killedDens ht a).div_const R
  calc ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z)
      ≤ ∫⁻ z in Ioi (0 : ℝ), ((Iic R).indicator (fun _ => ENNReal.ofReal c) z +
          ENNReal.ofReal (z * killedDens t a z / R)) := setLIntegral_mono' measurableSet_Ioi hpt
    _ = (∫⁻ z in Ioi (0 : ℝ), (Iic R).indicator (fun _ => ENNReal.ofReal c) z) +
          ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * killedDens t a z / R) :=
        lintegral_add_left (measurable_const.indicator measurableSet_Iic) _
    _ = ENNReal.ofReal c * ENNReal.ofReal R + ENNReal.ofReal (a / R) := by
        rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
          Iic_inter_Ioi, Real.volume_Ioc, sub_zero,
          ← ofReal_integral_eq_lintegral_ofReal hint (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact div_nonneg (mul_nonneg (le_of_lt hz)
              (MinkowskiContent.Killed.killedDens_nonneg t ha (le_of_lt hz))) hR0.le),
          integral_div, CriticalCase.MK.Filtration.integral_mul_killedDens ht a]
    _ ≤ ENNReal.ofReal (2 * a / √t) := by
        have hc0 : 0 ≤ c := by rw [hcdef]; positivity
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (mul_nonneg hc0 hR0.le) (div_nonneg ha hR0.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2R : 2 * R ≤ √(2 * Real.pi * t) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          nlinarith [Real.pi_gt_three]
        have hinv : (√(2 * Real.pi * t))⁻¹ ≤ (2 * R)⁻¹ := inv_anti₀ (by positivity) h2R
        have hcR : c * R = (√(2 * Real.pi * t))⁻¹ * (2 * a) := by
          rw [hcdef]; field_simp; rw [← hRR]; ring
        rw [hcR, ← hRdef]
        have : (√(2 * Real.pi * t))⁻¹ * (2 * a) ≤ (2 * R)⁻¹ * (2 * a) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        calc (√(2 * Real.pi * t))⁻¹ * (2 * a) + a / R ≤ (2 * R)⁻¹ * (2 * a) + a / R := by linarith
          _ = 2 * a / R := by field_simp; ring

/-- `P_a(τ > t) ≤ 1`. -/
theorem lintegral_killedDens_le_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z) ≤ 1 := by
  calc ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z)
      ≤ ∫⁻ z, ENNReal.ofReal (heatDens t (z - a)) :=
        (setLIntegral_le_lintegral _ _).trans
          (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (MinkowskiContent.Killed.killedDens_le_heatDens t a z))
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (MinkowskiContent.Killed.integrable_heatDens_sub ht a)
          (ae_of_all _ fun z => MinkowskiContent.Killed.heatDens_nonneg _ _),
          MinkowskiContent.Killed.integral_heatDens_sub ht a, ENNReal.ofReal_one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

/-- `1{t < τ_a(x)} e^{βX_t(x) − dt} = e^{βa} V^t_x[e^{−β·}]` (MinkowskiContent's `stepVar` with `f(y) = e^{−βy}`). -/
theorem killedAddDens_eq_stepVar (hβd : β ^ 2 = 2 * d) (a t : ℝ) (x : Rd d) (ω : Ω) :
    killedAddDens d β a (bandPathFun P W ω) t x =
      Real.exp (β * a) * stepVar P W β a t (fun y => Real.exp (-(β * y))) x ω := by
  unfold killedAddDens stepVar
  by_cases h : ω ∈ alive P W β a t x
  · have h' : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - bandPathFun P W ω s x := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), indicator_of_mem h, addDens, height,
      show Real.exp (β * a) * (Real.exp (d * t) *
          Real.exp (-(β * (a + β * t - ConformalDimension.Chaos.bandField P W t x ω)))) =
        Real.exp (β * a + (d * t + -(β * (a + β * t - ConformalDimension.Chaos.bandField P W t x ω)))) by
        rw [Real.exp_add, Real.exp_add]]
    congr 1
    simp only [bandPathFun]
    linear_combination t * hβd
  · have h' : ¬ ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - bandPathFun P W ω s x := h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), indicator_of_notMem h, mul_zero]

theorem measurable_killedAddDens_uncurry (hβd : β ^ 2 = 2 * d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun p : Ω × Rd d => killedAddDens d β a (bandPathFun P W p.1) t p.2 := by
  have h := (measurable_stepVar_uncurry (P := P) (W := W) β a ht (f := fun y => Real.exp (-(β * y)))
    (by fun_prop)).comp measurable_swap
  simp_rw [killedAddDens_eq_stepVar hβd]
  exact measurable_const.mul h

/-- **Survival in the mean** (node `MK:thm10.2#survival-bound`, MK l. 1471–1474): under the tilt the height is a
driftless Brownian motion, so `E[1{t < τ_a(x)} e^{βX_t(x) − dt}] = P_a(τ > t) = ∫_0^∞ p⁺_t(a, z) dz`
(`a > 0`, `t > 0`, every `x`). -/
theorem lintegral_killedAddDens_eq (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (x : Rd d) :
    ∫⁻ ω, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x) ∂P =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens t a z) := by
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(β * y))) with hfdef
  have hfm : Measurable f := by rw [hfdef]; fun_prop
  have e : ∀ ω, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x) =
      ENNReal.ofReal (Real.exp (β * a)) * (alive P W β a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W β a t x ω)) ω := by
    intro ω
    rw [killedAddDens_eq_stepVar hβd, ENNReal.ofReal_mul (Real.exp_pos _).le, stepVar]
    congr 1
    by_cases h : ω ∈ alive P W β a t x
    · rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_alive_eq hW β ha ht.le x hfm,
    killedOp_eq_lintegral_kernel d β a ht hfm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hk0 : 0 ≤ killedDens t a z := MinkowskiContent.Killed.killedDens_nonneg t ha.le (le_of_lt hz)
  simp only [hfdef]
  rw [CriticalCase.MK.Filtration.exp_mul_killedDriftDens_crit hβd, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have : Real.exp (β * a) * (Real.exp (-(β * z)) * (Real.exp (β * (z - a)))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  linear_combination killedDens t a z * this

theorem tendsto_ofReal_two_mul_div_sqrt (a : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (2 * a / √(k : ℝ))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Fatou on the survival bound** (MK l. 1477): for `a > 0` and a Borel `B` of finite measure, almost surely the
killed additive masses `∫_B 1{k < τ_a} A_k(dx)` have `liminf_{k → ∞} = 0`. -/
theorem ae_liminf_killedAdd_eq_zero (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {B : Set (Rd d)} (hBf : volume B ≠ ⊤) :
    ∀ᵐ ω ∂P, liminf (fun k : ℕ => ∫⁻ x in B,
      ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) k x)) atTop = 0 := by
  have := hW.isProbabilityMeasure
  set G : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ x in B, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) k x)
    with hGdef
  have hm : ∀ k : ℕ, Measurable fun p : Ω × Rd d =>
      ENNReal.ofReal (killedAddDens d β a (bandPathFun P W p.1) k p.2) := fun k =>
    (measurable_killedAddDens_uncurry hβd a (Nat.cast_nonneg k)).ennreal_ofReal
  have hGm : ∀ k, Measurable (G k) := fun k => (hm k).lintegral_prod_right'
  have hE : ∀ k : ℕ, 1 ≤ k → ∫⁻ ω, G k ω ∂P ≤ volume B * ENNReal.ofReal (2 * a / √(k : ℝ)) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hGdef]
    dsimp only
    rw [lintegral_lintegral_swap (hm k).aemeasurable]
    calc ∫⁻ x in B, ∫⁻ ω, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) k x) ∂P
        = ∫⁻ x in B, ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (killedDens k a z) :=
          lintegral_congr fun x => lintegral_killedAddDens_eq hW hβd ha hk0 x
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (2 * a / √(k : ℝ)) :=
          lintegral_mono fun x => lintegral_killedDens_le hk0 ha.le
      _ = volume B * ENNReal.ofReal (2 * a / √(k : ℝ)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hlim : Tendsto (fun k : ℕ => volume B * ENNReal.ofReal (2 * a / √(k : ℝ))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_ofReal_two_mul_div_sqrt a) (Or.inr hBf)
    rwa [mul_zero] at this
  have hF : ∫⁻ ω, liminf (fun k => G k ω) atTop ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ ω, liminf (fun k => G k ω) atTop ∂P ≤ liminf (fun k => ∫⁻ ω, G k ω ∂P) atTop :=
          lintegral_liminf_le hGm
      _ ≤ liminf (fun k : ℕ => volume B * ENNReal.ofReal (2 * a / √(k : ℝ))) atTop :=
          liminf_le_liminf (Filter.eventually_atTop.2 ⟨1, hE⟩)
      _ = 0 := hlim.liminf_eq
  have h0 := (lintegral_eq_zero_iff (Measurable.liminf hGm)).1 hF
  filter_upwards [h0] with ω hω
  exact hω

end Survival

/-! ## Part C: the headline, conditional on BAR (plan rule D-6) -/

section Headline

/-- Joint measurability of `(ω, x) ↦ X_t(x)`. -/
theorem measurable_bandPathFun_uncurry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) :
    Measurable fun p : Ω × Rd d => bandPathFun P W p.1 t p.2 := by
  have h : Measurable (Function.uncurry fun (x : Rd d) (ω : Ω) => ConformalDimension.Chaos.bandField P W t x ω) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))
      fun x => MinkowskiContent.Field.measurable_bandField t x
  exact h.comp measurable_swap

theorem measurable_max_critDens_uncurry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (β t : ℝ) : Measurable fun p : Ω × Rd d => max (critDens d β (bandPathFun P W p.1) t p.2) 0 := by
  have hX := measurable_bandPathFun_uncurry P W t
  unfold critDens
  exact ((measurable_const.sub hX).mul (Real.measurable_exp.comp ((measurable_const.mul hX).sub
    measurable_const))).max measurable_const

/-- `ω ↦ ∫ f dD⁺_t(ω)` is measurable (`D⁺_t(dx) = (βt − X_t(x))⁺ e^{βX_t(x) − dt} dx`). -/
theorem measurable_integral_critPlus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (β t : ℝ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun ω => ∫ y, f y ∂(volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d β (bandPathFun P W ω) t x) 0)) := by
  have hc := measurable_max_critDens_uncurry P W β t
  have e : ∀ ω, ∫ y, f y ∂(volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d β (bandPathFun P W ω) t x) 0)) =
        ∫ y, max (critDens d β (bandPathFun P W ω) t y) 0 * f y := by
    intro ω
    have hm : Measurable fun x => max (critDens d β (bandPathFun P W ω) t x) 0 :=
      hc.comp measurable_prodMk_left
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  simp_rw [e]
  exact ((hc.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Rd d)))).measurable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

set_option linter.unusedVariables false in
/-- **(10.4) on every ball, at integer levels, plus Fatou on the survival bound** (conditional on BAR): almost surely
every `closedBall 0 j` lies under the barrier at some level `n + 1`, `n ∈ ℕ`, and the killed additive masses of every
ball at every level `n + 1` have `liminf = 0` along the integers. -/
theorem ae_bar_and_liminf_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t →
        0 < ((n : ℝ) + 1) + β * t - bandPathFun P W ω t x) ∧
      ∀ j n : ℕ, liminf (fun k : ℕ => ∫⁻ x in closedBall (0 : Rd d) j,
        ENNReal.ofReal (killedAddDens d β ((n : ℝ) + 1) (bandPathFun P W ω) k x)) atTop = 0 := by
  have hb : ∀ j : ℕ, ∀ᵐ ω ∂P, ∃ a : ℕ, ω ∈ MinkowskiContent.Chaos.barrier P W β a (closedBall (0 : Rd d) j) := by
    intro j
    obtain ⟨C, -, hC⟩ := hBAR hβ hβd (isCompact_closedBall (0 : Rd d) j)
    have h0 := measure_compl_iUnion_barrier_of_tail hβ (hC P W hW)
    exact ae_iff.2 (measure_mono_null (fun ω hω => by simpa [mem_iUnion] using hω) h0)
  have hl : ∀ j n : ℕ, ∀ᵐ ω ∂P, liminf (fun k : ℕ => ∫⁻ x in closedBall (0 : Rd d) j,
      ENNReal.ofReal (killedAddDens d β ((n : ℝ) + 1) (bandPathFun P W ω) k x)) atTop = 0 := fun j n =>
    ae_liminf_killedAdd_eq_zero hW hβd (by positivity) measure_closedBall_lt_top.ne
  filter_upwards [ae_all_iff.2 hb, ae_all_iff.2 fun j => ae_all_iff.2 (hl j)] with ω h1 h2
  refine ⟨fun j => ?_, h2⟩
  obtain ⟨a, ha⟩ := h1 j
  refine ⟨a, fun x hx t ht => ?_⟩
  have h := ha x hx t ht
  unfold MinkowskiContent.Filtration.height at h
  simp only [bandPathFun]
  linarith

/-- Barrier limits at every integer level `n + 1` (CH-NU's landed headline `exists_barrierLimit`). -/
theorem exists_barrierLimit_nat [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∃ ν : ℕ → Ω → Measure (Rd d), (∀ n, ∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => ν n ω B) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) ∧
      ∀ n : ℕ, ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, ν n ω B ∂P = ENNReal.ofReal ((n : ℝ) + 1) * volume B := by
  choose ν h1 h2 h3 using fun n : ℕ => exists_barrierLimit hd hβ hβd hW (a := (n : ℝ) + 1) (by positivity)
  exact ⟨ν, h1, h2, h3⟩

set_option linter.unusedVariables false in
/-- **`A_t → 0` almost surely** (node `MK:thm10.2#additive-vanishes`), conditional on BAR (blueprint `ae_isVagueNull`). -/
theorem ae_isVagueNull_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, IsVagueNull d β (bandPathFun P W ω) := by
  obtain ⟨ν, -, hν, -⟩ := exists_barrierLimit_nat hd hβ hβd hW
  filter_upwards [ae_bar_and_liminf_of hBAR hβ hβd hW, ae_all_iff.2 hν] with ω h1 h2
  exact isVagueNull_of_bar (continuous_bandPathFun ω) (fun n => ν n ω) h2 h1.1 h1.2

set_option linter.unusedVariables false in
/-- **CH-EX headline, conditional on BAR** (early start, plan rule D-6, orchestrator decision CR16; Theorem 10.2 at
`δ = 0`, measurable-family form). The predecessors CH-NU and P-CT have landed (imported), so the only extra hypothesis is
`hBAR`, the plan headline of BAR (`CriticalCase.Chaos.prob_barrier_compl_le`, `planning/PACKETS-MK.md`) with its section
variable `d` bound. After `hBAR` the binders and the conclusion are the CH-EX plan block verbatim. The witness is
`M ω = vagueLim (D⁺_k(ω))_{k ∈ ℕ}` (LBMHigherDim), measurable and locally finite for every `ω`. -/
theorem exists_critMeasure_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω) := by
  obtain ⟨ν, -, hν, -⟩ := exists_barrierLimit_nat hd hβ hβd hW
  refine ⟨fun ω => vagueLim fun k : ℕ => volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d β (bandPathFun P W ω) k x) 0),
    LBMHigherDim.measurable_vagueLim
      (fun k ω => IsLocallyFiniteMeasure.withDensity_ofReal
        (continuous_max_critDens (continuous_bandPathFun ω) _))
      (fun k f hf _ => measurable_integral_critPlus P W β k hf.measurable),
    fun ω => LBMHigherDim.isLocallyFiniteMeasure_vagueLim _, ?_⟩
  filter_upwards [ae_bar_and_liminf_of hBAR hβ hβd hW, ae_all_iff.2 hν] with ω h1 h2
  have hN := isVagueNull_of_bar (continuous_bandPathFun ω) (fun n => ν n ω) h2 h1.1 h1.2
  exact ⟨isCritLimit_vagueLim_of_bar (continuous_bandPathFun ω) (fun n => ν n ω) h2 h1.1 hN, hN⟩

end Headline

/-! ## Part D: the node contracts -/

/-! ### D.1 Deterministic measure lemmas -/

section MeasureLemmas

variable {β : ℝ} {F : ℝ → Rd d → ℝ}

/-- `μ ≤ ν` for locally finite measures on `ℝ^d` with `∫ φ dμ ≤ ∫ φ dν` for every nonnegative `φ ∈ C_c`
(cutoffs on open sets, then outer regularity). -/
theorem measure_le_of_integral_le {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν) :
    μ ≤ ν := by
  have hU : ∀ U : Set (Rd d), IsOpen U → μ U ≤ ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    obtain ⟨χ, hχ, hχc, hsupp, h1, h01⟩ := GMCTilings.exists_cutoff hU hK hKU
    calc μ K ≤ ENNReal.ofReal (∫ x, χ x ∂μ) := measure_le_ofReal_integral_cutoff hK hχ hχc h1 h01
      _ ≤ ENNReal.ofReal (∫ x, χ x ∂ν) := ENNReal.ofReal_le_ofReal (h χ hχ hχc fun x => (h01 x).1)
      _ ≤ ν U := ofReal_integral_cutoff_le hU hχ hχc hsupp h01
  refine Measure.le_iff'.2 fun s => ?_
  rw [Set.measure_eq_iInf_isOpen s ν]
  refine le_iInf₂ fun U hsU => le_iInf fun hUo => ?_
  exact (measure_mono hsU).trans (hU U hUo)

/-- **Monotonicity of the barrier limits in the level** (node `MK:thm10.2#monotone-limit-MX`, MK l. 1440–1441): the
densities `barDens^a ≤ barDens^b` pass to the vague limits. -/
theorem IsBarrierLimit.mono (hF : ∀ t, Continuous (F t)) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t, 0 ≤ t → Measurable (barDens d β b F t)) {ν ν' : Measure (Rd d)}
    (h : IsBarrierLimit d β a F ν) (h' : IsBarrierLimit d β b F ν') : ν ≤ ν' := by
  have := h.1
  have := h'.1
  refine measure_le_of_integral_le fun φ hφ hφc hφ0 => ?_
  refine le_of_tendsto_of_tendsto (h.2 φ hφ hφc) (h'.2 φ hφ hφc) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hbd : Integrable fun x => |φ x| * (|b + β * t - F t x| * Real.exp (β * F t x - d * t)) :=
    integrable_cc_mul hφ.abs (hφc.comp_left (g := abs) abs_zero) (by have := hF t; fun_prop)
  have hi : Integrable fun x => φ x * barDens d β b F t x := by
    refine hbd.mono' (hφ.measurable.mul (hm t ht)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (barDens_nonneg b ht x)]
    exact mul_le_mul_of_nonneg_left (barDens_le t x) (abs_nonneg _)
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hφ0 x) (barDens_nonneg a ht x)) hi
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (barDens_mono hab ht x) (hφ0 x))

/-- Agreement of the restrictions to all balls `ball 0 j`, `j ∈ ℕ`, in one direction gives `≤`. -/
theorem le_of_forall_restrict_ball_le {μ ν : Measure (Rd d)}
    (h : ∀ j : ℕ, μ.restrict (ball (0 : Rd d) j) ≤ ν.restrict (ball (0 : Rd d) j)) : μ ≤ ν := by
  refine Measure.le_iff'.2 fun s => ?_
  have hmono : Monotone fun j : ℕ => s ∩ ball (0 : Rd d) j := fun i j hij =>
    inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hij))
  have hU : (⋃ j : ℕ, s ∩ ball (0 : Rd d) j) = s := by rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  calc μ s = ⨆ j : ℕ, μ (s ∩ ball (0 : Rd d) j) := by rw [← hmono.measure_iUnion, hU]
    _ ≤ ⨆ j : ℕ, ν (s ∩ ball (0 : Rd d) j) := iSup_mono fun j => by
        rw [← Measure.restrict_apply' measurableSet_ball, ← Measure.restrict_apply' measurableSet_ball]
        exact h j s
    _ = ν s := by rw [← hmono.measure_iUnion, hU]

/-- `μ ≤ ν`, `ν K < ∞` and `μ K = ν K` force `μ|_K = ν|_K` (MK l. 1483–1484: "again using `M_X ≥ ν^a`"). -/
theorem restrict_eq_of_le_of_measure_eq {μ ν : Measure (Rd d)} (hle : μ ≤ ν) {K : Set (Rd d)}
    (hfin : ν K ≠ ⊤) (heq : μ K = ν K) : μ.restrict K = ν.restrict K := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  refine le_antisymm (hle _) ?_
  have h1 := measure_inter_add_sdiff K hs (μ := μ)
  have h2 := measure_inter_add_sdiff K hs (μ := ν)
  have hd : ν (K \ s) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have : ν (K ∩ s) + ν (K \ s) ≤ μ (K ∩ s) + ν (K \ s) := by
    rw [h2, ← heq, ← h1]; exact add_le_add le_rfl (hle _)
  rw [inter_comm]
  exact ENNReal.le_of_add_le_add_right hd this

/-- **Agreement with one barrier limit on a ball** (pathwise; MK l. 1484–1486): if `closedBall 0 j` lies under the
barrier at level `a`, `ν^a_t → ν`, `D_t → M` and `A_t → 0`, then `M = ν` on `ball 0 j`. -/
theorem restrict_ball_eq_of_bar (hF : ∀ t, Continuous (F t)) {a : ℝ} {j : ℝ}
    (hb : ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) {ν M : Measure (Rd d)}
    (hν : IsBarrierLimit d β a F ν) (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) :
    M.restrict (ball (0 : Rd d) j) = ν.restrict (ball (0 : Rd d) j) := by
  have := hM.1
  have := hν.1
  refine restrict_eq_of_integral_eq isOpen_ball fun φ hφ hφc hsupp => ?_
  have hφK : ∀ x ∉ closedBall (0 : Rd d) j, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (ball_subset_closedBall (hsupp h))
  exact tendsto_nhds_unique (hM.2 φ hφ hφc) (tendsto_integral_mul_critDens_of_bar hF hb hν hN hφ hφc hφK)

end MeasureLemmas

/-! ### D.2 Pathwise consequences of one barrier per ball -/

section PathwiseLimit

variable {β : ℝ} {F : ℝ → Rd d → ℝ}

theorem natLevel_le {n m : ℕ} (h : n ≤ m) : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem measure_eq_iSup_inter_ball (μ : Measure (Rd d)) (s : Set (Rd d)) :
    μ s = ⨆ j : ℕ, μ (s ∩ ball (0 : Rd d) j) := by
  have hmono : Monotone fun j : ℕ => s ∩ ball (0 : Rd d) j := fun i j hij =>
    inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hij))
  have hU : (⋃ j : ℕ, s ∩ ball (0 : Rd d) j) = s := by rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  rw [← hmono.measure_iUnion, hU]

/-- Pathwise core of MK l. 1484–1486: on every `ball 0 j`, `M = ν^{m+1}` for all large integers `m`. -/
theorem exists_forall_restrict_ball_eq (hF : ∀ t, Continuous (F t)) (ν : ℕ → Measure (Rd d))
    (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    {M : Measure (Rd d)} (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) (j : ℕ) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → M.restrict (ball (0 : Rd d) j) = (ν m).restrict (ball (0 : Rd d) j) := by
  obtain ⟨n, hn⟩ := hbar j
  refine ⟨n, fun m hm => restrict_ball_eq_of_bar hF (fun x hx t ht => ?_) (hν m) hM hN⟩
  have h1 := hn x hx t ht
  have h2 : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- Pathwise `M ≥ ν^a` for every barrier limit `ν^a` at any real level `a` (MK l. 1440–1441). -/
theorem le_of_bar (hF : ∀ t, Continuous (F t)) (hm : ∀ b t : ℝ, 0 ≤ t → Measurable (barDens d β b F t))
    (ν : ℕ → Measure (Rd d)) (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    {M : Measure (Rd d)} (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) {a : ℝ} {νa : Measure (Rd d)}
    (hνa : IsBarrierLimit d β a F νa) : νa ≤ M := by
  refine le_of_forall_restrict_ball_le fun j => ?_
  obtain ⟨n, hn⟩ := exists_forall_restrict_ball_eq hF ν hν hbar hM hN j
  obtain ⟨N, hN'⟩ := exists_nat_ge a
  have hab : a ≤ ((max n N : ℕ) : ℝ) + 1 := by
    have : (N : ℝ) ≤ ((max n N : ℕ) : ℝ) := by exact_mod_cast le_max_right n N
    linarith
  rw [hn (max n N) (le_max_left _ _)]
  exact Measure.restrict_mono subset_rfl (IsBarrierLimit.mono hF hab (hm _) hνa (hν _))

/-- Pathwise monotone limit: `ν^{n+1}(s) ↑ M(s)` for every set `s` (MK l. 1441–1442). -/
theorem tendsto_measure_of_bar (hF : ∀ t, Continuous (F t)) (hm : ∀ b t : ℝ, 0 ≤ t → Measurable (barDens d β b F t))
    (ν : ℕ → Measure (Rd d)) (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    {M : Measure (Rd d)} (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) (s : Set (Rd d)) :
    Tendsto (fun n => ν n s) atTop (𝓝 (M s)) := by
  have hmono : Monotone fun n => ν n s := fun n m hnm =>
    IsBarrierLimit.mono hF (natLevel_le hnm) (hm _) (hν n) (hν m) s
  have heq : M s = ⨆ n, ν n s := by
    refine le_antisymm ?_ (iSup_le fun n => le_of_bar hF hm ν hν hbar hM hN (hν n) s)
    rw [measure_eq_iSup_inter_ball M s]
    refine iSup_le fun j => ?_
    obtain ⟨n, hn⟩ := exists_forall_restrict_ball_eq hF ν hν hbar hM hN j
    calc M (s ∩ ball (0 : Rd d) j) = ν n (s ∩ ball (0 : Rd d) j) := by
          rw [← Measure.restrict_apply' measurableSet_ball, ← Measure.restrict_apply' measurableSet_ball,
            hn n le_rfl]
      _ ≤ ν n s := measure_mono inter_subset_left
      _ ≤ ⨆ n, ν n s := le_iSup (fun n => ν n s) n
  rw [heq]
  exact tendsto_atTop_iSup hmono

/-- Pathwise local finiteness (MK l. 1484–1485): every compact `K` lies under the barrier at some integer level `n + 1`,
and `M(K) = ν^{n+1}(K) < ∞`. -/
theorem exists_bar_measure_eq_of_isCompact (hF : ∀ t, Continuous (F t)) (ν : ℕ → Measure (Rd d))
    (hν : ∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) F (ν n))
    (hbar : ∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x)
    {M : Measure (Rd d)} (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ n : ℕ, (∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < ((n : ℝ) + 1) + β * t - F t x) ∧ M K = ν n K ∧ M K < ⊤ := by
  have := hM.1
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Rd d)
  obtain ⟨j, hj⟩ := exists_nat_gt r
  have hKj : K ⊆ ball (0 : Rd d) j := hr.trans (ball_subset_ball hj.le)
  obtain ⟨n, hn⟩ := hbar j
  refine ⟨n, fun x hx => hn x (ball_subset_closedBall (hKj hx)), ?_, hK.measure_lt_top⟩
  have h := restrict_ball_eq_of_bar hF hn (hν n) hM hN
  calc M K = M (K ∩ ball (0 : Rd d) j) := by rw [inter_eq_left.2 hKj]
    _ = M.restrict (ball (0 : Rd d) j) K := (Measure.restrict_apply' measurableSet_ball).symm
    _ = (ν n).restrict (ball (0 : Rd d) j) K := by rw [h]
    _ = ν n (K ∩ ball (0 : Rd d) j) := Measure.restrict_apply' measurableSet_ball
    _ = ν n K := by rw [inter_eq_left.2 hKj]

theorem integrableOn_barDens_of_bar (hF : ∀ t, Continuous (F t)) {a : ℝ} {K : Set (Rd d)} (hK : IsCompact K)
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) (t : ℝ) : IntegrableOn (barDens d β a F t) K := by
  have hc : Continuous fun x => critDens d β F t x + a * addDens d β F t x :=
    (continuous_critDens (hF t)).add (continuous_const.mul (continuous_addDens (hF t)))
  exact (hc.continuousOn.integrableOn_compact hK).congr_fun
    (fun x hx => (barDens_eq_critDens_add (alive_of_bar hb hx t)).symm) hK.measurableSet

/-- **Killed heights agree, the identity** (node `MK:thm10.2#killed-heights-agree`, first half, MK l. 1481–1482): on
`E_a(K)`, `ν^b_t(K) − ν^a_t(K) = (b − a) A_t(K)` for all `t`. -/
theorem setIntegral_barDens_sub_of_bar (hF : ∀ t, Continuous (F t)) {a b : ℝ} {K : Set (Rd d)} (hK : IsCompact K)
    (hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - F t x) (hab : a ≤ b) (t : ℝ) :
    (∫ x in K, barDens d β b F t x) - ∫ x in K, barDens d β a F t x = (b - a) * ∫ x in K, addDens d β F t x := by
  have hia := integrableOn_barDens_of_bar hF hK hb t
  have hadd : IntegrableOn (addDens d β F t) K := (continuous_addDens (hF t)).continuousOn.integrableOn_compact hK
  have e : ∫ x in K, barDens d β b F t x = ∫ x in K, (barDens d β a F t x + (b - a) * addDens d β F t x) := by
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    rw [barDens_eq_critDens_add (alive_of_bar (bar_mono hab hb) hx t), barDens_eq_critDens_add (alive_of_bar hb hx t)]
    ring
  rw [e, integral_add hia (hadd.const_mul _), integral_const_mul]
  ring

end PathwiseLimit

/-! ### D.3 Fixed Borel tests and the killed heights (unconditional) -/

section BorelTests

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

theorem mem_barrier_iff {a : ℝ} {K : Set (Rd d)} {ω : Ω} :
    ω ∈ MinkowskiContent.Chaos.barrier P W β a K ↔
      ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - bandPathFun P W ω t x := Iff.rfl

/-- `ν^a(w) = e^{βa} H^a_∞(w)` a.s. for **every** almost-sure barrier limit `ν` and **every** `H^a_∞`, at a fixed bounded
compactly supported Borel test `w` (node `MK:eq10.3` at Borel tests). -/
theorem ae_integral_eq_harmLim_of_isBarrierLimit (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a) {ν : Ω → Measure (Rd d)} (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω))
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : IsHarmLimCrit P W β a Hinf) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) :
    ∀ᵐ ω ∂P, ∫ x, w x ∂(ν ω) = Real.exp (β * a) * Hinf w ω := by
  have hS : BarIdentity P W β a := fun t ht x ω => exp_mul_stepVar_eq_barDens P W hβd a ht x ω
  obtain ⟨ν₀, hν₀m, hν₀lf, hν₀, hid⟩ := exists_barrierLimit_of_harmLim hS hH
  filter_upwards [ae_integral_eq_harmLim_of_bounded hβ ha hH (forall_integral_isHarmLimCrit_eq hβ hβd hW ha Hinf hH)
    hν₀m hν₀lf hid hwm hwb hwc, hν, hν₀] with ω h1 h2 h3
  rw [IsVagueLimAt.unique h2 h3, h1]

/-- Lemma 10.1 at a fixed Borel test (MK l. 1440–1441): `ν^a_t(w) → ν^a(w)` a.s. as real `t → ∞`. -/
theorem ae_tendsto_integral_mul_barDens [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (hW : IsWhiteNoise P W) {a : ℝ} (ha : 0 < a) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => ∫ x, w x * barDens d β a (bandPathFun P W ω) t x) atTop
      (𝓝 (∫ x, w x ∂(ν ω))) := by
  have hS : BarIdentity P W β a := fun t ht x ω => exp_mul_stepVar_eq_barDens P W hβd a ht x ω
  obtain ⟨Hinf, hH, -⟩ := exists_isHarmLimCrit hd hβ hβd hW ha
  filter_upwards [ae_integral_eq_harmLim_of_isBarrierLimit hβ hβd hW ha hν hH hwm hwb hwc, hH w hwm hwb hwc]
    with ω h1 h2
  rw [h1]
  refine (h2.const_mul (Real.exp (β * a))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (integral_mul_barDens_eq hS ht w ω).symm

/-- **Killed heights agree** (node `MK:thm10.2#killed-heights-agree`, MK l. 1479–1483), unconditional and for every real
`b ≥ a`: almost surely on `E_a(K)`, `ν^b_t(K) − ν^a_t(K) = (b − a)A_t(K)` for all `t` and `ν^b(K) = ν^a(K)`. The limit
of `A_t(K)` is identified as `0` by the survival bound and Fatou (`ae_liminf_killedAdd_eq_zero`), not by `A_t → 0`, so no
barrier input is needed. -/
theorem ae_killedHeights_agree [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {νa νb : Ω → Measure (Rd d)}
    (hνa : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (νa ω))
    (hνb : ∀ᵐ ω ∂P, IsBarrierLimit d β b (bandPathFun P W ω) (νb ω)) {K : Set (Rd d)} (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
      (∀ t : ℝ, (∫ x in K, barDens d β b (bandPathFun P W ω) t x) - ∫ x in K, barDens d β a (bandPathFun P W ω) t x =
        (b - a) * ∫ x in K, addDens d β (bandPathFun P W ω) t x) ∧ νb ω K = νa ω K := by
  set w : Rd d → ℝ := K.indicator 1 with hw
  have hwm : Measurable w := measurable_one.indicator hK.measurableSet
  have hwb : ∃ C, ∀ x, |w x| ≤ C := ⟨1, fun x => by by_cases hx : x ∈ K <;> simp [hw, hx]⟩
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK fun x hx => indicator_of_notMem hx _
  have hwI : ∀ f : Rd d → ℝ, ∫ x, w x * f x = ∫ x in K, f x := fun f => by
    rw [← integral_indicator hK.measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ K <;> simp [hw, hx]
  have hwM : ∀ μ : Measure (Rd d), ∫ x, w x ∂μ = (μ K).toReal := fun μ => by
    rw [hw, integral_indicator_one hK.measurableSet]
    rfl
  filter_upwards [ae_tendsto_integral_mul_barDens hd hβ hβd hW ha hνa hwm hwb hwc,
    ae_tendsto_integral_mul_barDens hd hβ hβd hW (ha.trans_le hab) hνb hwm hwb hwc,
    ae_liminf_killedAdd_eq_zero hW hβd ha hK.measure_lt_top.ne, hνa, hνb] with ω h1 h2 h3 h4 h5 hω
  have hb : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < a + β * t - bandPathFun P W ω t x := hω
  have hF : ∀ t, Continuous (bandPathFun P W ω t) := continuous_bandPathFun ω
  have hid := fun t => setIntegral_barDens_sub_of_bar hF hK hb hab t
  refine ⟨hid, ?_⟩
  have := h4.1
  have := h5.1
  simp only [hwI, hwM] at h1 h2
  rcases hab.lt_or_eq with hlt | heq
  · have hba : b - a ≠ 0 := (sub_pos.2 hlt).ne'
    set L := ((νb ω K).toReal - (νa ω K).toReal) / (b - a) with hL
    have hA : Tendsto (fun t : ℝ => ∫ x in K, addDens d β (bandPathFun P W ω) t x) atTop (𝓝 L) := by
      refine ((h2.sub h1).div_const (b - a)).congr fun t => ?_
      rw [hid t]
      field_simp
    have hAnn : 0 ≤ L := ge_of_tendsto' hA fun t =>
      setIntegral_nonneg hK.measurableSet fun x _ => (addDens_pos t x).le
    have hk := ENNReal.tendsto_ofReal (hA.comp tendsto_natCast_atTop_atTop)
    have he : ∀ k : ℕ, ENNReal.ofReal (∫ x in K, addDens d β (bandPathFun P W ω) k x) =
        ∫⁻ x in K, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) k x) := fun k => by
      rw [ofReal_integral_eq_lintegral_ofReal ((continuous_addDens (hF k)).continuousOn.integrableOn_compact hK)
        (ae_of_all _ fun x => (addDens_pos _ x).le)]
      exact setLIntegral_congr_fun hK.measurableSet fun x hx => by rw [killedAddDens_eq_of_bar hb hx k]
    have hL0 : ENNReal.ofReal L = 0 := by
      rw [← hk.liminf_eq, ← h3]
      congr 1
      funext k
      exact he k
    have hL00 : L = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 hL0) hAnn
    rw [hL, div_eq_zero_iff, sub_eq_zero] at hL00
    rcases hL00 with h | h
    · exact (ENNReal.toReal_eq_toReal_iff' hK.measure_lt_top.ne hK.measure_lt_top.ne).1 h
    · exact absurd h hba
  · subst heq
    rw [IsVagueLimAt.unique h5 h4]

end BorelTests

/-! ### D.4 The almost-sure node contracts (conditional on BAR) -/

section Conditional

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

set_option linter.unusedVariables false in
/-- The good event of CHAOS §4.8 step 1 (conditional on BAR), for any barrier limits at the integer levels `n + 1`. -/
theorem ae_good_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, (∀ j : ℕ, ∃ n : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t →
        0 < ((n : ℝ) + 1) + β * t - bandPathFun P W ω t x) ∧
      (∀ n : ℕ, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) ∧
      IsVagueNull d β (bandPathFun P W ω) := by
  filter_upwards [ae_bar_and_liminf_of hBAR hβ hβd hW, ae_all_iff.2 hν] with ω h1 h2
  exact ⟨h1.1, h2, isVagueNull_of_bar (continuous_bandPathFun ω) (fun n => ν n ω) h2 h1.1 h1.2⟩

set_option linter.unusedVariables false in
/-- **`M ≥ ν^a`** (node `MK:thm10.2#monotone-limit-MX`, last clause; blueprint `ae_barrierLimit_le`), conditional on BAR:
for every family `M` of critical limits and every almost-sure barrier limit `ν` at a fixed real level `a`. -/
theorem ae_barrierLimit_le_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) :
    ∀ᵐ ω ∂P, ν ω ≤ M ω := by
  obtain ⟨νn, -, hνn, -⟩ := exists_barrierLimit_nat hd hβ hβd hW
  filter_upwards [ae_good_of hBAR hβ hβd hW hνn, hM, hν] with ω h1 h2 h3
  exact le_of_bar (continuous_bandPathFun ω) (fun b t ht => measurable_barDens_bandPathFun P W hβd b ht ω)
    (fun n => νn n ω) h1.2.1 h1.1 h2 h1.2.2 h3

set_option linter.unusedVariables false in
/-- **The monotone limit** (node `MK:thm10.2#monotone-limit-MX`, MK l. 1439–1442), conditional on BAR: almost surely
the barrier limits at the integer heights `n + 1` increase, are dominated by `M`, and `ν^{n+1}(s) → M(s)` for every
set `s`; so `M` is the monotone limit `lim_n ν^{n+1}`. -/
theorem ae_monotone_limit_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, Monotone (fun n => ν n ω) ∧ (∀ n, ν n ω ≤ M ω) ∧
      ∀ s : Set (Rd d), Tendsto (fun n => ν n ω s) atTop (𝓝 (M ω s)) := by
  filter_upwards [ae_good_of hBAR hβ hβd hW hν, hM] with ω h1 h2
  have hF : ∀ t, Continuous (bandPathFun P W ω t) := continuous_bandPathFun ω
  have hm : ∀ b t : ℝ, 0 ≤ t → Measurable (barDens d β b (bandPathFun P W ω) t) :=
    fun b t ht => measurable_barDens_bandPathFun P W hβd b ht ω
  refine ⟨fun n m hnm => IsBarrierLimit.mono hF (natLevel_le hnm) (hm _) (h1.2.1 n)
      (h1.2.1 m),
    fun n => le_of_bar hF hm (fun n => ν n ω) h1.2.1 h1.1 h2 h1.2.2 (h1.2.1 n),
    tendsto_measure_of_bar hF hm (fun n => ν n ω) h1.2.1 h1.1 h2 h1.2.2⟩

set_option linter.unusedVariables false in
/-- **Local finiteness** (node `MK:thm10.2#local-finiteness`, MK l. 1484–1485), conditional on BAR: almost surely, for
every compact `K` simultaneously, there is an integer level `n + 1` with `ω ∈ E_{n+1}(K)` and `M(K) = ν^{n+1}(K) < ∞`. -/
theorem ae_localFinite_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {ν : ℕ → Ω → Measure (Rd d)}
    (hν : ∀ n : ℕ, ∀ᵐ ω ∂P, IsBarrierLimit d β ((n : ℝ) + 1) (bandPathFun P W ω) (ν n ω)) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ n : ℕ,
      ω ∈ MinkowskiContent.Chaos.barrier P W β ((n : ℝ) + 1) K ∧ M ω K = ν n ω K ∧ M ω K < ⊤ := by
  filter_upwards [ae_good_of hBAR hβ hβd hW hν, hM] with ω h1 h2 K hK
  exact exists_bar_measure_eq_of_isCompact (continuous_bandPathFun ω) (fun n => ν n ω) h1.2.1 h1.1 h2 h1.2.2 hK

set_option linter.unusedVariables false in
/-- **The restriction identity (10.5) as measures** (node `MK:thm10.2#restriction-identity`, MK l. 1483–1484),
conditional on BAR: for fixed `a > 0` and compact `K`, almost surely on `E_a(K)`, `M|_K = ν^a|_K`, for every family `M` of
critical limits and every almost-sure barrier limit `ν` at level `a`. -/
theorem ae_restrict_eq_of_mem_barrier_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} (ha : 0 < a) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) {K : Set (Rd d)} (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → (M ω).restrict K = (ν ω).restrict K := by
  obtain ⟨νn, -, hνn, -⟩ := exists_barrierLimit_nat hd hβ hβd hW
  have hkh : ∀ n : ℕ, ∀ᵐ ω ∂P, a ≤ (n : ℝ) + 1 → ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
      νn n ω K = ν ω K := by
    intro n
    by_cases hn : a ≤ (n : ℝ) + 1
    · filter_upwards [ae_killedHeights_agree hd hβ hβd hW ha hn hν (hνn n) hK] with ω h _ hω
      exact (h hω).2
    · exact ae_of_all _ fun ω h => absurd h hn
  filter_upwards [ae_good_of hBAR hβ hβd hW hνn, hM, hν, ae_all_iff.2 hkh] with ω h1 h2 h3 h4 hω
  have hF : ∀ t, Continuous (bandPathFun P W ω t) := continuous_bandPathFun ω
  have hm : ∀ b t : ℝ, 0 ≤ t → Measurable (barDens d β b (bandPathFun P W ω) t) :=
    fun b t ht => measurable_barDens_bandPathFun P W hβd b ht ω
  have := h2.1
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Rd d)
  obtain ⟨j, hj⟩ := exists_nat_gt r
  have hKj : K ⊆ ball (0 : Rd d) j := hr.trans (ball_subset_ball hj.le)
  obtain ⟨n, hn⟩ := exists_forall_restrict_ball_eq hF (fun n => νn n ω) h1.2.1 h1.1 h2 h1.2.2 j
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hab : a ≤ ((max n N : ℕ) : ℝ) + 1 := by
    have : (N : ℝ) ≤ ((max n N : ℕ) : ℝ) := by exact_mod_cast le_max_right n N
    linarith
  have hMK : M ω K = ν ω K := by
    calc M ω K = M ω (K ∩ ball (0 : Rd d) j) := by rw [inter_eq_left.2 hKj]
      _ = (M ω).restrict (ball (0 : Rd d) j) K := (Measure.restrict_apply' measurableSet_ball).symm
      _ = (νn (max n N) ω).restrict (ball (0 : Rd d) j) K := by rw [hn (max n N) (le_max_left _ _)]
      _ = νn (max n N) ω (K ∩ ball (0 : Rd d) j) := Measure.restrict_apply' measurableSet_ball
      _ = νn (max n N) ω K := by rw [inter_eq_left.2 hKj]
      _ = ν ω K := h4 (max n N) hab hω
  exact (restrict_eq_of_le_of_measure_eq (le_of_bar hF hm (fun n => νn n ω) h1.2.1 h1.1 h2 h1.2.2 h3)
    hK.measure_lt_top.ne hMK.symm).symm

end Conditional

section Conditional2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

set_option linter.unusedVariables false in
/-- **(10.5), `H`-form at Borel tests** (node `MK:thm10.2#restriction-identity`, `M|_K = e^{βa} H^a_∞|_K`), conditional on
BAR: for fixed `a > 0`, compact `K` and bounded Borel `w` vanishing off `K`, almost surely on `E_a(K)`,
`∫ w dM = e^{βa} H^a_∞(w)`, for every `H^a_∞` with `IsHarmLimCrit`. -/
theorem ae_integral_eq_harmLim_of_mem_barrier_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {a : ℝ} (ha : 0 < a) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : IsHarmLimCrit P W β a Hinf) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwK : ∀ x ∉ K, w x = 0) :
    ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → ∫ x, w x ∂(M ω) = Real.exp (β * a) * Hinf w ω := by
  obtain ⟨ν, -, hν, -⟩ := exists_barrierLimit hd hβ hβd hW ha
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hwK
  filter_upwards [ae_restrict_eq_of_mem_barrier_of hBAR hd hβ hβd hW hM ha hν hK,
    ae_integral_eq_harmLim_of_isBarrierLimit hβ hβd hW ha hν hH hwm hwb hwc] with ω h1 h2 hω
  calc ∫ x, w x ∂(M ω) = ∫ x in K, w x ∂(M ω) := (setIntegral_eq_integral_of_forall_compl_eq_zero hwK).symm
    _ = ∫ x in K, w x ∂(ν ω) := by rw [h1 hω]
    _ = ∫ x, w x ∂(ν ω) := setIntegral_eq_integral_of_forall_compl_eq_zero hwK
    _ = Real.exp (β * a) * Hinf w ω := h2

set_option linter.unusedVariables false in
/-- **(10.5), `C_c` form** (CubeChaosFacts field `eq105`; blueprint `ae_integral_eq_of_mem_barrier`), conditional on BAR,
for every family `Hinf` of harmonic limits. -/
theorem ae_integral_eq_of_mem_barrier_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {Hinf : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hH : ∀ a : ℝ, 0 < a → IsHarmLimCrit P W β a (Hinf a)) :
    ∀ a : ℝ, 0 < a → ∀ K : Set (Rd d), IsCompact K → ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ K → ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
        ∫ x, f x ∂(M ω) = Real.exp (β * a) * Hinf a f ω := by
  intro a ha K hK f hf hfc hfK
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact ae_integral_eq_harmLim_of_mem_barrier_of hBAR hd hβ hβd hW hM ha (hH a ha) hK hf.measurable
    ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hfK h)

set_option linter.unusedVariables false in
/-- **Null sets** (node `MK:thm10.2#null-sets`, MK l. 1488–1489; CubeChaosFacts field `null`; blueprint
`ae_measure_null`), conditional on BAR: a fixed Lebesgue-null `N` (not necessarily measurable) has `M(N) = 0` a.s. -/
theorem ae_measure_null_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {N : Set (Rd d)} (hN : volume N = 0) :
    ∀ᵐ ω ∂P, M ω N = 0 := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  obtain ⟨ν, hνm, hν, hint⟩ := exists_barrierLimit_nat hd hβ hβd hW
  have h0 : ∀ n : ℕ, ∀ᵐ ω ∂P, ν n ω N' = 0 := fun n =>
    ((lintegral_eq_zero_iff (hνm n N' hN'm)).1 (by rw [hint n N' hN'm, hN'0, mul_zero])).mono fun ω h => h
  filter_upwards [ae_monotone_limit_of hBAR hβ hβd hW hM hν, ae_all_iff.2 h0] with ω h1 h2
  have hMN : M ω N' = 0 :=
    tendsto_nhds_unique (h1.2.2 N') (tendsto_const_nhds.congr fun n => (h2 n).symm)
  exact measure_mono_null hNN' hMN

set_option linter.unusedVariables false in
/-- **Positivity** (node `MK:thm10.2#positivity`, MK l. 1489–1490; CubeChaosFacts field `pos`; blueprint
`prob_pos_lintegral`), conditional on BAR: `P[M(g) > 0] > 0` for every Borel `g ≤ 1` vanishing off a compact set with
`∫ g > 0` (`M ≥ ν^1` and `E ν^1(g) = ∫ g` by (10.6)). -/
theorem prob_pos_lintegral_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) {g : Rd d → ℝ≥0∞} {K : Set (Rd d)} (hK : IsCompact K)
    (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) (hgK : ∀ x ∉ K, g x = 0) (hpos : 0 < ∫⁻ x, g x) :
    0 < P {ω | 0 < ∫⁻ x, g x ∂(M ω)} := by
  obtain ⟨ν, hνm, hν, hint⟩ := exists_barrierLimit hd hβ hβd hW (a := 1) one_pos
  have hνmeas : Measurable ν := Measure.measurable_of_measurable_coe ν hνm
  have hbind : P.bind ν = volume := by
    ext B hB
    rw [Measure.bind_apply hB hνmeas.aemeasurable, hint B hB, ENNReal.ofReal_one, one_mul]
  have hE : ∫⁻ ω, ∫⁻ x, g x ∂(ν ω) ∂P = ∫⁻ x, g x := by
    rw [← Measure.lintegral_bind hνmeas.aemeasurable hg.aemeasurable, hbind]
  have hle := ae_barrierLimit_le_of hBAR hd hβ hβd hW hM hν
  have hsub : {ω | 0 < ∫⁻ x, g x ∂(ν ω)} ≤ᵐ[P] {ω | 0 < ∫⁻ x, g x ∂(M ω)} := by
    filter_upwards [hle] with ω h hω
    exact lt_of_lt_of_le hω (lintegral_mono' h le_rfl)
  refine lt_of_lt_of_le ?_ (measure_mono_ae hsub)
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
  have hz : (fun ω => ∫⁻ x, g x ∂(ν ω)) =ᵐ[P] 0 :=
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => le_antisymm (not_lt.1 hω) bot_le
  rw [← hE, lintegral_congr_ae hz]
  exact lintegral_zero

/-- **The derivative limit, unfolded** (CritMeasureAt field `vague`): `IsCritLimit` in the frozen anchor's form. -/
theorem ae_vague_of_isCritLimit {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω)) :
    ∀ᵐ ω ∂P, ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ => ∫ x, φ x * ((β * t - ConformalDimension.Chaos.bandField P W t x ω) *
          Real.exp (β * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
        atTop (𝓝 (∫ x, φ x ∂(M ω))) := by
  filter_upwards [hM] with ω h φ hφ hφc
  exact h.2 φ hφ hφc

set_option linter.unusedVariables false in
/-- **Existence and uniqueness** (blueprint `ae_existsUnique_isCritLimit`, node `MK:thm10.2#derivative-limit`),
conditional on BAR. -/
theorem ae_existsUnique_isCritLimit_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    [NeZero d] (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∃! M : Measure (Rd d), IsCritLimit d β (bandPathFun P W ω) M := by
  obtain ⟨M, -, -, hM⟩ := exists_critMeasure_of hBAR d β hd hβ hβd P W hW
  filter_upwards [hM] with ω h
  exact ⟨M ω, h.1, fun M' h' => IsVagueLimAt.unique h' h.1⟩

end Conditional2

/-! ### D.5 The additive martingale (node `MK:thm10.2#additive-martingale`) -/

section Additive

open MinkowskiContent.Filtration
open MinkowskiContent.Killed (heatDens)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β : ℝ}

/-- The Gaussian step `∫ p_u(z) e^{β(y − z) − dt} dz = e^{βy − ds}` (`u = t − s > 0`, `β² = 2d`). -/
theorem lintegral_heatDens_mul_addDens (hβd : β ^ 2 = 2 * d) {s t : ℝ} (hst : s < t) (y : ℝ) :
    ∫⁻ z, ENNReal.ofReal (heatDens ((t - s).toNNReal : ℝ) z) * ENNReal.ofReal (Real.exp (β * (y - z) - d * t)) =
      ENNReal.ofReal (Real.exp (β * y - d * s)) := by
  have hu : 0 < t - s := sub_pos.2 hst
  rw [Real.coe_toNNReal _ hu.le]
  have hint : Integrable fun z => heatDens (t - s) (z - 0) * Real.exp (-β * z) * Real.exp (β * y - d * t) :=
    (MinkowskiContent.Killed.integrable_heatDens_mul_exp hu (-β) 0).mul_const _
  calc ∫⁻ z, ENNReal.ofReal (heatDens (t - s) z) * ENNReal.ofReal (Real.exp (β * (y - z) - d * t))
      = ∫⁻ z, ENNReal.ofReal (heatDens (t - s) (z - 0) * Real.exp (-β * z) * Real.exp (β * y - d * t)) := by
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (MinkowskiContent.Killed.heatDens_nonneg _ _), sub_zero, mul_assoc,
          ← Real.exp_add]
        ring_nf
    _ = ENNReal.ofReal (∫ z, heatDens (t - s) (z - 0) * Real.exp (-β * z) * Real.exp (β * y - d * t)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => mul_nonneg (mul_nonneg
          (MinkowskiContent.Killed.heatDens_nonneg _ _) (Real.exp_pos _).le) (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (Real.exp (β * y - d * s)) := by
        rw [integral_mul_const, MinkowskiContent.Killed.integral_heatDens_mul_exp hu, ← Real.exp_add]
        have h2 : (-β) ^ 2 = 2 * d := by rw [neg_sq]; exact hβd
        rw [h2]
        ring_nf

/-- **The additive martingale at a point**: `E[Z e^{βX_t(x) − dt}] = E[Z e^{βX_s(x) − ds}]` for every `𝓕_s`-measurable
`Z ≥ 0` and `0 ≤ s ≤ t` (MK (3.5): the increment is independent of `𝓕_s`; Gaussian MGF with `β² = 2d`). -/
theorem lintegral_mul_addDens_eq (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) {Z : Ω → ℝ≥0∞} (hZ : Measurable[MinkowskiContent.Field.filt P W s] Z) :
    ∫⁻ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) t x) ∂P =
      ∫⁻ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) s x) ∂P := by
  rcases hst.eq_or_lt with h | h
  · rw [h]
  set u : ℝ≥0 := (t - s).toNNReal with hu
  have hu0 : 0 < u := Real.toNNReal_pos.2 (sub_pos.2 h)
  have hsu : s + (u : ℝ) = t := by rw [hu, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hV : Measurable[MinkowskiContent.Field.filt P W s] fun ω =>
      (Z ω, ConformalDimension.Chaos.bandField P W s x ω) :=
    hZ.prodMk (MinkowskiContent.Field.measurable_bandField_filt hW le_rfl x)
  set Φ : (ℝ≥0∞ × ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ :=
    fun p => p.1.1 * ENNReal.ofReal (Real.exp (β * (p.1.2 - p.2 u) - d * t)) with hΦ
  have hΦm : Measurable Φ := by
    refine (measurable_fst.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_))
    exact (measurable_const.mul ((measurable_snd.comp measurable_fst).sub
      ((continuous_eval_const u).measurable.comp measurable_snd))).sub measurable_const
  have hL : ∀ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) t x) =
      Φ ((Z ω, ConformalDimension.Chaos.bandField P W s x ω), -incrPath P W s x ω) := by
    intro ω
    simp only [hΦ, addDens, ContinuousMap.neg_apply, incrPath_apply, hsu, bandPathFun]
    congr 3
    ring
  rw [lintegral_congr hL, lintegral_freeze_point hW hs x hV hΦm]
  refine lintegral_congr fun ω => ?_
  simp only [hΦ]
  have hF : Measurable fun z : ℝ =>
      ENNReal.ofReal (Real.exp (β * (ConformalDimension.Chaos.bandField P W s x ω - z) - d * t)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_const.sub measurable_id)).sub measurable_const))
  have hc : ∫⁻ v : C(ℝ≥0, ℝ), Z ω * ENNReal.ofReal
      (Real.exp (β * (ConformalDimension.Chaos.bandField P W s x ω - v u) - d * t)) ∂BouRabeeGwynne.realWienerLaw =
      Z ω * ∫⁻ v : C(ℝ≥0, ℝ), ENNReal.ofReal
        (Real.exp (β * (ConformalDimension.Chaos.bandField P W s x ω - v u) - d * t)) ∂BouRabeeGwynne.realWienerLaw :=
    lintegral_const_mul _ (hF.comp (continuous_eval_const u).measurable)
  rw [hc, MinkowskiContent.Killed.lintegral_eval_realWienerLaw hu0 hF, hu, lintegral_heatDens_mul_addDens hβd h]
  rfl

theorem measurable_addDens_uncurry (P : Measure Ω) (W : WN d → Ω → ℝ) (β r : ℝ) :
    Measurable fun p : Ω × Rd d => addDens d β (bandPathFun P W p.1) r p.2 :=
  Real.measurable_exp.comp ((measurable_const.mul (measurable_bandPathFun_uncurry P W r)).sub measurable_const)

/-- Tonelli for the spatial additive mass `A_r(w)`. -/
theorem lintegral_mul_lintegral_addDens (P : Measure Ω) [SFinite P] (W : WN d → Ω → ℝ) (β : ℝ) {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    {w : Rd d → ℝ} (hwm : Measurable w) (r : ℝ) :
    ∫⁻ ω, Z ω * (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x)) ∂P =
      ∫⁻ x, ENNReal.ofReal (w x) * ∫⁻ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x) ∂P := by
  have hA := measurable_addDens_uncurry P W β r
  have hj : Measurable fun p : Ω × Rd d =>
      Z p.1 * (ENNReal.ofReal (w p.2) * ENNReal.ofReal (addDens d β (bandPathFun P W p.1) r p.2)) :=
    (hZ.comp measurable_fst).mul ((hwm.comp measurable_snd).ennreal_ofReal.mul hA.ennreal_ofReal)
  have h1 : ∀ ω, Z ω * ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x) =
      ∫⁻ x, Z ω * (ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x)) := fun ω =>
    (lintegral_const_mul _ (hwm.ennreal_ofReal.mul (hA.comp measurable_prodMk_left).ennreal_ofReal)).symm
  have h2 : ∀ x, ∫⁻ ω, Z ω * (ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x)) ∂P =
      ENNReal.ofReal (w x) * ∫⁻ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x) ∂P := fun x => by
    have hc : ∫⁻ ω, ENNReal.ofReal (w x) * (Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x)) ∂P =
        ENNReal.ofReal (w x) * ∫⁻ ω, Z ω * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x) ∂P :=
      lintegral_const_mul _ (hZ.mul (hA.comp measurable_prodMk_right).ennreal_ofReal)
    rw [← hc]
    exact lintegral_congr fun ω => by ring
  rw [lintegral_congr h1, lintegral_lintegral_swap hj.aemeasurable, lintegral_congr h2]

/-- **The additive martingale, `ℝ≥0∞` form**: `E[Z A_t(w)] = E[Z A_s(w)]` for `𝓕_s`-measurable `Z ≥ 0`. -/
theorem lintegral_mul_addMass_eq (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : Rd d → ℝ} (hwm : Measurable w) {Z : Ω → ℝ≥0∞} (hZ : Measurable[MinkowskiContent.Field.filt P W s] Z) :
    ∫⁻ ω, Z ω * (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) t x)) ∂P =
      ∫⁻ ω, Z ω * (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) s x)) ∂P := by
  have := hW.isProbabilityMeasure
  have hZ' : Measurable Z := hZ.mono (MinkowskiContent.Field.filt_le s) le_rfl
  rw [lintegral_mul_lintegral_addDens P W β hZ' hwm t, lintegral_mul_lintegral_addDens P W β hZ' hwm s]
  exact lintegral_congr fun x => by rw [lintegral_mul_addDens_eq hW hβd hs hst x hZ]

/-- `A_s(w)` is `𝓕_t`-strongly measurable for `s ≤ t`. -/
theorem stronglyMeasurable_addMass_filt (hW : IsWhiteNoise P W) (β : ℝ) {s t : ℝ} (hst : s ≤ t) {w : Rd d → ℝ}
    (hwm : Measurable w) :
    StronglyMeasurable[MinkowskiContent.Field.filt P W t]
      (fun ω => ∫ x, w x * addDens d β (bandPathFun P W ω) s x) := by
  have hX : Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ (MinkowskiContent.Field.filt P W t)]
      fun p : Rd d × Ω => ConformalDimension.Chaos.bandField P W s p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (m := MinkowskiContent.Field.filt P W t)
      (u := fun x ω => ConformalDimension.Chaos.bandField P W s x ω)
      (fun ω => (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))
      fun x => MinkowskiContent.Field.measurable_bandField_filt hW hst x
  exact @StronglyMeasurable.integral_prod_left (Rd d) Ω ℝ _ (MinkowskiContent.Field.filt P W t) volume _ _ _
    (fun x ω => w x * addDens d β (bandPathFun P W ω) s x)
    ((hwm.comp (@measurable_fst (Rd d) Ω _ (MinkowskiContent.Field.filt P W t))).mul
      (Real.measurable_exp.comp ((measurable_const.mul hX).sub measurable_const))).stronglyMeasurable

theorem integrable_mul_continuous_of_bdd {w g : Rd d → ℝ} (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hwc : HasCompactSupport w) (hg : Continuous g) : Integrable fun x => w x * g x := by
  have hwi : Integrable w := integrable_of_bdd_hasCompactSupport hwm hC hwc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1
    ((hwi.integrableOn (s := tsupport w)).mul_continuousOn hg.continuousOn hwc)
  exact (Function.support_mul_subset_left _ _).trans (subset_tsupport w)

theorem ofReal_integral_mul_addDens {w : Rd d → ℝ} (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) (r : ℝ) (ω : Ω) :
    ENNReal.ofReal (∫ x, w x * addDens d β (bandPathFun P W ω) r x) =
      ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_mul_continuous_of_bdd hwm hC hwc (continuous_addDens (continuous_bandPathFun ω r)))
    (ae_of_all _ fun x => mul_nonneg (hw0 x) (addDens_pos _ x).le)]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (hw0 x)

/-- `E A_r(w) = ∫ w` in `ℝ≥0∞` form (`r ≥ 0`). -/
theorem lintegral_ofReal_addMass (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {r : ℝ} (hr : 0 ≤ r) {w : Rd d → ℝ}
    (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, w x * addDens d β (bandPathFun P W ω) r x) ∂P = ENNReal.ofReal (∫ x, w x) := by
  have := hW.isProbabilityMeasure
  have h1 := lintegral_mul_addMass_eq hW hβd le_rfl hr hwm (Z := fun _ => 1) measurable_const
  simp only [one_mul] at h1
  simp_rw [ofReal_integral_mul_addDens hwm hw0 hC hwc r]
  rw [h1]
  have h0 : ∀ ω x, addDens d β (bandPathFun P W ω) 0 x = 1 := fun ω x => by
    simp [addDens, bandPathFun, ConformalDimension.Chaos.bandField_of_nonpos le_rfl]
  simp only [h0, ENNReal.ofReal_one, mul_one, lintegral_const, measure_univ]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd_hasCompactSupport hwm hC hwc) (ae_of_all _ hw0)]

/-- **The additive martingale** (node `MK:thm10.2#additive-martingale`, MK l. 1477): for every bounded compactly supported
Borel `w ≥ 0` and `0 ≤ s ≤ t`, `E[A_t(w) | 𝓕_s] = A_s(w)`, `A_t(w) ≥ 0` and `E A_t(w) = ∫ w`. -/
theorem additive_martingale (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    condExp (MinkowskiContent.Field.filt P W s) P (fun ω => ∫ x, w x * addDens d β (bandPathFun P W ω) t x)
        =ᵐ[P] (fun ω => ∫ x, w x * addDens d β (bandPathFun P W ω) s x) ∧
      (∀ ω, 0 ≤ ∫ x, w x * addDens d β (bandPathFun P W ω) t x) ∧
      ∫ ω, (∫ x, w x * addDens d β (bandPathFun P W ω) t x) ∂P = ∫ x, w x := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hwb
  set A : ℝ → Ω → ℝ := fun r ω => ∫ x, w x * addDens d β (bandPathFun P W ω) r x with hA
  have hnn : ∀ r ω, 0 ≤ A r ω := fun r ω =>
    integral_nonneg fun x => mul_nonneg (hw0 x) (addDens_pos _ x).le
  have hmeas : ∀ r, Measurable (A r) := fun r =>
    (stronglyMeasurable_addMass_filt hW β le_rfl hwm).measurable.mono (MinkowskiContent.Field.filt_le r) le_rfl
  have hint : ∀ r, 0 ≤ r → Integrable (A r) P := fun r hr => by
    refine ⟨(hmeas r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn r))).2 ?_⟩
    rw [lintegral_ofReal_addMass hW hβd hr hwm hw0 hC hwc]
    exact ENNReal.ofReal_lt_top
  have hset : ∀ r, 0 ≤ r → ∀ S : Set Ω, MeasurableSet S →
      ∫ ω in S, A r ω ∂P = (∫⁻ ω, S.indicator 1 ω *
        (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (addDens d β (bandPathFun P W ω) r x)) ∂P).toReal := by
    intro r hr S hS
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn r)) (hmeas r).aestronglyMeasurable,
      ← lintegral_indicator hS]
    congr 1
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ S
    · simp [h, hA, ofReal_integral_mul_addDens hwm hw0 hC hwc]
    · simp [h]
  refine ⟨(ae_eq_condExp_of_forall_setIntegral_eq (MinkowskiContent.Field.filt_le s) (hint t (hs.trans hst))
    (fun S _ _ => (hint s hs).integrableOn) (fun S hS _ => ?_)
    (stronglyMeasurable_addMass_filt hW β le_rfl hwm).aestronglyMeasurable).symm, hnn t, ?_⟩
  · have hS' : MeasurableSet S := MinkowskiContent.Field.filt_le s S hS
    rw [hset s hs S hS', hset t (hs.trans hst) S hS',
      lintegral_mul_addMass_eq hW hβd hs hst hwm (Z := S.indicator 1) (Measurable.indicator measurable_const hS)]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn t)) (hmeas t).aestronglyMeasurable,
      lintegral_ofReal_addMass hW hβd (hs.trans hst) hwm hw0 hC hwc,
      ENNReal.toReal_ofReal (integral_nonneg hw0)]

/-- **The survival bound** (node `MK:thm10.2#survival-bound`, MK l. 1471–1474): for `a, t > 0` and any `B`,
`E ∫_B 1{t < τ_a(x)} A_t(dx) = Leb(B) · P^{(0)}_a(τ > t) ≤ Leb(B) · min(1, 2a/√t)`. -/
theorem lintegral_killedAddDens_le (hW : IsWhiteNoise P W) (hβd : β ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (B : Set (Rd d)) :
    ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x)) ∂P =
        volume B * ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (MinkowskiContent.Killed.killedDens t a z) ∧
      ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x)) ∂P ≤
        volume B * ENNReal.ofReal (min 1 (2 * a / √t)) := by
  have := hW.isProbabilityMeasure
  have hm : Measurable fun p : Ω × Rd d => ENNReal.ofReal (killedAddDens d β a (bandPathFun P W p.1) t p.2) :=
    (measurable_killedAddDens_uncurry hβd a ht.le).ennreal_ofReal
  have heq : ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x)) ∂P =
      volume B * ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (MinkowskiContent.Killed.killedDens t a z) := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ x in B, ∫⁻ ω, ENNReal.ofReal (killedAddDens d β a (bandPathFun P W ω) t x) ∂P
        = ∫⁻ x in B, ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (MinkowskiContent.Killed.killedDens t a z) :=
          lintegral_congr fun x => lintegral_killedAddDens_eq hW hβd ha ht x
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq, ENNReal.ofReal_min, ENNReal.ofReal_one]
  gcongr
  exact le_min (lintegral_killedDens_le_one ht a) (lintegral_killedDens_le ht ha.le)

end Additive

/-! ### D.6 Theorem 10.2 (node `MK:thm10.2`), conditional on BAR -/

section Thm102

variable {Ω : Type} [MeasurableSpace Ω]

set_option linter.unusedVariables false in
/-- **Theorem 10.2 at `δ = 0`** (node `MK:thm10.2`, MK l. 1422–1490), conditional on BAR: a measurable, everywhere
locally finite random measure `M` with, almost surely, `D_t → M` and `A_t → 0` vaguely; `M(N) = 0` a.s. for each fixed
Lebesgue-null `N`; `P[M(g) > 0] > 0`; and (10.5) on `E_a(K)`, both as measures (`M|_K = ν^a|_K` for every barrier limit
`ν^a`) and in the `H`-form at bounded Borel tests. -/
theorem thm10_2_of
    (hBAR : ∀ {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      (∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω)) ∧
      (∀ N : Set (Rd d), volume N = 0 → ∀ᵐ ω ∂P, M ω N = 0) ∧
      (∀ (g : Rd d → ℝ≥0∞) (K : Set (Rd d)), IsCompact K → Measurable g → (∀ x, g x ≤ 1) →
        (∀ x ∉ K, g x = 0) → 0 < ∫⁻ x, g x → 0 < P {ω | 0 < ∫⁻ x, g x ∂(M ω)}) ∧
      (∀ a : ℝ, 0 < a → ∀ ν : Ω → Measure (Rd d), (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) →
        ∀ K : Set (Rd d), IsCompact K →
          ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K → (M ω).restrict K = (ν ω).restrict K) ∧
      (∀ a : ℝ, 0 < a → ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf →
        ∀ K : Set (Rd d), IsCompact K → ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) →
          (∀ x ∉ K, w x = 0) → ∀ᵐ ω ∂P, ω ∈ MinkowskiContent.Chaos.barrier P W β a K →
            ∫ x, w x ∂(M ω) = Real.exp (β * a) * Hinf w ω) := by
  obtain ⟨M, hMm, hMlf, hM⟩ := exists_critMeasure_of hBAR d β hd hβ hβd P W hW
  have hM' : ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) := hM.mono fun ω h => h.1
  exact ⟨M, hMm, hMlf, hM, fun N hN => ae_measure_null_of hBAR hd hβ hβd hW hM' hN,
    fun g K hK hg hg1 hgK hpos => prob_pos_lintegral_of hBAR hd hβ hβd hW hM' hK hg hg1 hgK hpos,
    fun a ha ν hν K hK => ae_restrict_eq_of_mem_barrier_of hBAR hd hβ hβd hW hM' ha hν hK,
    fun a ha Hinf hH K hK w hwm hwb hwK =>
      ae_integral_eq_harmLim_of_mem_barrier_of hBAR hd hβ hβd hW hM' ha hH hK hwm hwb hwK⟩

end Thm102

end CriticalCase.Chaos
