import CriticalCase.CD.Deficit.Tilt
import CriticalCase.Chaos.CDFactsPlug
import CriticalCase.CD.Deficit.SumPlug
import ConformalDimension.BallMass.Perturb
import ConformalDimension.Chaos.NormCov
import HigherDimLQGMetric.Sharp.W3Geom

/-!
# Packet P62: Proposition 6.2 at criticality (CD l. 951–1018; blueprint `CD-C.md` §4.3; plan `planning/PACKETS-CD.md`)

White-noise form: `h̄ = ConformalDimension.Chaos.hbar P W` (the normalized white-noise field), `D(h̄)` a strong metric at
`(ξ, Q = γ = √(2d))`, `M` the critical derivative chaos (`IsCritLimit` of the band path). For every compact `K` and every
`q₀ > γ/ξ`, almost surely `M(B^{D(h̄)}_r(x)) ≥ c r^{q₀}` for `x ∈ K`, `0 < r < r₀` (CD (6.8)), and the bound persists for
`h̄ + f`, `f` continuous, with `M_{h̄+f} = e^{γ f} M` (CD l. 954).

**Route (CD l. 984–1016, the interpolation chain).** The blueprint's MSV application (CD-C §4.2, "Application") only
bounds `D(c, x)` for `x` in the half ball `B̄(c, ρ/2)`; `ConformalDimension.BallMass.ballMass_of_dist_le` needs every
`x ∈ B(c, ρ)` (see the report, flaw B-1). The file therefore follows CD's own chain:
* `internal_le_of_descent` (deterministic): the descent of `HigherDimLQGMetric.internalDiam_le_of_multiscale` along a
  chain of centres that *moves* (scales kept or halved, steps `≤ r/16`), linked by the public HDM lemma
  `HigherDimLQGMetric.w3_link_nearby_across`;
* the interpolation cone `y_k = z + q^k (c − z)`, `q = 2^{-1/512}`, rounded to the level-`(m₀ + ⌊k/512⌋)` grid
  (`coneCtr`); all its grid points at level `L` lie within `17 · 2^{-L}` of the target `z`, so its budgets
  `C M(B(c, ρ))^ϑ e^{-η V(L log 2, ·)}` sum to at most `1024` times SUM's cell-chain sum at `z` (`tsum_cone_le`);
* `internal_le_of_cone`: two cones from the common first crossing give `D(c, z; B(c, ρ)) ≤ 5120 A C M(B(c, ρ))^ϑ` for
  every `z ∈ B(c, ρ)`;
* `ae_internal_le_of`: on one almost-sure event (GB's grid bound, SUM's chain sums, the length property), this holds for
  all small balls in a box; `prop62_crit_of` then applies `ballMass_of_dist_le` with `ϑ = 1/q₀`.

**Early start (plan rule D-6, ruling CR16).** GB's headline `BallMass.ae_gridBoundV` has not landed. Every theorem
that needs it takes GB's plan headline (`planning/PACKETS-CD.md`, card GB, at `Ω : Type`, ruling CR17) as the single
`Prop` binder `hGB`, with `BallMass.GridBoundV` unfolded to its definition (`planning/drafts/PLAN-CD/ProbeA.lean:154`,
identical to GB's `CriticalCase/CD/BallMass/GridBoundV.lean`, which is still being written and is not imported). GB's
headline therefore plugs in by definitional unfolding. Landed inputs are used directly (ruling CR17):
* SUM `Deficit.ae_tsum_cellDeficit_le` (`CriticalCase/CD/Deficit/SumPlug.lean`);
* CH-CD `CriticalCase.Chaos.ae_forall_isCritLimit_add` (`CDFactsPlug.lean`);
* the strong-metric properties `hD.length`, `hD.weyl`;
* `ConformalDimension.BallMass.ballMass_of_dist_le`, `ballMass_weyl`, `exists_uniform_radius`.

MSV's headline is not needed (flaw B-1). No node is closed here.

Nodes: `cd.s6.1.local-transfer` (`BallMass.localTransfer`, unconditional), `cd.prop.6.2#topology-compatibility`
(`BallMass.topologyCompat`, deterministic), `cd.prop.6.2#pathwise-choice` (`BallMass.pathwiseChoice_of`),
`cd.prop.6.2#internal-diameter` (`BallMass.internalDiam_of`), `cd.prop.6.2#ball-mass-X` (`BallMass.ballMassX_of`),
`cd.prop.6.2#weyl-transfer` (`BallMass.weylTransfer_of`), `cd.prop.6.2` (`BallMass.prop62_node_of`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric
open ConformalDimension.BallMass (sc sc_pos sc_anti sc_add sc_eq_exp bmGrid bmRound bmRound_mem
  norm_sub_bmRound_le)

namespace CriticalCase.CD

variable {d : ℕ}

namespace BallMass

/-! ### The summable chain towards a point (copy of the private HDM/MSV helper) -/

private theorem p62_chain_limit {X : Type*} [TopologicalSpace X] (δ : X → X → ℝ≥0∞)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (a : ℕ → X) (z : X) (hself : δ (a 0) (a 0) = 0)
    (hcont : ContinuousAt (fun p : X × X => δ p.1 p.2) (a 0, z)) (ha : Tendsto a atTop (𝓝 z))
    (B : ℕ → ℝ≥0∞) (hB0 : Tendsto B atTop (𝓝 0))
    (hstep : ∀ n, δ (a n) (a (n + 1)) ≤ B n + B (n + 1)) :
    δ (a 0) z ≤ 2 * ∑' n, B n := by
  have hchain : ∀ n, δ (a 0) (a n) ≤ 2 * (∑ i ∈ Finset.range n, B i) + B n := by
    intro n
    induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
        rw [hself]
        exact bot_le
    | succ n ih =>
        calc δ (a 0) (a (n + 1)) ≤ δ (a 0) (a n) + δ (a n) (a (n + 1)) := htri _ _ _
          _ ≤ (2 * (∑ i ∈ Finset.range n, B i) + B n) + (B n + B (n + 1)) := add_le_add ih (hstep n)
          _ = 2 * (∑ i ∈ Finset.range (n + 1), B i) + B (n + 1) := by
            rw [Finset.sum_range_succ]
            ring
  have hbound : ∀ n, δ (a 0) (a n) ≤ 2 * (∑' i, B i) + B n := by
    intro n
    have hsumle : (∑ i ∈ Finset.range n, B i) ≤ ∑' i, B i := ENNReal.sum_le_tsum (Finset.range n)
    have hmul : (2 : ℝ≥0∞) * (∑ i ∈ Finset.range n, B i) ≤ 2 * (∑' i, B i) :=
      mul_le_mul_of_nonneg_left hsumle (by norm_num)
    exact (hchain n).trans (add_le_add hmul le_rfl)
  have hlimδ : Tendsto (fun n => δ (a 0) (a n)) atTop (𝓝 (δ (a 0) z)) :=
    hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds ha)
  have hlimB : Tendsto (fun n => 2 * (∑' i, B i) + B n) atTop (𝓝 (2 * ∑' i, B i)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hB0)
  exact le_of_tendsto_of_tendsto hlimδ hlimB (Eventually.of_forall hbound)

/-- **Descent along a chain of centres** (deterministic). Centres `v k` with scales `r k` (each step keeps or halves the
scale and moves the centre by at most `r k / 16`), the balls `B̄(v k, 2 r k)` inside the open set `U`, around costs
`≤ b k` and crossing paths `P k` of the annuli `A(v k; r k/8, r k)` of length `≤ b k`: if `v k → z`, `r k → 0` and the
budgets are summable, then some point of the first crossing is within internal distance `2 (∑ b + ∑ η)` of `z`
(`η k > 0` are the slacks of the near-optimal around paths). This generalizes the descent of
`HigherDimLQGMetric.internalDiam_le_of_multiscale` (the chain `w n` near a fixed point at the uniform scales `ρ 0 / 2^n`)
to chains that move: CD l. 985–1002 (the interpolation chain `y_j = x + e^{-j}(c − x)`). -/
theorem internal_le_of_descent (D : ContMetric d) (hDl : D.IsLength) {U : Set (Rd d)} (hU : IsOpen U)
    (v : ℕ → Rd d) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hrlo : ∀ k, r k / 2 ≤ r (k + 1))
    (hrhi : ∀ k, r (k + 1) ≤ r k) (hvv : ∀ k, ‖v k - v (k + 1)‖ ≤ r k / 16)
    (hball : ∀ k, closedBall (v k) (2 * r k) ⊆ U)
    (b η : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k) (hη : ∀ k, 0 < η k) (hbs : Summable b) (hηs : Summable η)
    (haround : ∀ k, aroundDist D (v k) (3 * r k / 16) (3 * r k / 8) ≤ ENNReal.ofReal (b k))
    (P : ℕ → ℝ → Rd d) (hPc : ∀ k, ContinuousOn (P k) (Icc 0 1))
    (hP0 : ∀ k, P k 0 ∈ sphere (v k) (r k / 8)) (hP1 : ∀ k, P k 1 ∈ sphere (v k) (r k))
    (hPin : ∀ k, MapsTo (P k) (Icc 0 1) (ann (v k) (r k / 16) (2 * r k)))
    (hPlen : ∀ k, D.len (P k) 0 1 ≤ ENNReal.ofReal (b k))
    {z : Rd d} (hzU : z ∈ U) (hvz : Tendsto v atTop (𝓝 z)) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ s ∈ Icc (0 : ℝ) 1, D.internal U (P 0 s) z ≤ 2 * ENNReal.ofReal (∑' k, b k + ∑' k, η k) := by
  classical
  let B : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (b k + η k)
  have hann : ∀ k, ann (v k) (r k / 16) (2 * r k) ⊆ U := fun k x hx =>
    hball k (by rw [mem_closedBall, dist_eq_norm]; exact hx.2.le)
  have hlink : ∀ k, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      D.internal U (P k s) (P (k + 1) t) ≤ B k := by
    intro k
    obtain ⟨s, hs, t, ht, h⟩ := w3_link_nearby_across D (hr k) (hη k) (hrlo k) (hrhi k) (hvv k) (hball k)
      (haround k) (hPc k) (hPc (k + 1)) (hP0 k) (hP1 k) (hP0 (k + 1)) (hP1 (k + 1))
    exact ⟨s, hs, t, ht, by simpa only [B, ENNReal.ofReal_add (hb0 k) (hη k).le] using h⟩
  choose s hs t ht hst using hlink
  let a : ℕ → Rd d := fun k => P k (s k)
  have haU : ∀ k, a k ∈ U := fun k => hann k (hPin k (hs k))
  have hpath : ∀ k {u w : ℝ}, u ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 →
      D.internal U (P k u) (P k w) ≤ ENNReal.ofReal (b k) := fun k u w hu hw =>
    (w3_internal_le_path_len D (hPc k) (fun _ hx => hann k (hPin k hx)) hu hw).trans (hPlen k)
  have hstep : ∀ k, D.internal U (a k) (a (k + 1)) ≤ B k + B (k + 1) := by
    intro k
    have h2 : D.internal U (P (k + 1) (t k)) (a (k + 1)) ≤ B (k + 1) :=
      (hpath (k + 1) (ht k) (hs (k + 1))).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hη (k + 1)).le))
    exact (D.internal_triangle U _ _ _).trans (add_le_add (hst k) h2)
  have hanear : ∀ k, dist (a k) z ≤ 2 * r k + dist (v k) z := by
    intro k
    have hp := hPin k (hs k)
    have h1 : dist (a k) (v k) < 2 * r k := by simpa only [a, dist_eq_norm] using hp.2
    linarith [dist_triangle (a k) (v k) z]
  have halim : Tendsto a atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have h1 : Tendsto (fun k => 2 * r k + dist (v k) z) atTop (𝓝 0) := by
      have := (hr0.const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 hvz)
      simpa using this
    exact squeeze_zero (fun k => dist_nonneg) hanear h1
  have hcont : ContinuousAt (fun q : Rd d × Rd d => D.internal U q.1 q.2) (a 0, z) :=
    ((D.continuousOn_internal hDl hU) (a 0, z) ⟨haU 0, hzU⟩).continuousAt
      ((hU.prod hU).mem_nhds ⟨haU 0, hzU⟩)
  have hsum : Summable (fun k => b k + η k) := hbs.add hηs
  have hnn : ∀ k, 0 ≤ b k + η k := fun k => add_nonneg (hb0 k) (hη k).le
  have hBeq : (∑' k, B k) = ENNReal.ofReal (∑' k, (b k + η k)) :=
    (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
  refine ⟨s 0, hs 0, ?_⟩
  have := p62_chain_limit (fun x y => D.internal U x y) (D.internal_triangle U) a z
    (D.internal_self (haU 0)) hcont halim B hB0 hstep
  rwa [hBeq, hbs.tsum_add hηs] at this

/-! ### The interpolation cone `y_k = z + q^k (c − z)`, `q = 2^{-1/512}` -/

/-- The ratio `q = 2^{-1/512}` of the interpolation cone (512 points per dyadic level). -/
def coneQ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 512)

theorem coneQ_pos : 0 < coneQ := Real.rpow_pos_of_pos (by norm_num) _

theorem coneQ_lt_one : coneQ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem coneQ_pow_512 : coneQ ^ 512 = 1 / 2 := by
  unfold coneQ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem one_sub_coneQ_le : 1 - coneQ ≤ 1 / 512 := by
  have h1 : coneQ = Real.exp (Real.log (1 / 2) * (1 / 512)) := by
    unfold coneQ; rw [Real.rpow_def_of_pos (by norm_num)]
  have h2 := Real.add_one_le_exp (Real.log (1 / 2) * (1 / 512))
  have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h4 := Real.log_two_lt_d9
  rw [h1]
  rw [h3] at h2 ⊢
  linarith

/-- `q^k` lies between `2^{-(⌊k/512⌋ + 1)}` and `2^{-⌊k/512⌋}`. -/
theorem coneQ_pow_le (k : ℕ) : coneQ ^ k ≤ (1 / 2 : ℝ) ^ (k / 512) := by
  have hk : k = 512 * (k / 512) + k % 512 := (Nat.div_add_mod k 512).symm
  conv_lhs => rw [hk, pow_add, pow_mul, coneQ_pow_512]
  have : coneQ ^ (k % 512) ≤ 1 := pow_le_one₀ coneQ_pos.le coneQ_lt_one.le
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k / 512) := by positivity
  nlinarith

theorem le_coneQ_pow (k : ℕ) : (1 / 2 : ℝ) ^ (k / 512) / 2 ≤ coneQ ^ k := by
  have hk : k = 512 * (k / 512) + k % 512 := (Nat.div_add_mod k 512).symm
  conv_rhs => rw [hk, pow_add, pow_mul, coneQ_pow_512]
  have hlt : k % 512 ≤ 512 := (Nat.mod_lt k (by norm_num)).le
  have : (1 / 2 : ℝ) ≤ coneQ ^ (k % 512) := by
    rw [← coneQ_pow_512]
    exact pow_le_pow_of_le_one coneQ_pos.le coneQ_lt_one.le hlt
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k / 512) := by positivity
  nlinarith

/-- The `k`-th interpolation point from `c` towards `z`. -/
def conePt (c z : Rd d) (k : ℕ) : Rd d := z + coneQ ^ k • (c - z)

/-- Its dyadic level: `m₀ + ⌊k/512⌋`. -/
def coneLev (m₀ k : ℕ) : ℕ := m₀ + k / 512

theorem conePt_zero (c z : Rd d) : conePt c z 0 = c := by simp [conePt]

theorem norm_conePt_sub_target (c z : Rd d) (k : ℕ) : ‖conePt c z k - z‖ = coneQ ^ k * ‖c - z‖ := by
  rw [conePt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (pow_nonneg coneQ_pos.le k)]

theorem norm_conePt_sub_center (c z : Rd d) (k : ℕ) :
    ‖conePt c z k - c‖ = (1 - coneQ ^ k) * ‖c - z‖ := by
  have h : conePt c z k - c = (1 - coneQ ^ k) • (z - c) := by
    rw [conePt, sub_smul, one_smul, smul_sub, smul_sub]; abel
  rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ coneQ_pos.le coneQ_lt_one.le)),
    norm_sub_rev]

theorem norm_conePt_sub_succ (c z : Rd d) (k : ℕ) :
    ‖conePt c z k - conePt c z (k + 1)‖ ≤ coneQ ^ k * ‖c - z‖ / 512 := by
  have h : conePt c z k - conePt c z (k + 1) = (coneQ ^ k * (1 - coneQ)) • (c - z) := by
    rw [conePt, conePt, pow_succ]; rw [mul_sub, mul_one, sub_smul]; abel
  rw [h, norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg coneQ_pos.le k)
    (sub_nonneg.2 coneQ_lt_one.le))]
  have h1 := one_sub_coneQ_le
  have h2 : 0 ≤ coneQ ^ k * ‖c - z‖ := mul_nonneg (pow_nonneg coneQ_pos.le k) (norm_nonneg _)
  nlinarith [pow_nonneg coneQ_pos.le k, norm_nonneg (c - z)]

theorem sc_coneLev (m₀ k : ℕ) : sc (coneLev m₀ k) = sc m₀ * (1 / 2 : ℝ) ^ (k / 512) := by
  rw [coneLev, sc_add, div_eq_mul_one_div, one_div_pow]

theorem sc_coneLev_ge (m₀ k : ℕ) : sc m₀ * coneQ ^ k ≤ sc (coneLev m₀ k) := by
  rw [sc_coneLev]
  exact mul_le_mul_of_nonneg_left (coneQ_pow_le k) (sc_pos m₀).le

theorem sc_coneLev_le (m₀ k : ℕ) : sc (coneLev m₀ k) ≤ 2 * sc m₀ * coneQ ^ k := by
  rw [sc_coneLev]
  have := le_coneQ_pow k
  have h0 := (sc_pos m₀).le
  nlinarith

theorem coneLev_le_succ (m₀ k : ℕ) : coneLev m₀ k ≤ coneLev m₀ (k + 1) := by
  unfold coneLev; omega

theorem coneLev_succ_le (m₀ k : ℕ) : coneLev m₀ (k + 1) ≤ coneLev m₀ k + 1 := by
  unfold coneLev; omega

theorem sc_coneLev_succ_le (m₀ k : ℕ) : sc (coneLev m₀ (k + 1)) ≤ sc (coneLev m₀ k) :=
  sc_anti (coneLev_le_succ m₀ k)

theorem half_sc_coneLev_le (m₀ k : ℕ) : sc (coneLev m₀ k) / 2 ≤ sc (coneLev m₀ (k + 1)) := by
  rw [← ConformalDimension.BallMass.sc_succ]
  exact sc_anti (coneLev_succ_le m₀ k)

/-- The level-`(m₀ + ⌊k/512⌋)` grid point nearest to the `k`-th interpolation point. -/
def coneCtr (R : ℝ) (m₀ : ℕ) (c z : Rd d) (k : ℕ) : Rd d := bmRound d R (coneLev m₀ k) (conePt c z k)

section ConeGeom

variable [NeZero d] {c z : Rd d} {ρ R : ℝ} {m₀ : ℕ}

omit [NeZero d] in
theorem coneCtr_zero (R : ℝ) (m₀ : ℕ) (c z : Rd d) : coneCtr R m₀ c z 0 = bmRound d R m₀ c := by
  simp [coneCtr, conePt_zero, coneLev]

omit [NeZero d] in
theorem norm_conePt_le (hzc : ‖z - c‖ < ρ) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) : ‖conePt c z k‖ ≤ R := by
  have h1 := norm_conePt_sub_center c z k
  have h2 : (1 - coneQ ^ k) * ‖c - z‖ ≤ ρ := by
    have hq0 : 0 ≤ coneQ ^ k := pow_nonneg coneQ_pos.le k
    have hq1 : coneQ ^ k ≤ 1 := pow_le_one₀ coneQ_pos.le coneQ_lt_one.le
    rw [norm_sub_rev] at hzc
    nlinarith [norm_nonneg (c - z)]
  have h3 := norm_sub_norm_le (conePt c z k) c
  linarith

theorem coneCtr_mem (hzc : ‖z - c‖ < ρ) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) :
    coneCtr R m₀ c z k ∈ bmGrid d R (coneLev m₀ k) :=
  bmRound_mem _ (norm_conePt_le hzc hcR k)

theorem norm_conePt_sub_coneCtr (hzc : ‖z - c‖ < ρ) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) :
    ‖conePt c z k - coneCtr R m₀ c z k‖ ≤ sc (coneLev m₀ k) / 128 :=
  norm_sub_bmRound_le _ (norm_conePt_le hzc hcR k)

omit [NeZero d] in
/-- `q^k ‖c − z‖ ≤ 16 r_k` for the level scale `r_k = 2^{-(m₀ + ⌊k/512⌋)}`. -/
theorem coneQ_pow_mul_le (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (k : ℕ) :
    coneQ ^ k * ‖c - z‖ ≤ 16 * sc (coneLev m₀ k) := by
  have h1 := sc_coneLev_ge m₀ k
  have hq0 : 0 ≤ coneQ ^ k := pow_nonneg coneQ_pos.le k
  rw [norm_sub_rev] at hzc
  have h2 : coneQ ^ k * ‖c - z‖ ≤ coneQ ^ k * ρ := mul_le_mul_of_nonneg_left hzc.le hq0
  nlinarith

theorem closedBall_coneCtr_subset (hzc : ‖z - c‖ < ρ) (hsc2 : sc m₀ < ρ / 8) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) :
    closedBall (coneCtr R m₀ c z k) (2 * sc (coneLev m₀ k)) ⊆ ball c ρ := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_ball, dist_eq_norm]
  have h1 := norm_conePt_sub_coneCtr (m₀ := m₀) hzc hcR k
  have h2 := norm_conePt_sub_center c z k
  have h3 := sc_coneLev_le m₀ k
  have hq0 : 0 < coneQ ^ k := pow_pos coneQ_pos k
  have hq1 : coneQ ^ k ≤ 1 := pow_le_one₀ coneQ_pos.le coneQ_lt_one.le
  have h4 : 2 * sc m₀ * coneQ ^ k < ρ / 4 * coneQ ^ k := by nlinarith
  have h5 : (1 - coneQ ^ k) * ‖c - z‖ ≤ (1 - coneQ ^ k) * ρ := by
    rw [norm_sub_rev] at hzc
    exact mul_le_mul_of_nonneg_left hzc.le (by linarith)
  have t1 := norm_sub_le_norm_sub_add_norm_sub y (coneCtr R m₀ c z k) (conePt c z k)
  have t2 := norm_sub_le_norm_sub_add_norm_sub y (conePt c z k) c
  have e1 : ‖coneCtr R m₀ c z k - conePt c z k‖ = ‖conePt c z k - coneCtr R m₀ c z k‖ := norm_sub_rev _ _
  have hρq : 0 < ρ * coneQ ^ k := by
    have : 0 < ρ := by have := sc_pos m₀; linarith
    positivity
  nlinarith

theorem norm_coneCtr_sub_succ (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) :
    ‖coneCtr R m₀ c z k - coneCtr R m₀ c z (k + 1)‖ ≤ sc (coneLev m₀ k) / 16 := by
  have h1 := norm_conePt_sub_coneCtr (m₀ := m₀) hzc hcR k
  have h2 := norm_conePt_sub_coneCtr (m₀ := m₀) hzc hcR (k + 1)
  have h3 := norm_conePt_sub_succ c z k
  have h4 := coneQ_pow_mul_le hzc hsc1 k
  have h5 := sc_coneLev_succ_le m₀ k
  have t1 := norm_sub_le_norm_sub_add_norm_sub (coneCtr R m₀ c z k) (conePt c z k) (conePt c z (k + 1))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (coneCtr R m₀ c z k) (conePt c z (k + 1))
    (coneCtr R m₀ c z (k + 1))
  have e1 : ‖coneCtr R m₀ c z k - conePt c z k‖ = ‖conePt c z k - coneCtr R m₀ c z k‖ := norm_sub_rev _ _
  have h6 := sc_pos (coneLev m₀ k)
  linarith

theorem norm_target_sub_coneCtr (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hcR : ‖c‖ + ρ ≤ R) (k : ℕ) :
    ‖z - coneCtr R m₀ c z k‖ ≤ 17 * sc (coneLev m₀ k) := by
  have h1 := norm_conePt_sub_coneCtr (m₀ := m₀) hzc hcR k
  have h2 := norm_conePt_sub_target c z k
  have h4 := coneQ_pow_mul_le hzc hsc1 k
  have htri : ‖z - coneCtr R m₀ c z k‖ ≤ ‖z - conePt c z k‖ + ‖conePt c z k - coneCtr R m₀ c z k‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have e1 : ‖z - conePt c z k‖ = ‖conePt c z k - z‖ := norm_sub_rev _ _
  have h5 := (sc_pos (coneLev m₀ k)).le
  linarith

theorem tendsto_sc_coneLev (m₀ : ℕ) : Tendsto (fun k => sc (coneLev m₀ k)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2 * sc m₀ * coneQ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one coneQ_pos.le coneQ_lt_one).const_mul (2 * sc m₀)
  exact squeeze_zero (fun k => (sc_pos _).le) (fun k => sc_coneLev_le m₀ k) h

theorem tendsto_coneCtr (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hcR : ‖c‖ + ρ ≤ R) :
    Tendsto (coneCtr R m₀ c z) atTop (𝓝 z) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have h : Tendsto (fun k => 17 * sc (coneLev m₀ k)) atTop (𝓝 0) := by
    simpa using (tendsto_sc_coneLev m₀).const_mul 17
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) h
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_target_sub_coneCtr hzc hsc1 hcR k

end ConeGeom

/-! ### Summing the budgets of the cone along SUM's cell chain -/

/-- `∑_k g(⌊k/512⌋) = 512 ∑_j g(j)`. -/
private theorem p62_tsum_div512 (g : ℕ → ℝ≥0∞) : ∑' k, g (k / 512) = 512 * ∑' j, g j := by
  have h1 : ∑' k, g (k / 512) = ∑' p : ℕ × Fin 512, g p.1 :=
    (Nat.divModEquiv 512).tsum_eq (fun p => g p.1)
  rw [h1, ENNReal.tsum_prod (f := fun j (_ : Fin 512) => g j), ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem p62_strictMono_floor_log2 {m₀ m : ℕ} (hm : m ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊) (δ : ℕ) :
    StrictMono (fun i : ℕ => ⌊((m₀ + (2 * i + δ) : ℕ) : ℝ) * Real.log 2⌋₊ - m) := by
  have hl2 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine strictMono_nat_of_lt_succ fun i => ?_
  set a : ℝ := ((m₀ + (2 * i + δ) : ℕ) : ℝ) * Real.log 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hb : ((m₀ + (2 * (i + 1) + δ) : ℕ) : ℝ) * Real.log 2 = a + 2 * Real.log 2 := by
    rw [ha]; push_cast; ring
  have hma : m ≤ ⌊a⌋₊ := hm.trans (Nat.floor_le_floor
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right m₀ _)) hl0.le))
  have hf : ⌊a⌋₊ + 1 ≤ ⌊a + 2 * Real.log 2⌋₊ := by
    rw [← Nat.floor_add_one ha0]
    exact Nat.floor_le_floor (by linarith)
  show ⌊a⌋₊ - m < ⌊((m₀ + (2 * (i + 1) + δ) : ℕ) : ℝ) * Real.log 2⌋₊ - m
  rw [hb]
  omega

/-- The dyadic times `L log 2` (`L ≥ m₀`) hit each unit interval at most twice. -/
private theorem p62_tsum_floor_log2_le {m₀ m : ℕ} (hm : m ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊) (F : ℕ → ℝ≥0∞) :
    ∑' j, F (⌊((m₀ + j : ℕ) : ℝ) * Real.log 2⌋₊ - m) ≤ 2 * ∑' n, F n := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable, two_mul]
  refine add_le_add ?_ ?_
  · have h := ENNReal.tsum_comp_le_tsum_of_injective (p62_strictMono_floor_log2 hm 0).injective F
    simpa only [add_zero] using h
  · exact ENNReal.tsum_comp_le_tsum_of_injective (p62_strictMono_floor_log2 hm 1).injective F

/-- The cone budgets are bounded by SUM's cell-chain sum at the target (`C₀ = 17`). -/
theorem tsum_cone_le [NeZero d] {V : ℝ → Rd d → ℝ} {η R ρ : ℝ} {c y : Rd d} {m₀ m : ℕ}
    (hyc : ‖y - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hcR : ‖c‖ + ρ ≤ R)
    (hm : m ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊) :
    ∑' k, ENNReal.ofReal (Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c y k))) ≤
      1024 * ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1),
        ⨆ y' ∈ closedBall y (17 * Real.exp (-(m + n : ℕ))), ENNReal.ofReal (Real.exp (-η * V t y')) := by
  set F : ℕ → ℝ≥0∞ := fun n => ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1),
    ⨆ y' ∈ closedBall y (17 * Real.exp (-(m + n : ℕ))), ENNReal.ofReal (Real.exp (-η * V t y')) with hF
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ k, ENNReal.ofReal (Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c y k))) ≤
      F (⌊((m₀ + k / 512 : ℕ) : ℝ) * Real.log 2⌋₊ - m) := by
    intro k
    set a : ℝ := ((coneLev m₀ k : ℕ) : ℝ) * Real.log 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have hma : m ≤ ⌊a⌋₊ := hm.trans (Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right m₀ (k / 512))) hl0.le))
    have hmn : m + (⌊a⌋₊ - m) = ⌊a⌋₊ := Nat.add_sub_cancel' hma
    have hidx : ⌊((m₀ + k / 512 : ℕ) : ℝ) * Real.log 2⌋₊ = ⌊a⌋₊ := rfl
    rw [hidx, hF]
    simp only
    refine le_iSup₂_of_le a ?_ (le_iSup₂_of_le (coneCtr R m₀ c y k) ?_ le_rfl)
    · rw [hmn]
      refine ⟨Nat.floor_le ha0, ?_⟩
      have h1 := (Nat.lt_floor_add_one a).le
      have h2 : ((m : ℝ) + ((⌊a⌋₊ - m : ℕ) : ℝ)) = (⌊a⌋₊ : ℝ) := by exact_mod_cast hmn
      linarith
    · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hmn]
      refine (norm_target_sub_coneCtr hyc hsc1 hcR k).trans ?_
      rw [sc_eq_exp]
      gcongr
      exact Nat.floor_le ha0
  calc _ ≤ ∑' k, F (⌊((m₀ + k / 512 : ℕ) : ℝ) * Real.log 2⌋₊ - m) := ENNReal.tsum_le_tsum hterm
    _ = 512 * ∑' j, F (⌊((m₀ + j : ℕ) : ℝ) * Real.log 2⌋₊ - m) :=
        p62_tsum_div512 (fun j => F (⌊((m₀ + j : ℕ) : ℝ) * Real.log 2⌋₊ - m))
    _ ≤ 512 * (2 * ∑' n, F n) := by gcongr; exact p62_tsum_floor_log2_le hm F
    _ = 1024 * ∑' n, F n := by ring

/-! ### The cone with the grid budgets -/

section ConeBudget

variable [NeZero d] {D : ContMetric d} {μ : Measure (Rd d)} {V : ℝ → Rd d → ℝ} {R ϑ η C : ℝ} {m₁ : ℕ}

omit [NeZero d] in
/-- A choice of near-optimal crossing paths at every centre, scale and slack (from `w3_short_across_path`). -/
theorem exists_crossChoice (D : ContMetric d) :
    ∃ Pch : ℕ → Rd d → ℝ → ℝ → Rd d, ∀ m w e, 0 < e →
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≠ ⊤ →
      ContinuousOn (Pch m w e) (Icc 0 1) ∧ Pch m w e 0 ∈ sphere w (sc m / 8) ∧
        Pch m w e 1 ∈ sphere w (sc m) ∧ MapsTo (Pch m w e) (Icc 0 1) (ann w (sc m / 16) (2 * sc m)) ∧
        D.len (Pch m w e) 0 1 ≤
          setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) + ENNReal.ofReal e := by
  have : ∀ (m : ℕ) (w : Rd d) (e : ℝ), ∃ P : ℝ → Rd d, 0 < e →
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≠ ⊤ →
      ContinuousOn P (Icc 0 1) ∧ P 0 ∈ sphere w (sc m / 8) ∧ P 1 ∈ sphere w (sc m) ∧
        MapsTo P (Icc 0 1) (ann w (sc m / 16) (2 * sc m)) ∧
        D.len P 0 1 ≤
          setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) + ENNReal.ofReal e := by
    intro m w e
    by_cases h : 0 < e ∧
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≠ ⊤
    · obtain ⟨he, hne⟩ := h
      obtain ⟨P, hPc, hP0, hP1, hPin, hlen⟩ := w3_short_across_path D he (ENNReal.ofReal_toReal hne).ge
      exact ⟨P, fun _ _ => ⟨hPc, hP0, hP1, hPin, by rwa [ENNReal.ofReal_toReal hne] at hlen⟩⟩
    · exact ⟨fun _ => 0, fun he hne => absurd ⟨he, hne⟩ h⟩
  choose Pch hPch using this
  exact ⟨Pch, hPch⟩

/-- **One cone** (deterministic): the descent from the level-`m₀` crossing at the grid point next to `c` to the target `z`,
with the grid budgets `C μ(B(c, ρ))^ϑ e^{-η V}` and slacks `ε/2^{k+1}`. -/
theorem cone_descent (hDl : D.IsLength) (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hG : ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≤
          ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w)) ∧
        aroundDist D w (3 * sc m / 16) (3 * sc m / 8) ≤
          ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w)))
    (Pch : ℕ → Rd d → ℝ → ℝ → Rd d)
    (hPch : ∀ m w e, 0 < e →
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≠ ⊤ →
      ContinuousOn (Pch m w e) (Icc 0 1) ∧ Pch m w e 0 ∈ sphere w (sc m / 8) ∧
        Pch m w e 1 ∈ sphere w (sc m) ∧ MapsTo (Pch m w e) (Icc 0 1) (ann w (sc m / 16) (2 * sc m)) ∧
        D.len (Pch m w e) 0 1 ≤
          setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) + ENNReal.ofReal e)
    {c z : Rd d} {ρ : ℝ} {m₀ : ℕ} (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hsc2 : sc m₀ < ρ / 8)
    (hm₁ : m₁ ≤ m₀) (hcR : ‖c‖ + ρ ≤ R) (hμ : μ (ball c ρ) ≠ ⊤)
    (hsum : Summable fun k => Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c z k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Icc (0 : ℝ) 1, D.internal (ball c ρ) (Pch m₀ (bmRound d R m₀ c) (ε / 2 / 2 ^ 0) s) z ≤
      2 * ENNReal.ofReal (C * (μ (ball c ρ)).toReal ^ ϑ *
        ∑' k, Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c z k)) + 2 * ε) := by
  set X : ℝ := C * (μ (ball c ρ)).toReal ^ ϑ with hX
  have hX0 : 0 ≤ X := mul_nonneg hC (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  set ex : ℕ → ℝ := fun k => Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c z k)) with hex
  set e : ℕ → ℝ := fun k => ε / 2 / 2 ^ k with he
  have he0 : ∀ k, 0 < e k := fun k => by simp only [he]; positivity
  have hes : Summable e := by simpa [he] using (summable_geometric_two' ε)
  have hesum : ∑' k, e k = ε := tsum_geometric_two' ε
  set v : ℕ → Rd d := coneCtr R m₀ c z with hv
  set r : ℕ → ℝ := fun k => sc (coneLev m₀ k) with hr
  have hballk : ∀ k, closedBall (v k) (2 * r k) ⊆ ball c ρ := fun k =>
    closedBall_coneCtr_subset hzc hsc2 hcR k
  -- the budget at step `k`
  have hbud : ∀ k, C * (μ (ball (v k) (r k))).toReal ^ ϑ * Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (v k))
      ≤ X * ex k := by
    intro k
    have hsub : ball (v k) (r k) ⊆ ball c ρ := fun y hy =>
      hballk k (mem_closedBall.2 ((mem_ball.1 hy).le.trans (by linarith [(sc_pos (coneLev m₀ k))])))
    have h1 : (μ (ball (v k) (r k))).toReal ≤ (μ (ball c ρ)).toReal := ENNReal.toReal_mono hμ (measure_mono hsub)
    have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 hϑ
    rw [hX, mul_assoc]
    simp only [hex]
    rw [mul_assoc]
    gcongr
  have hGk : ∀ k, setDistIn D (ann (v k) (r k / 16) (2 * r k)) (sphere (v k) (r k / 8)) (sphere (v k) (r k)) ≤
        ENNReal.ofReal (X * ex k) ∧ aroundDist D (v k) (3 * r k / 16) (3 * r k / 8) ≤ ENNReal.ofReal (X * ex k) := by
    intro k
    obtain ⟨h1, h2⟩ := hG (coneLev m₀ k) (hm₁.trans (Nat.le_add_right _ _)) (v k) (coneCtr_mem hzc hcR k)
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (hbud k)), h2.trans (ENNReal.ofReal_le_ofReal (hbud k))⟩
  have hfin : ∀ k, setDistIn D (ann (v k) (r k / 16) (2 * r k)) (sphere (v k) (r k / 8)) (sphere (v k) (r k)) ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGk k).1
  set P : ℕ → ℝ → Rd d := fun k => Pch (coneLev m₀ k) (v k) (e k) with hP
  have hPk := fun k => hPch (coneLev m₀ k) (v k) (e k) (he0 k) (hfin k)
  have hex0 : ∀ k, 0 ≤ ex k := fun k => (Real.exp_pos _).le
  have hb0 : ∀ k, 0 ≤ X * ex k + e k := fun k => add_nonneg (mul_nonneg hX0 (hex0 k)) (he0 k).le
  have hbs : Summable fun k => X * ex k + e k := (hsum.mul_left X).add hes
  obtain ⟨s, hs, hd⟩ := internal_le_of_descent D hDl isOpen_ball v r (fun k => sc_pos _)
    (fun k => half_sc_coneLev_le m₀ k) (fun k => sc_coneLev_succ_le m₀ k)
    (fun k => norm_coneCtr_sub_succ hzc hsc1 hcR k) hballk (fun k => X * ex k + e k) e hb0 he0 hbs hes
    (fun k => (hGk k).2.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (he0 k).le))) P
    (fun k => (hPk k).1) (fun k => (hPk k).2.1) (fun k => (hPk k).2.2.1) (fun k => (hPk k).2.2.2.1)
    (fun k => (hPk k).2.2.2.2.trans (by
      rw [ENNReal.ofReal_add (mul_nonneg hX0 (hex0 k)) (he0 k).le]
      exact add_le_add (hGk k).1 le_rfl))
    (mem_ball.2 (by rwa [dist_eq_norm])) (tendsto_coneCtr hzc hsc1 hcR) (tendsto_sc_coneLev m₀)
  have hP0 : P 0 = Pch m₀ (bmRound d R m₀ c) (ε / 2 / 2 ^ 0) := by
    simp only [hP, hv, coneCtr_zero, he]
    rfl
  refine ⟨s, hs, ?_⟩
  rw [← hP0]
  refine hd.trans (le_of_eq ?_)
  congr 2
  rw [(hsum.mul_left X).tsum_add hes, tsum_mul_left, hesum]
  ring

end ConeBudget

private theorem p62_two_mul_ofReal (y : ℝ) : 2 * ENNReal.ofReal y = ENNReal.ofReal (2 * y) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The real cone sum from the `ℝ≥0∞` bound of `tsum_cone_le`. -/
private theorem p62_summable_cone_of_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {A : ℝ} (hA : 0 ≤ A)
    (h : ∑' k, ENNReal.ofReal (f k) ≤ 1024 * ENNReal.ofReal A) :
    Summable f ∧ ∑' k, f k ≤ 1024 * A := by
  have hne : ∑' k, ENNReal.ofReal (f k) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h
  have hs : Summable f := by
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (hf _)] using this
  refine ⟨hs, ?_⟩
  have h2 : ENNReal.ofReal (∑' k, f k) ≤ ENNReal.ofReal (1024 * A) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.ofReal_mul (by norm_num)]
    simpa using h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

section ConeMain

variable [NeZero d] {D : ContMetric d} {μ : Measure (Rd d)} {V : ℝ → Rd d → ℝ} {R ϑ η C : ℝ} {m₁ : ℕ}

/-- **Internal distance from the centre to every point of the ball** (deterministic; the Lean form of CD's diameter
claim l. 984–1004 for Euclidean balls). If the grid bounds `GridBoundV` hold (crossing and around costs of the level-`m`
grid point `w` at most `C μ(B(w, 2^{-m}))^ϑ e^{-η V(m log 2, w)}` for `m ≥ m₁`), `2^{-m₀} ∈ [ρ/16, ρ/8)`, and SUM's cell
chain sums (`C₀ = 17`, from level `m ≤ ⌊m₀ log 2⌋`) at `c` and at `z` are at most `A`, then for `‖z − c‖ < ρ`:
`D(c, z; B(c, ρ)) ≤ 5120 A C μ(B(c, ρ))^ϑ`. Proof: two interpolation cones from the common level-`m₀` crossing at the
grid point next to `c`, one to `z` and one to `c` (`cone_descent`); each costs `≤ 2 · 1024 A C μ^ϑ` up to slack. -/
theorem internal_le_of_cone (hDl : D.IsLength) (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hG : ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
      setDistIn D (ann w (sc m / 16) (2 * sc m)) (sphere w (sc m / 8)) (sphere w (sc m)) ≤
          ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w)) ∧
        aroundDist D w (3 * sc m / 16) (3 * sc m / 8) ≤
          ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w)))
    {c z : Rd d} {ρ : ℝ} {m₀ m : ℕ} (hzc : ‖z - c‖ < ρ) (hsc1 : ρ / 16 ≤ sc m₀) (hsc2 : sc m₀ < ρ / 8)
    (hm₁ : m₁ ≤ m₀) (hcR : ‖c‖ + ρ ≤ R) (hμ : μ (ball c ρ) ≠ ⊤) (hm : m ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊)
    {A : ℝ} (hA : 0 ≤ A)
    (hS : ∀ y ∈ ({c, z} : Set (Rd d)), ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1),
      ⨆ y' ∈ closedBall y (17 * Real.exp (-(m + n : ℕ))), ENNReal.ofReal (Real.exp (-η * V t y')) ≤
        ENNReal.ofReal A) :
    D.internal (ball c ρ) c z ≤ ENNReal.ofReal (5120 * A * C * (μ (ball c ρ)).toReal ^ ϑ) := by
  obtain ⟨Pch, hPch⟩ := exists_crossChoice D
  set X : ℝ := C * (μ (ball c ρ)).toReal ^ ϑ with hX
  have hX0 : 0 ≤ X := mul_nonneg hC (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hρ : 0 < ρ := by linarith [sc_pos m₀]
  have hsumy : ∀ y, ‖y - c‖ < ρ → y ∈ ({c, z} : Set (Rd d)) →
      Summable (fun k => Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c y k))) ∧
      ∑' k, Real.exp (-η * V ((coneLev m₀ k : ℕ) * Real.log 2) (coneCtr R m₀ c y k)) ≤ 1024 * A := by
    intro y hyc hy
    exact p62_summable_cone_of_le (fun k => (Real.exp_pos _).le) hA
      ((tsum_cone_le (V := V) (η := η) hyc hsc1 hcR hm).trans (mul_le_mul_of_nonneg_left (hS y hy) (by positivity)))
  obtain ⟨hsz, hSz⟩ := hsumy z hzc (by simp)
  have hcc : ‖c - c‖ < ρ := by rw [sub_self, norm_zero]; exact hρ
  obtain ⟨hsc', hSc⟩ := hsumy c hcc (by simp)
  -- the common first crossing
  set v₀ : Rd d := bmRound d R m₀ c with hv₀
  have hv₀z : coneCtr R m₀ c z 0 = v₀ := coneCtr_zero R m₀ c z
  have hlev0 : coneLev m₀ 0 = m₀ := by simp [coneLev]
  have hv₀mem : v₀ ∈ bmGrid d R m₀ := by
    have := coneCtr_mem (m₀ := m₀) hzc hcR 0
    rwa [hv₀z, hlev0] at this
  have hball0 : closedBall v₀ (2 * sc m₀) ⊆ ball c ρ := by
    have := closedBall_coneCtr_subset (m₀ := m₀) hzc hsc2 hcR 0
    rwa [hv₀z, hlev0] at this
  have hex0 : Real.exp (-η * V ((m₀ : ℝ) * Real.log 2) v₀) ≤ 1024 * A := by
    have h1 := hsz.le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    simp only [hv₀z, hlev0] at h1
    exact h1.trans hSz
  have hacross0 : setDistIn D (ann v₀ (sc m₀ / 16) (2 * sc m₀)) (sphere v₀ (sc m₀ / 8)) (sphere v₀ (sc m₀)) ≤
      ENNReal.ofReal (X * (1024 * A)) := by
    refine (hG m₀ hm₁ v₀ hv₀mem).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub : ball v₀ (sc m₀) ⊆ ball c ρ := fun y hy =>
      hball0 (mem_closedBall.2 ((mem_ball.1 hy).le.trans (by linarith [sc_pos m₀])))
    have h1 : (μ (ball v₀ (sc m₀))).toReal ≤ (μ (ball c ρ)).toReal := ENNReal.toReal_mono hμ (measure_mono hsub)
    have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 hϑ
    rw [hX, mul_assoc C]
    have h3 : (μ (ball v₀ (sc m₀))).toReal ^ ϑ * Real.exp (-η * V (↑m₀ * Real.log 2) v₀) ≤
        (μ (ball c ρ)).toReal ^ ϑ * (1024 * A) :=
      mul_le_mul h2 hex0 (Real.exp_pos _).le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    exact (mul_le_mul_of_nonneg_left h3 hC).trans_eq (by ring)
  have hfin0 : setDistIn D (ann v₀ (sc m₀ / 16) (2 * sc m₀)) (sphere v₀ (sc m₀ / 8)) (sphere v₀ (sc m₀)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hacross0
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set ε : ℝ := (δ : ℝ) / 9 with hε
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  have hε0 : 0 < ε := by positivity
  obtain ⟨s₁, hs₁, h₁⟩ := cone_descent hDl hC hϑ hG Pch hPch hzc hsc1 hsc2 hm₁ hcR hμ hsz hε0
  obtain ⟨s₂, hs₂, h₂⟩ := cone_descent hDl hC hϑ hG Pch hPch hcc hsc1 hsc2 hm₁ hcR hμ hsc' hε0
  have hP := hPch m₀ v₀ (ε / 2 / 2 ^ 0) (by positivity) hfin0
  have hmid : D.internal (ball c ρ) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₂) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₁) ≤
      ENNReal.ofReal (X * (1024 * A) + ε / 2) := by
    refine (w3_internal_le_path_len D hP.1 (fun u hu => ?_) hs₂ hs₁).trans (hP.2.2.2.2.trans ?_)
    · have h := hP.2.2.2.1 hu
      exact hball0 (by rw [mem_closedBall, dist_eq_norm]; exact h.2.le)
    · rw [ENNReal.ofReal_add (mul_nonneg hX0 (by positivity)) (by positivity)]
      refine add_le_add hacross0 (le_of_eq ?_)
      norm_num
  have h₁' : D.internal (ball c ρ) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₁) z ≤
      ENNReal.ofReal (2 * (X * (1024 * A) + 2 * ε)) := by
    refine h₁.trans ?_
    rw [p62_two_mul_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hSz hX0
    linarith
  have h₂' : D.internal (ball c ρ) c (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₂) ≤
      ENNReal.ofReal (2 * (X * (1024 * A) + 2 * ε)) := by
    rw [D.internal_comm]
    refine h₂.trans ?_
    rw [p62_two_mul_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hSc hX0
    linarith
  have hA0 : 0 ≤ X * (1024 * A) := mul_nonneg hX0 (by positivity)
  calc D.internal (ball c ρ) c z
      ≤ D.internal (ball c ρ) c (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₂) +
          (D.internal (ball c ρ) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₂) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₁) +
            D.internal (ball c ρ) (Pch m₀ v₀ (ε / 2 / 2 ^ 0) s₁) z) :=
        (D.internal_triangle _ _ _ _).trans (add_le_add le_rfl (D.internal_triangle _ _ _ _))
    _ ≤ ENNReal.ofReal (2 * (X * (1024 * A) + 2 * ε)) +
          (ENNReal.ofReal (X * (1024 * A) + ε / 2) + ENNReal.ofReal (2 * (X * (1024 * A) + 2 * ε))) :=
        add_le_add h₂' (add_le_add hmid h₁')
    _ = ENNReal.ofReal (5120 * A * C * (μ (ball c ρ)).toReal ^ ϑ + 9 * ε - ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hX]; ring
    _ ≤ ENNReal.ofReal (5120 * A * C * (μ (ball c ρ)).toReal ^ ϑ + 9 * ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (5120 * A * C * (μ (ball c ρ)).toReal ^ ϑ) + δ := by
        rw [ENNReal.ofReal_add (by rw [hX] at hA0; nlinarith) (by positivity), hε,
          show 9 * ((δ : ℝ) / 9) = δ by ring, ENNReal.ofReal_coe_nnreal]

end ConeMain


/-! ### Local Weyl comparison (deterministic) -/

/-- **Local lower Weyl bound.** If every point `D`-closer than `r` to `x` lies in `U` and `f ≥ −Λ` on `U`, then
`(e^{ξ f}·D)(x, y) ≥ e^{-ξΛ} D(x, y)` whenever `D(x, y) < r` (a unit-speed path spends its first `D(x, y)` units of time
inside `U`). -/
theorem le_weylScale_of_local (D : ContMetric d) {ξ Λ r : ℝ} (hξ : 0 ≤ ξ) (f : C(Rd d, ℝ)) {U : Set (Rd d)}
    {x y : Rd d} (hU : ∀ y', D.1 (x, y') < r → y' ∈ U) (hf : ∀ y' ∈ U, -Λ ≤ f y') (hxy : D.1 (x, y) < r) :
    ENNReal.ofReal (Real.exp (-(ξ * Λ)) * D.1 (x, y)) ≤ weylScale ξ f D x y := by
  refine le_weylScale fun L Pp hL hc hu h0 h1 => ?_
  have hdist : ∀ t ∈ Icc 0 L, D.1 (x, Pp t) ≤ t := by
    intro t ht
    have h := eVariationOn.edist_le (D.pt ∘ Pp) (s := Icc 0 L ∩ Icc 0 t)
      ⟨⟨le_rfl, hL⟩, ⟨le_rfl, ht.1⟩⟩ ⟨ht, ⟨ht.1, le_rfl⟩⟩
    rw [hu ⟨le_rfl, hL⟩ ht] at h
    simp only [Function.comp_apply, D.edist_pt, h0, NNReal.coe_one, one_mul, sub_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff ht.1).1 h
  have hs0 : 0 ≤ D.1 (x, y) := D.nonneg x y
  have hsL : D.1 (x, y) ≤ L := by have := hdist L ⟨hL, le_rfl⟩; rwa [h1] at this
  calc ENNReal.ofReal (Real.exp (-(ξ * Λ)) * D.1 (x, y))
      = ∫⁻ _ in Icc 0 (D.1 (x, y)), ENNReal.ofReal (Real.exp (-(ξ * Λ))) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ∫⁻ t in Icc 0 (D.1 (x, y)), ENNReal.ofReal (Real.exp (ξ * f (Pp t))) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have htU : Pp t ∈ U := hU _ (lt_of_le_of_lt (hdist t ⟨ht.1, ht.2.trans hsL⟩) (lt_of_le_of_lt ht.2 hxy))
        have := hf _ htU
        nlinarith
    _ ≤ ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * f (Pp t))) :=
        lintegral_mono_set (Icc_subset_Icc le_rfl hsL)

/-- **Local two-sided Weyl comparison** (deterministic): for a length metric `D`, `D' = e^{ξ f}·D`, compact `K`, there
are `Λ ≥ 0` and `r' > 0` with `e^{-ξΛ} D ≤ D' ≤ e^{ξΛ} D` and `|f| ≤ Λ` on `{y : D(x, y) < r'}` for every `x ∈ K`. -/
theorem weyl_local_compare {D D' : ContMetric d} (hL : D.IsLength) {K : Set (Rd d)} (hK : IsCompact K) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (f : C(Rd d, ℝ)) (hW : ∀ z w, weylScale ξ f D z w = ENNReal.ofReal (D'.1 (z, w))) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ r' > 0, ∀ x ∈ K, ∀ y, D.1 (x, y) < r' →
      Real.exp (-(ξ * Λ)) * D.1 (x, y) ≤ D'.1 (x, y) ∧ D'.1 (x, y) ≤ Real.exp (ξ * Λ) * D.1 (x, y) ∧
        |f y| ≤ Λ := by
  obtain ⟨r', hr', hU⟩ := ConformalDimension.BallMass.exists_uniform_radius D hK
  obtain ⟨Λ₀, hΛ₀⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn f.continuous.continuousOn
  set Λ : ℝ := max Λ₀ 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  have hfU : ∀ y ∈ thickening 1 K, |f y| ≤ Λ := fun y hy =>
    (Real.norm_eq_abs (f y) ▸ hΛ₀ y (thickening_subset_cthickening 1 K hy)).trans (le_max_left _ _)
  refine ⟨Λ, hΛ0, r', hr', fun x hx y hy => ⟨?_, ?_, hfU y (hU x hx y hy)⟩⟩
  · have h := le_weylScale_of_local D hξ f (U := thickening 1 K) (Λ := Λ) (fun y' hy' => hU x hx y' hy')
      (fun y' hy' => neg_le_of_abs_le (hfU y' hy')) hy
    rw [hW] at h
    exact (ENNReal.ofReal_le_ofReal_iff (D'.nonneg x y)).1 h
  · have h1 := weylScale_le_weylScaleOn (ξ := ξ) (f := f) (D := D) (U := thickening 1 K) (z := x) (w := y)
    have h2 := weylScaleOn_le_of_le (ξ := ξ) (f := f) (D := D) (U := thickening 1 K) (z := x) (w := y)
      (b := ξ * Λ) fun z hz => mul_le_mul_of_nonneg_left (le_of_abs_le (hfU z hz)) hξ
    have h3 := D.internal_eq_of_ball_subset hL (fun y' hy' => hU x hx y' hy') hy
    rw [hW] at h1
    rw [h3, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (D.nonneg x y))).1 (h1.trans h2)

/-! ### Topology compatibility (deterministic) -/

/-- **Node `cd.prop.6.2#topology-compatibility`** (contract `cd.prop.6.2#topology-compatibility@crit-1`; CD
l. 1005–1009), for every continuous metric `D` (in particular `D(h̄)`) and compact `K`: (a) uniform compatibility of the
two topologies: for every `δ > 0` there is `r_δ > 0` such that for all `x ∈ K`, every `y` with `D(x, y) < r_δ` and every
path from `x` of `D`-length `< r_δ` stay in `B(x, δ)` (so `t(x, r) → 0` uniformly on `K`); (b) `D` is continuous on
`ℝ^d × ℝ^d`; (c) for `a > 0` with `{D(x, ·) ≥ a} ≠ ∅` a Euclidean-nearest point `y` of `{D(x, ·) ≥ a}` exists and has
`D(x, y) = a` (continuity along the segment). Euclidean balls replace CD's sup-norm cubes. -/
theorem topologyCompat (D : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K) :
    (∀ δ > 0, ∃ r > 0, ∀ x ∈ K, (∀ y, D.1 (x, y) < r → ‖y - x‖ < δ) ∧
        ∀ Pth : ℝ → Rd d, ContinuousOn Pth (Icc 0 1) → Pth 0 = x → D.len Pth 0 1 < ENNReal.ofReal r →
          ∀ t ∈ Icc (0 : ℝ) 1, ‖Pth t - x‖ < δ) ∧
      Continuous (fun p : Rd d × Rd d => D.1 p) ∧
      ∀ x : Rd d, ∀ a : ℝ, 0 < a → (∃ y₀, a ≤ D.1 (x, y₀)) →
        ∃ y, D.1 (x, y) = a ∧ ∀ y', a ≤ D.1 (x, y') → ‖y - x‖ ≤ ‖y' - x‖ := by
  refine ⟨fun δ hδ => ?_, D.continuous_apply, fun x a ha hy₀ => ?_⟩
  · choose δ' hδ' hδ'' using fun x => D.2.euclidean_of_small x (δ / 2) (by positivity)
    have hopen : ∀ i : Rd d, IsOpen {y | D.1 (i, y) < δ' i / 2} := fun i =>
      isOpen_lt (D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id)) continuous_const
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : Rd d => {y | D.1 (i, y) < δ' i / 2}) hopen
      (fun x _ => mem_iUnion.2 ⟨x, by simp only [Set.mem_ofPred_eq, D.apply_self]; linarith [hδ' x]⟩)
    have hpt : ∃ r > 0, ∀ x ∈ K, ∀ y, D.1 (x, y) < r → ‖y - x‖ < δ := by
      rcases t.eq_empty_or_nonempty with rfl | htne
      · refine ⟨1, one_pos, fun x hx => ?_⟩
        have := ht hx
        simp at this
      refine ⟨t.inf' htne fun i => δ' i / 2, (Finset.lt_inf'_iff htne).2 fun i _ => by linarith [hδ' i],
        fun x hx y hy => ?_⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      simp only [Set.mem_ofPred_eq] at hxi
      have hle : t.inf' htne (fun i => δ' i / 2) ≤ δ' i / 2 := Finset.inf'_le _ hi
      have h1 : D.1 (i, y) < δ' i := by
        have := D.apply_triangle i x y
        linarith
      have h2 : ‖i - y‖ < δ / 2 := hδ'' i y h1
      have h3 : ‖i - x‖ < δ / 2 := hδ'' i x (by linarith [hδ' i])
      calc ‖y - x‖ = ‖(i - x) - (i - y)‖ := by congr 1; abel
        _ ≤ ‖i - x‖ + ‖i - y‖ := norm_sub_le _ _
        _ < δ := by linarith
    obtain ⟨r, hr, hrK⟩ := hpt
    refine ⟨r, hr, fun x hx => ⟨hrK x hx, fun Pth hPc hP0 hlen t ht => ?_⟩⟩
    refine hrK x hx (Pth t) ?_
    have h1 := (D.ofReal_le_internal univ (Pth 0) (Pth t)).trans
      (w3_internal_le_path_len D (U := univ) hPc (fun _ _ => mem_univ _) ⟨le_rfl, zero_le_one⟩ ht)
    rw [hP0] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 (h1.trans_lt hlen)
  · obtain ⟨y₀, hy₀⟩ := hy₀
    have hcont : Continuous fun y => D.1 (x, y) :=
      D.continuous_apply.comp (Continuous.prodMk continuous_const continuous_id)
    set S : Set (Rd d) := {y | a ≤ D.1 (x, y)} ∩ closedBall x ‖y₀ - x‖ with hS
    have hSc : IsCompact S := (isCompact_closedBall x _).inter_left (isClosed_le continuous_const hcont)
    have hy₀S : y₀ ∈ S := ⟨hy₀, by rw [mem_closedBall, dist_eq_norm]⟩
    obtain ⟨y, hyS, hymin⟩ := hSc.exists_isMinOn ⟨y₀, hy₀S⟩ (f := fun y => ‖y - x‖)
      (continuous_id.sub continuous_const).norm.continuousOn
    have hmin : ∀ y', a ≤ D.1 (x, y') → ‖y - x‖ ≤ ‖y' - x‖ := by
      intro y' hy'
      by_cases hle : ‖y' - x‖ ≤ ‖y₀ - x‖
      · exact isMinOn_iff.1 hymin y' ⟨hy', by rwa [mem_closedBall, dist_eq_norm]⟩
      · have := isMinOn_iff.1 hymin y₀ hy₀S
        linarith
    refine ⟨y, ?_, hmin⟩
    have hay : a ≤ D.1 (x, y) := hyS.1
    by_contra hne
    have hlt : a < D.1 (x, y) := lt_of_le_of_ne hay (Ne.symm hne)
    set g : ℝ → ℝ := fun s => D.1 (x, x + s • (y - x)) with hg
    have hgc : ContinuousOn g (Icc 0 1) :=
      (hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hg0 : g 0 = 0 := by simp [hg, D.apply_self]
    have hg1 : g 1 = D.1 (x, y) := by simp [hg]
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hgc
      (show a ∈ Icc (g 0) (g 1) by rw [hg0, hg1]; exact ⟨ha.le, hay⟩)
    have hs1 : s ≠ 1 := by
      intro h1; rw [h1, hg1] at hgs; linarith
    have hyx : y ≠ x := by
      intro h; rw [h, D.apply_self] at hlt; linarith
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have h1 := hmin (x + s • (y - x)) (by rw [← hgs])
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
    have hs' : s < 1 := lt_of_le_of_ne hs.2 hs1
    nlinarith

/-! ### Probabilistic assembly -/

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Node `cd.s6.1.local-transfer`** (contract `cd.s6.1.local-transfer@crit-1`; CD l. 865–866, read with l. 1016–1018).
Lean carrier: the white-noise field `h̄` itself, whose metric `D(h̄)` and chaos `M` are those the grid bounds (GB) are
proved for, so CD's split `h = X + g` (`g` smooth) is the special case `g ↦ h̄ + g` of the statement below, which holds
for *every* continuous `g`. Almost surely, simultaneously for all continuous `g`: `D(h̄ + g) = e^{ξ g}·D(h̄)` (Weyl
scaling `hD.weyl`), `M_{h̄+g} = e^{γ g} M` (CH-CD), and on every compact set the comparison factors are finite: there are `Λ ≥ 0` and
`r' > 0` with `e^{-ξΛ} D(h̄) ≤ D(h̄ + g) ≤ e^{ξΛ} D(h̄)` and `e^{-γΛ} ≤ e^{γ g} ≤ e^{γΛ}` on `{y : D(h̄)(x, y) < r'}`,
`x ∈ K`. Unconditional (all inputs landed). -/
theorem localTransfer [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) :
    ∀ᵐ ω ∂P, ∀ g : C(Rd d, ℝ),
      (∀ z w, weylScale ξ g (D (ConformalDimension.Chaos.hbar P W ω)) z w =
        ENNReal.ofReal ((D (addFun (ConformalDimension.Chaos.hbar P W ω) g)).1 (z, w))) ∧
      CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
          (fun t x => CriticalCase.Chaos.bandPathFun P W ω t x + g x)
          ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * g y))) ∧
      ∀ K : Set (Rd d), IsCompact K → ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ r' > 0, ∀ x ∈ K, ∀ y,
        (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r' →
          Real.exp (-(ξ * Λ)) * (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) ≤
              (D (addFun (ConformalDimension.Chaos.hbar P W ω) g)).1 (x, y) ∧
            (D (addFun (ConformalDimension.Chaos.hbar P W ω) g)).1 (x, y) ≤
              Real.exp (ξ * Λ) * (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) ∧
            Real.exp (-(Real.sqrt (2 * d) * Λ)) ≤ Real.exp (Real.sqrt (2 * d) * g y) ∧
            Real.exp (Real.sqrt (2 * d) * g y) ≤ Real.exp (Real.sqrt (2 * d) * Λ) := by
  have hγ : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by have h2 : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith)
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hLGF := (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.isLGFPlusCont
  filter_upwards [hD.length P _ hLGF, hD.weyl P _ hLGF,
    CriticalCase.Chaos.ae_forall_isCritLimit_add hd hW hγ hγd hM] with ω hL hWe hCL g
  refine ⟨hWe g, hCL g g.continuous, fun K hK => ?_⟩
  obtain ⟨Λ, hΛ, r', hr', hcmp⟩ := weyl_local_compare hL hK hξ.le g (hWe g)
  refine ⟨Λ, hΛ, r', hr', fun x hx y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcmp x hx y hy
  refine ⟨h1, h2, Real.exp_le_exp.2 ?_, Real.exp_le_exp.2 ?_⟩
  · have := neg_le_of_abs_le h3; nlinarith
  · have := le_of_abs_le h3; nlinarith

set_option linter.unusedVariables false in
/-- **The diameter claim, almost-sure form, conditional on GB** (CD l. 984–1004 for Euclidean balls; route of
the module docstring). For `0 < ϑ < ξ/γ` and every box `B̄(0, R₀)`: almost surely there are `B ≥ 0` and `ρ₀ > 0` such
that `D(h̄)(c, x; B(c, ρ)) ≤ B M(B(c, ρ))^ϑ` for every `c ∈ B̄(0, R₀)`, `0 < ρ < ρ₀`, `x ∈ B(c, ρ)`. -/
theorem ae_internal_le_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) (R₀ : ℝ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∃ ρ₀ > 0, ∀ c ∈ closedBall (0 : Rd d) R₀, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ x ∈ ball c ρ, (D (ConformalDimension.Chaos.hbar P W ω)).internal (ball c ρ) c x ≤
        ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) := by
  have hγ : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by have h2 : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith)
  set R : ℝ := max R₀ 0 + 2 with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨η, hη, hae⟩ := hGB hd hξ hD hW hMm hM hϑ hϑξ hR
  set θ : ℝ := η / (4 * Real.sqrt (2 * d)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθη : θ < η / (2 * Real.sqrt (2 * d)) := by
    rw [hθdef]; exact div_lt_div_of_pos_left hη (by positivity) (by linarith)
  have hS := Deficit.ae_tsum_cellDeficit_le hd hW hR hη hθ hθη (by norm_num : (0 : ℝ) < 17)
  have hLGF := (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.isLGFPlusCont
  filter_upwards [hae, hS, hD.length P _ hLGF, hM] with ω hω hSω hL hMω
  obtain ⟨C, hC, m₁, hG⟩ := hω
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 hSω
  obtain ⟨hlf, -⟩ := hMω
  set m₃ : ℕ := m₁ + 2 * (m₂ + 1) with hm₃
  refine ⟨5120 * C, by positivity, min 1 (8 * sc m₃), lt_min one_pos (by have := sc_pos m₃; linarith), ?_⟩
  intro c hc ρ hρ hρ' x hx
  have hρ1 : ρ < 1 := (lt_min_iff.1 hρ').1
  have hρ2 : ρ < 8 * sc m₃ := (lt_min_iff.1 hρ').2
  obtain ⟨m₀, hm₀1, hm₀2⟩ := ConformalDimension.BallMass.exists_sc_near hρ (by linarith)
  have hm₀ : m₃ < m₀ := by
    by_contra hcon
    have := sc_anti (not_lt.1 hcon)
    linarith
  have hm₁ : m₁ ≤ m₀ := by omega
  have hl2 := Real.log_two_gt_d9
  have hmm : m₂ + 1 ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊ := by
    apply Nat.le_floor
    have h2 : ((m₂ + 1 : ℕ) : ℝ) * 2 ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : (m₂ + 1) * 2 ≤ m₀)
    have h3 : (0 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcn : ‖c‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.1 hc).trans (le_max_left _ _)
  have hcR : ‖c‖ + ρ ≤ R := by linarith
  have hxc : ‖x - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hx
  have hμ : M ω (ball c ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hS' : ∀ y ∈ ({c, x} : Set (Rd d)), ∑' n : ℕ,
      ⨆ t ∈ Icc ((⌊(m₀ : ℝ) * Real.log 2⌋₊ + n : ℕ) : ℝ) (⌊(m₀ : ℝ) * Real.log 2⌋₊ + n + 1),
      ⨆ y' ∈ closedBall y (17 * Real.exp (-(⌊(m₀ : ℝ) * Real.log 2⌋₊ + n : ℕ))),
        ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y' ω)) ≤ ENNReal.ofReal 1 := by
    intro y hy
    have hyR : y ∈ closedBall (0 : Rd d) R := by
      rw [mem_closedBall_zero_iff]
      rcases hy with rfl | hy
      · linarith [hρ.le]
      · rw [mem_singleton_iff] at hy
        subst hy
        have := norm_sub_norm_le y c
        linarith
    refine (hm₂ _ (by omega) y hyR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ ⌊(m₀ : ℝ) * Real.log 2⌋₊))
      (by linarith)
  have h := internal_le_of_cone (V := fun t y => Deficit.defV P W t y ω) hL hC hϑ.le hG hxc hm₀1 hm₀2 hm₁ hcR
    hμ le_rfl zero_le_one hS'
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

set_option linter.unusedVariables false in
/-- **Proposition 6.2 at criticality, conditional on GB** (plan headline `BallMass.prop62_crit`, verbatim
conclusion; CD l. 951–1016; plan rule D-6). The only extra hypothesis, `hGB`, is GB's plan headline; SUM enters
through its landed headline. -/
theorem prop62_crit_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r} := by
  intro K hK
  have hγ : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by have h2 : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith)
  have hq0 : 0 < q₀ := lt_trans (div_pos hγ hξ) hq₀
  have hϑ : 0 < q₀⁻¹ := inv_pos.2 hq0
  have hϑξ : q₀⁻¹ * Real.sqrt (2 * d) < ξ := by
    rw [inv_mul_lt_iff₀ hq0]
    rwa [div_lt_iff₀ hξ] at hq₀
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  filter_upwards [ae_internal_le_of hGB hd hξ hD hW hMm hM hϑ hϑξ R₀] with ω hω
  obtain ⟨B, hB, ρ₀, hρ₀, hint⟩ := hω
  have hdist : ∀ c ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ x ∈ ball c ρ,
      (D (ConformalDimension.Chaos.hbar P W ω)).1 (c, x) ≤ (B + 1) * (M ω (ball c ρ)).toReal ^ q₀⁻¹ := by
    intro c hc ρ hρ hρ' x hx
    have h1 := ((D (ConformalDimension.Chaos.hbar P W ω)).ofReal_le_internal (ball c ρ) c x).trans
      (hint c (hR₀ hc) ρ hρ hρ' x hx)
    have h2 := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := M ω (ball c ρ))) q₀⁻¹
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    nlinarith
  obtain ⟨c, hc, r₀, hr₀, hball⟩ :=
    ConformalDimension.BallMass.ballMass_of_dist_le (by omega) hK hρ₀ (by linarith) hϑ hdist
  exact ⟨c, hc, r₀, hr₀, fun x hx r hr hrr => by simpa only [inv_inv] using hball x hx r hr hrr⟩

set_option linter.unusedVariables false in
/-- **Node `cd.prop.6.2#ball-mass-X`** (contract `cd.prop.6.2#ball-mass-X@crit-1`; CD l. 1005–1016), conditional on GB:
(6.8) for the field the grid bounds are proved for. In the Lean route that field is `h̄` itself (GB is stated for
`D(h̄)` and `M`), so the carrier "X" is `h̄` and the statement is the headline's; `ϑ = 1/q₀` is the only use of
`q₀ > γ/ξ`. -/
theorem ballMassX_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r} :=
  prop62_crit_of hGB hd hξ hD hW hMm hM hq₀

set_option linter.unusedVariables false in
/-- **Node `cd.prop.6.2#weyl-transfer`** (contract `cd.prop.6.2#weyl-transfer@crit-1`; CD l. 1016–1018; the persistence
clause of l. 954), conditional on GB: for every compact `K`, almost surely, simultaneously for every continuous
`f`, the critical chaos of `h̄ + f` is `e^{γ f} M` and the pair `(D(h̄ + f), e^{γ f} M)` obeys (6.8) with constants
depending on `f` (local Weyl comparison: `ConformalDimension.BallMass.ballMass_weyl`). -/
theorem weylTransfer_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) :
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ),
      CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
          (fun t x => CriticalCase.Chaos.bandPathFun P W ω t x + f x)
          ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y))) ∧
        ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
          ENNReal.ofReal (c * r ^ q₀) ≤ ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y)))
            {y | (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)).1 (x, y) < r} := by
  intro K hK
  have hγ : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by have h2 : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith)
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hLGF := (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.isLGFPlusCont
  filter_upwards [prop62_crit_of hGB hd hξ hD hW hMm hM hq₀ K hK, hD.length P _ hLGF, hD.weyl P _ hLGF,
    CriticalCase.Chaos.ae_forall_isCritLimit_add hd hW hγ hγd hM] with ω hH hL hWe hCL f
  exact ⟨hCL f f.continuous, ConformalDimension.BallMass.ballMass_weyl hL hK hξ hγ f (hWe f) hH⟩

set_option linter.unusedVariables false in
/-- **Node `cd.prop.6.2`** (contract `cd.prop.6.2@crit-1`; CD l. 951–954, proof l. 958–1018), conditional on GB:
for every compact `K` and `q₀ > γ/ξ`, almost surely (6.8) holds for `(D(h̄), M)`, and simultaneously for every continuous
perturbation `f` for `(D(h̄ + f), M_{h̄+f} = e^{γ f} M)` with constants depending on `f`. -/
theorem prop62_node_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {q₀ : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) (K : Set (Rd d)) (hK : IsCompact K) :
    ∀ᵐ ω ∂P, (∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r}) ∧
      ∀ f : C(Rd d, ℝ),
        CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
            (fun t x => CriticalCase.Chaos.bandPathFun P W ω t x + f x)
            ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y))) ∧
          ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
            ENNReal.ofReal (c * r ^ q₀) ≤
              ((M ω).withDensity fun y => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * f y)))
                {y | (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)).1 (x, y) < r} := by
  filter_upwards [prop62_crit_of hGB hd hξ hD hW hMm hM hq₀ K hK,
    weylTransfer_of hGB hd hξ hD hW hMm hM hq₀ K hK] with ω h1 h2
  exact ⟨h1, h2⟩

set_option linter.unusedVariables false in
/-- **Node `cd.prop.6.2#internal-diameter`** (contract `cd.prop.6.2#internal-diameter@crit-1`; CD l. 984–1004),
conditional on GB: for `0 < ϑ < ξ/γ` and a fixed box `B̄(0, R₀)`, almost surely there are `B ≥ 0` and `ρ₀ > 0`
with `diam_{D(h̄)}(U; U) ≤ B M(U)^ϑ` for every ball `U = B(c, ρ)`, `c` in the box, `0 < ρ < ρ₀` (Euclidean balls in place
of CD's cubes; the full internal diameter of `U`, every pair of points of `U`). -/
theorem internalDiam_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) (R₀ : ℝ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∃ ρ₀ > 0, ∀ c ∈ closedBall (0 : Rd d) R₀, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ x ∈ ball c ρ, ∀ y ∈ ball c ρ, (D (ConformalDimension.Chaos.hbar P W ω)).internal (ball c ρ) x y ≤
        ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) := by
  filter_upwards [ae_internal_le_of hGB hd hξ hD hW hMm hM hϑ hϑξ R₀] with ω hω
  obtain ⟨B, hB, ρ₀, hρ₀, hint⟩ := hω
  refine ⟨2 * B, by positivity, ρ₀, hρ₀, fun c hc ρ hρ hρ' x hx y hy => ?_⟩
  have h1 := hint c hc ρ hρ hρ' x hx
  have h2 := hint c hc ρ hρ hρ' y hy
  rw [(D (ConformalDimension.Chaos.hbar P W ω)).internal_comm] at h1
  have h0 : 0 ≤ B * (M ω (ball c ρ)).toReal ^ ϑ := mul_nonneg hB (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  calc _ ≤ _ := (D (ConformalDimension.Chaos.hbar P W ω)).internal_triangle _ x c y
    _ ≤ ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) + ENNReal.ofReal (B * (M ω (ball c ρ)).toReal ^ ϑ) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * B * (M ω (ball c ρ)).toReal ^ ϑ) := by
        rw [← ENNReal.ofReal_add h0 h0]; congr 1; ring

set_option linter.unusedVariables false in
/-- **Node `cd.prop.6.2#pathwise-choice`** (contract `cd.prop.6.2#pathwise-choice@crit-1`; CD l. 995–1004), conditional
on GB: all random estimates of the diameter claim hold on one almost-sure event, chosen before the ball and the
endpoints: GB's grid bound (6.11) at every grid point of every level `m ≥ m₁`, and SUM's cell-chain bound
`∑_n sup_{t ∈ [m+n, m+n+1]} sup_{‖y − x‖ ≤ C₀ e^{-(m+n)}} e^{-η V_t(y)} ≤ m^{-θ}` for all large `m`, uniformly in the box
(this contains CD's "`V_n(z) ≥ V_n(x)/2` for all centres" and "(6.4) with `η/2`"). -/
theorem pathwiseChoice_of
    (hGB : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
      (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
      (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
      {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R),
      ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ < η / (2 * Real.sqrt (2 * d)) → ∀ C₀ : ℝ, 0 < C₀ →
      ∀ᵐ ω ∂P, (∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
        ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
          setDistIn (D (ConformalDimension.Chaos.hbar P W ω)) (ann w (sc m / 16) (2 * sc m))
              (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω)) ∧
          aroundDist (D (ConformalDimension.Chaos.hbar P W ω)) w (3 * sc m / 16) (3 * sc m / 8) ≤
            ENNReal.ofReal (C * (M ω (ball w (sc m))).toReal ^ ϑ *
              Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω))) ∧
        ∀ᶠ m : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
          ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(m + n : ℕ))),
            ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω)) ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) := by
  obtain ⟨η, hη, hae⟩ := hGB hd hξ hD hW hMm hM hϑ hϑξ hR
  refine ⟨η, hη, fun θ hθ hθη C₀ hC₀ => ?_⟩
  filter_upwards [hae, Deficit.ae_tsum_cellDeficit_le hd hW hR hη hθ hθη hC₀] with ω h1 h2
  exact ⟨h1, h2⟩

end BallMass

end CriticalCase.CD
