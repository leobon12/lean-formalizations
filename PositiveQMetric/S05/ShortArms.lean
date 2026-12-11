import PositiveQMetric.S05.ShellSimultaneous
import PositiveQMetric.S05.SlabArms

/-!
# Coarse weighted sum and selection of cheap arms

SV-05.9, Lemma 5.3 and (5.7), paper text lines 1269–1287 (PDF p. 24).
Deterministic core:

* `acrossDist_le_chord_sum`: along the vertices `x_0,…,x_N` of a full-exit
  decomposition (consecutive distance `r`), if each chord `[x_i,x_(i+1)]` has
  sharp field at most `H_m(z_i) + O`, then any fixed annular crossing whose inner
  cube contains `x_0` and whose outer open cube misses `x_N` costs at most
  `Σ_i r exp(ξ(H_m(z_i) + O))` in the sharp coarse metric (segment and chain
  bounds of `HigherDimLFPP.Paths.DistOn`);
* `exists_cheap_index`: positive weights with `Σ w_i ≥ W` and arm costs adding
  up to at most `A` give an arm with cost `≤ A w_i / W` (finite pigeonhole).

The selection never asserts that `H_m(z_i)` at the selected center is small.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- The chord chain bounds a fixed annular crossing of the sharp coarse metric. -/
theorem acrossDist_le_chord_sum {d : ℕ} {xi : ℝ} (hxi : 0 ≤ xi) (φ : C(Space d, ℝ))
    (x : ℕ → Space d) (N : ℕ) {r : ℝ} (hstep : ∀ i < N, ‖x (i + 1) - x i‖ ≤ r)
    (Hz : ℕ → ℝ) {O : ℝ}
    (hseg : ∀ i < N, ∀ u ∈ Icc (0 : ℝ) 1, φ (segPath (x i) (x (i + 1)) u) ≤ Hz i + O)
    {v : Space d} {ρi ρo : ℝ} (hρ : ρi < ρo) (h0 : x 0 ∈ cbox v ρi) (hN : x N ∉ obox v ρo) :
    acrossDist xi φ v ρo ρi ≤ ∑ i ∈ Finset.range N, Real.exp (xi * (Hz i + O)) * r := by
  refine (acrossDist_le_lfppMetric_of_mem φ.continuous hρ h0 hN).trans ?_
  refine (lfppDistOn_le_sum (ζ := xi) φ.continuous x (fun _ => univ) (fun _ => subset_univ _) N
    (fun i _ => pcwJoined_univ _ _)).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  refine (lfppDistOn_le_of_segment φ.continuous (fun _ _ => mem_univ _)
    (B := Real.exp (xi * (Hz i + O))) fun u hu => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hseg i hi' u hu) hxi)).trans ?_
  exact mul_le_mul_of_nonneg_left (hstep i hi') (Real.exp_pos _).le

/-- Finite pigeonhole for cheap arms. -/
theorem exists_cheap_index {N : ℕ} (len : ℕ → ℝ≥0∞) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    {A W : ℝ} (hA : 0 ≤ A) (hW : 0 < W) (hsumw : W ≤ ∑ i ∈ Finset.range N, w i)
    (hsumlen : ∑ i ∈ Finset.range N, len i ≤ ENNReal.ofReal A) :
    ∃ i < N, len i ≤ ENNReal.ofReal (A * w i / W) := by
  by_contra hno
  push Not at hno
  have hne : (Finset.range N).Nonempty := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hsumw; linarith
    · exact ⟨0, Finset.mem_range.mpr h⟩
  have hlt : ∑ i ∈ Finset.range N, ENNReal.ofReal (A * w i / W) <
      ∑ i ∈ Finset.range N, len i :=
    ENNReal.sum_lt_sum_of_nonempty hne fun i hi => hno i (Finset.mem_range.mp hi)
  have hsum : ∑ i ∈ Finset.range N, ENNReal.ofReal (A * w i / W) =
      ENNReal.ofReal (A * (∑ i ∈ Finset.range N, w i) / W) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hw i; positivity),
      Finset.mul_sum, Finset.sum_div]
  have hge : ENNReal.ofReal A ≤ ENNReal.ofReal (A * (∑ i ∈ Finset.range N, w i) / W) := by
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hW]
    exact mul_le_mul_of_nonneg_left hsumw hA
  rw [hsum] at hlt
  exact absurd (hlt.trans_le hsumlen) (not_lt.mpr hge)

/-- `x²/log(x+2) ≥ x - 1` for `x ≥ 0`. -/
theorem sq_div_log_ge {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x ^ 2 / Real.log (x + 2) := by
  have hl : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hl2 : Real.log (x + 2) ≤ x + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < x + 2 by linarith); linarith
  rw [le_div_iff₀ hl]
  nlinarith

/-- A Gaussian-type tail at `t = ν m` is eventually small and beyond `t_A`. -/
theorem eventually_tail_small {CA cA tA ν : ℝ} (hcA : 0 < cA) (hν : 0 < ν) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → tA ≤ ν * m ∧
      CA * Real.exp (-cA * (ν * m) ^ 2 / Real.log (ν * m + 2)) ≤ ε := by
  refine ⟨⌈(max tA 0 + 1 + |Real.log (max CA 1 / ε)| / cA) / ν⌉₊, fun m hm => ?_⟩
  have hm' : (max tA 0 + 1 + |Real.log (max CA 1 / ε)| / cA) / ν ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hν] at hm'
  have hx0 : 0 ≤ ν * m := by positivity
  have hdiv : 0 ≤ |Real.log (max CA 1 / ε)| / cA := by positivity
  refine ⟨by linarith [le_max_left tA 0], ?_⟩
  have hge := sq_div_log_ge hx0
  have hCA1 : 0 < max CA 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  calc CA * Real.exp (-cA * (ν * m) ^ 2 / Real.log (ν * m + 2))
      ≤ max CA 1 * Real.exp (-cA * (ν * m - 1)) := by
        apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (Real.exp_pos _).le
          hCA1.le
        rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hge hcA.le
    _ ≤ max CA 1 * Real.exp (-Real.log (max CA 1 / ε)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hCA1.le
        have h1 := le_abs_self (Real.log (max CA 1 / ε))
        have h2 : |Real.log (max CA 1 / ε)| ≤ cA * (ν * m - 1) := by
          have : |Real.log (max CA 1 / ε)| / cA ≤ ν * m - 1 := by
            linarith [le_max_right tA 0]
          rwa [div_le_iff₀ hcA, mul_comm] at this
        linarith
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- A logarithmic rate gives an eventual exponential lower bound. -/
theorem eventually_exp_le_of_rate {C : ℕ → ℝ} (hC : ∀ n, 0 < C n) {χ : ℝ}
    (hrate : Tendsto (fun n : ℕ => Real.log (C n) / ((n : ℝ) * Real.log 2)) atTop (𝓝 (-χ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Real.exp (-(χ + ν) * m * Real.log 2) ≤ C m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hrate.eventually (lt_mem_nhds
    (show -χ - ν < -χ by linarith)))
  refine ⟨max M 1, fun m hm => ?_⟩
  have h := hM m (le_of_max_le_left hm)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := le_of_max_le_right hm; omega)
  rw [lt_div_iff₀ (by positivity)] at h
  rw [← Real.exp_log (hC m)]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **SV-05.9, deterministic selection.** Fix a slab `a ≤ x_i ≤ b` in the working
cube `cbox 0 RW`, `r < (b-a)/8`, the predetermined mesh of SV-05.8, a finite
family of fixed annuli `cbox v ((b-a)/4) \ obox v ((b-a)/8)` whose inner cubes
cover the working cube, and a sample on which (i) each of these annular
crossings costs at least `Cl` in the sharp coarse metric `φ = H_m`, and (ii)
`H_m` oscillates by at most `O'` on every ball of radius `3r` about the working
cube. If `W ≤ e^{-ξQ_a m log 2} Cl e^{-2ξO'} / r`, then every crossing of the slab
with `D`-cost at most `A` has a full arm (with its SV-05.8 data at a mesh center
`z`) whose `D`-cost is at most `A e^{-ξQ_a m log 2 + ξH_m(z)} / W`. -/
theorem cheap_arm_of_conditions {d : ℕ} (D : Space d → Space d → ℝ≥0∞)
    {xi : ℝ} (hxi : 0 ≤ xi) (φ : C(Space d, ℝ)) {RW : ℝ} (i : Fin d) {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hr8 : r < (b - a) / 8) {σ : ℝ} {N : ℕ}
    (hslab : ∀ (P : ℝ → Space d) (s t a b : ℝ) (i : Fin d), s ≤ t → a < b →
        r < (b - a) / 8 → ContinuousOn P (Icc s t) →
        MapsTo P (Icc s t) (cbox (0 : Space d) RW) → P s i ≤ a → b ≤ P t i →
        ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧ P u i = a ∧ P v i = b ∧
          (∀ w ∈ Icc u v, P w i ∈ Icc a b) ∧
          ∃ S : FiniteExitDecomposition P u v r,
            (∀ k < S.count, SlabArmData S σ N k) ∧
            (∀ y ∈ Icc (a + (b - a) / 4) (b - (b - a) / 4),
              ∃ τ ∈ Icc (0 : ℝ) 1,
                HigherDimLFPP.polygonPath (fun j => P (S.time j)) S.count τ i = y) ∧
            ∀ D : Space d → Space d → ℝ≥0∞,
              (∑ k ∈ Finset.range S.count,
                HigherDimLQGMetric.curveLengthWith D P (S.time k) (S.time (k + 1))) ≤
                  HigherDimLQGMetric.curveLengthWith D P s t)
    (Lset : Finset (Space d))
    (hcover : ∀ x ∈ cbox (0 : Space d) RW, ∃ v ∈ Lset, ∀ j, |x j - v j| ≤ (b - a) / 16)
    {Cl O' : ℝ} (hcross : ∀ v ∈ Lset, Cl ≤ acrossDist xi φ v ((b - a) / 4) ((b - a) / 8))
    (hosc : ∀ x ∈ cbox (0 : Space d) RW, ∀ y ∈ Metric.ball x (3 * r), |φ y - φ x| ≤ O')
    {Qa : ℝ} {m : ℕ} {W A : ℝ} (hW : 0 < W) (hA : 0 ≤ A)
    (hWle : W ≤ Real.exp (-(xi * Qa) * m * Real.log 2) * Cl * Real.exp (-2 * xi * O') / r)
    (P : ℝ → Space d) {s t : ℝ} (hst : s ≤ t) (hP : ContinuousOn P (Icc s t))
    (hbox : MapsTo P (Icc s t) (cbox (0 : Space d) RW)) (hstart : P s i ≤ a) (hstop : b ≤ P t i)
    (hcost : HigherDimLQGMetric.curveLengthWith D P s t ≤ ENNReal.ofReal A) :
    ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧ ∃ S : FiniteExitDecomposition P u v r,
      ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) N, SlabArmDataAt S σ k z ∧
        HigherDimLQGMetric.curveLengthWith D P (S.time k) (S.time (k + 1)) ≤
          ENNReal.ofReal (A * Real.exp (-(xi * Qa) * m * Real.log 2 + xi * φ (latPt σ z)) / W) := by
  classical
  obtain ⟨u, v, hsu, huv, hvt, hPu, hPv, -, S, harms, -, hsum⟩ :=
    hslab P s t a b i hst hab hr8 hP hbox hstart hstop
  choose! z hzN hzdata using harms
  set x : ℕ → Space d := fun k => P (S.time k) with hx
  have hxbox : ∀ k, x k ∈ cbox (0 : Space d) RW := fun k =>
    hbox ⟨hsu.trans (S.time_mem k).1, (S.time_mem k).2.trans hvt⟩
  set zc : ℕ → Space d := fun k => latPt σ (z k) with hzc
  have hstep : ∀ k < S.count, ‖x (k + 1) - x k‖ ≤ r := by
    intro k hk
    have := (hzdata k hk).2.2.1
    rw [← dist_eq_norm]; exact this.le
  have hseg : ∀ k < S.count, ∀ τ ∈ Icc (0 : ℝ) 1,
      φ (segPath (x k) (x (k + 1)) τ) ≤ φ (zc k) + 2 * O' := by
    intro k hk τ hτ
    have hdz := (hzdata k hk).1
    have hy : segPath (x k) (x (k + 1)) τ ∈ Metric.ball (x k) (3 * r) := by
      rw [Metric.mem_ball, dist_eq_norm, segPath, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have := mul_le_mul hτ.2 (hstep k hk) (norm_nonneg _) zero_le_one
      linarith
    have hz : zc k ∈ Metric.ball (x k) (3 * r) := by
      rw [Metric.mem_ball, dist_comm]; simp only [hzc]; linarith
    have h1 := hosc (x k) (hxbox k) _ hy
    have h2 := hosc (x k) (hxbox k) _ hz
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  -- the covering annulus
  obtain ⟨v₀, hv₀, hv₀c⟩ := hcover (x 0) (hxbox 0)
  have hx0a : x 0 i = a := by simp only [hx, S.initial, hPu]
  have h0in : x 0 ∈ cbox v₀ ((b - a) / 8) := fun j => by
    have := hv₀c j; rw [abs_le] at this ⊢; constructor <;> linarith
  have hNout : x S.count ∉ obox v₀ ((b - a) / 4) := by
    intro hin
    have hclose := S.full_endpoint_close
    have hcoord := HigherDimLFPP.DGZ.abs_apply_le_norm (P v - x S.count) i
    rw [PiLp.sub_apply, ← dist_eq_norm] at hcoord
    have hlt : |P v i - x S.count i| < r := hcoord.trans_lt (by simpa [hx] using hclose)
    have h1 := hin i
    have h2 := hv₀c i
    rw [hx0a] at h2
    rw [hPv] at hlt
    rw [abs_lt] at h1 hlt
    rw [abs_le] at h2
    linarith
  have hchain := acrossDist_le_chord_sum hxi φ x S.count hstep (fun k => φ (zc k)) hseg
    (by linarith : (b - a) / 8 < (b - a) / 4) h0in hNout
  have hCl : Cl ≤ ∑ k ∈ Finset.range S.count, Real.exp (xi * (φ (zc k) + 2 * O')) * r :=
    (hcross v₀ hv₀).trans hchain
  -- the weights
  set w : ℕ → ℝ := fun k => Real.exp (-(xi * Qa) * m * Real.log 2 + xi * φ (zc k)) with hw
  have hwpos : ∀ k, 0 < w k := fun k => Real.exp_pos _
  have hsumw : W ≤ ∑ k ∈ Finset.range S.count, w k := by
    refine hWle.trans ?_
    rw [div_le_iff₀ hr]
    have e : ∀ k, Real.exp (xi * (φ (zc k) + 2 * O')) * r =
        w k * (Real.exp (xi * Qa * m * Real.log 2) * Real.exp (2 * xi * O') * r) := by
      intro k
      simp only [hw]
      rw [show xi * (φ (zc k) + 2 * O') = (-(xi * Qa) * m * Real.log 2 + xi * φ (zc k)) +
          (xi * Qa * m * Real.log 2 + 2 * xi * O') by ring, Real.exp_add,
        Real.exp_add (xi * Qa * m * Real.log 2)]
      ring
    simp only [e] at hCl
    rw [← Finset.sum_mul] at hCl
    have hpos : 0 < Real.exp (xi * Qa * m * Real.log 2) * Real.exp (2 * xi * O') :=
      by positivity
    have := mul_le_mul_of_nonneg_left hCl
      (le_of_lt (mul_pos (Real.exp_pos (-(xi * Qa) * m * Real.log 2))
        (Real.exp_pos (-2 * xi * O'))))
    calc Real.exp (-(xi * Qa) * m * Real.log 2) * Cl * Real.exp (-2 * xi * O')
        = (Real.exp (-(xi * Qa) * m * Real.log 2) * Real.exp (-2 * xi * O')) * Cl := by ring
      _ ≤ (Real.exp (-(xi * Qa) * m * Real.log 2) * Real.exp (-2 * xi * O')) *
          ((∑ k ∈ Finset.range S.count, w k) *
            (Real.exp (xi * Qa * m * Real.log 2) * Real.exp (2 * xi * O') * r)) := this
      _ = (∑ k ∈ Finset.range S.count, w k) * r := by
          rw [show (Real.exp (-(xi * Qa) * m * Real.log 2) * Real.exp (-2 * xi * O')) *
              ((∑ k ∈ Finset.range S.count, w k) *
                (Real.exp (xi * Qa * m * Real.log 2) * Real.exp (2 * xi * O') * r)) =
              (∑ k ∈ Finset.range S.count, w k) * r *
                (Real.exp (-(xi * Qa) * m * Real.log 2 + xi * Qa * m * Real.log 2) *
                  Real.exp (-2 * xi * O' + 2 * xi * O')) by
              rw [Real.exp_add, Real.exp_add]; ring]
          simp
  obtain ⟨k, hk, hlen⟩ := exists_cheap_index
    (fun k => HigherDimLQGMetric.curveLengthWith D P (S.time k) (S.time (k + 1))) w hwpos
    hA hW hsumw ((hsum D).trans hcost)
  exact ⟨u, v, hsu, huv, hvt, S, k, hk, z k, hzN k hk, hzdata k hk, hlen⟩

/-- A finite family of cubes of radius `ρ` covering the working cube. -/
theorem exists_cube_cover {d : ℕ} (hd : 0 < d) {RW ρ : ℝ} (hRW : 0 ≤ RW) (hρ : 0 < ρ) :
    ∃ Lset : Finset (Space d), (∀ x ∈ cbox (0 : Space d) RW, ∃ v ∈ Lset, ∀ j, |x j - v j| ≤ ρ) ∧
      ∀ v ∈ Lset, ∀ j, |v j| ≤ RW + ρ := by
  classical
  obtain ⟨σ, -, N, hcov, -, -⟩ := exists_finite_arm_mesh hd (r := 4 * ρ) (by positivity) hRW
  refine ⟨((boxF (0 : Zd d) N).image (latPt σ)).filter (fun v => ∀ j, |v j| ≤ RW + ρ), ?_,
    fun v hv => (Finset.mem_filter.mp hv).2⟩
  intro x hx
  obtain ⟨z, hz, hdist⟩ := hcov x hx
  have hcoord : ∀ j, |x j - latPt σ z j| ≤ ρ := fun j => by
    have h := HigherDimLFPP.DGZ.abs_apply_le_norm (x - latPt σ z) j
    rw [PiLp.sub_apply, ← dist_eq_norm] at h
    linarith
  refine ⟨latPt σ z, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz, fun j => ?_⟩, hcoord⟩
  have h1 := hx j
  have h2 := hcoord j
  simp only [PiLp.zero_apply, sub_zero] at h1
  have := abs_sub_abs_le_abs_sub (latPt σ z j) (x j)
  rw [abs_sub_comm] at h2
  linarith

/-- **SV-05.9 (Lemma 5.3, (5.7)).** For a fixed coordinate slab
`a ≤ x_i ≤ b` in the working cube `cbox 0 RW`: there are predetermined meshes
`latPt σ_m '' boxF 0 N_m` of at most `Cmesh 2^{dm}` centers (depending only on `m`)
such that for all `L, ζ > 0` and every probability tolerance there is `M` with, for
all `m ≥ M`, a measurable event of probability at least `1 - tolerance`
(independent of the cutoff `n`) on which, for every distance function `D`
(the `D_n` metric) and every `C_n ≥ 0`, every crossing of the slab with `D`-cost
at most `L C_n` has a full arm with its SV-05.8 data at some mesh center `z`
and `D`-cost at most `L C_n r^{ξQ_a} e^{ξH_m(z)} e^{ζm}`, `r = 2^-m`.

Inputs (sharp model): `FineSplitInput`, `CoarseInfimumTailInput` (for SV-05.5),
`AnnularQuantileRateInput` (Proposition 4.4, the sharp annular exponent
`χ_a = 1 - ξQ_a`), `CoarseShellOscillationInput` (for `O_m = o_P(m)`), with
balls of radius `3·2^-m` inside the polynomial neighborhoods, and the SV-04.1
bridge. The sharp and convolution envelopes are not identified. -/
theorem weighted_short_arms {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (Xsh : ℕ → Ω → C(Space d, ℝ)) (hXsh : ∀ n, Measurable (Xsh n))
    (Gsh Fsh : ℕ → ℕ → Ω → C(Space d, ℝ)) {Bsh : ℝ}
    (hsplit : FineSplitInput P W Xsh Gsh Fsh Bsh) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + Bsh)⌉₊ + 1) ^ d))
    {Msh : ℕ} (hMsh : 1 ≤ Msh) (hcoarse : CoarseInfimumTailInput P Xsh Gsh (obox (0 : Space d) Msh))
    {Qa : ℝ} (hrate : AnnularQuantileRateInput (lowCrossingQuantile P Xsh xi p₀ R) (1 - xi * Qa))
    (H : ℕ → Space d → Ω → ℝ) (hHX : ∀ m ω x, Xsh m ω x = H m x ω)
    {RW : ℝ} (hRW : 0 ≤ RW) {aT : ℝ} (Tpoly : ℕ → Space d → Set (Space d))
    (hosc : CoarseShellOscillationInput P H Gsh (cbox (0 : Space d) RW) aT Tpoly)
    (hT : ∀ k, ∀ x ∈ cbox (0 : Space d) RW, Metric.ball x (3 * rscale k) ⊆ Tpoly k x)
    (i : Fin d) {a b : ℝ} (hab : a < b)
    (hbox : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) Msh) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * ((rscale m)⁻¹) ^ d) ∧
      ∀ L : ℝ, 0 < L → ∀ zeta : ℝ, 0 < zeta →
      ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (D : Space d → Space d → ℝ≥0∞) (Cn : ℝ), 0 ≤ Cn →
            ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
              MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i ≤ a → b ≤ Pp t i →
              HigherDimLQGMetric.curveLengthWith D Pp s t ≤ ENNReal.ofReal (L * Cn) →
              ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
                ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                  ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                    HigherDimLQGMetric.curveLengthWith D Pp (S.time k) (S.time (k + 1)) ≤
                      ENNReal.ofReal (L * Cn *
                        Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m (latPt (σ m) z) ω) *
                        Real.exp (zeta * m)) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨Cmesh, hCmesh, hmesh⟩ := slab_full_exit_arms hd hRW
  choose σ hσ N hcard hslab using fun m : ℕ =>
    hmesh (rscale m) (rscale_pos m) (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨Cmesh, hCmesh, σ, N, fun m => ⟨hσ m, hcard m⟩, fun L hL zeta hzeta pe hpe => ?_⟩
  set c := lowCrossingQuantile P Xsh xi p₀ R with hcdef
  have hc : ∀ n, 0 < c n := fun n => lowCrossingQuantile_pos hd P Xsh hXsh xi hp₀ hp₁ hR n
  set Csh : ℕ → ℝ := fun m => crossingEnvelope c (1 - xi * Qa - 1) m with hCsh
  have hCshpos : ∀ m, 0 < Csh m := fun m => crossingEnvelope_pos hc _ m
  -- slack parameters
  set ν : ℝ := zeta / 3 with hν
  set ν' : ℝ := zeta / (6 * xi) with hν'
  set ν'' : ℝ := zeta / (3 * Real.log 2) with hν''
  have hν0 : 0 < ν := by positivity
  have hν'0 : 0 < ν' := by positivity
  have hν''0 : 0 < ν'' := by positivity
  -- the fixed annuli
  obtain ⟨Lset, hLcover, hLbound⟩ := exists_cube_cover (d := d) hd hRW
    (show 0 < (b - a) / 16 by positivity)
  have hannulus : ∀ v ∈ Lset, cbox v ((b - a) / 4) ⊆ obox (0 : Space d) Msh := by
    intro v hv y hy
    apply hbox
    intro j
    have h1 := hy j
    have h2 := hLbound v hv j
    simp only [PiLp.zero_apply, sub_zero]
    have := abs_sub_abs_le_abs_sub (y j) (v j)
    linarith
  have htails : ∀ v ∈ Lset, ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ tA : ℝ, 2 ≤ tA ∧
      ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
        P.real {ω | acrossDist xi (Xsh n ω) v ((b - a) / 4) ((b - a) / 8) <
            Real.exp (-t) * Csh n} ≤ CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) :=
    fun v hv => crossing_inverse_tail hd P hW Xsh hXsh Gsh Fsh hsplit hbridge hxi hR hp₀ hp₁
      htheta hcount hsmall hMsh hcoarse v (by positivity) (by linarith) (hannulus v hv)
      (1 - xi * Qa) 1
  choose! CA hCA cA hcA tA htA htail using htails
  set εL : ℝ := pe / (2 * ((Lset.card : ℝ) + 1)) with hεL
  have hεL0 : 0 < εL := by positivity
  have hMv : ∀ v ∈ Lset, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → tA v ≤ ν * m ∧
      CA v * Real.exp (-cA v * (ν * m) ^ 2 / Real.log (ν * m + 2)) ≤ εL :=
    fun v hv => eventually_tail_small (hcA v hv) hν0 hεL0
  choose! Mv hMv using hMv
  -- oscillation
  obtain ⟨Cco, cco, hCco, hcco, hEosc⟩ := hosc ν' hν'0
  obtain ⟨Mo, hMo⟩ := eventually_tail_small (CA := Cco) (tA := 0) hcco one_pos
    (show 0 < pe / 2 by positivity)
  -- the sharp rate
  have hrateC := lowerEnvelope_log_rate hc one_pos hrate
  obtain ⟨Mr, hMr⟩ := eventually_exp_le_of_rate hCshpos hrateC hν''0
  -- smallness of r
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℕ, ∀ m, Ms ≤ m → rscale m < (b - a) / 8 := by
    have ht : Tendsto rscale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact eventually_atTop.mp (ht.eventually_lt_const (by positivity))
  refine ⟨max (max Mo Mr) (max Ms (Lset.sup Mv)), fun m hm => ?_⟩
  have hmo : Mo ≤ m := le_trans (le_max_left _ _) (le_of_max_le_left hm)
  have hmr : Mr ≤ m := le_trans (le_max_right _ _) (le_of_max_le_left hm)
  have hms : Ms ≤ m := le_trans (le_max_left _ _) (le_of_max_le_right hm)
  have hmv : ∀ v ∈ Lset, Mv v ≤ m := fun v hv =>
    le_trans (Finset.le_sup hv) (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  set r := rscale m with hrdef
  have hr : 0 < r := rscale_pos m
  obtain ⟨Eo, hEom, hEoP, hEogood⟩ := hEosc m m le_rfl
  set Ecross := ⋂ v ∈ Lset, {ω | Real.exp (-(ν * m)) * Csh m ≤
    acrossDist xi (Xsh m ω) v ((b - a) / 4) ((b - a) / 8)} with hEcross
  have hEcm : MeasurableSet Ecross :=
    Finset.measurableSet_biInter _ fun v _ => measurableSet_le measurable_const
      (measurable_acrossDist (fun ω => (Xsh m ω).continuous)
        (fun x => (ContinuousMap.measurable_eval x).comp (hXsh m)) _ _ _ _)
  refine ⟨Ecross ∩ Eo, hEcm.inter hEom, ?_, ?_⟩
  · -- probability
    have hsub : (Ecross ∩ Eo)ᶜ ⊆ (⋃ v ∈ Lset, {ω | acrossDist xi (Xsh m ω) v ((b - a) / 4)
        ((b - a) / 8) < Real.exp (-(ν * m)) * Csh m}) ∪ Eoᶜ := by
      intro ω hω
      simp only [compl_inter, mem_union, mem_compl_iff] at hω
      rcases hω with hω | hω
      · left
        simp only [hEcross, mem_iInter, not_forall, mem_ofPred_eq, not_le] at hω
        obtain ⟨v, hv, hlt⟩ := hω
        exact mem_iUnion₂.mpr ⟨v, hv, hlt⟩
      · right; exact hω
    have hcrossP : P.real (⋃ v ∈ Lset, {ω | acrossDist xi (Xsh m ω) v ((b - a) / 4)
        ((b - a) / 8) < Real.exp (-(ν * m)) * Csh m}) ≤ Lset.card * εL := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ v ∈ Lset, P.real {ω | acrossDist xi (Xsh m ω) v ((b - a) / 4)
            ((b - a) / 8) < Real.exp (-(ν * m)) * Csh m}
          ≤ ∑ v ∈ Lset, εL := Finset.sum_le_sum fun v hv => by
            obtain ⟨ht, hsmallv⟩ := hMv v hv m (hmv v hv)
            exact (htail v hv m (ν * m) ht).trans hsmallv
        _ = Lset.card * εL := by rw [Finset.sum_const, nsmul_eq_mul]
    have hoP : P.real Eoᶜ ≤ pe / 2 := by
      refine hEoP.trans ?_
      have := (hMo m hmo).2
      simpa only [one_mul] using this
    have hcardε : (Lset.card : ℝ) * εL ≤ pe / 2 := by
      rw [hεL, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hle := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (hcrossP.trans hcardε) hoP))
    rw [probReal_compl_eq_one_sub (hEcm.inter hEom)] at hle
    linarith
  · -- the pathwise selection
    rintro ω ⟨hωc, hωo⟩ D Cn hCn Pp s t hst hPp hboxP hstart hstop hcost
    have hcrossω : ∀ v ∈ Lset, Real.exp (-(ν * m)) * Csh m ≤
        acrossDist xi (Xsh m ω) v ((b - a) / 4) ((b - a) / 8) := by
      intro v hv
      simp only [hEcross, mem_iInter, mem_ofPred_eq] at hωc
      exact hωc v hv
    have hoscω : ∀ x ∈ cbox (0 : Space d) RW, ∀ y ∈ Metric.ball x (3 * r),
        |Xsh m ω y - Xsh m ω x| ≤ ν' * m := by
      intro x hx y hy
      rw [hHX, hHX]
      exact (hEogood ω hωo x hx).2 y (hT m x hx hy)
    have hWle : Real.exp (-(zeta * m)) ≤ Real.exp (-(xi * Qa) * m * Real.log 2) *
        (Real.exp (-(ν * m)) * Csh m) * Real.exp (-2 * xi * (ν' * m)) / r := by
      have hC := hMr m hmr
      rw [le_div_iff₀ hr, hrdef, rscale_eq_exp_aux]
      calc Real.exp (-(zeta * m)) * Real.exp (-(m : ℝ) * Real.log 2)
          = Real.exp (-(xi * Qa) * m * Real.log 2) * Real.exp (-(ν * m)) *
              Real.exp (-(1 - xi * Qa + ν'') * m * Real.log 2) *
              Real.exp (-2 * xi * (ν' * m)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [hν, hν', hν'']
            field_simp
            ring
        _ ≤ Real.exp (-(xi * Qa) * m * Real.log 2) * Real.exp (-(ν * m)) * Csh m *
              Real.exp (-2 * xi * (ν' * m)) := by
            gcongr
        _ = _ := by ring
    obtain ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen⟩ :=
      cheap_arm_of_conditions D hxi.le (Xsh m ω) i hab hr (hMs m hms) (hslab m) Lset
        hLcover hcrossω hoscω (Qa := Qa) (m := m) (Real.exp_pos _) (by positivity) hWle Pp hst
        hPp hboxP hstart hstop hcost
    refine ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen.trans (le_of_eq ?_)⟩
    congr 1
    rw [hHX, div_eq_mul_inv, ← Real.exp_neg, neg_neg]

end PositiveQMetric

#print axioms PositiveQMetric.acrossDist_le_chord_sum
#print axioms PositiveQMetric.exists_cheap_index
#print axioms PositiveQMetric.eventually_tail_small
#print axioms PositiveQMetric.eventually_exp_le_of_rate
#print axioms PositiveQMetric.cheap_arm_of_conditions
#print axioms PositiveQMetric.weighted_short_arms
