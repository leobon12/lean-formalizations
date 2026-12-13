import HigherDimLQGMetric.ShellDec.Tail
import HigherDimLQGMetric.Sharp.GoodScalesAE
import HigherDimLQGMetric.Sharp.GridNear
import HigherDimLQGMetric.Bilip.GridCount
import HigherDimLQGMetric.ShellDec.Bridge

/-!
# The covering lemma in `ℝ^d` (packet C10 of the conformal input; website note [C] (4.4)–(4.5), Lemma 4.1)

Source: `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, p. 11, display (4.5) and
Lemma 4.1 ("covering by successful balls"); blueprint `blueprint/C.md`, entries "(4.4)–(4.5)" and "Lemma 4.1".
Planar model: `SmallGammaGeodesics.CC.coverLemma_uniform`, `SmallGammaGeodesics.CC.coverLemma`
(`SmallGammaGeodesics/CC/Cover.lean`).

* (4.5) is `HigherDimLQGMetric.lemmaA1` (`ShellInputA1 d`, every `d ≥ 1`), used with shells
  `ann z (r/4) (4r)`, radius ratio `1/2` and success proportion `1/2` through
  `HigherDimLQGMetric.goodScales_finite`. No disjointness of the shells is needed, so the website's ratio `1/16`
  and lattice mesh `ε⁴` are replaced by the dyadic radii `2^{-k}` and the mesh `ε²/(10d)` of the
  whole-space library (`HigherDimLQGMetric.goodScales_everywhere`, `sharpMesh`), whose deterministic
  consumers (`bilip_path_cover_of_grid`, `bilip_compare_of_eventual_grids`) the sphere-chain packet C11 ports.
* `goodScales_everywhere_two`: `HigherDimLQGMetric.goodScales_everywhere` (stated for `3 ≤ d`) for every
  `d ≥ 2`; the proof is the library's, with the grid count `bilip_card_shellGridBox_scaled` (`2 ≤ d`).
* `coverRd_prob`: quantitative, domain-local covering bound: events only on active centres `S` and radii
  `(0, r₀]`, failure probability `≤ C ε^M` with `C` depending only on `(d, M)`.
* `coverRd_ae`: the almost-sure eventual cover along `ε = sharpMesh n = 2^{-(n+1)}` (Borel–Cantelli).
* `coverLemmaRd` (**Lemma 4.1**): on an open `U`, a.s. simultaneously for every compact `K ⊆ U`, eventually
  in `n` every `z ∈ K` lies in `B_{r/2}(w)` for a successful `E w r`, `w` in the grid of mesh `ε²/(10d)`,
  `r = 2^{-k} ∈ [ε², ε]`, and the closed ball `B̄_{4r}(w)` (hence the shell `A(w, r)`) lies in `U`.
* `aeEventIn_of_recentredShell`, `coverLemmaRd_recentred`: the same with the hypothesis in the website's form
  (4.4) — events a.s. determined by the restriction of `h − h_r(z)` to the open shell — through
  `HigherDimLQGMetric.shellBridge_aeDeterminedSigma`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.Mob

open MeasureTheory Set Metric Filter Topology
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal

/-! ## 1. Good scales at every grid point, every `d ≥ 2`
(verbatim from `HigherDimLQGMetric/Sharp/GoodScales.lean`, with the `d ≥ 2` grid count) -/


private theorem exp_dyadic_block_bound₂ {m n k : ℕ} {ε : ℝ}
    (_hε0 : 0 < ε) (hnk : n + 1 = k) (hk : (1 / 2 : ℝ) ^ k < ε) :
    Real.exp (-((m : ℝ) * Real.log 2) * n) ≤ (2 : ℝ) ^ m * ε ^ m := by
  have hlog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have heq : Real.exp (-((m : ℝ) * Real.log 2) * n) =
      ((1 / 2 : ℝ) ^ n) ^ m := by
    calc
      Real.exp (-((m : ℝ) * Real.log 2) * n) =
          Real.exp (((m * n : ℕ) : ℝ) * (-Real.log 2)) := by
            congr 1
            push_cast
            ring
      _ = (Real.exp (-Real.log 2)) ^ (m * n) := Real.exp_nat_mul _ _
      _ = (1 / 2 : ℝ) ^ (m * n) := by rw [hlog]
      _ = ((1 / 2 : ℝ) ^ n) ^ m := by rw [← pow_mul, mul_comm]
  have hqn : (1 / 2 : ℝ) ^ n ≤ 2 * ε := by
    have hpow : (1 / 2 : ℝ) ^ k = ((1 / 2 : ℝ) ^ n) / 2 := by
      rw [← hnk, pow_succ]
      ring
    linarith
  rw [heq]
  calc
    ((1 / 2 : ℝ) ^ n) ^ m ≤ (2 * ε) ^ m :=
      pow_le_pow_left₀ (by positivity) hqn m
    _ = (2 : ℝ) ^ m * ε ^ m := mul_pow 2 ε m

private theorem radius_eq₂ (𝕣 : ℝ) (j : ℕ) :
    𝕣 * (1 / 2 : ℝ) ^ j = 𝕣 / 2 ^ j := by
  rw [one_div_pow]
  ring

/-- MA6 P4: every point of the shell grid has a good dyadic radius with polynomially high
probability. The probability threshold depends only on `d` and `M`. -/
theorem goodScales_everywhere_two {d : ℕ} (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {M : ℝ} (hM : 0 < M) :
    ∃ p : ℝ, p < 1 ∧ ∃ K : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ E : Rd d → ℝ → Set Ω,
        (∀ z r, 0 < r → AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r)) →
        (∀ z r, 0 < r → ENNReal.ofReal p ≤ P (E z r)) →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ ε ∈ Ioo (0 : ℝ) 1,
        P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          Metric.ball (0 : Rd d) (𝕣 / ε),
          ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
            ω ∉ E w (𝕣 / 2 ^ k)} ≤ ENNReal.ofReal (K * ε ^ M) := by
  classical
  let t : ℕ := ⌈M⌉₊ + 1
  let m : ℕ := t + 3 * d
  let A : ℝ := m * Real.log 2
  have hm0 : 0 < m := by dsimp [m, t]; omega
  have hA : 0 < A := mul_pos (by exact_mod_cast hm0) (Real.log_pos (by norm_num))
  obtain ⟨p, hp, Hp⟩ := goodScales_finite hA1 hA
  let K : ℝ := (25 * d : ℝ) ^ d * 2 ^ m + (8 : ℝ) ^ M
  refine ⟨p, hp, K, ?_⟩
  intro Ω _ P _ h hh E hE hpE 𝕣 h𝕣 ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hεM : 0 < ε ^ M := Real.rpow_pos_of_pos hε0 _
  have hKsmall : 0 ≤ (25 * d : ℝ) ^ d * 2 ^ m := by positivity
  by_cases hε8 : ε < 1 / 8
  · obtain ⟨k, n, hnk, hn, hk, -, hblock⟩ := exists_dyadic_block hε0 hε8
    let s : ℝ := ε ^ 2 * 𝕣 / (10 * d)
    let B : ℝ := 𝕣 / ε
    let N : ℕ := ⌈B / s⌉₊ + 1
    let F : Finset (Rd d) := shellGridBox d N s
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hs : 0 < s := by dsimp [s]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hF : gridPts s ∩ Metric.ball (0 : Rd d) B ⊆ (F : Set (Rd d)) :=
      grid_ball_subset_shellGridBox hs hB
    let r : ℕ → ℝ := fun i => 𝕣 * (1 / 2 : ℝ) ^ (k + i)
    have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
    have hratio : ∀ i, r (i + 1) ≤ (1 / 2 : ℝ) * r i := by
      intro i
      dsimp [r]
      have he : k + (i + 1) = (k + i) + 1 := by omega
      rw [he, pow_succ]
      apply le_of_eq
      ring
    have hE' : ∀ w ∈ F, ∀ i,
        AEEventIn P (fieldSigma0 h (ann w ((1 / 4) * r i) (4 * r i))) (E w (r i)) := by
      intro w _ i
      convert hE w (r i) (hr i) using 1
      ring
    have hpE' : ∀ w ∈ F, ∀ i, ENNReal.ofReal p ≤ P (E w (r i)) := by
      intro w _ i
      exact hpE w (r i) (hr i)
    have hfinite := Hp P h hh F r hr hratio E hE' hpE' n hn
    have hsub : {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
        ∀ j : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ j → 𝕣 / 2 ^ j ≤ ε * 𝕣 →
          ω ∉ E w (𝕣 / 2 ^ j)} ⊆
        {ω | ∃ w ∈ F, ∀ i ∈ Finset.range n, ω ∉ E w (r i)} := by
      intro ω hω
      obtain ⟨w, hw, hbad⟩ := hω
      refine ⟨w, hF hw, ?_⟩
      intro i hi
      have hii : i < n := Finset.mem_range.mp hi
      have hbi := hblock i hii
      have hre : r i = 𝕣 / 2 ^ (k + i) := radius_eq₂ 𝕣 (k + i)
      have hlow : ε ^ 2 * 𝕣 ≤ r i := by
        simpa only [r, mul_comm] using mul_le_mul_of_nonneg_right hbi.1 h𝕣.le
      have hupp : r i ≤ ε * 𝕣 := by
        simpa only [r, mul_comm] using mul_le_mul_of_nonneg_right hbi.2 h𝕣.le
      rw [hre] at hlow hupp ⊢
      exact hbad (k + i) hlow hupp
    have hcount : (F.card : ℝ) * ε ^ (3 * d) ≤ (25 * d : ℝ) ^ d :=
      bilip_card_shellGridBox_scaled hd h𝕣 hε0 hε1
    have htM : M ≤ (t : ℝ) := by
      have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      dsimp [t]
      push_cast
      linarith
    have hpow : ε ^ t ≤ ε ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le htM
    have hexp : Real.exp (-A * n) ≤ (2 : ℝ) ^ m * ε ^ m := by
      exact exp_dyadic_block_bound₂ hε0 hnk hk
    have hreal : (F.card : ℝ) * Real.exp (-A * n) ≤
        ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M := by
      calc
        (F.card : ℝ) * Real.exp (-A * n) ≤
            (F.card : ℝ) * ((2 : ℝ) ^ m * ε ^ m) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = ((F.card : ℝ) * ε ^ (3 * d)) * 2 ^ m * ε ^ t := by
          dsimp [m]
          rw [pow_add]
          ring
        _ ≤ ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ t := by
          gcongr
        _ ≤ ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M :=
          mul_le_mul_of_nonneg_left hpow hKsmall
    have hK : ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M ≤ K * ε ^ M := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hεM.le
    have hcast : (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-A * n)) =
        ENNReal.ofReal ((F.card : ℝ) * Real.exp (-A * n)) := by
      rw [ENNReal.ofReal_mul (p := (F.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    change P {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
        ∀ j : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ j → 𝕣 / 2 ^ j ≤ ε * 𝕣 →
          ω ∉ E w (𝕣 / 2 ^ j)} ≤ ENNReal.ofReal (K * ε ^ M)
    calc
      P _ ≤ P {ω | ∃ w ∈ F, ∀ i ∈ Finset.range n, ω ∉ E w (r i)} := measure_mono hsub
      _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-A * n)) := hfinite
      _ = ENNReal.ofReal ((F.card : ℝ) * Real.exp (-A * n)) := hcast
      _ ≤ ENNReal.ofReal (((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M) :=
        ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (K * ε ^ M) := ENNReal.ofReal_le_ofReal hK
  · have hε8' : 1 / 8 ≤ ε := le_of_not_gt hε8
    have h8 : 1 ≤ (8 * ε) ^ M :=
      Real.one_le_rpow (by nlinarith) hM.le
    have hlarge : 1 ≤ K * ε ^ M := by
      have heq : (8 * ε) ^ M = (8 : ℝ) ^ M * ε ^ M :=
        Real.mul_rpow (by norm_num) hε0.le
      rw [heq] at h8
      dsimp [K]
      nlinarith [mul_nonneg hKsmall hεM.le]
    calc
      P _ ≤ 1 := by
        exact (measure_mono (Set.subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (K * ε ^ M) := ENNReal.ofReal_le_ofReal hlarge


/-! ## 2. Padding the events outside the active region -/

section Pad

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

open Classical in
/-- the events `E z r` on the active centres `S` and radii `r ≤ r₀`, the sure event elsewhere -/
def coverPad (E : Rd d → ℝ → Set Ω) (S : Set (Rd d)) (r₀ : ℝ) : Rd d → ℝ → Set Ω :=
  fun z r => if z ∈ S ∧ r ≤ r₀ then E z r else univ

omit [MeasurableSpace Ω] in
theorem coverPad_of_mem {E : Rd d → ℝ → Set Ω} {S : Set (Rd d)} {r₀ : ℝ} {z : Rd d} {r : ℝ}
    (hzr : z ∈ S ∧ r ≤ r₀) : coverPad E S r₀ z r = E z r := by
  classical
  simp only [coverPad, hzr, and_self, ite_true]

omit [MeasurableSpace Ω] in
theorem coverPad_of_not_mem {E : Rd d → ℝ → Set Ω} {S : Set (Rd d)} {r₀ : ℝ} {z : Rd d} {r : ℝ}
    (hzr : ¬ (z ∈ S ∧ r ≤ r₀)) : coverPad E S r₀ z r = univ := by
  classical
  simp only [coverPad, hzr, ite_false]

theorem coverPad_hyp {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    {E : Rd d → ℝ → Set Ω} {S : Set (Rd d)} {r₀ p : ℝ} (hp1 : p < 1)
    (hE : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) r₀,
      AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r)) :
    (∀ z r, 0 < r → AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (coverPad E S r₀ z r)) ∧
    (∀ z r, 0 < r → ENNReal.ofReal p ≤ P (coverPad E S r₀ z r)) := by
  constructor
  · intro z r hr
    by_cases hzr : z ∈ S ∧ r ≤ r₀
    · rw [coverPad_of_mem hzr]
      exact (hE z hzr.1 r ⟨hr, hzr.2⟩).1
    · rw [coverPad_of_not_mem hzr]
      exact ⟨univ, @MeasurableSet.univ _ (fieldSigma0 h (ann z (r / 4) (4 * r))), EventuallyEq.rfl⟩
  · intro z r hr
    by_cases hzr : z ∈ S ∧ r ≤ r₀
    · rw [coverPad_of_mem hzr]
      exact (hE z hzr.1 r ⟨hr, hzr.2⟩).2
    · rw [coverPad_of_not_mem hzr, measure_univ]
      exact ENNReal.ofReal_le_one.2 hp1.le

end Pad

/-! ## 3. The quantitative covering bound -/

/-- **covering bound, domain-local, quantitative** ([C] Lemma 4.1 for one compact set and one scale): there
are `p ∈ (0,1)` and `C` depending only on `(d, M)` such that, for every whole-space LGF `h`, events `E z r`
a.s. determined modulo constants by `h` on `A_{r/4, 4r}(z)` with `P[E z r] ≥ p` for the active centres `z ∈ S`
and radii `r ∈ (0, r₀]`, and every `K ⊆ B̄_R(0)` with `cthickening κ K ⊆ S`: for `ε ≤ min(r₀, κ)`,
`ε < 1/(R + 2)`, the probability that some `z ∈ K` is not in `B_{r/2}(w)` for a successful `E w r`,
`w ∈ (ε²/(10d))ℤ^d`, `r = 2^{-k} ∈ [ε², ε]`, is at most `C ε^M`. -/
theorem coverRd_prob {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
    ∀ (E : Rd d → ℝ → Set Ω) (S : Set (Rd d)) (r₀ : ℝ),
      (∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) r₀,
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r)) →
    ∀ (K : Set (Rd d)) (R κ : ℝ), 0 ≤ R → K ⊆ closedBall 0 R → cthickening κ K ⊆ S →
    ∀ ε : ℝ, 0 < ε → ε ≤ r₀ → ε ≤ κ → ε < 1 / (R + 2) →
      P {ω | ¬ ∀ z ∈ K, ∃ w ∈ gridPts (ε ^ 2 / (10 * d)), ∃ k : ℕ,
        ε ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ ε ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧ ω ∈ E w (1 / 2 ^ k)} ≤
        ENNReal.ofReal (C * ε ^ M) := by
  obtain ⟨p₀, hp₀, C, HC⟩ := goodScales_everywhere_two (lemmaA1 (by omega)) hd hM
  refine ⟨max p₀ (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt hp₀ (by norm_num), C, ?_⟩
  intro Ω _ P _ h hh E S r₀ hE K R κ hR hKR hKS ε hε hεr hεκ hεR
  have hp1 : max p₀ (1 / 2) < 1 := max_lt hp₀ (by norm_num)
  obtain ⟨hmeas, hprob⟩ := coverPad_hyp hp1 hE
  have hprob' : ∀ z r, 0 < r → ENNReal.ofReal p₀ ≤ P (coverPad E S r₀ z r) := fun z r hr =>
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans (hprob z r hr)
  have hR2 : (0 : ℝ) < R + 2 := by linarith
  have hε1 : ε < 1 := by
    have : 1 / (R + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have H := HC P h hh (coverPad E S r₀) hmeas hprob' 1 one_pos ε ⟨hε, hε1⟩
  simp only [mul_one] at H
  refine (measure_mono ?_).trans H
  intro ω hω
  simp only [mem_ofPred_eq, not_forall, not_exists, not_and] at hω
  obtain ⟨z, hzK, hz⟩ := hω
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs : 0 < ε ^ 2 / (10 * d) := by positivity
  obtain ⟨w, hwG, hwz⟩ := exists_gridPt_near hs z
  have hfac : (d : ℝ) * (ε ^ 2 / (10 * d)) = ε ^ 2 / 10 := by field_simp
  rw [hfac] at hwz
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hzn : ‖z‖ ≤ R := by simpa using hKR hzK
  have hwn : ‖w‖ ≤ R + ε ^ 2 / 10 := by
    have : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
      calc ‖w‖ = ‖z - (z - w)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
    linarith
  have hRinv : R + 1 < 1 / ε := by
    have hprod : ε * (R + 2) < 1 := by
      have := (lt_div_iff₀ hR2).1 hεR
      nlinarith
    exact (lt_div_iff₀ hε).2 (by nlinarith)
  have hwB : w ∈ ball (0 : Rd d) (1 / ε) := by
    rw [mem_ball, dist_zero_right]
    have : ε ^ 2 / 10 < 1 := by nlinarith
    linarith
  have hwS : w ∈ S := hKS (mem_cthickening_of_dist_le w z κ K hzK (by
    rw [dist_eq_norm, norm_sub_rev]; linarith))
  refine ⟨w, ⟨hwG, hwB⟩, fun k hk1 hk2 hkE => ?_⟩
  have hpad : coverPad E S r₀ w (1 / 2 ^ k) = E w (1 / 2 ^ k) := coverPad_of_mem ⟨hwS, hk2.trans hεr⟩
  rw [hpad] at hkE
  refine hz w hwG k hk1 hk2 ?_ hkE
  have : ε ^ 2 / 10 < ε ^ 2 / 2 := by have := pow_pos hε 2; linarith
  linarith

/-! ## 4. Almost surely, eventually along the dyadic meshes -/

theorem sharpMesh_tendsto_zero' : Tendsto sharpMesh atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact h.comp (tendsto_add_atTop_nat 1)

/-- **covering, almost surely and eventually** (Borel–Cantelli over `ε = sharpMesh n = 2^{-(n+1)}` with the
bound `C ε` of `coverRd_prob`): for one active region `S` and one `K ⊆ B̄_R(0)` with `cthickening κ K ⊆ S`. -/
theorem coverRd_ae {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
    ∀ (E : Rd d → ℝ → Set Ω) (S : Set (Rd d)) (r₀ : ℝ),
      (∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) r₀,
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r)) →
    ∀ (K : Set (Rd d)) (R κ : ℝ), 0 ≤ R → K ⊆ closedBall 0 R → 0 < κ → cthickening κ K ⊆ S → 0 < r₀ →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
        sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
        ω ∈ E w (1 / 2 ^ k) := by
  obtain ⟨p, hp, hp1, C, HC⟩ := coverRd_prob hd (M := 1) one_pos
  refine ⟨p, hp, hp1, ?_⟩
  intro Ω _ P _ h hh E S r₀ hE K R κ hR hKR hκ hKS hr₀
  set good : ℝ → Ω → Prop := fun ε ω => ∀ z ∈ K, ∃ w ∈ gridPts (ε ^ 2 / (10 * d)), ∃ k : ℕ,
    ε ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ ε ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧ ω ∈ E w (1 / 2 ^ k) with hgood
  set ok : ℕ → Prop := fun n => sharpMesh n ≤ r₀ ∧ sharpMesh n ≤ κ ∧ sharpMesh n < 1 / (R + 2)
    with hok
  classical
  let B : ℕ → Set Ω := fun n => if ok n then {ω | ¬ good (sharpMesh n) ω} else ∅
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hP : ∀ n, P (B n) ≤ ENNReal.ofReal (max C 0 * sharpMesh n) := by
    intro n
    by_cases hn : ok n
    · simp only [B, hn, ite_true]
      refine (HC P h hh E S r₀ hE K R κ hR hKR hKS (sharpMesh n) (sharpMesh_pos n) hn.1 hn.2.1
        hn.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sharpMesh_pos n).le
    · simp only [B, hn, ite_false, measure_empty]
      exact bot_le
  have hsumR : Summable (fun n => max C 0 * sharpMesh n) := by
    have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift : Summable (fun n : ℕ => sharpMesh n) := by
      simpa only [sharpMesh, pow_succ] using Summable.mul_right (1 / 2 : ℝ) hgeo
    exact Summable.mul_left _ hshift
  have hsum : (∑' n, P (B n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hP)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC0 (sharpMesh_pos n).le) hsumR]
    exact ENNReal.ofReal_ne_top
  have hR2 : (0 : ℝ) < 1 / (R + 2) := one_div_pos.2 (by linarith)
  have hok_ev : ∀ᶠ n : ℕ in atTop, ok n := by
    have h1 := sharpMesh_tendsto_zero'.eventually (Iic_mem_nhds hr₀)
    have h2 := sharpMesh_tendsto_zero'.eventually (Iic_mem_nhds hκ)
    have h3 := sharpMesh_tendsto_zero'.eventually (Iio_mem_nhds hR2)
    filter_upwards [h1, h2, h3] with n a b c
    exact ⟨a, b, c⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, hok_ev] with n hn hokn
  by_contra hbad
  apply hn
  simp only [B, hokn, ite_true, mem_ofPred_eq]
  exact hbad

/-! ## 5. Compact exhaustion and the covering lemma -/

/-- a compact exhaustion of an open set of `ℝ^d` (port of
`SupercriticalConformalCovariance.exists_compact_exhaustion`, `Good/Assembly.lean:23`) -/
theorem exists_compact_exhaustion_rd {d : ℕ} (U : Set (Rd d)) (hU : IsOpen U) :
    ∃ Kn : ℕ → Set (Rd d), (∀ n, IsCompact (Kn n)) ∧ (∀ n, Kn n ⊆ U) ∧
      ∀ A : Set (Rd d), IsCompact A → A ⊆ U → ∃ N, A ⊆ Kn N := by
  let V : TopologicalSpace.Opens (Rd d) := ⟨U, hU⟩
  let Ex : CompactExhaustion V := CompactExhaustion.choice V
  refine ⟨fun n => Subtype.val '' Ex n, fun n => Subtype.isCompact_iff.1 (Ex.isCompact n), ?_, ?_⟩
  · intro n
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro A hA hAU
    have hA' : IsCompact (Subtype.val ⁻¹' A : Set V) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hAU hx⟩, rfl⟩]
      exact hA
    obtain ⟨N, hN⟩ := Ex.exists_superset_of_isCompact hA'
    exact ⟨N, fun x hx => ⟨⟨x, hAU hx⟩, hN hx, rfl⟩⟩

/-- **[C] Lemma 4.1 (covering by successful balls), every `d ≥ 2`.** There is `p ∈ (0,1)` depending only
on `d` such that, for every whole-space LGF `h` on any probability space, every open `U ⊆ ℝ^d` and every
family of events `E z r` which, for each compact set of centres `K ⊆ U` and all radii `r ∈ (0, r₀(K)]`, are
a.s. determined by `h` modulo additive constants on the shell `A(z, r) = A_{r/4, 4r}(z)` ((4.4)) and have
probability `≥ p`: almost surely, simultaneously for every compact `K ⊆ U`, for all large `n`
(`ε = sharpMesh n = 2^{-(n+1)}`), every `z ∈ K` lies in `B_{r/2}(w)` for some successful `E w r` with
`w ∈ (ε²/(10d))ℤ^d`, `r = 2^{-k}`, `ε² ≤ r ≤ ε`, and `B̄_{4r}(w) ⊆ U`. -/
theorem coverLemmaRd {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P → ∀ U : Set (Rd d), IsOpen U → ∀ E : Rd d → ℝ → Set Ω,
      (∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioc (0 : ℝ) r₀,
        AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r)) →
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
        ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
          sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
          closedBall w (4 * (1 / 2 ^ k)) ⊆ U ∧ ω ∈ E w (1 / 2 ^ k) := by
  obtain ⟨p, hp, hp1, HB⟩ := coverRd_ae hd
  refine ⟨p, hp, hp1, ?_⟩
  intro Ω _ P _ h hh U hU E hE
  obtain ⟨Kn, hKnc, hKnU, hKn⟩ := exists_compact_exhaustion_rd U hU
  choose κ hκ hκU using fun n => (hKnc n).exists_cthickening_subset_open hU (hKnU n)
  have hall : ∀ n, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ z ∈ Kn n,
      ∃ w ∈ gridPts (sharpMesh m ^ 2 / (10 * d)), ∃ k : ℕ,
        sharpMesh m ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh m ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
        ω ∈ E w (1 / 2 ^ k) := by
    intro n
    have hSc : IsCompact (cthickening (κ n / 2) (Kn n)) := (hKnc n).cthickening
    have hSU : cthickening (κ n / 2) (Kn n) ⊆ U :=
      (cthickening_mono (by linarith [hκ n]) _).trans (hκU n)
    obtain ⟨r₀, hr₀, Hr⟩ := hE _ hSc hSU
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hKnc n).isBounded
    have hKR : Kn n ⊆ closedBall 0 (max R 0) := fun x hx => by
      rw [mem_closedBall, dist_zero_right]; exact (hR x hx).trans (le_max_left _ _)
    exact HB P h hh E _ r₀ Hr (Kn n) (max R 0) (κ n / 2) (le_max_right _ _) hKR
      (by linarith [hκ n]) subset_rfl hr₀
  filter_upwards [ae_all_iff.2 hall] with ω hω K hK hKU
  obtain ⟨N, hN⟩ := hKn K hK hKU
  have hsmall : ∀ᶠ m : ℕ in atTop, 5 * sharpMesh m ≤ κ N := by
    have : Tendsto (fun m => 5 * sharpMesh m) atTop (𝓝 0) := by
      simpa using sharpMesh_tendsto_zero'.const_mul (5 : ℝ)
    exact this.eventually (Iic_mem_nhds (hκ N))
  filter_upwards [hω N, hsmall] with m hm h5 z hz
  obtain ⟨w, hwG, k, hk1, hk2, hzw, hkE⟩ := hm z (hN hz)
  refine ⟨w, hwG, k, hk1, hk2, hzw, fun y hy => hκU N ?_, hkE⟩
  refine mem_cthickening_of_dist_le y z (κ N) (Kn N) (hN hz) ?_
  rw [mem_closedBall] at hy
  have hzw' : dist w z < 1 / 2 ^ k / 2 := by rw [dist_eq_norm, norm_sub_rev]; exact hzw
  have hpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
  calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
    _ ≤ 4 * (1 / 2 ^ k) + 1 / 2 ^ k / 2 := by linarith
    _ ≤ 5 * sharpMesh m := by linarith
    _ ≤ κ N := h5

/-! ## 6. The website's σ-algebra (4.4) -/

/-- **(4.4) ⇒ modulo constants**: an event a.s. determined by `(h − h_r(z))|_{A(z,r)}` (the restriction of the
recentred field to the open shell `A_{r/4, 4r}(z)`) is a.s. determined by the mean-zero pairings of `h` in that
shell (`HigherDimLQGMetric.shellBridge_aeDeterminedSigma`). -/
theorem aeEventIn_of_recentredShell {d : ℕ} (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (z : Rd d) {r : ℝ}
    (hr : 0 < r) {E : Set Ω}
    (hE : AEEventIn P (fieldSigmaRd (fun ω => addConst (h ω) (-sphereAvg (h ω) r z))
      (shellOpen z (r / 4) (4 * r))) E) :
    AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) E := by
  obtain ⟨F, hF, hEF⟩ := hE
  have H := shellBridge_aeDeterminedSigma hd hh z (a := 1 / 4) (b := 4) (by norm_num) (by norm_num) hr
  have e1 : (1 / 4 : ℝ) * r = r / 4 := by ring
  rw [e1] at H
  obtain ⟨G, hG, hFG⟩ := H F hF
  exact ⟨G, hG, hEF.trans hFG⟩

/-- **[C] Lemma 4.1 with the hypothesis exactly in the website's form (4.4)**: `coverLemmaRd` for events a.s.
determined by the restriction of `h − h_r(z)` to the open shell `A(z, r) = A_{r/4, 4r}(z)`. -/
theorem coverLemmaRd_recentred {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P → ∀ U : Set (Rd d), IsOpen U → ∀ E : Rd d → ℝ → Set Ω,
      (∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioc (0 : ℝ) r₀,
        AEEventIn P (fieldSigmaRd (fun ω => addConst (h ω) (-sphereAvg (h ω) r z))
          (shellOpen z (r / 4) (4 * r))) (E z r) ∧ ENNReal.ofReal p ≤ P (E z r)) →
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
        ∃ w ∈ gridPts (sharpMesh n ^ 2 / (10 * d)), ∃ k : ℕ,
          sharpMesh n ^ 2 ≤ 1 / 2 ^ k ∧ 1 / 2 ^ k ≤ sharpMesh n ∧ ‖z - w‖ < 1 / 2 ^ k / 2 ∧
          closedBall w (4 * (1 / 2 ^ k)) ⊆ U ∧ ω ∈ E w (1 / 2 ^ k) := by
  obtain ⟨p, hp, hp1, H⟩ := coverLemmaRd hd
  refine ⟨p, hp, hp1, ?_⟩
  intro Ω _ P _ h hh U hU E hE
  refine H P h hh U hU E fun K hK hKU => ?_
  obtain ⟨r₀, hr₀, Hr⟩ := hE K hK hKU
  exact ⟨r₀, hr₀, fun z hz r hr =>
    ⟨aeEventIn_of_recentredShell hd hh z hr.1 (Hr z hz r hr).1, (Hr z hz r hr).2⟩⟩

end SmallParameterAllDim.Mob
