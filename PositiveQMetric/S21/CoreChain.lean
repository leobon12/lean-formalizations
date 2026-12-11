import PositiveQMetric.S21.CanonicalGrid
import PositiveQMetric.S15.Density

/-!
# SV-21.3: the per-centre density from S15's core envelope

Lemma 13.14's chain at one centre `c` (blueprint SV-21.3, "put `q = ε/(c_g+ε)`
and iterate the additive recurrence … the moment bound for the normalized series
`Σ q^j s_{k-j} Y_{k-j}/s_k`"): fixed 64-adic cubes `radius k = r₀ 64^{-k}` about
`c`, units `u k` and S15's intrinsic cores `Y_k = localCoreExcess` of the canonical
metric on the annulus `k` (arms and connectors in the closed annulus
`(cbox c (64 radius k) \ obox c (radius k)) ∩ K`, so that cores of different levels
depend on the field in disjoint annuli — needed for S15's block inequality).

* `s21CoreEnv`: the normalized core envelope `Σ_{k<N} q^{N-1-k} (u_k/u_N)(Y_k + δ₀)`;
* `s21_siteSlackEnvelope_of_coreEnv`: if at depth `N` (innermost cube of radius
  `≥ 4r`) the cores are finite, the normalized envelope is `≤ cap`, the terminal term
  is `q^N L_max ≤ cap₂ u_N`, and `u_N (cap₂ + cap/(c_g+ε)) ≤ A_H s_r(z)` for every
  site `z` within `r` of `c`, then the canonical slack envelope holds at all these
  sites (`s21_siteSlackEnvelope_of_cores`);
* `S21CoreEnvDensity` and `s21_siteChainDensity_of_coreEnv`: the per-centre density
  of SV-21.3 (`S21SiteChainDensity`) follows from the density of these numerical
  conditions — a statement about S15's core field and the units only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open S15

/-- The normalized core envelope at depth `N`. -/
def s21CoreEnv (q : ℝ) (u Y : ℕ → ℝ) (δ₀ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, q ^ (N - 1 - k) * (u k / u N) * (Y k + δ₀)

/-- The S15 core of the annulus `k` of the 64-adic chain about `c`: code domain and
internal-metric buffer are the closed annulus `cbox(64 r_k) \\ obox(r_k)` inside `K`. -/
def s21ChainCore {d : ℕ} (E : ExtMetric (Space d)) (K : Set (Space d)) (c : Space d)
    (r₀ ε C : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  localCoreExcess (localRho E ((HigherDimLFPP.DGZ.cbox c (64 * (r₀ * 64⁻¹ ^ k)) \
      HigherDimLFPP.DGZ.obox c (r₀ * 64⁻¹ ^ k)) ∩ K))
    ((HigherDimLFPP.DGZ.cbox c (64 * (r₀ * 64⁻¹ ^ k)) \ HigherDimLFPP.DGZ.obox c (r₀ * 64⁻¹ ^ k)) ∩ K)
    (HigherDimLFPP.DGZ.cbox c (r₀ * 64⁻¹ ^ k))
    (HigherDimLFPP.DGZ.obox c (64 * (r₀ * 64⁻¹ ^ k))) (ε / C) (u k)

/-- **The site envelope from the numerical core-envelope conditions.** -/
theorem s21_siteSlackEnvelope_of_coreEnv {d : ℕ} (E : ExtMetric (Space d))
    (hval : Continuous E.val) (K : Set (Space d)) (s : ℝ → Space d → ℝ)
    {C α ε AH Lmax ρtop r r₀ δ₀ cap cap₂ : ℝ} (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε)
    (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) (c : Space d) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) (N : ℕ)
    (hdepth : 4 * r ≤ r₀ * 64⁻¹ ^ N) (htop : 64 * r₀ + r ≤ ρtop)
    (hfin : ∀ k < N, s21ChainCore E K c r₀ ε C u k ≠ ⊤)
    (henv : s21CoreEnv (ε / (C - α + ε)) u (fun k => (s21ChainCore E K c r₀ ε C u k).toReal)
      δ₀ N ≤ cap)
    (hterm : (ε / (C - α + ε)) ^ N * Lmax ≤ cap₂ * u N)
    (z : Space d) (hz : cubicalRadius (z - c) < r)
    (hunit : u N * (cap₂ + cap / (C - α + ε)) ≤ AH * s r z) :
    S21SiteSlackEnvelope E K s C α ε 64 AH Lmax ρtop z r := by
  have hcg : 0 < C - α + ε := by linarith
  set radius : ℕ → ℝ := fun k => r₀ * 64⁻¹ ^ k with hradius
  have hrad : ∀ k, 0 < radius k := fun k => by positivity
  have hnest : ∀ k, 64 * radius (k + 1) ≤ radius k := fun k => by
    simp only [hradius, pow_succ]
    ring_nf
    rfl
  have hcoord : ∀ (v : Space d) (i : Fin d), |v i| ≤ cubicalRadius v := fun v i =>
    norm_le_pi_norm (fun j : Fin d => v j) i
  have hcube : ∀ y : Space d, cubicalRadius (y - z) ≤ 3 * r →
      y ∈ HigherDimLFPP.DGZ.cbox c (radius N) := by
    intro y hy i
    have h1 := cubicalRadius_sub_le y z c
    have h2 := hcoord (y - c) i
    simp only [PiLp.sub_apply] at h2
    have : radius N = r₀ * 64⁻¹ ^ N := rfl
    linarith
  have htopbox : HigherDimLFPP.DGZ.obox c (64 * radius 0) ⊆ HigherDimLFPP.DGZ.obox z ρtop := by
    intro y hy i
    have h1 : |y i - c i| < 64 * r₀ := by simpa [hradius] using hy i
    have h2 := hcoord (z - c) i
    simp only [PiLp.sub_apply] at h2
    calc |y i - z i| = |(y i - c i) - (z i - c i)| := by ring_nf
      _ ≤ |y i - c i| + |z i - c i| := abs_sub _ _
      _ < 64 * r₀ + r := by linarith
      _ ≤ ρtop := htop
  have huN := hu N
  refine s21_siteSlackEnvelope_of_cores E hval K s hC z c radius
    (fun k => (HigherDimLFPP.DGZ.cbox c (64 * radius k) \ HigherDimLFPP.DGZ.obox c (radius k)) ∩ K) u (fun k => u k * δ₀) N hrad hnest
    hcube htopbox (fun k => inter_subset_right) (fun k => subset_rfl) hu
    (fun k => mul_pos (hu k) hδ₀) hfin ?_
  -- the envelope
  set q := ε / (C - α + ε) with hq
  have hsum : ∑ k ∈ Finset.range N, q ^ (N - 1 - k) *
      ((u k * (s21ChainCore E K c r₀ ε C u k).toReal + u k * δ₀) / (C - α + ε)) =
      u N / (C - α + ε) * s21CoreEnv q u (fun k => (s21ChainCore E K c r₀ ε C u k).toReal) δ₀ N := by
    unfold s21CoreEnv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  have hsum' : ∑ k ∈ Finset.range N, q ^ (N - 1 - k) *
      ((u k * (localCoreExcess (localRho E ((HigherDimLFPP.DGZ.cbox c (64 * radius k) \
          HigherDimLFPP.DGZ.obox c (radius k)) ∩ K))
        ((HigherDimLFPP.DGZ.cbox c (64 * radius k) \ HigherDimLFPP.DGZ.obox c (radius k)) ∩ K)
        (HigherDimLFPP.DGZ.cbox c (radius k))
        (HigherDimLFPP.DGZ.obox c (64 * radius k)) (ε / C) (u k)).toReal + u k * δ₀) /
        (C - α + ε)) =
      u N / (C - α + ε) * s21CoreEnv q u (fun k => (s21ChainCore E K c r₀ ε C u k).toReal) δ₀ N :=
    hsum
  rw [hsum']
  have h1 : u N / (C - α + ε) * s21CoreEnv q u (fun k => (s21ChainCore E K c r₀ ε C u k).toReal)
      δ₀ N ≤ u N / (C - α + ε) * cap := mul_le_mul_of_nonneg_left henv (by positivity)
  have h2 : u N / (C - α + ε) * cap = u N * (cap / (C - α + ε)) := by ring
  nlinarith

/-- **The numerical core-envelope density at one centre** (S15's chain at the
centre `c` of `K_{0,R}`, top radius `r₀ = ρR/128`, outer ratio `64`): outside
probability `Cc e^{-(1+2d log 64)|Win|}`, either the canonical metric is not
continuous or at most a sixteenth of the window levels `j` fail to have a depth
`N` with innermost cube `≥ 4·64^j`, finite cores, normalized core envelope
`≤ cap`, terminal term `q^N A S ≤ cap₂ u_N`, and unit ratio
`u_N (cap₂ + cap/(c_g+ε)) ≤ A_H s_{64^j}(z)` for the sites `z` within `9/16·64^j` of `c`. -/
def S21CoreEnvDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    (C α ε AH : ℝ) : Prop :=
  ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ δ₀ cap cap₂ Cc : ℝ, 0 < δ₀ ∧ 0 ≤ Cc ∧
    ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space d,
    cubicalRadius (c - 0) ≤ 6 * R →
    P {ω | ¬ (Continuous (E ω).val →
        16 * {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∃ N : ℕ,
          2 * (64 : ℝ) ^ j ≤ ρ * R ∧ 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 * 64⁻¹ ^ N ∧
          (∀ k < N, s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
            (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k ≠ ⊤) ∧
          s21CoreEnv (ε / (C - α + ε)) (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω)
            (fun k => (s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
              (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k).toReal) δ₀ N ≤ cap ∧
          (ε / (C - α + ε)) ^ N * (A * S R ω) ≤ cap₂ * s (ρ * R / 128 * 64⁻¹ ^ N) c ω ∧
          ∀ z : Space d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s (ρ * R / 128 * 64⁻¹ ^ N) c ω * (cap₂ + cap / (C - α + ε)) ≤
              AH * s ((64 : ℝ) ^ j) z ω}.ncard ≤ (HigherDimLQGMetric.scaleWin η R).ncard)}
      ≤ ENNReal.ofReal (Cc * Real.exp (-(1 + 2 * d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard))

/-- **SV-21.3's per-centre density from the numerical core-envelope density**
(outer ratio `64`), given a.s. continuity of the canonical metric and positive units. -/
theorem s21_siteChainDensity_of_coreEnv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    {C α ε AH : ℝ} (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε)
    (hcont : ∀ᵐ ω ∂P, Continuous (E ω).val)
    (hspos : ∀ r : ℝ, 0 < r → ∀ z ω, 0 < s r z ω)
    (hcore : S21CoreEnvDensity P E s S C α ε AH) :
    S21SiteChainDensity P E s S C α ε 64 AH := by
  intro A ρ hA hρ
  obtain ⟨δ₀, cap, cap₂, Cc, hδ₀, hCc, hden⟩ := hcore A ρ hA hρ
  refine ⟨Cc, hCc, fun R hR η hη0 hη1 c hc6 => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R
  have hWfin : W.Finite := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  have hd := hden R hR η hη0 hη1 c hc6
  refine (measure_mono_ae (hcont.mono fun ω hc hω => ?_)).trans hd
  intro himp
  apply hω
  have hgood := himp hc
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_
    (hWfin.subset fun j hj => hj.1))) hgood
  rintro j ⟨hjW, hj⟩
  refine ⟨hjW, fun hex => hj ?_⟩
  obtain ⟨N, h2, hdepth, hfin, henv, hterm, hunit⟩ := hex
  intro z hz
  have hr₀ : 0 < ρ * R / 128 := by positivity
  exact s21_siteSlackEnvelope_of_coreEnv (E ω) hc (cappedConstraint (0 : Space d) R)
    (fun r z => s r z ω) hC hα hε hr₀ hδ₀ c (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω)
    (fun k => hspos _ (by positivity) _ _) N hdepth (by linarith) hfin henv hterm z
    (hz.trans_le (by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; linarith))
    (hunit z hz)

/-- **The core envelope satisfies S15's drift recurrence** (with equality):
`A_{k+1} = Y'_{k+1} + q R'_{k+1} A_k`, `Y'_{k+1} = (u_k/u_{k+1})(Y_k + δ₀)`,
`R'_{k+1} = u_k/u_{k+1}`. -/
theorem s21_coreEnv_succ (q : ℝ) {u : ℕ → ℝ} (hu : ∀ k, u k ≠ 0) (Y : ℕ → ℝ) (δ₀ : ℝ) (k : ℕ) :
    s21CoreEnv q u Y δ₀ (k + 1) =
      u k / u (k + 1) * (Y k + δ₀) + q * (u k / u (k + 1)) * s21CoreEnv q u Y δ₀ k := by
  unfold s21CoreEnv
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hpow : k - i = (k - 1 - i) + 1 := by omega
  rw [hpow, pow_succ]
  field_simp [hu k, hu (k + 1), hu i]

theorem s21_coreEnv_zero (q : ℝ) (u Y : ℕ → ℝ) (δ₀ : ℝ) : s21CoreEnv q u Y δ₀ 0 = 0 := by
  simp [s21CoreEnv]

/-- **S15's drift density for SV-21.3's core envelope at one centre**: with the
recurrence of `s21_coreEnv_succ`, `q = e^{-a}`, S15's
`capped_envelope_chain_density` applies verbatim; its hypotheses (local
σ-algebras, colored block inequality, measurability and locality of the
normalized cores `Y'` and unit ratios `R'`, uniform core moments, Gaussian
ratio moments) are the canonical-field inputs of Lemma 13.14 (SV-15.14–15.15). -/
theorem s21_coreEnv_drift_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV δ₀ : ℝ} (hp : 0 < p) (ha : 0 < a) (hδ₀ : 0 ≤ δ₀)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    (u Y : ℕ → Ω → ℝ) (hu : ∀ k ω, 0 < u k ω) (hY0 : ∀ k ω, 0 ≤ Y k ω)
    (hmeasA : ∀ k, Measurable fun ω => s21CoreEnv (Real.exp (-a)) (fun i => u i ω)
      (fun i => Y i ω) δ₀ k)
    (hmeasY : ∀ k, Measurable fun ω => u k ω / u (k + 1) ω * (Y k ω + δ₀))
    (hmeasR : ∀ k, Measurable fun ω => u k ω / u (k + 1) ω)
    (hYlocal : ∀ k, Measurable[localSigma k] fun ω => u k ω / u (k + 1) ω * (Y k ω + δ₀))
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (u k ω / u (k + 1) ω) + Real.log 2))
    (hcore : ∀ (v : ℝ), 1 ≤ v → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |u k ω / u (k + 1) ω * (Y k ω + δ₀)|) ^ v ∂μ ≤ M)
    (hgauss : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (u k ω / u (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV))) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter (fun k => Real.exp (b + a) - 1 <
          s21CoreEnv (Real.exp (-a)) (fun i => u i ω) (fun i => Y i ω) δ₀ (k + 1))).card : ℝ)} ≤
        1 ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  -- S15 indexing: `Y'(k+1)`, `R'(k+1)`; the values at index `0` are irrelevant
  let A' : ℕ → Ω → ℝ := fun k ω => s21CoreEnv (Real.exp (-a)) (fun i => u i ω) (fun i => Y i ω) δ₀ k
  let Y' : ℕ → Ω → ℝ := fun k ω => match k with
    | 0 => 0
    | k + 1 => u k ω / u (k + 1) ω * (Y k ω + δ₀)
  let R' : ℕ → Ω → ℝ := fun k ω => match k with
    | 0 => 1
    | k + 1 => u k ω / u (k + 1) ω
  have hA0 : ∀ k ω, 0 ≤ A' k ω := fun k ω => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (div_nonneg (hu i ω).le (hu k ω).le)) (by linarith [hY0 i ω])
  have hY'0 : ∀ k ω, 0 ≤ Y' k ω := by
    intro k ω
    cases k with
    | zero => exact le_rfl
    | succ k => exact mul_nonneg (div_nonneg (hu k ω).le (hu (k + 1) ω).le) (by linarith [hY0 k ω])
  have hR'0 : ∀ k ω, 0 < R' k ω := by
    intro k ω
    cases k with
    | zero => exact one_pos
    | succ k => exact div_pos (hu k ω) (hu (k + 1) ω)
  have hmY' : ∀ k, Measurable (Y' k) := by
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact hmeasY k
  have hmR' : ∀ k, Measurable (R' k) := by
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact hmeasR k
  have hrec : ∀ ω k, A' (k + 1) ω ≤ Y' (k + 1) ω + Real.exp (-a) * R' (k + 1) ω * A' k ω := by
    intro ω k
    exact le_of_eq (by
      simp only [A', Y', R']
      rw [s21_coreEnv_succ _ (fun i => (hu i ω).ne')])
  have hcore' : ∀ (v : ℝ), 1 ≤ v → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |Y' k ω|) ^ v ∂μ ≤ M := by
    intro v hv
    obtain ⟨M, hM, hMk⟩ := hcore v hv
    refine ⟨max M 0, max_lt hM ENNReal.zero_lt_top, fun k => ?_⟩
    cases k with
    | zero =>
      have : (fun ω => (ENNReal.ofReal |Y' 0 ω|) ^ v) = fun _ => 0 := by
        funext ω
        simp only [Y', abs_zero, ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos (by linarith)
      rw [this, lintegral_zero]; exact bot_le
    | succ k => exact (hMk k).trans (le_max_left _ _)
  have hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A' 0 ω))) ∂μ ≤ 1 := by
    have : ∀ ω, A' 0 ω = 0 := fun ω => s21_coreEnv_zero _ _ _ _
    simp only [this, add_zero, Real.log_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, le_refl]
  exact capped_envelope_chain_density localSigma hSigma hℓ color hp ha hblock A' Y' R' hmeasA
    hmY' hmR' hA0 hY'0 hR'0 hrec hYlocal hVlocal hcore' hgauss hinit

/-- **Counting at the chain depths** (deterministic): if the depth map `Nf` of the
window levels is injective with values `≤ n`, then the number of window levels
whose depth has envelope `> cap` is at most S15's exceedance count
`#{k < n : cap < A_{k+1}}` (`A_0 = 0 ≤ cap`). -/
theorem s21_depth_exceed_card_le {Aenv : ℕ → ℝ} {cap : ℝ} (hcap : 0 ≤ cap) (hA0 : Aenv 0 = 0)
    (W : Set ℤ) (hW : W.Finite) (Nf : ℤ → ℕ) (hinj : InjOn Nf W) {n : ℕ}
    (hle : ∀ j ∈ W, Nf j ≤ n) :
    {j ∈ W | cap < Aenv (Nf j)}.ncard ≤
      ((Finset.range n).filter (fun k => cap < Aenv (k + 1))).card := by
  classical
  have hfin : {j ∈ W | cap < Aenv (Nf j)}.Finite := hW.subset fun j hj => hj.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn (fun j => Nf j - 1)
  · intro j hj
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq] at hj
    have hpos : 0 < Nf j := by
      by_contra h0
      push_neg at h0
      have : Nf j = 0 := by omega
      rw [this, hA0] at hj
      linarith [hj.2]
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨by have := hle j hj.1; omega, ?_⟩
    rw [Nat.sub_add_cancel hpos]
    exact hj.2
  · intro j hj j' hj' heq
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq] at hj hj'
    have hp : 0 < Nf j := by
      by_contra h0; push_neg at h0
      have : Nf j = 0 := by omega
      rw [this, hA0] at hj; linarith [hj.2]
    have hp' : 0 < Nf j' := by
      by_contra h0; push_neg at h0
      have : Nf j' = 0 := by omega
      rw [this, hA0] at hj'; linarith [hj'.2]
    have : Nf j = Nf j' := by
      have := heq; simp only at this; omega
    exact hinj hj.1 hj'.1 this

/-- **Assembly of the window-level count** (deterministic): with the depth map
`Nf`, every window level is good unless its depth fails one of the four
conditions; so if the envelope exceedances along the chain, and the failures of
finiteness, terminal and unit-ratio conditions at the depths, are few, then at
most a sixteenth of the levels fail. -/
theorem s21_window_count_of_components {W : Set ℤ} (hW : W.Finite) (Nf : ℤ → ℕ)
    (Good : ℤ → ℕ → Prop) (envOK finOK termOK unitOK : ℤ → ℕ → Prop)
    (hgood : ∀ j ∈ W, envOK j (Nf j) → finOK j (Nf j) → termOK j (Nf j) →
      unitOK j (Nf j) → Good j (Nf j))
    {m₁ m₂ m₃ m₄ : ℕ}
    (h₁ : {j ∈ W | ¬ envOK j (Nf j)}.ncard ≤ m₁) (h₂ : {j ∈ W | ¬ finOK j (Nf j)}.ncard ≤ m₂)
    (h₃ : {j ∈ W | ¬ termOK j (Nf j)}.ncard ≤ m₃) (h₄ : {j ∈ W | ¬ unitOK j (Nf j)}.ncard ≤ m₄)
    (hsum : 16 * (m₁ + m₂ + m₃ + m₄) ≤ W.ncard) :
    16 * {j ∈ W | ¬ ∃ N, Good j N}.ncard ≤ W.ncard := by
  have hsub : {j ∈ W | ¬ ∃ N, Good j N} ⊆ {j ∈ W | ¬ envOK j (Nf j)} ∪
      {j ∈ W | ¬ finOK j (Nf j)} ∪ {j ∈ W | ¬ termOK j (Nf j)} ∪ {j ∈ W | ¬ unitOK j (Nf j)} := by
    rintro j ⟨hjW, hj⟩
    by_contra hno
    simp only [mem_union, mem_setOf_eq, not_or, not_and, not_not] at hno
    exact hj ⟨Nf j, hgood j hjW (hno.1.1.1 hjW) (hno.1.1.2 hjW) (hno.1.2 hjW) (hno.2 hjW)⟩
  have hfin := fun (Q : ℤ → Prop) => (hW.subset (fun j (hj : j ∈ {j ∈ W | Q j}) => hj.1))
  have c0 := Set.ncard_le_ncard hsub ((((hfin _).union (hfin _)).union (hfin _)).union (hfin _))
  have c1 := Set.ncard_union_le ({j ∈ W | ¬ envOK j (Nf j)} ∪ {j ∈ W | ¬ finOK j (Nf j)} ∪
    {j ∈ W | ¬ termOK j (Nf j)}) {j ∈ W | ¬ unitOK j (Nf j)}
  have c2 := Set.ncard_union_le ({j ∈ W | ¬ envOK j (Nf j)} ∪ {j ∈ W | ¬ finOK j (Nf j)})
    {j ∈ W | ¬ termOK j (Nf j)}
  have c3 := Set.ncard_union_le {j ∈ W | ¬ envOK j (Nf j)} {j ∈ W | ¬ finOK j (Nf j)}
  omega

/-- The depth of the window level `j` on the 64-adic chain of top radius `r₀`. -/
def s21Depth (r₀ : ℝ) (j : ℤ) : ℕ := ⌊Real.logb 64 (r₀ / (4 * (64 : ℝ) ^ j))⌋₊

theorem s21Depth_spec {r₀ : ℝ} {j : ℤ} (h : 4 * (64 : ℝ) ^ j ≤ r₀) :
    4 * (64 : ℝ) ^ j ≤ r₀ * 64⁻¹ ^ s21Depth r₀ j := by
  have hpos : 0 < 4 * (64 : ℝ) ^ j := by positivity
  have hr₀ : 0 < r₀ := hpos.trans_le h
  set x := Real.logb 64 (r₀ / (4 * (64 : ℝ) ^ j)) with hx
  have hx0 : 0 ≤ x := Real.logb_nonneg (by norm_num) ((one_le_div hpos).mpr h)
  have hN : (s21Depth r₀ j : ℝ) ≤ x := Nat.floor_le hx0
  have h64 : (64 : ℝ) ^ (s21Depth r₀ j : ℝ) ≤ (64 : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
  rw [Real.rpow_natCast, hx, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h64
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hpos] at h64
  linarith

theorem s21Depth_injOn {r₀ : ℝ} (hr₀ : 0 < r₀) (W : Set ℤ)
    (hW : ∀ j ∈ W, 4 * (64 : ℝ) ^ j ≤ r₀) : InjOn (s21Depth r₀) W := by
  intro j hj j' hj' heq
  have hval : ∀ i : ℤ, Real.logb 64 (r₀ / (4 * (64 : ℝ) ^ i)) = Real.logb 64 (r₀ / 4) - i := by
    intro i
    have hz : Real.logb 64 ((64 : ℝ) ^ i) = i := by
      have h64 : Real.log 64 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [Real.logb, Real.log_zpow]
      field_simp
    rw [div_mul_eq_div_div, Real.logb_div (by positivity) (by positivity), hz]
  have hnn : ∀ i ∈ W, 0 ≤ Real.logb 64 (r₀ / 4) - i := by
    intro i hi
    rw [← hval]
    exact Real.logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr (hW i hi))
  have h1 := Nat.floor_le (hnn j hj)
  have h2 := Nat.lt_floor_add_one (Real.logb 64 (r₀ / 4) - j)
  have h3 := Nat.floor_le (hnn j' hj')
  have h4 := Nat.lt_floor_add_one (Real.logb 64 (r₀ / 4) - j')
  unfold s21Depth at heq
  rw [hval, hval] at heq
  rw [heq] at h1 h2
  have hlt : |(j : ℝ) - j'| < 1 := by rw [abs_lt]; constructor <;> linarith
  have : |j - j'| < 1 := by exact_mod_cast hlt
  have := abs_lt.mp this
  omega

theorem s21Depth_le {ρ R η : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hη : 0 < η) {j : ℤ}
    (hj : j ∈ HigherDimLQGMetric.scaleWin η R) :
    s21Depth (ρ * R / 128) j ≤ ⌊Real.logb 64 (ρ / (512 * η ^ 2))⌋₊ := by
  apply Nat.floor_le_floor
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have hlow : η ^ 2 * R ≤ (64 : ℝ) ^ j := hj.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hρ hR]

theorem s21_scaleWin_ncard_le {η R : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hR : 0 < R) :
    ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) ≤ Real.logb 64 η⁻¹ + 1 := by
  rw [HigherDimLQGMetric.s4c_scaleWin_eq_Icc hη hR, Set.ncard_eq_toFinset_card',
    Set.toFinset_Icc, Int.card_Icc]
  have hb := Int.floor_le (Real.logb 64 (η * R))
  have ha := Int.le_ceil (Real.logb 64 (η ^ 2 * R))
  have hdiff : Real.logb 64 (η * R) - Real.logb 64 (η ^ 2 * R) = Real.logb 64 η⁻¹ := by
    rw [← Real.logb_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rcases le_or_gt (⌊Real.logb 64 (η * R)⌋ + 1 - ⌈Real.logb 64 (η ^ 2 * R)⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]
    push_cast
    have hpos : 0 ≤ Real.logb 64 η⁻¹ + 1 := by
      have := Real.logb_nonneg (b := 64) (by norm_num) (one_le_inv_iff₀.mpr ⟨hη, hη1⟩)
      linarith
    exact hpos
  · have : ((⌊Real.logb 64 (η * R)⌋ + 1 - ⌈Real.logb 64 (η ^ 2 * R)⌉).toNat : ℝ) =
        ((⌊Real.logb 64 (η * R)⌋ + 1 - ⌈Real.logb 64 (η ^ 2 * R)⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h.le
    rw [this]
    push_cast
    linarith

/-- The core envelope at depth `N` of the chain about `c` in `K_{0,R}` (top radius `ρR/128`). -/
def s21ChainEnvAt {d : ℕ} {Ω : Type*} (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (C α ε ρ R δ₀ : ℝ) (c : Space d) (ω : Ω) (N : ℕ) : ℝ :=
  s21CoreEnv (ε / (C - α + ε)) (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω)
    (fun k => (s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
      (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k).toReal) δ₀ N

/-- Finiteness, terminal and unit-ratio conditions at depth `N` for the level `j`. -/
def s21ChainLevelOK {d : ℕ} {Ω : Type*} (E : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ) (C α ε AH A ρ R cap cap₂ : ℝ) (c : Space d)
    (ω : Ω) (j : ℤ) (N : ℕ) : Prop :=
  (∀ k < N, s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
      (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k ≠ ⊤) ∧
    (ε / (C - α + ε)) ^ N * (A * S R ω) ≤ cap₂ * s (ρ * R / 128 * 64⁻¹ ^ N) c ω ∧
    ∀ z : Space d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
      s (ρ * R / 128 * 64⁻¹ ^ N) c ω * (cap₂ + cap / (C - α + ε)) ≤ AH * s ((64 : ℝ) ^ j) z ω

/-- The two component densities of SV-21.3's per-centre chain: S15's drift density
of the core envelope along the chain (fraction `1/160`, rate `1 + 2d log 64`), and the
window density (`≤ 1/64`) of failures of finiteness, terminal and unit-ratio
conditions at the depths `s21Depth`. -/
def S21CoreEnvComponents {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ)
    (C α ε AH : ℝ) : Prop :=
  ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ δ₀ cap cap₂ C₁ C₂ : ℝ, 0 < δ₀ ∧ 0 ≤ cap ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    (∀ R : ℝ, 0 < R → ∀ (c : Space d) (n : ℕ),
      P {ω | (n : ℝ) / 160 < (((Finset.range n).filter
        (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(1 + 2 * d * Real.log 64) * n))) ∧
    (∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space d,
      cubicalRadius (c - 0) ≤ 6 * R →
      P {ω | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
        ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j
          (s21Depth (ρ * R / 128) j)}.ncard : ℝ)} ≤
        ENNReal.ofReal (C₂ * Real.exp (-(1 + 2 * d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard)))

/-- **The numerical per-centre density from its two components.** -/
theorem s21_coreEnvDensity_of_components {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) (S : ℝ → Ω → ℝ) {C α ε AH : ℝ}
    (hcomp : S21CoreEnvComponents P E s S C α ε AH) :
    S21CoreEnvDensity P E s S C α ε AH := by
  intro A ρ hA hρ
  obtain ⟨δ₀, cap, cap₂, C₁, C₂, hδ₀, hcap, hC₁, hC₂, hdrift, hrest⟩ := hcomp A ρ hA hρ
  set rate : ℝ := 1 + 2 * d * Real.log 64 with hrate
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hrate0 : 0 < rate := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; positivity
  set c' : ℝ := 2 + |Real.logb 64 (ρ / 512)| with hc'
  set W₂ : ℝ := max (Real.logb 64 (512 / ρ) + 1) (4 * c' + 4) with hW₂
  refine ⟨δ₀, cap, cap₂, C₁ * Real.exp rate + C₂ + Real.exp (rate * W₂), hδ₀, by positivity,
    fun R hR η hη0 hη1 c hc6 => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R with hWdef
  have hWfin : W.Finite := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set Cc := C₁ * Real.exp rate + C₂ + Real.exp (rate * W₂) with hCc
  by_cases hsmall : (W.ncard : ℝ) ≤ W₂
  · -- short windows: the bound is at least one
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ Real.exp (rate * W₂) * Real.exp (-rate * W.ncard) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 : Real.exp (rate * W₂) ≤ Cc := by
      rw [hCc]; nlinarith [Real.exp_pos rate, Real.exp_pos (rate * W₂)]
    calc (1 : ℝ) ≤ Real.exp (rate * W₂) * Real.exp (-rate * W.ncard) := h1
      _ ≤ Cc * Real.exp (-rate * W.ncard) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  push_neg at hsmall
  -- long windows: `η < ρ/512`
  have hηρ : η < ρ / 512 := by
    by_contra hge
    push_neg at hge
    have h1 := s21_scaleWin_ncard_le hη0 (by linarith) hR (η := η)
    have h2 : Real.logb 64 η⁻¹ ≤ Real.logb 64 (512 / ρ) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [inv_le_comm₀ hη0 (by positivity), inv_div]
      exact hge
    have h3 : Real.logb 64 (512 / ρ) + 1 ≤ W₂ := le_max_left _ _
    linarith
  have hlev : ∀ j ∈ W, 512 * (64 : ℝ) ^ j ≤ ρ * R := by
    intro j hj
    have : (64 : ℝ) ^ j ≤ η * R := hj.2
    nlinarith
  have hdepthW : ∀ j ∈ W, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 := fun j hj => by
    have := hlev j hj; have : (0 : ℝ) ≤ (64 : ℝ) ^ j := by positivity
    linarith
  set Nf := s21Depth (ρ * R / 128) with hNf
  set n := ⌊Real.logb 64 (ρ / (512 * η ^ 2))⌋₊ with hn
  have hNfle : ∀ j ∈ W, Nf j ≤ n := fun j hj => s21Depth_le hρ hR hη0 hj
  have hinj : InjOn Nf W := s21Depth_injOn (by positivity) W hdepthW
  -- `#W ≤ n + 1` and `n ≤ 2 #W + c'`
  have hWn : (W.ncard : ℝ) ≤ n + 1 := by
    have h := Set.ncard_le_ncard_of_injOn Nf (t := (Finset.range (n + 1) : Set ℕ))
      (fun j hj => by simp only [Finset.coe_range, mem_Iio]; have := hNfle j hj; omega) hinj
      (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at h
    exact_mod_cast h
  have hnW : (n : ℝ) ≤ 2 * W.ncard + c' := by
    have hcount := HigherDimLQGMetric.s4c_scaleWin_count hη0 hη1 hR
    have hlog : Real.logb 64 (ρ / (512 * η ^ 2)) = Real.logb 64 (ρ / 512) + 2 * Real.logb 64 η⁻¹ := by
      rw [show ρ / (512 * η ^ 2) = ρ / 512 * (η⁻¹ * η⁻¹) by field_simp,
        Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
      ring
    rcases le_or_gt (Real.logb 64 (ρ / (512 * η ^ 2))) 0 with h | h
    · have : n = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [this]; push_cast
      have : (0 : ℝ) ≤ W.ncard := Nat.cast_nonneg _
      have : 0 ≤ c' := by rw [hc']; positivity
      linarith
    · have h1 : (n : ℝ) ≤ Real.logb 64 (ρ / (512 * η ^ 2)) := Nat.floor_le h.le
      rw [hlog] at h1
      have h2 : Real.logb 64 (ρ / 512) ≤ |Real.logb 64 (ρ / 512)| := le_abs_self _
      rw [hc']
      linarith
  -- the inclusion
  set B₁ := {ω | (n : ℝ) / 160 < (((Finset.range n).filter
    (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℝ)} with hB₁
  set B₂ := {ω | (W.ncard : ℝ) < 64 * ({j ∈ W | ¬ s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j
    (Nf j)}.ncard : ℝ)} with hB₂
  have hsub : {ω | ¬ (Continuous (E ω).val →
        16 * {j ∈ W | ¬ ∃ N : ℕ,
          2 * (64 : ℝ) ^ j ≤ ρ * R ∧ 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 * 64⁻¹ ^ N ∧
          (∀ k < N, s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
            (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k ≠ ⊤) ∧
          s21CoreEnv (ε / (C - α + ε)) (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω)
            (fun k => (s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
              (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k).toReal) δ₀ N ≤ cap ∧
          (ε / (C - α + ε)) ^ N * (A * S R ω) ≤ cap₂ * s (ρ * R / 128 * 64⁻¹ ^ N) c ω ∧
          ∀ z : Space d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s (ρ * R / 128 * 64⁻¹ ^ N) c ω * (cap₂ + cap / (C - α + ε)) ≤
              AH * s ((64 : ℝ) ^ j) z ω}.ncard ≤ W.ncard)} ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨h₁, h₂⟩ := hno
    apply hω
    intro _
    have hm₁ := s21_depth_exceed_card_le (Aenv := s21ChainEnvAt E s C α ε ρ R δ₀ c ω) hcap
      (s21_coreEnv_zero _ _ _ _) W hWfin Nf hinj hNfle
    have hle₁ : ((((Finset.range n).filter
        (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℕ) : ℝ) ≤ n / 160 :=
      not_lt.mp h₁
    have hle₂ : 64 * ({j ∈ W | ¬ s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j
        (Nf j)}.ncard : ℝ) ≤ W.ncard := not_lt.mp h₂
    refine s21_window_count_of_components hWfin Nf
      (fun j N => 2 * (64 : ℝ) ^ j ≤ ρ * R ∧ 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 * 64⁻¹ ^ N ∧
          (∀ k < N, s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
            (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k ≠ ⊤) ∧
          s21CoreEnv (ε / (C - α + ε)) (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω)
            (fun k => (s21ChainCore (E ω) (cappedConstraint (0 : Space d) R) c (ρ * R / 128) ε C
              (fun k => s (ρ * R / 128 * 64⁻¹ ^ k) c ω) k).toReal) δ₀ N ≤ cap ∧
          (ε / (C - α + ε)) ^ N * (A * S R ω) ≤ cap₂ * s (ρ * R / 128 * 64⁻¹ ^ N) c ω ∧
          ∀ z : Space d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s (ρ * R / 128 * 64⁻¹ ^ N) c ω * (cap₂ + cap / (C - α + ε)) ≤
              AH * s ((64 : ℝ) ^ j) z ω)
      (fun _ N => s21ChainEnvAt E s C α ε ρ R δ₀ c ω N ≤ cap)
      (fun j N => s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j N)
      (fun _ _ => True) (fun _ _ => True) ?_ (m₁ := ((Finset.range n).filter
        (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card)
      (m₂ := {j ∈ W | ¬ s21ChainLevelOK E s S C α ε AH A ρ R
        cap cap₂ c ω j (Nf j)}.ncard) (m₃ := 0) (m₄ := 0) ?_ le_rfl ?_ ?_ ?_
    · intro j hj henv hok _ _
      exact ⟨by have := hlev j hj; have : (0 : ℝ) ≤ (64 : ℝ) ^ j := by positivity
                linarith, s21Depth_spec (hdepthW j hj), hok.1, henv, hok.2.1,
        hok.2.2⟩
    · simp only [not_le]
      exact hm₁
    · simp
    · simp
    · -- `16 (m₁ + m₂) ≤ #W`
      have hm₁r : (((Finset.range n).filter
          (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card : ℝ) ≤ n / 160 := hle₁
      have hgoal : (16 * ((((Finset.range n).filter
          (fun k => cap < s21ChainEnvAt E s C α ε ρ R δ₀ c ω (k + 1))).card +
          {j ∈ W | ¬ s21ChainLevelOK E s S C α ε AH A ρ R cap cap₂ c ω j (Nf j)}.ncard + 0 + 0) : ℕ) :
          ℝ) ≤ W.ncard := by
        push_cast
        have hc'4 : 4 * c' + 4 ≤ W₂ := le_max_right _ _
        nlinarith
      exact_mod_cast hgoal
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hd1 := hdrift R hR c n
  have hd2 := hrest R hR η hη0 hη1 c hc6
  have hexp : Real.exp (-rate * n) ≤ Real.exp rate * Real.exp (-rate * W.ncard) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc P B₁ + P B₂ ≤ ENNReal.ofReal (C₁ * Real.exp (-rate * n)) +
        ENNReal.ofReal (C₂ * Real.exp (-rate * W.ncard)) := add_le_add hd1 hd2
    _ ≤ ENNReal.ofReal (Cc * Real.exp (-rate * W.ncard)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : C₁ * Real.exp (-rate * n) ≤ C₁ * Real.exp rate * Real.exp (-rate * W.ncard) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp hC₁
        have h2 : 0 ≤ Real.exp (rate * W₂) * Real.exp (-rate * W.ncard) := by positivity
        rw [hCc]
        nlinarith [Real.exp_pos (-rate * W.ncard)]

end PositiveQMetric

#print axioms PositiveQMetric.s21_siteSlackEnvelope_of_coreEnv
#print axioms PositiveQMetric.s21_siteChainDensity_of_coreEnv
#print axioms PositiveQMetric.s21_coreEnv_succ
#print axioms PositiveQMetric.s21_coreEnv_drift_density
#print axioms PositiveQMetric.s21_depth_exceed_card_le
#print axioms PositiveQMetric.s21_window_count_of_components
#print axioms PositiveQMetric.s21Depth_spec
#print axioms PositiveQMetric.s21Depth_injOn
#print axioms PositiveQMetric.s21Depth_le
#print axioms PositiveQMetric.s21_scaleWin_ncard_le
#print axioms PositiveQMetric.s21_coreEnvDensity_of_components
