import CriticalCase.Chaos.Defs
import LBMHigherDim.GMC.VagueSeq

/-!
# The barrier-truncated limit measures `ν^a` (packet CH-NU, plan `planning/PACKETS-MK.md`)

Source: MK (`source/minkowski-content-2026-11-24.pdf`) Lemma 10.1 (l. 1347–1404, limit measure, intensity, Borel
identification), (10.3) (l. 1407–1414, `b_γ = 1`), (10.6) (l. 1442–1446) and the density identity of Theorem 10.2
(l. 1440–1441); blueprint `CHAOS.md` §4.7. Graph nodes (`planning/graph/MK/DEPGRAPH.md`): `MK:eq10.3`, `MK:eq10.6`,
`MK:lem10.1#radon-limit`, `#expected-measure`, `#borel-identification`, `MK:thm10.2#density-identity`.

* `barMeasure d β a F t` — `ν^a_t(dx) = barDens(t, x) dx` (for `t ≥ 0`; the density is nonnegative there);
* `barDens_eq_mul_addDens` (with CH-DEF's `barDens_mono`) — the density identity `ν^a_t = Y^a_t 1{t < τ_a} A_t` and its
  monotonicity in `a` (node `MK:thm10.2#density-identity`);
* `isVagueLimAt_vagueLim` — a deterministic statement: if `∫ φ ρ_t` converges as `t → ∞` (real `t`) for the countable
  family of GMCTilings (`cutoffBall`, `vagueFam`), then `ρ_t dx` converges vaguely along real `t` to LBMHigherDim's
  `vagueLim` of the integer times (Riesz–Markov–Kakutani is inside `exists_isVagueLimitSeq_of_family`; real `t` by
  interleaving an arbitrary sequence `t_k → ∞` with the integers);
* `exists_barrierLimit_of_harmLim` — from the killed harmonic martingale limit `Hinf` (`IsHarmLimCrit`, CH-L101) and the
  identity `e^{βa} V^t_x = barDens` (CH-DEF): a measurable family `ν` of locally finite measures with
  `IsBarrierLimit` almost surely and `ν(φ) = e^{βa} H^a_∞(φ)` a.s. for every `φ ∈ C_c` (nodes `#radon-limit`, `eq10.3`);
* `lintegral_barrierLimit_eq` — with the mean identity `E H^a_∞(w) = h₀(a) ∫ w` (graph node `MK:lem10.1`, conclusion):
  `E ν(B) = a |B|` (nodes `#expected-measure`, `eq10.6`); `ae_integral_eq_harmLim_of_bounded` — the Borel
  identification `ν(w) = e^{βa} H^a_∞(w)` a.s. for bounded compactly supported Borel `w` (node `#borel-identification`);
* `exists_barrierLimit_of` — the conditional headline (plan rule D-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open LBMHigherDim (IsVagueLimitSeq vagueLim)
open GMCTilings (cutoffBall vagueFam)

namespace CriticalCase.Chaos

universe u

variable {d : ℕ}

/-! ## Deterministic facts about the barrier-truncated density -/

theorem barDens_le {β a : ℝ} {F : ℝ → Rd d → ℝ} (t : ℝ) (x : Rd d) :
    barDens d β a F t x ≤ |a + β * t - F t x| * Real.exp (β * F t x - d * t) := by
  unfold barDens
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

open Classical in
/-- **Density identity** (node `MK:thm10.2#density-identity`, MK l. 1440–1441 at δ = 0): the density of `ν^a_t` with
respect to `A_t(dx) = e^{βX_t(x) − dt} dx` is `Y^a_t(x) 1{t < τ_a(x)}`. -/
theorem barDens_eq_mul_addDens (β a : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) (x : Rd d) :
    barDens d β a F t x =
      (if ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x then a + β * t - F t x else 0) * addDens d β F t x := by
  unfold barDens addDens
  split_ifs <;> simp

/-- **(10.3)**: the barrier-truncated measure `ν^a_t(dx) = barDens(t, x) dx` (MK's `e^{γa} H^a_t`, `b_γ = 1`). -/
def barMeasure (d : ℕ) (β a : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) : Measure (Rd d) :=
  volume.withDensity fun x => ENNReal.ofReal (barDens d β a F t x)

theorem isLocallyFiniteMeasure_barMeasure {β a : ℝ} {F : ℝ → Rd d → ℝ} {t : ℝ} (hF : Continuous (F t)) :
    IsLocallyFiniteMeasure (barMeasure d β a F t) := by
  have hg : Continuous fun x => |a + β * t - F t x| * Real.exp (β * F t x - d * t) := by fun_prop
  let G : Measure (Rd d) := (volume : Measure (Rd d)).withDensity fun x =>
      ENNReal.ofReal (|a + β * t - F t x| * Real.exp (β * F t x - d * t))
  have : IsLocallyFiniteMeasure G := IsLocallyFiniteMeasure.withDensity_ofReal hg
  refine Measure.isLocallyFiniteMeasure_of_le (μ := G) (withDensity_mono (ae_of_all _ fun x => ?_))
  exact ENNReal.ofReal_le_ofReal (barDens_le t x)

theorem integral_barMeasure {β a : ℝ} {F : ℝ → Rd d → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hm : Measurable (barDens d β a F t)) (g : Rd d → ℝ) :
    ∫ x, g x ∂(barMeasure d β a F t) = ∫ x, g x * barDens d β a F t x := by
  rw [barMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (barDens_nonneg a ht x)]
  ring

/-! ## Vague convergence along real times from the countable family -/

section Vague

/-- The measures `ρ_{max(t,0)} dx`. -/
private def densM (ρ : ℝ → Rd d → ℝ) (t : ℝ) : Measure (Rd d) :=
  volume.withDensity fun x => ENNReal.ofReal (ρ (max t 0) x)

variable {ρ : ℝ → Rd d → ℝ} (hρ0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ t x) (hρm : ∀ t, 0 ≤ t → Measurable (ρ t))
  (hlf : ∀ t, 0 ≤ t → IsLocallyFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ t x)))

include hρ0 hρm in
private theorem integral_densM (t : ℝ) (g : Rd d → ℝ) : ∫ x, g x ∂(densM ρ t) = ∫ x, g x * ρ (max t 0) x := by
  rw [densM, integral_withDensity_eq_integral_toReal_smul (hρm _ (le_max_right _ _)).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ0 _ (le_max_right _ _) x)]
  ring

include hρ0 hρm hlf in
/-- Along any sequence `s_k → ∞`, convergence on the countable family gives a vague limit. -/
private theorem exists_isVagueLimitSeq_comp
    (hcut : ∀ n, ∃ L, Tendsto (fun t => ∫ x, cutoffBall d n x * ρ t x) atTop (𝓝 L))
    (hfam : ∀ n j, ∃ L, Tendsto (fun t => ∫ x, vagueFam d n j x * ρ t x) atTop (𝓝 L))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) : ∃ μ, IsVagueLimitSeq (fun k => densM ρ (s k)) μ := by
  have hs' : Tendsto (fun k => max (s k) 0) atTop atTop :=
    tendsto_atTop_mono (fun k => le_max_left _ _) hs
  refine LBMHigherDim.exists_isVagueLimitSeq_of_family (fun k => hlf _ (le_max_right _ _)) (fun n => ?_)
    (fun n j => ?_)
  · obtain ⟨L, hL⟩ := hcut n
    exact ⟨L, (hL.comp hs').congr fun k => (integral_densM hρ0 hρm _ _).symm⟩
  · obtain ⟨L, hL⟩ := hfam n j
    exact ⟨L, (hL.comp hs').congr fun k => (integral_densM hρ0 hρm _ _).symm⟩

include hρ0 hρm hlf in
/-- **Vague convergence along real times.** If `∫ φ ρ_t` converges as `t → ∞` for the countable family `cutoffBall`,
`vagueFam`, then `ρ_t dx → vagueLim (ρ_k dx)_{k ∈ ℕ}` vaguely along real `t`. -/
theorem isVagueLimAt_vagueLim
    (hcut : ∀ n, ∃ L, Tendsto (fun t => ∫ x, cutoffBall d n x * ρ t x) atTop (𝓝 L))
    (hfam : ∀ n j, ∃ L, Tendsto (fun t => ∫ x, vagueFam d n j x * ρ t x) atTop (𝓝 L)) :
    IsVagueLimAt ρ (vagueLim fun k : ℕ => volume.withDensity fun x => ENNReal.ofReal (ρ k x)) := by
  set ν := vagueLim fun k : ℕ => volume.withDensity fun x => ENNReal.ofReal (ρ k x) with hνdef
  have hnat : ∀ k : ℕ, densM ρ (k : ℝ) = volume.withDensity fun x => ENNReal.ofReal (ρ k x) := fun k => by
    rw [densM, max_eq_left (Nat.cast_nonneg k)]
  -- the integer sequence has the vague limit `ν`
  have hν : IsVagueLimitSeq (fun k : ℕ => densM ρ (k : ℝ)) ν := by
    obtain ⟨μ, hμ⟩ := exists_isVagueLimitSeq_comp hρ0 hρm hlf hcut hfam tendsto_natCast_atTop_atTop
    simp_rw [hnat] at hμ ⊢
    exact LBMHigherDim.isVagueLimitSeq_vagueLim ⟨μ, hμ⟩
  refine ⟨hν.1, fun φ hφ hφc => ?_⟩
  refine tendsto_iff_seq_tendsto.2 fun τ hτ => ?_
  -- interleave `τ` with the integers
  let s : ℕ → ℝ := fun k => if k % 2 = 0 then ((k / 2 : ℕ) : ℝ) else τ (k / 2)
  have hs_even : ∀ k, s (2 * k) = k := fun k => by
    have h1 : 2 * k % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp only [s, h1, h2, ↓reduceIte]
  have hs_odd : ∀ k, s (2 * k + 1) = τ k := fun k => by
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [s, h1, h2, ↓reduceIte]
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hτ b)
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine eventually_atTop.2 ⟨2 * (N + M), fun k hk => ?_⟩
    simp only [s]
    split_ifs
    · have : M ≤ k / 2 := by omega
      exact hM.trans (by exact_mod_cast this)
    · exact hN _ (by omega)
  obtain ⟨μ, hμ⟩ := exists_isVagueLimitSeq_comp hρ0 hρm hlf hcut hfam hs
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  have h21 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  -- the even subsequence identifies the limit as `ν`
  have hμν : μ = ν := by
    refine LBMHigherDim.IsVagueLimitSeq.unique ⟨hμ.1, fun f hf hfc => ?_⟩ hν
    refine ((hμ.2 f hf hfc).comp h2).congr fun k => ?_
    simp only [Function.comp, hs_even]
  -- the odd subsequence is `τ`
  have hodd := (hμ.2 φ hφ hφc).comp h21
  rw [hμν] at hodd
  refine hodd.congr' ?_
  filter_upwards [tendsto_atTop.1 hτ 0] with k hk
  simp only [Function.comp, hs_odd, integral_densM hρ0 hρm, max_eq_left hk]

end Vague

/-! ## The random measures `ν^a` -/

section Random

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {β a : ℝ}

/-- The CH-DEF identity `e^{βa} V^t_x = barDens` at fixed `(P, W, β, a)` (an instance of the CH-DEF headline). -/
def BarIdentity (P : Measure Ω) (W : WN d → Ω → ℝ) (β a : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ (x : Rd d) (ω : Ω),
    Real.exp (β * a) * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω =
      barDens d β a (bandPathFun P W ω) t x

theorem measurable_barDens (hS : BarIdentity P W β a) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Measurable (barDens d β a (bandPathFun P W ω) t) := by
  have e : barDens d β a (bandPathFun P W ω) t =
      fun x => Real.exp (β * a) * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω :=
    funext fun x => (hS t ht x ω).symm
  rw [e]
  exact measurable_const.mul ((MinkowskiContent.Filtration.measurable_stepVar_uncurry (P := P) (W := W) β a ht
    (measurable_harmonicH0 β)).comp (measurable_id.prodMk measurable_const))

/-- `ν^a_t(w) = e^{βa} H^a_t(w)` ((10.3)). -/
theorem integral_mul_barDens_eq (hS : BarIdentity P W β a) {t : ℝ} (ht : 0 ≤ t) (w : Rd d → ℝ) (ω : Ω) :
    ∫ x, w x * barDens d β a (bandPathFun P W ω) t x =
      Real.exp (β * a) * MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β) w ω := by
  rw [MinkowskiContent.Filtration.occ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← hS t ht x ω]
  ring

theorem continuous_bandPathFun (ω : Ω) (t : ℝ) : Continuous (bandPathFun P W ω t) :=
  (MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω).comp (continuous_const.prodMk continuous_id)

/-- **Identification on `C_c`** (node `MK:eq10.3`, `ν^a = e^{γa} H^a_∞`): any almost-sure barrier limit `ν` satisfies
`ν(φ) = e^{βa} H^a_∞(φ)` a.s., for every continuous compactly supported `φ`. -/
theorem ae_integral_eq_harmLim (hS : BarIdentity P W β a) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : IsHarmLimCrit P W β a Hinf) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  filter_upwards [hν, hH φ hφ.measurable ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩ hφc] with ω h1 h2
  refine tendsto_nhds_unique (h1.2 φ hφ hφc) ((h2.const_mul (Real.exp (β * a))).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (integral_mul_barDens_eq hS ht φ ω).symm

/-- **The limit measures** (node `MK:lem10.1#radon-limit`, MK l. 1393–1395): a measurable family of locally finite
measures `ν`, the almost-sure vague limit of `ν^a_t` along real `t`, with `ν(φ) = e^{βa} H^a_∞(φ)` a.s. on `C_c`. -/
theorem exists_barrierLimit_of_harmLim (hS : BarIdentity P W β a) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : IsHarmLimCrit P W β a Hinf) :
    ∃ ν : Ω → Measure (Rd d), Measurable ν ∧ (∀ ω, IsLocallyFiniteMeasure (ν ω)) ∧
      (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) ∧
      ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
        ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω := by
  let μs : ℕ → Ω → Measure (Rd d) := fun k ω => barMeasure d β a (bandPathFun P W ω) k
  have hlf : ∀ k ω, IsLocallyFiniteMeasure (μs k ω) := fun k ω =>
    isLocallyFiniteMeasure_barMeasure (continuous_bandPathFun ω _)
  have hm : ∀ k (f : Rd d → ℝ), Continuous f → HasCompactSupport f → Measurable fun ω => ∫ y, f y ∂(μs k ω) := by
    intro k f hf _
    have e : (fun ω => ∫ y, f y ∂(μs k ω)) =
        fun ω => Real.exp (β * a) * MinkowskiContent.Filtration.occ P W β a k (harmonicH0 β) f ω := by
      funext ω
      rw [integral_barMeasure (Nat.cast_nonneg k) (measurable_barDens hS (Nat.cast_nonneg k) ω),
        integral_mul_barDens_eq hS (Nat.cast_nonneg k)]
    rw [e]
    exact measurable_const.mul (MinkowskiContent.Filtration.measurable_occ β a (Nat.cast_nonneg k)
      (measurable_harmonicH0 β) hf.measurable)
  let ν : Ω → Measure (Rd d) := fun ω => vagueLim fun k => μs k ω
  have hbd : ∀ {f : Rd d → ℝ}, Continuous f → HasCompactSupport f → ∃ C, ∀ x, |f x| ≤ C := fun hf hfc => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  have hcutae : ∀ᵐ ω ∂P, ∀ n : ℕ, Tendsto (fun t : ℝ => MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β)
      (cutoffBall d n) ω) atTop (𝓝 (Hinf (cutoffBall d n) ω)) :=
    ae_all_iff.2 fun n => hH _ (GMCTilings.continuous_cutoffBall n).measurable
      (hbd (GMCTilings.continuous_cutoffBall n) (GMCTilings.hasCompactSupport_cutoffBall n))
      (GMCTilings.hasCompactSupport_cutoffBall n)
  have hfamae : ∀ᵐ ω ∂P, ∀ n j : ℕ, Tendsto (fun t : ℝ => MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β)
      (vagueFam d n j) ω) atTop (𝓝 (Hinf (vagueFam d n j) ω)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => hH _ (GMCTilings.continuous_vagueFam n j).measurable
      (hbd (GMCTilings.continuous_vagueFam n j) (GMCTilings.hasCompactSupport_vagueFam n j))
      (GMCTilings.hasCompactSupport_vagueFam n j)
  have hlim : ∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω) := by
    filter_upwards [hcutae, hfamae] with ω h1 h2
    have hconv : ∀ (f : Rd d → ℝ) (L : ℝ), Tendsto (fun t : ℝ => MinkowskiContent.Filtration.occ P W β a t
        (harmonicH0 β) f ω) atTop (𝓝 L) →
        ∃ L', Tendsto (fun t => ∫ x, f x * barDens d β a (bandPathFun P W ω) t x) atTop (𝓝 L') := by
      intro f L hL
      refine ⟨Real.exp (β * a) * L, (hL.const_mul _).congr' ?_⟩
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (integral_mul_barDens_eq hS ht f ω).symm
    exact isVagueLimAt_vagueLim (fun t ht x => barDens_nonneg a ht x) (fun t ht => measurable_barDens hS ht ω)
      (fun t _ => isLocallyFiniteMeasure_barMeasure (continuous_bandPathFun ω _))
      (fun n => hconv _ _ (h1 n)) (fun n j => hconv _ _ (h2 n j))
  exact ⟨ν, LBMHigherDim.measurable_vagueLim hlf hm, fun ω => LBMHigherDim.isLocallyFiniteMeasure_vagueLim _, hlim,
    fun φ hφ hφc => ae_integral_eq_harmLim hS hlim hH hφ hφc⟩

/-! ## Intensity and Borel identification (with the mean identity of Lemma 10.1) -/

theorem exp_mul_harmonicH0 (β a : ℝ) : Real.exp (β * a) * harmonicH0 β a = a := by
  rw [harmonicH0, mul_left_comm, ← Real.exp_add]
  simp

theorem integrable_of_bdd_hasCompactSupport {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {w : Rd d → ℝ}
    (hwm : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) : Integrable w μ := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
  exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hwm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem occ_harmonicH0_nonneg {t : ℝ} (ht : 0 ≤ t) {v : Rd d → ℝ} (hv0 : ∀ x, 0 ≤ v x) (ω : Ω) :
    0 ≤ MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β) v ω :=
  integral_nonneg fun x => mul_nonneg (hv0 x) (stepVar_harmonicH0_nonneg P W β a ht x ω)

/-- `|H^a_∞(f₁) − H^a_∞(f₂)| ≤ H^a_∞(|f₁ − f₂|)` almost surely (limits of `|H^a_t(f₁ − f₂)| ≤ H^a_t(|f₁ − f₂|)`). -/
theorem ae_abs_harmLim_sub_le (hβ : 0 < β) {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : IsHarmLimCrit P W β a Hinf)
    {f₁ f₂ : Rd d → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |f₁ x| ≤ C₁)
    (hC₂ : ∀ x, |f₂ x| ≤ C₂) (hc₁ : HasCompactSupport f₁) (hc₂ : HasCompactSupport f₂) :
    ∀ᵐ ω ∂P, |Hinf f₁ ω - Hinf f₂ ω| ≤ Hinf (fun x => |f₁ x - f₂ x|) ω := by
  have hvm : Measurable fun x => |f₁ x - f₂ x| := (hm₁.sub hm₂).abs
  have hvb : ∀ x, |(fun x => |f₁ x - f₂ x|) x| ≤ C₁ + C₂ := fun x => by
    simp only [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hC₁ x) (hC₂ x))
  have hvc : HasCompactSupport fun x => |f₁ x - f₂ x| := (hc₁.sub hc₂).comp_left (g := abs) abs_zero
  filter_upwards [hH f₁ hm₁ ⟨C₁, hC₁⟩ hc₁, hH f₂ hm₂ ⟨C₂, hC₂⟩ hc₂, hH _ hvm ⟨C₁ + C₂, hvb⟩ hvc] with ω h1 h2 h3
  refine le_of_tendsto_of_tendsto ((h1.sub h2).abs) h3 ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have i1 := integrable_mul_stepVar_harmonicH0 P W hβ a ht hm₁ ⟨C₁, hC₁⟩ hc₁ ω
  have i2 := integrable_mul_stepVar_harmonicH0 P W hβ a ht hm₂ ⟨C₂, hC₂⟩ hc₂ ω
  simp only [MinkowskiContent.Filtration.occ]
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
  simp only
  rw [← sub_mul, abs_mul, abs_of_nonneg (stepVar_harmonicH0_nonneg P W β a ht x ω)]

/-- `E[H^a_∞(v)] = h₀(a) ∫ v` as a lower integral, for nonnegative bounded compactly supported Borel `v` (from the mean
identity `hMean`; integrability of `H^a_∞(v)` is derived). -/
theorem lintegral_ofReal_harmLim (ha : 0 < a) {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : IsHarmLimCrit P W β a Hinf)
    (hMean : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x)
    {v : Rd d → ℝ} (hvm : Measurable v) {C : ℝ} (hC : ∀ x, |v x| ≤ C) (hvc : HasCompactSupport v)
    (hv0 : ∀ x, 0 ≤ v x) :
    ∫⁻ ω, ENNReal.ofReal (Hinf v ω) ∂P = ENNReal.ofReal (harmonicH0 β a * ∫ x, v x) := by
  have hnn : 0 ≤ᵐ[P] Hinf v := by
    filter_upwards [hH v hvm ⟨C, hC⟩ hvc] with ω h
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact occ_harmonicH0_nonneg ht hv0 ω
  have hvi : Integrable v := integrable_of_bdd_hasCompactSupport hvm hC hvc
  by_cases hz : ∫ x, v x = 0
  · have hv : v =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (fun x => hv0 x) hvi).1 hz
    have h0 : Hinf v =ᵐ[P] 0 := by
      filter_upwards [hH v hvm ⟨C, hC⟩ hvc] with ω h
      refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun t => ?_)
      rw [MinkowskiContent.Filtration.occ]
      refine (integral_eq_zero_of_ae (hv.mono fun x hx => ?_)).symm
      simp [hx]
    rw [lintegral_congr_ae (h0.mono fun ω hω => by rw [hω]), hz]
    simp
  · have hpos : 0 < ∫ x, v x := lt_of_le_of_ne (integral_nonneg hv0) (Ne.symm hz)
    have hm := hMean v hvm ⟨C, hC⟩ hvc
    have hint : Integrable (Hinf v) P := by
      by_contra h
      rw [integral_undef h] at hm
      have : 0 < harmonicH0 β a * ∫ x, v x := mul_pos (harmonicH0_pos β ha) hpos
      linarith
    rw [← hm]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

variable {Hinf : (Rd d → ℝ) → Ω → ℝ} {ν : Ω → Measure (Rd d)}

/-- `E ν(φ) = a ∫ φ` for nonnegative `φ ∈ C_c`. -/
theorem lintegral_lintegral_barrierLimit_eq (ha : 0 < a) (hH : IsHarmLimCrit P W β a Hinf)
    (hMean : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x)
    (hνlf : ∀ ω, IsLocallyFiniteMeasure (ν ω))
    (hid : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω)
    {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (φ x) ∂(ν ω) ∂P = ENNReal.ofReal (a * ∫ x, φ x) := by
  have h1 : ∀ ω, ∫⁻ x, ENNReal.ofReal (φ x) ∂(ν ω) = ENNReal.ofReal (∫ x, φ x ∂(ν ω)) := fun ω =>
    (ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hφc) (ae_of_all _ hφ0)).symm
  simp_rw [h1]
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hC' : ∀ x, |φ x| ≤ C := fun x => by simpa [Real.norm_eq_abs] using hC x
  rw [lintegral_congr_ae ((hid φ hφ hφc).mono fun ω hω => by
      rw [hω, ENNReal.ofReal_mul (Real.exp_pos _).le]),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ofReal_harmLim ha hH hMean hφ.measurable hC' hφc hφ0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← mul_assoc, exp_mul_harmonicH0]

/-- **The intensity measure** (node `MK:lem10.1#expected-measure`, (10.6)): `E ν = a · Lebesgue`. -/
theorem bind_barrierLimit_eq (ha : 0 < a) (hH : IsHarmLimCrit P W β a Hinf)
    (hMean : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x)
    (hνm : Measurable ν) (hνlf : ∀ ω, IsLocallyFiniteMeasure (ν ω))
    (hid : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω) :
    P.bind ν = ENNReal.ofReal a • (volume : Measure (Rd d)) := by
  set I := P.bind ν with hIdef
  have hI : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫⁻ x, ENNReal.ofReal (φ x) ∂I = ENNReal.ofReal (a * ∫ x, φ x) := fun φ hφ hφc hφ0 => by
    rw [hIdef, Measure.lintegral_bind hνm.aemeasurable hφ.measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_lintegral_barrierLimit_eq ha hH hMean hνlf hid hφ hφc hφ0
  have hIfin : IsFiniteMeasureOnCompacts I := ⟨fun K hK => by
    obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    calc I K = ∫⁻ x, K.indicator 1 x ∂I := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂I := lintegral_mono fun x => by
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, hf1 hx]; simp
          · rw [indicator_of_notMem hx]; exact bot_le
      _ = ENNReal.ofReal (a * ∫ x, f x) := hI f f.continuous hfc fun x => (hf01 x).1
      _ < ⊤ := ENNReal.ofReal_lt_top⟩
  have hVfin : IsFiniteMeasureOnCompacts (ENNReal.ofReal a • (volume : Measure (Rd d))) := ⟨fun K hK => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have hf : Continuous fun x => (f x : ℝ) := NNReal.continuous_coe.comp f.continuous
  have hfc : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
  rw [integral_eq_lintegral_of_nonneg_ae (μ := I) (f := fun x => (f x : ℝ)) (ae_of_all _ fun x => (f x).2)
      hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (μ := ENNReal.ofReal a • (volume : Measure (Rd d))) (f := fun x => (f x : ℝ))
      (ae_of_all _ fun x => (f x).2) hf.aestronglyMeasurable,
    hI _ hf hfc (fun x => (f x).2), lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc) (ae_of_all _ fun x => (f x).2),
    smul_eq_mul, ← ENNReal.ofReal_mul ha.le]

/-- **(10.6)**: `E ν(B) = a |B|` for every Borel `B`. -/
theorem lintegral_barrierLimit_eq (ha : 0 < a) (hH : IsHarmLimCrit P W β a Hinf)
    (hMean : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x)
    (hνm : Measurable ν) (hνlf : ∀ ω, IsLocallyFiniteMeasure (ν ω))
    (hid : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω)
    {B : Set (Rd d)} (hB : MeasurableSet B) :
    ∫⁻ ω, ν ω B ∂P = ENNReal.ofReal a * volume B := by
  rw [← Measure.bind_apply hB hνm.aemeasurable, bind_barrierLimit_eq ha hH hMean hνm hνlf hid, Measure.smul_apply,
    smul_eq_mul]

/-- **Borel identification** (node `MK:lem10.1#borel-identification`, MK l. 1396–1403): for bounded compactly
supported Borel `w`, `ν(w) = e^{βa} H^a_∞(w)` almost surely (approximation of `w` in `L¹` by `C_c` functions; the
`L¹(P)` error is controlled by the intensity `a · Lebesgue` on the `ν` side and by the mean identity on the `H^a_∞`
side). -/
theorem ae_integral_eq_harmLim_of_bounded (hβ : 0 < β) (ha : 0 < a) (hH : IsHarmLimCrit P W β a Hinf)
    (hMean : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x)
    (hνm : Measurable ν) (hνlf : ∀ ω, IsLocallyFiniteMeasure (ν ω))
    (hid : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᵐ ω ∂P, ∫ x, φ x ∂(ν ω) = Real.exp (β * a) * Hinf φ ω)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) :
    ∀ᵐ ω ∂P, ∫ x, w x ∂(ν ω) = Real.exp (β * a) * Hinf w ω := by
  obtain ⟨C, hC⟩ := hwb
  have hwi : Integrable w := integrable_of_bdd_hasCompactSupport hwm hC hwc
  set D : Ω → ℝ := fun ω => |∫ x, w x ∂(ν ω) - Real.exp (β * a) * Hinf w ω| with hDdef
  let κ : ProbabilityTheory.Kernel Ω (Rd d) := ⟨ν, hνm⟩
  have hm1 : Measurable fun ω => ∫ x, w x ∂(ν ω) :=
    (hwm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hm2 : AEMeasurable (Hinf w) P := by
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n : ℕ => (MinkowskiContent.Filtration.measurable_occ
      (P := P) (W := W) β a (Nat.cast_nonneg n) (measurable_harmonicH0 β) hwm).aemeasurable) ?_
    filter_upwards [hH w hwm ⟨C, hC⟩ hwc] with ω h
    exact h.comp tendsto_natCast_atTop_atTop
  have hDm : AEMeasurable D P :=
    continuous_abs.measurable.comp_aemeasurable (hm1.aemeasurable.sub (hm2.const_mul _))
  have hbind := bind_barrierLimit_eq ha hH hMean hνm hνlf hid
  have hbound : ∀ ε > 0, ∫⁻ ω, ENNReal.ofReal (D ω) ∂P ≤ ENNReal.ofReal (2 * a * ε) := by
    intro ε hε
    obtain ⟨g, hgc, hgε, hg, hgi⟩ := hwi.exists_hasCompactSupport_integral_sub_le hε
    obtain ⟨Cg, hCg⟩ := hg.bounded_above_of_compact_support hgc
    have hCg' : ∀ x, |g x| ≤ Cg := fun x => by simpa [Real.norm_eq_abs] using hCg x
    set v : Rd d → ℝ := fun x => |w x - g x| with hvdef
    have hvm : Measurable v := (hwm.sub hg.measurable).abs
    have hvb : ∀ x, |v x| ≤ C + Cg := fun x => by
      simp only [hvdef, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hC x) (hCg' x))
    have hvc : HasCompactSupport v := (hwc.sub hgc).comp_left (g := abs) abs_zero
    have hv0 : ∀ x, 0 ≤ v x := fun x => abs_nonneg _
    have hvi : Integrable v := integrable_of_bdd_hasCompactSupport hvm hvb hvc
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (D ω) ≤ ∫⁻ x, ENNReal.ofReal (v x) ∂(ν ω) +
        ENNReal.ofReal (Real.exp (β * a)) * ENNReal.ofReal (Hinf v ω) := by
      filter_upwards [hid g hg hgc, ae_abs_harmLim_sub_le hβ hH hwm hg.measurable hC hCg' hwc hgc] with ω h1 h2
      have hwν : Integrable w (ν ω) := integrable_of_bdd_hasCompactSupport hwm hC hwc
      have hgν : Integrable g (ν ω) := integrable_of_bdd_hasCompactSupport hg.measurable hCg' hgc
      have e1 : ∫ x, w x ∂(ν ω) - Real.exp (β * a) * Hinf w ω =
          (∫ x, w x ∂(ν ω) - ∫ x, g x ∂(ν ω)) + Real.exp (β * a) * (Hinf g ω - Hinf w ω) := by
        rw [h1]; ring
      have hle : D ω ≤ ∫ x, v x ∂(ν ω) + Real.exp (β * a) * Hinf v ω := by
        calc D ω = |(∫ x, w x ∂(ν ω) - ∫ x, g x ∂(ν ω)) + Real.exp (β * a) * (Hinf g ω - Hinf w ω)| := by
              rw [hDdef]; dsimp only; rw [e1]
          _ ≤ |∫ x, w x ∂(ν ω) - ∫ x, g x ∂(ν ω)| + |Real.exp (β * a) * (Hinf g ω - Hinf w ω)| := abs_add_le _ _
          _ ≤ ∫ x, v x ∂(ν ω) + Real.exp (β * a) * Hinf v ω := by
              refine add_le_add ?_ ?_
              · rw [← integral_sub hwν hgν]
                exact abs_integral_le_integral_abs
              · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
                exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      calc ENNReal.ofReal (D ω) ≤ ENNReal.ofReal (∫ x, v x ∂(ν ω) + Real.exp (β * a) * Hinf v ω) :=
            ENNReal.ofReal_le_ofReal hle
        _ ≤ ENNReal.ofReal (∫ x, v x ∂(ν ω)) + ENNReal.ofReal (Real.exp (β * a) * Hinf v ω) :=
            ENNReal.ofReal_add_le
        _ = _ := by
            rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd_hasCompactSupport hvm hvb hvc)
              (ae_of_all _ hv0), ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hvε : ∫ x, v x ≤ ε := by simpa [hvdef, Real.norm_eq_abs] using hgε
    calc ∫⁻ ω, ENNReal.ofReal (D ω) ∂P
        ≤ ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (v x) ∂(ν ω) +
            ENNReal.ofReal (Real.exp (β * a)) * ENNReal.ofReal (Hinf v ω)) ∂P := lintegral_mono_ae hpt
      _ = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (v x) ∂(ν ω) ∂P +
            ∫⁻ ω, ENNReal.ofReal (Real.exp (β * a)) * ENNReal.ofReal (Hinf v ω) ∂P :=
          lintegral_add_left ((Measure.measurable_lintegral hvm.ennreal_ofReal).comp hνm) _
      _ = ENNReal.ofReal (a * ∫ x, v x) + ENNReal.ofReal (a * ∫ x, v x) := by
          rw [← Measure.lintegral_bind hνm.aemeasurable hvm.ennreal_ofReal.aemeasurable, hbind,
            lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ hv0),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_harmLim ha hH hMean hvm hvb hvc hv0,
            smul_eq_mul, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
            exp_mul_harmonicH0]
      _ ≤ ENNReal.ofReal (2 * a * ε) := by
          rw [← ENNReal.ofReal_add (mul_nonneg ha.le (integral_nonneg hv0))
            (mul_nonneg ha.le (integral_nonneg hv0))]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith
  have hzero : ∫⁻ ω, ENNReal.ofReal (D ω) ∂P = 0 := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * a * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * a))
    exact le_antisymm (ge_of_tendsto' hlim fun n => hbound _ (by positivity)) bot_le
  have h0 := (lintegral_eq_zero_iff' hDm.ennreal_ofReal).1 hzero
  filter_upwards [h0] with ω hω
  have hD : D ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 hD)

/-- Plug-in bridge: a mean identity for one martingale limit `Hinf₀` (e.g. the blueprint form of CH-L101's
statement, `CHAOS.md` §4.6) holds for every `Hinf` with `IsHarmLimCrit` (limits agree almost surely). -/
theorem forall_integral_harmLim_eq {Hinf₀ : (Rd d → ℝ) → Ω → ℝ} (hH₀ : IsHarmLimCrit P W β a Hinf₀)
    (hmean₀ : ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
      ∫ ω, Hinf₀ w ω ∂P = harmonicH0 β a * ∫ x, w x) :
    ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf → ∀ w : Rd d → ℝ, Measurable w →
      (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w → ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x := by
  intro Hinf hH w hwm hwb hwc
  rw [← hmean₀ w hwm hwb hwc]
  refine integral_congr_ae ?_
  filter_upwards [hH w hwm hwb hwc, hH₀ w hwm hwb hwc] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

end Random

/-! ## The conditional headline (plan rule D-6) -/

/-- **CH-NU headline, conditional form** (plan rule D-6, orchestrator decision CR16): the CH-NU headline
`exists_barrierLimit` under the predecessor headlines `hDEF` (CH-DEF, `exp_mul_stepVar_eq_barDens`) and `hL101`
(CH-L101, `exists_isHarmLimCrit`), copied from the plan, **plus** `hMean`, the mean identity `E H^a_∞(w) = h₀(a) ∫ w`
of graph node `MK:lem10.1` (conclusion) / `MK:lem10.1#fixed-test-convergence` (`L²` convergence) that the plan's
CH-L101 headline does not export (deviation recorded in `planning/reports/P-MK-CH-NU.md`; the blueprint statement of
CH-L101, `CHAOS.md` §4.6, contains it, and `forall_integral_harmLim_eq` turns that form into `hMean`). -/
theorem exists_barrierLimit_of
    (hDEF : ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) {β : ℝ},
      β ^ 2 = 2 * d → ∀ (a : ℝ) {t : ℝ}, 0 ≤ t → ∀ (x : Rd d) (ω : Ω),
        Real.exp (β * a) * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω =
          barDens d β a (bandPathFun P W ω) t x)
    (hL101 : ∀ {d : ℕ} [NeZero d], 2 ≤ d → ∀ {β : ℝ}, 0 < β → β ^ 2 = 2 * d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}, IsWhiteNoise P W →
        ∀ {a : ℝ}, 0 < a →
          ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf ∧
            ∀ w : Rd d → ℝ, Measurable w → Measurable (Hinf w))
    [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {a : ℝ}
    (ha : 0 < a)
    (hMean : ∀ Hinf : (Rd d → ℝ) → Ω → ℝ, IsHarmLimCrit P W β a Hinf → ∀ w : Rd d → ℝ, Measurable w →
      (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w → ∫ ω, Hinf w ω ∂P = harmonicH0 β a * ∫ x, w x) :
    ∃ ν : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => ν ω B) ∧
      (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) ∧
      ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, ν ω B ∂P = ENNReal.ofReal a * volume B := by
  have hS : BarIdentity P W β a := fun t ht x ω => hDEF P W hβd a ht x ω
  obtain ⟨Hinf, hH, -⟩ := hL101 hd hβ hβd hW ha
  obtain ⟨ν, hνm, hνlf, hlim, hid⟩ := exists_barrierLimit_of_harmLim hS hH
  exact ⟨ν, fun B hB => (Measure.measurable_coe hB).comp hνm, hlim,
    fun B hB => lintegral_barrierLimit_eq ha hH (hMean Hinf hH) hνm hνlf hid hB⟩

end CriticalCase.Chaos
