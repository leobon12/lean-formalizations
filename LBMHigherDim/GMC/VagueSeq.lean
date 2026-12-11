import LBMHigherDim.Prototype.GMC
import GMCTilings.GMC.Vague

/-!
# Vague limits of sequences of measures, and their measurability (blueprint L1, Definition L1.21 (V), Theorem L1.22(a))

The sequence analogue of GMCTilings' `GMC/Vague.lean` (which treats `δ → 0⁺`):

* `IsVagueLimitSeq.unique`; `vagueLim μs` (the vague limit, `0` if none; `wickGMC γ g = vagueLim (gsWick γ · g)`, `rfl`);
* `exists_isVagueLimitSeq_of_family` ((V)): convergence of `∫ f dμ_k` for GMCTilings' countable family (`cutoffBall`,
  `vagueFam`) gives a vague limit (Riesz–Markov–Kakutani);
* `measurableSet_exists_isVagueLimitSeq`, `measurable_vagueLim`: for a measurable family `x ↦ (μ_k(x))_k` of locally finite
  measures, the convergence set and `x ↦ vagueLim (μ_·(x))` are measurable (Theorem L1.22(a)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal CompactlySupported

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem IsVagueLimitSeq.unique {μs : ℕ → Measure (Rd d)} {μ μ' : Measure (Rd d)} (h1 : IsVagueLimitSeq μs μ)
    (h2 : IsVagueLimitSeq μs μ') : μ = μ' := by
  have := h1.1
  have := h2.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  exact tendsto_nhds_unique (h1.2 f f.continuous f.hasCompactSupport) (h2.2 f f.continuous f.hasCompactSupport)

open Classical in
/-- The vague limit of a sequence of measures, `0` if there is none. -/
noncomputable def vagueLim (μs : ℕ → Measure (Rd d)) : Measure (Rd d) :=
  if h : ∃ μ, IsVagueLimitSeq μs μ then h.choose else 0

theorem wickGMC_eq_vagueLim (γ : ℝ) (g : DistRd d) : wickGMC γ g = vagueLim fun n => gsWick γ n g := rfl

theorem isVagueLimitSeq_vagueLim {μs : ℕ → Measure (Rd d)} (h : ∃ μ, IsVagueLimitSeq μs μ) :
    IsVagueLimitSeq μs (vagueLim μs) := by
  rw [vagueLim, dif_pos h]
  exact h.choose_spec

theorem vagueLim_eq {μs : ℕ → Measure (Rd d)} {μ : Measure (Rd d)} (h : IsVagueLimitSeq μs μ) : vagueLim μs = μ :=
  (isVagueLimitSeq_vagueLim ⟨μ, h⟩).unique h

theorem vagueLim_of_not {μs : ℕ → Measure (Rd d)} (h : ¬∃ μ, IsVagueLimitSeq μs μ) : vagueLim μs = 0 := by
  rw [vagueLim, dif_neg h]

instance isLocallyFiniteMeasure_vagueLim (μs : ℕ → Measure (Rd d)) : IsLocallyFiniteMeasure (vagueLim μs) := by
  by_cases h : ∃ μ, IsVagueLimitSeq μs μ
  · exact (isVagueLimitSeq_vagueLim h).1
  · rw [vagueLim_of_not h]
    infer_instance

/-! ### The Riesz step for sequences -/

/-- A filter-limit criterion: being uniformly approximated by convergent sequences (cf. GMCTilings'
`exists_tendsto_of_approx`). -/
theorem exists_tendsto_of_approx_nat {a : ℕ → ℝ}
    (H : ∀ ε > 0, ∃ b : ℕ → ℝ, (∃ L, Tendsto b atTop (𝓝 L)) ∧ ∀ᶠ k in atTop, |a k - b k| ≤ ε) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨b, ⟨L, hL⟩, hab⟩ := H (ε / 4) (by positivity)
  have hb : ∀ᶠ k in atTop, |b k - L| < ε / 4 := by
    have := (Metric.tendsto_nhds.1 hL) (ε / 4) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hab.and hb)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN k hk
  have h2 := hN N le_rfl
  have e : a k - a N = (a k - b k) + (b k - L) - (b N - L) - (a N - b N) := by ring
  rw [e]
  have i1 := abs_sub ((a k - b k) + (b k - L) - (b N - L)) (a N - b N)
  have i2 := abs_sub ((a k - b k) + (b k - L)) (b N - L)
  have i3 := abs_add_le (a k - b k) (b k - L)
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem integrable_of_cc {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport hfc

theorem abs_integral_sub_le_of_le {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {f g χ : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {c : ℝ} (hb : ∀ x, |f x - g x| ≤ c * χ x) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ c * ∫ x, χ x ∂μ := by
  rw [← integral_sub (integrable_of_cc hf hfc) (integrable_of_cc hg hgc), ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_of_cc hχ hχc).const_mul c) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

/-- **(V)**: convergence along the countable family gives a vague limit. -/
theorem exists_isVagueLimitSeq_of_family {μs : ℕ → Measure (Rd d)} (hlf : ∀ k, IsLocallyFiniteMeasure (μs k))
    (hcut : ∀ n, ∃ L, Tendsto (fun k => ∫ x, cutoffBall d n x ∂μs k) atTop (𝓝 L))
    (hfam : ∀ n j, ∃ L, Tendsto (fun k => ∫ x, vagueFam d n j x ∂μs k) atTop (𝓝 L)) :
    ∃ μ, IsVagueLimitSeq μs μ := by
  have hall : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      ∃ L, Tendsto (fun k => ∫ x, f x ∂μs k) atTop (𝓝 L) := by
    intro f hf hfc
    obtain ⟨n, hn⟩ := exists_vagueFam_approx hf hfc
    obtain ⟨L, hL⟩ := hcut (n + 1)
    have hM : 0 < |L| + 1 := by positivity
    have hbd : ∀ᶠ k in atTop, ∫ x, cutoffBall d (n + 1) x ∂μs k ≤ |L| + 1 :=
      hL.eventually (ge_mem_nhds (by linarith [le_abs_self L]))
    refine exists_tendsto_of_approx_nat fun ε hε => ?_
    obtain ⟨j, hj⟩ := hn (ε / (|L| + 1)) (by positivity)
    refine ⟨_, hfam n j, ?_⟩
    filter_upwards [hbd] with k h1
    have := hlf k
    have h3 := abs_integral_sub_le_of_le (μ := μs k) hf hfc (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)
      (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hj
    refine h3.trans ?_
    calc ε / (|L| + 1) * ∫ x, cutoffBall d (n + 1) x ∂μs k ≤ ε / (|L| + 1) * (|L| + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  have hc : ∀ f : C_c(Rd d, ℝ), ∃ L, Tendsto (fun k => ∫ x, f x ∂μs k) atTop (𝓝 L) := fun f =>
    hall f f.continuous f.hasCompactSupport
  choose L hL using hc
  let Λ₀ : C_c(Rd d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr fun k => ?_)
        have := hlf k
        exact (integral_add (integrable_of_cc f.continuous f.hasCompactSupport)
          (integrable_of_cc g.continuous g.hasCompactSupport)).symm
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr fun k => ?_)
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact (integral_const_mul c _).symm }
  let Λ : C_c(Rd d, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun f hf => by
    refine ge_of_tendsto' (hL f) fun k => ?_
    exact integral_nonneg fun x => hf x
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf hfc => ?_⟩
  let f' : C_c(Rd d, ℝ) := ⟨⟨f, hf⟩, hfc⟩
  have e : ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L f' := RealRMK.integral_rieszMeasure Λ f'
  rw [e]
  exact hL f'

theorem exists_isVagueLimitSeq_iff {μs : ℕ → Measure (Rd d)} (hlf : ∀ k, IsLocallyFiniteMeasure (μs k)) :
    (∃ μ, IsVagueLimitSeq μs μ) ↔ (∀ n, ∃ L, Tendsto (fun k => ∫ x, cutoffBall d n x ∂μs k) atTop (𝓝 L)) ∧
      ∀ n j, ∃ L, Tendsto (fun k => ∫ x, vagueFam d n j x ∂μs k) atTop (𝓝 L) := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨fun n => ⟨_, hμ.2 _ (continuous_cutoffBall n) (hasCompactSupport_cutoffBall n)⟩,
      fun n j => ⟨_, hμ.2 _ (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)⟩⟩
  · rintro ⟨h1, h2⟩
    exact exists_isVagueLimitSeq_of_family hlf h1 h2

/-! ### Measurability (Theorem L1.22(a)) -/

section Meas

variable {X : Type*} [MeasurableSpace X] {μs : ℕ → X → Measure (Rd d)}

/-- The convergence set `G = {x : the sequence (μ_k(x))_k has a vague limit}` is measurable. -/
theorem measurableSet_exists_isVagueLimitSeq (hlf : ∀ k x, IsLocallyFiniteMeasure (μs k x))
    (hm : ∀ k (f : Rd d → ℝ), Continuous f → HasCompactSupport f → Measurable fun x => ∫ y, f y ∂(μs k x)) :
    MeasurableSet {x | ∃ μ, IsVagueLimitSeq (fun k => μs k x) μ} := by
  have e : {x | ∃ μ, IsVagueLimitSeq (fun k => μs k x) μ} =
      (⋂ n : ℕ, {x | ∃ L, Tendsto (fun k => ∫ y, cutoffBall d n y ∂(μs k x)) atTop (𝓝 L)}) ∩
        ⋂ n : ℕ, ⋂ j : ℕ, {x | ∃ L, Tendsto (fun k => ∫ y, vagueFam d n j y ∂(μs k x)) atTop (𝓝 L)} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact exists_isVagueLimitSeq_iff fun k => hlf k x
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun j => ?_)
  · exact measurableSet_exists_tendsto fun k => hm k _ (continuous_cutoffBall n) (hasCompactSupport_cutoffBall n)
  · exact measurableSet_exists_tendsto fun k => hm k _ (continuous_vagueFam n j) (hasCompactSupport_vagueFam n j)

/-- `x ↦ ∫ f d(vagueLim (μ_·(x)))` is measurable, for `f ∈ C_c`. -/
theorem measurable_integral_vagueLim (hlf : ∀ k x, IsLocallyFiniteMeasure (μs k x))
    (hm : ∀ k (f : Rd d → ℝ), Continuous f → HasCompactSupport f → Measurable fun x => ∫ y, f y ∂(μs k x))
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Measurable fun x => ∫ y, f y ∂(vagueLim fun k => μs k x) := by
  classical
  set E := {x | ∃ μ, IsVagueLimitSeq (fun k => μs k x) μ} with hE
  have hEm : MeasurableSet E := measurableSet_exists_isVagueLimitSeq hlf hm
  let φ : ℕ → X → ℝ := fun k x => E.indicator (fun x => ∫ y, f y ∂(μs k x)) x
  have hφ : ∀ k, Measurable (φ k) := fun k => (hm k f hf hfc).indicator hEm
  refine measurable_of_tendsto_metrizable hφ (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : x ∈ E
  · refine ((isVagueLimitSeq_vagueLim hx).2 f hf hfc).congr fun k => ?_
    simp only [φ, indicator_of_mem hx]
  · rw [vagueLim_of_not hx]
    simp only [φ, indicator_of_notMem hx, integral_zero_measure]
    exact tendsto_const_nhds

/-- `x ↦ vagueLim (μ_·(x)) U` is measurable, for bounded open `U` (cf. GMCTilings' `measurable_gmc_apply_of_isOpen`). -/
theorem measurable_vagueLim_apply_of_isOpen (hlf : ∀ k x, IsLocallyFiniteMeasure (μs k x))
    (hm : ∀ k (f : Rd d → ℝ), Continuous f → HasCompactSupport f → Measurable fun x => ∫ y, f y ∂(μs k x))
    {U : Set (Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Measurable fun x => (vagueLim fun k => μs k x) U := by
  let f : ℕ → Rd d → ℝ := fun k x => min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ)
  by_cases hUc : (Uᶜ).Nonempty
  · have hfc : ∀ k, Continuous (f k) := fun k =>
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hf0 : ∀ k x, 0 ≤ f k x := fun k x =>
      le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have hfsupp : ∀ k x, x ∉ U → f k x = 0 := by
      intro k x hx
      have : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
      simp [f, this]
    have hfS : ∀ k, HasCompactSupport (f k) := by
      intro k
      refine HasCompactSupport.of_support_subset_isCompact (K := closure U) (hUb.isCompact_closure) ?_
      intro x hx
      by_contra hn
      exact hx (hfsupp k x fun h => hn (subset_closure h))
    have hmono : ∀ x, Monotone fun k => f k x := by
      intro x i j hij
      refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ Metric.infDist_nonneg)
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hlim : ∀ x, Tendsto (fun k => ENNReal.ofReal (f k x)) atTop (𝓝 (U.indicator 1 x)) := by
      intro x
      by_cases hx : x ∈ U
      · have hpos : 0 < Metric.infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h hx)
        rw [indicator_of_mem hx]
        have hev : ∀ᶠ k : ℕ in atTop, f k x = 1 := by
          obtain ⟨K, hK⟩ := exists_nat_ge (Metric.infDist x Uᶜ)⁻¹
          filter_upwards [eventually_ge_atTop K] with k hk
          refine min_eq_left ?_
          have h1 : (Metric.infDist x Uᶜ)⁻¹ ≤ (k : ℝ) + 1 := by
            have : (K : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          calc (1 : ℝ) = (Metric.infDist x Uᶜ)⁻¹ * Metric.infDist x Uᶜ := (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos.le
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        simp [hk]
      · rw [indicator_of_notMem hx]
        simp [hfsupp _ x hx]
    have hkey : ∀ x, (vagueLim fun k => μs k x) U =
        ⨆ k, ENNReal.ofReal (∫ y, f k y ∂(vagueLim fun k => μs k x)) := by
      intro x
      have hofr : ∀ k, ENNReal.ofReal (∫ y, f k y ∂(vagueLim fun k => μs k x)) =
          ∫⁻ y, ENNReal.ofReal (f k y) ∂(vagueLim fun k => μs k x) := fun k =>
        ofReal_integral_eq_lintegral_ofReal (integrable_of_cc (hfc k) (hfS k)) (ae_of_all _ (hf0 k))
      simp_rw [hofr]
      rw [← lintegral_iSup (fun k => ((hfc k).measurable.ennreal_ofReal))
        (fun i j hij x => ENNReal.ofReal_le_ofReal (hmono x hij))]
      have e : ∀ x, ⨆ k, ENNReal.ofReal (f k x) = U.indicator 1 x := fun x =>
        tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hmono x hij)) (hlim x)
      simp_rw [e]
      rw [lintegral_indicator_one hU.measurableSet]
    simp_rw [hkey]
    exact Measurable.iSup fun k => (measurable_integral_vagueLim hlf hm (hfc k) (hfS k)).ennreal_ofReal
  · have hUu : U = univ := by
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      exact hUc
    subst hUu
    have hcomp : IsCompact (univ : Set (Rd d)) :=
      hUb.isCompact_closure.of_isClosed_subset isClosed_univ subset_closure
    let g : Rd d → ℝ := fun _ => 1
    have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hcomp (subset_univ _)
    have hkey : ∀ x, (vagueLim fun k => μs k x) univ = ENNReal.ofReal (∫ y, g y ∂(vagueLim fun k => μs k x)) := by
      intro x
      have hfin : IsFiniteMeasure (vagueLim fun k => μs k x) := ⟨hcomp.measure_lt_top⟩
      simp only [g, integral_const, smul_eq_mul, mul_one]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hkey]
    exact (measurable_integral_vagueLim hlf hm continuous_const hgc).ennreal_ofReal

/-- **Measurability of the vague-limit map** (Theorem L1.22(a); cf. GMCTilings' `measurable_gmc`). -/
theorem measurable_vagueLim (hlf : ∀ k x, IsLocallyFiniteMeasure (μs k x))
    (hm : ∀ k (f : Rd d → ℝ), Continuous f → HasCompactSupport f → Measurable fun x => ∫ y, f y ∂(μs k x)) :
    Measurable fun x => vagueLim fun k => μs k x := by
  let m : ℕ → X → Measure (Rd d) := fun n x => (vagueLim fun k => μs k x).restrict (Metric.ball 0 (n : ℝ))
  have hmn : ∀ n, Measurable (m n) := by
    intro n
    have hfin : ∀ x, IsFiniteMeasure (m n x) := fun x =>
      ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
    refine Measurable.measure_of_isPiSystem (S := {s : Set (Rd d) | IsOpen s}) BorelSpace.measurable_eq
      isPiSystem_isOpen ?_ ?_
    · intro s hs
      have hs' : IsOpen s := hs
      have e : (fun x => m n x s) = fun x => (vagueLim fun k => μs k x) (s ∩ Metric.ball 0 (n : ℝ)) := by
        funext x
        exact Measure.restrict_apply' Metric.isOpen_ball.measurableSet
      show Measurable fun x => m n x s
      rw [e]
      exact measurable_vagueLim_apply_of_isOpen hlf hm (hs'.inter Metric.isOpen_ball)
        (Metric.isBounded_ball.subset inter_subset_right)
    · have e : (fun x => m n x univ) = fun x => (vagueLim fun k => μs k x) (Metric.ball 0 (n : ℝ)) := by
        funext x
        exact Measure.restrict_apply_univ _
      rw [e]
      exact measurable_vagueLim_apply_of_isOpen hlf hm Metric.isOpen_ball Metric.isBounded_ball
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun x => (vagueLim fun k => μs k x) s) = fun x => ⨆ n : ℕ, m n x s := by
    funext x
    have hmono : Monotone fun n : ℕ => s ∩ Metric.ball (0 : Rd d) (n : ℝ) := fun i j hij =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hij))
    have hU : ⋃ n : ℕ, s ∩ Metric.ball (0 : Rd d) (n : ℝ) = s := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    have := hmono.measure_iUnion (μ := vagueLim fun k => μs k x)
    rw [hU] at this
    rw [this]
    refine iSup_congr fun n => ?_
    show (vagueLim fun k => μs k x) (s ∩ Metric.ball 0 (n : ℝ)) =
      ((vagueLim fun k => μs k x).restrict (Metric.ball 0 (n : ℝ))) s
    rw [Measure.restrict_apply hs]
  rw [e]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hmn n)

end Meas

end LBMHigherDim
