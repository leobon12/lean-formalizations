import GMCTilings.GMC.Det
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Vague limits from a countable family, and the measurability of `gmc` (T3 Definition 4.B)

* `exists_isGMCLimit_iff_gmcExists`: the Riesz theorem turns limits of `μ^δ(f)`, `f ∈ C_c`, into a limit measure.
* `gmcExists_of_family`: a countable family `vagueFam` of test functions suffices.
* `measurableSet_gmcExists`, `measurable_gmc`: "the existence event and the limit are measurable" (T3 Definition 4.B): this is
  `GMCInput.measurable_gmc`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal CompactlySupported

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The limits of `μ^δ_{h,β}(f)` exist, for every `f ∈ C_c(ℝ^d)`. -/
def GMCExists (β : ℝ) (h : DistRd d) : Prop :=
  ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f → ∃ L, Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 L)

theorem abs_gmcInt_sub_le (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f g χ : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {c : ℝ} (hb : ∀ x, |f x - g x| ≤ c * χ x) :
    |gmcInt β h δ f - gmcInt β h δ g| ≤ c * gmcInt β h δ χ := by
  unfold gmcInt
  rw [← integral_sub (integrable_mul_gmcDens β h hδ hf hfc) (integrable_mul_gmcDens β h hδ hg hgc),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_mul_gmcDens β h hδ hχ hχc).const_mul c) (ae_of_all _ fun x => ?_)
  have hD := gmcDens_pos β h hδ x
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg hD.le, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) hD.le

/-- A filter-limit criterion: being uniformly approximated by convergent functions. -/
theorem exists_tendsto_of_approx {F : Filter ℝ} [NeBot F] {a : ℝ → ℝ}
    (H : ∀ ε > 0, ∃ b : ℝ → ℝ, (∃ L, Tendsto b F (𝓝 L)) ∧ ∀ᶠ δ in F, |a δ - b δ| ≤ ε) :
    ∃ L, Tendsto a F (𝓝 L) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨b, ⟨L, hL⟩, hab⟩ := H (ε / 4) (by positivity)
  have hb : ∀ᶠ δ in F, |b δ - L| < ε / 4 := by
    have := (Metric.tendsto_nhds.1 hL) (ε / 4) (by positivity)
    simpa [Real.dist_eq] using this
  have hmem : {δ | |a δ - b δ| ≤ ε / 4 ∧ |b δ - L| < ε / 4} ∈ F := hab.and hb
  refine ⟨a '' {δ | |a δ - b δ| ≤ ε / 4 ∧ |b δ - L| < ε / 4}, image_mem_map hmem, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩ _ ⟨δ', hδ', rfl⟩
  rw [Real.dist_eq]
  have e : a δ - a δ' = (a δ - b δ) + (b δ - L) - (b δ' - L) - (a δ' - b δ') := by ring
  rw [e]
  have h1 := abs_sub_le ((a δ - b δ) + (b δ - L) - (b δ' - L)) 0 (a δ' - b δ')
  have h2 := abs_sub_le ((a δ - b δ) + (b δ - L)) 0 (b δ' - L)
  have h3 := abs_add_le (a δ - b δ) (b δ - L)
  simp only [sub_zero, zero_sub, abs_neg] at h1 h2
  linarith [hδ.1, hδ.2, hδ'.1, hδ'.2]

/-- The Riesz step: limits of `μ^δ(f)` for all `f ∈ C_c` come from a measure. -/
theorem exists_isGMCLimit_of_gmcExists {β : ℝ} {h : DistRd d} (H : GMCExists β h) : ∃ μ, IsGMCLimit β h μ := by
  have hc : ∀ f : C_c(Rd d, ℝ), ∃ L, Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 L) := fun f =>
    H f f.continuous f.hasCompactSupport
  choose L hL using hc
  let Λ₀ : C_c(Rd d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact (gmcInt_add β h hδ f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport).symm
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with δ _
        exact (gmcInt_smul β h δ c f).symm }
  let Λ : C_c(Rd d, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun f hf => by
    refine ge_of_tendsto (hL f) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact gmcInt_nonneg β h hδ fun x => hf x
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf hfc => ?_⟩
  let f' : C_c(Rd d, ℝ) := ⟨⟨f, hf⟩, hfc⟩
  have e : ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L f' := RealRMK.integral_rieszMeasure Λ f'
  rw [e, tendsto_gmcInt_iff]
  exact hL f'

theorem IsGMCLimit.gmcExists {β : ℝ} {h : DistRd d} {μ : Measure (Rd d)} (hμ : IsGMCLimit β h μ) : GMCExists β h :=
  fun f hf hfc => ⟨_, (tendsto_gmcInt_iff β h f _).1 (hμ.2 f hf hfc)⟩

theorem exists_isGMCLimit_iff_gmcExists {β : ℝ} {h : DistRd d} : (∃ μ, IsGMCLimit β h μ) ↔ GMCExists β h :=
  ⟨fun ⟨_, hμ⟩ => hμ.gmcExists, exists_isGMCLimit_of_gmcExists⟩

/-! ### The countable family -/

theorem exists_cutoffBall (d : ℕ) (n : ℕ) : ∃ χ : Rd d → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Metric.ball (0 : Rd d) ((n : ℝ) + 1) ∧ (∀ x ∈ Metric.closedBall (0 : Rd d) n, χ x = 1) ∧
    ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 :=
  exists_cutoff Metric.isOpen_ball (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by linarith))

/-- `χ_n`: `1` on `B̄(0,n)`, supported in `B(0,n+1)`. -/
noncomputable def cutoffBall (d : ℕ) (n : ℕ) : Rd d → ℝ := (exists_cutoffBall d n).choose

theorem continuous_cutoffBall (n : ℕ) : Continuous (cutoffBall d n) := (exists_cutoffBall d n).choose_spec.1
theorem hasCompactSupport_cutoffBall (n : ℕ) : HasCompactSupport (cutoffBall d n) :=
  (exists_cutoffBall d n).choose_spec.2.1
theorem tsupport_cutoffBall (n : ℕ) : tsupport (cutoffBall d n) ⊆ Metric.ball (0 : Rd d) ((n : ℝ) + 1) :=
  (exists_cutoffBall d n).choose_spec.2.2.1
theorem cutoffBall_eq_one {n : ℕ} {x : Rd d} (hx : x ∈ Metric.closedBall (0 : Rd d) n) : cutoffBall d n x = 1 :=
  (exists_cutoffBall d n).choose_spec.2.2.2.1 x hx
theorem cutoffBall_nonneg (n : ℕ) (x : Rd d) : 0 ≤ cutoffBall d n x := ((exists_cutoffBall d n).choose_spec.2.2.2.2 x).1
theorem cutoffBall_le_one (n : ℕ) (x : Rd d) : cutoffBall d n x ≤ 1 := ((exists_cutoffBall d n).choose_spec.2.2.2.2 x).2

theorem cutoffBall_eq_zero {n : ℕ} {x : Rd d} (hx : (n : ℝ) + 1 ≤ ‖x‖) : cutoffBall d n x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have := tsupport_cutoffBall n hmem
  rw [mem_ball_zero_iff] at this
  linarith

/-- The countable family: `χ_n g_k` with `g_k` dense in `C(ℝ^d)` for the compact-open topology. -/
noncomputable def vagueFam (d : ℕ) (n k : ℕ) (x : Rd d) : ℝ := cutoffBall d n x * denseSeq C(Rd d, ℝ) k x

theorem continuous_vagueFam (n k : ℕ) : Continuous (vagueFam d n k) :=
  (continuous_cutoffBall n).mul (denseSeq C(Rd d, ℝ) k).continuous

theorem hasCompactSupport_vagueFam (n k : ℕ) : HasCompactSupport (vagueFam d n k) :=
  (hasCompactSupport_cutoffBall n).mul_right

/-- Every `f ∈ C_c` is a uniform limit of the family, with the supports under control. -/
theorem exists_vagueFam_approx {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ n : ℕ, ∀ ε > 0, ∃ k : ℕ, ∀ x, |f x - vagueFam d n k x| ≤ ε * cutoffBall d (n + 1) x := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun ε hε => ?_⟩
  let S : Set (Rd d) := Metric.closedBall 0 ((n : ℝ) + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let res : C(Rd d, ℝ) → C(S, ℝ) := fun g => g.restrict S
  have hres : Continuous res := ContinuousMap.continuous_restrict S
  let F : C(Rd d, ℝ) := ⟨f, hf⟩
  have hopen : IsOpen (res ⁻¹' Metric.ball (res F) (ε / 2)) := Metric.isOpen_ball.preimage hres
  obtain ⟨k, hk⟩ := (denseRange_denseSeq C(Rd d, ℝ)).exists_mem_open hopen
    ⟨F, Metric.mem_ball_self (half_pos hε)⟩
  refine ⟨k, fun x => ?_⟩
  have hd : dist (res (denseSeq C(Rd d, ℝ) k)) (res F) < ε / 2 := hk
  by_cases hxS : x ∈ S
  · have hx1 : cutoffBall d (n + 1) x = 1 := cutoffBall_eq_one (by
      have hxS' : x ∈ Metric.closedBall (0 : Rd d) ((n : ℝ) + 1) := hxS
      rw [mem_closedBall_zero_iff] at hxS' ⊢
      push_cast
      linarith)
    have hdx : |denseSeq C(Rd d, ℝ) k x - f x| < ε / 2 := by
      have := (ContinuousMap.dist_lt_iff (half_pos hε)).1 hd ⟨x, hxS⟩
      rwa [Real.dist_eq] at this
    rw [hx1, mul_one]
    unfold vagueFam
    by_cases hxn : x ∈ Metric.closedBall (0 : Rd d) n
    · rw [cutoffBall_eq_one hxn, one_mul, abs_sub_comm]
      linarith
    · have hfx : f x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hxn ?_
        have h1 := hR hmem
        rw [mem_closedBall_zero_iff] at h1 ⊢
        linarith
      rw [hfx, zero_sub, abs_neg, abs_mul, abs_of_nonneg (cutoffBall_nonneg n x)]
      have h2 : |denseSeq C(Rd d, ℝ) k x| < ε / 2 := by simpa [hfx] using hdx
      have h3 := cutoffBall_le_one n x
      calc cutoffBall d n x * |denseSeq C(Rd d, ℝ) k x| ≤ 1 * |denseSeq C(Rd d, ℝ) k x| :=
            mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ ≤ ε := by linarith
  · have hxS' : (n : ℝ) + 1 < ‖x‖ := by
      have : x ∉ Metric.closedBall (0 : Rd d) ((n : ℝ) + 1) := hxS
      rw [mem_closedBall_zero_iff] at this
      exact not_le.1 this
    have hfx : f x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have h1 := hR hmem
      rw [mem_closedBall_zero_iff] at h1
      linarith
    have hfam : vagueFam d n k x = 0 := by
      unfold vagueFam
      rw [cutoffBall_eq_zero hxS'.le, zero_mul]
    rw [hfx, hfam, sub_self, abs_zero]
    exact mul_nonneg hε.le (cutoffBall_nonneg _ _)

/-- **The countable family suffices.** -/
theorem gmcExists_of_family {β : ℝ} {h : DistRd d}
    (hcut : ∀ n, ∃ L, Tendsto (fun δ => gmcInt β h δ (cutoffBall d n)) (𝓝[>] 0) (𝓝 L))
    (hfam : ∀ n k, ∃ L, Tendsto (fun δ => gmcInt β h δ (vagueFam d n k)) (𝓝[>] 0) (𝓝 L)) : GMCExists β h := by
  intro f hf hfc
  obtain ⟨n, hn⟩ := exists_vagueFam_approx hf hfc
  obtain ⟨L, hL⟩ := hcut (n + 1)
  have hM : 0 < |L| + 1 := by positivity
  have hbd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), gmcInt β h δ (cutoffBall d (n + 1)) ≤ |L| + 1 :=
    hL.eventually (ge_mem_nhds (by linarith [le_abs_self L]))
  refine exists_tendsto_of_approx fun ε hε => ?_
  obtain ⟨k, hk⟩ := hn (ε / (|L| + 1)) (by positivity)
  refine ⟨_, hfam n k, ?_⟩
  filter_upwards [hbd, self_mem_nhdsWithin] with δ h1 h2
  have h3 := abs_gmcInt_sub_le β h (δ := δ) h2 hf hfc (continuous_vagueFam n k) (hasCompactSupport_vagueFam n k)
    (continuous_cutoffBall (n + 1)) (hasCompactSupport_cutoffBall (n + 1)) hk
  refine h3.trans ?_
  calc ε / (|L| + 1) * gmcInt β h δ (cutoffBall d (n + 1)) ≤ ε / (|L| + 1) * (|L| + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε := by field_simp

/-! ### Measurability -/

/-- Through rational scales: limits through positive rationals are limits through all reals, by continuity in `δ`. -/
theorem exists_tendsto_iff_rat {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0)) :
    (∃ L, Tendsto a (𝓝[>] 0) (𝓝 L)) ↔
      ∃ L, Tendsto (fun q : {q : ℚ // 0 < q} => a (q : ℚ)) (comap (fun q : {q : ℚ // 0 < q} => ((q : ℚ) : ℝ)) (𝓝[>] 0)) (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, hL.comp tendsto_comap⟩
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_nhds] at hL ⊢
    intro ε hε
    have h1 := hL (ε / 2) (half_pos hε)
    rw [eventually_comap] at h1
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 h1
    have hmem : Ioo 0 η ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hη
    filter_upwards [hmem] with δ hδ
    have hcts := ha.continuousAt (Ioi_mem_nhds hδ.1)
    have hnear : ∀ᶠ x in 𝓝 δ, dist (a x) (a δ) < ε / 2 := by
      have := Metric.tendsto_nhds.1 hcts (ε / 2) (half_pos hε)
      exact this
    have hnearI : ∀ᶠ x in 𝓝 δ, x ∈ Ioo 0 η := Ioo_mem_nhds hδ.1 hδ.2
    obtain ⟨_, ⟨hq1, hq2⟩, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.1 (Rat.denseRange_cast (𝕜 := ℝ) δ) _ (hnear.and hnearI)
    have hq0 : (0 : ℝ) < q := hq2.1
    have hq3 : (q : ℝ) ∈ Ioi (0 : ℝ) := hq0
    have hq4 := hηs (y := (q : ℝ)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hq2.2) hq3
    have hq5 := hq4 ⟨q, by exact_mod_cast hq0⟩ rfl
    calc dist (a δ) L ≤ dist (a δ) (a q) + dist (a q) L := dist_triangle _ _ _
      _ < ε := by
        rw [dist_comm (a δ)]
        linarith

theorem measurableSet_exists_tendsto_gmcInt (β : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    MeasurableSet {h : DistRd d | ∃ L, Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 L)} := by
  have hcb : (comap (fun q : {q : ℚ // 0 < q} => ((q : ℚ) : ℝ)) (𝓝[>] 0)).IsCountablyGenerated :=
    Filter.comap.isCountablyGenerated _ _
  have hm : ∀ q : {q : ℚ // 0 < q}, Measurable fun h : DistRd d => gmcInt β h ((q : ℚ) : ℝ) f := fun q =>
    measurable_gmcInt β (by exact_mod_cast q.2) f hf.measurable
  have := MeasureTheory.measurableSet_exists_tendsto (l := comap (fun q : {q : ℚ // 0 < q} => ((q : ℚ) : ℝ)) (𝓝[>] 0)) hm
  have e : {h : DistRd d | ∃ L, Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 L)} =
      {h : DistRd d | ∃ L, Tendsto (fun q : {q : ℚ // 0 < q} => gmcInt β h ((q : ℚ) : ℝ) f)
        (comap (fun q : {q : ℚ // 0 < q} => ((q : ℚ) : ℝ)) (𝓝[>] 0)) (𝓝 L)} := by
    ext h
    exact exists_tendsto_iff_rat (continuousOn_gmcInt β h hf hfc)
  rw [e]
  exact this

/-- The existence event is measurable (T3 Definition 4.B). -/
theorem measurableSet_gmcExists (β : ℝ) : MeasurableSet {h : DistRd d | ∃ μ, IsGMCLimit β h μ} := by
  have e : {h : DistRd d | ∃ μ, IsGMCLimit β h μ} =
      (⋂ n : ℕ, {h : DistRd d | ∃ L, Tendsto (fun δ => gmcInt β h δ (cutoffBall d n)) (𝓝[>] 0) (𝓝 L)}) ∩
        ⋂ n : ℕ, ⋂ k : ℕ, {h : DistRd d | ∃ L, Tendsto (fun δ => gmcInt β h δ (vagueFam d n k)) (𝓝[>] 0) (𝓝 L)} := by
    ext h
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨μ, hμ⟩
      exact ⟨fun n => hμ.gmcExists _ (continuous_cutoffBall n) (hasCompactSupport_cutoffBall n),
        fun n k => hμ.gmcExists _ (continuous_vagueFam n k) (hasCompactSupport_vagueFam n k)⟩
    · rintro ⟨h1, h2⟩
      exact exists_isGMCLimit_of_gmcExists (gmcExists_of_family h1 h2)
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_)
  · exact measurableSet_exists_tendsto_gmcInt β (continuous_cutoffBall n) (hasCompactSupport_cutoffBall n)
  · exact measurableSet_exists_tendsto_gmcInt β (continuous_vagueFam n k) (hasCompactSupport_vagueFam n k)

/-- `h ↦ ∫ f d(gmc β h)` is measurable, for `f ∈ C_c`. -/
theorem measurable_integral_gmc (β : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Measurable fun h : DistRd d => ∫ x, f x ∂(gmc β h) := by
  classical
  set E := {h : DistRd d | ∃ μ, IsGMCLimit β h μ} with hE
  have hEm : MeasurableSet E := measurableSet_gmcExists β
  let φ : ℕ → DistRd d → ℝ := fun n h => E.indicator (fun h => gmcInt β h (((n : ℝ) + 1)⁻¹) f) h
  have hφ : ∀ n, Measurable (φ n) := fun n =>
    (measurable_gmcInt β (by positivity) f hf.measurable).indicator hEm
  refine measurable_of_tendsto_metrizable hφ (tendsto_pi_nhds.2 fun h => ?_)
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  by_cases hh : h ∈ E
  · have hlim := (gmc_isGMCLimit hh).2 f hf hfc
    rw [tendsto_gmcInt_iff] at hlim
    refine (hlim.comp hseq).congr fun n => ?_
    simp only [φ, indicator_of_mem hh, Function.comp_apply]
  · have h0 : gmc β h = 0 := gmc_of_not_exists hh
    rw [h0]
    simp only [φ, indicator_of_notMem hh, integral_zero_measure]
    exact tendsto_const_nhds

/-- `h ↦ gmc β h U` is measurable, for bounded open `U`. -/
theorem measurable_gmc_apply_of_isOpen (β : ℝ) {U : Set (Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Measurable fun h : DistRd d => gmc β h U := by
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
      · have hpos : 0 < Metric.infDist x Uᶜ := by
          have := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h hx)
          exact this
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
    have hkey : ∀ h : DistRd d, gmc β h U = ⨆ k, ENNReal.ofReal (∫ x, f k x ∂(gmc β h)) := by
      intro h
      have := isLocallyFiniteMeasure_gmc β h
      have hofr : ∀ k, ENNReal.ofReal (∫ x, f k x ∂(gmc β h)) = ∫⁻ x, ENNReal.ofReal (f k x) ∂(gmc β h) := by
        intro k
        exact ofReal_integral_eq_lintegral_ofReal
          ((hfc k).integrable_of_hasCompactSupport (hfS k)) (ae_of_all _ (hf0 k))
      simp_rw [hofr]
      rw [← lintegral_iSup (fun k => ((hfc k).measurable.ennreal_ofReal))
        (fun i j hij x => ENNReal.ofReal_le_ofReal (hmono x hij))]
      have e : ∀ x, ⨆ k, ENNReal.ofReal (f k x) = U.indicator 1 x := fun x =>
        tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hmono x hij)) (hlim x)
      simp_rw [e]
      rw [lintegral_indicator_one hU.measurableSet]
    simp_rw [hkey]
    exact Measurable.iSup fun k =>
      (measurable_integral_gmc β (hfc k) (hfS k)).ennreal_ofReal
  · -- `U = univ`, so `ℝ^d` is bounded: a point
    have hUu : U = univ := by
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      exact hUc
    subst hUu
    have hcomp : IsCompact (univ : Set (Rd d)) := hUb.isCompact_closure.of_isClosed_subset isClosed_univ (subset_closure)
    let g : Rd d → ℝ := fun _ => 1
    have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hcomp (subset_univ _)
    have hkey : ∀ h : DistRd d, gmc β h univ = ENNReal.ofReal (∫ x, g x ∂(gmc β h)) := by
      intro h
      have := isLocallyFiniteMeasure_gmc β h
      have hfin : IsFiniteMeasure (gmc β h) := ⟨hcomp.measure_lt_top⟩
      simp only [g, integral_const, smul_eq_mul, mul_one]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hkey]
    exact (measurable_integral_gmc β continuous_const hgc).ennreal_ofReal

/-- **`GMCInput.measurable_gmc`** (T3 Definition 4.B). -/
theorem measurable_gmc (β : ℝ) : Measurable (gmc β : DistRd d → Measure (Rd d)) := by
  let m : ℕ → DistRd d → Measure (Rd d) := fun n h => (gmc β h).restrict (Metric.ball 0 (n : ℝ))
  have hfin : ∀ n h, IsFiniteMeasure (m n h) := fun n h => by
    have := isLocallyFiniteMeasure_gmc β h
    exact ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Metric.isBounded_ball).measure_lt_top⟩
  have hm : ∀ n, Measurable (m n) := by
    intro n
    refine Measurable.measure_of_isPiSystem (S := {s : Set (Rd d) | IsOpen s}) BorelSpace.measurable_eq
      isPiSystem_isOpen ?_ ?_
    · intro s hs
      have hs' : IsOpen s := hs
      have e : (fun h => m n h s) = fun h => gmc β h (s ∩ Metric.ball 0 (n : ℝ)) := by
        funext h
        exact Measure.restrict_apply' Metric.isOpen_ball.measurableSet
      show Measurable fun h => m n h s
      rw [e]
      exact measurable_gmc_apply_of_isOpen β (hs'.inter Metric.isOpen_ball)
        (Metric.isBounded_ball.subset inter_subset_right)
    · have e : (fun h => m n h univ) = fun h => gmc β h (Metric.ball 0 (n : ℝ)) := by
        funext h
        exact Measure.restrict_apply_univ _
      rw [e]
      exact measurable_gmc_apply_of_isOpen β Metric.isOpen_ball Metric.isBounded_ball
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun h => gmc β h s) = fun h => ⨆ n : ℕ, m n h s := by
    funext h
    have hmono : Monotone fun n : ℕ => s ∩ Metric.ball (0 : Rd d) (n : ℝ) := fun i j hij =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hij))
    have hU : ⋃ n : ℕ, s ∩ Metric.ball (0 : Rd d) (n : ℝ) = s := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    have := hmono.measure_iUnion (μ := gmc β h)
    rw [hU] at this
    rw [this]
    refine iSup_congr fun n => ?_
    show gmc β h (s ∩ Metric.ball 0 (n : ℝ)) = (gmc β h).restrict (Metric.ball 0 (n : ℝ)) s
    rw [Measure.restrict_apply hs]
  rw [e]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hm n)

/-- A.s. existence from a.s. limits of the countable family. -/
theorem ae_exists_isGMCLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ} {h : Ω → DistRd d}
    (hlim : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      ∀ᵐ ω ∂P, ∃ L, Tendsto (fun δ => gmcInt β (h ω) δ f) (𝓝[>] 0) (𝓝 L)) :
    ∀ᵐ ω ∂P, ∃ μ, IsGMCLimit β (h ω) μ := by
  have h1 := ae_all_iff.2 fun n : ℕ => hlim _ (continuous_cutoffBall (d := d) n) (hasCompactSupport_cutoffBall n)
  have h2 := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun k : ℕ =>
    hlim _ (continuous_vagueFam (d := d) n k) (hasCompactSupport_vagueFam n k)
  filter_upwards [h1, h2] with ω hω1 hω2
  exact exists_isGMCLimit_of_gmcExists (gmcExists_of_family hω1 hω2)

end GMCTilings
