import PositiveQMetric.S21.UnitLocal
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.S18.CappedToBuffered

/-!
# SV-21.3: decoupling of the unit-ratio failures for Euclidean-small cells

`S21UnitWindowDecoupling` (the colored block structure of the unit-ratio failures across
window levels) is an input of SV-21.3 because the failure at level `j`, a comparison of
the chain unit at `c` with the units `s_{64^j}(z)` of all sites `z` of the cubical cell of
radius `64^j`, depends on the field in a *ball* about `c`. For sites in the Euclidean
cell `‖z − c‖ < 64^j/2` the spheres `∂B(z, 64^j)` stay in the annulus
`64^j/2 < ‖x − c‖ < 3·64^j/2`, so the failure depends only on the field modulo constants
on `ann c (r_N/1024) (2 r_N)` (`r_N ∈ [4·64^j, 256·64^j)` the depth radius), and the
decoupling is **proved** here from Lemma 2.3 (`s21_colored_block_of_annuli`):

* `s21_sphereAvg_sub_local₂`: sphere-average differences about two centres are local;
* `s21UnitFailSmall`, `S21UnitWindowDecouplingSmall`: the failure and the decoupling
  statement with the Euclidean cell `‖z − c‖ < 64^j/2`;
* `s21_unitWindowDecoupling_small`: for every `Λ > 0`, `pH > 1` and `ℓ ≥ L(pH)`.

The failure set is a.s. the countable union, over a dense set of sites of the cell, of
events measurable for the local σ-algebra (a.s. joint continuity of sphere averages,
`IsWholeSpaceLGF.ae_continuousOn_sphereAvg`).

Cell repair and `d ≤ 3` (02:00 CET 12-11). The per-centre cell of `S21SiteChainDensity` /
`s21UnitFail` is now the cubical cell `‖z − c‖_∞ < 9/16·64^j` (grid mesh `η²R/8` in
`s21_canonical_density_of_sites`, which still covers S18's `SpanGood` point cells of cubical
radius `r/2`). For `d ≤ 3` this cell has Euclidean radius `< 63/64·64^j`, so the same argument
proves `S21UnitWindowDecoupling` itself (`s21_unitWindowDecoupling_d3`, annuli
`ann c (r_N/16384) (2 r_N)`, colour separation `s21UnitL d pH`), and
`s21_theorem12_actual_annularMetric_d3` is Theorem 1.2 without that input. For `d ≥ 4` the
cubical cell needed by `SpanGood` reaches Euclidean radius `≥ 64^j`, the spheres
`∂B(z, 64^j)` come arbitrarily close to the centre, and the failures are ball-type: Lemma 2.3
does not apply and the decoupling stays an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Sphere-average differences about two centres are local modulo constants.** -/
theorem s21_sphereAvg_sub_local₂ {d : ℕ} (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (J : Opens (Rd d))
    (c₁ c₂ : Rd d) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hS₁ : Metric.sphere c₁ r₁ ⊆ J) (hS₂ : Metric.sphere c₂ r₂ ⊆ J) :
    ∃ Y : Ω → ℝ, Measurable[fieldSigma0 h (J : Set (Rd d))] Y ∧
      Y =ᵐ[P] fun ω => sphereAvg (h ω) r₁ c₁ - sphereAvg (h ω) r₂ c₂ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨N₁, hN₁⟩ := exists_tsupport_sphBump_subset (U := J) (r := r₁) (z := c₁)
    (by simpa only [abs_of_pos h₁] using hS₁)
  obtain ⟨N₂, hN₂⟩ := exists_tsupport_sphBump_subset (U := J) (r := r₂) (z := c₂)
    (by simpa only [abs_of_pos h₂] using hS₂)
  set N := max N₁ N₂ with hNdef
  have hmass : ∀ n : ℕ, ∫ x, sphBump (n + N) c₁ r₁ x = ∫ x, sphBump (n + N) c₂ r₂ x := by
    intro n; rw [integral_sphBump hd1, integral_sphBump hd1]
  let φ : ℕ → {ψ : TestRd0 d // tsupport (ψ.1 : Rd d → ℝ) ⊆ (J : Set (Rd d))} := fun n =>
    ⟨testSub0 (sphBump (n + N) c₁ r₁) (sphBump (n + N) c₂ r₂) (hmass n), by
      change tsupport (⇑(sphBump (n + N) c₁ r₁ - sphBump (n + N) c₂ r₂)) ⊆ J
      exact (tsupport_sub _ _).trans (union_subset (hN₁ _ (by omega)) (hN₂ _ (by omega)))⟩
  refine ⟨fun ω => limUnder atTop (fun n => h ω (φ n).1.1), ?_, ?_⟩
  · have hm : ∀ n : ℕ, StronglyMeasurable[fieldSigma0 h (J : Set (Rd d))]
        (fun ω => h ω (φ n).1.1) := fun n =>
      (measurable_pairing_fieldSigma0 h (J : Set (Rd d)) (φ n)).stronglyMeasurable
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (fieldSigma0 h (J : Set (Rd d))) _ _ atTop _
      (fun n ω => h ω (φ n).1.1) _ _ hm).measurable
  · filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd h₁ c₁,
      hh.ae_exists_tendsto_sphereAvgSeq hd h₂ c₂] with ω hc₁ hc₂
    have ha₁ := (tendsto_sphereAvgSeq_sphereAvg hc₁).comp (tendsto_add_atTop_nat N)
    have ha₂ := (tendsto_sphereAvgSeq_sphereAvg hc₂).comp (tendsto_add_atTop_nat N)
    have hval : ∀ n : ℕ, h ω (φ n).1.1 =
        sphereAvgSeq (h ω) r₁ c₁ (n + N) - sphereAvgSeq (h ω) r₂ c₂ (n + N) := by
      intro n
      simp only [φ, testSub0_val, map_sub, sphereAvgSeq_eq_apply_sphBump]
    have hlim : Tendsto (fun n => h ω (φ n).1.1) atTop
        (𝓝 (sphereAvg (h ω) r₁ c₁ - sphereAvg (h ω) r₂ c₂)) := by
      simp_rw [hval]
      exact ha₁.sub ha₂
    exact hlim.limUnder_eq

/-- `log s_r(z) = ξQ log r + ξ h_r(z)` for `r > 0`. -/
theorem s21_log_s21Unit (p : Parameters) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (g : Distribution p.d) :
    Real.log (s21Unit p r z g) = p.ξ.1 * Q p * Real.log r + p.ξ.1 * sphereAvg g r z := by
  unfold s21Unit
  rw [Real.log_mul (Real.rpow_pos_of_pos (abs_pos.mpr hr.ne') _).ne' (Real.exp_pos _).ne',
    Real.log_rpow (abs_pos.mpr hr.ne'), Real.log_exp, abs_of_pos hr]

/-- The unit comparison in logarithmic form. -/
theorem s21_unit_lt_iff (p : Parameters) {Λ r₁ r₂ : ℝ} (hΛ : 0 < Λ) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (z c : Space p.d) (g : Distribution p.d) :
    Λ * s21Unit p r₁ z g < s21Unit p r₂ c g ↔
      Real.log Λ < p.ξ.1 * Q p * (Real.log r₂ - Real.log r₁) +
        p.ξ.1 * (sphereAvg g r₂ c - sphereAvg g r₁ z) := by
  have hu₁ := s21Unit_pos p h₁ z g
  have hu₂ := s21Unit_pos p h₂ c g
  rw [← Real.log_lt_log_iff (mul_pos hΛ hu₁) hu₂, Real.log_mul hΛ.ne' hu₁.ne',
    s21_log_s21Unit p h₁, s21_log_s21Unit p h₂]
  constructor <;> intro h <;> linarith

/-- The unit-ratio failure at window level `j` for the Euclidean cell `‖z − c‖ < 64^j/2`. -/
def s21UnitFailSmall (p : Parameters) (Λ ρ R : ℝ) (c : Space p.d) (j : ℤ) :
    Set (Distribution p.d) :=
  {g | ¬ ∀ z : Space p.d, ‖z - c‖ < (64 : ℝ) ^ j / 2 →
    s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
      Λ * s21Unit p ((64 : ℝ) ^ j) z g}

/-- `S21UnitWindowDecoupling` for the Euclidean cells `‖z − c‖ < 64^j/2`. -/
def S21UnitWindowDecouplingSmall (p : Parameters) (Λ : ℝ) (ℓ : ℕ) (pH : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, cubicalRadius (c - 0) ≤ 6 * R →
    ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ),
      (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
      (∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂normLGFLaw p.d) ≤
          ∏ i ∈ I.filter (fun i => color i = cl),
            (∫⁻ ω, (F i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
      ∀ j : ℤ, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 →
        ∃ B : Set (Distribution p.d), MeasurableSet[localSigma (s21Depth (ρ * R / 128) j)] B ∧
          B =ᵐ[normLGFLaw p.d] s21UnitFailSmall p Λ ρ R c j

/-- **The unit-window decoupling for Euclidean-small cells is proved** (Lemma 2.3 on the
annuli `ann c (r_N/1024) (2 r_N)`, residue colours of the depth, `ℓ ≥ L(pH)`). -/
theorem s21_unitWindowDecoupling_small (p : Parameters) {Λ pH : ℝ} (hΛ : 0 < Λ)
    (hpH : 1 < pH) :
    ∃ L : ℕ, ∀ ℓ : ℕ, 0 < ℓ → L ≤ ℓ → S21UnitWindowDecouplingSmall p Λ ℓ pH := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  obtain ⟨L, hL⟩ := s21_colored_block_of_annuli hd2 (a := 1 / 1024) (b := 2) (by norm_num)
    (by norm_num) hpH
  refine ⟨L, fun ℓ hℓ hLℓ ρ hρ R hR c _ => ?_⟩
  set r₀ := ρ * R / 128 with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨fun N => restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann c (1 / 1024 * (r₀ * 64⁻¹ ^ N)) (2 * (r₀ * 64⁻¹ ^ N))),
    s21ModColor ℓ hℓ, fun i => restrictionSigma_le_ambient measurable_id _,
    fun I cl F hF => hL ℓ hℓ hLℓ c r₀ hr₀ _ (fun k => subset_rfl) I cl F hF, ?_⟩
  intro j hj
  set N := s21Depth r₀ j with hNdef
  set rN := r₀ * 64⁻¹ ^ N with hrNdef
  set t := (64 : ℝ) ^ j with htdef
  have ht : 0 < t := by positivity
  have hrN1 : 4 * t ≤ rN := s21Depth_spec hj
  have hrN2 : rN < 256 * t := s21Depth_radius_lt hj
  have hrN : 0 < rN := by linarith
  let J : Opens (Rd p.d) :=
    ⟨HigherDimLQGMetric.ann c (1 / 1024 * rN) (2 * rN), HigherDimLQGMetric.isOpen_ann _ _ _⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space p.d)
  let Z := {z : Space p.d // z ∈ D ∧ ‖z - c‖ < t / 2}
  haveI : Countable Z := (hDc.mono (fun z (hz : z ∈ D ∧ ‖z - c‖ < t / 2) => hz.1)).to_subtype
  have hsph : ∀ z : Space p.d, ‖z - c‖ < t / 2 → Metric.sphere z t ⊆ J := by
    intro z hz x hx
    have hx' : ‖x - z‖ = t := by rw [← dist_eq_norm]; exact hx
    have h1 : ‖x - c‖ ≤ ‖x - z‖ + ‖z - c‖ := by
      calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - z‖ + ‖z - c‖ := norm_add_le _ _
    have h2 : ‖x - z‖ ≤ ‖x - c‖ + ‖z - c‖ := by
      calc ‖x - z‖ = ‖(x - c) - (z - c)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x - c‖ + ‖z - c‖ := norm_sub_le _ _
    have hz0 : 0 ≤ ‖z - c‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hsphc : Metric.sphere c rN ⊆ J := s21_sphere_subset_ann c (by linarith) (by linarith)
  choose Y hYm hYeq using fun z : Z => s21_sphereAvg_sub_local₂ hd2 hnorm.1 J c (z : Space p.d)
    hrN ht hsphc (hsph z z.2.2)
  refine ⟨⋃ z : Z, {g | Real.log Λ < p.ξ.1 * Q p * (Real.log rN - Real.log t) + p.ξ.1 * Y z g},
    ?_, ?_⟩
  · exact MeasurableSet.iUnion fun z => measurableSet_lt measurable_const
      (measurable_const.add (measurable_const.mul (hYm z)))
  · refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [ae_all_iff.mpr hYeq, hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg hcont
    have hkey : ∀ z : Z, (Real.log Λ < p.ξ.1 * Q p * (Real.log rN - Real.log t) +
        p.ξ.1 * Y z g) ↔ Λ * s21Unit p t (z : Space p.d) g < s21Unit p rN c g := by
      intro z
      rw [s21_unit_lt_iff p hΛ ht hrN (z : Space p.d) c g, hg z]
      rfl
    have hzc : Continuous fun z : Space p.d => sphereAvg g t z := by
      have h2 : Continuous ((fun q : ℝ × Rd p.d => sphereAvg (id g) q.1 q.2) ∘
          fun z : Space p.d => (t, z)) :=
        hcont.2.comp_continuous (continuous_const.prodMk continuous_id)
          (fun z => Set.mk_mem_prod (mem_Ioi.mpr ht) (mem_univ _))
      simpa only [Function.comp_def, id] using h2
    have hsc : Continuous fun z : Space p.d => Λ * s21Unit p t z g := by
      unfold s21Unit
      exact continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hzc)))
    simp only [mem_iUnion, mem_setOf_eq, s21UnitFailSmall]
    constructor
    · rintro ⟨z, hz⟩ hall
      have h1 := (hkey z).mp hz
      have h2 : s21Unit p rN c g ≤ Λ * s21Unit p t (z : Space p.d) g := hall (z : Space p.d) z.2.2
      linarith
    · intro hfail
      push_neg at hfail
      obtain ⟨z, hz, hlt⟩ := hfail
      have hO : IsOpen {w : Space p.d | ‖w - c‖ < t / 2 ∧
          Λ * s21Unit p t w g < s21Unit p rN c g} :=
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
          continuous_const).inter (isOpen_lt hsc continuous_const)
      obtain ⟨w, hwD, hwO⟩ := hDd.exists_mem_open hO ⟨z, hz, hlt⟩
      exact ⟨⟨w, hwD, hwO.1⟩, (hkey ⟨w, hwD, hwO.1⟩).mpr hwO.2⟩

/-- For `d ≤ 3`, the cubical cell of radius `9/16·t` lies in the Euclidean ball of radius `63/64·t`. -/
theorem s21_norm_lt_of_cubical_d3 {d : ℕ} (hd3 : d ≤ 3) {v : Space d} {t : ℝ}
    (hv : cubicalRadius v < 9 / 16 * t) : ‖v‖ < 63 / 64 * t := by
  have hs : Real.sqrt d ≤ 7 / 4 := by
    rw [show (7 / 4 : ℝ) = Real.sqrt ((7 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    nlinarith
  have hc0 : 0 ≤ cubicalRadius v := by unfold cubicalRadius; exact norm_nonneg _
  calc ‖v‖ ≤ Real.sqrt d * cubicalRadius v := norm_le_sqrt_mul_cubicalRadius v
    _ ≤ 7 / 4 * cubicalRadius v := mul_le_mul_of_nonneg_right hs hc0
    _ < 63 / 64 * t := by linarith

/-- The colour separation of the unit-window decoupling (Lemma 2.3 on the annuli
`ann c (r_N/16384) (2 r_N)`, exponent `pH`). -/
def s21UnitL (d : ℕ) (pH : ℝ) : ℕ :=
  if h : 2 ≤ d ∧ 1 < pH then
    Classical.choose (s21_colored_block_of_annuli h.1 (a := (1 / 16384 : ℝ)) (b := 2)
      (by norm_num) (by norm_num) h.2)
  else 0

/-- **`S21UnitWindowDecoupling` is proved for `d ≤ 3`** (cells `‖z − c‖_∞ < 9/16·64^j`,
Euclidean radius `< 63/64·64^j`): σ-algebra of depth `N` = field modulo constants on
`ann c (r_N/16384) (2 r_N)`, residue colours, `ℓ ≥ s21UnitL d pH`, any `Λ > 0`, `pH > 1`. -/
theorem s21_unitWindowDecoupling_d3 (p : Parameters) (hd3 : p.d ≤ 3) {Λ pH : ℝ} (hΛ : 0 < Λ)
    (hpH : 1 < pH) (ℓ : ℕ) (hℓ : 0 < ℓ) (hLℓ : s21UnitL p.d pH ≤ ℓ) :
    S21UnitWindowDecoupling p Λ ℓ pH := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have h2 : 2 ≤ p.d ∧ 1 < pH := ⟨hd2, hpH⟩
  have hL := Classical.choose_spec (s21_colored_block_of_annuli h2.1 (a := (1 / 16384 : ℝ))
    (b := 2) (by norm_num) (by norm_num) h2.2)
  have hLℓ' : Classical.choose (s21_colored_block_of_annuli h2.1 (a := (1 / 16384 : ℝ))
      (b := 2) (by norm_num) (by norm_num) h2.2) ≤ ℓ := by
    unfold s21UnitL at hLℓ
    rwa [dif_pos h2] at hLℓ
  intro ρ hρ R hR c _
  set r₀ := ρ * R / 128 with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨fun N => restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann c (1 / 16384 * (r₀ * 64⁻¹ ^ N)) (2 * (r₀ * 64⁻¹ ^ N))),
    s21ModColor ℓ hℓ, fun i => restrictionSigma_le_ambient measurable_id _,
    fun I cl F hF => hL ℓ hℓ hLℓ' c r₀ hr₀ _ (fun k => subset_rfl) I cl F hF, ?_⟩
  intro j hj
  set N := s21Depth r₀ j with hNdef
  set rN := r₀ * 64⁻¹ ^ N with hrNdef
  set t := (64 : ℝ) ^ j with htdef
  have ht : 0 < t := by positivity
  have hrN1 : 4 * t ≤ rN := s21Depth_spec hj
  have hrN2 : rN < 256 * t := s21Depth_radius_lt hj
  have hrN : 0 < rN := by linarith
  let J : Opens (Rd p.d) :=
    ⟨HigherDimLQGMetric.ann c (1 / 16384 * rN) (2 * rN), HigherDimLQGMetric.isOpen_ann _ _ _⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space p.d)
  let Z := {z : Space p.d // z ∈ D ∧ cubicalRadius (z - c) < 9 / 16 * t}
  haveI : Countable Z :=
    (hDc.mono (fun z (hz : z ∈ D ∧ cubicalRadius (z - c) < 9 / 16 * t) => hz.1)).to_subtype
  have hsph : ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * t →
      Metric.sphere z t ⊆ J := by
    intro z hzc x hx
    have hz := s21_norm_lt_of_cubical_d3 hd3 hzc
    have hx' : ‖x - z‖ = t := by rw [← dist_eq_norm]; exact hx
    have h1 : ‖x - c‖ ≤ ‖x - z‖ + ‖z - c‖ := by
      calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - z‖ + ‖z - c‖ := norm_add_le _ _
    have h2 : ‖x - z‖ ≤ ‖x - c‖ + ‖z - c‖ := by
      calc ‖x - z‖ = ‖(x - c) - (z - c)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x - c‖ + ‖z - c‖ := norm_sub_le _ _
    have hz0 : 0 ≤ ‖z - c‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hsphc : Metric.sphere c rN ⊆ J := s21_sphere_subset_ann c (by linarith) (by linarith)
  choose Y hYm hYeq using fun z : Z => s21_sphereAvg_sub_local₂ hd2 hnorm.1 J c (z : Space p.d)
    hrN ht hsphc (hsph z z.2.2)
  refine ⟨⋃ z : Z, {g | Real.log Λ < p.ξ.1 * Q p * (Real.log rN - Real.log t) + p.ξ.1 * Y z g},
    ?_, ?_⟩
  · exact MeasurableSet.iUnion fun z => measurableSet_lt measurable_const
      (measurable_const.add (measurable_const.mul (hYm z)))
  · refine Filter.eventuallyEq_set.mpr ?_
    filter_upwards [ae_all_iff.mpr hYeq, hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg hcont
    have hkey : ∀ z : Z, (Real.log Λ < p.ξ.1 * Q p * (Real.log rN - Real.log t) +
        p.ξ.1 * Y z g) ↔ Λ * s21Unit p t (z : Space p.d) g < s21Unit p rN c g := by
      intro z
      rw [s21_unit_lt_iff p hΛ ht hrN (z : Space p.d) c g, hg z]
      rfl
    have hzc : Continuous fun z : Space p.d => sphereAvg g t z := by
      have h2 : Continuous ((fun q : ℝ × Rd p.d => sphereAvg (id g) q.1 q.2) ∘
          fun z : Space p.d => (t, z)) :=
        hcont.2.comp_continuous (continuous_const.prodMk continuous_id)
          (fun z => Set.mk_mem_prod (mem_Ioi.mpr ht) (mem_univ _))
      simpa only [Function.comp_def, id] using h2
    have hsc : Continuous fun z : Space p.d => Λ * s21Unit p t z g := by
      unfold s21Unit
      exact continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hzc)))
    simp only [mem_iUnion, mem_setOf_eq, s21UnitFail]
    constructor
    · rintro ⟨z, hz⟩ hall
      have h1 := (hkey z).mp hz
      have h2 : s21Unit p rN c g ≤ Λ * s21Unit p t (z : Space p.d) g := hall (z : Space p.d) z.2.2
      linarith
    · intro hfail
      push_neg at hfail
      obtain ⟨z, hz, hlt⟩ := hfail
      have hO : IsOpen {w : Space p.d | cubicalRadius (w - c) < 9 / 16 * t ∧
          Λ * s21Unit p t w g < s21Unit p rN c g} :=
        (isOpen_lt (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
          continuous_const).inter (isOpen_lt hsc continuous_const)
      obtain ⟨w, hwD, hwO⟩ := hDd.exists_mem_open hO ⟨z, hz, hlt⟩
      exact ⟨⟨w, hwD, hwO.1⟩, (hkey ⟨w, hwD, hwO.1⟩).mpr hwO.2⟩

/-- The threshold `s21UnitLambda` is positive. -/
theorem s21UnitLambda_pos (p : Parameters) (ℓ : ℕ) (pH : ℝ) : 0 < s21UnitLambda p ℓ pH := by
  unfold s21UnitLambda
  split_ifs with h
  · exact (Classical.choose_spec (s21_unitRatioWindow_of_decoupling p h.1 h.2.1 h.2.2)).1
  · exact one_pos


/-- **Theorem 1.2 for `d ≤ 3` without the unit-window decoupling input**: as
`s21_theorem12_actual_annularMetric`, with `S21UnitWindowDecoupling` discharged by
`s21_unitWindowDecoupling_d3` (Lemma 2.3) once `ℓu ≥ s21UnitL d pu`, `pu > 1`. -/
theorem s21_theorem12_actual_annularMetric_d3 (p : Parameters) (hQ : 0 < Q p) (hd3 : p.d ≤ 3)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- unit-ratio window: colour separation `s21UnitL` (decoupling proved for `d ≤ 3`)
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_annularMetric p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
        hpu, hLu, hΛ, htc⟩ := hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
        hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin,
        hrate, hβ, hAH, hℓu, by linarith, hΛ,
        s21_unitWindowDecoupling_d3 p hd3 ((s21UnitLambda_pos p ℓu pu).trans_le hΛ) hpu ℓu hℓu hLu,
        htc⟩)

/-- The unit-window constants of `s21_theorem12_actual_annularMetric_d3` exist: `pu = 2`,
`ℓu = max 1 (s21UnitL d 2)`, any `Λ ≥ s21UnitLambda`. -/
theorem s21_unit_constants_d3 (p : Parameters) :
    ∃ (pu : ℝ) (ℓu : ℕ), 0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧
      ∀ Λ : ℝ, s21UnitLambda p ℓu pu ≤ Λ → 0 < Λ :=
  ⟨2, max 1 (s21UnitL p.d 2), lt_of_lt_of_le one_pos (le_max_left _ _), by norm_num,
    le_max_right _ _, fun Λ hΛ => (s21UnitLambda_pos p _ _).trans_le hΛ⟩


/-- **The canonical density for `d ≤ 3` from SV-21.3's metric-locality input only**
(`S21UnitWindowDecoupling` discharged by `s21_unitWindowDecoupling_d3`). -/
theorem s21_canonicalDensity_actual_annularMetric_d3 (p : Parameters) (hQ : 0 ≤ Q p) (hd3 : p.d ≤ 3)
    (Ecan : Rule p)
    (hEs : Strong p Ecan) {C AH κc δ₀ pH b Λ pu : ℝ} {ℓ ℓu : ℕ} {M' : ℝ≥0∞}
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hC : 0 < C) (hκc : 0 < κc) (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 1 < pH)
    (hL : s21AnnularL p.d pH ≤ ℓ) (hM' : M' < ⊤) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
        Real.exp (pH * (ℓ : ℝ)))
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev)
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
      AH)
    (hℓu : 0 < ℓu) (hpu : 1 < pu) (hLu : s21UnitL p.d pu ≤ ℓu) (hΛ : s21UnitLambda p ℓu pu ≤ Λ) :
    S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH :=
  s21_canonicalDensity_actual_annularMetric p hQ Ecan hEs ev hev hC hκc hδ₀ hℓ hpH hL hM' hb hcapb
    hin hrate hβ hAH hℓu (by linarith) hΛ
    (s21_unitWindowDecoupling_d3 p hd3 ((s21UnitLambda_pos p ℓu pu).trans_le hΛ) hpu ℓu hℓu hLu)


/-- The annular chain region lies in the Euclidean annulus `s21ChainNbhd`. -/
theorem s21_annRegion_subset_nbhd {d : ℕ} (hd : 2 ≤ d) (c : Space d) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (k : ℕ) (K : Set (Space d)) :
    (HigherDimLFPP.DGZ.cbox c (64 * (r₀ * 64⁻¹ ^ k)) \
      HigherDimLFPP.DGZ.obox c (r₀ * 64⁻¹ ^ k)) ∩ K ⊆ s21ChainNbhd c r₀ k := by
  rintro x ⟨⟨hxc, hxo⟩, -⟩
  set r := r₀ * 64⁻¹ ^ k with hrdef
  have hr : 0 < r := by positivity
  have hcoord : ∀ i, ‖(fun j : Fin d => (x - c) j) i‖ = |x i - c i| := fun i => by
    simp [Real.norm_eq_abs]
  have hle : cubicalRadius (x - c) ≤ 64 * r := by
    unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [hcoord i]; exact hxc i
  have hge : r ≤ cubicalRadius (x - c) := by
    by_contra h
    push_neg at h
    refine hxo fun i => ?_
    have := norm_le_pi_norm (fun j : Fin d => (x - c) j) i
    rw [hcoord i] at this
    exact lt_of_le_of_lt this h
  have h1 := cubicalRadius_le_norm (x - c)
  have h2 := norm_le_sqrt_mul_cubicalRadius (x - c)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hsd : Real.sqrt d ≤ d := by
    have h := Real.sqrt_le_sqrt (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ d)] at h
  have hc0 : 0 ≤ cubicalRadius (x - c) := le_trans hr.le hge
  have h3 : Real.sqrt d * cubicalRadius (x - c) ≤ d * (64 * r) :=
    mul_le_mul hsd hle hc0 (by linarith)
  unfold s21ChainNbhd
  exact ⟨by linarith, by nlinarith⟩

/-- **Generic local code of the canonical metric** (the form of S15's `normalized_local_code` /
Lemma A.4): for every open `U`, every `A ⊆ U` and every sphere `∂B(z,r) ⊆ U`, a code-valued
function of the field modulo constants on `U` whose evaluation is the normalized internal
metric of `A`. Input (a)'s code clause for all chains at once. -/
def S21LocalCodeInput (p : Parameters) (E : Rule p) (S : Type) [TopologicalSpace S]
    [MeasurableSpace S] (ev : S → Space p.d → Space p.d → ℝ≥0∞) : Prop :=
  ∀ U : Set (Space p.d), IsOpen U → ∀ A : Set (Space p.d), A ⊆ U →
    ∀ (z : Space p.d) (r : ℝ), 0 < r → Metric.sphere z r ⊆ U →
    ∃ F : Distribution p.d → S,
      Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d) U] F ∧
      ∀ᵐ g ∂normLGFLaw p.d, ∀ x ∈ A, ∀ y ∈ A,
        ev (F g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
          S15.localRho (E g).toExtMetric A x y

/-- **Retained chain cores with a uniform moment** (input (a)'s moment clause). -/
def S21ChainCoreMoments (p : Parameters) (E : Rule p) (C ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M' : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∃ Yret : ℕ → Distribution p.d → ℝ≥0∞,
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d, s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≤ Yret k g) ∧
    (∀ k, ∫⁻ g, (Yret k g + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
      ∂normLGFLaw p.d ≤ M')

/-- **Input (a) splits**: the generic local code of the canonical metric and the retained
core moments give `S21ChainAnnularMetricLocality`. -/
theorem s21_chainAnnularMetricLocality_of_code (p : Parameters) (E : Rule p)
    {C ε δ₀ ρ pH : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) {S : Type} [TopologicalSpace S]
    [MeasurableSpace S] (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hcode : S21LocalCodeInput p E S ev) (hmom : S21ChainCoreMoments p E C ε δ₀ ρ ℓ pH M') :
    S21ChainAnnularMetricLocality p E C ε δ₀ ρ ℓ pH M' S ev := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  intro R hR c
  obtain ⟨Yret, hdom, hm⟩ := hmom R hR c
  have hr₀ : 0 < ρ * R / 128 := by positivity
  have hd : (2 : ℝ) ≤ p.d := by exact_mod_cast hd2
  have hsph : ∀ k : ℕ, Metric.sphere c (ρ * R / 128 * 64⁻¹ ^ k) ⊆
      s21ChainNbhd c (ρ * R / 128) k := fun k => by
    have hrk : 0 < ρ * R / 128 * 64⁻¹ ^ k := by positivity
    unfold s21ChainNbhd
    exact s21_sphere_subset_ann c (by linarith) (by nlinarith)
  have hopen : ∀ k : ℕ, IsOpen (s21ChainNbhd c (ρ * R / 128) k) := fun k => by
    unfold s21ChainNbhd; exact HigherDimLQGMetric.isOpen_ann _ _ _
  choose F hF hloc using fun k : ℕ => hcode (s21ChainNbhd c (ρ * R / 128) k) (hopen k) _
    (s21_annRegion_subset_nbhd hd2 c hr₀ k (cappedConstraint (0 : Space p.d) R)) c
    (ρ * R / 128 * 64⁻¹ ^ k) (by positivity) (hsph k)
  exact ⟨F, Yret, hF, hloc, hdom, hm⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_sphereAvg_sub_local₂
#print axioms PositiveQMetric.s21_log_s21Unit
#print axioms PositiveQMetric.s21_unit_lt_iff
#print axioms PositiveQMetric.s21_unitWindowDecoupling_small
#print axioms PositiveQMetric.s21_norm_lt_of_cubical_d3
#print axioms PositiveQMetric.s21_unitWindowDecoupling_d3
#print axioms PositiveQMetric.s21UnitLambda_pos
#print axioms PositiveQMetric.s21_theorem12_actual_annularMetric_d3
#print axioms PositiveQMetric.s21_unit_constants_d3
#print axioms PositiveQMetric.s21_canonicalDensity_actual_annularMetric_d3
#print axioms PositiveQMetric.s21_annRegion_subset_nbhd
#print axioms PositiveQMetric.s21_chainAnnularMetricLocality_of_code
