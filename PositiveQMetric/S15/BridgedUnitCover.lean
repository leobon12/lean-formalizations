import PositiveQMetric.S15.BridgedSmallCell
import PositiveQMetric.S15.BridgedAnnularData

/-!
# PR-SV-15 round 4: the dense unit comparison from Lemma 2.3

The last field of `AnnularChainDataInput` (centre units below `Ku` site units at all but `n/128`
of the first `n` levels, outside probability `Cu e^{-(2d log 64 + 1) n}`) is a consequence of
Lemma 2.3 once each level failure is covered by an event of the field on an annulus about the
centre with small probability:

* `colored_count_tail_range`: colored block inequality + Markov for the number of rare local
  events among the first `n` levels (the `ℕ`-indexed form of S21's `s21_colored_count_tail`);
* **`dense_count_of_annular_cover`**: for every annulus shape `inner < outer` and every rate `B₀`
  there is `q₀ > 0` such that events of the field on `ann(x, inner ρ_k, outer ρ_k)` (64-adic
  `ρ_k`) with probability `≤ q₀` occur at more than `n/128` of the first `n` levels with
  probability `≤ e^{-B₀ n}`; Lemma 2.3 is `annular_residue_block`;
* `AnnularCoverDataInput γ inner outer`: `AnnularChainDataInput` with the site cell
  `γ ρ_{k+1}/4` and the dense comparison replaced by an annular cover with level probability `q`
  (for every `q > 0` a constant `Ku`);
* **`perChainSpanG_of_coverData`**, **`i11_cappedSpanEnvelope_of_coverData`** (`γ = 9/16`,
  cover annulus `ann(x, ρ_k/16384, 2(√d+1)ρ_k)`).

The cover is a satisfiable requirement only for cells whose unit spheres avoid a neighbourhood of
the centre: for `d ≤ 3` and `γ = 9/16` the sites lie within Euclidean distance `0.975·ρ_{k+1}/4`
of the centre, so the spheres `∂B(z, ρ_{k+1}/4)` lie in `ann(x, ρ_k/16384, ρ_k/128)`; with the
centre unit a function of the field on `ann(x, ρ_k/128, 2(√d+1)ρ_k)` the failure is a function
of the field modulo constants on the cover annulus (a.s. a countable union over a dense set of
sites, as in S21's `s21_unitWindowDecoupling_small`). For `d ≥ 4` S18's point cell already reaches
Euclidean radius `ρ_{k+1}/4` and the failure is not annular (the obstruction recorded by S21).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **Count tail of colored rare local events on the first `n` levels.** -/
theorem colored_count_tail_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›) {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {pH : ℝ} (hpH : 0 < pH)
    (hblock : ∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ pH ∂μ) ^ (1 / pH))
    (B : ℕ → Set Ω) (hB : ∀ i, MeasurableSet[localSigma i] (B i)) {q t κ : ℝ} (ht : 0 ≤ t)
    (hq0 : 0 ≤ q) (hq : ∀ i, μ (B i) ≤ ENNReal.ofReal q)
    (hmargin : 1 + (Real.exp (pH * ℓ * t) - 1) * q ≤ Real.exp (pH * ℓ * κ)) (δ : ℝ) (n : ℕ) :
    μ {ω | δ * n < (((Finset.range n).filter (fun i => ω ∈ B i)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(t * δ - κ) * n)) := by
  set I := Finset.range n with hI
  let X : ℕ → Ω → ℝ := fun i => (B i).indicator fun _ => (1 : ℝ)
  have hlocal : ∀ i ∈ I, Measurable[localSigma i] (X i) :=
    fun i _ => measurable_const.indicator (hB i)
  have hBamb : ∀ i, MeasurableSet (B i) := fun i => hSigma i _ (hB i)
  have hmar : ∀ i ∈ I, ∫⁻ ω, ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * t * X i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * κ)) := by
    intro i _
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * t * X i ω)) =
        1 + (B i).indicator (fun _ => ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1)) ω := by
      intro ω
      by_cases hω : ω ∈ B i
      · simp only [X, Set.indicator_of_mem hω, mul_one]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (by have := Real.one_le_exp (by positivity : 0 ≤ pH * (ℓ : ℝ) * t); linarith)]
        congr 1; ring
      · simp only [X, Set.indicator_of_notMem hω, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
          add_zero]
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
      lintegral_indicator_const (hBamb i)]
    have he : 0 ≤ Real.exp (pH * ℓ * t) - 1 := by
      have := Real.one_le_exp (by positivity : 0 ≤ pH * (ℓ : ℝ) * t); linarith
    calc 1 + ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1) * μ (B i)
        ≤ 1 + ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1) * ENNReal.ofReal q := by
          gcongr; exact hq i
      _ = ENNReal.ofReal (1 + (Real.exp (pH * ℓ * t) - 1) * q) := by
        rw [← ENNReal.ofReal_mul he, ENNReal.ofReal_add zero_le_one (mul_nonneg he hq0),
          ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmargin
  have hexp := colored_block_exponential_sum_bound localSigma hSigma I hℓ color hpH
    (hblock I) X hlocal hmar
  have hsum : ∀ ω, ∑ i ∈ I, X i ω = (((Finset.range n).filter (fun i => ω ∈ B i)).card : ℝ) := by
    intro ω
    simp only [X, Set.indicator_apply]
    rw [Finset.sum_boole]
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, X i ω)) with hf
  have hfm : AEMeasurable f μ := by
    have : Measurable fun ω => ∑ i ∈ I, X i ω :=
      Finset.measurable_sum _ fun i hi => (hlocal i hi).mono (hSigma i) le_rfl
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (this.const_mul t))).aemeasurable
  set ε := ENNReal.ofReal (Real.exp (t * (δ * n))) with hε
  have hsub : {ω | δ * n < (((Finset.range n).filter (fun i => ω ∈ B i)).card : ℝ)} ⊆
      {ω | ε ≤ f ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, hε, hf, hsum] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht))
  have hmk := mul_meas_ge_le_lintegral₀ hfm ε
  have hεpos : ε ≠ 0 := by rw [hε]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : μ {ω | ε ≤ f ω} ≤ (∫⁻ ω, f ω ∂μ) / ε := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hεpos) (Or.inl hεtop), mul_comm]; exact hmk
  refine (measure_mono hsub).trans (hle.trans ?_)
  have hIcard : I.card = n := Finset.card_range n
  rw [hIcard] at hexp
  calc (∫⁻ ω, f ω ∂μ) / ε ≤ ENNReal.ofReal (Real.exp (κ * n)) / ε := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(t * δ - κ) * n)) := by
      rw [hε, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2; ring

open Classical in
/-- **Lemma 2.3 for rare annular events on a 64-adic chain**: for every annulus shape and every
rate `B₀` there is a level probability `q₀ > 0` such that events of the field on
`ann(x, inner ρ_k, outer ρ_k)` of probability `≤ q₀` cover the bad levels at more than `n/128` of
the first `n` levels with probability `≤ e^{-B₀ n}`. -/
theorem dense_count_of_annular_cover (hd : 1 ≤ d) {inner outer : ℝ} (hin : 0 < inner)
    (hio : inner < outer) (B₀ : ℝ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → HigherDimLQGMetric.DistRd d), HigherDimLQGMetric.IsWholeSpaceLGF h P →
      ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ), (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
      ∀ (W : ℕ → Set (Space d)),
        (∀ k, W k ⊆ HigherDimLQGMetric.ann x (inner * ρ k) (outer * ρ k)) →
      ∀ (E : ℕ → Set Ω), (∀ k, MeasurableSet[restrictionSigma h (W k)] (E k)) →
      (∀ k, P (E k) ≤ ENNReal.ofReal q₀) →
      ∀ (bad : ℕ → Ω → Prop), (∀ᵐ ω ∂P, ∀ k, bad k ω → ω ∈ E k) →
      ∀ n : ℕ, P {ω | (1 / 128 : ℝ) * n <
          (((Finset.range n).filter (fun k => bad k ω)).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-B₀ * n)) := by
  obtain ⟨κc, hκc, Lb, hblk⟩ := annular_residue_block hd hin hio (by norm_num : (1 : ℝ) < 2)
  set ℓ : ℕ := Lb + 1 with hℓdef
  have hℓ : 0 < ℓ := Nat.succ_pos _
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  set t : ℝ := 128 * (max B₀ 0 + 1) with ht
  have ht0 : 0 < t := by have := le_max_right B₀ 0; rw [ht]; positivity
  have hden : 0 < Real.exp (2 * ℓ * t) - 1 := by
    have h1 := Real.add_one_le_exp (2 * ℓ * t)
    have h2 : 0 < 2 * (ℓ : ℝ) * t := by positivity
    linarith
  have hnum : 0 < Real.exp (2 * ℓ * 1) - 1 := by
    have h1 := Real.add_one_le_exp (2 * ℓ * 1)
    have h2 : 0 < 2 * (ℓ : ℝ) * 1 := by positivity
    linarith
  set q₀ : ℝ := (Real.exp (2 * ℓ * 1) - 1) / (Real.exp (2 * ℓ * t) - 1) with hq₀
  have hq₀pos : 0 < q₀ := div_pos hnum hden
  refine ⟨q₀, hq₀pos, ?_⟩
  intro Ω _ P _ h hh x ρ jtop hρ W hW E hE hPE bad hbad n
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  let color : ℕ → Fin ℓ := fun i => ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
  have hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (G : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[restrictionSigma h (W i)] (G i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), G i ω ∂P) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (G i ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    intro I c G hG
    have hfeq : I.filter (fun i => color i = c) = I.filter (fun i => i % ℓ = (c : ℕ)) :=
      Finset.filter_congr (fun i _ => by simp [color, Fin.ext_iff])
    rw [hfeq] at hG ⊢
    exact hblk P h hh x (fun _ => x) ρ hρpos ℓ hℓ
      (fun c i => chain64_sep hρ (Nat.le_succ Lb) c i)
      (fun i => by rw [sub_self, norm_zero]; exact mul_nonneg hκc.le (hρpos i).le) W hW I c G hG
  have hmargin : 1 + (Real.exp (2 * ℓ * t) - 1) * q₀ ≤ Real.exp (2 * ℓ * 1) := by
    have : (Real.exp (2 * ℓ * t) - 1) * q₀ = Real.exp (2 * ℓ * 1) - 1 := by
      rw [hq₀]; field_simp
    linarith
  have hcount := colored_count_tail_range (μ := P) (fun k => restrictionSigma h (W k))
    (fun k => restrictionSigma_le_ambient hh.measurable (W k)) hℓ color
    (by norm_num : (0 : ℝ) < 2) hblock E hE ht0.le hq₀pos.le hPE hmargin (1 / 128) n
  set N : Set Ω := {ω | ¬ ∀ k, bad k ω → ω ∈ E k} with hNdef
  have hN : P N = 0 := ae_iff.mp hbad
  refine (measure_mono (t := {ω | (1 / 128 : ℝ) * n <
      (((Finset.range n).filter (fun i => ω ∈ E i)).card : ℝ)} ∪ N) ?_).trans ?_
  · intro ω hω
    by_cases hg : ∀ k, bad k ω → ω ∈ E k
    · left
      simp only [mem_ofPred_eq] at hω ⊢
      refine lt_of_lt_of_le hω (Nat.cast_le.mpr (Finset.card_le_card fun k hk => ?_))
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hg k hk.2⟩
    · right
      exact hg
  · refine (measure_union_le _ _).trans ?_
    rw [hN, add_zero]
    refine hcount.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h1 : B₀ ≤ t * (1 / 128) - 1 := by rw [ht]; have := le_max_left B₀ 0; linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- **SV-15.15's data on 64-adic chains with annular buffers, with an annular cover of the unit
comparison failures** (cell `γ ρ_{k+1}/4`). For every level probability `q` a comparison constant
`Ku`; the rest as in `AnnularChainDataInput`. Constants in order: the unit
comparison constant `Ku`; for every colour count `ℓ`, the Gaussian exponent `κV`; for every
contraction exponent `a`, the core excess `ε` and the core moments `M₁, Mt`; for every cap
`Lcap` and margin `ρm`, the initial moment `Cinit`; then per chain the local objects. -/
def AnnularCoverDataInput (γ inner outer : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) {S : Type*} [MeasurableSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ Ku : ℝ, 0 < Ku ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∃ κV : ℝ, ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ Lcap ρm : ℝ, 0 < ρm → ∃ Cinit : ℝ≥0∞, Cinit < ∞ ∧
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (ξ : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S)
      (Yret : ℕ → Ω → ℝ≥0∞) (R : ℕ → Ω → ℝ) (A₀ : Ω → ℝ) (v : ℕ → Ω → ℝ)
      (E : ℕ → Set Ω) (W' : ℕ → Set (Space d)),
      -- buffers: the metric buffer inside the constraint (the centre has clearance, so every
      -- annulus of the chain lies in the constraint), the σ-field buffer annular
      (∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr) ∧
      (∀ k, annulusBox x (ρ (k + 1)) (ρ k) ⊆ U k) ∧
      (∀ k, W k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
        ((2 * (Real.sqrt d + 1)) * ρ k)) ∧
      -- §12: the local Borel rule
      (∀ k, Measurable[restrictionSigma h (W k)] (F k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k),
        ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k),
          ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) *
            localRho (A ω) (U k) y z) ∧
      -- §10 / (13.1): retained cores and their moments
      (∀ k, 0 < c k) ∧ (∀ k, AEMeasurable (Yret k) P) ∧
      (∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂P ≤ M₁) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt) ∧
      -- §2: Gaussian ratios of the centre units, annular
      (∀ k, Measurable (R k)) ∧ (∀ k ω, 0 < R k ω) ∧
      (∀ k, Measurable[restrictionSigma h (W k)]
        (fun ω => Real.log (R (k + 1) ω) + Real.log 2)) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * 3 *
          max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂P ≤
        ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ) * κV))) ∧
      -- the centre units and the initial envelope
      (∀ k ω, 0 ≤ v k ω) ∧ (∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω) ∧
      (∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω) ∧
      Measurable A₀ ∧ (∀ ω, 0 ≤ A₀ ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂P ≤ Cinit) ∧
      (∀ ω, Lcap * s Rr 0 ω ≤ v 0 ω * A₀ ω) ∧
      -- §2: centre units below `Ku` site units (cell `γ ρ_{k+1}/4`) off an annular event of
      -- probability at most `q`
      (∀ k, W' k ⊆ HigherDimLQGMetric.ann x (inner * ρ k) (outer * ρ k)) ∧
      (∀ k, MeasurableSet[restrictionSigma h (W' k)] (E k)) ∧
      (∀ k, P (E k) ≤ ENNReal.ofReal q) ∧
      (∀ᵐ ω ∂P, ∀ k, (¬ ∀ z : Space d, cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
          v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω) → ω ∈ E k)

open Classical in
/-- **Lemma 13.14 per 64-adic chain, with site units, from annular data.** Lemma 2.3's block
inequality is proved here from `annular_residue_block`; the cap `b` is fixed by the uniform core
moments; good chain levels and good unit levels are combined, and the two failure counts add. -/
theorem perChainSpanG_of_coverData {γ inner outer : ℝ} (hin : 0 < inner) (hio : inner < outer)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hd : 1 ≤ d) (h : Ω → HigherDimLQGMetric.DistRd d)
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (A : Ω → ExtMetric (Space d)) (hval : ∀ᵐ ω ∂P, Continuous (A ω).val)
    (s : ℝ → Space d → Ω → ℝ)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (hdata : AnnularCoverDataInput γ inner outer P h A s ev) :
    ∃ AH₀ : ℝ, 0 ≤ AH₀ ∧ ∀ AH : ℝ, AH₀ ≤ AH → PerChainSpanInputG γ P A s AH := by
  obtain ⟨q₀, hq₀, hcnt⟩ := dense_count_of_annular_cover hd hin hio (2 * d * Real.log 64 + 1)
  obtain ⟨Ku, hKu, hdata⟩ := hdata q₀ hq₀
  have hinner : (0 : ℝ) < 1 / 128 := by norm_num
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have houter : (1 / 128 : ℝ) < 2 * (Real.sqrt d + 1) := by linarith
  obtain ⟨κc, hκc, Lb, hblk⟩ := annular_residue_block hd hinner houter
    (by norm_num : (1 : ℝ) < 2)
  set ℓ : ℕ := Lb + 1 with hℓdef
  have hℓ : 0 < ℓ := Nat.succ_pos _
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  set B₀ : ℝ := 2 * d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set a : ℝ := max 1 (128 * (B₀ + (κV + 1) / 3)) with ha_def
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrate : B₀ ≤ a * (1 / 128) - (κV + 1) / 3 := by
    have := le_max_right 1 (128 * (B₀ + (κV + 1) / 3))
    rw [← ha_def] at this
    linarith
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  obtain ⟨b₀, hb₀, hcap⟩ := exists_uniform_log_core_cap (t := 2 * (ℓ : ℝ) * 3)
    (K := 2 * (ℓ : ℝ)) (by positivity) (by positivity) hMt
  have hexp1 : 1 ≤ Real.exp (b₀ + a) := Real.one_le_exp (by linarith)
  refine ⟨Ku * (Real.exp (b₀ + a) - 1), mul_nonneg hKu.le (by linarith), fun AH hAH => ?_⟩
  have hAHKu : Real.exp (b₀ + a) - 1 ≤ AH / Ku := by
    rw [le_div_iff₀ hKu]; linarith [mul_comm Ku (Real.exp (b₀ + a) - 1)]
  have h1AH : 0 < 1 + AH / Ku := by linarith
  set b : ℝ := Real.log (1 + AH / Ku) - a with hb_def
  have hbb₀ : b₀ ≤ b := by
    have : b₀ + a ≤ Real.log (1 + AH / Ku) := by
      rw [Real.le_log_iff_exp_le h1AH]; linarith
    linarith
  have hb : 0 ≤ b := hb₀.trans hbb₀
  have hAHeq : AH = Ku * (Real.exp (b + a) - 1) := by
    rw [hb_def, sub_add_cancel, Real.exp_log h1AH]
    field_simp
    ring
  have hbcap : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((2 : ℝ) * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b) 0)) ∂P ≤
          ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ))) := by
    intro Z hZ hZ0 hZM
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by positivity))))
      (hcap P Z hZ hZ0 hZM)
  intro Lcap ρm hρm
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata Lcap ρm hρm
  have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
  set Cg : ℝ := (Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg + 1, B₀, by positivity, le_rfl, fun Rr hRr x ρ jtop hρ hmarg hlow hcl n => ?_⟩
  obtain ⟨ξ, avg, c, U, W, F, Yret, R, A₀, v, E, W', hUK, hKU, hWann, hF, hloc, hc, hYretm, hdom,
    hret1, hretM, hR, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop, hW'ann, hEm, hPE, hcover⟩ :=
    hdata Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hunit : ∀ n : ℕ, P {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
      cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
        v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ)} ≤
      ENNReal.ofReal (1 * Real.exp (-(2 * d * Real.log 64 + 1) * n)) := by
    intro n
    rw [one_mul]
    convert hcnt P h hh x ρ jtop hρ W' hW'ann E hEm hPE _ hcover n
  -- with clearance, every annulus of the chain lies in the constraint
  have hKeq : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr =
      annulusBox x (ρ (k + 1)) (ρ k) := by
    intro k
    refine inter_eq_left.mpr fun y hy => ?_
    by_contra hyK
    have h1 := hcl y hyK
    have h2 := dist_le_of_mem_cbox (hρpos k).le hy.1
    have h3 : ρ k ≤ ρ 0 := by
      rw [hρ k, hρ 0]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))
        (by norm_num)
    rw [dist_comm] at h2
    have hs := Real.sqrt_nonneg (d : ℝ)
    have h4 : Real.sqrt d * ρ k ≤ Real.sqrt d * ρ 0 := mul_le_mul_of_nonneg_left h3 hs
    have h5 := hρpos 0
    linarith
  have hKU' : ∀ k, annulusBox x (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space d) Rr ⊆ U k :=
    fun k => inter_subset_left.trans (hKU k)
  have hρanti : ∀ k, ρ (k + 1) ≤ ρ k := fun k => by
    rw [hρ, hρ]
    gcongr
    · norm_num
    · push_cast; linarith
  -- Lemma 2.3 on the annular σ-field buffers, colours `k mod ℓ`
  let color : ℕ → Fin ℓ := fun i => ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
  have hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (G : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[restrictionSigma h (W i)] (G i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), G i ω ∂P) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (G i ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    intro I c G hG
    have hfeq : I.filter (fun i => color i = c) = I.filter (fun i => i % ℓ = (c : ℕ)) :=
      Finset.filter_congr (fun i _ => by simp [color, Fin.ext_iff])
    rw [hfeq] at hG ⊢
    exact hblk P h hh x (fun _ => x) ρ hρpos ℓ hℓ
      (fun c i => chain64_sep hρ (Nat.le_succ Lb) c i)
      (fun i => by rw [sub_self, norm_zero]; exact mul_nonneg hκc.le (hρpos i).le) W hWann I c G hG
  have hchain := constrained_lemma_13_14_chain_of_cap (p := 2) (a := a) (δ := 1 / 128)
    (κV := κV) (Mt := Mt) (b := b) (Cinit := Cinit) (fun k => restrictionSigma h (W k))
    (fun k => restrictionSigma_le_ambient hh.measurable (W k)) hℓ color (by norm_num) ha hblock
    ev hev A hval ξ ε hε hqa avg c hc x ρ hρanti (cappedConstraint (0 : Space d) Rr)
    (isCompact_cappedConstraint Rr).isClosed U hUK hKU' F hF (fun k => by rw [hKeq k]; exact hloc k)
    Yret hYretm (fun k => by rw [hKeq k]; exact hdom k)
    ⟨M₁, hM₁, hret1⟩ hretM hb hbcap R hR hR0 hVlocal hgauss A₀ hA₀ hA₀0 hinit v hv0 hvu hvR n
  -- the failure counts add
  set S1 : Set Ω := {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter
      (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
        ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
        visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
          v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} with hS1
  set S2 : Set Ω := {ω | (1 / 128 : ℝ) * n < (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
      cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
        v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ)} with hS2
  have he : 0 ≤ Real.exp (b + a) - 1 := by
    have := Real.add_one_le_exp (b + a); linarith
  refine le_trans (measure_mono (t := S1 ∪ S2) ?_) ?_
  · intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hcard : (((Finset.range n).filter (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
            ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (Lcap * s Rr 0 ω) Q L →
            ∀ z : Space d, cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
              visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
                AH * s (ρ (k + 1) / 4) z ω)).card : ℝ) ≤
        (((Finset.range n).filter (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ) +
        (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
          cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ) := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      obtain ⟨hkn, hk⟩ := hk
      by_cases hcg : ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1)
      · by_cases hug : ∀ z : Space d, cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω
        · exfalso
          apply hk
          intro Q L hadm z hz
          have h1 := hcg Q L (hadm.mono_top (htop ω))
          have h2 := hug z hz
          rw [hAHeq]
          calc _ ≤ v (k + 1) ω * (Real.exp (b + a) - 1) := h1
            _ ≤ Ku * s (ρ (k + 1) / 4) z ω * (Real.exp (b + a) - 1) :=
                mul_le_mul_of_nonneg_right h2 he
            _ = _ := by ring
        · exact Or.inr ⟨hkn, hug⟩
      · exact Or.inl ⟨hkn, hcg⟩
    rcases lt_or_ge ((1 / 128 : ℝ) * n) (((Finset.range n).filter
        (fun k => ¬ ∀ (Q : ℝ → Space d) (L : ℝ),
          ChainAdmissible (A ω) (cappedConstraint (0 : Space d) Rr) x ρ (v 0 ω * A₀ ω) Q L →
          visitSpan Q L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ) with h1 | h1
    · exact Or.inl h1
    rcases lt_or_ge ((1 / 128 : ℝ) * n) (((Finset.range n).filter (fun k => ¬ ∀ z : Space d,
        cubicalRadius (z - x) < γ * (ρ (k + 1) / 4) →
          v (k + 1) ω ≤ Ku * s (ρ (k + 1) / 4) z ω)).card : ℝ) with h2 | h2
    · exact Or.inr h2
    exfalso
    linarith
  · calc P (S1 ∪ S2) ≤ P S1 + P S2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Cg * Real.exp (-B₀ * n)) +
          ENNReal.ofReal (1 * Real.exp (-B₀ * n)) := by
          refine add_le_add (hchain.trans ?_) (hunit n)
          rw [hCg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hCfin]
          have hle : -(a * (1 / 128) - (κV + 1) / 3) * (n : ℝ) ≤ -B₀ * n := by
            have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
            linarith
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle))
            bot_le
      _ = ENNReal.ofReal ((Cg + 1) * Real.exp (-B₀ * n)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from annular data with an
annular cover of the unit comparison failures** (cell `9/16 · ρ_{k+1}/4`, cover annulus
`ann(x, ρ_k/16384, 2(√d+1)ρ_k)`), on the
pinned LGF law (whose coordinate field is a whole-space LGF). -/
theorem i11_cappedSpanEnvelope_of_coverData {p : Assembly.Parameters}
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {c : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ c r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : AnnularCoverDataInput (9 / 16) (1 / 16384) (2 * (Real.sqrt p.d + 1))
      (Interfaces.i11Law p) id (Interfaces.i11Metric D)
      (Interfaces.i11RawUnit p c) ev) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p c) AH := by
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  have hval : ∀ᵐ ω ∂(Interfaces.i11Law p), Continuous (Interfaces.i11Metric D ω).val :=
    (Interfaces.i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun _ hh => hh.1
  obtain ⟨AH₀, hAH₀0, hAH₀⟩ := perChainSpanG_of_coverData (by norm_num)
    (by have := Real.sqrt_nonneg (p.d : ℝ); linarith) (Interfaces.i11Law p) (by omega) id hh
    (Interfaces.i11Metric D) hval (Interfaces.i11RawUnit p c) ev hev hdata
  exact ⟨AH₀, fun AH hAH => s18CappedSpanEnvelope_of_perChainSpanG (by norm_num) (by norm_num)
    _ _ _ _ hval
    (hAH₀0.trans hAH) (fun r hr _ _ => mul_nonneg (hc0 r hr) (Real.exp_pos _).le) (hAH₀ AH hAH)⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.colored_count_tail_range
#print axioms PositiveQMetric.S15.dense_count_of_annular_cover
#print axioms PositiveQMetric.S15.perChainSpanG_of_coverData
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_coverData
