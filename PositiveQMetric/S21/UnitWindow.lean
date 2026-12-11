import PositiveQMetric.S21.UnitLevel

/-!
# SV-21.3: the unit-ratio window from decoupling across levels

The Gaussian unit-ratio window `S21UnitRatioWindow` from
* the per-level Gaussian supremum tail (`s21_unit_level_tail`, proved), and
* a decoupling input of S15's colored-block type for the level failure events
  (`S21UnitWindowDecoupling`): local σ-algebras indexed by the chain depth, a
  Hölder block inequality within each color, and measurability of the failure
  event at level `j` for the σ-algebra of its depth `s21Depth`;
by S15's colored exponential-sum bound and Markov's inequality
(`s21_colored_count_tail`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Count tail of locally measurable rare events with colored decoupling.** -/
theorem s21_colored_count_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›) {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {pH : ℝ} (hpH : 0 < pH)
    (hblock : ∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ pH ∂μ) ^ (1 / pH))
    (W : Finset ℤ) (idx : ℤ → ℕ) (hidx : Set.InjOn idx W) (B : ℤ → Set Ω)
    (hB : ∀ j ∈ W, MeasurableSet[localSigma (idx j)] (B j)) {q t κ : ℝ} (ht : 0 ≤ t)
    (hq0 : 0 ≤ q) (hq : ∀ j ∈ W, μ (B j) ≤ ENNReal.ofReal q)
    (hmargin : 1 + (Real.exp (pH * ℓ * t) - 1) * q ≤ Real.exp (pH * ℓ * κ)) (δ : ℝ) :
    μ {ω | δ * W.card < ({j ∈ (W : Set ℤ) | ω ∈ B j}.ncard : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(t * δ - κ) * W.card)) := by
  classical
  set I := W.image idx with hI
  let jOf : ℕ → ℤ := fun n => if h : ∃ j ∈ W, idx j = n then Classical.choose h else 0
  have hjOf : ∀ n ∈ I, jOf n ∈ W ∧ idx (jOf n) = n := by
    intro n hn
    have h : ∃ j ∈ W, idx j = n := by simpa [hI] using hn
    simp only [jOf, dif_pos h]
    exact Classical.choose_spec h
  have hjOf' : ∀ j ∈ W, jOf (idx j) = j := by
    intro j hj
    have h := hjOf (idx j) (Finset.mem_image_of_mem _ hj)
    exact hidx h.1 hj h.2
  let X : ℕ → Ω → ℝ := fun n => (B (jOf n)).indicator fun _ => (1 : ℝ)
  have hBm : ∀ n ∈ I, MeasurableSet[localSigma n] (B (jOf n)) := by
    intro n hn
    have h := hB _ (hjOf n hn).1
    rwa [(hjOf n hn).2] at h
  have hlocal : ∀ n ∈ I, Measurable[localSigma n] (X n) :=
    fun n hn => measurable_const.indicator (hBm n hn)
  have hBamb : ∀ n ∈ I, MeasurableSet (B (jOf n)) := fun n hn => hSigma n _ (hBm n hn)
  -- the margins
  have hmar : ∀ n ∈ I, ∫⁻ ω, ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * t * X n ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * κ)) := by
    intro n hn
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * t * X n ω)) =
        1 + (B (jOf n)).indicator (fun _ => ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1)) ω := by
      intro ω
      by_cases hω : ω ∈ B (jOf n)
      · simp only [X, Set.indicator_of_mem hω, mul_one]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (by have := Real.one_le_exp (by positivity : 0 ≤ pH * (ℓ : ℝ) * t); linarith)]
        congr 1; ring
      · simp only [X, Set.indicator_of_notMem hω, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
          add_zero]
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
      lintegral_indicator_const (hBamb n hn)]
    have hj := hq _ (hjOf n hn).1
    have he : 0 ≤ Real.exp (pH * ℓ * t) - 1 := by
      have := Real.one_le_exp (by positivity : 0 ≤ pH * (ℓ : ℝ) * t); linarith
    calc 1 + ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1) * μ (B (jOf n))
        ≤ 1 + ENNReal.ofReal (Real.exp (pH * ℓ * t) - 1) * ENNReal.ofReal q := by gcongr
      _ = ENNReal.ofReal (1 + (Real.exp (pH * ℓ * t) - 1) * q) := by
        rw [← ENNReal.ofReal_mul he, ENNReal.ofReal_add zero_le_one (mul_nonneg he hq0),
          ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmargin
  have hexp := S15.colored_block_exponential_sum_bound localSigma hSigma I hℓ color hpH
    (hblock I) X hlocal hmar
  -- the sum is the count
  have hsum : ∀ ω, ∑ n ∈ I, X n ω = ({j ∈ (W : Set ℤ) | ω ∈ B j}.ncard : ℝ) := by
    intro ω
    rw [hI, Finset.sum_image hidx]
    have h1 : ∑ j ∈ W, X (idx j) ω = ∑ j ∈ W, (if ω ∈ B j then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [X, hjOf' j hj, Set.indicator_apply]
    rw [h1, Finset.sum_boole]
    have h2 : {j ∈ (W : Set ℤ) | ω ∈ B j} = ↑(W.filter fun j => ω ∈ B j) := by
      ext j; simp
    rw [h2, Set.ncard_coe_finset]
  have hIcard : I.card = W.card := Finset.card_image_of_injOn hidx
  -- Markov
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * ∑ n ∈ I, X n ω)) with hf
  have hfm : AEMeasurable f μ := by
    have : Measurable fun ω => ∑ n ∈ I, X n ω :=
      Finset.measurable_sum _ fun n hn => (hlocal n hn).mono (hSigma n) le_rfl
    exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (this.const_mul t))).aemeasurable
  set ε := ENNReal.ofReal (Real.exp (t * (δ * W.card))) with hε
  have hsub : {ω | δ * W.card < ({j ∈ (W : Set ℤ) | ω ∈ B j}.ncard : ℝ)} ⊆ {ω | ε ≤ f ω} := by
    intro ω hω
    simp only [mem_setOf_eq, hε, hf, hsum] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht))
  have hmk := mul_meas_ge_le_lintegral₀ hfm ε
  have hεpos : ε ≠ 0 := by rw [hε]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : μ {ω | ε ≤ f ω} ≤ (∫⁻ ω, f ω ∂μ) / ε := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hεpos) (Or.inl hεtop), mul_comm]; exact hmk
  refine (measure_mono hsub).trans (hle.trans ?_)
  rw [hIcard] at hexp
  calc (∫⁻ ω, f ω ∂μ) / ε ≤ ENNReal.ofReal (Real.exp (κ * W.card)) / ε := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(t * δ - κ) * W.card)) := by
      rw [hε, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2; ring

/-- The unit-ratio failure event at level `j` for the chain about `c`. -/
def s21UnitFail (p : Parameters) (Λ ρ R : ℝ) (c : Space p.d) (j : ℤ) : Set (Distribution p.d) :=
  {g | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
    s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
      Λ * s21Unit p ((64 : ℝ) ^ j) z g}

/-- **Decoupling of the unit-ratio failures across levels** (S15's colored-block
form): local σ-algebras indexed by the chain depth with the Hölder block inequality
within each color, the failure at level `j` a.s. equal to an event of the σ-algebra
of its depth `s21Depth (ρR/128) j` (no Borel measurability of the failure itself). -/
def S21UnitWindowDecoupling (p : Parameters) (Λ : ℝ) (ℓ : ℕ) (pH : ℝ) : Prop :=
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
          B =ᵐ[normLGFLaw p.d] s21UnitFail p Λ ρ R c j

/-- **The unit-ratio window from decoupling**: for `Λ` beyond an explicit threshold
(depending on `pH`, `ℓ` and the Gaussian constants), decoupling of the level
failures gives `S21UnitRatioWindow p Λ`. -/
theorem s21_unitRatioWindow_of_decoupling (p : Parameters) (hQ : 0 ≤ Q p) {ℓ : ℕ} {pH : ℝ}
    (hℓ : 0 < ℓ) (hpH : 0 < pH) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → S21UnitWindowDecoupling p Λ ℓ pH →
      S21UnitRatioWindow p Λ := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := s21_unit_level_tail p hQ
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set rate := 1 + 2 * (p.d : ℝ) * Real.log 64 with hrate
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hrate0 : 0 < rate := by have : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _; positivity
  set t := 64 * (rate + 1) with ht
  have ht0 : 0 < t := by positivity
  have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hpl : 0 < pH * (ℓ : ℝ) := mul_pos hpH hℓ'
  have he1 : 0 < Real.exp (pH * ℓ) - 1 := by
    have := Real.add_one_lt_exp hpl.ne'; linarith
  have he2 : 0 < Real.exp (pH * ℓ * t) - 1 := by
    have := Real.add_one_lt_exp (mul_pos hpl ht0).ne'
    have h0 : 0 < pH * (ℓ : ℝ) * t := mul_pos hpl ht0
    linarith
  set qs := (Real.exp (pH * ℓ) - 1) / (Real.exp (pH * ℓ * t) - 1) with hqs
  have hqs0 : 0 < qs := div_pos he1 he2
  set A₀ := Real.sqrt (max (Real.log (C₀ / qs)) 0 / c₀) with hA₀
  set Λ₀ := Real.exp (p.ξ.1 * Q p * Real.log 256 + 2 * p.ξ.1 * A₀) with hΛ₀
  refine ⟨Λ₀, Real.exp_pos _, fun Λ hΛ hdec => ?_⟩
  have hΛpos : 0 < Λ := lt_of_lt_of_le (Real.exp_pos _) hΛ
  have hlogΛ : p.ξ.1 * Q p * Real.log 256 + 2 * p.ξ.1 * A₀ ≤ Real.log Λ := by
    have := Real.log_le_log (Real.exp_pos _) hΛ
    rwa [Real.log_exp] at this
  have hA₀0 : 0 ≤ A₀ := Real.sqrt_nonneg _
  set A := (Real.log Λ - p.ξ.1 * Q p * Real.log 256) / (2 * p.ξ.1) with hA
  have hAA₀ : A₀ ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]; linarith
  have hq : C₀ * Real.exp (-c₀ * A ^ 2) ≤ qs := by
    have hsq : A₀ ^ 2 = max (Real.log (C₀ / qs)) 0 / c₀ :=
      Real.sq_sqrt (div_nonneg (le_max_right _ _) hc₀.le)
    have hA2 : A₀ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hA₀0 hAA₀ 2
    have hmax : max (Real.log (C₀ / qs)) 0 = c₀ * A₀ ^ 2 := by
      rw [hsq]; field_simp
    have h1 : Real.log (C₀ / qs) ≤ c₀ * A ^ 2 :=
      (le_max_left _ _).trans (hmax.le.trans (mul_le_mul_of_nonneg_left hA2 hc₀.le))
    have h2 : Real.exp (-c₀ * A ^ 2) ≤ qs / C₀ := by
      rw [← Real.exp_log (div_pos hqs0 hC₀), Real.log_div hqs0.ne' hC₀.ne']
      apply Real.exp_le_exp.mpr
      rw [Real.log_div hC₀.ne' hqs0.ne'] at h1
      linarith
    calc C₀ * Real.exp (-c₀ * A ^ 2) ≤ C₀ * (qs / C₀) := mul_le_mul_of_nonneg_left h2 hC₀.le
      _ = qs := by field_simp
  have hlog256 : p.ξ.1 * Q p * Real.log 256 ≤ Real.log Λ := by nlinarith
  intro ρ hρ
  set η₀ := min (1 / 64) (ρ / 512) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  set W₀ := Real.logb 64 η₀⁻¹ + 1 with hW₀
  refine ⟨Real.exp (rate * W₀) + 1, by positivity, fun R hR η hη0 hη1 c hc => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R with hWdef
  by_cases hsmall : η₀ ≤ η
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hWle : (W.ncard : ℝ) ≤ W₀ := by
      have h1 := s21_scaleWin_ncard_le hη0 (by linarith) hR
      have h2 : Real.logb 64 η⁻¹ ≤ Real.logb 64 η₀⁻¹ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          ((inv_le_inv₀ hη0 hη₀pos).mpr hsmall)
      rw [hW₀]; linarith
    have h1 : 1 ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (1 : ℝ) ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := h1
      _ ≤ (Real.exp (rate * W₀) + 1) * Real.exp (-rate * W.ncard) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
  push_neg at hsmall
  have hηρ : η < ρ / 512 := hsmall.trans_le (min_le_right _ _)
  obtain ⟨localSigma, color, hS, hblock, hmeas⟩ := hdec ρ hρ R hR c hc
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set Wf := hWfin.toFinset with hWf
  have hdepth : ∀ j ∈ W, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 := by
    intro j hj
    have hup : (64 : ℝ) ^ j ≤ η * R := hj.2
    have : η * R ≤ ρ / 512 * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
    linarith
  have hinj : Set.InjOn (s21Depth (ρ * R / 128)) (Wf : Set ℤ) := by
    rw [hWf, Set.Finite.coe_toFinset]
    exact s21Depth_injOn (by positivity) W hdepth
  classical
  let Bv : ℤ → Set (Distribution p.d) := fun j =>
    if h : 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 then Classical.choose (hmeas j h)
    else s21UnitFail p Λ ρ R c j
  have hBv : ∀ j ∈ W, MeasurableSet[localSigma (s21Depth (ρ * R / 128) j)] (Bv j) ∧
      Bv j =ᵐ[normLGFLaw p.d] s21UnitFail p Λ ρ R c j := by
    intro j hj
    have h := hdepth j hj
    simp only [Bv, dif_pos h]
    exact Classical.choose_spec (hmeas j h)
  have hB : ∀ j ∈ Wf, MeasurableSet[localSigma (s21Depth (ρ * R / 128) j)] (Bv j) := fun j hj =>
    (hBv j ((Set.Finite.mem_toFinset hWfin).mp hj)).1
  have hqj : ∀ j ∈ Wf, normLGFLaw p.d (Bv j) ≤ ENNReal.ofReal qs := by
    intro j hj
    have hjW := (Set.Finite.mem_toFinset hWfin).mp hj
    have h4 := s21Depth_spec (hdepth j hjW)
    have h256 := (s21Depth_radius_lt (hdepth j hjW)).le
    rw [measure_congr (hBv j hjW).2]
    refine ((measure_mono ?_).trans (htail j c _ Λ hΛpos h4 h256 hlog256)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro g hg
      simp only [s21UnitFail, mem_setOf_eq] at hg ⊢
      exact fun hall => hg fun z hz => hall z (hz.trans_le (by
        have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; linarith))
    exact hq
  have hmargin : 1 + (Real.exp (pH * ℓ * t) - 1) * qs ≤ Real.exp (pH * ℓ * 1) := by
    rw [hqs, mul_div_cancel₀ _ he2.ne', mul_one]; linarith
  have hct := s21_colored_count_tail localSigma hS hℓ color hpH hblock Wf
    (s21Depth (ρ * R / 128)) hinj Bv hB ht0.le hqs0.le hqj hmargin (1 / 64)
  have hcard : (Wf.card : ℝ) = (W.ncard : ℝ) := by
    rw [hWf, ← Set.ncard_eq_toFinset_card W hWfin]
  have hcoe : (Wf : Set ℤ) = W := by rw [hWf, Set.Finite.coe_toFinset]
  have hset : {g | ((W.ncard : ℕ) : ℝ) < 64 *
      ({j ∈ W | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
        s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
          Λ * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} =
      {g | 1 / 64 * (Wf.card : ℝ) < ({j ∈ (Wf : Set ℤ) | g ∈ s21UnitFail p Λ ρ R c j}.ncard : ℝ)} := by
    ext g
    simp only [mem_setOf_eq, hcoe, hcard, s21UnitFail]
    constructor <;> intro h <;> linarith
  have hver : {g | 1 / 64 * (Wf.card : ℝ) <
      ({j ∈ (Wf : Set ℤ) | g ∈ s21UnitFail p Λ ρ R c j}.ncard : ℝ)} =ᵐ[normLGFLaw p.d]
      {g | 1 / 64 * (Wf.card : ℝ) < ({j ∈ (Wf : Set ℤ) | g ∈ Bv j}.ncard : ℝ)} := by
    have hall : ∀ᵐ g ∂normLGFLaw p.d, ∀ j ∈ Wf, (g ∈ Bv j ↔ g ∈ s21UnitFail p Λ ρ R c j) :=
      (Filter.eventually_all_finset Wf).mpr fun j hj =>
        (hBv j ((Set.Finite.mem_toFinset hWfin).mp hj)).2.mem_iff
    refine Filter.eventuallyEq_set.mpr (hall.mono fun g hg => ?_)
    have heqs : {j ∈ (Wf : Set ℤ) | g ∈ s21UnitFail p Λ ρ R c j} = {j ∈ (Wf : Set ℤ) | g ∈ Bv j} := by
      ext j
      simp only [mem_setOf_eq, Finset.mem_coe]
      constructor
      · rintro ⟨hj, hf⟩; exact ⟨hj, (hg j hj).mpr hf⟩
      · rintro ⟨hj, hf⟩; exact ⟨hj, (hg j hj).mp hf⟩
    simp only [mem_setOf_eq, heqs]
  rw [hset, measure_congr hver]
  refine hct.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcard]
  have hrt : -(t * (1 / 64) - 1) = -rate := by rw [ht]; ring
  rw [hrt]
  have : 0 ≤ Real.exp (-rate * W.ncard) := (Real.exp_pos _).le
  nlinarith [Real.exp_pos (rate * W₀)]

/-- The threshold for `Λ` in `s21_unitRatioWindow_of_decoupling` (exponent `pH`,
`ℓ` colors). -/
def s21UnitLambda (p : Parameters) (ℓ : ℕ) (pH : ℝ) : ℝ :=
  if h : 0 ≤ Q p ∧ 0 < ℓ ∧ 0 < pH then
    Classical.choose (s21_unitRatioWindow_of_decoupling p h.1 h.2.1 h.2.2)
  else 1

theorem s21_unitRatioWindow_of_lambda (p : Parameters) (hQ : 0 ≤ Q p) {ℓ : ℕ} {pH Λ : ℝ}
    (hℓ : 0 < ℓ) (hpH : 0 < pH) (hΛ : s21UnitLambda p ℓ pH ≤ Λ)
    (hdec : S21UnitWindowDecoupling p Λ ℓ pH) : S21UnitRatioWindow p Λ := by
  have h : 0 ≤ Q p ∧ 0 < ℓ ∧ 0 < pH := ⟨hQ, hℓ, hpH⟩
  unfold s21UnitLambda at hΛ
  rw [dif_pos h] at hΛ
  exact (Classical.choose_spec (s21_unitRatioWindow_of_decoupling p h.1 h.2.1 h.2.2)).2 Λ hΛ hdec

end PositiveQMetric

#print axioms PositiveQMetric.s21_colored_count_tail
#print axioms PositiveQMetric.s21_unitRatioWindow_of_decoupling
#print axioms PositiveQMetric.s21_unitRatioWindow_of_lambda

namespace PositiveQMetric

open ProbabilityTheory

/-- **The colored block inequality under independence** (exponent `1`): if the local
σ-algebras are mutually independent, the block inequality of `S21UnitWindowDecoupling` /
S15 holds with equality for `pH = 1` (any coloring). So the decoupling inputs are weakenings of
independence across levels. -/
theorem s21_block_of_iIndep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›) (hind : iIndep localSigma μ)
    {ℓ : ℕ} (color : ℕ → Fin ℓ) :
    ∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) := by
  classical
  intro I cl F hF
  set s := I.filter (fun i => color i = cl)
  let G : ℕ → Ω → ℝ≥0∞ := fun i => if i ∈ s then F i else fun _ => 1
  have hGm : ∀ i, Measurable[localSigma i] (G i) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [G, if_pos hi]; exact hF i hi
    · simp only [G, if_neg hi]; exact measurable_const
  have hGind : iIndepFun G μ := by
    rw [iIndepFun_iff_iIndep (fun _ => inferInstance)]
    exact iIndep_of_iIndep_of_le hind fun i => (hGm i).comap_le
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun s G hGind
    (fun i => (hGm i).mono (hSigma i) le_rfl)
  have hl : (∫⁻ ω, ∏ i ∈ s, F i ω ∂μ) = ∫⁻ ω, ∏ i ∈ s, G i ω ∂μ := by
    congr 1; funext ω
    exact Finset.prod_congr rfl fun i hi => by simp only [G, if_pos hi]
  have hr : ∏ i ∈ s, ∫⁻ ω, G i ω ∂μ = ∏ i ∈ s, (∫⁻ ω, (F i ω) ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [G, if_pos hi, ENNReal.rpow_one, div_one]
  rw [hl, hprod, hr]

end PositiveQMetric

#print axioms PositiveQMetric.s21_block_of_iIndep

namespace PositiveQMetric

open ProbabilityTheory Assembly HigherDimLQGMetric

/-- **Decoupling from independence across levels** (one color, exponent `1`). -/
theorem s21_unitWindowDecoupling_of_iIndep (p : Parameters) (Λ : ℝ)
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, cubicalRadius (c - 0) ≤ 6 * R →
      ∃ localSigma : ℕ → MeasurableSpace (Distribution p.d),
        (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
        iIndep localSigma (normLGFLaw p.d) ∧
        ∀ j : ℤ, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 →
          ∃ B : Set (Distribution p.d), MeasurableSet[localSigma (s21Depth (ρ * R / 128) j)] B ∧
            B =ᵐ[normLGFLaw p.d] s21UnitFail p Λ ρ R c j) :
    S21UnitWindowDecoupling p Λ 1 1 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  intro ρ hρ R hR c hc
  obtain ⟨localSigma, hS, hind, hB⟩ := h ρ hρ R hR c hc
  exact ⟨localSigma, fun _ => 0, hS, s21_block_of_iIndep localSigma hS hind (fun _ => 0), hB⟩

/-- **The unit-ratio window from independence across levels.** -/
theorem s21_unitRatioWindow_of_iIndep (p : Parameters) (hQ : 0 ≤ Q p) {Λ : ℝ}
    (hΛ : s21UnitLambda p 1 1 ≤ Λ)
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, cubicalRadius (c - 0) ≤ 6 * R →
      ∃ localSigma : ℕ → MeasurableSpace (Distribution p.d),
        (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
        iIndep localSigma (normLGFLaw p.d) ∧
        ∀ j : ℤ, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 →
          ∃ B : Set (Distribution p.d), MeasurableSet[localSigma (s21Depth (ρ * R / 128) j)] B ∧
            B =ᵐ[normLGFLaw p.d] s21UnitFail p Λ ρ R c j) :
    S21UnitRatioWindow p Λ :=
  s21_unitRatioWindow_of_lambda p hQ one_pos one_pos hΛ (s21_unitWindowDecoupling_of_iIndep p Λ h)

end PositiveQMetric

#print axioms PositiveQMetric.s21_unitWindowDecoupling_of_iIndep
#print axioms PositiveQMetric.s21_unitRatioWindow_of_iIndep
