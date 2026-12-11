import PositiveQMetric.S21.T21R5
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.S13.StrongGeometry
import PositiveQMetric.S13.BoundedBalls
import PositiveQMetric.Interfaces.I09FieldDetermination
import PositiveQMetric.S11.NoiseKeepingSource
import PositiveQMetric.S18.MenuNumerics

/-!
# T21-R5a: the shell quantile and the core attachment of `T21R5Input`

Target: the §13 part of `T21R5InputW` (S21/T21R5.lean): Lemma 13.2's crossing quantile at the
centre `0` (`T21R5ShellCrossingAtZero`) and the local core attachment in each buffer
(`S18LocalCoreAttachmentInput … U_i (s21Unit p 1 0) (fun _ x => x ∈ V_i)`), for the canonical
rule.

* **Shell quantile: proved** for every strong rule (`t21r5a_shellZero_strong`), so for the
  canonical rule and every strong competitor. The proof is Markov's inequality on Lemma 13.2's first
  inverse moment (`S13.lemma13_2_base_moments` on `normLGFLaw` itself), plus the a.s. radial
  crossing bound (`S13.radialCross_le_dist` with `S13.ae_strong_geometry`).
* **Core attachment in the region form: false** for every Borel rule (so for every canonical and
  every strong rule) and every region `V` with a point that is not rational
  (`s18_localCoreAttachment_region_false`, `t21r5a_attachment_region_false`).
  * The local vertex sets `Vloc z m` of `S18LocalCoreAttachmentInput` do not depend on the
    accuracy `δ`, but the tail bound is uniform in `δ ∈ (0,1)`.
  * With the region contact class, the centre `z` itself is a contact. So for one fixed depth
    `m`, with probability at least `1 - ζ/2 - (tail at m)` for every `δ`, `z` is within `δ s` of
    the fixed finite set `⋃_{m' ≤ m} Vloc z m'`.
  * As `δ → 0` this forces `D(z, v) = 0` for one of finitely many rational `v ≠ z`, which is
    impossible (continuity from above for the measurable point evaluations).
  * Every band `V₁ ⊇ {β₁ ≤ ρ ≤ β₁'}` contains such a point. So `T21R5InputW` is uninhabited for
    every Borel canonical rule and every working-label field (`t21r5a_not_inputW`), and with it
    `T21R5Input` and `T21R5InputFiber`; `T21R5InputField` holds only vacuously
    (`t21r5a_inputField_vacuous`).
* The paper attaches only *eligible contacts* (points of the parent geodesic, text 4235–4242,
  4313–4318). The consumer `t21r5_transfer_fields_shell` uses exactly that class
  (`S21GoodContact`, reached from the region form only through `s21_attachment_of_region`). The
  argument here does not apply to it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-! ### Lemma 13.2's crossing quantile at the centre `0`, for every strong rule -/

/-- The unit `s₁(0)` is Borel in the field. -/
theorem t21r5a_measurable_s21Unit (p : Parameters) (R : ℝ) (z : Space p.d) :
    Measurable (s21Unit p R z) := by
  unfold s21Unit
  exact measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left R z)))

/-- **Lemma 13.2's crossing quantile at the centre `0`** (`T21R5ShellCrossingAtZero`) for every
strong rule, with the unit `s₁(0)`: for every failure `q > 0` and cubical shell `r₁ < r₂` about `0`
there is `β > 0` with `P(D({ρ ≤ r₁}, {ρ ≥ r₂}) < β s₁(0)) ≤ q`. -/
theorem t21r5a_shellZero_strong (p : Parameters) {E : Rule p} (hE : Strong p E) :
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun ω => (E ω).toExtMetric) (s21Unit p 1 0) := by
  intro q hq r₁ r₂ hr₁ hr
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have := (normLGFLaw_spec_holds p.d hd).1
  have hbase : IsNormalizedLGF id (normLGFLaw p.d) := (normLGFLaw_spec_holds p.d hd).2.1
  set μ := normLGFLaw p.d with hμ
  -- Lemma 13.2's first inverse moment of the shell crossing at the unit scale and the centre `0`
  obtain ⟨Cm, hCm, hmom⟩ := S13.lemma13_2_base_moments p E hE.2.1 hE.1 hE.2.2
    (S11.srcKernel p.d) hr₁ hr μ id hbase 1 one_pos
  have h1 := hmom ⟨1, one_pos⟩ 0
  simp only [id, mul_one, ENNReal.rpow_one] at h1
  set f : Distribution p.d → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (S13.crossingUnit p.ξ.1 (Q p) g ⟨1, one_pos⟩ 0) /
      S13.cross (E g).toExtMetric 0 r₁ r₂ with hf
  have hfm : Measurable f := by
    refine Measurable.div (ENNReal.measurable_ofReal.comp ?_)
      (S13.measurable_cross_rule p E hE.2.1.borel 0 r₁ r₂)
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left 1 0)))
  -- the unit is `s₁(0)`
  have hunit : ∀ g, S13.crossingUnit p.ξ.1 (Q p) g ⟨1, one_pos⟩ 0 = s21Unit p 1 0 g := by
    intro g
    simp [S13.crossingUnit, s21Unit]
  -- a.s. geometry of the strong rule
  have hcov : ∀ r : Scale, ∀ᵐ h ∂μ, ∀ x y : Space p.d,
      E h (r.1 • x, r.1 • y) = E (addConst (affineComp r.1 0 h) (Q p * Real.log r.1)) (x, y) :=
    fun r => (hE.2.2 μ id hbase.1.isLGFPlusCont r 0).mono fun h hh x y => by
      simpa using hh x y
  have hgeo := S13.ae_strong_geometry p E hE.2.1 hE.1 hcov
  have hlen := hE.2.1.length μ id hbase.1.isLGFPlusCont
  set β : ℝ := q / (Cm.toReal + 1) with hβ
  have hCm0 : 0 ≤ Cm.toReal := ENNReal.toReal_nonneg
  have hβ0 : 0 < β := div_pos hq (by linarith)
  refine ⟨β, hβ0, ?_⟩
  set N : Set (Distribution p.d) := {h | ¬ ((E (id h)).toExtMetric.IsLength ∧
    ∀ (P : ℝ → Space p.d) (a b : ℝ), (E h).toExtMetric.IsCurve P a b →
      (E h).toExtMetric.len P a b < ⊤ →
        Bornology.IsBounded (P '' Icc a b) ∧ ContinuousOn P (Icc a b))} with hN
  have hN0 : μ N = 0 := by
    rw [← ae_iff]
    filter_upwards [hgeo, hlen] with h hg hl
    exact ⟨hl, hg.1⟩
  have hsub : {ω | ∃ x y : Space p.d, cubicalRadius (x - 0) ≤ r₁ ∧
      r₂ ≤ cubicalRadius (y - 0) ∧
      (E ω).toExtMetric (x, y) < ENNReal.ofReal (β * s21Unit p 1 0 ω)} ⊆
      {g | ENNReal.ofReal β⁻¹ ≤ f g} ∪ N := by
    rintro g ⟨x, y, hx, hy, hxy⟩
    by_cases hg : g ∈ N
    · exact Or.inr hg
    · left
      simp only [hN, mem_ofPred_eq, not_not, id] at hg
      obtain ⟨hL, hcurve⟩ := hg
      have hcont : ∀ {P : ℝ → Space p.d}, (E g).toExtMetric.IsCurve P 0 1 →
          (E g).toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
        fun hP hl => (hcurve _ 0 1 hP hl).2
      have hrad := S13.radialCross_le_dist (E g) hL hcont
        (HigherDimLQGMetric.DGZ.continuous_linfDist (0 : Space p.d)) hr.le
        (x := x) (y := y) hx hy
      have hcross : S13.cross (E g).toExtMetric 0 r₁ r₂ ≤ (E g).toExtMetric (x, y) := by
        rw [S13.cross_eq_level_iInf _ _ hr₁ (hr₁.trans hr)]
        exact hrad
      have hs := s21Unit_pos p one_pos 0 g
      have hlt : S13.cross (E g).toExtMetric 0 r₁ r₂ ≤
          ENNReal.ofReal (β * s21Unit p 1 0 g) := (hcross.trans hxy.le)
      show ENNReal.ofReal β⁻¹ ≤ f g
      simp only [hf, hunit]
      calc ENNReal.ofReal β⁻¹ = ENNReal.ofReal (s21Unit p 1 0 g) /
            ENNReal.ofReal (β * s21Unit p 1 0 g) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            field_simp
        _ ≤ ENNReal.ofReal (s21Unit p 1 0 g) / S13.cross (E g).toExtMetric 0 r₁ r₂ :=
            ENNReal.div_le_div_left hlt _
  have hβinv : ENNReal.ofReal β⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc μ _ ≤ μ ({g | ENNReal.ofReal β⁻¹ ≤ f g} ∪ N) := measure_mono hsub
    _ ≤ μ {g | ENNReal.ofReal β⁻¹ ≤ f g} + μ N := measure_union_le _ _
    _ = μ {g | ENNReal.ofReal β⁻¹ ≤ f g} := by rw [hN0, add_zero]
    _ ≤ (∫⁻ g, f g ∂μ) / ENNReal.ofReal β⁻¹ :=
        meas_ge_le_lintegral_div hfm.aemeasurable hβinv ENNReal.ofReal_ne_top
    _ ≤ Cm / ENNReal.ofReal β⁻¹ := by gcongr
    _ = Cm * ENNReal.ofReal β := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hβ0), inv_inv]
    _ ≤ ENNReal.ofReal Cm.toReal * ENNReal.ofReal β := by
        rw [ENNReal.ofReal_toReal hCm.ne]
    _ = ENNReal.ofReal (Cm.toReal * β) := (ENNReal.ofReal_mul hCm0).symm
    _ ≤ ENNReal.ofReal q := by
        apply ENNReal.ofReal_le_ofReal
        rw [hβ, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-! ### The region form of the core attachment is false -/

/-- **The region form of `S18LocalCoreAttachmentInput` is false** as soon as the region `V`
contains a point `z` which is not a rational point and the point evaluations `ω ↦ A ω (z, q)` are
measurable: the local vertex sets do not depend on the accuracy `δ`, so the contact `z` itself
would have to be at `A`-distance `0` from one of finitely many rational points. -/
theorem s18_localCoreAttachment_region_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d)) (U V : Set (Space d))
    (s : Ω → ℝ) (hs0 : ∀ ω, 0 ≤ s ω) (hs : Measurable s) {z : Space d} (hzV : z ∈ V)
    (hzQ : ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ z)
    (hA : ∀ v : Fin d → ℚ, Measurable fun ω => A ω (z, HigherDimLFPP.ratPt v)) :
    ¬ S18LocalCoreAttachmentInput P A U s (fun _ x => x ∈ V) := by
  intro hin
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, -, -, hC, hc', hOcc, -, hatt, htail⟩ :=
    hin 1 one_pos
  -- exponential form of the superexponential tail
  let f : {δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} → ℕ → ℝ := fun δ m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att δ.1 z m'}).toReal
  obtain ⟨CA, hCA, hCAb⟩ := superexponential_tail_to_exponential f hC hc'
    (fun δ m => htail δ.1 δ.2 z m) 1 one_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, CA * Real.exp (-1 * (m : ℝ)) ≤ 1 / 8 := by
    refine ⟨⌈8 * CA⌉₊, ?_⟩
    have h1 := Real.add_one_le_exp (⌈8 * CA⌉₊ : ℝ)
    have h2 := Nat.le_ceil (8 * CA)
    have hexp := Real.exp_pos (⌈8 * CA⌉₊ : ℝ)
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
    linarith
  -- the finite set of vertices up to depth `m`
  set F : Finset (Fin d → ℚ) := (Finset.range (m + 1)).biUnion (fun m' => Vloc z m') with hF
  set δn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδn
  have hδpos : ∀ n, 0 < δn n := fun n => by simp only [hδn]; positivity
  have hδanti : Antitone δn := by
    intro n n' hnn'
    simp only [hδn]
    apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    linarith
  set Ev : (Fin d → ℚ) → ℕ → Set Ω := fun v n =>
    {ω | A ω (z, HigherDimLFPP.ratPt v) ≤ ENNReal.ofReal (δn n * s ω)} with hEv
  have hEmeas : ∀ v n, MeasurableSet (Ev v n) := fun v n =>
    measurableSet_le (hA v) (ENNReal.measurable_ofReal.comp (measurable_const.mul hs))
  have hEanti : ∀ v, Antitone (Ev v) := by
    intro v n n' hnn' ω hω
    have h' : A ω (z, HigherDimLFPP.ratPt v) ≤ ENNReal.ofReal (δn n' * s ω) := hω
    exact h'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hδanti hnn') (hs0 ω)))
  have hEinter : ∀ v, ⋂ n, Ev v n = ∅ := by
    intro v
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall'
    have hall : ∀ n, A ω (z, HigherDimLFPP.ratPt v) ≤ ENNReal.ofReal (δn n * s ω) := hall'
    have hne : A ω (z, HigherDimLFPP.ratPt v) ≠ 0 := by
      intro h0
      exact hzQ v ((A ω).eq_zero_iff _ _ |>.mp h0).symm
    have htop : A ω (z, HigherDimLFPP.ratPt v) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hall 0)
    have hpos : 0 < (A ω (z, HigherDimLFPP.ratPt v)).toReal :=
      ENNReal.toReal_pos hne htop
    obtain ⟨n, hn⟩ := exists_nat_gt (s ω / (A ω (z, HigherDimLFPP.ratPt v)).toReal)
    have hle := (ENNReal.le_ofReal_iff_toReal_le htop
      (mul_nonneg (hδpos n).le (hs0 ω))).mp (hall n)
    have : δn n * s ω < (A ω (z, HigherDimLFPP.ratPt v)).toReal := by
      simp only [hδn]
      rw [div_lt_iff₀ hpos] at hn
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlim : ∀ v, Tendsto (fun n => P (Ev v n)) atTop (𝓝 0) := by
    intro v
    have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hEmeas v n).nullMeasurableSet)
      (hEanti v) ⟨0, measure_ne_top P _⟩
    rwa [hEinter v, measure_empty] at this
  have hsum : Tendsto (fun n => ∑ v ∈ F, P (Ev v n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F (fun v _ => hlim v)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hsum).2 (ENNReal.ofReal (1 / 8))
    (ENNReal.ofReal_pos.mpr (by norm_num))).exists
  have hδ : δn n ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hδpos n, ?_⟩
    simp only [hδn]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hB : P {ω | ¬ ∃ m' ≤ m, ω ∈ Att (δn n) z m'} ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal ((hCAb ⟨δn n, hδ⟩ m).trans hm)
  -- every realization is in the failure sets or in one of the events `Ev v n`, `v ∈ F`
  have hcover : (univ : Set Ω) ⊆ (Occᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att (δn n) z m'}) ∪
      ⋃ v ∈ F, Ev v n := by
    intro ω _
    by_cases hO : ω ∈ Occ
    · by_cases hA' : ∃ m' ≤ m, ω ∈ Att (δn n) z m'
      · obtain ⟨m', hm', hAtt⟩ := hA'
        have hρ : cubicalRadius (z - z) ≤ c * δn n ^ a := by
          rw [sub_self]
          simp only [cubicalRadius]
          have : (fun i : Fin d => (0 : Space d) i) = 0 := by ext i; simp
          rw [this, norm_zero]
          exact mul_nonneg hc.le (Real.rpow_nonneg (hδpos n).le _)
        obtain ⟨v, hv, hx, hvU, hle⟩ := hatt (δn n) z m' ω hO hAtt z hzV hρ
        refine Or.inr (mem_iUnion₂.mpr ⟨v, ?_, ?_⟩)
        · rw [hF, Finset.mem_biUnion]
          exact ⟨m', Finset.mem_range.mpr (Nat.lt_succ_of_le hm'), hv⟩
        · exact ((A ω).le_internal U (⟨z, hx⟩, ⟨HigherDimLFPP.ratPt v, hvU⟩)).trans hle
      · exact Or.inl (Or.inr hA')
    · exact Or.inl (Or.inl hO)
  have hOcc' : P Occᶜ ≤ ENNReal.ofReal (1 / 2) := hOcc
  have hU : P (⋃ v ∈ F, Ev v n) ≤ ENNReal.ofReal (1 / 8) :=
    (measure_biUnion_finset_le F _).trans hn.le
  have htot : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 8) +
      ENNReal.ofReal (1 / 8) := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P ((Occᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att (δn n) z m'}) ∪ ⋃ v ∈ F, Ev v n) :=
          measure_mono hcover
      _ ≤ P (Occᶜ ∪ {ω | ¬ ∃ m' ≤ m, ω ∈ Att (δn n) z m'}) + P (⋃ v ∈ F, Ev v n) :=
          measure_union_le _ _
      _ ≤ (P Occᶜ + P {ω | ¬ ∃ m' ≤ m, ω ∈ Att (δn n) z m'}) + P (⋃ v ∈ F, Ev v n) := by
          gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
          gcongr
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at htot
  norm_num at htot

/-- Every closed cubical band `{β ≤ ρ ≤ β'}` (`0 ≤ β < β'`) contains a point which is not a
rational point. -/
theorem t21r5a_exists_band_irrational {d : ℕ} [NeZero d] {β β' : ℝ} (hβ : 0 ≤ β)
    (hββ' : β < β') :
    ∃ z : Space d, β ≤ cubicalRadius (z - 0) ∧ cubicalRadius (z - 0) ≤ β' ∧
      ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ z := by
  obtain ⟨t, ht, ht1, ht2⟩ := exists_irrational_btwn hββ'
  have ht0 : 0 ≤ t := hβ.trans ht1.le
  refine ⟨WithLp.toLp 2 (fun _ : Fin d => t), ?_, ?_, ?_⟩
  · have : cubicalRadius (WithLp.toLp 2 (fun _ : Fin d => t) - 0 : Space d) = t := by
      rw [sub_zero]
      simp only [cubicalRadius]
      have hfun : (fun i : Fin d => (WithLp.toLp 2 (fun _ : Fin d => t) : Space d) i) =
          fun _ => t := rfl
      rw [hfun, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [this]; exact ht1.le
  · have : cubicalRadius (WithLp.toLp 2 (fun _ : Fin d => t) - 0 : Space d) = t := by
      rw [sub_zero]
      simp only [cubicalRadius]
      have hfun : (fun i : Fin d => (WithLp.toLp 2 (fun _ : Fin d => t) : Space d) i) =
          fun _ => t := rfl
      rw [hfun, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [this]; exact ht2.le
  · intro v hv
    have h0 := congrArg (fun x : Space d => x 0) hv
    simp only [HigherDimLFPP.ratPt] at h0
    exact ht ⟨v 0, h0⟩

/-- **T21R5Input's attachment conjunct is false for every Borel rule**: for every region `V`
with a point that is not rational (every band of positive width), every buffer `U`, the region
form of the local core attachment fails for the actual unit `s₁(0)`. -/
theorem t21r5a_attachment_region_false (p : Parameters) {E : Rule p} (hE : BorelRule E)
    {U V : Set (Space p.d)} {z : Space p.d} (hzV : z ∈ V)
    (hzQ : ∀ v : Fin p.d → ℚ, HigherDimLFPP.ratPt v ≠ z) :
    ¬ S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (E ω).toExtMetric) U
      (s21Unit p 1 0) (fun _ x => x ∈ V) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have := (normLGFLaw_spec_holds p.d hd).1
  refine s18_localCoreAttachment_region_false (normLGFLaw p.d) _ U V (s21Unit p 1 0)
    (fun g => s21Unit_nonneg p 1 0 g) (t21r5a_measurable_s21Unit p 1 0) hzV hzQ ?_
  intro v
  exact (Interfaces.measurable_eval_of_measurable_epi E hE).comp
    (measurable_id.prodMk measurable_const)

/-- **`T21R5InputW` is uninhabited** for every Borel rule `Ecan` (in particular every canonical or
strong rule), every competitor, all constants and every working-label field: its band `V₁`
contains a point which is not rational, at which the region attachment fails. -/
theorem t21r5a_not_inputW {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop} (hE : BorelRule Ecan) :
    ¬ T21R5InputW p Ecan Dcomp C AH WL := by
  rintro ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', -, -, -,
    -, -, hV₁, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hatt₁, -, -⟩
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  obtain ⟨z, hz1, hz2, hzQ⟩ := t21r5a_exists_band_irrational (d := p.d)
    (by linarith : (0 : ℝ) ≤ β₁ * 1) (by linarith : β₁ * 1 < β₁' * 1)
  exact t21r5a_attachment_region_false p hE (hV₁ z hz1 hz2) hzQ hatt₁

/-- `T21R5Input` (T21-R5's named hypothesis) is uninhabited for every Borel canonical rule. -/
theorem t21r5a_not_input {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (hE : BorelRule Ecan) : ¬ T21R5Input p Ecan Dcomp C AH :=
  t21r5a_not_inputW hE

/-- The fibre form `T21R5InputFiber` is uninhabited as well. -/
theorem t21r5a_not_inputFiber {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (hE : BorelRule Ecan) : ¬ T21R5InputFiber p Ecan Dcomp C AH := by
  rintro ⟨a, b, -, -, hall⟩
  exact t21r5a_not_inputW hE (hall 1 one_pos)

/-- **`T21R5InputField` holds only vacuously**: it forces every template of I15 to have
probability zero, for every canonical strong normalized rule, strong competitor and optimal
constant. -/
theorem t21r5a_inputField_vacuous {p : Parameters} (h : Interfaces.T21R5InputField p)
    (Ecan : Rule p) (hcan : Canonical p Ecan) (hEs : Strong p Ecan) (hEn : Normalized Ecan)
    (Dcomp : Rule p) (hDs : Strong p Dcomp) (C : ℝ)
    (hopt : Interfaces.I15OptimalConstant p Ecan Dcomp C) (τ) :
    normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ) = 0 := by
  by_contra hne
  obtain ⟨AH, -, -, hin⟩ :=
    h Ecan hcan hEs hEn Dcomp hDs C hopt τ (pos_iff_ne_zero.mpr hne) 0
  exact t21r5a_not_input hcan.1 hin

end PositiveQMetric

#print axioms PositiveQMetric.t21r5a_measurable_s21Unit
#print axioms PositiveQMetric.t21r5a_shellZero_strong
#print axioms PositiveQMetric.s18_localCoreAttachment_region_false
#print axioms PositiveQMetric.t21r5a_exists_band_irrational
#print axioms PositiveQMetric.t21r5a_attachment_region_false
#print axioms PositiveQMetric.t21r5a_not_inputW
#print axioms PositiveQMetric.t21r5a_not_input
#print axioms PositiveQMetric.t21r5a_not_inputFiber
#print axioms PositiveQMetric.t21r5a_inputField_vacuous
