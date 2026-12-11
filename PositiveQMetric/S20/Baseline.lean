import PositiveQMetric.S20.Inputs
import PositiveQMetric.S11.CompactSeparation
import PositiveQMetric.S16.SignedProfile
import PositiveQMetric.Metric.Weighted
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Baseline gain, lower charges and a depth-independent span cap

SV-20.15, proof of Proposition 13.42, paper p. 92, text lines 4870–4877.

* A deterministic smooth baseline `a₀ ≤ w₀ ≤ 1`, equal to `a₀` on a fixed compact
  plateau, with compact carrier `G` of `w₀ - 1` inside a prescribed open annulus
  (`s20_exists_baseline_weight`, using the SV-16 smooth cutoff, R10).
* On a confined crossing of the plateau, the weighted length is exactly `a₀` times the
  original length (`s20_weightedLen_eq_const`), so its saving is at least `(1-a₀)`
  times the original crossing distance (`s20_baseline_gain`). No upper `D` bound is used.
* Positive quantiles of finitely many original crossing distances between disjoint
  compact faces (Lemma 12.4: each is positive for a separating lsc metric) and a finite
  quantile of the thin-shell envelope of Lemma 13.37 hold on one event of probability
  `> p` (`exists_baseline_and_local_quantiles`). The span cap is the cap of Lemma 13.37
  at ratio `c_sh < c_A`; absence of ratio-`c_A` activity implies its hypothesis, and the
  cap `A` precedes the discount depth, the tree and the threshold.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-! ### The literal smooth baseline -/

/-- The baseline weight: `w₀ = 1 - (1-a₀) χ` with a smooth cutoff `χ` equal to one on
the plateau, supported compactly in the prescribed open annulus. -/
theorem s20_exists_baseline_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {Kpl U : Set X} (hK : IsCompact Kpl) (hU : IsOpen U)
    (hKU : Kpl ⊆ U) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) :
    ∃ (w₀ : X → ℝ) (G : Set X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀ ∧
      IsCompact G ∧ G ⊆ U ∧ (∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1) ∧
      (∀ x ∈ Kpl, w₀ x = a₀) ∧ (∀ x ∉ G, w₀ x = 1) := by
  obtain ⟨χ, H, hχ, hχc, hχU, _hH, hKH, hχ1, hχb⟩ := s16_exists_smooth_cutoff_near_compact hK hU hKU
  refine ⟨fun x => 1 - (1 - a₀) * χ x, tsupport χ, contDiff_const.sub
    (contDiff_const.mul hχ), hχc, hχU, ?_, ?_, ?_⟩
  · intro x
    have hb := hχb x
    constructor <;> nlinarith
  · intro x hx
    simp only [hχ1 x (hKH hx)]
    ring
  · intro x hx
    simp only [image_eq_zero_of_notMem_tsupport hx]
    ring

/-- A weight equal to the constant `c ≥ 0` along the curve scales its length. -/
theorem s20_weightedLen_eq_const {X : Type*} (D : ExtMetric X) (w : X → ℝ) {P : ℝ → X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hw : ∀ t ∈ Icc a b, w (P t) = c) :
    D.weightedLen w P a b = ENNReal.ofReal c * D.len P a b := by
  apply le_antisymm
  · exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
      (w := w ∘ D.val) (P := D.pt ∘ P) (fun t ht => (hw t ht).le)
  · exact HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength
      (w := w ∘ D.val) (P := D.pt ∘ P) hab (fun t ht => (hw t ht).ge)

/-- The baseline gain on a confined plateau crossing: if the original endpoint
distance is at least `a`, the saving is at least `(1-a₀) a`. -/
theorem s20_baseline_gain {X : Type*} (D : ExtMetric X) (w₀ : X → ℝ) {Kpl : Set X}
    {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ ≤ 1) (ha : 0 ≤ a)
    (hw : ∀ x ∈ Kpl, w₀ x = a₀) {P : ℝ → X} (hP : MapsTo P (Icc (0 : ℝ) 1) Kpl)
    (hcross : ENNReal.ofReal a ≤ D (P 0, P 1)) (hfin : D.len P 0 1 < ∞) :
    D.weightedLen w₀ P 0 1 + ENNReal.ofReal ((1 - a₀) * a) ≤ D.len P 0 1 := by
  rw [s20_weightedLen_eq_const D w₀ zero_le_one ha₀ (fun t ht => hw _ (hP ht))]
  have hlen := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    (hcross.trans (D.le_len P zero_le_one))
  have hL : D.len P 0 1 = ENNReal.ofReal (D.len P 0 1).toReal :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  rw [hL, ← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_add (mul_nonneg ha₀ ENNReal.toReal_nonneg)
    (mul_nonneg (by linarith) ha)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- `InsertionGain`-shaped form of the baseline saving. -/
theorem s20_baseline_insertionGain {X : Type*} (D : ExtMetric X) (w₀ : X → ℝ)
    {Kpl Kin Kout : Set X} {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ ≤ 1) (ha : 0 ≤ a)
    (hw : ∀ x ∈ Kpl, w₀ x = a₀)
    (hdist : ∀ x ∈ Kin, ∀ y ∈ Kout, ENNReal.ofReal a ≤ D (x, y)) :
    ∀ P : ℝ → X, (MapsTo P (Icc (0 : ℝ) 1) Kpl ∧ P 0 ∈ Kin ∧ P 1 ∈ Kout) →
      D.len P 0 1 < ∞ →
      D.weightedLen w₀ P 0 1 + ENNReal.ofReal ((1 - a₀) * a) ≤ D.len P 0 1 :=
  fun P hP hfin => s20_baseline_gain D w₀ ha₀ ha₁ ha hw hP.1 (hdist _ hP.2.1 _ hP.2.2) hfin

/-! ### Quantiles -/

/-- A random variable which is positive almost surely has a positive lower quantile
with failure probability below any `δ > 0`. -/
theorem s20_exists_lower_quantile {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X ℙ) (hpos : ∀ᵐ ω ∂ℙ, 0 < X ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ℙ {ω | X ω ≤ ENNReal.ofReal a} < ENNReal.ofReal δ := by
  let S : ℕ → Set Ω := fun k => {ω | X ω ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have hanti : Antitone S := by
    intro j k hjk ω hω
    change X ω ≤ _ at hω ⊢
    refine hω.trans (ENNReal.ofReal_le_ofReal ?_)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hjk 1
  have hmeas : ∀ k, NullMeasurableSet (S k) ℙ := fun k =>
    nullMeasurableSet_le hX aemeasurable_const
  have hinter : ⋂ k, S k ⊆ {ω | X ω = 0} := by
    intro ω hω
    simp only [mem_iInter, S] at hω
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine (hω k).trans ?_
    rw [bot_eq_zero, zero_add, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
    exact hk.le
  have hnull : ℙ (⋂ k, S k) = 0 :=
    measure_mono_null hinter (by simpa using ae_iff.mp (hpos.mono fun ω h => h.ne'))
  have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- An almost surely finite random variable has a finite upper quantile with failure
probability below any `δ > 0`. -/
theorem s20_exists_upper_quantile {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {H : Ω → ℝ≥0∞} (hH : AEMeasurable H ℙ) (hfin : ∀ᵐ ω ∂ℙ, H ω < ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ℙ {ω | ENNReal.ofReal A < H ω} < ENNReal.ofReal δ := by
  let S : ℕ → Set Ω := fun k => {ω | ENNReal.ofReal (k : ℝ) < H ω}
  have hanti : Antitone S := by
    intro j k hjk ω hω
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hjk)) hω
  have hmeas : ∀ k, NullMeasurableSet (S k) ℙ := fun k =>
    nullMeasurableSet_lt aemeasurable_const hH
  have hinter : ⋂ k, S k ⊆ {ω | H ω = ∞} := by
    intro ω hω
    simp only [mem_iInter, S, mem_ofPred_eq] at hω
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_gt (H ω).toReal
    have := hω k
    rw [← ENNReal.ofReal_toReal hne] at this
    exact absurd (ENNReal.ofReal_lt_ofReal_iff'.mp this).1 (not_lt.mpr hk.le)
  have hnull : ℙ (⋂ k, S k) = 0 :=
    measure_mono_null hinter (by simpa using ae_iff.mp (hfin.mono fun ω h => h.ne))
  have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  exact ⟨k, by positivity, hk⟩

/-! ### The high-probability local event of SV-20.15 -/

/-- The data of SV-20.15 that hold on the local event, for one sample. `Kin i` and
`Kout i` are the two faces of the `i`-th untouched crossing (gap, inner and outer exit
strips, collector shell, and the baseline plateau). -/
structure S20LocalQuantiles {d : ℕ} {ι : Type*} (E D : ExtMetric (Space d))
    (Kin Kout : ι → Set (Space d)) (lower : ι → ℝ)
    (collector W shells ends : Set (Space d)) (c : ℝ) (A : ℝ) : Prop where
  /-- Positive original lower crossing bounds. -/
  crossing : ∀ i, ∀ x ∈ Kin i, ∀ y ∈ Kout i, ENNReal.ofReal (lower i) ≤ D (x, y)
  /-- The depth-independent collector span cap, uniform over thresholds `0<b≤1`. -/
  spanCap : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ collector) ∧
            ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal W (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal A

/-- SV-20.15: given `p < 1`, there are deterministic positive lower crossing bounds,
one finite span cap `A`, and a null-measurable event of probability `> p` on which all
hold. The baseline gain follows on this event from `s20_baseline_insertionGain` with
the plateau crossing bound. Inputs: positivity of compact crossings is proved
(Lemma 12.4, `LSCMetric.compact_set_distance_pos`); measurability of the crossing
distances (`CompactDistanceMeasurableInput`) and the span cap of Lemma 13.37
(`ThinShellSpanCapInput`, applied at the thin-shell ratio `c`) are named inputs. -/
theorem exists_baseline_and_local_quantiles {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (E : Ω → ExtMetric (Space d))
    (D : Ω → LSCMetric (Space d))
    (hmeas : CompactDistanceMeasurableInput ℙ (fun ω => (D ω).toExtMetric))
    {collector W shells ends : Set (Space d)} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hspan : ThinShellSpanCapInput ℙ E (fun ω => (D ω).toExtMetric) collector W shells ends c ε)
    {ι : Type*} [Fintype ι] (Kin Kout : ι → Set (Space d))
    (hKin : ∀ i, IsCompact (Kin i)) (hKout : ∀ i, IsCompact (Kout i))
    (hdisj : ∀ i, Disjoint (Kin i) (Kout i)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) :
    ∃ (lower : ι → ℝ) (A : ℝ) (ev : Set Ω), (∀ i, 0 < lower i) ∧ 0 ≤ A ∧
      NullMeasurableSet ev ℙ ∧ ENNReal.ofReal p < ℙ ev ∧
      ∀ ω ∈ ev, S20LocalQuantiles (E ω) (D ω).toExtMetric Kin Kout lower collector W
        shells ends c A := by
  classical
  obtain ⟨H, hHm, hHfin, hHcap⟩ := hspan
  -- split the failure allowance
  set n : ℕ := Fintype.card ι with hn
  set δ : ℝ := (1 - p) / ((n : ℝ) + 2) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  let X : ι → Ω → ℝ≥0∞ := fun i ω => ⨅ (x ∈ Kin i) (y ∈ Kout i), D ω (x, y)
  have hXpos : ∀ i ω, 0 < X i ω := fun i ω =>
    (D ω).compact_set_distance_pos (hKin i) (hKout i) (hdisj i)
  have hlow : ∀ i, ∃ a : ℝ, 0 < a ∧ ℙ {ω | X i ω ≤ ENNReal.ofReal a} < ENNReal.ofReal δ :=
    fun i => s20_exists_lower_quantile (hmeas _ _ (hKin i) (hKout i))
      (Eventually.of_forall (hXpos i)) hδpos
  choose a ha hafail using hlow
  obtain ⟨AH, hAH, hAHfail⟩ := s20_exists_upper_quantile hHm hHfin hδpos
  let A : ℝ := 1 / (1 - ε / (c + ε)) + AH / (c + ε)
  have hq : ε / (c + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hA : 0 ≤ A := add_nonneg (le_of_lt (one_div_pos.mpr (by linarith)))
    (div_nonneg hAH (by linarith))
  let bad : Set Ω := (⋃ i, {ω | X i ω ≤ ENNReal.ofReal (a i)}) ∪
    {ω | ENNReal.ofReal AH < H ω}
  let ev : Set Ω := badᶜ
  have hbadm : NullMeasurableSet bad ℙ :=
    (NullMeasurableSet.iUnion fun i => nullMeasurableSet_le (hmeas _ _ (hKin i) (hKout i))
      aemeasurable_const).union (nullMeasurableSet_lt aemeasurable_const hHm)
  have hbad : ℙ bad ≤ ENNReal.ofReal (((n : ℝ) + 1) * δ) := by
    calc ℙ bad ≤ ∑ i, ℙ {ω | X i ω ≤ ENNReal.ofReal (a i)} +
          ℙ {ω | ENNReal.ofReal AH < H ω} :=
          (measure_union_le _ _).trans (add_le_add (measure_iUnion_fintype_le _ _) le_rfl)
      _ ≤ ∑ _i : ι, ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add (Finset.sum_le_sum fun i _ => (hafail i).le) hAHfail.le
      _ = ENNReal.ofReal (((n : ℝ) + 1) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) hδpos.le]
          congr 1
          ring
  have hsmall : ((n : ℝ) + 1) * δ < 1 - p := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨a, A, ev, ha, hA, hbadm.compl, ?_, ?_⟩
  · have hle : ℙ ev = 1 - ℙ bad := by
      rw [measure_compl₀ hbadm (measure_ne_top _ _), measure_univ]
    rw [hle]
    have h1 : ℙ bad < ENNReal.ofReal (1 - p) := hbad.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hsmall)
    have hbad1 : ℙ bad ≤ 1 := prob_le_one
    have hbr : (ℙ bad).toReal < 1 - p := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h1
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rw [← ENNReal.ofReal_toReal (measure_ne_top ℙ bad), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · intro ω hω
    simp only [ev, bad, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or,
      not_exists, not_le, not_lt] at hω
    obtain ⟨hcross, hHω⟩ := hω
    refine ⟨fun i x hx y hy => ?_, ?_⟩
    · exact (hcross i).le.trans (iInf₂_le_of_le x hx (iInf₂_le_of_le y hy le_rfl))
    · intro P μ hP hfinμ hnull hdom b hb hno s t hs hst ht hPs hPt
      have h := hHcap ω P μ hP hfinμ hnull hdom b hb hno s t hs hst ht hPs hPt
      apply h.trans
      rw [ENNReal.ofReal_add (le_of_lt (one_div_pos.mpr (by linarith)))
        (div_nonneg hAH (by linarith)), ENNReal.ofReal_div_of_pos (show 0 < c + ε by linarith)]
      exact add_le_add le_rfl (ENNReal.div_le_div_right hHω _)

#print axioms s20_exists_baseline_weight
#print axioms s20_baseline_gain
#print axioms s20_baseline_insertionGain
#print axioms s20_exists_lower_quantile
#print axioms s20_exists_upper_quantile
#print axioms exists_baseline_and_local_quantiles

/-- SV-20.15 in full: the deterministic baseline (smooth, `a₀ ≤ w₀ ≤ 1`, plateau `a₀`
on `Kpl`, carrier `G ⋐ U`), the positive lower crossing bounds, the span cap `A`, and
the baseline gain `g = (1-a₀)·lower ipl > 0` on every confined plateau crossing, all on one
event of probability `> p`. Every constant precedes depth, tree and threshold. -/
theorem exists_baseline_gain_and_local_quantiles {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (E : Ω → ExtMetric (Space d))
    (D : Ω → LSCMetric (Space d))
    (hmeas : CompactDistanceMeasurableInput ℙ (fun ω => (D ω).toExtMetric))
    {collector W shells ends : Set (Space d)} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hspan : ThinShellSpanCapInput ℙ E (fun ω => (D ω).toExtMetric) collector W shells ends c ε)
    {ι : Type*} [Fintype ι] (Kin Kout : ι → Set (Space d))
    (hKin : ∀ i, IsCompact (Kin i)) (hKout : ∀ i, IsCompact (Kout i))
    (hdisj : ∀ i, Disjoint (Kin i) (Kout i)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1)
    {Kpl Uann : Set (Space d)} (hKpl : IsCompact Kpl) (hU : IsOpen Uann) (hKU : Kpl ⊆ Uann)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) (ipl : ι) :
    ∃ (w₀ : Space d → ℝ) (G : Set (Space d)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀ ∧
      IsCompact G ∧ G ⊆ Uann ∧ (∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1) ∧
      (∀ x ∈ Kpl, w₀ x = a₀) ∧ (∀ x ∉ G, w₀ x = 1) ∧
    ∃ (lower : ι → ℝ) (A : ℝ) (ev : Set Ω), (∀ i, 0 < lower i) ∧ 0 ≤ A ∧
      NullMeasurableSet ev ℙ ∧ ENNReal.ofReal p < ℙ ev ∧
      0 < (1 - a₀) * lower ipl ∧
      ∀ ω ∈ ev, S20LocalQuantiles (E ω) (D ω).toExtMetric Kin Kout lower collector W
        shells ends c A ∧
        ∀ P : ℝ → Space d, (MapsTo P (Icc (0 : ℝ) 1) Kpl ∧ P 0 ∈ Kin ipl ∧ P 1 ∈ Kout ipl) →
          (D ω).toExtMetric.len P 0 1 < ∞ →
          (D ω).toExtMetric.weightedLen w₀ P 0 1 + ENNReal.ofReal ((1 - a₀) * lower ipl) ≤
            (D ω).toExtMetric.len P 0 1 := by
  obtain ⟨w₀, G, hw₀, hG, hGU, hb, hpl, hout⟩ := s20_exists_baseline_weight hKpl hU hKU ha₀ ha₁
  obtain ⟨lower, A, ev, hlow, hA, hev, hpev, hq⟩ := exists_baseline_and_local_quantiles E D
    hmeas hc hε hspan Kin Kout hKin hKout hdisj hp0 hp
  refine ⟨w₀, G, hw₀, hG, hGU, hb, hpl, hout, lower, A, ev, hlow, hA, hev, hpev,
    mul_pos (by linarith) (hlow ipl), fun ω hω => ⟨hq ω hω, ?_⟩⟩
  exact s20_baseline_insertionGain _ w₀ ha₀.le ha₁.le (hlow ipl).le hpl
    ((hq ω hω).crossing ipl)

#print axioms exists_baseline_gain_and_local_quantiles

end PositiveQMetric
