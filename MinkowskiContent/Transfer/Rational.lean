import MinkowskiContent.Endgame.CoverNum
import MinkowskiContent.Coarse.CoverBorel

/-!
# Law transfer (packet MA-8): covering content through rational radii, and its Borel measurability

Blueprint A §A14.5 step (2): "by monotonicity of `ε ↦ N_ε` the limit over `ε ↓ 0` is the limit over rational `ε`
(sandwich between neighbouring rationals, as in A14.4); `g ↦ coverNum (D g) ε A` is Borel".

* `ratRad`: the filter of rational radii decreasing to `0` (`comap` of `𝓝[>] 0` under `ℚ → ℝ`);
* `tendsto_ratRad_iff`: for `N` nonincreasing on `(0, ∞)` and `Δ ≥ 0`, `ε^Δ N(ε) → L` through all real radii iff it does
  through rational radii (`ℝ≥0∞`-valued, any limit `L`);
* `tendsto_nhds_iff_rat`: convergence in `ℝ≥0∞` tested on the countable family of thresholds `ENNReal.ofReal r`, `r ∈ ℚ`;
* `measurableSet_tendsto_ratRad`: for measurable families, the convergence set along `ratRad` is measurable;
* `measurableSet_hasContent`: for a measurable metric assignment and a measurable measure-of-`A` map, the set of
  parameters where `HasContent` holds is measurable (every set `A`, every `Δ ≥ 0`, every `c`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Transfer

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (HasContent coverNum_anti)

variable {d : ℕ}

/-! ## The filter of rational radii -/

/-- Rational radii decreasing to `0`. -/
def ratRad : Filter ℚ := Filter.comap (fun q : ℚ => (q : ℝ)) (𝓝[>] (0 : ℝ))

instance : ratRad.IsCountablyGenerated := by
  unfold ratRad
  infer_instance

theorem eventually_ratRad_iff {p : ℚ → Prop} :
    (∀ᶠ q in ratRad, p q) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < δ → p q := by
  rw [ratRad, ((nhdsGT_basis (0 : ℝ)).comap fun q : ℚ => (q : ℝ)).eventually_iff]
  refine exists_congr fun δ => and_congr Iff.rfl ?_
  exact ⟨fun h q hq hqδ => h ⟨hq, hqδ⟩, fun h q hq => h q hq.1 hq.2⟩

/-- For `x ≠ ⊤` and `x < y` there is `s > 1` with `s^Δ x < y`. -/
theorem exists_one_lt_rpow_mul_lt (Δ : ℝ) {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hxy : x < y) :
    ∃ s : ℝ, 1 < s ∧ ENNReal.ofReal (s ^ Δ) * x < y := by
  have hcont : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ Δ) * x) (𝓝[>] 1)
      (𝓝 (ENNReal.ofReal ((1 : ℝ) ^ Δ) * x)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hx)
    refine ENNReal.tendsto_ofReal ?_
    exact ((Real.continuousAt_rpow_const 1 Δ (Or.inl one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at hcont
  obtain ⟨s, hsy, hs1⟩ := (((tendsto_order.1 hcont).2 y hxy).and
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))).exists
  exact ⟨s, hs1, hsy⟩

/-- `ε^Δ ≤ s^Δ q^Δ` (as `ℝ≥0∞`) for `0 ≤ ε ≤ s q`, `s, q ≥ 0`, `Δ ≥ 0`. -/
theorem ofReal_rpow_le_mul {Δ : ℝ} (hΔ : 0 ≤ Δ) {ε s q : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : ε ≤ s * q) : ENNReal.ofReal (ε ^ Δ) ≤ ENNReal.ofReal (s ^ Δ) * ENNReal.ofReal (q ^ Δ) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs Δ), ← Real.mul_rpow hs hq]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε h hΔ)

/-- **Real versus rational radii.** For `N` nonincreasing on `(0, ∞)` and `Δ ≥ 0`, `ε^Δ N(ε) → L` as `ε ↓ 0` through all
real radii iff it does through rational radii. -/
theorem tendsto_ratRad_iff {Δ : ℝ} (hΔ : 0 ≤ Δ) {N : ℝ → ℕ∞}
    (hN : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → N ε' ≤ N ε) {L : ℝ≥0∞} :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (N ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 L) ↔
      Tendsto (fun q : ℚ => ENNReal.ofReal ((q : ℝ) ^ Δ) * (N q : ℝ≥0∞)) ratRad (𝓝 L) := by
  constructor
  · intro h
    exact h.comp tendsto_comap
  intro h
  rw [tendsto_order] at h ⊢
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound: a rational radius `q ∈ (ε, s ε)` above `ε`
    obtain ⟨a', haa', ha'L⟩ := exists_between ha
    obtain ⟨s, hs1, hs⟩ := exists_one_lt_rpow_mul_lt Δ (ne_top_of_lt haa') haa'
    have hs0 : (0 : ℝ) < s := one_pos.trans hs1
    obtain ⟨δ, hδ, hq⟩ := eventually_ratRad_iff.1 (h.1 a' ha'L)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hs0)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεs : s * ε < δ := by
      have := hε.2
      rw [lt_div_iff₀ hs0] at this
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε < s * ε by nlinarith)
    have hq0 : (0 : ℝ) < q := hε0.trans hq1
    have key := hq q hq0 (hq2.trans hεs)
    by_contra hle
    push Not at hle
    have hNq : (N q : ℝ≥0∞) ≤ (N ε : ℝ≥0∞) := by exact_mod_cast hN ε q hε0 hq1.le
    have hrq : ENNReal.ofReal ((q : ℝ) ^ Δ) ≤ ENNReal.ofReal (s ^ Δ) * ENNReal.ofReal (ε ^ Δ) :=
      ofReal_rpow_le_mul hΔ hq0.le hs0.le hε0.le hq2.le
    have : a' < ENNReal.ofReal (s ^ Δ) * a :=
      calc a' < ENNReal.ofReal ((q : ℝ) ^ Δ) * (N q : ℝ≥0∞) := key
        _ ≤ ENNReal.ofReal (s ^ Δ) * ENNReal.ofReal (ε ^ Δ) * (N ε : ℝ≥0∞) := mul_le_mul' hrq hNq
        _ = ENNReal.ofReal (s ^ Δ) * (ENNReal.ofReal (ε ^ Δ) * (N ε : ℝ≥0∞)) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal (s ^ Δ) * a := mul_le_mul_right hle _
    exact absurd (this.trans hs) (lt_irrefl _)
  · -- upper bound: a rational radius `q ∈ (ε / s, ε)` below `ε`
    obtain ⟨b', hLb', hb'b⟩ := exists_between hb
    obtain ⟨s, hs1, hs⟩ := exists_one_lt_rpow_mul_lt Δ (ne_top_of_lt hb'b) hb'b
    have hs0 : (0 : ℝ) < s := one_pos.trans hs1
    obtain ⟨δ, hδ, hq⟩ := eventually_ratRad_iff.1 (h.2 b' hLb')
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (div_lt_self hε0 hs1)
    have hq0 : (0 : ℝ) < q := (div_pos hε0 hs0).trans hq1
    have key := hq q hq0 (hq2.trans hε.2)
    have hεq : ε ≤ s * q := by
      rw [div_lt_iff₀ hs0] at hq1
      linarith
    have hNε : (N ε : ℝ≥0∞) ≤ (N q : ℝ≥0∞) := by exact_mod_cast hN q ε hq0 hq2.le
    calc ENNReal.ofReal (ε ^ Δ) * (N ε : ℝ≥0∞)
        ≤ ENNReal.ofReal (s ^ Δ) * ENNReal.ofReal ((q : ℝ) ^ Δ) * (N q : ℝ≥0∞) :=
          mul_le_mul' (ofReal_rpow_le_mul hΔ hε0.le hs0.le hq0.le hεq) hNε
      _ = ENNReal.ofReal (s ^ Δ) * (ENNReal.ofReal ((q : ℝ) ^ Δ) * (N q : ℝ≥0∞)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (s ^ Δ) * b' := mul_le_mul_right key.le _
      _ < b := hs

/-! ## Measurability of convergence sets -/

/-- Convergence in `ℝ≥0∞`, tested on the countably many thresholds `ENNReal.ofReal r`, `r ∈ ℚ`. -/
theorem tendsto_nhds_iff_rat {α : Type*} {l : Filter α} {u : α → ℝ≥0∞} {c : ℝ≥0∞} :
    Tendsto u l (𝓝 c) ↔ ∀ r : ℚ, (ENNReal.ofReal r < c → ∀ᶠ i in l, ENNReal.ofReal r < u i) ∧
      (c < ENNReal.ofReal r → ∀ᶠ i in l, u i < ENNReal.ofReal r) := by
  constructor
  · intro h r
    exact ⟨fun hr => (tendsto_order.1 h).1 _ hr, fun hr => (tendsto_order.1 h).2 _ hr⟩
  intro h
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨r, -, har, hrc⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ha
    exact ((h r).1 hrc).mono fun i hi => har.trans hi
  · obtain ⟨r, -, hcr, hrb⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    exact ((h r).2 hcr).mono fun i hi => hi.trans hrb

/-- For measurable `u q` and `L`, the set where `u q x → L x` along `ratRad` is measurable. -/
theorem measurableSet_tendsto_ratRad {β : Type*} [MeasurableSpace β] {u : ℚ → β → ℝ≥0∞}
    (hu : ∀ q, Measurable (u q)) {L : β → ℝ≥0∞} (hL : Measurable L) :
    MeasurableSet {x | Tendsto (fun q => u q x) ratRad (𝓝 (L x))} := by
  have hev₁ : ∀ r : ℚ, MeasurableSet {x | ∀ᶠ q in ratRad, ENNReal.ofReal r < u q x} := by
    intro r
    have := (measurableSet_Ioi (a := ENNReal.ofReal r)).principal_isMeasurablyGenerated
    simpa only [tendsto_principal, mem_Ioi] using
      measurableSet_tendsto (l := ratRad) (𝓟 (Ioi (ENNReal.ofReal r))) hu
  have hev₂ : ∀ r : ℚ, MeasurableSet {x | ∀ᶠ q in ratRad, u q x < ENNReal.ofReal r} := by
    intro r
    have := (measurableSet_Iio (a := ENNReal.ofReal r)).principal_isMeasurablyGenerated
    simpa only [tendsto_principal, mem_Iio] using
      measurableSet_tendsto (l := ratRad) (𝓟 (Iio (ENNReal.ofReal r))) hu
  have heq : {x | Tendsto (fun q => u q x) ratRad (𝓝 (L x))} =
      ⋂ r : ℚ, ({x | ENNReal.ofReal r < L x}ᶜ ∪ {x | ∀ᶠ q in ratRad, ENNReal.ofReal r < u q x}) ∩
        ({x | L x < ENNReal.ofReal r}ᶜ ∪ {x | ∀ᶠ q in ratRad, u q x < ENNReal.ofReal r}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff, tendsto_nhds_iff_rat,
      imp_iff_not_or]
  rw [heq]
  exact MeasurableSet.iInter fun r =>
    ((measurableSet_lt measurable_const hL).compl.union (hev₁ r)).inter
      ((measurableSet_lt hL measurable_const).compl.union (hev₂ r))

/-- **Borel measurability of covering content.** For a measurable family of metrics `D` and a family of measures
whose mass of `A` is measurable, `{x | HasContent (D x) Δ c (μ x) A}` is measurable (`Δ ≥ 0`). -/
theorem measurableSet_hasContent {β : Type*} [MeasurableSpace β] {D : β → ContMetric d} (hD : Measurable D)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (c : ℝ) {μ : β → Measure (Rd d)} (A : Set (Rd d))
    (hμ : Measurable fun x => μ x A) : MeasurableSet {x | HasContent (D x) Δ c (μ x) A} := by
  have heq : {x | HasContent (D x) Δ c (μ x) A} = {x | Tendsto
      (fun q : ℚ => ENNReal.ofReal ((q : ℝ) ^ Δ) * (coverNum (D x) q A : ℝ≥0∞)) ratRad
      (𝓝 (ENNReal.ofReal c * μ x A))} := by
    ext x
    have hN : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → coverNum (D x) ε' A ≤ coverNum (D x) ε A :=
      fun ε ε' _ h => coverNum_anti (D x) h A
    exact tendsto_ratRad_iff (N := fun ε => coverNum (D x) ε A) hΔ hN
  rw [heq]
  refine measurableSet_tendsto_ratRad (fun q => ?_) (hμ.const_mul _)
  have hN : Measurable fun x => coverNum (D x) q A :=
    Measurable.comp (g := fun p : ContMetric d × ℝ => coverNum p.1 p.2 A) (f := fun x => (D x, (q : ℝ)))
      (MinkowskiContent.Coarse.measurable_coverNum A) (hD.prodMk measurable_const)
  exact (Measurable.comp (g := fun n : ℕ∞ => (n : ℝ≥0∞)) (f := fun x => coverNum (D x) q A)
    measurable_from_top hN).const_mul _

end MinkowskiContent.Transfer
