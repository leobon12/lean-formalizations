import HigherDimLQGMetric.ShellDec.Tail
import HigherDimLQGMetric.ShellDec.Bridge
import PositiveQMetric.Field.WhiteNoise

/-!
# Step J6 (many good scales, field model), part 1: one centre

* `lshl z s t`: the open shell `{s < |x-z| < t}` of the maximum norm.
* `IsLoc P h U E`: the event `E` is almost surely equal to an event of the field on `U` modulo constants.
* `count_bound`: levels `j` of a finite set `𝒥 ⊂ ℤ` (positive: small scales, negative: large scales), events `E j` local in `{a r_j < |x-z| < b r_j}`, `r_j = s 2^{-j}`, each of probability `≥ p₀(δ,A,a,b,d)`:
  more than `δ|𝒥|` of them fail with probability `≤ 2^{-A|𝒥|}`. No gap between the levels is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (IsWholeSpaceLGF IsNormalizedLGF DistRd AEEventIn fieldSigma0 ann)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mnh

variable {d : ℕ}

/-- the open shell `{s < |x-z| < t}`, maximum norm -/
def lshl (z : Space d) (s t : ℝ) : Set (Space d) := obox z t \ cbox z s

/-- the radius `s 2^{-j}` of the level `j` in the unit `s` -/
def rad (s : ℝ) (j : ℤ) : ℝ := s * (2 : ℝ) ^ (-j)

theorem rad_pos {s : ℝ} (hs : 0 < s) (j : ℤ) : 0 < rad s j := mul_pos hs (zpow_pos two_pos _)

theorem rad_le_half {s : ℝ} (hs : 0 < s) {i j : ℤ} (h : i < j) : rad s j ≤ 1 / 2 * rad s i := by
  have h1 : (2 : ℝ) ^ (-j) ≤ 2 ^ (-i - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [zpow_sub_one₀ two_ne_zero] at h1
  have := mul_le_mul_of_nonneg_left h1 hs.le
  unfold rad; linarith

/-- the maximum norm shell lies in a Euclidean shell -/
theorem lshl_subset_ann (hd : 1 ≤ d) (z : Space d) {s t : ℝ} : lshl z s t ⊆ ann z s (√d * t) := by
  rintro x ⟨h1, h2⟩
  obtain ⟨i, hi⟩ : ∃ i, s < |x i - z i| := by
    by_contra h; push Not at h; exact h2 h
  have ht : 0 < t := (abs_nonneg _).trans_lt (h1 i)
  refine ⟨hi.trans_le ?_, ?_⟩
  · simpa using PiLp.norm_apply_le (x - z) i
  · have hd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have : Nonempty (Fin d) := ⟨i⟩
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq ht.le, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => by positivity) ?_
    calc ∑ k, ‖(x - z) k‖ ^ 2 < ∑ _k : Fin d, t ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => by
            have := h1 k
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
      _ = d * t ^ 2 := by simp

/-! ### Local events -/

/-- `E` is almost surely equal to an event of `h` on `U` modulo constants (pairings with test functions of mean zero supported in `U`). For events of the recentred field `h - h_r(z)` use `HigherDimLQGMetric.aeEventIn_of_recentred`. -/
def IsLoc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (U : Set (Space d)) (E : Set Ω) : Prop := AEEventIn P (fieldSigma0 h U) E

section Loc
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {U V : Set (Space d)} {E F : Set Ω}

omit [MeasurableSpace Ω] in
theorem fieldSigma0_mono (h : Ω → DistRd d) (hUV : U ⊆ V) : fieldSigma0 h U ≤ fieldSigma0 h V := by
  refine Measurable.comap_le (@measurable_pi_iff _ _ _ (fieldSigma0 h V) _ _ |>.2 fun ψ => ?_)
  have h1 : Measurable[fieldSigma0 h V] fun ω (ψ : {φ : HigherDimLQGMetric.TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ V}) => h ω ψ.1.1 := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨ψ.1, ψ.2.trans hUV⟩ : {φ : HigherDimLQGMetric.TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ V})).comp h1

theorem fieldSigma0_le (hh : Measurable h) (U : Set (Space d)) : fieldSigma0 h U ≤ ‹MeasurableSpace Ω› := by
  refine Measurable.comap_le (measurable_pi_iff.2 fun ψ => ?_)
  exact (HigherDimLQGMetric.measurable_distOn_iff.1 hh) ψ.1.1

theorem IsLoc.mono (hE : IsLoc P h U E) (hUV : U ⊆ V) : IsLoc P h V E := by
  obtain ⟨F, hF, e⟩ := hE; exact ⟨F, fieldSigma0_mono h hUV F hF, e⟩

theorem IsLoc.compl (hE : IsLoc P h U E) : IsLoc P h U Eᶜ := by
  obtain ⟨F, hF, e⟩ := hE; exact ⟨Fᶜ, hF.compl, e.compl⟩

theorem IsLoc.congr (hE : IsLoc P h U E) (h1 : F =ᵐ[P] E) : IsLoc P h U F := by
  obtain ⟨G, hG, e⟩ := hE; exact ⟨G, hG, h1.trans e⟩

theorem IsLoc.nullMeasurableSet (hh : Measurable h) (hE : IsLoc P h U E) : NullMeasurableSet E P := by
  obtain ⟨F, hF, e⟩ := hE; exact (fieldSigma0_le hh U F hF).nullMeasurableSet.congr e.symm

theorem isLoc_univ : IsLoc P h U univ := ⟨univ, @MeasurableSet.univ _ (fieldSigma0 h U), EventuallyEq.rfl⟩
theorem isLoc_empty : IsLoc P h U ∅ := ⟨∅, @MeasurableSet.empty _ (fieldSigma0 h U), EventuallyEq.rfl⟩

theorem isLoc_iInter {ι : Sort*} [Countable ι] {E : ι → Set Ω} (hE : ∀ i, IsLoc P h U (E i)) : IsLoc P h U (⋂ i, E i) := by
  choose F hF e using hE
  exact ⟨⋂ i, F i, @MeasurableSet.iInter _ _ (fieldSigma0 h U) _ _ hF, EventuallyEqSet.countable_iInter e⟩

theorem isLoc_iUnion {ι : Sort*} [Countable ι] {E : ι → Set Ω} (hE : ∀ i, IsLoc P h U (E i)) : IsLoc P h U (⋃ i, E i) := by
  choose F hF e using hE
  exact ⟨⋃ i, F i, @MeasurableSet.iUnion _ _ (fieldSigma0 h U) _ _ hF, EventuallyEqSet.countable_iUnion e⟩

theorem IsLoc.inter (hE : IsLoc P h U E) (hF : IsLoc P h U F) : IsLoc P h U (E ∩ F) := by
  rw [inter_eq_iInter]; exact isLoc_iInter fun b => by cases b <;> assumption

theorem IsLoc.union (hE : IsLoc P h U E) (hF : IsLoc P h U F) : IsLoc P h U (E ∪ F) := by
  rw [union_eq_iUnion]; exact isLoc_iUnion fun b => by cases b <;> assumption

open Classical in
/-- **Counting events are local**: any property of the set of the levels at which `E j` fails. -/
theorem isLoc_count (𝒥 : Finset ℤ) {E : ℤ → Set Ω} (hE : ∀ j ∈ 𝒥, IsLoc P h U (E j)) (p : Finset ℤ → Prop) : IsLoc P h U {ω | p (𝒥.filter fun j => ω ∉ E j)} := by
  have e : {ω | p (𝒥.filter fun j => ω ∉ E j)} = ⋃ S : {S : Finset ℤ // S ⊆ 𝒥 ∧ p S}, ⋂ j : {j // j ∈ 𝒥}, {ω | ω ∉ E j ↔ j.1 ∈ S.1} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h1; exact ⟨⟨_, Finset.filter_subset _ _, h1⟩, fun j => by simp [j.2]⟩
    · rintro ⟨⟨S, hS, hp⟩, h1⟩
      have : (𝒥.filter fun j => ω ∉ E j) = S := by
        ext j; rw [Finset.mem_filter]
        exact ⟨fun h2 => (h1 ⟨j, h2.1⟩).1 h2.2, fun h2 => ⟨hS h2, (h1 ⟨j, hS h2⟩).2 h2⟩⟩
      rwa [this]
  rw [e]
  have : Countable {S : Finset ℤ // S ⊆ 𝒥 ∧ p S} := inferInstance
  refine isLoc_iUnion fun S => isLoc_iInter fun j => ?_
  by_cases h1 : j.1 ∈ S.1
  · simp only [h1, iff_true]; exact (hE j j.2).compl
  · simp only [h1, iff_false, not_not]; exact hE j j.2

end Loc

/-! ### One centre -/

/-- a finite set of integers is the beginning of a strictly increasing sequence -/
theorem exists_enum (𝒥 : Finset ℤ) : ∃ φ : ℕ → ℤ, StrictMono φ ∧ (Finset.range 𝒥.card).image φ = 𝒥 := by
  obtain ⟨M, hM⟩ := 𝒥.bddAbove
  let e := 𝒥.orderEmbOfFin rfl
  have he : ∀ i, e i ≤ M := fun i => hM (Finset.orderEmbOfFin_mem 𝒥 rfl i)
  refine ⟨fun i => if hi : i < 𝒥.card then e ⟨i, hi⟩ else M + 1 + i, strictMono_nat_of_lt_succ fun i => ?_, ?_⟩
  · by_cases h1 : i + 1 < 𝒥.card
    · simp only [h1, (Nat.lt_succ_self i).trans h1, dite_eq_left]; exact e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    · by_cases h2 : i < 𝒥.card
      · simp only [h1, h2, dite_eq_left, dite_eq_right, not_false_iff]; have := he ⟨i, h2⟩; push_cast; omega
      · simp only [h1, h2, dite_eq_right, not_false_iff]; push_cast; omega
  · ext j
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [dite_eq_left hi]; exact Finset.orderEmbOfFin_mem 𝒥 rfl _
    · intro hj
      have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨i, rfl⟩ := h1
      exact ⟨i, i.2, by rw [dite_eq_left i.2]⟩

open Classical in
/-- **J6 for one centre.** `p₀` depends on `d, a, b, δ, A` only; the centre `z`, the unit `s`, the set `𝒥 ⊂ ℤ` of levels, the field and the events are arbitrary. -/
theorem count_bound (hd : 1 ≤ d) {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (z : Space d) (s : ℝ), 0 < s → ∀ (𝒥 : Finset ℤ) (E : ℤ → Set Ω),
      (∀ j ∈ 𝒥, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E j)) → (∀ j ∈ 𝒥, ENNReal.ofReal p₀ ≤ P (E j)) →
      P {ω | δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E j).card : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(A * 𝒥.card))) := by
  have hb : 0 < b := ha.trans hab
  have hd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  -- the reference radius of the shell is `c·r_j` with `a < c < √d·b`
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : 0 < c := ha.trans hac
  have hcb' : c < √d * b := hcb.trans_le (le_mul_of_one_le_left hb.le hd1)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨p, hp, H⟩ := HigherDimLQGMetric.lemmaA1 hd (a / c) (√d * b / c) (1 / 2) (div_pos ha hc) ((div_lt_one hc).2 hac) ((one_lt_div hc).2 hcb') (by norm_num) (by norm_num)
    (max A 0 * Real.log 2 + 1) (max (1 - δ) (1 / 2)) (by positivity) (lt_max_of_lt_right (by norm_num)) (max_lt (by linarith) (by norm_num))
  refine ⟨max p 0, le_max_right _ _, max_lt hp one_pos, ?_⟩
  intro Ω _ P _ h hh z s hs 𝒥 E hE hpE
  obtain ⟨φ, hφ, himg⟩ := exists_enum 𝒥
  have hmem : ∀ i, i < 𝒥.card → φ i ∈ 𝒥 := fun i hi => by
    have h1 : φ i ∈ (Finset.range 𝒥.card).image φ := Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    rwa [himg] at h1
  have h1 := H P h hh z (fun i => c * rad s (φ i)) (fun i => mul_pos hc (rad_pos hs _)) (fun i => by
      have := mul_le_mul_of_nonneg_left (rad_le_half hs (hφ (Nat.lt_succ_self i))) hc.le
      linarith) (fun i => if i < 𝒥.card then E (φ i) else univ) (fun i => by
      by_cases hi : i < 𝒥.card
      · simp only [hi, ite_true]
        have e1 : a / c * (c * rad s (φ i)) = a * rad s (φ i) := by field_simp
        have e2 : √d * b / c * (c * rad s (φ i)) = √d * (b * rad s (φ i)) := by field_simp
        rw [e1, e2]
        exact (hE _ (hmem i hi)).mono (lshl_subset_ann hd z)
      · simp only [hi, ite_false]; exact isLoc_univ) (fun i => by
      by_cases hi : i < 𝒥.card
      · simp only [hi, ite_true]; exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans (hpE _ (hmem i hi))
      · simp only [hi, ite_false, measure_univ]; exact ENNReal.ofReal_le_one.2 hp.le) 𝒥.card
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · have h2 : (((Finset.range 𝒥.card).filter fun i => ω ∈ if i < 𝒥.card then E (φ i) else univ).card) = (𝒥.filter fun j => ω ∈ E j).card := by
      conv_rhs => rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hφ.injective]
      congr 1
      refine Finset.filter_congr fun i hi => ?_
      rw [ite_eq_left (Finset.mem_range.1 hi)]
    have h3 : ((𝒥.filter fun j => ω ∈ E j).card : ℝ) + (𝒥.filter fun j => ω ∉ E j).card = 𝒥.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := 𝒥) (fun j => ω ∈ E j)
    have h4 : δ * 𝒥.card < ((𝒥.filter fun j => ω ∉ E j).card : ℝ) := hω
    have h5 := mul_le_mul_of_nonneg_right (le_max_left (1 - δ) (1 / 2 : ℝ)) (Nat.cast_nonneg (α := ℝ) 𝒥.card)
    show (_ : ℝ) < _
    rw [h2]; linarith
  · rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right (le_max_left A 0) hl.le
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) 𝒥.card)
    nlinarith [Nat.cast_nonneg (α := ℝ) 𝒥.card]

end AlmostSureLFPP.Mnh
