import PositiveQMetric.S09.R7CellSelect
import PositiveQMetric.S09.BridgedConvSection
import PositiveQMetric.S09.BridgedConvPenaltySel
import PositiveQMetric.S09.BridgedNetOsc

/-!
# Round 7 (item 4): small geometric facts for the per-cell assembly

* `r7xs`: a section of a polygonal trace that is the measurable minimizing section `minSection` off the
  finitely many flat levels and a point of the trace at every covered level (so an affected set defined
  with it is empty whenever the trace misses the box); `r7xs_spec`, `r7xs_eq`, `measurableSet_r7E`,
  `volume_r7E_le`.
* `r7_band_shift`: a band around `v` lies in the widened band around `c` when `|v − c| ≤ r s`.
* `r7_far_cell_free`: a cell whose centre is outside `openBox(−2 − rS₀, 2 + rS₀)` does not reach the cube.
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

open Classical in
/-- The minimizing section of `P` off the flat levels, a point of `P` at every covered level. -/
def r7xs (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) (t : ℝ) : Space d :=
  if P.minSection j f t ∈ P.trace then P.minSection j f t
  else if h : ∃ y ∈ P.trace, y j = t then Classical.choose h else P.minSection j f t

theorem minSection_coord_self (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ)
    {t : ℝ} (ht : ∃ y ∈ P.trace, y j = t) : P.minSection j f t j = t := by
  have hcov : Icc t t ⊆ (fun x : Space d => x j) '' P.trace := by
    intro t' ht'
    obtain ⟨y, hy, hyt⟩ := ht
    rw [Icc_self, mem_singleton_iff] at ht'
    exact ⟨y, hy, hyt.trans ht'.symm⟩
  exact (P.minSection_spec j f hcov).1 t ⟨le_rfl, le_rfl⟩

theorem r7xs_spec (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {t : ℝ}
    (ht : ∃ y ∈ P.trace, y j = t) : r7xs P j f t ∈ P.trace ∧ r7xs P j f t j = t := by
  have hc := minSection_coord_self P j f ht
  unfold r7xs
  split_ifs with h1
  · exact ⟨h1, hc⟩
  · exact Classical.choose_spec ht

theorem r7xs_eq (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {t : ℝ}
    (ht : ∃ y ∈ P.trace, y j = t) (hflat : t ∉ P.flatLevels j) :
    r7xs P j f t = P.minSection j f t := by
  have h := (PolygonalTrace.minSection_spec_pt P j f ht hflat).1
  unfold r7xs
  rw [ite_eq_left h]

theorem r7xs_min (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {t : ℝ}
    (ht : ∃ y ∈ P.trace, y j = t) (hflat : t ∉ P.flatLevels j) :
    ∀ y ∈ P.trace, y j = t → f (r7xs P j f t) ≤ f y := by
  rw [r7xs_eq P j f ht hflat]
  exact (PolygonalTrace.minSection_spec_pt P j f ht hflat).2

theorem measurableSet_r7E (P : PolygonalTrace (Space d)) (j : Fin d) {f : Space d → ℝ}
    (hf : Measurable f) {a b : ℝ} (hcov : Icc a b ⊆ (fun x : Space d => x j) '' P.trace)
    {O : Set (Space d)} (hO : MeasurableSet O) :
    MeasurableSet {t | t ∈ Icc a b ∧ r7xs P j f t ∈ O} := by
  set E := {t | t ∈ Icc a b ∧ r7xs P j f t ∈ O} with hE
  set E₀ := {t | t ∈ Icc a b ∧ P.minSection j f t ∈ O} with hE₀
  have hE₀m : MeasurableSet E₀ :=
    measurableSet_Icc.inter (hO.preimage (P.measurable_minSection_fixed j hf))
  have hfin := P.flatLevels_finite j
  have heq : E = (E₀ \ P.flatLevels j) ∪ (E ∩ P.flatLevels j) := by
    ext t
    constructor
    · intro ht
      by_cases hfl : t ∈ P.flatLevels j
      · exact Or.inr ⟨ht, hfl⟩
      · refine Or.inl ⟨⟨ht.1, ?_⟩, hfl⟩
        have := ht.2
        rwa [r7xs_eq P j f (by obtain ⟨y, hy, hyt⟩ := hcov ht.1; exact ⟨y, hy, hyt⟩) hfl] at this
    · rintro (⟨⟨ht1, ht2⟩, hfl⟩ | ⟨ht, -⟩)
      · refine ⟨ht1, ?_⟩
        rwa [r7xs_eq P j f (by obtain ⟨y, hy, hyt⟩ := hcov ht1; exact ⟨y, hy, hyt⟩) hfl]
      · exact ht
  rw [heq]
  exact (hE₀m.diff hfin.measurableSet).union (hfin.subset inter_subset_right).measurableSet

theorem volume_r7E_le (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {a b : ℝ}
    (hcov : Icc a b ⊆ (fun x : Space d => x j) '' P.trace)
    {O O' : Set (Space d)} (hOO : O ⊆ O') :
    volume.real {t | t ∈ Icc a b ∧ r7xs P j f t ∈ O} ≤
      volume.real {t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} := by
  have hfin := P.flatLevels_finite j
  have hsub : {t | t ∈ Icc a b ∧ r7xs P j f t ∈ O} ⊆
      {t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} ∪ P.flatLevels j := by
    intro t ht
    by_cases hfl : t ∈ P.flatLevels j
    · exact Or.inr hfl
    · left
      refine ⟨ht.1, hOO ?_⟩
      have := ht.2
      rwa [r7xs_eq P j f (by obtain ⟨y, hy, hyt⟩ := hcov ht.1; exact ⟨y, hy, hyt⟩) hfl] at this
  have hfinU : volume ({t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} ∪ P.flatLevels j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono fun t ht => ht.1), ?_⟩
    rw [hfin.measure_zero]; exact ENNReal.zero_ne_top
  calc volume.real {t | t ∈ Icc a b ∧ r7xs P j f t ∈ O}
      ≤ volume.real ({t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} ∪ P.flatLevels j) :=
        measureReal_mono hsub hfinU
    _ ≤ volume.real {t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} +
        volume.real (P.flatLevels j) := measureReal_union_le _ _
    _ = volume.real {t | t ∈ Icc a b ∧ P.minSection j f t ∈ O'} := by
        have h0 : volume.real (P.flatLevels j) = 0 := by
          rw [measureReal_def, hfin.measure_zero, ENNReal.toReal_zero]
        rw [h0, add_zero]

/-- **A band around `v` lies in the widened band around `c`.** -/
theorem r7_band_shift {v c : Space d} {r s a b : ℝ} (hr : 0 < r)
    (hvc : ∀ j, |v j - c j| ≤ r * s) {X : Set (Space d)} :
    blockHomothety v r '' ((fun x => v + x) '' (s08Band a b ∩ X)) ⊆
      blockHomothety c r '' ((fun x => c + x) '' s08Band (a - s) (b + s)) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  set w : Space d := x + r⁻¹ • (v - c) with hw
  refine ⟨c + w, ⟨w, ?_, rfl⟩, ?_⟩
  · have hwi : ∀ i, |w i - x i| ≤ s := by
      intro i
      have : w i - x i = r⁻¹ * (v i - c i) := by
        simp only [hw, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [this, abs_mul, abs_inv, abs_of_pos hr]
      rw [inv_mul_le_iff₀ hr]
      exact hvc i
    obtain ⟨⟨hb, i, hi⟩, -⟩ := hx
    refine ⟨fun k => ?_, i, ?_⟩
    · have h1 := hwi k
      have h2 := abs_sub_abs_le_abs_sub (w k) (x k)
      linarith [hb k]
    · have h1 := hwi i
      have h2 := abs_sub_abs_le_abs_sub (x i) (w i)
      rw [abs_sub_comm] at h1
      linarith
  · ext i
    rw [blockHomothety_apply, blockHomothety_apply]
    simp only [hw, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left]
    field_simp
    ring

/-- **A far cell does not reach the cube.** -/
theorem r7_far_cell_free [NeZero d] {K Mb n : ℕ} (hKn : K ≤ n) {RK Rρ S0 : ℝ} (hRK : 0 ≤ RK)
    (hRρ : 0 ≤ Rρ) (hS0 : 1 / 2 + RK + Rρ < S0) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (hz : cellCenter K z.1 ∉ openBox (fun _ => -2 - rscale K * S0) (fun _ => 2 + rscale K * S0)) :
    HigherDimLFPP.cube d ⊆ convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) := by
  have hr0 : 0 < rscale K := by unfold rscale; positivity
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  have hlt : rscale K * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < rscale K * S0 := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ rscale K * Rρ := mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : rscale K * (1 / 2 + RK + Rρ) < rscale K * S0 := mul_lt_mul_of_pos_left hS0 hr0
    nlinarith
  have hsub := convFree_compl_subset_obox (Mb := Mb) hRK z hlt
  intro x hx
  by_contra hxF
  have hxo := hsub hxF
  apply hz
  rw [cube_eq_openBox] at hx
  intro j
  have h1 := hxo j
  have h2 := hx j
  rw [abs_lt] at h1
  simp only at h2 ⊢
  constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]

/-- A cell's footprint lies in the box `obox(v, 2^{-K} a)` around a centre moved by at most `2^{-K} s`. -/
theorem r7_free_compl_subset [NeZero d] {K Mb n : ℕ} (hKn : K ≤ n) {RK Rρ s a : ℝ} (hRK : 0 ≤ RK)
    (hRρ : 0 ≤ Rρ) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) {v : Space d}
    (hvc : ∀ j, |v j - cellCenter K z.1 j| ≤ rscale K * s) (ha : 1 / 2 + RK + Rρ + s < a) :
    (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v (rscale K * a) := by
  have hr0 : 0 < rscale K := by unfold rscale; positivity
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  have hlt : rscale K * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < rscale K * (a - s) := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ rscale K * Rρ := mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : rscale K * (1 / 2 + RK + Rρ) < rscale K * (a - s) :=
      mul_lt_mul_of_pos_left (by linarith) hr0
    nlinarith
  intro x hx j
  have h1 := convFree_compl_subset_obox (Mb := Mb) hRK z hlt hx j
  have h2 := hvc j
  have h3 := abs_sub_le (x j) (cellCenter K z.1 j) (v j)
  rw [abs_sub_comm (cellCenter K z.1 j) (v j)] at h3
  have : rscale K * (a - s) + rscale K * s = rscale K * a := by ring
  linarith

/-- Round 7's base length `B = 1/2 + R_K + R_ρ + 1`. -/
def r7B (RK Rρ : ℝ) : ℝ := 1 / 2 + RK + Rρ + 1
/-- Round 7's stage shifts `S t = B + t (B + 6)`. -/
def r7S (RK Rρ : ℝ) (t : ℕ) : ℝ := r7B RK Rρ + t * (r7B RK Rρ + 6)
/-- Round 7's inner radii `r₀ t = S t + B + 3`. -/
def r7r0 (RK Rρ : ℝ) (t : ℕ) : ℝ := r7S RK Rρ t + r7B RK Rρ + 3
/-- Round 7's outer radii `r₁ t = r₀ t + 1`. -/
def r7r1 (RK Rρ : ℝ) (t : ℕ) : ℝ := r7r0 RK Rρ t + 1

theorem r7_templates {RK Rρ : ℝ} (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ) :
    0 < r7B RK Rρ ∧ 0 ≤ r7S RK Rρ 0 ∧ Monotone (r7S RK Rρ) ∧
    (∀ t : ℕ, 0 ≤ r7S RK Rρ t) ∧ (∀ t : ℕ, 1 ≤ r7r0 RK Rρ t) ∧
    (∀ t : ℕ, r7r0 RK Rρ t < r7r1 RK Rρ t) ∧
    (∀ t : ℕ, r7r1 RK Rρ t + 1 + 1 ≤ r7S RK Rρ (t + 1)) ∧
    (∀ t : ℕ, r7S RK Rρ t + 1 + (1 / 2 + RK + Rρ) < r7r0 RK Rρ t - 1) ∧
    (∀ t : ℕ, 1 / 2 + RK + Rρ < r7r0 RK Rρ t - (1 + r7S RK Rρ t)) ∧
    (∀ t : ℕ, r7B RK Rρ + 2 ≤ r7r0 RK Rρ t - r7S RK Rρ t) ∧
    (∀ t : ℕ, t ≤ d → r7r1 RK Rρ t + r7S RK Rρ t ≤ r7r1 RK Rρ d + r7S RK Rρ d) ∧
    (∀ t : ℕ, t ≤ d → r7r1 RK Rρ t ≤ r7r1 RK Rρ d + r7S RK Rρ d) ∧
    (∀ t : ℕ, t ≤ d → r7S RK Rρ t ≤ r7r1 RK Rρ d + r7S RK Rρ d) ∧
    r7S RK Rρ (d + 1) ≤ 2 * (r7r1 RK Rρ d + r7S RK Rρ d) := by
  have hB : 0 < r7B RK Rρ := by unfold r7B; linarith
  have hS0 : ∀ t : ℕ, 0 ≤ r7S RK Rρ t := fun t => by unfold r7S; positivity
  have hmono : Monotone (r7S RK Rρ) := by
    intro a b hab
    unfold r7S
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith
  have hsucc : ∀ t : ℕ, r7S RK Rρ (t + 1) = r7S RK Rρ t + r7B RK Rρ + 6 := by
    intro t; unfold r7S; push_cast; ring
  refine ⟨hB, hS0 0, hmono, hS0, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · unfold r7r0; linarith [hS0 t]
  · unfold r7r1; linarith
  · unfold r7r1 r7r0; rw [hsucc]; linarith
  · unfold r7r0; unfold r7B; linarith
  · unfold r7r0; unfold r7B; linarith
  · unfold r7r0; linarith
  · have := hmono ht; unfold r7r1 r7r0; linarith
  · have := hmono ht; unfold r7r1 r7r0; linarith [hS0 t]
  · have := hmono ht; unfold r7r1 r7r0; linarith [hS0 d]
  · rw [hsucc]; unfold r7r1 r7r0; linarith [hS0 d, hB]

end PositiveQMetric

#print axioms PositiveQMetric.r7xs_spec
#print axioms PositiveQMetric.measurableSet_r7E
#print axioms PositiveQMetric.volume_r7E_le
#print axioms PositiveQMetric.r7_band_shift
#print axioms PositiveQMetric.r7_far_cell_free
#print axioms PositiveQMetric.r7_free_compl_subset
#print axioms PositiveQMetric.r7_templates
