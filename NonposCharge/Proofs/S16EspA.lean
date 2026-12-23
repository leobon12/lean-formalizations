import NonposCharge.Proofs.S16EscGeo
import NonposCharge.Proofs.S16Til
import NonposCharge.Defs.S09
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tools for Proposition 16.25 (`prop:escpoints`)

* `escPoly k`: the set `𝖥_k` is a polycube.
* `exists_chain`: points `x_k` with a small sum of costs, from the averages of the costs, by the infinite product of the measures.
* `measure_eventually_le`: events of probability at most `δ` occur from some index on with probability at most `δ`; no measurability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Esp

variable {d : ℕ}

/-! ### The polycubes -/

section Poly
variable [NeZero d]

theorem isClosed_escF (k : ℕ) : IsClosed (escF k : Set (Space d)) := by
  have hc : ∀ i : Fin d, Continuous fun x : Space d => x i := fun i => (EuclideanSpace.proj i).continuous
  simp only [escF, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const (hc 0)).inter ((isClosed_le (hc 0) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (hc i).abs continuous_const))

theorem convex_escF (k : ℕ) : Convex ℝ (escF k : Set (Space d)) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨g1, g2, g3⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h := abs_le.1 (h3 i hi)
    have g := abs_le.1 (g3 i hi)
    exact abs_le.2 ⟨by nlinarith [h.1, g.1], by nlinarith [h.2, g.2]⟩

/-- The cubes of side `2^{k-1}` in `𝖥_k`. -/
def escIdx (d : ℕ) [NeZero d] : Finset (Zd d) := Fintype.piFinset fun i => if i = 0 then Finset.Icc 1 5 else Finset.Icc (-2) 1

/-- An interval of `n` steps of length `s`. -/
theorem exists_step {s u : ℝ} (a : ℤ) (n : ℕ) (h1 : s * a ≤ u) (h2 : u ≤ s * (a + n + 1)) :
    ∃ v ∈ Finset.Icc a (a + n), s * (v : ℝ) ≤ u ∧ u ≤ s * (v + 1) := by
  induction n with
  | zero => exact ⟨a, by simp, h1, by simpa using h2⟩
  | succ n ih =>
    rcases le_total u (s * (a + n + 1)) with h | h
    · obtain ⟨v, hv, h3⟩ := ih h
      rw [Finset.mem_Icc] at hv
      exact ⟨v, Finset.mem_Icc.2 ⟨hv.1, by push_cast; omega⟩, h3⟩
    · refine ⟨a + n + 1, Finset.mem_Icc.2 ⟨by omega, by push_cast; omega⟩, by push_cast; linarith, ?_⟩
      push_cast at h2 ⊢; linarith

theorem escF_eq_cubeUnion (k : ℕ) : (escF k : Set (Space d)) = cubeUnion ((escIdx d).image fun v => ((1 - k : ℤ), v)) := by
  classical
  have hs : (0 : ℝ) < 2 ^ k / 2 := by positivity
  have hs' : (2 : ℝ) ^ (-(((1 - k : ℤ)) : ℝ)) = 2 ^ k / 2 := by
    push_cast
    rw [neg_sub, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_one]
  have h2 : (2 : ℝ) ^ k = 2 * (2 ^ k / 2) := by ring
  ext x
  simp only [cubeUnion, Finset.mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, mem_iUnion, gridCube, hs', mem_ofPred_eq, escF, exists_prop]
  generalize (2 : ℝ) ^ k / 2 = s at hs h2
  rw [h2]
  constructor
  · rintro ⟨h0, h1, h⟩
    have key : ∀ i, ∃ v ∈ (if i = 0 then Finset.Icc (1 : ℤ) 5 else Finset.Icc (-2) 1), s * (v : ℝ) ≤ x i ∧ x i ≤ s * (v + 1) := fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [ite_eq_left rfl]
        exact exists_step 1 4 (by push_cast; linarith) (by push_cast; linarith)
      · rw [ite_eq_right hi]
        have h3 := abs_le.1 (h i hi)
        exact exists_step (-2) 3 (by push_cast; linarith [h3.1]) (by push_cast; linarith [h3.2])
    choose v hv hv' using key
    exact ⟨v, Fintype.mem_piFinset.2 hv, hv'⟩
  · rintro ⟨v, hv, h⟩
    have hv := Fintype.mem_piFinset.1 hv
    have hb : ∀ i (a b : ℤ), v i ∈ Finset.Icc a b → s * a ≤ x i ∧ x i ≤ s * (b + 1) := fun i a b hab => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hab
      have h1' : (a : ℝ) ≤ v i := by exact_mod_cast h1
      have h2' : (v i : ℝ) ≤ b := by exact_mod_cast h2
      exact ⟨(mul_le_mul_of_nonneg_left h1' hs.le).trans (h i).1, (h i).2.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)⟩
    have h0 := hb 0 1 5 (by simpa using hv 0)
    push_cast at h0
    refine ⟨by linarith [h0.1], by linarith [h0.2], fun i hi => ?_⟩
    have h3 := hb i (-2) 1 (by simpa [hi] using hv i)
    push_cast at h3
    exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- `𝖥_k` as a polycube. -/
def escPoly (d : ℕ) [NeZero d] (k : ℕ) : Polycube d :=
  ⟨⟨escF k, isClosed_escF k⟩, ⟨_, escF_eq_cubeUnion k⟩, by
    refine ⟨?_, (convex_escF k).interior.isPreconnected⟩
    have h : S16Esc.pt d (7 / 4) ∈ S16Esc.omg d := by
      refine S16Esc.mem_omg.2 ⟨?_, fun i hi => ?_⟩
      · rw [S16Esc.pt_zero]; norm_num
      · rw [S16Esc.pt_ne _ hi]; norm_num
    exact ⟨_, S16Esc.image_omg_subset k (mem_image_of_mem _ h)⟩⟩

theorem coe_escPoly (k : ℕ) : (escPoly d k : Set (Space d)) = escF k := rfl

theorem isCompact_escQ (k : ℕ) : IsCompact (escQ k : Set (Space d)) := by
  have hc : ∀ i : Fin d, Continuous fun x : Space d => x i := fun i => (EuclideanSpace.proj i).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [escQ, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const (hc 0)).inter ((isClosed_le (hc 0) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (hc i).abs continuous_const))
  · refine (HigherDimLFPP.Osc.isCompact_box (0 : Space d) ((2 : ℝ) ^ k * 2)).isBounded.subset fun x hx i => ?_
    have h := S16Esc.escQ_subset k hx i
    rw [PiLp.zero_apply, sub_zero]
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

end Poly

/-! ### The choice of the points -/

/-- Points with a small sum, from the averages. -/
theorem exists_chain (μ : ℕ → Measure (Space d)) [∀ k, IsProbabilityMeasure (μ k)] {F : ℕ → Finset (Space d)}
    (hF : ∀ k, μ k (F k : Set (Space d))ᶜ = 0) (f : ℕ → Space d → Space d → ℝ≥0∞) {B : ℝ≥0∞}
    (h : ∑' k, ∫⁻ x, ∫⁻ y, f k x y ∂μ (k + 1) ∂μ k ≤ B) :
    ∃ x : ℕ → Space d, (∀ k, x k ∈ F k) ∧ ∑' k, f k (x k) (x (k + 1)) ≤ B := by
  classical
  let g : ℕ → Space d × Space d → ℝ≥0∞ := fun k => ((F k ×ˢ F (k + 1) : Finset (Space d × Space d)) : Set (Space d × Space d)).indicator fun p => f k p.1 p.2
  have hg : ∀ k, Measurable (g k) := fun k => by
    refine (measurable_const (a := (0 : ℝ≥0∞))).measurable_of_countable_ne ((F k ×ˢ F (k + 1)).countable_toSet.mono fun p hp => ?_)
    by_contra hn
    exact hp (indicator_of_notMem hn _).symm
  let ν := Measure.infinitePi μ
  have hpair : ∀ k, ν.map (fun x => (x k, x (k + 1))) = (μ k).prod (μ (k + 1)) := fun k => by
    have h1 := (iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id).indepFun (show k ≠ k + 1 by omega)
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable (measurable_pi_apply (k + 1)).aemeasurable).1 h1
    rwa [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h2
  have hm : ∀ k, Measurable fun x : ℕ → Space d => g k (x k, x (k + 1)) := fun k =>
    (hg k).comp ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
  have hint : ∫⁻ x, ∑' k, g k (x k, x (k + 1)) ∂ν ≤ B := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans h
    rw [← lintegral_map (hg k) ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))), hpair, lintegral_prod _ (hg k).aemeasurable]
    exact lintegral_mono fun x => lintegral_mono fun y => indicator_le_self _ _ _
  have hs : Measurable fun x : ℕ → Space d => ∑' k, g k (x k, x (k + 1)) := Measurable.tsum hm
  have hae : ∀ᵐ x ∂ν, ∀ k, x k ∈ F k := ae_all_iff.2 fun k =>
    (measurePreserving_eval_infinitePi μ k).quasiMeasurePreserving.ae (mem_ae_iff.2 (hF k) : ∀ᵐ x ∂μ k, x ∈ (F k : Set (Space d)))
  obtain ⟨x, hx, hx'⟩ := exists_notMem_null_le_lintegral hs.aemeasurable (ae_iff.1 hae)
  have hx : ∀ k, x k ∈ F k := not_not.1 hx
  refine ⟨x, hx, le_trans (le_of_eq (tsum_congr fun k => ?_)) (hx'.trans hint)⟩
  exact (indicator_of_mem (Finset.mem_coe.2 (Finset.mk_mem_product (hx k) (hx (k + 1)))) fun p : Space d × Space d => f k p.1 p.2).symm

/-! ### Events which occur infinitely often -/

theorem measure_eventually_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Set Ω} {δ : ℝ≥0∞} (h : ∀ n, P (A n)ᶜ ≤ δ) :
    P {ω | ¬ ∃ᶠ n in atTop, ω ∈ A n} ≤ δ := by
  have e : {ω | ¬ ∃ᶠ n in atTop, ω ∈ A n} = ⋃ N : ℕ, ⋂ n ≥ N, (A n)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, not_frequently, eventually_atTop, mem_iUnion, mem_iInter, mem_compl_iff]
  have hm : Monotone fun N : ℕ => ⋂ n ≥ N, (A n)ᶜ := fun N N' hN => biInter_subset_biInter_left fun n hn => hN.trans hn
  rw [e, hm.measure_iUnion]
  exact iSup_le fun N => (measure_mono (biInter_subset_of_mem (show N ≥ N from le_rfl))).trans (h N)

/-! ### Measurability of the averages -/

/-- Averages for tilted measures with finite support are measurable functions of the field and the costs. -/
theorem measurable_average {Ω : Type*} [MeasurableSpace Ω] {ν₁ ν₂ : Measure (Space d)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {F₁ F₂ : Finset (Space d)} (h₁ : ν₁ (F₁ : Set (Space d))ᶜ = 0) (h₂ : ν₂ (F₂ : Set (Space d))ᶜ = 0) (b : ℝ) {H : Ω → C(Space d, ℝ)}
    (hH : Measurable H) {f : Ω → Space d → Space d → ℝ≥0∞} (hf : ∀ x y, Measurable fun ω => f ω x y) :
    Measurable fun ω => ∫⁻ x, ∫⁻ y, f ω x y ∂(ν₂.tilted fun u => -b * H ω u) ∂(ν₁.tilted fun u => -b * H ω u) := by
  simp only [lintegral_tilted_finsupp h₁ b 0, lintegral_tilted_finsupp h₂ b 0]
  have hW : ∀ x, Measurable fun ω => tiltW b 0 (H ω) x := fun x => (measurable_tiltW b 0 x).comp hH
  have h1 := (measurable_tiltM b 0 h₁).comp hH
  have h2 := (measurable_tiltM b 0 h₂).comp hH
  exact Finset.measurable_sum _ fun x _ => (((hW x).mul h1.inv).mul
    (Finset.measurable_sum _ fun y _ => (((hW y).mul h2.inv).mul (hf x y)).const_mul _)).const_mul _

end NonposCharge.Proofs.S16Esp
