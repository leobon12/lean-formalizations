import Mathlib

/-!
# Radius integrals of antitone functions: (9.4) (blueprint B §5.2; packet MB-3)

Source: [MC] §9 ((9.4)); blueprint `blueprint/B.md` §5.2 ("(9.4)").

* `setLIntegral_comp_mul_left`: `∫_{[c a, c b]} g = c ∫_{[a, b]} g(c u) du` (`c > 0`);
* **(9.4)** `lintegral_Icc_le_comp_mul`: for every antitone `g : ℝ → [0, ∞]` and `η ≥ 0`,
  `∫_1^2 g(u) du ≤ ∫_1^2 g((1+η)u) du + 2η g(1)` — the subtraction-free form of
  `∫_1^2 [k(uε) − k((1+η)uε)] du ≤ 2η k(ε)` (apply it to `g(u) = k(uε)`);
* `lintegral_Icc_le_of_antitone`: `∫_1^2 g ≤ g(1)` (unit length).

The blueprint's second form `∫_1^2 [k((u−2η)ε) − k(uε)] du ≤ 2η k(ε/2)` is not needed: the consumer (one large child in
(9.5)) uses `(u − 2η) ≥ (1 − 2η) u` for `u ≥ 1` and the first form at the base point `(1 − 2η) ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

/-- Change of variables `v = c u` on intervals (`c > 0`). -/
theorem setLIntegral_comp_mul_left {g : ℝ → ℝ≥0∞} (hg : Measurable g) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫⁻ u in Icc a b, g (c * u) = ENNReal.ofReal c⁻¹ * ∫⁻ v in Icc (c * a) (c * b), g v := by
  have hmap := Real.map_volume_mul_left hc.ne'
  have hpre : (fun x : ℝ => c * x) ⁻¹' Icc (c * a) (c * b) = Icc a b := by
    ext u
    simp only [mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left h2 hc⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le⟩
  have h := setLIntegral_map (μ := volume) (measurableSet_Icc (a := c * a) (b := c * b)) hg
    (measurable_const_mul c)
  rw [hpre, hmap, Measure.restrict_smul, lintegral_smul_measure] at h
  rw [← h, abs_of_pos (inv_pos.2 hc), smul_eq_mul]

/-- `∫_1^2 g ≤ g(1)` for antitone `g`. -/
theorem lintegral_Icc_le_of_antitone {g : ℝ → ℝ≥0∞} (hg : Antitone g) :
    ∫⁻ u in Icc (1 : ℝ) 2, g u ≤ g 1 := by
  calc ∫⁻ u in Icc (1 : ℝ) 2, g u ≤ ∫⁻ _ in Icc (1 : ℝ) 2, g 1 :=
        setLIntegral_mono measurable_const fun u hu => hg hu.1
    _ = g 1 := by rw [setLIntegral_const, Real.volume_Icc]; norm_num

/-- **(9.4)**, subtraction-free form: for antitone `g ≥ 0` and `η ≥ 0`,
`∫_1^2 g(u) du ≤ ∫_1^2 g((1+η)u) du + 2η g(1)`. -/
theorem lintegral_Icc_le_comp_mul {g : ℝ → ℝ≥0∞} (hg : Antitone g) {η : ℝ} (hη : 0 ≤ η) :
    ∫⁻ u in Icc (1 : ℝ) 2, g u ≤
      (∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u)) + ENNReal.ofReal (2 * η) * g 1 := by
  have hgm : Measurable g := hg.measurable
  have hc : (0 : ℝ) < 1 + η := by linarith
  set X := ∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u) with hX
  have hX1 : X ≤ g 1 := by
    have h1 := lintegral_Icc_le_of_antitone (g := fun u => g ((1 + η) * u))
      fun u v huv => hg (mul_le_mul_of_nonneg_left huv hc.le)
    exact h1.trans (hg (by linarith : (1 : ℝ) ≤ (1 + η) * 1))
  -- the substitution `v = (1 + η) u`
  have hsub : ∫⁻ v in Icc (1 + η) (2 * (1 + η)), g v = ENNReal.ofReal (1 + η) * X := by
    rw [hX, setLIntegral_comp_mul_left hgm hc 1 2, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
      mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul, mul_one, mul_comm]
  -- split `[1, 2] ⊆ [1, 1 + η] ∪ [1 + η, 2(1 + η)]`
  have hsplit : Icc (1 : ℝ) 2 ⊆ Icc 1 (1 + η) ∪ Icc (1 + η) (2 * (1 + η)) := by
    intro u hu
    by_cases h : u ≤ 1 + η
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr ⟨(not_le.1 h).le, by linarith [hu.2]⟩
  have hfirst : ∫⁻ u in Icc (1 : ℝ) (1 + η), g u ≤ ENNReal.ofReal η * g 1 := by
    calc ∫⁻ u in Icc (1 : ℝ) (1 + η), g u ≤ ∫⁻ _ in Icc (1 : ℝ) (1 + η), g 1 :=
          setLIntegral_mono measurable_const fun u hu => hg hu.1
      _ = ENNReal.ofReal η * g 1 := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring
  calc ∫⁻ u in Icc (1 : ℝ) 2, g u
      ≤ ∫⁻ u in Icc 1 (1 + η) ∪ Icc (1 + η) (2 * (1 + η)), g u := lintegral_mono_set hsplit
    _ ≤ (∫⁻ u in Icc (1 : ℝ) (1 + η), g u) + ∫⁻ v in Icc (1 + η) (2 * (1 + η)), g v :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal η * g 1 + ENNReal.ofReal (1 + η) * X := by rw [hsub]; exact add_le_add hfirst le_rfl
    _ = X + (ENNReal.ofReal η * g 1 + ENNReal.ofReal η * X) := by
        rw [ENNReal.ofReal_add zero_le_one hη, ENNReal.ofReal_one, add_mul, one_mul]; ring
    _ ≤ X + (ENNReal.ofReal η * g 1 + ENNReal.ofReal η * g 1) :=
        add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hX1 _))
    _ = X + ENNReal.ofReal (2 * η) * g 1 := by
        rw [← add_mul, ← ENNReal.ofReal_add hη hη]; ring_nf
    _ = (∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u)) + ENNReal.ofReal (2 * η) * g 1 := by rw [hX]

end MinkowskiContent.Toll
