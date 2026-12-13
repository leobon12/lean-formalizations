import CriticalCase.MK.Crit.Good
import MinkowskiContent.Boundary.Cubes
import MinkowskiContent.Moments.Scale

/-!
# KTH-1, part 2: the killed tree height (6.6) (packet P-MK-KTH-1)

Source: MK §6.2, l. 733–785 (`source/minkowski-content-2026-11-24.txt`); blueprint `blueprint/MK-B.md` §3.4, Steps 1–7;
graph nodes `MK:eq6.6`, `#tree-iteration`, `#skeleton-moment`, `#subtree-moment`, `#nonroot-vertices`, `#root-vertex`,
`#infinite-depth`, `MK:eq6.7`. Everything is m-adic (decision A8).

* `treeG`: the tree recursion of `treeHtM` with arbitrary goodness sets and lengths (`treeHtM_eq_treeG`), with its
  transport lemma `treeG_shift_le` (the rescaled subtree), monotonicity and measurability.
* `rpow_add_le`: the deterministic power inequality `(w + M)^q ≤ M^q + C_q (w^q + w M^{q-1})` (Bernoulli).
* `exists_uniform_skelLenM_moment`: (6.1) with a constant chosen before the white-noise space (law transfer through
  `MinkowskiContent.Field.map_fieldX`).
* `ae_treeHtM_le_rescaled`: (6.7), the a.s. comparison of the subtree of a vertex with the tree of the rescaled fine copy
  `vertexWN` at barrier `y + O` (from the CH-VER identity `FBAt`).
* `lintegral_vtermG_le`: the per-vertex bound (non-root vertices): the random barrier is rounded up to `⌈y + O⌉` and frozen
  piece by piece (independence of `filt` and `fineSigma`), then Hölder and the depth-`N` bound.
* `lintegral_subtree_le`, `sum_vmax_le`: the tree iteration summed over levels and fed to (GS) along the worst vertex of
  each level; `depthBound_succ`: the root step (no one-step tilt); `exists_K_fixed`: the closing constant.
* `lintegral_treeHtInfM_rpow_le_core` (every admissible `q`) and the conditional KTH-1 headline
  `lintegral_treeHtInfM_rpow_le_of` (rule D-6: modulo the GS, PAR and CH-VER headline statements).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube openCube)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX filt fineSigma wnScale fineShift)
open MinkowskiContent.Coarse (chi)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## The generic tree functional -/

section TreeG

variable {Ω : Type*}

/-- The tree recursion of `treeHtM` with arbitrary goodness sets `G` and lengths `L`. -/
def treeG (m : ℕ) (G : ℕ → (Fin d → ℕ) → Set Ω) (L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞) :
    ℕ → ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞
  | 0, n, k, ω => (G n k).indicator (L n k) ω
  | N + 1, n, k, ω => (G n k).indicator (fun ω => L n k ω +
      ⨆ e : Fin d → Fin m, treeG m G L N (n + 1) (fun i => m * k i + e i) ω) ω

theorem treeG_zero (m : ℕ) (G : ℕ → (Fin d → ℕ) → Set Ω) (L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞) (n : ℕ)
    (k : Fin d → ℕ) (ω : Ω) : treeG m G L 0 n k ω = (G n k).indicator (L n k) ω := rfl

theorem treeG_succ (m : ℕ) (G : ℕ → (Fin d → ℕ) → Set Ω) (L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞) (N n : ℕ)
    (k : Fin d → ℕ) (ω : Ω) : treeG m G L (N + 1) n k ω = (G n k).indicator (fun ω => L n k ω +
      ⨆ e : Fin d → Fin m, treeG m G L N (n + 1) (fun i => m * k i + e i) ω) ω := rfl

/-- **Monotonicity** (pointwise in `ω`): larger goodness sets and larger lengths give a larger tree. -/
theorem treeG_mono {m : ℕ} {G G' : ℕ → (Fin d → ℕ) → Set Ω} {L L' : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞} {ω : Ω}
    (hG : ∀ n k, ω ∈ G n k → ω ∈ G' n k) (hL : ∀ n k, L n k ω ≤ L' n k ω) :
    ∀ N n k, treeG m G L N n k ω ≤ treeG m G' L' N n k ω := by
  intro N
  induction N with
  | zero =>
    intro n k
    simp only [treeG_zero, indicator]
    by_cases h : ω ∈ G n k
    · simp only [h, ite_true, hG n k h]; exact hL n k
    · simp only [h, ite_false]; exact zero_le
  | succ N ih =>
    intro n k
    simp only [treeG_succ, indicator]
    by_cases h : ω ∈ G n k
    · simp only [h, ite_true, hG n k h]
      exact add_le_add (hL n k) (iSup_mono fun e => ih _ _)
    · simp only [h, ite_false]; exact zero_le

/-- **Equality** (pointwise in `ω`) for equal goodness and equal lengths at `ω`. -/
theorem treeG_congr {m : ℕ} {G G' : ℕ → (Fin d → ℕ) → Set Ω} {L L' : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞} {ω : Ω}
    (hG : ∀ n k, ω ∈ G n k ↔ ω ∈ G' n k) (hL : ∀ n k, L n k ω = L' n k ω) (N n : ℕ) (k : Fin d → ℕ) :
    treeG m G L N n k ω = treeG m G' L' N n k ω :=
  le_antisymm (treeG_mono (fun n k => (hG n k).1) (fun n k => (hL n k).le) N n k)
    (treeG_mono (fun n k => (hG n k).2) (fun n k => (hL n k).ge) N n k)

/-- **Monotone in the depth.** -/
theorem treeG_le_succ {m : ℕ} (G : ℕ → (Fin d → ℕ) → Set Ω) (L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞) (ω : Ω) :
    ∀ N n k, treeG m G L N n k ω ≤ treeG m G L (N + 1) n k ω := by
  intro N
  induction N with
  | zero =>
    intro n k
    simp only [treeG_zero, treeG_succ, indicator]
    split_ifs
    · exact le_self_add
    · exact le_rfl
  | succ N ih =>
    intro n k
    rw [treeG_succ, treeG_succ m G L (N + 1)]
    simp only [indicator]
    split_ifs
    · exact add_le_add le_rfl (iSup_mono fun e => ih _ _)
    · exact le_rfl

/-- Children of descendants are descendants: `m e + e' ∈ gen (j+1)` for `e ∈ gen j`, `e' < m`. -/
theorem treeG_child_mem_gen {m : ℕ} {j : ℕ} {e : Fin d → ℕ} (he : e ∈ Scale.gen d m j) (e' : Fin d → Fin m) :
    (fun i => m * e i + e' i) ∈ Scale.gen d m (j + 1) := by
  rw [Scale.mem_gen] at he ⊢
  intro i
  have h1 := he i
  have h2 := (e' i).2
  calc m * e i + e' i < m * e i + m := by omega
    _ = m * (e i + 1) := by ring
    _ ≤ m * m ^ j := Nat.mul_le_mul_left _ h1
    _ = m ^ (j + 1) := by ring

/-- **Transport of a subtree** (pointwise in `ω`): if every descendant `(n + j, m^j k + e)` of `(n, k)` that is
`G₁`-good is `G₂`-good at `(j, e)` and its `L₁`-length is at most `c` times the `L₂`-length of `(j, e)`, then the
`(G₁, L₁)`-tree below `(n + j, m^j k + e)` is at most `c` times the `(G₂, L₂)`-tree below `(j, e)`. -/
theorem treeG_shift_le {m : ℕ} {G₁ G₂ : ℕ → (Fin d → ℕ) → Set Ω} {L₁ L₂ : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞}
    {ω : Ω} {c : ℝ≥0∞} (n : ℕ) (k : Fin d → ℕ)
    (hG : ∀ j e, e ∈ Scale.gen d m j → ω ∈ G₁ (n + j) (fun i => m ^ j * k i + e i) → ω ∈ G₂ j e)
    (hL : ∀ j e, e ∈ Scale.gen d m j → L₁ (n + j) (fun i => m ^ j * k i + e i) ω ≤ c * L₂ j e ω) :
    ∀ N j e, e ∈ Scale.gen d m j →
      treeG m G₁ L₁ N (n + j) (fun i => m ^ j * k i + e i) ω ≤ c * treeG m G₂ L₂ N j e ω := by
  intro N
  induction N with
  | zero =>
    intro j e he
    simp only [treeG_zero, indicator]
    by_cases h : ω ∈ G₁ (n + j) (fun i => m ^ j * k i + e i)
    · simp only [h, ite_true, hG j e he h]; exact hL j e he
    · simp only [h, ite_false]; exact zero_le
  | succ N ih =>
    intro j e he
    simp only [treeG_succ, indicator]
    by_cases h : ω ∈ G₁ (n + j) (fun i => m ^ j * k i + e i)
    · simp only [h, ite_true, hG j e he h]
      rw [mul_add, ENNReal.mul_iSup]
      refine add_le_add (hL j e he) (iSup_mono fun e' => ?_)
      have hidx : (fun i => m * (m ^ j * k i + e i) + (e' i : ℕ)) =
          fun i => m ^ (j + 1) * k i + (m * e i + e' i) := by
        funext i; ring
      rw [hidx]
      exact ih (j + 1) _ (treeG_child_mem_gen he e')
    · simp only [h, ite_false]; exact zero_le

end TreeG

section TreeGMeas

variable {Ω : Type*} {m' : MeasurableSpace Ω}

/-- **Measurability** of the generic tree for measurable goodness sets and lengths. -/
theorem measurable_treeG {m : ℕ} {G : ℕ → (Fin d → ℕ) → Set Ω} {L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞}
    (hG : ∀ n k, MeasurableSet (G n k)) (hL : ∀ n k, Measurable (L n k)) :
    ∀ N n k, Measurable (treeG m G L N n k) := by
  intro N
  induction N with
  | zero => intro n k; exact (hL n k).indicator (hG n k)
  | succ N ih =>
    intro n k
    exact ((hL n k).add (Measurable.iSup fun e => ih _ _)).indicator (hG n k)

end TreeGMeas

/-- `treeHtM` is the generic tree with goodness `goodM` and lengths `skelLenM`. -/
theorem treeHtM_eq_treeG [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (γ b : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) :
    ∀ N n k, treeHtM P W γ b D m a N n k =
      treeG m (goodM P W γ b m a) (fun n k ω => skelLenM (D (fieldX P W ω)) m a n k) N n k := by
  intro N
  induction N with
  | zero => intro n k; rfl
  | succ N ih =>
    intro n k
    funext ω
    simp only [treeHtM, treeG_succ, ih]

/-! ## The deterministic power inequality -/

/-- Real form of the power inequality: `(w + M)^q ≤ M^q + q 2^{q-1} (w^q + w M^{q-1})` for `q > 1`, `w, M ≥ 0`. -/
theorem real_rpow_add_le {q : ℝ} (hq : 1 < q) {w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M) :
    (w + M) ^ q ≤ M ^ q + q * 2 ^ (q - 1) * (w ^ q + w * M ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  rcases hw.eq_or_lt with hw0 | hwpos
  · subst hw0
    rw [zero_add, Real.zero_rpow hq0.ne', zero_mul, add_zero, mul_zero, add_zero]
  set S := w + M with hS
  have hSpos : 0 < S := by linarith
  -- Bernoulli: `S^q - q w S^{q-1} ≤ M^q`
  have hbern := one_add_mul_self_le_rpow_one_add (s := -w / S) (by
    rw [neg_div, neg_le_neg_iff, div_le_one hSpos]; linarith) hq.le
  have h1 : 1 + -w / S = M / S := by field_simp; ring
  rw [h1, Real.div_rpow hM hSpos.le] at hbern
  have hSq : 0 < S ^ q := Real.rpow_pos_of_pos hSpos q
  have hSq1 : S ^ q = S * S ^ (q - 1) := by
    rw [← Real.rpow_one_add' hSpos.le (by linarith)]; ring_nf
  have hkey : S ^ q ≤ M ^ q + q * w * S ^ (q - 1) := by
    have h2 := mul_le_mul_of_nonneg_right hbern hSq.le
    rw [div_mul_cancel₀ _ hSq.ne'] at h2
    have h3 : (1 + q * (-w / S)) * S ^ q = S ^ q - q * w * S ^ (q - 1) := by
      rw [hSq1]; field_simp; ring
    linarith
  -- `S^{q-1} ≤ 2^{q-1} (w^{q-1} + M^{q-1})`
  have hmax : S ≤ 2 * max w M := by rw [hS]; linarith [le_max_left w M, le_max_right w M]
  have hS1 : S ^ (q - 1) ≤ 2 ^ (q - 1) * (w ^ (q - 1) + M ^ (q - 1)) := by
    calc S ^ (q - 1) ≤ (2 * max w M) ^ (q - 1) := Real.rpow_le_rpow hSpos.le hmax hq1
      _ = 2 ^ (q - 1) * (max w M) ^ (q - 1) := Real.mul_rpow (by norm_num) (le_max_of_le_left hw)
      _ ≤ 2 ^ (q - 1) * (w ^ (q - 1) + M ^ (q - 1)) := by
        gcongr
        rcases le_total w M with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg hw (q - 1)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hM (q - 1)]
  have hww : w * w ^ (q - 1) = w ^ q := by
    rw [← Real.rpow_one_add' hw (by linarith)]
    congr 1; ring
  have h2pos : (0 : ℝ) ≤ 2 ^ (q - 1) := Real.rpow_nonneg (by norm_num) _
  calc (w + M) ^ q = S ^ q := rfl
    _ ≤ M ^ q + q * w * S ^ (q - 1) := hkey
    _ ≤ M ^ q + q * w * (2 ^ (q - 1) * (w ^ (q - 1) + M ^ (q - 1))) := by gcongr
    _ = M ^ q + q * 2 ^ (q - 1) * (w * w ^ (q - 1) + w * M ^ (q - 1)) := by ring
    _ = M ^ q + q * 2 ^ (q - 1) * (w ^ q + w * M ^ (q - 1)) := by rw [hww]

/-- **The power inequality** (MK l. 764–765) in `[0, ∞]`: `(w + M)^q ≤ M^q + C_q (w^q + w M^{q-1})`,
`C_q = q 2^{q-1}`, for `q > 1`. The coefficient of `M^q` is exactly one. -/
theorem rpow_add_le {q : ℝ} (hq : 1 < q) (w M : ℝ≥0∞) :
    (w + M) ^ q ≤ M ^ q + ENNReal.ofReal (q * 2 ^ (q - 1)) * (w ^ q + w * M ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hC : 0 < q * 2 ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos (by norm_num) _)
  rcases eq_or_ne w ⊤ with hw | hw
  · subst hw
    rw [top_add, ENNReal.top_rpow_of_pos hq0, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne', add_top]
  rcases eq_or_ne M ⊤ with hM | hM
  · subst hM
    rw [add_top, ENNReal.top_rpow_of_pos hq0, top_add]
  obtain ⟨w', hw', rfl⟩ : ∃ w', 0 ≤ w' ∧ w = ENNReal.ofReal w' :=
    ⟨w.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hw).symm⟩
  obtain ⟨M', hM', rfl⟩ : ∃ M', 0 ≤ M' ∧ M = ENNReal.ofReal M' :=
    ⟨M.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hM).symm⟩
  have h := real_rpow_add_le hq hw' hM'
  rw [← ENNReal.ofReal_add hw' hM', ENNReal.ofReal_rpow_of_nonneg (add_nonneg hw' hM') hq0.le,
    ENNReal.ofReal_rpow_of_nonneg hM' hq0.le, ENNReal.ofReal_rpow_of_nonneg hw' hq0.le,
    ENNReal.ofReal_rpow_of_nonneg hM' hq1.le, ← ENNReal.ofReal_mul hw',
    ← ENNReal.ofReal_add (Real.rpow_nonneg hw' _) (mul_nonneg hw' (Real.rpow_nonneg hM' _)),
    ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hM' _)
      (mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg hw' _) (mul_nonneg hw' (Real.rpow_nonneg hM' _))))]
  exact ENNReal.ofReal_le_ofReal h

/-! ## Borel versions and measurability -/

/-- Borel versions of the skeleton lengths on length metrics (`Boundary.exists_measurable_diamIn`). -/
theorem exists_skelB {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) :
    ∃ Φ : ℕ → (Fin d → ℕ) → ContMetric d → ℝ≥0∞, (∀ n k, Measurable (Φ n k)) ∧
      ∀ n k (D₀ : ContMetric d), D₀.IsLength → skelLenM D₀ m a n k = Φ n k D₀ := by
  have h : ∀ (n : ℕ) (k : Fin d → ℕ), ∃ Φ : ContMetric d → ℝ≥0∞, Measurable Φ ∧
      ∀ D₀ : ContMetric d, D₀.IsLength → skelLenM D₀ m a n k = Φ D₀ := fun n k =>
    Boundary.exists_measurable_diamIn (Scale.isOpen_tripleCube _ _)
      (Toll.skeleton_subset_tripleCube (div_pos one_pos (pow_pos (Nat.cast_pos.2 hm) n)))
  choose Φ hΦ hΦe using h
  exact ⟨Φ, hΦ, hΦe⟩

section Meas

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WN d → Ω → ℝ}

theorem aemeasurable_skelLenM (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 0 < m)
    (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : AEMeasurable (fun ω => skelLenM (D (fieldX P W ω)) m a n k) P :=
  Boundary.aemeasurable_diamIn_fieldX hD hW (Scale.isOpen_tripleCube _ _)
    (Toll.skeleton_subset_tripleCube (div_pos one_pos (pow_pos (Nat.cast_pos.2 hm) n)))

/-- `treeHtM` agrees a.s. with a measurable function (Borel versions of the lengths). -/
theorem aemeasurable_treeHtM (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (γ b : ℝ) {m : ℕ}
    (hm : 0 < m) (a : Fin d → ℝ) (N n : ℕ) (k : Fin d → ℕ) :
    AEMeasurable (treeHtM P W γ b D m a N n k) P := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_skelB hm a
  have hmeas := measurable_treeG (m := m) (G := goodM P W γ b m a)
    (L := fun n k ω => Φ n k (D (fieldX P W ω))) (fun n k => measurableSet_goodM a n k)
    (fun n k => (hΦ n k).comp (hD.measurable.comp (Field.measurable_fieldX hW))) N n k
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [Field.ae_isLength_fieldX hD hW] with ω hω
  rw [treeHtM_eq_treeG]
  exact treeG_congr (fun _ _ => Iff.rfl) (fun n k => (hΦe n k _ hω).symm) N n k

end Meas

/-! ## (6.1) with a constant before the space -/

/-- **(6.1), uniform**: `E[L_root^q] ≤ C` for every white noise and every root corner, with `C` chosen before the
space (law transfer through `Field.map_fieldX`; MK l. 556–563, graph node `MK:eq6.1`, m-adic). -/
theorem exists_uniform_skelLenM_moment [NeZero d] (hd : 2 ≤ d) {ξ γ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {q : ℝ} (hq : 0 < q) (hq' : q < 2 * γ / ξ)
    (hχ : (d : ℝ) - 1 < chi ξ γ q) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ a : Fin d → ℝ, ∫⁻ ω, skelLenM (D (fieldX P W ω)) m a 0 0 ^ q ∂P ≤ ENNReal.ofReal C := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  obtain ⟨C, hC0, hC⟩ := Boundary.exists_lintegral_diamIn_skeleton_le hd hξ hD hW₀ hq hq' hχ hm
  refine ⟨C, hC0, fun {Ω} _ P W hW a => ?_⟩
  have hsk : ∀ D₀ : ContMetric d, skelLenM D₀ m a 0 0 = diamIn D₀ (tripleCube a 1) (Scale.skeleton m a 1) := by
    intro D₀; simp [skelLenM, Scale.subCorner_zero]
  obtain ⟨Φ, hΦ, hΦe⟩ := Boundary.exists_measurable_diamIn (Scale.isOpen_tripleCube a 1)
    (Toll.skeleton_subset_tripleCube (m := m) (a := a) one_pos)
  have key : ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : WN d → Ω' → ℝ), IsWhiteNoise P' W' →
      ∫⁻ ω, skelLenM (D (fieldX P' W' ω)) m a 0 0 ^ q ∂P' = ∫⁻ h, Φ (D h) ^ q ∂(Field.fieldXLaw d) := by
    intro Ω' _ P' W' hW'
    have hf : Measurable fun h : DistRd d => Φ (D h) ^ q := (hΦ.comp hD.measurable).pow_const q
    rw [← Field.map_fieldX hW', lintegral_map hf (Field.measurable_fieldX hW')]
    refine lintegral_congr_ae ?_
    filter_upwards [Field.ae_isLength_fieldX hD hW'] with ω hω
    rw [hsk, hΦe _ hω]
  rw [key P W hW, ← key _ _ hW₀]
  refine le_trans (lintegral_mono fun ω => ?_) ((hC a 1 one_pos le_rfl).trans (by rw [Real.one_rpow, mul_one]))
  rw [hsk]
  exact ENNReal.rpow_le_rpow (Scale.diamIn_mono_set _ _
    (Boundary.iUnion_frontier_children_subset_skeleton a zero_le_one hm)) hq.le

/-! ## (6.7): the comparison with the rescaled fine copy -/

section Compare

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WN d → Ω → ℝ}

/-- The rescaled white noise at the vertex `(n, k)`: `W' = W ∘ V_T`, `T u = c_{n,k} + e^{-t_n} u`. -/
abbrev vertexWN (W : WN d → Ω → ℝ) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : WN d → Ω → ℝ :=
  wnScale W (Real.exp_pos (-((n : ℝ) * Real.log m))) (WithLp.toLp 2 (Scale.subCorner a 1 m n k))

/-- The CH-VER identity at the vertex `(n, k)` (an a.s. event). -/
def FBAt (P : Measure Ω) (W : WN d → Ω → ℝ) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
    bandField P (vertexWN W m a n k) s u ω =
      bandField P W ((n : ℝ) * Real.log m + s)
          (WithLp.toLp 2 (Scale.subCorner a 1 m n k) + Real.exp (-((n : ℝ) * Real.log m)) • u) ω -
        bandField P W ((n : ℝ) * Real.log m)
          (WithLp.toLp 2 (Scale.subCorner a 1 m n k) + Real.exp (-((n : ℝ) * Real.log m)) • u) ω

/-- **(6.7)** (MK l. 744–756; graph node `MK:eq6.7`): a.s., for the vertex `(n, k)` with `y = Y^b_{t_n}(c_{n,k})` and
coarse oscillation `O`, the subtree of `(n, k)` (vertex included), at every depth `N`, is at most
`e^{ξ(b − y + O)}` times the tree of the rescaled fine copy `W'` at barrier `y + O`, root corner `0`; the same for the
skeleton length of `(n, k)` itself. -/
theorem ae_treeHtM_le_rescaled (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 ≤ ξ) (hW : IsWhiteNoise P W) {m : ℕ}
    (hm : 1 ≤ m) (b : ℝ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ)
    (hFB : ∀ᵐ ω ∂P, FBAt P W m a n k ω) :
    ∀ᵐ ω ∂P,
      (∀ N, treeHtM P W γ b D m a N n k ω ≤
        ENNReal.ofReal (Real.exp (ξ * (b - height P W γ b ((n : ℝ) * Real.log m)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω +
          oscMax P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) *
        treeHtM P (vertexWN W m a n k) γ (height P W γ b ((n : ℝ) * Real.log m)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω +
          oscMax P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω) D m 0 N 0 0 ω) ∧
      skelLenM (D (fieldX P W ω)) m a n k ≤
        ENNReal.ofReal (Real.exp (ξ * (b - height P W γ b ((n : ℝ) * Real.log m)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω +
          oscMax P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) *
        skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 := by
  have hm0 : 0 < m := hm
  have ht : 0 ≤ (n : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))
  set t : ℝ := (n : ℝ) * Real.log m with htdef
  set z : Rd d := WithLp.toLp 2 (Scale.subCorner a 1 m n k) with hz
  filter_upwards [hFB, Field.ae_internal_scale_recursion hD hW t z, Field.ae_fineShift_eq hW ht z]
    with ω hfb hsc hfs
  set y := height P W γ b t z ω with hy
  set O := oscMax P W t z ω with hO
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * (b - y + O))) with hc
  have hL : ∀ j e, e ∈ Scale.gen d m j → skelLenM (D (fieldX P W ω)) m a (n + j) (fun i => m ^ j * k i + e i) ≤
      c * skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 j e := by
    intro j e he
    refine skelLenM_transfer hm0 a n k j e fun u v => ?_
    have hV : tripleCube (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j) ⊆ treeOscBox d :=
      (Scale.tripleCube_subcube_subset zero_le_one hm0 he).trans tripleCube_unit_subset_treeOscBox
    have hbd : ∀ x ∈ (fun u => Real.exp (-t) • u + z) '' tripleCube (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j),
        |bandField P W t x ω - bandField P W t z ω| ≤ O := by
      rintro x ⟨u, hu, rfl⟩
      dsimp only
      rw [add_comm]
      exact abs_sub_le_oscMax P W t z ω (hV hu)
    have h := (hsc 0 _ (Scale.isOpen_tripleCube _ _) (ξ * (bandField P W t z ω - O))
      (ξ * (bandField P W t z ω + O))
      (fun x hx => by
        have := (abs_le.1 (hbd x hx)).1
        simp only [ContinuousMap.zero_apply, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) hξ)
      (fun x hx => by
        have := (abs_le.1 (hbd x hx)).2
        simp only [ContinuousMap.zero_apply, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) hξ) u v).2
    rw [addFun_zero, hfs] at h
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hc, hy]
    congr 3
    simp only [height]
    ring
  have hG : ∀ j e, e ∈ Scale.gen d m j → ω ∈ goodM P W γ b m a (n + j) (fun i => m ^ j * k i + e i) →
      ω ∈ goodM P (vertexWN W m a n k) γ (y + O) m 0 j e := fun j e he h => goodM_transfer hm a n k hfb he h
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d m 0 := by rw [Scale.gen_zero]; exact Finset.mem_singleton_self 0
  have hk : (fun i => m ^ 0 * k i + (0 : Fin d → ℕ) i) = k := by funext i; simp
  refine ⟨fun N => ?_, ?_⟩
  · have h := treeG_shift_le (G₁ := goodM P W γ b m a) (L₁ := fun n k ω => skelLenM (D (fieldX P W ω)) m a n k)
      (G₂ := goodM P (vertexWN W m a n k) γ (y + O) m 0)
      (L₂ := fun j e ω => skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 j e) n k hG hL N 0 0 h0
    rw [hk, add_zero] at h
    rw [treeHtM_eq_treeG, treeHtM_eq_treeG]
    exact h
  · have h := hL 0 0 h0
    rw [hk, add_zero] at h
    exact h

omit [NeZero d] in
/-- A measurable function a.s. equal to a fine-noise measurable one is fine-noise measurable (completion). -/
theorem measurable_fineSigma_of_ae_eq (t : ℝ) {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable[fineSigma P W t] Y) (hXY : X =ᵐ[P] Y) : Measurable[fineSigma P W t] X := fun B hB => by
  obtain ⟨_, B', hB', hYB⟩ := hY hB
  exact ⟨hX hB, B', hB', (hXY.preimage B).trans hYB⟩

omit [NeZero d] in
/-- **Goodness of the rescaled copy is fine-noise measurable** (`𝒢_{t_n}`), at every barrier `β`. -/
theorem measurableSet_goodM_vertexWN (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ)
    (k : Fin d → ℕ) (hFB : ∀ᵐ ω ∂P, FBAt P W m a n k ω) (γ β : ℝ) (j : ℕ) (e : Fin d → ℕ) :
    MeasurableSet[fineSigma P W ((n : ℝ) * Real.log m)] (goodM P (vertexWN W m a n k) γ β m 0 j e) := by
  have ht : 0 ≤ (n : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))
  refine measurableSet_goodM_of 0 j e fun _ _ _ s _ u => ?_
  rcases le_or_gt s 0 with hs | hs
  · have e0 : height P (vertexWN W m a n k) γ β s u = fun _ => β + γ * s := by
      funext ω; simp only [height, ConformalDimension.Chaos.bandField_of_nonpos hs, sub_zero]
    rw [e0]; exact measurable_const
  · refine measurable_const.sub (measurable_fineSigma_of_ae_eq _ (Field.measurable_bandField s u)
      (Field.measurable_bandField_sub_fineSigma hW ht (t := (n : ℝ) * Real.log m + s) (by linarith)
        (WithLp.toLp 2 (Scale.subCorner a 1 m n k) + Real.exp (-((n : ℝ) * Real.log m)) • u)) ?_)
    filter_upwards [hFB] with ω hω
    exact hω s hs.le u

end Compare

/-! ## Tree iteration (MK l. 712–743, graph node `MK:eq6.6#tree-iteration`) -/

section Iter

variable {Ω : Type*} {m : ℕ} {G : ℕ → (Fin d → ℕ) → Set Ω} {L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞}

/-- The vertex term `1_G ((c₀ L)^q + c₀ L (c₀ H)^{q-1})` of the tree iteration, `H` the depth-`N` subtree. -/
def vtermG (m : ℕ) (G : ℕ → (Fin d → ℕ) → Set Ω) (L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞) (c₀ : ℝ≥0∞) (q : ℝ)
    (N n : ℕ) (k : Fin d → ℕ) (ω : Ω) : ℝ≥0∞ :=
  (G n k).indicator (fun ω => (c₀ * L n k ω) ^ q + c₀ * L n k ω * (c₀ * treeG m G L N n k ω) ^ (q - 1)) ω

theorem one_le_cq {q : ℝ} (hq : 1 < q) : 1 ≤ ENNReal.ofReal (q * 2 ^ (q - 1)) := by
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 : ℝ) ≤ 2 ^ (q - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  nlinarith

theorem treeG_zero_rpow_le {q : ℝ} (hq : 1 < q) (c₀ : ℝ≥0∞) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) :
    (c₀ * treeG m G L 0 n k ω) ^ q ≤ ENNReal.ofReal (q * 2 ^ (q - 1)) * vtermG m G L c₀ q 0 n k ω := by
  have hq0 : 0 < q := by linarith
  by_cases hω : ω ∈ G n k
  · simp only [vtermG, treeG_zero, Set.indicator_of_mem hω]
    calc (c₀ * L n k ω) ^ q ≤ 1 * ((c₀ * L n k ω) ^ q + c₀ * L n k ω * (c₀ * L n k ω) ^ (q - 1)) := by
          rw [one_mul]; exact le_self_add
      _ ≤ _ := by gcongr; exact one_le_cq hq
  · simp only [treeG_zero, Set.indicator_of_notMem hω, mul_zero, ENNReal.zero_rpow_of_pos hq0, zero_le]

theorem treeG_succ_rpow_le {q : ℝ} (hq : 1 < q) (c₀ : ℝ≥0∞) (N n : ℕ) (k : Fin d → ℕ) (ω : Ω) :
    (c₀ * treeG m G L (N + 1) n k ω) ^ q ≤
      ∑ e : Fin d → Fin m, (c₀ * treeG m G L N (n + 1) (fun i => m * k i + e i) ω) ^ q +
        ENNReal.ofReal (q * 2 ^ (q - 1)) * vtermG m G L c₀ q (N + 1) n k ω := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  by_cases hω : ω ∈ G n k
  · have hT : treeG m G L (N + 1) n k ω =
        L n k ω + ⨆ e : Fin d → Fin m, treeG m G L N (n + 1) (fun i => m * k i + e i) ω := by
      rw [treeG_succ, Set.indicator_of_mem hω]
    simp only [vtermG, Set.indicator_of_mem hω]
    rw [hT, mul_add]
    refine (rpow_add_le hq _ _).trans (add_le_add ?_ ?_)
    · rw [ENNReal.mul_iSup]
      refine (MinkowskiContent.Moments.iSup_rpow_le_tsum _ hq0).trans (le_of_eq ?_)
      exact tsum_fintype _
    · gcongr
      exact le_add_self
  · have hT : treeG m G L (N + 1) n k ω = 0 := by rw [treeG_succ, Set.indicator_of_notMem hω]
    rw [hT, mul_zero, ENNReal.zero_rpow_of_pos hq0]
    exact zero_le

end Iter

/-- Monotonicity of the m-adic tree in the barrier. -/
theorem treeHtM_mono_barrier [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (γ : ℝ) {β β' : ℝ} (hββ : β ≤ β') (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) (N n : ℕ)
    (k : Fin d → ℕ) (ω : Ω) : treeHtM P W γ β D m a N n k ω ≤ treeHtM P W γ β' D m a N n k ω := by
  rw [treeHtM_eq_treeG, treeHtM_eq_treeG]
  exact treeG_mono (fun n k h => goodM_mono_barrier hββ a n k h) (fun _ _ => le_rfl) N n k

theorem treeHtM_mono_depth [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (γ b : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) :
    Monotone fun N => treeHtM P W γ b D m a N n k ω := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [treeHtM_eq_treeG]
  exact treeG_le_succ _ _ ω N n k

/-- The real inequality behind the per-vertex bound: on the piece `⌈y + O⌉ = j`, the moment factor of the rescaled tree
at barrier `j` is absorbed into `Λ e^{-γα y} e^{2qξ O}` (`γα = ξ + γ(q-1)/q`). -/
theorem vertex_real_le {q ξ γ CL K y O j : ℝ} (hq : 1 < q) (hξ : 0 < ξ) (hγ : 0 < γ) (hqξ : γ ≤ q * ξ)
    (hCL : 0 ≤ CL) (hK : 0 ≤ K) (hy : 0 ≤ y) (hO : 0 ≤ O) (hj2 : j ≤ y + O + 1) :
    Real.exp (q * ξ * (O - y)) * (CL + CL ^ (1 / q) * (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ^ ((q - 1) / q)) ≤
      (CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) *
        (Real.exp (-((ξ + γ * ((q - 1) / q)) * y)) * Real.exp (2 * q * ξ * O)) := by
  set θ := (q - 1) / q with hθdef
  have hq0 : 0 < q := by linarith
  have hθq : θ * q = q - 1 := by rw [hθdef]; field_simp
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hq0.le
  have he : Real.exp (q * ξ * j) * K * Real.exp (-(γ * j)) = K * Real.exp ((q * ξ - γ) * j) := by
    rw [mul_comm (Real.exp _) K, mul_assoc, ← Real.exp_add]; ring_nf
  rw [he, Real.mul_rpow hK (Real.exp_pos _).le, ← Real.exp_mul]
  have hc : 0 ≤ CL ^ (1 / q) * K ^ θ := mul_nonneg (Real.rpow_nonneg hCL _) (Real.rpow_nonneg hK _)
  have h1 : q * ξ * (O - y) ≤ -((ξ + γ * θ) * y) + 2 * q * ξ * O := by
    have : 0 ≤ θ * (q * ξ - γ) * y := mul_nonneg (mul_nonneg hθ0 (by linarith)) hy
    have h3 : θ * q * ξ * y = (q - 1) * ξ * y := by rw [hθq]
    nlinarith [mul_nonneg hξ.le hO, mul_nonneg hq0.le (mul_nonneg hξ.le hO)]
  have h2 : q * ξ * (O - y) + (q * ξ - γ) * j * θ ≤ (q - 1) * ξ + (-((ξ + γ * θ) * y) + 2 * q * ξ * O) := by
    have hj' : θ * (q * ξ - γ) * j ≤ θ * (q * ξ - γ) * (y + O + 1) :=
      mul_le_mul_of_nonneg_left hj2 (mul_nonneg hθ0 (by linarith))
    have h3 : θ * q * ξ * y = (q - 1) * ξ * y := by rw [hθq]
    have h4 : θ * q * ξ * O = (q - 1) * ξ * O := by rw [hθq]
    have h5 : θ * q * ξ = (q - 1) * ξ := by rw [hθq]
    nlinarith [mul_nonneg hξ.le hO, mul_nonneg (mul_nonneg hθ0 hγ.le) hO, mul_nonneg hθ0 hγ.le]
  calc Real.exp (q * ξ * (O - y)) * (CL + CL ^ (1 / q) * (K ^ θ * Real.exp ((q * ξ - γ) * j * θ)))
      = CL * Real.exp (q * ξ * (O - y)) +
          CL ^ (1 / q) * K ^ θ * Real.exp (q * ξ * (O - y) + (q * ξ - γ) * j * θ) := by
        rw [Real.exp_add]; ring
    _ ≤ CL * Real.exp (-((ξ + γ * θ) * y) + 2 * q * ξ * O) +
          CL ^ (1 / q) * K ^ θ * Real.exp ((q - 1) * ξ + (-((ξ + γ * θ) * y) + 2 * q * ξ * O)) := by
        gcongr
    _ = _ := by simp only [Real.exp_add]; ring

/-! ## The per-vertex bound (non-root vertices; MK l. 744–772, graph node `MK:eq6.6#nonroot-vertices`) -/

/-- The depth-`N` bound (6.6) with constant `K`, for every white noise, root corner and barrier `b ≥ 0`. -/
def DepthBound [NeZero d] (ξ γ : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) (q K : ℝ) (N : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
    ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
      ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtM P W γ b D m a N 0 0 ω) ^ q ∂P ≤
        ENNReal.ofReal (K * Real.exp (-(γ * b)))

/-- The uniform (6.1) bound with constant `CL`. -/
def SkelBound [NeZero d] (D : DistRd d → ContMetric d) (m : ℕ) (q CL : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
    ∀ a : Fin d → ℝ, ∫⁻ ω, skelLenM (D (fieldX P W ω)) m a 0 0 ^ q ∂P ≤ ENNReal.ofReal CL

/-- The alive weight of the vertex `(n, k)` fed to (GS): `E[1_{alive} e^{-γα Y} e^{2qξ·osc}]`, `γα = ξ + γ(q-1)/q`. -/
def vweight [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b ξ q : ℝ) (m : ℕ)
    (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω in alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
    ENNReal.ofReal (Real.exp (-((ξ + γ * ((q - 1) / q)) *
        height P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) *
      oscExp P W (2 * q * ξ) (treeOscBox d) ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω ∂P

section Vertex

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

omit [NeZero d] in
/-- Independence of the coarse and fine noise in integrated form (with an a.s. Borel version of the fine factor). -/
theorem lintegral_mul_fine_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (t : ℝ) {f Z ZB : Ω → ℝ≥0∞} (hf : Measurable[filt P W t] f)
    (hZB : Measurable[fineSigma P W t] ZB) (hZ : Z =ᵐ[P] ZB) :
    ∫⁻ ω, f ω * Z ω ∂P = (∫⁻ ω, f ω ∂P) * ∫⁻ ω, Z ω ∂P := by
  have h1 : ∫⁻ ω, f ω * Z ω ∂P = ∫⁻ ω, f ω * ZB ω ∂P := lintegral_congr_ae (hZ.mono fun ω h => by
    show f ω * Z ω = f ω * ZB ω
    rw [h])
  rw [h1, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (Field.filt_le t)
    (Field.fineSigma_le t) (Field.indep_fineSigma_filt hW t).symm hf hZB, lintegral_congr_ae hZ]

/-- **Moment of the rescaled vertex term** (subtree moment, MK l. 757–763): for every white noise and integer barrier
`j`, `E[L^q + L T_j^{q-1}] ≤ C_L + C_L^{1/q} (e^{qξj} K e^{-γj})^{(q-1)/q}` (Hölder and the depth-`N` bound). -/
theorem lintegral_rescaled_le (hD : IsStrongExpMetric d ξ γ D) {q CL K : ℝ} (hq : 1 < q) (hCL : 0 ≤ CL)
    (hK : 0 ≤ K) {m : ℕ} (hm : 0 < m) (hSk : SkelBound D m q CL) {N : ℕ} (hN : DepthBound ξ γ D m q K N)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (j : ℕ) :
    ∫⁻ ω, (skelLenM (D (fieldX P W ω)) m 0 0 0 ^ q +
        skelLenM (D (fieldX P W ω)) m 0 0 0 * treeHtM P W γ j D m 0 N 0 0 ω ^ (q - 1)) ∂P ≤
      ENNReal.ofReal (CL + CL ^ (1 / q) * (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ^ ((q - 1) / q)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  have hLm := aemeasurable_skelLenM hD hW hm 0 0 0
  have hTm := aemeasurable_treeHtM hD hW γ j hm 0 N 0 0
  have h1 : ∫⁻ ω, skelLenM (D (fieldX P W ω)) m 0 0 0 ^ q ∂P ≤ ENNReal.ofReal CL := hSk P W hW 0
  have hE : 0 ≤ Real.exp (q * ξ * j) * K * Real.exp (-(γ * j)) := by positivity
  have h2 : ∫⁻ ω, treeHtM P W γ j D m 0 N 0 0 ω ^ q ∂P ≤
      ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) := by
    have hb' := hN P W hW 0 j (Nat.cast_nonneg j)
    have e : ∀ ω, treeHtM P W γ j D m 0 N 0 0 ω ^ q = ENNReal.ofReal (Real.exp (q * ξ * j)) *
        (ENNReal.ofReal (Real.exp (-(ξ * j))) * treeHtM P W γ j D m 0 N 0 0 ω) ^ q := by
      intro ω
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← mul_assoc,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_add]
      have : q * ξ * j + -(ξ * j) * q = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (Real.exp (q * ξ * j)) * ENNReal.ofReal (K * Real.exp (-(γ * j))) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.conjExponent hq) hLm (hTm.pow_const (q - 1))
  have e2 : ∀ ω, (treeHtM P W γ j D m 0 N 0 0 ω ^ (q - 1)) ^ Real.conjExponent q =
      treeHtM P W γ j D m 0 N 0 0 ω ^ q := by
    intro ω; rw [← ENNReal.rpow_mul]; congr 1; rw [Real.conjExponent]; field_simp
  have e3 : 1 / Real.conjExponent q = (q - 1) / q := by rw [Real.conjExponent]; field_simp
  simp only [e2, e3, Pi.mul_apply] at hH
  rw [lintegral_add_left' (hLm.pow_const q)]
  calc _ ≤ ENNReal.ofReal CL + ENNReal.ofReal CL ^ (1 / q) *
        ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ^ ((q - 1) / q) := by
        refine add_le_add h1 (hH.trans ?_)
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hCL (by positivity), ENNReal.ofReal_rpow_of_nonneg hE (by
          have : 0 ≤ q - 1 := by linarith
          positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg hCL _),
          ← ENNReal.ofReal_add hCL (mul_nonneg (Real.rpow_nonneg hCL _) (Real.rpow_nonneg hE _))]

/-- Fine-noise Borel version of the rescaled vertex term `L'^q + L' T'_j^{q-1}`. -/
theorem exists_fine_version (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ)
    (hFB : ∀ᵐ ω ∂P, FBAt P W m a n k ω) (q : ℝ) (N j : ℕ) :
    ∃ ZB : Ω → ℝ≥0∞, Measurable[fineSigma P W ((n : ℝ) * Real.log m)] ZB ∧
      (fun ω => skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 ^ q +
        skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 *
          treeHtM P (vertexWN W m a n k) γ j D m 0 N 0 0 ω ^ (q - 1)) =ᵐ[P] ZB := by
  have hm0 : 0 < m := hm
  have ht : 0 ≤ (n : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))
  have hW' : IsWhiteNoise P (vertexWN W m a n k) := Field.isWhiteNoise_wnScale hW _ _
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_skelB hm0 (0 : Fin d → ℝ)
  have hFS := Field.measurable_fineShift_fineSigma hW ht (WithLp.toLp 2 (Scale.subCorner a 1 m n k))
  have hLB : ∀ n' k', Measurable[fineSigma P W ((n : ℝ) * Real.log m)]
      (fun ω => Φ n' k' (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) :=
    fun n' k' => (hΦ n' k').comp (hD.measurable.comp hFS)
  have hTB := measurable_treeG (m := m) (fun n' k' => measurableSet_goodM_vertexWN hW hm a n k hFB γ j n' k') hLB N 0 0
  refine ⟨fun ω => Φ 0 0 (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω)) ^ q +
    Φ 0 0 (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω)) *
      treeG m (goodM P (vertexWN W m a n k) γ j m 0) (fun n' k' ω => Φ n' k'
        (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) N 0 0 ω ^ (q - 1),
    ((hLB 0 0).pow_const q).add ((hLB 0 0).mul (hTB.pow_const _)), ?_⟩
  filter_upwards [Field.ae_fineShift_eq hW ht (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
    Field.ae_isLength_fieldX hD hW'] with ω hfs hlen
  have hL0 : ∀ n' k', skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 n' k' =
      Φ n' k' (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω)) := by
    intro n' k'; rw [hfs]; exact hΦe n' k' _ hlen
  have hT : treeHtM P (vertexWN W m a n k) γ j D m 0 N 0 0 ω = treeG m (goodM P (vertexWN W m a n k) γ j m 0)
      (fun n' k' ω => Φ n' k' (D (fineShift P W ((n : ℝ) * Real.log m)
        (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) N 0 0 ω := by
    rw [treeHtM_eq_treeG]; exact treeG_congr (fun _ _ => Iff.rfl) (fun n' k' => hL0 n' k') N 0 0
  simp only [hT, hL0]

/-- **The per-vertex bound** (MK l. 744–772; graph node `MK:eq6.6#nonroot-vertices`): for a non-root vertex `(n, k)`,
`E[1_G ((e^{-ξb}L)^q + e^{-ξb}L (e^{-ξb}H_N)^{q-1})] ≤ Λ · vweight(n, k)` with
`Λ = C_L + C_L^{1/q} K^{(q-1)/q} e^{(q-1)ξ}`, given the depth-`N` bound with constant `K`.  The random barrier
`y + O` of the rescaled copy is rounded up to the integer `⌈y + O⌉` (monotonicity in the barrier) and frozen piece by
piece (independence of `𝓕_{t_n}` and `𝒢_{t_n}`). -/
theorem lintegral_vtermG_le (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ) {q CL K : ℝ} (hq : 1 < q)
    (hqξ : γ ≤ q * ξ) (hCL : 0 ≤ CL) (hK : 0 ≤ K) {m : ℕ} (hm : 2 ≤ m) (hSk : SkelBound D m q CL) {N : ℕ}
    (hN : DepthBound ξ γ D m q K N) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (b : ℝ) (a : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℕ)
    (hFB : ∀ᵐ ω ∂P, FBAt P W m a n k ω) :
    ∫⁻ ω, vtermG m (goodM P W γ b m a) (fun n k ω => skelLenM (D (fieldX P W ω)) m a n k)
        (ENNReal.ofReal (Real.exp (-(ξ * b)))) q N n k ω ∂P ≤
      ENNReal.ofReal (CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) *
        vweight P W γ b ξ q m a n k := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ (n : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hmR.le)
  set t : ℝ := (n : ℝ) * Real.log m with htdef
  set z : Rd d := WithLp.toLp 2 (Scale.subCorner a 1 m n k) with hzdef
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ * b))) with hc₀
  set Λ : ℝ := CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ) with hΛ
  set Lf : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞ := fun n k ω => skelLenM (D (fieldX P W ω)) m a n k with hLf
  set G := goodM P W γ b m a n k with hGdef
  set y : Ω → ℝ := height P W γ b t z with hy
  set O : Ω → ℝ := oscMax P W t z with hO
  set ψ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * (O ω - y ω))) with hψ
  set A : ℕ → Set Ω := fun j => G ∩ (fun ω => ⌈y ω + O ω⌉₊) ⁻¹' {j} with hA
  set V : Ω → ℝ≥0∞ := fun ω => (c₀ * Lf n k ω) ^ q +
    c₀ * Lf n k ω * (c₀ * treeG m (goodM P W γ b m a) Lf N n k ω) ^ (q - 1) with hV
  set Z : ℕ → Ω → ℝ≥0∞ := fun j ω => skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 ^ q +
    skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 *
      treeHtM P (vertexWN W m a n k) γ j D m 0 N 0 0 ω ^ (q - 1) with hZ
  set κ : ℕ → ℝ := fun j => CL + CL ^ (1 / q) * (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ^ ((q - 1) / q)
    with hκ
  set R : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-((ξ + γ * ((q - 1) / q)) * y ω))) *
    oscExp P W (2 * q * ξ) (treeOscBox d) t z ω with hR
  -- measurability
  have hyF : Measurable[filt P W t] y := MinkowskiContent.Filtration.measurable_height_filt hW γ b le_rfl z
  have hOF : Measurable[filt P W t] O := measurable_oscMax_of fun x => Field.measurable_bandField_filt hW le_rfl x
  have hψF : Measurable[filt P W t] ψ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hOF.sub hyF)))
  have hGF : MeasurableSet[filt P W t] G := measurableSet_goodM_filt hW a n k hm1
  have hAF : ∀ j, MeasurableSet[filt P W t] (A j) := fun j =>
    hGF.inter ((Nat.measurable_ceil.comp (hyF.add hOF)) (measurableSet_singleton j))
  have hAm : ∀ j, MeasurableSet (A j) := fun j => Field.filt_le t _ (hAF j)
  have hGm : MeasurableSet G := measurableSet_goodM a n k
  have hGA : (⋃ j, A j) = G := by
    ext ω; simp only [hA, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j hij => Set.disjoint_left.2 fun ω hi hj =>
    hij (hi.2.symm.trans hj.2)
  have hGal : G ⊆ alive P W γ b t z := goodM_subset_alive (by omega) a hn k
  -- (1) the a.s. comparison on each piece
  have hpt : ∀ᵐ ω ∂P, ∀ j, ω ∈ A j → V ω ≤ ψ ω ^ q * Z j ω := by
    filter_upwards [ae_treeHtM_le_rescaled (γ := γ) hD hξ.le hW hm1 b a n k hFB] with ω hω j hj
    obtain ⟨hH, hL⟩ := hω
    have hyO : y ω + O ω ≤ j := by rw [← hj.2]; exact Nat.le_ceil _
    have hc : c₀ * ENNReal.ofReal (Real.exp (ξ * (b - y ω + O ω))) = ψ ω := by
      rw [hc₀, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hL' : c₀ * Lf n k ω ≤ ψ ω * skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 := by
      calc c₀ * Lf n k ω ≤ c₀ * (ENNReal.ofReal (Real.exp (ξ * (b - y ω + O ω))) *
            skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0) := by gcongr
        _ = _ := by rw [← mul_assoc, hc]
    have hH' : c₀ * treeG m (goodM P W γ b m a) Lf N n k ω ≤
        ψ ω * treeHtM P (vertexWN W m a n k) γ j D m 0 N 0 0 ω := by
      rw [← treeHtM_eq_treeG]
      calc c₀ * treeHtM P W γ b D m a N n k ω ≤ c₀ * (ENNReal.ofReal (Real.exp (ξ * (b - y ω + O ω))) *
            treeHtM P (vertexWN W m a n k) γ (y ω + O ω) D m 0 N 0 0 ω) := by gcongr; exact hH N
        _ = ψ ω * treeHtM P (vertexWN W m a n k) γ (y ω + O ω) D m 0 N 0 0 ω := by rw [← mul_assoc, hc]
        _ ≤ _ := by gcongr; exact treeHtM_mono_barrier _ _ _ hyO _ _ _ _ _ _ _
    have hψ0 : ψ ω ≠ 0 := by simp only [hψ, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    have hψt : ψ ω ≠ ⊤ := ENNReal.ofReal_ne_top
    have hψq : ψ ω ^ q = ψ ω * ψ ω ^ (q - 1) := by
      calc ψ ω ^ q = ψ ω ^ ((1 : ℝ) + (q - 1)) := by congr 1; ring
        _ = ψ ω * ψ ω ^ (q - 1) := by rw [ENNReal.rpow_add _ _ hψ0 hψt, ENNReal.rpow_one]
    calc V ω ≤ (ψ ω * skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0) ^ q +
          ψ ω * skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 0 0 *
            (ψ ω * treeHtM P (vertexWN W m a n k) γ j D m 0 N 0 0 ω) ^ (q - 1) := by
          simp only [hV]
          gcongr
      _ = ψ ω ^ q * Z j ω := by
          simp only [hZ]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hψq]
          ring
  -- (2) the moment of each frozen piece
  have hpiece : ∀ j : ℕ, ∫⁻ ω in A j, ψ ω ^ q * Z j ω ∂P ≤ ∫⁻ ω in A j, ψ ω ^ q * ENNReal.ofReal (κ j) ∂P := by
    intro j
    obtain ⟨ZB, hZB, hZae⟩ := exists_fine_version (γ := γ) hD hW hm1 a n k hFB q N j
    have e1 : (A j).indicator (fun ω => ψ ω ^ q * Z j ω) = fun ω => (A j).indicator (fun ω => ψ ω ^ q) ω * Z j ω := by
      funext ω; by_cases h : ω ∈ A j <;> simp [h]
    rw [← lintegral_indicator (hAm j), e1, lintegral_mul_fine_eq hW t ((hψF.pow_const q).indicator (hAF j)) hZB hZae,
      lintegral_indicator (hAm j), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact lintegral_rescaled_le hD hq hCL hK hm0 hSk hN (Field.isWhiteNoise_wnScale hW _ _) j
  -- (3) the pointwise absorption on each piece
  have habs : ∀ j : ℕ, ∀ ω ∈ A j, ψ ω ^ q * ENNReal.ofReal (κ j) ≤ ENNReal.ofReal Λ * R ω := by
    intro j ω hj
    have hy0 : 0 ≤ y ω := (hGal hj.1 t ⟨ht, le_rfl⟩).le
    have hO0 : 0 ≤ O ω := oscMax_nonneg P W t z ω
    have hj2 : (j : ℝ) ≤ y ω + O ω + 1 := by
      rw [← hj.2]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have hψq : ψ ω ^ q = ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω))) := by
      rw [hψ, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le, ← Real.exp_mul]; congr 2; ring
    rw [hψq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    calc ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω)) * κ j)
        ≤ ENNReal.ofReal (Λ * (Real.exp (-((ξ + γ * ((q - 1) / q)) * y ω)) * Real.exp (2 * q * ξ * O ω))) :=
          ENNReal.ofReal_le_ofReal (vertex_real_le hq hξ hγ hqξ hCL hK hy0 hO0 hj2)
      _ ≤ ENNReal.ofReal Λ * R ω := by
          have hΛ0 : 0 ≤ Λ := by positivity
          rw [ENNReal.ofReal_mul hΛ0, ENNReal.ofReal_mul (Real.exp_pos _).le, hR]
          dsimp only
          gcongr
          exact ofReal_exp_mul_oscMax_le P W (2 * q * ξ) t z ω
  -- (4) assembly
  calc ∫⁻ ω, vtermG m (goodM P W γ b m a) Lf c₀ q N n k ω ∂P = ∫⁻ ω in G, V ω ∂P := lintegral_indicator hGm V
    _ = ∑' j, ∫⁻ ω in A j, V ω ∂P := by rw [← lintegral_iUnion hAm hAd, hGA]
    _ ≤ ∑' j, ∫⁻ ω in A j, ψ ω ^ q * Z j ω ∂P :=
        ENNReal.tsum_le_tsum fun j => setLIntegral_mono_ae' (hAm j) (hpt.mono fun ω h => h j)
    _ ≤ ∑' j, ∫⁻ ω in A j, ψ ω ^ q * ENNReal.ofReal (κ j) ∂P := ENNReal.tsum_le_tsum hpiece
    _ ≤ ∑' j, ∫⁻ ω in A j, ENNReal.ofReal Λ * R ω ∂P :=
        ENNReal.tsum_le_tsum fun j => setLIntegral_mono' (hAm j) (habs j)
    _ = ∫⁻ ω in G, ENNReal.ofReal Λ * R ω ∂P := by rw [← lintegral_iUnion hAm hAd, hGA]
    _ ≤ ∫⁻ ω in alive P W γ b t z, ENNReal.ofReal Λ * R ω ∂P := lintegral_mono_set hGal
    _ = ENNReal.ofReal Λ * vweight P W γ b ξ q m a n k := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Vertex

/-! ## Summing the vertex terms over the subtree (graph node `MK:eq6.6#subtree-moment`) -/

section Subtree

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

theorem DepthBound.mono {m : ℕ} {q K : ℝ} (hq : 0 < q) {N N' : ℕ} (h : DepthBound ξ γ D m q K N) (hN' : N' ≤ N) :
    DepthBound ξ γ D m q K N' := by
  intro Ω _ P W hW a b hb
  refine le_trans (lintegral_mono fun ω => ?_) (h P W hW a b hb)
  gcongr
  exact treeHtM_mono_depth P W γ b D m a 0 0 ω hN'

/-- The worst vertex weight on level `n`. -/
def vmax {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b ξ q : ℝ) (m : ℕ) (a : Fin d → ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  (Scale.gen d m n).sup (vweight P W γ b ξ q m a n)

omit [NeZero d] in
/-- The vertex identity (CH-VER) at the vertex `(n, k)`, from the CH-VER statement. -/
theorem ae_FBAt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hCH : ∀ {t : ℝ}, 0 ≤ t → ∀ z : Rd d, ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      bandField P (wnScale W (Real.exp_pos (-t)) z) s u ω =
        bandField P W (t + s) (z + Real.exp (-t) • u) ω - bandField P W t (z + Real.exp (-t) • u) ω)
    {m : ℕ} (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ∀ᵐ ω ∂P, FBAt P W m a n k ω :=
  hCH (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))) _

/-- **Subtree moment** (MK l. 712–772): below a non-root vertex `(n, k)`, at every depth `N' ≤ N`,
`E[(e^{-ξb} H)^q] ≤ C_q Λ Σ_{j ≤ N'} m^{dj} vmax(n + j)`. -/
theorem lintegral_subtree_le (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ) {q CL K : ℝ} (hq : 1 < q)
    (hqξ : γ ≤ q * ξ) (hCL : 0 ≤ CL) (hK : 0 ≤ K) {m : ℕ} (hm : 2 ≤ m) (hSk : SkelBound D m q CL) {N : ℕ}
    (hN : DepthBound ξ γ D m q K N) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (b : ℝ) (a : Fin d → ℝ) (hFB : ∀ n k, ∀ᵐ ω ∂P, FBAt P W m a n k ω) :
    ∀ N' ≤ N, ∀ n, 1 ≤ n → ∀ k ∈ Scale.gen d m n,
      ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtM P W γ b D m a N' n k ω) ^ q ∂P ≤
        ENNReal.ofReal (q * 2 ^ (q - 1)) * ENNReal.ofReal (CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) *
          ∑ j ∈ Finset.range (N' + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (n + j) := by
  have hq0 : 0 < q := by linarith
  have hm0 : 0 < m := by omega
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ * b))) with hc₀
  set C : ℝ≥0∞ := ENNReal.ofReal (q * 2 ^ (q - 1)) with hC
  set Λ : ℝ≥0∞ := ENNReal.ofReal (CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) with hΛ
  set Lf : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞ := fun n k ω => skelLenM (D (fieldX P W ω)) m a n k with hLf
  have hvt : ∀ N'' ≤ N, ∀ n, 1 ≤ n → ∀ k ∈ Scale.gen d m n,
      C * ∫⁻ ω, vtermG m (goodM P W γ b m a) Lf c₀ q N'' n k ω ∂P ≤ C * Λ * vmax P W γ b ξ q m a n := by
    intro N'' hN'' n hn k hk
    rw [mul_assoc]
    gcongr
    exact (lintegral_vtermG_le hD hξ hγ hq hqξ hCL hK hm hSk (hN.mono hq0 hN'') hW b a hn k (hFB n k)).trans
      (by gcongr; exact Finset.le_sup hk)
  intro N'
  induction N' with
  | zero =>
    intro hN0 n hn k hk
    calc ∫⁻ ω, (c₀ * treeHtM P W γ b D m a 0 n k ω) ^ q ∂P
        ≤ ∫⁻ ω, C * vtermG m (goodM P W γ b m a) Lf c₀ q 0 n k ω ∂P :=
          lintegral_mono fun ω => by rw [treeHtM_eq_treeG]; exact treeG_zero_rpow_le hq _ _ _ _
      _ = C * ∫⁻ ω, vtermG m (goodM P W γ b m a) Lf c₀ q 0 n k ω ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ C * Λ * vmax P W γ b ξ q m a n := hvt 0 hN0 n hn k hk
      _ = _ := by simp
  | succ N' ih =>
    intro hN' n hn k hk
    have hmeas : ∀ e : Fin d → Fin m, AEMeasurable
        (fun ω => (c₀ * treeHtM P W γ b D m a N' (n + 1) (fun i => m * k i + e i) ω) ^ q) P := fun e =>
      ((aemeasurable_treeHtM hD hW γ b hm0 a N' (n + 1) _).const_mul c₀).pow_const q
    have hS : ∑ j ∈ Finset.range (N' + 1), (m : ℝ≥0∞) ^ (d * (j + 1)) * vmax P W γ b ξ q m a (n + (j + 1)) =
        (m : ℝ≥0∞) ^ d * ∑ j ∈ Finset.range (N' + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (n + 1 + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show n + (j + 1) = n + 1 + j by omega, mul_add, mul_one, pow_add]
      ring
    calc ∫⁻ ω, (c₀ * treeHtM P W γ b D m a (N' + 1) n k ω) ^ q ∂P
        ≤ ∫⁻ ω, (∑ e : Fin d → Fin m, (c₀ * treeHtM P W γ b D m a N' (n + 1) (fun i => m * k i + e i) ω) ^ q +
            C * vtermG m (goodM P W γ b m a) Lf c₀ q (N' + 1) n k ω) ∂P :=
          lintegral_mono fun ω => by simp only [treeHtM_eq_treeG]; exact treeG_succ_rpow_le hq _ _ _ _ _
      _ = ∑ e : Fin d → Fin m, ∫⁻ ω, (c₀ * treeHtM P W γ b D m a N' (n + 1) (fun i => m * k i + e i) ω) ^ q ∂P +
            C * ∫⁻ ω, vtermG m (goodM P W γ b m a) Lf c₀ q (N' + 1) n k ω ∂P := by
          rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun e _ => hmeas e),
            lintegral_finsetSum' _ fun e _ => hmeas e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑ _e : Fin d → Fin m, C * Λ *
            ∑ j ∈ Finset.range (N' + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (n + 1 + j) +
            C * Λ * vmax P W γ b ξ q m a n := by
          exact add_le_add (Finset.sum_le_sum fun e _ => ih (by omega) (n + 1) (by omega) _ (treeG_child_mem_gen hk e))
            (hvt (N' + 1) hN' n hn k hk)
      _ = C * Λ * ∑ j ∈ Finset.range (N' + 1 + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (n + j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_range_succ' (fun j => (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (n + j)) (N' + 1), hS]
          push_cast
          simp only [mul_zero, pow_zero, one_mul, add_zero]
          ring

end Subtree

/-! ## The root (MK l. 773–790, graph node `MK:eq6.6#root-vertex`; SIMPLER: no one-step tilt) -/

theorem young_max {q : ℝ} (hq : 1 < q) (x y : ℝ≥0∞) : x * y ^ (q - 1) ≤ x ^ q + y ^ q := by
  have hq1 : 0 ≤ q - 1 := by linarith
  have key : ∀ z : ℝ≥0∞, z * z ^ (q - 1) = z ^ q := fun z => by
    calc z * z ^ (q - 1) = z ^ (1 : ℝ) * z ^ (q - 1) := by rw [ENNReal.rpow_one]
      _ = z ^ ((1 : ℝ) + (q - 1)) := (ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1).symm
      _ = z ^ q := by congr 1; ring
  rcases le_total x y with h | h
  · calc x * y ^ (q - 1) ≤ y * y ^ (q - 1) := by gcongr
      _ = y ^ q := key y
      _ ≤ x ^ q + y ^ q := le_add_self
  · calc x * y ^ (q - 1) ≤ x * x ^ (q - 1) := by gcongr
      _ = x ^ q := key x
      _ ≤ x ^ q + y ^ q := le_self_add

theorem treeG_root_rpow_le {Ω : Type*} {m : ℕ} {G : ℕ → (Fin d → ℕ) → Set Ω} {L : ℕ → (Fin d → ℕ) → Ω → ℝ≥0∞}
    {q : ℝ} (hq : 1 < q) (c₀ : ℝ≥0∞) (N n : ℕ) (k : Fin d → ℕ) (ω : Ω) :
    (c₀ * treeG m G L (N + 1) n k ω) ^ q ≤
      (1 + ENNReal.ofReal (q * 2 ^ (q - 1))) *
          ∑ e : Fin d → Fin m, (c₀ * treeG m G L N (n + 1) (fun i => m * k i + e i) ω) ^ q +
        2 * ENNReal.ofReal (q * 2 ^ (q - 1)) * (c₀ * L n k ω) ^ q := by
  have hq0 : 0 < q := by linarith
  set C := ENNReal.ofReal (q * 2 ^ (q - 1))
  by_cases hω : ω ∈ G n k
  · rw [treeG_succ, Set.indicator_of_mem hω, mul_add]
    set M := c₀ * ⨆ e : Fin d → Fin m, treeG m G L N (n + 1) (fun i => m * k i + e i) ω
    have hM : M ^ q ≤ ∑ e : Fin d → Fin m, (c₀ * treeG m G L N (n + 1) (fun i => m * k i + e i) ω) ^ q := by
      simp only [M, ENNReal.mul_iSup]
      exact (MinkowskiContent.Moments.iSup_rpow_le_tsum _ hq0).trans (le_of_eq (tsum_fintype _))
    calc (c₀ * L n k ω + M) ^ q ≤ M ^ q + C * ((c₀ * L n k ω) ^ q + c₀ * L n k ω * M ^ (q - 1)) :=
          rpow_add_le hq _ _
      _ ≤ M ^ q + C * ((c₀ * L n k ω) ^ q + ((c₀ * L n k ω) ^ q + M ^ q)) := by
          gcongr; exact young_max hq _ _
      _ = (1 + C) * M ^ q + 2 * C * (c₀ * L n k ω) ^ q := by ring
      _ ≤ _ := by gcongr
  · rw [treeG_succ, Set.indicator_of_notMem hω, mul_zero, ENNReal.zero_rpow_of_pos hq0]
    exact zero_le

/-! ## (GS) along the worst vertices (graph node `MK:eq6.6#skeleton-moment`) -/

/-- The conclusion of the (GS) headline at fixed parameters and constants. -/
def GSAt (γ : ℝ) (V₀ : Set (Rd d)) (l c h A C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
    IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
      (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
      ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
          ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
            f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
        ENNReal.ofReal (C * Real.exp (-(γ * b))) *
          ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z)

theorem lintegral_Ioi_lt_top {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∫⁻ z in Ioi (-A), ENNReal.ofReal ((z + A) * Real.exp (-(c * z))) < ⊤ := by
  have hint : IntegrableOn (fun z : ℝ => (2 / c * Real.exp (c * A / 2)) * Real.exp (-(c / 2) * z)) (Ioi (-A)) :=
    (exp_neg_integrableOn_Ioi (-A) (half_pos hc)).const_mul _
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun z hz => ENNReal.ofReal_le_ofReal ?_)
    (Integrable.lintegral_lt_top hint)
  have hu : 0 < z + A := by simp only [Set.mem_Ioi] at hz; linarith
  have h1 : z + A ≤ 2 / c * Real.exp (c * (z + A) / 2) := by
    calc z + A = 2 / c * (c * (z + A) / 2) := by field_simp
      _ ≤ 2 / c * Real.exp (c * (z + A) / 2) := by
          gcongr; linarith [Real.add_one_le_exp (c * (z + A) / 2)]
  calc (z + A) * Real.exp (-(c * z)) ≤ 2 / c * Real.exp (c * (z + A) / 2) * Real.exp (-(c * z)) := by gcongr
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- `m^d Σ_{j ≤ N} m^{dj} vmax(1 + j) ≤ C_G e^{-γb} J`: (GS) applied along the worst vertex of each level, with
`f(y) = e^{-c y}`, `c = ξ + γ(q-1)/q - γ`. -/
theorem sum_vmax_le [NeZero d] {ξ γ q A CG Jr : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hGS : GSAt γ (treeOscBox d) (2 * q * ξ) (ξ + γ * ((q - 1) / q) - γ) (Real.log m) A CG)
    (hJ : ∀ b : ℝ, 0 ≤ b → ∫⁻ z in Ioi (-A),
      ENNReal.ofReal (min (b + A) (z + A) * Real.exp (-((ξ + γ * ((q - 1) / q) - γ) * z))) ≤ ENNReal.ofReal Jr)
    (hc : 0 ≤ ξ + γ * ((q - 1) / q) - γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 ≤ b) (a : Fin d → ℝ) (N : ℕ) :
    (m : ℝ≥0∞) ^ d * ∑ j ∈ Finset.range (N + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (1 + j) ≤
      ENNReal.ofReal (CG * Real.exp (-(γ * b))) * ENNReal.ofReal Jr := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set c := ξ + γ * ((q - 1) / q) - γ with hcdef
  have hne : ∀ n, (Scale.gen d m n).Nonempty := fun n =>
    ⟨0, by rw [Scale.mem_gen]; intro i; exact pow_pos hm0 n⟩
  choose κ hκ hκe using fun j : ℕ =>
    Finset.exists_mem_eq_sup (Scale.gen d m (j + 1)) (hne (j + 1)) (vweight P W γ b ξ q m a (j + 1))
  set x : ℕ → Rd d := fun j => WithLp.toLp 2 (Scale.subCorner a 1 m (j + 1) (κ j)) with hx
  set f : ℝ → ℝ := fun y => Real.exp (-(c * y)) with hf
  have hfm : Measurable f := Real.measurable_exp.comp (measurable_const.mul measurable_id).neg
  have hfpos : ∀ y, 0 < f y := fun y => Real.exp_pos _
  have hflip : ∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z| := by
    intro y z
    simp only [hf, Real.log_exp]
    rw [show -(c * y) - -(c * z) = c * (z - y) by ring, abs_mul, abs_of_nonneg hc, abs_sub_comm]
  have hG := hGS P W hW b x f hb hfm hfpos hflip
  have hterm : ∀ j : ℕ, (m : ℝ≥0∞) ^ (d * (j + 1)) * vmax P W γ b ξ q m a (j + 1) =
      ∫⁻ ω in alive P W γ b ((j + 1) * Real.log m) (x j),
        ENNReal.ofReal (Real.exp (d * ((j + 1) * Real.log m)) *
          Real.exp (-(γ * height P W γ b ((j + 1) * Real.log m) (x j) ω)) *
            f (height P W γ b ((j + 1) * Real.log m) (x j) ω)) *
          oscExp P W (2 * q * ξ) (treeOscBox d) ((j + 1) * Real.log m) (x j) ω ∂P := by
    intro j
    have hcast : ((j + 1 : ℕ) : ℝ) * Real.log m = ((j : ℝ) + 1) * Real.log m := by push_cast; ring
    have hE : Real.exp (d * ((j + 1) * Real.log m)) = (m : ℝ) ^ (d * (j + 1)) := by
      rw [show (d : ℝ) * ((j + 1) * Real.log m) = ((d * (j + 1) : ℕ) : ℝ) * Real.log m by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hmR]
    have hmE : (m : ℝ≥0∞) ^ (d * (j + 1)) = ENNReal.ofReal (Real.exp (d * ((j + 1) * Real.log m))) := by
      rw [hE, ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    unfold vmax
    rw [hκe j, vweight, hcast, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))]
    refine lintegral_congr fun ω => ?_
    have key : ∀ Y : ℝ, Real.exp (-((ξ + γ * ((q - 1) / q)) * Y)) = Real.exp (-(γ * Y)) * Real.exp (-(c * Y)) :=
      fun Y => by rw [← Real.exp_add]; congr 1; rw [hcdef]; ring
    rw [hmE, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [key]
    simp only [hf, hx]
    ring
  calc (m : ℝ≥0∞) ^ d * ∑ j ∈ Finset.range (N + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (1 + j)
      = ∑ j ∈ Finset.range (N + 1), (m : ℝ≥0∞) ^ (d * (j + 1)) * vmax P W γ b ξ q m a (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm 1 j, mul_add, mul_one, pow_add]
        ring
    _ ≤ ∑' j : ℕ, (m : ℝ≥0∞) ^ (d * (j + 1)) * vmax P W γ b ξ q m a (j + 1) := ENNReal.sum_le_tsum _
    _ = _ := tsum_congr hterm
    _ ≤ _ := hG
    _ ≤ _ := by gcongr; exact hJ b hb

/-! ## The depth induction (graph node `MK:eq6.6`) -/

section Depth

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

theorem DepthBound.mono_K {m : ℕ} {q K K' : ℝ} {N : ℕ} (h : DepthBound ξ γ D m q K N) (hKK : K ≤ K') :
    DepthBound ξ γ D m q K' N := by
  intro Ω _ P W hW a b hb
  exact (h P W hW a b hb).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hKK (Real.exp_pos _).le))

/-- `E[(e^{-ξb} L_root)^q] ≤ C_L e^{-γb}` (uses `γ ≤ qξ`, `b ≥ 0`). -/
theorem lintegral_root_skel_le {m : ℕ} {q CL : ℝ} (hq : 0 < q) (hqξ : γ ≤ q * ξ) (hSk : SkelBound D m q CL)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (a : Fin d → ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * skelLenM (D (fieldX P W ω)) m a 0 0) ^ q ∂P ≤
      ENNReal.ofReal (CL * Real.exp (-(γ * b))) := by
  have hc : ENNReal.ofReal (Real.exp (-(ξ * b))) ^ q ≤ ENNReal.ofReal (Real.exp (-(γ * b))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top), mul_comm CL,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' hc (hSk P W hW a)

theorem depthBound_zero {m : ℕ} {q CL K : ℝ} (hq : 0 < q) (hqξ : γ ≤ q * ξ) (hSk : SkelBound D m q CL)
    (hCLK : CL ≤ K) : DepthBound ξ γ D m q K 0 := by
  intro Ω _ P W hW a b hb
  refine le_trans (lintegral_mono fun ω => ?_) ((lintegral_root_skel_le hq hqξ hSk hW a hb).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCLK (Real.exp_pos _).le)))
  gcongr
  exact Set.indicator_le_self _ _ ω

/-- The statement of CH-VER (at `Ω : Type`). -/
def CHVerAt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (_hW : IsWhiteNoise P W) {t : ℝ}
    (_ht : 0 ≤ t) (z : Rd d),
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      ConformalDimension.Chaos.bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t)) z) s u ω =
        ConformalDimension.Chaos.bandField P W (t + s) (z + Real.exp (-t) • u) ω -
          ConformalDimension.Chaos.bandField P W t (z + Real.exp (-t) • u) ω

/-- **The induction step** (root vertex, MK l. 773–790): depth `N` with constant `K` gives depth `N + 1` with constant
`(1 + C_q) C_q Λ(K) C_G J + 2 C_q C_L`. -/
theorem depthBound_succ (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ) {q CL K A CG Jr : ℝ} (hq : 1 < q)
    (hqξ : γ ≤ q * ξ) (hCL : 0 ≤ CL) (hK : 0 ≤ K) (hCG : 0 ≤ CG) (hJr : 0 ≤ Jr) {m : ℕ} (hm : 2 ≤ m)
    (hSk : SkelBound D m q CL)
    (hGS : GSAt γ (treeOscBox d) (2 * q * ξ) (ξ + γ * ((q - 1) / q) - γ) (Real.log m) A CG)
    (hJ : ∀ b : ℝ, 0 ≤ b → ∫⁻ z in Ioi (-A),
      ENNReal.ofReal (min (b + A) (z + A) * Real.exp (-((ξ + γ * ((q - 1) / q) - γ) * z))) ≤ ENNReal.ofReal Jr)
    (hc : 0 ≤ ξ + γ * ((q - 1) / q) - γ) (hCH : CHVerAt (d := d)) {N : ℕ} (hN : DepthBound ξ γ D m q K N) :
    DepthBound ξ γ D m q ((1 + q * 2 ^ (q - 1)) * (q * 2 ^ (q - 1)) *
      (CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) * CG * Jr + 2 * (q * 2 ^ (q - 1)) * CL)
      (N + 1) := by
  intro Ω _ P W hW a b hb
  have hq0 : 0 < q := by linarith
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  set cq : ℝ := q * 2 ^ (q - 1) with hcq
  have hcq0 : 0 ≤ cq := mul_nonneg hq0.le (Real.rpow_nonneg (by norm_num) _)
  set Λr : ℝ := CL + CL ^ (1 / q) * K ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ) with hΛr
  have hΛ0 : 0 ≤ Λr := by positivity
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ * b))) with hc₀
  set C : ℝ≥0∞ := ENNReal.ofReal cq with hC
  have hFB : ∀ n k, ∀ᵐ ω ∂P, FBAt P W m a n k ω := fun n k => ae_FBAt (hCH hW) hm1 a n k
  have hsub := lintegral_subtree_le hD hξ hγ hq hqξ hCL hK hm hSk hN hW b a hFB N le_rfl 1 le_rfl
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d m 0 := by rw [Scale.gen_zero]; exact Finset.mem_singleton_self 0
  have hmeas : ∀ e : Fin d → Fin m, AEMeasurable
      (fun ω => (c₀ * treeHtM P W γ b D m a N (0 + 1) (fun i => m * (0 : Fin d → ℕ) i + e i) ω) ^ q) P := fun e =>
    ((aemeasurable_treeHtM hD hW γ b hm0 a N _ _).const_mul c₀).pow_const q
  have hsum := sum_vmax_le hm hGS hJ hc hW hb a N
  calc ∫⁻ ω, (c₀ * treeHtM P W γ b D m a (N + 1) 0 0 ω) ^ q ∂P
      ≤ ∫⁻ ω, ((1 + C) * ∑ e : Fin d → Fin m,
            (c₀ * treeHtM P W γ b D m a N (0 + 1) (fun i => m * (0 : Fin d → ℕ) i + e i) ω) ^ q +
          2 * C * (c₀ * skelLenM (D (fieldX P W ω)) m a 0 0) ^ q) ∂P :=
        lintegral_mono fun ω => by simp only [treeHtM_eq_treeG]; exact treeG_root_rpow_le hq c₀ N 0 0 ω
    _ = (1 + C) * ∑ e : Fin d → Fin m,
            ∫⁻ ω, (c₀ * treeHtM P W γ b D m a N (0 + 1) (fun i => m * (0 : Fin d → ℕ) i + e i) ω) ^ q ∂P +
          2 * C * ∫⁻ ω, (c₀ * skelLenM (D (fieldX P W ω)) m a 0 0) ^ q ∂P := by
        rw [lintegral_add_left' ((Finset.aemeasurable_fun_sum _ fun e _ => hmeas e).const_mul _),
          lintegral_const_mul' _ _ (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
          lintegral_finsetSum' _ fun e _ => hmeas e,
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    _ ≤ (1 + C) * ∑ _e : Fin d → Fin m, C * ENNReal.ofReal Λr *
            ∑ j ∈ Finset.range (N + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (1 + j) +
          2 * C * ENNReal.ofReal (CL * Real.exp (-(γ * b))) := by
        refine add_le_add ?_ ?_
        · gcongr with e
          exact hsub _ (treeG_child_mem_gen h0 e)
        · gcongr
          exact lintegral_root_skel_le hq0 hqξ hSk hW a hb
    _ = (1 + C) * C * ENNReal.ofReal Λr * ((m : ℝ≥0∞) ^ d *
            ∑ j ∈ Finset.range (N + 1), (m : ℝ≥0∞) ^ (d * j) * vmax P W γ b ξ q m a (1 + j)) +
          2 * C * ENNReal.ofReal (CL * Real.exp (-(γ * b))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (1 + C) * C * ENNReal.ofReal Λr * (ENNReal.ofReal (CG * Real.exp (-(γ * b))) * ENNReal.ofReal Jr) +
          2 * C * ENNReal.ofReal (CL * Real.exp (-(γ * b))) := by gcongr
    _ = ENNReal.ofReal ((1 + cq) * cq * Λr * (CG * Real.exp (-(γ * b)) * Jr)) +
          ENNReal.ofReal (2 * cq * (CL * Real.exp (-(γ * b)))) := by
        have hE := (Real.exp_pos (-(γ * b))).le
        congr 1
        · rw [ENNReal.ofReal_mul (p := (1 + cq) * cq * Λr) (by positivity),
            ENNReal.ofReal_mul (p := (1 + cq) * cq) (by positivity), ENNReal.ofReal_mul (p := 1 + cq) (by positivity),
            ENNReal.ofReal_add zero_le_one hcq0, ENNReal.ofReal_one,
            ENNReal.ofReal_mul (p := CG * Real.exp (-(γ * b))) (by positivity),
            ENNReal.ofReal_mul (p := CG) hCG]
        · rw [ENNReal.ofReal_mul (p := 2 * cq) (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
    _ = _ := by
        have hE := (Real.exp_pos (-(γ * b))).le
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- A constant absorbing `B₀ + B₁ K^{(q-1)/q}`. -/
theorem exists_K_fixed {B₀ B₁ q : ℝ} (hq : 1 < q) (hB₁ : 0 ≤ B₁) :
    ∃ K : ℝ, 0 < K ∧ B₀ + B₁ * K ^ ((q - 1) / q) ≤ K := by
  have hq0 : 0 < q := by linarith
  set K := max 1 (max (2 * B₀) ((2 * B₁) ^ q)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKB₀ : 2 * B₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKB₁ : (2 * B₁) ^ q ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hroot : 2 * B₁ ≤ K ^ q⁻¹ := by
    calc 2 * B₁ = ((2 * B₁) ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (by positivity) hq0.ne').symm
      _ ≤ K ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hKB₁ (inv_nonneg.2 hq0.le)
  have hsplit : K ^ q⁻¹ * K ^ ((q - 1) / q) = K := by
    rw [← Real.rpow_add hK0, show q⁻¹ + (q - 1) / q = 1 by field_simp; ring, Real.rpow_one]
  refine ⟨K, hK0, ?_⟩
  have h2 : B₁ * K ^ ((q - 1) / q) ≤ K / 2 := by
    have := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hK0.le ((q - 1) / q))
    rw [hsplit] at this
    linarith
  linarith

end Depth

/-! ## Infinite depth, the core theorem and the conditional headline -/

section Final

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- **Infinite depth** by monotone convergence (graph node `MK:eq6.6#infinite-depth`). -/
theorem lintegral_treeHtInfM_le_of_depth {m : ℕ} (hm : 0 < m) (hD : IsStrongExpMetric d ξ γ D) {q K : ℝ}
    (hq : 0 < q) (hall : ∀ N, DepthBound ξ γ D m q K N) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W) (a : Fin d → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
  set c₀ := ENNReal.ofReal (Real.exp (-(ξ * b)))
  have e : ∀ ω, (c₀ * treeHtInfM P W γ b D m a 0 0 ω) ^ q = ⨆ N, (c₀ * treeHtM P W γ b D m a N 0 0 ω) ^ q := by
    intro ω
    rw [treeHtInfM, ENNReal.mul_iSup]
    exact (ENNReal.orderIsoRpow q hq).map_iSup _
  rw [lintegral_congr e, lintegral_iSup'
    (fun N => ((aemeasurable_treeHtM hD hW γ b hm a N 0 0).const_mul c₀).pow_const q)
    (ae_of_all _ fun ω N₁ N₂ h => by
      dsimp only
      gcongr
      exact treeHtM_mono_depth P W γ b D m a 0 0 ω h)]
  exact iSup_le fun N => hall N P W hW a b hb

/-- **(6.6) at infinite depth from (6.1)** (`m`-adic): for every `q > γ/ξ` at which the skeleton moment (6.1) holds
with a constant chosen before the space (`SkelBound`), there is `K_q`; modulo the (GS) statement at `γ` and the CH-VER
statement.  This is the graph contract of `MK:eq6.6` ("every `q ∈ (Δ, q_*]`", (6.1) at such `q` being `MK:eq6.1`). -/
theorem lintegral_treeHtInfM_rpow_le_of_skelBound (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    (hGS : ∀ {V₀ : Set (Rd d)}, Bornology.IsBounded V₀ → ∀ {l c h : ℝ}, 0 ≤ l → 0 ≤ c → 0 < h →
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ GSAt γ V₀ l c h A C)
    (hCH : CHVerAt (d := d)) {q CL : ℝ} (hq1 : γ / ξ < q) (hCL : 0 ≤ CL) (hSk : SkelBound D m q CL) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
  have hΔ : 1 < γ / ξ := by
    have hQ : (d : ℝ) / γ + γ / 2 = γ := by
      rw [div_add_div _ _ hγ.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith [hγd]
    exact MinkowskiContent.Moments.one_lt_gamma_div_xi hd hγ hξ (by rw [hQ]; exact hD)
  have hq : 1 < q := hΔ.trans hq1
  have hq0 : 0 < q := by linarith
  have hqξ' : γ < q * ξ := by rw [div_lt_iff₀ hξ] at hq1; linarith
  have hqξ : γ ≤ q * ξ := hqξ'.le
  set c := ξ + γ * ((q - 1) / q) - γ with hcdef
  have hcpos : 0 < c := by
    have : c = (q * ξ - γ) / q := by rw [hcdef]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hq0
  obtain ⟨A, CG, hA, hCG, hGSc⟩ := @hGS (treeOscBox d) isBounded_treeOscBox (2 * q * ξ) c (Real.log m) (by positivity)
    hcpos.le (Real.log_pos (by exact_mod_cast hm))
  set Jr := (∫⁻ z in Ioi (-A), ENNReal.ofReal ((z + A) * Real.exp (-(c * z)))).toReal with hJrdef
  have hJr : 0 ≤ Jr := ENNReal.toReal_nonneg
  have hJ : ∀ b : ℝ, 0 ≤ b → ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * Real.exp (-(c * z))) ≤
      ENNReal.ofReal Jr := by
    intro b _
    rw [hJrdef, ENNReal.ofReal_toReal (lintegral_Ioi_lt_top hcpos A).ne]
    exact lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
  set cq := q * 2 ^ (q - 1) with hcqdef
  have hcq1 : 1 ≤ cq := by
    have : (1 : ℝ) ≤ 2 ^ (q - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  set B₀ := (1 + cq) * cq * CL * CG * Jr + 2 * cq * CL with hB₀
  set B₁ := (1 + cq) * cq * (CL ^ (1 / q) * Real.exp ((q - 1) * ξ)) * CG * Jr with hB₁
  obtain ⟨K, hK0, hKfix⟩ := exists_K_fixed (B₀ := B₀) (B₁ := B₁) hq
    (by have := Real.rpow_nonneg hCL (1 / q); positivity)
  have hF : ∀ K' : ℝ, (1 + cq) * cq * (CL + CL ^ (1 / q) * K' ^ ((q - 1) / q) * Real.exp ((q - 1) * ξ)) * CG * Jr +
      2 * cq * CL = B₀ + B₁ * K' ^ ((q - 1) / q) := fun K' => by rw [hB₀, hB₁]; ring
  have hCLK : CL ≤ K := by
    have h1 : CL ≤ 2 * cq * CL := by nlinarith
    have h2 : 0 ≤ (1 + cq) * cq * CL * CG * Jr := by positivity
    have h3 : 0 ≤ B₁ * K ^ ((q - 1) / q) := by
      have := Real.rpow_nonneg hCL (1 / q); have := Real.rpow_nonneg hK0.le ((q - 1) / q); positivity
    linarith
  have hall : ∀ N, DepthBound ξ γ D m q K N := by
    intro N
    induction N with
    | zero => exact depthBound_zero hq0 hqξ hSk hCLK
    | succ N ih =>
      exact DepthBound.mono_K (depthBound_succ hD hξ hγ hq hqξ hCL hK0.le hCG hJr hm hSk hGSc hJ hcpos.le hCH ih)
        ((hF K).trans_le hKfix)
  exact ⟨K, hK0.le, fun P W hW a b hb => lintegral_treeHtInfM_le_of_depth (by omega) hD hq0 hall P W hW a b hb⟩

/-- **Core theorem** (MK (6.6) at infinite depth, `m`-adic, for every admissible exponent): for every `q` with
`γ/ξ < q < 2γ/ξ` and `d - 1 < χ(q)` there is `K_q`; modulo the (GS) statement at `γ` and the CH-VER statement. -/
theorem lintegral_treeHtInfM_rpow_le_core (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    (hGS : ∀ {V₀ : Set (Rd d)}, Bornology.IsBounded V₀ → ∀ {l c h : ℝ}, 0 ≤ l → 0 ≤ c → 0 < h →
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ GSAt γ V₀ l c h A C)
    (hCH : CHVerAt (d := d)) {q : ℝ} (hq1 : γ / ξ < q) (hq2 : q < 2 * γ / ξ) (hχ : (d : ℝ) - 1 < chi ξ γ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨CL, hCL, hSk⟩ := exists_uniform_skelLenM_moment hd hξ hD hq0 hq2 hχ (by omega : 1 ≤ m)
  exact lintegral_treeHtInfM_rpow_le_of_skelBound hd hγ hγd hξ hD hm hGS hCH hq1 hCL hSk

end Final

set_option linter.unusedVariables false in
/-- **KTH-1, conditional form** (rule D-6, ruling CR16): the KTH-1 headline `lintegral_treeHtInfM_rpow_le`
((6.6) uniformly in the depth, at infinite depth, for every subdivision factor `m ≥ 2`) modulo the headline statements
of the predecessor packets, copied verbatim as hypotheses: GS (`tsum_lintegral_killed_le`), PAR
(`exists_boundary_params_crit`) and CH-VER (`ae_bandField_wnScale`; its binder `{Ω : Type*}` is taken at `Type`, the
universe of the headline). -/
theorem lintegral_treeHtInfM_rpow_le_of [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
      (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
              ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
                f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    (hPAR : ∀ (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
      (hΔ : 1 < γ / ξ),
      ∃ q Pm α : ℝ, γ / ξ < q ∧ q < 2 * γ / ξ ∧ ((d : ℝ) - 1) * q / (γ / ξ) < chi ξ γ q ∧ 1 < Pm ∧
        Pm * ((d : ℝ) - 1) < chi ξ γ q ∧ ((d : ℝ) - 1) * q / chi ξ γ q < α ∧ α < γ / ξ ∧ Pm * α < q ∧ 1 < q)
    (hCH : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d),
      ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
        ConformalDimension.Chaos.bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t)) z) s u ω =
          ConformalDimension.Chaos.bandField P W (t + s) (z + Real.exp (-t) • u) ω -
            ConformalDimension.Chaos.bandField P W t (z + Real.exp (-t) • u) ω) :
    ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
  have hΔ : 1 < γ / ξ := by
    have hQ : (d : ℝ) / γ + γ / 2 = γ := by
      rw [div_add_div _ _ hγ.ne' two_ne_zero, div_eq_iff (by positivity)]; nlinarith [hγd]
    exact MinkowskiContent.Moments.one_lt_gamma_div_xi hd hγ hξ (by rw [hQ]; exact hD)
  obtain ⟨q, -, -, hq1, hq2, hq3, -, -, -, -, -, -⟩ := hPAR hd hγ hγd hξ hΔ
  have hχ : (d : ℝ) - 1 < chi ξ γ q := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hΔ0 : 0 < γ / ξ := by positivity
    have : (d : ℝ) - 1 ≤ ((d : ℝ) - 1) * q / (γ / ξ) := by
      rw [le_div_iff₀ hΔ0]; nlinarith
    linarith
  obtain ⟨K, hK, hbound⟩ := lintegral_treeHtInfM_rpow_le_core hd hγ hγd hξ hD hm
    (fun {_} hV₀ {_ _ _} hl hc hh => hGS hγ hγd hV₀ hl hc hh) @hCH hq1 hq2 hχ
  exact ⟨q, K, hq1, hK, hbound⟩

end CriticalCase.MK.Crit
