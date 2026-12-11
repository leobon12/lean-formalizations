import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Simultaneous coordinate barrier tails (SV-09.5)

Lemma 9.1, display (9.3), paper text lines 1787–1805. This is the deterministic
analytic assembly from the early-scale bound and actual late-scale level tails.
The path type is arbitrary and all path quantifiers lie on the same event. The
amplitude is the literal `(1 + C0 * lengthRatio) * exp (c * correction)`.
-/

noncomputable section

open MeasureTheory Set
open scoped Real

namespace PositiveQMetric

/-- The finite maximum of the positive parts of a family through scale `N`. -/
def finiteBarrier (N : ℕ) (f : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun j => max (f j t) 0)

/-- Positive levels of the finite barrier are the union of scale level sets. -/
theorem finiteBarrier_lt_iff {N : ℕ} {f : ℕ → ℝ → ℝ} {t v : ℝ} (hv : 0 ≤ v) :
    v < finiteBarrier N f t ↔ ∃ j ≤ N, v < f j t := by
  have hmax : v < finiteBarrier N f t ↔
      ∃ j ∈ Finset.range (N + 1), v < max (f j t) 0 := Finset.lt_sup'_iff ⟨0, by simp⟩
  rw [hmax]
  constructor
  · rintro ⟨j, hj, hjv⟩
    refine ⟨j, by simpa using Finset.mem_range.mp hj, ?_⟩
    rcases lt_max_iff.mp hjv with h | h
    · exact h
    · linarith
  · rintro ⟨j, hj, hjv⟩
    exact ⟨j, Finset.mem_range.mpr (by omega), lt_max_iff.mpr (Or.inl hjv)⟩

/-- The explicit amplitude of SV-09.5. -/
def crossingBarrierAmplitude (C0 c lengthRatio correction : ℝ) : ℝ :=
  (1 + C0 * lengthRatio) * Real.exp (c * correction)

/-- Measurability of the explicit amplitude whenever its path data are measurable. -/
theorem measurable_crossingBarrierAmplitude {β : Type*} [MeasurableSpace β]
    (C0 c : ℝ) {r z : β → ℝ} (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun p => crossingBarrierAmplitude C0 c (r p) (z p)) := by
  exact (measurable_const.add (measurable_const.mul hr)).mul
    ((measurable_const.mul hz).exp)

/-- The amplitude is at least one for the source's nonnegative data. -/
theorem one_le_crossingBarrierAmplitude {C0 c r z : ℝ}
    (hC0 : 0 ≤ C0) (hc : 0 ≤ c) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    1 ≤ crossingBarrierAmplitude C0 c r z := by
  have he : 1 ≤ Real.exp (c * z) := Real.one_le_exp_iff.mpr (mul_nonneg hc hz)
  dsimp [crossingBarrierAmplitude]
  nlinarith [mul_nonneg hC0 hr]

/-- The logarithmic amplitude bound in (9.3), with an explicit fixed constant. -/
theorem log_crossingBarrierAmplitude_le {C0 c r z : ℝ}
    (hC0 : 0 ≤ C0) (hc : 0 ≤ c) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    Real.log (crossingBarrierAmplitude C0 c r z) ≤
      (C0 + c + 2) * (1 + Real.posLog r + z) := by
  have hpos : 0 < 1 + C0 * r := by positivity
  have hlog : Real.log (1 + C0 * r) ≤ C0 + Real.posLog r + 1 := by
    calc
      _ ≤ Real.log ((1 + C0) * (1 + r)) := by
        apply Real.log_le_log hpos
        nlinarith
      _ = Real.log (1 + C0) + Real.log (1 + r) :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ C0 + (Real.posLog r + Real.log 2) := by
        apply add_le_add
        · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + C0 by positivity)
          linarith
        · exact Real.log_one_add_le_posLog
      _ ≤ C0 + Real.posLog r + 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
  rw [crossingBarrierAmplitude, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hp : 0 ≤ Real.posLog r := Real.posLog_nonneg
  nlinarith [mul_nonneg (show 0 ≤ C0 + c + 1 by positivity) hp,
    mul_nonneg (show 0 ≤ C0 + 2 by positivity) hz]

/-- The fixed shell coefficients in SV-09.3. -/
def shellCoareaWeight (p : ℕ) (γ : ℝ) (j : ℕ) : ℝ :=
  (1 + (j : ℝ)) ^ p * (2 : ℝ) ^ (-γ * (j : ℝ))

/-- Polynomial losses remain summable against the strictly positive shell decay. -/
theorem summable_shellCoareaWeight (p : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Summable (shellCoareaWeight p γ) := by
  let r : ℝ := (2 : ℝ) ^ (-γ)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum := summable_pow_mul_geometric_of_norm_lt_one p
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hrpos])
  have hshift := (summable_nat_add_iff 1).2 hsum
  apply (hshift.mul_left r⁻¹).congr
  intro j
  dsimp [shellCoareaWeight]
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  change r⁻¹ * (((j + 1 : ℕ) : ℝ) ^ p * r ^ (j + 1)) = (1 + (j : ℝ)) ^ p * r ^ j
  rw [pow_succ]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- One fixed coefficient bound works for every cutoff. -/
theorem shellCoareaWeight_sum_bound (p : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1), shellCoareaWeight p γ j ≤ C0 := by
  have hs := summable_shellCoareaWeight p hγ
  have hn : ∀ j, 0 ≤ shellCoareaWeight p γ j := by intro j; dsimp [shellCoareaWeight]; positivity
  refine ⟨max 1 (∑' j, shellCoareaWeight p γ j), le_max_left _ _, ?_⟩
  intro N
  exact (hs.sum_le_tsum _ (fun j _ => hn j)).trans (le_max_right _ _)

/-- Deterministic finite-scale assembly in SV-09.5. The hypotheses are the
actual early-level bounds and late-level tail inequalities, simultaneously
for all path data; no probabilistic selection or independence is introduced. -/
theorem crossing_barrier_tail_of_sum_bound
    {Path : Type*} {J : Set ℝ} (hJfin : volume J < ⊤) (hJpos : 0 < volume.real J)
    {N M : ℕ} {f : Path → ℕ → ℝ → ℝ} {r : Path → ℝ} {w : ℕ → ℝ}
    {C0 c ξ z : ℝ} (hC0 : 0 ≤ C0) (hc : 0 < c) (hcξ : c ≤ ξ)
    (hz : 0 ≤ z) (hr : ∀ P, 0 ≤ r P) (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j ∈ Finset.range (N + 1), w j ≤ C0)
    (hearly : ∀ P j, j < M → ∀ t ∈ J, f P j t ≤ z)
    (hlate : ∀ P j, M ≤ j → j ≤ N → ∀ v ≥ 0,
      volume.real {t | t ∈ J ∧ v < f P j t} ≤
        volume.real J * r P * w j * Real.exp (-ξ * v)) :
    ∀ P v, 0 ≤ v →
      volume.real {t | t ∈ J ∧ v < finiteBarrier N (f P) t} / volume.real J ≤
        min 1 (crossingBarrierAmplitude C0 c (r P) z * Real.exp (-c * v)) := by
  intro P v hv
  have hwhole : volume.real {t | t ∈ J ∧ v < finiteBarrier N (f P) t} /
      volume.real J ≤ 1 := by
    apply (div_le_iff₀ hJpos).2
    simpa only [one_mul] using measureReal_mono (fun t ht => ht.1) hJfin.ne
  apply le_min hwhole
  have hCr : 0 ≤ C0 * r P := mul_nonneg hC0 (hr P)
  have hez : 1 ≤ Real.exp (c * z) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc.le hz)
  by_cases hvz : v ≤ z
  · have hright : 1 ≤ crossingBarrierAmplitude C0 c (r P) z * Real.exp (-c * v) := by
      have hexp : 1 ≤ Real.exp (c * z + -c * v) :=
        Real.one_le_exp_iff.mpr (by nlinarith)
      dsimp [crossingBarrierAmplitude]
      rw [mul_assoc, ← Real.exp_add]
      nlinarith
    exact hwhole.trans hright
  · have hscale : ∀ j ∈ Finset.range (N + 1),
        volume.real {t | t ∈ J ∧ v < f P j t} ≤
          volume.real J * r P * w j * Real.exp (-ξ * v) := by
      intro j hj
      by_cases hMj : M ≤ j
      · exact hlate P j hMj (by simpa using Finset.mem_range.mp hj) v hv
      · have hempty : {t | t ∈ J ∧ v < f P j t} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro t ⟨ht, htv⟩
          have h := hearly P j (by omega) t ht
          linarith
        rw [hempty]
        simp only [measureReal_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg hJpos.le (hr P)) (hw j))
          (Real.exp_pos _).le
    have hunion : {t | t ∈ J ∧ v < finiteBarrier N (f P) t} =
        ⋃ j ∈ Finset.range (N + 1), {t | t ∈ J ∧ v < f P j t} := by
      ext t
      simp only [mem_ofPred_eq, mem_iUnion]
      rw [finiteBarrier_lt_iff hv]
      constructor
      · rintro ⟨ht, j, hj, hjv⟩
        exact ⟨j, Finset.mem_range.mpr (by omega), ht, hjv⟩
      · rintro ⟨j, hj, ht, hjv⟩
        exact ⟨ht, j, by simpa using Finset.mem_range.mp hj, hjv⟩
    have htotal : volume.real {t | t ∈ J ∧ v < finiteBarrier N (f P) t} ≤
        volume.real J * r P * Real.exp (-ξ * v) * C0 := by
      calc
        _ = volume.real (⋃ j ∈ Finset.range (N + 1), {t | t ∈ J ∧ v < f P j t}) := by rw [hunion]
        _ ≤ ∑ j ∈ Finset.range (N + 1), volume.real {t | t ∈ J ∧ v < f P j t} :=
          measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1), volume.real J * r P * w j * Real.exp (-ξ * v) :=
          Finset.sum_le_sum hscale
        _ = volume.real J * r P * Real.exp (-ξ * v) *
            ∑ j ∈ Finset.range (N + 1), w j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ ≤ volume.real J * r P * Real.exp (-ξ * v) * C0 :=
          mul_le_mul_of_nonneg_left hsum
            (mul_nonneg (mul_nonneg hJpos.le (hr P)) (Real.exp_pos _).le)
    have hfrac : volume.real {t | t ∈ J ∧ v < finiteBarrier N (f P) t} /
        volume.real J ≤ C0 * r P * Real.exp (-ξ * v) := by
      apply (div_le_iff₀ hJpos).2
      exact htotal.trans_eq (by ring)
    have hampl : C0 * r P ≤ crossingBarrierAmplitude C0 c (r P) z := by
      dsimp [crossingBarrierAmplitude]
      nlinarith
    have hexp : Real.exp (-ξ * v) ≤ Real.exp (-c * v) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hfrac.trans (mul_le_mul hampl hexp (Real.exp_pos _).le
      (le_trans zero_le_one (one_le_crossingBarrierAmplitude hC0 hc.le (hr P) hz)))

/-- SV-09.5, (9.3), as a simultaneous analytic theorem for all path data and
cutoffs. Its premises are precisely early-scale domination and the polynomial-
geometric late-scale tails supplied by shell charging. The fixed amplitude
constant is chosen once, independently of `N`, `P`, and `v`. -/
theorem crossing_barrier_level_tail
    {Path : Type*} {J : Set ℝ} (hJfin : volume J < ⊤) (hJpos : 0 < volume.real J)
    {f : ℕ → Path → ℕ → ℝ → ℝ} {M : ℕ → ℕ} {r : ℕ → Path → ℝ} {z : ℕ → ℝ}
    (p : ℕ) {γ Cshell c ξ : ℝ} (hγ : 0 < γ) (hCshell : 0 ≤ Cshell)
    (hc : 0 < c) (hcξ : c ≤ ξ) (hz : ∀ N, 0 ≤ z N) (hr : ∀ N P, 0 ≤ r N P)
    (hearly : ∀ N P j, j < M N → ∀ t ∈ J, f N P j t ≤ z N)
    (hlate : ∀ N P j, M N ≤ j → j ≤ N → ∀ v ≥ 0,
      volume.real {t | t ∈ J ∧ v < f N P j t} ≤
        volume.real J * Cshell * r N P * shellCoareaWeight p γ j * Real.exp (-ξ * v)) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ N P,
      1 ≤ crossingBarrierAmplitude C0 c (r N P) (z N) ∧
      Real.log (crossingBarrierAmplitude C0 c (r N P) (z N)) ≤
        (C0 + c + 2) * (1 + Real.posLog (r N P) + z N) ∧
      ∀ v ≥ 0,
        volume.real {t | t ∈ J ∧ v < finiteBarrier N (f N P) t} / volume.real J ≤
          min 1 (crossingBarrierAmplitude C0 c (r N P) (z N) * Real.exp (-c * v)) := by
  obtain ⟨Cw, hCw, hsum⟩ := shellCoareaWeight_sum_bound p hγ
  let C0 := 1 + Cshell * Cw
  have hC0 : 1 ≤ C0 := by
    dsimp [C0]
    nlinarith [mul_nonneg hCshell (le_trans zero_le_one hCw)]
  have hC0nonneg : 0 ≤ C0 := le_trans zero_le_one hC0
  let w : ℕ → ℝ := fun j => Cshell * shellCoareaWeight p γ j
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    dsimp [w, shellCoareaWeight]
    positivity
  have hwtotal : ∀ N, ∑ j ∈ Finset.range (N + 1), w j ≤ C0 := by
    intro N
    dsimp [w]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsum N) hCshell).trans (by dsimp [C0]; linarith)
  refine ⟨C0, hC0, ?_⟩
  intro N P
  refine ⟨one_le_crossingBarrierAmplitude hC0nonneg hc.le (hr N P) (hz N),
    log_crossingBarrierAmplitude_le hC0nonneg hc.le (hr N P) (hz N), ?_⟩
  apply crossing_barrier_tail_of_sum_bound hJfin hJpos hC0nonneg hc hcξ
    (hz N) (hr N) hw (hwtotal N) (hearly N)
  intro P j hMj hj v hv
  exact (hlate N P j hMj hj v hv).trans_eq (by dsimp [w]; ring)

#print axioms finiteBarrier_lt_iff
#print axioms measurable_crossingBarrierAmplitude
#print axioms one_le_crossingBarrierAmplitude
#print axioms log_crossingBarrierAmplitude_le
#print axioms summable_shellCoareaWeight
#print axioms shellCoareaWeight_sum_bound
#print axioms crossing_barrier_tail_of_sum_bound
#print axioms crossing_barrier_level_tail

end PositiveQMetric
