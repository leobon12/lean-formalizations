import PositiveQMetric.S06.CountableNetworks
import PositiveQMetric.S06.CountableInfimum
import PositiveQMetric.S06.FunctionalField
import PositiveQMetric.S06.MultiplicativeBounds
import HigherDimLFPP.Exist.SupBound

/-!
# Measurability and logarithm integrability of the actual network functional

SV-06.7, Lemma 6.1. Countable reduction is applied only after its equality
with the unrestricted infimum has been proved. The near-minimizer is the
least natural index in one fixed deterministic list of admissible networks.
-/

noncomputable section

open Set MeasureTheory Topology Filter
open scoped NNReal

namespace PositiveQMetric

private theorem exists_network_sequence {d : ℕ} (T : NetworkGeometry d) :
    ∃ G : ℕ → MarkedPolygonalNetwork T,
      ∀ (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (C : Scale)
        (lam : NetworkPenaltyParameter),
        (⨅ k, (G k).objective w Z C lam) = networkF T w Z C lam := by
  obtain ⟨S, hSc, hSn, hEq⟩ := exists_countable_network_family T
  obtain ⟨G, hG⟩ := hSc.exists_eq_range hSn
  refine ⟨G, ?_⟩
  intro w Z C lam
  have h := hEq w Z C lam
  rw [hG, ← range_comp'] at h
  exact h

/-- One deterministic enumeration, fixed before every field and scalar parameter. -/
def s06_networkSequence {d : ℕ} (T : NetworkGeometry d) : ℕ → MarkedPolygonalNetwork T :=
  Classical.choose (exists_network_sequence T)

theorem s06_networkSequence_inf_eq {d : ℕ} (T : NetworkGeometry d)
    (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) :
    (⨅ k, (s06_networkSequence T k).objective w Z C lam) = networkF T w Z C lam :=
  Classical.choose_spec (exists_network_sequence T) w Z C lam

/-- The unrestricted functional is measurable, with a measurable natural
near-minimizer index and the strict source error `C`. -/
theorem measurable_networkF_and_near_minimizer {d : ℕ} (T : NetworkGeometry d)
    {Ω : Type*} [MeasurableSpace Ω] {w : Ω → NetworkDensity d}
    {Z : Fin 2 → Ω → NetworkBarrier d} (hw : Measurable w)
    (hZ : ∀ i, Measurable (Z i)) (C : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun ω => networkF T (w ω) (fun i => Z i ω) C lam) ∧
      ∃ k : Ω → ℕ, Measurable k ∧ ∀ ω,
        (s06_networkSequence T (k ω)).objective (w ω) (fun i => Z i ω) C lam <
          networkF T (w ω) (fun i => Z i ω) C lam + C.val := by
  let f : ℕ → Ω → ℝ := fun k ω =>
    (s06_networkSequence T k).objective (w ω) (fun i => Z i ω) C lam
  have hf (k : ℕ) : Measurable (f k) :=
    (s06_networkSequence T k).measurable_objective hw hZ C lam
  have hb (ω : Ω) : BddBelow (range fun k => f k ω) := by
    refine ⟨2 * C.val, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (s06_networkSequence T k).objective_ge_two _ _ _ _
  obtain ⟨hF, k, hk, hnear⟩ := countable_cost_measurable_near_minimizer f hf hb C.property
  have heq (ω : Ω) : (⨅ k, f k ω) =
      networkF T (w ω) (fun i => Z i ω) C lam :=
    s06_networkSequence_inf_eq T _ _ _ _
  refine ⟨?_, k, hk, ?_⟩
  · convert hF using 1
    funext ω
    exact (heq ω).symm
  intro ω
  simpa only [heq ω] using hnear ω

theorem measurable_networkF {d : ℕ} (T : NetworkGeometry d)
    {Ω : Type*} [MeasurableSpace Ω] {w : Ω → NetworkDensity d}
    {Z : Fin 2 → Ω → NetworkBarrier d} (hw : Measurable w)
    (hZ : ∀ i, Measurable (Z i)) (C : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun ω => networkF T (w ω) (fun i => Z i ω) C lam) :=
  (measurable_networkF_and_near_minimizer T hw hZ C lam).1

/-- The source's field functional is measurable, before applying concentration. -/
theorem measurable_s06_fieldF {d : ℕ} (T : NetworkGeometry d)
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → C(Space d, ℝ)}
    {H : ℕ → Ω → C(Space d, ℝ)} (hX : Measurable X)
    (hH : ∀ k, Measurable (H k)) (ξ α : ℝ) (m n : ℕ)
    (C : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun ω => s06_fieldF T ξ α (fun k => H k ω) (X ω) m n C lam) :=
  measurable_networkF T (measurable_s06_fieldDensity ξ hX)
    (fun i => measurable_s06_fieldBarrier hH m n (T.center i) α) C lam

/-- A deterministic compact-supremum bound on the literal finite barrier.
The cutoff sum includes exactly the finitely many fields used by (5.9). -/
theorem s06_barrier_le_compact_envelope {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (H : ℕ → C(Space d, ℝ)) (m n : ℕ)
    {z x : Space d} (hz : z ∈ K) (hx : x ∈ K) (α : ℝ) :
    s06_barrier (fun k => H k) m n z α x ≤
      (∑ j : Fin (n-m+1), ((⨆ y : K, |H (m+j.val) y|) +
        |α * (j.val : ℝ) * Real.log 2|)) + (⨆ y : K, |H m y|) := by
  classical
  have hnonneg (j : Fin (n-m+1)) : 0 ≤ (⨆ y : K, |H (m+j.val) y|) +
      |α * (j.val : ℝ) * Real.log 2| :=
    add_nonneg (HigherDimLFPP.Conc.iSup_abs_nonneg K _) (abs_nonneg _)
  apply Finset.sup'_le
  intro j hj
  let jj : Fin (n-m+1) := ⟨j, Finset.mem_range.mp hj⟩
  have hsum := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hnonneg k)
    (Finset.mem_univ jj)
  have hHx := HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact hK
    (H (m+j)).continuous hx
  have hHz := HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact hK (H m).continuous hz
  have hnorm := HigherDimLFPP.Conc.iSup_abs_nonneg K (H m)
  have hsum0 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hnonneg k)
  apply max_le
  · have hx' := le_abs_self (H (m+j) x)
    have hz' := neg_le_abs (H m z)
    have ha := neg_le_abs (α * (j : ℝ) * Real.log 2)
    change (⨆ y : K, |H (m+j) y|) + |α * (j : ℝ) * Real.log 2| ≤ _ at hsum
    linarith
  · exact add_nonneg hsum0 hnorm

/-- The logarithm is bounded above by a deterministic base value and a linear
combination of the finitely many compact field suprema. -/
theorem s06_fieldF_log_upper {d : ℕ} (T : NetworkGeometry d)
    {K : Set (Space d)} (hK : IsCompact K) (hUK : T.ambient ⊆ K)
    (ξ α : ℝ) (H : ℕ → C(Space d, ℝ)) (X : C(Space d, ℝ))
    (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter) :
    let MX := ⨆ x : K, |X x|
    let MH := (∑ j : Fin (n-m+1), ((⨆ y : K, |H (m+j.val) y|) +
      |α * (j.val : ℝ) * Real.log 2|)) + (⨆ y : K, |H m y|)
    Real.log (s06_fieldF T ξ α H X m n C lam / C.val) ≤
      |ξ| * MX + lam.val * MH +
        Real.log (s06_fieldF T ξ α (fun _ => 0) 0 m n C lam / C.val) := by
  classical
  dsimp only
  let MX := ⨆ x : K, |X x|
  let MH := (∑ j : Fin (n-m+1), ((⨆ y : K, |H (m+j.val) y|) +
    |α * (j.val : ℝ) * Real.log 2|)) + (⨆ y : K, |H m y|)
  let s := |ξ| * MX + lam.val * MH
  have hMX : 0 ≤ MX := HigherDimLFPP.Conc.iSup_abs_nonneg K _
  have hMH : 0 ≤ MH := add_nonneg
    (Finset.sum_nonneg fun j _ => add_nonneg
      (HigherDimLFPP.Conc.iSup_abs_nonneg K _) (abs_nonneg _))
    (HigherDimLFPP.Conc.iSup_abs_nonneg K _)
  have hlam : 0 ≤ lam.val := zero_le_one.trans lam.property
  have hsX : |ξ| * MX ≤ s := le_add_of_nonneg_right (mul_nonneg hlam hMH)
  have hsH : lam.val * MH ≤ s := le_add_of_nonneg_left (mul_nonneg (abs_nonneg ξ) hMX)
  have hcenter (i : Fin 2) : T.center i ∈ K := by
    apply hUK
    apply T.target_subset i
    intro j
    simpa using (T.halfSide_pos i).le
  have hdensity : ∀ x ∈ T.ambient,
      (s06_fieldDensity ξ X).val x ≤ Real.exp s * (s06_fieldDensity ξ 0).val x := by
    intro x hx
    change Real.exp (ξ * X x) ≤ Real.exp s * Real.exp (ξ * 0)
    rw [mul_zero, Real.exp_zero, mul_one]
    apply Real.exp_le_exp.mpr
    calc
      ξ * X x ≤ |ξ * X x| := le_abs_self _
      _ = |ξ| * |X x| := abs_mul _ _
      _ ≤ |ξ| * MX := mul_le_mul_of_nonneg_left
        (HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact hK X.continuous (hUK hx))
        (abs_nonneg ξ)
      _ ≤ s := hsX
  have hpenalty (G : MarkedPolygonalNetwork T) (i : Fin 2) :
      lam.val * (G.penalty (s06_fieldBarrier H m n (T.center i) α) i -
        G.penalty (s06_fieldBarrier (fun _ => 0) m n (T.center i) α) i) ≤ s := by
    have hU : G.penalty (s06_fieldBarrier H m n (T.center i) α) i ≤ MH := by
      apply sectionPenalty_le_bound (T.interval_pos i) (G.mark i).isCompact_trace
        (T.continuous_coord i) (s06_fieldBarrier H m n (T.center i) α).val.continuous
      intro x hx
      exact s06_barrier_le_compact_envelope hK H m n (hcenter i)
        (hUK (T.target_subset i (G.mark_subset_target i hx))) α
    have hU0 := G.penalty_nonneg
      (s06_fieldBarrier (fun _ => 0) m n (T.center i) α) i
    have hmul := mul_le_mul_of_nonneg_left hU hlam
    nlinarith only [hmul, mul_nonneg hlam hU0, hsH]
  have hcompare := networkF_le_exp_mul T (s06_fieldDensity ξ 0) (s06_fieldDensity ξ X)
    (fun i => s06_fieldBarrier (fun _ => 0) m n (T.center i) α)
    (fun i => s06_fieldBarrier H m n (T.center i) α) C lam hdensity hpenalty
  have hF : 0 < s06_fieldF T ξ α H X m n C lam := networkF_pos T _ _ _ _
  have hF0 : 0 < s06_fieldF T ξ α (fun _ => 0) 0 m n C lam := networkF_pos T _ _ _ _
  have hlog := Real.log_le_log hF hcompare
  change Real.log (s06_fieldF T ξ α H X m n C lam) ≤
    Real.log (Real.exp s * s06_fieldF T ξ α (fun _ => 0) 0 m n C lam) at hlog
  rw [Real.log_mul (Real.exp_pos s).ne' hF0.ne', Real.log_exp] at hlog
  rw [Real.log_div hF.ne' C.property.ne', Real.log_div hF0.ne' C.property.ne']
  refine (sub_le_sub_right hlog (Real.log C.val)).trans (le_of_eq ?_)
  simp only [s, MX, MH]
  ring

/-- Compact field supremum integrability implies integrability of the actual
source logarithm. No objective-integrability hypothesis is used. -/
theorem integrable_log_s06_fieldF_of_compactSup {d : ℕ} (T : NetworkGeometry d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : Set (Space d)} (hK : IsCompact K) (hUK : T.ambient ⊆ K)
    {X : Ω → C(Space d, ℝ)} {H : ℕ → Ω → C(Space d, ℝ)}
    (hX : Measurable X) (hH : ∀ k, Measurable (H k))
    (hXsup : Integrable (fun ω => ⨆ x : K, |X ω x|) P)
    (hHsup : ∀ k, Integrable (fun ω => ⨆ x : K, |H k ω x|) P)
    (ξ α : ℝ) (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter) :
    Integrable (fun ω => Real.log
      (s06_fieldF T ξ α (fun k => H k ω) (X ω) m n C lam / C.val)) P := by
  classical
  let MX : Ω → ℝ := fun ω => ⨆ x : K, |X ω x|
  let MH : Ω → ℝ := fun ω =>
    (∑ j : Fin (n-m+1), ((⨆ y : K, |H (m+j.val) ω y|) +
      |α * (j.val : ℝ) * Real.log 2|)) + (⨆ y : K, |H m ω y|)
  have hiMH : Integrable MH P :=
    (integrable_finsetSum Finset.univ (fun j _ =>
      (hHsup (m+j.val)).add (integrable_const _))).add (hHsup m)
  have hib : Integrable (fun ω => |ξ| * MX ω + lam.val * MH ω +
      Real.log (s06_fieldF T ξ α (fun _ => 0) 0 m n C lam / C.val)) P :=
    ((hXsup.const_mul |ξ|).add (hiMH.const_mul lam.val)).add (integrable_const _)
  apply hib.mono' ((measurable_s06_fieldF T hX hH ξ α m n C lam).div_const C.val).log.aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  have hlow : 1 ≤ s06_fieldF T ξ α (fun k => H k ω) (X ω) m n C lam / C.val := by
    apply (le_div_iff₀ C.property).mpr
    have hh := networkF_ge_two T (s06_fieldDensity ξ (X ω))
      (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam
    change 2 * C.val ≤ s06_fieldF T ξ α (fun k => H k ω) (X ω) m n C lam at hh
    linarith only [hh, C.property]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlow)]
  exact s06_fieldF_log_upper T hK hUK ξ α (fun k => H k ω) (X ω) m n C lam

/-- In the sharp model, all compact-supremum inputs above follow directly from
the proved band-field theorem. This is the literal source log-F integrability. -/
theorem integrable_log_s06_sharpFieldF {d : ℕ} (T : NetworkGeometry d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (κ : NoiseKernel d)
    {H : ℕ → Ω → C(Space d, ℝ)}
    (hsharp : ∀ k : ℕ, IsSharpVersion P W κ (k : ℝ≥0) (fun x ω => H k ω x))
    (ξ α : ℝ) (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter) :
    Integrable (fun ω => Real.log
      (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n C lam / C.val)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hm (k : ℕ) : Measurable (H k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hsharp k).measurable x)
  have hK : IsCompact (closure T.ambient) := T.ambient_bounded.isCompact_closure
  have hi (k : ℕ) : Integrable (fun ω => ⨆ x : closure T.ambient, |H k ω x|) P :=
    HigherDimLFPP.IsBandVersion.integrable_iSup_abs_of_isCompact κ.property hW
      (dyadicScale (k : ℝ≥0)).property (hsharp k) hK
  exact integrable_log_s06_fieldF_of_compactSup T hK subset_closure
    (hm n) hm (hi n) hi ξ α m n C lam

end PositiveQMetric
