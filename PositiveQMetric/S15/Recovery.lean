import PositiveQMetric.S15.Inputs
import PositiveQMetric.S12.WeightedRecovery

/-!
# Recovery for the original weak-metric sequence (SV-15.8)

Proposition 13.11, paper p. 63, text lines 3348–3359. In the enhanced limit
identified by the diagonal LFPP construction (SV-15.7), every finite limiting
path is recovered by paths of the ORIGINAL sequence `Dn`, with Euclidean
uniform convergence on the original parameter interval and convergence of
lengths; rational endpoints stay fixed and recoveries stay in a prescribed
open neighborhood. The quantitative rational-link construction of Lemma 12.8
(SV-11.18) applied to the original sequence is the input; the diagonal choice
`(a_j, η_j) → 0` (SV-11.19's argument) and the reverse `liminf` inequality,
from epigraph convergence and the compact Stieltjes lower bound of SV-12.12,
are proved here. Constant (possibly singular) paths recover by themselves.

Initial indices: a path of the original weak metric need not exist at small
indices (the weak metrics may be singular), so the per-index clauses hold
from an explicit index `N` on; uniform convergence and length convergence
are tail statements anyway (IMPRECISE in the blueprint sketch's `∀ n`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- Slow diagonal index: given thresholds `N j`, an index `j n → ∞` with
`N (j n) ≤ n` from one fixed index on. -/
theorem exists_diagonal_index (N : ℕ → ℕ) :
    ∃ (M0 : ℕ) (j : ℕ → ℕ), (∀ n, M0 ≤ n → N (j n) ≤ n) ∧ Tendsto j atTop atTop := by
  classical
  let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N
  have hNM : ∀ k, N k ≤ M k := fun k =>
    Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  let j : ℕ → ℕ := fun n => Nat.findGreatest (fun k => M k ≤ n) n
  refine ⟨M 0, j, ?_, ?_⟩
  · intro n hn
    have : M (j n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => M k ≤ n) (Nat.zero_le n) hn
    exact (hNM _).trans this
  · rw [tendsto_atTop_atTop]
    intro J
    refine ⟨max (M J) J, fun n hn => ?_⟩
    exact Nat.le_findGreatest (P := fun k => M k ≤ n) (le_of_max_le_right hn)
      (le_of_max_le_left hn)

/-- Length of a path constant on its parameter interval is zero. -/
theorem len_eq_zero_of_const {α : Type*} (D : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (hconst : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P s = P t) : D.len P a b = 0 := by
  unfold ExtMetric.len LQGMetric.MetricGeometry.curveLength
  apply eVariationOn.constant_on
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  simp only [Function.comp_apply, hconst s hs t ht]

/-- SV-15.8: recovery of a finite limiting path, on the unit parameter
interval, by paths of the original sequence `Dn`. `hval` is Euclidean
continuity of the identity on the limit's finite component (bounded metric
balls, Proposition 12.7); `hepi` is the epigraph convergence of the original
sequence retained in the enhanced limit. -/
theorem original_sequence_recovery {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hval : Continuous D.val)
    (hquant : QuantitativeRationalLinkRecoveryInput Dn D)
    (hepi : EpigraphConvergenceInput Dn D)
    {P : ℝ → Space d} (hP : D.IsCurve P 0 1) (hfin : D.len P 0 1 < ∞)
    {O : Set (Space d)} (hO : IsOpen O) (hPO : MapsTo P (Icc 0 1) O) :
    ∃ (N : ℕ) (Qn : ℕ → ℝ → Space d),
      (∀ n, N ≤ n → (Dn n).IsCurve (Qn n) 0 1 ∧ ContinuousOn (Qn n) (Icc 0 1) ∧
        MapsTo (Qn n) (Icc 0 1) O) ∧
      TendstoUniformlyOn Qn P atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Qn n) 0 1) atTop (𝓝 (D.len P 0 1)) ∧
      (∀ p : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt p → ∀ n, N ≤ n → Qn n 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → ∀ n, N ≤ n → Qn n 1 = P 1) := by
  classical
  have hPe : ContinuousOn P (Icc 0 1) := by
    have h := hval.comp_continuousOn hP.2
    simpa only [Function.comp_def, D.val_pt] using h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s ≠ P t
  swap
  · -- constant paths recover by themselves
    push Not at hnc
    refine ⟨0, fun _ _ => P 0, fun n _ => ⟨⟨zero_le_one, continuousOn_const⟩,
      continuousOn_const, fun _ _ => hPO h0⟩, ?_, ?_, fun _ _ _ _ => rfl,
      fun _ _ _ _ => (hnc 0 h0 1 h1)⟩
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun n t ht => by
        simp only [hnc t ht 0 h0, dist_self, hε]
    · rw [len_eq_zero_of_const D hnc]
      have hz : ∀ n, (Dn n).len (fun _ => P 0) 0 1 = 0 := fun n =>
        len_eq_zero_of_const (Dn n) (fun _ _ _ _ => rfl)
      simp only [hz]
      exact tendsto_const_nhds
  -- nonconstant paths: clearance of the compact image
  have hKc : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hPe
  have hKO : P '' Icc 0 1 ⊆ O := image_subset_iff.mpr hPO
  obtain ⟨r, hr, hrO⟩ := hKc.exists_thickening_subset_open hO hKO
  let a : ℕ → ℝ := fun j => r / ((j : ℝ) + 2)
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have ha : ∀ j, 0 < a j := fun j => by positivity
  have hη : ∀ j, 0 < η j := fun j => by positivity
  have har : ∀ j, a j ≤ r := fun j => by
    apply div_le_self hr.le
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hball : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (P t) (a j) ⊆ O := by
    intro j t ht
    exact (Metric.ball_subset_ball (har j)).trans
      ((Metric.ball_subset_thickening (mem_image_of_mem P ht) r).trans hrO)
  have hev := fun j => hquant P hP hfin hnc O hO hPO (a j) (η j) (ha j) (hη j) (hball j)
  choose N hN using fun j => eventually_atTop.mp (hev j)
  obtain ⟨M0, jn, hjn, hjtend⟩ := exists_diagonal_index N
  have hex : ∀ n, M0 ≤ n → ∃ Q : ℝ → Space d,
      (Dn n).IsCurve Q 0 1 ∧ ContinuousOn Q (Icc 0 1) ∧ MapsTo Q (Icc 0 1) O ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (Q t) (P t) < a (jn n)) ∧
      (Dn n).len Q 0 1 ≤ D.len P 0 1 + ENNReal.ofReal (η (jn n)) ∧
      (∀ p : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt p → Q 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Q 1 = P 1) :=
    fun n hn => hN (jn n) n (hjn n hn)
  let Qn : ℕ → ℝ → Space d := fun n =>
    if h : M0 ≤ n then (hex n h).choose else fun _ => P 0
  have hQ : ∀ n (h : M0 ≤ n),
      (Dn n).IsCurve (Qn n) 0 1 ∧ ContinuousOn (Qn n) (Icc 0 1) ∧
      MapsTo (Qn n) (Icc 0 1) O ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (Qn n t) (P t) < a (jn n)) ∧
      (Dn n).len (Qn n) 0 1 ≤ D.len P 0 1 + ENNReal.ofReal (η (jn n)) ∧
      (∀ p : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt p → Qn n 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Qn n 1 = P 1) := by
    intro n h
    have hs := (hex n h).choose_spec
    simp only [Qn, dif_pos h]
    exact hs
  -- the common compact
  let K' : Set (Space d) := Metric.cthickening r (P '' Icc 0 1)
  have hK' : IsCompact K' := hKc.cthickening
  have hQK : ∀ n, MapsTo (Qn n) (Icc 0 1) K' := by
    intro n t ht
    by_cases h : M0 ≤ n
    · exact Metric.mem_cthickening_of_dist_le _ (P t) r _ (mem_image_of_mem P ht)
        (((hQ n h).2.2.2.1 t ht).le.trans (har _))
    · have hq : Qn n t = P 0 := by simp only [Qn, dif_neg h]
      rw [hq]
      exact Metric.self_subset_cthickening _ (mem_image_of_mem P h0)
  have hQc : ∀ n, ContinuousOn (Qn n) (Icc 0 1) := by
    intro n
    by_cases h : M0 ≤ n
    · exact (hQ n h).2.1
    · have hq : Qn n = fun _ => P 0 := by simp only [Qn, dif_neg h]
      rw [hq]
      exact continuousOn_const
  -- uniform convergence
  have hunif : TendstoUniformlyOn Qn P atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (r / ε)
    have haJ : a J < ε := by
      have hJ2 : (0 : ℝ) < (J : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hJ2]
      rw [div_lt_iff₀ hε] at hJ
      nlinarith
    filter_upwards [eventually_ge_atTop M0, hjtend.eventually (eventually_ge_atTop J)]
      with n hn hjJ t ht
    rw [dist_comm]
    have hmono : a (jn n) ≤ a J := by
      apply div_le_div_of_nonneg_left hr.le (by positivity)
      have : (J : ℝ) ≤ (jn n : ℝ) := Nat.cast_le.mpr hjJ
      linarith
    exact ((hQ n hn).2.2.2.1 t ht).trans_le hmono |>.trans haJ
  refine ⟨M0, Qn, fun n hn => ⟨(hQ n hn).1, (hQ n hn).2.1, (hQ n hn).2.2.1⟩, hunif, ?_,
    fun p hp n hn => (hQ n hn).2.2.2.2.2.1 p hp,
    fun q hq n hn => (hQ n hn).2.2.2.2.2.2 q hq⟩
  -- length convergence: lower bound
  have hlow : D.len P 0 1 ≤ liminf (fun n => (Dn n).len (Qn n) 0 1) atTop := by
    have hw := weightedLen_le_liminf_of_uniformly D Dn (w := fun _ => (1 : ℝ))
      (wn := fun _ _ => (1 : ℝ)) hK' hepi hPe hQc
      (fun t ht => Metric.self_subset_cthickening _ (mem_image_of_mem P ht)) hQK hunif
      continuousOn_const (fun _ => continuousOn_const)
      (by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun n x _ => by simp only [dist_self, hε])
    simp only [ExtMetric.weightedLen_const _ _ zero_le_one, ENNReal.ofReal_one,
      one_mul] at hw
    exact hw
  -- upper bound
  have hup : limsup (fun n => (Dn n).len (Qn n) 0 1) atTop ≤ D.len P 0 1 := by
    have hlim : Tendsto (fun n => D.len P 0 1 + ENNReal.ofReal (η (jn n))) atTop
        (𝓝 (D.len P 0 1)) := by
      have hη0 : Tendsto (fun n => η (jn n)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hjtend
      have h := (ENNReal.tendsto_ofReal hη0)
      rw [ENNReal.ofReal_zero] at h
      simpa only [add_zero] using tendsto_const_nhds.add h
    calc limsup (fun n => (Dn n).len (Qn n) 0 1) atTop
        ≤ limsup (fun n => D.len P 0 1 + ENNReal.ofReal (η (jn n))) atTop :=
          limsup_le_limsup (eventually_atTop.mpr ⟨M0, fun n hn => (hQ n hn).2.2.2.2.1⟩)
      _ = D.len P 0 1 := hlim.limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.exists_diagonal_index
#print axioms PositiveQMetric.S15.original_sequence_recovery
