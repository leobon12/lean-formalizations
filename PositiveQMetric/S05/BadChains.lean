import HigherDimLFPP.Perc.Peierls
import HigherDimLQGMetric.DGZ.Discretize
import PositiveQMetric.S04.Crossing
import HigherDimLQGMetric.Metric.Partition
import HigherDimLQGMetric.Sec6.Curves
import HigherDimLFPP.Perc.Clusters

/-!
# Measurable bad-chain events and deterministic shell detection

SV-05.4, the percolative step of Lemma 5.2, paper text lines 1236–1248
(PDF p. 23). Bad chains use finite lattice lists, so the event is measurable
before any field-chosen path is considered. The product hypothesis below
is the full finite-family product bound, not pairwise independence.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- A bad star-chain from one of finitely many allowed initial sites exits
its lattice `L`-box. This is a countable mesh event. -/
def spanningBadChain {d : ℕ} {Ω : Type*} (bad : Zd d → Set Ω)
    (A : Finset (Zd d)) (L : ℕ) : Set Ω :=
  {ω | ∃ x ∈ A, ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
    (∀ y ∈ γ, ω ∈ bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x}

theorem measurableSet_spanningBadChain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {bad : Zd d → Set Ω} (hbad : ∀ z, MeasurableSet (bad z))
    (A : Finset (Zd d)) (L : ℕ) : MeasurableSet (spanningBadChain bad A L) := by
  classical
  simp only [spanningBadChain, ofPred_exists, ofPred_and, ofPred_forall]
  exact MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun γ => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter
        ((MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => hbad y).inter
          (by measurability))))

/-- The precise finite-initial-site Peierls estimate used in SV-05.4. -/
theorem spanningBadChain_probability {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (bad : Zd d → Set Ω) (range : ℕ) (p₀ theta : ℝ≥0∞)
    (hbad : ∀ z, P (bad z) ≤ p₀) (hproduct : ProductBound P bad range)
    (htheta : theta ≤ 1) (hsmall : p₀ ≤ theta ^ ((range + 1) ^ d))
    (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (A : Finset (Zd d)) (L : ℕ) :
    P (spanningBadChain bad A L) ≤ A.card * (2⁻¹ : ℝ≥0∞) ^ L := by
  classical
  have heq : spanningBadChain bad A L = ⋃ x ∈ A,
      {ω | ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, ω ∈ bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x} := by
    ext ω
    simp only [spanningBadChain, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  calc
    _ ≤ ∑ x ∈ A, P {ω | ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, ω ∈ bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ A, (2⁻¹ : ℝ≥0∞) ^ L :=
      Finset.sum_le_sum fun x _ => peierlsD d P bad range p₀ theta
        hbad hproduct htheta hsmall hcount x L
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- If no bad chain spans the required distance, a discretized prefix
must encounter a good site. Every such site has a completed wide-shell
crossing later on the original path. All conditions are literal geometric
conditions on the prefix, its future endpoint, and the deterministic mesh. -/
theorem good_wide_shell_of_no_bad_chain {d : ℕ}
    {P : ℝ → Rd d} {a t b s R : ℝ} {N L : ℕ}
    (hs : 0 < s) (hR : 1 ≤ R) (ha : a ≤ t) (htb : t ≤ b)
    (hP : ContinuousOn P (Icc a b))
    (hbox : MapsTo P (Icc a t) (obox (latPt s (0 : Zd d)) (s * N)))
    (hN : 1 ≤ N) (bad : Zd d → Prop)
    (hfar : ∀ u ∈ Icc a t, ∃ i,
      (2 * R + 1) * s < |P b i - P u i|)
    (hsep : ∃ i, ((L : ℝ) + 2) * s < |P t i - P a i|)
    (hno : ¬ ∃ x : Zd d, WithinInf ((N : ℤ) - 1) x 0 ∧
      ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x) :
    ∃ (z : Zd d) (u v : ℝ), ¬ bad z ∧ a ≤ u ∧ u < v ∧ v ≤ b ∧
      P u ∈ lsph (latPt s z) (R * s) ∧
      P v ∈ lsph (latPt s z) (2 * R * s) ∧
      MapsTo P (Icc u v) (cbox (latPt s z) (2 * R * s) \ obox (latPt s z) (R * s)) := by
  classical
  obtain ⟨γ, x, y, -, hchain, hhead, hlast, hstart, hstop, hsites⟩ :=
    exists_discretization hs 0 hN ha (hP.mono (Icc_subset_Icc le_rfl htb)) hbox
  have hyγ : y ∈ γ := List.mem_of_getLast? hlast
  have hxγ : x ∈ γ := List.mem_of_head? hhead
  have hxy : ¬ WithinInf (L : ℤ) y x := by
    intro hclose
    obtain ⟨i, hi⟩ := hsep
    have h₁ := hstart i
    have h₂ := hstop i
    have h₃ : |(y i : ℝ) - x i| ≤ L := by exact_mod_cast hclose i
    have hmesh : |latPt s y i - latPt s x i| ≤ s * L := by
      simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left h₃ hs.le
    have htri := abs_sub_le (P t i) (latPt s y i) (P a i)
    have htri' := abs_sub_le (latPt s y i) (latPt s x i) (P a i)
    rw [abs_sub_comm (latPt s x i)] at htri'
    nlinarith
  have hexgood : ∃ z ∈ γ, ¬ bad z := by
    by_contra h
    push Not at h
    exact hno ⟨x, (hsites x hxγ).1, γ, hhead,
      hchain.imp (fun _ _ h => h.sAdj), h, y, hyγ, hxy⟩
  obtain ⟨z, hzγ, hzgood⟩ := hexgood
  obtain ⟨w, hw, hnear⟩ := (hsites z hzγ).2.2
  have hinner : P w ∈ cbox (latPt s z) (R * s) := fun i => by
    have hi := hnear i
    nlinarith
  have houter : P b ∉ obox (latPt s z) (2 * R * s) := by
    intro h
    obtain ⟨i, hi⟩ := hfar w hw
    have h₁ := h i
    have h₂ := hnear i
    have htri := abs_sub_le (P b i) (latPt s z i) (P w i)
    rw [abs_sub_comm (latPt s z i)] at htri
    nlinarith
  obtain ⟨u, v, hu, huv, hv, hpu, hpv, hconf, -⟩ :=
    (isShellPair_box (latPt s z) (show R * s < 2 * R * s by nlinarith)).exists_crossing_of_le
      (a := w) (b := b) (hw.2.trans htb)
      (hP.mono (Icc_subset_Icc hw.1 le_rfl)) hinner houter
  exact ⟨z, u, v, hzgood, hw.1.trans hu, huv, hv, hpu, hpv, hconf⟩

/-- A prefix stopping at one third of a macroscopic coordinate displacement
is well before the terminal point, uniformly at every point of that prefix. -/
theorem exists_detection_prefix {d : ℕ} {P : ℝ → Rd d} {a b w : ℝ}
    (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hw : 0 < w)
    (i : Fin d) {sigma : ℝ} (hsigma : |sigma| = 1)
    (hdisp : w ≤ sigma * (P b i - P a i)) :
    ∃ t ∈ Icc a b,
      |P t i - P a i| = w / 3 ∧
      ∀ u ∈ Icc a t, 2 * w / 3 ≤ |P b i - P u i| := by
  let f : Rd d → ℝ := fun x => sigma * (x i - P a i)
  have hf : Continuous f := continuous_const.mul
    ((PiLp.continuous_apply 2 _ i).sub continuous_const)
  let U := {x : Rd d | f x < w / 3}
  have hU : IsOpen U := isOpen_lt hf continuous_const
  have haU : P a ∈ U := by dsimp [U, f]; simp; positivity
  have hbU : P b ∉ U := by dsimp [U, f]; linarith
  obtain ⟨t, ht, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
    hU hP haU ⟨hab, le_rfl⟩ hbU
  rw [hU.frontier_eq] at hfront
  have hclosed : closure U ⊆ {x | f x ≤ w / 3} :=
    closure_minimal (fun x hx => (show f x ≤ w / 3 from le_of_lt hx))
      (isClosed_le hf continuous_const)
  have hlevel : f (P t) = w / 3 := le_antisymm (hclosed hfront.1) (not_lt.mp hfront.2)
  refine ⟨t, ht, ?_, ?_⟩
  · have he := congrArg abs hlevel
    simpa only [f, abs_mul, hsigma, one_mul, abs_of_pos (by positivity : 0 < w / 3)] using he
  · intro u hu
    have huval : f (P u) ≤ w / 3 := by
      rcases hu.2.eq_or_lt with h | h
      · simpa only [h] using hlevel.le
      · exact (hbefore u ⟨hu.1, h⟩).le
    have hprod : 2 * w / 3 ≤ sigma * (P b i - P u i) := by
      dsimp [f] at huval
      nlinarith
    have hprodabs := le_abs_self (sigma * (P b i - P u i))
    rw [abs_mul, hsigma, one_mul] at hprodabs
    exact hprod.trans hprodabs

/-- Deterministic detection for a whole macroscopic path. The two mesh
smallness inequalities are the explicit geometric choices made before limits.
No field-dependent choice enters the bad-chain event. -/
theorem macroscopic_good_wide_shell {d : ℕ}
    {P : ℝ → Rd d} {a b s R w : ℝ} {N L : ℕ}
    (hs : 0 < s) (hR : 1 ≤ R) (hw : 0 < w) (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b))
    (hbox : MapsTo P (Icc a b) (obox (latPt s (0 : Zd d)) (s * N)))
    (hN : 1 ≤ N) (bad : Zd d → Prop)
    (hmacro : ∃ i, w ≤ |P b i - P a i|)
    (hsmall₁ : ((L : ℝ) + 2) * s < w / 3)
    (hsmall₂ : (2 * R + 1) * s < 2 * w / 3)
    (hno : ¬ ∃ x ∈ boxF (0 : Zd d) N,
      ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x) :
    ∃ (z : Zd d) (u v : ℝ), ¬ bad z ∧ a ≤ u ∧ u < v ∧ v ≤ b ∧
      P u ∈ lsph (latPt s z) (R * s) ∧
      P v ∈ lsph (latPt s z) (2 * R * s) ∧
      MapsTo P (Icc u v) (cbox (latPt s z) (2 * R * s) \ obox (latPt s z) (R * s)) := by
  obtain ⟨i, hi⟩ := hmacro
  have hsigned : ∃ sigma : ℝ, |sigma| = 1 ∧ w ≤ sigma * (P b i - P a i) := by
    rcases le_total 0 (P b i - P a i) with h | h
    · exact ⟨1, by norm_num, by simpa only [abs_of_nonneg h, one_mul] using hi⟩
    · exact ⟨-1, by norm_num, by simpa only [abs_of_nonpos h, neg_one_mul] using hi⟩
  obtain ⟨sigma, hsigma, hdisp⟩ := hsigned
  obtain ⟨t, ht, hlevel, hfar⟩ := exists_detection_prefix hab hP hw i hsigma hdisp
  apply good_wide_shell_of_no_bad_chain hs hR ht.1 ht.2 hP
    (hbox.mono_left (Icc_subset_Icc le_rfl ht.2)) hN bad
    (fun u hu => ⟨i, hsmall₂.trans_le (hfar u hu)⟩)
    ⟨i, by rw [hlevel]; exact hsmall₁⟩
  rintro ⟨x, hx, γ, hhead, hchain, hbad, hlarge⟩
  exact hno ⟨x, mem_boxF.mpr (hx.mono (by omega)), γ, hhead, hchain, hbad, hlarge⟩

end PositiveQMetric

#print axioms PositiveQMetric.spanningBadChain_probability
#print axioms PositiveQMetric.good_wide_shell_of_no_bad_chain
#print axioms PositiveQMetric.macroscopic_good_wide_shell
