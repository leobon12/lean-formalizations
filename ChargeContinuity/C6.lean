import ChargeContinuity.C6Meas
import ChargeContinuity.C1Main

/-!
# The gradient of `g`, and the measurable choice of `ν`

* `exists_vague_subseq`: subprobabilities have vaguely convergent subsequences;
* `main_a : Skel.StC6a d` (in `C6Grad`), `main_b : Skel.StC6b d`.

For part b ONE Borel selection is enough: of a whole sequence of codes `c_n` with `obj(c_n) ≤ F + 1/(n+1)` for which `ν_{c_n}` converges vaguely. The set of these sequences is Borel in the state and the sequence, and it is not empty where `F < ∞`; no minimal cells are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric StrongConfluence NonposCharge
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs.Mean (Fld)
open LBMHigherDim (IsVagueLimitSeq vagueLim isVagueLimitSeq_vagueLim exists_isVagueLimitSeq_of_family measurable_vagueLim measurableSet_exists_isVagueLimitSeq)
open GMCTilings (cutoffBall vagueFam continuous_cutoffBall hasCompactSupport_cutoffBall continuous_vagueFam hasCompactSupport_vagueFam)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal unitInterval

namespace ChargeContinuity.C6
variable {d : ℕ}

theorem exists_vague_subseq {μs : ℕ → Measure (Space d)} (h1 : ∀ n, μs n univ ≤ 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν, IsVagueLimitSeq (fun n => μs (φ n)) ν := by
  have hfin : ∀ n, IsFiniteMeasure (μs n) := fun n => ⟨(h1 n).trans_lt ENNReal.one_lt_top⟩
  let f : ℕ ⊕ ℕ × ℕ → Space d → ℝ := Sum.elim (fun n => cutoffBall d n) fun p => vagueFam d p.1 p.2
  have hb : ∀ i, ∃ C : ℝ, ∀ z, ‖f i z‖ ≤ C := fun i => by
    rcases i with n | p
    · exact (continuous_cutoffBall n).bounded_above_of_compact_support (hasCompactSupport_cutoffBall n)
    · exact (continuous_vagueFam p.1 p.2).bounded_above_of_compact_support (hasCompactSupport_vagueFam p.1 p.2)
  choose C hC using hb
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  have hm : ∀ n, (fun i => ∫ z, f i z ∂μs n) ∈ univ.pi fun i => Icc (-C i) (C i) := fun n i _ => by
    have h2 := norm_integral_le_of_norm_le_const (μ := μs n) (ae_of_all _ (hC i))
    have h3 : (μs n).real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 n)
    exact abs_le.1 (h2.trans (mul_le_of_le_one_right (hC0 i) h3))
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun i => isCompact_Icc (a := -C i) (b := C i)).tendsto_subseq hm
  rw [tendsto_pi_nhds] at hlim
  exact ⟨φ, hφ, exists_isVagueLimitSeq_of_family (fun _ => inferInstance) (fun n => ⟨_, hlim (Sum.inl n)⟩) fun n j => ⟨_, hlim (Sum.inr (n, j))⟩⟩

theorem standardBorel_seq (d : ℕ) : StandardBorelSpace (ℕ → C(I, Space d) × ℝ) := @StandardBorelSpace.pi_countable ℕ _ (fun _ => C(I, Space d) × ℝ) _ fun _ => inferInstance

theorem standardBorel_code (d : ℕ) : StandardBorelSpace (Code d) := by
  have := standardBorel_seq d
  infer_instance

theorem standardBorel_codes (d : ℕ) : StandardBorelSpace (ℕ → Code d) := @StandardBorelSpace.pi_countable ℕ _ (fun _ => Code d) _ fun _ => standardBorel_code d

variable {Q : Par d} {R : Set (St d)}

/-- `F` is an infimum over codes -/
theorem iInf_objB (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {x : St d} (hx : x ∈ R) (hD : Reg (Q.E x)) : ⨅ c, ⨅ _ : (x, c) ∈ VB Q R, objB Q (x, c) = Q.F x := by
  refine le_antisymm (le_iInf₂ fun G hG => ?_) (le_iInf₂ fun c hc => ?_)
  · obtain ⟨c, hc, he⟩ := exists_mem hx hD hw hG
    exact iInf₂_le_of_le c hc ((objB_eq hw hw0 hD hc).trans he).le
  · rw [objB_eq hw hw0 hD hc]; exact iInf₂_le _ (isGr_of_mem hc)

/-- the sequences of near minimizers with a weak limit; `V` is a Borel version of `F` -/
def NM (Q : Par d) (R : Set (St d)) (V : St d → ℝ≥0∞) : Set (St d × (ℕ → Code d)) :=
  {p | (∀ n, (p.1, p.2 n) ∈ VB Q R ∧ objB Q (p.1, p.2 n) ≤ V p.1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧ ∃ ν, IsVagueLimitSeq (fun n => nub Q R (p.1, p.2 n)) ν}

theorem measurableSet_NM (hQ : Measurable Q.D) (hRm : MeasurableSet R) (hR : ∀ x ∈ R, Reg (Q.E x)) (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {V : St d → ℝ≥0∞} (hV : Measurable V) :
    MeasurableSet (NM Q R V) := by
  have hc : ∀ n, Measurable fun p : St d × (ℕ → Code d) => (p.1, p.2 n) := fun n => by fun_prop
  have e1 : MeasurableSet {p : St d × (ℕ → Code d) | ∀ n, (p.1, p.2 n) ∈ VB Q R ∧ objB Q (p.1, p.2 n) ≤ V p.1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.inter (s₁ := {p : St d × (ℕ → Code d) | (p.1, p.2 n) ∈ VB Q R}) ((measurableSet_VB hQ hRm).preimage (hc n))
      (measurableSet_le ((measurable_objB hQ hw).comp (hc n)) ((hV.comp measurable_fst).add measurable_const))
  exact e1.inter (measurableSet_exists_isVagueLimitSeq (μs := fun n (p : St d × (ℕ → Code d)) => nub Q R (p.1, p.2 n)) (fun _ _ => inferInstance) fun n f hf hfc => (measurable_nub hQ hRm hR hw hw0 hf hfc).comp (hc n))

theorem exists_NM (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {x : St d} (hx : x ∈ R) (hD : Reg (Q.E x)) (hF : Q.F x ≠ ∞) {V : St d → ℝ≥0∞} (hV : Q.F x = V x) : ∃ s, (x, s) ∈ NM Q R V := by
  have h1 : ∀ n : ℕ, ∃ c, (x, c) ∈ VB Q R ∧ objB Q (x, c) < Q.F x + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    have h2 : Q.F x < Q.F x + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.lt_add_right hF (ENNReal.ofReal_pos.2 (by positivity)).ne'
    conv_lhs at h2 => rw [← iInf_objB hw hw0 hx hD]
    simp only [iInf_lt_iff] at h2
    obtain ⟨c, hc, h3⟩ := h2
    exact ⟨c, hc, h3⟩
  choose c hc hlt using h1
  obtain ⟨φ, hφ, ν, hν⟩ := exists_vague_subseq (μs := fun n => nub Q R (x, c n)) fun n => nub_univ_le _
  refine ⟨fun n => c (φ n), fun n => ⟨hc _, (hlt _).le.trans ?_⟩, ν, hν⟩
  rw [hV]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_))
  have := hφ.id_le n
  simp only [id] at this
  have h3 : (n : ℝ) ≤ φ n := by exact_mod_cast this
  linarith

theorem isLim_of_NM (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {x : St d} (hD : Reg (Q.E x)) {V : St d → ℝ≥0∞} (hV : Q.F x = V x) {s : ℕ → Code d} (hs : (x, s) ∈ NM Q R V) :
    Q.IsLim x (vagueLim fun n => nub Q R (x, s n)) := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨fun n => gr (s n), fun n => isGr_of_mem (h1 n).1, ?_, ?_⟩
  · have h3 : Tendsto (fun n : ℕ => Q.F x + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (Q.F x)) := by
      have h4 := (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).const_add (Q.F x)
      rwa [ENNReal.ofReal_zero, add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => iInf₂_le _ (isGr_of_mem (h1 n).1)) fun n => ?_
    have h5 := (h1 n).2
    rw [objB_eq hw hw0 hD (h1 n).1, ← hV] at h5
    exact h5
  · have h3 := isVagueLimitSeq_vagueLim h2
    have h4 : (fun n => nub Q R (x, s n)) = fun n => (Q.obj x (gr (s n)))⁻¹ • (gr (s n)).mass (Q.E x) Q.w := funext fun n => nub_of_mem (h1 n).1
    rw [h4] at h3 ⊢
    exact h3

/-- **`C6`, part b** -/
theorem main_b (d : ℕ) [NeZero d] : Skel.StC6b d := by
  intro hd K χ pw Q ht hD hW hl Ω _ P S
  have hl0 := zero_le_one.trans hl
  have hw := hW.smooth.continuousOn
  have hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z := fun z hz => zero_le_one.trans (hW.one_le z hz)
  have hQ : Measurable Q.D := hD.measurable
  have := standardBorel_code d
  have := standardBorel_codes d
  have hprob := C1.isProbabilityMeasure_st S
  set μ := P.map (stX S) with hμ
  have hreg : ∀ᵐ x ∂μ, Reg (Q.E x) := C1.ae_reg_state hd hD S
  let R : Set (St d) := (toMeasurable μ {x | ¬ Reg (Q.E x)})ᶜ
  have hRm : MeasurableSet R := (measurableSet_toMeasurable _ _).compl
  have hR : ∀ x ∈ R, Reg (Q.E x) := fun x hx => by_contra fun h => hx (subset_toMeasurable μ _ h)
  have hRae : ∀ᵐ x ∂μ, x ∈ R := by
    refine mem_ae_iff.2 ?_
    change μ Rᶜ = 0
    rw [compl_compl, measure_toMeasurable]; exact hreg
  obtain ⟨V, hV, hVe⟩ := A5.exists_version_iInf (Y := id) measurable_id (measurableSet_VB hQ hRm) (measurable_objB hQ hw) μ
  have hB := measurableSet_NM hQ hRm hR hw hw0 hV
  obtain ⟨s, hs, hsB⟩ := A5.exists_selection hB μ
  let T : Set (St d) := {x | (x, s x) ∈ NM Q R V} ∩ {x | V x < ENNReal.ofReal (Real.exp Q.cap)}
  have hT : MeasurableSet T := (hB.preimage (measurable_id.prodMk hs)).inter (measurableSet_lt hV measurable_const)
  have hnu : Measurable fun x => vagueLim fun n => nub Q R (x, s x n) :=
    measurable_vagueLim (μs := fun n x => nub Q R (x, s x n)) (fun _ _ => inferInstance) fun n f hf hfc =>
      (measurable_nub hQ hRm hR hw hw0 hf hfc).comp (measurable_id.prodMk ((measurable_pi_apply n).comp hs))
  classical
  let ν : St d → Measure (Space d) := fun x => if x ∈ T then vagueLim fun n => nub Q R (x, s x n) else 0
  have hν1 : ∀ x ∈ T, ν x = vagueLim fun n => nub Q R (x, s x n) := fun x hx => ite_eq_left hx
  have hν0 : ∀ x, x ∉ T → ν x = 0 := fun x hx => ite_eq_right hx
  have hfacts : ∀ x ∈ T, ν x univ ≤ 1 ∧ ν x (V3c d)ᶜ = 0 := fun x hx => by
    rw [hν1 x hx]
    exact lim_facts (isVagueLimitSeq_vagueLim hx.1.2) (fun n => nub_univ_le _) fun n => nub_compl hR _
  refine ⟨ν, Measurable.ite hT hnu measurable_const, fun x => ?_, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ T
    · exact (hfacts x hx).1
    · rw [hν0 x hx]; simp
  · by_cases hx : x ∈ T
    · exact (hfacts x hx).2
    · rw [hν0 x hx]; simp
  · filter_upwards [hRae, hVe, hsB] with x hx hVx hsx
    simp only [id] at hVx
    have hFV : Q.F x = V x := (iInf_objB hw hw0 hx (hR x hx)).symm.trans hVx
    refine ⟨fun hg => ?_, fun hg => hν0 x fun hxT => ?_⟩
    · have hF := Q.lt_exp_of_g_lt le_rfl hg
      have h1 := hsx (exists_NM hw hw0 hx (hR x hx) (ne_top_of_lt hF) hFV)
      rw [hν1 x ⟨h1, by rw [mem_ofPred_eq, ← hFV]; exact hF⟩]
      exact isLim_of_NM hw hw0 (hR x hx) hFV h1
    · have hF : Q.F x < ENNReal.ofReal (Real.exp Q.cap) := by rw [hFV]; exact hxT.2
      obtain ⟨h1, h2⟩ := min_facts hl0 x
      have h3 : Q.g x < Q.cap := by
        rw [Par.g, Real.log_lt_iff_lt_exp h1, min_eq_left hF.le]
        exact ENNReal.toReal_lt_of_lt_ofReal hF
      exact h3.ne hg

end ChargeContinuity.C6
