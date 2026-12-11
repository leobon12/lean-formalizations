import PositiveQMetric.S21.F3TailGain
import PositiveQMetric.S21.B_EventPred2
import PositiveQMetric.S21.FreshContacts

/-!
# F3-Tail (5/6): the fresh contacts (SV-21.11) for the provider's step data

`f3t_freshInput_holds : F3TailFreshInput p` — the last open conjunct of the insertion clause is
proved, so the whole insertion clause of `T21R5cFieldInputsR4F` holds for the provider's step data.

At an inactive label `j` of an output `Z ⊆ I` along an original competitor `O` of the
`Z`-discounted metric (duration `T`):

* the member's local chronological contract (`T21R5MemberCert`, second clause) gives the global
  one (`LocalChronologicalContract.toChronologicalContract`), with the label's chart identifying
  its region `A_j '' s20W` with the working ball `R_j = {‖·−j‖_∞ < 4·64^k}` and its profile with
  the step profile `f_j`;
* the time measure `s21BChrono T` of `O` read on `[0,1]` is chronologically admissible for the
  single-label weight `exp(−ξ f_j)` on the buffer `A_j '' s20chU` (`f3t_chrono_admissible`): on the
  buffer the `Z`-weight equals the single-label weight (the other labels of the colour vanish in
  `R_j`), and `O` has unit speed for the `Z`-weighted metric (`len_weighted`);
* `j ∉ s21BActiveSet` at threshold `b₀·q·S ≤ b₀·s_j` gives inactivity at the contract's threshold;
* `s21_fresh_inactive_curve` (PR-SV-21), rescaled by `s21B_horig_of_unit`, is the original-path
  half, and `s21B_freshContactsInput_of_original` (B_11Chunk) the hybrid half; the endpoints of
  `O` lie in the bands, outside every working ball of the zone (`s21B_endpoint_not_mem`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S19 LQGMetric.MetricGeometry

/-! ### The chronological measure of an original path -/

/-- **Admissibility of the time measure.** For an original path `O` of the weighted metric
`D.weighted w_Z`, read on `[0,1]` (`u ↦ O(T u)`), the time measure `s21BChrono T` dominates the
`w`-weighted length of every piece inside `U`, as long as `w = w_Z` on `U`. -/
theorem f3t_chrono_admissible {α : Type*} [TopologicalSpace α] (D : ExtMetric α) {wZ w : α → ℝ}
    (hwZ : Continuous (wZ ∘ D.val)) (hpos : ∀ x, 0 < wZ x) (O : OriginalPath (D.weighted wZ hwZ hpos))
    (U : Set α) (hU : ∀ x ∈ U, w x = wZ x) :
    S20.ChronologicalAdmissible D w U (fun u => O.curve (O.duration * u))
      (s21BChrono O.duration) := by
  set T := O.duration with hTdef
  have hT0 : 0 ≤ T := O.duration_nonneg
  refine ⟨⟨?_⟩, ⟨fun x => ?_⟩, ?_, fun a b ha hab hb hU' => ?_⟩
  · rw [s21BChrono, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [s21BChrono, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null inter_subset_left (Real.volume_singleton (a := x)), mul_zero]
  · rw [s21BChrono, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]
  · have hφc : ContinuousOn (fun u => T * u) (Icc a b) := by fun_prop
    have hφm : MonotoneOn (fun u => T * u) (Icc a b) := fun x _ y _ h =>
      mul_le_mul_of_nonneg_left h hT0
    have h1 : D.weightedLen w (fun u => O.curve (T * u)) a b =
        D.weightedLen w O.curve (T * a) (T * b) := by
      unfold ExtMetric.weightedLen
      exact weightedLength_comp_monotoneOn (w := w ∘ D.val) (P := D.pt ∘ O.curve)
        (φ := fun u => T * u) hab hφc hφm
    have hmaps : ∀ t ∈ Icc (T * a) (T * b), O.curve t ∈ U := by
      intro t ht
      rcases hT0.eq_or_lt with hT | hT
      · have : t = T * a := by rw [← hT] at ht ⊢; simp only [zero_mul] at ht ⊢; linarith [ht.1, ht.2]
        rw [this]
        exact hU' ⟨le_rfl, hab⟩
      · have hu : t / T ∈ Icc a b :=
          ⟨(le_div_iff₀ hT).mpr (by linarith [ht.1]), (div_le_iff₀ hT).mpr (by linarith [ht.2])⟩
        have := hU' hu
        simp only at this
        rwa [mul_div_cancel₀ t hT.ne'] at this
    have h2 : D.weightedLen w O.curve (T * a) (T * b) = D.weightedLen wZ O.curve (T * a) (T * b) :=
      D.weightedLen_congr_weight fun t ht => hU _ (hmaps t ht)
    have hTa : 0 ≤ T * a := mul_nonneg hT0 ha
    have hTab : T * a ≤ T * b := mul_le_mul_of_nonneg_left hab hT0
    have hTb : T * b ≤ T := by nlinarith
    have hDc : ContinuousOn (D.pt ∘ O.curve) (Icc (T * a) (T * b)) :=
      ((D.continuous_from_weighted wZ hwZ hpos).comp_continuousOn O.metric_curve.2).mono
        (Icc_subset_Icc hTa hTb)
    have h3 : D.weightedLen wZ O.curve (T * a) (T * b) =
        (D.weighted wZ hwZ hpos).len O.curve (T * a) (T * b) :=
      (D.len_weighted wZ hwZ hpos hDc).symm
    rw [h1, h2, h3, O.arclength _ _ hTa hTab hTb, s21BChrono_Icc hT0 ha hab hb, mul_sub]

/-- A higher threshold makes the active alternative harder. -/
theorem f3t_active_mono_threshold {α : Type*} {E : ExtMetric α} {w : α → ℝ} {W : Set α}
    {c b b' : ℝ} {P : ℝ → α} {μ : Measure ℝ} (h : S20.ActiveWithOwnCharge E w W c b P μ)
    (hb : b' ≤ b) : S20.ActiveWithOwnCharge E w W c b' P μ := by
  obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hshort, u, v, hau, huv, hvt, hmaps, hmass'⟩ := h
  exact ⟨a, t, ha, hat, ht, haW, htW, (ENNReal.ofReal_le_ofReal hb).trans_lt hmass, hshort,
    u, v, hau, huv, hvt, hmaps, (ENNReal.ofReal_le_ofReal hb).trans_lt hmass'⟩

/-- A label's chart carries the working ball `s20W = {‖·‖_∞ < 4}` onto `{‖·−j‖_∞ < 4r}`. -/
theorem f3t_aff_image_s20W {d : ℕ} {r : ℝ} (hr : 0 < r) (j : Space d) :
    s20chAff hr j '' s20W d = {y | cubicalRadius (y - j) < 4 * r} := by
  ext y
  rw [(s20chAff hr j).image_eq_preimage_symm]
  simp only [mem_preimage, s20W, mem_ofPred_eq]
  rw [f3t_rad_aff_symm hr j y, inv_mul_lt_iff₀ hr, mul_comm]

/-! ### The fresh contacts -/

open Classical in
/-- **SV-21.11 for the provider's step data** (deterministic, at one field with continuous
canonical metric): from the bin data and the members' certificates, every inactive label of every
output along every original competitor has its fresh contacts. -/
theorem f3t_fresh_of_binData (p : Parameters) (Ecan Dcomp : Rule p) {C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁
    a₂ b₂ : ℝ} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε B₀ θ₀ : ℝ} {Work : Distribution p.d → Space p.d → ℤ → Prop}
    {Jf : ℝ → Set ℤ} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : (ℕ × ℤ) × Fin nF}
    {g : Distribution p.d} (hval : Continuous (Ecan g).toExtMetric.val)
    (hβ₁b : β₁' < b₁) (hb₁γ : b₁ ≤ γ₁) (hγa : γ₂ ≤ a₂) (ha₂β : a₂ < β₂) (hb₀ : 0 < b₀)
    (hε : 0 < ε) (hz₁ : 9 * ε ≤ 2 * (r₁ - γ₁)) (hz₂ : 9 * ε ≤ 2 * (γ₂ - r₂))
    (hbin : b.1 ∈ s21Bins B₀ θ₀ ε) (hn1 : 1 ≤ b.1.1)
    {V V' I : Finset (Space p.d)} (hVU : V ⊆ s21BinUniverse p.d b.1) (hV'V : V' ⊆ V)
    (hbd : T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
      (ε ^ (f3tB₀ p + 1) / 16) (ε ^ (f3tB₀ p + 1)) ℓ₀ AH ρm r₁ r₂ (Jf ε)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      e b.1 V)
    (hmem : ∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
      gain c₁ b₀ ε₀ j b.1.2)
    (hIV' : I ⊆ V') (hcol : ∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) :
    F3TailFresh (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
        (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
        (t2attBand p.d a₂ b₂) ε e b ∅)
      ((2 : ℝ)⁻¹ ^ b.1.1) ε₀ c₁ b₀ g I := by
  intro hw Z hZI O hOK hO0 hOT j hj hy hfresh
  obtain ⟨hjZ, hjna⟩ := Finset.mem_sdiff.mp hj
  have hjI := hZI hjZ
  have hIV : I ⊆ V := hIV'.trans hV'V
  have hzone := f3t_binData_subset_zone hε hz₁ hz₂ hbin hVU hbd
  have hjz : j ∈ t21r5r4Zone p γ₁ γ₂ b.1 := hzone (hIV hjI)
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hr : (0 : ℝ) < (64 : ℝ) ^ b.1.2 := t21r5r4f_pos64 b.1.2
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  obtain ⟨c, hc⟩ := hcol
  -- the label's unit and its bin
  obtain ⟨-, -, -, L, Qp, -, -, -, -, -, -, -, -, F, -, -, -, hVeq⟩ := hbd
  have hjV := hIV hjI
  rw [hVeq, Finset.mem_image] at hjV
  obtain ⟨i, hiF, hij⟩ := hjV
  obtain ⟨-, hbi⟩ := Finset.mem_filter.mp hiF
  have hi1 : i.1 = b.1.2 := congrArg Prod.snd hbi
  have hin : ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ b.1.2) j g / s21Unit p 1 0 g)⁻¹⌉₊ = b.1.1 := by
    have h := congrArg Prod.fst hbi
    simp only at h
    rw [hi1, hij] at h
    exact h
  have hsj : 0 < s21Unit p ((64 : ℝ) ^ b.1.2) j g := s21Unit_pos p hr j g
  have hlt := f3t_unit_lt_of_bin hsj hS hn1 hin
  have hge := t21r5r4_unit_ge_of_bin hsj hS hin
  -- the working region, the profile and the weight of `j`
  have hRj : (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
      (t2attBand p.d a₂ b₂) ε e b ∅).R j = {y | cubicalRadius (y - j) < 4 * (64 : ℝ) ^ b.1.2} := by
    show (if j ∈ t21r5r4Zone p γ₁ γ₂ b.1 then _ else ∅) = _
    simp only [hjz, ↓reduceIte]
  have hfj : f3tF p Fam γ₁ γ₂ b j = (Fam b.2).prof ∘ (s20chAff (t21r5r4f_pos64 b.1.2) j).symm := by
    funext x
    simp only [f3tF, hjz, ↓reduceIte, T21R5ProfileShape.atLabel, Function.comp]
    rw [f3t_aff_symm]
  have hwj : S20.discount p.ξ.1 (Fam b.2).prof ∘ (s20chAff (t21r5r4f_pos64 b.1.2) j).symm =
      S20.discount p.ξ.1 (f3tF p Fam γ₁ γ₂ b j) := by
    rw [hfj]; rfl
  have hWj := f3t_aff_image_s20W (t21r5r4f_pos64 b.1.2) j
  have hUW : s20chAff (t21r5r4f_pos64 b.1.2) j '' s20chU p.d ⊆
      s20chAff (t21r5r4f_pos64 b.1.2) j '' s20W p.d :=
    image_mono fun x hx => show s20Rad x < 4 from hx.2.trans (by norm_num)
  have hcontract := ((hmem j (hIV' hjI)).2).toChronologicalContract hUW
  rw [hwj, ← hfj, hWj] at hcontract
  set W : Set (Space p.d) := {y | cubicalRadius (y - j) < 4 * (64 : ℝ) ^ b.1.2} with hWdef
  set U : Set (Space p.d) := s20chAff (t21r5r4f_pos64 b.1.2) j '' s20chU p.d with hUdef
  have hUsub : U ⊆ W := hWj ▸ hUW
  -- the other labels of the colour vanish in `W`
  have hother : ∀ i ∈ Z, i ≠ j → ∀ x ∈ W, f3tF p Fam γ₁ γ₂ b i x = 0 := by
    intro i hi hne x hx
    by_contra hne0
    obtain ⟨-, -, h2⟩ := f3tF_ne_zero hne0
    have hi4 : cubicalRadius (x - i) < 4 * (64 : ℝ) ^ b.1.2 :=
      h2.trans_lt (mul_lt_mul_of_pos_right (Fam b.2).lt_four hr)
    exact f3t_ball_disjoint b.1 (hVU (hIV (hZI hi))) (hVU (hIV hjI))
      ((hc i (hZI hi)).trans (hc j hjI).symm) hne hi4 hx
  -- admissibility of the time measure for the single-label weight on the buffer
  have hadm := f3t_chrono_admissible (Dcomp g).toExtMetric (w := S20.discount p.ξ.1
    (f3tF p Fam γ₁ γ₂ b j)) (hw Z) (fun _ => Real.exp_pos _) O U (fun x hx => by
      show Real.exp (-p.ξ.1 * f3tF p Fam γ₁ γ₂ b j x) =
        Real.exp (-(p.ξ.1 * ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i x))
      rw [Finset.sum_eq_single j (fun i hi hne => hother i hi hne x (hUsub hx))
        (fun h => absurd hjZ h), neg_mul])
  -- inactivity at the contract's threshold
  have hinactive : ¬ S20.ActiveWithOwnCharge (Ecan g).toExtMetric
      (S20.discount p.ξ.1 (f3tF p Fam γ₁ γ₂ b j)) W c₁
      (s21Unit p ((64 : ℝ) ^ b.1.2) j g * b₀) (fun u => O.curve (O.duration * u))
      (s21BChrono O.duration) := by
    intro hact
    apply hjna
    refine Finset.mem_filter.mpr ⟨hjZ, ?_⟩
    rw [hRj]
    refine f3t_active_mono_threshold hact ?_
    show b₀ * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ b.1.2) j g * b₀
    nlinarith
  -- the original-path half (PR-SV-21), rescaled to `[0, T]`
  have hcont : ∀ (γ : ℝ → Space p.d) (a e : ℝ), (Ecan g).toExtMetric.IsCurve γ a e →
      (Ecan g).toExtMetric.len γ a e < ⊤ → ContinuousOn γ (Icc a e) :=
    fun γ a e hγ _ => hval.comp_continuousOn hγ.2
  have hcontract' : S20.ChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
      (S20.discount p.ξ.1 (f3tF p Fam γ₁ γ₂ b j)) (f3tF p Fam γ₁ γ₂ b j) U W c₁
      (s21Unit p ((64 : ℝ) ^ b.1.2) j g * b₀) (ε₀ * s21Unit p ((64 : ℝ) ^ b.1.2) j g) := by
    rw [mul_comm ε₀]; exact hcontract
  have hPc : ContinuousOn (fun u => O.curve (O.duration * u)) (Icc (0 : ℝ) 1) :=
    O.continuous.comp (by fun_prop) fun u hu =>
      ⟨mul_nonneg O.duration_nonneg hu.1, mul_le_of_le_one_right O.duration_nonneg hu.2⟩
  have horig : ∀ σ σ' : ℝ, 0 ≤ σ → σ < σ' → σ' ≤ O.duration → O.curve σ ∉ W →
      O.curve σ' ∉ W → (∃ t ∈ Icc σ σ', 0 < f3tF p Fam γ₁ γ₂ b j (O.curve t)) →
      ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
        (∀ t ∈ Icc σ σ', 0 < f3tF p Fam γ₁ γ₂ b j (O.curve t) → t ∈ Icc α β) ∧
        ∃ (γ : ℝ → Space p.d) (a e : ℝ), (Ecan g).toExtMetric.IsCurve γ a e ∧
          ContinuousOn γ (Icc a e) ∧ MapsTo γ (Icc a e) W ∧ γ a = O.curve α ∧
          γ e = O.curve β ∧
          (Ecan g).toExtMetric.len γ a e <
            ENNReal.ofReal (ε₀ * s21Unit p ((64 : ℝ) ^ b.1.2) j g) := by
    rcases O.duration_nonneg.eq_or_lt with hT | hT
    · intro σ σ' hσ hσσ' hσ'T
      exfalso; linarith
    · exact s21B_horig_of_unit (Ecan g).toExtMetric O.curve hT W (f3tF p Fam γ₁ γ₂ b j)
        fun σ σ' hσ h hσ' hσW hσ'W hvis =>
          s21_fresh_inactive_curve (Ecan g).toExtMetric (Dcomp g).toExtMetric _ _ U W hcontract'
            (fun u => O.curve (O.duration * u)) (s21BChrono O.duration) hPc hadm hinactive hcont
            hσ h hσ' hσW hσ'W hvis
  -- the hybrid half (B_11Chunk)
  have hfresh' : hy.Fresh W := hRj ▸ hfresh
  have hWo : IsOpen W :=
    isOpen_lt ((continuous_s20Rad p.d).comp (continuous_id.sub continuous_const))
      continuous_const
  have hso : IsOpen (s21BSupp (f3tF p Fam γ₁ γ₂ b) j) :=
    isOpen_lt continuous_const (f3tF_continuous p Fam γ₁ γ₂ b j)
  have hsW : s21BSupp (f3tF p Fam γ₁ γ₂ b) j ⊆ W := by
    intro x hx
    obtain ⟨-, -, h2⟩ := f3tF_ne_zero (ne_of_gt hx)
    exact h2.trans_lt (mul_lt_mul_of_pos_right (Fam b.2).lt_four hr)
  have hO0W : O.curve 0 ∉ W := by
    intro hx
    have h1 := f3t_zone_lower hjz hx
    have h2 : cubicalRadius (O.curve 0 - 0) ≤ β₁' := hO0.1.2
    rw [sub_zero] at h2
    linarith
  have hOTW : O.curve O.duration ∉ W := by
    intro hx
    have h1 := ((Finset.mem_filter.mp hjz).2 _ hx).2
    have h2 : β₂ ≤ cubicalRadius (O.curve O.duration - 0) := hOT.1.1
    linarith
  have h0 := s21B_endpoint_not_mem hy hfresh' ⟨le_rfl, O.duration_nonneg⟩ hO0W
  have hT := s21B_endpoint_not_mem hy hfresh' ⟨O.duration_nonneg, le_rfl⟩ hOTW
  have hres := s21B_freshContactsInput_of_original hy hval hWo hso hsW hfresh' h0 hT horig
  show S21_11FreshContactsInput (Ecan g).toExtMetric hy.curve O.duration ε₀
    (min (s21Unit p ((64 : ℝ) ^ b.1.2) j g) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g))
    ((f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
      (t2attBand p.d a₂ b₂) ε e b ∅).R j) (s21BSupp (f3tF p Fam γ₁ γ₂ b) j)
  rw [min_eq_left hlt.le, hRj]
  exact hres

/-! ### The insertion clause, fully -/

/-- **SV-21.11 for the provider's step data, almost surely** (`F3TailFreshInput` holds): the
canonical metric is a.s. continuous (Lemma 13.1), and then `f3t_fresh_of_binData` applies. -/
theorem f3t_freshInput_holds (p : Parameters) : F3TailFreshInput p := by
  intro Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam nF Fam Wc
    ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b
    hβ₁ hβ₁' hβ₁b hb₁γ hγ hγa hβ₂ hβ₂' hβ₂'' ha₁ ha₁β hβ₂b hb₂ hκ hlam hAH haX hεA hcR hcRC hHr
    hc₁ hc₁C hb₀ hgain hCgain hε₀ hε₀C hRsh hRsh' hFamρ hρSR hρSX hρX hcert
    hℓ₀ hρm hr₁ hr₁₂ hr₂ hε hε64 hz₁ hz₂ hε2 hbin
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have hC : 0 < C := hcR.trans hcRC
  have hn1 : 1 ≤ b.1.1 := f3t_bin_index_pos (f3tθ₀_pos hC hκ hlam) hε (by linarith) hbin
  filter_upwards [s21_continuous_val_ae p Ecan hE (normLGFLaw p.d) id hnorm] with g hval
  intro V V' hVU hV'V hbd hmem I hIV' _ hcol
  exact f3t_fresh_of_binData p Ecan Dcomp Fam hval hβ₁b hb₁γ hγa hβ₂ hb₀ hε hz₁ hz₂ hbin hn1
    hVU hV'V hbd hmem hIV' hcol

end PositiveQMetric

#print axioms PositiveQMetric.f3t_chrono_admissible
#print axioms PositiveQMetric.f3t_fresh_of_binData
#print axioms PositiveQMetric.f3t_freshInput_holds
