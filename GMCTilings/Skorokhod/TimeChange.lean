import GMCTilings.Prototype.Skorokhod

/-!
# Time changes for the local `J1` metric

Bounds from the log-slope norm `timeDistortion`, the elementary three-slope time change `tcIso`, and `exists_timeChange`: finitely many
positive times can be moved to nearby targets by an increasing bijection of `ℝ≥0` with small log-slope norm (the construction in the
proof of Billingsley, *Convergence of Probability Measures*, 2nd ed., Theorem 12.1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

/-- The slope bounds given by the log-slope norm. -/
lemma slope_bounds {l : ℝ≥0 ≃o ℝ≥0} {η : ℝ} (hl : timeDistortion l ≤ ENNReal.ofReal η) (hη : 0 ≤ η) {s t : ℝ≥0}
    (hts : t ≤ s) :
    Real.exp (-η) * ((s : ℝ) - t) ≤ (l s : ℝ) - l t ∧ (l s : ℝ) - l t ≤ Real.exp η * ((s : ℝ) - t) := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  have h1 : (0 : ℝ) < (s : ℝ) - t := by
    have : (t : ℝ) < s := by exact_mod_cast hlt
    linarith
  have h2 : (0 : ℝ) < (l s : ℝ) - l t := by
    have : (l t : ℝ) < l s := by exact_mod_cast l.strictMono hlt
    linarith
  have hb : ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| ≤ ENNReal.ofReal η := by
    refine le_trans ?_ hl
    unfold timeDistortion
    exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hlt le_rfl))
  have hb' := (ENNReal.ofReal_le_ofReal_iff hη).1 hb
  have hq : 0 < ((l s : ℝ) - l t) / ((s : ℝ) - t) := div_pos h2 h1
  rw [abs_le] at hb'
  constructor
  · have := (Real.le_log_iff_exp_le hq).1 hb'.1
    rwa [le_div_iff₀ h1] at this
  · have := (Real.log_le_iff_le_exp hq).1 hb'.2
    rwa [div_le_iff₀ h1] at this

/-- The bound `e^{-η} t ≤ λ t ≤ e^η t`. -/
lemma apply_bounds {l : ℝ≥0 ≃o ℝ≥0} {η : ℝ} (hl : timeDistortion l ≤ ENNReal.ofReal η) (hη : 0 ≤ η) (t : ℝ≥0) :
    Real.exp (-η) * (t : ℝ) ≤ l t ∧ (l t : ℝ) ≤ Real.exp η * (t : ℝ) := by
  have h0 : l 0 = 0 := by simpa using l.map_bot
  have := slope_bounds hl hη (zero_le : (0 : ℝ≥0) ≤ t)
  simpa [h0] using this

/-- A log-slope bound from a two-sided slope bound. -/
lemma timeDistortion_le_of_slope {l : ℝ≥0 ≃o ℝ≥0} {η : ℝ}
    (h : ∀ s t : ℝ≥0, t < s → Real.exp (-η) * ((s : ℝ) - t) ≤ (l s : ℝ) - l t ∧
      (l s : ℝ) - l t ≤ Real.exp η * ((s : ℝ) - t)) :
    timeDistortion l ≤ ENNReal.ofReal η := by
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hts => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (0 : ℝ) < (s : ℝ) - t := by
    have : (t : ℝ) < s := by exact_mod_cast hts
    linarith
  obtain ⟨h2, h3⟩ := h s t hts
  have hq : 0 < ((l s : ℝ) - l t) / ((s : ℝ) - t) :=
    div_pos (lt_of_lt_of_le (mul_pos (Real.exp_pos _) h1) h2) h1
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le hq, le_div_iff₀ h1]
    exact h2
  · rw [Real.log_le_iff_le_exp hq, div_le_iff₀ h1]
    exact h3

/-- The elementary time change: slope `1` on `[0,p]`, slope `c` on `[p,q]`, slope `1` on `[q,∞)`. -/
noncomputable def tcFun (p q c t : ℝ≥0) : ℝ≥0 := min t p + c * (min t q - min t p) + (t - min t q)

lemma coe_tcFun {p q : ℝ≥0} (hpq : p ≤ q) (c t : ℝ≥0) :
    (tcFun p q c t : ℝ) = min (t : ℝ) p + c * (min (t : ℝ) q - min (t : ℝ) p) + ((t : ℝ) - min (t : ℝ) q) := by
  have h1 : min t p ≤ min t q := min_le_min le_rfl hpq
  have h2 : min t q ≤ t := min_le_left _ _
  simp only [tcFun, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h1, NNReal.coe_sub h2, NNReal.coe_min]

lemma tcFun_of_le_left {p q : ℝ≥0} (hpq : p ≤ q) (c : ℝ≥0) {t : ℝ≥0} (ht : t ≤ p) : tcFun p q c t = t := by
  simp [tcFun, min_eq_left ht, min_eq_left (ht.trans hpq)]

lemma coe_tcFun_of_ge_right {p q : ℝ≥0} (hpq : p ≤ q) (c : ℝ≥0) {t : ℝ≥0} (ht : q ≤ t) :
    (tcFun p q c t : ℝ) = p + c * ((q : ℝ) - p) + ((t : ℝ) - q) := by
  have ht' : (q : ℝ) ≤ t := by exact_mod_cast ht
  have hp' : (p : ℝ) ≤ t := le_trans (by exact_mod_cast hpq) ht'
  rw [coe_tcFun hpq, min_eq_right ht', min_eq_right hp']

/-- The slope decomposition of the elementary time change. -/
lemma tcFun_slope {p q : ℝ≥0} (hpq : p ≤ q) (c : ℝ≥0) {s t : ℝ≥0} (hts : t ≤ s) :
    min 1 (c : ℝ) * ((s : ℝ) - t) ≤ (tcFun p q c s : ℝ) - tcFun p q c t ∧
      (tcFun p q c s : ℝ) - tcFun p q c t ≤ max 1 (c : ℝ) * ((s : ℝ) - t) := by
  rw [coe_tcFun hpq, coe_tcFun hpq]
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  set A : ℝ := min (s : ℝ) p - min (t : ℝ) p with hA
  set B : ℝ := (min (s : ℝ) q - min (t : ℝ) q) - (min (s : ℝ) p - min (t : ℝ) p) with hB
  set C : ℝ := ((s : ℝ) - min (s : ℝ) q) - ((t : ℝ) - min (t : ℝ) q) with hC
  have hA0 : 0 ≤ A := sub_nonneg.2 (min_le_min hts' le_rfl)
  have hB0 : 0 ≤ B := by
    rw [hB]
    simp only [min_def]
    split_ifs <;> linarith
  have hC0 : 0 ≤ C := by
    rw [hC]
    simp only [min_def]
    split_ifs <;> linarith
  have hsum : (s : ℝ) - t = A + B + C := by rw [hA, hB, hC]; ring
  have hdiff : min (s : ℝ) p + c * (min (s : ℝ) q - min (s : ℝ) p) + ((s : ℝ) - min (s : ℝ) q) -
      (min (t : ℝ) p + c * (min (t : ℝ) q - min (t : ℝ) p) + ((t : ℝ) - min (t : ℝ) q)) =
      A + c * B + C := by rw [hA, hB, hC]; ring
  rw [hdiff, hsum]
  have h1 : min 1 (c : ℝ) ≤ 1 := min_le_left _ _
  have h2 : min 1 (c : ℝ) ≤ c := min_le_right _ _
  have h3 : (1 : ℝ) ≤ max 1 (c : ℝ) := le_max_left _ _
  have h4 : (c : ℝ) ≤ max 1 (c : ℝ) := le_max_right _ _
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1 hA0, mul_le_mul_of_nonneg_right h2 hB0,
      mul_le_mul_of_nonneg_right h1 hC0]
  · nlinarith [mul_le_mul_of_nonneg_right h3 hA0, mul_le_mul_of_nonneg_right h4 hB0,
      mul_le_mul_of_nonneg_right h3 hC0]

lemma continuous_tcFun {p q : ℝ≥0} (c : ℝ≥0) : Continuous (tcFun p q c) := by
  unfold tcFun
  fun_prop

lemma strictMono_tcFun {p q : ℝ≥0} (hpq : p ≤ q) {c : ℝ≥0} (hc : 0 < c) : StrictMono (tcFun p q c) := by
  intro t s hts
  have h1 := (tcFun_slope hpq c hts.le).1
  have h2 : (0 : ℝ) < (s : ℝ) - t := by
    have : (t : ℝ) < s := by exact_mod_cast hts
    linarith
  have h3 : (0 : ℝ) < min 1 (c : ℝ) := lt_min one_pos (by exact_mod_cast hc)
  have h4 := mul_pos h3 h2
  have h5 : (tcFun p q c t : ℝ) < tcFun p q c s := by linarith
  exact_mod_cast h5

lemma surjective_tcFun {p q : ℝ≥0} (hpq : p ≤ q) {c : ℝ≥0} (hc : 0 < c) : Function.Surjective (tcFun p q c) := by
  intro y
  have h0 : tcFun p q c 0 = 0 := tcFun_of_le_left hpq c zero_le
  have hm : 0 < min 1 c := lt_min one_pos hc
  refine mem_range_of_exists_le_of_exists_ge (continuous_tcFun c) ⟨0, by simp [h0]⟩ ⟨y / min 1 c, ?_⟩
  have hm' : (0 : ℝ) < min 1 (c : ℝ) := by exact_mod_cast hm
  have h1 := (tcFun_slope hpq c (zero_le : (0 : ℝ≥0) ≤ y / min 1 c)).1
  rw [h0] at h1
  have h2 : ((y / min 1 c : ℝ≥0) : ℝ) = y / min 1 (c : ℝ) := by
    simp [NNReal.coe_div, NNReal.coe_min]
  have h3 : min 1 (c : ℝ) * (((y / min 1 c : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) = y := by
    rw [h2, NNReal.coe_zero, sub_zero]
    field_simp
  rw [h3, NNReal.coe_zero, sub_zero] at h1
  exact_mod_cast h1

/-- The elementary time change, as an order isomorphism. -/
noncomputable def tcIso {p q c : ℝ≥0} (hpq : p ≤ q) (hc : 0 < c) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_tcFun hpq hc).orderIsoOfSurjective _ (surjective_tcFun hpq hc)

@[simp] lemma tcIso_apply {p q c : ℝ≥0} (hpq : p ≤ q) (hc : 0 < c) (t : ℝ≥0) : tcIso hpq hc t = tcFun p q c t := rfl

/-- The log-slope norm of the elementary time change is at most `|log c|`. -/
lemma timeDistortion_tcIso {p q c : ℝ≥0} (hpq : p ≤ q) (hc : 0 < c) :
    timeDistortion (tcIso hpq hc) ≤ ENNReal.ofReal |Real.log c| := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine timeDistortion_le_of_slope fun s t hts => ?_
  have hs : (0 : ℝ) ≤ (s : ℝ) - t := by
    have : (t : ℝ) < s := by exact_mod_cast hts
    linarith
  obtain ⟨h1, h2⟩ := tcFun_slope hpq c hts.le
  simp only [tcIso_apply]
  have hle1 : Real.exp (-|Real.log c|) ≤ min 1 (c : ℝ) := by
    refine le_min ?_ ?_
    · exact Real.exp_le_one_iff.2 (by simp)
    · conv_rhs => rw [← Real.exp_log hc']
      exact Real.exp_le_exp.2 (neg_abs_le _)
  have hle2 : max 1 (c : ℝ) ≤ Real.exp |Real.log c| := by
    refine max_le ?_ ?_
    · exact Real.one_le_exp (abs_nonneg _)
    · conv_lhs => rw [← Real.exp_log hc']
      exact Real.exp_le_exp.2 (le_abs_self _)
  exact ⟨(mul_le_mul_of_nonneg_right hle1 hs).trans h1, h2.trans (mul_le_mul_of_nonneg_right hle2 hs)⟩

/-- The inductive form of `exists_timeChange`: the time change is moreover a shift after the largest moved time. -/
private lemma exists_timeChange_aux (F : Finset ℝ≥0) : (∀ f ∈ F, 0 < f) → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ≥0 → ℝ≥0, (∀ f ∈ F, |(ρ f : ℝ) - f| < δ) →
      ∃ l : ℝ≥0 ≃o ℝ≥0, timeDistortion l ≤ ENNReal.ofReal η ∧ (∀ f ∈ F, l f = ρ f) ∧
        ∀ t : ℝ≥0, F.sup id ≤ t → (l t : ℝ) = l (F.sup id) + (t : ℝ) - (F.sup id : ℝ≥0) := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro _ η hη
    refine ⟨1, one_pos, fun ρ _ => ⟨OrderIso.refl _, ?_, by simp, ?_⟩⟩
    · rw [timeDistortion_refl]
      exact zero_le
    · intro t _
      simp
  | insert a F' hlt ih =>
    intro hF η hη
    have ha : 0 < a := hF a (Finset.mem_insert_self _ _)
    have hF' : ∀ f ∈ F', 0 < f := fun f hf => hF f (Finset.mem_insert_of_mem hf)
    obtain ⟨δ', hδ', hIH⟩ := ih hF' (η / 2) (half_pos hη)
    set p := F'.sup id with hp
    have hpa : p < a := by
      rcases F'.eq_empty_or_nonempty with rfl | hne
      · simpa [hp] using ha
      · exact (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 ha.ne')).2 fun f hf => hlt f hf
    have hgap : (0 : ℝ) < (a : ℝ) - p := by
      have : (p : ℝ) < a := by exact_mod_cast hpa
      linarith
    -- continuity of `log` at `1`
    obtain ⟨ξ, hξ, hξlog⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log one_ne_zero) (η / 2) (half_pos hη)
    simp only [Real.log_one, dist_zero_right, Real.dist_eq, Real.norm_eq_abs] at hξlog
    set ξ' := min ξ (1 / 2) with hξ'
    have hξ'pos : 0 < ξ' := lt_min hξ (by norm_num)
    refine ⟨min δ' (ξ' * ((a : ℝ) - p) / 2), lt_min hδ' (by positivity), fun ρ hρ => ?_⟩
    have hδle1 : min δ' (ξ' * ((a : ℝ) - p) / 2) ≤ δ' := min_le_left _ _
    have hδle2 : min δ' (ξ' * ((a : ℝ) - p) / 2) ≤ ξ' * ((a : ℝ) - p) / 2 := min_le_right _ _
    obtain ⟨l', hl'γ, hl'F, hl'shift⟩ := hIH ρ fun f hf =>
      (hρ f (Finset.mem_insert_of_mem hf)).trans_le hδle1
    -- the moved point `p`
    have hpmove : |((l' p : ℝ≥0) : ℝ) - p| < ξ' * ((a : ℝ) - p) / 2 := by
      rcases F'.eq_empty_or_nonempty with hempty | hne
      · have hp0 : p = 0 := by simp [hp, hempty]
        have h0 : l' 0 = 0 := by simpa using l'.map_bot
        have hlp : l' p = p := by rw [hp0, h0]
        rw [hlp, sub_self, abs_zero]
        positivity
      · obtain ⟨f, hf, hfp⟩ := Finset.exists_mem_eq_sup F' hne id
        have hfp' : p = f := by simpa [hp] using hfp
        have hpF : p ∈ F' := hfp' ▸ hf
        rw [hl'F p hpF]
        exact (hρ p (Finset.mem_insert_of_mem hpF)).trans_le hδle2
    have hamove : |(ρ a : ℝ) - a| < ξ' * ((a : ℝ) - p) / 2 :=
      (hρ a (Finset.mem_insert_self _ _)).trans_le hδle2
    set p' := l' p with hp'
    set q' := l' a with hq'
    have hpq' : p' ≤ q' := l'.monotone hpa.le
    have hq'p' : (q' : ℝ) - p' = (a : ℝ) - p := by
      have := hl'shift a hpa.le
      linarith
    have hlt' : (p' : ℝ) < q' := by linarith
    have hgap1 : ξ' * ((a : ℝ) - p) / 2 ≤ ((a : ℝ) - p) / 4 := by
      have : ξ' ≤ 1 / 2 := min_le_right _ _
      nlinarith
    rw [abs_lt] at hpmove hamove
    have hρp' : (p' : ℝ) < ρ a := by linarith [hpmove.2, hamove.1]
    -- the slope
    set c : ℝ≥0 := (ρ a - p') / (q' - p') with hc
    have hcoe : (c : ℝ) = ((ρ a : ℝ) - p') / ((a : ℝ) - p) := by
      rw [hc, NNReal.coe_div, NNReal.coe_sub, NNReal.coe_sub hpq', hq'p']
      exact_mod_cast hρp'.le
    have hc1 : |(c : ℝ) - 1| < ξ' := by
      rw [hcoe, div_sub_one hgap.ne', abs_div, abs_of_pos hgap, div_lt_iff₀ hgap, abs_lt]
      constructor <;> linarith [hpmove.1, hpmove.2, hamove.1, hamove.2]
    have hcpos' : (0 : ℝ) < c := by
      have h1 : (c : ℝ) - 1 > -ξ' := (abs_lt.1 hc1).1
      have h2 : ξ' ≤ 1 / 2 := min_le_right _ _
      linarith
    have hcpos : 0 < c := by exact_mod_cast hcpos'
    have hclog : |Real.log c| < η / 2 := hξlog ((abs_lt.2 ⟨by linarith [(abs_lt.1 hc1).1, (min_le_left ξ (1 / 2) : ξ' ≤ ξ)],
      by linarith [(abs_lt.1 hc1).2, (min_le_left ξ (1 / 2) : ξ' ≤ ξ)]⟩))
    refine ⟨l'.trans (tcIso hpq' hcpos), ?_, ?_, ?_⟩
    · refine (timeDistortion_trans _ _).trans ?_
      have : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
      rw [this]
      exact add_le_add hl'γ ((timeDistortion_tcIso hpq' hcpos).trans (ENNReal.ofReal_le_ofReal hclog.le))
    · have hval : (tcFun p' q' c q' : ℝ) = ρ a := by
        rw [coe_tcFun_of_ge_right hpq' c le_rfl, hcoe, hq'p']
        field_simp
        ring
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hfF
      · simp only [OrderIso.trans_apply, tcIso_apply]
        exact_mod_cast hval
      · have hfp : f ≤ p := Finset.le_sup (f := id) hfF
        simp only [OrderIso.trans_apply, tcIso_apply]
        rw [tcFun_of_le_left hpq' c (l'.monotone hfp), hl'F f hfF]
    · have hsup : (insert a F').sup id = a := by
        rw [Finset.sup_insert]
        exact sup_eq_left.2 hpa.le
      intro t ht
      rw [hsup] at ht ⊢
      simp only [OrderIso.trans_apply, tcIso_apply]
      have ht1 : q' ≤ l' t := l'.monotone ht
      rw [coe_tcFun_of_ge_right hpq' c ht1, coe_tcFun_of_ge_right hpq' c le_rfl]
      have h1 := hl'shift t (hpa.le.trans ht)
      have h2 := hl'shift a hpa.le
      linarith

/-- **Moving finitely many times.** Finitely many positive times can be moved to any sufficiently close targets by an increasing bijection of
`ℝ≥0` with a prescribed bound on the log-slope norm. -/
theorem exists_timeChange (F : Finset ℝ≥0) (hF : ∀ f ∈ F, 0 < f) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ≥0 → ℝ≥0, (∀ f ∈ F, |(ρ f : ℝ) - f| < δ) →
      ∃ l : ℝ≥0 ≃o ℝ≥0, timeDistortion l ≤ ENNReal.ofReal η ∧ ∀ f ∈ F, l f = ρ f := by
  obtain ⟨δ, hδ, h⟩ := exists_timeChange_aux F hF η hη
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  obtain ⟨l, h1, h2, _⟩ := h ρ hρ
  exact ⟨l, h1, h2⟩

end GMCTilings
