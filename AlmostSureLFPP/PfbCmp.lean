import AlmostSureLFPP.KapMain
import AlmostSureLFPP.MdnUnit
import AlmostSureLFPP.UntMain
import AlmostSureLFPP.PfbDist
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.DirWeyl

/-!
# C3 (`d = 2`), part 4: crossing costs, medians and ratios of the units

`Cmp` (step KAP) compares the crossing costs of `D_h` and of a sequence of path metrics in probability.
`cmp_close`: it passes to fields which are close on every cube, in probability. `kap_of_cmp`: it bounds the ratios of the units (the argument of `Kap.main`, from `Cmp`). `exists_tight`: it makes the crossing cost of `{s ≤ |x| ≤ 2s}` tight, with constants from `D` and `s` only; so (`good_units`) the median is comparable with the unit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- both directions, with the constant `1` -/
def Cmp2 (P : Measure Ω) (D : Ω → LSCMetric (Space d)) (ψ : ℝ) (φ : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  Kap.Cmp P 1 (fun _ ω => (D ω).toExtMetric) (fun n ω => pathMet ψ (φ n ω)) ∧ Kap.Cmp P 1 (fun n ω => pathMet ψ (φ n ω)) fun _ ω => (D ω).toExtMetric

/-- the fields are close on every cube, in probability -/
def Cls (P : Measure Ω) (φ φ' : ℕ → Ω → C(Space d, ℝ)) : Prop := ∀ R η : ℝ, 1 ≤ R → 0 < η → Tendsto (fun n => P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, |φ' n ω x - φ n ω x| ≤ η}) atTop (𝓝 0)

theorem cross_close {ψ η R α β : ℝ} (hψ : 0 < ψ) {φ φ' : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) R, |φ' x - φ x| ≤ η) (h1 : α < β) (h2 : β ≤ R) :
    crossT (pathMet ψ φ') α β ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT (pathMet ψ φ) α β := by
  have h3 := (Kap.wd_path hψ φ (φ' - φ) h).up α β h1 h2
  rw [add_sub_cancel] at h3
  exact h3

theorem cmp_close {ψ : ℝ} (hψ : 0 < ψ) {D : Ω → LSCMetric (Space d)} {φ φ' : ℕ → Ω → C(Space d, ℝ)} (hc : Cls P φ φ') (h : Cmp2 P D ψ φ) : Cmp2 P D ψ φ' := by
  have key : ∀ a a' : ℝ, 0 < a → 1 * a < a' → ∃ B : ℝ, 1 < B ∧ B * a < a' ∧ 1 * a < a' / B := fun a a' ha haa => by
    rw [one_mul] at haa
    obtain ⟨B, h1, h2⟩ := exists_between ((one_lt_div ha).2 haa)
    have h3 := (lt_div_iff₀ ha).1 h2
    exact ⟨B, h1, h3, by rw [one_mul, lt_div_iff₀ (by linarith), mul_comm]; exact h3⟩
  constructor
  · intro α α' β' β a a' h0 h1 h2 h3 ha haa
    obtain ⟨B, hB, hB1, hB2⟩ := key a a' ha haa
    have hB0 : 0 < B := by linarith
    have hη : 0 < Real.log B / ψ := div_pos (Real.log_pos hB) hψ
    have he : Real.exp (ψ * (Real.log B / ψ)) = B := by rw [mul_div_cancel₀ _ hψ.ne', Real.exp_log hB0]
    have h4 := (hc (max 1 β) _ (le_max_left _ _) hη).add (h.1 α α' β' β a (a' / B) h0 h1 h2 h3 ha hB2)
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => bot_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hb : ∀ x ∈ cbox (0 : Space d) (max 1 β), |φ' n ω x - φ n ω x| ≤ Real.log B / ψ
    · refine Or.inr ⟨hω.1, ?_⟩
      have h5 := hω.2.trans (cross_close hψ hb h2 (h3.le.trans (le_max_right _ _)))
      rw [he] at h5
      rw [ENNReal.ofReal_div_of_pos hB0]
      exact ENNReal.div_le_of_le_mul' h5
    · exact Or.inl hb
  · intro α α' β' β a a' h0 h1 h2 h3 ha haa
    obtain ⟨B, hB, hB1, hB2⟩ := key a a' ha haa
    have hB0 : 0 < B := by linarith
    have hη : 0 < Real.log B / ψ := div_pos (Real.log_pos hB) hψ
    have he : Real.exp (ψ * (Real.log B / ψ)) = B := by rw [mul_div_cancel₀ _ hψ.ne', Real.exp_log hB0]
    have h4 := (hc (max 1 β) _ (le_max_left _ _) hη).add (h.2 α α' β' β (B * a) a' h0 h1 h2 h3 (by positivity) (by rw [one_mul]; exact hB1))
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => bot_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hb : ∀ x ∈ cbox (0 : Space d) (max 1 β), |φ' n ω x - φ n ω x| ≤ Real.log B / ψ
    · refine Or.inr ⟨?_, hω.2⟩
      have h5 := cross_close (φ := φ' n ω) (φ' := φ n ω) hψ (fun x hx => by rw [abs_sub_comm]; exact hb x hx) (h1.trans (h2.trans h3)) (le_max_right 1 β)
      rw [he] at h5
      rw [ENNReal.ofReal_mul hB0.le]
      exact h5.trans (mul_le_mul_right hω.1 _)
    · exact Or.inl hb

variable [IsProbabilityMeasure P]

/-- **Ratios of the units** from `Cmp` (the argument of `Kap.main`) -/
theorem kap_of_cmp [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (W : World (d := d) P) {o : ℕ → Option (Mollifier d)} {ρ : ℕ → ℝ} {a : ℕ → Scale → ℝ} {v : ℕ → ℝ} (j : ℕ)
    (hA : ∀ n, W.Adm (o n) (ρ n)) (ha : ∀ n ε, 0 < a n ε) (hv : Tendsto v atTop atTop) (c1 : Cmp2 P (fun ω => D (W.h ω)) ψ fun n => W.φ (o n) ψ (a n) (v n)) (c2 : Cmp2 P (fun ω => D (W.h ω)) ψ fun n => W.φ (o n) ψ (a n) (v n - j)) :
    ∀ᶠ n in atTop, |Real.log (kap ψ q (a n) (v n) j)| ≤ 1 := by
  obtain ⟨W', hk, hlev⟩ := Slf.exists_level hd P W 0 j
  have hv' : ∀ᶠ n in atTop, (j : ℝ) ≤ v n := hv.eventually_ge_atTop _
  have hv0 : ∀ᶠ n in atTop, 0 ≤ v n - j := hv'.mono fun n h => sub_nonneg.2 h
  have l2 := Kap.cmp_law hd hD (C := 1) hk (a := a) (v := fun n => v n - j) hA hv0
  set u : Ω → ℝ := fun ω => (uD ψ q j (sphereAvg (W.h ω) (rad j) 0) : ℝ) with hu
  have hu0 : ∀ ω, 0 < u ω := fun ω => (uD ψ q j (sphereAvg (W.h ω) (rad j) 0)).2
  have hr : (0 : ℝ) < rad j := (rad j).2
  have hκ : ∀ n, 0 < kap ψ q (a n) (v n) j := fun n => kap_pos (ha n) j
  have key : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, (∀ x y, W.M D ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (u ω) * W'.M D ω (x, y)) ∧
      ∀ x y, W.T (o n) ψ (a n) (v n) ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (kap ψ q (a n) (v n) j * u ω) * W'.T (o n) ψ (a n) (v n - j) ω (x, y) := by
    filter_upwards [hv'] with n hn
    filter_upwards [hlev ψ q D hD (o n) (ρ n) (hA n) (a n) (ha n) (v n) (Or.inr hn)] with ω hω
    refine ⟨Kap.smul_of_aff (congrArg Prod.fst hω), fun x y => ?_⟩
    rw [← uT_div_uD (c := sphereAvg (W.h ω) (rad j) 0) (ha n) j, div_mul_cancel₀ _ (hu0 ω).ne']
    exact Kap.smul_of_aff (congrArg Prod.snd hω) x y
  have hM : ∀ᵐ ω ∂P, ∀ x y, W.M D ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (u ω) * W'.M D ω (x, y) := by
    obtain ⟨n, hn⟩ := key.exists
    exact hn.mono fun _ h => h.1
  have r1 := Kap.ratio_le le_rfl hr hu0 hκ hM (key.mono fun n hn => hn.mono fun _ h => h.2) (Kap.ae_nice hd hD W'.isNormalizedLGF) c1.1 (l2.2 c2.2)
  have r2 := Kap.ratio_le (M₁ := fun ω => W'.M D ω) (M₂ := fun ω => W.M D ω) (T₁ := fun n ω => W'.T (o n) ψ (a n) (v n - j) ω) (T₂ := fun n ω => W.T (o n) ψ (a n) (v n) ω) (u := fun ω => (u ω)⁻¹) (κ := fun n => (kap ψ q (a n) (v n) j)⁻¹)
    le_rfl (inv_pos.2 hr) (fun ω => inv_pos.2 (hu0 ω)) (fun n => inv_pos.2 (hκ n)) (hM.mono fun ω h => Kap.invert (hu0 ω) hr h)
    (key.mono fun n hn => hn.mono fun ω h => by rw [← mul_inv]; exact Kap.invert (mul_pos (hκ n) (hu0 ω)) hr h.2) (Kap.ae_nice hd hD W.isNormalizedLGF) (l2.1 c2.1) c1.2
  filter_upwards [r1, r2] with n h1 h2
  rw [one_pow, one_mul] at h1 h2
  have h3 := Real.log_le_log (hκ n) h1
  have h4 := Real.log_le_log (inv_pos.2 (hκ n)) h2
  rw [Real.log_exp] at h3 h4
  rw [Real.log_inv] at h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- a random variable with values in `(0,∞)` is in `[L⁻¹, L]` with large probability -/
theorem exists_level {X : Ω → ℝ≥0∞} (hX : ∀ᵐ ω ∂P, 0 < X ω ∧ X ω < ∞) (hm : AEMeasurable X P) {η : ℝ≥0∞} (hη : 0 < η) : ∃ L : ℝ, 1 ≤ L ∧ P {ω | ¬ (ENNReal.ofReal L⁻¹ < X ω ∧ X ω < ENNReal.ofReal L)} < η := by
  have h1 := Ner.tendsto_measure_zero (P := P) (B := fun n : ℕ => {ω | ¬ (ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < X ω ∧ X ω < ENNReal.ofReal ((n : ℝ) + 1))}) (fun n => ?_) ?_
  · obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hη)).exists
    exact ⟨n + 1, by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], hn⟩
  · exact ((nullMeasurableSet_lt aemeasurable_const hm).inter (nullMeasurableSet_lt hm aemeasurable_const)).compl
  · filter_upwards [hX] with ω hω
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h := (continuous_inv.tendsto (∞ : ℝ≥0∞)).comp h2
      rw [ENNReal.inv_top] at h
      exact h.congr fun n => (ENNReal.ofReal_inv_of_pos (by positivity)).symm
    filter_upwards [h3.eventually (gt_mem_nhds hω.1), h2.eventually (lt_mem_nhds hω.2)] with n h4 h5 h6
    exact h6 ⟨h4, h5⟩

/-- **Tightness of the crossing cost**, with a constant which depends on `D` and `s` only -/
theorem exists_tight (hd : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ φ : ℕ → Ω → C(Space d, ℝ), Cmp2 P (fun ω => D (h ω)) ψ φ → ∀ᶠ n in atTop, P {ω | ¬ (ENNReal.ofReal K⁻¹ ≤ crossT (pathMet ψ (φ n ω)) s (2 * s) ∧ crossT (pathMet ψ (φ n ω)) s (2 * s) ≤ ENNReal.ofReal K)} ≤ 4⁻¹ := by
  have hpos : ∀ a b : ℝ, 0 < a → a < b → ∀ ω, 0 < crossT (D (h ω)) a b := fun a b ha hab ω => by
    have h1 := iInf_compact_pos (D (h ω)) (S := cbox 0 a ×ˢ HigherDimLQGMetric.DGZ.lsph 0 b) ((HigherDimLQGMetric.DGZ.isCompact_cbox _ _).prod (isCompact_lsph _ _)) (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ (rfl : x = y)
      exact hy.2 fun i => (hx i).trans_lt hab)
    exact h1.trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf₂_le (x, y) ⟨hx, hy⟩)
  have h16 : (0 : ℝ≥0∞) < 16⁻¹ := ENNReal.inv_pos.2 (by norm_num)
  have hX : ∀ a b : ℝ, 0 < a → a < b → ∃ L : ℝ, 1 ≤ L ∧ P {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) a b ∧ crossT (D (h ω)) a b < ENNReal.ofReal L)} < 16⁻¹ := fun a b ha hab =>
    exists_level ((Unt.ae_cross_lt_top P h hd hD hh ha hab).mono fun ω h1 => ⟨hpos a b ha hab ω, h1⟩) ((Kap.measurable_cross_D hD a b).comp_aemeasurable hh.1.measurable.aemeasurable) h16
  obtain ⟨L₁, hL₁, h1⟩ := hX (s / 2) (3 * s) (by positivity) (by linarith)
  obtain ⟨L₂, hL₂, h2⟩ := hX (5 / 4 * s) (7 / 4 * s) (by positivity) (by linarith)
  refine ⟨max (2 * L₁) (2 * L₂), le_max_of_le_left (by linarith), fun φ hφ => ?_⟩
  have h3 := hφ.1 (s / 2) s (2 * s) (3 * s) L₁ (2 * L₁) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 := hφ.2 s (5 / 4 * s) (7 / 4 * s) (2 * s) ((2 * L₂)⁻¹) L₂⁻¹ hs (by linarith) (by linarith) (by linarith) (by positivity) (by rw [one_mul]; exact inv_strictAnti₀ (by linarith) (by linarith))
  filter_upwards [h3.eventually (gt_mem_nhds h16), h4.eventually (gt_mem_nhds h16)] with n h5 h6
  have e : (4⁻¹ : ℝ≥0∞) = 16⁻¹ + 16⁻¹ + (16⁻¹ + 16⁻¹) := by
    rw [← two_mul, ← two_mul, ← mul_assoc]
    rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [e]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1.le h2.le)) ((measure_union_le _ _).trans (add_le_add h5.le h6.le))))
  by_contra hcon
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hcon
  obtain ⟨⟨h7, h8⟩, h9, h10⟩ := hcon
  refine hω ⟨?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (le_max_right _ _))).trans ?_
    by_contra h11
    exact h10 ⟨(not_le.1 h11).le, h8.1.le⟩
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    by_contra h11
    exact h9 ⟨h7.2.le, (not_le.1 h11).le⟩

/-- **the median and the unit are comparable**, and the ratios of the medians are bounded; the constants depend on `D`, `s` (and the space) only -/
theorem good_units [NeZero d] (hd : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) (W : World (d := d) P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), (∀ n, W.Adm (o n) (ρ n)) → (∀ n ε, 0 < a n ε) → Tendsto v atTop atTop → (∀ j : ℕ, Cmp2 P (fun ω => D (W.h ω)) ψ fun n => W.φ (o n) ψ (a n) (v n - j)) →
      ∀ J : ℕ, ∀ᶠ n in atTop, RatB ψ q (W.med (o n) ψ s) (1 + 2 * Real.log K) J (v n) ∧ a n (dep (v n)) * K⁻¹ ≤ W.med (o n) ψ s (dep (v n)) ∧ W.med (o n) ψ s (dep (v n)) ≤ a n (dep (v n)) * K := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨K, hK, H⟩ := exists_tight hd hD hs W.isNormalizedLGF
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK, fun o ρ a v hA ha hv hc J => ?_⟩
  have h0 : ∀ j : ℕ, ∀ᶠ n in atTop, a n (dep (v n - j)) * K⁻¹ ≤ W.med (o n) ψ s (dep (v n - j)) ∧ W.med (o n) ψ s (dep (v n - j)) ≤ a n (dep (v n - j)) * K := fun j =>
    (H _ (hc j)).mono fun n hn => Mdn.med_of_cross W (o n) hψ (ha n _) hK0 hn
  have hc0 : Cmp2 P (fun ω => D (W.h ω)) ψ fun n => W.φ (o n) ψ (a n) (v n) := by simpa using hc 0
  have h1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (J + 1), |Real.log (kap ψ q (a n) (v n) j)| ≤ 1 ∧ a n (dep (v n - j)) * K⁻¹ ≤ W.med (o n) ψ s (dep (v n - j)) ∧ W.med (o n) ψ s (dep (v n - j)) ≤ a n (dep (v n - j)) * K :=
    (Finset.eventually_all _).2 fun j _ => (kap_of_cmp hd hD W j hA ha hv hc0 (hc j)).and (h0 j)
  filter_upwards [h1, h0 0] with n h2 h3
  rw [Nat.cast_zero, sub_zero] at h3
  refine ⟨fun j hj _ => ?_, h3⟩
  obtain ⟨h4, h5⟩ := h2 j (Finset.mem_range.2 (by omega))
  have lg : ∀ {x y : ℝ}, 0 < x → x * K⁻¹ ≤ y → y ≤ x * K → 0 < y ∧ |Real.log y - Real.log x| ≤ Real.log K := fun {x y} hx h6 h7 => by
    have hy : 0 < y := lt_of_lt_of_le (by positivity) h6
    have h8 := Real.log_le_log (by positivity) h6
    have h9 := Real.log_le_log hy h7
    rw [Real.log_mul hx.ne' (inv_pos.2 hK0).ne', Real.log_inv] at h8
    rw [Real.log_mul hx.ne' hK0.ne'] at h9
    exact ⟨hy, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨p1, l1⟩ := lg (ha n _) h5.1 h5.2
  obtain ⟨p2, l2⟩ := lg (ha n _) h3.1 h3.2
  have hr : (0 : ℝ) < (rad j : ℝ) ^ (1 - ψ * q) := Real.rpow_pos_of_pos (rad j).2 _
  have e : ∀ {b : Scale → ℝ}, 0 < b (dep (v n - j)) → 0 < b (dep (v n)) → Real.log (kap ψ q b (v n) j) = Real.log ((rad j : ℝ) ^ (1 - ψ * q)) + (Real.log (b (dep (v n - j))) - Real.log (b (dep (v n)))) := fun h6 h7 => by
    rw [kap, Real.log_mul hr.ne' (div_pos h6 h7).ne', Real.log_div h6.ne' h7.ne']
  rw [e (ha n _) (ha n _)] at h4
  rw [e p1 p2]
  rw [abs_le] at h4 l1 l2 ⊢
  constructor <;> linarith [h4.1, h4.2, l1.1, l1.2, l2.1, l2.2]

/-- change of the unit of a path metric by a factor in `[K⁻¹,K]` -/
theorem bi_unit {ψ K a b : ℝ} (hψ : 0 < ψ) (hK : 1 ≤ K) (ha : 0 < a) (h1 : a * K⁻¹ ≤ b) (h2 : b ≤ a * K) (φ : C(Space d, ℝ)) (S : Set (Space d)) : Bi K S (pathMet ψ (nfld ψ a φ)) (pathMet ψ (nfld ψ b φ)) := by
  have hK0 : 0 < K := by linarith
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h1
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log hb h2
  rw [Real.log_mul ha.ne' (inv_pos.2 hK0).ne', Real.log_inv] at h3
  rw [Real.log_mul ha.ne' hK0.ne'] at h4
  have h5 := bi_path (S := S) (η := Real.log K / ψ) hψ (φ := nfld ψ a φ) (φ' := nfld ψ b φ) fun x _ => by
    change |φ x - Real.log b / ψ - (φ x - Real.log a / ψ)| ≤ _
    rw [show φ x - Real.log b / ψ - (φ x - Real.log a / ψ) = (Real.log a - Real.log b) / ψ by ring, abs_div, abs_of_pos hψ]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hψ.le
  rwa [mul_div_cancel₀ _ hψ.ne', Real.exp_log hK0] at h5

end AlmostSureLFPP.Pfb
