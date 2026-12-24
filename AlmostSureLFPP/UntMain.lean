import AlmostSureLFPP.UntTool
import AlmostSureLFPP.NeaMain
import AlmostSureLFPP.NzrHeat
import AlmostSureLFPP.SkelD3
import AlmostSureLFPP.SkelChC
import AlmostSureLFPP.MdnTight

/-!
# Step CU: the units of neighbouring families are comparable

`main_a : StCU3 d` from CUb and C3 (`d ≥ 3`); `main_b : StCU2` from CUb and C3 (`d = 2`). `main_a_ch`, `main_b_ch`: the same from the weaker form `StCUbc` of CUb, in which `q` is the charge. C0 (`Mdn.main_a`) and J12(a) (`Nea.main_a`) are proved.

CUb gives partners in both directions, so it does not matter which of the two families has the package. For `d ≥ 3` the package is taken from the family `h_v ∗ ϱ_{2^{-v-k}}` (C3), not from the sharp cutoff: B2, B3 and D1 are not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal

namespace AlmostSureLFPP.Unt
open Skel
variable {d : ℕ}

/-! ### From partners to medians -/

section Compare
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem quarter : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 2⁻¹ := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

omit [IsProbabilityMeasure P] in
theorem cross_T (W : World (d := d) P) (o : Option (Mollifier d)) {ψ : ℝ} (hψ : 0 < ψ) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (ω : Ω) (x y : ℝ) :
    crossT (W.T o ψ a v ω) x y = ENNReal.ofReal (a (dep v))⁻¹ * crossT (lfppDist ψ (W.cut o (dep v) ω)) x y := by
  have h : (W.T o ψ a v ω : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal (a (dep v))⁻¹ * lfppDist ψ (W.cut o (dep v) ω) p := funext fun p => pathMet_nfld hψ (ha _) _ p
  rw [h]; exact setDist_mul _ (ENNReal.ofReal_pos.2 (inv_pos.2 (ha _))).ne' ENNReal.ofReal_ne_top _ _ _

omit [IsProbabilityMeasure P] in
theorem ofReal_med {W : World (d := d) P} {o : Option (Mollifier d)} {ψ s : ℝ} {ε : Scale} (h : 0 < W.med o ψ s ε) : ENNReal.ofReal (W.med o ψ s ε) = lowerMed P fun ω => crossT (lfppDist ψ (W.cut o ε ω)) s (2 * s) :=
  ENNReal.ofReal_toReal fun e => by simp [World.med, e] at h

/-- the event that all curves in `Q_1` have partners in both directions, for the metrics of `o`, `o'` in one unit `a` -/
def Both (W : World (d := d) P) (o o' : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (C v : ℝ) (ω : Ω) : Prop :=
  ∀ M : ℝ, AllPart (W.T o ψ a v ω) (W.T o' ψ a v ω) 1 M C (10 * gap v) ∧ AllPart (W.T o' ψ a v ω) (W.T o ψ a v ω) 1 M C (10 * gap v)

theorem tendsto_two_neg : Tendsto (fun v : ℝ => (2 : ℝ) ^ (-v)) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp tendsto_neg_atTop_atBot

/-- **Large depths**: partners in both directions and convergence of ONE family ⇒ the medians are comparable. -/
theorem compare_large (hd : 2 ≤ d) {ψ q s : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs1 : 3 * s ≤ 1) (W : World (d := d) P) {o o' : Option (Mollifier d)} {ρ₀ : ℝ}
    (ho : W.Adm o ρ₀) (hpos : ∀ ε, 0 < W.med o ψ s ε) (hpos' : ∀ ε, 0 < W.med o' ψ s ε) (H : ConvP P ψ (W.med o ψ s) (W.cut o) fun ω => D (W.h ω)) {C C' : ℝ} (hC : 0 < C)
    (hB : ∀ v, 0 ≤ v → P {ω | ¬ Both W o o' ψ (W.med o ψ s) C v ω} ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-v))) :
    ∃ B V : ℝ, 0 < B ∧ ∀ v, V ≤ v → W.med o ψ s (dep v) ≤ B * W.med o' ψ s (dep v) ∧ W.med o' ψ s (dep v) ≤ B * W.med o ψ s (dep v) := by
  have h4 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨L₁, V₁, hL₁, hV₁, h1⟩ := tight hd hD W ho hpos H (a := 3 / 4 * s) (b := 9 / 4 * s) (by positivity) (by linarith) h4
  obtain ⟨L₂, V₂, hL₂, hV₂, h2⟩ := tight hd hD W ho hpos H (a := 5 / 4 * s) (b := 7 / 4 * s) (by positivity) (by linarith) h4
  have e1 : ∀ᶠ v : ℝ in atTop, C' * (2 : ℝ) ^ (-v) < 1 / 4 := by
    have h := tendsto_two_neg.const_mul C'
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ v : ℝ in atTop, 10 * gap v < s / 4 := by
    have h := (tendsto_two_neg.comp (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).const_mul 10
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨V₃, h3⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨max (C * (L₁ + 1)) (2 * C * L₂), max (max V₁ V₂) V₃, lt_max_of_lt_right (by positivity), fun v hv => ?_⟩
  have hv1 : V₁ ≤ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hv
  have hv2 : V₂ ≤ v := ((le_max_right _ _).trans (le_max_left _ _)).trans hv
  obtain ⟨h5, h6⟩ := h3 v ((le_max_right _ _).trans hv)
  have hv0 : 0 ≤ v := hV₁.trans hv1
  have hbad : P {ω | ¬ Both W o o' ψ (W.med o ψ s) C v ω} < ENNReal.ofReal (1 / 4) := (hB v hv0).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h5)
  have ha := hpos (dep v)
  have hb := hpos' (dep v)
  set a := W.med o ψ s (dep v) with had
  set b := W.med o' ψ s (dep v) with hbd
  have hcanc : ∀ {x : ℝ≥0∞} {t : ℝ}, 0 ≤ t → (ENNReal.ofReal a⁻¹ * x ≤ ENNReal.ofReal t ↔ x ≤ ENNReal.ofReal (a * t)) := fun {x t} ht => by
    rw [ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_mul ha.le, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top, mul_comm]
  constructor
  · -- lower bound for the median of `o'`
    have h7 : ENNReal.ofReal (a * (1 / (2 * C * L₂))) ≤ ENNReal.ofReal b := by
      rw [hbd, ofReal_med hb]
      refine Exp.le_lowerMed ?_
      refine lt_of_le_of_lt (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans_lt ((ENNReal.add_lt_add hbad (h2 v hv2)).trans_eq quarter))
      rw [mem_ofPred_eq] at hω
      by_contra hcon
      rw [mem_union, not_or] at hcon
      obtain ⟨h8, h9⟩ := hcon
      have h8 := (not_not.1 h8 (1 / (2 * C * L₂))).2
      have h9 := (not_not.1 h9).1
      have h10 : crossT (W.T o' ψ (W.med o ψ s) v ω) s (2 * s) < ENNReal.ofReal (1 / (2 * C * L₂)) := by
        rw [cross_T W o' hψ hpos]
        rw [ENNReal.ofReal_mul ha.le] at hω
        calc _ < ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * ENNReal.ofReal (1 / (2 * C * L₂))) := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne' ENNReal.ofReal_ne_top).2 hω
          _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
      have h11 := cross_gain (NonposCharge.Proofs.pathMet_isLocallyRegular _ _) (NonposCharge.Proofs.pathMet_isLocallyRegular _ _) h8 hs (by linarith) h6 (by positivity) (by linarith) h10
      rw [show s + s / 4 = 5 / 4 * s by ring, show 2 * s - s / 4 = 7 / 4 * s by ring] at h11
      have h12 : crossT (W.T o ψ (W.med o ψ s) v ω) (5 / 4 * s) (7 / 4 * s) = _ := cross_T W o hψ hpos v ω _ _
      have h13 := h9.trans (h12.symm.le.trans h11)
      rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity), show C * (1 / (2 * C * L₂)) = L₂⁻¹ / 2 by field_simp] at h13
      linarith [inv_pos.2 hL₂]
    have h8 := (ENNReal.ofReal_le_ofReal_iff hb.le).1 h7
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h8
    refine h8.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le
  · -- upper bound
    have h7 : ENNReal.ofReal b ≤ ENNReal.ofReal (a * (C * (L₁ + 1))) := by
      rw [hbd, ofReal_med hb]
      refine Exp.lowerMed_le ?_
      refine lt_of_le_of_lt (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans_lt ((ENNReal.add_lt_add hbad (h1 v hv1)).trans_eq quarter))
      rw [mem_ofPred_eq] at hω
      by_contra hcon
      rw [mem_union, not_or] at hcon
      obtain ⟨h8, h9⟩ := hcon
      have h8 := (not_not.1 h8 (L₁ + 1)).1
      have h9 := (not_not.1 h9).2
      have h10 : crossT (W.T o ψ (W.med o ψ s) v ω) (3 / 4 * s) (9 / 4 * s) < ENNReal.ofReal (L₁ + 1) := by
        rw [cross_T W o hψ hpos]
        exact h9.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
      have h11 := cross_gain (NonposCharge.Proofs.pathMet_isLocallyRegular _ _) (NonposCharge.Proofs.pathMet_isLocallyRegular _ _) h8 (by positivity) (by linarith) h6 (by positivity) (by linarith) h10
      rw [show 3 / 4 * s + s / 4 = s by ring, show 9 / 4 * s - s / 4 = 2 * s by ring] at h11
      have h12 : crossT (W.T o' ψ (W.med o ψ s) v ω) s (2 * s) = _ := cross_T W o' hψ hpos v ω _ _
      have h13 := h12.symm.le.trans h11
      rw [← ENNReal.ofReal_mul hC.le] at h13
      exact absurd ((hcanc (by positivity)).1 h13) (not_le.2 hω)
    have h8 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h7
    refine h8.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le

/-- **All depths `v ≥ 0`**: below a fixed depth both medians are bounded (C0). -/
theorem compare_all {f g : Scale → ℝ} (hf : ∀ ε, 0 < f ε) (hg : ∀ ε, 0 < g ε) (hf' : NrmOn f 0) (hg' : NrmOn g 0) (h : ∃ B V : ℝ, 0 < B ∧ ∀ v, V ≤ v → f (dep v) ≤ B * g (dep v) ∧ g (dep v) ≤ B * f (dep v)) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, 0 ≤ v → f (dep v) ≤ B * g (dep v) ∧ g (dep v) ≤ B * f (dep v) := by
  obtain ⟨B, V, hB, h⟩ := h
  obtain ⟨A, hA, h1⟩ := hf' V
  obtain ⟨A', hA', h2⟩ := hg' V
  have key : ∀ {x y : ℝ}, 0 < y → x ≤ A → A'⁻¹ ≤ y → x ≤ A * A' * y := fun {x y} hy hx hy' => by
    have : 1 ≤ A' * y := by rwa [inv_le_iff_one_le_mul₀' hA'] at hy'
    nlinarith
  have key' : ∀ {x y : ℝ}, 0 < y → x ≤ A' → A⁻¹ ≤ y → x ≤ A * A' * y := fun {x y} hy hx hy' => by
    have : 1 ≤ A * y := by rwa [inv_le_iff_one_le_mul₀' hA] at hy'
    nlinarith
  refine ⟨max B (A * A'), lt_max_of_lt_left hB, fun v hv => ?_⟩
  have h5 := hf (dep v)
  have h6 := hg (dep v)
  rcases le_total V v with hV | hV
  · exact ⟨(h v hV).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h6.le), (h v hV).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5.le)⟩
  · have h3 := h1 v ⟨hv, hV⟩
    have h4 := h2 v ⟨hv, hV⟩
    exact ⟨(key h6 h3.2 h4.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h6.le), (key' h5 h4.2 h3.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5.le)⟩

end Compare

/-! ### The units depend on the kernel only -/

theorem med_law [NeZero d] (hd : 2 ≤ d) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (W : World (d := d) P) (W' : World (d := d) P')
    (hk : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ho' : W'.Adm o ρ₀) (ψ s : ℝ) {v : ℝ} (hv : 0 ≤ v) : W.med o ψ s (dep v) = W'.med o ψ s (dep v) := by
  obtain ⟨h1, h2⟩ := Slf.main_law d hd P P' W W' hk o ρ₀ ho (dep v) (.inr (dep_le_one hv))
  have h1' := (Slf.main_law d hd P' P W' W hk.symm o ρ₀ ho' (dep v) (.inr (dep_le_one hv))).1
  have hm : Measurable fun p : Distribution d × C(Space d, ℝ) => crossT (lfppDist ψ p.2) s (2 * s) := (ST.measurable_setDist_lfppDist ψ (cbox 0 s) (HigherDimLQGMetric.DGZ.lsph 0 (2 * s))).comp measurable_snd
  refine congrArg ENNReal.toReal (congrArg sInf (Set.ext fun m => ?_))
  have hS : MeasurableSet {p : Distribution d × C(Space d, ℝ) | crossT (lfppDist ψ p.2) s (2 * s) ≤ m} := hm measurableSet_Iic
  have h3 := Measure.map_apply_of_aemeasurable h1 hS
  have h4 := Measure.map_apply_of_aemeasurable h1' hS
  rw [h2, h4] at h3
  exact iff_of_eq (congrArg (2⁻¹ ≤ ·) h3.symm)

theorem adm_some [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) {κ : Mollifier d} {ρ₀ : ℝ} (h : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) : W.Adm (some κ) ρ₀ := by
  cases W <;> exact h

theorem adm_none [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) {K : NoiseKernel d} (hW : W.ker = some K) (ρ₀ : ℝ) : W.Adm none ρ₀ := by
  cases W with
  | field h hh => exact absurd hW (by simp [World.ker])
  | noise => trivial

/-- **Assembly for one pair of cutoffs.** -/
theorem units [NeZero d] (hd : 2 ≤ d) (h0 : StC0 d) {ψ q s : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs1 : 3 * s ≤ 1) {k : Option (NoiseKernel d)} {o o' : Option (Mollifier d)} {ρ₀ C C' : ℝ} (hC : 0 < C)
    (hadm : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : World (d := d) P), W.ker = k → W.Adm o ρ₀ ∧ W.Adm o' ρ₀)
    (hconv : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ConvP P ψ (W.med o ψ s) (W.cut o) fun ω => D (W.h ω))
    (hB : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ v, 0 ≤ v → P {ω | ¬ Both W o o' ψ (W.med o ψ s) C v ω} ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-v))) :
    UnitsComp ψ s k o o' := by
  by_cases hW : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : World (d := d) P), W.ker = k
  swap
  · exact ⟨1, one_pos, fun {Ω} _ P _ W hk => absurd ⟨Ω, _, P, inferInstance, W, hk⟩ hW⟩
  obtain ⟨Ω₀, _, P₀, _, W₀, hk₀⟩ := hW
  obtain ⟨ho, ho'⟩ := hadm P₀ W₀ hk₀
  obtain ⟨hp, hn⟩ := h0 hd ψ s hs P₀ W₀ o ρ₀ ho
  obtain ⟨hp', hn'⟩ := h0 hd ψ s hs P₀ W₀ o' ρ₀ ho'
  obtain ⟨B, hB0, h⟩ := compare_all hp hp' hn hn' (compare_large hd hψ hD hs hs1 W₀ ho hp hp' (hconv P₀ W₀ hk₀) hC (hB P₀ W₀ hk₀))
  refine ⟨B, hB0, fun P _ W hk v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hadm P W hk
  rw [med_law hd W W₀ (hk.trans hk₀.symm) h1 ho ψ s hv, med_law hd W W₀ (hk.trans hk₀.symm) h2 ho' ψ s hv]
  exact h v hv

theorem three_mul_le (hd : 2 ≤ d) {s : ℝ} (hs' : s < 1 / (100 * √d)) : 3 * s ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have h2 : 1 / (100 * √d) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-! ### `d ≥ 3` -/

theorem support_resc (ϱ : Mollifier d) {ρ₀ : ℝ} (h : tsupport ϱ.1 ⊆ Metric.closedBall 0 ρ₀) (k : ℕ) : tsupport (resc k ϱ).1 ⊆ Metric.closedBall 0 ρ₀ := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have h1 : ϱ.1 ((dep k).1⁻¹ • (0 - x)) ≠ 0 := fun e => hx (by
    change mollifierTest ϱ (dep k) 0 x = 0
    rw [mollifierTest_apply, e, mul_zero])
  have h2 := h (subset_tsupport _ h1)
  rw [mem_closedBall_zero_iff, zero_sub, smul_neg, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (dep k).2.le] at h2
  rw [mem_closedBall_zero_iff]
  have h3 : 1 ≤ (dep k).1⁻¹ := (one_le_inv₀ (dep k).2).2 (dep_le_one k.cast_nonneg)
  exact (le_mul_of_one_le_left (norm_nonneg x) h3).trans h2

/-- **CU, `d ≥ 3`, `q ≤ 0`**, from the form of CUb with the charge -/
theorem main_a_ch (d : ℕ) [NeZero d] (hb : StCUbc d) (h3 : StC3a d) : StCU3 d := by
  have h0 := Mdn.main_a d
  intro hd3 K ϱ ψ q D s hψ hc hq hD hs hs' hDN
  have hd : 2 ≤ d := by omega
  obtain ⟨p₁, m₀, hp₁, hb⟩ := hb hd (some K)
  obtain ⟨Λ, k₀, hΛ, h3⟩ := h3 hd3 K ϱ ψ q D s hψ hc hq hD hs hs' hDN p₁ hp₁
  obtain ⟨C, hC, hb⟩ := hb ψ Λ hψ hΛ
  obtain ⟨ρ, hρ⟩ := exists_support ϱ
  have hρ' : tsupport ϱ.1 ⊆ Metric.closedBall 0 (max ρ 1) := hρ.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hρ1 : 1 ≤ max ρ 1 := le_max_right _ _
  obtain ⟨C', -, hb⟩ := hb (max ρ 1) 1 hρ1 le_rfl
  have hη : 0 < min (1 / 2) (p₁ * (max ρ 1)⁻¹ ^ m₀) := lt_min (by norm_num) (mul_pos hp₁ (pow_pos (inv_pos.2 (one_pos.trans_le hρ1)) _))
  obtain ⟨k₁, h12⟩ := Nea.main_a d K ϱ _ hη
  refine ⟨max k₀ k₁, fun k hk => ?_⟩
  have hadm : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : World (d := d) P), W.ker = some K → W.Adm (some (resc k ϱ)) (max ρ 1) ∧ W.Adm none (max ρ 1) := fun P W hW => ⟨adm_some W (support_resc ϱ hρ' k), adm_none W hW _⟩
  have hG : GoodFam ψ s D (some K) (some (resc k ϱ)) Λ p₁ := h3 k ((le_max_left _ _).trans hk)
  refine units (C' := C') hd h0 hψ hD hs (three_mul_le hd hs') hC hadm (fun P _ W hW => (hG P W hW).2) fun P _ W hW v hv => ?_
  obtain ⟨h1, h2⟩ := hadm P W hW
  refine hb q D hc hD P W hW _ _ _ v hv ⟨h1, (h0 hd ψ s hs P W _ _ h1).1, fun w hw => (hG P W hW).1 w ((by linarith [four_le_vk (max ρ 1)] : (0 : ℝ) ≤ vk (max ρ 1)).trans hw.1)⟩ h2 fun y => ?_
  match W, hW with
  | .noise _ K' S hS, hW =>
    obtain rfl : K' = K := Option.some.inj hW
    refine (measure_mono ?_).trans ((h12 k ((le_max_right _ _).trans hk) v hv S y).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rintro ω ⟨x, hx, h⟩
    refine ⟨x, hx, (min_le_left _ _).trans_lt (h.trans_eq ?_)⟩
    rw [abs_sub_comm]
    have e : (World.noise (d := d) hd3 K' S hS).cut (some (resc k ϱ)) (dep v) ω = mollifiedField ϱ (dep (v + k)) (ofCont (S.hcut .sphere (dep v).1 ω)) := field_resc _ _ _ _
    rw [show World.cut _ (some (resc (k : ℝ) ϱ)) (dep v) ω = _ from e]
    rfl

/-! ### `d = 2` -/

/-- the rate of J12(b) beats every power of the radius `c₀(k+1)` -/
theorem rate {c A : ℝ} (hc : 0 < c) (m : ℕ) (c₀ : ℝ) : Tendsto (fun k : ℕ => (c₀ * (k + 1)) ^ m * (A * Real.exp (-(c * (1 / 4) ^ 2 * ((k : ℝ) + 1) ^ 2)))) atTop (𝓝 0) := by
  set b := c * (1 / 4) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (hk.const_mul_atTop hb0)).const_mul (|A| * (|c₀| / b) ^ m)
  rw [mul_zero] at h1
  refine squeeze_zero_norm (fun k => ?_) h1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have h2 : Real.exp (-(b * ((k : ℝ) + 1) ^ 2)) ≤ Real.exp (-(b * ((k : ℝ) + 1))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by nlinarith) hb0.le))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1), Real.abs_exp]
  calc (|c₀| * ((k : ℝ) + 1)) ^ m * (|A| * Real.exp (-(b * ((k : ℝ) + 1) ^ 2))) ≤ (|c₀| * ((k : ℝ) + 1)) ^ m * (|A| * Real.exp (-(b * ((k : ℝ) + 1)))) := by gcongr
    _ = _ := by
      have h3 : |c₀| * ((k : ℝ) + 1) = |c₀| / b * (b * ((k : ℝ) + 1)) := by field_simp
      rw [h3, mul_pow]
      simp only [Function.comp_apply]
      ring

/-- **CU, `d = 2`**, from the form of CUb with the charge -/
theorem main_b_ch (hb : StCUbc 2) (h3 : StC3b) : StCU2 := by
  have h0 := Mdn.main_a 2
  intro κ κ' hκ hκ' ψ q D s hψ hc hD hs hs' hDN
  obtain ⟨p₁, m₀, hp₁, hb⟩ := hb le_rfl none
  obtain ⟨Λ, k₀, hΛ, h3⟩ := h3 κ hκ ψ q D s hψ hc hD hs hs' hDN p₁ hp₁
  obtain ⟨C, hC, hb⟩ := hb ψ Λ hψ hΛ
  obtain ⟨R, -, hR⟩ := hκ.supp
  obtain ⟨R', -, hR'⟩ := hκ'.supp
  obtain ⟨c, A, hc0, hA, hcell⟩ := hκ.cell
  obtain ⟨c', A', hc0', hA', hcell'⟩ := hκ'.cell
  set c₀ := max 1 (max R R') with hc₀
  have hc1 : 1 ≤ c₀ := le_max_left _ _
  have hk0 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k => by linarith [k.cast_nonneg (α := ℝ)]
  have hr := (rate (A := A) hc0 m₀ c₀).add (rate (A := A') hc0' m₀ c₀)
  rw [add_zero] at hr
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hp₁))
  refine ⟨max k₀ k₁, fun k hk => ?_⟩
  have hρ1 : 1 ≤ c₀ * ((k : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hc1 (hk0 k)
  obtain ⟨C', -, hb⟩ := hb (c₀ * (k + 1)) 1 hρ1 le_rfl
  have hadm : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : World (d := 2) P), W.ker = none → W.Adm (some (κ k)) (c₀ * (k + 1)) ∧ W.Adm (some (κ' k)) (c₀ * (k + 1)) := fun P W _ =>
    ⟨adm_some W ((hR k).trans (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by linarith [hk0 k])))),
      adm_some W ((hR' k).trans (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by linarith [hk0 k]))))⟩
  have hG : GoodFam ψ s D none (some (κ k)) Λ p₁ := h3 k ((le_max_left _ _).trans hk)
  refine units (C' := C') le_rfl h0 hψ hD hs (three_mul_le le_rfl hs') hC hadm (fun P _ W hW => (hG P W hW).2) fun P _ W hW v hv => ?_
  obtain ⟨h1, h2⟩ := hadm P W hW
  refine hb q D hc hD P W hW _ _ _ v hv ⟨h1, (h0 le_rfl ψ s hs P W _ _ h1).1, fun w hw => (hG P W hW).1 w ((by linarith [four_le_vk (c₀ * ((k : ℝ) + 1))] : (0 : ℝ) ≤ vk (c₀ * ((k : ℝ) + 1))).trans hw.1)⟩ h2 fun y => ?_
  match W, hW with
  | .field h hh, _ =>
    obtain ⟨X, hX⟩ := Nzr.exists_isHeatConvolution P h hh
    have h5 := hcell k (1 / 4) (by norm_num) P h X hh hX (dep v) y
    have h6 := hcell' k (1 / 4) (by norm_num) P h X hh hX (dep v) y
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h5 h6).trans ?_))
    · rintro ω ⟨x, hx, h7⟩
      by_contra hcon
      rw [mem_union, not_or] at hcon
      have h8 : |mollify (κ k) (dep v) (h ω) x - X (dep v) ω x| ≤ 1 / 4 := not_lt.1 fun h' => hcon.1 ⟨x, hx, h'⟩
      have h9 : |mollify (κ' k) (dep v) (h ω) x - X (dep v) ω x| ≤ 1 / 4 := not_lt.1 fun h' => hcon.2 ⟨x, hx, h'⟩
      have h10 : 1 / 2 < |mollify (κ' k) (dep v) (h ω) x - mollify (κ k) (dep v) (h ω) x| := h7
      have h11 := abs_sub_le (mollify (κ' k) (dep v) (h ω) x) (X (dep v) ω x) (mollify (κ k) (dep v) (h ω) x)
      rw [abs_sub_comm (X (dep v) ω x)] at h11
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 := (hk₁ k ((le_max_right _ _).trans hk)).le
      rw [← mul_add] at h7
      have h8 : (0 : ℝ) < (c₀ * ((k : ℝ) + 1)) ^ m₀ := pow_pos (one_pos.trans_le hρ1) _
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h8, mul_comm]
      exact h7

/-! ### The theorem -/

/-- **CU, `d ≥ 3`, `q ≤ 0`.** -/
theorem main_a (d : ℕ) [NeZero d] (hb : StCUb d) (h3 : StC3a d) : StCU3 d := main_a_ch d hb.c h3

/-- **CU, `d = 2`.** -/
theorem main_b (hb : StCUb 2) (h3 : StC3b) : StCU2 := main_b_ch hb.c h3

end AlmostSureLFPP.Unt
