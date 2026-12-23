import NonposCharge.Proofs.S10CanG
import NonposCharge.Proofs.S10CanH
import NonposCharge.Proofs.S10One

/-!
# Proposition 10.5 (`prop:canonsystem`), part (b), from the parts `PartKey` and `PartShell`

`InfCert D` is the property which Corollary 10.3 gives for almost every outcome when it is applied to the element `lim ω^{t_n,t_n}` of `𝔒_*`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

/-- Every point of `C_2` is in infinitely many certified labels for `(D,D)`. -/
def InfCert (ξ q : ℝ) (D : ExtMetric (Space d)) : Prop :=
  ∃ (L : ℕ) (κ : ℕ → PosReal) (f : ℕ → C(Space d, ℝ)), ∀ x ∈ cbox (0 : Space d) 2, ∃ᶠ j : ℕ in atTop,
    LabelCertified ξ q κ κ (fun i => f i) D D L ⊤ (centerAt j x) j

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem ae_infCert (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (hA : IsScaleFamily K ξ (S.canon ξ)) (ω : S.limitSet ξ) : ∀ᵐ p ∂(S.canon ξ).law ω, InfCert ξ (charge K ξ) p.2.1 := by
  obtain ⟨ω', hlaw, hκ⟩ := exists_diag hd hξ hq S ω
  obtain ⟨L, Js, C, hcert⟩ := certified_labels_scaleFamily hd hξ hq (S.canon ξ) hA (1 / 2) (by norm_num) 1
  obtain ⟨V⟩ := hA.nonempty_field ω'
  have hae := One.ae_eventually_of_tail (μ := (S.canon ξ).law ω') 0 Js (C * (2 : ℕ) ^ d) (fun J p => ∀ x ∈ cbox (0 : Space d) 2, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω') ((S.canon ξ).kE · ω') (V.1.levels p) p.2.1 p.2.2 L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 2 * J)
    fun J hJ hJs => by
      have h1 := hcert ω' V 0 2 J one_le_two hJs
      simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, zero_add, pow_zero, mul_one, Nat.cast_ofNat] using h1
  have hsw : Measurable fun p : Triple d => ((p.1, p.2.1, p.2.1) : Triple d) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have tr : ∀ Q : Triple d → Prop, (∀ᵐ p ∂(S.canon ξ).law ω', Q p) → ∀ᵐ p ∂(S.canon ξ).law ω, Q (p.1, p.2.1, p.2.1) := fun Q hQ => by
    rw [hlaw] at hQ; exact ae_of_ae_map hsw.aemeasurable hQ
  filter_upwards [tr _ hae] with p hp
  refine ⟨L, ((S.canon ξ).kD · ω'), fun i => V.1.sharp i (p.1, p.2.1, p.2.1), fun x hx => ?_⟩
  have e : ((S.canon ξ).kE · ω') = ((S.canon ξ).kD · ω') := funext fun j => (hκ j).2.trans (hκ j).1.symm
  by_contra hno
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hno)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hp
  have h1 := hM (max (max N M) 1) ((le_max_right _ _).trans (le_max_left _ _)) x hx
  set J : ℕ := max (max N M) 1 with hJ
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hNJ : N ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ (charge K ξ) ((S.canon ξ).kD · ω') ((S.canon ξ).kE · ω') (V.1.levels (p.1, p.2.1, p.2.1)) p.2.1 p.2.1 L ⊤
      (centerAt j x) j} = (Finset.Icc J (2 * J) : Set ℕ) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rw [e]
    exact hN j (hNJ.trans h.1)
  rw [h2, Set.ncard_coe_finset, Nat.card_Icc] at h1
  have h3 : (J : ℝ) + 1 ≤ ((2 * J + 1 - J : ℕ) : ℝ) := by
    have : J + 1 ≤ 2 * J + 1 - J := by omega
    exact_mod_cast this
  have h4 : (0 : ℝ) < J := by exact_mod_cast hJ1
  linarith

/-- What is used of the bound for the moments of order `±2`. -/
theorem second_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → ℝ≥0∞} {C : ℝ≥0∞} (h : ∫⁻ o, (r o ^ (2 : ℝ) + r o ^ (-2 : ℝ)) ∂P ≤ C) :
    ∫⁻ o, (r o)⁻¹ ^ 2 ∂P ≤ C ∧ (Measurable r → ∀ m : ℕ, P {o | (r o)⁻¹ < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹} ≤ C * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  refine ⟨(lintegral_mono fun o => ?_).trans h, fun hr m => ?_⟩
  · rw [ENNReal.rpow_neg, ENNReal.rpow_two, ENNReal.inv_pow]
    exact le_add_self
  · have hm1 : (1 : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have h4 := meas_ge_le_lintegral_div (μ := P) (hr.pow_const (2 : ℝ)).aemeasurable (ε := ((m + 1 : ℕ) : ℝ≥0∞))
      (by exact_mod_cast Nat.succ_ne_zero m) (ENNReal.natCast_ne_top _)
    refine ((measure_mono fun o (ho : (r o)⁻¹ < _) => ?_).trans h4).trans ?_
    · have h6 := ENNReal.inv_lt_inv.1 ho
      change _ ≤ r o ^ (2 : ℝ)
      rw [ENNReal.rpow_two, sq]
      calc ((m + 1 : ℕ) : ℝ≥0∞) ≤ r o * 1 := by rw [mul_one]; exact h6.le
        _ ≤ r o * r o := mul_le_mul' le_rfl (hm1.trans h6.le)
    · rw [div_eq_mul_inv]
      exact mul_le_mul' ((lintegral_mono fun o => le_self_add).trans h) le_rfl

theorem tail_up.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hShell : PartShell d ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) (hA : IsScaleFamily K ξ (S.canon ξ)) (ω : S.limitSet ξ) {t s : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (hs : Tendsto s atTop atTop)
    (h : Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 ω.1)) (c ε : ℝ≥0∞) (hε : ∃ᶠ n in atTop, P {o | ¬ c ≤ shellDist (S.dMet ξ (t n) o)} ≤ ε) :
    (S.canon ξ).law ω {p | ¬ c ≤ shellDist p.2.1} ≤ ε := by
  have h1 := hKey hd hξ hq S ω t s ht hs h (Z := Unit) (fun _ => ()) measurable_const ε (fun n => {o | c ≤ shellDist (S.dMet ξ (t n) o)}) hε
    (fun _ D _ => InfCert ξ (charge K ξ) D → c ≤ shellDist D)
    (fun n o w D E hn ho _ hD _ hlD _ hinf => by
      obtain ⟨L, κ, f, hf⟩ := hinf
      exact hShell hd hξ (charge K ξ) L κ f _ D c (fun k => Apx.dMet_isLocallyRegular S ξ _ _) hD hlD hf ho)
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [ae_infCert hd hξ hq S hA ω] with p hp hlt hQ
  exact hlt (hQ hp)

theorem tail_low.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) {t s : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (hs : Tendsto s atTop atTop)
    (h : Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 ω.1)) (c ε : ℝ≥0∞) (hε : ∃ᶠ n in atTop, P {o | ¬ shellDist (S.dMet ξ (t n) o) ≤ c} ≤ ε) :
    (S.canon ξ).law ω {p | ¬ shellDist p.2.1 ≤ c} ≤ ε :=
  hKey hd hξ hq S ω t s ht hs h (Z := Unit) (fun _ => ()) measurable_const ε (fun n => {o | shellDist (S.dMet ξ (t n) o) ≤ c}) hε
    (fun _ D _ => shellDist D ≤ c) (fun _ _ _ _ _ _ ho _ _ _ hlD _ => shellDist_le_limit (by omega) hlD ho)

/-- The passage to the limit for `1/𝖳`, for abstract variables. -/
theorem shell_abstract {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {μ : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {r : ℕ → Ω → ℝ≥0∞} (hrm : ∀ n, Measurable (r n)) (hr0 : ∀ n o, r n o ≠ 0) (h1 : ∀ n, ∫⁻ o, (r n o)⁻¹ ∂P = 1) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h2 : ∀ n, ∫⁻ o, (r n o ^ (2 : ℝ) + r n o ^ (-2 : ℝ)) ∂P ≤ C) {X : Ω' → ℝ≥0∞} (hX : AEMeasurable X μ)
    (up : ∀ c ε : ℝ≥0∞, (∃ᶠ n in atTop, P {o | ¬ c ≤ r n o} ≤ ε) → μ {a | ¬ c ≤ X a} ≤ ε)
    (low : ∀ c ε : ℝ≥0∞, (∃ᶠ n in atTop, P {o | ¬ r n o ≤ c} ≤ ε) → μ {a | ¬ X a ≤ c} ≤ ε) :
    (∀ᵐ a ∂μ, 0 < X a ∧ X a < ∞) ∧ ∫⁻ a, (X a)⁻¹ ∂μ = 1 := by
  let y : ℕ → Ω → ℝ := fun n o => ((r n o)⁻¹).toReal
  have hy : ∀ n o, ENNReal.ofReal (y n o) = (r n o)⁻¹ := fun n o => ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (hr0 n o))
  have hint : ∫⁻ a, (X a)⁻¹ ∂μ = 1 := by
    refine integral_limit (P := P) (y := y) (fun n => (hrm n).inv.ennreal_toReal) (fun n o => ENNReal.toReal_nonneg) (fun n => by simp only [hy]; exact h1 n) hC
      (fun n => by simp only [hy]; exact (second_moments (h2 n)).1) hX.inv (fun c hc ε hε => ?_) (fun c hc ε hε => ?_)
    · refine (measure_mono fun a (ha : ENNReal.ofReal c < (X a)⁻¹) => ?_).trans (up (ENNReal.ofReal c)⁻¹ ε (hε.mono fun n hn => le_trans (measure_mono fun o ho => ?_) hn))
      · exact not_le.2 (ENNReal.lt_inv_iff_lt_inv.1 ha)
      · have h3 : r n o < (ENNReal.ofReal c)⁻¹ := not_le.1 ho
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).1 (by rw [hy]; exact ENNReal.lt_inv_iff_lt_inv.1 h3)
    · refine (measure_mono fun a (ha : (X a)⁻¹ < ENNReal.ofReal c) => ?_).trans (low (ENNReal.ofReal c)⁻¹ ε (hε.mono fun n hn => le_trans (measure_mono fun o ho => ?_) hn))
      · exact not_le.2 (ENNReal.inv_lt_iff_inv_lt.1 ha)
      · have h3 : (ENNReal.ofReal c)⁻¹ < r n o := not_le.1 ho
        exact (ENNReal.ofReal_lt_ofReal_iff hc).1 (by rw [hy]; exact ENNReal.inv_lt_iff_inv_lt.1 h3)
  refine ⟨?_, hint⟩
  have h3 : ∀ᵐ a ∂μ, (X a)⁻¹ < ∞ := ae_lt_top' hX.inv (by rw [hint]; exact ENNReal.one_ne_top)
  have h4 : ∀ᵐ a ∂μ, X a ≠ ∞ := by
    have h5 : ∀ m : ℕ, μ {a | ¬ X a ≠ ∞} ≤ C * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m => by
      refine (measure_mono fun a (ha : ¬ X a ≠ ∞) => ?_).trans (low ((m + 1 : ℕ) : ℝ≥0∞) _ (Eventually.of_forall fun n =>
        le_trans (measure_mono fun o ho => ?_) ((second_moments (h2 n)).2 (hrm n) m)).frequently)
      · change ¬ X a ≤ _
        rw [not_not.1 ha]; exact not_le.2 (ENNReal.natCast_lt_top _)
      · exact ENNReal.inv_lt_inv.2 (not_le.1 ho)
    have h6 : Tendsto (fun m : ℕ => C * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hC)
      simpa only [mul_zero, Function.comp_def] using this
    exact ae_iff.2 (le_antisymm (ge_of_tendsto' h6 h5) zero_le)
  filter_upwards [h3, h4] with a h5 h6
  exact ⟨pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 h5.ne), lt_top_iff_ne_top.2 h6⟩

theorem canon_shell_fst.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hShell : PartShell d ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) (hA : IsScaleFamily K ξ (S.canon ξ)) (ω : S.limitSet ξ) :
    (∀ᵐ p ∂(S.canon ξ).law ω, 0 < shellDist p.2.1 ∧ shellDist p.2.1 < ∞) ∧ ∫⁻ p, (shellDist p.2.1)⁻¹ ∂(S.canon ξ).law ω = 1 := by
  have := S.isProbabilityMeasure
  have hprob : IsProbabilityMeasure ((S.canon ξ).law ω) := (canon_noise hd hξ hq S ω).isProbabilityMeasure
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  obtain ⟨C, hC, hmom⟩ := Clo.exists_moments hd K hξ hq two_pos
  have ha : ∀ n, 0 < S.a ξ (t n) := fun n => S.a_pos hξ (t n)
  have hr : ∀ n o, shellDist (S.dMet ξ (t n) o) = S.T ξ (t n) o / ENNReal.ofReal (S.a ξ (t n)) := fun n o => by
    rw [shellDist_dMet S hξ, ENNReal.ofReal_inv_of_pos (ha n), mul_comm, div_eq_mul_inv]
  have e : ∀ n o, (S.T ξ (t n) o / ENNReal.ofReal (S.a ξ (t n)))⁻¹ = ENNReal.ofReal (S.a ξ (t n)) * (S.T ξ (t n) o)⁻¹ := fun n o => by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 (ha n)).ne'), div_eq_mul_inv]
  have h1 : ∀ n, ∫⁻ o, (S.T ξ (t n) o / ENNReal.ofReal (S.a ξ (t n)))⁻¹ ∂P = 1 := fun n => by
    simp only [e]
    rw [lintegral_const_mul (f := fun o => (S.T ξ (t n) o)⁻¹) _ (S.measurable_T ξ (t n)).inv, ← S.ofReal_inv_a hξ, ← ENNReal.ofReal_mul (ha n).le,
      mul_inv_cancel₀ (ha n).ne', ENNReal.ofReal_one]
  have hX : AEMeasurable (fun p : Triple d => shellDist p.2.1) ((S.canon ξ).law ω) :=
    aemeasurable_shellDist (by omega) (measurable_fst.comp measurable_snd) ((canon_regular hd hξ hq S ω).mono fun p hp => hp.1)
  have up := tail_up hKey hShell hd hξ hq S hA ω ht hs h
  have low := tail_low hKey hd hξ hq S ω ht hs h
  simp only [hr] at up low
  exact shell_abstract (fun n => (S.measurable_T ξ (t n)).div_const _) (fun n o => ENNReal.div_ne_zero.2 ⟨(S.T_pos ξ _ o).ne', ENNReal.ofReal_ne_top⟩)
    h1 ENNReal.ofReal_ne_top (fun n => hmom S (t n)) hX up low

/-- **(b)** from `PartKey` and `PartShell`. -/
theorem canon_shell.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (hKey : PartKey.{u} K ξ) (hShell : PartShell d ξ) (hd : 3 ≤ d) (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (S : Setup K P) (hA : IsScaleFamily K ξ (S.canon ξ)) (ω : S.limitSet ξ) :
    ∀ X : Triple d → ExtMetric (Space d), (X = fun p => p.2.1) ∨ (X = fun p => p.2.2) →
      (∀ᵐ p ∂(S.canon ξ).law ω, 0 < shellDist (X p) ∧ shellDist (X p) < ∞) ∧ ∫⁻ p, (shellDist (X p))⁻¹ ∂(S.canon ξ).law ω = 1 := by
  rintro X (rfl | rfl)
  · exact canon_shell_fst hKey hShell hd hξ hq S hA ω
  · obtain ⟨ω', hlaw, -⟩ := exists_swap hd hξ hq S ω
    obtain ⟨h1, h2⟩ := canon_shell_fst hKey hShell hd hξ hq S hA ω'
    have hs : Measurable fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
      measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
    have hm : AEMeasurable (fun p : Triple d => (shellDist p.2.1)⁻¹) ((S.canon ξ).law ω') :=
      (aemeasurable_shellDist (by omega) (measurable_fst.comp measurable_snd) ((canon_regular hd hξ hq S ω').mono fun p hp => hp.1)).inv
    rw [hlaw] at h1 h2 hm
    rw [lintegral_map' hm hs.aemeasurable] at h2
    exact ⟨ae_of_ae_map hs.aemeasurable h1, h2⟩

end NonposCharge.Proofs.S10Can
