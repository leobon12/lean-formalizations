import AllChargeCovariance.DenPair
import AllChargeCovariance.DenTail
import AllChargeCovariance.DenCert
import AllChargeCovariance.DenRare
import AllChargeCovariance.CerFinal
import AllChargeCovariance.LowFinal

/-!
# A deep label is far only with small probability

`far_seq`: along every sequence of labels `(centerAt j_k x_k, j_k)`, `x_k ∈ cbox 0 2`, `j_k → ∞`, the probability that the label is far for `(M, D̄)` tends to `0`. `gridRare`: the text `GridRare K ξ X R₀`, `64 d ≤ R₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den
open AllChargeCovariance.Clo AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

theorem exists_unit_bump (d : ℕ) : ∃ (ρ₀ : Test d) (A : ℝ), IsBumpAt A 1 0 ρ₀ := by
  obtain ⟨ρ₀, A₀, hA₀, hρ1, hρ0, hρs, hρh, -⟩ := exists_bump d
  refine ⟨ρ₀, max A₀ 1, fun y hy => ?_, fun y => ?_, ?_, hρ1⟩
  · rw [sub_zero, mul_one]; exact (hρs y hy).trans (le_max_right _ _)
  · rw [one_pow, inv_one, mul_one, abs_of_nonneg (hρ0 y)]; exact (hρh y).trans (le_max_left _ _)
  · rw [show (fun y => |ρ₀ y|) = ρ₀ from funext fun y => abs_of_nonneg (hρ0 y), hρ1]; exact le_max_right _ _

theorem lift_tendsto {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : ℕ → Measure Ω'} {π : Ω' → Ω} (h : ∀ k, MeasurePreserving π (Q k) P) {A : ℕ → Set Ω}
    (hA : Tendsto (fun k => P (A k)) atTop (𝓝 0)) : Tendsto (fun k => Q k (π ⁻¹' A k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le) fun k => le_of_mp (h k) _

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem far_seq (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hR₀ : 64 * (d : ℝ) ≤ R₀)
    (hL : Ske.LowerWindows K ξ X R₀) {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp0 : p ≠ 0) (hp : R₀ ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp0 P S.Hfine M) {x : ℕ → Space d} (hx : ∀ k, x k ∈ cbox (0 : Space d) 2) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Tendsto (fun k => P (Few.farEvent K ξ X S M ε A (centerAt (j k) (x k)) (j k))) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hp64 := hR₀.trans hp
  have hηA := Ske.isAdmissible_Hfine hd S
  have hMr := Ske.ae_regular hd T hηA hp0 hp64 hM
  have hBr := ae_bar_regular hd hξ hX S
  obtain ⟨L, hcert⟩ := cert_seen hE hL
  obtain ⟨ρ₀, A₀, hbρ⟩ := exists_unit_bump d
  have hρ := hbρ.integral
  set z : ℕ → Space d := fun k => centerAt (j k) (x k) with hzdef
  have hz : ∀ k, z k ∈ cbox (0 : Space d) 3 := fun k => by
    have := Ske.center_box (hx k) (j k); rwa [show (2 : ℝ) + 1 = 3 by norm_num] at this
  obtain ⟨hp', N, u, Q, c, hQ, hπ, hG, R, hid⟩ := exists_reps hd T S hp0 hp64 hM hz hj
  have hXf : Measurable fun T : Distribution d => (X T).toExtMetric.fam := measurable_pi_iff.2 fun F => (measurable_fam_lsc F).comp hX.measurable
  have hh := isField_h hd S
  have hzfF := fun k => isField_zf hh (charge K ξ) (z k) (j k)
  have hm1 : ∀ k, Measurable fun ω : Ω × Distribution d => nz ρ₀ (zf (charge K ξ) (S.h ω.1) (z k) (j k)) := fun k => ((measurable_nz ρ₀).comp (hzfF k).measurable).comp measurable_fst
  have hm2 : Measurable fun ω : Ω × Distribution d => nz ρ₀ ω.2 := (measurable_nz ρ₀).comp measurable_snd
  have hm0 : Measurable fun ω => nz ρ₀ (S.h ω) := (measurable_nz ρ₀).comp hh.measurable
  have hl1 : ∀ k, (Q k).map (fun ω => nz ρ₀ (zf (charge K ξ) (S.h ω.1) (z k) (j k))) = P.map fun ω => nz ρ₀ (S.h ω) := fun k => by
    have e1 := Measure.map_map (μ := Q k) ((measurable_nz ρ₀).comp (hzfF k).measurable) measurable_fst
    rw [(hπ k).map_eq] at e1
    exact e1.symm.trans (map_nz hρ (hzfF k) hh)
  have hl2 : ∀ k, (Q k).map (fun ω => nz ρ₀ ω.2) = P.map fun ω => nz ρ₀ (S.h ω) := fun k => map_nz hρ (hG k) hh
  have : IsProbabilityMeasure (P.map fun ω => nz ρ₀ (S.h ω)) := (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).2 inferInstance
  have hreg : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {g : Ω' → Distribution d}, IsWholeSpaceField (E := Space d) g P' →
      ∀ᵐ ω ∂P', IsLocallyRegular (X (nz ρ₀ (g ω))).toExtMetric := fun hg => (Ske.ae_weylMet_adm hd hξ hX _ (isLGF_nz (ρ₀ := ρ₀) hg)).mono fun _ h => h.1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε₀ hε₀
  have h4 : 0 < ε₀ / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε₀.ne').ne'
  obtain ⟨m, hmt⟩ := unit_tight S hbρ hz hj (Glo12.measurable_G S) h4
  obtain ⟨J₀, hJ₀⟩ := hcert S hp0 hp M hM (Ske.ae_off hd T hηA hp0 hp64 hM) _ h4
  let b : ℕ → Ω → ℝ := fun k ω => bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)
  let κ := Cer.kapX K ξ
  let B : ℕ → Set Ω := fun k => {ω | |lev (S.levels ω) (z k) (j k) (b k ω) 0 0| ≤ m ∧ (∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
      (Set.ncard {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ ¬ LabelCertified ξ (charge K ξ) κ κ (lev (S.levels ω) (z k) (j k) (b k ω)) (zm ξ κ (b k ω) (M ω) (z k) (j k))
        (zm ξ κ (b k ω) (S.barMet X ω) (z k) (j k)) L ⊤ (centerAt l x) l} : ℝ) ≤ 1 / 4 * J) ∧
    IsFar ε A (labelMet ξ κ (lev (S.levels ω) (z k) (j k) (b k ω)) (zm ξ κ (b k ω) (M ω) (z k) (j k)) 0 0)
      (labelMet ξ κ (lev (S.levels ω) (z k) (j k) (b k ω)) (zm ξ κ (b k ω) (S.barMet X ω) (z k) (j k)) 0 0)}
  have key : Tendsto (fun k => Q k (Prod.fst ⁻¹' B k)) atTop (𝓝 0) :=
    far_rare' (P := Q) (ρ := P) (D₀ := fun ω => (X (nz ρ₀ (S.h ω))).toExtMetric) hd hξ (charge K ξ) L J₀ 0 (m := m) hA hε (hXf.comp hm0) (hreg hh)
      (E := fun k ω => zm ξ κ (b k ω.1) (S.barMet X ω.1) (z k) (j k)) (E' := fun k ω => (X (nz ρ₀ (zf (charge K ξ) (S.h ω.1) (z k) (j k)))).toExtMetric)
      (T := fun _ ω => (X (nz ρ₀ ω.2)).toExtMetric) (M := fun k ω => zm ξ κ (b k ω.1) (M ω.1) (z k) (j k))
      (fun k => (hπ k).quasiMeasurePreserving.ae (hBr.mono fun _ h => zm_regular h _ _))
      (fun k => (hπ k).quasiMeasurePreserving.ae (hreg (hzfF k)))
      (fun k => by have := hQ k; exact hreg (hG k))
      (fun k => (hπ k).quasiMeasurePreserving.ae (hMr.mono fun _ h => zm_regular h _ _))
      (fun k => (hXf.comp (hm1 k)).aemeasurable)
      (fun k => by
        have e1 := congrArg (Measure.map fun T : Distribution d => (X T).toExtMetric.fam) (hl1 k)
        rwa [Measure.map_map hXf (hm1 k), Measure.map_map hXf hm0] at e1)
      (fun U hU => close_of_pairings hX.measurable (P := Q) (g := fun _ ω => nz ρ₀ ω.2) (g' := fun k ω => nz ρ₀ (zf (charge K ξ) (S.h ω.1) (z k) (j k))) (fun _ => hm2) hm1 hl2 hl1
        (fun f e he => nz_close R hd0 hρ f he) hU)
      (chartTo_psi hd0 hp' R.pole)
      (fun F θ hθ => low_chart hd hξ hX S hMr hz hj hQ hπ hG R hid hρ F hθ)
      (fun F θ hθ => lift_tendsto hπ (bar_close hd hξ hX S hz hj hρ F hθ))
      (κ := κ) (f := fun k ω => lev (S.levels ω.1) (z k) (j k) (b k ω.1))
      (fun k ω l => ((S.continuous_H (Nat.cast_nonneg (j k + l)) ω.1).comp (by fun_prop)).sub continuous_const)
  filter_upwards [hmt, ENNReal.tendsto_nhds_zero.1 key _ (ENNReal.half_pos hε₀.ne')] with k g1 g2
  have hQk := hQ k
  have g3 := (le_prod (hπ k).map_eq (B k)).trans g2
  have g4 := hJ₀ (x k) (j k) (b k)
  refine (measure_mono (t := B k ∪ ({ω | ¬ |lev (S.levels ω) (z k) (j k) (b k ω) 0 0| ≤ m} ∪ {ω | ¬ ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
      (Set.ncard {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ ¬ LabelCertified ξ (charge K ξ) κ κ (lev (S.levels ω) (z k) (j k) (b k ω)) (zm ξ κ (b k ω) (M ω) (z k) (j k))
        (zm ξ κ (b k ω) (S.barMet X ω) (z k) (j k)) L ⊤ (centerAt l x) l} : ℝ) ≤ 1 / 4 * J}) ) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add g3 ((measure_union_le _ _).trans ((add_le_add g1 g4).trans (ENNReal.add_halves _).le))).trans (ENNReal.add_halves _).le))
  by_contra hno
  rw [mem_union, mem_union, not_or, not_or] at hno
  obtain ⟨n1, n2, n3⟩ := hno
  refine n1 ⟨not_not.1 n2, not_not.1 n3, ?_⟩
  rw [labelMet_comp (kap_add K ξ), labelMet_comp (kap_add K ξ), smul_zero, add_zero, add_zero]
  exact hω

/-- **A deep label is rarely far**, with the theory of the pulled-back metric and the certificates as arguments. -/
theorem gridRare_of (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hR₀ : 64 * (d : ℝ) ≤ R₀)
    (hL : Ske.LowerWindows K ξ X R₀) : GridRare K ξ X R₀ := by
  classical
  refine gridRare_of_seq fun ε A hε hA {Ω _ P} S {p} hp0 hp M hM x j hj => ?_
  have := S.isProbabilityMeasure
  let x' : ℕ → Space d := fun k => if x k ∈ cbox (0 : Space d) 2 then x k else 0
  have hx' : ∀ k, x' k ∈ cbox (0 : Space d) 2 := fun k => by
    by_cases h : x k ∈ cbox (0 : Space d) 2
    · simp only [x', ite_eq_left h]; exact h
    · simp only [x', ite_eq_right h]; intro i; simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (far_seq hd hξ hX T hE hR₀ hL hε hA S hp0 hp hM hx' hj) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hj.eventually_ge_atTop 8] with k hk
  by_cases h : x k ∈ cbox (0 : Space d) 2
  · simp only [x', ite_eq_left h]; exact le_rfl
  · refine (le_of_eq (measure_mono_null_ae ?_ (measure_empty (μ := P)))).trans zero_le
    filter_upwards [Ske.ae_off hd T (Ske.isAdmissible_Hfine hd S) hp0 (hR₀.trans hp) hM] with ω ho hω
    exact Ske.not_isFar_off ho h hk ε A hω

/-- **A deep label is rarely far**, for every strong metric and `R₀ ≥ 4096 d`. -/
theorem gridRare (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) {R₀ : ℝ} (hR₀ : 4096 * (d : ℝ) ≤ R₀) : GridRare K ξ X R₀ :=
  gridRare_of hd hξ hX.strong (Pul.pullTheory hd K hξ hX) (Cer.targetE hd K hξ hX) (le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg d)) hR₀) (Low.lowerWindows hd hξ hX hR₀)

end AllChargeCovariance.Den
