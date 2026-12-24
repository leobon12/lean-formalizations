import AllChargeCovariance.DenSeq

/-!
# The comparisons along a sequence of labels

`low_chart`: seen from the label, `M` dominates the metric of the normalized representing field, up to a factor `θ`, with probability tending to `1`. `bar_close`: `D̄` seen from the label is close to the metric of the
normalized field `h(z + 2^{-j}·)`, in both directions.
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

theorem exists_delta {ξ : ℝ} {θ : ℝ≥0∞} (hθ : 1 < θ) : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (Real.exp (ξ * (3 * δ))) ≤ θ := by
  have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (ξ * (3 * δ)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun δ : ℝ => ENNReal.ofReal (Real.exp (ξ * (3 * δ))) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  obtain ⟨δ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hθ)).and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2.le⟩

theorem le_of_mp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {π : Ω' → Ω} (h : MeasurePreserving π Q P) (A : Set Ω) : Q (π ⁻¹' A) ≤ P A :=
  (Measure.le_map_apply h.measurable.aemeasurable A).trans_eq (by rw [h.map_eq])

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem low_chart (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P) {p : Space d} {M : Ω → ExtMetric (Space d)} (hMr : ∀ᵐ ω ∂P, IsLocallyRegular (M ω))
    {W : ℕ → Set (Space d)} {z : ℕ → Space d} (hz : ∀ k, z k ∈ cbox (0 : Space d) 3) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {hp' : ∀ k, pl p (z k) (j k) ≠ 0} {N : ℕ → Opens (Space d)}
    {u : ℕ → C(Space d, ℝ)} {Q : ℕ → Measure (Ω × Distribution d)} {c : ℕ → Ω × Distribution d → ℝ} (hQ : ∀ k, IsProbabilityMeasure (Q k)) (hπ : ∀ k, MeasurePreserving Prod.fst (Q k) P)
    (hG : ∀ k, IsWholeSpaceField (E := Space d) Prod.snd (Q k)) (R : Reps (charge K ξ) hp' N u (fun _ => P) (fun k ω => zf (charge K ξ) (S.h ω) (z k) (j k)) Q c)
    (hid : ∀ k, ∀ᵐ ω ∂Q k, affMet 1 (twoPow (-(j k : ℝ))) (z k) (weylMet (M ω.1) fun x => Real.exp (ξ * S.G ω.1 x)) =
      Pul.pull (Cha.psi (pl p (z k) (j k))) (W k) (X (ω.2 + Distribution.ofFun ⊤ (fun y => c k ω + charge K ξ * u k y) volume ⊤)).toExtMetric)
    {ρ₀ : Test d} (hρ : ∫ x, ρ₀ x = 1) (F : Polycube d) {θ : ℝ≥0∞} (hθ : 1 < θ) :
    Tendsto (fun k => Q k {ω | ¬ ∀ x ∈ (F : Set (Space d)), ∀ y ∈ (F : Set (Space d)),
      intDist (X (nz ρ₀ ω.2)).toExtMetric (Cha.psi (pl p (z k) (j k)) '' F) (Cha.psi (pl p (z k) (j k)) x) (Cha.psi (pl p (z k) (j k)) y) ≤
        θ * intDist (zm ξ (Cer.kapX K ξ) (bb ρ₀ (S.h ω.1) (S.G ω.1) (z k) (j k)) (M ω.1) (z k) (j k)) F x y}) atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  obtain ⟨δ, hδ, hδθ⟩ := exists_delta (ξ := ξ) hθ
  obtain ⟨m, hm⟩ := (isCompact_polycube F).isBounded.subset_ball (0 : Space d)
  have hr : Tendsto (fun k => (2 : ℝ) ^ (-(j k : ℝ))) atTop (𝓝 0) := by
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp hj).congr fun k => ?_
    rw [Function.comp_apply, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h1 := pairing_close R hd0 ρ₀ hδ
  have h2 := osc_small (P := P) (Glo12.measurable_G S) hz hr (isCompact_polycube F) hδ
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(chartTo_psi hd0 hp' R.pole).image_sub (isCompact_polycube F) Metric.isOpen_ball hm, R.u_small hd0 (isCompact_closedBall (0 : Space d) m) hδ] with k g1 g2
  have hQk := hQ k
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl (le_of_mp (hπ k) _)))
  filter_upwards [hid k, (hπ k).quasiMeasurePreserving.ae hMr, Ske.ae_weylMet_adm hd hξ hX (Q k) (isLGF_nz (ρ₀ := ρ₀) (hG k))] with ω e1 e2 e3 hω
  by_contra hno
  simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le, not_not] at hno
  obtain ⟨n1, n2⟩ := hno
  refine hω fun x hx y hy => ?_
  set b := bb ρ₀ (S.h ω.1) (S.G ω.1) (z k) (j k) with hbdef
  set h₀ := hb (charge K ξ) (b + S.G ω.1 (z k)) (j k) with hh₀
  have hzf : zf (charge K ξ) (S.h ω.1) (z k) (j k) ρ₀ = h₀ := zf_pair hρ _ _ _ _ _
  rw [hρ, mul_one, hzf] at n1
  let v : C(Space d, ℝ) := ContinuousMap.const _ (ω.2 ρ₀ + c k ω) + charge K ξ • u k
  have hg : (ω.2 + Distribution.ofFun ⊤ (fun y => c k ω + charge K ξ * u k y) volume ⊤ : Distribution d) = addFun (nz ρ₀ ω.2) v := by
    rw [addFun_nz]
    have e6 : (fun y => c k ω + charge K ξ * u k y) = ⇑(ContinuousMap.const (Space d) (-(ω.2 ρ₀)) + v) := funext fun y => by
      change _ = -(ω.2 ρ₀) + (ω.2 ρ₀ + c k ω + charge K ξ * u k y); ring
    rw [e6]; rfl
  rw [hg, e3.2 v] at e1
  have hv : ∀ y ∈ Cha.psi (pl p (z k) (j k)) '' (F : Set (Space d)), |v y - h₀| ≤ 2 * δ := fun y hy => by
    have k1 := g2 y (Metric.ball_subset_closedBall (g1 hy))
    have e : v y - h₀ = (ω.2 ρ₀ + c k ω - h₀) + charge K ξ * u k y := by
      change (ω.2 ρ₀ + c k ω + charge K ξ * u k y) - h₀ = _; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have q1 := pull_label hξ e3.1 (W := W k) hv x y
  rw [← e1, ← zm_eq_smul] at q1
  have q2 := (zm_tilt_le hξ (Cer.kapX K ξ) b e2 (S.G ω.1) (z k) (j k) n2 x y).1
  refine q1.trans ((mul_le_mul' le_rfl q2).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show ξ * (2 * δ) + ξ * δ = ξ * (3 * δ) by ring]
  exact mul_le_mul' hδθ le_rfl

theorem ae_bar_regular (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P) : ∀ᵐ ω ∂P, IsLocallyRegular (S.barMet X ω) := by
  have := S.isProbabilityMeasure
  exact (Ske.ae_weylMet_adm hd hξ hX P (isLGFPlusCont_Hfine hd S)).mono fun _ h => h.1

theorem bar_close (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P) {z : ℕ → Space d} {ϱ : ℝ} (hz : ∀ k, z k ∈ cbox (0 : Space d) ϱ) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ρ₀ : Test d} (hρ : ∫ x, ρ₀ x = 1) (F : Polycube d) {θ : ℝ≥0∞} (hθ : 1 < θ) :
    Tendsto (fun k => P {ω | ¬ ∀ x ∈ (F : Set (Space d)), ∀ y ∈ (F : Set (Space d)),
      intDist (X (nz ρ₀ (zf (charge K ξ) (S.h ω) (z k) (j k)))).toExtMetric F x y ≤ θ * intDist (zm ξ (Cer.kapX K ξ) (bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)) (S.barMet X ω) (z k) (j k)) F x y ∧
      intDist (zm ξ (Cer.kapX K ξ) (bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)) (S.barMet X ω) (z k) (j k)) F x y ≤ θ * intDist (X (nz ρ₀ (zf (charge K ξ) (S.h ω) (z k) (j k)))).toExtMetric F x y})
      atTop (𝓝 0) := by
  have := S.isProbabilityMeasure
  obtain ⟨δ, hδ, hδθ⟩ := exists_delta (ξ := ξ) hθ
  have hr : Tendsto (fun k => (2 : ℝ) ^ (-(j k : ℝ))) atTop (𝓝 0) := by
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp hj).congr fun k => ?_
    rw [Function.comp_apply, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h2 := osc_small (P := P) (Glo12.measurable_G S) hz hr (isCompact_polycube F) hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun k => measure_mono_ae ?_
  filter_upwards [bar_label hd hξ hX S hρ (z k) (j k), ae_bar_regular hd hξ hX S] with ω e1 e2 hω n2
  refine hω fun x _ y _ => ?_
  have hθ' : ENNReal.ofReal (Real.exp (ξ * δ)) ≤ θ :=
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hξ.le))).trans hδθ
  have q := zm_tilt_le hξ (Cer.kapX K ξ) (bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)) e2 (S.G ω) (z k) (j k) n2 x y
  rw [← e1] at q
  exact ⟨q.1.trans (mul_le_mul' hθ' le_rfl), q.2.trans (mul_le_mul' hθ' le_rfl)⟩

end AllChargeCovariance.Den
