import LBMHigherDim.LBM.Bridge.Mid

/-!
# Theorem 5.15 (D3): continuity in the endpoints of the law of the bridge clock (blueprint L2, §Brownian bridges)

`tendsto_integral_lipschitz`: for a bounded Lipschitz `f` on `C([0,t], ℝ)`, `(x,y) ↦ E_{x,y,t}[f(F|_{[0,t]})]` is continuous:
an `ε/4`-argument with the stopped clock `E_η F = F(· ∧ (t−η))` — the tail (step (i), `lintegral_tail_le` with Lemma L2.15
and a uniform bound on `bridgeConst` near `(x₀,y₀)`) and step (ii) (`tendsto_integral_stretch`). This replaces
[Billingsley, Thm 3.2]: the portmanteau step is Mathlib's `tendsto_iff_forall_lipschitz_integral_tendsto`, applied to the
laws `clockLaw ν t (x,y) = P_{x,y,t} ∘ (clockVer ν t)⁻¹` (`bridge_D3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem toReal_lt_of_lt_ofReal' {a : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) (h : a < ENNReal.ofReal b) : a.toReal < b := by
  have ha : a ≠ ⊤ := ne_top_of_lt h
  rw [← ENNReal.toReal_ofReal hb]
  exact (ENNReal.toReal_lt_toReal ha ENNReal.ofReal_ne_top).mpr h

section Cont

variable [IsLocallyFiniteMeasure ν]

theorem integrable_comp_clockVer {T : ℝ≥0} {f : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a b, dist (f a) (f b) ≤ C) (μ : Measure (BrownianPath d)) [IsFiniteMeasure μ]
    (g : BrownianPath d → C(Icc (0 : ℝ≥0) T, ℝ)) (hg : Measurable g) : Integrable (fun b => f (g b)) μ := by
  refine Integrable.of_bound (hf.measurable.comp hg).aestronglyMeasurable (|f 0| + C) (ae_of_all _ fun b => ?_)
  have := hC (g b) 0
  rw [Real.dist_eq] at this
  rw [Real.norm_eq_abs]
  have h2 := abs_sub_abs_le_abs_sub (f (g b)) (f 0)
  linarith

theorem continuous_heat_swap (u : ℝ) : Continuous fun p : Euc d × Euc d => heat u p.2 p.1 := by
  unfold heat Copy.heatK; fun_prop

theorem eventually_ofReal_div_heat_le {t : ℝ≥0} (ht : 0 < t) (c : ℝ) (p₀ : Euc d × Euc d) :
    ∃ K₀ : ℝ, ∀ᶠ p in 𝓝 p₀, ENNReal.ofReal (c / heat t p.2 p.1) ≤ ENNReal.ofReal K₀ := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hgc : Continuous fun p : Euc d × Euc d => c / heat t p.2 p.1 :=
    Continuous.div continuous_const (continuous_heat_swap _) fun p => (heat_pos htR p.2 p.1).ne'
  refine ⟨c / heat t p₀.2 p₀.1 + 1, ?_⟩
  filter_upwards [(hgc.tendsto p₀).eventually (gt_mem_nhds (lt_add_one (c / heat t p₀.2 p₀.1)))] with p hp
  exact ENNReal.ofReal_le_ofReal hp.le

theorem eventually_bridgeConst_le {t : ℝ≥0} (ht : 0 < t) (p₀ : Euc d × Euc d) :
    ∃ K₀ : ℝ, ∀ᶠ p in 𝓝 p₀, bridgeConst (t / 2) t p.2 p.1 ≤ ENNReal.ofReal K₀ :=
  eventually_ofReal_div_heat_le ht _ p₀

theorem eventually_mem_closedBall (p₀ : Euc d × Euc d) :
    ∀ᶠ p in 𝓝 p₀, p.2 ∈ closedBall (0 : Euc d) (‖p₀.2‖ + 1) := by
  filter_upwards [((continuous_norm.comp continuous_snd).tendsto p₀).eventually
    (gt_mem_nhds (lt_add_one ‖p₀.2‖))] with p hp
  rw [mem_closedBall, dist_zero_right]; exact hp.le

/-- Lemma L2.15 gives a small time `η ∈ (0, t/2)` with `A · sup_{|y| ≤ R} E_y[F_η ∧ 1] < ε`. -/
theorem exists_small_eta (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ η < t / 2 ∧ A * ⨆ x ∈ closedBall (0 : Euc d) R, ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm x) < ε := by
  have hL15 := ENNReal.Tendsto.const_mul (tendsto_iSup_lintegral_min_pcafClock hd hν.1 R) (Or.inr hA)
  rw [mul_zero] at hL15
  have hev := hL15.eventually (gt_mem_nhds hε)
  have hht : (0 : ℝ≥0) < t / 2 := half_pos ht
  have h0 : ∀ᶠ η in 𝓝[>] (0 : ℝ≥0), 0 < η := self_mem_nhdsWithin
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ≥0), η < t / 2 := nhdsWithin_le_nhds (Iio_mem_nhds hht)
  obtain ⟨η, hηA, hη0, hηt2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (h0.and h2)).exists
  exact ⟨η, hη0, hηt2, hηA⟩

/-- The tail step at one endpoint pair. -/
theorem abs_integral_tail_lt (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t η : ℝ≥0} (hη0 : 0 < η) (hηt2 : η < t / 2)
    {f : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} {C : ℝ} (hC : ∀ a b, dist (f a) (f b) ≤ C) {L : ℝ≥0} (hL : LipschitzWith L f)
    {K₀ R ε : ℝ} (hε : 0 < ε)
    (hη : ENNReal.ofReal ((L : ℝ) + C) * ENNReal.ofReal K₀ *
      ⨆ x ∈ closedBall (0 : Euc d) R, ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm x) < ENNReal.ofReal ε)
    {p : Euc d × Euc d} (hpK : bridgeConst (t / 2) t p.2 p.1 ≤ ENNReal.ofReal K₀)
    (hpR : p.2 ∈ closedBall (0 : Euc d) R) :
    |(∫ b, f (clockVer ν t b) ∂(bridge p.1 p.2 t)) -
      ∫ b, f (stretch t (t - η) (clockVer ν (t - η) b)) ∂(bridge p.1 p.2 t)| < ε := by
  have ht : 0 < t := lt_of_lt_of_le (hη0.trans hηt2) (nnreal_half_le t)
  have hηt : η < t := hηt2.trans (half_lt_self ht)
  have hfc : Continuous f := hL.continuous
  rw [← integral_sub (integrable_comp_clockVer hfc hC _ _ (measurable_clockVer t))
    (integrable_comp_clockVer hfc hC (bridge p.1 p.2 t) (fun b => stretch t (t - η) (clockVer ν (t - η) b))
      ((continuous_stretch t (t - η)).measurable.comp (measurable_clockVer _)))]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans_lt (toReal_lt_of_lt_ofReal' hε.le ?_)
  have h1 := lintegral_tail_le hd hν hη0 hηt hL hC p.1 p.2
  have h2 : bridgeConst η t p.2 p.1 ≤ ENNReal.ofReal K₀ :=
    (bridgeConst_mono hηt2.le (half_lt_self ht) _ _).trans hpK
  have h3 : ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm p.2) ≤
      ⨆ x ∈ closedBall (0 : Euc d) R, ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm x) :=
    le_iSup₂_of_le (f := fun x (_ : x ∈ closedBall (0 : Euc d) R) => ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm x))
      p.2 hpR le_rfl
  simp only [Real.norm_eq_abs]
  exact (h1.trans (mul_le_mul' (mul_le_mul' le_rfl h2) h3)).trans_lt hη

/-- **(D3) for bounded Lipschitz test functions.** -/
theorem tendsto_integral_lipschitz (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t)
    {f : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} {C : ℝ} (hC : ∀ a b, dist (f a) (f b) ≤ C) {L : ℝ≥0} (hL : LipschitzWith L f)
    (p₀ : Euc d × Euc d) :
    Tendsto (fun p : Euc d × Euc d => ∫ b, f (clockVer ν t b) ∂(bridge p.1 p.2 t)) (𝓝 p₀)
      (𝓝 (∫ b, f (clockVer ν t b) ∂(bridge p₀.1 p₀.2 t))) := by
  obtain ⟨K₀, hK⟩ := eventually_bridgeConst_le ht p₀
  have hball := eventually_mem_closedBall p₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨η, hη0, hηt2, hηA⟩ := exists_small_eta (ν := ν) hd hν ht
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (‖p₀.2‖ + 1) (ENNReal.ofReal_pos.mpr hε4)
    (A := ENNReal.ofReal ((L : ℝ) + C) * ENNReal.ofReal K₀)
  have hηt : η < t := hηt2.trans (half_lt_self ht)
  have hr0 : 0 < t - η := tsub_pos_of_lt hηt
  have hrt : t - η < t := tsub_lt_self ht hη0
  have hmid := (tendsto_integral_stretch hd hν hr0 hrt
    (BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ C hC) p₀).eventually (Metric.ball_mem_nhds _ hε4)
  have t2 := abs_integral_tail_lt hd hν hη0 hηt2 hC hL hε4 hηA hK.self_of_nhds hball.self_of_nhds
  filter_upwards [hK, hball, hmid] with p hpK hpR hpm
  have t1 := abs_integral_tail_lt hd hν hη0 hηt2 hC hL hε4 hηA hpK hpR
  rw [Real.dist_eq] at hpm
  change |(∫ b, f (stretch t (t - η) (clockVer ν (t - η) b)) ∂(bridge p.1 p.2 t)) -
    ∫ b, f (stretch t (t - η) (clockVer ν (t - η) b)) ∂(bridge p₀.1 p₀.2 t)| < ε / 4 at hpm
  rw [Real.dist_eq]
  have := abs_sub_lt_iff.mp t1
  have := abs_sub_lt_iff.mp t2
  have := abs_sub_lt_iff.mp hpm
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- The law of the clock path on `[0,t]` under `P_{x,y,t}` (measurable version `clockVer`). -/
noncomputable def clockLaw (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (t : ℝ≥0) (p : Euc d × Euc d) :
    ProbabilityMeasure C(Icc (0 : ℝ≥0) t, ℝ) :=
  ⟨(bridge p.1 p.2 t).map (clockVer ν t), inferInstance⟩

theorem integral_clockLaw {t : ℝ≥0} {f : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} (hf : Continuous f) (p : Euc d × Euc d) :
    ∫ a, f a ∂(clockLaw ν t p : Measure C(Icc (0 : ℝ≥0) t, ℝ)) = ∫ b, f (clockVer ν t b) ∂(bridge p.1 p.2 t) :=
  integral_map (measurable_clockVer t).aemeasurable hf.aestronglyMeasurable

/-- The laws of the bridge clock converge weakly as the endpoints converge. -/
theorem tendsto_clockLaw (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) (p₀ : Euc d × Euc d) :
    Tendsto (clockLaw ν t) (𝓝 p₀) (𝓝 (clockLaw ν t p₀)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  simp_rw [integral_clockLaw hL.continuous]
  exact tendsto_integral_lipschitz hd hν ht hC hL p₀

end Cont

/-- **Theorem 5.15 (D3)** (blueprint L2): for bounded continuous `Ψ` on `C([0,t], ℝ)`,
`(x,y) ↦ E_{x,y,t}[Ψ(F|_{[0,t]})]` is continuous (convention `clockOn`: `0` off continuity, a `P_{x,y,t}`-null event). -/
theorem bridge_D3 (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t)
    (Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) t, ℝ) ℝ) :
    Continuous fun xy : Euc d × Euc d => ∫ b, Ψ (clockOn ν t b) ∂(bridge xy.1 xy.2 t) := by
  haveI := hν.1.1
  have e : (fun xy : Euc d × Euc d => ∫ b, Ψ (clockOn ν t b) ∂(bridge xy.1 xy.2 t)) =
      fun xy => ∫ a, Ψ a ∂(clockLaw ν t xy : Measure C(Icc (0 : ℝ≥0) t, ℝ)) := by
    funext xy
    rw [integral_clockLaw Ψ.continuous]
    refine integral_congr_ae ((ae_bridge_cauchyOn hd hν ht xy.1 xy.2).mono fun b hb => ?_)
    simp only [clockOn_eq_clockVer hb]
  rw [e, continuous_iff_continuousAt]
  intro p₀
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_clockLaw hd hν ht p₀)) Ψ

end LBMHigherDim.BridgeClock
