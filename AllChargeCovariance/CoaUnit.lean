import AllChargeCovariance.CoaNorm

/-!
# The escape tail of the pulled-back metric at unit scale

`unitTail : UnitTail K ξ X (4096 d)` from `Cer.InverseTail` and `Pul.PullTheory`. On the extension of `Ω` of `PullTheory.exists_rep_whole` the metric of `h = H_{0,∞} + G`, pulled back by the chart, is `X(g')` with
`g' = nz ρ₀ G₀ + ⟨h, χ⟩ + q u`, where `χ` is the transported bump and `|u| ≤ 1` near the window. So the bound for the coarse average controls the only random constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

theorem closedBall_subset_cbox : Metric.closedBall (0 : Space d) 1 ⊆ cbox (0 : Space d) 5 := fun y hy =>
  Cha.mem_cbox_of_norm (by rw [Metric.mem_closedBall, dist_eq_norm] at hy; linarith)

/-- The deterministic step: the pulled-back metric of a field `T + f`, where `X(T + f)` is the Weyl change of `X(T)`. -/
theorem pull_lower (hd : 0 < d) {p : Space d} (hp : 4096 * (d : ℝ) ≤ ‖p‖) {W : Set (Space d)} (hW : W ⊆ Cha.away p) {Y D : ExtMetric (Space d)} (hY : IsLocallyRegular Y) {ξ m : ℝ} (hξ : 0 < ξ)
    (f : C(Space d, ℝ)) (hD : D = weylMet Y fun x => Real.exp (ξ * f x)) (hf : ∀ z ∈ cbox (0 : Space d) 5, m ≤ f z) {c : ℝ≥0∞}
    (hc : ∀ x ∈ cbox (0 : Space d) 4, ∀ y, y ∉ obox x (1 / 8) → c ≤ Y (x, y)) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 3) (hy : y ∉ obox x (1 / 4)) :
    ENNReal.ofReal (Real.exp (ξ * m)) * c ≤ Pul.pull (Cha.psi p) W D (x, y) := by
  have hne : x ≠ y := fun h => hy (by rw [← h]; intro i; simp)
  rw [Pul.pull_apply, Pul.pullFun, ite_eq_right hne]
  split_ifs with h
  · refine le_trans ?_ (Plane.le_intDist_self _ _ _ _)
    obtain ⟨h1, h2⟩ := chart_escape hd hp hx (hW h.2.2) hy
    rw [hD]
    refine weylMet_exit hY (by fun_prop) (fun _ => Real.exp_pos _) (by norm_num) (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hf z fun i => ?_) hξ.le)) (hc _ h1) h2
    have h3 : |z i - Cha.psi p x i| ≤ 1 / 8 := hz i
    have := abs_sub_le (z i) (Cha.psi p x i) ((0 : Space d) i); have := h1 i; linarith
  · exact le_top

/-- Removing a continuous function. -/
theorem weyl_remove {M : ExtMetric (Space d)} (hM : IsLocallyRegular M) {ξ s : ℝ} (hξ : 0 < ξ) (G : C(Space d, ℝ)) {c : ℝ≥0∞} {x y : Space d}
    (hG : ∀ z ∈ cbox x (1 / 4), G z ≤ s) (hc : ∀ y, y ∉ obox x (1 / 4) → c ≤ weylMet M (fun x => Real.exp (ξ * G x)) (x, y)) (hy : y ∉ obox x (1 / 4)) :
    ENNReal.ofReal (Real.exp (-(ξ * s))) * c ≤ M (x, y) := by
  have e := S10Loc.weyl_ew_neg hM (ξ • G)
  have hr := weylMet_isLocallyRegular hM (S10Loc.ew_cont (ξ • G)) (S10Loc.ew_pos (ξ • G))
  have key := weylMet_exit hr (S10Loc.ew_cont (-(ξ • G))) (S10Loc.ew_pos (-(ξ • G))) (x := x) (ϱ := 1 / 4) (m := Real.exp (-(ξ * s))) (by norm_num)
    (fun z hz => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hG z hz) hξ.le))) hc hy
  rwa [e] at key

variable [NeZero d] {K : NoiseKernel d}

/-- **The escape tail of the pulled-back metric at unit scale.** -/
theorem unitTail (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongMetric ξ (setCharge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X)
    (E0 : Cer.InverseTail K X) : UnitTail K ξ X (4096 * d) := by
  intro a ha
  have hd0 : 0 < d := by omega
  obtain ⟨ρ₀, A₀, hA₀, hρ1, hρ0, hρs, hρh, hρB⟩ := exists_bump d
  set A := 2 + (8 / 7 : ℝ) ^ d * A₀ with hAdef
  have h87 : (1 : ℝ) ≤ (8 / 7) ^ d := one_le_pow₀ (by norm_num)
  have hA2 : 2 ≤ A := by rw [hAdef]; linarith [mul_nonneg (zero_le_one.trans h87) hA₀]
  have hAA : A₀ ≤ A := by rw [hAdef]; nlinarith
  have hbρ : IsBumpAt A 1 0 ρ₀ := by
    refine ⟨fun y hy => ?_, fun y => ?_, ?_, hρ1⟩
    · rw [sub_zero, mul_one]; linarith [hρs y hy]
    · rw [one_pow, inv_one, mul_one, abs_of_nonneg (hρ0 y)]; exact (hρh y).trans hAA
    · rw [show (fun y => |ρ₀ y|) = ρ₀ from funext fun y => abs_of_nonneg (hρ0 y), hρ1]; linarith
  set q := charge K ξ with hq
  set σ : ℝ := 4 * ξ * (2 + A) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := esc_nz_tail hd hξ hX.strong E0 hbρ (a := 2 * a) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := fine_tail K (by linarith : 0 ≤ A) (a := a * σ) (by positivity)
  obtain ⟨C₃, hC₃, h₃⟩ := G_tail hd K (isCompact_cbox (0 : Space d) (A + 5)) (a := a * σ) (by positivity)
  set v₀ := 4 * ξ * |q| with hv₀
  refine ⟨C₁ + C₂ + C₃ + Real.exp (a * v₀), by positivity, fun {Ω _ P} S {p} hp0 hp W hWc hW8 hWU M hM v hv => ?_⟩
  have := S.isProbabilityMeasure
  rcases le_total v v₀ with hvv | hvv
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp (a * v₀) * Real.exp (-(a * v)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hvv ha])
    have h2 : 0 ≤ (C₁ + C₂ + C₃) * Real.exp (-(a * v)) := by positivity
    linarith [add_mul (C₁ + C₂ + C₃) (Real.exp (a * v₀)) (Real.exp (-(a * v)))]
  have hU := Cha.isPreconnected_away (by omega : 2 ≤ d) p
  set φ := Cha.chart hp0 with hφ
  have hηA : IsAdmissible (E := Space d) S.Hfine P := (ST.isAdmissible_iff_LGF _ _).2 (isLGFPlusCont_Hfine hd S)
  have hh : IsWholeSpaceField (E := Space d) S.h P := (ST.isWholeSpaceField_iff_LGF _ _).2 (S.isNormalizedLGF_h hd).1
  have hGm : Measurable S.G := S.measurable_Gp .sphere
  -- a version which is a Borel function of the field
  obtain ⟨Φ, hΦm, hΦr, hΦ⟩ := T.functional φ hU hWc hWU (ι := Unit) (fun _ => P) (fun _ => S.Hfine) fun _ => hηA
  have hMe := T.unique φ hU hWc hWU P _ hηA M _ hM (hΦ ())
  have hM'm : Measurable fun ω => Φ (restr (Cha.away p) (S.Hfine ω)) := hΦm.comp (ST.measurable_restr _ hηA.1)
  -- the extension
  have hMh := T.weyl φ hU hWc hWU P _ hηA S.G hGm M hM
  obtain ⟨N, u, hWN, hNU, hu, H⟩ := T.exists_rep_whole φ hU hWc hWU
  obtain ⟨Q, c, hQ, hdesc, hG₀, -, hrep⟩ := H P S.h hh
  have hπ := hdesc.1
  have himg : cbox (0 : Space d) 5 ⊆ Glu.img φ N := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := cbox5_subset hd0 hp hy
    exact Glu.mem_img φ hNU (hWN (hW8 hx))
  obtain ⟨ρ, hρ⟩ := hρB (Glu.img φ N) (closedBall_subset_cbox.trans himg)
  set χ := back φ (Glu.img_le φ N) ρ with hχ
  have hbχ : IsBumpAt A 1 0 χ := isBumpAt_push hd0 hA₀ hρ1 hρ0 hρs hρh hp0 hp (Glu.img_le φ N) hρ
  have hu1 : ∀ y ∈ cbox (0 : Space d) 5, |u y| ≤ 1 := fun y hy => by
    have hp' : 4096 * (d : ℝ) ≤ ‖-p‖ := by rwa [norm_neg]
    have hy8 : y ∈ cbox (0 : Space d) 8 := fun i => (hy i).trans (by norm_num)
    rw [hu y (himg hy), hφ, Cha.chart_symm_lam hd0 hp0 (cbox8_subset_away hd0 hp' hy8)]
    exact (near8 hd0 hp' hy8).2.2
  refine (esc_transfer hπ hM'm (fun ω => hΦr _) hMe (by norm_num) (by norm_num) _).trans ?_
  have hs0 : 0 ≤ v / σ := by positivity
  have k1 := h₁ S Prod.snd hG₀ (v / 2) (by positivity)
  have k2 := (Measure.le_map_apply hπ.measurable.aemeasurable _).trans ((congrArg (fun μ : Measure Ω => μ _) hπ.map_eq).trans_le (h₂ S χ hbχ _ hs0))
  have k3 := (Measure.le_map_apply hπ.measurable.aemeasurable _).trans ((congrArg (fun μ : Measure Ω => μ _) hπ.map_eq).trans_le (h₃ S (v / σ)))
  rw [show 2 * a * (v / 2) = a * v by ring] at k1
  rw [show a * σ * (v / σ) = a * v by field_simp] at k2 k3
  refine (prob_le_three ?_ (Real.exp_pos _).le hC₁.le hC₂.le hC₃.le k1 k2 k3).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (a * v₀)]) (Real.exp_pos _).le))
  have hnz := isLGF_nz (ρ₀ := ρ₀) hG₀
  filter_upwards [hMh N hWN hNU Q Prod.fst _ hrep, pairing_rep hrep hρ, hπ.quasiMeasurePreserving.ae (T.regular φ hU hWc hWU P _ hηA M hM),
    hX.strong.weyl Q _ hnz, axioms_locallyRegular hd hξ hX.strong Q _ hnz] with ω e1 e2 hMr hw hr hω
  by_contra hno
  simp only [not_or, mem_ofPred_eq, mem_preimage, not_lt, not_not] at hno
  obtain ⟨n1, n2, n3⟩ := hno
  set s := v / σ with hs
  have hsv : ξ * (2 + A) * s = v / 4 := by rw [hs, hσ]; field_simp
  have hh1 := h_pair S hbχ n3
  -- the constant
  have hc : c ω + ω.2 ρ₀ = S.h ω.1 χ := by
    have e3 : (ω.2 + Distribution.ofFun ⊤ (fun y => c ω + q * u y) volume ⊤ : Distribution d) ρ₀ = ω.2 ρ₀ + ∫ y, ρ₀ y * (c ω + q * u y) :=
      congrArg (ω.2 ρ₀ + ·) (ofCont_apply ⟨fun y => c ω + q * u y, by fun_prop⟩ ρ₀)
    have e4 : ∫ y, ρ₀ y * (c ω + q * u y) = c ω + ∫ y, ρ₀ y * (q * Real.log (φ.symm.lam y)) := by
      have e5 : ∀ y, ρ₀ y * (q * u y) = ρ₀ y * (q * Real.log (φ.symm.lam y)) := fun y => by
        by_cases hy : ρ₀ y = 0
        · rw [hy, zero_mul, zero_mul]
        · rw [hu y (himg (closedBall_subset_cbox (by rw [Metric.mem_closedBall, dist_zero_right]; exact hρs y hy)))]
      rw [← integral_congr_ae (ae_of_all _ e5)]
      have i1 : Integrable fun y => ρ₀ y * c ω := (ρ₀.continuous.integrable_of_hasCompactSupport ρ₀.hasCompactSupport).mul_const _
      have i2 : Integrable fun y => ρ₀ y * (q * u y) := (ρ₀.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport ρ₀.hasCompactSupport.mul_right
      simp only [mul_add]
      rw [integral_add i1 i2, integral_mul_const, hρ1, one_mul]
    rw [e3, e4] at e2
    linarith
  set f : C(Space d, ℝ) := ContinuousMap.const _ (S.h ω.1 χ) + q • u with hf
  have hg' : (ω.2 + Distribution.ofFun ⊤ (fun y => c ω + q * u y) volume ⊤ : Distribution d) = addFun (nz ρ₀ ω.2) f := by
    rw [addFun_nz]
    have e6 : (fun y => c ω + q * u y) = ⇑(ContinuousMap.const (Space d) (-(ω.2 ρ₀)) + f) := funext fun y => by
      change _ = -(ω.2 ρ₀) + (S.h ω.1 χ + q * u y); linarith
    rw [e6]; rfl
  have e7 : (X (addFun (nz ρ₀ ω.2) f)).toExtMetric = weylMet (X (nz ρ₀ ω.2)).toExtMetric fun x => Real.exp (ξ * f x) :=
    ExtMetric.ext fun ⟨x, y⟩ => by rw [hr.weylMet_apply (by fun_prop) (fun x => Real.exp_pos _)]; exact hw f x y
  rw [hg'] at e1
  have hlow : ∀ z ∈ cbox (0 : Space d) 5, -(|S.h ω.1 χ| + |q|) ≤ f z := fun z hz => by
    change _ ≤ S.h ω.1 χ + q * u z
    have g1 := neg_abs_le (S.h ω.1 χ)
    have g2 := neg_abs_le (q * u z)
    rw [abs_mul] at g2
    have g3 := mul_le_mul_of_nonneg_left (hu1 z hz) (abs_nonneg q)
    linarith
  refine absurd hω (not_lt.2 (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_))
  have key := weyl_remove hMr hξ (S.G ω.1) (s := s) (x := x) (y := y) (fun z hz => (le_abs_self _).trans (n3 z fun i => ?_)) (fun y' hy' =>
    (pull_lower hd0 hp hWU hr hξ f e7 hlow (fun x' hx' y'' hy'' => n1.trans ((iInf₂_le x' hx').trans (iInf₂_le y'' hy''))) hx hy').trans_eq
      (congrArg (fun D : ExtMetric (Space d) => D (x, y')) e1.symm)) hy
  · refine le_trans ?_ key
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have g4 : ξ * (|S.h ω.1 χ| + |q|) ≤ ξ * (s + A * s + |q|) := mul_le_mul_of_nonneg_left (by linarith) hξ.le
    have g5 : ξ * |q| ≤ v / 4 := by rw [hv₀] at hvv; linarith
    nlinarith
  · have h3 : |z i - x i| ≤ 1 / 4 := hz i
    have := abs_sub_le (z i) (x i) ((0 : Space d) i); have := hx i; linarith

end AllChargeCovariance.Coa
