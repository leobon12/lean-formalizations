import StrongConfluence.GbdTail
import HigherDimLQGMetric.Markov.Covariance
import PositiveQMetric.S11.OscTight
import HigherDimLQGMetric.Sphere.Tail

/-!
# Averages of the field against a scaled smooth density

`sc φ s u = s^{-d} φ((· - u)/s)`; `avg g s u = g (sc (rho0 d) s u)`.
* `continuous_sc`: `(s,u) ↦ g (sc φ s u)` is continuous on `[a,b] × B(0,R)`, for every distribution `g`
* `exists_lip`: the logarithmic potential of a smooth probability density is globally Lipschitz
* `exists_logCov_bound`: `E (g(sc φ s u) - g(sc φ s' u'))² ≤ K (|u-u'| + |s-s'|)`
* `sup_tail` (`VaTail`): `P(∃ s ∈ [a,b], |u| ≤ R : |h(sc φ s u) - h_1(0)| > v) ≤ C e^{-cv²}`, for all whole-space fields at once
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology Metric
open PositiveQMetric hiding Test
open NonposCharge.Proofs (supD)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric
open StrongConfluence (PinDensity)
open StrongConfluence.Nrm (Test rho0 avg avg_sim measurable_avg)
open StrongConfluence.Gbd (exists_supp avg_eq mem_cbox_of_norm_le)
open scoped ENNReal NNReal

namespace ThickPoints.Va
variable {d : ℕ}

/-- `s^{-d} φ((· - u)/s)` -/
def sc (φ : PinDensity (Space d)) (s : ℝ) (u : Space d) : Test d := (s ^ d)⁻¹ • testAffinePull s u φ.toFun

theorem avg_eq_sc (g : DistRd d) (s : ℝ) (u : Space d) : avg g s u = g (sc (rho0 d) s u) := avg_eq g s u

theorem sc_apply (φ : PinDensity (Space d)) {s : ℝ} (hs : 0 < s) (u x : Space d) : sc φ s u x = (s ^ d)⁻¹ * φ.toFun (s⁻¹ • (x - u)) := by
  change (s ^ d)⁻¹ * testAffinePull s u φ.toFun x = _
  rw [testAffinePull_apply hs.ne']

theorem sc_nonneg (φ : PinDensity (Space d)) {s : ℝ} (hs : 0 < s) (u x : Space d) : 0 ≤ sc φ s u x := by
  rw [sc_apply φ hs]; exact mul_nonneg (by positivity) (φ.nonneg _)

theorem integral_sc (φ : PinDensity (Space d)) {s : ℝ} (hs : 0 < s) (u : Space d) : ∫ x, sc φ s u x = 1 := by
  change ∫ x, (s ^ d)⁻¹ * testAffinePull s u φ.toFun x = 1
  rw [integral_const_mul, integral_testAffinePull _ hs, φ.mass, mul_one, inv_mul_cancel₀ (by positivity)]

/-- pairing with a rescaled field -/
theorem affineComp_sc (φ : PinDensity (Space d)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w u : Space d) (g : DistRd d) :
    affineComp r w g (sc φ s u) = g (sc φ (r * s) (w + r • u)) := by
  rw [affineComp_apply_eq_apply_smul]
  congr 1
  refine TestFunction.ext fun x => ?_
  change (r ^ d)⁻¹ * testAffinePull r w (sc φ s u) x = _
  rw [testAffinePull_apply hr.ne', sc_apply φ hs, sc_apply φ (mul_pos hr hs), ← mul_assoc, mul_pow, mul_inv]
  congr 2
  rw [mul_inv, mul_comm r⁻¹, mul_smul, ← sub_sub, smul_sub r⁻¹ (x - w), smul_smul r⁻¹ r, inv_mul_cancel₀ hr.ne', one_smul]

theorem continuous_sc (φ : PinDensity (Space d)) {a b R : ℝ} (ha : 0 < a) (g : DistRd d) :
    Continuous fun p : (Icc a b ×ˢ closedBall (0 : Space d) R : Set (ℝ × Space d)) => g (sc φ p.1.1 p.1.2) := by
  set L : Set (ℝ × Space d) := Icc a b ×ˢ closedBall (0 : Space d) R with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  obtain ⟨D, hD0, hD⟩ := exists_supp φ.toFun
  let K : Compacts (Space d) := ⟨closedBall 0 (b * D + R), isCompact_closedBall _ _⟩
  let F : ℝ × Space d → Space d → ℝ := fun q y => q.1 ^ d * φ.toFun (q.1 • (y - q.2))
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) := by
    change ContDiff ℝ _ (fun p : (ℝ × Space d) × Space d => p.1.1 ^ d * φ.toFun (p.1.1 • (p.2 - p.1.2)))
    exact (contDiff_fst.fst.pow d).mul (φ.toFun.contDiff.comp (contDiff_fst.fst.smul (contDiff_snd.sub contDiff_fst.snd)))
  let Ψ : L → Space d → ℝ := fun p => F ((p.1.1)⁻¹, p.1.2)
  have hpos : ∀ p : L, 0 < p.1.1 := fun p => ha.trans_le p.2.1.1
  have hs : ∀ p, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p) := fun p => hF.comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ p, ∀ y ∉ (K : Set (Space d)), Ψ p y = 0 := by
    intro p y hy
    have hy' : b * D + R < ‖y‖ := by
      have : y ∉ closedBall (0 : Space d) (b * D + R) := hy
      rwa [mem_closedBall, dist_zero_right, not_le] at this
    change (p.1.1)⁻¹ ^ d * φ.toFun ((p.1.1)⁻¹ • (y - p.1.2)) = 0
    rw [hD, mul_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos p).le, inv_mul_eq_div, lt_div_iff₀ (hpos p)]
    have h1 : ‖p.1.2‖ ≤ R := by simpa using p.2.2
    have h2 := norm_sub_norm_le y p.1.2
    have h3 : D * p.1.1 ≤ b * D := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right p.2.1.2 hD0
    linarith
  have hDer : ∀ i : ℕ, Continuous fun q : L × Space d => iteratedFDeriv ℝ i (Ψ q.1) q.2 := by
    intro i
    have hc := (S11.contDiff_iteratedFDeriv_param hF i).continuous
    have hinv : Continuous fun q : L × Space d => ((q.1.1.1 : ℝ))⁻¹ :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).inv₀ (fun q => (hpos q.1).ne')
    exact hc.comp ((hinv.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  have hc := continuous_testFamK K Ψ hs hK hDer
  have he : (fun p : L => g (sc φ p.1.1 p.1.2)) = fun p => g (ofSuppRd K (testFamK K Ψ hs hK p)) := by
    funext p
    congr 1
    refine TestFunction.ext fun y => ?_
    rw [sc_apply φ (hpos p), ← inv_pow]; rfl
  rw [he]
  exact g.continuous.comp ((ofSuppRd K).continuous.comp hc)

theorem abs_log_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |Real.log a - Real.log b| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → Real.log a - Real.log b ≤ |a - b| := fun {a b} ha hb => by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne']
    refine (div_le_div_of_nonneg_right (le_abs_self _) hb'.le).trans (div_le_self (abs_nonneg _) hb)
  exact abs_le.2 ⟨by have := key hb ha; rw [abs_sub_comm] at this; linarith, key ha hb⟩

theorem integrable_logPot (hd : 1 ≤ d) (ψ : Test d) (x : Space d) : Integrable fun y => -Real.log ‖x - y‖ * ψ y := by
  have h := (ψ.hasCompactSupport.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) ψ.continuous (markov_locallyIntegrable_log_norm hd)) x
  refine Integrable.congr (Integrable.neg h) (ae_of_all _ fun y => ?_)
  change -(ψ y * Real.log ‖x - y‖) = _
  ring

/-- the potential of a smooth probability density is Lipschitz -/
theorem exists_lip (hd : 1 ≤ d) (ψ : Test d) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∫ x, ψ x = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Space d, |markovLogPot ψ x - markovLogPot ψ y| ≤ L * ‖x - y‖ := by
  obtain ⟨D, hD0, hD⟩ := exists_supp ψ
  have hc := markov_contDiff_logPot hd ψ
  have hdiff : Differentiable ℝ (markovLogPot ψ) := hc.differentiable (by simp)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Space d) (D + 2)).exists_bound_of_continuousOn (hc.continuous_fderiv (by simp)).continuousOn
  have hb : ∀ x, ‖fderiv ℝ (markovLogPot ψ) x‖ ≤ max L 1 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : Space d) (D + 2)
    · exact (hL x hx).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_closedBall_zero_iff, not_le] at hx
    refine (hdiff x).hasFDerivAt.le_of_lip' zero_le_one ?_
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    rw [mem_ball_iff_norm] at hy
    have hy' : D + 1 ≤ ‖y‖ := by have := norm_sub_norm_le x y; rw [norm_sub_rev] at this; linarith
    unfold markovLogPot
    rw [← integral_sub (integrable_logPot hd ψ y) (integrable_logPot hd ψ x)]
    calc _ ≤ ∫ u, ψ u * ‖y - x‖ := by
          refine norm_integral_le_of_norm_le ((integrable_testOn ψ).mul_const _) (ae_of_all _ fun u => ?_)
          by_cases hu : D < ‖u‖
          · rw [hD u hu]; simp
          rw [not_lt] at hu
          have e1 : 1 ≤ ‖y - u‖ := by linarith [norm_sub_norm_le y u]
          have e2 : 1 ≤ ‖x - u‖ := by linarith [norm_sub_norm_le x u]
          rw [← sub_mul, norm_mul, Real.norm_of_nonneg (h0 u), mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (h0 u)
          rw [neg_sub_neg, Real.norm_eq_abs, abs_sub_comm]
          refine (abs_log_sub_le e1 e2).trans ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_))
          congr 1; abel
      _ = 1 * ‖y - x‖ := by rw [integral_mul_const, h1]
  refine ⟨max L 1, by positivity, fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

theorem logCovRd_sc (hd : 1 ≤ d) (φ : PinDensity (Space d)) {s : ℝ} (hs : 0 < s) (w : Space d) (χ : Test d) (hχ : ∫ x, χ x = 0) :
    logCovRd (sc φ s w) χ = ∫ y, markovLogPot φ.toFun (s⁻¹ • (y - w)) * χ y := by
  let ψ : Test d := testAffinePull s⁻¹ ((-s⁻¹) • w) χ
  have hψ0 : ∫ x, ψ x = 0 := integral_testAffinePull_eq_zero _ _ hχ
  have hp : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hcomp : testAffinePull s w ψ = χ := by
    dsimp [ψ]
    rw [testAffinePull_testAffinePull, hp, show s • ((-s⁻¹) • w) + w = 0 by rw [smul_smul, mul_neg, hp, neg_one_smul, neg_add_cancel],
      testAffinePull_one_zero, ContinuousLinearMap.id_apply]
  have hψ : ∀ v, ψ v = χ (s • v + w) := fun v => by rw [← hcomp, testAffinePull_apply_affinePt hs.ne']
  have h1 : logCovRd (sc φ s w) χ = (s ^ d)⁻¹ * logCovRd (testAffinePull s w φ.toFun) (testAffinePull s w ψ) := by
    rw [hcomp]
    unfold logCovRd
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = _ * ∫ y, _
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (s ^ d)⁻¹ * (testAffinePull s w φ.toFun x) * _ * _ = _ * (_ * _ * _)
    ring
  have h2 := integral_comp_affinePt (fun y => markovLogPot φ.toFun (s⁻¹ • (y - w)) * χ y) hs w
  have h3 : ∀ x : Space d, s⁻¹ • (s • x + w - w) = x := fun x => by rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  simp only [h3, ← hψ] at h2
  rw [h1, logCovRd_testAffinePull _ ψ hψ0 hs, markov_logCovRd_eq_integral_logPot hd, h2, two_mul, pow_add]
  have : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  field_simp

theorem integral_sc_sub (φ φ' : PinDensity (Space d)) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (u u' : Space d) : ∫ x, (sc φ s u - sc φ' s' u') x = 0 := by
  change ∫ x, sc φ s u x - sc φ' s' u' x = 0
  rw [integral_sub (integrable_testOn _) (integrable_testOn _), integral_sc φ hs, integral_sc φ' hs', sub_self]

theorem exists_logCov_bound (hd : 1 ≤ d) (φ : PinDensity (Space d)) {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ u u' : Space d, ‖u‖ ≤ R → ‖u'‖ ≤ R →
      ∀ χ : Test d, χ = sc φ s u - sc φ s' u' → logCovRd χ χ ≤ K * (‖u - u'‖ + |s - s'|) := by
  obtain ⟨Λ, hΛ, hlip⟩ := exists_lip hd φ.toFun φ.nonneg φ.mass
  obtain ⟨D, hD0, hD⟩ := exists_supp φ.toFun
  set M := b * D + R with hM
  have hM0 : 0 ≤ M := by positivity
  set B := (M + R) / a ^ 2 + 1 / a with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Λ * B * 2, by positivity, fun s hs s' hs' u u' hu hu' χ hχ => ?_⟩
  have h0 : 0 < s := ha.trans_le hs.1
  have h0' : 0 < s' := ha.trans_le hs'.1
  have hχ0 : ∫ x, χ x = 0 := hχ ▸ integral_sc_sub φ φ h0 h0' u u'
  set δ := ‖u - u'‖ + |s - s'| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let W : ℝ → Space d → Space d → ℝ := fun s u y => markovLogPot φ.toFun (s⁻¹ • (y - u))
  have hW : ∀ s u, Continuous (W s u) := fun s u => (markov_contDiff_logPot hd _).continuous.comp (by fun_prop)
  have hi : ∀ s u, Integrable fun y => W s u y * χ y := fun s u => (integrable_testOn_mul χ (hW s u)).congr (ae_of_all _ fun y => mul_comm _ _)
  have e : logCovRd χ χ = ∫ y, (W s u y - W s' u' y) * χ y := by
    have h1 := markov_logCovRd_sub_const_mul_left hd (sc φ s u) (sc φ s' u') χ 1
    rw [one_smul, one_mul, ← hχ] at h1
    rw [h1, logCovRd_sc hd φ h0 u χ hχ0, logCovRd_sc hd φ h0' u' χ hχ0, ← integral_sub (hi s u) (hi s' u')]
    exact integral_congr_ae (ae_of_all _ fun y => (sub_mul _ _ _).symm)
  have hsupp : ∀ s ∈ Icc a b, ∀ u : Space d, ‖u‖ ≤ R → ∀ y, M < ‖y‖ → sc φ s u y = 0 := fun s hs u hu y hy => by
    have h0 : 0 < s := ha.trans_le hs.1
    rw [sc_apply φ h0, hD, mul_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div, lt_div_iff₀ h0]
    have h2 := norm_sub_norm_le y u
    have h3 : D * s ≤ b * D := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs.2 hD0
    linarith
  have hdiff : ∀ y, ‖y‖ ≤ M → |W s u y - W s' u' y| ≤ Λ * (B * δ) := fun y hy => by
    refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ.le)
    have e1 : s⁻¹ • (y - u) - s'⁻¹ • (y - u') = (s⁻¹ - s'⁻¹) • (y - u) - s'⁻¹ • (u - u') := by module
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg h0'.le]
    have h1 : ‖s⁻¹ - s'⁻¹‖ ≤ |s - s'| / a ^ 2 := by
      rw [inv_sub_inv h0.ne' h0'.ne', Real.norm_eq_abs, abs_div, abs_sub_comm, abs_of_pos (mul_pos h0 h0'), pow_two]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (mul_le_mul hs.1 hs'.1 ha.le h0.le)
    have h2 : ‖y - u‖ ≤ M + R := (norm_sub_le _ _).trans (add_le_add hy hu)
    have h3 : s'⁻¹ ≤ 1 / a := by rw [one_div]; exact inv_anti₀ ha hs'.1
    calc _ ≤ |s - s'| / a ^ 2 * (M + R) + 1 / a * ‖u - u'‖ :=
          add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ = (M + R) / a ^ 2 * |s - s'| + 1 / a * ‖u - u'‖ := by ring
      _ ≤ (M + R) / a ^ 2 * δ + 1 / a * δ := by
          gcongr
          · rw [hδ]; linarith [norm_nonneg (u - u')]
          · rw [hδ]; linarith [abs_nonneg (s - s')]
      _ = _ := by rw [hB]; ring
  rw [e]
  have hg : Integrable fun y => Λ * (B * δ) * (sc φ s u y + sc φ s' u' y) := ((integrable_testOn (sc φ s u)).add (integrable_testOn (sc φ s' u'))).const_mul _
  calc _ ≤ ∫ y, Λ * (B * δ) * (sc φ s u y + sc φ s' u' y) := by
        refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le hg (ae_of_all _ fun y => ?_))
        have hn := sc_nonneg φ h0 u y
        have hn' := sc_nonneg φ h0' u' y
        have hχy : χ y = sc φ s u y - sc φ s' u' y := by rw [hχ]; rfl
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hχy]
        by_cases hy : M < ‖y‖
        · rw [hsupp s hs u hu y hy, hsupp s' hs' u' hu' y hy]; simp
        · refine mul_le_mul (hdiff y (not_lt.1 hy)) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    _ = Λ * (B * δ) * 2 := by
        rw [integral_const_mul, integral_add (integrable_testOn (sc φ s u)) (integrable_testOn (sc φ s' u')), integral_sc φ h0, integral_sc φ h0']; norm_num
    _ = _ := by ring

end ThickPoints.Va
