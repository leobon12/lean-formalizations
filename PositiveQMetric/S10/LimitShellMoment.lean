import PositiveQMetric.S10.LimitShell
import PositiveQMetric.S10.LimitLayer
import PositiveQMetric.S14.LowerCharges

/-!
# PR-SV-10 round 4: the inverse shell moments `hmom` of `SrcMeshPinFree`

`SrcMeshPinFree.hmom`: for the pin-free metric `E = i09E1pf C`, the coarse fields
`g = srcGm1 C z r (ℓ+1)` (white noise above `b = r 2^{-(ℓ+1)}`) and the tight profile `c`,

  `∫ (c_b / shellCross_{e^{-ξ g}·E}(v; ρ, 2ρ))^a ≤ Cinv`,   `ρ = r 2^{-ℓ}`,

uniformly in `z, r > 0, ℓ, v`, for every `a > 0` (`s10l_srcHmom`). Proof (the paper's: Theorem
11.1(3) plus Gaussian control of the coarse field):

* on the shell, `g ≤ g(v) + T` where `T` bounds the oscillation of `g` on the ball of radius
  `4√d b ⊇` shell; then `shellCross ≥ e^{-ξ(g(v)+T)} annulusCross` (`s10l_shellCrossOpt_ge`), so the
  integrand is at most `(κ e^{ξT})^a (e^{ξ(g(v) - H_ρ(v))} · c_ρ e^{ξ H_ρ(v)} / annulusCross)^a`
  with `κ = C₀ 2^{1-ξQ}` from (13.2) (`s10l_shell_pointwise`);
* the oscillation has a Gaussian tail beyond `blockConst` (`full_coarse_above_cutoff_oscillation_tail`),
  `g(v) - H_ρ(v)` has Gaussian exponential moments (`CoarseSphereAverageIncrementInput_holds`), and
  the inverse crossing has moments of every order (`s10l_srcInvMoment`);
* layering in the oscillation level and Cauchy–Schwarz (`s10l_layer_bound`) conclude.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

/-- **Pointwise domination of the shell integrand at oscillation level `T`.** -/
theorem s10l_shell_pointwise {d : ℕ} (E : ExtMetric (Fin d → ℝ)) {ξ : ℝ} (hξ : 0 < ξ)
    (g : Space d → ℝ) (r : ℝ) (ℓ : ℕ) (v : Space d) {a T cb cρ κ h : ℝ} (ha : 0 < a)
    (hcb : 0 < cb) (hcρ : 0 < cρ) (hκ : cb / cρ ≤ κ)
    (hT : ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv d).symm v), g x ≤ g v + T) :
    (ENNReal.ofReal cb / shellCrossOpt (toSpace E) ξ g r ℓ v) ^ a ≤
      ENNReal.ofReal (κ * Real.exp (ξ * T)) ^ a *
        (ENNReal.ofReal (Real.exp (ξ * (g v - h))) *
          (ENNReal.ofReal (cρ * Real.exp (ξ * h)) /
            annulusCross E ((coordEquiv d).symm v) (r * rscale ℓ))) ^ a := by
  have hS : ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv d).symm v), ξ * g x ≤ ξ * (g v + T) :=
    fun x hx => mul_le_mul_of_nonneg_left (hT x hx) hξ.le
  have hsh := s10l_shellCrossOpt_ge E ξ g r ℓ v hS
  set AC := annulusCross E ((coordEquiv d).symm v) (r * rscale ℓ) with hAC
  set m := Real.exp (-(ξ * (g v + T))) with hm_def
  have hm : 0 < m := Real.exp_pos _
  have hκ0 : 0 < κ := lt_of_lt_of_le (div_pos hcb hcρ) hκ
  have h0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have ht : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal cb / shellCrossOpt (toSpace E) ξ g r ℓ v ≤
      ENNReal.ofReal cb / (ENNReal.ofReal m * AC) := ENNReal.div_le_div_left hsh _
  have h2 : ENNReal.ofReal cb / (ENNReal.ofReal m * AC) = ENNReal.ofReal (cb / m) / AC := by
    rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc]
  have hexp : Real.exp (ξ * (g v + T)) =
      Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * Real.exp (ξ * h) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : cb / m ≤ κ * Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h)) := by
    have e : cb / m = (cb / cρ) * (Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) *
        (cρ * Real.exp (ξ * h))) := by
      rw [hm_def, div_eq_mul_inv, ← Real.exp_neg, neg_neg, hexp]
      field_simp
    rw [e]
    have hpos : 0 ≤ Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h)) := by
      positivity
    calc cb / cρ * (Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h)))
        ≤ κ * (Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h))) :=
          mul_le_mul_of_nonneg_right hκ hpos
      _ = κ * Real.exp (ξ * T) * Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h)) := by ring
  have h4 : ENNReal.ofReal (cb / m) / AC ≤ ENNReal.ofReal (κ * Real.exp (ξ * T)) *
      (ENNReal.ofReal (Real.exp (ξ * (g v - h))) * (ENNReal.ofReal (cρ * Real.exp (ξ * h)) / AC)) := by
    calc ENNReal.ofReal (cb / m) / AC ≤ ENNReal.ofReal (κ * Real.exp (ξ * T) *
          Real.exp (ξ * (g v - h)) * (cρ * Real.exp (ξ * h))) / AC :=
          ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal h3) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            mul_div_assoc, mul_assoc]
  calc (ENNReal.ofReal cb / shellCrossOpt (toSpace E) ξ g r ℓ v) ^ a
      ≤ (ENNReal.ofReal (κ * Real.exp (ξ * T)) * (ENNReal.ofReal (Real.exp (ξ * (g v - h))) *
          (ENNReal.ofReal (cρ * Real.exp (ξ * h)) / AC))) ^ a :=
        ENNReal.rpow_le_rpow ((h1.trans h2.le).trans h4) ha.le
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ ha.le

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

theorem s10l_rscale_ratio (ℓ : ℕ) : rscale (ℓ + 1) / rscale ℓ = 1 / 2 := by
  unfold rscale
  rw [pow_succ]
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ := by positivity
  field_simp

theorem s10l_i09P1_fst [NeZero p.d] (C : SrcCoupling p ε I2 I8) :
    (i09P1 C).map Prod.fst = srcNoiseLaw p.d := by
  unfold i09P1
  rw [Measure.map_map measurable_fst (C.measurable_noiseLim.prodMk measurable_id :
    Measurable fun s => (C.noiseLim s, s))]
  exact C.noiseLim_law

theorem s10l_i09P1_prob [NeZero p.d] (C : SrcCoupling p ε I2 I8) :
    IsProbabilityMeasure (i09P1 C) := by
  unfold i09P1
  infer_instance

/-- **`SrcMeshPinFree.hmom` with the tight profile, for every exponent `a > 0`.** -/
theorem s10l_srcHmom (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) {a : ℝ} (ha : 0 < a) :
    ∃ Cinv : ℝ≥0∞, Cinv ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r → ∀ (ℓ : ℕ) (v : Space p.d),
      (∫⁻ ws, (ENNReal.ofReal (s10lProfile p (ε ∘ C.φ) (r * rscale (ℓ + 1))) /
        shellCrossOpt (toSpace (i09E1pf C ws).toExtMetric) p.ξ.1
          (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv := by
  classical
  have := s10l_i09P1_prob C
  set ξ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  set c := s10lProfile p (ε ∘ C.φ) with hcdef
  obtain ⟨hcpos, C₀, hC₀, hprof⟩ := s10l_srcProfile_fields est hε C.φ C.mono
  set κ : ℝ := C₀ * (1 / 2 : ℝ) ^ (ξ * Q p - 1) with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨M1, hM1, hmom1⟩ := s10l_srcInvMoment hd H est hε C (q := 4 * a) (by positivity)
  obtain ⟨Cc, hCc, hinc⟩ := CoarseSphereAverageIncrementInput_holds hd (isWhiteNoise_srcWc p.d)
    (srcKernel p.d) (measurable_srcHc p.d) (srcHc_pairing p.d)
  set M2 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Cc * (4 * a * ξ) ^ 2 * (1 + Real.log 2))) with hM2
  obtain ⟨L, hL, htail⟩ := full_coarse_above_cutoff_oscillation_tail (isWhiteNoise_srcWc p.d)
    (srcKernel p.d)
  set R : ℝ := 4 * Real.sqrt p.d with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := HigherDimLFPP.Osc.blockConst p.d L R with hB
  set s2 : ℝ := 2 * (R ^ 2 * L) with hs2
  have hd0 : (0 : ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have hs2pos : 0 < s2 := by
    have : 0 < R := by positivity
    positivity
  set A' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (κ * Real.exp (ξ * t)) ^ a with hA'
  set Cinv : ℝ≥0∞ := (A' B + ∑' k : ℕ, A' (B + ((k : ℝ) + 1)) *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) ^ (1 / 2 : ℝ)) *
    (M2 ^ (1 / 2 : ℝ) * M1 ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hCinv
  refine ⟨Cinv, ?_, fun z r hr ℓ v => ?_⟩
  · have h1 : A' B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top
    have h2 := (s10l_tsum_gauss_lt_top κ ξ a B s2 hκ0 ha hs2pos).ne
    have h3 : M2 ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h4 : M1 ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM1.ne
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top h3 h4))
  -- the scales
  set ρ : ℝ := r * rscale ℓ with hρdef
  set b : ℝ := r * rscale (ℓ + 1) with hbdef
  have hρ : 0 < ρ := mul_pos hr (rscale_pos ℓ)
  have hb : 0 < b := mul_pos hr (rscale_pos (ℓ + 1))
  have hbρ' : b / ρ = 1 / 2 := by
    rw [hbdef, hρdef, mul_div_mul_left _ _ hr.ne', s10l_rscale_ratio]
  have hbρ : b ≤ ρ := by
    have : b = 1 / 2 * ρ := (div_eq_iff hρ.ne').mp hbρ'
    rw [this]; linarith
  have hρb : ρ / b = 2 := by
    rw [← inv_div, hbρ']; norm_num
  have hRb : 2 * Real.sqrt p.d * ρ = R * b := by
    have : ρ = 2 * b := (div_eq_iff hb.ne').mp hρb
    rw [this, hR]; ring
  set v' : Fin p.d → ℝ := (coordEquiv p.d).symm v with hv'
  have hvv : coordEquiv p.d v' = v := (coordEquiv p.d).apply_symm_apply v
  -- the coarse field
  set G : Space p.d → (ℕ → ℝ) → ℝ := srcGm p.d (srcKernel p.d) z r (ℓ + 1) with hGdef
  obtain ⟨hGc, hGm, hGW⟩ := srcGm_spec p.d (srcKernel p.d) z hr (ℓ + 1)
  -- the random variables
  set hS : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ := fun ws =>
    HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) ρ v with hhS
  set Y3 : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (c ρ * Real.exp (ξ * hS ws)) / annulusCross (i09E1pf C ws).toExtMetric v' ρ
    with hY3
  set U : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (Real.exp (ξ * (G v ws.1 - hS ws))) with hU
  set Z := fun ws => (U ws * Y3 ws) ^ a with hZ
  set X := fun ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J =>
    (ENNReal.ofReal (c b) / shellCrossOpt (toSpace (i09E1pf C ws).toExtMetric) ξ
      (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v) ^ a with hX
  set Bad : ℕ → Set ((ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J) := fun k =>
    {ws | ∃ x ∈ Metric.closedBall v (R * b), B + k < |G x ws.1 - G v ws.1|} with hBad
  obtain ⟨hY3m, hY3mom⟩ := hmom1 v' ρ hρ
  simp only [hvv, i09H1] at hY3m hY3mom
  change AEMeasurable Y3 (i09P1 C) at hY3m
  change ∫⁻ ws, Y3 ws ^ (4 * a) ∂i09P1 C ≤ M1 at hY3mom
  have hUm : Measurable U := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    exact ((hGm v).comp measurable_fst).sub
      ((HigherDimLQGMetric.measurable_sphereAvg_left ρ v).comp
        ((measurable_srcHc p.d).comp measurable_fst))
  have hZm : AEMeasurable Z (i09P1 C) := (hUm.aemeasurable.mul hY3m).pow_const a
  -- (13.2) at ratio 1/2
  have hκ : c b / c ρ ≤ κ := by
    have := hprof b ρ hb hbρ
    rwa [hbρ'] at this
  -- domination
  have hdom : ∀ ws, X ws ≤ A' B * Z ws ∨
      ∃ k, ws ∈ Bad k ∧ X ws ≤ A' (B + ((k : ℝ) + 1)) * Z ws := by
    intro ws
    have hbound : ∀ t : ℝ, (∀ x ∈ Metric.closedBall v (R * b), |G x ws.1 - G v ws.1| ≤ t) →
        X ws ≤ A' t * Z ws := by
      intro t ht
      have hT : ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv p.d).symm v),
          (fun x => srcGm1 C z r (ℓ + 1) x ws) x ≤ (fun x => srcGm1 C z r (ℓ + 1) x ws) v + t := by
        intro x hx
        have hx' := shellSet_subset_ball ((coordEquiv p.d).symm v) hx
        rw [(coordEquiv p.d).apply_symm_apply, ← hρdef, hRb] at hx'
        have := ht x hx'
        change G x ws.1 ≤ G v ws.1 + t
        linarith [le_abs_self (G x ws.1 - G v ws.1)]
      exact s10l_shell_pointwise (i09E1pf C ws).toExtMetric hξ
        (fun x => srcGm1 C z r (ℓ + 1) x ws) r ℓ v (h := hS ws) ha (hcpos b hb) (hcpos ρ hρ) hκ hT
    obtain ⟨T0, hT0⟩ := (isCompact_closedBall v (R * b)).exists_bound_of_continuousOn
      (((hGc ws.1).sub continuous_const).continuousOn :
        ContinuousOn (fun x => G x ws.1 - G v ws.1) (Metric.closedBall v (R * b)))
    have hex : ∃ k : ℕ, ∀ x ∈ Metric.closedBall v (R * b), |G x ws.1 - G v ws.1| ≤ B + k := by
      refine ⟨⌈T0 - B⌉₊, fun x hx => ?_⟩
      have h1 : |G x ws.1 - G v ws.1| ≤ T0 := by simpa [Real.norm_eq_abs] using hT0 x hx
      have h2 := Nat.le_ceil (T0 - B)
      linarith
    by_cases h0 : ∀ x ∈ Metric.closedBall v (R * b), |G x ws.1 - G v ws.1| ≤ B
    · exact Or.inl (hbound B h0)
    · right
      have hnspec := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h
        apply h0
        intro x hx
        have := hnspec x hx
        rw [h] at this
        simpa using this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hkmin : ¬ ∀ x ∈ Metric.closedBall v (R * b), |G x ws.1 - G v ws.1| ≤ B + k :=
        Nat.find_min hex (by omega)
      refine ⟨k, ?_, ?_⟩
      · push Not at hkmin
        obtain ⟨x, hx, hlt⟩ := hkmin
        exact ⟨x, hx, hlt⟩
      · refine hbound _ fun x hx => ?_
        have := hnspec x hx
        rw [hk] at this
        push_cast at this
        linarith
  have hlayer := s10l_layer_bound (i09P1 C) X Z hZm (A' B) (fun k => A' (B + ((k : ℝ) + 1)))
    Bad hdom
  -- the bad events
  have hbad : ∀ k : ℕ, (i09P1 C) (Bad k) ≤ ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) := by
    intro k
    have h1 := Measure.le_map_apply (μ := i09P1 C) measurable_fst.aemeasurable
      {w : ℕ → ℝ | ∃ x ∈ Metric.closedBall v (R * b), B + k < |G x w - G v w|}
    have hBk : Bad k = Prod.fst ⁻¹'
        {w : ℕ → ℝ | ∃ x ∈ Metric.closedBall v (R * b), B + k < |G x w - G v w|} := rfl
    rw [hBk]
    rw [s10l_i09P1_fst] at h1
    exact h1.trans (htail ⟨b, hb⟩ G hGc hGW v R (k : ℝ) hR0 (Nat.cast_nonneg k))
  -- the second moment of `Z`
  have hU4 : ∫⁻ ws, U ws ^ (4 * a) ∂i09P1 C ≤ M2 := by
    set φ : (ℕ → ℝ) → ℝ := fun w => Real.exp (4 * a * ξ *
      (G v w - HigherDimLQGMetric.sphereAvg (srcHc p.d w) ρ v)) with hφ
    have hφm : Measurable φ := Real.measurable_exp.comp (measurable_const.mul ((hGm v).sub
      ((HigherDimLQGMetric.measurable_sphereAvg_left ρ v).comp (measurable_srcHc p.d))))
    have e : ∀ ws, U ws ^ (4 * a) = ENNReal.ofReal (φ ws.1) := fun ws => by
      simp only [hU, hφ, hhS]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2
      ring
    simp only [e]
    rw [← lintegral_map (f := fun w => ENNReal.ofReal (φ w)) (ENNReal.measurable_ofReal.comp hφm)
      measurable_fst, s10l_i09P1_fst]
    obtain ⟨hint, hle⟩ := hinc ⟨b, hb⟩ ⟨ρ, hρ⟩ hbρ v G hGc hGm hGW (4 * a * ξ) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hr2 : (⟨ρ, hρ⟩ : Scale).1 / (⟨b, hb⟩ : Scale).1 = 2 := hρb
    rw [hr2] at hle
    exact hle
  have hZ2 : ∫⁻ ws, Z ws ^ (2 : ℝ) ∂i09P1 C ≤ M2 ^ (1 / 2 : ℝ) * M1 ^ (1 / 2 : ℝ) := by
    have e : ∀ ws, Z ws ^ (2 : ℝ) = (fun ws => U ws ^ (2 * a)) ws * (fun ws => Y3 ws ^ (2 * a)) ws := by
      intro ws
      simp only [hZ]
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm a 2]
    simp only [e]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (i09P1 C) Real.HolderConjugate.two_two
      (hUm.aemeasurable.pow_const (2 * a)) (hY3m.pow_const (2 * a))
    have eU : ∀ ws, (U ws ^ (2 * a)) ^ (2 : ℝ) = U ws ^ (4 * a) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    have eY : ∀ ws, (Y3 ws ^ (2 * a)) ^ (2 : ℝ) = Y3 ws ^ (4 * a) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    simp only [eU, eY] at hcs
    refine hcs.trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hU4 (by norm_num))
      (ENNReal.rpow_le_rpow hY3mom (by norm_num))
  refine hlayer.trans ?_
  rw [hCinv]
  refine mul_le_mul' (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    (ENNReal.rpow_le_rpow hZ2 (by norm_num))
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbad k) (by norm_num))

/-- **The inverse shell moments of a canonical rule's pin-free metric on `srcP`**, with its tight
profile, for every exponent `a > 0`. -/
theorem s10l_ruleHmom (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) {a : ℝ} (ha : 0 < a) :
    ∃ Cinv : ℝ≥0∞, Cinv ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r → ∀ (ℓ : ℕ) (v : Space p.d),
      (∫⁻ ws, (ENNReal.ofReal (s10lRuleProfile p D (r * rscale (ℓ + 1))) /
        shellCrossOpt (toSpace (ruleVerPF D ws).toExtMetric) p.ξ.1
          (fun x => srcPairG p.d z r (ℓ + 1) x ws) r ℓ v) ^ a ∂srcP) ≤ Cinv := by
  classical
  set ξ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  set c := s10lRuleProfile p D with hcdef
  have hcpos := s10l_ruleProfile_pos est hD
  obtain ⟨C₀, hC₀, hprof⟩ := s10l_ruleProfile_ratio est hD
  set κ : ℝ := C₀ * (1 / 2 : ℝ) ^ (ξ * Q p - 1) with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨M1, hM1, hmom1⟩ := s10l_pairInvMoment hd H est hD (q := 4 * a) (by positivity)
  obtain ⟨Cc, hCc, hinc⟩ := CoarseSphereAverageIncrementInput_holds hd (srcW_spec p.d)
    (srcKernel p.d) (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  set M2 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Cc * (4 * a * ξ) ^ 2 * (1 + Real.log 2))) with hM2
  obtain ⟨L, hL, htail⟩ := full_coarse_above_cutoff_oscillation_tail (srcW_spec p.d)
    (srcKernel p.d)
  set R : ℝ := 4 * Real.sqrt p.d with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := HigherDimLFPP.Osc.blockConst p.d L R with hB
  set s2 : ℝ := 2 * (R ^ 2 * L) with hs2
  have hd0 : (0 : ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have hs2pos : 0 < s2 := by
    have : 0 < R := by positivity
    positivity
  set A' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (κ * Real.exp (ξ * t)) ^ a with hA'
  set Cinv : ℝ≥0∞ := (A' B + ∑' k : ℕ, A' (B + ((k : ℝ) + 1)) *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) ^ (1 / 2 : ℝ)) *
    (M2 ^ (1 / 2 : ℝ) * M1 ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hCinv
  refine ⟨Cinv, ?_, fun z r hr ℓ v => ?_⟩
  · have h1 : A' B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top
    have h2 := (s10l_tsum_gauss_lt_top κ ξ a B s2 hκ0 ha hs2pos).ne
    have h3 : M2 ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h4 : M1 ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM1.ne
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top h3 h4))
  -- the scales
  set ρ : ℝ := r * rscale ℓ with hρdef
  set b : ℝ := r * rscale (ℓ + 1) with hbdef
  have hρ : 0 < ρ := mul_pos hr (rscale_pos ℓ)
  have hb : 0 < b := mul_pos hr (rscale_pos (ℓ + 1))
  have hbρ' : b / ρ = 1 / 2 := by
    rw [hbdef, hρdef, mul_div_mul_left _ _ hr.ne', s10l_rscale_ratio]
  have hbρ : b ≤ ρ := by
    have : b = 1 / 2 * ρ := (div_eq_iff hρ.ne').mp hbρ'
    rw [this]; linarith
  have hρb : ρ / b = 2 := by
    rw [← inv_div, hbρ']; norm_num
  have hRb : 2 * Real.sqrt p.d * ρ = R * b := by
    have : ρ = 2 * b := (div_eq_iff hb.ne').mp hρb
    rw [this, hR]; ring
  set v' : Fin p.d → ℝ := (coordEquiv p.d).symm v with hv'
  have hvv : coordEquiv p.d v' = v := (coordEquiv p.d).apply_symm_apply v
  -- the coarse field
  set G : Space p.d → SrcΩ → ℝ := srcPairG p.d z r (ℓ + 1) with hGdef
  obtain ⟨hGc, hGm, hGW⟩ := srcPairG_spec p.d z hr (ℓ + 1)
  -- the random variables
  set hS : SrcΩ → ℝ := fun ws =>
    HigherDimLQGMetric.sphereAvg (S11.srcH p.d ws) ρ v with hhS
  set Y3 : SrcΩ → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (c ρ * Real.exp (ξ * hS ws)) / annulusCross (ruleVerPF D ws).toExtMetric v' ρ
    with hY3
  set U : SrcΩ → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (Real.exp (ξ * (G v ws - hS ws))) with hU
  set Z := fun ws => (U ws * Y3 ws) ^ a with hZ
  set X := fun ws : SrcΩ =>
    (ENNReal.ofReal (c b) / shellCrossOpt (toSpace (ruleVerPF D ws).toExtMetric) ξ
      (fun x => srcPairG p.d z r (ℓ + 1) x ws) r ℓ v) ^ a with hX
  set Bad : ℕ → Set (SrcΩ) := fun k =>
    {ws | ∃ x ∈ Metric.closedBall v (R * b), B + k < |G x ws - G v ws|} with hBad
  obtain ⟨hY3m, hY3mom⟩ := hmom1 v' ρ hρ
  simp only [hvv] at hY3m hY3mom
  change AEMeasurable Y3 (srcP) at hY3m
  change ∫⁻ ws, Y3 ws ^ (4 * a) ∂srcP ≤ M1 at hY3mom
  have hUm : Measurable U := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    exact (hGm v).sub
      ((HigherDimLQGMetric.measurable_sphereAvg_left ρ v).comp (S11.srcH_measurable p.d))
  have hZm : AEMeasurable Z (srcP) := (hUm.aemeasurable.mul hY3m).pow_const a
  -- (13.2) at ratio 1/2
  have hκ : c b / c ρ ≤ κ := by
    have := hprof b ρ hb hbρ
    rwa [hbρ'] at this
  -- domination
  have hdom : ∀ ws, X ws ≤ A' B * Z ws ∨
      ∃ k, ws ∈ Bad k ∧ X ws ≤ A' (B + ((k : ℝ) + 1)) * Z ws := by
    intro ws
    have hbound : ∀ t : ℝ, (∀ x ∈ Metric.closedBall v (R * b), |G x ws - G v ws| ≤ t) →
        X ws ≤ A' t * Z ws := by
      intro t ht
      have hT : ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv p.d).symm v),
          (fun x => srcPairG p.d z r (ℓ + 1) x ws) x ≤ (fun x => srcPairG p.d z r (ℓ + 1) x ws) v + t := by
        intro x hx
        have hx' := shellSet_subset_ball ((coordEquiv p.d).symm v) hx
        rw [(coordEquiv p.d).apply_symm_apply, ← hρdef, hRb] at hx'
        have := ht x hx'
        change G x ws ≤ G v ws + t
        linarith [le_abs_self (G x ws - G v ws)]
      exact s10l_shell_pointwise (ruleVerPF D ws).toExtMetric hξ
        (fun x => srcPairG p.d z r (ℓ + 1) x ws) r ℓ v (h := hS ws) ha (hcpos b hb) (hcpos ρ hρ) hκ hT
    obtain ⟨T0, hT0⟩ := (isCompact_closedBall v (R * b)).exists_bound_of_continuousOn
      (((hGc ws).sub continuous_const).continuousOn :
        ContinuousOn (fun x => G x ws - G v ws) (Metric.closedBall v (R * b)))
    have hex : ∃ k : ℕ, ∀ x ∈ Metric.closedBall v (R * b), |G x ws - G v ws| ≤ B + k := by
      refine ⟨⌈T0 - B⌉₊, fun x hx => ?_⟩
      have h1 : |G x ws - G v ws| ≤ T0 := by simpa [Real.norm_eq_abs] using hT0 x hx
      have h2 := Nat.le_ceil (T0 - B)
      linarith
    by_cases h0 : ∀ x ∈ Metric.closedBall v (R * b), |G x ws - G v ws| ≤ B
    · exact Or.inl (hbound B h0)
    · right
      have hnspec := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h
        apply h0
        intro x hx
        have := hnspec x hx
        rw [h] at this
        simpa using this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hkmin : ¬ ∀ x ∈ Metric.closedBall v (R * b), |G x ws - G v ws| ≤ B + k :=
        Nat.find_min hex (by omega)
      refine ⟨k, ?_, ?_⟩
      · push Not at hkmin
        obtain ⟨x, hx, hlt⟩ := hkmin
        exact ⟨x, hx, hlt⟩
      · refine hbound _ fun x hx => ?_
        have := hnspec x hx
        rw [hk] at this
        push_cast at this
        linarith
  have hlayer := s10l_layer_bound (srcP) X Z hZm (A' B) (fun k => A' (B + ((k : ℝ) + 1)))
    Bad hdom
  -- the bad events
  have hbad : ∀ k : ℕ, (srcP) (Bad k) ≤ ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) := by
    intro k
    exact htail ⟨b, hb⟩ G hGc hGW v R (k : ℝ) hR0 (Nat.cast_nonneg k)
  -- the second moment of `Z`
  have hU4 : ∫⁻ ws, U ws ^ (4 * a) ∂srcP ≤ M2 := by
    set φ : SrcΩ → ℝ := fun w => Real.exp (4 * a * ξ *
      (G v w - HigherDimLQGMetric.sphereAvg (S11.srcH p.d w) ρ v)) with hφ
    have hφm : Measurable φ := Real.measurable_exp.comp (measurable_const.mul ((hGm v).sub
      ((HigherDimLQGMetric.measurable_sphereAvg_left ρ v).comp (S11.srcH_measurable p.d))))
    have e : ∀ ws, U ws ^ (4 * a) = ENNReal.ofReal (φ ws) := fun ws => by
      simp only [hU, hφ, hhS]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2
      ring
    simp only [e]
    obtain ⟨hint, hle⟩ := hinc ⟨b, hb⟩ ⟨ρ, hρ⟩ hbρ v G hGc hGm hGW (4 * a * ξ) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hr2 : (⟨ρ, hρ⟩ : Scale).1 / (⟨b, hb⟩ : Scale).1 = 2 := hρb
    rw [hr2] at hle
    exact hle
  have hZ2 : ∫⁻ ws, Z ws ^ (2 : ℝ) ∂srcP ≤ M2 ^ (1 / 2 : ℝ) * M1 ^ (1 / 2 : ℝ) := by
    have e : ∀ ws, Z ws ^ (2 : ℝ) = (fun ws => U ws ^ (2 * a)) ws * (fun ws => Y3 ws ^ (2 * a)) ws := by
      intro ws
      simp only [hZ]
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm a 2]
    simp only [e]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (srcP) Real.HolderConjugate.two_two
      (hUm.aemeasurable.pow_const (2 * a)) (hY3m.pow_const (2 * a))
    have eU : ∀ ws, (U ws ^ (2 * a)) ^ (2 : ℝ) = U ws ^ (4 * a) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    have eY : ∀ ws, (Y3 ws ^ (2 * a)) ^ (2 : ℝ) = Y3 ws ^ (4 * a) := fun ws => by
      rw [← ENNReal.rpow_mul]; ring_nf
    simp only [eU, eY] at hcs
    refine hcs.trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hU4 (by norm_num))
      (ENNReal.rpow_le_rpow hY3mom (by norm_num))
  refine hlayer.trans ?_
  rw [hCinv]
  refine mul_le_mul' (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    (ENNReal.rpow_le_rpow hZ2 (by norm_num))
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbad k) (by norm_num))


/-- **`PairSrcInputs.hmom` with the tight profiles of two canonical rules**, every `a > 0`. -/
theorem s10l_pairHmom (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) {a : ℝ} (ha : 0 < a) :
    ∃ Cinv : ℝ≥0∞, Cinv ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r → ∀ (ℓ : ℕ) (m : Bool)
      (v : Space p.d),
      (∫⁻ ω, (ENNReal.ofReal (cond m (s10lRuleProfile p E (r * rscale (ℓ + 1)))
          (s10lRuleProfile p D (r * rscale (ℓ + 1)))) /
        shellCrossOpt (toSpace (cond m (ruleVerPF E ω) (ruleVerPF D ω)).toExtMetric) p.ξ.1
          (fun x => srcPairG p.d z r (ℓ + 1) x ω) r ℓ v) ^ a ∂srcP) ≤ Cinv := by
  obtain ⟨C1, hC1, h1⟩ := s10l_ruleHmom hd H est hD ha
  obtain ⟨C2, hC2, h2⟩ := s10l_ruleHmom hd H est hE ha
  refine ⟨max C1 C2, (max_lt hC1.lt_top hC2.lt_top).ne, fun z r hr ℓ m v => ?_⟩
  cases m
  · exact (h1 z r hr ℓ v).trans (le_max_left _ _)
  · exact (h2 z r hr ℓ v).trans (le_max_right _ _)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_shell_pointwise
#print axioms PositiveQMetric.S14.s10l_srcHmom
#print axioms PositiveQMetric.S14.s10l_ruleHmom
#print axioms PositiveQMetric.S14.s10l_pairHmom
