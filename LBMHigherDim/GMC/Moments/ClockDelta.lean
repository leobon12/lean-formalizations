import LBMHigherDim.GMC.Moments.ClockAnnulus
import LBMHigherDim.GMC.Moments.ClockNeg

/-!
# The clock of a piece in an annulus (blueprint L1B, Lemma L1B.9 (a))

For `ρ = 2^{−n}` and the piece `[T, T + ℓ]` of `ClockAnnulus.lean`, `Δ_n = F_{T+ℓ} − F_T`:
* `IsGMCLimitOf.integral_exp_neg_annulus_le`: Kahane along the piece (one piece, `r = ρ/4`), at the level
  `δ = 2^{−(j+n+3)}`, for a fixed good path;
* `IsGMCLimitOf.laplace_annulus_le`: integrated over the path (`lintegral_annS`) and `δ → 0`:
  `E e^{−sΔ_n} ≤ ∫ E e^{−s κ r² e^{w − v_n/2} Y} dN(0, v_n)(w)`, `Y = F_{τ_{1/2}}`, `v_n = β log(1/r) + c₀`;
* `lintegral_annulusClock_rpow_neg_le` (LBM measure): `E Δ_n^{−q} ≤ C_q A_q^n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Δ_n = F_{T+ℓ} − F_T` (real parts). -/
noncomputable def annClock (ν : Measure (Euc d)) (n : ℕ) (b : BrownianPath d) : ℝ :=
  (pcafClock ν b (annT n b + annL n b)).toReal - (pcafClock ν b (annT n b)).toReal

theorem dyadic_div_annR (n j : ℕ) : ((1 / 2 : ℝ) ^ (j + n + 3)) / ((annR n : ℝ≥0) : ℝ) = (1 / 2) ^ (j + 1) := by
  rw [coe_annR, show j + n + 3 = (j + 1) + n + 2 by ring, pow_add, pow_add]
  field_simp
  norm_num

theorem annL_div (n : ℕ) (b : BrownianPath d) :
    annL n b / annR n ^ 2 = (exitBall (1 / 2) (annS n b)).toNNReal := by
  rw [annL, mul_div_cancel_left₀ _ (pow_ne_zero 2 (annR_pos n).ne')]

section PerPath

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Lemma L1B.9 (a), one piece at the level `δ = 2^{−(j+n+3)}`, along a fixed good path**. -/
theorem IsGMCLimitOf.integral_exp_neg_annulus_le (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (n : ℕ) (b : BrownianPath d), GoodAnn n b → ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀ →
        ∫ ω, Real.exp (-(s * GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + n + 3)) (annW n b) (annL n b))) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
            halfClockApprox (μ (p.1 0)) (j + 1) (annS n b))))
            ∂((Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v)) := by
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.integral_exp_neg_clockApprox_pieces_le hX hlf
  refine ⟨c₀, κ, hc₀, hκ, fun n b hb j s hs v hv => ?_⟩
  have hδ : (0 : ℝ) < (1 / 2) ^ (j + n + 3) := by positivity
  have hδr : ((1 / 2 : ℝ) ^ (j + n + 3)) ≤ ((annR n : ℝ≥0) : ℝ) / 2 := by
    rw [coe_annR, show j + n + 3 = j + (n + 3) by ring, pow_add]
    have : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) < (1 / 2) ^ (n + 3) := by positivity
    calc (1 / 2 : ℝ) ^ j * (1 / 2) ^ (n + 3) ≤ 1 * (1 / 2) ^ (n + 3) := by gcongr
      _ = 1 / 4 * (1 / 2) ^ n / 2 := by ring
  have hr1 : annR n ≤ 1 := by unfold annR; exact pow_le_one₀ (by norm_num) (by norm_num)
  have h := H 1 ![annZ n b] (fun i => by
      fin_cases i
      simp only [Fin.zero_eta, Matrix.cons_val_fin_one]
      have h1 := hb.norm_annZ_le
      have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (annR n) (annR_pos n) hr1
    (fun i k hik => absurd (Subsingleton.elim i k) hik)
    ![annW n b] ![annL n b] (fun i => by fin_cases i; exact fun s hs => hb.norm_le_of_le_annL hs)
    ((1 / 2) ^ (j + n + 3)) hδ hδr s hs v hv
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one] at h
  rw [dyadic_div_annR, annL_div] at h
  exact h

end PerPath

/-! ### Measurability and the law of the rescaled piece -/

theorem measurable_annT (n : ℕ) : Measurable (annT (d := d) n) :=
  ENNReal.measurable_toNNReal.comp (isStoppingTime_exitBall (d := d) (3 / 4 * (1 / 2) ^ n)).measurable'

theorem measurable_annW (n : ℕ) : Measurable (annW (d := d) n) :=
  measurable_shiftPath_toNNReal (isStoppingTime_exitBall (d := d) (3 / 4 * (1 / 2) ^ n)).measurable'

theorem measurable_annL (n : ℕ) : Measurable (annL (d := d) n) :=
  measurable_const.mul (ENNReal.measurable_toNNReal.comp ((PCAF.measurable_exitBall (1 / 2)).comp (measurable_annS n)))

theorem map_annS (hd : 2 ≤ d) (n : ℕ) : (bm (0 : Euc d)).map (annS n) = bm 0 := by
  ext S hS
  rw [Measure.map_apply (measurable_annS n) hS, ← lintegral_indicator_one ((measurable_annS n) hS),
    ← lintegral_indicator_one hS]
  exact lintegral_annS hd n (measurable_one.indicator hS)

theorem integral_annS (hd : 2 ≤ d) (n : ℕ) {f : BrownianPath d → ℝ} (hf : Measurable f) :
    ∫ b, f (annS n b) ∂(bm 0) = ∫ ω, f ω ∂(bm 0) := by
  rw [← integral_map (measurable_annS n).aemeasurable hf.aestronglyMeasurable, map_annS hd n]

section Family

variable {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}

theorem measurable_pcafClock_family_time (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x))
    {τ : BrownianPath d → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun q : X × BrownianPath d => pcafClock (M q.1) q.2 (τ q.2) := by
  show Measurable fun q : X × BrownianPath d =>
    limsup (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox (M q.1) ((1 / 2) ^ k) q.2 (τ q.2))) atTop
  exact Measurable.limsup fun k => ((measurable_clockApprox_family_time hM hlf (GMCTilings.dyadic_pos k)).comp
    (measurable_id.prodMk (hτ.comp measurable_snd))).ennreal_ofReal

theorem measurable_annClock_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) (n : ℕ) :
    Measurable fun q : X × BrownianPath d => annClock (M q.1) n q.2 :=
  (measurable_pcafClock_family_time hM hlf ((measurable_annT n).add (measurable_annL n))).ennreal_toReal.sub
    (measurable_pcafClock_family_time hM hlf (measurable_annT n)).ennreal_toReal

theorem measurable_annApprox_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    Measurable fun q : X × BrownianPath d => GMCTilings.clockApprox (M q.1) δ (annW n q.2) (annL n q.2) :=
  (measurable_clockApprox_family_time hM hlf hδ).comp
    ((measurable_fst.prodMk ((measurable_annW n).comp measurable_snd)).prodMk ((measurable_annL n).comp measurable_snd))

end Family

/-- On `ClockExists` and a good path, the mollified piece clocks converge to `Δ_n`. -/
theorem GoodAnn.tendsto_annApprox {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {n : ℕ} {b : BrownianPath d}
    (hex : GMCTilings.ClockExists ν b) :
    Tendsto (fun j : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ (j + n + 3)) (annW n b) (annL n b)) atTop
      (𝓝 (annClock ν n b)) := by
  have hsub : Tendsto (fun j : ℕ => j + n + 3) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  have h1 := (tendsto_clockApprox_pcafClock hex (annT n b + annL n b)).comp hsub
  have h2 := (tendsto_clockApprox_pcafClock hex (annT n b)).comp hsub
  refine (h1.sub h2).congr fun j => ?_
  simp only [Function.comp]
  rw [GMCTilings.clockApprox_add ν (GMCTilings.dyadic_pos _) b (annT n b) (annL n b)]
  simp [annW]

/-! ### Integration over the path and `δ → 0` -/

/-- `∫ g(x_0) d(P'^{Fin 1}) = ∫ g dP'`. -/
theorem integral_pi_fin_one {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {g : Ω' → ℝ} (hg : Measurable g) : ∫ x, g (x 0) ∂(Measure.pi fun _ : Fin 1 => P') = ∫ ω, g ω ∂P' := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 => P') 0
  have hmap : (Measure.pi fun _ : Fin 1 => P').map (fun x => x 0) = P' := hmp.map_eq
  have h := integral_map (μ := Measure.pi fun _ : Fin 1 => P') (φ := fun x : Fin 1 → Ω' => x 0)
    (measurable_pi_apply 0).aemeasurable (f := g) (by rw [hmap]; exact hg.aestronglyMeasurable)
  rw [hmap] at h
  exact h.symm

/-- `∫ L_{Y_{j+1}}(a(w)) dN(w) → ∫ L_Y(a(w)) dN(w)` along an a.s. convergent sequence. -/
theorem tendsto_integral_laplace_comp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yk : ℕ → Ω' → ℝ} {Y : Ω' → ℝ} (hYk : ∀ k, Measurable (Yk k)) (hYk0 : ∀ k ω, 0 ≤ Yk k ω)
    (hlim : ∀ᵐ ω ∂P', Tendsto (fun k => Yk k ω) atTop (𝓝 (Y ω))) {N : Measure ℝ} [IsProbabilityMeasure N]
    {a : ℝ → ℝ} (ham : Measurable a) (ha0 : ∀ w, 0 ≤ a w) :
    Tendsto (fun j : ℕ => ∫ w, laplace P' (Yk (j + 1)) (a w) ∂N) atTop (𝓝 (∫ w, laplace P' Y (a w) ∂N)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => ((measurable_laplace (hYk (j + 1))).comp ham).aestronglyMeasurable)
    (integrable_const 1) (fun j => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (laplace_nonneg _)]
    exact laplace_le_one (hYk0 (j + 1)) (ha0 w)
  · exact (tendsto_laplace_of_ae hYk hYk0 hlim (ha0 w)).comp (tendsto_add_atTop_nat 1)

section Annealed

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Lemma L1B.9 (a) in Laplace form**: `E e^{−sΔ_n} ≤ ∫ E e^{−s κ r² e^{w − v/2} Y} dN(0, v)(w)` under `P ⊗ P_0`,
`Y = F_{τ_{1/2}}`, `r = 2^{−(n+2)}`, `v = β log(1/r) + c₀`. -/
theorem IsGMCLimitOf.laplace_annulus_le (hd : 2 ≤ d) (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ)
    (hex : ∀ᵐ q ∂(P.prod (bm 0)), GMCTilings.ClockExists (μ q.1) q.2) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀ →
        laplace (P.prod (bm 0)) (fun q => annClock (μ q.1) n q.2) s ≤
          ∫ w, laplace (P.prod (bm 0)) (fun q => halfClock (μ q.1) q.2)
            (s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2))) ∂(gaussianReal 0 v) := by
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.integral_exp_neg_annulus_le hX hlf
  refine ⟨c₀, κ, hc₀, hκ, fun n s hs v hv => ?_⟩
  have hP : IsProbabilityMeasure P := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hYm : ∀ k, Measurable fun q : Ω × BrownianPath d => halfClockApprox (μ q.1) k q.2 :=
    fun k => measurable_halfClockApprox_family hμm hlf k
  have hY0 : ∀ k ω b, 0 ≤ halfClockApprox (μ ω) k b := fun k ω b => by
    haveI := hlf ω; exact halfClockApprox_nonneg _ _ _
  have hδ : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ (j + n + 3) := fun j => by positivity
  have hDm : ∀ j : ℕ, Measurable fun q : Ω × BrownianPath d =>
      GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2) :=
    fun j => measurable_annApprox_family hμm hlf n (hδ j)
  have hD0 : ∀ j (q : Ω × BrownianPath d),
      0 ≤ GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2) := fun j q => by
    haveI := hlf q.1; exact GMCTilings.clockApprox_nonneg _ (hδ j) _ _
  have hc0 : 0 ≤ κ * ((annR n : ℝ≥0) : ℝ) ^ 2 := by positivity
  have ha0 : ∀ w : ℝ, 0 ≤ s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2)) := fun w =>
    mul_nonneg hs (mul_nonneg hc0 (Real.exp_pos _).le)
  have ham : Measurable fun w : ℝ => s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2)) :=
    measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_id.sub_const _)))
  -- the level-`j` inequality
  have hlev : ∀ j : ℕ, laplace (P.prod (bm 0))
      (fun q => GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2)) s ≤
      ∫ w, laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 1) q.2)
        (s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2))) ∂(gaussianReal 0 v) := by
    intro j
    have hint : Integrable (fun q : Ω × BrownianPath d => Real.exp (-(s *
        GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2)))) (P.prod (bm 0)) :=
      integrable_exp_neg_of_nonneg (measurable_const.mul (hDm j)) fun q => mul_nonneg hs (hD0 j q)
    have hΨm : Measurable fun z : BrownianPath d × ((Fin 1 → Ω) × ℝ) =>
        Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (z.2.2 - v / 2) *
          halfClockApprox (μ (z.2.1 0)) (j + 1) (annS n z.1)))) := by
      have h0 : Measurable fun z : BrownianPath d × ((Fin 1 → Ω) × ℝ) =>
          halfClockApprox (μ (z.2.1 0)) (j + 1) (annS n z.1) :=
        (hYm (j + 1)).comp (f := fun z : BrownianPath d × ((Fin 1 → Ω) × ℝ) => (z.2.1 0, annS n z.1))
          (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_annS n).comp measurable_fst))
      exact Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul (Real.measurable_exp.comp
        ((measurable_snd.comp measurable_snd).sub_const _))).mul h0)).neg)
    have hΨint : Integrable (fun z : BrownianPath d × ((Fin 1 → Ω) × ℝ) =>
        Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (z.2.2 - v / 2) *
          halfClockApprox (μ (z.2.1 0)) (j + 1) (annS n z.1)))))
        ((bm 0).prod ((Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v))) := by
      refine Integrable.mono' (integrable_const 1) hΨm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hs (mul_nonneg (mul_nonneg hc0 (Real.exp_pos _).le) (hY0 _ _ _))
    have h1 : laplace (P.prod (bm 0))
        (fun q => GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2)) s =
        ∫ b, ∫ ω, Real.exp (-(s * GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + n + 3)) (annW n b) (annL n b)))
          ∂P ∂(bm 0) := integral_prod_symm _ hint
    have h2 := integral_mono_ae hint.integral_prod_right hΨint.integral_prod_left
      ((ae_goodAnn hd).mono fun b hb => H n b (hb n) j s hs v hv)
    have h3 := integral_integral_swap (μ := bm (0 : Euc d))
      (ν := (Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v))
      (f := fun b p => Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
          halfClockApprox (μ (p.1 0)) (j + 1) (annS n b))))) hΨint
    rw [h1]
    refine h2.trans (le_of_eq ?_)
    rw [h3]
    -- the law of the rescaled piece, then the single copy
    have h4 : ∀ p : (Fin 1 → Ω) × ℝ, ∫ b, Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
        halfClockApprox (μ (p.1 0)) (j + 1) (annS n b)))) ∂(bm 0) =
        ∫ b, Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (p.2 - v / 2)) *
          halfClockApprox (μ (p.1 0)) (j + 1) b)) ∂(bm 0) := by
      intro p
      have hm : Measurable fun b => Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
          halfClockApprox (μ (p.1 0)) (j + 1) b))) :=
        Real.measurable_exp.comp ((measurable_const.mul (measurable_const.mul
          ((hYm (j + 1)).comp (measurable_const.prodMk measurable_id)))).neg)
      rw [integral_annS hd n hm]
      congr 1; funext b; congr 2; ring
    simp only [h4]
    have hint2 : Integrable (fun p : (Fin 1 → Ω) × ℝ => ∫ b, Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 *
        Real.exp (p.2 - v / 2)) * halfClockApprox (μ (p.1 0)) (j + 1) b)) ∂(bm 0))
        ((Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v)) := by
      have := hΨint.integral_prod_right
      refine this.congr (Eventually.of_forall fun p => ?_)
      exact h4 p
    rw [integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    have hg : Measurable fun ω : Ω => ∫ b, Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 *
        Real.exp (w - v / 2)) * halfClockApprox (μ ω) (j + 1) b)) ∂(bm 0) := by
      have hj : Measurable fun z : Ω × BrownianPath d =>
          Real.exp (-(s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2)) * halfClockApprox (μ z.1) (j + 1) z.2)) :=
        Real.measurable_exp.comp ((measurable_const.mul (hYm (j + 1))).neg)
      exact hj.stronglyMeasurable.integral_prod_right'.measurable
    rw [integral_pi_fin_one hg]
    unfold laplace
    rw [integral_prod _ (integrable_exp_neg_of_nonneg
      (F := fun q : Ω × BrownianPath d => s * (κ * ((annR n : ℝ≥0) : ℝ) ^ 2 * Real.exp (w - v / 2)) *
        halfClockApprox (μ q.1) (j + 1) q.2)
      (measurable_const.mul (hYm _)) fun q => mul_nonneg (ha0 w) (hY0 _ _ _))]
  -- the limit `j → ∞`
  have hlimD : ∀ᵐ q ∂(P.prod (bm 0)), Tendsto (fun j : ℕ =>
      GMCTilings.clockApprox (μ q.1) ((1 / 2) ^ (j + n + 3)) (annW n q.2) (annL n q.2)) atTop
      (𝓝 (annClock (μ q.1) n q.2)) := by
    filter_upwards [hex] with q hq
    haveI := hlf q.1
    exact GoodAnn.tendsto_annApprox hq
  have hL := tendsto_laplace_of_ae hDm hD0 hlimD hs
  have hlimY : ∀ᵐ q ∂(P.prod (bm 0)), Tendsto (fun k => halfClockApprox (μ q.1) k q.2) atTop
      (𝓝 (halfClock (μ q.1) q.2)) := hex.mono fun q h => tendsto_halfClockApprox h
  have hR := tendsto_integral_laplace_comp (P' := P.prod (bm 0))
    (Yk := fun k (q : Ω × BrownianPath d) => halfClockApprox (μ q.1) k q.2) hYm (fun k q => hY0 k q.1 q.2) hlimY
    (N := gaussianReal 0 v) ham ha0
  exact le_of_tendsto_of_tendsto' hL hR hlev

end Annealed

end LBMHigherDim
