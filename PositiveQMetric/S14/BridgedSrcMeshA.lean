import PositiveQMetric.S14.BridgedSrcGerm

/-!
# SV-14.11–14 on rational annuli with the coarse fields required only there

`meshCoreEventBound_of_steps_onA`, `meshCoreEventBound_of_literal_labels_onA`: the `_on` chain of
`BridgedRational.lean` with the mesh coarse fields (continuity, measurability, white-noise
identification, weight continuity) and the fine shell inverse moments required only for the
annuli of the family `A`. For `A = RatDyadic` the radii are positive dyadics, so the coarse
fields need to exist only at positive scales (`src_replica_fullMixedEventBoundOnA`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

open Bridges Classical

set_option maxHeartbeats 1600000 in
theorem meshCoreEventBound_of_steps_onA {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a T C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hT : 0 < T) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ q, ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    -- the coarse fields of the annulus `(z,r)`, at mesh scales `r 2^-n`
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.11: the §3 hypotheses on the upper fine good-edge labels
    (GoodEv : (Fin d → ℝ) → ℝ → ℕ → Zd d → Set Ω)
    (R N : ℕ) (ε θ : ℝ≥0∞) (hθ : θ ≤ 1)
    (hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hmG : ∀ z r m a, MeasurableSet (GoodEv z r m a))
    (hmN : ∀ z r m a, MeasurableSet (niceEvent (GoodEv z r) m a))
    (hεG : ∀ z r m a, P (GoodEv z r m a)ᶜ ≤ ε)
    (hεN : ∀ z r m a, P (niceEvent (GoodEv z r) m a)ᶜ ≤ ε)
    (hPBG : ∀ z r, A z r → ∀ m, ProductBound P (fun a => (GoodEv z r m a)ᶜ) R)
    (hPBN : ∀ z r, A z r → ∀ m, ProductBound P (fun a => (niceEvent (GoodEv z r) m a)ᶜ) R)
    (hNG : ∀ z r m a ω, ω ∉ GoodEv z r m a → WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (hNN : ∀ z r m a ω, ω ∉ niceEvent (GoodEv z r) m a →
      WithinInf ((N * 2 ^ m : ℕ) : ℤ) a 0)
    (hedge : ∀ z r ω m a, ω ∈ GoodEv z r m a →
      (fun i => z i + r * latPt (rscale m) a i) ∈ workingAnnulus z r →
      ∀ a', LAdj a a' →
        (E ω).toExtMetric.weightedDistOn (fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω))
          {y | ‖y - (fun i => z i + r * latPt (rscale m) a i)‖ < 2 * r * rscale m}
          ((fun i => z i + r * latPt (rscale m) a i),
            (fun i => z i + r * latPt (rscale m) a' i)) ≤
          ENNReal.ofReal (T * cE (r * rscale m)))
    -- SV-14.10: inverse moments of the fine shell crossings, uniform in the cell
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- global deterministic constants, fixed before the annulus
  set α : ℝ := τ * Real.log 2 / (2 * ξ) with hα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαpos : 0 < α := by positivity
  have hsd : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  set A : ℝ := 69 * Real.sqrt d + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  set Cup : ℝ := 2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T with hCup
  have hCup0 : 0 ≤ Cup := by positivity
  set κ : ℝ := 3 * Real.sqrt d + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith
  obtain ⟨Cτ, hCτ, tailLow, htailLow, Nlow, hlow⟩ := lower_mesh_charges hW K hξ hτ ha hdecay
    2 A hA1 ((9 : ℝ≥0∞) ^ d) (by simp) Cinv hCinv Cup Cprof hCup0 hCprof
  obtain ⟨Lup, hup⟩ := upper_mesh_links hd
  obtain ⟨Lcore, hcore⟩ := mesh_core_connects_representatives hd 2
  obtain ⟨cmom, hcmom⟩ := core_increment_sum_moment hW K h hsph hκ1 hξ
  refine ⟨Cτ, hCτ, fun p hp => ?_⟩
  set upTail : ℕ → ℝ := fun L => (2 * (2 * (N : ℝ) + 1) ^ d) *
    ∑' m : ℕ, if L - 1 ≤ m then meshTailWeight d m else 0 with hupTail
  have hupT : Tendsto upTail atTop (𝓝 0) := by
    simpa only [mul_zero] using (meshTail_tendsto_zero d).const_mul (2 * (2 * (N : ℝ) + 1) ^ d)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hupT.eventually (Iic_mem_nhds (half_pos hp)))
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.mp (htailLow.eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hp))))
  refine ⟨max (max (max Lup Lcore) (max Nlow Lm)) (max (max L₂ L₃) 5), fun L₀ hL₀ => ?_⟩
  have hLup : Lup ≤ L₀ := by omega
  have hLcore : Lcore ≤ L₀ := by omega
  have hNlow : max Nlow Lm ≤ L₀ := by omega
  have hL2 : L₂ ≤ L₀ := by omega
  have hL3 : L₃ ≤ L₀ := by omega
  have hL5 : 5 ≤ L₀ := by omega
  set C₁ : ℝ := 4 * (d : ℝ) * (7 : ℝ) ^ d * T with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set Cz : ℝ := C₁ * (2 : ℝ) ^ (d * L₀) * (C₀ * (2 : ℝ) ^ L₀) *
    Real.exp (cmom * ((L₀ : ℝ) + 1)) with hCz
  refine ⟨Cz, fun z r hA hr => ?_⟩
  -- the annulus objects
  let e := coordEquiv d
  let Glow : ℕ → Space d → Ω → ℝ := fun ℓ => G z r (ℓ + 1)
  let σ : ℕ → Scale := fun ℓ => ⟨r * rscale (ℓ + 1), mul_pos hr (rscale_pos _)⟩
  let cells : ℕ → Finset (Space d) := fun ℓ => (relevantCenters z r ℓ).image e
  have hcount : ∀ n, ((cells n).card : ℝ≥0∞) ≤
      (9 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * n)) :=
    fun n => by
      have h1 : (cells n).card ≤ (relevantCenters z r n).card := Finset.card_image_le
      exact le_trans (by exact_mod_cast h1) (card_relevantCenters_le z r n)
  let M : Bool → Ω → ExtMetric (Space d) := fun m ω => toSpace (cond m (E ω) (D ω)).toExtMetric
  let U : ℕ → Space d → Set (Space d) := fun ℓ v => shellSet (r * rscale ℓ) (e.symm v)
  let Ain : ∀ ℓ v, Set (U ℓ v) := fun ℓ v => shellIn (r * rscale ℓ) (e.symm v)
  let Bout : ∀ ℓ v, Set (U ℓ v) := fun ℓ v => shellOut (r * rscale ℓ) (e.symm v)
  let c : Bool → ℕ → ℝ := fun m ℓ => cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))
  have hc : ∀ m ℓ, 0 < c m ℓ := by
    intro m ℓ
    cases m
    · exact hcD _ (mul_pos hr (rscale_pos _))
    · exact hcE _ (mul_pos hr (rscale_pos _))
  have hU : ∀ ℓ v, U ℓ v ⊆ Metric.closedBall v ((σ ℓ).1 * (A * (1 + (ℓ : ℝ)) ^ 2)) := by
    intro ℓ v y hy
    have h1 := shellSet_subset_ball (d := d) (ρ := r * rscale ℓ) (e.symm v) hy
    refine Metric.closedBall_subset_closedBall ?_ h1
    have hrs := rscale_double_succ ℓ
    have hp : 1 ≤ (1 + (ℓ : ℝ)) ^ 2 := by nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    have hpos : 0 < r * rscale (ℓ + 1) := mul_pos hr (rscale_pos _)
    change 2 * Real.sqrt d * (r * rscale ℓ) ≤ r * rscale (ℓ + 1) * (A * (1 + (ℓ : ℝ)) ^ 2)
    rw [hrs]
    have hA' : 4 * Real.sqrt d ≤ A * (1 + (ℓ : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hR : 0 < cE r / cD r := div_pos (hcE r hr) (hcD r hr)
  obtain ⟨evLow, hPlow, hLowω⟩ := hlow M cells hcount σ Glow (fun n ω => hGc z r hA (n + 1) ω)
    (fun n x => hGa z r hA (n + 1) x) (fun m n ω => hcont z r hA m (n + 1) ω) U Ain Bout hU c hc Lm
    (fun m ℓ v => hY z r hA m ℓ v) (fun ℓ hℓ m v _ => hmom z r hA hr ℓ hℓ m v) (cE r / cD r) hR
    (fun ℓ => hprofR r hr ℓ) L₀ hNlow
  obtain ⟨evUp, _, hPup, hsmallUp, hlinks⟩ := hup P (fun ω => (E ω).toExtMetric) (GoodEv z r)
    (hmG z r) (hmN z r) R N ε θ hθ hεθ h3 (hεG z r) (hεN z r) (hPBG z r hA) (hPBN z r hA)
    (hNG z r) (hNN z r) z r T hr hT (fun n => cE (r * rscale n))
    (fun n => hcE _ (mul_pos hr (rscale_pos n))) ξ (fun ω n y => G z r n (e y) ω)
    (fun _ m _ => α * m) (workingAnnulus z r) subset_rfl (hedge z r) L₀ hLup
  -- the core envelope (13.7)
  let ez := e z
  let S : Ω → ℝ := fun ω => ⨆ x : Metric.closedBall ez (κ * r), |G z r L₀ x ω - G z r L₀ ez ω|
  let Y : Ω → ℝ := fun ω => G z r L₀ ez ω - HigherDimLQGMetric.sphereAvg (h ω) r ez
  let Kc : ℝ := C₁ * (2 : ℝ) ^ (d * L₀) * (cE (r * rscale L₀) / cE r)
  let Z : Ω → ℝ := fun ω => Kc * Real.exp (ξ * (S ω + Y ω))
  obtain ⟨hSm, hSmom⟩ := hcmom L₀ ⟨r, hr⟩ ez (G z r L₀) (hGc z r hA L₀) (hGm z r hA L₀) (hGa z r hA L₀)
  have hKc0 : 0 ≤ Kc := by
    have := hcE (r * rscale L₀) (mul_pos hr (rscale_pos _))
    have := hcE r hr
    positivity
  have hKc : Kc ≤ C₁ * (2 : ℝ) ^ (d * L₀) * (C₀ * (2 : ℝ) ^ L₀) := by
    have hratio : cE (r * rscale L₀) / cE r ≤ C₀ * (2 : ℝ) ^ L₀ := by
      have hs : 0 < r * rscale L₀ := mul_pos hr (rscale_pos _)
      have hsr : r * rscale L₀ ≤ r := by
        have : rscale L₀ ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      refine (hprofE _ r hs hsr).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      rw [show r * rscale L₀ / r = rscale L₀ by field_simp]
      exact rscale_rpow_le L₀ (by nlinarith [mul_pos hξ hQ])
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  refine ⟨coreMenu z r L₀, core_menu_subset z hr L₀, fun q _ => hns q, Z, ?_, ?_,
    evUp ∩ evLow, ?_, ?_⟩
  · -- measurability of the envelope
    have hY : Measurable Y := (hGm z r hA L₀ ez).sub (HigherDimLQGMetric.Measurable.sphereAvg hh r ez)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      (Real.measurable_exp.comp_aemeasurable ((hSm.add hY.aemeasurable).const_mul ξ)))
  · -- its first moment
    calc ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal Kc * ENNReal.ofReal (Real.exp (ξ * (S ω + Y ω))) ∂P :=
          lintegral_congr fun ω => ENNReal.ofReal_mul hKc0
      _ = ENNReal.ofReal Kc * ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * (S ω + Y ω))) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (Real.exp (cmom * ((L₀ : ℝ) + 1))) :=
          mul_le_mul' le_rfl hSmom
      _ ≤ ENNReal.ofReal Cz := by
          rw [← ENNReal.ofReal_mul hKc0, hCz]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKc (Real.exp_pos _).le)
  · -- failure probability
    have hup' : P evUpᶜ ≤ ENNReal.ofReal (p / 2) := by
      have h1 : P evUpᶜ = ENNReal.ofReal (P evUpᶜ).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (hPup.trans (hL₂ L₀ hL2))
    have hlow' : P evLowᶜ ≤ ENNReal.ofReal (p / 2) := hPlow.trans (hL₃ L₀ hL3)
    rw [compl_inter]
    calc P (evUpᶜ ∪ evLowᶜ) ≤ P evUpᶜ + P evLowᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) := add_le_add hup' hlow'
      _ = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · rintro ω ⟨hωU, hωL⟩ H hZH
    -- (i) the SV-14.12 oscillation clause gives the SV-14.11 routing hypothesis
    have hosc : ∀ x : Fin d → ℝ, x ∈ testBand z r → ∀ m, L₀ ≤ m → ∀ y : Fin d → ℝ,
        ‖y - x‖ < ((3 * 2 + 11 : ℕ) : ℝ) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 * rscale (m + 1) * r →
        ξ * G z r (m + 1) (e y) ω ≤
          ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m) := by
      intro x hx m hm y hy
      set v := cellCenter z (r * rscale m) x with hv
      have hvrel : v ∈ relevantCenters z r m := cellCenter_mem_relevantCenters z hr m hx.2
      have hcell : e v ∈ cells m := Finset.mem_image_of_mem e hvrel
      have hO := (hLowω ω hωL m hm (e v) hcell).1
      have hdist := cellCenter_dist_le z (mul_pos hr (rscale_pos m)) x
      have hyv := routing_dist_le hr m hy hdist
      have hball : e y ∈ Metric.closedBall (e v) ((σ m).1 * (A * (1 + (m : ℝ)) ^ 2)) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_coordEquiv_le (y - v)
        have h2 : ‖e y - e v‖ = ‖coordEquiv d (y - v)‖ := rfl
        rw [h2]
        refine h1.trans ?_
        change Real.sqrt d * ‖y - v‖ ≤ r * rscale (m + 1) * (A * (1 + (m : ℝ)) ^ 2)
        exact (mul_le_mul_of_nonneg_left hyv hsd).trans
          (sqrt_routing_le (mul_pos hr (rscale_pos _)).le (by positivity))
      have hGy := (abs_le.mp (hO (e y) hball)).2
      have hle : G z r (m + 1) (e y) ω ≤ G z r (m + 1) (e v) ω + α * m := by
        change Glow m (e y) ω - Glow m (e v) ω ≤ α * m at hGy
        change Glow m (e y) ω ≤ Glow m (e v) ω + α * m
        linarith
      have := mul_le_mul_of_nonneg_left hle hξ.le
      rw [mul_add] at this
      exact this
    -- (ii) representatives and links (SV-14.11) at every point of the test band
    have hrep : ∀ x : Fin d → ℝ, ∃ sx : ℕ → Zd d, x ∈ testBand z r →
        (∀ m, L₀ ≤ m →
          sx m ∈ infCluster (NiceSitesOf {b | ω ∈ GoodEv z r m b}
            {b | ω ∈ GoodEv z r (m + 1) b}) ∧
          ‖(fun i => z i + r * latPt (rscale m) (sx m) i) - x‖ ≤
            ((2 : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r) ∧
        ∀ m, L₀ ≤ m →
          ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale m) (sx m) i))
              ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale (m + 1)) (sx (m + 1)) i)),
            pathLength J ≤ ENNReal.ofReal
              ((2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
                (1 + (m : ℝ)) ^ (2 * d) * cE (r * rscale (m + 1)) * Real.exp
                  (ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m))) ∧
            (∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r) ∧
            ∀ t, ‖(E ω).toExtMetric.val (J t) - x‖ <
              (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r := by
      intro x
      by_cases hx : x ∈ testBand z r
      · have hphys := phys_normalized z x hr
        have hx' : (fun i => z i + r * (e (r⁻¹ • (x - z))) i) ∈ testBand z r := by
          rw [hphys]; exact hx
        obtain ⟨sx, h1, h2⟩ := hlinks ω hωU (e (r⁻¹ • (x - z))) hx' (by
          rw [hphys]
          exact hosc x hx)
        rw [hphys] at h1 h2
        exact ⟨sx, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hx⟩
    choose sx hsx using hrep
    have hJ : ∀ x (hx : x ∈ testBand z r) m (_hm : L₀ ≤ m),
        ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale m) (sx x m) i))
            ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale (m + 1)) (sx x (m + 1)) i)),
          pathLength J ≤ ENNReal.ofReal
            ((2 * ((10 * 2 + 27 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (2 * d) * T) *
              (1 + (m : ℝ)) ^ (2 * d) * cE (r * rscale (m + 1)) * Real.exp
                (ξ * G z r (m + 1) (e (cellCenter z (r * rscale m) x)) ω + ξ * (α * m))) ∧
          (∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r) ∧
          ∀ t, ‖(E ω).toExtMetric.val (J t) - x‖ <
            (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 * rscale m * r :=
      fun x hx m hm => (hsx x hx).2 m hm
    choose Jf hJf using hJ
    -- (iii) the core at depth L₀ (SV-14.13)
    have hfin : ({a | ω ∈ GoodEv z r L₀ a})ᶜ.Finite :=
      (withinInf_origin_finite ((N * 2 ^ L₀ : ℕ) : ℤ)).subset fun a ha => hNG z r L₀ a ω ha
    have hsm := (hsmallUp ω hωU L₀ (by omega)).1
    have hGV : ∀ y ∈ workingAnnulus z r,
        ξ * G z r L₀ (e y) ω ≤ ξ * (G z r L₀ ez ω + S ω) := by
      intro y hy
      have hball : e y ∈ Metric.closedBall ez (κ * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := norm_coordEquiv_le (y - z)
        have hyz : ‖y - z‖ < 3 * r := hy.2
        calc ‖e y - ez‖ = ‖coordEquiv d (y - z)‖ := rfl
          _ ≤ Real.sqrt d * ‖y - z‖ := h1
          _ ≤ Real.sqrt d * (3 * r) := mul_le_mul_of_nonneg_left hyz.le hsd
          _ ≤ κ * r := by rw [hκ]; nlinarith
      have h := abs_sub_le_iSup_closedBall (fun x => G z r L₀ x ω) (hGc z r hA L₀ ω) ez hball
      have h' := (abs_le.mp h).2
      have : G z r L₀ (e y) ω ≤ G z r L₀ ez ω + S ω := by
        change G z r L₀ (e y) ω - G z r L₀ ez ω ≤ S ω at h'
        linarith
      exact mul_le_mul_of_nonneg_left this hξ.le
    obtain ⟨mass, hmass, hconn⟩ := hcore L₀ hLcore (E ω).toExtMetric
      {a | ω ∈ GoodEv z r L₀ a} {a | ω ∈ GoodEv z r (L₀ + 1) a} hfin hsm z r T
      (cE (r * rscale L₀)) hr hT (hcE _ (mul_pos hr (rscale_pos _))) ξ
      (fun y => G z r L₀ (e y) ω) (ξ * (G z r L₀ ez ω + S ω)) hGV
      (fun a ha hnode a' hadj => hedge z r ω L₀ a ha hnode a' hadj)
    -- (iv) the core cost is at most `H R_r sᴰ_r(z)` when `Z ≤ H`
    have hcost : mass ≤ ENNReal.ofReal (H * (cE r / cD r) *
        (cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z)))) := by
      refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
      exact core_cost_le (hcE r hr) (hcD r hr) hZH
    -- (v) the realization
    have hband_V : ∀ x, x ∈ testBand z r → x ∈ workingAnnulus z r :=
      fun x hx => testBand_subset_workingAnnulus z hr hx
    have hcoreconn : ∀ x (hx : x ∈ testBand z r) x' (hx' : x' ∈ testBand z r),
        sx x L₀ ∈ coreMenuIndices d L₀ ∧ sx x' L₀ ∈ coreMenuIndices d L₀ ∧
        ∃ J : Path ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale L₀) (sx x L₀) i))
            ((E ω).toExtMetric.pt (fun i => z i + r * latPt (rscale L₀) (sx x' L₀) i)),
          pathLength J ≤ mass ∧ ∀ t, (E ω).toExtMetric.val (J t) ∈ workingAnnulus z r := by
      intro x hx x' hx'
      obtain ⟨hu, hux⟩ := (hsx x hx).1 L₀ le_rfl
      obtain ⟨hu', hux'⟩ := (hsx x' hx').1 L₀ le_rfl
      have hclose : ∀ y (u : Zd d), ‖(fun i => z i + r * latPt (rscale L₀) u i) - y‖ ≤
          ((2 : ℝ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀ * r →
          ‖WithLp.ofLp (latPt (rscale L₀) u) - r⁻¹ • (y - z)‖ ≤
            ((2 : ℕ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀ := by
        intro y u hyu
        rw [norm_phys_sub z y (WithLp.ofLp (latPt (rscale L₀) u)) hr] at hyu
        push_cast
        have : r * ‖WithLp.ofLp (latPt (rscale L₀) u) - r⁻¹ • (y - z)‖ ≤
            r * (((2 : ℝ) + 2) * (1 + (L₀ : ℝ)) ^ 2 * rscale L₀) := by linarith
        exact le_of_mul_le_mul_left this hr
      exact hconn _ _ _ _ (normalized_mem_testBand hr hx) (normalized_mem_testBand hr hx')
        hu hu' (hclose x _ hux) (hclose x' _ hux')
    have hρ5 : ∀ k, r * rscale (L₀ + k) ≤ r / 32 := by
      intro k
      have h1 : rscale (L₀ + k) ≤ rscale 5 := by
        unfold rscale
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : rscale 5 = 1 / 32 := by unfold rscale; norm_num
      rw [h2] at h1
      calc r * rscale (L₀ + k) ≤ r * (1 / 32) := mul_le_mul_of_nonneg_left h1 hr.le
        _ = r / 32 := by ring
    have hlowerM : ∀ (m : Bool) (k : ℕ) (i : Fin d → ℤ) (Pc : ℝ → Fin d → ℝ) (a b : ℝ),
        (cond m (E ω) (D ω)).toExtMetric.IsCurve Pc a b →
        ‖Pc a - meshCenter z (r * rscale (L₀ + k)) i‖ = r * rscale (L₀ + k) →
        ‖Pc b - meshCenter z (r * rscale (L₀ + k)) i‖ = 2 * (r * rscale (L₀ + k)) →
        MapsTo Pc (Icc a b) (testBand (meshCenter z (r * rscale (L₀ + k)) i) (r * rscale (L₀ + k))) →
        meshCenter z (r * rscale (L₀ + k)) i ∈ relevantCenters z r (L₀ + k) →
        ENNReal.ofReal (lowerShellCharge (L₀ + k) τ (c m (L₀ + k)) ξ
          (Glow (L₀ + k) (e (meshCenter z (r * rscale (L₀ + k)) i)) ω)
          (τ * Real.log 2 / (2 * ξ) * ((L₀ + k : ℕ) : ℝ))) ≤
          (cond m (E ω) (D ω)).toExtMetric.len Pc a b := by
      intro m k i Pc a b hP h0 h1 hmaps hrel
      have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
        Finset.mem_image_of_mem e hrel
      have hPU : MapsTo (e ∘ Pc) (Icc a b)
          (U (L₀ + k) (e (meshCenter z (r * rscale (L₀ + k)) i))) :=
        fun t ht => ⟨Pc t, hmaps ht, rfl⟩
      have hl := (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.1 m (e ∘ Pc) a b
        (toSpace_isCurve _ hP) hPU h0 h1
      rwa [toSpace_len] at hl
    refine ⟨{
      ρ_mem := fun k => ⟨mul_pos hr (rscale_pos _), hρ5 k⟩
      U := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        upperLinkCharge d ℓ Cup (c true ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      LD := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        lowerShellCharge ℓ τ (c false ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      LE := fun ℓ v => if v ∈ relevantCenters z r ℓ then
        lowerShellCharge ℓ τ (c true ℓ) ξ (Glow ℓ (e v) ω) (τ * Real.log 2 / (2 * ξ) * ℓ)
        else 0
      U_nonneg := ?_
      ratioD := ?_
      ratioE := ?_
      lowerD := ?_
      lowerE := ?_
      rep := fun ℓ x => fun i => z i + r * latPt (rscale ℓ) (sx x ℓ) i
      link := fun k x hx => Jf x hx (L₀ + k) (Nat.le_add_right _ _)
      link_len := ?_
      link_V := fun k x hx t => (hJf x hx (L₀ + k) (Nat.le_add_right _ _)).2.1 t
      radius := fun k => (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + ((L₀ + k : ℕ) : ℝ)) ^ 2 *
        rscale (L₀ + k) * r
      radius_tendsto := ?_
      link_near := ?_
      rep_tendsto := ?_
      rep_menu := ?_
      menu_V := core_menu_subset z hr L₀
      core := ?_ }⟩
    · intro k i
      split_ifs
      · have hc1 := hc true (L₀ + k)
        unfold upperLinkCharge
        positivity
      · exact le_rfl
    · intro k i
      split_ifs with hrel
      · have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
          Finset.mem_image_of_mem e hrel
        have hr' := (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.2.1
        calc _ ≤ _ := hr'
          _ = _ := by ring
      · simp
    · intro k i
      split_ifs with hrel
      · have hcell : e (meshCenter z (r * rscale (L₀ + k)) i) ∈ cells (L₀ + k) :=
          Finset.mem_image_of_mem e hrel
        exact (hLowω ω hωL (L₀ + k) (Nat.le_add_right _ _) _ hcell).2.2.2
      · simp
    · intro k i P' a b hP _ _ h0 h1 hmaps
      split_ifs with hrel
      · exact hlowerM false k i P' a b hP h0 h1 hmaps hrel
      · simp
    · intro k i P' a b hP _ _ h0 h1 hmaps
      split_ifs with hrel
      · exact hlowerM true k i P' a b hP h0 h1 hmaps hrel
      · simp
    · intro k x hx
      have hrel := cellCenter_mem_relevantCenters z hr (L₀ + k) hx.2
      dsimp only
      rw [if_pos hrel]
      exact (hJf x hx (L₀ + k) (Nat.le_add_right _ _)).1
    · have hf : Tendsto (fun m : ℕ => (2 * ((3 * 2 + 11 : ℕ) : ℝ)) * (1 + (m : ℝ)) ^ 2 *
          rscale m * r) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (polynomial_mesh_radius_tendsto_zero (2 * ((3 * 2 + 11 : ℕ) : ℝ))).mul_const r
      have := (tendsto_add_atTop_iff_nat L₀).mpr hf
      refine this.congr fun k => ?_
      rw [Nat.add_comm k L₀]
    · intro k x hx t
      rw [dist_eq_norm]
      exact (le_of_lt ((hJf x hx (L₀ + k) (Nat.le_add_right _ _)).2.2 t))
    · intro x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hf : Tendsto (fun m : ℕ => ((2 : ℝ) + 2) * (1 + (m : ℝ)) ^ 2 * rscale m * r)
          atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (polynomial_mesh_radius_tendsto_zero ((2 : ℝ) + 2)).mul_const r
      have hg : Tendsto (fun k : ℕ => ((2 : ℝ) + 2) * (1 + ((L₀ + k : ℕ) : ℝ)) ^ 2 *
          rscale (L₀ + k) * r) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat L₀).mpr hf).congr fun k => by rw [Nat.add_comm k L₀]
      exact squeeze_zero (fun k => norm_nonneg _)
        (fun k => ((hsx x hx).1 (L₀ + k) (Nat.le_add_right _ _)).2) hg
    · intro x hx
      obtain ⟨hu, _, _⟩ := hcoreconn x hx x hx
      exact Finset.mem_image.mpr ⟨sx x L₀, hu, rfl⟩
    · intro x hx x' hx'
      obtain ⟨_, _, J, hJm, hJV⟩ := hcoreconn x hx x' hx'
      refine le_trans ?_ (hJm.trans hcost)
      exact internalEDist_le_pathLength (Y := (E ω).toExtMetric.pt '' workingAnnulus z r) J
        (fun t => ⟨(E ω).toExtMetric.val (J t), hJV t, rfl⟩)

theorem meshCoreEventBound_of_literal_labels_onA {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    (A : (Fin d → ℝ) → ℝ → Prop)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ q, ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r, A z r → ∀ n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r, A z r → ∀ n x, Measurable (G z r n x))
    (hGa : ∀ z r, A z r → ∀ n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r, A z r → ∀ (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.10 for the fine edges: a uniform moment bound
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    -- SV-12.16: independence of the labels of separated sites, for every threshold
    (R : ℕ)
    (hind : ∀ T z r, A z r → ∀ m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    -- SV-14.10: inverse moments of the fine shell crossings
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (hA : A z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r (hA : A z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBoundOn A P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- Peierls constants
  set θ : ℝ≥0∞ := (2 * 3 ^ d)⁻¹ with hθdef
  have h3d : (3 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3dt : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ0 : θ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) h3dt)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    apply ENNReal.inv_le_one.mpr
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ 2 * 3 ^ d := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
  have h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθdef, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel h3d h3dt, one_mul]
  set ε : ℝ≥0∞ := θ ^ ((R + 1) ^ d) with hεdef
  have hε0 : ε ≠ 0 := pow_ne_zero _ hθ0
  have hεt : ε ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hθ1)
  set c13 : ℝ≥0∞ := 1 + 13 ^ d with hc13
  have hc13t : c13 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩
  have hc130 : c13 ≠ 0 := by simp [hc13]
  set εg : ℝ≥0∞ := ε / c13 with hεg
  have hεg0 : 0 < εg := ENNReal.div_pos hε0 hc13t
  -- the deterministic good-edge threshold
  obtain ⟨T₀, hT00, hT0t, hT0⟩ := goodEdge_threshold_uniform P
    (ι := (Fin d → ℝ) × ℝ × ℕ × Zd d)
    (fun j => fineEdgeNorm E ξ G cE j.1 j.2.1 j.2.2.1 j.2.2.2) hp Cm hCm
    (fun j i neg => ((hYm _ _ _ _ i neg).pow_const p).aemeasurable)
    (fun j i neg => hmomY _ _ _ _ i neg) εg hεg0
  have hTpos : 0 < T₀.toReal := ENNReal.toReal_pos hT00 hT0t
  let Good := fun z r m b => literalGood (fineEdgeNorm E ξ G cE) T₀ z r m b
  have hgoodfail : ∀ z r m b, P (Good z r m b)ᶜ ≤ εg := by
    intro z r m b
    refine (measure_mono fun ω hω => ?_).trans (hT0 (z, r, m, b))
    intro hall
    exact hω (Or.inr hall)
  have hεG : ∀ z r m b, P (Good z r m b)ᶜ ≤ ε :=
    fun z r m b => (hgoodfail z r m b).trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (by rw [hc13]; exact le_self_add)))
  have hεN : ∀ z r m b, P (niceEvent (Good z r) m b)ᶜ ≤ ε := by
    intro z r m b
    refine (niceEvent_failure_le P (Good z r) εg (hgoodfail z r) m b).trans (le_of_eq ?_)
    rw [← hc13, hεg, ENNReal.mul_div_cancel hc130 hc13t]
  exact meshCoreEventBound_of_steps_onA hd A P hW K h hh hsph D E hξ hQ hτ ha hdecay hTpos hC₀ hCprof
    cD cE hcD hcE hprofE hprofR hns G hGc hGm hGa hcont Good R 6 ε θ hθ1 le_rfl h3
    (fun z r m b => literalGood_measurable _ T₀ hYm z r m b)
    (fun z r m b => niceEvent_measurable _ (literalGood_measurable _ T₀ hYm z r) m b)
    hεG hεN
    (fun z r hA m => productBound_of_separated P _ R (hind T₀ z r hA m).1)
    (fun z r hA m => productBound_of_separated P _ R (hind T₀ z r hA m).2)
    (fun z r m b ω hω => literalGood_finiteRange _ T₀ z r m b ω hω)
    (fun z r m b ω hω => literalNice_finiteRange _ T₀ z r m b ω hω)
    (fun z r ω m b hω hnode b' hadj => by
      have hr : 0 < r := by
        have h1 := hnode.1
        have h2 := hnode.2
        linarith [norm_nonneg ((fun i => z i + r * latPt (rscale m) b i) - z)]
      exact literalGood_edge E ξ G cE hT0t hr (hcE _ (mul_pos hr (rscale_pos m))) ω hω hnode
        b' hadj)
    Cinv hCinv Lm hY hmom

end PositiveQMetric.S14

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- SV-14.14 on rational annuli of a source-model replica space, with the mesh coarse fields
required only at rational annuli. -/
theorem src_replica_fullMixedEventBoundOnA (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) (K : NoiseKernel p.d)
    (Gm : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) → ℝ)
    (hGmc : ∀ z r, RatDyadic z r → ∀ n w, Continuous fun x => Gm z r n x w)
    (hGmm : ∀ z r, RatDyadic z r → ∀ n x, Measurable (Gm z r n x))
    (hGma : ∀ z r, RatDyadic z r → ∀ n x, Gm z r n x =ᵐ[srcNoiseLaw p.d]
      srcWc p.d (KernelBand.wnsPt K (r * rscale n) x))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (p.d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hns : ∀ q, ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q)
    (hsph : CoarseSphereAverageIncrementInput (i09P1 C) (srcW1 C) K (i09h1 C))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg))
    (hmomY : ∀ z r m b i neg, (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x ws.1) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence (i09P1 C) (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x ws.1) c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence (i09P1 C) (fun b => (niceEvent (literalGood
        (fineEdgeNorm (i09E1 C) ξ (fun z r n x ws => Gm z r n x ws.1) c) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a) (i09P1 C))
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x ws.1) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv)
    (hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))) :
    FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) := by
  classical
  have hne := i09_nonempty_space C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- the measurable selector of good samples
  have hfacts := i09_close_facts H hε C
  let Good : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := {s | I09LimitFacts (i09CloseCode C s)}
  let GM : Set (S11NSpace p.d I8.Core (srcModel p ε).J) := (toMeasurable C.P Goodᶜ)ᶜ
  have hGMm : MeasurableSet GM := (measurableSet_toMeasurable _ _).compl
  have hGMsub : GM ⊆ Good := fun s hs => by
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hGMae : ∀ᵐ s ∂C.P, s ∈ GM := by
    have h0 : C.P Goodᶜ = 0 := ae_iff.mp hfacts
    rw [ae_iff]
    simpa [GM, measure_toMeasurable] using h0
  obtain ⟨s0, hs0⟩ := hGMae.exists
  let sel : S11NSpace p.d I8.Core (srcModel p ε).J → S11NSpace p.d I8.Core (srcModel p ε).J := fun s =>
    if s ∈ GM then s else s0
  have hsel : Measurable sel := Measurable.ite hGMm measurable_id measurable_const
  have hselGM : ∀ s, sel s ∈ GM := fun s => by
    by_cases hs : s ∈ GM
    · simp only [sel, hs, ↓reduceIte]
    · simp only [sel, hs, ↓reduceIte]; exact hs0
  have hselid : ∀ s ∈ GM, sel s = s := fun s hs => by simp only [sel, hs, ↓reduceIte]
  let σ₁ : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J := fun x => (x.1, sel x.2.1)
  let σ₂ : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J := fun x => (x.1, sel x.2.2)
  have hσ₁ : Measurable σ₁ := measurable_fst.prodMk (hsel.comp (measurable_fst.comp measurable_snd))
  have hσ₂ : Measurable σ₂ := measurable_fst.prodMk (hsel.comp (measurable_snd.comp measurable_snd))
  have hae1 : ∀ᵐ x ∂PR, x.2.1 ∈ GM := replica_ae_one C.P hN hGMae
  have hae2 : ∀ᵐ x ∂PR, x.2.2 ∈ GM := replica_ae_two C.P hN hGMae
  have hmap1 : PR.map σ₁ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.1)) (hae1.mono fun x hx => by
      simp only [σ₁, hselid _ hx])]
    exact replica_map_one C.P hN
  have hmap2 : PR.map σ₂ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.2)) (hae2.mono fun x hx => by
      simp only [σ₂, hselid _ hx])]
    exact replica_map_two C.P hN
  have hP1fst : (i09P1 C).map Prod.fst = srcNoiseLaw p.d := by
    unfold i09P1
    rw [Measure.map_map (g := Prod.fst) (f := fun s => (C.noiseLim s, s))
      measurable_fst (by fun_prop), ← hμW]
    rfl
  have hW1 : IsWhiteNoise (i09P1 C) (srcW1 C) :=
    isWhiteNoise_comp_of_map measurable_fst (by rw [hP1fst]; exact isWhiteNoise_srcWc p.d)
  -- the replica objects
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₁ x)
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₂ x)
  let WR : WhiteNoiseIndex p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun g x => srcW1 C g (σ₁ x)
  have hWR : IsWhiteNoise PR WR := isWhiteNoise_comp_of_map hσ₁ (by rw [hmap1]; exact hW1)
  let hR : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) →
    Distribution p.d := fun x => i09h1 C (σ₁ x)
  have hhR : Measurable hR :=
    C.toPairing.base.measurable_hlim.comp (hsel.comp (measurable_fst.comp measurable_snd))
  have hsphR : CoarseSphereAverageIncrementInput PR WR K hR :=
    coarseSphere_comp_of_map hσ₁ (by rw [hmap1]; exact hW1) K (by rw [hmap1]; exact hsph)
  let GR : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J × S11NSpace p.d I8.Core (srcModel p ε).J) → ℝ :=
    fun z r n x ω => Gm z r n x ω.1
  have hsel1 : Measurable (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core (srcModel p ε).J ×
      S11NSpace p.d I8.Core (srcModel p ε).J) => x.1) := measurable_fst
  have hPRfst : PR.map (fun x => x.1) = srcNoiseLaw p.d :=
    (replica_map_fst C.P hN).trans hμW
  have hGRa : ∀ z r, RatDyadic z r → ∀ n x,
      GR z r n x =ᵐ[PR] WR (KernelBand.wnsPt K (r * rscale n) x) := by
    intro z r hA n x
    have h := hGma z r hA n x
    rw [← hPRfst] at h
    exact ae_of_ae_map hsel1.aemeasurable h
  have hvalE1 : ∀ ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J,
      Continuous (i09E1 C (ws.1, sel ws.2)).toExtMetric.val := fun ws =>
    continuous_val_toFin _ (hGMsub (hselGM ws.2)).2.1
  have hcont : ∀ z r, RatDyadic z r → ∀ (m : Bool) n ω,
      Continuous ((fun x => Real.exp (-(ξ * GR z r n x ω))) ∘
        (toSpace (cond m (E ω) (D ω)).toExtMetric).val) := by
    intro z r hA m n ω
    have hv : Continuous (toSpace (cond m (E ω) (D ω)).toExtMetric).val := by
      cases m
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.1))
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.2))
    exact (Real.continuous_exp.comp ((hGmc z r hA n ω.1).const_mul ξ).neg).comp hv
  -- SV-14.11–13 transfers
  have hnsR : ∀ q, ∀ᵐ ω ∂PR, (E ω).toExtMetric.Nonsingular q := by
    intro q
    filter_upwards [replica_ae_two C.P hN (hns q), hae2] with x hx h2
    change (LSCMetric.toFin (i09CloseCode C (sel x.2.2))).toExtMetric.Nonsingular q
    rw [hselid _ h2]
    exact hx
  have hYmR : ∀ z r m b i neg, Measurable (fineEdgeNorm E ξ GR c z r m b i neg) :=
    fun z r m b i neg => (hYm z r m b i neg).comp hσ₂
  have hmomYR : ∀ z r m b i neg, (∫⁻ ω, fineEdgeNorm E ξ GR c z r m b i neg ω ^ pm ∂PR) ≤ Cm := by
    intro z r m b i neg
    have h := hmomY z r m b i neg
    rw [← hmap2, lintegral_map ((hYm z r m b i neg).pow_const pm) hσ₂] at h
    exact h
  have hindR : ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence PR (fun b => (literalGood (fineEdgeNorm E ξ GR c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence PR
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ GR c) T z r) m b)ᶜ) R := by
    intro T z r hA m
    obtain ⟨h1, h2⟩ := hind T z r hA m
    rw [← hmap2] at h1 h2
    have hmG : ∀ m b, MeasurableSet (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x ws.1) c) T z r m b) :=
      fun m b => literalGood_measurable _ T hYm z r m b
    exact ⟨separatedLabelIndependence_comp_of_map hσ₂ (fun b => (hmG m b).compl) h1,
      separatedLabelIndependence_comp_of_map hσ₂
        (fun b => (niceEvent_measurable _ hmG m b).compl) h2⟩
  have hshell : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v ω,
      fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω) =
        shellCrossOpt (toSpace (i09E1 C (cond m (σ₂ ω) (σ₁ ω))).toExtMetric) ξ
          (fun x => Gm z r (ℓ + 1) x ω.1) r ℓ v := by
    intro z r hA m ℓ v ω
    rw [fineShellCrossing_eq_opt]
    cases m <;> rfl
  have hYR : ∀ z r (hA : RatDyadic z r) (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a) PR := by
    intro z r hA m ℓ v
    simp_rw [hshell z r hA]
    cases m
    · have h := hY z r ℓ v
      rw [← hmap1] at h
      exact h.comp_aemeasurable hσ₁.aemeasurable
    · have h := hY z r ℓ v
      rw [← hmap2] at h
      exact h.comp_aemeasurable hσ₂.aemeasurable
  have hmomR : ∀ z r (hA : RatDyadic z r), 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r hA m (ℓ + 1) ω)) ^ a ∂PR) ≤ Cinv := by
    intro z r hA hr ℓ hℓ m v
    simp_rw [hshell z r hA]
    have h := hmom z r hr ℓ hℓ v
    cases m
    · rw [← hmap1, lintegral_map' (by rw [hmap1]; exact hY z r ℓ v) hσ₁.aemeasurable] at h
      exact h
    · rw [← hmap2, lintegral_map' (by rw [hmap2]; exact hY z r ℓ v) hσ₂.aemeasurable] at h
      exact h
  have hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, c (r * rscale (ℓ + 1)) / c (r * rscale (ℓ + 1)) ≤
      Cprof * (c r / c r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
    intro r hr ℓ
    rw [div_self (hc _ (mul_pos hr (rscale_pos _))).ne', div_self (hc r hr).ne', mul_one]
    exact one_le_mul_of_one_le_of_one_le hCprof
      (Real.one_le_rpow (by norm_num) (by positivity))
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels_onA hd RatDyadic PR hWR K hR hhR
    hsphR D E
    hξ hQ hτ ha hdecay hC₀ hCprof c c hc hc hprof hprofR hnsR GR
    (fun z r hA n ω => hGmc z r hA n ω.1) (fun z r hA n x => (hGmm z r hA n x).comp hsel1) hGRa
    hcont hpm Cm hCm hYmR hmomYR R hindR Cinv hCinv Lm hYR hmomR
  have hinvR : DInverseCrossingInput PR D (fun z r ω =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (hR ω) r (coordEquiv p.d z))) :=
    dInverseCrossingInput_comp_of_map hσ₁ (by rw [hmap1]; exact hinv)
  have hfullR := fullMixedEventBoundOn_of_mesh PR (by omega) RatDyadic D E hCτ hτ5
    (fun r => c r / c r) _ (fun r hr => div_pos (hc r hr) (hc r hr))
    (fun z r ω hr => mul_pos (hc r hr) (Real.exp_pos _)) hmesh hinvR
  -- back to the unregularized replicas, with raw ratio one
  intro ε₁ p₀ hε₁ hp₀
  obtain ⟨Kc, hKc, hev⟩ := hfullR ε₁ p₀ hε₁ hp₀
  refine ⟨Kc, hKc, fun z r hA hr => ?_⟩
  obtain ⟨ev, hevP, hevS⟩ := hev z r hA hr
  have hbad : PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ = 0 := ae_iff.mp (hae1.and hae2)
  refine ⟨ev ∩ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}, ?_, fun x hx => ?_⟩
  · rw [Set.compl_inter]
    calc PR (evᶜ ∪ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ)
        ≤ PR evᶜ + PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ := measure_union_le _ _
      _ = PR evᶜ := by rw [hbad, add_zero]
      _ ≤ _ := hevP
  · have h := hevS x hx.1
    have hD : D x = LSCMetric.toFin (i09CloseCode C x.2.1) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.1)) = _
      rw [hselid _ hx.2.1]
    have hE : E x = LSCMetric.toFin (i09CloseCode C x.2.2) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.2)) = _
      rw [hselid _ hx.2.2]
    rw [hD, hE] at h
    simp only [div_self (hc r hr).ne'] at h
    exact h

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.meshCoreEventBound_of_steps_onA
#print axioms PositiveQMetric.S14.meshCoreEventBound_of_literal_labels_onA
#print axioms PositiveQMetric.S14.src_replica_fullMixedEventBoundOnA
