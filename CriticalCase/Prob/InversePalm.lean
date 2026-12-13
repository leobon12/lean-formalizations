import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Inverse Palm / mass transport for a time-changed flow (packet R3a)

CD-R Lemma R3.1 (`blueprint/CD-R.md`, §R3; plan `planning/PACKETS-CD.md`, packet R3a; route/helper packet, it closes
no graph node). Let `(Ω, P)` be a probability space, `Φ` a jointly measurable flow preserving `P` (a flow on a full
`Φ`-invariant set `G`), and `c : Ω → (0, ∞)` measurable with `v ↦ c (Φ v ω)` locally integrable and the clock
`A_ω v = ∫₀ᵛ c (Φ r ω) dr` a bijection `ℝ → ℝ` for `ω ∈ G`. The time-changed flow `θ s ω = Φ (A_ω⁻¹ s) ω` leaves the
(possibly infinite, only σ-finite) measure `c · P` invariant, with **no integrability of `c`**.

Everything is stated with lower Lebesgue integrals (no pushforward of a non-σ-finite measure).

## Proof (blueprint R3.1)
1. `lintegral_comp_primitive`: change of variables `r = A_ω v` (`dr = c (Φ v ω) dv`), through the pushforward identity
   `map A_ω (c (Φ · ω) · Leb) = Leb` (`map_primitive_withDensity`, checked on intervals `Ioc`).
2. Cocycle `A_ω (a + b) = A_ω a + A_{Φ a ω} b` (`primitive_cocycle`).
3. `lintegral_smoothed_timeChange` (identity (*) of the blueprint): for a probability density `φ` on `ℝ`,
   `E[c(ω) ∫ φ(r) f(θ_r ω) dr] = E[c f]`: change variables, swap (Tonelli), use the invariance of `P` under `Φ (-v)`,
   swap back, and use the cocycle `A_{Φ(-v)ω} v = - A_ω (-v)`.
4. Headline: apply (3) to `φ (· - s), f` and to `φ, f ∘ θ s`; the two left sides agree by `θ s ∘ θ r = θ (r + s)` on
   `G`.

The subcritical `ConformalDimension.Radial.Palm` is not used (it needs an integrable clock).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace CriticalCase.Prob

/-- Interval integrability from local integrability. -/
lemma intervalIntegrable_of_locallyIntegrable {ρ : ℝ → ℝ} (hρ : LocallyIntegrable ρ) (a b : ℝ) :
    IntervalIntegrable ρ volume a b :=
  intervalIntegrable_iff.mpr <|
    (hρ.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

/-- The primitive of a positive locally integrable function is strictly monotone. -/
lemma strictMono_primitive {ρ : ℝ → ℝ} (hpos : ∀ v, 0 < ρ v) (hρ : LocallyIntegrable ρ) :
    StrictMono (fun v => ∫ r in (0 : ℝ)..v, ρ r) := by
  intro x y hxy
  have h := intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_locallyIntegrable hρ 0 y)
    (intervalIntegrable_of_locallyIntegrable hρ 0 x)
  have hp := intervalIntegral.intervalIntegral_pos_of_pos
    (intervalIntegrable_of_locallyIntegrable hρ x y) hpos hxy
  show (∫ r in (0 : ℝ)..x, ρ r) < ∫ r in (0 : ℝ)..y, ρ r
  linarith

/-- The clock `A v = ∫₀ᵛ ρ` of a positive locally integrable `ρ`, when onto, pushes `ρ · Leb` forward to `Leb`. -/
lemma map_primitive_withDensity {ρ : ℝ → ℝ} (hpos : ∀ v, 0 < ρ v) (hρ : LocallyIntegrable ρ)
    (hsurj : Function.Surjective (fun v => ∫ r in (0 : ℝ)..v, ρ r)) :
    (volume.withDensity (fun v => ENNReal.ofReal (ρ v))).map (fun v => ∫ r in (0 : ℝ)..v, ρ r) =
      volume := by
  set a : ℝ → ℝ := fun v => ∫ r in (0 : ℝ)..v, ρ r with ha_def
  have hmono : StrictMono a := strictMono_primitive hpos hρ
  have hcont : Continuous a :=
    intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hρ) 0
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective a hmono hsurj with he_def
  refine (Measure.ext_of_Ioc (volume : Measure ℝ) _ ?_).symm
  intro x y hxy
  rw [Measure.map_apply hcont.measurable measurableSet_Ioc]
  have hpre : a ⁻¹' Ioc x y = Ioc (e.symm x) (e.symm y) := e.preimage_Ioc x y
  rw [hpre, withDensity_apply _ measurableSet_Ioc, Real.volume_Ioc]
  have hle : e.symm x ≤ e.symm y := e.symm.monotone hxy.le
  have hint : IntegrableOn ρ (Ioc (e.symm x) (e.symm y)) :=
    (intervalIntegrable_of_locallyIntegrable hρ _ _).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => (hpos v).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le hle]
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_locallyIntegrable hρ 0 (e.symm y))
    (intervalIntegrable_of_locallyIntegrable hρ 0 (e.symm x))
  rw [← hsub]
  have h1 : (∫ r in (0 : ℝ)..e.symm y, ρ r) = y := e.apply_symm_apply y
  have h2 : (∫ r in (0 : ℝ)..e.symm x, ρ r) = x := e.apply_symm_apply x
  rw [h1, h2]

/-- **Change of variables through the clock** (lintegral form, any integrand whose composition with the clock is
measurable): `∫ g(r) dr = ∫ ρ(v) g(A v) dv` with `A v = ∫₀ᵛ ρ`. -/
lemma lintegral_comp_primitive {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hpos : ∀ v, 0 < ρ v)
    (hρ : LocallyIntegrable ρ) (hsurj : Function.Surjective (fun v => ∫ r in (0 : ℝ)..v, ρ r))
    (g : ℝ → ℝ≥0∞) (hg : Measurable fun v => g (∫ r in (0 : ℝ)..v, ρ r)) :
    ∫⁻ r, g r = ∫⁻ v, ENNReal.ofReal (ρ v) * g (∫ r in (0 : ℝ)..v, ρ r) := by
  set a : ℝ → ℝ := fun v => ∫ r in (0 : ℝ)..v, ρ r with ha_def
  have hmono : StrictMono a := strictMono_primitive hpos hρ
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective a hmono hsurj with he_def
  set m : ℝ ≃ᵐ ℝ := e.toHomeomorph.toMeasurableEquiv with hm_def
  have hma : (m : ℝ → ℝ) = a := by
    rw [hm_def, Homeomorph.toMeasurableEquiv_coe, OrderIso.coe_toHomeomorph, he_def,
      StrictMono.coe_orderIsoOfSurjective]
  have hmap : (volume.withDensity (fun v => ENNReal.ofReal (ρ v))).map m = volume := by
    rw [hma]; exact map_primitive_withDensity hpos hρ hsurj
  calc ∫⁻ r, g r
      = ∫⁻ r, g r ∂((volume.withDensity (fun v => ENNReal.ofReal (ρ v))).map m) := by rw [hmap]
    _ = ∫⁻ v, g (m v) ∂(volume.withDensity (fun v => ENNReal.ofReal (ρ v))) :=
        lintegral_map_equiv _ _
    _ = ∫⁻ v, g (a v) ∂(volume.withDensity (fun v => ENNReal.ofReal (ρ v))) := by rw [hma]
    _ = ∫⁻ v, ENNReal.ofReal (ρ v) * g (a v) := by
        exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp hρm) hg

/-- Joint measurability of a parametric primitive `(ω, v) ↦ ∫₀ᵛ F r ω dr` (for every `ω`, junk values included). -/
lemma measurable_primitive_uncurry {Ω : Type*} [MeasurableSpace Ω] {F : ℝ → Ω → ℝ}
    (hF : Measurable fun p : ℝ × Ω => F p.1 p.2) :
    Measurable fun p : Ω × ℝ => ∫ r in (0 : ℝ)..p.2, F r p.1 := by
  have key : ∀ S : Set ((Ω × ℝ) × ℝ), MeasurableSet S →
      Measurable fun p : Ω × ℝ => ∫ r, S.indicator (fun q => F q.2 q.1.1) (p, r) := by
    intro S hS
    have hm : Measurable (S.indicator (fun q : (Ω × ℝ) × ℝ => F q.2 q.1.1)) :=
      (hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).indicator hS
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hS1 : MeasurableSet {q : (Ω × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hS2 : MeasurableSet {q : (Ω × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ 0} :=
    (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  convert (key _ hS1).sub (key _ hS2) using 1
  funext p
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1

/-- Cocycle of the clock: `A_ω (a + b) = A_ω a + A_{Φ a ω} b`. -/
lemma primitive_cocycle {Ω : Type*} (Φ : ℝ → Ω → Ω) (c : Ω → ℝ) {ω : Ω}
    (hloc : LocallyIntegrable fun v => c (Φ v ω)) (hadd : ∀ u v, Φ (u + v) ω = Φ u (Φ v ω)) (a b : ℝ) :
    ∫ r in (0 : ℝ)..(a + b), c (Φ r ω) =
      (∫ r in (0 : ℝ)..a, c (Φ r ω)) + ∫ r in (0 : ℝ)..b, c (Φ r (Φ a ω)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (intervalIntegrable_of_locallyIntegrable hloc 0 a)
    (intervalIntegrable_of_locallyIntegrable hloc a (a + b))]
  congr 1
  have h := intervalIntegral.integral_comp_add_right (fun r => c (Φ r ω)) a (a := 0) (b := b)
  rw [zero_add, add_comm b a] at h
  rw [← h]
  congr 1
  funext r
  rw [hadd]

/-- **Smoothed inverse Palm identity** ((*) of CD-R R3.1): for every probability density `φ` on `ℝ` and every
measurable `f ≥ 0`, `E[c(ω) ∫ φ(r) f(θ_r ω) dr] = E[c f]` (all integrals in `[0, ∞]`; no integrability of `c`). -/
theorem lintegral_smoothed_timeChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (Φ : ℝ → Ω → Ω) (hΦm : Measurable fun p : ℝ × Ω => Φ p.1 p.2) (hΦP : ∀ u, P.map (Φ u) = P)
    {G : Set Ω} (hPG : P Gᶜ = 0)
    (hΦ0 : ∀ ω ∈ G, Φ 0 ω = ω) (hΦadd : ∀ u v, ∀ ω ∈ G, Φ (u + v) ω = Φ u (Φ v ω))
    {c : Ω → ℝ} (hc : Measurable c) (hcpos : ∀ ω, 0 < c ω)
    (hloc : ∀ ω ∈ G, LocallyIntegrable (fun v => c (Φ v ω)))
    (hAbij : ∀ ω ∈ G, Function.Bijective (fun v => ∫ r in (0 : ℝ)..v, c (Φ r ω)))
    {θ : ℝ → Ω → Ω} (hθ : ∀ s, ∀ ω ∈ G, ∀ v, ∫ r in (0 : ℝ)..v, c (Φ r ω) = s → θ s ω = Φ v ω)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∫⁻ r, φ r = 1) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (c ω) * (∫⁻ r, φ r * f (θ r ω)) ∂P = ∫⁻ ω, ENNReal.ofReal (c ω) * f ω ∂P := by
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := mem_ae_iff.mpr hPG
  have hΦu : ∀ u, Measurable (Φ u) := fun u => hΦm.comp (measurable_const.prodMk measurable_id)
  have hΦv : ∀ ω, Measurable fun v => Φ v ω := fun ω => hΦm.comp (measurable_id.prodMk measurable_const)
  -- the clock `A ω v` and its joint measurability
  set A : Ω → ℝ → ℝ := fun ω v => ∫ r in (0 : ℝ)..v, c (Φ r ω) with hA_def
  have hAm : Measurable fun p : Ω × ℝ => A p.1 p.2 :=
    measurable_primitive_uncurry (F := fun r ω => c (Φ r ω)) (hc.comp hΦm)
  have hAv : ∀ ω, Measurable (A ω) := fun ω => hAm.comp (measurable_const.prodMk measurable_id)
  have hΦsw : Measurable fun p : Ω × ℝ => Φ p.2 p.1 := hΦm.comp measurable_swap
  -- the transport integrand
  set H : Ω → ℝ → ℝ≥0∞ := fun ω v =>
    ENNReal.ofReal (c ω) * (ENNReal.ofReal (c (Φ v ω)) * (φ (A ω v) * f (Φ v ω))) with hH_def
  have hHm : Measurable fun p : Ω × ℝ => H p.1 p.2 :=
    (ENNReal.measurable_ofReal.comp (hc.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (hc.comp hΦsw)).mul ((hφ.comp hAm).mul (hf.comp hΦsw)))
  have hΦneg : Measurable fun p : Ω × ℝ => Φ (-p.2) p.1 :=
    hΦm.comp (measurable_snd.neg.prodMk measurable_fst)
  have hHnegm : Measurable fun p : Ω × ℝ => H (Φ (-p.2) p.1) p.2 :=
    hHm.comp (hΦneg.prodMk measurable_snd)
  -- step 1: change of variables in the inner integral
  have step1 : ∫⁻ ω, ENNReal.ofReal (c ω) * (∫⁻ r, φ r * f (θ r ω)) ∂P = ∫⁻ ω, (∫⁻ v, H ω v) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hGae] with ω hω
    have hθA : ∀ v, θ (A ω v) ω = Φ v ω := fun v => hθ _ ω hω v rfl
    have hmeas : Measurable fun v => φ (A ω v) * f (θ (A ω v) ω) := by
      have : (fun v => φ (A ω v) * f (θ (A ω v) ω)) = fun v => φ (A ω v) * f (Φ v ω) :=
        funext fun v => by rw [hθA v]
      rw [this]
      exact (hφ.comp (hAv ω)).mul (hf.comp (hΦv ω))
    rw [lintegral_comp_primitive (ρ := fun v => c (Φ v ω)) (hc.comp (hΦv ω)) (fun v => hcpos _)
      (hloc ω hω) (hAbij ω hω).2 (fun r => φ r * f (θ r ω)) hmeas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [hθ _ ω hω v rfl]
  -- step 2: swap, transport by `Φ (-v)`, swap back
  have step2 : ∫⁻ ω, (∫⁻ v, H ω v) ∂P = ∫⁻ ω, (∫⁻ v, H (Φ (-v) ω) v) ∂P := by
    rw [lintegral_lintegral_swap hHm.aemeasurable,
      lintegral_lintegral_swap (f := fun ω v => H (Φ (-v) ω) v) hHnegm.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hHv : Measurable fun ω => H ω v := hHm.comp (measurable_id.prodMk measurable_const)
    conv_lhs => rw [← hΦP (-v)]
    rw [lintegral_map hHv (hΦu (-v))]
  -- step 3: evaluate the transported inner integral on `G`
  have step3 : ∫⁻ ω, (∫⁻ v, H (Φ (-v) ω) v) ∂P = ∫⁻ ω, ENNReal.ofReal (c ω) * f ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hGae] with ω hω
    have hback : ∀ v, Φ v (Φ (-v) ω) = ω := fun v => by
      rw [← hΦadd v (-v) ω hω, add_neg_cancel, hΦ0 ω hω]
    have hAneg : ∀ v, A (Φ (-v) ω) v = -A ω (-v) := fun v => by
      have h := primitive_cocycle Φ c (hloc ω hω) (fun u w => hΦadd u w ω hω) (-v) v
      rw [neg_add_cancel, intervalIntegral.integral_same] at h
      simp only [hA_def]
      linarith
    have hpt : ∀ v, H (Φ (-v) ω) v =
        (ENNReal.ofReal (c ω) * f ω) * (ENNReal.ofReal (c (Φ (-v) ω)) * φ (-A ω (-v))) := fun v => by
      simp only [hH_def]
      rw [hback v, hAneg v]
      ring
    have hk : Measurable fun v => ENNReal.ofReal (c (Φ (-v) ω)) * φ (-A ω (-v)) :=
      (ENNReal.measurable_ofReal.comp (hc.comp ((hΦv ω).comp measurable_neg))).mul
        (hφ.comp ((hAv ω).comp measurable_neg).neg)
    have hneg1 : ∫⁻ v, ENNReal.ofReal (c (Φ (-v) ω)) * φ (-A ω (-v)) =
        ∫⁻ v, ENNReal.ofReal (c (Φ v ω)) * φ (-A ω v) :=
      lintegral_neg_eq_self (μ := (volume : Measure ℝ)) (fun v => ENNReal.ofReal (c (Φ v ω)) * φ (-A ω v))
    have hcov : ∫⁻ r, φ (-r) = ∫⁻ v, ENNReal.ofReal (c (Φ v ω)) * φ (-A ω v) :=
      lintegral_comp_primitive (hc.comp (hΦv ω)) (fun v => hcpos _) (hloc ω hω) (hAbij ω hω).2
        (fun r => φ (-r)) (hφ.comp (hAv ω).neg)
    have hone : ∫⁻ v, ENNReal.ofReal (c (Φ (-v) ω)) * φ (-A ω (-v)) = 1 := by
      rw [hneg1, ← hcov, lintegral_neg_eq_self (μ := (volume : Measure ℝ)) φ, hφ1]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hk, hone, mul_one]
  rw [step1, step2, step3]

/-- **R3a headline** (CD-R Lemma R3.1, generic inverse Palm / mass transport): `c · P` is invariant under the
time-changed flow `θ s = Φ (A⁻¹ s)`, with no integrability of `c`; lintegral form (no pushforward of a non-σ-finite
measure). -/
theorem lintegral_timeChange_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : ℝ → Ω → Ω) (hΦm : Measurable fun p : ℝ × Ω => Φ p.1 p.2) (hΦP : ∀ u, P.map (Φ u) = P)
    {G : Set Ω} (hGm : MeasurableSet G) (hPG : P Gᶜ = 0) (hGinv : ∀ u, ∀ ω ∈ G, Φ u ω ∈ G)
    (hΦ0 : ∀ ω ∈ G, Φ 0 ω = ω) (hΦadd : ∀ u v, ∀ ω ∈ G, Φ (u + v) ω = Φ u (Φ v ω))
    {c : Ω → ℝ} (hc : Measurable c) (hcpos : ∀ ω, 0 < c ω)
    (hloc : ∀ ω ∈ G, LocallyIntegrable (fun v => c (Φ v ω)))
    (hAbij : ∀ ω ∈ G, Function.Bijective (fun v => ∫ r in (0 : ℝ)..v, c (Φ r ω)))
    {θ : ℝ → Ω → Ω} (hθm : ∀ s, Measurable (θ s))
    (hθ : ∀ s, ∀ ω ∈ G, ∀ v, ∫ r in (0 : ℝ)..v, c (Φ r ω) = s → θ s ω = Φ v ω)
    (s : ℝ) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (c ω) * f (θ s ω) ∂P = ∫⁻ ω, ENNReal.ofReal (c ω) * f ω ∂P := by
  -- `G` enters only through `P Gᶜ = 0`; its measurability is not needed
  have _ := hGm
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := mem_ae_iff.mpr hPG
  -- the density `φ = 1_{[0,1]}`
  set φ : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1 with hφ_def
  have hφ : Measurable φ := measurable_one.indicator measurableSet_Icc
  have hφ1 : ∫⁻ r, φ r = 1 := by
    rw [hφ_def, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hφs : ∫⁻ r, φ (r - s) = 1 := by
    rw [lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) φ s, hφ1]
  have h1 : ∫⁻ ω, ENNReal.ofReal (c ω) * (∫⁻ r, φ (r - s) * f (θ r ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (c ω) * f ω ∂P :=
    lintegral_smoothed_timeChange (φ := fun r => φ (r - s)) Φ hΦm hΦP hPG hΦ0 hΦadd hc hcpos
      hloc hAbij hθ (hφ.comp (measurable_id.sub_const s)) hφs hf
  have h2 : ∫⁻ ω, ENNReal.ofReal (c ω) * (∫⁻ r, φ r * f (θ s (θ r ω))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (c ω) * f (θ s ω) ∂P :=
    lintegral_smoothed_timeChange (f := fun ω => f (θ s ω)) Φ hΦm hΦP hPG hΦ0 hΦadd hc hcpos
      hloc hAbij hθ hφ hφ1 (hf.comp (hθm s))
  -- the cocycle `θ s ∘ θ r = θ (r + s)` on `G`
  have hθθ : ∀ ω ∈ G, ∀ r, θ s (θ r ω) = θ (r + s) ω := by
    intro ω hω r
    obtain ⟨v, hv⟩ := (hAbij ω hω).2 r
    have hGv : Φ v ω ∈ G := hGinv v ω hω
    obtain ⟨w, hw⟩ := (hAbij (Φ v ω) hGv).2 s
    have hcoc := primitive_cocycle Φ c (hloc ω hω) (fun u w => hΦadd u w ω hω) v w
    have hsum : ∫ x in (0 : ℝ)..(v + w), c (Φ x ω) = r + s := by
      rw [hcoc]; simp only at hv hw; rw [hv, hw]
    rw [hθ r ω hω v hv, hθ s (Φ v ω) hGv w hw, hθ (r + s) ω hω (v + w) hsum, ← hΦadd w v ω hω,
      add_comm w v]
  rw [← h1, ← h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hGae] with ω hω
  congr 1
  calc ∫⁻ r, φ r * f (θ s (θ r ω)) = ∫⁻ r, φ ((r + s) - s) * f (θ (r + s) ω) :=
        lintegral_congr fun r => by rw [add_sub_cancel_right, hθθ ω hω r]
    _ = ∫⁻ r, φ (r - s) * f (θ r ω) :=
        lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun r => φ (r - s) * f (θ r ω)) s

end CriticalCase.Prob
