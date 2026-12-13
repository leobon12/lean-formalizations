import CriticalCase.Chaos.DecompPlug
import ConformalDimension.Chaos.Deficit

/-!
# Negative moments of the critical chaos on open sets (packet CH-NEG, plan `planning/PACKETS-CD.md`)

Source: CD l. 870–871 ("… have full support, and their mass on each fixed nonempty bounded open set has all negative
moments"); blueprint `blueprint/CHAOS.md` §4.12. Graph node `ext.chaos.negative-moments` (contract
`ext.chaos.negative-moments@crit-1`).

Unconditional: both start predecessors have landed — CH-DEC (`ae_decomp`, `CriticalCase/Chaos/DecompPlug.lean`) and CH-NU
(`exists_barrierLimit`, `KilledPlug.lean`) — together with CH-EX (`exists_critMeasure`, `ae_barrierLimit_le`,
`LimitPlug.lean`) and CH-L101's uniform `L²` bound (`integral_sq_occ_harmonicH0Pos_le`, `Martingale.lean`). Statements are
at `Ω : Type` with `2 ≤ d` (ruling CR17). Deliverables: the headline `CriticalCase.Chaos.lintegral_rpow_neg_lt_top`, the
node theorem `ext_chaos_negative_moments` and the blueprint corollary `ae_fullSupport`; helpers live in
`CriticalCase.Chaos.NegMom`.

Route (CHAOS §4.12, with three simplifications recorded in the report):
1. **Uniform Paley–Zygmund.** For every white noise `V` the level-1 harmonic occupation limit
   `Z = lim_j e^{β} H^1_j(φ₀)` (φ₀ the unit tent) has `E Z = ∫ φ₀ = c₀` (CH-NU intensity) and `E Z² ≤ C₂` (CH-L101's
   uniform `L²` bound and Fatou), so `P(Z > c₀/4) ≥ η := c₀²/(8 C₂)`, with `η` independent of `V`.
2. **Level `n`.** `N_n ≈ r eⁿ/8` points `z_k` on a segment in `B(x₀, r/2)`, at mutual distance `4e^{−n}`. By CH-DEC
   (`ae_decomp`) and CH-EX (`ae_barrierLimit_le`) for the noise `W'_k = wnScale W e^{−n} z_k`,
   `M(U) ≥ e^{γ min_{B(z_k, e^{−n})} H_n − 2dn} Z_k` for every `k`.
3. **Independence.** `Z_k` is measurable for the local fine noise `𝒢(B(z_k, 2e^{−n}), e^{−n})` (the occupation only sees
   the field on the unit ball, radial retraction), and these σ-algebras are independent (MK's `iIndep_wnsSigma_filt`).
4. **Coarse field.** `P(min_{B(z, e^{−n})} H_n < −λn) ≤ 2e^{−λ²n/32} + 2e^{−λ²n²/(8(2+2L))}` (Gaussian tail of
   `H_n(z) ~ N(0, n)` and CDL's `cell_tail`).
5. **Sum.** `P(M(U) < e^{−(2d+γλ)n} c₀/4) ≤ N_n (…) + (1 − η)^{N_n}`, summable against `e^{q(2d+γλ)(n+1)}` once
   `λ² > 32 (q(2d + γλ) + 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos.NegMom

open ConformalDimension.Chaos (bandField bandT)
open MinkowskiContent.Filtration (occ stepVar height alive)

variable {d : ℕ}

/-! ## 1. The unit tent and the radial retraction -/

/-- The unit tent `φ₀(u) = (1 − ‖u‖)⁺`. -/
def tent (u : Rd d) : ℝ := max 0 (1 - ‖u‖)

theorem continuous_tent : Continuous (tent (d := d)) :=
  continuous_const.max (continuous_const.sub continuous_norm)

theorem tent_nonneg (u : Rd d) : 0 ≤ tent u := le_max_left _ _

theorem tent_le_one (u : Rd d) : tent u ≤ 1 :=
  max_le zero_le_one (by linarith [norm_nonneg u])

theorem tent_eq_zero {u : Rd d} (hu : u ∉ closedBall (0 : Rd d) 1) : tent u = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hu
  exact max_eq_left (by linarith)

theorem hasCompactSupport_tent : HasCompactSupport (tent (d := d)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ hu => tent_eq_zero hu

theorem abs_tent_le (u : Rd d) : |tent u| ≤ 1 := by
  rw [abs_of_nonneg (tent_nonneg u)]; exact tent_le_one u

theorem integrable_tent : Integrable (tent (d := d)) :=
  continuous_tent.integrable_of_hasCompactSupport hasCompactSupport_tent

/-- `c₀ = ∫ φ₀ > 0`. -/
theorem integral_tent_pos [NeZero d] : 0 < ∫ u, tent (d := d) u :=
  continuous_tent.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Rd d)) hasCompactSupport_tent
    tent_nonneg (by simp [tent])

/-- The radial retraction onto the closed unit ball. -/
def ballRetr (x : Rd d) : Rd d := (max 1 ‖x‖)⁻¹ • x

theorem max_one_norm_pos (x : Rd d) : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)

theorem continuous_ballRetr : Continuous (ballRetr (d := d)) :=
  ((continuous_const.max continuous_norm).inv₀ fun x => (max_one_norm_pos x).ne').smul continuous_id

theorem ballRetr_mem (x : Rd d) : ballRetr x ∈ closedBall (0 : Rd d) 1 := by
  rw [mem_closedBall_zero_iff, ballRetr, norm_smul, norm_inv, Real.norm_of_nonneg (max_one_norm_pos x).le,
    inv_mul_le_iff₀ (max_one_norm_pos x), mul_one]
  exact le_max_right _ _

theorem ballRetr_of_mem {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) 1) : ballRetr x = x := by
  rw [mem_closedBall_zero_iff] at hx
  simp [ballRetr, max_eq_left hx]

/-! ## 2. Local measurability of the occupation -/

section GenericSigma

variable {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The spatial occupation `∫ w(x) V^t_x dx` of a test `w` vanishing off the closed unit ball is `m`-measurable as soon
as the heights `Y^a_u(x)`, `u ∈ [0, t]`, are `m`-measurable at the points `x` of the closed unit ball (local version of
MK's `stronglyMeasurable_occ_of`, through the radial retraction). -/
theorem stronglyMeasurable_occ_of_ball (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw0 : ∀ x, x ∉ closedBall (0 : Rd d) 1 → w x = 0)
    (h : ∀ u ∈ Icc (0 : ℝ) t, ∀ x ∈ closedBall (0 : Rd d) 1, Measurable[m] (height P W Q a u x)) :
    StronglyMeasurable[m] (occ P W Q a t f w) := by
  have hR : ∀ s ∈ Icc (0 : ℝ) t, Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ m]
      fun p : Rd d × Ω => height P W Q a s (ballRetr p.1) p.2 := fun s hs =>
    measurable_uncurry_of_continuous_of_measurable (m := m)
      (u := fun x ω => height P W Q a s (ballRetr x) ω)
      (fun ω => continuous_const.sub ((MinkowskiContent.Field.continuous_bandField ω).comp
        (continuous_const.prodMk continuous_ballRetr)))
      (fun x => h s hs _ (ballRetr_mem x))
  have hA : MeasurableSet[@Prod.instMeasurableSpace (Rd d) Ω _ m]
      {p : Rd d × Ω | p.2 ∈ alive P W Q a t (ballRetr p.1)} := by
    have e : {p : Rd d × Ω | p.2 ∈ alive P W Q a t (ballRetr p.1)} = ⋃ n : ℕ, ⋂ q : ℚ,
        {p : Rd d × Ω | 1 / ((n : ℝ) + 1) ≤ height P W Q a (max 0 (min (q : ℝ) t)) (ballRetr p.1) p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      rw [MinkowskiContent.Filtration.alive_eq Q a ht]
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      (hR _ ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩) measurableSet_Ici
  have e1 : (fun p : Rd d × Ω => stepVar P W Q a t f (ballRetr p.1) p.2) =
      {p : Rd d × Ω | p.2 ∈ alive P W Q a t (ballRetr p.1)}.indicator
        (fun p => Real.exp (d * t) * f (height P W Q a t (ballRetr p.1) p.2)) := by
    funext p
    simp only [stepVar, indicator, mem_ofPred_eq]
  have hS : Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ m]
      fun p : Rd d × Ω => w p.1 * stepVar P W Q a t f (ballRetr p.1) p.2 := by
    have h2 : Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ m]
        fun p : Rd d × Ω => stepVar P W Q a t f (ballRetr p.1) p.2 := by
      rw [e1]
      exact (measurable_const.mul (hf.comp (hR t ⟨ht, le_rfl⟩))).indicator hA
    exact (hwm.comp (@measurable_fst (Rd d) Ω _ m)).mul h2
  have e2 : occ P W Q a t f w = fun ω => ∫ x, w x * stepVar P W Q a t f (ballRetr x) ω := by
    funext ω
    unfold MinkowskiContent.Filtration.occ
    congr 1
    funext x
    by_cases hx : x ∈ closedBall (0 : Rd d) 1
    · rw [ballRetr_of_mem hx]
    · rw [hw0 x hx, zero_mul, zero_mul]
  rw [e2]
  exact @StronglyMeasurable.integral_prod_left (Rd d) Ω ℝ _ m volume _ _ _
    (fun x ω => w x * stepVar P W Q a t f (ballRetr x) ω) hS.stronglyMeasurable

end GenericSigma

section Local

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem mem_wnsNoiseSpace_of_subset {S S' : Set (Rd d)} (hSS : S ⊆ S') {b : ℝ} {f : WN d}
    (hf : f ∈ HigherDimLQGMetric.wnsNoiseSpace S b) : f ∈ HigherDimLQGMetric.wnsNoiseSpace S' b := by
  change ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ S' → (f : ℝ × Rd d → ℝ) p = 0
  filter_upwards [show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ S → (f : ℝ × Rd d → ℝ) p = 0 from hf]
    with p hp hp'
  exact hp fun h => hp' (prod_mono subset_rfl hSS h)

/-- The local fine noise of the window at `z`, scale `t₀`: `𝒢(B(z, 2e^{−t₀}), e^{−t₀})`. -/
abbrev locSigma (P : Measure Ω) (W : WN d → Ω → ℝ) (t₀ : ℝ) (z : Rd d) : MeasurableSpace Ω :=
  HigherDimLQGMetric.wnsSigma P W (ball z (2 * Real.exp (-t₀))) (Real.exp (-t₀))

/-- The window noise `wnScale W e^{−t₀} z`. -/
abbrev winW (W : WN d → Ω → ℝ) (t₀ : ℝ) (z : Rd d) : WN d → Ω → ℝ :=
  MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z

/-- Values of the window band field on the closed unit ball are measurable for the local fine noise. -/
theorem measurable_bandField_winW (hW : IsWhiteNoise P W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) (s : ℝ)
    {u : Rd d} (hu : u ∈ closedBall (0 : Rd d) 1) :
    Measurable[locSigma P W t₀ z] (bandField P (winW W t₀ z) s u) := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  have hf : HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t₀))
      (ConformalDimension.Chaos.bandT s u) =
      ConformalDimension.Chaos.bandT (t₀ + max s 0) (z + Real.exp (-t₀) • u) -
        ConformalDimension.Chaos.bandT t₀ (z + Real.exp (-t₀) • u) := by
    rw [← ConformalDimension.Chaos.bandT_max_zero s u, simL2_bandT ht₀ (le_max_right s 0)]
  have hsub : ball (z + Real.exp (-t₀) • u) (Real.exp (-t₀)) ⊆ ball z (2 * Real.exp (-t₀)) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have h1 : dist (z + Real.exp (-t₀) • u) z ≤ Real.exp (-t₀) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (mem_closedBall_zero_iff.1 hu)
    linarith [dist_triangle y (z + Real.exp (-t₀) • u) z]
  refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq (MinkowskiContent.Field.measurable_bandField s u)
    (mem_wnsNoiseSpace_of_subset hsub (MinkowskiContent.Field.bandT_sub_mem_wnsNoiseSpace_ball ht₀
      (le_add_of_nonneg_right (le_max_right s 0)) (z + Real.exp (-t₀) • u))) ?_
  have h := (ConformalDimension.Chaos.isBandField_bandField hW').ae_eq s u
  rw [← hf]
  exact h

/-! ## 3. The occupation limit `Z = lim_j e^{β} H^1_j(φ₀)` -/

/-- `Z(ω) = lim_j e^{β} H^1_j(φ₀)(ω)` (natural times; `limUnder`, junk where the limit fails). -/
def occLim (P : Measure Ω) (V : WN d → Ω → ℝ) (β : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun j : ℕ => Real.exp β * occ P V β 1 j (CriticalCase.Chaos.harmonicH0 β) tent ω

theorem measurable_occLim (V : WN d → Ω → ℝ) (β : ℝ) : Measurable (occLim P V β) :=
  (StronglyMeasurable.limUnder fun j : ℕ => (measurable_const.mul
    (MinkowskiContent.Filtration.measurable_occ β 1 (Nat.cast_nonneg j)
      (CriticalCase.Chaos.measurable_harmonicH0 β) continuous_tent.measurable)).stronglyMeasurable).measurable

/-- The window occupation limit is measurable for the local fine noise. -/
theorem measurable_occLim_winW (hW : IsWhiteNoise P W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) (β : ℝ) :
    Measurable[locSigma P W t₀ z] (occLim P (winW W t₀ z) β) := by
  refine (@StronglyMeasurable.limUnder ℕ Ω ℝ (locSigma P W t₀ z) _ _ atTop _ _ _ _ fun j : ℕ => ?_).measurable
  refine StronglyMeasurable.const_mul ?_ _
  refine stronglyMeasurable_occ_of_ball (m := locSigma P W t₀ z) β 1 (Nat.cast_nonneg j)
    (CriticalCase.Chaos.measurable_harmonicH0 β) continuous_tent.measurable (fun x hx => tent_eq_zero hx)
    fun u _ x hx => ?_
  exact measurable_const.sub (measurable_bandField_winW hW ht₀ z u hx)

end Local

/-! ## 4. The uniform Paley–Zygmund bound -/

section PZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For an a.s. level-1 barrier limit `ν`: a.s., `e^{β} H^1_j(φ₀) → ν(φ₀)`, `Z = ν(φ₀)` and `∫⁻ φ₀ dν = Z`. -/
theorem ae_occLim_eq {V : WN d → Ω → ℝ} {β : ℝ} (hβd : β ^ 2 = 2 * d) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d β 1 (CriticalCase.Chaos.bandPathFun P V ω) (ν ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => Real.exp β * occ P V β 1 j (CriticalCase.Chaos.harmonicH0 β) tent ω) atTop
        (𝓝 (occLim P V β ω)) ∧
      ∫⁻ x, ENNReal.ofReal (tent x) ∂(ν ω) = ENNReal.ofReal (occLim P V β ω) := by
  filter_upwards [hν] with ω h
  have h1 : Tendsto (fun j : ℕ => Real.exp β * occ P V β 1 j (CriticalCase.Chaos.harmonicH0 β) tent ω) atTop
      (𝓝 (∫ x, tent x ∂(ν ω))) := by
    have h2 := (h.2 tent continuous_tent hasCompactSupport_tent).comp tendsto_natCast_atTop_atTop
    refine h2.congr fun j => ?_
    simp only [Function.comp]
    rw [← CriticalCase.Chaos.exp_mul_occ_eq_integral_barDens P V hβd 1 (Nat.cast_nonneg j) tent ω, mul_one]
  have hlim : occLim P V β ω = ∫ x, tent x ∂(ν ω) := h1.limUnder_eq
  have := h.1
  refine ⟨hlim ▸ h1, ?_⟩
  rw [hlim, ofReal_integral_eq_lintegral_ofReal
    (continuous_tent.integrable_of_hasCompactSupport hasCompactSupport_tent) (Eventually.of_forall tent_nonneg)]

/-- The uniform second-moment constant `C₂ = e^{2β}((h₀(1) c₀)² + harmL2ConstCrit d β 1 · c₀)`. -/
def secC (d : ℕ) (β : ℝ) : ℝ :=
  Real.exp (2 * β) * ((CriticalCase.Chaos.harmonicH0 β 1 * ∫ u, tent (d := d) u) ^ 2 +
    CriticalCase.Chaos.harmL2ConstCrit d β 1 * 1 * ∫ u, |tent (d := d) u|)

theorem secC_pos [NeZero d] {β : ℝ} : 0 < secC d β := by
  have h1 : 0 < CriticalCase.Chaos.harmonicH0 β 1 := CriticalCase.Chaos.harmonicH0_pos β one_pos
  have h2 := integral_tent_pos (d := d)
  have h3 := CriticalCase.Chaos.harmL2ConstCrit_nonneg d β zero_le_one
  have h4 : 0 ≤ ∫ u, |tent (d := d) u| := integral_nonneg fun _ => abs_nonneg _
  unfold secC
  positivity

/-- **First and second moments of `Z`**, uniformly over white noises: `E Z = c₀` and `E Z² ≤ C₂`. -/
theorem lintegral_occLim [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {V : WN d → Ω → ℝ} (hV : IsWhiteNoise P V) :
    ∫⁻ ω, ENNReal.ofReal (occLim P V β ω) ∂P = ENNReal.ofReal (∫ u, tent (d := d) u) ∧
      ∫⁻ ω, ENNReal.ofReal (occLim P V β ω) ^ 2 ∂P ≤ ENNReal.ofReal (secC d β) := by
  have := hV.isProbabilityMeasure
  obtain ⟨ν, hνm, hν, hint⟩ := CriticalCase.Chaos.exists_barrierLimit hd hβ hβd hV (a := 1) one_pos
  have hνmeas : Measurable ν := Measure.measurable_of_measurable_coe ν hνm
  have hae := ae_occLim_eq hβd hν
  constructor
  · have hbind : P.bind ν = volume := by
      ext B hB
      rw [Measure.bind_apply hB hνmeas.aemeasurable, hint B hB, ENNReal.ofReal_one, one_mul]
    calc ∫⁻ ω, ENNReal.ofReal (occLim P V β ω) ∂P = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (tent x) ∂(ν ω) ∂P :=
          lintegral_congr_ae (hae.mono fun ω h => h.2.symm)
      _ = ∫⁻ x, ENNReal.ofReal (tent x) ∂(P.bind ν) :=
          (Measure.lintegral_bind hνmeas.aemeasurable
            (ENNReal.measurable_ofReal.comp continuous_tent.measurable).aemeasurable).symm
      _ = ENNReal.ofReal (∫ u, tent (d := d) u) := by
          rw [hbind, ofReal_integral_eq_lintegral_ofReal integrable_tent (Eventually.of_forall tent_nonneg)]
  · set g : ℕ → Ω → ℝ≥0∞ := fun j ω =>
      ENNReal.ofReal ((Real.exp β * occ P V β 1 j (CriticalCase.Chaos.harmonicH0 β) tent ω) ^ 2) with hg
    have hgm : ∀ j, Measurable (g j) := fun j =>
      ENNReal.measurable_ofReal.comp ((measurable_const.mul (MinkowskiContent.Filtration.measurable_occ β 1
        (Nat.cast_nonneg j) (CriticalCase.Chaos.measurable_harmonicH0 β) continuous_tent.measurable)).pow_const 2)
    have hbd : ∀ j : ℕ, ∫⁻ ω, g j ω ∂P ≤ ENNReal.ofReal (secC d β) := by
      intro j
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have e : ∀ ω, occ P V β 1 j (CriticalCase.Chaos.harmonicH0 β) tent ω =
          occ P V β 1 j (CriticalCase.MK.Filtration.harmonicH0Pos β) tent ω := fun ω =>
        CriticalCase.MK.Filtration.occ_harmonicH0_eq_pos β 1 hj tent ω
      have hm : Measurable (occ P V β 1 j (CriticalCase.MK.Filtration.harmonicH0Pos β) tent) :=
        MinkowskiContent.Filtration.measurable_occ β 1 hj (CriticalCase.MK.Filtration.measurable_harmonicH0Pos β)
          continuous_tent.measurable
      have hB := CriticalCase.Chaos.abs_occ_harmonicH0Pos_le (P := P) (W := V) hβ 1 j integrable_tent
      have hi : Integrable (fun ω => occ P V β 1 j (CriticalCase.MK.Filtration.harmonicH0Pos β) tent ω ^ 2) P := by
        refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
          ((Real.exp (d * j) * (1 / β) * ∫ x, |tent (d := d) x|) ^ 2) (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
      have hL2 := CriticalCase.Chaos.integral_sq_occ_harmonicH0Pos_le hV hβ hβd one_pos
        continuous_tent.measurable integrable_tent abs_tent_le hj
      calc ∫⁻ ω, g j ω ∂P
          = ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * β) *
              occ P V β 1 j (CriticalCase.MK.Filtration.harmonicH0Pos β) tent ω ^ 2) ∂P := by
            refine lintegral_congr fun ω => ?_
            simp only [hg, e ω]
            congr 1
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        _ = ENNReal.ofReal (∫ ω, Real.exp (2 * β) *
              occ P V β 1 j (CriticalCase.MK.Filtration.harmonicH0Pos β) tent ω ^ 2 ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
              (Eventually.of_forall fun ω => by positivity)).symm
        _ ≤ ENNReal.ofReal (secC d β) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, secC]
            exact mul_le_mul_of_nonneg_left hL2 (Real.exp_pos _).le
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => g j ω) atTop (𝓝 (ENNReal.ofReal (occLim P V β ω ^ 2))) := by
      filter_upwards [hae] with ω h
      exact (ENNReal.continuous_ofReal.tendsto _).comp (h.1.pow 2)
    calc ∫⁻ ω, ENNReal.ofReal (occLim P V β ω) ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (occLim P V β ω ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          rcases le_total 0 (occLim P V β ω) with h | h
          · rw [ENNReal.ofReal_pow h]
          · rw [ENNReal.ofReal_of_nonpos h]; simp
      _ = ∫⁻ ω, liminf (fun j => g j ω) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ ω, g j ω ∂P) atTop := lintegral_liminf_le hgm
      _ ≤ ENNReal.ofReal (secC d β) := liminf_le_of_frequently_le' (Frequently.of_forall hbd)

/-- The Paley–Zygmund constant `η = c₀² / (8 C₂)`. -/
def pzEta (d : ℕ) (β : ℝ) : ℝ := (∫ u, tent (d := d) u) ^ 2 / (8 * secC d β)

theorem pzEta_pos [NeZero d] {β : ℝ} : 0 < pzEta d β := by
  have := integral_tent_pos (d := d)
  have := secC_pos (d := d) (β := β)
  unfold pzEta; positivity

/-- `y ≤ θ + K·1{θ < y} + y²/K` in `ℝ≥0∞` (`K ≠ 0, ⊤`). -/
theorem le_pz_bound {θ K y : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) :
    y ≤ θ + K * (if θ < y then 1 else 0) + y ^ 2 * K⁻¹ := by
  by_cases h1 : θ < y
  · simp only [h1, ↓reduceIte, mul_one]
    by_cases h2 : y ≤ K
    · exact h2.trans (le_add_right le_add_self)
    · rw [not_le] at h2
      refine le_trans ?_ le_add_self
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), pow_two]
      gcongr
  · exact (not_lt.1 h1).trans (le_add_right le_self_add)

theorem sq_integral_tent_le_secC (d : ℕ) (β : ℝ) : (∫ u, tent (d := d) u) ^ 2 ≤ secC d β := by
  have h3 := CriticalCase.Chaos.harmL2ConstCrit_nonneg d β zero_le_one
  have h4 : 0 ≤ ∫ u, |tent (d := d) u| := integral_nonneg fun _ => abs_nonneg _
  have e : Real.exp (2 * β) * (CriticalCase.Chaos.harmonicH0 β 1 * ∫ u, tent (d := d) u) ^ 2 =
      (∫ u, tent (d := d) u) ^ 2 := by
    rw [CriticalCase.Chaos.harmonicH0, mul_pow, mul_pow, one_pow, one_mul, ← Real.exp_nat_mul, ← mul_assoc,
      ← Real.exp_add]
    push_cast
    rw [show 2 * β + 2 * -(β * 1) = 0 by ring, Real.exp_zero, one_mul]
  unfold secC
  rw [mul_add, e]
  have : 0 ≤ Real.exp (2 * β) * (CriticalCase.Chaos.harmL2ConstCrit d β 1 * 1 * ∫ u, |tent (d := d) u|) := by
    positivity
  linarith

theorem pzEta_le_one [NeZero d] (β : ℝ) : pzEta d β ≤ 1 := by
  have h := sq_integral_tent_le_secC d β
  have := secC_pos (d := d) (β := β)
  unfold pzEta
  rw [div_le_one (by positivity)]
  linarith

/-- **Uniform Paley–Zygmund** (CHAOS §4.12 step 1): for every white noise, `P(Z > c₀/4) ≥ η`, `η = c₀²/(8C₂)` depending
only on `d, β`. -/
theorem pz_occLim [NeZero d] (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {V : WN d → Ω → ℝ} (hV : IsWhiteNoise P V) :
    ENNReal.ofReal (pzEta d β) ≤
      P {ω | ENNReal.ofReal ((∫ u, tent (d := d) u) / 4) < ENNReal.ofReal (occLim P V β ω)} := by
  have := hV.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := lintegral_occLim hd hβ hβd hV
  unfold pzEta
  set c₀ : ℝ := ∫ u, tent (d := d) u with hc₀
  set C : ℝ := secC d β with hC
  have hc0 : 0 < c₀ := integral_tent_pos
  have hC0 : 0 < C := secC_pos
  set Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (occLim P V β ω) with hY
  have hYm : Measurable Y := ENNReal.measurable_ofReal.comp (measurable_occLim V β)
  set θ : ℝ≥0∞ := ENNReal.ofReal (c₀ / 4) with hθ
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * C / c₀) with hK
  have hK0 : K ≠ 0 := by rw [hK, ENNReal.ofReal_ne_zero_iff]; positivity
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  set S : Set Ω := {ω | θ < Y ω} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hYm
  have hint : ∫⁻ ω, Y ω ∂P ≤ θ + K * P S + ENNReal.ofReal C * K⁻¹ := by
    calc ∫⁻ ω, Y ω ∂P ≤ ∫⁻ ω, (θ + K * S.indicator 1 ω + Y ω ^ 2 * K⁻¹) ∂P := lintegral_mono fun ω => by
          rw [indicator_apply]
          exact le_pz_bound hK0 hKt
      _ = θ + K * P S + (∫⁻ ω, Y ω ^ 2 ∂P) * K⁻¹ := by
          rw [lintegral_add_right' _ ((hYm.pow_const 2).mul_const _).aemeasurable,
            lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hKt, lintegral_indicator_one hSm,
            lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hK0)]
      _ ≤ θ + K * P S + ENNReal.ofReal C * K⁻¹ := by gcongr
  rw [h1] at hint
  have hPS : P S ≠ ⊤ := measure_ne_top P S
  set p : ℝ := (P S).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have e1 : K * P S = ENNReal.ofReal (4 * C / c₀ * p) := by
    rw [← ENNReal.ofReal_toReal hPS, ← ENNReal.ofReal_mul (by positivity)]
  have e2 : ENNReal.ofReal C * K⁻¹ = ENNReal.ofReal (c₀ / 4) := by
    rw [hK, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hC0.le]
    congr 1
    field_simp
  rw [e1, e2, hθ, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hint
  have h4 : c₀ / 2 ≤ 4 * C / c₀ * p := by linarith
  have h5 : c₀ ^ 2 ≤ 8 * C * p := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * c₀)
    rw [show 2 * c₀ * (4 * C / c₀ * p) = 8 * C * p by field_simp; ring,
      show 2 * c₀ * (c₀ / 2) = c₀ ^ 2 by ring] at this
    exact this
  rw [← ENNReal.ofReal_toReal hPS]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

end PZ

/-! ## 5. The coarse bad event -/

section Coarse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

open ConformalDimension.Chaos (cellM cell bandL)

/-- The coarse bad event at `(n, z)`: `H_n < −λn` somewhere on `B̄(z, e^{−n})`. -/
def coarseBad (P : Measure Ω) (W : WN d → Ω → ℝ) (lam : ℝ) (n : ℕ) (z : Rd d) : Set Ω :=
  {ω | ∃ u ∈ closedBall (0 : Rd d) 1, bandField P W n (z + Real.exp (-(n : ℝ)) • u) ω < -(lam * n)}

theorem mem_closedBall_affine {z u : Rd d} {r : ℝ} (hr : 0 ≤ r) (hu : u ∈ closedBall (0 : Rd d) 1) :
    z + r • u ∈ closedBall z r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr (mem_closedBall_zero_iff.1 hu)

theorem coarseBad_subset (lam : ℝ) (n : ℕ) (z : Rd d) :
    coarseBad P W lam n z ⊆ {ω | lam * n / 2 - cellM d ≤ |bandField P W n z ω|} ∪
      {ω | ∃ p ∈ cell n z, cellM d + lam * n / 2 < |bandField P W p.1 p.2 ω - bandField P W n z ω|} := by
  rintro ω ⟨u, hu, hlt⟩
  by_cases h : lam * n / 2 - cellM d ≤ |bandField P W n z ω|
  · exact Or.inl h
  · right
    rw [not_le] at h
    refine ⟨((n : ℝ), z + Real.exp (-(n : ℝ)) • u),
      mem_prod.2 ⟨⟨le_rfl, by linarith⟩, mem_closedBall_affine (Real.exp_pos _).le hu⟩, ?_⟩
    have h2 := (abs_lt.1 h).1
    calc cellM d + lam * n / 2 < bandField P W n z ω - bandField P W n (z + Real.exp (-(n : ℝ)) • u) ω := by
          linarith
      _ ≤ |bandField P W n (z + Real.exp (-(n : ℝ)) • u) ω - bandField P W n z ω| := by
          rw [abs_sub_comm]; exact le_abs_self _

/-- **Coarse tail** (CHAOS §4.12 step 3): for `n ≥ 1` with `4 cellM ≤ λn`,
`P(min_{B̄(z, e^{−n})} H_n < −λn) ≤ 2e^{−λ²n/32} + 2e^{−λ²n²/(8(2+2L))}`. -/
theorem measure_coarseBad_le (hW : IsWhiteNoise P W) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    (hcell : 4 * cellM d ≤ lam * n) (z : Rd d) :
    P (coarseBad P W lam n z) ≤ ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / 32 * n))) +
      ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) := by
  have := hW.isProbabilityMeasure
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have hL := ConformalDimension.Chaos.bandL_nonneg (d := d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measure_mono (coarseBad_subset lam n z)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · have hy : lam * n / 4 ≤ lam * n / 2 - cellM d := by linarith
    have hy0 : 0 ≤ lam * n / 4 := by positivity
    have hlaw := hH.hasLaw hW (Nat.cast_nonneg n) z
    have h := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hn0
      (le_of_eq (Real.coe_toNNReal _ (Nat.cast_nonneg n))) (hy0.trans hy)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    gcongr
    have hsq : (lam * n / 4) ^ 2 ≤ (lam * n / 2 - cellM d) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    have e : lam ^ 2 / 32 * n = (lam * n / 4) ^ 2 / (2 * n) := by field_simp; ring
    rw [e, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  · refine (ConformalDimension.Chaos.cell_tail hH hW n z (u := lam * n / 2) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 2
    field_simp
    ring

end Coarse

/-! ## 6. The pathwise lower bound -/

/-- If `ν' ≤ μ'` and the density `ρ ≥ c` on the closed unit ball, then
`c · ∫ φ₀ dν' ≤ (T_*(ρ μ'))(U)` for `T u = z + r u` and `B̄(z, r) ⊆ U`. -/
theorem mul_lintegral_tent_le_map {μ' ν' : Measure (Rd d)} (hle : ν' ≤ μ') (z : Rd d) {r : ℝ} (hr : 0 ≤ r)
    {U : Set (Rd d)} (hU : IsOpen U) (hzU : closedBall z r ⊆ U) {ρ : Rd d → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ u ∈ closedBall (0 : Rd d) 1, c ≤ ρ u) :
    c * ∫⁻ u, ENNReal.ofReal (tent u) ∂ν' ≤ Measure.map (fun u => z + r • u) (μ'.withDensity ρ) U := by
  have hT : Measurable fun u : Rd d => z + r • u := by fun_prop
  have hTU : MeasurableSet ((fun u : Rd d => z + r • u) ⁻¹' U) := hT hU.measurableSet
  have htm : Measurable fun u : Rd d => ENNReal.ofReal (tent u) :=
    ENNReal.measurable_ofReal.comp continuous_tent.measurable
  rw [Measure.map_apply hT hU.measurableSet, withDensity_apply _ hTU, ← lintegral_indicator hTU]
  calc c * ∫⁻ u, ENNReal.ofReal (tent u) ∂ν' ≤ c * ∫⁻ u, ENNReal.ofReal (tent u) ∂μ' := by
        gcongr
    _ = ∫⁻ u, c * ENNReal.ofReal (tent u) ∂μ' := (lintegral_const_mul c htm).symm
    _ ≤ ∫⁻ u, ((fun u : Rd d => z + r • u) ⁻¹' U).indicator ρ u ∂μ' := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ closedBall (0 : Rd d) 1
        · have hmem : u ∈ (fun u : Rd d => z + r • u) ⁻¹' U := hzU (mem_closedBall_affine hr hu)
          rw [indicator_of_mem hmem]
          calc c * ENNReal.ofReal (tent u) ≤ c * 1 := by
                gcongr; exact ENNReal.ofReal_le_one.2 (tent_le_one u)
            _ ≤ ρ u := by rw [mul_one]; exact hc u hu
        · rw [tent_eq_zero hu, ENNReal.ofReal_zero, mul_zero]; exact bot_le

/-! ## 7. One level -/

section Level

variable [NeZero d]

/-- The first basis vector. -/
def e1 : Rd d := EuclideanSpace.single (0 : Fin d) 1

theorem norm_e1 : ‖(e1 : Rd d)‖ = 1 := by simp [e1]

/-- The points `z_k = x₀ + 4e^{−n} k e₁` of level `n`. -/
def pt (x₀ : Rd d) (n k : ℕ) : Rd d := x₀ + (4 * Real.exp (-(n : ℝ)) * k) • e1

theorem dist_pt (x₀ : Rd d) (n j k : ℕ) :
    dist (pt x₀ n j) (pt x₀ n k) = 4 * Real.exp (-(n : ℝ)) * |(j : ℝ) - k| := by
  rw [dist_eq_norm, pt, pt, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_e1, mul_one, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_pos (by positivity)]

theorem disjoint_ball_pt (x₀ : Rd d) (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (ball (pt x₀ n j) (2 * Real.exp (-(n : ℝ)))) (ball (pt x₀ n k) (2 * Real.exp (-(n : ℝ)))) := by
  refine ball_disjoint_ball ?_
  rw [dist_pt]
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    have hz : ((j : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
    have h := Int.one_le_abs hz
    have e : ((|(j : ℤ) - k| : ℤ) : ℝ) = |(j : ℝ) - k| := by push_cast; rfl
    rw [← e]; exact_mod_cast h
  nlinarith [Real.exp_pos (-(n : ℝ))]

/-- The number of points at level `n`: `N_n = ⌊r eⁿ/8⌋`. -/
def numPts (r : ℝ) (n : ℕ) : ℕ := ⌊r * Real.exp n / 8⌋₊

theorem closedBall_pt_subset (x₀ : Rd d) {r : ℝ} (hr : 0 < r) (n : ℕ) {k : ℕ} (hk : k < numPts r n) :
    closedBall (pt x₀ n k) (Real.exp (-(n : ℝ))) ⊆ ball x₀ r := by
  intro y hy
  rw [mem_ball]
  rw [mem_closedBall] at hy
  have h1 : dist (pt x₀ n k) x₀ = 4 * Real.exp (-(n : ℝ)) * k := by
    rw [dist_eq_norm, pt, add_sub_cancel_left, norm_smul, norm_e1, mul_one, Real.norm_of_nonneg (by positivity)]
  have hk' : ((k : ℝ) + 1) ≤ r * Real.exp n / 8 := by
    have h2 : k + 1 ≤ numPts r n := hk
    calc ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ numPts r n := by exact_mod_cast h2
      _ ≤ r * Real.exp n / 8 := Nat.floor_le (by positivity)
  have he : Real.exp (-(n : ℝ)) * Real.exp n = 1 := by rw [← Real.exp_add]; simp
  have h3 := dist_triangle y (pt x₀ n k) x₀
  have h2 : Real.exp (-(n : ℝ)) * (4 * ((k : ℝ) + 1)) ≤ r / 2 := by
    calc Real.exp (-(n : ℝ)) * (4 * ((k : ℝ) + 1)) ≤ Real.exp (-(n : ℝ)) * (4 * (r * Real.exp n / 8)) := by
          gcongr
      _ = r / 2 * (Real.exp (-(n : ℝ)) * Real.exp n) := by ring
      _ = r / 2 := by rw [he, mul_one]
  nlinarith [Real.exp_pos (-(n : ℝ))]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

open CriticalCase.Chaos (IsCritLimit bandPathFun)

/-- **One level** (CHAOS §4.12 steps 2–4): with `κ = 2d + γλ`,
`P(M(U) < e^{−κn} c₀/4) ≤ Σ_{k < N_n} P(bad_k) + (1 − η)^{N_n}`. -/
theorem measure_lt_le_level (hd : 2 ≤ d) [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {U : Set (Rd d)} (hU : IsOpen U) {x₀ : Rd d} {r : ℝ} (hr : 0 < r) (hxU : ball x₀ r ⊆ U) (lam : ℝ) (n : ℕ) :
    P {ω | M ω U < ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n)) * ((∫ u, tent (d := d) u) / 4))} ≤
      ∑ k ∈ Finset.range (numPts r n), P (coarseBad P W lam n (pt x₀ n k)) +
        ENNReal.ofReal (1 - pzEta d γ) ^ numPts r n := by
  set N := numPts r n with hN
  set c₀ : ℝ := ∫ u, tent (d := d) u with hc₀
  set θ : ℝ≥0∞ := ENNReal.ofReal (c₀ / 4) with hθ
  have hW' : ∀ k : Fin N, IsWhiteNoise P (winW W n (pt x₀ n k)) := fun k =>
    MinkowskiContent.Field.isWhiteNoise_wnScale hW _ _
  have hνex := fun k : Fin N => CriticalCase.Chaos.exists_barrierLimit hd hγ hγd (hW' k) (a := 1) one_pos
  choose ν _ hν _ using hνex
  have hMex := fun k : Fin N => CriticalCase.Chaos.exists_critMeasure d γ hd hγ hγd P _ (hW' k)
  choose M' _ _ hM' using hMex
  set Z : Fin N → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (occLim P (winW W n (pt x₀ n k)) γ ω) with hZdef
  have hgood : ∀ᵐ ω ∂P, ∀ k : Fin N, (M ω = Measure.map (fun u => pt x₀ n k + Real.exp (-(n : ℝ)) • u)
      ((M' k ω).withDensity fun u => ENNReal.ofReal (Real.exp (γ * bandField P W n
        (pt x₀ n k + Real.exp (-(n : ℝ)) • u) ω - 2 * d * n)))) ∧ ν k ω ≤ M' k ω ∧
      ∫⁻ u, ENNReal.ofReal (tent u) ∂(ν k ω) = Z k ω := by
    refine ae_all_iff.2 fun k => ?_
    have hMk : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P (winW W n (pt x₀ n k)) ω) (M' k ω) :=
      (hM' k).mono fun ω h => h.1
    filter_upwards [CriticalCase.Chaos.ae_decomp hd hW hγ hγd hM (Nat.cast_nonneg n) (pt x₀ n k) hMk,
      CriticalCase.Chaos.ae_barrierLimit_le hd hγ hγd (hW' k) hMk (hν k), ae_occLim_eq hγd (hν k)]
      with ω h1 h2 h3
    exact ⟨h1, h2, h3.2⟩
  have hsub : {ω | M ω U < ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n)) * (c₀ / 4))} ≤ᵐ[P]
      ((⋃ k : Fin N, coarseBad P W lam n (pt x₀ n k)) ∪ ⋂ k : Fin N, {ω | Z k ω ≤ θ} : Set Ω) := by
    filter_upwards [hgood] with ω hω hlt
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_iInter, mem_ofPred_eq, not_or, not_exists, not_forall, not_le] at hcon
    obtain ⟨hnb, k, hk⟩ := hcon
    obtain ⟨h1, h2, h3⟩ := hω k
    have hlow : ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n))) * Z k ω ≤ M ω U := by
      rw [← h3, h1]
      refine mul_lintegral_tent_le_map h2 _ (Real.exp_pos _).le hU
        ((closedBall_pt_subset x₀ hr n k.2).trans hxU) fun u hu => ?_
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hH : -(lam * n) ≤ bandField P W n (pt x₀ n k + Real.exp (-(n : ℝ)) • u) ω :=
        not_lt.1 fun h => hnb k ⟨u, hu, h⟩
      have := mul_le_mul_of_nonneg_left hH hγ.le
      linarith
    have hlt2 : ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n)) * (c₀ / 4)) <
        ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n))) * Z k ω := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, mul_comm (ENNReal.ofReal (Real.exp _))]
      exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hk
    exact lt_irrefl _ ((hlt2.trans_le hlow).trans hlt)
  have hiI : iIndep (fun k : Fin N => locSigma P W n (pt x₀ n k)) P := by
    have h := MinkowskiContent.Field.iIndep_wnsSigma_filt hW
      (S := fun k : Fin N => ball (pt x₀ n k) (2 * Real.exp (-(n : ℝ))))
      (fun j k hjk => disjoint_ball_pt x₀ n fun h => hjk (Fin.ext h)) n
    exact h.precomp (Option.some_injective _)
  have hind : P (⋂ k : Fin N, {ω | Z k ω ≤ θ}) = ∏ k : Fin N, P {ω | Z k ω ≤ θ} :=
    hiI.meas_iInter fun k =>
      (ENNReal.measurable_ofReal.comp (measurable_occLim_winW hW (Nat.cast_nonneg n) _ γ)) measurableSet_Iic
  have hone : ∀ k : Fin N, P {ω | Z k ω ≤ θ} ≤ ENNReal.ofReal (1 - pzEta d γ) := fun k => by
    have hpz := pz_occLim hd hγ hγd (hW' k)
    have hm : MeasurableSet {ω | θ < Z k ω} :=
      measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (measurable_occLim _ γ))
    have e : {ω | Z k ω ≤ θ} = {ω | θ < Z k ω}ᶜ := by ext ω; simp [not_lt]
    rw [e, prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ pzEta_pos.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hpz 1
  calc P {ω | M ω U < ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n)) * (c₀ / 4))}
      ≤ P ((⋃ k : Fin N, coarseBad P W lam n (pt x₀ n k)) ∪ ⋂ k : Fin N, {ω | Z k ω ≤ θ}) :=
        measure_mono_ae hsub
    _ ≤ P (⋃ k : Fin N, coarseBad P W lam n (pt x₀ n k)) + P (⋂ k : Fin N, {ω | Z k ω ≤ θ}) :=
        measure_union_le _ _
    _ ≤ ∑ k : Fin N, P (coarseBad P W lam n (pt x₀ n k)) + ∏ k : Fin N, P {ω | Z k ω ≤ θ} :=
        add_le_add (measure_iUnion_fintype_le _ _) hind.le
    _ ≤ ∑ k ∈ Finset.range N, P (coarseBad P W lam n (pt x₀ n k)) + ENNReal.ofReal (1 - pzEta d γ) ^ N := by
        rw [Fin.sum_univ_eq_sum_range (fun k => P (coarseBad P W lam n (pt x₀ n k))) N]
        gcongr
        calc ∏ k : Fin N, P {ω | Z k ω ≤ θ} ≤ ENNReal.ofReal (1 - pzEta d γ) ^ (Finset.univ : Finset (Fin N)).card :=
              Finset.prod_le_pow_card _ _ _ fun k _ => hone k
          _ = ENNReal.ofReal (1 - pzEta d γ) ^ N := by rw [Finset.card_univ, Fintype.card_fin]

end Level

/-! ## 8. Summation -/

section Sum

open ConformalDimension.Chaos (cellM bandL)

/-- The explicit tail at level `n`:
`b_n = (r eⁿ/8)(2e^{−λ²n/32} + 2e^{−λ²n²/(8(2+2L))}) + e^{−η(r eⁿ/8 − 1)}`. -/
def bfun (d : ℕ) (γ lam r : ℝ) (n : ℕ) : ℝ :=
  r * Real.exp n / 8 * (2 * Real.exp (-(lam ^ 2 / 32 * n)) +
    2 * Real.exp (-(lam ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))) +
  Real.exp (-(pzEta d γ * (r * Real.exp n / 8 - 1)))

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

open CriticalCase.Chaos (IsCritLimit bandPathFun)

/-- **Level bound, explicit**: for `n ≥ 1` with `4 cellM ≤ λn`, `P(M(U) < e^{−κn} c₀/4) ≤ b_n`. -/
theorem measure_lt_le_bfun (hd : 2 ≤ d) [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {U : Set (Rd d)} (hU : IsOpen U) {x₀ : Rd d} {r : ℝ} (hr : 0 < r) (hxU : ball x₀ r ⊆ U) {lam : ℝ}
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) (hcell : 4 * cellM d ≤ lam * n) :
    P {ω | M ω U < ENNReal.ofReal (Real.exp (-((2 * d + γ * lam) * n)) * ((∫ u, tent (d := d) u) / 4))} ≤
      ENNReal.ofReal (bfun d γ lam r n) := by
  refine (measure_lt_le_level hd hW hγ hγd hM hU hr hxU lam n).trans ?_
  set N := numPts r n with hN
  set η := pzEta d γ with hη
  have hη0 : 0 < η := pzEta_pos
  have hη1 : η ≤ 1 := pzEta_le_one γ
  set t : ℝ := 2 * Real.exp (-(lam ^ 2 / 32 * n)) + 2 * Real.exp (-(lam ^ 2 / (8 * (2 + 2 * bandL d)) * n ^ 2))
    with ht
  have ht0 : 0 ≤ t := by positivity
  have hNle : (N : ℝ) ≤ r * Real.exp n / 8 := Nat.floor_le (by positivity)
  have hNge : r * Real.exp n / 8 - 1 ≤ N := by
    have h := Nat.lt_floor_add_one (r * Real.exp n / 8)
    change r * Real.exp n / 8 < (N : ℝ) + 1 at h
    linarith
  have h1 : ∑ k ∈ Finset.range N, P (coarseBad P W lam n (pt x₀ n k)) ≤ ENNReal.ofReal (r * Real.exp n / 8 * t) := by
    calc ∑ k ∈ Finset.range N, P (coarseBad P W lam n (pt x₀ n k))
        ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal t := by
          refine Finset.sum_le_sum fun k _ => (measure_coarseBad_le hW hlam hn hcell _).trans ?_
          rw [ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (N * t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (r * Real.exp n / 8 * t) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hNle ht0)
  have h2 : ENNReal.ofReal (1 - η) ^ N ≤ ENNReal.ofReal (Real.exp (-(η * (r * Real.exp n / 8 - 1)))) := by
    rw [← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - η) ^ N ≤ Real.exp (-η) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-η)]) N
      _ = Real.exp (-(η * N)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(η * (r * Real.exp n / 8 - 1))) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          exact mul_le_mul_of_nonneg_left hNge hη0.le
  calc ∑ k ∈ Finset.range N, P (coarseBad P W lam n (pt x₀ n k)) + ENNReal.ofReal (1 - η) ^ N
      ≤ ENNReal.ofReal (r * Real.exp n / 8 * t) + ENNReal.ofReal (Real.exp (-(η * (r * Real.exp n / 8 - 1)))) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (bfun d γ lam r n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), bfun]

omit [NeZero d] in
/-- **Summability** of `e^{a(n+1)} b_n` when `a + 1 < λ²/32` (`a = qκ`). -/
theorem summable_exp_mul_bfun {γ lam r a : ℝ} (hr : 0 < r) (hη : 0 < pzEta d γ) (hlam : 0 < lam)
    (ha : a + 1 < lam ^ 2 / 32) :
    Summable fun n : ℕ => Real.exp (a * (n + 1)) * bfun d γ lam r n := by
  have hL := ConformalDimension.Chaos.bandL_nonneg (d := d)
  set c : ℝ := lam ^ 2 / (8 * (2 + 2 * bandL d)) with hc
  set η := pzEta d γ with hηdef
  have hlam2 : 0 < lam ^ 2 := by positivity
  have hc0 : 0 < c := by positivity
  have hS1 : Summable fun n : ℕ => r / 4 * Real.exp a * Real.exp (n * (a + 1 - lam ^ 2 / 32)) :=
    (Real.summable_exp_nat_mul_iff.2 (by linarith)).mul_left _
  have hS2 : Summable fun n : ℕ => r / 4 * Real.exp a * Real.exp ((a + 1) * n - c * n ^ 2) :=
    (ConformalDimension.Chaos.summable_exp_mul_sub_sq hc0).mul_left _
  have hS3 : Summable fun n : ℕ => Real.exp (a + η) * Real.exp (a * n - η * r / 16 * n ^ 2) :=
    (ConformalDimension.Chaos.summable_exp_mul_sub_sq (by positivity)).mul_left _
  refine ((hS1.add hS2).add hS3).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · unfold bfun; positivity
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : Real.exp (a * (n + 1)) * (r * Real.exp n / 8 * (2 * Real.exp (-(lam ^ 2 / 32 * n)))) =
        r / 4 * Real.exp a * Real.exp (n * (a + 1 - lam ^ 2 / 32)) := by
      rw [show r / 4 * Real.exp a * Real.exp (n * (a + 1 - lam ^ 2 / 32)) =
        r / 4 * (Real.exp a * Real.exp (n * (a + 1 - lam ^ 2 / 32))) by ring, ← Real.exp_add]
      rw [show r * Real.exp n / 8 * (2 * Real.exp (-(lam ^ 2 / 32 * n))) =
        r / 4 * (Real.exp n * Real.exp (-(lam ^ 2 / 32 * n))) by ring, ← Real.exp_add]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have e2 : Real.exp (a * (n + 1)) * (r * Real.exp n / 8 * (2 * Real.exp (-(c * n ^ 2)))) =
        r / 4 * Real.exp a * Real.exp ((a + 1) * n - c * n ^ 2) := by
      rw [show r / 4 * Real.exp a * Real.exp ((a + 1) * n - c * n ^ 2) =
        r / 4 * (Real.exp a * Real.exp ((a + 1) * n - c * n ^ 2)) by ring, ← Real.exp_add]
      rw [show r * Real.exp n / 8 * (2 * Real.exp (-(c * n ^ 2))) =
        r / 4 * (Real.exp n * Real.exp (-(c * n ^ 2))) by ring, ← Real.exp_add]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have e3 : Real.exp (a * (n + 1)) * Real.exp (-(η * (r * Real.exp n / 8 - 1))) ≤
        Real.exp (a + η) * Real.exp (a * n - η * r / 16 * n ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hq := Real.quadratic_le_exp_of_nonneg hn
      have h5 : (n : ℝ) ^ 2 / 2 ≤ Real.exp n := by linarith
      have h6 : η * r * ((n : ℝ) ^ 2 / 2) ≤ η * r * Real.exp n := mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    have : Real.exp (a * (n + 1)) * bfun d γ lam r n =
        Real.exp (a * (n + 1)) * (r * Real.exp n / 8 * (2 * Real.exp (-(lam ^ 2 / 32 * n)))) +
        Real.exp (a * (n + 1)) * (r * Real.exp n / 8 * (2 * Real.exp (-(c * n ^ 2)))) +
        Real.exp (a * (n + 1)) * Real.exp (-(η * (r * Real.exp n / 8 - 1))) := by
      rw [bfun]; ring
    rw [this, e1, e2]
    linarith

theorem rpow_neg_anti {x y : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) (h : x ≤ y) : y ^ (-q) ≤ x ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hq)

/-- **Layer cake, crude**: for `e` positive, antitone, `e_j → 0`, and `q > 0`, every `x : ℝ≥0∞` has
`x^{−q} ≤ e₀^{−q} + Σ_j e_{j+1}^{−q} 1{x < e_j}`. -/
theorem rpow_neg_le_tsum {q : ℝ} (hq : 0 < q) {e : ℕ → ℝ} (he : ∀ j, 0 < e j) (hanti : Antitone e)
    (hlim : Tendsto e atTop (𝓝 0)) (x : ℝ≥0∞) :
    x ^ (-q) ≤ ENNReal.ofReal (e 0) ^ (-q) +
      ∑' j, ENNReal.ofReal (e (j + 1)) ^ (-q) * (if x < ENNReal.ofReal (e j) then 1 else 0) := by
  by_cases h0 : ENNReal.ofReal (e 0) ≤ x
  · exact (rpow_neg_anti hq.le h0).trans le_self_add
  rw [not_le] at h0
  by_cases hx0 : x = 0
  · have hpos : ENNReal.ofReal (e 1) ^ (-q) ≠ 0 := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    have htop : ∑' j, ENNReal.ofReal (e (j + 1)) ^ (-q) * (if x < ENNReal.ofReal (e j) then 1 else 0) = ⊤ := by
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm.le.trans
        (ENNReal.tsum_le_tsum fun j => ?_))
      have hc : x < ENNReal.ofReal (e j) := by rw [hx0]; exact ENNReal.ofReal_pos.2 (he j)
      simp only [hc, ↓reduceIte, mul_one]
      exact rpow_neg_anti hq.le (ENNReal.ofReal_le_ofReal (hanti (by omega)))
    rw [htop, add_top]
    exact le_top
  have hx : 0 < x := pos_iff_ne_zero.2 hx0
  have hex : ∃ j, ENNReal.ofReal (e (j + 1)) ≤ x := by
    have ht : Tendsto (fun j => ENNReal.ofReal (e (j + 1))) atTop (𝓝 0) := by
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp ((tendsto_add_atTop_iff_nat 1).2 hlim)
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hx)).exists
    exact ⟨j, hj.le⟩
  classical
  set j₀ := Nat.find hex with hj₀
  have hj₀1 : ENNReal.ofReal (e (j₀ + 1)) ≤ x := Nat.find_spec hex
  have hj₀2 : x < ENNReal.ofReal (e j₀) := by
    rcases Nat.eq_zero_or_eq_succ_pred j₀ with h | h
    · rw [h]; exact h0
    · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
      rw [not_le] at hmin
      rwa [show j₀ - 1 + 1 = j₀ by omega] at hmin
  calc x ^ (-q) ≤ ENNReal.ofReal (e (j₀ + 1)) ^ (-q) := rpow_neg_anti hq.le hj₀1
    _ = ENNReal.ofReal (e (j₀ + 1)) ^ (-q) * (if x < ENNReal.ofReal (e j₀) then 1 else 0) := by
        simp only [hj₀2, ↓reduceIte, mul_one]
    _ ≤ ∑' j, ENNReal.ofReal (e (j + 1)) ^ (-q) * (if x < ENNReal.ofReal (e j) then 1 else 0) :=
        ENNReal.le_tsum (f := fun j => ENNReal.ofReal (e (j + 1)) ^ (-q) *
          (if x < ENNReal.ofReal (e j) then 1 else 0)) j₀
    _ ≤ _ := le_add_self

end Sum

end CriticalCase.Chaos.NegMom

/-! ## 9. The headline -/

namespace CriticalCase.Chaos

open NegMom
open ConformalDimension.Chaos (cellM)

variable {d : ℕ}

/-- **CH-NEG headline** (node `ext.chaos.negative-moments`, contract `ext.chaos.negative-moments@crit-1`; CD l. 870–871,
"their mass on each fixed nonempty bounded open set has all negative moments"; CHAOS §4.12): for the critical chaos `M`
(a.s. the critical limit of the band field of a white noise) and every nonempty open `U` and `q > 0`,
`E[M(U)^{−q}] < ∞`. Plan block (ProbeC) verbatim, at `Ω : Type` with `2 ≤ d` (ruling CR17: the consumed predecessors
CH-DEC `ae_decomp`, CH-EX `exists_critMeasure`/`ae_barrierLimit_le` and CH-NU `exists_barrierLimit` are stated so).
Boundedness of `U` is not needed (`M(U) ≥ M(B)` for a ball `B ⊆ U`). -/
theorem lintegral_rpow_neg_lt_top [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {U : Set (Rd d)} (hU : IsOpen U) (hne : U.Nonempty) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, (M ω U) ^ (-q) ∂P < ⊤ := by
  -- a measurable version of `M`
  obtain ⟨M₀, hM₀m, -, hM₀⟩ := exists_critMeasure d γ hd hγ hγd P W hW
  have hMM : ∀ᵐ ω ∂P, M ω = M₀ ω := by
    filter_upwards [hM, hM₀] with ω h1 h2
    exact h1.unique h2.1
  rw [lintegral_congr_ae (g := fun ω => (M₀ ω U) ^ (-q)) (hMM.mono fun ω h => by simp only [h])]
  have hM₀' : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M₀ ω) := hM₀.mono fun ω h => h.1
  have hmeas : Measurable fun ω => M₀ ω U := (Measure.measurable_coe hU.measurableSet).comp hM₀m
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hxU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  -- constants
  set c₀ : ℝ := ∫ u, tent (d := d) u with hc₀
  have hc0 : 0 < c₀ := integral_tent_pos
  set lam : ℝ := 32 * (q * γ + q * 2 * d + 2) + 1 with hlamdef
  have hlam : 0 < lam := by positivity
  have hlam1 : 1 ≤ lam := by
    have : 0 ≤ q * γ + q * 2 * d + 2 := by positivity
    linarith
  have hκ0 : 0 < 2 * (d : ℝ) + γ * lam := by positivity
  have hcond : q * (2 * d + γ * lam) + 1 < lam ^ 2 / 32 := by
    have h1 : lam ^ 2 / 32 = lam * (q * γ + q * 2 * d + 2) + lam / 32 := by rw [hlamdef]; ring
    have h2 : q * 2 * d ≤ lam * (q * 2 * d) := le_mul_of_one_le_left (by positivity) hlam1
    rw [h1]
    nlinarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max 1 (4 * cellM d / lam))
  have hn₁1 : 1 ≤ n₁ := by exact_mod_cast (le_max_left _ _).trans hn₁
  have hcell : ∀ n : ℕ, n₁ ≤ n → 4 * cellM d ≤ lam * n := fun n hn => by
    have h := (le_max_right _ _).trans hn₁
    have h' : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hlam] at h
    nlinarith
  -- the levels
  set e : ℕ → ℝ := fun j => Real.exp (-((2 * d + γ * lam) * ((j + n₁ : ℕ) : ℝ))) * (c₀ / 4) with he
  have he0 : ∀ j, 0 < e j := fun j => by positivity
  have hanti : Antitone e := fun j k hjk => by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hjk n₁) hκ0.le
  have hlim : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ((j + n₁ : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n₁)
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hκ0))
    have h3 := h2.mul_const (c₀ / 4)
    rw [zero_mul] at h3
    exact h3
  -- the explicit level bound
  have hlev : ∀ j : ℕ, P {ω | M₀ ω U < ENNReal.ofReal (e j)} ≤ ENNReal.ofReal (bfun d γ lam r (j + n₁)) :=
    fun j => measure_lt_le_bfun hd hW hγ hγd hM₀' hU hr hxU hlam (by omega) (hcell _ (by omega))
  -- summability
  set K : ℝ := (c₀ / 4) ^ (-q) with hK
  set f : ℕ → ℝ := fun j => K * (Real.exp (q * (2 * d + γ * lam) * (((j + n₁ : ℕ) : ℝ) + 1)) *
    bfun d γ lam r (j + n₁)) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    have : 0 ≤ bfun d γ lam r (j + n₁) := by unfold bfun; positivity
    positivity
  have hfs : Summable f :=
    ((summable_nat_add_iff n₁).2 (summable_exp_mul_bfun hr pzEta_pos hlam hcond)).mul_left K
  have hterm : ∀ j : ℕ, ENNReal.ofReal (e (j + 1)) ^ (-q) * P {ω | M₀ ω U < ENNReal.ofReal (e j)} ≤
      ENNReal.ofReal (f j) := fun j => by
    rw [ENNReal.ofReal_rpow_of_pos (he0 _)]
    have e1 : e (j + 1) ^ (-q) = K * Real.exp (q * (2 * d + γ * lam) * (((j + n₁ : ℕ) : ℝ) + 1)) := by
      rw [he, hK]
      simp only
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, mul_comm]
      congr 2
      push_cast
      ring
    calc ENNReal.ofReal (e (j + 1) ^ (-q)) * P {ω | M₀ ω U < ENNReal.ofReal (e j)}
        ≤ ENNReal.ofReal (e (j + 1) ^ (-q)) * ENNReal.ofReal (bfun d γ lam r (j + n₁)) := by gcongr; exact hlev j
      _ = ENNReal.ofReal (f j) := by
          rw [← ENNReal.ofReal_mul (by positivity), e1, hf]
          simp only
          ring_nf
  -- integrate the crude layer cake
  have hS : ∀ j, MeasurableSet {ω | M₀ ω U < ENNReal.ofReal (e j)} := fun j =>
    measurableSet_lt hmeas measurable_const
  calc ∫⁻ ω, (M₀ ω U) ^ (-q) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (e 0) ^ (-q) + ∑' j, ENNReal.ofReal (e (j + 1)) ^ (-q) *
          {ω | M₀ ω U < ENNReal.ofReal (e j)}.indicator 1 ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (rpow_neg_le_tsum hq he0 hanti hlim (M₀ ω U)).trans_eq ?_
        congr 1
        refine tsum_congr fun j => ?_
        simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
    _ = ENNReal.ofReal (e 0) ^ (-q) + ∑' j, ENNReal.ofReal (e (j + 1)) ^ (-q) *
          P {ω | M₀ ω U < ENNReal.ofReal (e j)} := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun j => ((measurable_one.indicator (hS j)).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun j => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hS j)), lintegral_indicator_one (hS j)]
    _ ≤ ENNReal.ofReal (e 0) ^ (-q) + ∑' j, ENNReal.ofReal (f j) := by gcongr with j; exact hterm j
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs, ENNReal.ofReal_rpow_of_pos (he0 0)]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

set_option linter.unusedVariables false in
/-- **Node theorem `ext.chaos.negative-moments`** (contract `ext.chaos.negative-moments@crit-1`; CD l. 871, statement
source `chaos.negative-moments@L871`): at `γ = γ_c = √(2d)`, for the critical derivative chaos `μ_X` (a.s. the critical
limit of the band field of the white noise, node `ext.chaos.crit-measure`), each fixed nonempty bounded open set `A` and
every `b > 0`: `E[μ_X(A)^{−b}] < ∞`. The bound depends on `A` and `b` (CONSTANT_SCOPE). Boundedness is not used; the
proof is `lintegral_rpow_neg_lt_top`. -/
theorem ext_chaos_negative_moments [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {μX : Ω → Measure (Rd d)}
    (hμX : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (μX ω))
    {A : Set (Rd d)} (hA : IsOpen A) (hAne : A.Nonempty) (hAb : Bornology.IsBounded A) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ω, (μX ω A) ^ (-b) ∂P < ⊤ :=
  lintegral_rpow_neg_lt_top hd hW hγ hγd hμX hA hAne hb

/-- **Full support** (CD l. 870, CHAOS §4.12 step 6): a.s., `M(U) > 0` for every nonempty open `U` simultaneously
(negative moments on the countably many balls with centres in a countable dense set and radii `1/(k+1)`). -/
theorem ae_fullSupport [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω)) :
    ∀ᵐ ω ∂P, ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < M ω U := by
  obtain ⟨M₀, hM₀m, -, hM₀⟩ := exists_critMeasure d γ hd hγ hγd P W hW
  have hM₀' : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M₀ ω) := hM₀.mono fun ω h => h.1
  have hMM : ∀ᵐ ω ∂P, M ω = M₀ ω := by
    filter_upwards [hM, hM₀'] with ω h1 h2
    exact h1.unique h2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Rd d)
  have : Countable D := hDc.to_subtype
  -- each ball of the countable family has positive mass a.s.
  have hball : ∀ x : D, ∀ k : ℕ, ∀ᵐ ω ∂P, 0 < M₀ ω (ball (x : Rd d) (1 / ((k : ℝ) + 1))) := by
    intro x k
    have hopen : IsOpen (ball (x : Rd d) (1 / ((k : ℝ) + 1))) := isOpen_ball
    have hne : (ball (x : Rd d) (1 / ((k : ℝ) + 1))).Nonempty := nonempty_ball.2 (by positivity)
    have hmeas : Measurable fun ω => M₀ ω (ball (x : Rd d) (1 / ((k : ℝ) + 1))) :=
      (Measure.measurable_coe hopen.measurableSet).comp hM₀m
    have hlt := lintegral_rpow_neg_lt_top hd hW hγ hγd hM₀' hopen hne one_pos
    filter_upwards [ae_lt_top' (hmeas.pow_const (-1 : ℝ)).aemeasurable hlt.ne] with ω hω
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
    exact lt_irrefl _ hω
  filter_upwards [hMM, ae_all_iff.2 fun x : D => ae_all_iff.2 (hball x)] with ω hω h U hU hne
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y hy
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨x, hxD, hxb⟩ := hDd.exists_mem_open (isOpen_ball (x := y) (ε := 1 / ((k : ℝ) + 1)))
    (nonempty_ball.2 (by positivity))
  have hsub : ball x (1 / ((k : ℝ) + 1)) ⊆ U := by
    refine Subset.trans (fun z hz => ?_) hεU
    rw [mem_ball] at hz hxb ⊢
    linarith [dist_triangle z x y]
  rw [hω]
  exact (h ⟨x, hxD⟩ k).trans_le (measure_mono hsub)

end CriticalCase.Chaos
