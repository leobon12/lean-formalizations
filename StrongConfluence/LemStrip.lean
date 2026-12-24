import StrongConfluence.TktWeight
import StrongConfluence.NrmMeas
import StrongConfluence.LemNoise

/-!
# The stripped structure `𝓛_r` and the shifts of the noise

`strip ξ q ρ D S r ω`: the metric `𝓛_r = r^{-ξq} e^{-ξH_r}·D(h)`; then `𝓛_r(P)` is `(strip …).len P a b`, `𝓛_r^{[F]}(x,y)` is `intDist (strip …) F x y`.

* `strip_reg`: almost surely it is in the class `Tkt.Reg`.
* **`strip_shift`**: the shift of the noise by `u` multiplies `𝓛_r` by `e^{ξβ}`, `β = bump K (Ioo 0 r) u` the change of `X_r`.
* `strip_shift_eq`: if `u` vanishes on `𝒲(F,r)`, then `(w𝓛_r)^{[F]}` is unchanged. `strip_shift_top`: for every `u` and compact `F`, finiteness of `𝓛_r^{[F]}(x,y)` is unchanged.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Lem

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- the weight of `𝓛_r` -/
def wt (ξ q : ℝ) (S : Setup K P) (r : ℝ) (ω : Ω) (x : Space d) : ℝ := r ^ (-(ξ * q)) * Real.exp (-ξ * H S r ω x)

/-- **The stripped metric `𝓛_r = r^{-ξq} e^{-ξH_r}·D(h)`**. -/
def strip (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (r : ℝ) (ω : Ω) : ExtMetric (Space d) :=
  weylMet (nrm ξ ρ D (field S ω)).toExtMetric (wt ξ q S r ω)

theorem wt_pos (ξ q : ℝ) (S : Setup K P) {r : ℝ} (hr : 0 < r) (ω : Ω) (x : Space d) : 0 < wt ξ q S r ω x := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
theorem continuous_wt (ξ q : ℝ) (S : Setup K P) (r : ℝ) (ω : Ω) : Continuous (wt ξ q S r ω) := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (H S r ω).continuous))

theorem isProb (S : Setup K P) : IsProbabilityMeasure P := (isGauss S.whiteNoise).isProb

theorem nrm_reg (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) : ∀ᵐ ω ∂P, Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric := by
  have := isProb S
  exact ((as_good hD).field inv_good P _ (isWholeSpaceField S)).mono fun _ h => h.regular

theorem strip_reg (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, Tkt.Reg (strip ξ q ρ D S r ω) :=
  (nrm_reg hD S).mono fun ω h => NonposCharge.Proofs.weylMet_isLocallyRegular h (continuous_wt ξ q S r ω) (wt_pos ξ q S hr ω)

/-- the metric after a shift -/
theorem nrm_shift (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} {a b R : ℝ} (hθ : IsShift S u θ) (hu : IsBoxed u a b R) :
    ∀ᵐ ω ∂P, (nrm ξ ρ D (field S (θ ω))).toExtMetric = weylMet (nrm ξ ρ D (field S ω)).toExtMetric fun x => Real.exp (ξ * (bump K (Ioi 0) u x - bump K (Ici 1) u 0)) := by
  have := isProb S
  filter_upwards [shift_field hθ hu, (as_weylAt hd hD (fTest K hu)).field (inv_weylAt _) P _ (isWholeSpaceField S), nrm_reg hD S] with ω h1 h2 h3
  have hf : Continuous (bump K (Ioi 0) u) := (contDiff_bump K hu).continuous
  have hf' : Continuous fun x => Real.exp (ξ * (bump K (Ioi 0) u x - bump K (Ici 1) u 0)) := Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))
  refine ExtMetric.ext fun x => Eq.trans ?_ (Tkt.weylMet_val h3 hf' (fun _ => Real.exp_pos _) x).symm
  have h4 : (nrm ξ ρ D (field S (θ ω))) x = ENNReal.ofReal (Real.exp (ξ * -bump K (Ici 1) u 0)) * weyl (nrm ξ ρ D (field S ω)).toExtMetric (fun y => Real.exp (ξ * bump K (Ioi 0) u y)) x := by
    rw [h1, nrm_addC]; congr 1; exact h2 x
  refine Eq.trans h4 ?_
  have hf0 : Continuous fun x => Real.exp (ξ * bump K (Ioi 0) u x) := Real.continuous_exp.comp (continuous_const.mul hf)
  have hv : ∀ {g : Space d → ℝ}, Continuous g → Continuous (g ∘ (nrm ξ ρ D (field S ω)).toExtMetric.val) := fun hg => hg.comp (IsLocallyRegular.continuous_val h3)
  rw [weyl_eq_weightedDistOn _ (hv hf0) fun _ => Real.exp_pos _,
    weyl_eq_weightedDistOn _ (hv hf') fun _ => Real.exp_pos _,
    ← ExtMetric.weightedDistOn_const_mul _ _ _ _ (Real.exp_pos _)]
  congr 1; funext y
  rw [← Real.exp_add]; congr 1; ring

/-- **The shift by `u` multiplies `𝓛_r` by `e^{ξβ}`, `β` the change of `X_r`.** -/
theorem strip_shift (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} {a b R r : ℝ} (hr : 0 < r) (hθ : IsShift S u θ) (hu : IsBoxed u a b R) :
    ∀ᵐ ω ∂P, strip ξ q ρ D S r (θ ω) = weylMet (strip ξ q ρ D S r ω) fun x => Real.exp (ξ * bump K (Ioo 0 r) u x) := by
  filter_upwards [nrm_shift hd hD hθ hu, shift_H hθ hu hr, nrm_reg hD S] with ω h1 h2 h3
  have hf : Continuous (bump K (Ioi 0) u) := (contDiff_bump K hu).continuous
  have hb : Continuous (bump K (Ioo 0 r) u) := (contDiff_bump_below K hu r).continuous
  have hf' : Continuous fun x => Real.exp (ξ * (bump K (Ioi 0) u x - bump K (Ici 1) u 0)) := Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))
  have hb' : Continuous fun x => Real.exp (ξ * bump K (Ioo 0 r) u x) := Real.continuous_exp.comp (continuous_const.mul hb)
  rw [strip, h1, Tkt.weylMet_mul h3 hf' (fun _ => Real.exp_pos _) (continuous_wt ξ q S r (θ ω)) (wt_pos ξ q S hr (θ ω)),
    strip, Tkt.weylMet_mul h3 (continuous_wt ξ q S r ω) (wt_pos ξ q S hr ω) hb' fun _ => Real.exp_pos _]
  congr 1; funext x
  rw [wt, wt, h2 x, bump_Ioi_zero K hu hr x, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- **`(w𝓛_r)^{[F]}` does not feel the noise off `𝒲(F,r)`.** -/
theorem strip_shift_eq (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} {a b R r c : ℝ} (hc : IsKernelRadius K c) (hr : 0 < r) (hθ : IsShift S u θ)
    (hu : IsBoxed u a b R) {F : Set (Space d)} (h0 : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ region c F r → u p = 0) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ∀ᵐ ω ∂P, Tkt.inMet (weylMet (strip ξ q ρ D S r (θ ω)) w) F = Tkt.inMet (weylMet (strip ξ q ρ D S r ω) w) F := by
  filter_upwards [strip_shift hd hD hr hθ hu, strip_reg hD S hr] with ω h1 h2
  have hb : Continuous fun x => Real.exp (ξ * bump K (Ioo 0 r) u x) := Real.continuous_exp.comp (continuous_const.mul (contDiff_bump_below K hu r).continuous)
  rw [h1, Tkt.weylMet_mul h2 hb (fun _ => Real.exp_pos _) hw hpos]
  refine Tkt.inMet_weylMet_congr h2 (hw.mul hb) (fun x => mul_pos (hpos x) (Real.exp_pos _)) hw hpos fun x hx => ?_
  rw [bump_below_eq_zero_of_region hc h0 x hx, mul_zero, Real.exp_zero, mul_one]

/-- **Finiteness of `𝓛_r^{[F]}(x,y)`, `F` compact, is unchanged by every shift.** -/
theorem strip_shift_top (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} {a b R r : ℝ} (hr : 0 < r) (hθ : IsShift S u θ)
    (hu : IsBoxed u a b R) {F : Set (Space d)} (hF : IsCompact F) : ∀ᵐ ω ∂P, ∀ x y, intDist (strip ξ q ρ D S r (θ ω)) F x y < ∞ ↔ intDist (strip ξ q ρ D S r ω) F x y < ∞ := by
  filter_upwards [strip_shift hd hD hr hθ hu, strip_reg hD S hr] with ω h1 h2 x y
  have hb : Continuous fun x => Real.exp (ξ * bump K (Ioo 0 r) u x) := Real.continuous_exp.comp (continuous_const.mul (contDiff_bump_below K hu r).continuous)
  obtain ⟨Λ, hΛ⟩ := hF.bddAbove_image hb.continuousOn
  obtain ⟨l, hl, hl'⟩ := S17.exists_pos_le_on_compact hb (fun _ => Real.exp_pos _) hF
  rw [h1]
  constructor <;> intro h
  · have h3 := (Tkt.le_intDist_weylMet h2 hb (fun _ => Real.exp_pos _) hl hl' x y).trans_lt h
    exact lt_top_iff_ne_top.2 fun h4 => by rw [h4, ENNReal.mul_top (ENNReal.ofReal_pos.2 hl).ne'] at h3; exact lt_irrefl _ h3
  · refine (Tkt.intDist_weylMet_le h2 hb (fun _ => Real.exp_pos _) (Λ := max Λ 1) (by positivity) (fun z hz => (hΛ (mem_image_of_mem _ hz)).trans (le_max_left _ _)) x y).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

end StrongConfluence.Lem
