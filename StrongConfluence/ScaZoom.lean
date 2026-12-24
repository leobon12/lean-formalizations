import StrongConfluence.LemStrip
import NonposCharge.Proofs.S10SysD

/-!
# The scale invariance of the stripped structure, part 1: the stripped structure in the coordinates `z + r·`

The noise `W^{z,r}` in the coordinates `z + r·` is the setup `zoom S z hr` of the noise set-up, on the same probability space. **`strip_zoom`**: almost surely, for the stripped metrics on the whole space,
`𝓛_s` of the setup `zoom S z hr` is `𝓛_{rs}(z + r·, z + r·)` of the setup `S`. The two occurrences of the unit cancel: `D(h)(z+ru, z+rv) = r^{ξq} e^{ξH_r(z)} D(h^{z,r})(u,v)` and
`e^{-ξH_{rs}(z+rx)} = e^{-ξH_r(z)} e^{-ξH_s^{z,r}(x)}` (the noise set-up).

In numbers: `strip_zoom_intDist` (`𝓛_{rs}^{[z+rF]}(z+ru, z+rv)`), `strip_zoom_weyl` (with a weight).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge.Proofs (affE continuous_affE affMet_intDist)
open AllChargeCovariance hiding intDist
open HigherDimLQGMetric (affineComp)
open scoped ENNReal

namespace StrongConfluence.Sca

variable {d : ℕ}

/-- `(Cw)·E = C (w·E)` -/
theorem weylMet_const_mul {E : ExtMetric (Space d)} (hE : Tkt.Reg E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {C : ℝ} (hC : 0 < C) (p : Space d × Space d) :
    weylMet E (fun x => C * w x) p = ENNReal.ofReal C * weylMet E w p := by
  have hv : ∀ {g : Space d → ℝ}, Continuous g → Continuous (g ∘ E.val) := fun hg => hg.comp (IsLocallyRegular.continuous_val hE)
  have hw' : Continuous fun x => C * w x := continuous_const.mul hw
  rw [Tkt.weylMet_val hE hw' (fun x => mul_pos hC (hpos x)) p, Tkt.weylMet_val hE hw hpos p, weyl_eq_weightedDistOn _ (hv hw') fun x => mul_pos hC (hpos x), weyl_eq_weightedDistOn _ (hv hw) hpos,
    ExtMetric.weightedDistOn_const_mul _ _ _ _ hC]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- the unit of the setup `zoom S z hr`: `r^{ξq} e^{ξH_r(z)}` -/
def zu (ξ q : ℝ) (S : Setup K P) (r : ℝ) (z : Space d) (ω : Ω) : ℝ := r ^ (ξ * q) * Real.exp (ξ * H S r ω z)

theorem zu_pos (ξ q : ℝ) (S : Setup K P) {r : ℝ} (hr : 0 < r) (z : Space d) (ω : Ω) : 0 < zu ξ q S r z ω := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

/-- `D(h)(z+ru, z+rv) = r^{ξq} e^{ξH_r(z)} D(h^{z,r})(u,v)` -/
theorem nrm_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ u v, nrm ξ ρ D (field S ω) (z + r • u, z + r • v) = ENNReal.ofReal (zu ξ q S r z ω) * nrm ξ ρ D (field (zoom S z hr) ω) (u, v) := by
  have := isProb S
  filter_upwards [(as_scaling (NeZero.pos d) hD z hr).field (inv_scalingAt hr z) P _ (isWholeSpaceField S)] with ω h u v
  have e : zu ξ q S r z ω * (Real.exp (ξ * -H S r ω z) * Real.exp (ξ * avg (field S ω) r z)) = Nrm.unit ξ q (field S ω) r z := by
    change r ^ (ξ * q) * Real.exp (ξ * H S r ω z) * _ = r ^ (ξ * q) * Real.exp (ξ * avg (field S ω) r z)
    rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_mul]
  refine (h u v).trans ?_
  rw [field_zoom, nrm_addC, nrm_affineComp, ← e, ENNReal.ofReal_mul (zu_pos ξ q S hr z ω).le, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mul_assoc]

/-- **The stripped metric in the coordinates `z + r·`.** -/
theorem strip_zoom (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂P, strip ξ q ρ D (zoom S z hr) s ω = affMet 1 ⟨r, hr⟩ z (strip ξ q ρ D S (r * s) ω) := by
  filter_upwards [nrm_zoom hD S z hr, H_zoom S z hr hs, nrm_reg hD S] with ω h1 h2 h3
  have hC := zu_pos ξ q S hr z ω
  let c : PosReal := ⟨(zu ξ q S r z ω)⁻¹, inv_pos.2 hC⟩
  have e1 : (nrm ξ ρ D (field (zoom S z hr) ω)).toExtMetric = affMet c ⟨r, hr⟩ z (nrm ξ ρ D (field S ω)).toExtMetric := ExtMetric.ext fun ⟨u, v⟩ => by
    rw [affMet_apply]
    change _ = ENNReal.ofReal (zu ξ q S r z ω)⁻¹ * nrm ξ ρ D (field S ω) (z + r • u, z + r • v)
    rw [h1 u v, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one, one_mul]; rfl
  have hw := continuous_wt ξ q S (r * s) ω
  have hp := wt_pos ξ q S (mul_pos hr hs) ω
  have e2 : wt ξ q (zoom S z hr) s ω = (fun y => zu ξ q S r z ω * wt ξ q S (r * s) ω y) ∘ affE ⟨r, hr⟩ z := funext fun x => by
    change _ = zu ξ q S r z ω * wt ξ q S (r * s) ω (z + r • x)
    rw [wt, wt, zu, h2 x, Real.mul_rpow hr.le hs.le, Real.rpow_neg hr.le]
    have h4 : -ξ * (H S (r * s) ω (z + r • x) - H S r ω z) = ξ * H S r ω z + -ξ * H S (r * s) ω (z + r • x) := by ring
    rw [h4, Real.exp_add]
    have h5 := (Real.rpow_pos_of_pos hr (ξ * q)).ne'
    field_simp
  rw [strip, e1, e2, NonposCharge.Proofs.Sys.weyl_affMet h3 c ⟨r, hr⟩ z (w := fun y => zu ξ q S r z ω * wt ξ q S (r * s) ω y) (continuous_const.mul hw) fun y => mul_pos hC (hp y)]
  refine ExtMetric.ext fun ⟨u, v⟩ => ?_
  rw [affMet_apply, affMet_apply, weylMet_const_mul h3 hw hp hC, ← mul_assoc]
  change ENNReal.ofReal (zu ξ q S r z ω)⁻¹ * _ * _ = ENNReal.ofReal 1 * _
  rw [← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne']; rfl

/-- `𝓛_{rs}(z+ru, z+rv)` -/
theorem strip_zoom_apply (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ u v, strip ξ q ρ D (zoom S z hr) s ω (u, v) = strip ξ q ρ D S (r * s) ω (z + r • u, z + r • v) := by
  filter_upwards [strip_zoom hD S z hr hs] with ω h u v
  rw [h, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]

/-- with a weight, given in the coordinates of `S` -/
theorem strip_zoom_weyl (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) →
      weylMet (strip ξ q ρ D (zoom S z hr) s ω) (fun x => w (z + r • x)) = affMet 1 ⟨r, hr⟩ z (weylMet (strip ξ q ρ D S (r * s) ω) w) := by
  filter_upwards [strip_zoom hD S z hr hs, strip_reg hD S (mul_pos hr hs)] with ω h h' w hw hpos
  rw [h]; exact NonposCharge.Proofs.Sys.weyl_affMet h' 1 ⟨r, hr⟩ z hw hpos

/-- **`(w𝓛_{rs})^{[z+rF]}(z+ru, z+rv)`**, for all sets `F` and all weights at once -/
theorem strip_zoom_intDist (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∀ w : Space d → ℝ, Continuous w → (∀ x, 0 < w x) → ∀ (F : Set (Space d)) (u v : Space d),
      intDist (weylMet (strip ξ q ρ D (zoom S z hr) s ω) fun x => w (z + r • x)) F u v = intDist (weylMet (strip ξ q ρ D S (r * s) ω) w) ((fun x => z + r • x) '' F) (z + r • u) (z + r • v) := by
  filter_upwards [strip_zoom_weyl hD S z hr hs] with ω h w hw hpos F u v
  rw [h w hw hpos, affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul]; rfl

end StrongConfluence.Sca
