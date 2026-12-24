import ChargeContinuity.R4Wt

/-!
# `StR4`, part 2: the sum `f_Z` of the shifts of labelled sites

`Sit r 𝒮 lab`: sites in the shell at distances `≥ 24 r`, labels supported in `1/20 < |x| < 1`. `ff lab r Z` is the sum `f_Z` of the statement of `StR4` and `W w₀ t (ff lab r Z) = w₀ e^{t f_Z}` its weight. Near a site only the term of this site is seen.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4
variable {d : ℕ}

/-- sites at one radius with their labels -/
structure Sit (r : ℝ) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)) : Prop where
  pos : 0 < r
  small : r ≤ 1 / 240
  shell : ∀ z ∈ 𝒮, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100
  apart : ∀ z ∈ 𝒮, ∀ z' ∈ 𝒮, z ≠ z' → 24 * r ≤ ‖z - z'‖
  support : ∀ z ∈ 𝒮, ∀ x, lab z x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1

open Classical in
/-- `f_Z` -/
def ff (lab : Space d → C(Space d, ℝ)) (r : ℝ) (Z : Finset (Space d)) : C(Space d, ℝ) := fsum (Z.image fun z => (z, lab z)) r

/-- the weight `w₀ e^{tf}` -/
def W (w₀ : Space d → ℝ) (t : ℝ) (f : C(Space d, ℝ)) (x : Space d) : ℝ := w₀ x * Real.exp (t * f x)

variable {r t : ℝ} {𝒮 Z : Finset (Space d)} {lab : Space d → C(Space d, ℝ)} {x z : Space d} {w₀ : Space d → ℝ} {p : ℝ}

theorem ff_eq (lab : Space d → C(Space d, ℝ)) (r : ℝ) (Z : Finset (Space d)) : ff lab r Z = ∑ z ∈ Z, plc (lab z) z r := by
  classical
  rw [ff, fsum, Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]

theorem ff_apply (lab : Space d → C(Space d, ℝ)) (r : ℝ) (Z : Finset (Space d)) (x : Space d) : ff lab r Z x = ∑ z ∈ Z, plc (lab z) z r x := by
  rw [ff_eq, ContinuousMap.sum_apply]

theorem ff_empty (lab : Space d → C(Space d, ℝ)) (r : ℝ) : ff lab r ∅ = 0 := by rw [ff_eq, Finset.sum_empty]
theorem ff_single (lab : Space d → C(Space d, ℝ)) (r : ℝ) (z : Space d) : ff lab r {z} = plc (lab z) z r := by rw [ff_eq, Finset.sum_singleton]
theorem ff_erase [DecidableEq (Space d)] (lab : Space d → C(Space d, ℝ)) (r : ℝ) (h : z ∈ Z) : plc (lab z) z r + ff lab r (Z.erase z) = ff lab r Z := by
  rw [ff_eq, ff_eq]; exact Finset.add_sum_erase Z (fun z => plc (lab z) z r) h

namespace Sit

theorem plc_zero (h : Sit r 𝒮 lab) (hz : z ∈ 𝒮) (hx : r ≤ ‖x - z‖) : plc (lab z) z r x = 0 := by
  by_contra h0
  exact absurd (SkelR.lt_of_ne (h.support z hz) h.pos h0) (not_lt.2 hx)

theorem ff_zero (h : Sit r 𝒮 lab) (hZ : Z ⊆ 𝒮) (hx : ∀ z ∈ Z, r ≤ ‖x - z‖) : ff lab r Z x = 0 := by
  rw [ff_apply]; exact Finset.sum_eq_zero fun z hz => h.plc_zero (hZ hz) (hx z hz)

theorem far (h : Sit r 𝒮 lab) (hz : z ∈ 𝒮) {z' : Space d} (hz' : z' ∈ 𝒮) (hne : z' ≠ z) (hx : ‖x - z‖ ≤ 12 * r) : r ≤ ‖x - z'‖ := by
  have h1 := h.apart z' hz' z hz hne
  have h2 : ‖z' - z‖ ≤ ‖x - z‖ + ‖x - z'‖ := by
    rw [show z' - z = (x - z) - (x - z') by abel]; exact norm_sub_le _ _
  linarith [h.pos]

theorem ff_off (h : Sit r 𝒮 lab) (hZ : Z ⊆ 𝒮) (hz : z ∈ 𝒮) (hzZ : z ∉ Z) (hx : ‖x - z‖ ≤ 12 * r) : ff lab r Z x = 0 :=
  h.ff_zero hZ fun _ hz' => h.far hz (hZ hz') (fun e => hzZ (e ▸ hz')) hx

theorem ff_near (h : Sit r 𝒮 lab) (hZ : Z ⊆ 𝒮) (hz : z ∈ Z) (hx : ‖x - z‖ ≤ 12 * r) : ff lab r Z x = plc (lab z) z r x := by
  rw [ff_apply]
  exact Finset.sum_eq_single z (fun z' hz' hne => h.plc_zero (hZ hz') (h.far (hZ hz) (hZ hz') hne hx)) fun h1 => absurd hz h1

theorem ff_cases (h : Sit r 𝒮 lab) (hZ : Z ⊆ 𝒮) (x : Space d) : ff lab r Z x = 0 ∨ ∃ z ∈ Z, ‖x - z‖ < r ∧ ff lab r Z x = lab z (r⁻¹ • (x - z)) := by
  by_cases h0 : ∀ z ∈ Z, r ≤ ‖x - z‖
  · exact Or.inl (h.ff_zero hZ h0)
  · push Not at h0
    obtain ⟨z, hz, h1⟩ := h0
    exact Or.inr ⟨z, hz, h1, h.ff_near hZ hz (by linarith [h.pos])⟩

theorem plat (h : Sit r 𝒮 lab) (hz : z ∈ 𝒮) (hx : ‖x - z‖ ≤ 12 * r) : x ∈ platA d := by
  have h1 := h.shell z hz
  have h2 := norm_sub_norm_le z x
  have h3 := norm_sub_norm_le x z
  rw [norm_sub_rev] at h2
  have := h.small
  exact mem_platA.2 ⟨by linarith, by linarith⟩

theorem supp (h : Sit r 𝒮 lab) (hZ : Z ⊆ 𝒮) (hx : ff lab r Z x ≠ 0) : 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5 := by
  rcases h.ff_cases hZ x with h0 | ⟨z, hz, h1, -⟩
  · exact absurd h0 hx
  · have h4 := h.shell z (hZ hz)
    have h2 := norm_sub_norm_le z x
    have h3 := norm_sub_norm_le x z
    rw [norm_sub_rev] at h2
    have := h.small
    exact ⟨by linarith, by linarith⟩

end Sit

theorem plat_sub : platA d ⊆ annA d := fun x hx => by
  have h := mem_platA.1 hx
  exact mem_annA.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mem_insR : x ∈ insR z r ↔ r / 200 < ‖x - z‖ ∧ ‖x - z‖ < 12 * r := by
  rw [insR, oband_round]
  change r * (1 / 200) < _ ∧ _ < r * 12 ↔ _
  rw [show r * (1 / 200) = r / 200 by ring, show r * 12 = 12 * r by ring]

theorem Sit.insR_sub (h : Sit r 𝒮 lab) (hz : z ∈ 𝒮) : insR z r ⊆ platA d := fun _ hx => h.plat hz (mem_insR.1 hx).2.le

theorem W_cont (hw : IsBdyWeight (annA d) w₀ p (platA d)) (t : ℝ) (f : C(Space d, ℝ)) : ContinuousOn (W w₀ t f) (annA d) :=
  (A6.bdy_cont hw).mul (Real.continuous_exp.comp (f.continuous.const_mul t)).continuousOn

theorem W_pos (hw : IsBdyWeight (annA d) w₀ p (platA d)) (t : ℝ) (f : C(Space d, ℝ)) : ∀ x ∈ annA d, 0 < W w₀ t f x := fun x hx => mul_pos (A6.bdy_pos hw x hx) (Real.exp_pos _)

theorem W_zero {f : C(Space d, ℝ)} (h : f x = 0) : W w₀ t f x = w₀ x := by rw [W, h, mul_zero, Real.exp_zero, mul_one]

theorem W_plat (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hx : x ∈ platA d) (f : C(Space d, ℝ)) : W w₀ t f x = Real.exp (t * f x) := by rw [W, hw.plateau x hx, one_mul]

theorem exp_cont (t : ℝ) (f : C(Space d, ℝ)) : Continuous fun x => Real.exp (t * f x) := Real.continuous_exp.comp (f.continuous.const_mul t)

/-! ### Distances for `w₀ e^{tf_Z}` near a site -/

variable {M : ExtMetric (Space d)}

theorem Sit.wdist_near (h : Sit r 𝒮 lab) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hM : Reg M) (hz : z ∈ 𝒮) {f f' : C(Space d, ℝ)} (hf : ∀ x ∈ insR z r, f x = f' x) (x y : Space d) :
    wdist M (W w₀ t f) (annA d) x y ≤ intDist (weylMet M fun x => Real.exp (t * f' x)) (insR z r) x y := by
  refine (A6.wdist_anti ((h.insR_sub hz).trans plat_sub) x y).trans (le_of_eq ?_)
  exact A6.wdist_eq_intDist hM (exp_cont t f') (fun _ => Real.exp_pos _) (fun x hx => by rw [W_plat hw (h.insR_sub hz hx), hf x hx]) x y

theorem Sit.wdist_off (h : Sit r 𝒮 lab) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hz : z ∈ 𝒮) {f : C(Space d, ℝ)} (hf : ∀ x ∈ insR z r, f x = 0) (x y : Space d) :
    wdist M (W w₀ t f) (annA d) x y ≤ intDist M (insR z r) x y :=
  wdist_le_intDist ((h.insR_sub hz).trans plat_sub) (fun x hx => by rw [W_zero (hf x hx), hw.plateau x (h.insR_sub hz hx)]) x y

end ChargeContinuity.R4
