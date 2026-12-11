import PositiveQMetric.Field.WhiteNoise
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite menu errors and retained moments

SV-11.9; Proposition 12.3, paper p. 42, text lines 2268–2283.
Menus contain only deterministic rational points. The small-point estimate
is used before the limit, and Fatou passes the resulting finite-menu moment.
No estimate at an endpoint chosen after observing the field is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Fatou passes a uniform eventual power-moment bound to a retained scalar.
The exponent may be negative, as needed for retained annular crossings. -/
theorem s11_retained_power_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (p : ℝ)
    (hf : ∀ n, Measurable (f n))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    {K : ℝ≥0∞} (hbound : ∀ᶠ n in atTop, ∫⁻ ω, f n ω ^ p ∂P ≤ K) :
    ∫⁻ ω, g ω ^ p ∂P ≤ K := by
  have hpow : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω ^ p) atTop (𝓝 (g ω ^ p)) :=
    hconv.mono fun _ h => h.ennrpow_const p
  calc
    ∫⁻ ω, g ω ^ p ∂P = ∫⁻ ω, liminf (fun n => f n ω ^ p) atTop ∂P := by
      apply lintegral_congr_ae
      exact hpow.mono fun _ h => h.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop :=
      lintegral_liminf_le fun n => ENNReal.continuous_rpow_const.measurable.comp (hf n)
    _ ≤ K := (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) hbound)

/-- Positive retained moments exclude infinite scalar limits (SV-11.2). -/
theorem s11_retained_scalar_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    {p : ℝ} (hp : 0 < p) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hbound : ∀ᶠ n in atTop, ∫⁻ ω, f n ω ^ p ∂P ≤ K) :
    ∀ᵐ ω ∂P, g ω < ∞ := by
  have hb := s11_retained_power_moment P f g p hf hconv hbound
  exact (ae_lt_top (ENNReal.continuous_rpow_const.measurable.comp hg)
    (ne_top_of_le_ne_top hK hb)).mono fun _ h => (ENNReal.rpow_lt_top_iff_of_pos hp).mp h

/-- Negative retained moments exclude zero crossing limits (SV-11.2). -/
theorem s11_retained_scalar_positive {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    {p : ℝ} (hp : p < 0) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hbound : ∀ᶠ n in atTop, ∫⁻ ω, f n ω ^ p ∂P ≤ K) :
    ∀ᵐ ω ∂P, 0 < g ω := by
  have hb := s11_retained_power_moment P f g p hf hconv hbound
  filter_upwards [ae_lt_top (ENNReal.continuous_rpow_const.measurable.comp hg)
    (ne_top_of_le_ne_top hK hb)] with ω hω
  exact bot_lt_iff_ne_bot.mpr fun hzero =>
    hω.ne (ENNReal.rpow_eq_top_iff.mpr (Or.inl ⟨hzero, hp⟩))

/-- Converting the deterministic menu diameter bound into geometric moment
decay uses only monotonicity and multiplication of nonnegative real powers. -/
theorem s11_power_bound_of_geometric_distance {a c r : ℝ≥0∞} {β : ℝ}
    (hβ : 0 ≤ β) (j : ℕ) (ha : a ≤ c * r ^ j) :
    a ^ β ≤ c ^ β * (r ^ β) ^ j := by
  calc
    a ^ β ≤ (c * r ^ j) ^ β := ENNReal.rpow_le_rpow ha hβ
    _ = c ^ β * (r ^ β) ^ j := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.rpow_natCast_mul,
        mul_comm (j : ℝ) β, ENNReal.rpow_mul_natCast]

/-- A finite deterministic menu has a retained maximum, obtained from the
retained point coordinates without any further extraction. -/
theorem s11_tendsto_finite_menu {ι : Type*} (F : Finset ι)
    (f : ℕ → ι → ℝ≥0∞) (g : ι → ℝ≥0∞)
    (h : ∀ v ∈ F, Tendsto (fun n => f n v) atTop (𝓝 (g v))) :
    Tendsto (fun n => F.sup (f n)) atTop (𝓝 (F.sup g)) :=
  Filter.Tendsto.finset_sup_nhds_apply h

/-- The elementary finite-menu estimate, valid at every positive real power. -/
theorem s11_finite_menu_power_le_sum {ι : Type*} (F : Finset ι)
    (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (F.sup f) ^ p ≤ ∑ v ∈ F, f v ^ p := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | @insert v F hv hF =>
      rw [Finset.sup_insert, Finset.sum_insert hv]
      rcases le_total (f v) (F.sup f) with h | h
      · rw [sup_eq_right.mpr h]
        exact hF.trans (le_add_left le_rfl)
      · rw [sup_eq_left.mpr h]
        exact le_add_right le_rfl

/-- Deterministic point moment bounds imply the finite-menu moment bound.
The factor is the cardinality of the deterministic menu. -/
theorem s11_finite_menu_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ v ∈ F, Measurable (f v)) {p : ℝ} (hp : 0 < p)
    {w : ℝ≥0∞} (hb : ∀ v ∈ F, ∫⁻ ω, f v ω ^ p ∂P ≤ w) :
    ∫⁻ ω, (F.sup (fun v => f v ω)) ^ p ∂P ≤ F.card * w := by
  calc
    _ ≤ ∫⁻ ω, ∑ v ∈ F, f v ω ^ p ∂P :=
      lintegral_mono fun ω => s11_finite_menu_power_le_sum F (fun v => f v ω) hp
    _ = ∑ v ∈ F, ∫⁻ ω, f v ω ^ p ∂P :=
      lintegral_finsetSum F fun v hv =>
        ENNReal.continuous_rpow_const.measurable.comp (hf v hv)
    _ ≤ ∑ _v ∈ F, w := Finset.sum_le_sum hb
    _ = F.card * w := by simp [nsmul_eq_mul]

theorem s11_measurable_finite_menu {Ω ι : Type*} [MeasurableSpace Ω]
    (F : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ v ∈ F, Measurable (f v)) :
    Measurable (fun ω => F.sup (fun v => f v ω)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert v F hv ih =>
      simpa only [Finset.sup_insert] using
        (hf v (Finset.mem_insert_self _ _)).max
          (ih (fun u hu => hf u (Finset.mem_insert_of_mem hu)))

/-- The retained finite-menu moment uses eventual point estimates, so the
cutoff restriction only has to hold eventually for each deterministic vertex. -/
theorem s11_retained_finite_menu_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Finset ι) (f : ℕ → ι → Ω → ℝ≥0∞) (g : ι → Ω → ℝ≥0∞)
    (hf : ∀ n, ∀ v ∈ F, Measurable (f n v)) {p : ℝ} (hp : 0 < p)
    (hconv : ∀ᵐ ω ∂P, ∀ v ∈ F, Tendsto (fun n => f n v ω) atTop (𝓝 (g v ω)))
    {w : ℝ≥0∞}
    (hbound : ∀ v ∈ F, ∀ᶠ n in atTop, ∫⁻ ω, f n v ω ^ p ∂P ≤ w) :
    ∫⁻ ω, (F.sup (fun v => g v ω)) ^ p ∂P ≤ F.card * w := by
  apply s11_retained_power_moment P
    (fun n ω => F.sup (fun v => f n v ω)) (fun ω => F.sup (fun v => g v ω)) p
    (fun n => s11_measurable_finite_menu F _ (hf n))
    (hconv.mono fun _ h => s11_tendsto_finite_menu F _ _ h)
  have hb := (eventually_all_finset F).mpr hbound
  exact hb.mono fun n hn => s11_finite_menu_moment P F _ (hf n) hp hn

/-- Markov and first Borel–Cantelli give a simultaneous eventual bound for
any deterministic positive finite sequence of error thresholds. -/
theorem s11_ae_eventually_error_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → ℝ≥0∞)
    (hA : ∀ j, Measurable (A j)) (p : ℝ) (hp : 0 < p)
    (w t : ℕ → ℝ≥0∞) (ht0 : ∀ j, t j ≠ 0) (htt : ∀ j, t j ≠ ∞)
    (hmoment : ∀ j, ∫⁻ ω, A j ω ^ p ∂P ≤ w j)
    (hsum : (∑' j, w j / t j ^ p) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, A j ω < t j := by
  have hprob (j : ℕ) : P {ω | t j ≤ A j ω} ≤ w j / t j ^ p := by
    have ht0' : t j ^ p ≠ 0 := by
      exact (ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr (ht0 j)) (htt j)).ne'
    have htt' : t j ^ p ≠ ∞ := by
      exact (ENNReal.rpow_lt_top_of_nonneg hp.le (htt j)).ne
    have hset : {ω | t j ≤ A j ω} = {ω | t j ^ p ≤ A j ω ^ p} := by
      ext ω
      exact (ENNReal.rpow_le_rpow_iff hp).symm
    rw [hset]
    exact (meas_ge_le_lintegral_div
      (ENNReal.continuous_rpow_const.measurable.comp (hA j)).aemeasurable ht0' htt').trans
      (by gcongr; exact hmoment j)
  have hfinite : (∑' j, P {ω | t j ≤ A j ω}) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hprob)
  exact (ae_eventually_notMem hfinite).mono fun ω hω => hω.mono fun j hj =>
    lt_of_not_ge hj

/-- Summable moment bounds force the menu errors to vanish almost surely.
The proof uses countably many constant thresholds in Borel–Cantelli. -/
theorem s11_ae_error_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → ℝ≥0∞)
    (hA : ∀ j, Measurable (A j)) {p : ℝ} (hp : 0 < p)
    (w : ℕ → ℝ≥0∞) (hmoment : ∀ j, ∫⁻ ω, A j ω ^ p ∂P ≤ w j)
    (hsum : (∑' j, w j) ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun j => A j ω) atTop (𝓝 0) := by
  have hpow (j : ℕ) : Measurable (fun ω => A j ω ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (hA j)
  have hbc (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      A j ω ^ p < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have he0 : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 := by simp
    have het : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ∞ := by simp
    have hs : (∑' j, w j / (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (1 : ℝ)) ≠ ∞ := by
      simp only [ENNReal.rpow_one, div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hsum (by simp)
    simpa only [ENNReal.rpow_one] using s11_ae_eventually_error_lt P
      (fun j ω => A j ω ^ p) hpow 1 zero_lt_one w
      (fun _ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) (fun _ => he0) (fun _ => het)
      (by simpa only [ENNReal.rpow_one] using hmoment) hs
  have hall : ∀ᵐ ω ∂P, ∀ m, ∀ᶠ j in atTop,
      A j ω ^ p < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := ae_all_iff.mpr hbc
  filter_upwards [hall] with ω hω
  have hzero : Tendsto (fun j => A j ω ^ p) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    have ht : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact (hω m).mono fun j hj => (hj.trans hm).le
  have hr := hzero.ennrpow_const p⁻¹
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using hr

/-- Geometrically decaying retained moments give finiteness at every level
and convergence to zero on one common event. This is the probabilistic
conclusion used in SV-11.9 after its deterministic finite-menu estimate. -/
theorem s11_geometric_error_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → ℝ≥0∞)
    (hA : ∀ j, Measurable (A j)) {p : ℝ} (hp : 0 < p)
    {C θ : ℝ≥0∞} (hC : C ≠ ∞) (hθ : θ < 1)
    (hmoment : ∀ j, ∫⁻ ω, A j ω ^ p ∂P ≤ C * θ ^ j) :
    ∀ᵐ ω ∂P, (∀ j, A j ω < ∞) ∧ Tendsto (fun j => A j ω) atTop (𝓝 0) := by
  have hsum : (∑' j : ℕ, C * θ ^ j) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC (tsum_geometric_lt_top.mpr hθ).ne
  have hfin (j : ℕ) : ∀ᵐ ω ∂P, A j ω < ∞ := by
    have hb : (∫⁻ ω, A j ω ^ p ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.ne_top_of_tsum_ne_top hsum j) (hmoment j)
    exact (ae_lt_top (ENNReal.continuous_rpow_const.measurable.comp (hA j)) hb).mono
      fun _ h => (ENNReal.rpow_lt_top_iff_of_pos hp).mp h
  filter_upwards [ae_all_iff.mpr hfin,
    s11_ae_error_tendsto_zero P A hA hp _ hmoment hsum] with ω hf ht
  exact ⟨hf, ht⟩

/-- The intersection over rational centers is countable. No uncountable
intersection over endpoint choices occurs in the menu argument. -/
theorem s11_countable_geometric_errors_vanish {Ω Center : Type*} [MeasurableSpace Ω]
    [Countable Center] (P : Measure Ω) (A : Center → ℕ → Ω → ℝ≥0∞)
    (hA : ∀ x j, Measurable (A x j)) {p : ℝ} (hp : 0 < p)
    (C θ : Center → ℝ≥0∞) (hC : ∀ x, C x ≠ ∞) (hθ : ∀ x, θ x < 1)
    (hmoment : ∀ x j, ∫⁻ ω, A x j ω ^ p ∂P ≤ C x * θ x ^ j) :
    ∀ᵐ ω ∂P, ∀ x, (∀ j, A x j ω < ∞) ∧
      Tendsto (fun j => A x j ω) atTop (𝓝 0) := by
  exact ae_all_iff.mpr fun x => s11_geometric_error_vanishes P (A x) (hA x) hp
    (hC x) (hθ x) (hmoment x)

/-- The retained scalar `A_(x,j)` in the rational-menu display of Proposition
12.3. This is the finite maximum of retained rational point distances. -/
def s11MenuError {d : ℕ} {Ω : Type*}
    (F : (Fin d → ℚ) → ℕ → Finset (Fin d → ℚ))
    (R : (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞)
    (x : Fin d → ℚ) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (F x j).sup (fun v => R x v ω)

/-- SV-11.9, the finite-menu passage on the already coupled space. Its
premises are the deterministic-vertex moments from SV-11.1 specialized to
the menu geometry and the rational-coordinate convergence from SV-11.2.
The theorem proves the maximum's limit, moment, and simultaneous vanishing;
it does not assume any of these three conclusions for the menu variable. -/
theorem s11_rational_menu_errors {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (F : (Fin d → ℚ) → ℕ → Finset (Fin d → ℚ)) (M : ℕ)
    (hcard : ∀ x j, (F x j).card ≤ M)
    (Dn : ℕ → (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞)
    (R : (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞)
    (hDn : ∀ n x v, Measurable (Dn n x v)) (hR : ∀ x v, Measurable (R x v))
    (hconv : ∀ᵐ ω ∂P, ∀ x v,
      Tendsto (fun n => Dn n x v ω) atTop (𝓝 (R x v ω)))
    {p : ℝ} (hp : 0 < p) (C : (Fin d → ℚ) → ℝ≥0∞)
    (hC : ∀ x, C x ≠ ∞) {θ : ℝ≥0∞} (hθ : θ < 1)
    (hpoint : ∀ x j, ∀ v ∈ F x j, ∀ᶠ n in atTop,
      ∫⁻ ω, Dn n x v ω ^ p ∂P ≤ C x * θ ^ j) :
    (∀ᵐ ω ∂P, ∀ x j,
      Tendsto (fun n => (F x j).sup (fun v => Dn n x v ω))
        atTop (𝓝 (s11MenuError F R x j ω))) ∧
    (∀ x j, ∫⁻ ω, s11MenuError F R x j ω ^ p ∂P ≤ (M : ℝ≥0∞) * C x * θ ^ j) ∧
    (∀ᵐ ω ∂P, ∀ x, (∀ j, s11MenuError F R x j ω < ∞) ∧
      Tendsto (fun j => s11MenuError F R x j ω) atTop (𝓝 0)) := by
  have hmeas (x : Fin d → ℚ) (j : ℕ) : Measurable (s11MenuError F R x j) :=
    s11_measurable_finite_menu _ _ (fun v _ => hR x v)
  have hm (x : Fin d → ℚ) (j : ℕ) :
      ∫⁻ ω, s11MenuError F R x j ω ^ p ∂P ≤ (M : ℝ≥0∞) * C x * θ ^ j := by
    have hb := s11_retained_finite_menu_moment P (F x j)
      (fun n v => Dn n x v) (R x) (fun n v _ => hDn n x v) hp
      (hconv.mono fun _ h => fun v _ => h x v) (hpoint x j)
    apply hb.trans
    rw [← mul_assoc]
    gcongr
    exact_mod_cast hcard x j
  refine ⟨hconv.mono (fun ω h x j => s11_tendsto_finite_menu (F x j) _ _
      (fun v _ => h x v)), hm, ?_⟩
  exact s11_countable_geometric_errors_vanish P (s11MenuError F R) hmeas hp
    (fun x => (M : ℝ≥0∞) * C x) (fun _ => θ)
    (fun x => ENNReal.mul_ne_top (by simp) (hC x)) (fun _ => hθ) hm

end PositiveQMetric

#print axioms PositiveQMetric.s11_retained_power_moment
#print axioms PositiveQMetric.s11_retained_scalar_finite
#print axioms PositiveQMetric.s11_retained_scalar_positive
#print axioms PositiveQMetric.s11_finite_menu_moment
#print axioms PositiveQMetric.s11_retained_finite_menu_moment
#print axioms PositiveQMetric.s11_ae_eventually_error_lt
#print axioms PositiveQMetric.s11_ae_error_tendsto_zero
#print axioms PositiveQMetric.s11_countable_geometric_errors_vanish
#print axioms PositiveQMetric.s11_rational_menu_errors
