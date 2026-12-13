import MinkowskiContent.Filtration.Defs
import ConformalDimension.Chaos.BandField

/-!
# The shared critical chaos: definitions (packet CH-DEF, plan `planning/PACKETS-MK.md`, rule D-5)

Definition texts copied verbatim from `planning/drafts/PLAN-MK/SigsA.lean` (lines 30–66; blueprint `CHAOS.md` §2.1).
Graph nodes `MK:def-harmonic-martingale` and `MK:def-harmonic-martingale#harmonic-ode` (MK l. 1333–1343).

* `harmonicH0 β y = y e^{−βy}`: the critical (δ = 0) Dirichlet harmonic function `h₀`;
* `critDens`, `addDens`, `barDens`: the densities of the derivative, additive and barrier-truncated approximants;
* `IsVagueLimAt`, `IsCritLimit`, `IsBarrierLimit`, `IsVagueNull`: vague-limit predicates on a deterministic field path;
* `bandPathFun`: the sample path `(t, x) ↦ X_t(x)` of the coarse field;
* `IsHarmLimCrit`: the characterized limit of Lemma 10.1 at δ = 0.

The headline `exp_mul_stepVar_eq_barDens` identifies `e^{βa} e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)}` with `barDens`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos


variable {d : ℕ}

/-- CH-DEF. `h₀(y) = y e^{−βy}`. -/
def harmonicH0 (β y : ℝ) : ℝ := y * Real.exp (-(β * y))

/-- CH-DEF. `(βt − F_t(x)) e^{βF_t(x) − dt}`. -/
def critDens (d : ℕ) (β : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) (x : Rd d) : ℝ :=
  (β * t - F t x) * Real.exp (β * F t x - d * t)

/-- CH-DEF. `e^{βF_t(x) − dt}`. -/
def addDens (d : ℕ) (β : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) (x : Rd d) : ℝ :=
  Real.exp (β * F t x - d * t)

open Classical in
/-- CH-DEF. Barrier-truncated density of `ν^a_t`. -/
def barDens (d : ℕ) (β a : ℝ) (F : ℝ → Rd d → ℝ) (t : ℝ) (x : Rd d) : ℝ :=
  if ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x then (a + β * t - F t x) * Real.exp (β * F t x - d * t) else 0

def IsVagueLimAt (ρ : ℝ → Rd d → ℝ) (M : Measure (Rd d)) : Prop :=
  IsLocallyFiniteMeasure M ∧ ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun t : ℝ => ∫ x, φ x * ρ t x) atTop (𝓝 (∫ x, φ x ∂M))

def IsCritLimit (d : ℕ) (β : ℝ) (F : ℝ → Rd d → ℝ) (M : Measure (Rd d)) : Prop := IsVagueLimAt (critDens d β F) M

def IsBarrierLimit (d : ℕ) (β a : ℝ) (F : ℝ → Rd d → ℝ) (ν : Measure (Rd d)) : Prop := IsVagueLimAt (barDens d β a F) ν

def IsVagueNull (d : ℕ) (β : ℝ) (F : ℝ → Rd d → ℝ) : Prop :=
  ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun t : ℝ => ∫ x, φ x * addDens d β F t x) atTop (𝓝 0)

abbrev bandPathFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : ℝ → Rd d → ℝ :=
  fun t x => ConformalDimension.Chaos.bandField P W t x ω

/-- The δ = 0 martingale limit of Lemma 10.1, characterized (replaces MK-A's junk `harmLimCrit`, decision A20). -/
def IsHarmLimCrit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (β a : ℝ)
    (Hinf : (Rd d → ℝ) → Ω → ℝ) : Prop :=
  ∀ w : Rd d → ℝ, Measurable w → (∃ C, ∀ x, |w x| ≤ C) → HasCompactSupport w →
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β) w ω) atTop (𝓝 (Hinf w ω))


/-! ## The harmonic function `h₀` (node `MK:def-harmonic-martingale#harmonic-ode`) -/

@[simp] theorem harmonicH0_zero (β : ℝ) : harmonicH0 β 0 = 0 := by simp [harmonicH0]

theorem harmonicH0_pos (β : ℝ) {y : ℝ} (hy : 0 < y) : 0 < harmonicH0 β y :=
  mul_pos hy (Real.exp_pos _)

theorem harmonicH0_nonneg (β : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ harmonicH0 β y :=
  mul_nonneg hy (Real.exp_pos _).le

/-- `h₀ ≤ 1/(eβ)` (on all of `ℝ`): the bound behind the finiteness of `H^a_t(w)` (MK l. 1341–1343). -/
theorem harmonicH0_le {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    harmonicH0 β y ≤ Real.exp (-1) / β := by
  rw [harmonicH0, le_div_iff₀ hβ]
  have h1 : β * y ≤ Real.exp (β * y - 1) := by linarith [Real.add_one_le_exp (β * y - 1)]
  have h2 : Real.exp (β * y - 1) * Real.exp (-(β * y)) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  calc y * Real.exp (-(β * y)) * β = (β * y) * Real.exp (-(β * y)) := by ring
    _ ≤ Real.exp (β * y - 1) * Real.exp (-(β * y)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := h2

theorem continuous_harmonicH0 (β : ℝ) : Continuous (harmonicH0 β) := by
  unfold harmonicH0; fun_prop

theorem measurable_harmonicH0 (β : ℝ) : Measurable (harmonicH0 β) := (continuous_harmonicH0 β).measurable

theorem contDiff_harmonicH0 (β : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (harmonicH0 β) := by
  unfold harmonicH0; fun_prop

/-- `h₀'(y) = (1 − βy) e^{−βy}`. -/
theorem hasDerivAt_harmonicH0 (β y : ℝ) :
    HasDerivAt (harmonicH0 β) ((1 - β * y) * Real.exp (-(β * y))) y := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(β * y))) (Real.exp (-(β * y)) * (-(β * 1))) y :=
    (((hasDerivAt_id' y).const_mul β).neg).exp
  have := (hasDerivAt_id' y).mul he
  refine this.congr_deriv ?_
  ring

/-- `h₀''(y) = (β²y − 2β) e^{−βy}`. -/
theorem hasDerivAt_deriv_harmonicH0 (β y : ℝ) :
    HasDerivAt (fun y => (1 - β * y) * Real.exp (-(β * y))) ((β ^ 2 * y - 2 * β) * Real.exp (-(β * y))) y := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(β * y))) (Real.exp (-(β * y)) * (-(β * 1))) y :=
    (((hasDerivAt_id' y).const_mul β).neg).exp
  have hl : HasDerivAt (fun y : ℝ => 1 - β * y) (0 - β * 1) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul β)
  have := hl.mul he
  refine this.congr_deriv ?_
  ring

theorem deriv_harmonicH0 (β : ℝ) :
    deriv (harmonicH0 β) = fun y => (1 - β * y) * Real.exp (-(β * y)) :=
  funext fun y => (hasDerivAt_harmonicH0 β y).deriv

theorem deriv_deriv_harmonicH0 (β : ℝ) :
    deriv (deriv (harmonicH0 β)) = fun y => (β ^ 2 * y - 2 * β) * Real.exp (-(β * y)) := by
  rw [deriv_harmonicH0]; exact funext fun y => (hasDerivAt_deriv_harmonicH0 β y).deriv

/-- **The critical harmonic ODE** (node `MK:def-harmonic-martingale#harmonic-ode`, MK l. 1336–1340 at δ = 0, Q = γ):
`½ h₀'' + β h₀' + c h₀ = 0` whenever `β² = 2c`. -/
theorem harmonicH0_ode_real {β c : ℝ} (hβ : β ^ 2 = 2 * c) (y : ℝ) :
    deriv (deriv (harmonicH0 β)) y / 2 + β * deriv (harmonicH0 β) y + c * harmonicH0 β y = 0 := by
  rw [deriv_deriv_harmonicH0, deriv_harmonicH0, harmonicH0]
  have : (β ^ 2 * y - 2 * β) * Real.exp (-(β * y)) / 2 + β * ((1 - β * y) * Real.exp (-(β * y))) +
      c * (y * Real.exp (-(β * y))) = (y * (c - β ^ 2 / 2)) * Real.exp (-(β * y)) := by ring
  rw [this, show c - β ^ 2 / 2 = 0 by rw [hβ]; ring]; simp

/-- **Node `MK:def-harmonic-martingale#harmonic-ode`** (contract: P0, `Q = γ`, `d = γ²/2`; for all `y ≥ 0`):
`½ h₀''(y) + Q h₀'(y) + d h₀(y) = 0`, `h₀(0) = 0`, and `h₀(y) > 0` for `y > 0`. -/
theorem harmonicH0_harmonic_ode {β : ℝ} (hβ : β ^ 2 = 2 * d) :
    (∀ y : ℝ, deriv (deriv (harmonicH0 β)) y / 2 + β * deriv (harmonicH0 β) y + d * harmonicH0 β y = 0) ∧
      harmonicH0 β 0 = 0 ∧ ∀ y : ℝ, 0 < y → 0 < harmonicH0 β y :=
  ⟨harmonicH0_ode_real hβ, harmonicH0_zero β, fun _ hy => harmonicH0_pos β hy⟩

/-! ## The killed harmonic variable is the barrier-truncated density (node `MK:def-harmonic-martingale`) -/

/-- **CH-DEF headline** (MK l. 1336–1340, (10.3); nodes `def-harmonic-martingale`, `#harmonic-ode`): the killed
harmonic variable is the barrier-truncated density. -/
theorem exp_mul_stepVar_eq_barDens {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) {β : ℝ}
    (hβ : β ^ 2 = 2 * d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (ω : Ω) :
    Real.exp (β * a) * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω =
      barDens d β a (bandPathFun P W ω) t x := by
  rw [MinkowskiContent.Filtration.stepVar, barDens]
  by_cases h : ω ∈ MinkowskiContent.Filtration.alive P W β a t x
  · have h' : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - bandPathFun P W ω s x := h
    rw [indicator_of_mem h, ite_eq_left_of_eq_true _ _ (eq_true h'), MinkowskiContent.Filtration.height, harmonicH0]
    set F := ConformalDimension.Chaos.bandField P W t x ω
    show Real.exp (β * a) * (Real.exp (d * t) * ((a + β * t - F) * Real.exp (-(β * (a + β * t - F))))) =
      (a + β * t - F) * Real.exp (β * F - d * t)
    rw [show Real.exp (β * a) * (Real.exp (d * t) * ((a + β * t - F) * Real.exp (-(β * (a + β * t - F))))) =
      (a + β * t - F) * (Real.exp (β * a) * Real.exp (d * t) * Real.exp (-(β * (a + β * t - F)))) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination (-t) * hβ
  · have h' : ¬ ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - bandPathFun P W ω s x := h
    rw [indicator_of_notMem h, ite_eq_right_of_eq_false _ _ (eq_false h'), mul_zero]

/-! ## Consequences: sign, bounds, measurability, integrability, the occupation identity -/

section Occupation

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)

open MinkowskiContent.Filtration in
theorem stepVar_harmonicH0_nonneg (β a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (ω : Ω) :
    0 ≤ stepVar P W β a t (harmonicH0 β) x ω := by
  rw [stepVar]
  by_cases h : ω ∈ alive P W β a t x
  · rw [indicator_of_mem h]
    exact mul_nonneg (Real.exp_pos _).le (harmonicH0_nonneg β (h t ⟨ht, le_rfl⟩).le)
  · rw [indicator_of_notMem h]

open MinkowskiContent.Filtration in
/-- `0 ≤ e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)} ≤ e^{dt}/(eβ)` (MK l. 1341–1343: `H^a_t(w)` is a finite random variable). -/
theorem stepVar_harmonicH0_le {β : ℝ} (hβ : 0 < β) (a t : ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W β a t (harmonicH0 β) x ω ≤ Real.exp (d * t) * (Real.exp (-1) / β) := by
  rw [stepVar]
  by_cases h : ω ∈ alive P W β a t x
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left (harmonicH0_le hβ _) (Real.exp_pos _).le
  · rw [indicator_of_notMem h]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hβ.le)

theorem abs_stepVar_harmonicH0_le {β : ℝ} (hβ : 0 < β) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (ω : Ω) :
    |MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω| ≤
      Real.exp (d * t) * (Real.exp (-1) / β) := by
  rw [abs_of_nonneg (stepVar_harmonicH0_nonneg P W β a ht x ω)]
  exact stepVar_harmonicH0_le P W hβ a t x ω

/-- Joint measurability of `(x, ω) ↦ e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)}`. -/
theorem measurable_stepVar_harmonicH0_uncurry (β a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun p : Rd d × Ω => MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) p.1 p.2 :=
  MinkowskiContent.Filtration.measurable_stepVar_uncurry β a ht (measurable_harmonicH0 β)

theorem measurable_stepVar_harmonicH0_space (β a : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Measurable fun x : Rd d => MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω :=
  (measurable_stepVar_harmonicH0_uncurry P W β a ht).comp (measurable_id.prodMk measurable_const)

/-- `x ↦ w(x) e^{dt} h₀(Y^a_t(x)) 1{t < τ_a(x)}` is integrable: `H^a_t(w)` is well defined (MK l. 1341–1343). -/
theorem integrable_mul_stepVar_harmonicH0 {β : ℝ} (hβ : 0 < β) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwb : ∃ C, ∀ x, |w x| ≤ C) (hwc : HasCompactSupport w) (ω : Ω) :
    Integrable fun x => w x * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) x ω := by
  obtain ⟨C, hC⟩ := hwb
  have hw : Integrable w := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
    exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hwm.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  refine hw.mul_bdd (c := Real.exp (d * t) * (Real.exp (-1) / β))
    (measurable_stepVar_harmonicH0_space P W β a ht ω).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact abs_stepVar_harmonicH0_le P W hβ a ht x ω

/-- `x ↦ barDens^a_t(x)` along the coarse-field path, jointly measurable in `(x, ω)` (via the headline). -/
theorem measurable_barDens_bandPathFun_uncurry {β : ℝ} (hβ : β ^ 2 = 2 * d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun p : Rd d × Ω => barDens d β a (bandPathFun P W p.2) t p.1 := by
  have e : (fun p : Rd d × Ω => barDens d β a (bandPathFun P W p.2) t p.1) =
      fun p => Real.exp (β * a) * MinkowskiContent.Filtration.stepVar P W β a t (harmonicH0 β) p.1 p.2 :=
    funext fun p => (exp_mul_stepVar_eq_barDens P W hβ a ht p.1 p.2).symm
  rw [e]; exact measurable_const.mul (measurable_stepVar_harmonicH0_uncurry P W β a ht)

theorem measurable_barDens_bandPathFun {β : ℝ} (hβ : β ^ 2 = 2 * d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Measurable fun x : Rd d => barDens d β a (bandPathFun P W ω) t x :=
  (measurable_barDens_bandPathFun_uncurry P W hβ a ht).comp (measurable_id.prodMk measurable_const)

/-- **`ν^a_t(w) = e^{βa} H^a_t(w)`** (MK (10.3), b_γ = 1): the barrier-truncated approximant tested against `w` is
`e^{βa}` times the harmonic occupation `H^a_t(w) = occ P W β a t h₀ w`. -/
theorem exp_mul_occ_eq_integral_barDens {β : ℝ} (hβ : β ^ 2 = 2 * d) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (w : Rd d → ℝ) (ω : Ω) :
    Real.exp (β * a) * MinkowskiContent.Filtration.occ P W β a t (harmonicH0 β) w ω =
      ∫ x, w x * barDens d β a (bandPathFun P W ω) t x := by
  rw [MinkowskiContent.Filtration.occ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← exp_mul_stepVar_eq_barDens P W hβ a ht x ω]; ring

end Occupation

/-! ## Pointwise algebra of the densities (blueprint CHAOS §3 (I1); MK l. 1484–1486) -/

section Algebra

variable {β : ℝ} {F : ℝ → Rd d → ℝ}

theorem barDens_of_alive {a t : ℝ} {x : Rd d} (h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    barDens d β a F t x = (a + β * t - F t x) * Real.exp (β * F t x - d * t) := by
  rw [barDens, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem barDens_of_not_alive {a t : ℝ} {x : Rd d} (h : ¬ ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    barDens d β a F t x = 0 := by
  rw [barDens, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem barDens_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) : 0 ≤ barDens d β a F t x := by
  by_cases h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x
  · rw [barDens_of_alive h]; exact mul_nonneg (h t ⟨ht, le_rfl⟩).le (Real.exp_pos _).le
  · rw [barDens_of_not_alive h]

theorem addDens_pos (t : ℝ) (x : Rd d) : 0 < addDens d β F t x := Real.exp_pos _

theorem barDens_eq_critDens_add {a t : ℝ} {x : Rd d} (h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    barDens d β a F t x = critDens d β F t x + a * addDens d β F t x := by
  rw [barDens_of_alive h, critDens, addDens]; ring

/-- (I1) `critDens = barDens^a − a·addDens` where `Y^a(x)` survives on `[0, t]` (MK l. 1484–1486). -/
theorem critDens_eq_barDens_sub {a t : ℝ} {x : Rd d} (h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    critDens d β F t x = barDens d β a F t x - a * addDens d β F t x := by
  rw [barDens_eq_critDens_add h]; ring

theorem alive_mono {a b t : ℝ} {x : Rd d} (hab : a ≤ b) (h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    ∀ s ∈ Icc (0 : ℝ) t, 0 < b + β * s - F s x := fun s hs => by linarith [h s hs]

/-- (I1) `addDens = barDens^{a+1} − barDens^a` where `Y^a(x)` survives on `[0, t]`. -/
theorem addDens_eq_barDens_sub {a t : ℝ} {x : Rd d} (h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x) :
    addDens d β F t x = barDens d β (a + 1) F t x - barDens d β a F t x := by
  rw [barDens_eq_critDens_add h, barDens_eq_critDens_add (alive_mono (by linarith) h)]; ring

theorem barDens_mono {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    barDens d β a F t x ≤ barDens d β b F t x := by
  by_cases h : ∀ s ∈ Icc (0 : ℝ) t, 0 < a + β * s - F s x
  · rw [barDens_eq_critDens_add h, barDens_eq_critDens_add (alive_mono hab h)]
    have := mul_le_mul_of_nonneg_right hab (addDens_pos (β := β) (F := F) t x).le; linarith
  · rw [barDens_of_not_alive h]; exact barDens_nonneg b ht x

end Algebra

end CriticalCase.Chaos
