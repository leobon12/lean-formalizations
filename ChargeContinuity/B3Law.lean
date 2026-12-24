import ChargeContinuity.B3Open
import ChargeContinuity.B3Zoom

/-!
# `StB3`, part 6: the probability of "open" is the same for all sites and all noises

All fields of a noise are `Noi.all S ω ∈ Noi.All d`, and the law of `Noi.all S` depends on the kernel only (`Noi.map_all_eq`).
* `cA`: the chaos `chaosK S β l` as a Borel function of the fields `H_r`; `opA`: a Borel set of `All d` with "`(0,0)` is open" `↔ Noi.all S ω ∈ opA`, almost surely (`open_zero_iff`).
* `prob_open_eq`: with the zoom at the site this gives the equality of the probabilities; `not_open_le`: the bound (b) at every site.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist LSCOn)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the scale `2^{-n}` -/
def scl (n : ℕ) : PositiveQMetric.Scale := ⟨2⁻¹ ^ n, by positivity⟩

/-- the band between the levels `l` and `l + n`, from the fields `H_r` -/
def bA (l n : ℕ) (x : Space d) (p : Noi.All d) : ℝ := p.2.2.1 (scl (l + n)) x - p.2.2.1 (scl l) x

/-- the chaos with the starting depth `l`, from the fields `H_r` -/
def cA (β : ℝ) (l : ℕ) (p : Noi.All d) : Measure (Space d) :=
  LBMHigherDim.vagueLim fun n => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (Real.exp (-β * bA l n x p - β ^ 2 / 2 * (n * Real.log 2)))

omit [NeZero d] in
theorem measurable_cA (β : ℝ) (l : ℕ) : Measurable (cA (d := d) β l) := by
  have h : ∀ (n : ℕ) (x : Space d), Measurable fun p : Noi.All d => p.2.2.1 (scl n) x := fun n x =>
    (ContinuousMap.measurable_iff_eval.1 ((measurable_pi_apply (scl n)).comp measurable_snd.snd.fst)) x
  exact CanHi.gen_vagueLim inferInstance (u := fun n x p => bA l n x p) (fun n p => (p.2.2.1 (scl (l + n))).continuous.sub (p.2.2.1 (scl l)).continuous) (fun n x => (h (l + n) x).sub (h l x)) β fun n => β ^ 2 / 2 * (n * Real.log 2)

theorem ae_cA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) (l : ℕ) : ∀ᵐ ω ∂P, chaosK S β l ω = cA β l (Noi.all S ω) := by
  have h : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x, S.H 0 (l + n : ℕ) x ω = S.H 0 l x ω + S.H l (l + n) x ω := ae_all_iff.2 fun n => by
    have := NonposCharge.Proofs.ae_band_add S (r := 0) (s := l) (t := l + n) l.cast_nonneg (le_add_of_nonneg_right n.cast_nonneg)
    simpa only [Nat.cast_add] using this
  filter_upwards [h] with ω h1
  change LBMHigherDim.vagueLim _ = LBMHigherDim.vagueLim _
  congr 1; funext n
  change Measure.withDensity _ _ = Measure.withDensity _ _
  congr 1; funext x
  have e : bA l n x (Noi.all S ω) = S.H l (l + n) x ω := by
    change Noi.H S (2⁻¹ ^ (l + n)) ω x - Noi.H S (2⁻¹ ^ l) ω x = _
    rw [Noi.H_dyadic, Noi.H_dyadic, h1 n x]; ring
  rw [e]; rfl

/-- the codes of the metrics `D_t(X)`, `t ∈ T`, from the field `X = X_1` -/
def fA (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (p : Noi.All d) (t : T) : LSCOn (cF 0 (0 : Zd d)) := Lem.wcode (cF 0 0) (D t (p.2.2.2 (scl 0)), 0)

/-- the Borel set of "`(0,0)` is open" -/
def opA (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ) : Set (Noi.All d) :=
  {p | Opn (sball 0 0) ((cA β 0 p)[|sball 0 0]) (fun e : Dir d => (cA β (nb 0 0 e).1 p)[|sball (nb 0 0 e).1 (nb 0 0 e).2]) {q | (p, q) ∈ {q : Noi.All d × Space d × Space d | q.2 ∈ dearC (cF 0 0) (cst χ T 0) (ENNReal.ofReal R) (fA D T q.1)}}}

variable {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β : ℝ} {T : Set ℝ}

theorem measurableSet_opA (hD : IsFam K χ D) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) : MeasurableSet (opA χ D β T R) := by
  have := hT.to_subtype
  have hf : Measurable (fA D T) := measurable_pi_iff.2 fun t => (Lem.measurable_wcode (isCompact_cF _ _)).comp
    (((hD t (hT0 t t.2)).measurable.comp ((measurable_pi_apply (scl 0)).comp measurable_snd.snd.snd)).prodMk measurable_const)
  exact measurableSet_opn (measurable_cond (measurableSet_sball 0 0) (measurable_cA β 0)) (fun _ => cond_univ_le _ _) (fun e => measurable_cond (measurableSet_sball _ _) (measurable_cA β _)) (fun _ _ => cond_univ_le _ _)
    (measurableSet_dearC _ _ _ hf) (measurableSet_sball 0 0)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

theorem open_zero_iff (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (S : Setup K P) :
    ∀ᵐ ω ∂P, OpenSite S χ D β T R 0 0 ω ↔ Noi.all S ω ∈ opA χ D β T R := by
  filter_upwards [ae_all_iff.2 (ae_cA S β), ae_reg_Xk hD hT hT0 S 0, ae_prob S h0 h1] with ω a1 a2 a3
  have h2 : dear S χ D T R 0 0 ω = dearC (cF 0 0) (cst χ T 0) (ENNReal.ofReal R) (fA D T (Noi.all S ω)) := dear_eq fun t x y => by
    have e : fA D T (Noi.all S ω) t = Lem.wcode (cF 0 0) (D t (Xk S 0 ω), 0) := by rw [Skel.Xk_eq]; rfl
    rw [e]; exact wcode_values (isCompact_cF 0 0) (a2 t) x y
  have h3 : ∀ (k : ℕ) (i : Zd d), smeas S β k i ω = (cA β k (Noi.all S ω))[|sball k i] := fun k i => by rw [smeas, a1]
  rw [openSite_iff a3, h2, h3, funext fun e : Dir d => h3 (nb 0 0 e).1 (nb 0 0 e).2]
  exact Iff.rfl

theorem prob_open_zero (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (S : Setup K P) :
    P {ω | OpenSite S χ D β T R 0 0 ω} = P.map (Noi.all S) (opA χ D β T R) := by
  rw [Measure.map_apply (Noi.measurable_all S) (measurableSet_opA hD hT hT0 R)]
  exact measure_congr (eventuallyEqSet_iff.2 (open_zero_iff hD h0 h1 hT hT0 R S))

theorem prob_open_zoom (hD : IsFam K χ D) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (S : Setup K P) (k : ℕ) (i : Zd d) :
    P {ω | OpenSite S χ D β T R k i ω} = P {ω | OpenSite (Noi.zoom S (sctr k i) (msh_pos k)) χ D β T R 0 0 ω} :=
  measure_congr (eventuallyEqSet_iff.2 (openSite_zoom hD S β hT hT0 R k i))

/-- **The probability of "open" does not depend on the site and on the noise.** -/
theorem prob_open_eq (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (S : Setup K P) (S' : Setup K P') (k k' : ℕ) (i i' : Zd d) :
    P {ω | OpenSite S χ D β T R k i ω} = P' {ω | OpenSite S' χ D β T R k' i' ω} := by
  rw [prob_open_zoom hD hT hT0 R S k i, prob_open_zoom hD hT hT0 R S' k' i', prob_open_zero hD h0 h1 hT hT0, prob_open_zero hD h0 h1 hT hT0, Noi.map_all_eq (Noi.zoom S (sctr k i) (msh_pos k)) (Noi.zoom S' (sctr k' i') (msh_pos k'))]

/-- **(b) at every site** -/
theorem not_open_le (hD : IsFam K χ D) (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) {R p₁ : ℝ} (hU : Up K χ D β T R p₁) (S : Setup K P) (k : ℕ) (i : Zd d) :
    P {ω | ¬ OpenSite S χ D β T R k i ω} ≤ 100 * (Fintype.card (Dir d) * ENNReal.ofReal p₁) := by
  refine (measure_mono_ae ?_).trans (not_open_zero hD h0 h1 hT hT0 hU (Noi.zoom S (sctr k i) (msh_pos k)))
  filter_upwards [openSite_zoom hD S β hT hT0 R k i] with ω h h2
  exact fun h3 => h2 (h.2 h3)

end ChargeContinuity.B3
