import StrongConfluence.RecField
import StrongConfluence.NrmMeas
import StrongConfluence.TktWeight

/-!
# The recurrence at large scales, part 3: events of the metric

`recurrence_metric`: let `Q` be a property of metrics such that `Q(D̃(h))` has positive probability for the field pinned by `ρ₀`, and let `Q M` depend on the internal metric `M^{[S]}` only, for a set `S` which keeps a positive distance from `0` (for instance a shell `A(a,b)`, open or closed, or the exterior of a cube). Then almost surely `Q(D̃(k_{0,r_n}))` for infinitely many `n`; and `D̃(h)(r_n u, r_n v) = s_{r_n}(0) D̃(k_{0,r_n})(u,v)` for all `n`, `u`, `v`.
`recurrence_scaled`: the form for one property `Q`. If `Q` is also invariant under positive factors, then the metric `D(r_n·, r_n·)` itself has the property `Q` for infinitely many `n`.

The internal metric is needed: the numbers `D(x,y)` with `x, y` in the shell depend on the metric in the hole, since paths may cross the hole.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric hiding Test
open AllChargeCovariance NonposCharge.Proofs
open StrongConfluence.Nrm StrongConfluence.Lfp StrongConfluence.Tkt
open scoped ENNReal Distributions

namespace StrongConfluence.Rec

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- `Q M` depends only on the internal metric of `M` on `S`, for metrics `M` of the class (M1). -/
def DependsOn (Q : LSCMetric (Space d) → Prop) (S : Set (Space d)) : Prop :=
  ∀ M M' : LSCMetric (Space d), Good M → Good M' → inMet M.toExtMetric S = inMet M'.toExtMetric S → Q M → Q M'

theorem DependsOn.mono {Q : LSCMetric (Space d) → Prop} {S T : Set (Space d)} (h : DependsOn Q S) (hST : S ⊆ T) : DependsOn Q T := fun M M' hM hM' e =>
  h M M' hM hM' (by rw [← inMet_inMet (D := M.toExtMetric) hST, ← inMet_inMet (D := M'.toExtMetric) hST, e])

/-- a shift which vanishes on `S` does not change the internal metric on `S` -/
theorem inMet_shift {g : Dist (Space d)} {f : Test d} {S : Set (Space d)} (hg : Good (nrm ξ ρ D g)) (h : WeylAt ξ ρ D f g) (hf : ∀ x ∈ S, f x = 0) :
    inMet (nrm ξ ρ D (addF g f)).toExtMetric S = inMet (nrm ξ ρ D g).toExtMetric S := by
  have hw : Continuous fun y => Real.exp (ξ * f y) := Real.continuous_exp.comp (continuous_const.mul f.continuous)
  have hpos : ∀ y, 0 < Real.exp (ξ * f y) := fun y => Real.exp_pos _
  have e : (nrm ξ ρ D (addF g f)).toExtMetric = NonposCharge.weylMet (nrm ξ ρ D g).toExtMetric fun y => Real.exp (ξ * f y) :=
    ExtMetric.ext fun x => (h x).trans (weylMet_val hg.regular hw hpos x).symm
  rw [e, inMet_weylMet_of_eq_one hg.regular hw hpos fun z hz => by rw [hf z hz, mul_zero, Real.exp_zero]]

/-- **Recurrence at large scales, for events of the metric.** -/
theorem recurrence_metric (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Q : LSCMetric (Space d) → Prop} {S : Set (Space d)} {a : ℝ} (ha : 0 < a) (hS : ∀ x ∈ S, a ≤ supD 0 x) (hQ : DependsOn Q S)
    (hm : NullMeasurableSet {g | Q (nrm ξ ρ D g)} (law (rho0 d))) (hpos : law (rho0 d) {g | Q (nrm ξ ρ D g)} ≠ 0) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop) (ρ' : PinDensity (Space d)) :
    AS ρ' fun g => (∀ n, ScalingAt ξ q ρ D 0 (r n) g) ∧ ∃ᶠ n in atTop, Q (nrm ξ ρ D (loc g (r n) 0)) := by
  refine (AS.all fun n => (as_scaling (by omega) hD 0 (hr n)).repin (inv_scalingAt (hr n) 0) ρ').and (recurrence hd hm hpos ha (fun f hf => ?_) hr hr' ρ')
  have h1 := (as_weylAt hd hD f).repin (inv_weylAt f) (rho0 d)
  have h2 := (as_good hD).repin inv_good (rho0 d)
  refine ((h1.and h2).and (h2.shift' hd inv_good f)).mono fun g hg => ?_
  have e := inMet_shift hg.1.2 hg.1.1 fun x hx => hf x (hS x hx)
  exact ⟨hQ _ _ hg.2 hg.1.2 e, hQ _ _ hg.1.2 hg.2 e.symm⟩

/-- measurable events of the metric are null-measurable events of the field -/
theorem nullMeasurableSet_nrm (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Q : LSCMetric (Space d) → Prop} (hQ : MeasurableSet {M | Q M}) (ρ' : PinDensity (Space d)) : NullMeasurableSet {g | Q (nrm ξ ρ D g)} (law ρ') :=
  (aemeasurable_nrm_law hd hD ρ').nullMeasurable hQ

/-- **The recurrence at large scales, the form which is used**: `Q` is invariant under positive factors; then for infinitely many `n` the metric `D(r_n·, r_n·)` has the property `Q`. -/
theorem recurrence_scaled (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Q : LSCMetric (Space d) → Prop} {S : Set (Space d)} {a : ℝ} (ha : 0 < a) (hS : ∀ x ∈ S, a ≤ supD 0 x) (hQ : DependsOn Q S)
    (hfac : ∀ (M M' : LSCMetric (Space d)) (c : ℝ), 0 < c → (∀ x, M' x = ENNReal.ofReal c * M x) → Q M → Q M')
    (hm : NullMeasurableSet {g | Q (nrm ξ ρ D g)} (law (rho0 d))) (hpos : law (rho0 d) {g | Q (nrm ξ ρ D g)} ≠ 0) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop) :
    AS ρ fun g => ∃ᶠ n in atTop, ∀ M : LSCMetric (Space d), (∀ u v, M (u, v) = D g (r n • u, r n • v)) → Q M := by
  refine ((recurrence_metric hd hD ha hS hQ hm hpos hr hr' ρ).and (as_nrm_eq ξ ρ D)).mono fun g hg => hg.1.2.mono fun n hn M hM => ?_
  refine hfac _ M _ (unit_pos (hr n) ξ q g 0) (fun x => ?_) hn
  have h := hg.1.1 n x.1 x.2
  rw [zero_add, zero_add, hg.2] at h
  exact (hM x.1 x.2).trans h

/-- `D(r·, r·)` is a metric of the class: the `M` of `recurrence_scaled` exists. -/
theorem exists_scaled (hD : IsExponentialMetric ξ q ρ D) (hd : 0 < d) {r : ℝ} (hr : 0 < r) : AS ρ fun g => ∃ M : LSCMetric (Space d), ∀ u v, M (u, v) = D g (r • u, r • v) :=
  ((as_scaling hd hD 0 hr).and (as_nrm_eq ξ ρ D)).mono fun g hg => ⟨(nrm ξ ρ D (loc g r 0)).scaleR (unit_pos hr ξ q g 0), fun u v => by
    have h := hg.1 u v
    rw [zero_add, zero_add, hg.2] at h
    exact h.symm⟩

/-- the powers of two -/
theorem recurrence_dyadic (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Q : LSCMetric (Space d) → Prop} {S : Set (Space d)} {a : ℝ} (ha : 0 < a) (hS : ∀ x ∈ S, a ≤ supD 0 x) (hQ : DependsOn Q S)
    (hm : NullMeasurableSet {g | Q (nrm ξ ρ D g)} (law (rho0 d))) (hpos : law (rho0 d) {g | Q (nrm ξ ρ D g)} ≠ 0) (ρ' : PinDensity (Space d)) :
    AS ρ' fun g => (∀ n : ℕ, ScalingAt ξ q ρ D 0 (2 ^ n) g) ∧ ∃ᶠ n : ℕ in atTop, Q (nrm ξ ρ D (loc g (2 ^ n) 0)) :=
  recurrence_metric hd hD ha hS hQ hm hpos (fun n => by positivity) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) ρ'

/-- the closed shell `A(a,b)` keeps the distance `a` from `0` -/
theorem le_supD_of_mem_cshl {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {x : Space d} (hx : x ∈ cshl 0 1 a b) : a ≤ supD 0 x := by
  have h := ((mem_cshl one_pos ha hb).1 hx).1
  rwa [one_mul] at h

end StrongConfluence.Rec
