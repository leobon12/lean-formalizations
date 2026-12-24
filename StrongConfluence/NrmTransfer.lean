import StrongConfluence.NrmDefs

/-!
# The normal form, clause (e) and the law part of (d): transfer of "almost surely"

Let `p` be a property of distributions which is invariant under constants, `Inv p` (for instance any statement about `nrm ξ ρ D g` which is invariant under a positive factor, or an identity which is homogeneous).
If `p(h)` holds almost surely for the field pinned by `ρ`, then almost surely

* `AS.shift`: `p(h + f + c)` for all real `c` at once, for a fixed `f ∈ C_c^∞` (`d ≥ 2`); `AS.shift_all`: for all `f` of a countable set at once; `as_shift_iff`: equivalence;
* `AS.loc`, `AS.affineComp`: `p(k_{z,r})` and `p(h(z + r·))`;
* `AS.repin`, `as_pin_iff`: the same for every other pin; `AS.field`: the same for the whole-space field with any additive constant, also a random one.

`isPinned_loc`, `map_loc`: `k_{z,r}` is the field pinned by `ρ₀`, for all `z`, `r > 0`; `map_repin_loc`: `k_{z,r} - (k_{z,r},ρ)` has the law of `h`.

`p` is not assumed to be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (affineComp)
open StrongConfluence.Lfp (repin pair)
open scoped Distributions ENNReal

namespace StrongConfluence.Nrm

variable {d : ℕ} {ρ ρ' : PinDensity (Space d)} {p : Dist (Space d) → Prop}

/-- invariant under constants -/
def Inv (p : Dist (Space d) → Prop) : Prop := ∀ (g : Dist (Space d)) (c : ℝ), p g → p (addF g fun _ => c)

theorem Inv.iff (hp : Inv p) (g : Dist (Space d)) (c : ℝ) : p (addF g fun _ => c) ↔ p g := by
  refine ⟨fun h => ?_, hp g c⟩
  have h1 := hp _ (-c) h
  rwa [Lfp.addF_add_const, add_neg_cancel, Lfp.addF_zero] at h1

theorem Inv.repin (hp : Inv p) (ρ : PinDensity (Space d)) (g : Dist (Space d)) : p (Lfp.repin ρ g) ↔ p g := hp.iff g _

theorem addF_neg_smooth (g : Dist (Space d)) (f : Test d) : addF (addF g f) (-f : Test d) = g := by
  let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
  change g + HigherDimLQGMetric.ofCont F + HigherDimLQGMetric.ofCont (-F) = g
  rw [add_assoc, ← HigherDimLQGMetric.ofCont_add, add_neg_cancel]
  exact Lfp.addF_zero g

/-- `h + f + f'` -/
theorem addF_addF (g : Dist (Space d)) (f f' : Test d) : addF (addF g f) f' = addF g (f + f' : Test d) := by
  let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
  let F' : C(Space d, ℝ) := ⟨f', f'.contDiff.continuous⟩
  change g + HigherDimLQGMetric.ofCont F + HigherDimLQGMetric.ofCont F' = g + HigherDimLQGMetric.ofCont (F + F')
  rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]

theorem addF_zero_smooth (g : Dist (Space d)) : addF g (0 : Test d) = g := Lfp.addF_zero g

/-! ### Shifts by test functions -/

/-- **The repinned shift**: `p(h)` a.s. implies `p(h + f - (f,ρ))` a.s., for every `p`. -/
theorem AS.shift_repin (hd : 2 ≤ d) (H : AS ρ p) (f : Test d) : AS ρ fun g => p (addF (addF g f) fun _ => -pair ρ f) := ⟨fun P _ h hh => by
  have h1 : ∀ᵐ g ∂P.map h, p g := by rw [map_eq_law (by omega) hh]; exact H.law (by omega)
  have h2 := (Lfp.shift_ac hd ρ f hh).ae_le h1
  refine ae_of_ae_map ?_ h2
  have h3 : Measurable fun g : Dist (Space d) => addF (addF g f) fun _ => -pair ρ f := by
    let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
    exact HigherDimLQGMetric.measurable_addFun.comp ((HigherDimLQGMetric.measurable_addFun.comp (measurable_id.prodMk (measurable_const (a := F)))).prodMk (measurable_const (a := ContinuousMap.const _ (-pair ρ f))))
  exact (h3.comp (measurable_field hh)).aemeasurable⟩

/-- **(e)** `p(h + f + c)` for all real `c`. -/
theorem AS.shift (hd : 2 ≤ d) (hp : Inv p) (H : AS ρ p) (f : Test d) : AS ρ fun g => ∀ c : ℝ, p (addF (addF g f) fun _ => c) :=
  (H.shift_repin hd f).mono fun _ h c => hp _ c ((hp.iff _ _).1 h)

theorem AS.shift' (hd : 2 ≤ d) (hp : Inv p) (H : AS ρ p) (f : Test d) : AS ρ fun g => p (addF g f) := (H.shift_repin hd f).mono fun _ h => (hp.iff _ _).1 h

/-- one event for countably many `f` and all `c` -/
theorem AS.shift_all (hd : 2 ≤ d) (hp : Inv p) (H : AS ρ p) {S : Set (Test d)} (hS : S.Countable) : AS ρ fun g => ∀ f ∈ S, ∀ c : ℝ, p (addF (addF g f) fun _ => c) :=
  AS.ball hS fun f _ => H.shift hd hp f

theorem as_shift_iff (hd : 2 ≤ d) (hp : Inv p) (f : Test d) : AS ρ (fun g => p (addF g f)) ↔ AS ρ p := by
  refine ⟨fun H => ?_, fun H => H.shift' hd hp f⟩
  have hq : Inv fun g => p (addF g f) := fun g c h => by
    change p (addF (addF g fun _ => c) f)
    rw [Lfp.addF_right_comm]; exact hp _ c h
  refine (H.shift' hd hq (-f)).mono fun g h => ?_
  have e : addF (addF g (-f : Test d)) f = g := by simpa using addF_neg_smooth g (-f)
  rwa [e] at h

/-! ### Coordinates, pins, additive constants -/

/-- the whole-space field with any additive constant -/
theorem AS.field (hp : Inv p) (H : AS ρ p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) : ∀ᵐ ω ∂P, p (h ω) :=
  (H.ae P _ (Pin.isPinnedField_repin ρ hh)).mono fun _ => (hp.iff _ _).1

theorem AS.repin (hp : Inv p) (H : AS ρ p) (ρ' : PinDensity (Space d)) : AS ρ' p := ⟨fun P _ h hh => H.field hp P h hh.field⟩

theorem as_pin_iff (hp : Inv p) (ρ ρ' : PinDensity (Space d)) : AS ρ p ↔ AS ρ' p := ⟨fun H => H.repin hp ρ', fun H => H.repin hp ρ⟩

theorem isField_affineComp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    IsWholeSpaceField (fun ω => affineComp r z (h ω)) P := Pin.field_iff.2 ((Pin.field_iff.1 hh).affineComp hr z)

/-- **`k_{z,r}` is the field pinned by `ρ₀`.** -/
theorem isPinned_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    IsPinnedField (rho0 d) (fun ω => loc (h ω) r z) P := Pin.isPinnedField_repin (rho0 d) (isField_affineComp hh hr z)

/-- the law of `k_{z,r}` does not depend on `z`, `r` -/
theorem map_loc (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    P.map (fun ω => loc (h ω) r z) = law (rho0 d) := map_eq_law hd (isPinned_loc hh hr z)

theorem repin_loc (g : Dist (Space d)) (r : ℝ) (z : Space d) : Lfp.repin ρ (loc g r z) = Lfp.repin ρ (affineComp r z g) := Lfp.repin_add_const ρ _ _

/-- **(d), last clause**: `k_{z,r} - (k_{z,r},ρ)` has the law of `h`. -/
theorem map_repin_loc (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsPinnedField ρ h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    P.map (fun ω => Lfp.repin ρ (loc (h ω) r z)) = P.map h := by
  simp only [repin_loc]
  rw [map_eq_law hd hh]; exact map_eq_law hd (Pin.isPinnedField_repin ρ (isField_affineComp hh.field hr z))

theorem AS.affineComp (hp : Inv p) (H : AS ρ p) {r : ℝ} (hr : 0 < r) (z : Space d) : AS ρ fun g => p (affineComp r z g) :=
  ⟨fun P _ _ hh => H.field hp P _ (isField_affineComp hh.field hr z)⟩

theorem AS.loc (hp : Inv p) (H : AS ρ p) {r : ℝ} (hr : 0 < r) (z : Space d) : AS ρ fun g => p (loc g r z) := (H.affineComp hp hr z).mono fun _ h => hp _ _ h

/-! ### Shifts in coordinates; the average depends on the field in one shell only -/

/-- `(h + f)(z + r·) = h(z + r·) + f(z + r·)` -/
theorem affineComp_addF {r : ℝ} (hr : 0 < r) (z : Space d) (g : Dist (Space d)) (f : C(Space d, ℝ)) : affineComp r z (addF g f) = addF (affineComp r z g) fun x => f (z + r • x) := by
  have h := HigherDimLQGMetric.affineComp_addFun hr z g f
  have e : (f.comp (HigherDimLQGMetric.affinePt r z) : Space d → ℝ) = fun x => f (z + r • x) := funext fun x => congrArg f (add_comm _ _)
  change affineComp r z (HigherDimLQGMetric.addFun g f) = affineComp r z g + Distribution.ofFun ⊤ _ volume ⊤
  rw [h, ← e]; rfl

/-- `(h + f)_r(z) = h_r(z) + ∫ ρ₀(x) f(z + r x) dx` -/
theorem avg_addF {r : ℝ} (hr : 0 < r) (g : Dist (Space d)) (f : C(Space d, ℝ)) (z : Space d) : avg (addF g f) r z = avg g r z + ∫ x, (rho0 d).toFun x * f (z + r • x) := by
  let f' : C(Space d, ℝ) := ⟨fun x => f (z + r • x), by fun_prop⟩
  rw [avg, affineComp_addF hr]
  change affineComp r z g (rho0 d).toFun + HigherDimLQGMetric.ofCont f' (rho0 d).toFun = _
  rw [HigherDimLQGMetric.ofCont_apply]; rfl

/-- **If `f = c` on `z + r A(1/2,2/3)`, then `(h + f)_r(z) = h_r(z) + c`**; for `c = 0` a shift supported off this shell does not change the unit. -/
theorem avg_addF_of_eqOn (hd : 0 < d) {r : ℝ} (hr : 0 < r) (g : Dist (Space d)) (f : C(Space d, ℝ)) {z : Space d} {c : ℝ} (h : ∀ x ∈ shl z r (1 / 2) (2 / 3), f x = c) :
    avg (addF g f) r z = avg g r z + c := by
  rw [avg_addF hr]; congr 1
  have e : (fun x => (rho0 d).toFun x * f (z + r • x)) = fun x => (rho0 d).toFun x * c := funext fun x => by
    by_cases hx : x ∈ tsupport (rho0 d).toFun
    · rw [h _ ((shl_sim_one hr).2 (tsupport_rho0 hd hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [e, integral_mul_const, (rho0 d).mass, one_mul]

theorem unit_addF_of_eqOn (hd : 0 < d) {r : ℝ} (hr : 0 < r) (ξ q : ℝ) (g : Dist (Space d)) (f : C(Space d, ℝ)) {z : Space d} {c : ℝ} (h : ∀ x ∈ shl z r (1 / 2) (2 / 3), f x = c) :
    unit ξ q (addF g f) r z = Real.exp (ξ * c) * unit ξ q g r z := by
  rw [unit, unit, avg_addF_of_eqOn hd hr g f h, mul_add, Real.exp_add]; ring

end StrongConfluence.Nrm
