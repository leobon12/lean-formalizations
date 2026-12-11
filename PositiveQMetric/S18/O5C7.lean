import PositiveQMetric.S18.C7Rev

/-!
# O5C7: field 4's obligation O5C7 — the arm input (`harms`) at the C7 geometry

QAUDIT-9 §K5 item 3, as amended by §K′3 item 4 (contract `T18C7CtrR`):

```
T18F4O5C7 p := ∀ D c (K : T18C7Consts) Θ,
  (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z (64^J) …) → T18HarmsInputC7 p D c K Θ
```

where `T18HarmsInputC7` is G4-Gate's `T18HarmsInputG` (`T18F4Gate.lean:240`) with the C7 environment
`t18ArmEnvC7` and the path arm clause `T18PathArmClauseC7 := T18ClockClauseC7 ∧ c7OccClause`
(contacts on the collector level `ρ = ρc·r = 2r`, collar `[2r, 4r]`, far gaps starting at
`ρ ≥ 2ρc·r = 4r`, path ending beyond `4r`).

**PROVED** (`o5c7_F4O5C7_holds`), deterministic, from no hypothesis. The route is O5-F4's
(`t18c5_harmsR`, `t18c5_harmsR_ball`, da861dfcf), with four changes:

* **the metric.** `T18HarmsInputG`'s path is a unit-speed curve of `D ω`, while eligibility reads the
  recentred metric `D (t18wlRec r z ω)`. At a good field the latter is `κ · D ω` with
  `κ = e^{−ξ h_r(z)}` (`t18cb_rec_eq_scale`), so the path moves at speed at most `κ` there
  (`o5c7_rec_le`). Only upper bounds on the path's distances are used: no isometry, and the
  constrained-geodesic hypothesis is not needed;
* **the first modulus** comes from the environment's lower barrier (i′) in the collar's internal
  metric, as in `t18o2w_firstModulus`. That lemma is typed on `T18O2C5Consts`, which forces
  `ρc < 1/2`, so it is restated on reals (`o5c7_firstModulus`);
* **the clock** `κ·(b − a)/(c r) ∈ [ℓm, ℓp]`: the ceiling comes from `T18ClockClauseC7`, since
  `κ · i11RawUnit = c r` (`o5c7_kappa_unit`); the floor from the environment's crossing bound (ii′);
* **the second conjunct of C7's modulus** (the closed occupation condition at the code's start)
  comes from `c7OccClause`, read backward at the contact `τ` for the incoming arm and forward at the
  last contact for the outgoing arm. Both points lie on `ρ = 2r ≤ 5r/2`
  (`o5c7_occ_bwd`, `o5c7_occ_fwd`).

The path is only continuous on `[0, L]` (G4-Gate's hypothesis), not globally, so the last-visit
and closure arguments of O5-F4 are redone with `ContinuousOn` (`o5c7_lastVisit_ball_eq`).

Arm ends: the incoming arm runs from the contact `P τ` (on `ρ = 2r ⊆ A0`, `t18g_entrance_on_level`)
back to the last visit of `ρ = 4r ⊆ A1` before `τ`. That visit lies in `[σ, τ)` because the gap
starts at `ρ ≥ 4r` (this is `c7_far_gap_arm`'s crossing). The outgoing arm runs from the last
contact out to the first visit of `ρ = 4r` after it, using `ρ(P L − z) ≥ 4r`. Both arms stay in the
closed collar, which lies in `θ.K` (`hcollar`).

Only the contract fields `hEl`, `hcollar`, `hA0`, `hA1` are used. `o5c7_F4O5C7_ctr` is the same
result under §K5's original contract `T18C7Ctr` (via `T18C7Ctr.toR`).

Report: `planning/reports/O5C7.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. The statement (QAUDIT-9 §K5 item 3, §K′3 item 4) -/

/-- **The path's clock clause at a C7 label**: every piece `[a, b]` of the path inside the
label's closed collar `{ρc r ≤ ρ ≤ 2ρc r}` lasts at most `ℓp · u`, where `u = i11RawUnit p c r z ω` is
the label's unit in `D ω`. It is fed in O13C7 by the span lemma `c7r_spanC7R_holds` with
`c7r_span_absorbed`, since the collar lies in the `4r`-box. -/
def T18ClockClauseC7 (p : Parameters) (c : ℝ → ℝ) (K : T18C7Consts) (z : Space p.d) (r : ℝ)
    (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → (∀ t ∈ Icc a b, P t ∈ t18o2Col K.ρc z r) →
    b - a ≤ K.ℓp * i11RawUnit p c r z ω

/-- **The C7 path arm clause**: the clock clause and C7's occupation clause `c7OccClause`. -/
def T18PathArmClauseC7 (p : Parameters) (c : ℝ → ℝ) (K : T18C7Consts) (z : Space p.d) (r : ℝ)
    (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  T18ClockClauseC7 p c K z r ω P L ∧ c7OccClause p c K z r ω P L

/-- **The harms input at the C7 geometry**: `T18HarmsInputG` (`T18F4Gate.lean:240`) with the C7
environment `t18ArmEnvC7` and the path arm clause `T18PathArmClauseC7`. Contacts lie in the ball
`s18CBall i.1 (ρc r)`, gaps start at `ρ ≥ 2ρc r`, and the path ends at `ρ ≥ 2ρc r`. -/
def T18HarmsInputC7 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Prop :=
  ∀ ω ∈ s18GoodField p D, ∀ i : T18C4Lab p.d,
    t18ArmEnvC7 p D c K i.1 (t18c4radR i) ω →
    ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
    ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
    HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    T18PathArmClauseC7 p c K i.1 (t18c4radR i) ω (fun τ => (Q τ : Space p.d)) L →
    2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q L : Space p.d) - i.1) →
    ∀ τ ∈ Ioo 0 L, (Q τ : Space p.d) ∈ s18CBall i.1 (K.ρc * t18c4radR i) →
    ∀ σ, 0 ≤ σ → σ < τ → 2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q σ : Space p.d) - i.1) →
      (∀ s ∈ Ico σ τ, (Q s : Space p.d) ∉ s18CBall i.1 (K.ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = (Q τ : Space p.d) ∧
        PQ.2.1 1 = (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (K.ρc * t18c4radR i)))

/-- **O5C7** (QAUDIT-9 §K′3 item 4): the harms input holds for every family of label data
satisfying the adopted C7 contract `T18C7CtrR`. -/
def T18F4O5C7 (p : Parameters) : Prop :=
  ∀ (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
    (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) →
    T18HarmsInputC7 p D c K Θ

/-! ## §2. Paths of speed at most `κ` -/

/-- A path whose distances grow at most like `κ` times the elapsed time is `κ`-Lipschitz into the
metric space of `B`. -/
theorem o5c7_lip {α : Type*} (B : ExtMetric α) {P : ℝ → α} {s : Set ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hup : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → B (P x, P y) ≤ ENNReal.ofReal (κ * (y - x))) :
    LipschitzOnWith κ.toNNReal (B.pt ∘ P) s := by
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≤ y →
      edist ((B.pt ∘ P) x) ((B.pt ∘ P) y) ≤ (κ.toNNReal : ℝ≥0∞) * edist x y := by
    intro x hx y hy hxy
    rw [Function.comp_apply, Function.comp_apply, ExtMetric.edist_pt]
    refine (hup x hx y hy hxy).trans (le_of_eq ?_)
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy),
      ENNReal.ofReal_mul hκ]
    rfl
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [edist_comm, edist_comm x]
    exact key y hy x hx hxy

/-- A `κ`-Lipschitz curve on `[x, y]` has length at most `κ (y − x)`. -/
theorem o5c7_curveLength_le {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {x y κ : ℝ}
    (hκ : 0 ≤ κ) (hL : LipschitzOnWith κ.toNNReal f (Icc x y)) :
    curveLength f x y ≤ ENNReal.ofReal (κ * (y - x)) := by
  have hl := hL.comp_eVariationOn_le (g := id) (s := Icc x y) (mapsTo_id _)
  rw [eVariationOn_id_Icc] at hl
  calc curveLength f x y = eVariationOn (f ∘ id) (Icc x y) := rfl
    _ ≤ _ := hl
    _ = ENNReal.ofReal (κ * (y - x)) := by
      rw [ENNReal.ofReal_mul hκ]
      rfl

/-- **The internal distance along a slow piece**: if a path stays in `S` on `[x, y]` and moves at
`B`-speed at most `κ` there, the unweighted internal distance of `S` between its ends is at most
`κ (y − x)`. -/
theorem o5c7_wdist_le {α : Type*} (B : ExtMetric α) (S : Set α) {P : ℝ → α} {x y κ : ℝ}
    (hκ : 0 ≤ κ) (hxy : x ≤ y) (hS : MapsTo P (Icc x y) S)
    (hup : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t →
      B (P s, P t) ≤ ENNReal.ofReal (κ * (t - s))) :
    B.weightedDistOn (fun _ => 1) S (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)) := by
  have hL := o5c7_lip B hκ hup
  have hc : B.IsCurve P x y := ⟨hxy, hL.continuousOn⟩
  calc B.weightedDistOn (fun _ => 1) S (P x, P y) ≤ B.weightedLen (fun _ => 1) P x y :=
        B.weightedDistOn_le_weightedLen _ S hc hS
    _ ≤ ENNReal.ofReal 1 * curveLength (B.pt ∘ P) x y :=
        weightedLength_le_ofReal_mul_curveLength (fun _ _ => le_rfl)
    _ = curveLength (B.pt ∘ P) x y := by rw [ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (κ * (y - x)) := o5c7_curveLength_le hκ hL

/-- The unweighted internal distance is symmetric. -/
theorem o5c7_wdist_comm {α : Type*} (B : ExtMetric α) (S : Set α) (x y : α) :
    B.weightedDistOn (fun _ => 1) S (x, y) = B.weightedDistOn (fun _ => 1) S (y, x) :=
  weylDistOn_comm _ _

/-- **The speed of a code of a slow piece**: the affine code of `P` on `[a, b]` with clock
`κ (b − a)` satisfies the speed bound in the internal metric of `S`. -/
theorem o5c7_code_spd {α : Type*} (B : ExtMetric α) (S : Set α) {P : ℝ → α} {a b κ : ℝ}
    (hκ : 0 ≤ κ) (hab : a ≤ b) (hS : MapsTo P (Icc a b) S)
    (hup : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      B (P x, P y) ≤ ENNReal.ofReal (κ * (y - x))) :
    ∀ s t : unitInterval, (s : ℝ) ≤ t →
      B.weightedDistOn (fun _ => 1) S (P (a + (s : ℝ) * (b - a)), P (a + (t : ℝ) * (b - a))) ≤
        ENNReal.ofReal (κ * (b - a) * ((t : ℝ) - s)) := by
  intro s t hst
  have hx := t18ae_affine_mem hab s
  have hy := t18ae_affine_mem hab t
  have hxy : a + (s : ℝ) * (b - a) ≤ a + (t : ℝ) * (b - a) := by
    have := mul_le_mul_of_nonneg_right hst (sub_nonneg.2 hab)
    linarith
  have h := o5c7_wdist_le B S hκ hxy (hS.mono_left (Icc_subset_Icc hx.1 hy.2))
    (fun x hx' y hy' hxy' => hup x ⟨hx.1.trans hx'.1, hx'.2.trans hy.2⟩ y
      ⟨hx.1.trans hy'.1, hy'.2.trans hy.2⟩ hxy')
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

/-! ## §3. The recentred metric along a unit-speed path of `D ω` -/

/-- `κ · u = c r` for `κ = e^{−ξ h_r(z)}` and the label's unit `u = c r e^{ξ h_r(z)}`. -/
theorem o5c7_kappa_unit (p : Parameters) (c : ℝ → ℝ) (r : ℝ) (z : Space p.d)
    (ω : Distribution p.d) :
    Real.exp (p.ξ.1 * -sphereAvg ω r z) * i11RawUnit p c r z ω = c r := by
  show Real.exp (p.ξ.1 * -sphereAvg ω r z) * (c r * Real.exp (p.ξ.1 * sphereAvg ω r z)) = c r
  rw [mul_left_comm, ← Real.exp_add,
    show p.ξ.1 * -sphereAvg ω r z + p.ξ.1 * sphereAvg ω r z = 0 by ring, Real.exp_zero, mul_one]

/-- **At a good field, a unit-speed path of `D ω` moves at speed at most `κ = e^{−ξ h_r(z)}` in
the recentred metric** (`t18cb_rec_eq_scale`, and the length of a unit-speed piece). -/
theorem o5c7_rec_le {p : Parameters} (D : Rule p) {ω : Distribution p.d}
    (hω : ω ∈ s18GoodField p D) (r : ℝ) (z : Space p.d) {P : ℝ → Space p.d} {L : ℝ}
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ P) (Icc 0 L)) :
    ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y →
      (D (t18wlRec r z ω)).toExtMetric (P x, P y) ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω r z) * (y - x)) := by
  intro x hx y hy hxy
  rw [t18cb_rec_eq_scale p D hω r z, ExtMetric.scale_apply,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  have h1 := (D ω).toExtMetric.le_len P hxy
  rwa [S15.len_eq_of_hasUnitSpeedOn hunit hx.1 hxy hy.2] at h1

/-! ## §4. The rescaled codes: C7's modulus -/

/-- Rescaling commutes with reversal. -/
theorem o5c7_rescale_rev {d : ℕ} (z : Space d) (r u : ℝ) (c : S17.ArmCode (Space d)) :
    t18Rescale z r u (t18pdc3bRev c) = t18pdc3bRev (t18Rescale z r u c) := rfl

/-- Reversal is an involution. -/
theorem o5c7_rev_rev {d : ℕ} (c : S17.ArmCode (Space d)) : t18pdc3bRev (t18pdc3bRev c) = c := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  show c.1 (unitInterval.symm (unitInterval.symm t)) = c.1 t
  rw [unitInterval.symm_symm]

/-- The first conjunct of (13.16) is invariant under reversal. -/
theorem o5c7_mod1_rev {d : ℕ} {H α : ℝ} {c : S17.ArmCode (Space d)}
    (hc : ∀ s t : unitInterval, ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α) :
    ∀ s t : unitInterval, ‖(t18pdc3bRev c).1 t - (t18pdc3bRev c).1 s‖ ≤
      H * |(t : ℝ) - s| ^ α := by
  intro s t
  have h := hc (unitInterval.symm s) (unitInterval.symm t)
  simp only [unitInterval.coe_symm_eq] at h
  have e : |(1 - (t : ℝ)) - (1 - (s : ℝ))| = |(t : ℝ) - s| := by
    rw [show (1 - (t : ℝ)) - (1 - (s : ℝ)) = -((t : ℝ) - s) by ring, abs_neg]
  rw [e] at h
  exact h

/-- **The first modulus from the lower barrier** (`t18o2w_firstModulus` restated on reals; that
statement is typed on `T18O2C5Consts`, whose band forces `ρc < 1/2`): a code in `S` whose clock is at
most `ℓp u` and which satisfies the speed bound in `B[S]` has `‖Δ code‖ ≤ H |Δt|^α` after
rescaling, given the barrier `B[S](a, b) ≥ ℓp u (‖a − b‖/(H r))^{1/α}` on `S`. -/
theorem o5c7_firstModulus {d : ℕ} (B : ExtMetric (Space d)) (S : Set (Space d)) {z : Space d}
    {r u ℓp H α : ℝ} (hr : 0 < r) (hH : 0 < H) (hα : 0 < α)
    (hbar : ∀ a ∈ S, ∀ b ∈ S, ENNReal.ofReal (ℓp * u * (‖a - b‖ / (H * r)) ^ (1 / α)) ≤
      B.weightedDistOn (fun _ => 1) S (a, b))
    (γ : C(unitInterval, Space d)) {L : ℝ} (hL : 0 < L) (hLp : L ≤ ℓp * u)
    (hcol : ∀ t, γ t ∈ S)
    (hspd : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      B.weightedDistOn (fun _ => 1) S (γ s, γ t) ≤ ENNReal.ofReal (L * ((t : ℝ) - s))) :
    ∀ s t : unitInterval, ‖(t18Rescale z r u (γ, L)).1 t - (t18Rescale z r u (γ, L)).1 s‖ ≤
      H * |(t : ℝ) - s| ^ α := by
  have hcr : 0 < ℓp * u := hL.trans_le hLp
  have key : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      ‖γ t - γ s‖ ≤ ((t : ℝ) - s) ^ α * (H * r) := by
    intro s t hst
    have hts : 0 ≤ (t : ℝ) - s := by linarith
    have h2 := (hbar (γ s) (hcol s) (γ t) (hcol t)).trans (hspd s t hst)
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hts)] at h2
    set X := ‖γ s - γ t‖ / (H * r) with hXdef
    have hX0 : 0 ≤ X := by positivity
    have h3 : X ^ (1 / α) ≤ (t : ℝ) - s := by
      by_contra hlt
      rw [not_le] at hlt
      have : L * ((t : ℝ) - s) < ℓp * u * X ^ (1 / α) :=
        calc L * ((t : ℝ) - s) ≤ ℓp * u * ((t : ℝ) - s) := mul_le_mul_of_nonneg_right hLp hts
          _ < ℓp * u * X ^ (1 / α) := mul_lt_mul_of_pos_left hlt hcr
      linarith
    have h4 : X ≤ ((t : ℝ) - s) ^ α := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h3 hα.le
      rwa [← Real.rpow_mul hX0, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one] at this
    rw [hXdef, div_le_iff₀ (by positivity)] at h4
    rw [norm_sub_rev]
    exact h4
  intro s t
  show ‖r⁻¹ • (γ t - z) - r⁻¹ • (γ s - z)‖ ≤ H * |(t : ℝ) - s| ^ α
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_le_iff₀ hr]
  rcases le_total (s : ℝ) t with hst | hts
  · rw [abs_of_nonneg (by linarith)]
    have := key s t hst
    nlinarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
    have := key t s hts
    nlinarith

/-- The norm of a rescaled difference. -/
theorem o5c7_rescale_norm {d : ℕ} {z x y : Space d} {r δ : ℝ} (hr : 0 < r)
    (h : ‖r⁻¹ • (x - z) - r⁻¹ • (y - z)‖ ≤ δ) : ‖x - y‖ ≤ δ * r := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_le_iff₀ hr] at h
  linarith

/-- **C7's occupation conjunct for an outgoing code** (forward code of `P` on `[a, b]`, from the
contact `P a`): the forward occupation bound at `a`, in clock units `κ`, gives the closed occupation
condition of `T18PDc3bModulusC7` for the rescaled code. -/
theorem o5c7_occ_fwd {d : ℕ} {P : ℝ → Space d} {a b : ℝ} (hab : a < b)
    (hP : ContinuousOn P (Icc a b)) {z : Space d} {r u κ H β : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hfwd : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t' ∈ Icc a b,
      (∀ s' ∈ Icc a t', ‖P s' - P a‖ ≤ δ * r) → κ * (t' - a) ≤ H * u * δ ^ β) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : unitInterval,
      (∀ s : unitInterval, s ≤ t →
        ‖(t18Rescale z r u (t18aeCode P hab.le hP, κ * (b - a))).1 s -
          (t18Rescale z r u (t18aeCode P hab.le hP, κ * (b - a))).1 0‖ ≤ δ) →
      (t : ℝ) * (t18Rescale z r u (t18aeCode P hab.le hP, κ * (b - a))).2 ≤ H * δ ^ β := by
  intro δ hδ hδ1 t hball
  have hba : 0 < b - a := sub_pos.2 hab
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ht'mem : a + (t : ℝ) * (b - a) ∈ Icc a b := t18ae_affine_mem hab.le t
  have key := hfwd δ hδ hδ1 _ ht'mem (fun s' hs' => ?_)
  · show (t : ℝ) * (κ * (b - a) / u) ≤ H * δ ^ β
    have e : κ * (a + (t : ℝ) * (b - a) - a) = (t : ℝ) * (κ * (b - a)) := by ring
    rw [e] at key
    rw [mul_div_assoc', div_le_iff₀ hu]
    calc (t : ℝ) * (κ * (b - a)) ≤ H * u * δ ^ β := key
      _ = H * δ ^ β * u := by ring
  · have hs0 : 0 ≤ (s' - a) / (b - a) := div_nonneg (by linarith [hs'.1]) hba.le
    have hst : (s' - a) / (b - a) ≤ t := by rw [div_le_iff₀ hba]; linarith [hs'.2]
    have h := hball ⟨(s' - a) / (b - a), hs0, hst.trans ht1⟩ (Subtype.mk_le_mk.mpr hst)
    change ‖r⁻¹ • (P (a + (s' - a) / (b - a) * (b - a)) - z) -
      r⁻¹ • (P (a + ((0 : unitInterval) : ℝ) * (b - a)) - z)‖ ≤ δ at h
    rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel, Set.Icc.coe_zero, zero_mul, add_zero] at h
    exact o5c7_rescale_norm hr h

/-- **C7's occupation conjunct for an incoming code** (the reversed code of `P` on `[a, b]`, from
the contact `P b`): the backward occupation bound at `b` gives the closed occupation condition for
the rescaled reversed code. -/
theorem o5c7_occ_bwd {d : ℕ} {P : ℝ → Space d} {a b : ℝ} (hab : a < b)
    (hP : ContinuousOn P (Icc a b)) {z : Space d} {r u κ H β : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hbwd : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t' ∈ Icc a b,
      (∀ s' ∈ Icc t' b, ‖P s' - P b‖ ≤ δ * r) → κ * (b - t') ≤ H * u * δ ^ β) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : unitInterval,
      (∀ s : unitInterval, s ≤ t →
        ‖(t18Rescale z r u (t18pdc3bRev (t18aeCode P hab.le hP, κ * (b - a)))).1 s -
          (t18Rescale z r u (t18pdc3bRev (t18aeCode P hab.le hP, κ * (b - a)))).1 0‖ ≤ δ) →
      (t : ℝ) * (t18Rescale z r u (t18pdc3bRev (t18aeCode P hab.le hP, κ * (b - a)))).2 ≤
        H * δ ^ β := by
  intro δ hδ hδ1 t hball
  have hba : 0 < b - a := sub_pos.2 hab
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ht'mem : b - (t : ℝ) * (b - a) ∈ Icc a b := by
    constructor <;> nlinarith
  have key := hbwd δ hδ hδ1 _ ht'mem (fun s' hs' => ?_)
  · show (t : ℝ) * (κ * (b - a) / u) ≤ H * δ ^ β
    have e : κ * (b - (b - (t : ℝ) * (b - a))) = (t : ℝ) * (κ * (b - a)) := by ring
    rw [e] at key
    rw [mul_div_assoc', div_le_iff₀ hu]
    calc (t : ℝ) * (κ * (b - a)) ≤ H * u * δ ^ β := key
      _ = H * δ ^ β * u := by ring
  · have hs0 : 0 ≤ (b - s') / (b - a) := div_nonneg (by linarith [hs'.2]) hba.le
    have hst : (b - s') / (b - a) ≤ t := by rw [div_le_iff₀ hba]; linarith [hs'.1]
    have h := hball ⟨(b - s') / (b - a), hs0, hst.trans ht1⟩ (Subtype.mk_le_mk.mpr hst)
    change ‖r⁻¹ • (P (a + ((unitInterval.symm ⟨(b - s') / (b - a), hs0, hst.trans ht1⟩ :
        unitInterval) : ℝ) * (b - a)) - z) -
      r⁻¹ • (P (a + ((unitInterval.symm 0 : unitInterval) : ℝ) * (b - a)) - z)‖ ≤ δ at h
    rw [unitInterval.coe_symm_eq, unitInterval.symm_zero, Set.Icc.coe_one, one_mul] at h
    have e1 : a + (1 - (b - s') / (b - a)) * (b - a) = s' := by
      field_simp
      ring
    have e2 : a + (b - a) = b := by ring
    rw [e1, e2] at h
    exact o5c7_rescale_norm hr h

/-! ## §5. Eligibility of two collar pieces in C7's class -/

/-- **The C7 eligible pair from two collar pieces of a slow path** (C7 analogue of O5-F4's
`t18o5_eligible_of_pieces`; speed bound `≤ κ` instead of isometry, C7's class). -/
theorem o5c7_eligible_of_pieces {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d)
    (hEl : θ.base.El = t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp)
    (hcolK : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K)
    (hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0)
    (hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1)
    {h : Distribution p.d} {κ : ℝ} (hκ : 0 ≤ κ) {P : ℝ → Space p.d}
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hP₁ : ContinuousOn P (Icc a₁ b₁)) (hP₂ : ContinuousOn P (Icc a₂ b₂))
    (hup₁ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₁ b₁, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)))
    (hup₂ : ∀ x ∈ Icc a₂ b₂, ∀ y ∈ Icc a₂ b₂, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)))
    (hcol₁ : ∀ t ∈ Icc a₁ b₁,
      K.ρc * r ≤ cubicalRadius (P t - z) ∧ cubicalRadius (P t - z) ≤ 2 * K.ρc * r)
    (hcol₂ : ∀ t ∈ Icc a₂ b₂,
      K.ρc * r ≤ cubicalRadius (P t - z) ∧ cubicalRadius (P t - z) ≤ 2 * K.ρc * r)
    (hb₁ : cubicalRadius (P b₁ - z) = K.ρc * r) (ha₁ : cubicalRadius (P a₁ - z) = 2 * K.ρc * r)
    (ha₂ : cubicalRadius (P a₂ - z) = K.ρc * r) (hb₂ : cubicalRadius (P b₂ - z) = 2 * K.ρc * r)
    (hmod₁ : T18PDc3bModulusC7 K.Hm K.αm K.βm
      (t18Rescale z r (c r) (t18pdc3bRev (t18aeCode P hab₁.le hP₁, κ * (b₁ - a₁)))))
    (hmod₂ : T18PDc3bModulusC7 K.Hm K.αm K.βm
      (t18Rescale z r (c r) (t18aeCode P hab₂.le hP₂, κ * (b₂ - a₂))))
    (hclk₁ : κ * (b₁ - a₁) / c r ∈ Icc K.ℓm K.ℓp) (hclk₂ : κ * (b₂ - a₂) / c r ∈ Icc K.ℓm K.ℓp) :
    (h, (t18pdc3bRev (t18aeCode P hab₁.le hP₁, κ * (b₁ - a₁)),
      t18pdc3bRev (t18aeCode P hab₂.le hP₂, κ * (b₂ - a₂)))) ∈ t18pdc3bEligible D r z θ := by
  have hδ : ∀ {a b : ℝ}, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) ≤ ENNReal.ofReal (κ * (y - x))) →
      (∀ t ∈ Icc a b,
        K.ρc * r ≤ cubicalRadius (P t - z) ∧ cubicalRadius (P t - z) ≤ 2 * K.ρc * r) →
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        t18pdc3bArmMetric D r z θ.K h (P x) (P y) ≤ ENNReal.ofReal (κ * |y - x|) := by
    intro a b hup hcol x hx y hy
    have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        t18pdc3bArmMetric D r z θ.K h (P x) (P y) ≤ ENNReal.ofReal (κ * (y - x)) := by
      intro x hx y hy hxy
      exact o5c7_wdist_le _ θ.K hκ hxy
        (fun t ht => hcolK (hcol t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))
        (fun s hs t ht hst => hup s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩ t
          ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩ hst)
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      exact key x hx y hy hxy
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      have hc : t18pdc3bArmMetric D r z θ.K h (P x) (P y) =
          t18pdc3bArmMetric D r z θ.K h (P y) (P x) := weylDistOn_comm _ _
      rw [hc]
      exact key y hy x hx hxy
  have hδ₁ := hδ hup₁ hcol₁
  have hδ₂ := hδ hup₂ hcol₂
  refine ⟨?_, ?_, ?_⟩
  · rw [hEl]
    refine ⟨hmod₁, ?_, hclk₁, hclk₂, ?_, ?_⟩
    · rw [o5c7_rev_rev]
      exact hmod₂
    · rintro _ ⟨u, rfl⟩
      show K.ρc * r ≤ cubicalRadius (t18aeCode P hab₁.le hP₁ (unitInterval.symm u) - z)
      rw [t18aeCode_apply]
      exact (hcol₁ _ (t18ae_affine_mem hab₁.le _)).1
    · rintro _ ⟨u, rfl⟩
      show K.ρc * r ≤ cubicalRadius (t18aeCode P hab₂.le hP₂ (unitInterval.symm u) - z)
      rw [t18aeCode_apply]
      exact (hcol₂ _ (t18ae_affine_mem hab₂.le _)).1
  · -- the incoming arm, read backward from the contact `P b₁`
    refine ⟨?_, ?_, ?_⟩
    · show t18aeCode P hab₁.le hP₁ (unitInterval.symm 0) ∈ θ.A0
      rw [unitInterval.symm_zero, t18aeCode_one]
      exact hA0 hb₁
    · show t18aeCode P hab₁.le hP₁ (unitInterval.symm 1) ∈ θ.A1
      rw [unitInterval.symm_one, t18aeCode_zero]
      exact hA1 ha₁
    · refine t18ae_speed _ hκ hab₁.le hδ₁ _ (fun u => a₁ + (1 - u) * (b₁ - a₁)) (fun u => ?_)
        (fun u => ?_) (fun u v => ?_)
      · show t18aeCode P hab₁.le hP₁ (unitInterval.symm u) = _
        rw [t18aeCode_apply, unitInterval.coe_symm_eq]
      · exact t18ae_affine_mem hab₁.le (unitInterval.symm u)
      · rw [show a₁ + (1 - v) * (b₁ - a₁) - (a₁ + (1 - u) * (b₁ - a₁)) =
          -((b₁ - a₁) * (v - u)) by ring, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hab₁.le)]
  · -- the outgoing arm, read forward from the contact `P a₂`
    refine ⟨?_, ?_, ?_⟩
    · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm 0)) ∈ θ.A0
      rw [unitInterval.symm_symm, t18aeCode_zero]
      exact hA0 ha₂
    · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm 1)) ∈ θ.A1
      rw [unitInterval.symm_symm, t18aeCode_one]
      exact hA1 hb₂
    · refine t18ae_speed _ hκ hab₂.le hδ₂ _ (fun u => a₂ + u * (b₂ - a₂)) (fun u => ?_)
        (fun u => ?_) (fun u v => ?_)
      · show t18aeCode P hab₂.le hP₂ (unitInterval.symm (unitInterval.symm u)) = _
        rw [unitInterval.symm_symm, t18aeCode_apply]
      · exact t18ae_affine_mem hab₂.le u
      · rw [show a₂ + v * (b₂ - a₂) - (a₂ + u * (b₂ - a₂)) = (b₂ - a₂) * (v - u) by ring,
          abs_mul, abs_of_nonneg (sub_nonneg.2 hab₂.le)]

/-! ## §6. The core: the two arms at a newly exposed collector contact -/

/-- **O5C7, core form** (O5-F4's `t18o5_harms_core` at the C7 geometry). The path is continuous on
`[0, L]` and moves at speed at most `κ` in the recentred metric; the clock clause and the occupation
clause are in the unit `U` with `κ U = c r`. Suppose the path ends beyond the outer level. Take a
collector contact `τ` whose gap `[σ, τ)` stays outside the open collector ball and starts beyond the
outer level. Then the contact and the last collector contact form an eligible pair. -/
theorem o5c7_harms_core {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hEl : θ.base.El = t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp)
    (hcolK : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K)
    (hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0)
    (hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1)
    (h : Distribution p.d) {κ U : ℝ} (hκ : 0 < κ) (hκU : κ * U = c r)
    (henv : o2c6ArmEnv p D c K.ρc K.ℓp K.Hm K.αm K.ℓm z r h)
    (P : ℝ → Space p.d) (L : ℝ) (hPc : ContinuousOn P (Icc 0 L))
    (hup : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)))
    (hclock : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → (∀ t ∈ Icc a b, P t ∈ t18o2Col K.ρc z r) →
      b - a ≤ K.ℓp * U)
    (hocc : ∀ τ ∈ Icc 0 L, P τ ∈ t18o2Col K.ρc z r → cubicalRadius (P τ - z) ≤ 5 * r / 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∀ t ∈ Icc τ L, (∀ s ∈ Icc τ t, ‖P s - P τ‖ ≤ δ * r) → t - τ ≤ K.Hm * U * δ ^ K.βm) ∧
      (∀ t ∈ Icc 0 τ, (∀ s ∈ Icc t τ, ‖P s - P τ‖ ≤ δ * r) → τ - t ≤ K.Hm * U * δ ^ K.βm))
    (hLfar : 2 * K.ρc * r ≤ cubicalRadius (P L - z)) :
    ∀ τ ∈ Ioo 0 L, cubicalRadius (P τ - z) = K.ρc * r →
      ∀ σ, 0 ≤ σ → σ < τ → 2 * K.ρc * r ≤ cubicalRadius (P σ - z) →
      (∀ s ∈ Ico σ τ, K.ρc * r ≤ cubicalRadius (P s - z)) →
      ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
        PQ.2.1 1 = P (s18pdLastVisit P L {w | cubicalRadius (w - z) = K.ρc * r}) := by
  intro τ hτ hτΓ σ hσ0 hστ hσfar hgap
  set A := (D (t18wlRec r z h)).toExtMetric with hAdef
  have hρc : K.ρc = 2 := K.ρc_eq
  have hρ₁ : 0 < K.ρc * r := by rw [hρc]; positivity
  have hρ12 : K.ρc * r < 2 * K.ρc * r := by linarith
  have hρ5 : K.ρc * r ≤ 5 * r / 2 := by rw [hρc]; linarith
  have hℓp : 0 < K.ℓp := K.h_clk.1.trans_le K.h_clk.2
  set f : ℝ → ℝ := fun t => cubicalRadius (P t - z) with hfdef
  have hf : ContinuousOn f (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn (hPc.sub continuousOn_const)
  have hτL : τ ∈ Icc 0 L := ⟨hτ.1.le, hτ.2.le⟩
  -- the incoming arm: the last visit `τ₁` of the outer level in `[σ, τ]`
  set S₁ : Set ℝ := Icc σ τ ∩ f ⁻¹' Ici (2 * K.ρc * r) with hS₁
  have hS₁c : IsClosed S₁ := (hf.mono (Icc_subset_Icc hσ0 hτ.2.le)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  have hS₁b : BddAbove S₁ := ⟨τ, fun t ht => ht.1.2⟩
  have hτ₁ : sSup S₁ ∈ S₁ := hS₁c.csSup_mem ⟨σ, ⟨le_rfl, hστ.le⟩, hσfar⟩ hS₁b
  set τ₁ := sSup S₁ with hτ₁def
  have hτ₁0 : 0 ≤ τ₁ := hσ0.trans hτ₁.1.1
  have hτ₁τ : τ₁ < τ := by
    refine lt_of_le_of_ne hτ₁.1.2 fun he => ?_
    have h2 : 2 * K.ρc * r ≤ f τ₁ := hτ₁.2
    rw [he] at h2
    have : f τ = K.ρc * r := hτΓ
    linarith
  have hbelow₁ : ∀ t ∈ Ioc τ₁ τ, f t < 2 * K.ρc * r := by
    intro t ht
    by_contra hge
    have hmem : t ∈ S₁ := ⟨⟨hτ₁.1.1.trans ht.1.le, ht.2⟩, not_lt.1 hge⟩
    exact absurd (le_csSup hS₁b hmem) (not_le.2 ht.1)
  have hsub₁ : Icc τ₁ τ ⊆ Icc 0 L := Icc_subset_Icc hτ₁0 hτ.2.le
  have hτ₁eq : f τ₁ = 2 * K.ρc * r := by
    refine le_antisymm ?_ hτ₁.2
    have hcl : closure (Ioc τ₁ τ) ⊆ Icc τ₁ τ ∩ f ⁻¹' Iic (2 * K.ρc * r) :=
      closure_minimal (fun t ht => ⟨Ioc_subset_Icc_self ht, (hbelow₁ t ht).le⟩)
        ((hf.mono hsub₁).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    rw [closure_Ioc hτ₁τ.ne] at hcl
    exact (hcl (left_mem_Icc.2 hτ₁τ.le)).2
  have hcol₁ : ∀ t ∈ Icc τ₁ τ, K.ρc * r ≤ f t ∧ f t ≤ 2 * K.ρc * r := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.2 with he | hlt
      · rw [he]; exact hτΓ.ge
      · exact hgap t ⟨hτ₁.1.1.trans ht.1, hlt⟩
    · rcases eq_or_lt_of_le ht.1 with he | hlt
      · rw [← he]; exact hτ₁eq.le
      · exact (hbelow₁ t ⟨hlt, ht.2⟩).le
  -- the outgoing arm: the last collector contact `l` and the next visit `l₁` of the outer level
  set Γ : Set (Space p.d) := {w | cubicalRadius (w - z) = K.ρc * r} with hΓdef
  set S₂ : Set ℝ := {t | t ∈ Icc 0 L ∧ P t ∈ Γ} with hS₂
  have hS₂c : IsClosed S₂ :=
    (hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := K.ρc * r)) :)
  have hS₂b : BddAbove S₂ := ⟨L, fun t ht => ht.1.2⟩
  have hl : sSup S₂ ∈ S₂ := hS₂c.csSup_mem ⟨τ, hτL, hτΓ⟩ hS₂b
  have hldef : s18pdLastVisit P L Γ = sSup S₂ := rfl
  set l := sSup S₂ with hl'
  have hlL : l < L := by
    refine lt_of_le_of_ne hl.1.2 fun he => ?_
    have h2 : f l = K.ρc * r := hl.2
    rw [he] at h2
    have : f L = cubicalRadius (P L - z) := rfl
    linarith
  have hafter : ∀ t ∈ Ioc l L, K.ρc * r < f t := by
    intro t ht
    by_contra hle
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.2
      (hf.mono (Icc_subset_Icc (hl.1.1.trans ht.1.le) le_rfl))
      ⟨not_lt.1 hle, (hρ12.le.trans hLfar : K.ρc * r ≤ f L)⟩
    have hmem : s ∈ S₂ := ⟨⟨hl.1.1.trans (ht.1.le.trans hs.1), hs.2⟩, hfs⟩
    have := le_csSup hS₂b hmem
    linarith [ht.1, hs.1]
  set S₃ : Set ℝ := Icc l L ∩ f ⁻¹' Ici (2 * K.ρc * r) with hS₃
  have hS₃c : IsClosed S₃ := (hf.mono (Icc_subset_Icc hl.1.1 le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  have hS₃b : BddBelow S₃ := ⟨l, fun t ht => ht.1.1⟩
  have hl₁ : sInf S₃ ∈ S₃ := hS₃c.csInf_mem ⟨L, ⟨hlL.le, le_rfl⟩, hLfar⟩ hS₃b
  set l₁ := sInf S₃ with hl₁def
  have hll₁ : l < l₁ := by
    refine lt_of_le_of_ne hl₁.1.1 fun he => ?_
    have h2 : 2 * K.ρc * r ≤ f l₁ := hl₁.2
    rw [← he] at h2
    have : f l = K.ρc * r := hl.2
    linarith
  have hbelow₂ : ∀ t ∈ Ico l l₁, f t < 2 * K.ρc * r := by
    intro t ht
    by_contra hge
    have hmem : t ∈ S₃ := ⟨⟨ht.1, ht.2.le.trans hl₁.1.2⟩, not_lt.1 hge⟩
    exact absurd (csInf_le hS₃b hmem) (not_le.2 ht.2)
  have hsub₂ : Icc l l₁ ⊆ Icc 0 L := Icc_subset_Icc hl.1.1 hl₁.1.2
  have hl₁eq : f l₁ = 2 * K.ρc * r := by
    refine le_antisymm ?_ hl₁.2
    have hcl : closure (Ico l l₁) ⊆ Icc l l₁ ∩ f ⁻¹' Iic (2 * K.ρc * r) :=
      closure_minimal (fun t ht => ⟨Ico_subset_Icc_self ht, (hbelow₂ t ht).le⟩)
        ((hf.mono hsub₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    rw [closure_Ico hll₁.ne] at hcl
    exact (hcl (right_mem_Icc.2 hll₁.le)).2
  have hcol₂ : ∀ t ∈ Icc l l₁, K.ρc * r ≤ f t ∧ f t ≤ 2 * K.ρc * r := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht.1 with he | hlt
      · rw [← he]; exact (hl.2 : f l = K.ρc * r).ge
      · exact (hafter t ⟨hlt, ht.2.trans hl₁.1.2⟩).le
    · rcases eq_or_lt_of_le ht.2 with he | hlt
      · rw [he]; exact hl₁eq.le
      · exact (hbelow₂ t ⟨ht.1, hlt⟩).le
  -- the pieces: continuity, speed, collar membership
  have hP₁ : ContinuousOn P (Icc τ₁ τ) := hPc.mono hsub₁
  have hP₂ : ContinuousOn P (Icc l l₁) := hPc.mono hsub₂
  have hup₁ : ∀ x ∈ Icc τ₁ τ, ∀ y ∈ Icc τ₁ τ, x ≤ y → A (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)) :=
    fun x hx y hy hxy => hup x (hsub₁ hx) y (hsub₁ hy) hxy
  have hup₂ : ∀ x ∈ Icc l l₁, ∀ y ∈ Icc l l₁, x ≤ y → A (P x, P y) ≤ ENNReal.ofReal (κ * (y - x)) :=
    fun x hx y hy hxy => hup x (hsub₂ hx) y (hsub₂ hy) hxy
  have hcolS₁ : MapsTo P (Icc τ₁ τ) (t18o2Col K.ρc z r) := fun t ht => hcol₁ t ht
  have hcolS₂ : MapsTo P (Icc l l₁) (t18o2Col K.ρc z r) := fun t ht => hcol₂ t ht
  -- clocks: ceiling from the clock clause, floor from the crossing bound (ii′)
  have hU₁ : τ - τ₁ ≤ K.ℓp * U := hclock τ₁ τ hτ₁0 hτ₁τ.le hτ.2.le hcolS₁
  have hU₂ : l₁ - l ≤ K.ℓp * U := hclock l l₁ hl.1.1 hll₁.le hl₁.1.2 hcolS₂
  have hU : 0 < U := by
    by_contra hU'
    have := mul_nonpos_of_nonneg_of_nonpos hℓp.le (not_lt.1 hU')
    linarith
  have hcr : 0 < c r := by rw [← hκU]; exact mul_pos hκ hU
  have hLp₁ : κ * (τ - τ₁) ≤ K.ℓp * c r := by
    rw [← hκU]
    calc κ * (τ - τ₁) ≤ κ * (K.ℓp * U) := mul_le_mul_of_nonneg_left hU₁ hκ.le
      _ = K.ℓp * (κ * U) := by ring
  have hLp₂ : κ * (l₁ - l) ≤ K.ℓp * c r := by
    rw [← hκU]
    calc κ * (l₁ - l) ≤ κ * (K.ℓp * U) := mul_le_mul_of_nonneg_left hU₂ hκ.le
      _ = K.ℓp * (κ * U) := by ring
  have hw₁ : A.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (P τ₁, P τ) ≤
      ENNReal.ofReal (κ * (τ - τ₁)) := o5c7_wdist_le A _ hκ.le hτ₁τ.le hcolS₁ hup₁
  have hw₂ : A.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (P l, P l₁) ≤
      ENNReal.ofReal (κ * (l₁ - l)) := o5c7_wdist_le A _ hκ.le hll₁.le hcolS₂ hup₂
  have hlo₁ : K.ℓm * c r ≤ κ * (τ - τ₁) := by
    have h1 := henv.2 (P τ) (P τ₁) hτΓ hτ₁eq
    rw [o5c7_wdist_comm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (sub_nonneg.2 hτ₁τ.le))).1
      (h1.trans hw₁)
  have hlo₂ : K.ℓm * c r ≤ κ * (l₁ - l) := by
    have h1 := henv.2 (P l) (P l₁) hl.2 hl₁eq
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (sub_nonneg.2 hll₁.le))).1
      (h1.trans hw₂)
  have hclk₁ : κ * (τ - τ₁) / c r ∈ Icc K.ℓm K.ℓp :=
    ⟨(le_div_iff₀ hcr).2 hlo₁, (div_le_iff₀ hcr).2 hLp₁⟩
  have hclk₂ : κ * (l₁ - l) / c r ∈ Icc K.ℓm K.ℓp :=
    ⟨(le_div_iff₀ hcr).2 hlo₂, (div_le_iff₀ hcr).2 hLp₂⟩
  -- first moduli from the lower barrier (i′)
  have hmodF₁ := o5c7_firstModulus (z := z) A (t18o2Col K.ρc z r) hr K.h_mod.1 K.h_mod.2.1
    henv.1 (t18aeCode P hτ₁τ.le hP₁) (mul_pos hκ (sub_pos.2 hτ₁τ)) hLp₁
    (fun u => hcolS₁ (t18ae_affine_mem hτ₁τ.le u))
    (o5c7_code_spd A _ hκ.le hτ₁τ.le hcolS₁ hup₁)
  have hmodF₂ := o5c7_firstModulus (z := z) A (t18o2Col K.ρc z r) hr K.h_mod.1 K.h_mod.2.1
    henv.1 (t18aeCode P hll₁.le hP₂) (mul_pos hκ (sub_pos.2 hll₁)) hLp₂
    (fun u => hcolS₂ (t18ae_affine_mem hll₁.le u))
    (o5c7_code_spd A _ hκ.le hll₁.le hcolS₂ hup₂)
  -- second conjuncts from the occupation clause at the two contacts
  have hτcol : P τ ∈ t18o2Col K.ρc z r := hcolS₁ (right_mem_Icc.2 hτ₁τ.le)
  have hlcol : P l ∈ t18o2Col K.ρc z r := hcolS₂ (left_mem_Icc.2 hll₁.le)
  have hlL' : l ∈ Icc 0 L := hl.1
  have hτ5 : cubicalRadius (P τ - z) ≤ 5 * r / 2 := hτΓ.le.trans hρ5
  have hl5 : cubicalRadius (P l - z) ≤ 5 * r / 2 := (le_of_eq hl.2).trans hρ5
  have hmod₁ : T18PDc3bModulusC7 K.Hm K.αm K.βm
      (t18Rescale z r (c r) (t18pdc3bRev (t18aeCode P hτ₁τ.le hP₁, κ * (τ - τ₁)))) := by
    refine ⟨?_, o5c7_occ_bwd hτ₁τ hP₁ hr hcr ?_⟩
    · rw [o5c7_rescale_rev]
      exact o5c7_mod1_rev hmodF₁
    · intro δ hδ hδ1 t' ht' hball
      have h1 := (hocc τ hτL hτcol hτ5 δ hδ hδ1).2 t' ⟨hτ₁0.trans ht'.1, ht'.2⟩ hball
      calc κ * (τ - t') ≤ κ * (K.Hm * U * δ ^ K.βm) := mul_le_mul_of_nonneg_left h1 hκ.le
        _ = K.Hm * (κ * U) * δ ^ K.βm := by ring
        _ = K.Hm * c r * δ ^ K.βm := by rw [hκU]
  have hmod₂ : T18PDc3bModulusC7 K.Hm K.αm K.βm
      (t18Rescale z r (c r) (t18aeCode P hll₁.le hP₂, κ * (l₁ - l))) := by
    refine ⟨hmodF₂, o5c7_occ_fwd hll₁ hP₂ hr hcr ?_⟩
    intro δ hδ hδ1 t' ht' hball
    have h1 := (hocc l hlL' hlcol hl5 δ hδ hδ1).1 t' ⟨ht'.1, ht'.2.trans hl₁.1.2⟩ hball
    calc κ * (t' - l) ≤ κ * (K.Hm * U * δ ^ K.βm) := mul_le_mul_of_nonneg_left h1 hκ.le
      _ = K.Hm * (κ * U) * δ ^ K.βm := by ring
      _ = K.Hm * c r * δ ^ K.βm := by rw [hκU]
  refine ⟨_, o5c7_eligible_of_pieces D c K r z θ hEl hcolK hA0 hA1 hκ.le hτ₁τ hll₁ hP₁ hP₂
    hup₁ hup₂ hcol₁ hcol₂ hτΓ hτ₁eq hl.2 hl₁eq hmod₁ hmod₂ hclk₁ hclk₂, ?_, ?_⟩
  · show t18aeCode P hτ₁τ.le hP₁ (unitInterval.symm 0) = P τ
    rw [unitInterval.symm_zero, t18aeCode_one]
  · show t18aeCode P hll₁.le hP₂ (unitInterval.symm 1) = P (s18pdLastVisit P L Γ)
    rw [unitInterval.symm_one, t18aeCode_zero, hldef]

/-! ## §7. The closed-ball form and O5C7 -/

/-- The last visit of the closed collector ball is the last collector contact, when the path is
continuous on `[0, L]`, visits the closed ball and ends outside it (O5-F4's
`t18o5_lastVisit_ball_eq` with continuity on `[0, L]` only). -/
theorem o5c7_lastVisit_ball_eq {d : ℕ} {P : ℝ → Space d} {L : ℝ}
    (hPc : ContinuousOn P (Icc 0 L)) {z : Space d} {ρ : ℝ}
    (hL : ρ < cubicalRadius (P L - z)) {τ : ℝ} (hτ : τ ∈ Icc 0 L)
    (hτb : cubicalRadius (P τ - z) ≤ ρ) :
    s18pdLastVisit P L (s18CBall z ρ) = s18pdLastVisit P L {w | cubicalRadius (w - z) = ρ} := by
  set f : ℝ → ℝ := fun t => cubicalRadius (P t - z) with hfdef
  have hf : ContinuousOn f (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn (hPc.sub continuousOn_const)
  set SB : Set ℝ := {t | t ∈ Icc 0 L ∧ P t ∈ s18CBall z ρ} with hSB
  set SS : Set ℝ := {t | t ∈ Icc 0 L ∧ P t ∈ {w | cubicalRadius (w - z) = ρ}} with hSS
  have hSBc : IsClosed SB := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic :)
  have hbB : BddAbove SB := ⟨L, fun t ht => ht.1.2⟩
  have hbS : BddAbove SS := ⟨L, fun t ht => ht.1.2⟩
  have hB : sSup SB ∈ SB := hSBc.csSup_mem ⟨τ, hτ, hτb⟩ hbB
  have hon : f (sSup SB) = ρ := by
    refine le_antisymm hB.2 ?_
    by_contra hlt
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hB.1.2
      (hf.mono (Icc_subset_Icc hB.1.1 le_rfl)) ⟨(not_le.1 hlt).le, hL.le⟩
    have hsB : s ∈ SB := ⟨⟨hB.1.1.trans hs.1, hs.2⟩, hfs.le⟩
    have hseq : s = sSup SB := le_antisymm (le_csSup hbB hsB) hs.1
    rw [hseq] at hfs
    exact (not_le.1 hlt).ne hfs
  have hSSm : sSup SB ∈ SS := ⟨hB.1, hon⟩
  show sSup SB = sSup SS
  apply le_antisymm
  · exact le_csSup hbS hSSm
  · exact csSup_le ⟨_, hSSm⟩ fun t ht => le_csSup hbB ⟨ht.1, le_of_eq ht.2⟩

/-- **O5C7 at one label, closed-ball form**: the contract's fields `hEl`, `hcollar`, `hA0`, `hA1`,
a good field, the C7 environment, a unit-speed path of `D ω` continuous on `[0, L]` with the C7 path
arm clause, ending beyond the outer level: every entrance into the collector ball after a gap that
starts beyond the outer level is the start of an eligible pair ending at the last visit. -/
theorem o5c7_harms_ball (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r)
    (hEl : θ.base.El = t18CodeClassC7 z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp)
    (hcolK : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K)
    (hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0)
    (hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1)
    (ω : Distribution p.d) (hω : ω ∈ s18GoodField p D) (henv : t18ArmEnvC7 p D c K z r ω)
    (P : ℝ → Space p.d) (L : ℝ)
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ P) (Icc 0 L))
    (hPc : ContinuousOn P (Icc 0 L)) (hArm : T18PathArmClauseC7 p c K z r ω P L)
    (hLfar : 2 * K.ρc * r ≤ cubicalRadius (P L - z)) :
    ∀ τ ∈ Ioo 0 L, P τ ∈ s18CBall z (K.ρc * r) →
      ∀ σ, 0 ≤ σ → σ < τ → 2 * K.ρc * r ≤ cubicalRadius (P σ - z) →
      (∀ s ∈ Ico σ τ, P s ∉ s18CBall z (K.ρc * r)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
        PQ.2.1 1 = P (s18pdLastVisit P L (s18CBall z (K.ρc * r))) := by
  intro τ hτ hτB σ hσ0 hστ hσfar hgap
  have hρr : 0 < K.ρc * r := by rw [K.ρc_eq]; positivity
  have hgap' : ∀ s ∈ Ico σ τ, K.ρc * r ≤ cubicalRadius (P s - z) :=
    fun s hs => (not_le.1 (hgap s hs)).le
  have hτΓ : cubicalRadius (P τ - z) = K.ρc * r :=
    t18g_entrance_on_level hστ (hPc.mono (Icc_subset_Icc hσ0 hτ.2.le)) hτB hgap
  have hlast := o5c7_lastVisit_ball_eq hPc (by linarith : K.ρc * r < cubicalRadius (P L - z))
    ⟨hτ.1.le, hτ.2.le⟩ hτB
  rw [hlast]
  exact o5c7_harms_core D c K θ z r hr hEl hcolK hA0 hA1 ω (Real.exp_pos _)
    (o5c7_kappa_unit p c r z ω) henv P L hPc (o5c7_rec_le D hω r z hunit) hArm.1 hArm.2 hLfar
    τ hτ hτΓ σ hσ0 hστ hσfar hgap'

/-- **O5C7, PROVED** (QAUDIT-9 §K′3 item 4): the harms input at the C7 geometry holds for every
family of label data satisfying the adopted C7 contract `T18C7CtrR`. Deterministic; no hypothesis. -/
theorem o5c7_F4O5C7_holds (p : Parameters) : T18F4O5C7 p := by
  intro D c K Θ hΘ ω hω i henv R L Q _hgeo hunit hPc hArm hLfar τ hτ hτB σ hσ0 hστ hσfar hgap
  have hctr := hΘ i.1 (i.2.1 + 1) i.2.2
  exact o5c7_harms_ball p D c K (t18c4Θ Θ i) i.1 (t18c4radR i) (t18c4radR_pos i) hctr.hEl
    hctr.hcollar hctr.hA0 hctr.hA1 ω hω henv (fun τ => (Q τ : Space p.d)) L hunit hPc hArm hLfar
    τ hτ hτB σ hσ0 hστ hσfar hgap

/-- **O5C7 under §K5's original contract `T18C7Ctr`** (`T18C7Ctr.toR`). -/
theorem o5c7_F4O5C7_ctr (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18HarmsInputC7 p D c K Θ :=
  o5c7_F4O5C7_holds p D c K Θ fun z J k => (hΘ z J k).toR

/-- **The C7 core's shapes** (for the consumer, QAUDIT-9 §K0): at `rad = r/2`, `gm = 4` the core's
contact ball `s18CBall z (gm·rad)` is the harms input's `s18CBall z (ρc r)`, and its far-gap level
`2·gm·rad` is the harms input's `2ρc r`. -/
theorem o5c7_core_shapes (K : T18C7Consts) (r : ℝ) :
    K.ρc * r = 4 * (r / 2) ∧ 2 * K.ρc * r = 2 * 4 * (r / 2) := by
  rw [K.ρc_eq]
  constructor <;> ring

end PositiveQMetric

end

#print axioms PositiveQMetric.o5c7_lip
#print axioms PositiveQMetric.o5c7_curveLength_le
#print axioms PositiveQMetric.o5c7_wdist_le
#print axioms PositiveQMetric.o5c7_code_spd
#print axioms PositiveQMetric.o5c7_kappa_unit
#print axioms PositiveQMetric.o5c7_rec_le
#print axioms PositiveQMetric.o5c7_firstModulus
#print axioms PositiveQMetric.o5c7_occ_fwd
#print axioms PositiveQMetric.o5c7_occ_bwd
#print axioms PositiveQMetric.o5c7_eligible_of_pieces
#print axioms PositiveQMetric.o5c7_harms_core
#print axioms PositiveQMetric.o5c7_lastVisit_ball_eq
#print axioms PositiveQMetric.o5c7_harms_ball
#print axioms PositiveQMetric.o5c7_F4O5C7_holds
#print axioms PositiveQMetric.o5c7_F4O5C7_ctr
#print axioms PositiveQMetric.o5c7_core_shapes
