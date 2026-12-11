import PositiveQMetric.S18.O1CertSSplit2
import PositiveQMetric.S17.ProfileStability

/-!
# O1-Geo, round 3: robustness under κ-close templates (strict reserves absorb the modification)

(A1♯) (`O1BuildProbInput`, `S18/O1CertSSplit2.lean`) asks, in probability, for a `Λ`-bounded template every
κ-close admissible modification `τ'` of which is certified. This file proves the "every `τ'`" part
**deterministically**: one certificate for `τ` with strict reserves, at margin `2κ`, gives a certificate for every
κ-close admissible `τ'`. This is Lemma 13.26's perturbation (4001–4005, "using only part of the strict reserves",
4157–4158).

The proof goes in two steps.
* **Enlarge** (`o1robustEnlarge`, `o1robust_valid_enlarge`). Same geometry, charts and routes, with:
  * larger `W`, `U`, `Ui` and buffers, and a smaller threshold `b`;
  * a larger restoration budget;
  * the collector set to `univ`;
  * the carrier `Z` replaced by its cubical `rκ`-thickening (compact, `o1robust_isCompact_thicken`);
  * the weight constant `ξ` renamed to the placement's `ξ`.
* **Perturb.** S17's `WallCertificate.perturb` / `valid_perturb` (SV-17.19) changes the profile to `f'`, with the
  weight constants rescaled by `e^{±2ξκ}`.

The eligible set only shrinks under closeness (`o1robust_eligible_mono`: smaller collar `K`, smaller ends, same code
class).

Main results:
* `o1robust_certAt` — the robustness lemma at a placed label.
* `O1BuildSlackInput` — (A1♯) with "every κ-close `τ'` is certified" replaced by "one certificate for `τ` with the
  slack `O1RobustSlack` at `2κ`, the carrier margin `rκ`, and continuity of the recentred `D`'s coordinate map".
* `o1robust_holds : O1BuildSlackInput … → O1BuildProbInput …`, and `o1robust_holds_all`.
* `o1robust_tube_wall_gap` — the obstruction to deterministic explicit-event forms. A valid certificate whose profile
  is the placement of a `Λ`-Lipschitz unit profile keeps its upper tube at cubical distance
  `≥ r(log(1/λ₊) + log B₋)/(ξΛ)` from every outer-wall slab point outside the holes. So a deterministic `Λ` forces
  deterministic Euclidean margins in the realized geometry.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Cubical geometry -/

theorem o1robust_cubicalRadius_smul {d : ℕ} (r : ℝ) (v : Space d) :
    cubicalRadius (r • v) = |r| * cubicalRadius v := by
  unfold cubicalRadius
  rw [show (fun i : Fin d => (r • v) i) = r • (fun i : Fin d => v i) from funext fun i => by simp,
    norm_smul, Real.norm_eq_abs]

/-- The cubical `ρ`-thickening of a compact set is compact. -/
theorem o1robust_isCompact_thicken {d : ℕ} {Z : Set (Space d)} (hZ : IsCompact Z) (ρ : ℝ) :
    IsCompact {x | ∃ y ∈ Z, cubicalRadius (x - y) ≤ ρ} := by
  have hK : IsCompact {v : Space d | cubicalRadius v ≤ ρ} := by
    have hc : Continuous fun v : Space d => cubicalRadius v := by
      unfold cubicalRadius
      fun_prop
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt d * ρ, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius v).trans
      (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  have heq : {x | ∃ y ∈ Z, cubicalRadius (x - y) ≤ ρ} =
      (fun q : Space d × Space d => q.1 + q.2) '' (Z ×ˢ {v | cubicalRadius v ≤ ρ}) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(y, x - y), ⟨hy, hxy⟩, by simp⟩
    · rintro ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
      exact ⟨y, hy, by simpa using hv⟩
  rw [heq]
  exact (hZ.prod hK).image continuous_add

/-! ## §2. The certificate predicate with its certificate named -/

/-- `O1RealCertAt`'s body with the certificate `cert` and the contact set `eX` named. -/
def O1RealCertWith {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d)
    (h : Distribution p.d) (cert : S17.WallCertificate (Space p.d))
    (eligibleX : Set (Space p.d × Space p.d)) : Prop :=
  cert.weight = ⇑θ.base.w.toContinuousMap ∧ cert.profile = θ.base.f ∧ cert.W = θ.base.W ∧
    cert.U = θ.base.U ∧ cert.Ui = θ.base.Ui ∧ cert.A = θ.base.A ∧ cert.b = θ.base.b ∧
    cert.c1 = θ.base.c1 ∧ cert.a = θ.base.a ∧ cert.buffers = θ.base.buffers ∧
    ENNReal.ofReal cert.ε₀ = θ.base.rInactive ∧ ENNReal.ofReal cert.rRest = θ.base.rGeneral ∧
    cert.outerWall.constraint ⊆ θ.base.B ∧ (∀ i, closure (cert.leafOuter i) ⊆ θ.base.B) ∧
    (∀ R s, closure (cert.cutOuter R s) ⊆ θ.base.B) ∧ cert.body ⊆ θ.base.B ∧ cert.L ⊆ θ.base.B ∧
    (∀ n i, Disjoint (θ.base.other n i) cert.W) ∧ (∀ n i, Disjoint (θ.base.other n i) cert.U) ∧
    0 ≤ cert.b ∧
    cert.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eligibleX ∧
    Continuous (cert.weight ∘ (D (t18wlRec r z h)).toExtMetric.val) ∧
    ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ → (PQ.1.1 0, PQ.2.1 1) ∈ eligibleX

theorem o1realCertAt_iff {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (h : Distribution p.d) :
    O1RealCertAt D E r z θ h ↔ ∃ cert eX, O1RealCertWith D E r z θ h cert eX := Iff.rfl

/-- **The slack of a certificate at profile error `t`** for the weight exponent `ξ`: S17's perturbed reserves
(`PerturbedReserves`) written with `ξ` in place of the certificate's own exponent. -/
structure O1RobustSlack {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X) (ξ t : ℝ) : Prop where
  wall : 2 * cert.A < cert.Bminus * Real.exp (-ξ * t) * cert.aWall
  cutWall : ∀ R s, 2 * cert.A < cert.Bminus * Real.exp (-ξ * t) * cert.cutWallLow R s
  insertion : (2 * (cert.η₀ * Real.exp (ξ * t)) +
      cert.lamPlus * Real.exp (ξ * t) * cert.LT) / cert.cstar < cert.a / 2
  shortcut : ∀ R, 2 * (cert.Bplus * Real.exp (ξ * t)) * cert.δ +
      cert.lamPlus * Real.exp (ξ * t) * (cert.markUpper R + 2 * cert.ηcut) <
      cert.cprime * (cert.lamMinus * Real.exp (-ξ * t)) * cert.cutLow R
  threshold : ∀ R, cert.b < cert.lamMinus * Real.exp (-ξ * t) * cert.cutLow R
  cutoff : cert.C * cert.A / (cert.lamMinus * Real.exp (-ξ * t)) ≤ cert.T

/-! ## §3. Enlarging a certificate -/

section Enlarge

variable {X : Type*} [MetricSpace X]

/-- **The enlarged certificate**: the same geometry, charts and routes, the collector `univ`, a larger compact
carrier `Z'` still inside `Lin ∪ ⋃ holes`, larger `W`, `U`, `Ui`, buffers and restoration budget, a smaller
threshold, and the weight exponent renamed (`ξ'`, with the same weight). -/
def o1robustEnlarge (cert : S17.WallCertificate X) (ξ' : ℝ)
    (hξ' : ∀ x, Real.exp (-ξ' * cert.profile x) = Real.exp (-cert.ξ * cert.profile x))
    (Z' W' U' Ui' : Set X) (buf' : ℕ → Set X) (b' rRest' : ℝ) (hZc : IsCompact Z')
    (hZZ : cert.Z ⊆ Z') (hZsub : Z' ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i) (hW : cert.W ⊆ W')
    (hU : cert.U ⊆ U') (hbuf : ∀ k, cert.buffers k ⊆ buf' k) (hb : b' ≤ cert.b)
    (hr : cert.rRest ≤ rRest') : S17.WallCertificate X :=
  { cert with
    ξ := ξ'
    collector := univ
    Z := Z'
    W := W'
    U := U'
    Ui := Ui'
    buffers := buf'
    b := b'
    rRest := rRest'
    reserve_threshold := fun R => lt_of_le_of_lt hb (cert.reserve_threshold R)
    reserve_general := lt_of_lt_of_le cert.reserve_general hr
    weight_lower := fun x => by rw [hξ' x]; exact cert.weight_lower x
    weight_upper := fun x => by rw [hξ' x]; exact cert.weight_upper x
    weight_tube := fun x hx => by rw [hξ' x]; exact cert.weight_tube x hx
    profile_support := fun x hx => absurd (mem_univ x) hx
    carrier_compact := hZc
    carrier_pos := fun x hx => hZZ (cert.carrier_pos x hx)
    carrier_sub := hZsub
    wall_weight := fun x hx hh hl hu => by rw [hξ' x]; exact cert.wall_weight x hx hh hl hu
    cutWall_weight := fun R s x hx hh hl hu => by
      rw [hξ' x]; exact cert.cutWall_weight R s x hx hh hl hu
    L_sub_W := cert.L_sub_W.trans hW
    outer_constraint_W := cert.outer_constraint_W.trans hW
    leafOuter_W := fun i => (cert.leafOuter_W i).trans hW
    leafOuter_buffer := fun i => (cert.leafOuter_buffer i).trans (hbuf _)
    leafOuter_gen := fun i => (cert.leafOuter_gen i).trans (hbuf _)
    leafK_buffer := fun i => (cert.leafK_buffer i).trans (hbuf _)
    leafK_gen := fun i => (cert.leafK_gen i).trans (hbuf _)
    body_W := cert.body_W.trans hW
    body_U := cert.body_U.trans hU
    cutOuter_W := fun R s => (cert.cutOuter_W R s).trans hW
    cutKc_U := fun R s => (cert.cutKc_U R s).trans hU }

/-- **Validity survives the enlargement**, for any smaller eligible set. -/
theorem o1robust_valid_enlarge (cert : S17.WallCertificate X) (ξ' : ℝ)
    (hξ' : ∀ x, Real.exp (-ξ' * cert.profile x) = Real.exp (-cert.ξ * cert.profile x))
    (Z' W' U' Ui' : Set X) (buf' : ℕ → Set X) (b' rRest' : ℝ) (hZc : IsCompact Z')
    (hZZ : cert.Z ⊆ Z') (hZsub : Z' ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i) (hW : cert.W ⊆ W')
    (hU : cert.U ⊆ U') (hbuf : ∀ k, cert.buffers k ⊆ buf' k) (hb : b' ≤ cert.b)
    (hr : cert.rRest ≤ rRest') (hUi : cert.Ui ⊆ Ui') {D E : LSCMetric X}
    {eligible eligible' : Set (X × X)} (helig : eligible' ⊆ eligible)
    (hv : cert.Valid D E eligible) :
    (o1robustEnlarge cert ξ' hξ' Z' W' U' Ui' buf' b' rRest' hZc hZZ hZsub hW hU hbuf hb
      hr).Valid D E eligible' := by
  have hwt : (o1robustEnlarge cert ξ' hξ' Z' W' U' Ui' buf' b' rRest' hZc hZZ hZsub hW hU hbuf hb
      hr).weight = cert.weight := funext fun x => hξ' x
  refine ⟨hv.comparable, hv.outerLower, hv.cutWallLower, hv.cutLower, hv.leafChart, hv.cutChart,
    hv.stubRoute, fun i j p q hp hq => ?_, fun R p q hp hq => ?_, fun x y hxy => ?_⟩
  · obtain ⟨γ, hγ, hlen⟩ := hv.networkRoute i j p q hp hq
    exact ⟨γ, fun t => image_mono (hbuf _) (hγ t), hlen⟩
  · obtain ⟨γ, hγ, hlen⟩ := hv.cutMiddleRoute R p q hp hq
    exact ⟨γ, fun t => ⟨(hγ t).1, hU (hγ t).2⟩, hlen⟩
  · obtain ⟨p, q, left, right, tree, hlf, hrf, htree, hlc, hrc, htube, hlU, hrU, htU⟩ :=
      hv.insertionRoute x y (helig hxy)
    refine ⟨p, q, left, right, tree, hlf, hrf, htree, ?_, ?_, htube, fun t => hUi (hlU t),
      fun t => hUi (hrU t), fun t => hUi (htU t)⟩
    · rw [hwt]; exact hlc
    · rw [hwt]; exact hrc

end Enlarge

/-! ## §4. The eligible set shrinks under closeness -/

/-- Smaller collar and ends with the same code class give fewer eligible pairs (a smaller collar has a larger arm
metric, so the speed bound transfers). -/
theorem o1robust_eligible_mono {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    {θ θ' : T18PDc3bArmData p.d} (hEl : θ'.base.El = θ.base.El) (hK : θ'.K ⊆ θ.K)
    (hA0 : θ'.A0 ⊆ θ.A0) (hA1 : θ'.A1 ⊆ θ.A1) :
    t18pdc3bEligible D r z θ' ⊆ t18pdc3bEligible D r z θ := by
  have harm : ∀ (g : Distribution p.d) (c : S17.ArmCode (Space p.d)),
      T18PDc3bArm (t18pdc3bArmMetric D r z θ'.K g) θ'.A0 θ'.A1 c →
      T18PDc3bArm (t18pdc3bArmMetric D r z θ.K g) θ.A0 θ.A1 c := by
    intro g c hc
    refine ⟨hA0 hc.1, hA1 hc.2.1, fun s hs t ht => le_trans ?_ (hc.2.2 s hs t ht)⟩
    exact (D (t18wlRec r z g)).toExtMetric.weightedDistOn_anti (fun _ => (1 : ℝ)) hK _
  rintro ⟨g, PQ⟩ ⟨hEl', hP, hQ⟩
  exact ⟨hEl ▸ hEl', harm g _ hP, harm g _ hQ⟩

/-! ## §5. The robustness lemma at a placed label -/

/-- **Robustness (Lemma 13.26's perturbation at a placed label).** Let `τ`, `τ'` be admissible C7 templates
(`O1CertOKC7rS K₀`) with `τ'` κ-close to `τ` (`O1TplClose K₀ κ τ τ'`). Suppose `cert` certifies the placement of
`τ` at `(z, r)` (`O1RealCertWith`), with:
* the slack `O1RobustSlack cert ξ (2κ)`;
* the cubical `rκ`-thickening of its carrier inside `Lin ∪ ⋃ holes`;
* the recentred `D`'s coordinate map continuous.

Then the placement of `τ'` is certified. -/
theorem o1robust_certAt {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {r : ℝ} (hr : 0 < r) {z : Space p.d} {h : Distribution p.d} {κ : ℝ} (hκ : 0 < κ)
    {τ τ' : T18C7Consts × (T18O1Template p.d × Set (Space p.d))}
    (hτ : O1CertOKC7rS K₀ τ) (hτ' : O1CertOKC7rS K₀ τ') (hcl : O1TplClose K₀ κ τ τ')
    (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d))
    (hcert : O1RealCertWith D E r z (o1certPlaceC7S p.ξ.1 c c₁ τ z r) h cert eX)
    (hslack : O1RobustSlack cert p.ξ.1 (2 * κ))
    (hmargin : {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ r * κ} ⊆
      cert.Lin ∪ ⋃ i, cert.leafHole i)
    (hDval : Continuous (D (t18wlRec r z h)).toExtMetric.val) :
    O1RealCertAt D E r z (o1certPlaceC7S p.ξ.1 c c₁ τ' z r) h := by
  obtain ⟨hw, hf, hW, hU, hUi, hA, hb, hc1, ha, hbuf, hε₀, hrR, hcon, hleaf, hcut, hbody, hL, -, -,
    -, hv, -, helig⟩ := hcert
  obtain ⟨⟨-, -, hρ, hH, hα, hβ, hℓm, hℓp, ha', hA', hrI, -, -⟩, -⟩ := hτ
  obtain ⟨⟨-, hbf', hρ', hH', hα', hβ', hℓm', hℓp', ha'', hA'', hrI', -, -⟩, hok'⟩ := hτ'
  obtain ⟨hb'le, hrGle, hBsub, hWsub, hUsub, hUisub, hbufsub, hother', hKsub, hA0sub, hA1sub, herr,
    -, hpos⟩ := hcl
  have hr0 : r ≠ 0 := hr.ne'
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set ξ := p.ξ.1 with hξdef
  -- the placed profiles
  set f : Space p.d → ℝ := ⇑(t18o1PlaceF τ.2.1 z r) with hfdef
  set g : Space p.d → ℝ := ⇑(t18o1PlaceF τ'.2.1 z r) with hgdef
  have hfx : ∀ x, f x = τ.2.1.f (r⁻¹ • (x - z)) := fun x => rfl
  have hgx : ∀ x, g x = τ'.2.1.f (r⁻¹ • (x - z)) := fun x => rfl
  have hprof : cert.profile = f := hf
  -- the unit `c r` is positive (from the insertion charge)
  have hcr : 0 < c r := by
    have h1 : cert.a = τ.1.a' * c r := ha
    have h2 := cert.a_pos
    have h3 : 0 < τ.1.a' := by rw [ha']; exact K₀.h_thr.1
    rw [h1] at h2
    exact pos_of_mul_pos_right h2 h3.le
  -- the weight exponent
  have hξ' : ∀ x, Real.exp (-ξ * cert.profile x) = Real.exp (-cert.ξ * cert.profile x) := by
    intro x
    have h1 : Real.exp (-cert.ξ * cert.profile x) = Real.exp (-ξ * f x) := congrFun hw x
    rw [hprof] at h1 ⊢
    exact h1.symm
  -- the carrier thickening
  set Z' : Set (Space p.d) := {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ r * κ} with hZ'def
  have hZc : IsCompact Z' := o1robust_isCompact_thicken cert.carrier_compact _
  have hZZ : cert.Z ⊆ Z' := fun x hx =>
    ⟨x, hx, by rw [sub_self]; simpa [cubicalRadius] using mul_nonneg hr.le hκ.le⟩
  -- the new numbers
  set b' : ℝ := τ'.1.b' * c r with hb'def
  set rR' : ℝ := τ'.1.rG * c r with hrR'def
  have hbb : b' ≤ cert.b := by
    rw [hb]; exact mul_le_mul_of_nonneg_right hb'le hcr.le
  have hrr : cert.rRest ≤ rR' := by
    have hpos' : 0 ≤ cert.rRest :=
      le_trans (add_nonneg (mul_nonneg zero_le_two cert.δ_nonneg) cert.LT_nonneg)
        cert.reserve_general.le
    have h1 : cert.rRest = τ.1.rG * c r := by
      have := hrR
      change ENNReal.ofReal cert.rRest = ENNReal.ofReal (τ.1.rG * c r) at this
      exact (ENNReal.ofReal_eq_ofReal_iff hpos' (mul_nonneg τ.1.h_thr.2.2.2.2.le hcr.le)).mp this
    rw [h1]; exact mul_le_mul_of_nonneg_right hrGle hcr.le
  -- the placed regions
  set W' := t18o1Pt z r '' τ'.2.1.W
  set U' := t18o1Pt z r '' τ'.2.1.U
  set Ui' := t18o1Pt z r '' τ'.2.1.Ui
  set buf' : ℕ → Set (Space p.d) := fun k => t18o1Pt z r '' τ'.2.1.buffers k
  have hWW : cert.W ⊆ W' := by rw [hW]; exact image_mono hWsub
  have hUU : cert.U ⊆ U' := by rw [hU]; exact image_mono hUsub
  have hUiUi : cert.Ui ⊆ Ui' := by rw [hUi]; exact image_mono hUisub
  have hbufbuf : ∀ k, cert.buffers k ⊆ buf' k := fun k => by
    rw [hbuf]; exact image_mono (hbufsub k)
  -- the enlarged certificate
  set c1 := o1robustEnlarge cert ξ hξ' Z' W' U' Ui' buf' b' rR' hZc hZZ hmargin hWW hUU hbufbuf hbb
    hrr with hc1def
  -- the perturbation data
  have herr' : UniformProfileError c1.profile g (2 * κ) := by
    intro x
    change |g x - cert.profile x| < 2 * κ
    rw [hprof, hgx, hfx]
    exact lt_of_le_of_lt (herr _) (by linarith)
  have hgc : Continuous g := (t18o1PlaceF τ'.2.1 z r).continuous
  have hgsupp : ∀ x, x ∉ c1.collector → g x = 0 := fun x hx => absurd (mem_univ x) hx
  have hgpos : ∀ x, 0 < g x → x ∈ c1.Z := by
    intro x hx
    rw [hgx] at hx
    obtain ⟨y, hy, hfy⟩ := hpos _ hx
    refine ⟨z + r • y, cert.carrier_pos _ ?_, ?_⟩
    · rw [hprof, hfx]
      simpa [hr0] using hfy
    · have : x - (z + r • y) = r • (r⁻¹ • (x - z) - y) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0, one_smul]; abel
      rw [this, o1robust_cubicalRadius_smul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hy hr.le
  have hres : c1.PerturbedReserves (2 * κ) :=
    ⟨hslack.wall, hslack.cutWall, hslack.insertion, hslack.shortcut,
      fun R => lt_of_le_of_lt hbb (hslack.threshold R), hslack.cutoff⟩
  have hξ0 : 0 ≤ c1.ξ := hξ.le
  have h2κ : 0 ≤ 2 * κ := by linarith
  set c2 := c1.perturb g (2 * κ) hξ0 h2κ herr' hgc hgsupp hgpos hres with hc2def
  -- the eligible set shrinks
  have hEl : (o1certPlaceC7S p.ξ.1 c c₁ τ' z r).base.El = (o1certPlaceC7S p.ξ.1 c c₁ τ z r).base.El := by
    change t18CodeClassC7 z r (c r) τ'.1.ρc τ'.1.Hm τ'.1.αm τ'.1.βm τ'.1.ℓm τ'.1.ℓp =
      t18CodeClassC7 z r (c r) τ.1.ρc τ.1.Hm τ.1.αm τ.1.βm τ.1.ℓm τ.1.ℓp
    rw [hρ, hH, hα, hβ, hℓm, hℓp, hρ', hH', hα', hβ', hℓm', hℓp']
  have helig' : t18pdc3bEligible D r z (o1certPlaceC7S p.ξ.1 c c₁ τ' z r) ⊆
      t18pdc3bEligible D r z (o1certPlaceC7S p.ξ.1 c c₁ τ z r) :=
    o1robust_eligible_mono D r z hEl (image_mono hKsub) (image_mono hA0sub) (image_mono hA1sub)
  -- validity
  have hv1 : c1.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eX :=
    o1robust_valid_enlarge cert ξ hξ' Z' W' U' Ui' buf' b' rR' hZc hZZ hmargin hWW hUU hbufbuf hbb
      hrr hUiUi subset_rfl hv
  have hv2 : c2.Valid (D (t18wlRec r z h)) (E (t18wlRec r z h)) eX :=
    c1.valid_perturb g (2 * κ) hξ0 h2κ herr' hgc hgsupp hgpos hres hv1
  -- the disjointness of the other regions (unit coordinates, then placed)
  have hwm : K₀.ρc < K₀.wm := by
    have := K₀.h_wm; have := K₀.ρc_eq; linarith
  have hgeom := hok'.1.1
  have hWo : ∀ n i, Disjoint (τ'.2.1.other n i) τ'.2.1.W := fun n i =>
    Set.disjoint_left.mpr fun w hwo hwW => by
      have h1 : K₀.wm < cubicalRadius w := hother' n i hwo
      have h2 : cubicalRadius w < τ'.1.ρc := hgeom.hWin hwW
      rw [hρ'] at h2
      linarith
  have hUo : ∀ n i, Disjoint (τ'.2.1.other n i) τ'.2.1.U := fun n i =>
    Set.disjoint_left.mpr fun w hwo hwU => by
      have h1 : K₀.wm < cubicalRadius w := hother' n i hwo
      have h2 : w ∈ closure (τ'.2.1.B ∪ τ'.2.1.Bt ∪ τ'.2.1.Ui) :=
        subset_closure (Or.inl (Or.inl (hgeom.hUB hwU)))
      have h3 : cubicalRadius w ≤ τ'.1.b_f := (hgeom.band h2).2
      rw [hbf'] at h3
      linarith [K₀.h_band.2.2.2]
  have hinj : Function.Injective (t18o1Pt z r) := by
    rw [← t18o1Aff_coe z hr0]; exact (t18o1Aff z hr0).injective
  -- the certificate for `τ'`
  refine ⟨c2, eX, funext fun x => rfl, rfl, rfl, rfl, rfl, ?_, rfl, hc1, ?_, rfl, ?_, rfl,
    hcon.trans (image_mono hBsub), fun i => (hleaf i).trans (image_mono hBsub),
    fun R s => (hcut R s).trans (image_mono hBsub), hbody.trans (image_mono hBsub),
    hL.trans (image_mono hBsub), fun n i => (Set.disjoint_image_iff hinj).mpr (hWo n i),
    fun n i => (Set.disjoint_image_iff hinj).mpr (hUo n i), ?_, hv2, ?_,
    fun PQ hPQ => helig PQ (helig' hPQ)⟩
  · change cert.A = τ'.1.A' * c r
    rw [hA]
    change τ.1.A' * c r = τ'.1.A' * c r
    rw [hA', hA'']
  · change cert.a = τ'.1.a' * c r
    rw [ha]
    change τ.1.a' * c r = τ'.1.a' * c r
    rw [ha', ha'']
  · change ENNReal.ofReal cert.ε₀ = ENNReal.ofReal (τ'.1.rI * c r)
    rw [hε₀]
    change ENNReal.ofReal (τ.1.rI * c r) = ENNReal.ofReal (τ'.1.rI * c r)
    rw [hrI, hrI']
  · exact mul_nonneg τ'.1.h_thr.2.1.le hcr.le
  · have hwc : Continuous c2.weight := Real.continuous_exp.comp (continuous_const.mul hgc)
    exact hwc.comp hDval

/-! ## §6. (A1♯) from one certificate with slack per realization -/

/-- **(A1♯) in slack form.** As `O1BuildProbInput`, with the robust clause ("every κ-close admissible modification is
certified") replaced by ONE certificate for the placed `Λ`-bounded template, with:
* the slack `O1RobustSlack` at profile error `2κ`;
* the cubical `rκ`-thickening of its carrier inside `Lin ∪ ⋃ holes` (`r = 64^{j+σ}`);
* a continuous coordinate map for the recentred `D`.

This is what Prop. 13.19 "with strict reserves" (4151–4158) produces at one realization. -/
def O1BuildSlackInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β → ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
          {h | ¬ ∃ (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
              (cert : S17.WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)),
            O1TplBnd K₀ Λ τ ∧
            O1RealCertWith D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
              (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h cert eX ∧
            O1RobustSlack cert p.ξ.1 (2 * κ) ∧
            {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ (64 : ℝ) ^ (j + σ) * κ} ⊆
              cert.Lin ∪ ⋃ i, cert.leafHole i ∧
            Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}) ≤
          ENNReal.ofReal η

/-- (A1♯) in slack form for every input of field 4's O1 gate and every failure probability. -/
def O1BuildSlackInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η → O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀

/-- **Robustness discharged: the slack form gives (A1♯)** (`o1robust_certAt` at every κ-close admissible
modification). -/
theorem o1robust_holds {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (H : O1BuildSlackInput p D E c c₁ ARev pRev b₂ η K₀) :
    O1BuildProbInput p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, HC⟩ := H
  refine ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, fun σ hσ β hβ => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, HC2⟩ := HC σ hσ β hβ
  refine ⟨Λ, κ, hΛ, hκ, fun j hj z => le_trans (measure_mono ?_) (HC2 j hj z)⟩
  rintro h ⟨hg, hn⟩
  refine ⟨hg, fun ⟨τ, cert, eX, hτ, hc, hs, hm, hd⟩ => hn ⟨τ, hτ, fun τ' hτ' hcl => ?_⟩⟩
  exact o1robust_certAt (by positivity) hκ hτ.1 hτ' hcl cert eX hc hs hm hd

theorem o1robust_holds_all (p : Parameters) (H : O1BuildSlackInputAll p) : O1BuildProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1robust_holds (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη)

/-- **The field-4 target from the slack form**: `O1CertInputC7rS` for every input of field 4's O1 gate. -/
theorem o1robust_target (p : Parameters) (H : O1BuildSlackInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1split2_target p (o1robust_holds_all p H)

/-! ## §7. Why no deterministic explicit-event form: the tube–wall gap -/

/-- **The tube–wall gap.** A certificate whose profile is the placement at `(z, r)` of a `Λ`-Lipschitz (cubical)
unit profile `f₀`, with weight exponent `ξ > 0`, keeps every point of its upper tube at cubical distance at least
`r·(log(1/λ₊) + log B₋)/(ξΛ)` from every point of the outer-wall slab outside the holes. For a `Λ`-bounded template
(`O1TplBnd`) with deterministic `Λ`, the realized tube and walls must therefore keep a deterministic Euclidean
margin. -/
theorem o1robust_tube_wall_gap {d : ℕ} (cert : S17.WallCertificate (Space d)) {ξ Λ r : ℝ}
    (hξ : 0 < ξ) (hΛ : 0 < Λ) (hr : 0 < r) {z : Space d} {f₀ : Space d → ℝ}
    (hlip : ∀ u w, |f₀ u - f₀ w| ≤ Λ * cubicalRadius (u - w))
    (hprof : ∀ x, cert.profile x = f₀ (r⁻¹ • (x - z)))
    (hweight : ∀ x, Real.exp (-cert.ξ * cert.profile x) = Real.exp (-ξ * cert.profile x))
    {x y : Space d} (hx : x ∈ cert.upperTube) (hy : y ∈ cert.outerWall.constraint)
    (hyh : y ∉ cert.outerWall.holes) (hl : cert.outerWall.low ≤ cert.outerWall.coordinate y)
    (hu : cert.outerWall.coordinate y ≤ cert.outerWall.high) :
    r * (Real.log (1 / cert.lamPlus) + Real.log cert.Bminus) / (ξ * Λ) ≤ cubicalRadius (x - y) := by
  have hlp := cert.lamPlus_pos
  have hBm := cert.Bminus_pos
  -- the tube: `ξ f(x) ≥ log(1/λ₊)`
  have h1 : Real.exp (-ξ * cert.profile x) ≤ cert.lamPlus := by
    rw [← hweight x]; exact cert.weight_tube x hx
  have h1' : -ξ * cert.profile x ≤ Real.log cert.lamPlus := by
    rw [← Real.log_exp (-ξ * cert.profile x)]
    exact Real.log_le_log (Real.exp_pos _) h1
  -- the wall: `ξ f(y) ≤ −log B₋`
  have h2 : cert.Bminus ≤ Real.exp (-ξ * cert.profile y) := by
    rw [← hweight y]; exact cert.wall_weight y hy hyh hl hu
  have h2' : Real.log cert.Bminus ≤ -ξ * cert.profile y := by
    rw [← Real.log_exp (-ξ * cert.profile y)]
    exact Real.log_le_log hBm h2
  have hlog : Real.log (1 / cert.lamPlus) = -Real.log cert.lamPlus := by
    rw [one_div, Real.log_inv]
  -- the Lipschitz bound in placed coordinates
  have h3 : cert.profile x - cert.profile y ≤ Λ * (r⁻¹ * cubicalRadius (x - y)) := by
    rw [hprof, hprof]
    have := hlip (r⁻¹ • (x - z)) (r⁻¹ • (y - z))
    have e : r⁻¹ • (x - z) - r⁻¹ • (y - z) = r⁻¹ • (x - y) := by
      rw [← smul_sub]; congr 1; abel
    rw [e, o1robust_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hr)] at this
    exact le_trans (le_abs_self _) this
  have hcR : 0 ≤ cubicalRadius (x - y) := norm_nonneg _
  rw [div_le_iff₀ (mul_pos hξ hΛ), hlog]
  have h4 : -Real.log cert.lamPlus + Real.log cert.Bminus ≤ ξ * (Λ * (r⁻¹ * cubicalRadius (x - y))) := by
    nlinarith
  have h5 : ξ * (Λ * (r⁻¹ * cubicalRadius (x - y))) * r = cubicalRadius (x - y) * (ξ * Λ) := by
    field_simp
  calc r * (-Real.log cert.lamPlus + Real.log cert.Bminus)
      ≤ r * (ξ * (Λ * (r⁻¹ * cubicalRadius (x - y)))) := mul_le_mul_of_nonneg_left h4 hr.le
    _ = cubicalRadius (x - y) * (ξ * Λ) := by rw [mul_comm, h5]

end PositiveQMetric

#print axioms PositiveQMetric.o1robust_isCompact_thicken
#print axioms PositiveQMetric.o1robust_valid_enlarge
#print axioms PositiveQMetric.o1robust_eligible_mono
#print axioms PositiveQMetric.o1robust_certAt
#print axioms PositiveQMetric.o1robust_holds
#print axioms PositiveQMetric.o1robust_holds_all
#print axioms PositiveQMetric.o1robust_target
#print axioms PositiveQMetric.o1robust_tube_wall_gap
