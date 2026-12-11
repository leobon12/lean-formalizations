import PositiveQMetric.S18.T18O3F4
import PositiveQMetric.S18.O1BoxDefs
import PositiveQMetric.S18.C7Rev

/-!
# O3C7: field 4's obligation O3 for the C7 working predicate — locality of `t18WorkC7`

QAUDIT-9 §K5 item 2 / §K′3 item 3 asks for

`T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
  (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j)`

under the adopted contract `∀ z J k, T18C7CtrR …` (`S18/O1BoxDefs.lean:487`).

**PROVED** (`o3c7_WorkC7_locality`, `o3c7_WorkC7_locality_canonical`, the packaged obligation
`T18F4O3C7` with `o3c7_holds`), by O3-F4's route (`t18o3_WorkR5W_locality`, `S18/T18O3F4.lean`)
at C7's radii. With `r = 64^{j+1}`:

* **domain** `V z j := ann z (a_f r/2) ((√d·b_f + 1) r)` (`o3c7V`); it contains the closed band
  `[a_f r, b_f r]` (hence the collar `[2r, 4r]` of the environment and the event's data), the inner
  charged shell `[r/2, r]` and the outer charged shell `[4r, 8r]` (cubical), because `a_f < 1/2`
  and `8 ≤ b_f` (`o3c7_band_subset_V`, `o3c7_inner_subset_V`, `o3c7_outer_subset_V`); it lies in
  `ann z (a_f/128 · 64^j) (64(√d b_f + 1) · 64^j)` (`o3c7_V_subset_ann`); the recentring sphere is
  `∂B(z, r)` (`o3c7_sphere_subset_ann`). O3-F4's domain `(4√d + 1) r` misses the outer shell
  (Euclidean radius up to `8√d r`), hence the outer constant `64(√d b_f + 1)`.
* **the two crossings** have shell radius `r/2`, resp. `4r`, but unit radius `r`; the
  constant-shift Weyl scaling moves the raw unit to the recentred field at any shell radius
  (`o3c7_cross_iff_rec`), and a middle-shell crossing is a function of the internal metric on any
  set containing its closed shell (`t18o3_mslc_congr`).
* **the environment** `t18ArmEnvC7 = o2c6ArmEnv` reads only `D[collar]` of the recentred field
  (`t18wl_weightedDistOn_eq`); its null-measurability is O3-F4's `t18o3_nullMeasurable_envW` on the
  five reals (`o3c7_nullMeasurable_o2c6Env`: `T18O2C5Consts` cannot carry `ρc = 2`).
* **the event** `t18pdc3bEvent` is O3-F4's (R4-a's congruence on the band).

Only the contract fields `adm`, `armAdm`, `band`, `hK` are used; `hbuff` (strict or `f ≤ 0`) plays
no role, so the result holds verbatim for `T18C7Ctr` too (`o3c7_WorkC7_locality_strict`). It does
not depend on W-fb or O11C7. Probes: `o3c7_contract_satisfiable` (the contract hypothesis is
inhabited at every label, from `c7r_ctr_witness`), `o3c7_b_gt_a` and `o3c7_a_lt_one_lt_b` (the
annulus has the shapes `0 < a < b` and `0 < a < 1 < b` that Lemma 2.9's consumers
`t18pdb_denseWorking_of_locality` and O4's statement `T18F4O4` need), and
`o3c7_denseWorking` (O3C7 plugged into `t18pdb_denseWorking_of_locality`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. The C7 domain -/

section Geometry

variable {d : ℕ}

/-- **The C7 locality domain** at the label `(z, r)`: `ann z (a_f r/2) ((√d·b_f + 1) r)`. -/
def o3c7V (K : T18C7Consts) (z : Space d) (r : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨ann z (K.a_f * r / 2) ((Real.sqrt d * K.b_f + 1) * r), isOpen_ann z _ _⟩

theorem o3c7_bf_pos (K : T18C7Consts) : 0 < K.b_f := by
  have := K.h_band.2.2.1; linarith

/-- A closed cubical annulus `[α, β]` with `a_f r/2 < α` and `β ≤ b_f r` lies in the domain. -/
theorem o3c7_cubAnn_subset_V (K : T18C7Consts) (z : Space d) {r α β : ℝ} (hr : 0 < r)
    (hα : K.a_f * r / 2 < α) (hβ : β ≤ K.b_f * r) :
    t18o3_cubAnn z α β ⊆ (o3c7V K z r : Set (Space d)) := by
  refine t18o3_cubAnn_subset_ann z hα ?_
  have hs := Real.sqrt_nonneg (d : ℝ)
  have h1 : Real.sqrt d * β ≤ Real.sqrt d * (K.b_f * r) := mul_le_mul_of_nonneg_left hβ hs
  nlinarith

/-- The closed band `[a_f r, b_f r]` lies in the domain. -/
theorem o3c7_band_subset_V (K : T18C7Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    t18o3_cubAnn z (K.a_f * r) (K.b_f * r) ⊆ (o3c7V K z r : Set (Space d)) := by
  refine o3c7_cubAnn_subset_V K z hr ?_ le_rfl
  have := K.h_af
  nlinarith

/-- The inner charged shell `[r/2, r]` (the crossing at shell radius `r/2`) lies in the domain. -/
theorem o3c7_inner_subset_V (K : T18C7Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    e24MiddleShell z (r / 2) ⊆ (o3c7V K z r : Set (Space d)) := by
  have h := o3c7_cubAnn_subset_V K z (α := r / 2) (β := 2 * (r / 2)) hr ?_ ?_
  · exact h
  · have := K.h_band.1; nlinarith
  · have := K.h_band.2.2.1; nlinarith

/-- The outer charged shell `[4r, 8r]` (the crossing at shell radius `4r`) lies in the domain. -/
theorem o3c7_outer_subset_V (K : T18C7Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    e24MiddleShell z (4 * r) ⊆ (o3c7V K z r : Set (Space d)) := by
  have h := o3c7_cubAnn_subset_V K z (α := 4 * r) (β := 2 * (4 * r)) hr ?_ ?_
  · exact h
  · have := K.h_band.1; have := K.h_af; nlinarith
  · have := K.h_band.2.2.1; nlinarith

/-- The environment's collar `t18o2Col ρc z r = [2r, 4r]` lies in the band (`a_f < 1/2`,
`8 ≤ b_f`). -/
theorem o3c7_collar_subset_band (K : T18C7Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    t18o2Col K.ρc z r ⊆ t18o3_cubAnn z (K.a_f * r) (K.b_f * r) := by
  intro x hx
  have hρ := K.ρc_eq
  have h1 := K.h_band.1
  have h2 := K.h_band.2.2.1
  obtain ⟨hx1, hx2⟩ := hx
  rw [hρ] at hx1 hx2
  exact ⟨by nlinarith, by nlinarith⟩

theorem o3c7_pow_succ (j : ℤ) : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
  rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring

/-- The domain lies in the annulus `ann z (a_f/128 · 64^j) (64(√d b_f + 1) · 64^j)`. -/
theorem o3c7_V_subset_ann (K : T18C7Consts) (z : Space d) (j : ℤ) :
    (o3c7V K z ((64 : ℝ) ^ (j + 1)) : Set (Space d)) ⊆
      ann z (K.a_f / 128 * (64 : ℝ) ^ j) (64 * (Real.sqrt d * K.b_f + 1) * (64 : ℝ) ^ j) := by
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have := K.h_af
  refine t18o3_ann_mono z ?_ ?_
  · rw [o3c7_pow_succ j]; nlinarith [mul_pos this hp]
  · exact le_of_eq (by rw [o3c7_pow_succ j]; ring)

/-- The recentring sphere `∂B(z, 64^{j+1})` lies in the same annulus (`d ≥ 1`). -/
theorem o3c7_sphere_subset_ann (K : T18C7Consts) (z : Space d) (j : ℤ) (hd : 0 < d) :
    Metric.sphere z ((64 : ℝ) ^ (j + 1)) ⊆
      ann z (K.a_f / 128 * (64 : ℝ) ^ j) (64 * (Real.sqrt d * K.b_f + 1) * (64 : ℝ) ^ j) := by
  intro x hx
  simp only [Metric.mem_sphere, dist_eq_norm] at hx
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hb := o3c7_bf_pos K
  have h1 := K.h_band.1
  refine ⟨?_, ?_⟩
  · rw [hx, o3c7_pow_succ j]; nlinarith
  · rw [hx, o3c7_pow_succ j]; nlinarith [mul_pos (mul_pos hs hb) hp]

/-- **Probe: the annulus is non-degenerate**, `a < b` (Lemma 2.9's consumer
`t18pdb_denseWorking_of_locality` needs `0 < a < b`). -/
theorem o3c7_b_gt_a (K : T18C7Consts) (d : ℕ) :
    0 < K.a_f / 128 ∧ K.a_f / 128 < 64 * (Real.sqrt d * K.b_f + 1) := by
  have := K.h_af
  have h1 := K.h_band.1
  have hs := Real.sqrt_nonneg (d : ℝ)
  have hb := o3c7_bf_pos K
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hs hb.le]

/-- **Probe: O4's shape** `0 < a < 1 < b` (the binders of `T18F4O4`, `S18/T18F4Obligations.lean:327`). -/
theorem o3c7_a_lt_one_lt_b (K : T18C7Consts) (d : ℕ) :
    0 < K.a_f / 128 ∧ K.a_f / 128 < 1 ∧ 1 < 64 * (Real.sqrt d * K.b_f + 1) := by
  have := K.h_af
  have h1 := K.h_band.1
  have hs := Real.sqrt_nonneg (d : ℝ)
  have hb := o3c7_bf_pos K
  refine ⟨by positivity, by linarith, ?_⟩
  nlinarith [mul_nonneg hs hb.le]

end Geometry

/-! ## §2. The crossings at shell radius `≠` unit radius -/

/-- **A crossing in the raw unit at radius `r`, at any shell radius `ρ`, is the crossing of the
field recentred on `∂B(z, r)` in the deterministic unit `c r`** (constant-shift Weyl scaling; the
shell radius plays no role — `e24_crossingEvent_iff_recentered` is the case `ρ = r`). -/
theorem o3c7_cross_iff_rec (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (z : Space p.d)
    (ρ r m : ℝ) (h : Distribution p.d)
    (hAs : ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) :
    MiddleShellLowerCrossing (D h).toExtMetric z ρ (m * i11RawUnit p c r z h) ↔
      MiddleShellLowerCrossing (D (t18wlRec r z h)).toExtMetric z ρ (m * c r) := by
  set κ := sphereAvg h r z with hκ
  set l := Real.exp (p.ξ.1 * κ) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hinv : l⁻¹ = Real.exp (p.ξ.1 * -κ) := by rw [hl, ← Real.exp_neg]; ring_nf
  have hAh : ∀ x y, (D h).toExtMetric (x, y) =
      ENNReal.ofReal l * (D (t18wlRec r z h)).toExtMetric (x, y) := by
    intro x y
    have := congrArg (fun e : ExtMetric (Space p.d) => e (x, y)) (hAs (-κ))
    simp only [ExtMetric.scale_apply] at this
    change (D (t18wlRec r z h)).toExtMetric (x, y) =
      ENNReal.ofReal (Real.exp (p.ξ.1 * -κ)) * (D h).toExtMetric (x, y) at this
    rw [this, ← hinv, ← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne',
      ENNReal.ofReal_one, one_mul]
  have hunit : i11RawUnit p c r z h = l * c r := by simp only [i11RawUnit, hl, hκ]; ring
  have hl0' : ENNReal.ofReal l ≠ 0 := by simpa using hl0
  unfold MiddleShellLowerCrossing
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [hAh, hunit, show m * (l * c r) = l * (m * c r) by ring, ENNReal.ofReal_mul hl0.le]
  exact ENNReal.mul_le_mul_iff_right hl0' ENNReal.ofReal_ne_top

section Meas

variable (p : Parameters)

attribute [local instance] epigraphBorel in
/-- **The crossing clause at shell radius `ρ` and unit radius `r` is a Borel event** (as
`e24_crossingEvent_measurable`, the two radii apart). -/
theorem o3c7_measurableSet_cross {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ) (z : Space p.d)
    (ρ r m : ℝ) :
    MeasurableSet {h : Distribution p.d |
      MiddleShellLowerCrossing (D h).toExtMetric z ρ (m * i11RawUnit p c r z h)} := by
  set T := {k : Space p.d × Space p.d |
    cubicalRadius (k.1 - z) = ρ ∧ cubicalRadius (k.2 - z) = 2 * ρ} with hT
  have hTc : IsCompact T := e24_isCompact_boundaryPairs z ρ
  have hs : Measurable (fun h : Distribution p.d => i11RawUnit p c r z h) :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left r z)))
  have heq : {h : Distribution p.d |
      MiddleShellLowerCrossing (D h).toExtMetric z ρ (m * i11RawUnit p c r z h)}ᶜ = ⋃ q : ℚ,
      ((fun h => epi (D h)) ⁻¹' (Appendix.EpigraphFun.miss T (ENNReal.ofReal q))ᶜ) ∩
        {h | ENNReal.ofReal q < ENNReal.ofReal (m * i11RawUnit p c r z h)} := by
    ext h
    simp only [MiddleShellLowerCrossing, mem_ofPred_eq, mem_iUnion,
      mem_inter_iff, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, not_forall,
      not_le, not_lt]
    constructor
    · rintro ⟨x, y, hx, hy, hlt⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨q, ⟨(x, y), ⟨hx, hy⟩, hq1.le⟩, hq2⟩
    · rintro ⟨q, ⟨k, ⟨hk1, hk2⟩, hkq⟩, hq⟩
      exact ⟨k.1, k.2, hk1, hk2, lt_of_le_of_lt hkq hq⟩
  have hc : MeasurableSet {h : Distribution p.d |
      MiddleShellLowerCrossing (D h).toExtMetric z ρ (m * i11RawUnit p c r z h)}ᶜ := by
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    exact (hB (Appendix.EpigraphFun.isOpen_miss hTc _).measurableSet).compl.inter
      (measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (measurable_const.mul hs)))
  simpa using hc.compl

/-- **C7's environment (O2C6's five-real `o2c6ArmEnv`) is a null-measurable event** — O3-F4's
`t18o3_nullMeasurable_envW` on the five reals (`T18O2C5Consts` cannot carry `ρc = 2`). -/
theorem o3c7_nullMeasurable_o2c6Env {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ)
    (ρc ℓp Hm αm ℓm : ℝ) (z : Space p.d) (r : ℝ) :
    NullMeasurableSet {h | o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} (i11Law p) := by
  have hcolK : IsCompact (t18o2Col ρc z r) := t18o3_isCompact_cubAnn z (ρc * r) (2 * ρc * r)
  have hP1 : MeasurableSet (t18o2Col ρc z r ×ˢ t18o2Col ρc z r) :=
    hcolK.isClosed.measurableSet.prod hcolK.isClosed.measurableSet
  have hP2 : MeasurableSet {q : Space p.d × Space p.d | cubicalRadius (q.1 - z) = ρc * r ∧
      cubicalRadius (q.2 - z) = 2 * ρc * r} :=
    ((isClosed_eq ((t18o3_continuous_cr z).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((t18o3_continuous_cr z).comp continuous_snd) continuous_const)).measurableSet
  have hg1 : Measurable (fun q : Space p.d × Space p.d =>
      ENNReal.ofReal (ℓp * c r * (‖q.1 - q.2‖ / (Hm * r)) ^ (1 / αm))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((measurable_fst.sub measurable_snd).norm.div_const _).pow_const _))
  have h1 := t18o3_nullMeasurable_csiLower p hB r z hcolK hP1 hg1
  have h2 := t18o3_nullMeasurable_csiLower p hB r z hcolK hP2
    (measurable_const (a := ENNReal.ofReal (ℓm * c r)))
  have heq : {h | o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h} =
      {h | ∀ q ∈ t18o2Col ρc z r ×ˢ t18o2Col ρc z r,
        ENNReal.ofReal (ℓp * c r * (‖q.1 - q.2‖ / (Hm * r)) ^ (1 / αm)) ≤
          (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col ρc z r) q} ∩
      {h | ∀ q ∈ {q : Space p.d × Space p.d | cubicalRadius (q.1 - z) = ρc * r ∧
          cubicalRadius (q.2 - z) = 2 * ρc * r},
        ENNReal.ofReal (ℓm * c r) ≤
          (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col ρc z r) q} := by
    ext h
    simp only [o2c6ArmEnv, mem_ofPred_eq, mem_inter_iff, mem_prod, Prod.forall, and_imp]
    exact and_congr ⟨fun H a b ha hb => H a ha b hb, fun H a ha b hb => H a b ha hb⟩ Iff.rfl
  rw [heq]
  exact h1.inter h2

end Meas

/-! ## §3. The locality theorem -/

/-- **O3C7, PROVED.** For `PreStrong` rules with a.s. bounded metric balls and label data
satisfying the adopted C7 contract `T18C7CtrR` at every label, the C7 working predicate is local
on the label's domain `V z j = ann z (a_f r/2) ((√d b_f + 1) r)`, `r = 64^{j+1}`, recentred on
`∂B(z, r)`, inside `ann z (a·64^j) (b·64^j)` with `a = a_f/128`, `b = 64(√d·b_f + 1)`; one conull
set of good fields for all labels. Route: O3-F4's `t18o3_WorkR5W_locality` at C7's radii (the two
crossings at shell radii `r/2`, `4r` with unit radius `r`, `o3c7_cross_iff_rec`). -/
theorem o3c7_WorkC7_locality (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hDpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hDpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h => GD h ∧ GE h ∧
    (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (D h).toExtMetric.IsLength
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hGD, hGE, hscale, hDpre.length (i11Law p) id hid.isLGFPlusCont]
      with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hLrec : ∀ h, Good h → ∀ r z, (D (t18wlRec r z h)).toExtMetric.IsLength := by
    intro h hg r z
    have e : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hg.2.2.1 (-sphereAvg h r z)
    rw [e]
    exact t18o3_isLength_scale _ _ _ hg.2.2.2
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  refine ⟨fun z j => o3c7V K z ((64 : ℝ) ^ (j + 1)), fun _ j => (64 : ℝ) ^ (j + 1), Good,
    hGood, fun z j => o3c7_V_subset_ann K z j, fun _ j => hpos (j + 1),
    fun z j => o3c7_sphere_subset_ann K z j (by omega), ?_, ?_⟩
  · -- null-measurability
    intro z j
    show NullMeasurableSet {h | t18WorkC7 p D E c aH aO K Θ h z j} (i11Law p)
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hset : {h | t18WorkC7 p D E c aH aO K Θ h z j} =
        (⋃ k, t18pdc3bEvent D E r z (Θ z (j + 1) k) ∩ {h | t18ArmEnvC7 p D c K z r h}) ∩
        ({h | MiddleShellLowerCrossing (D h).toExtMetric z (r / 2) (aH * i11RawUnit p c r z h)} ∩
          {h | MiddleShellLowerCrossing (D h).toExtMetric z (4 * r)
            (aO * i11RawUnit p c r z h)}) := by
      ext h
      simp only [t18WorkC7, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      exact Iff.rfl
    rw [hset]
    refine NullMeasurableSet.inter (NullMeasurableSet.iUnion fun k => ?_)
      ((o3c7_measurableSet_cross p hDpre.borel c z (r / 2) r aH).nullMeasurableSet.inter
        (o3c7_measurableSet_cross p hDpre.borel c z (4 * r) r aO).nullMeasurableSet)
    have hθ := hΘ z (j + 1) k
    refine NullMeasurableSet.inter ?_
      (o3c7_nullMeasurable_o2c6Env p hDpre.borel c K.ρc K.ℓp K.Hm K.αm K.ℓm z r)
    exact t18d1r4_nullMeasurable_event p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) r z (fun h hh => hvD h hh.1 r z) (fun h hh => hvE h hh.2 r z)
      (Θ z (j + 1) k) hθ.adm hθ.armAdm
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    show t18WorkC7 p D E c aH aO K Θ h z j ↔ t18WorkC7 p D E c aH aO K Θ h' z j
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hr0 : 0 < r := hpos (j + 1)
    have hrec' : restrictTo (o3c7V K z r) (t18wlRec r z h) =
        restrictTo (o3c7V K z r) (t18wlRec r z h') := hrec
    have hbandV := o3c7_band_subset_V K z hr0
    have hinV := o3c7_inner_subset_V K z hr0
    have houtV := o3c7_outer_subset_V K z hr0
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU
      ((t18o3_isCompact_cubAnn z (K.a_f * r) (K.b_f * r)).union
        ((t18o3_isCompact_cubAnn z (r / 2) (2 * (r / 2))).union
          (t18o3_isCompact_cubAnn z (4 * r) (2 * (4 * r)))))
      (o3c7V K z r).isOpen (union_subset hbandV (union_subset hinV houtV))
    have hsD := hfD h h' hg.1 hg'.1 _ r z hrec' F hFV
    have hsE := hfE h h' hg.2.1 hg'.2.1 _ r z hrec' F hFV
    have hbandW : t18o3_cubAnn z (K.a_f * r) (K.b_f * r) ⊆ t18wlFU F :=
      fun x hx => hKF (Or.inl hx)
    have hinW : e24MiddleShell z (r / 2) ⊆ t18wlFU F := fun x hx => hKF (Or.inr (Or.inl hx))
    have houtW : e24MiddleShell z (4 * r) ⊆ t18wlFU F := fun x hx => hKF (Or.inr (Or.inr hx))
    have hvh := hvD h hg.1 r z
    have hvh' := hvD h' hg'.1 r z
    have hcross : ∀ ρ m : ℝ, 0 < ρ → e24MiddleShell z ρ ⊆ t18wlFU F →
        (MiddleShellLowerCrossing (D h).toExtMetric z ρ (m * i11RawUnit p c r z h) ↔
          MiddleShellLowerCrossing (D h').toExtMetric z ρ (m * i11RawUnit p c r z h')) := by
      intro ρ m hρ hW
      rw [o3c7_cross_iff_rec p D c z ρ r m h hg.2.2.1, o3c7_cross_iff_rec p D c z ρ r m h' hg'.2.2.1]
      exact t18o3_mslc_congr (hLrec h hg r z) (hLrec h' hg' r z) hvh hvh' z hρ hW hsD _
    have hW : t18ArmEnvC7 p D c K z r h ↔ t18ArmEnvC7 p D c K z r h' := by
      have hcolW : t18o2Col K.ρc z r ⊆ t18wlFU F := fun x hx =>
        hbandW (o3c7_collar_subset_band K z hr0 hx)
      have e : ∀ q, (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1)
            (t18o2Col K.ρc z r) q =
          (D (t18wlRec r z h')).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) q :=
        fun q => t18wl_weightedDistOn_eq hcolW hsD hvh hvh' continuous_const (fun _ => one_pos) q
      unfold t18ArmEnvC7 o2c6ArmEnv
      simp only [e]
    have hk : ∀ k, (h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧ t18ArmEnvC7 p D c K z r h) ↔
        (h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧ t18ArmEnvC7 p D c K z r h') := by
      intro k
      have hθ := hΘ z (j + 1) k
      have hsub : (Θ z (j + 1) k).base.B ∪ (Θ z (j + 1) k).base.Bt ∪ (Θ z (j + 1) k).base.Ui ⊆
          t18wlFU F := fun x hx => hbandW (hθ.band (subset_closure hx))
      have hKW : (Θ z (j + 1) k).K ⊆ t18wlFU F := fun x hx => hsub (Or.inl (Or.inl (hθ.hK hx)))
      have hev : h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ↔
          h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) :=
        t18wl_localWorkingEvent_congr (fun g => D (t18wlRec r z g)) (fun g => E (t18wlRec r z g))
          (Θ z (j + 1) k).base.w.continuous (Θ z (j + 1) k).base.w.pos (Θ z (j + 1) k).base.f
          (fun x hx => hsub (Or.inl (Or.inl hx)))
          (fun x hx => hsub (Or.inl (Or.inl (hθ.adm.hUB hx))))
          (fun x hx => hsub (Or.inl (Or.inr hx)))
          (fun x hx => hsub (Or.inr hx)) _ _ _ _ (Θ z (j + 1) k).base.buffers
          (fun k' x hx => hsub (Or.inl (Or.inl (hθ.adm.hbufB k' hx)))) _ _ _ _ hsD hsE
          hvh hvh' (hvE h hg.2.1 r z) (hvE h' hg'.2.1 r z)
          (fun q => t18pdc3bR4_eligible_congr D r z (Θ z (j + 1) k) hKW hsD hvh hvh' q)
      exact and_congr hev hW
    exact and_congr (exists_congr hk)
      (and_congr (hcross _ _ (by positivity) hinW) (hcross _ _ (by positivity) houtW))

/-- **O3C7 for canonical rules** (bounded balls from `0 < Q`, as
`t18o3_WorkR5W_locality_canonical`). -/
theorem o3c7_WorkC7_locality_canonical (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j) := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact o3c7_WorkC7_locality p hDpre hEpre (I13CanonicalBoundedBallsInput_holdsA H D hD)
    (I13CanonicalBoundedBallsInput_holdsA H E hE) c aH aO K Θ hΘ

/-- The same under the strict contract `T18C7Ctr` (§K5's original text), via `T18C7Ctr.toR`. -/
theorem o3c7_WorkC7_locality_strict (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j) :=
  o3c7_WorkC7_locality_canonical p hQ hD hDpre hE hEpre c aH aO K Θ fun z J k => (hΘ z J k).toR

/-! ## §4. The obligation as one `Prop` (for field 4's recount) -/

/-- **Field 4's obligation O3C7** (QAUDIT-9 §K5 item 2 / §K′3 item 3), in the binder layout of
O3-F4's `T18O3Target`, with the adopted contract `T18C7CtrR`. -/
def T18F4O3C7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
      (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
        (Θ z J k).base.U (Θ z J k).base.c1) →
      T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
        (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j)

/-- **O3C7 holds** (no hypothesis). -/
theorem o3c7_holds (p : Parameters) : T18F4O3C7 p :=
  fun hQ _ _ hD hDpre hE hEpre c aH aO K Θ hΘ =>
    o3c7_WorkC7_locality_canonical p hQ hD hDpre hE hEpre c aH aO K Θ hΘ

/-! ## §5. Probes -/

/-- **Probe (non-vacuity of the contract hypothesis)**: for every C7 record, profile and `c₁`,
some label-data family satisfies `T18C7CtrR` (and `T18C7Ctr`) at every label, with a genuine
discount (`c7r_ctr_witness`). So `o3c7_WorkC7_locality`'s hypothesis `hΘ` is inhabited. -/
theorem o3c7_contract_satisfiable (p : Parameters) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts) :
    ∃ Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d,
      (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
        (Θ z J k).base.U (Θ z J k).base.c1) ∧
      ∀ z J k, ∃ w, 0 < (Θ z J k).base.f w := by
  have hw : ∀ (z : Space p.d) (J : ℤ), ∃ θ : T18PDc3bArmData p.d,
      T18C7CtrR p.ξ.1 c K θ z ((64 : ℝ) ^ J) θ.base.f θ.base.U c₁ ∧ ∃ w, 0 < θ.base.f w := by
    intro z J
    obtain ⟨θ, -, hR, hf⟩ :=
      c7r_ctr_witness p p.ξ.1 c c₁ K z (zpow_pos (by norm_num : (0 : ℝ) < 64) J)
    exact ⟨θ, hR, hf⟩
  choose Θ hΘ hf using hw
  refine ⟨fun z J _ => Θ z J, fun z J _ => ?_, fun z J _ => hf z J⟩
  have h := hΘ z J
  have hc1 : (Θ z J).base.c1 = c₁ := h.hc1
  rw [hc1]
  exact h

/-- **Probe (the consumer accepts it)**: O3C7 feeds Lemma 2.9's dense working-label concentration
(`t18pdb_denseWorking_of_locality`, the engine of O4) at `a = a_f/128`, `b = 64(√d b_f + 1)`, with
`q₀` depending only on `d`, `a_f`, `b_f`. -/
theorem o3c7_denseWorking (p : Parameters) (hQ : 0 < Q p) (K₀ : T18C7Consts) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts), K.a_f = K₀.a_f →
        K.b_f = K₀.b_f → ∀ Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d,
        (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        S18DenseWorkingLabelConcentrationInput (i11Law p)
          (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j)
          (t18pdbGoodLevels p q₀ (fun h z j => t18WorkC7 p D E c aH aO K Θ h z j)) := by
  obtain ⟨ha, hab⟩ := o3c7_b_gt_a K₀ p.d
  obtain ⟨q₀, hq₀, H⟩ := t18pdb_denseWorking_of_locality p ha hab
  refine ⟨q₀, hq₀, fun hD hDpre hE hEpre c aH aO K haf hbf Θ hΘ => H _ ?_⟩
  have := o3c7_WorkC7_locality_canonical p hQ hD hDpre hE hEpre c aH aO K Θ hΘ
  rw [haf, hbf] at this
  exact this

end PositiveQMetric

end

#print axioms PositiveQMetric.o3c7_band_subset_V
#print axioms PositiveQMetric.o3c7_inner_subset_V
#print axioms PositiveQMetric.o3c7_outer_subset_V
#print axioms PositiveQMetric.o3c7_collar_subset_band
#print axioms PositiveQMetric.o3c7_V_subset_ann
#print axioms PositiveQMetric.o3c7_sphere_subset_ann
#print axioms PositiveQMetric.o3c7_b_gt_a
#print axioms PositiveQMetric.o3c7_a_lt_one_lt_b
#print axioms PositiveQMetric.o3c7_cross_iff_rec
#print axioms PositiveQMetric.o3c7_measurableSet_cross
#print axioms PositiveQMetric.o3c7_nullMeasurable_o2c6Env
#print axioms PositiveQMetric.o3c7_WorkC7_locality
#print axioms PositiveQMetric.o3c7_WorkC7_locality_canonical
#print axioms PositiveQMetric.o3c7_WorkC7_locality_strict
#print axioms PositiveQMetric.o3c7_holds
#print axioms PositiveQMetric.o3c7_contract_satisfiable
#print axioms PositiveQMetric.o3c7_denseWorking
