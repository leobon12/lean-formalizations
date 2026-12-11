import PositiveQMetric.S18.T18D1R4Restore

/-!
# O1-L1328, part 1: the C5 contract (local copy) and placed unit templates

Obligation O1 of QAUDIT-9 §I10 is Lemma 13.28 in the existential form of §I4. Its statement needs the
strengthened label-data contract `T18C5Ctr` of §I2. This file writes §I2's text under the prefix
`t18o1` (`T18O1C5Consts`, `t18o1Rescale`, `t18o1CodeClassR`, `T18O1C5Ctr`), as the packet asks,
together with the three addenda R8-F4Final has put into its `T18C5Ctr` since (D4-LedgerC4: `b_f < 1/2`,
`hWB`, `hother`, `hbuff`) — a stronger contract than §I2's, so every conclusion here implies §I2's
form; `S18/T18O1Bridge.lean` identifies the copies with R8-F4Final's `T18C5Ctr`
(`S18/T18WorkR5.lean`).

It then carries out §I2's "design of the witness": a **unit template** (`T18O1Template`, regions
around the centre `0` at radius `1`, a continuous profile, an arm class) satisfying a unit contract
(`T18O1TemplateOK`) is **placed** at a label `(z, r)` (`t18o1Place`): regions dilated by `r` and
translated to `z`, profile `f(r⁻¹(· − z))`, weight `e^{−ξ f}`, thresholds `const × c r`, eligible set
the (13.16) class in the label's unit. Proved here:

* `t18o1_place_ctr`: the placed datum satisfies the C5 contract at `(z, r)` for every `r > 0`
  (every clause is dilation-covariant; `hEl` and the thresholds by definition);
* `t18o1_place_supp`: its profile is supported in the Euclidean ball `B(z, r)`;
* `t18o1_isClosed_codeClassR`: the (13.16) class in the label's unit is closed (hence Borel);
* `t18o1_templateOK_inhabited`: the unit contract is inhabited for every choice of constants.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §I2 verbatim (local copies) -/

/-- **Field 4's label constants** (QAUDIT-9 §I2; local copy of `T18C5Consts`, with R8-F4Final's
addendum `b_f < 1/2`). -/
structure T18O1C5Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  -- R8-F4Final's addendum (D4-LedgerC4 finding 4): `b_f < 1/2` (§I2 had `b_f < 1`)
  h_band : a_f < ρc ∧ 2 * ρc < b_f ∧ b_f < 1 / 2
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : 2 * Λ' ≤ A'
  h_wm : 2 ≤ wm

/-- **Rescaling of a code to the label's unit template** (§I2, verbatim; local copy of
`t18Rescale`). -/
def t18o1Rescale {d : ℕ} (z : Space d) (r u : ℝ) (code : S17.ArmCode (Space d)) :
    S17.ArmCode (Space d) :=
  (⟨fun t => r⁻¹ • (code.1 t - z), by fun_prop⟩, code.2 / u)

/-- **(13.16) in the label's unit** (§I2, verbatim; local copy of `t18CodeClassR`). -/
def t18o1CodeClassR {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulus H α β (t18o1Rescale z r u PQ.1) ∧
        T18PDc3bModulus H α β (t18o1Rescale z r u (t18pdc3bRev PQ.2)) ∧
        PQ.1.2 / u ∈ Icc ℓm ℓp ∧ PQ.2.2 / u ∈ Icc ℓm ℓp ∧
        range PQ.1.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)} ∧
        range PQ.2.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}}

/-- **The C5 contract** on one label datum at `(z, r)` (QAUDIT-9 §I2 verbatim, plus R8-F4Final's three
addenda `hWB`, `hother`, `hbuff` from D4-LedgerC4; local copy of `T18C5Ctr`). -/
structure T18O1C5Ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : T18O1C5Consts) (θ : T18PDc3bArmData d)
    (z : Space d) (r : ℝ) (fL : Space d → ℝ) (UL : Set (Space d)) (c₁ : ℝ) : Prop where
  adm : θ.base.Admissible
  armAdm : T18D1R4ArmAdm θ
  band : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆
    {w | K.a_f * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ K.b_f * r}
  hf : θ.base.f = fL
  hU : θ.base.U = UL
  hc1 : θ.base.c1 = c₁
  hw : ∀ w, θ.base.w.toContinuousMap w = Real.exp (-ξ * fL w)
  hsupp : tsupport fL ⊆ θ.base.W ∩ θ.base.U
  hK : θ.K ⊆ θ.base.B
  hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0
  hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1
  hcollar : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K
  hdisj : Disjoint θ.A0 θ.A1
  hEl : θ.base.El = t18o1CodeClassR z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
  ha : θ.base.a = K.a' * c r
  hb : θ.base.b = K.b' * c r
  hA : θ.base.A = K.A' * c r
  hrI : θ.base.rInactive = ENNReal.ofReal (K.rI * c r)
  hrG : θ.base.rGeneral = ENNReal.ofReal (K.rG * c r)
  -- R8-F4Final's addenda (D4-LedgerC4 finding 5 and details): the working region inside the data
  -- buffer, the other working regions containing the exterior of the `wm`-ball, the profile
  -- nonpositive on the restoration buffers
  hWB : θ.base.W ⊆ θ.base.B
  hother : ∀ (n : ℕ) (j : Fin n), {w | K.wm * r < cubicalRadius (w - z)} ⊆ θ.base.other n j
  hbuff : ∀ k, ∀ w ∈ θ.base.buffers k, fL w ≤ 0

/-! ## The (13.16) class in the label's unit is closed -/

theorem t18o1_continuous_rescale {d : ℕ} (z : Space d) (r u : ℝ) :
    Continuous (t18o1Rescale z r u) := by
  have hg : Continuous (fun w : Space d => r⁻¹ • (w - z)) := by fun_prop
  have h1 : Continuous (fun γ : C(unitInterval, Space d) =>
      (⟨fun w => r⁻¹ • (w - z), hg⟩ : C(Space d, Space d)).comp γ) :=
    ContinuousMap.continuous_postcomp _
  exact (h1.comp continuous_fst).prodMk (continuous_snd.div_const u)

/-- **The (13.16) class in the label's unit is closed** (`0 < β`): moduli of the rescaled codes
(continuous rescaling, `t18d1r4r_isClosed_modulus`), rescaled clocks in a closed interval, ranges in
a closed exterior. -/
theorem t18o1_isClosed_codeClassR {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) (hβ : 0 < β) :
    IsClosed (t18o1CodeClassR z r u ρc H α β ℓm ℓp) := by
  have hm := t18d1r4r_isClosed_modulus (d := d) H α β hβ
  have hF : IsClosed {w : Space d | ρc * r ≤ cubicalRadius (w - z)} :=
    isClosed_le continuous_const (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
  have hr := t18d1r4r_isClosed_range_subset hF
  have hres := t18o1_continuous_rescale z r u
  exact (hm.preimage (hres.comp continuous_fst)).inter
    ((hm.preimage (hres.comp (t18d1r4r_continuous_rev.comp continuous_snd))).inter
      ((isClosed_Icc.preimage ((continuous_snd.comp continuous_fst).div_const u)).inter
        ((isClosed_Icc.preimage ((continuous_snd.comp continuous_snd).div_const u)).inter
          ((hr.preimage continuous_fst).inter (hr.preimage continuous_snd)))))

/-! ## Unit templates and their placement at a label -/

/-- **A unit label template** (centre `0`, radius `1`): a continuous signed profile, the regions of
T18-WL's data (data buffer `B`, working region `W`, activity region `U`, connection region `Bt`,
insertion region `Ui`), the restoration buffers, the other working regions, and the arm class
(`K`, `A0`, `A1`) of R4-a. Thresholds and the eligible set are not part of a template: they are
fixed by the constants `K` and the unit `c r` at placement (§I2). -/
structure T18O1Template (d : ℕ) where
  f : C(Space d, ℝ)
  B : Set (Space d)
  W : Set (Space d)
  U : Set (Space d)
  Bt : Set (Space d)
  Ui : Set (Space d)
  buffers : ℕ → Set (Space d)
  other : (n : ℕ) → Fin n → Set (Space d)
  K : Set (Space d)
  A0 : Set (Space d)
  A1 : Set (Space d)

/-- **The unit contract of a template** for the constants `K`: §I2's contract at `(0, 1)` for the
geometric data (open regions, nested buffers, the band, the support, the arm class around the
collector and outer levels), Euclidean support in the unit ball, and R8-F4Final's addenda at `(0, 1)`
(working region inside the data buffer, other working regions containing `{ρ > wm}`, profile
nonpositive on the buffers). -/
structure T18O1TemplateOK {d : ℕ} (K : T18O1C5Consts) (τ : T18O1Template d) : Prop where
  hB : IsOpen τ.B
  hW : IsOpen τ.W
  hU : IsOpen τ.U
  hUB : τ.U ⊆ τ.B
  hBt : IsOpen τ.Bt
  hUi : IsOpen τ.Ui
  hbuf : ∀ k, IsOpen (τ.buffers k)
  hbufB : ∀ k, τ.buffers k ⊆ τ.B
  hbufBt : ∀ k, τ.buffers k ⊆ τ.Bt
  hother : ∀ n i, IsOpen (τ.other n i)
  band : closure (τ.B ∪ τ.Bt ∪ τ.Ui) ⊆ {w | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f}
  hsupp : tsupport τ.f ⊆ τ.W ∩ τ.U
  hball : tsupport τ.f ⊆ Metric.ball 0 1
  hKB : τ.K ⊆ τ.B
  hKc : IsCompact τ.K
  hA0m : MeasurableSet τ.A0
  hA1m : MeasurableSet τ.A1
  hA0 : {w | cubicalRadius w = K.ρc} ⊆ τ.A0
  hA1 : {w | cubicalRadius w = 2 * K.ρc} ⊆ τ.A1
  hcollar : {w | K.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K.ρc} ⊆ τ.K
  hdisj : Disjoint τ.A0 τ.A1
  hWB : τ.W ⊆ τ.B
  hotherExt : ∀ (n : ℕ) (j : Fin n), {w | K.wm < cubicalRadius w} ⊆ τ.other n j
  hbuff : ∀ k, ∀ u ∈ τ.buffers k, τ.f u ≤ 0

/-- The placement map `u ↦ z + r u`. -/
def t18o1Pt {d : ℕ} (z : Space d) (r : ℝ) (u : Space d) : Space d := z + r • u

/-- The placed profile `f(r⁻¹(· − z))`. -/
def t18o1PlaceF {d : ℕ} (τ : T18O1Template d) (z : Space d) (r : ℝ) : C(Space d, ℝ) :=
  τ.f.comp ⟨fun w => r⁻¹ • (w - z), by fun_prop⟩

/-- The placed weight `e^{−ξ f(r⁻¹(· − z))}`. -/
def t18o1PlaceW {d : ℕ} (ξ : ℝ) (τ : T18O1Template d) (z : Space d) (r : ℝ) :
    PositiveWeight (Space d) :=
  ⟨⟨fun w => Real.exp (-ξ * t18o1PlaceF τ z r w),
    Real.continuous_exp.comp (continuous_const.mul (t18o1PlaceF τ z r).continuous)⟩,
    fun _ => Real.exp_pos _⟩

/-- **The template placed at the label `(z, r)`** (§I2's design of the witness): regions dilated by
`r` and translated to `z`, profile `f(r⁻¹(· − z))`, weight `e^{−ξ f}`, connection constant `c₁`,
thresholds `const × c r`, eligible set the (13.16) class in the label's unit. -/
def t18o1Place {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18O1C5Consts) (τ : T18O1Template d)
    (z : Space d) (r : ℝ) : T18PDc3bArmData d where
  base :=
    { w := t18o1PlaceW ξ τ z r
      f := t18o1PlaceF τ z r
      B := t18o1Pt z r '' τ.B
      W := t18o1Pt z r '' τ.W
      U := t18o1Pt z r '' τ.U
      Bt := t18o1Pt z r '' τ.Bt
      Ui := t18o1Pt z r '' τ.Ui
      A := K.A' * c r
      b := K.b' * c r
      c1 := c₁
      a := K.a' * c r
      buffers := fun k => t18o1Pt z r '' τ.buffers k
      rInactive := ENNReal.ofReal (K.rI * c r)
      rGeneral := ENNReal.ofReal (K.rG * c r)
      other := fun n i => t18o1Pt z r '' τ.other n i
      El := t18o1CodeClassR z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp }
  K := t18o1Pt z r '' τ.K
  A0 := t18o1Pt z r '' τ.A0
  A1 := t18o1Pt z r '' τ.A1

/-! ## The placement map as a homeomorphism -/

/-- The placement map is a homeomorphism for `r ≠ 0`. -/
def t18o1Aff {d : ℕ} (z : Space d) {r : ℝ} (hr : r ≠ 0) : Space d ≃ₜ Space d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft z)

theorem t18o1Aff_apply {d : ℕ} (z : Space d) {r : ℝ} (hr : r ≠ 0) (u : Space d) :
    t18o1Aff z hr u = t18o1Pt z r u := rfl

theorem t18o1Aff_coe {d : ℕ} (z : Space d) {r : ℝ} (hr : r ≠ 0) :
    ⇑(t18o1Aff z hr) = t18o1Pt z r := rfl

theorem t18o1Aff_symm_apply {d : ℕ} (z : Space d) {r : ℝ} (hr : r ≠ 0) (w : Space d) :
    (t18o1Aff z hr).symm w = r⁻¹ • (w - z) := by
  apply (t18o1Aff z hr).injective
  rw [Homeomorph.apply_symm_apply, t18o1Aff_apply, t18o1Pt, smul_smul, mul_inv_cancel₀ hr,
    one_smul, add_sub_cancel]

theorem t18o1_cr_smul {d : ℕ} (a : ℝ) (x : Space d) :
    cubicalRadius (a • x) = |a| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a • x) i) = a • (fun i : Fin d => x i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

theorem t18o1_cr_pt {d : ℕ} (z : Space d) {r : ℝ} (hr : 0 < r) (u : Space d) :
    cubicalRadius (t18o1Pt z r u - z) = r * cubicalRadius u := by
  rw [t18o1Pt, add_sub_cancel_left, t18o1_cr_smul, abs_of_pos hr]

theorem t18o1_cr_inv {d : ℕ} (z : Space d) {r : ℝ} (hr : 0 < r) (w : Space d) :
    cubicalRadius (r⁻¹ • (w - z)) = r⁻¹ * cubicalRadius (w - z) := by
  rw [t18o1_cr_smul, abs_of_pos (inv_pos.2 hr)]

/-- A point lies in a placed set iff its unit coordinate lies in the template set. -/
theorem t18o1_mem_pt_image {d : ℕ} (z : Space d) {r : ℝ} (hr : r ≠ 0) (S : Set (Space d))
    (w : Space d) : w ∈ t18o1Pt z r '' S ↔ r⁻¹ • (w - z) ∈ S := by
  rw [← t18o1Aff_coe z hr, ← Homeomorph.preimage_symm, mem_preimage, t18o1Aff_symm_apply]

theorem t18o1PlaceF_eq {d : ℕ} (τ : T18O1Template d) (z : Space d) {r : ℝ} (hr : r ≠ 0) :
    ⇑(t18o1PlaceF τ z r) = τ.f ∘ (t18o1Aff z hr).symm := by
  funext w
  simp only [t18o1PlaceF, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply,
    t18o1Aff_symm_apply]

theorem t18o1_tsupport_placeF {d : ℕ} (τ : T18O1Template d) (z : Space d) {r : ℝ} (hr : r ≠ 0) :
    tsupport (t18o1PlaceF τ z r) = t18o1Pt z r '' tsupport τ.f := by
  rw [t18o1PlaceF_eq τ z hr, tsupport_comp_eq_preimage, Homeomorph.preimage_symm, t18o1Aff_coe]

/-! ## The placed datum satisfies the C5 contract -/

/-- **The placed template satisfies the C5 contract at `(z, r)`** for every `r > 0` (§I2: every
clause is dilation-covariant; the eligible set and thresholds hold by definition). -/
theorem t18o1_place_ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18O1C5Consts)
    (τ : T18O1Template d) (hτ : T18O1TemplateOK K τ) (z : Space d) {r : ℝ} (hr : 0 < r) :
    T18O1C5Ctr ξ c K (t18o1Place ξ c c₁ K τ z r) z r (t18o1Place ξ c c₁ K τ z r).base.f
      (t18o1Place ξ c c₁ K τ z r).base.U c₁ := by
  have hr0 : r ≠ 0 := hr.ne'
  set h := t18o1Aff z hr0 with hh
  have hcoe : ⇑h = t18o1Pt z r := t18o1Aff_coe z hr0
  -- closure of the placed metric-carrying regions
  have hcl : closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui) =
      t18o1Pt z r '' closure (τ.B ∪ τ.Bt ∪ τ.Ui) := by
    rw [← image_union, ← image_union, ← hcoe, h.image_closure]
  have hboxcpt : IsCompact (closure (τ.B ∪ τ.Bt ∪ τ.Ui)) := by
    refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * K.b_f)).of_isClosed_subset
      isClosed_closure fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius w).trans
      (mul_le_mul_of_nonneg_left (hτ.band hw).2 (Real.sqrt_nonneg _))
  have himgOpen : ∀ S : Set (Space d), IsOpen S → IsOpen (t18o1Pt z r '' S) := fun S hS => by
    rw [← hcoe]; exact h.isOpen_image.2 hS
  have himgMeas : ∀ S : Set (Space d), MeasurableSet S → MeasurableSet (t18o1Pt z r '' S) :=
    fun S hS => by
      rw [← hcoe, ← Homeomorph.toMeasurableEquiv_coe]
      exact (MeasurableEquiv.measurableSet_image _).2 hS
  refine
    { adm := ?_
      armAdm := ?_
      band := ?_
      hf := rfl
      hU := rfl
      hc1 := rfl
      hw := fun w => rfl
      hsupp := ?_
      hK := image_mono hτ.hKB
      hA0 := ?_
      hA1 := ?_
      hcollar := ?_
      hdisj := ?_
      hEl := rfl
      ha := rfl
      hb := rfl
      hA := rfl
      hrI := rfl
      hrG := rfl
      hWB := image_mono hτ.hWB
      hother := ?_
      hbuff := ?_ }
  · exact
      { hf := (t18o1PlaceF τ z r).continuous
        hB := himgOpen _ hτ.hB
        hW := himgOpen _ hτ.hW
        hU := himgOpen _ hτ.hU
        hUB := image_mono hτ.hUB
        hBt := himgOpen _ hτ.hBt
        hUi := himgOpen _ hτ.hUi
        hbuf := fun k => himgOpen _ (hτ.hbuf k)
        hbufB := fun k => image_mono (hτ.hbufB k)
        hbufBt := fun k => image_mono (hτ.hbufBt k)
        hother := fun n i => himgOpen _ (hτ.hother n i)
        hEl := (t18o1_isClosed_codeClassR z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
          K.h_mod.2.2.2).measurableSet
        hcpt := by
          show IsCompact (closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui))
          rw [hcl, ← hcoe]
          exact hboxcpt.image h.continuous }
  · refine ⟨?_, himgMeas _ hτ.hA0m, himgMeas _ hτ.hA1m⟩
    show IsCompact (t18o1Pt z r '' τ.K)
    rw [← hcoe]; exact hτ.hKc.image h.continuous
  · show closure (t18o1Pt z r '' τ.B ∪ t18o1Pt z r '' τ.Bt ∪ t18o1Pt z r '' τ.Ui) ⊆ _
    rw [hcl]
    rintro _ ⟨u, hu, rfl⟩
    have hb := hτ.band hu
    simp only [mem_ofPred_eq, t18o1_cr_pt z hr u]
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
  · show tsupport ⇑(t18o1PlaceF τ z r) ⊆ t18o1Pt z r '' τ.W ∩ t18o1Pt z r '' τ.U
    rw [t18o1_tsupport_placeF τ z hr0]
    exact (image_mono hτ.hsupp).trans (image_inter_subset _ _ _)
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.A0
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hA0
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr, hw]; field_simp
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.A1
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hA1
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr, hw]; field_simp
  · intro w hw
    show w ∈ t18o1Pt z r '' τ.K
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hcollar
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr]
    have hri : 0 < r⁻¹ := inv_pos.2 hr
    constructor
    · have := mul_le_mul_of_nonneg_left hw.1 hri.le
      rwa [show r⁻¹ * (K.ρc * r) = K.ρc by field_simp] at this
    · have := mul_le_mul_of_nonneg_left hw.2 hri.le
      rwa [show r⁻¹ * (2 * K.ρc * r) = 2 * K.ρc by field_simp] at this
  · show Disjoint (t18o1Pt z r '' τ.A0) (t18o1Pt z r '' τ.A1)
    rw [← hcoe]
    exact (disjoint_image_iff h.injective).2 hτ.hdisj
  · intro n j w hw
    show w ∈ t18o1Pt z r '' τ.other n j
    rw [t18o1_mem_pt_image z hr0]
    apply hτ.hotherExt n j
    simp only [mem_ofPred_eq] at hw ⊢
    rw [t18o1_cr_inv z hr]
    have hri : 0 < r⁻¹ := inv_pos.2 hr
    have := mul_lt_mul_of_pos_left hw hri
    rwa [show r⁻¹ * (K.wm * r) = K.wm by field_simp] at this
  · intro k w hw
    have hw' : w ∈ t18o1Pt z r '' τ.buffers k := hw
    rw [t18o1_mem_pt_image z hr0] at hw'
    show t18o1PlaceF τ z r w ≤ 0
    simp only [t18o1PlaceF, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact hτ.hbuff k _ hw'

/-- **The placed profile is supported in the Euclidean ball `B(z, r)`** (the second conjunct of
§I4). -/
theorem t18o1_place_supp {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18O1C5Consts)
    (τ : T18O1Template d) (hτ : T18O1TemplateOK K τ) (z : Space d) {r : ℝ} (hr : 0 < r) :
    tsupport (t18o1Place ξ c c₁ K τ z r).base.f ⊆ Metric.ball z r := by
  show tsupport ⇑(t18o1PlaceF τ z r) ⊆ Metric.ball z r
  rw [t18o1_tsupport_placeF τ z hr.ne']
  rintro _ ⟨u, hu, rfl⟩
  have hu1 := hτ.hball hu
  rw [Metric.mem_ball, dist_zero_right] at hu1
  rw [Metric.mem_ball, dist_eq_norm, t18o1Pt, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  calc r * ‖u‖ < r * 1 := mul_lt_mul_of_pos_left hu1 hr
    _ = r := mul_one r

/-! ## The unit contract is inhabited -/

/-- **The unit contract is inhabited** for every choice of constants: the open band
`a_f < ρ < b_f` as every region, the zero profile, the closed collar as `K`, the collector and
outer levels as the ends. (It rules out nothing by uninhabitedness; whether a template family also
restores is the content of the named hypothesis of `S18/T18O1Lemma1328.lean`.) -/
theorem t18o1_templateOK_inhabited (d : ℕ) (K : T18O1C5Consts) :
    ∃ τ : T18O1Template d, T18O1TemplateOK K τ := by
  have hρ := continuous_cubicalRadius (d := d)
  set Bo : Set (Space d) := {w | K.a_f < cubicalRadius w ∧ cubicalRadius w < K.b_f} with hBo
  set Col : Set (Space d) := {w | K.ρc ≤ cubicalRadius w ∧ cubicalRadius w ≤ 2 * K.ρc} with hCol
  have hBoOpen : IsOpen Bo := (isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const)
  have hband := K.h_band
  have haf := K.h_af
  refine ⟨⟨0, Bo, Bo, Bo, Bo, Bo, fun _ => Bo, fun _ _ => {w | K.wm < cubicalRadius w}, Col,
    {w | cubicalRadius w = K.ρc}, {w | cubicalRadius w = 2 * K.ρc}⟩, ?_⟩
  refine
    { hB := hBoOpen, hW := hBoOpen, hU := hBoOpen, hUB := subset_rfl, hBt := hBoOpen,
      hUi := hBoOpen, hbuf := fun _ => hBoOpen, hbufB := fun _ => subset_rfl,
      hbufBt := fun _ => subset_rfl, hother := fun _ _ => isOpen_lt continuous_const hρ,
      band := ?_, hsupp := ?_,
      hball := ?_, hKB := ?_, hKc := ?_, hA0m := ?_, hA1m := ?_, hA0 := subset_rfl,
      hA1 := subset_rfl, hcollar := subset_rfl, hdisj := ?_, hWB := subset_rfl,
      hotherExt := fun _ _ => subset_rfl, hbuff := fun _ _ _ => le_rfl }
  · have hcl : IsClosed {w : Space d | K.a_f ≤ cubicalRadius w ∧ cubicalRadius w ≤ K.b_f} :=
      (isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)
    refine closure_minimal ?_ hcl
    rintro w ((hw | hw) | hw) <;> exact ⟨hw.1.le, hw.2.le⟩
  · simp
  · simp
  · intro w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * (2 * K.ρc))).of_isClosed_subset
      ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const)) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius w).trans
      (mul_le_mul_of_nonneg_left hw.2 (Real.sqrt_nonneg _))
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · exact (isClosed_eq hρ continuous_const).measurableSet
  · refine disjoint_left.2 fun w h0 h1 => ?_
    simp only [mem_ofPred_eq] at h0 h1
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.t18o1_isClosed_codeClassR
#print axioms PositiveQMetric.t18o1_place_ctr
#print axioms PositiveQMetric.t18o1_place_supp
#print axioms PositiveQMetric.t18o1_templateOK_inhabited
