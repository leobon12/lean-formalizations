import PositiveQMetric.S18.O1Ports
import PositiveQMetric.S18.AssemblyUnitPath
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.AssemblyMenus
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S15.T13ACM
import PositiveQMetric.S18.T18PDbClose
import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.Bridges.IndepMixedLocality

/-!
# O1-Ports, part 3: the arm clause from the C7 class and Corollary 13.9

The chart data of `S18/O1PortsCover.lean` ask for short closed-exterior initial arm segments (`O1ChartData.arm`).
This file **proves** that clause for the eligible contacts (`o1pContacts`, canonical arm datum), from:
* the C7 arm class: the `D`-speed bound through the arm metric, and the occupation clause of
  `T18PDc3bModulusC7` (Def. 13.20, 3723–3727);
* Corollary 13.9 (`S15.t13acm_pairCor139A`, proved from `0 < Q p`) transported to the recentred metrics by
  Weyl's rule for a random constant (`Bridges.ae_rule_addConst`);
* a fineness condition on the successful annuli (every outer cube within `ρ r` of every point of its hole).

What is left is the named input `O1PortsClipInputAll`, the **clipped** annular event of Lemmas 12.14/13.23 with
its density (uniform in the placement), and Lemma 13.16's pendants. `o1ports_holds_clip : O1PortsClipInputAll p →
O1PortsInputAll p`.

Order of choices (the paper's, 4144–4148): the tolerance `t`, then the connector constant `C0` of the clipped
event, then the fineness `ρ` (from `C0`, Corollary 13.9's constant and the class constants `Hm, βm`), then the
failure `η'`, then the menu size `m`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

section Arm

variable {d : ℕ}

/-- `E'`-continuity of a curve with a `D'`-speed bound, under `E' ≤ C·D'`. -/
theorem o1ports_contOn_of_speed {D' E' : ExtMetric (Space d)} {C : ℝ}
    (hEC : ∀ x y, E' (x, y) ≤ ENNReal.ofReal C * D' (x, y)) {γ : ℝ → Space d} {ℓ : ℝ≥0}
    (hspeed : Appendix.MetricSpeedBound (fun a b => D' (a, b)) γ ℓ 0 1) :
    ContinuousOn (E'.pt ∘ γ) (Icc 0 1) := by
  have hlip : LipschitzOnWith ℓ (D'.pt ∘ γ) (Icc 0 1) := by
    intro a ha b hb
    change D' (γ a, γ b) ≤ (ℓ : ℝ≥0∞) * edist a b
    calc D' (γ a, γ b) ≤ ENNReal.ofReal (ℓ * dist a b) := hspeed a ha b hb
      _ = (ℓ : ℝ≥0∞) * edist a b := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg ℓ), edist_dist, ENNReal.ofReal_coe_nnreal]
  have hid : LipschitzWith C.toNNReal (E'.pt ∘ D'.val) :=
    ExtMetric.lipschitz_identity_of_dist_le (fun x y => hEC x y)
  exact hid.continuous.comp_continuousOn hlip.continuousOn

/-- **The initial segment of an arm up to its first exit from a clipped annulus's outer cube** (deterministic).
With `E' ≤ C·D'`, a `D'`-speed `ℓ` and the occupation bound `t·ℓ ≤ B` while the arm stays within `ρr` of its start,
the reparametrized segment has `E'`-length `≤ C·B` and stays within `ρr` of its start. -/
theorem o1ports_arm_trunc {D' E' : ExtMetric (Space d)} {C : ℝ} (hC : 0 ≤ C)
    (hEC : ∀ x y, E' (x, y) ≤ ENNReal.ofReal C * D' (x, y))
    {γ : ℝ → Space d} (hγc : ContinuousOn γ (Icc 0 1)) {ℓ : ℝ≥0}
    (hspeed : Appendix.MetricSpeedBound (fun a b => D' (a, b)) γ ℓ 0 1)
    {g : S16ClippedAnnulusGeometry d} {ρr B : ℝ}
    (hx : g.radial (γ 0) < g.innerRadius) (hend : g.outerRadius ≤ g.radial (γ 1))
    (hgeom : ∀ y, g.radial y ≤ g.outerRadius → ‖y - γ 0‖ ≤ ρr)
    (hocc : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, ‖γ s - γ 0‖ ≤ ρr) → t * ℓ ≤ B) :
    ∃ P : ℝ → Space d, E'.IsCurve P 0 1 ∧ ContinuousOn P (Icc 0 1) ∧ P 0 = γ 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, P s = γ s' ∧ ‖γ s' - γ 0‖ ≤ ρr) ∧
      g.outerRadius ≤ g.radial (P 1) ∧ E'.len P 0 1 ≤ ENNReal.ofReal (C * B) := by
  have hrad : ContinuousOn (fun s => g.radial (γ s)) (Icc 0 1) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hγc
  set T : Set ℝ := Icc 0 1 ∩ (fun s => g.radial (γ s)) ⁻¹' Ici g.outerRadius with hT
  have hTc : IsClosed T := hrad.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, hend⟩
  have hbdd : BddBelow T := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf T with hτdef
  have hτT : τ ∈ T := hTc.csInf_mem ⟨1, h1T⟩ hbdd
  have hτ1 : τ ≤ 1 := csInf_le hbdd h1T
  have hτ0 : 0 ≤ τ := hτT.1.1
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, s < τ → g.radial (γ s) < g.outerRadius := by
    intro s hs hsτ
    by_contra hcon
    exact absurd (csInf_le hbdd ⟨hs, not_lt.mp hcon⟩) (not_le.mpr hsτ)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : g.outerRadius ≤ g.radial (γ 0) := by
        have := hτT.2
        rw [← h] at this
        exact this
      linarith [g.inner_lt_outer]
  have hgeomτ : ∀ s ∈ Icc 0 τ, ‖γ s - γ 0‖ ≤ ρr := by
    have hcont : ContinuousOn (fun s => ‖γ s - γ 0‖) (Icc 0 τ) :=
      ((hγc.mono (Icc_subset_Icc le_rfl hτ1)).sub continuousOn_const).norm
    have hA : IsClosed (Icc 0 τ ∩ (fun s => ‖γ s - γ 0‖) ⁻¹' Iic ρr) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 τ ⊆ Icc 0 τ ∩ (fun s => ‖γ s - γ 0‖) ⁻¹' Iic ρr := fun s hs =>
      ⟨Ico_subset_Icc_self hs, hgeom _ (hlt s ⟨hs.1, hs.2.le.trans hτ1⟩ hs.2).le⟩
    intro s hs
    have hcl := closure_minimal hsub hA
    rw [closure_Ico hτpos.ne] at hcl
    exact (hcl hs).2
  have hmaps : MapsTo (fun s : ℝ => τ * s) (Icc 0 1) (Icc 0 τ) := fun s hs =>
    ⟨mul_nonneg hτ0 hs.1, mul_le_of_le_one_right hτ0 hs.2⟩
  have hmaps1 : MapsTo (fun s : ℝ => τ * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨(hmaps hs).1, (hmaps hs).2.trans hτ1⟩
  have hφc : ContinuousOn (fun s : ℝ => τ * s) (Icc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  refine ⟨fun s => γ (τ * s), ⟨zero_le_one, ?_⟩, hγc.comp hφc hmaps1, by simp, ?_, ?_, ?_⟩
  · exact (o1ports_contOn_of_speed hEC hspeed).comp hφc hmaps1
  · intro s hs
    exact ⟨τ * s, hmaps1 hs, rfl, hgeomτ _ (hmaps hs)⟩
  · show g.outerRadius ≤ g.radial (γ (τ * 1))
    rw [mul_one]
    exact hτT.2
  · have himg : (fun s : ℝ => τ * s) '' Icc 0 1 = Icc 0 τ := by
      rw [Set.image_mul_left_Icc hτ0 zero_le_one, mul_zero, mul_one]
    have hmono : MonotoneOn (fun s : ℝ => τ * s) (Icc 0 1) := fun a _ b _ hab =>
      mul_le_mul_of_nonneg_left hab hτ0
    have hlen : E'.len (fun s => γ (τ * s)) 0 1 = E'.len γ 0 τ :=
      curveLength_comp_of_monotoneOn (E'.pt ∘ γ) hmono himg
    rw [hlen]
    calc E'.len γ 0 τ ≤ ENNReal.ofReal C * D'.len γ 0 τ :=
          ExtMetric.len_le_mul_of_dist_le hEC γ 0 τ
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ℓ * (τ - 0)) := by
          gcongr
          exact s18_len_le_of_speedBound D' γ hspeed le_rfl hτ0 hτ1
      _ ≤ ENNReal.ofReal (C * B) := by
          rw [← ENNReal.ofReal_mul hC]
          apply ENNReal.ofReal_le_ofReal
          have h := hocc τ ⟨hτ0, hτ1⟩ hgeomτ
          rw [sub_zero, mul_comm (ℓ : ℝ) τ]
          exact mul_le_mul_of_nonneg_left h hC

end Arm

/-! ## The eligible arms -/

/-- **An arm code of C7's class at `(w, r)` with unit `u`**: its extension is continuous, has the `D`-speed of its
clock for the recentred `D` (the arm metric dominates it), and the occupation bound `t·ℓ ≤ H ρ^β u` while it stays
within `ρ r` of its start. -/
theorem o1ports_code_arm {p : Parameters} {D : Rule p} {r : ℝ} {w : Space p.d}
    {K A0 A1 : Set (Space p.d)} {h : Distribution p.d} {H α β ℓm ℓp u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hℓm : 0 < ℓm) {A : S17.ArmCode (Space p.d)}
    (hmod : T18PDc3bModulusC7 H α β (t18Rescale w r u A)) (hclk : A.2 / u ∈ Icc ℓm ℓp)
    (harm : T18PDc3bArm (t18pdc3bArmMetric D r w K h) A0 A1 A) :
    ContinuousOn (IccExtend zero_le_one A.1) (Icc 0 1) ∧
      Appendix.MetricSpeedBound (fun a b => (D (t18wlRec r w h)).toExtMetric (a, b))
        (IccExtend zero_le_one A.1) A.2.toNNReal 0 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc 0 t, ‖IccExtend zero_le_one A.1 s - IccExtend zero_le_one A.1 0‖ ≤ ρ * r) →
          t * (A.2.toNNReal : ℝ) ≤ H * ρ ^ β * u := by
  have hA2 : 0 ≤ A.2 := by
    have h1 : 0 < A.2 / u := hℓm.trans_le hclk.1
    exact (div_pos_iff_of_pos_right hu).mp h1 |>.le
  refine ⟨(continuous_IccExtend_iff.mpr A.1.continuous).continuousOn, ?_, ?_⟩
  · intro s hs t ht
    exact (t18pdc3bR4_dist_le_armMetric D r w K h _ _).trans (harm.2.2 s hs t ht)
  · intro ρ hρ hρ1 t ht hball
    have key := hmod.2 ρ hρ hρ1 ⟨t, ht⟩ (fun s hs => by
      have hs' : (s : ℝ) ∈ Icc (0 : ℝ) t := ⟨s.2.1, hs⟩
      have hb := hball s hs'
      rw [IccExtend_val, IccExtend_left] at hb
      show ‖r⁻¹ • (A.1 s - w) - r⁻¹ • (A.1 0 - w)‖ ≤ ρ
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      calc r⁻¹ * ‖A.1 s - A.1 0‖ ≤ r⁻¹ * (ρ * r) :=
            mul_le_mul_of_nonneg_left hb (inv_pos.mpr hr).le
        _ = ρ := by field_simp)
    change (t : ℝ) * (A.2 / u) ≤ H * ρ ^ β at key
    rw [Real.coe_toNNReal _ hA2]
    have := mul_le_mul_of_nonneg_right key hu.le
    calc t * A.2 = t * (A.2 / u) * u := by field_simp
      _ ≤ H * ρ ^ β * u := this

/-- **Every eligible contact point carries an arm of C7's class** (the incoming arm `P` at `P 0`, the reversed
outgoing arm at `Q 1`), starting on the collector sphere `|u| = 2`, ending on `|u| = 4`, outside the open
collector. -/
theorem o1ports_contact_arm {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {w : Space p.d} {r : ℝ} {h : Distribution p.d} (hr : 0 < r) (hcr : 0 < c r) {x : Space p.d}
    (hx : x ∈ o1portsPts (o1pContacts p D c c₁ K₀ w r h)) :
    ∃ A : S17.ArmCode (Space p.d), A.1 0 = x ∧
      ContinuousOn (IccExtend zero_le_one A.1) (Icc 0 1) ∧
      Appendix.MetricSpeedBound (fun a b => (D (t18wlRec r w h)).toExtMetric (a, b))
        (IccExtend zero_le_one A.1) A.2.toNNReal 0 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc 0 t, ‖IccExtend zero_le_one A.1 s - IccExtend zero_le_one A.1 0‖ ≤ ρ * r) →
          t * (A.2.toNNReal : ℝ) ≤ K₀.Hm * ρ ^ K₀.βm * c r) ∧
      (∀ s, 2 * r ≤ cubicalRadius (A.1 s - w)) ∧
      cubicalRadius (A.1 0 - w) = 2 * r ∧ cubicalRadius (A.1 1 - w) = 4 * r := by
  obtain ⟨xy, ⟨PQ, hel, rfl⟩, hxy⟩ := hx
  obtain ⟨hEl, hP, hQ⟩ := hel
  obtain ⟨hmP, hmQ, hcP, hcQ, hrP, hrQ⟩ := hEl
  have hρc : K₀.ρc = 2 := K₀.ρc_eq
  have hℓm : 0 < K₀.ℓm := K₀.h_clk.1
  have hsph : ∀ y : Space p.d, ∀ a : ℝ, 0 ≤ a →
      y ∈ t18o1Pt w r '' {u : Space p.d | cubicalRadius u = a} → cubicalRadius (y - w) = a * r := by
    rintro y a - ⟨u, hu, rfl⟩
    simp only [mem_ofPred_eq] at hu
    simp only [t18o1Pt, add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hr, hu]
    ring
  rcases hxy with rfl | rfl
  · obtain ⟨hc, hs, ho⟩ := o1ports_code_arm hr hcr hℓm hmP hcP hP
    refine ⟨PQ.1, rfl, hc, hs, ho, fun s => ?_, hsph _ 2 (by norm_num) hP.1, hsph _ 4 (by norm_num) hP.2.1⟩
    have := hrP (mem_range_self s)
    simp only [mem_ofPred_eq, hρc] at this
    exact this
  · obtain ⟨hc, hs, ho⟩ := o1ports_code_arm hr hcr hℓm hmQ hcQ hQ
    refine ⟨t18pdc3bRev PQ.2, ?_, hc, hs, ho, fun s => ?_, hsph _ 2 (by norm_num) hQ.1,
      hsph _ 4 (by norm_num) hQ.2.1⟩
    · show PQ.2.1 (unitInterval.symm 0) = PQ.2.1 1
      rw [unitInterval.symm_zero]
    · have := hrQ (mem_range_self (unitInterval.symm s))
      simp only [mem_ofPred_eq, hρc] at this
      exact this

/-! ## The clipped event and the chart data -/

section Clip

variable {d : ℕ}

/-- **The clipped event data** at `(w, r)` for a menu `ann` with a **success set** `good`, connector constant
`C0` and fineness `ρ`:
* `succ` — the clipped all-arm connector of every successful annulus, with constraint `2 ≤ |u| < 5` (Lemma 12.14);
* `dens` — every contact lies in the open hole of a successful annulus (annular density, 4144);
* `fine` — every point of the outer cube of a successful annulus is within `ρ r` of every point of its hole;
* `pend`, `spare` — Lemma 13.16's pendants, as in `O1ChartData`. -/
structure O1ClipData (E' : ExtMetric (Space d)) (w : Space d) (r tol : ℝ) (S : Set (Space d)) {m : ℕ}
    (ann : Fin m → S16ClippedAnnulusGeometry d) (good : Set (Fin m)) (C0 ρ : ℝ) : Prop where
  succ : ∀ l ∈ good, S15.AllArmAnnulus E' (o1portsHole (ann l)) (o1portsOuter (ann l)) (ann l).working
    (t18o1Pt w r '' o1portsExt) C0
  dens : ∀ x ∈ S, ∃ l ∈ good, (ann l).radial x < (ann l).innerRadius
  fine : ∀ l ∈ good, ∀ x y : Space d, (ann l).radial x ≤ (ann l).innerRadius →
    (ann l).radial y ≤ (ann l).outerRadius → ‖y - x‖ ≤ ρ * r
  pend : ∀ x ∈ S, ∀ G : Set (Space d), IsOpen G → x ∈ G → O1PendantAt E' w r tol x G
  spare : ∃ x, O1PendantAt E' w r tol x univ

end Clip

/-- **The clipped event and `E ≤ C·D` for the recentred metrics give the chart data**, with
`δ = C·Hm·ρ^βm·c(r)`. -/
theorem o1ports_chartData_of_clip {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ}
    {K₀ : T18C7Consts} {w : Space p.d} {r tol : ℝ} {h : Distribution p.d} (hr : 0 < r) (hcr : 0 < c r)
    {C : ℝ} (hC : 0 ≤ C)
    (hEC : ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
      ENNReal.ofReal C * (D (t18wlRec r w h)).toExtMetric (x, y))
    {m : ℕ} {ann : Fin m → S16ClippedAnnulusGeometry p.d} {good : Set (Fin m)} {C0 ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (H : O1ClipData (E (t18wlRec r w h)).toExtMetric w r tol
      (o1portsPts (o1pContacts p D c c₁ K₀ w r h)) ann good C0 ρ) :
    O1ChartData (E (t18wlRec r w h)).toExtMetric w r tol (o1portsPts (o1pContacts p D c c₁ K₀ w r h))
      ann good C0 (C * (K₀.Hm * ρ ^ K₀.βm * c r)) := by
  refine ⟨H.succ, H.dens, ?_, H.pend, H.spare⟩
  intro x hx l hl hxl
  obtain ⟨A, hA0, hγc, hspeed, hocc, hrange, hstart, hend4⟩ := o1ports_contact_arm hr hcr hx
  have hγ0 : IccExtend (zero_le_one : (0 : ℝ) ≤ 1) A.1 0 = x := by
    rw [IccExtend_left]
    exact hA0
  have hγ1 : IccExtend (zero_le_one : (0 : ℝ) ≤ 1) A.1 1 = A.1 1 := by
    rw [IccExtend_right]
    rfl
  have hxw : cubicalRadius (x - w) = 2 * r := hA0 ▸ hstart
  have hgeom : ∀ y, (ann l).radial y ≤ (ann l).outerRadius →
      ‖y - IccExtend zero_le_one A.1 0‖ ≤ ρ * r := fun y hy => by
    rw [hγ0]
    exact H.fine l hl x y hxl.le hy
  have hend : (ann l).outerRadius ≤ (ann l).radial (IccExtend zero_le_one A.1 1) := by
    by_contra hlt
    have hnear := H.fine l hl x _ hxl.le (not_le.mp hlt).le
    rw [hγ1] at hnear
    have h1 := cubicalRadius_sub_le (A.1 1) x w
    have h2 := cubicalRadius_le_norm (A.1 1 - x)
    rw [hend4, hxw] at h1
    nlinarith
  obtain ⟨P, hPc, hPe, hP0, hPr, hPout, hPlen⟩ :=
    o1ports_arm_trunc (D' := (D (t18wlRec r w h)).toExtMetric) hC hEC hγc hspeed
      (by rw [hγ0]; exact hxl) hend hgeom (hocc ρ hρ hρ1)
  refine ⟨P, hPc, hPe, hP0.trans hγ0, fun s hs => ?_, hPout, ?_⟩
  · obtain ⟨s', hs', hPs, hnear⟩ := hPr s hs
    rw [hγ0] at hnear
    have hγs : IccExtend (zero_le_one : (0 : ℝ) ≤ 1) A.1 s' = A.1 ⟨s', hs'⟩ := IccExtend_of_mem _ _ hs'
    have hlo : 2 * r ≤ cubicalRadius (P s - w) := by
      rw [hPs, hγs]
      exact hrange _
    have hhi : cubicalRadius (P s - w) ≤ ρ * r + 2 * r := by
      have h1 := cubicalRadius_sub_le (P s) x w
      have h2 := cubicalRadius_le_norm (P s - x)
      rw [hxw] at h1
      rw [hPs] at h2 ⊢
      rw [hPs] at h1
      linarith
    refine ⟨r⁻¹ • (P s - w), ⟨?_, ?_⟩, ?_⟩
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.mpr hr)]
      rw [le_inv_mul_iff₀ hr]
      linarith
    · rw [cubicalRadius_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
      nlinarith
    · simp only [t18o1Pt, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · exact hPlen

/-! ## The named input and the reduction -/

/-- **The clipped event set** at `(w, r)`: some menu of `m` annuli with a success set carries the clipped event
data (`O1ClipData`) for the recentred `E` at tolerance `t·c(r)`, with connector constant `C0` and fineness `ρ`. -/
def o1portsClipSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (t C0 ρ : ℝ) (m : ℕ) (w : Space p.d) (r : ℝ) : Set (Distribution p.d) :=
  {h | ∃ (ann : Fin m → S16ClippedAnnulusGeometry p.d) (good : Set (Fin m)),
    O1ClipData (E (t18wlRec r w h)).toExtMetric w r (t * c r)
      (o1portsPts (o1pContacts p D c c₁ K₀ w r h)) ann good C0 ρ}

/-- **The named input: Lemma 13.23's clipped event (Lemma 12.14's clipped all-arm successes with their annular
density, uniform in the placement) and Lemma 13.16's pendants.** For every tolerance `t > 0` there is a connector
constant `C0 ≥ 0` such that, for every fineness `ρ > 0` and failure `η' > 0`, some menu size `m` makes the clipped
event fail with probability at most `η'` at every shift, level shift, capped level and centre. -/
def O1PortsClipInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ t : ℝ, 0 < t → ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ ρ : ℝ, 0 < ρ → ∀ η' : ℝ, 0 < η' → ∃ m : ℕ,
      ∀ (v : ℤ → Space p.d) (σ : ℤ), ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1portsClipSet p D E c c₁ K₀ t C0 ρ m (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ≤
          ENNReal.ofReal η'

/-- Corollary 13.9 for the metrics recentred at `(w, r)`: almost surely `E_rec ≤ C·D_rec` on all pairs. -/
theorem o1ports_ae_rec_upper {p : Parameters} {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) {C : ℝ}
    (hup : ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric E h (x, y) ≤ ENNReal.ofReal C * i11Metric D h (x, y))
    (r : ℝ) (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
      ENNReal.ofReal C * (D (t18wlRec r w h)).toExtMetric (x, y) := by
  filter_upwards [hup, Bridges.ae_rule_addConst hDpre (fun h => -sphereAvg h r w),
    Bridges.ae_rule_addConst hEpre (fun h => -sphereAvg h r w)] with h hh hD hE x y
  change E (addConst h (-sphereAvg h r w)) (x, y) ≤
    ENNReal.ofReal C * D (addConst h (-sphereAvg h r w)) (x, y)
  rw [hD x y, hE x y]
  calc ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg h r w)) * E h (x, y)
      ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg h r w)) *
          (ENNReal.ofReal C * D h (x, y)) := by
        gcongr
        exact hh x y
    _ = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg h r w)) * D h (x, y)) := by
        rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp _))]

/-- A fineness `ρ ∈ (0, 1]` with `K·ρ^β < ε`. -/
theorem o1ports_exists_fine {K β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ K * ρ ^ β < ε := by
  have hcont : Continuous fun ρ : ℝ => K * ρ ^ β :=
    continuous_const.mul (Real.continuous_rpow_const hβ.le)
  have h0 : (fun ρ : ℝ => K * ρ ^ β) 0 < ε := by
    simp only [Real.zero_rpow hβ.ne', mul_zero]
    exact hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) 0 h0
  refine ⟨min 1 (δ / 2), lt_min one_pos (by positivity), min_le_left _ _, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min one_pos (by positivity))]
  exact (min_le_right _ _).trans_lt (by linarith)

/-- **The clipped event gives the chart event** (`O1PortsClipInputAll → O1PortsChartInputAll`): the arm clause is
proved from C7's class and Corollary 13.9. -/
theorem o1ports_chart_of_clip (p : Parameters) (H : O1PortsClipInputAll p) : O1PortsChartInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht η' hη'
  obtain ⟨C0, hC0, HC⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ t ht
  obtain ⟨c₀, C₁, -, -, hup, -⟩ :=
    S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  have hC₁ : 0 ≤ C₁ := hup.1
  have hHm : 0 < K₀.Hm := K₀.h_mod.1
  have hβ : 0 < K₀.βm := K₀.h_mod.2.2.2.1
  obtain ⟨ρ, hρ, hρ1, hρsmall⟩ := o1ports_exists_fine
    (K := (2 + C0 * 2) * C₁ * K₀.Hm) hβ (show 0 < t / 4 by positivity)
  obtain ⟨m, hm⟩ := HC ρ hρ η' hη'
  refine ⟨m, fun v σ j hj z => ?_⟩
  set w := z + v (j + σ)
  set r : ℝ := (64 : ℝ) ^ (j + σ)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hcr : 0 < c r := (hc r hr).1
  have hae := o1ports_ae_rec_upper hDpre hEpre hup.2 r w
  have hnull : i11Law p {h | ¬ ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
      ENNReal.ofReal C₁ * (D (t18wlRec r w h)).toExtMetric (x, y)} = 0 := ae_iff.mp hae
  have hsub : (o1portsChartSet p D E c c₁ K₀ t m w r)ᶜ ⊆
      (o1portsClipSet p D E c c₁ K₀ t C0 ρ m w r)ᶜ ∪
        {h | ¬ ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
          ENNReal.ofReal C₁ * (D (t18wlRec r w h)).toExtMetric (x, y)} := by
    intro h hnot
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨⟨ann, good, hclip⟩, hEC⟩ := hcon
    apply hnot
    refine ⟨ann, good, C0, C₁ * (K₀.Hm * ρ ^ K₀.βm * c r), hC0, by positivity, ?_,
      o1ports_chartData_of_clip hr hcr hC₁ hEC hρ hρ1 hclip⟩
    have hkey : (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r < t / 4 * c r :=
      mul_lt_mul_of_pos_right hρsmall hcr
    have : 2 * (C₁ * (K₀.Hm * ρ ^ K₀.βm * c r)) +
        C0 * (C₁ * (K₀.Hm * ρ ^ K₀.βm * c r) + C₁ * (K₀.Hm * ρ ^ K₀.βm * c r)) =
        (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r := by ring
    rw [this]
    calc (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r < t / 4 * c r := hkey
      _ = t * c r / 4 := by ring
  calc i11Law p (o1portsChartSet p D E c c₁ K₀ t m w r)ᶜ
      ≤ i11Law p ((o1portsClipSet p D E c c₁ K₀ t C0 ρ m w r)ᶜ ∪
          {h | ¬ ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
            ENNReal.ofReal C₁ * (D (t18wlRec r w h)).toExtMetric (x, y)}) := measure_mono hsub
    _ ≤ i11Law p (o1portsClipSet p D E c c₁ K₀ t C0 ρ m w r)ᶜ +
          i11Law p {h | ¬ ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
            ENNReal.ofReal C₁ * (D (t18wlRec r w h)).toExtMetric (x, y)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal η' + 0 := add_le_add (hm v σ j hj z) hnull.le
    _ = ENNReal.ofReal η' := add_zero _

/-- **(ii) — Lemma 13.23's port menu (`O1PortsInputAll`), from the clipped event.** -/
theorem o1ports_holds_clip (p : Parameters) (H : O1PortsClipInputAll p) : O1PortsInputAll p :=
  o1ports_holds p (o1ports_chart_of_clip p H)

end PositiveQMetric

#print axioms PositiveQMetric.o1ports_contOn_of_speed
#print axioms PositiveQMetric.o1ports_arm_trunc
#print axioms PositiveQMetric.o1ports_code_arm
#print axioms PositiveQMetric.o1ports_contact_arm
#print axioms PositiveQMetric.o1ports_chartData_of_clip
#print axioms PositiveQMetric.o1ports_ae_rec_upper
#print axioms PositiveQMetric.o1ports_exists_fine
#print axioms PositiveQMetric.o1ports_chart_of_clip
#print axioms PositiveQMetric.o1ports_holds_clip
