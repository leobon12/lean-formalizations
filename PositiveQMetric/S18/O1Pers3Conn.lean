import PositiveQMetric.S18.O1Pers2Lim
import PositiveQMetric.S18.O1PersLimit
import PositiveQMetric.S15.GeometryInputs
import PositiveQMetric.S17.B2_17
import PositiveQMetric.S17.GateCharts
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.CappedToBuffered

/-!
# O1-Pers3, part 1: the retained-annulus clauses at the limit — connectors on relaxed annuli, density, marks

N4.5(a)'s closed clauses (`O1Pers2HardClosed`) ask that the connectors of the retained bits hold at the limit for the
SAME cube menu `(m, 2m, o1Work)` as the approximants. The only passage available for connectors is S15's all-arm
passage (SV-15.8, `S15.allArm_passage_of_continuous`, here through `o1pers_allArm_limit`), which loses a margin: the
limit's hole is smaller, its outer region larger, its buffer larger. So the connectors are carried to the limit on the
**relaxed cube menu** of this file:

* `o1pers3In m i` — the cube of radius `7ρ/8` (same rational centre), `o1pers3Out m i` — radius `9ρ/4`,
  `o1pers3Work m i` — `ρ/4 < |· − x| < 4ρ`.

The relaxed menu is WIDER than the original one (its band `[7ρ/8, 9ρ/4]` contains `[ρ, 2ρ]`, its working set
contains the closure of `o1Work`), so the approximants have its connectors too (`o1pers3_wide_conn`, from their
original connectors by arm extraction), and persistence (`o1pers_valid`) can run on the relaxed menu.

## Main results

* `o1pers3_conn_of_allArm` — an all-arm success whose hole contains the inner frontier and whose outer region misses the
  outer frontier gives the S11 connector of a cube annulus (both orientations of arms);
* `o1pers3_wide_conn` — original connectors ⇒ relaxed connectors (approximants);
* `o1pers3_conn_limit` — **the connectors pass to the limit on the relaxed menu** (`o1pers_allArm_limit` with margin
  `ρ/16`);
* `o1pers3_dens_closed` — **the annular density passes** for the relaxed menu, from a bit-only density with a radius
  floor `φ` on a locally finite menu (pigeonhole on finitely many candidate annuli, bits eventually equal);
* `o1pers3_marks_closed` — **Lemma 13.30's global marks pass** (`O1CfgMarks`), from finitely many patterns of compact
  regions and a finite rational menu (pigeonhole, `o1pers_wit_closed`, an explicit relaxation `o1pers3_relax`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {d : ℕ}

/-! ## §1. The relaxed menu -/

/-- The relaxed inner cube: radius `7ρ/8`. -/
def o1pers3In (m : ℕ → RationalCube d) (i : ℕ) : RationalCube d :=
  ((m i).1, ⟨7 / 8 * (m i).2.1, mul_pos (by norm_num) (m i).2.2⟩)

/-- The relaxed outer cube: radius `9ρ/4`. -/
def o1pers3Out (m : ℕ → RationalCube d) (i : ℕ) : RationalCube d :=
  ((m i).1, ⟨9 / 4 * (m i).2.1, mul_pos (by norm_num) (m i).2.2⟩)

/-- The relaxed working set `ρ/4 < |· − x| < 4ρ`. -/
def o1pers3Work (m : ℕ → RationalCube d) (i : ℕ) : Set (Space d) :=
  {v | ((m i).2.1 : ℝ) / 4 < cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) ∧
    cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) < 4 * ((m i).2.1 : ℝ)}

theorem o1pers3_rad_pos (m : ℕ → RationalCube d) (i : ℕ) : (0 : ℝ) < ((m i).2.1 : ℝ) := by
  exact_mod_cast (m i).2.2

theorem o1pers3_In_level (m : ℕ → RationalCube d) (i : ℕ) {z : Space d}
    (hz : z ∈ frontier (o1pers3In m i).openSet) :
    cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) = 7 / 8 * ((m i).2.1 : ℝ) := by
  have h := o1persN47_frontier_level (o1pers3In m i) hz
  simp only [o1pers3In] at h
  push_cast at h
  exact h

theorem o1pers3_Out_level (m : ℕ → RationalCube d) (i : ℕ) {z : Space d}
    (hz : z ∈ frontier (o1pers3Out m i).openSet) :
    cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) = 9 / 4 * ((m i).2.1 : ℝ) := by
  have h := o1persN47_frontier_level (o1pers3Out m i) hz
  simp only [o1pers3Out] at h
  push_cast at h
  exact h

theorem o1pers3_mem_In_iff (m : ℕ → RationalCube d) (i : ℕ) (z : Space d) :
    z ∈ (o1pers3In m i).openSet ↔ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) < 7 / 8 * ((m i).2.1 : ℝ) := by
  have hρ := o1pers3_rad_pos m i
  have hpos : (0 : ℝ) < (((7 / 8 * (m i).2.1 : ℚ)) : ℝ) := by push_cast; positivity
  rw [show (o1pers3In m i).openSet = HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt (m i).1)
    (((7 / 8 * (m i).2.1 : ℚ)) : ℝ) from rfl, o1persN47_mem_obox_iff _ hpos]
  push_cast
  rfl

theorem o1pers3_mem_Out_iff (m : ℕ → RationalCube d) (i : ℕ) (z : Space d) :
    z ∈ (o1pers3Out m i).openSet ↔ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) < 9 / 4 * ((m i).2.1 : ℝ) := by
  have hρ := o1pers3_rad_pos m i
  have hpos : (0 : ℝ) < (((9 / 4 * (m i).2.1 : ℚ)) : ℝ) := by push_cast; positivity
  rw [show (o1pers3Out m i).openSet = HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt (m i).1)
    (((9 / 4 * (m i).2.1 : ℚ)) : ℝ) from rfl, o1persN47_mem_obox_iff _ hpos]
  push_cast
  rfl

theorem o1pers3_mem_InCl_iff (m : ℕ → RationalCube d) (i : ℕ) (z : Space d) :
    z ∈ (o1pers3In m i).closedSet ↔ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) ≤ 7 / 8 * ((m i).2.1 : ℝ) := by
  have hρ := o1pers3_rad_pos m i
  have hpos : (0 : ℝ) ≤ (((7 / 8 * (m i).2.1 : ℚ)) : ℝ) := by push_cast; positivity
  rw [show (o1pers3In m i).closedSet = HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt (m i).1)
    (((7 / 8 * (m i).2.1 : ℚ)) : ℝ) from rfl, o1persN47_mem_cbox_iff _ hpos]
  push_cast
  rfl

theorem o1pers3_mem_OutCl_iff (m : ℕ → RationalCube d) (i : ℕ) (z : Space d) :
    z ∈ (o1pers3Out m i).closedSet ↔ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) ≤ 9 / 4 * ((m i).2.1 : ℝ) := by
  have hρ := o1pers3_rad_pos m i
  have hpos : (0 : ℝ) ≤ (((9 / 4 * (m i).2.1 : ℚ)) : ℝ) := by push_cast; positivity
  rw [show (o1pers3Out m i).closedSet = HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt (m i).1)
    (((9 / 4 * (m i).2.1 : ℚ)) : ℝ) from rfl, o1persN47_mem_cbox_iff _ hpos]
  push_cast
  rfl

/-- The relaxed inner closed cube sits in the relaxed outer open cube. -/
theorem o1pers3_IO (m : ℕ → RationalCube d) (i : ℕ) :
    closure (o1pers3In m i).openSet ⊆ (o1pers3Out m i).openSet := by
  have hρ := o1pers3_rad_pos m i
  intro z hz
  rw [(o1pers3In m i).closure_openSet_eq_closedSet, o1pers3_mem_InCl_iff] at hz
  rw [o1pers3_mem_Out_iff]
  linarith

/-- The relaxed band lies in the relaxed working set. -/
theorem o1pers3_band (m : ℕ → RationalCube d) (i : ℕ) :
    S11.B_band (o1pers3In m i) (o1pers3Out m i) ⊆ o1pers3Work m i := by
  have hρ := o1pers3_rad_pos m i
  rintro z ⟨h1, h2⟩
  rw [o1pers3_mem_OutCl_iff] at h1
  rw [o1pers3_mem_In_iff] at h2
  push Not at h2
  exact ⟨by linarith, by linarith⟩

/-- The original working set lies in the relaxed one. -/
theorem o1pers3_work_sub (m : ℕ → RationalCube d) (i : ℕ) : o1persMenuWork m i ⊆ o1pers3Work m i := by
  have hρ := o1pers3_rad_pos m i
  rintro z ⟨h1, h2⟩
  have h1' : ((m i).2.1 : ℝ) / 2 < cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) := h1
  have h2' : cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) < 3 * ((m i).2.1 : ℝ) := h2
  exact ⟨by linarith, by linarith⟩

/-- The closure of the original working set lies in the relaxed one. -/
theorem o1pers3_work_closure_sub (m : ℕ → RationalCube d) (i : ℕ) :
    closure (o1persMenuWork m i) ⊆ o1pers3Work m i := by
  have hρ := o1pers3_rad_pos m i
  have hcl : IsClosed {v : Space d | ((m i).2.1 : ℝ) / 2 ≤ cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) ∧
      cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) ≤ 3 * ((m i).2.1 : ℝ)} := by
    have hc : Continuous fun v : Space d => cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hsub : o1persMenuWork m i ⊆ {v : Space d | ((m i).2.1 : ℝ) / 2 ≤
      cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) ∧
      cubicalRadius (v - HigherDimLFPP.ratPt (m i).1) ≤ 3 * ((m i).2.1 : ℝ)} := fun v hv =>
    ⟨hv.1.le, hv.2.le⟩
  intro z hz
  have h := closure_minimal hsub hcl hz
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ## §2. From an all-arm success to the S11 connector -/

/-- **All-arm success ⇒ S11 connector of a cube annulus.** If the hole contains the inner frontier, the outer region
misses the outer frontier and the buffer lies in `work`, an all-arm success (no constraint) gives, for any two S11
arms (either orientation), a connecting path in `work` with the same constant. -/
theorem o1pers3_conn_of_allArm (D : ExtMetric (Space d)) (hval : Continuous D.val) (I O : RationalCube d)
    {hole outer buffer work : Set (Space d)} {C : ℝ≥0} (hhole : frontier I.openSet ⊆ hole)
    (houter : ∀ z ∈ frontier O.openSet, z ∉ outer) (hbuf : buffer ⊆ work)
    (hA : S15.AllArmAnnulus D hole outer buffer univ (C : ℝ)) {P R : ℝ → Space d} {a b c e : ℝ}
    (hP : S11.B_IsArm D I O P a b) (hR : S11.B_IsArm D I O R c e) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc c e, ∃ γ : Path (D.pt (P s)) (D.pt (R t)),
      (∀ u, D.val (γ u) ∈ work) ∧ pathLength γ ≤ (C : ℝ≥0∞) * (D.len P a b + D.len R c e) := by
  -- forward orientation of an arm
  have hfwd : ∀ {Q : ℝ → Space d} {a b : ℝ}, S11.B_IsArm D I O Q a b →
      ∃ Q' : ℝ → Space d, D.IsCurve Q' a b ∧ ContinuousOn Q' (Icc a b) ∧ D.len Q' a b = D.len Q a b ∧
        Q' a ∈ hole ∧ Q' b ∉ outer ∧ ∀ u ∈ Icc a b, ∃ s ∈ Icc a b, Q' u = Q s := by
    rintro Q a b ⟨hc, -, -, hends⟩
    have hcont : ContinuousOn Q (Icc a b) := hval.comp_continuousOn hc.2
    rcases hends with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨Q, hc, hcont, rfl, hhole ha, houter _ hb, fun u hu => ⟨u, hu, rfl⟩⟩
    · have hmap : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨fun t => Q (a + b - t), S17.isCurve_reverse D hc,
        hcont.comp (by fun_prop : Continuous fun t : ℝ => a + b - t).continuousOn hmap,
        ExtMetric.len_reverse D Q hc.1, ?_, ?_, fun u hu => ⟨a + b - u, hmap hu, rfl⟩⟩
      · show Q (a + b - a) ∈ hole
        rw [show a + b - a = b by ring]
        exact hhole hb
      · show Q (a + b - b) ∉ outer
        rw [show a + b - b = a by ring]
        exact houter _ ha
  obtain ⟨P', hP'c, hP'cont, hP'len, hP'a, hP'b, hP'back⟩ := hfwd hP
  obtain ⟨R', hR'c, hR'cont, hR'len, hR'a, hR'b, hR'back⟩ := hfwd hR
  have hPfin : D.len P' a b < ∞ := hP'len ▸ hP.2.1
  have hRfin : D.len R' c e < ∞ := hR'len ▸ hR.2.1
  obtain ⟨u, hu, v, hv, γ, e', f', hγc, hγmaps, hγe, hγf, hγlen⟩ :=
    hA P' R' a b c e hP'c hR'c hP'cont hR'cont hPfin hRfin (mapsTo_univ _ _) (mapsTo_univ _ _)
      hP'a hP'b hR'a hR'b
  obtain ⟨s, hs, hsu⟩ := hP'back u hu
  obtain ⟨t, ht, htv⟩ := hR'back v hv
  have hbound : D.len γ e' f' ≤ (C : ℝ≥0∞) * (D.len P a b + D.len R c e) := by
    rw [← hP'len, ← hR'len, ← ENNReal.ofReal_coe_nnreal]
    exact hγlen
  rcases eq_or_lt_of_le hγc.1 with hef | hef
  · -- a constant connector
    have hPR : R t = P s := by rw [← htv, ← hγf, ← hef, hγe, hsu]
    have hmem : P s ∈ work := by
      have := (hγmaps ⟨le_rfl, hγc.1⟩).1
      rw [hγe, hsu] at this
      exact hbuf this
    refine ⟨s, hs, t, ht, (Path.refl (D.pt (P s))).cast rfl (congrArg D.pt hPR), fun _ => hmem, ?_⟩
    show pathLength (Path.refl (D.pt (P s))) ≤ _
    rw [pathLength_refl]
    exact zero_le
  · obtain ⟨hcurve, hlen⟩ := S15.affine_to_unit_curve D hγc hef
    have hmaps : MapsTo (fun σ : ℝ => γ (e' + σ * (f' - e'))) (Icc 0 1) work := by
      intro σ hσ
      have hσ' : e' + σ * (f' - e') ∈ Icc e' f' := by
        rw [← S15.image_affine_unit hef]; exact mem_image_of_mem _ hσ
      exact hbuf (hγmaps hσ').1
    obtain ⟨γ', hγ'work, hγ'len⟩ := S17.exists_path_of_isCurve hcurve
      (show (fun σ : ℝ => γ (e' + σ * (f' - e'))) 0 = P s by simp only [zero_mul, add_zero]; rw [hγe, hsu])
      (show (fun σ : ℝ => γ (e' + σ * (f' - e'))) 1 = R t by
        simp only [one_mul, add_sub_cancel]; rw [hγf, htv])
      hmaps
    refine ⟨s, hs, t, ht, γ', hγ'work, ?_⟩
    rw [hγ'len, hlen]
    exact hbound

/-! ## §3. Connectors: approximants and limit -/

/-- The original connector of a successful annulus, as an all-arm success (`S15.allArmAnnulus_of_rational_connector`):
hole the inner open cube, outer region the outer closed cube, buffer `o1Work`. -/
theorem o1pers3_allArm_of_conn {D : ExtMetric (Space d)} (m : ℕ → RationalCube d) {success : ℕ → Prop}
    {C0 : ℝ≥0}
    (hconn : S11.B_ActualConnectorInput D m (o1persMenuOuter m) (o1persMenuWork m) success C0) {i : ℕ}
    (hi : success i) :
    S15.AllArmAnnulus D (m i).openSet (o1persMenuOuter m i).closedSet (o1persMenuWork m i) univ (C0 : ℝ) :=
  S15.allArmAnnulus_of_rational_connector D (m i) (o1persMenuOuter m i) (o1persMenuWork m i) (m i).openSet
    (o1persMenuOuter m i).closedSet (o1persMenuWork m i) univ C0 (o1persN47_menu_IO m i) subset_rfl subset_rfl
    (fun _ hz => ⟨hz, trivial⟩) (fun _ _ => hconn i hi)

theorem o1pers3_mem_menuOuterCl_iff (m : ℕ → RationalCube d) (i : ℕ) (z : Space d) :
    z ∈ (o1persMenuOuter m i).closedSet ↔ cubicalRadius (z - HigherDimLFPP.ratPt (m i).1) ≤ 2 * ((m i).2.1 : ℝ) := by
  have hρ := o1pers3_rad_pos m i
  have hpos : (0 : ℝ) ≤ (((2 * (m i).2.1 : ℚ)) : ℝ) := by push_cast; positivity
  rw [show (o1persMenuOuter m i).closedSet = HigherDimLFPP.DGZ.cbox (HigherDimLFPP.ratPt (m i).1)
    (((2 * (m i).2.1 : ℚ)) : ℝ) from rfl, o1persN47_mem_cbox_iff _ hpos]
  push_cast
  rfl

/-- **The approximants have the relaxed connectors** (the relaxed menu is wider). -/
theorem o1pers3_wide_conn {D : ExtMetric (Space d)} (hval : Continuous D.val) (m : ℕ → RationalCube d)
    {success : ℕ → Prop} {C0 : ℝ≥0}
    (hconn : S11.B_ActualConnectorInput D m (o1persMenuOuter m) (o1persMenuWork m) success C0) :
    S11.B_ActualConnectorInput D (o1pers3In m) (o1pers3Out m) (o1pers3Work m) success C0 := by
  intro i hi P R a b c e hP hR
  have hρ := o1pers3_rad_pos m i
  refine o1pers3_conn_of_allArm D hval (o1pers3In m i) (o1pers3Out m i) (fun z hz => ?_) (fun z hz hzO => ?_)
    (o1pers3_work_sub m i) (o1pers3_allArm_of_conn m hconn hi) hP hR
  · have := o1pers3_In_level m i hz
    exact (o1persN47_mem_obox_iff _ hρ z).mpr (by linarith)
  · have := o1pers3_Out_level m i hz
    rw [o1pers3_mem_menuOuterCl_iff] at hzO
    linarith

/-- **The connectors pass to the limit on the relaxed menu** (`o1pers_allArm_limit`, margin `ρ/16`). -/
theorem o1pers3_conn_limit {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (m : ℕ → RationalCube d) (C0 : ℝ≥0) (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k, MetricBallsBoundedInput (y k).B.toExtMetric)
    (hconnK : ∀ k, S11.B_ActualConnectorInput (y k).B.toExtMetric m (o1persMenuOuter m) (o1persMenuWork m)
      (fun i => (y k).bit i = true) C0)
    (hbB : MetricBallsBoundedInput yinf.B.toExtMetric) (hdB : LocalIntrinsicRationalDensityInput yinf.B.toExtMetric) :
    S11.B_ActualConnectorInput yinf.B.toExtMetric (o1pers3In m) (o1pers3Out m) (o1pers3Work m)
      (fun i => yinf.bit i = true) C0 := by
  intro i hi P R a b c e hP hR
  have hρ := o1pers3_rad_pos m i
  set x : Space d := HigherDimLFPP.ratPt (m i).1 with hx
  set ρ : ℝ := ((m i).2.1 : ℝ) with hρdef
  have hcr : ∀ z w : Space d, cubicalRadius (z - w) ≤ dist z w := fun z w => by
    rw [dist_eq_norm]; exact cubicalRadius_le_norm _
  have hA : S15.AllArmAnnulus yinf.B.toExtMetric {v | cubicalRadius (v - x) ≤ 7 / 8 * ρ}
      {v | cubicalRadius (v - x) < 9 / 4 * ρ} (o1pers3Work m i) univ (C0 : ℝ) := by
    refine o1pers_allArm_limit hconv hLen (fun k z => o1persN47_balls (hballs k) z) (o1persN47_balls hbB)
      (o1persN47_dens hdB) (hole' := (m i).openSet) (outer' := (o1persMenuOuter m i).closedSet)
      (buffer' := o1persMenuWork m i) (Kb := HigherDimLFPP.DGZ.cbox x (3 * ρ)) i
      (fun k hk => o1pers3_allArm_of_conn m (hconnK k) hk) hi
      (fun v hv => show cubicalRadius (v - x) < 9 / 4 * ρ by have : cubicalRadius (v - x) ≤ 7 / 8 * ρ := hv; linarith)
      (a₀ := ρ / 16) (by positivity) ?_ ?_ (HigherDimLQGMetric.DGZ.isCompact_cbox x (3 * ρ)) ?_
      (o1pers3_work_closure_sub m i)
    · intro w hw z hz
      have h1 : cubicalRadius (w - x) ≤ 7 / 8 * ρ := hw
      have h2 := cubicalRadius_sub_le z w x
      have h3 := hcr z w
      exact (o1persN47_mem_obox_iff x hρ z).mpr (by linarith)
    · intro w hw z hz hzO
      have h1 : ¬ cubicalRadius (w - x) < 9 / 4 * ρ := hw
      push Not at h1
      have h2 := cubicalRadius_sub_le w z x
      have h3 := hcr z w
      rw [cubicalRadius_sub_comm w z] at h2
      rw [o1pers3_mem_menuOuterCl_iff] at hzO
      linarith
    · intro v hv
      exact (o1persN47_mem_cbox_iff x (by positivity) v).mpr hv.2.le
  exact o1pers3_conn_of_allArm yinf.B.toExtMetric (t18wl_continuous_val_of_mbb yinf.B hbB) (o1pers3In m i)
    (o1pers3Out m i) (fun z hz => show cubicalRadius (z - x) ≤ 7 / 8 * ρ from (o1pers3_In_level m i hz).le)
    (fun z hz hzO => by
      have h1 : cubicalRadius (z - x) < 9 / 4 * ρ := hzO
      have h2 := o1pers3_Out_level m i hz
      linarith)
    subset_rfl hA hP hR

/-! ## §4. The annular density -/

/-- **A locally finite menu**: finitely many cubes of radius at least `ρ` with centre within `R` of any point. -/
def O1Pers3LocFin (m : ℕ → RationalCube d) : Prop :=
  ∀ (x : Space d) (ρ R : ℝ), 0 < ρ →
    {i | ρ ≤ ((m i).2.1 : ℝ) ∧ cubicalRadius (HigherDimLFPP.ratPt (m i).1 - x) ≤ R}.Finite

/-- **Bit-only annular density with a radius floor** for the relaxed menu: for every point, number and scale, `N`
annuli with bit `true`, of radius at least `φ x N r`, centre within `r` of `x`, whose relaxed hole contains `x`, whose
relaxed working sets lie in the cube of radius `r` about `x` and are pairwise disjoint. -/
def O1Pers3Dens (m : ℕ → RationalCube d) (φ : Space d → ℕ → ℝ → ℝ) (bit : ℕ → Bool) : Prop :=
  ∀ (x : Space d) (N : ℕ) (r : ℝ), 0 < r → ∃ ann : Fin N → ℕ,
    (∀ j, bit (ann j) = true) ∧ (∀ j, x ∈ (o1pers3In m (ann j)).openSet) ∧
    (∀ j, o1pers3Work m (ann j) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
    Pairwise (fun j l => Disjoint (o1pers3Work m (ann j)) (o1pers3Work m (ann l))) ∧
    ∀ j, φ x N r ≤ ((m (ann j)).2.1 : ℝ) ∧ cubicalRadius (HigherDimLFPP.ratPt (m (ann j)).1 - x) ≤ r

/-- **The annular density passes to the limit** (finitely many candidate annuli; bits eventually equal). -/
theorem o1pers3_dens_closed {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (m : ℕ → RationalCube d) (hm : O1Pers3LocFin m) (φ : Space d → ℕ → ℝ → ℝ)
    (hφ : ∀ x N r, 0 < r → 0 < φ x N r) (h : ∃ᶠ k in atTop, O1Pers3Dens m φ (y k).bit) :
    S11.B_AnnularDensityInput (o1pers3In m) (o1pers3Work m) (fun i => yinf.bit i = true) := by
  classical
  intro x N r hr
  set Cand : Set ℕ := {i | φ x N r ≤ ((m i).2.1 : ℝ) ∧
    cubicalRadius (HigherDimLFPP.ratPt (m i).1 - x) ≤ r} with hCand
  have hCfin : Cand.Finite := hm x (φ x N r) r (hφ x N r hr)
  set F : Set (Fin N → ℕ) := Set.pi univ fun _ => Cand with hF
  have hFfin : F.Finite := Set.Finite.pi fun _ => hCfin
  -- the geometric part of a candidate
  let G : (Fin N → ℕ) → Prop := fun ann => (∀ j, x ∈ (o1pers3In m (ann j)).openSet) ∧
    (∀ j, o1pers3Work m (ann j) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
    Pairwise (fun j l => Disjoint (o1pers3Work m (ann j)) (o1pers3Work m (ann l)))
  have hfr : ∃ᶠ k in atTop, ∃ ann ∈ F, G ann ∧ ∀ j, (y k).bit (ann j) = true := by
    refine h.mono fun k hk => ?_
    obtain ⟨ann, hbit, hin, hwork, hdisj, hrad⟩ := hk x N r hr
    exact ⟨ann, fun j _ => hrad j, ⟨hin, hwork, hdisj⟩, hbit⟩
  obtain ⟨ann, hann, hG, hfreq⟩ : ∃ ann ∈ F, G ann ∧ ∃ᶠ k in atTop, ∀ j, (y k).bit (ann j) = true := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ k in atTop, ∀ ann ∈ F, G ann → ¬ ∀ j, (y k).bit (ann j) = true := by
      refine (hFfin.eventually_all).mpr fun ann hann => ?_
      by_cases hg : G ann
      · exact (hno ann hann hg).mono fun k hk _ hb => by
          obtain ⟨j, hj⟩ := hk
          exact hj (hb j)
      · exact Filter.Eventually.of_forall fun k hG => absurd hG hg
    obtain ⟨k, ⟨ann, hann, hg, hb⟩, hk⟩ := (hfr.and_eventually hall).exists
    exact hk ann hann hg hb
  refine ⟨ann, fun j => ?_, hG.1, hG.2.1, hG.2.2⟩
  have hev := hconv.2.2.2.2 (ann j)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  show yinf.bit (ann j) = true
  rw [← hk2]
  exact hk1 j

/-! ## §5. The global marks -/

/-- **Witness data of the amplified Lemma 13.30 at unit scale**: `K` patterns of `N` regions, constants `a, L` per
region, a common ratio `c₀`, a finite rational menu of endpoint pairs (as the assembly's `O1N47bWitData`). -/
structure O1Pers3WitData (d N : ℕ) where
  K : ℕ
  Mreg : Fin K → Fin N → Set (Space d)
  a : Fin K → Fin N → ℝ
  L : Fin K → Fin N → ℝ
  c₀ : ℝ
  menu : Finset ((Fin d → ℚ) × (Fin d → ℚ))

/-- Good witness data: ratio `c₀ < c₁`, compact regions inside the unit trial shell, pairwise disjoint in each
pattern, `a > 0`, `L ≤ c₀ a`. -/
structure O1Pers3WitOK {N : ℕ} (c₁ : ℝ) (W : O1Pers3WitData d N) : Prop where
  c₀_lt : W.c₀ < c₁
  compact : ∀ s i, IsCompact (W.Mreg s i)
  a_pos : ∀ s i, 0 < W.a s i
  ratio : ∀ s i, W.L s i ≤ W.c₀ * W.a s i
  shell : ∀ s i, W.Mreg s i ⊆ o1pShell 1 (7 / 4)
  disj : ∀ s, Pairwise fun i j => Disjoint (W.Mreg s i) (W.Mreg s j)

/-- **Menu marks**: some pattern has, in each of its regions, a witness (13.22) with endpoints in the menu. -/
def O1Pers3Marks {N : ℕ} (W : O1Pers3WitData d N) (A B : LSCMetric (Space d)) : Prop :=
  ∃ s, ∀ i, ∃ w : O1Wit A B.toExtMetric (W.Mreg s i) (W.a s i) (W.L s i), (w.qm, w.qp) ∈ W.menu

/-- An explicit relaxation: `a' < a`, `L' > L`, `L' ≤ ((c₀ + c₁)/2) a'`, `a' > 0`. -/
theorem o1pers3_relax {a L c₀ c₁ : ℝ} (ha : 0 < a) (hL : L ≤ c₀ * a) (hc : c₀ < c₁) :
    ∃ a' L' : ℝ, 0 < a' ∧ a' < a ∧ L < L' ∧ L' ≤ (c₀ + c₁) / 2 * a' := by
  set c : ℝ := (c₀ + c₁) / 2 with hcdef
  have hgap : 0 < (c - c₀) * a := mul_pos (by rw [hcdef]; linarith) ha
  have hden : 0 < 2 * (|c| + 1) := by positivity
  set ε : ℝ := min (a / 2) ((c - c₀) * a / (2 * (|c| + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hgap hden)
  have hεa : ε ≤ a / 2 := min_le_left _ _
  have hε2 : ε * (2 * (|c| + 1)) ≤ (c - c₀) * a := (le_div_iff₀ hden).mp (min_le_right _ _)
  have habs : c * ε ≤ |c| * ε := mul_le_mul_of_nonneg_right (le_abs_self c) hε0.le
  refine ⟨a - ε, L + ε, by linarith, by linarith, by linarith, ?_⟩
  nlinarith

/-- **The global marks pass to the limit** (`O1CfgMarks`): infinitely many configurations with menu marks of the
same data give the limit `N` witnesses in disjoint shell regions with one ratio `< c₁`. -/
theorem o1pers3_marks_closed (p : Parameters) {N : ℕ} {W : O1Pers3WitData p.d N} {c₁ : ℝ}
    (hW : O1Pers3WitOK c₁ W) {y : ℕ → O1Cfg p.d} {yinf : O1Cfg p.d} (hconv : O1CfgConv y yinf)
    (h : ∃ᶠ k in atTop, O1Pers3Marks W (y k).A (y k).B) : O1CfgMarks p c₁ N yinf := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin W.K, ∃ᶠ k in atTop, ∀ i,
      ∃ w : O1Wit (y k).A (y k).B.toExtMetric (W.Mreg s i) (W.a s i) (W.L s i), (w.qm, w.qp) ∈ W.menu := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    have hall := Filter.eventually_all.2 hno
    obtain ⟨k, ⟨s, hk⟩, hk'⟩ := (h.and_eventually hall).exists
    exact hk' s hk
  choose a' L' ha'0 ha'a hLL' hL'c using fun i => o1pers3_relax (hW.a_pos s i) (hW.ratio s i) hW.c₀_lt
  refine ⟨W.Mreg s, a', L', (W.c₀ + c₁) / 2, by linarith [hW.c₀_lt], ha'0, hL'c, fun i v hv => ?_,
    hW.disj s, fun i => ?_⟩
  · exact ⟨v, hW.shell s i hv, by simp [t18o1Pt]⟩
  · obtain ⟨w, -⟩ := o1pers_wit_closed hconv (hW.compact s i) W.menu (hW.a_pos s i) (ha'a i) (hLL' i)
      (hs.mono fun k hk => hk i)
    exact ⟨w⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1pers3_IO
#print axioms PositiveQMetric.o1pers3_band
#print axioms PositiveQMetric.o1pers3_work_closure_sub
#print axioms PositiveQMetric.o1pers3_conn_of_allArm
#print axioms PositiveQMetric.o1pers3_allArm_of_conn
#print axioms PositiveQMetric.o1pers3_wide_conn
#print axioms PositiveQMetric.o1pers3_conn_limit
#print axioms PositiveQMetric.o1pers3_dens_closed
#print axioms PositiveQMetric.o1pers3_relax
#print axioms PositiveQMetric.o1pers3_marks_closed
