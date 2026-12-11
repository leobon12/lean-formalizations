import PositiveQMetric.S21.GoodTimeShells
import PositiveQMetric.S15.CoreExcessProps

/-!
# SV-21.3 with core terms: the additive good-time recurrence and its envelope

Blueprint SV-21.3 (paper p. 94–95, the paragraph after Lemma 13.43): "every
successful nested connector annulus … has `c_g T_in ≤ ε(T_out − T_in) + sY`,
hence `T_in ≤ [ε/(c_g+ε)] T_out + sY/(c_g+ε)` … For envelopes put
`q = ε/(c_g+ε)` and iterate the additive recurrence."

The canonical connector estimate with coefficient `ε/C` and additive core cost
`m = sY` is the event `S21SlackArmAnnulus E hole outer armSet U (ε/C) m` (local
form: arms in `armSet`, the closed outer box, connector cost measured by the
internal distance in the buffer `U`), a property of the canonical metric `E`
alone. With `m = 0` it follows from S15's `AllArmAnnulus`
(`s21_slackArm_of_allArm`); with `m = s·Y + δ`, `Y` S15's intrinsic local core
excess `localCoreExcess`, it is S15's (13.1) (`s21_slackArm_of_localCoreExcess`,
from `S15.shortcut_of_localCoreExcess`). The shell lemma trims the competitor's
arms to the closed outer box (last exit / first re-entry). The competitor enters only
deterministically (`E ≤ C D`, unit speed, and the good-time endpoint lower bound
of SV-21.2 with tolerance `α`, `c_g = C − α`).

* `s21_goodTime_shell_slack`: one annulus around a good point:
  `T_in ≤ q T_out + m/(c_g+ε)`;
* `s21_goodTime_nested_slack_bound`: nested annuli around a good point (radii
  `radius k`, outer ratio `≥ 1`): `T_{n+N} ≤ q^N L + Σ_{j<N} q^{N-1-j} m_{n+j}/(c_g+ε)`
  — the finite core envelope with terminal term `q^N L`, independent of the
  defect `Δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S15

/-- The canonical connector estimate with coefficient `c` and additive core cost
`m` (local form): any two crossing arms inside `armSet` (from the closed hole to
outside the open outer region) have points at `U`-internal distance at most
`c · (arm lengths) + m`. -/
def S21SlackArmAnnulus {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (hole outer armSet U : Set X) (c m : ℝ) : Prop :=
  ∀ (P Q : ℝ → X) (a b c' d : ℝ),
    D.IsCurve P a b → D.IsCurve Q c' d →
    ContinuousOn P (Icc a b) → ContinuousOn Q (Icc c' d) →
    D.len P a b < ∞ → D.len Q c' d < ∞ →
    MapsTo P (Icc a b) armSet → MapsTo Q (Icc c' d) armSet →
    P a ∈ hole → P b ∉ outer → Q c' ∈ hole → Q d ∉ outer →
      ∃ u ∈ Icc a b, ∃ v ∈ Icc c' d,
        internalEDist (D.pt '' U) (D.pt (P u)) (D.pt (Q v)) ≤
          ENNReal.ofReal c * (D.len P a b + D.len Q c' d) + ENNReal.ofReal m

/-- The slack event is antitone in the arm set: fewer admissible arms, fewer obligations. -/
theorem s21_slackArm_anti {X : Type*} [TopologicalSpace X] {D : ExtMetric X}
    {hole outer armSet armSet' U : Set X} {c m : ℝ} (hsub : armSet' ⊆ armSet)
    (h : S21SlackArmAnnulus D hole outer armSet U c m) :
    S21SlackArmAnnulus D hole outer armSet' U c m :=
  fun P Q a b c' d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    h P Q a b c' d h1 h2 h3 h4 h5 h6 (fun _ hx => hsub (h7 hx)) (fun _ hx => hsub (h8 hx))
      h9 h10 h11 h12

/-- A successful all-arm annulus gives the local slack event with zero core cost
(arms in any `armSet` inside the constraint, buffer `buffer ∩ constraint`). -/
theorem s21_slackArm_of_allArm {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    {hole outer buffer constraint armSet : Set X} {c : ℝ} (harm : armSet ⊆ constraint)
    (h : AllArmAnnulus D hole outer buffer constraint c) :
    S21SlackArmAnnulus D hole outer armSet (buffer ∩ constraint) c 0 := by
  intro P Q a b c' d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγK, hs, ht, hlen⟩ :=
    h P Q a b c' d h1 h2 h3 h4 h5 h6 (fun x hx => harm (h7 hx)) (fun x hx => harm (h8 hx))
      h9 h10 h11 h12
  refine ⟨u, hu, v, hv, ?_⟩
  rw [ENNReal.ofReal_zero, add_zero]
  have hint : internalEDist (D.pt '' (buffer ∩ constraint)) (D.pt (γ e)) (D.pt (γ f)) ≤
      D.len γ e f := internalEDist_le_curveLength hγ.1 hγ.2 fun t ht => ⟨γ t, hγK ht, rfl⟩
  rw [hs, ht] at hint
  exact hint.trans hlen

/-- **S15's (13.1) gives the local slack event** with core cost `s·Y + δ`, `Y` the
intrinsic local core excess of the canonical metric on the arm set (any `δ > 0`). -/
theorem s21_slackArm_of_localCoreExcess {d : ℕ} (E : ExtMetric (Space d))
    (hval : Continuous E.val) {hole outer armSet U : Set (Space d)} (hKU : armSet ⊆ U)
    {c s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hY : localCoreExcess (localRho E U) armSet hole outer c s ≠ ⊤) :
    S21SlackArmAnnulus E hole outer armSet U c
      (s * (localCoreExcess (localRho E U) armSet hole outer c s).toReal + δ) := by
  intro P Q a b c' d hP hQ _ _ hfP hfQ hKP hKQ hPa hPb hQc hQd
  have h := shortcut_of_localCoreExcess E hval hKU (ε := c) hs hP hQ hfP hfQ hKP hKQ hPa hPb
    hQc hQd
  set Y := localCoreExcess (localRho E U) armSet hole outer c s with hYdef
  set RHS := ENNReal.ofReal c * (E.len P a b + E.len Q c' d) + ENNReal.ofReal s * Y with hRHS
  have hfin : RHS ≠ ⊤ := by
    rw [hRHS]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfP.ne, hfQ.ne⟩), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY⟩
  have hlt : (⨅ (t : Icc a b) (t' : Icc c' d),
      internalEDist (E.pt '' U) (E.pt (P t)) (E.pt (Q t'))) < RHS + ENNReal.ofReal δ :=
    h.trans_lt (ENNReal.lt_add_right hfin (by positivity))
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
  obtain ⟨t', ht'⟩ := iInf_lt_iff.mp ht
  refine ⟨t, t.2, t', t'.2, ht'.le.trans (le_of_eq ?_)⟩
  rw [hRHS, add_assoc, ENNReal.ofReal_add (by positivity) hδ.le, ENNReal.ofReal_mul hs.le,
    ENNReal.ofReal_toReal hY]

/-- **SV-21.3, one annulus with core cost at a good time.** The arms are trimmed
to the closed outer box (last exit before the inner visits, first exit after
them), so only the local slack event is used. -/
theorem s21_goodTime_shell_slack {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε r R τ m : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (x : Space d) (hrR : r < R) (hτin : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x r)
    (U : Set (Space d)) (hUK : U ⊆ K)
    (hsuccess : S21SlackArmAnnulus E (HigherDimLFPP.DGZ.cbox x r)
      (HigherDimLFPP.DGZ.obox x R)
      ((HigherDimLFPP.DGZ.cbox x R \ HigherDimLFPP.DGZ.obox x r) ∩ K) U (ε / C) m)
    (hstart : (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x R)
    (hend : (P L : Space d) ∉ HigherDimLFPP.DGZ.obox x R) :
    visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x r) ≤
      ε / (C - α + ε) * visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x R) +
        m / (C - α + ε) := by
  classical
  set Pc : ℝ → Space d := fun t => (P t : Space d) with hPc
  have hcg : 0 < C - α := sub_pos.mpr hα
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR.le
  have hrin : HigherDimLFPP.DGZ.cbox x r ⊆ HigherDimLFPP.DGZ.obox x R :=
    fun y hy i => (hy i).trans_lt hrR
  have hin : (visitTimes Pc L (HigherDimLFPP.DGZ.cbox x r)).Nonempty := ⟨τ, hτ, hτin⟩
  have hout : (visitTimes Pc L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
    hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
  obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
  obtain ⟨s, t, hs, ht, hst, hspanIn, hlastIn⟩ := visitSpan_attained hambient
    (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
  have hsτ : s ≤ τ := (hlastIn τ ⟨hτ, hτin⟩).1
  have hτt : τ ≤ t := (hlastIn τ ⟨hτ, hτin⟩).2
  have has : a ≤ s := (hlastOut s ⟨hs.1, hnest hs.2⟩).1
  have htb : t ≤ b := (hlastOut t ⟨ht.1, hnest ht.2⟩).2
  have hclosure : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
      (HigherDimLFPP.DGZ.isClosed_cbox x R)
  have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
    (HigherDimLFPP.DGZ.isOpen_obox x R) ⟨ha.1.1, hab, hb.1.2⟩
    hstart hend (fun u hu hPu => hlastOut u ⟨hu, hclosure hPu⟩)
  have hPa : Pc a ∉ HigherDimLFPP.DGZ.obox x R := havoid.1 a ⟨ha.1.1, le_rfl⟩
  have hPb : Pc b ∉ HigherDimLFPP.DGZ.obox x R := havoid.2 b ⟨le_rfl, hb.1.2⟩
  have hPs : Pc s ∈ HigherDimLFPP.DGZ.obox x R := hrin hs.2
  have hPt : Pc t ∈ HigherDimLFPP.DGZ.obox x R := hrin ht.2
  -- trimming: the last exit `a'` before `s` and the first exit `b'` after `t`
  set S₁ := Icc a s ∩ Pc ⁻¹' (HigherDimLFPP.DGZ.obox x R)ᶜ with hS₁
  have hS₁c : IsClosed S₁ := (hambient.mono (Icc_subset_Icc ha.1.1 hs.1.2)).preimage_isClosed_of_isClosed
    isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox x R).isClosed_compl
  have hS₁ne : S₁.Nonempty := ⟨a, ⟨le_rfl, has⟩, hPa⟩
  have hS₁bdd : BddAbove S₁ := ⟨s, fun u hu => hu.1.2⟩
  set a' := sSup S₁ with ha'
  have ha'mem : a' ∈ S₁ := hS₁c.csSup_mem hS₁ne hS₁bdd
  have haa' : a ≤ a' := ha'mem.1.1
  have ha's : a' < s := lt_of_le_of_ne ha'mem.1.2 fun h => ha'mem.2 (h ▸ hPs)
  have hinside₁ : ∀ u ∈ Ioc a' s, Pc u ∈ HigherDimLFPP.DGZ.obox x R := by
    intro u hu
    by_contra hno
    exact absurd (le_csSup hS₁bdd ⟨⟨haa'.trans hu.1.le, hu.2⟩, hno⟩) (not_le.mpr hu.1)
  set S₂ := Icc t b ∩ Pc ⁻¹' (HigherDimLFPP.DGZ.obox x R)ᶜ with hS₂
  have hS₂c : IsClosed S₂ := (hambient.mono (Icc_subset_Icc ht.1.1 hb.1.2)).preimage_isClosed_of_isClosed
    isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox x R).isClosed_compl
  have hS₂ne : S₂.Nonempty := ⟨b, ⟨htb, le_rfl⟩, hPb⟩
  have hS₂bdd : BddBelow S₂ := ⟨t, fun u hu => hu.1.1⟩
  set b' := sInf S₂ with hb'
  have hb'mem : b' ∈ S₂ := hS₂c.csInf_mem hS₂ne hS₂bdd
  have hb'b : b' ≤ b := hb'mem.1.2
  have htb' : t < b' := lt_of_le_of_ne hb'mem.1.1 fun h => hb'mem.2 (h ▸ hPt)
  have hinside₂ : ∀ u ∈ Ico t b', Pc u ∈ HigherDimLFPP.DGZ.obox x R := by
    intro u hu
    by_contra hno
    exact absurd (csInf_le hS₂bdd ⟨⟨hu.1, hu.2.le.trans hb'b⟩, hno⟩) (not_le.mpr hu.2)
  -- the trimmed arms stay in the closed outer box
  have hbox₁ : ∀ u ∈ Icc a' s, Pc u ∈ HigherDimLFPP.DGZ.cbox x R := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]
      apply hclosure
      have hcw : ContinuousWithinAt Pc (Ioo a' s) a' :=
        (hambient a' ⟨ha.1.1.trans haa', ha'mem.1.2.trans hs.1.2⟩).mono
          (fun w hw => ⟨ha.1.1.trans (haa'.trans hw.1.le), hw.2.le.trans hs.1.2⟩)
      haveI : (𝓝[Ioo a' s] a').NeBot := left_nhdsWithin_Ioo_neBot ha's
      exact mem_closure_of_tendsto hcw
        (eventually_nhdsWithin_of_forall fun w hw => hinside₁ w ⟨hw.1, hw.2.le⟩)
    · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hinside₁ u ⟨h, hu.2⟩)
  have hbox₂ : ∀ u ∈ Icc t b', Pc u ∈ HigherDimLFPP.DGZ.cbox x R := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]
      apply hclosure
      have hcw : ContinuousWithinAt Pc (Ioo t b') b' :=
        (hambient b' ⟨ht.1.1.trans hb'mem.1.1, hb'b.trans hb.1.2⟩).mono
          (fun w hw => ⟨ht.1.1.trans hw.1.le, hw.2.le.trans (hb'b.trans hb.1.2)⟩)
      haveI : (𝓝[Ioo t b'] b').NeBot := right_nhdsWithin_Ioo_neBot htb'
      exact mem_closure_of_tendsto hcw
        (eventually_nhdsWithin_of_forall fun w hw => hinside₂ w ⟨hw.1.le, hw.2⟩)
    · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hinside₂ u ⟨hu.1, h⟩)
  have hCE' : ∀ x y, E (x, y) ≤ ((C.toNNReal : ℝ≥0) : ℝ≥0∞) * D (x, y) := by
    intro x y; simpa [ENNReal.ofReal] using hCE x y
  have hLip := ExtMetric.lipschitz_identity_of_dist_le hCE'
  have hEcont : ContinuousOn (E.pt ∘ Pc) (Icc 0 L) :=
    hLip.continuous.comp_continuousOn hP.2
  let Q : ℝ → Space d := fun u => Pc (a' + s - u)
  have hmaps : MapsTo (fun u => a' + s - u) (Icc a' s) (Icc a' s) := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have hsub₁ : Icc a' s ⊆ Icc 0 L := Icc_subset_Icc (ha.1.1.trans haa') hs.1.2
  have hsub₂ : Icc t b' ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 (hb'b.trans hb.1.2)
  have hQE : E.IsCurve Q a' s := ⟨ha's.le, (hEcont.mono hsub₁).comp (by fun_prop) hmaps⟩
  have hQa : ContinuousOn Q (Icc a' s) := (hambient.mono hsub₁).comp (by fun_prop) hmaps
  have hlenD (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ L) :
      D.len Pc u w = ENNReal.ofReal (w - u) :=
    curveLength_of_hasUnitSpeedOn hunit ⟨hu, huw.trans hw⟩ ⟨hu.trans huw, hw⟩
  have hlenE (u w : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ L) :
      E.len Pc u w ≤ ENNReal.ofReal (C * (w - u)) := by
    calc E.len Pc u w ≤ ENNReal.ofReal C * D.len Pc u w :=
          ExtMetric.len_le_mul_of_dist_le hCE Pc u w
      _ = ENNReal.ofReal (C * (w - u)) := by
          rw [hlenD u w hu huw hw, ENNReal.ofReal_mul hC.le]
  have hlenQ : E.len Q a' s = E.len Pc a' s := E.len_reverse Pc ha's.le
  have hEQ : E.len Q a' s ≤ ENNReal.ofReal (C * (s - a')) := by
    rw [hlenQ]; exact hlenE a' s (ha.1.1.trans haa') ha's.le hs.1.2
  have hEout : E.len Pc t b' ≤ ENNReal.ofReal (C * (b' - t)) :=
    hlenE t b' ht.1.1 htb'.le (hb'b.trans hb.1.2)
  have hQstart : Q a' ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [Q] using hs.2
  have hQend : Q s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [Q] using ha'mem.2
  -- the trimmed arms avoid the open inner box (first and last inner visits)
  have hann₁ : ∀ u ∈ Icc a' s, Pc u ∉ HigherDimLFPP.DGZ.obox x r := by
    intro u hu hmem
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h] at hmem
      have hcw : ContinuousWithinAt Pc (Ioo a' s) s :=
        (hambient s ⟨ha.1.1.trans (haa'.trans ha's.le), hs.1.2⟩).mono
          (fun w hw => ⟨ha.1.1.trans (haa'.trans hw.1.le), hw.2.le.trans hs.1.2⟩)
      haveI : (𝓝[Ioo a' s] s).NeBot := right_nhdsWithin_Ioo_neBot ha's
      have hev : ∀ᶠ w in 𝓝[Ioo a' s] s, Pc w ∈ HigherDimLFPP.DGZ.obox x r :=
        hcw.eventually_mem ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds hmem)
      obtain ⟨w, hw, hwin⟩ := (hev.and self_mem_nhdsWithin).exists
      have h1 := (hlastIn w ⟨⟨ha.1.1.trans (haa'.trans hwin.1.le), hwin.2.le.trans hs.1.2⟩,
        HigherDimLFPP.DGZ.obox_subset_cbox x r hw⟩).1
      linarith [hwin.2]
    · have h1 := (hlastIn u ⟨⟨ha.1.1.trans (haa'.trans hu.1), h.le.trans hs.1.2⟩,
        HigherDimLFPP.DGZ.obox_subset_cbox x r hmem⟩).1
      linarith
  have hann₂ : ∀ u ∈ Icc t b', Pc u ∉ HigherDimLFPP.DGZ.obox x r := by
    intro u hu hmem
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h] at hmem
      have hcw : ContinuousWithinAt Pc (Ioo t b') t :=
        (hambient t ⟨ht.1.1, htb'.le.trans (hb'b.trans hb.1.2)⟩).mono
          (fun w hw => ⟨ht.1.1.trans hw.1.le, hw.2.le.trans (hb'b.trans hb.1.2)⟩)
      haveI : (𝓝[Ioo t b'] t).NeBot := left_nhdsWithin_Ioo_neBot htb'
      have hev : ∀ᶠ w in 𝓝[Ioo t b'] t, Pc w ∈ HigherDimLFPP.DGZ.obox x r :=
        hcw.eventually_mem ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds hmem)
      obtain ⟨w, hw, hwin⟩ := (hev.and self_mem_nhdsWithin).exists
      have h1 := (hlastIn w ⟨⟨ht.1.1.trans hwin.1.le, hwin.2.le.trans (hb'b.trans hb.1.2)⟩,
        HigherDimLFPP.DGZ.obox_subset_cbox x r hw⟩).2
      linarith [hwin.1]
    · have h1 := (hlastIn u ⟨⟨ht.1.1.trans h.le, hu.2.trans (hb'b.trans hb.1.2)⟩,
        HigherDimLFPP.DGZ.obox_subset_cbox x r hmem⟩).2
      linarith
  have hQmaps : MapsTo Q (Icc a' s)
      ((HigherDimLFPP.DGZ.cbox x R \ HigherDimLFPP.DGZ.obox x r) ∩ K) := fun w hw =>
    ⟨⟨hbox₁ _ (hmaps hw), hann₁ _ (hmaps hw)⟩, (P (a' + s - w)).2⟩
  have hPmaps : MapsTo Pc (Icc t b')
      ((HigherDimLFPP.DGZ.cbox x R \ HigherDimLFPP.DGZ.obox x r) ∩ K) := fun w hw =>
    ⟨⟨hbox₂ w hw, hann₂ w hw⟩, (P w).2⟩
  obtain ⟨u, hu, v, hv, hconn⟩ :=
    hsuccess Q Pc a' s t b' hQE ⟨htb'.le, hEcont.mono hsub₂⟩ hQa (hambient.mono hsub₂)
      (hEQ.trans_lt ENNReal.ofReal_lt_top) ((hEout).trans_lt ENNReal.ofReal_lt_top)
      hQmaps hPmaps hQstart hQend ht.2 hb'mem.2
  set u₀ := a' + s - u with hu₀
  have hu₀a : a' ≤ u₀ := by linarith [hu.2]
  have hu₀s : u₀ ≤ s := by linarith [hu.1]
  have hint : E.internal K (P u₀, P v) ≤
      internalEDist (E.pt '' U) (E.pt (Q u)) (E.pt (Pc v)) :=
    internalEDist_anti (Set.image_mono hUK) _ _
  have hupper : E.internal K (P u₀, P v) ≤
      ENNReal.ofReal (ε * ((s - a') + (b' - t)) + m) := by
    calc E.internal K (P u₀, P v) ≤ internalEDist (E.pt '' U) (E.pt (Q u)) (E.pt (Pc v)) := hint
      _ ≤ ENNReal.ofReal (ε / C) * (E.len Q a' s + E.len Pc t b') + ENNReal.ofReal m := hconn
      _ ≤ ENNReal.ofReal (ε / C) * (ENNReal.ofReal (C * (s - a')) +
            ENNReal.ofReal (C * (b' - t))) + ENNReal.ofReal m := by gcongr
      _ = ENNReal.ofReal (ε * ((s - a') + (b' - t)) + m) := by
          have h1 : 0 ≤ C * (s - a') := mul_nonneg hC.le (by linarith)
          have h2 : 0 ≤ C * (b' - t) := mul_nonneg hC.le (by linarith)
          rw [← ENNReal.ofReal_add h1 h2,
            ← ENNReal.ofReal_mul (div_nonneg hε hC.le),
            ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hε hC.le) (add_nonneg h1 h2)) hm]
          congr 1
          field_simp
  have hlower := goodTime_endpoint_lower E K P
    (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) hτ hgood
    (ha.1.1.trans (haa'.trans hu₀a)) (hu₀s.trans hsτ) (hτt.trans hv.1)
    (hv.2.trans (hb'b.trans hb.1.2))
  have hreal : (E.internal K (P u₀, P v)).toReal ≤ ε * ((s - a') + (b' - t)) + m := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rwa [ENNReal.toReal_ofReal (by nlinarith)] at h
  have hkey : (C - α) * (t - s) ≤ ε * ((b - a) - (t - s)) + m := by
    have h1 : (C - α) * (t - s) ≤ (C - α) * (v - u₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hv.1]) hcg.le
    nlinarith
  rw [hspanIn, hspanOut, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **SV-21.3, nested annuli with core costs at a good time**: the finite core
envelope `T_{n+N} ≤ q^N L + Σ_{j<N} q^{N-1-j} m_{n+j}/(c_g+ε)`. -/
theorem s21_goodTime_nested_slack_bound {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε outerRatio τ : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hratio : 1 < outerRatio)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 < radius k)
    (hnested : ∀ k, outerRatio * radius (k + 1) ≤ radius k)
    (buffer : ℕ → Set (Space d)) (hbufK : ∀ k, buffer k ⊆ K)
    (m : ℕ → ℝ) (hm : ∀ k, 0 ≤ m k) (n N : ℕ)
    (hsuccess : ∀ j < N, S21SlackArmAnnulus E (HigherDimLFPP.DGZ.cbox x (radius (n + j)))
      (HigherDimLFPP.DGZ.obox x (outerRatio * radius (n + j)))
      ((HigherDimLFPP.DGZ.cbox x (outerRatio * radius (n + j)) \
        HigherDimLFPP.DGZ.obox x (radius (n + j))) ∩ K) (buffer (n + j)) (ε / C)
      (m (n + j)))
    (hendpoints : ∀ j < N,
      (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius (n + j)) ∧
      (P L : Space d) ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius (n + j)))
    (hτin : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x (radius (n + N))) :
    visitSpan (fun t => (P t : Space d)) L (HigherDimLFPP.DGZ.cbox x (radius (n + N))) ≤
      (ε / (C - α + ε)) ^ N * L +
        ∑ j ∈ Finset.range N, (ε / (C - α + ε)) ^ (N - 1 - j) * (m (n + j) / (C - α + ε)) := by
  classical
  set Pc : ℝ → Space d := fun t => (P t : Space d)
  set q := ε / (C - α + ε) with hqdef
  have hq : 0 ≤ q := div_nonneg hε (by linarith)
  have hanti : ∀ k j, k ≤ j → radius j ≤ radius k := by
    intro k j hkj
    induction hkj with
    | refl => exact le_rfl
    | @step i _ ih =>
      have h1 : radius (i + 1) ≤ outerRatio * radius (i + 1) := by nlinarith [(hradius (i + 1)).le]
      exact (h1.trans (hnested i)).trans ih
  have hinside (k : ℕ) : radius k ≤ outerRatio * radius k := by nlinarith [(hradius k).le]
  have hinside' (k : ℕ) : radius k < outerRatio * radius k := by nlinarith [hradius k]
  let T : ℕ → ℝ := fun j => visitSpan Pc L
    (HigherDimLFPP.DGZ.cbox x (outerRatio * radius (n + j)))
  let a : ℕ → ℝ := fun j => if j < N then q else 1
  let H : ℕ → ℝ := fun j => if j < N then m (n + j) / (C - α + ε) else 0
  have ha : ∀ j, 0 ≤ a j := fun j => by
    simp only [a]; split_ifs <;> linarith
  have hstep : ∀ j, T (j + 1) ≤ a j * T j + H j := by
    intro j
    have hmon : T (j + 1) ≤ visitSpan Pc L (HigherDimLFPP.DGZ.cbox x (radius (n + j))) :=
      visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono
        (by simpa [Nat.add_assoc] using hnested (n + j)))
    by_cases hj : j < N
    · simp only [a, H, if_pos hj]
      have hτj : (P τ : Space d) ∈ HigherDimLFPP.DGZ.cbox x (radius (n + j)) :=
        HigherDimLQGMetric.DGZ.cbox_mono (hanti _ _ (by omega)) hτin
      exact hmon.trans (s21_goodTime_shell_slack D E K P hC hα hε (hm (n + j)) hCE hP hunit
        hambient hτ hgood x (hinside' (n + j)) hτj (buffer (n + j)) (hbufK (n + j)) (hsuccess j hj)
        (hendpoints j hj).1 (hendpoints j hj).2)
    · simp only [a, H, if_neg hj, one_mul, add_zero]
      exact hmon.trans (visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + j))))
  have hiter := variable_affine_iterate ha hstep N
  have hprod : ∏ i ∈ Finset.range N, a i = q ^ N := by
    calc ∏ i ∈ Finset.range N, a i = ∏ _i ∈ Finset.range N, q :=
          Finset.prod_congr rfl (fun i hi => by simp only [a, if_pos (Finset.mem_range.mp hi)])
      _ = q ^ N := by rw [Finset.prod_const, Finset.card_range]
  have hprod' : ∀ j ∈ Finset.range N, ∏ i ∈ Finset.Ico (j + 1) N, a i = q ^ (N - 1 - j) := by
    intro j hj
    calc ∏ i ∈ Finset.Ico (j + 1) N, a i = ∏ _i ∈ Finset.Ico (j + 1) N, q :=
          Finset.prod_congr rfl (fun i hi => by simp only [a, if_pos (Finset.mem_Ico.mp hi).2])
      _ = q ^ (N - 1 - j) := by
          rw [Finset.prod_const, Nat.card_Ico]
          congr 1
          omega
  have hsum : ∑ j ∈ Finset.range N, (∏ i ∈ Finset.Ico (j + 1) N, a i) * H j =
      ∑ j ∈ Finset.range N, q ^ (N - 1 - j) * (m (n + j) / (C - α + ε)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hprod' j hj]
    simp only [H, if_pos (Finset.mem_range.mp hj)]
  rw [hprod, hsum] at hiter
  have hT0 : T 0 ≤ L := visitSpan_le Pc hP.1 _
  have hqN : 0 ≤ q ^ N := pow_nonneg hq N
  calc visitSpan Pc L (HigherDimLFPP.DGZ.cbox x (radius (n + N)))
      ≤ T N := visitSpan_mono Pc L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + N)))
    _ ≤ q ^ N * T 0 + ∑ j ∈ Finset.range N, q ^ (N - 1 - j) * (m (n + j) / (C - α + ε)) :=
        hiter
    _ ≤ q ^ N * L + ∑ j ∈ Finset.range N, q ^ (N - 1 - j) * (m (n + j) / (C - α + ε)) := by
        gcongr

end PositiveQMetric

#print axioms PositiveQMetric.s21_slackArm_anti
#print axioms PositiveQMetric.s21_slackArm_of_allArm
#print axioms PositiveQMetric.s21_slackArm_of_localCoreExcess
#print axioms PositiveQMetric.s21_goodTime_shell_slack
#print axioms PositiveQMetric.s21_goodTime_nested_slack_bound
