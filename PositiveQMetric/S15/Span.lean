import PositiveQMetric.Metric.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import GaussianLQG.LQG.Localization.Tail
import GMCTilings.GMC.BallNeg
import PositiveQMetric.S12.BoundaryMomentNumerics
import PositiveQMetric.S15.Inputs
import PositiveQMetric.S15.Affine
import PositiveQMetric.S15.GeometryInputs
import HigherDimLQGMetric.Sec8b.CollectorWindow
import Mathlib.Tactic

/-!
# Closed-region visit spans and annular contraction

SV-15.12–SV-15.13, Lemma 13.13, paper text lines 3398–3422.
Time is weighted arclength. The span is the interval between the first and
last visits, with the explicitly prescribed value zero when there is no visit.
The underlying distance and path length are the project's actual extended
metric and variation length, rather than a second finite metric model.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open LQGMetric.MetricGeometry HigherDimLQGMetric

variable {X : Type*}

/-- Times at which an arclength-parameterized path visits a spatial region. -/
def visitTimes (P : ℝ → X) (L : ℝ) (K : Set X) : Set ℝ :=
  Icc 0 L ∩ P ⁻¹' K

/-- First-to-last visit span; an unvisited region has span zero. -/
def visitSpan (P : ℝ → X) (L : ℝ) (K : Set X) : ℝ :=
  by classical exact
    if (visitTimes P L K).Nonempty then sSup (visitTimes P L K) - sInf (visitTimes P L K)
    else 0

theorem visitTimes_bddBelow (P : ℝ → X) (L : ℝ) (K : Set X) :
    BddBelow (visitTimes P L K) := ⟨0, fun _ ht => ht.1.1⟩

theorem visitTimes_bddAbove (P : ℝ → X) (L : ℝ) (K : Set X) :
    BddAbove (visitTimes P L K) := ⟨L, fun _ ht => ht.1.2⟩

theorem visitSpan_nonneg (P : ℝ → X) (L : ℝ) (K : Set X) :
    0 ≤ visitSpan P L K := by
  unfold visitSpan
  split_ifs with h
  · exact sub_nonneg.mpr (csInf_le_csSup h (visitTimes_bddBelow P L K)
      (visitTimes_bddAbove P L K))
  · exact le_rfl

theorem visitSpan_le (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (K : Set X) :
    visitSpan P L K ≤ L := by
  unfold visitSpan
  split_ifs with h
  · have hsup : sSup (visitTimes P L K) ≤ L :=
      csSup_le h fun _ ht => ht.1.2
    have hinf : 0 ≤ sInf (visitTimes P L K) :=
      le_csInf h fun _ ht => ht.1.1
    linarith
  · exact hL

theorem visitSpan_mono (P : ℝ → X) (L : ℝ) {K H : Set X} (hKH : K ⊆ H) :
    visitSpan P L K ≤ visitSpan P L H := by
  have hsub : visitTimes P L K ⊆ visitTimes P L H :=
    fun _ ht => ⟨ht.1, hKH ht.2⟩
  by_cases hK : (visitTimes P L K).Nonempty
  · have hH := hK.mono hsub
    rw [visitSpan, ite_eq_left hK, visitSpan, ite_eq_left hH]
    have hsup := csSup_le_csSup (visitTimes_bddAbove P L H) hK hsub
    have hinf := csInf_le_csInf (visitTimes_bddBelow P L H) hK hsub
    linarith
  · rw [visitSpan, ite_eq_right hK]
    exact visitSpan_nonneg P L H

/-- Closed visits of a continuous path attain their first and last times. -/
theorem visitSpan_attained [TopologicalSpace X] {P : ℝ → X} {L : ℝ} {K : Set X}
    (hP : ContinuousOn P (Icc 0 L)) (hK : IsClosed K)
    (hvisit : (visitTimes P L K).Nonempty) :
    ∃ a b : ℝ, a ∈ visitTimes P L K ∧ b ∈ visitTimes P L K ∧ a ≤ b ∧
      visitSpan P L K = b - a ∧
      ∀ t ∈ visitTimes P L K, a ≤ t ∧ t ≤ b := by
  have hclosed : IsClosed (visitTimes P L K) :=
    hP.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hc : IsCompact (visitTimes P L K) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  refine ⟨_, _, hc.sInf_mem hvisit, hc.sSup_mem hvisit,
    csInf_le_csSup hvisit hc.bddBelow hc.bddAbove, ?_, ?_⟩
  · simp only [visitSpan, ite_eq_left hvisit]
  · intro t ht
    exact ⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩

/-- The exact single-annulus contraction factor in Lemma 13.13. -/
def shellContraction (lower upper coefficient : ℝ) : ℝ :=
  upper * coefficient / (lower + upper * coefficient)

theorem shellContraction_bounds {lower upper coefficient : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hcoefficient : 0 ≤ coefficient) :
    0 ≤ shellContraction lower upper coefficient ∧
      shellContraction lower upper coefficient < 1 := by
  have hprod := mul_nonneg hupper hcoefficient
  have hden : 0 < lower + upper * coefficient := by linarith
  exact ⟨div_nonneg hprod hden.le,
    (div_lt_one hden).mpr (by linarith)⟩

/-- Rearrangement after the all-arm shortcut has been bounded. No positivity
of the connector coefficient is needed; zero gives the exact zero span. -/
theorem shell_span_contraction {lower upper coefficient inner outer : ℝ}
    (hlower : 0 < lower)
    (hshortcut : lower * inner ≤ upper * coefficient * (outer - inner))
    (hupper : 0 ≤ upper) (hcoefficient : 0 ≤ coefficient) :
    inner ≤ shellContraction lower upper coefficient * outer := by
  have hprod := mul_nonneg hupper hcoefficient
  have hden : 0 < lower + upper * coefficient := by linarith
  rw [shellContraction, div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith

/-- The exact speed formula determines every subinterval length, using the
existing partition-supremum characterization of actual metric length. -/
theorem len_eq_of_arclength_geodesic (G : ExtMetric X) {P : ℝ → X} {L : ℝ}
    (hspeed : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L,
      G (P u, P v) = ENNReal.ofReal |u - v|)
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ L) :
    G.len P a b = ENNReal.ofReal (b - a) := by
  rw [ExtMetric.len, ← curveLengthWith_edist]
  change partitionSup (fun u v => G (P u, P v)) a b = _
  have hcongr : partitionSup (fun u v => G (P u, P v)) a b =
      partitionSup (fun u v : ℝ => edist u v) a b := by
    apply partitionSup_congr
    intro u v hau huv hvb
    rw [hspeed u ⟨ha.trans hau, (huv.trans hvb).trans hb⟩
      v ⟨(ha.trans hau).trans huv, hvb.trans hb⟩,
      edist_dist, Real.dist_eq]
  rw [hcongr]
  change curveLengthWith edist (id : ℝ → ℝ) a b = _
  rw [curveLengthWith_edist]
  exact eVariationOn_id_Icc a b

/-- The metric-geometric shortcut behind the single-shell estimate. The two
crossing arms are the actual outer-to-inner path pieces. The all-arm input
supplies an actual connector between points on those pieces, with its original
length bound. Weight comparison and geodesicity yield the stated contraction. -/
theorem shell_contraction_of_actual_connector (D : ExtMetric X)
    (w : X → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper coefficient L a u s t v b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hcoefficient : 0 ≤ coefficient)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (P : ℝ → X) (hP : D.IsCurve P 0 L)
    (ha : 0 ≤ a) (hau : a ≤ u) (hus : u ≤ s) (hst : s ≤ t)
    (htv : t ≤ v) (hvb : v ≤ b) (hb : b ≤ L)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|)
    (connector : ℝ → X) (c d : ℝ) (hconnector : D.IsCurve connector c d)
    (hsource : connector c = P u) (htarget : connector d = P v)
    (hlen : D.len connector c d ≤ ENNReal.ofReal coefficient *
      (D.len P a s + D.len P t b)) :
    t - s ≤ shellContraction lower upper coefficient * (b - a) := by
  let G := D.weighted w hw hpos
  have has : a ≤ s := hau.trans hus
  have htb : t ≤ b := htv.trans hvb
  have hsub₁ : Icc a s ⊆ Icc 0 L := Icc_subset_Icc ha ((hst.trans htb).trans hb)
  have hsub₂ : Icc t b ⊆ Icc 0 L := Icc_subset_Icc ((ha.trans has).trans hst) hb
  have harmlow : ENNReal.ofReal lower * (D.len P a s + D.len P t b) ≤
      ENNReal.ofReal ((s - a) + (b - t)) := by
    rw [mul_add, ENNReal.ofReal_add (sub_nonneg.mpr has) (sub_nonneg.mpr htb)]
    apply add_le_add
    · calc
        ENNReal.ofReal lower * D.len P a s ≤ D.weightedLen w P a s :=
          ofReal_mul_curveLength_le_weightedLength has (fun z _ => hlo (P z))
        _ = G.len P a s := (D.len_weighted w hw hpos (hP.2.mono hsub₁)).symm
        _ = ENNReal.ofReal (s - a) := len_eq_of_arclength_geodesic G hspeed ha has
          ((hst.trans htb).trans hb)
    · calc
        ENNReal.ofReal lower * D.len P t b ≤ D.weightedLen w P t b :=
          ofReal_mul_curveLength_le_weightedLength htb (fun z _ => hlo (P z))
        _ = G.len P t b := (D.len_weighted w hw hpos (hP.2.mono hsub₂)).symm
        _ = ENNReal.ofReal (b - t) := len_eq_of_arclength_geodesic G hspeed
          ((ha.trans has).trans hst) htb hb
  have hmiddle : ENNReal.ofReal (t - s) ≤ G (P u, P v) := by
    rw [hspeed u ⟨ha.trans hau, ((hus.trans hst).trans htb).trans hb⟩
      v ⟨((ha.trans has).trans hst).trans htv, hvb.trans hb⟩,
      abs_of_nonpos (sub_nonpos.mpr ((hus.trans hst).trans htv)), neg_sub]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hconnector_bound : G (P u, P v) ≤ ENNReal.ofReal upper *
      (ENNReal.ofReal coefficient * (D.len P a s + D.len P t b)) := by
    rw [← hsource, ← htarget]
    exact (D.weightedDistOn_le_weightedLen w univ hconnector
      (fun _ _ => mem_univ _)).trans
      ((weightedLength_le_ofReal_mul_curveLength (P := D.pt ∘ connector)
        (w := w ∘ D.val) (fun z _ => hhi (connector z))).trans
        (mul_le_mul' le_rfl hlen))
  have hnum : ENNReal.ofReal lower * ENNReal.ofReal (t - s) ≤
      (ENNReal.ofReal upper * ENNReal.ofReal coefficient) *
        ENNReal.ofReal ((s - a) + (b - t)) := by
    calc
      _ ≤ ENNReal.ofReal lower * (ENNReal.ofReal upper *
          (ENNReal.ofReal coefficient * (D.len P a s + D.len P t b))) :=
        mul_le_mul' le_rfl (hmiddle.trans hconnector_bound)
      _ = (ENNReal.ofReal upper * ENNReal.ofReal coefficient) *
          (ENNReal.ofReal lower * (D.len P a s + D.len P t b)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl harmlow
  have hreal : lower * (t - s) ≤ upper * coefficient * ((s - a) + (b - t)) := by
    rw [← ENNReal.ofReal_mul hlower.le, ← ENNReal.ofReal_mul hupper,
      ← ENNReal.ofReal_mul (mul_nonneg hupper hcoefficient)] at hnum
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnum
  apply shell_span_contraction hlower _ hupper hcoefficient
  nlinarith

/-- SV-15.12, complete single-shell visit-span contraction. Closed first and
last visits provide incoming/outgoing arms; the first/last-hit theorem from
the higher-dimensional library places their outer ends outside the open
outer cube. The retained all-arm property supplies an actual shortcut. -/
theorem closed_cube_span_contraction {d : ℕ} (D : ExtMetric (Space d))
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper C L r R : ℝ} (hlower : 0 < lower)
    (hupper : 0 ≤ upper) (hC : 0 ≤ C)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (x : Space d) (hrR : r ≤ R) (buffer : Set (Space d))
    (hsuccess : AllArmAnnulus D (HigherDimLFPP.DGZ.cbox x r)
      (HigherDimLFPP.DGZ.obox x R) buffer univ C)
    (P : ℝ → Space d) (hP : D.IsCurve P 0 L)
    (hambient : ContinuousOn P (Icc 0 L)) (hfinite : D.len P 0 L < ∞)
    (hstart : P 0 ∉ HigherDimLFPP.DGZ.obox x R)
    (hend : P L ∉ HigherDimLFPP.DGZ.obox x R)
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤ shellContraction lower upper C *
      visitSpan P L (HigherDimLFPP.DGZ.cbox x R) := by
  classical
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  by_cases hin : (visitTimes P L (HigherDimLFPP.DGZ.cbox x r)).Nonempty
  · have hout : (visitTimes P L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
      hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
    obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
    obtain ⟨s, t, hs, ht, hst, hspanIn, _hlastIn⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
    have has : a ≤ s := (hlastOut s ⟨hs.1, hnest hs.2⟩).1
    have htb : t ≤ b := (hlastOut t ⟨ht.1, hnest ht.2⟩).2
    have hclosure : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
      closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
        (HigherDimLFPP.DGZ.isClosed_cbox x R)
    have hfirstlast : ∀ u ∈ Icc 0 L, P u ∈ closure (HigherDimLFPP.DGZ.obox x R) →
        a ≤ u ∧ u ≤ b := fun u hu hPu => hlastOut u ⟨hu, hclosure hPu⟩
    have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) ⟨ha.1.1, hab, hb.1.2⟩
      hstart hend hfirstlast
    have hPa : P a ∉ HigherDimLFPP.DGZ.obox x R := havoid.1 a ⟨ha.1.1, le_rfl⟩
    have hPb : P b ∉ HigherDimLFPP.DGZ.obox x R := havoid.2 b ⟨le_rfl, hb.1.2⟩
    let Q : ℝ → Space d := fun u => P (a + s - u)
    have hmaps : MapsTo (fun u => a + s - u) (Icc a s) (Icc 0 L) := by
      intro u hu
      constructor <;> linarith [ha.1.1, hs.1.2, hu.1, hu.2]
    have hQ : D.IsCurve Q a s :=
      ⟨has, hP.2.comp (by fun_prop) hmaps⟩
    have hQa : ContinuousOn Q (Icc a s) := hambient.comp (by fun_prop) hmaps
    have hsub₁ : Icc a s ⊆ Icc 0 L := Icc_subset_Icc ha.1.1 hs.1.2
    have hsub₂ : Icc t b ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb.1.2
    have hlenQ : D.len Q a s = D.len P a s := D.len_reverse P has
    have hfinQ : D.len Q a s < ∞ := by
      rw [hlenQ]
      exact (eVariationOn.mono _ hsub₁).trans_lt hfinite
    have hfinOut : D.len P t b < ∞ := (eVariationOn.mono _ hsub₂).trans_lt hfinite
    have hQstart : Q a ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [Q] using hs.2
    have hQend : Q s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [Q] using hPa
    obtain ⟨u, hu, v, hv, γ, e, f, hγ, _hγbuffer, hγsource, hγtarget, hγlen⟩ :=
      hsuccess Q P a s t b hQ ⟨htb, hP.2.mono hsub₂⟩ hQa (hambient.mono hsub₂)
        hfinQ hfinOut (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        hQstart hQend ht.2 hPb
    rw [hlenQ] at hγlen
    have hau : a ≤ a + s - u := by linarith [hu.2]
    have hus : a + s - u ≤ s := by linarith [hu.1]
    rw [hspanIn, hspanOut]
    exact shell_contraction_of_actual_connector D w hw hpos hlower hupper hC hlo hhi P hP
      ha.1.1 hau hus hst hv.1 hv.2 hb.1.2 hspeed γ e f hγ hγsource hγtarget hγlen
  · rw [visitSpan, ite_eq_right hin]
    exact mul_nonneg (shellContraction_bounds hlower hupper hC).1
      (visitSpan_nonneg P L _)

/-- Iteration over actual good-shell indicators; unsuccessful shells use only
monotonicity. This keeps the count of successful shells explicit. -/
theorem span_le_pow_successes {q L : ℝ} (hq : 0 ≤ q)
    (span : ℕ → ℝ) (good : ℕ → Bool) (hstart : span 0 ≤ L)
    (hstep : ∀ n, span (n + 1) ≤ (if good n then q else 1) * span n) :
    ∀ n, span n ≤ q ^ ((Finset.range n).filter (fun k => good k)).card * L := by
  intro n
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    have hfac : 0 ≤ (if good n then q else 1) := by split <;> positivity
    calc
      span (n + 1) ≤ (if good n then q else 1) * span n := hstep n
      _ ≤ (if good n then q else 1) *
          (q ^ ((Finset.range n).filter (fun k => good k)).card * L) :=
        mul_le_mul_of_nonneg_left ih hfac
      _ = q ^ ((Finset.range (n + 1)).filter (fun k => good k)).card * L := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnot : n ∉ (Finset.range n).filter (fun k => good k) := by simp
        cases good n <;> simp [hnot, pow_succ]; ring

/-- SV-15.12: all good shells in a nested block contract the actual closed
cube visit span. The geometric scale relation includes the buffers between
successive shells. Bad shells contribute only span monotonicity. -/
theorem nested_shell_span_bound {d : ℕ} (D : ExtMetric (Space d))
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {lower upper C L outerRatio q : ℝ} (hlower : 0 < lower)
    (hupper : 0 ≤ upper) (hC : 0 ≤ C) (hratio : 1 ≤ outerRatio)
    (hq : 0 ≤ q) (hcontract : shellContraction lower upper C ≤ q)
    (hlo : ∀ x, lower ≤ w x) (hhi : ∀ x, w x ≤ upper)
    (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    (hnested : ∀ k, outerRatio * radius (k + 1) ≤ radius k)
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus D
      (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (outerRatio * radius k)) (buffer k) univ C)
    (P : ℝ → Space d) (hP : D.IsCurve P 0 L)
    (hambient : ContinuousOn P (Icc 0 L)) (hfinite : D.len P 0 L < ∞)
    (hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (outerRatio * radius k))
    (hspeed : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L,
      D.weighted w hw hpos (P i, P j) = ENNReal.ofReal |i - j|)
    (n N : ℕ) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius (n + N))) ≤
      q ^ ((Finset.range N).filter (fun k => good (n + k))).card * L := by
  let T : ℕ → ℝ := fun j => visitSpan P L
    (HigherDimLFPP.DGZ.cbox x (outerRatio * radius (n + j)))
  have hinside (k : ℕ) : radius k ≤ outerRatio * radius k := by
    nlinarith [hradius k]
  have hstep : ∀ j, T (j + 1) ≤ (if good (n + j) then q else 1) * T j := by
    intro j
    have hmon : T (j + 1) ≤ visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius (n + j))) := by
      exact visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono
        (by simpa [Nat.add_assoc] using hnested (n + j)))
    by_cases hg : good (n + j)
    · rw [ite_eq_left hg]
      apply hmon.trans
      apply (closed_cube_span_contraction D w hw hpos hlower hupper hC hlo hhi x
        (hinside (n + j)) (buffer (n + j)) (hsuccess (n + j) hg) P hP hambient hfinite
        (hendpoints (n + j)).1 (hendpoints (n + j)).2 hspeed).trans
      exact mul_le_mul_of_nonneg_right hcontract (visitSpan_nonneg P L _)
    · rw [ite_eq_right hg, one_mul]
      exact hmon.trans (visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + j))))
  have hbound := span_le_pow_successes hq T (fun j => good (n + j))
    (visitSpan_le P hP.1 _) hstep N
  exact (visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside (n + N)))).trans hbound

/-- The shifted finite shell menu is exactly the logarithmic interval used
by the all-point density input. -/
theorem good_shell_count_shift (good : ℕ → Bool) (n N : ℕ) :
    ((Finset.range N).filter (fun j => good (n + j))).card =
      ((Finset.Ico n (n + N)).filter (fun j => good j)).card := by
  apply Finset.card_bij (fun j _ => n + j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj.2⟩
  · intro i _ j _ hij
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨j - n, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [Nat.add_sub_of_le hj.1.1] using hj.2⟩

/-- The product of actual good/bad shell factors counts only successful
shells. This is valid for every finite block, including empty blocks. -/
theorem good_shell_product (q : ℝ) (good : ℕ → Bool) (I : Finset ℕ) :
    (∏ i ∈ I, (if good i then q else 1)) = q ^ (I.filter (fun i => good i)).card := by
  rw [Finset.prod_ite]
  simp

/-- A lower good-shell count gives the geometric product bound used in the
endpoint variation-of-constants formula, with its finite block loss explicit. -/
theorem good_shell_product_bound {q κ loss : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (good : ℕ → Bool) (I : Finset ℕ)
    (hcount : κ * I.card - loss ≤ (I.filter (fun i => good i)).card) :
    (∏ i ∈ I, (if good i then q else 1)) ≤
      q ^ (-loss) * (q ^ κ) ^ I.card := by
  rw [good_shell_product, ← Real.rpow_natCast]
  calc
    _ ≤ q ^ (κ * I.card - loss) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hcount
    _ = q ^ (-loss) * (q ^ κ) ^ I.card := by
      rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
      congr 1
      ring

/-- Exponentially small endpoint attachments and exponentially decaying
good-shell products give a positive power for the prefix span. This consumes
the exact variable-coefficient iteration proved in `Affine.lean`. -/
theorem endpoint_prefix_geometric_bound {T H : ℕ → ℝ} (good : ℕ → Bool)
    {q ρ τ K B : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hρτ : ρ < τ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hT0 : 0 ≤ T 0)
    (hstep : ∀ k, T (k + 1) ≤ (if good k then q else 1) * T k + H k)
    (hforcing : ∀ k, H k ≤ B * τ ^ k)
    (hproducts : ∀ m n, m ≤ n →
      (∏ i ∈ Finset.Ico m n, (if good i then q else 1)) ≤ K * ρ ^ (n - m)) :
    ∀ n, T n ≤ (K * T 0 + K * B / (τ - ρ)) * τ ^ n := by
  intro n
  have hτ : 0 < τ := hρ.trans_lt hρτ
  have hqfactor : ∀ k, 0 ≤ (if good k then q else 1) := by
    intro k
    split <;> positivity
  have hsum : (∑ j ∈ Finset.range n, ρ ^ (n - 1 - j) * τ ^ j) ≤ τ ^ n / (τ - ρ) := by
    rw [show (∑ j ∈ Finset.range n, ρ ^ (n - 1 - j) * τ ^ j) =
        ∑ j ∈ Finset.range n, τ ^ j * ρ ^ (n - 1 - j) by
          apply Finset.sum_congr rfl
          intro j _
          ring,
      geom₂_sum (ne_of_gt hρτ)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hρ n)) (sub_pos.mpr hρτ).le
  calc
    T n ≤ (∏ i ∈ Finset.range n, (if good i then q else 1)) * T 0 +
        ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n,
          (if good i then q else 1)) * H j := variable_affine_iterate hqfactor hstep n
    _ ≤ (K * ρ ^ n) * T 0 +
        ∑ j ∈ Finset.range n, (K * ρ ^ (n - 1 - j)) * (B * τ ^ j) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hT0
        simpa using hproducts 0 n (Nat.zero_le n)
      · apply Finset.sum_le_sum
        intro j hj
        have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
        have hprod := hproducts (j + 1) n hjn
        have hidx : n - (j + 1) = n - 1 - j := by omega
        rw [hidx] at hprod
        exact (mul_le_mul_of_nonneg_left (hforcing j)
          (Finset.prod_nonneg (fun k _ => hqfactor k))).trans
          (mul_le_mul_of_nonneg_right hprod (mul_nonneg hB (pow_nonneg hτ.le j)))
    _ = (K * ρ ^ n) * T 0 + K * B *
        ∑ j ∈ Finset.range n, ρ ^ (n - 1 - j) * τ ^ j := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ (K * τ ^ n) * T 0 + K * B * (τ ^ n / (τ - ρ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρτ.le n) hK) hT0
      · exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hB)
    _ = (K * T 0 + K * B / (τ - ρ)) * τ ^ n := by ring

/-- The elementary logarithmic conversion used in the interior power law.
Geometric good-shell density supplies the displayed lower bound on `N`;
the conclusion is uniform over every weight and path counted by that event. -/
theorem contraction_count_power {q κ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hκ : 0 < κ) :
    0 < -(κ * Real.log q) ∧
    ∀ (r : ℝ) (N : ℕ), 0 < r → κ * (-Real.log r) ≤ N →
      q ^ N ≤ r ^ (-(κ * Real.log q)) := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hκ hlog), ?_⟩
  intro r N hr hN
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonpos_left hN hlog.le
  nlinarith

/-- The finite endpoint menu pays only its fixed cardinality in Markov's
inequality. In the dyadic application, `A = 2 ^ (-χ)` and `B = 2 ^ (-α)`;
the required ratio is less than one exactly when `α * u < χ`. -/
theorem endpoint_menu_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (Z : ℕ → Fin N → Ω → ℝ≥0∞)
    (hZ : ∀ m i, AEMeasurable (Z m i) μ) {u : ℝ} (hu : 0 < u)
    {A B K : ℝ≥0∞} (hB0 : B ≠ 0) (hBtop : B ≠ ∞)
    (hmoment : ∀ m i, ∫⁻ ω, Z m i ω ^ u ∂μ ≤ K * A ^ m) (m : ℕ) :
    μ (⋃ i, {ω | B ^ m ≤ Z m i ω}) ≤
      (N : ℝ≥0∞) * K * (A / B ^ u) ^ m := by
  have hsingle (i : Fin N) : μ {ω | B ^ m ≤ Z m i ω} ≤
      K * (A / B ^ u) ^ m := by
    calc
      _ ≤ ((B ^ m) ^ u)⁻¹ * ∫⁻ ω, Z m i ω ^ u ∂μ :=
        GaussianLQG.measure_ge_le_inv_rpow_mul_lintegral_rpow (hZ m i) hu
          (pow_ne_zero _ hB0) (ENNReal.pow_ne_top hBtop)
      _ ≤ ((B ^ m) ^ u)⁻¹ * (K * A ^ m) := mul_le_mul' le_rfl (hmoment m i)
      _ = K * (A / B ^ u) ^ m := by
        have hp : (B ^ m) ^ u = (B ^ u) ^ m := by
          rw [← ENNReal.rpow_natCast_mul, mul_comm (m : ℝ), ENNReal.rpow_mul_natCast]
        rw [hp, ENNReal.inv_pow, div_eq_mul_inv, mul_pow]
        ring
  calc
    _ ≤ ∑ i, μ {ω | B ^ m ≤ Z m i ω} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _i : Fin N, K * (A / B ^ u) ^ m := Finset.sum_le_sum fun i _ => hsingle i
    _ = (N : ℝ≥0∞) * K * (A / B ^ u) ^ m := by simp [mul_assoc]

/-- Borel–Cantelli gives one eventual bound for the whole fixed endpoint
menu. No independence of menu vertices or scales is used. -/
theorem endpoint_menu_eventually {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (Z : ℕ → Fin N → Ω → ℝ≥0∞)
    (hZ : ∀ m i, AEMeasurable (Z m i) μ) {u : ℝ} (hu : 0 < u)
    {A B K : ℝ≥0∞} (hB0 : B ≠ 0) (hBtop : B ≠ ∞) (hK : K ≠ ∞)
    (hratio : A / B ^ u < 1)
    (hmoment : ∀ m i, ∫⁻ ω, Z m i ω ^ u ∂μ ≤ K * A ^ m) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i, Z m i ω < B ^ m := by
  have hfinite : (∑' m, μ (⋃ i, {ω | B ^ m ≤ Z m i ω})) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum
      (endpoint_menu_tail Z hZ hu hB0 hBtop hmoment))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (by simp) hK
    · exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hratio))
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with m hm
  intro i
  exact lt_of_not_ge (fun hi => hm (mem_iUnion.mpr ⟨i, hi⟩))

/-- Passing from normalized point moments to the actual metric unit uses
Cauchy–Schwarz, with the *same* random normalized point and Gaussian unit.
No independence assumption is introduced. -/
theorem point_unit_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H S : Ω → ℝ≥0∞} (hH : AEMeasurable H μ) (hS : AEMeasurable S μ)
    {u : ℝ} (hu : 0 ≤ u) {K unitMoment : ℝ≥0∞}
    (hpoint : ∫⁻ ω, H ω ^ (2 * u) ∂μ ≤ K)
    (hunit : ∫⁻ ω, S ω ^ (2 * u) ∂μ ≤ unitMoment) :
    ∫⁻ ω, (H ω * S ω) ^ u ∂μ ≤ K ^ (1 / 2 : ℝ) * unitMoment ^ (1 / 2 : ℝ) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hu]
  exact (GaussianLQG.lintegral_rpow_mul_rpow_le hH hS).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hpoint (by norm_num))
      (ENNReal.rpow_le_rpow hunit (by norm_num)))

/-- Lowering a positive moment order in a probability space costs at most one
extra unit. This allows the Gaussian factor to be estimated with a smaller
order than the original deterministic-point input provides. -/
theorem lower_point_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → ℝ≥0∞} (_hH : AEMeasurable H μ)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {K : ℝ≥0∞}
    (hq : ∫⁻ ω, H ω ^ q ∂μ ≤ K) : ∫⁻ ω, H ω ^ p ∂μ ≤ 1 + K := by
  have hpoint (ω : Ω) : H ω ^ p ≤ 1 + H ω ^ q := by
    rcases le_total (H ω) 1 with hsmall | hlarge
    · exact (ENNReal.rpow_le_one hsmall hp).trans (le_add_right le_rfl)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hlarge hpq).trans (le_add_left le_rfl)
  calc
    _ ≤ ∫⁻ ω, 1 + H ω ^ q ∂μ := lintegral_mono hpoint
    _ = 1 + ∫⁻ ω, H ω ^ q ∂μ := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ 1 + K := add_le_add le_rfl hq

/-- The Gaussian/profile exponent occurring in the endpoint moment estimate.
This equality keeps the exact loss from the Gaussian factor visible. -/
theorem endpoint_unit_power_identity {r C p ξ Q B : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) :
    (C * r ^ (ξ * Q - ξ * Q / 4)) ^ (2 * p) *
        Real.exp ((2 * p * ξ) ^ 2 / 2 * (Real.log (1 / r) + B)) =
      (C ^ (2 * p) * Real.exp (2 * p ^ 2 * ξ ^ 2 * B)) *
        r ^ (2 * (p * (ξ * Q - ξ * Q / 4) - p ^ 2 * ξ ^ 2)) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  rw [one_div, Real.log_inv]
  ring

/-- SV-15.13: the endpoint attachment distances have a decaying positive
moment. The premises are the normalized point moment of SV-13.3, the raw
upper profile bound (13.2), and the actual normalized whole-space field law.
The Gaussian sphere factor is estimated by the proved library exponential
moment, rather than postulating a moment bound at dyadic scales. -/
theorem endpoint_positive_moment_decay
    {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → HigherDimLQGMetric.DistRd d}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h μ) (z : HigherDimLFPP.Rd d)
    {ξ Q q Craw : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hq : 0 < q) (hCraw : 0 < Craw)
    {K : ℝ≥0∞} (hK : K ≠ ∞) {N : ℕ}
    (H distance : ℝ → Fin N → Ω → ℝ≥0∞) (profile : ℝ → ℝ)
    (hH : ∀ r > 0, ∀ i, AEMeasurable (H r i) μ)
    (hmoment : ∀ r > 0, r ≤ 1 → ∀ i, ∫⁻ ω, H r i ω ^ q ∂μ ≤ K)
    (hprofile0 : ∀ r > 0, 0 ≤ profile r)
    (hprofile : ∀ r > 0, r ≤ 1 →
      profile r ≤ Craw * r ^ (ξ * Q - ξ * Q / 4))
    (hfactor : ∀ r > 0, ∀ i, distance r i =ᵐ[μ] fun ω => H r i ω *
      ENNReal.ofReal (profile r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r z))) :
    ∃ (p χ : ℝ) (M : ℝ≥0∞), 0 < p ∧ 0 < χ ∧ M ≠ ∞ ∧
      ∀ r > 0, r ≤ 1 → ∀ i, ∫⁻ ω, distance r i ω ^ p ∂μ ≤
        M * ENNReal.ofReal (r ^ χ) := by
  obtain ⟨p, χ, hp, _hp1, hpq, _hsmall, hχeq, _hχlower, hχ⟩ :=
    exists_boundary_moment_exponents hξ hQ hq
  let B : ℝ := 2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (‖z‖ + 2)
  let unitConstant : ℝ := Craw ^ (2 * p) * Real.exp (2 * p ^ 2 * ξ ^ 2 * B)
  let M : ℝ≥0∞ := (1 + K) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal unitConstant) ^ (1 / 2 : ℝ)
  have hM : M ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨by simp, hK⟩)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨p, χ, M, hp, hχ, hM, ?_⟩
  intro r hr hr1 i
  let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (profile r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r z))
  have hS : AEMeasurable S μ := by
    apply Measurable.aemeasurable
    exact (measurable_const.mul
      (((HigherDimLQGMetric.measurable_sphereAvg_left r z).comp hh.1.measurable).const_mul ξ).exp).ennreal_ofReal
  have hpoint : ∫⁻ ω, H r i ω ^ (2 * p) ∂μ ≤ 1 + K :=
    lower_point_moment (hH r hr i) (by positivity) hpq (hmoment r hr hr1 i)
  have hSformula (ω : Ω) : S ω ^ (2 * p) = ENNReal.ofReal (profile r ^ (2 * p)) *
      ENNReal.ofReal (Real.exp ((2 * p * ξ) * HigherDimLQGMetric.sphereAvg (h ω) r z)) := by
    dsimp [S]
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (hprofile0 r hr) (Real.exp_pos _).le) (by positivity),
      Real.mul_rpow (hprofile0 r hr) (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hprofile0 r hr) _), ← Real.exp_mul]
    congr 2
    ring
  have hunit : ∫⁻ ω, S ω ^ (2 * p) ∂μ ≤
      ENNReal.ofReal unitConstant * ENNReal.ofReal (r ^ (2 * χ)) := by
    simp_rw [hSformula]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ENNReal.ofReal (profile r ^ (2 * p)) *
          ENNReal.ofReal (Real.exp ((2 * p * ξ) ^ 2 / 2 * (Real.log (1 / r) + B))) := by
        apply mul_le_mul' le_rfl
        exact GMCTilings.IsNormalizedLGF.lintegral_exp_sphereAvg_le hd hh (2 * p * ξ)
          (R := ‖z‖) le_rfl hr hr1
      _ ≤ ENNReal.ofReal ((Craw * r ^ (ξ * Q - ξ * Q / 4)) ^ (2 * p)) *
          ENNReal.ofReal (Real.exp ((2 * p * ξ) ^ 2 / 2 * (Real.log (1 / r) + B))) := by
        apply mul_le_mul' _ le_rfl
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hprofile0 r hr) (hprofile r hr hr1) (by positivity))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          endpoint_unit_power_identity hr hCraw.le, ← hχeq,
          ENNReal.ofReal_mul (by positivity)]
  have hfinal := point_unit_moment_bound (hH r hr i) hS hp.le hpoint hunit
  have hroot : (ENNReal.ofReal unitConstant * ENNReal.ofReal (r ^ (2 * χ))) ^ (1 / 2 : ℝ) =
      (ENNReal.ofReal unitConstant) ^ (1 / 2 : ℝ) * ENNReal.ofReal (r ^ χ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hr.le]
    congr 2
    ring
  rw [hroot, ← mul_assoc] at hfinal
  calc
    _ = ∫⁻ ω, (H r i ω * S ω) ^ p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfactor r hr i] with ω hω
      rw [hω]
    _ ≤ M * ENNReal.ofReal (r ^ χ) := hfinal

/-- The fixed finite endpoint template is eventually accessible with a
positive power of its dyadic scale. This consumes the decaying moment proved
immediately above; it does not require a growing spatial grid or large
positive moments. -/
theorem endpoint_dyadic_control_of_moment_decay
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (distance : ℝ → Fin N → Ω → ℝ≥0∞)
    (hmeas : ∀ r > 0, ∀ i, AEMeasurable (distance r i) μ)
    {p χ : ℝ} (hp : 0 < p) (hχ : 0 < χ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hdecay : ∀ r > 0, r ≤ 1 → ∀ i, ∫⁻ ω, distance r i ω ^ p ∂μ ≤
      M * ENNReal.ofReal (r ^ χ)) :
    ∃ α : ℝ, 0 < α ∧ α < χ / p ∧
      ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ i,
        distance ((2 : ℝ) ^ (-(m : ℝ))) i ω ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-α * m)) := by
  let α := χ / (2 * p)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαp : α * p = χ / 2 := by dsimp [α]; field_simp
  have hαχ : α < χ / p := (lt_div_iff₀ hp).mpr (by linarith)
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-χ))
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hBtop : B ≠ ∞ := ENNReal.ofReal_ne_top
  have hratio : A / B ^ p < 1 := by
    dsimp [A, B]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (ENNReal.ofReal_lt_one).mpr
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    nlinarith
  let Z : ℕ → Fin N → Ω → ℝ≥0∞ := fun m => distance ((2 : ℝ) ^ (-(m : ℝ)))
  have hscale (m : ℕ) : 0 < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg m))⟩
  have hmom : ∀ m i, ∫⁻ ω, Z m i ω ^ p ∂μ ≤ M * A ^ m := by
    intro m i
    have h := hdecay _ (hscale m).1 (hscale m).2 i
    convert h using 1
    dsimp [A]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    congr 2
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hev := endpoint_menu_eventually Z (fun m i => hmeas _ (hscale m).1 i)
    hp hB0 hBtop hM hratio hmom
  refine ⟨α, hα, hαχ, ?_⟩
  filter_upwards [hev] with ω hω
  filter_upwards [hω] with m hm
  intro i
  have heq : B ^ m = ENNReal.ofReal ((2 : ℝ) ^ (-α * m)) := by
    dsimp [B]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [heq] using (hm i).le

/-- SV-15.13, the complete finite endpoint-menu bound from the named
SV-13.3 predecessor inputs. The raw ratio is specialized to the unit chart,
then the Gaussian factor and the finite-menu Borel–Cantelli argument above
give the asserted eventual power. No dyadic-distance moment is an input. -/
theorem canonical_endpoint_menu_control
    {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → HigherDimLQGMetric.DistRd d}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h μ) (z : HigherDimLFPP.Rd d)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) {N : ℕ}
    (H : ℝ → Space d → Fin N → Ω → ℝ) (profile : ℝ → ℝ)
    (hpoint : CanonicalPointMomentsInput μ H) (hratio : RawProfileRatioInput profile ξ Q)
    (hprofile : ∀ r > 0, 0 < profile r)
    (distance : ℝ → Fin N → Ω → ℝ≥0∞)
    (hfactor : ∀ r > 0, ∀ i, distance r i =ᵐ[μ] fun ω => ENNReal.ofReal |H r z i ω| *
      ENNReal.ofReal (profile r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r z))) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ i,
      distance ((2 : ℝ) ^ (-(m : ℝ))) i ω ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-α * m)) := by
  obtain ⟨q, hq, K, hK0, hKm⟩ := hpoint
  obtain ⟨C, hC, hratioC⟩ := hratio (ξ * Q / 4) (by positivity)
  let Craw := C * profile 1
  have hCraw : 0 < Craw := mul_pos (by linarith) (hprofile 1 zero_lt_one)
  have hraw : ∀ r > 0, r ≤ 1 → profile r ≤ Craw * r ^ (ξ * Q - ξ * Q / 4) := by
    intro r hr hr1
    have h := (hratioC r 1 hr hr1).2
    simp only [div_one] at h
    have h' := (div_le_iff₀ (hprofile 1 zero_lt_one)).mp h
    dsimp [Craw]
    nlinarith
  let Hnn : ℝ → Fin N → Ω → ℝ≥0∞ := fun r i ω => ENNReal.ofReal |H r z i ω|
  have hHnn : ∀ r > 0, ∀ i, AEMeasurable (Hnn r i) μ :=
    fun r hr i => (hKm r hr z i).1.abs.ennreal_ofReal
  obtain ⟨p, χ, M, hp, hχ, hM, hdecay⟩ := endpoint_positive_moment_decay hd hh z
    hξ hQ hq hCraw (K := ENNReal.ofReal K) ENNReal.ofReal_ne_top Hnn distance profile
    hHnn (fun r hr _hr1 i => (hKm r hr z i).2.2)
    (fun r hr => (hprofile r hr).le) hraw hfactor
  have hmeas : ∀ r > 0, ∀ i, AEMeasurable (distance r i) μ := by
    intro r hr i
    have hS : AEMeasurable (fun ω => ENNReal.ofReal
        (profile r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r z))) μ := by
      apply Measurable.aemeasurable
      exact (measurable_const.mul
        (((HigherDimLQGMetric.measurable_sphereAvg_left r z).comp hh.1.measurable).const_mul ξ).exp).ennreal_ofReal
    exact ((hHnn r hr i).mul hS).congr (hfactor r hr i).symm
  obtain ⟨α, hα, _hαupper, hevent⟩ :=
    endpoint_dyadic_control_of_moment_decay distance hmeas hp hχ hM hdecay
  exact ⟨α, hα, hevent⟩

#print axioms visitSpan_attained
#print axioms shell_span_contraction
#print axioms shell_contraction_of_actual_connector
#print axioms span_le_pow_successes
#print axioms contraction_count_power
#print axioms endpoint_menu_eventually
#print axioms point_unit_moment_bound
#print axioms endpoint_positive_moment_decay
#print axioms endpoint_dyadic_control_of_moment_decay
#print axioms canonical_endpoint_menu_control
#print axioms closed_cube_span_contraction
#print axioms nested_shell_span_bound
#print axioms endpoint_prefix_geometric_bound

end PositiveQMetric.S15
