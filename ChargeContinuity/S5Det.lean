import ChargeContinuity.B9Field
import ChargeContinuity.A6Main
import ChargeContinuity.P7Det
import ChargeContinuity.C10Open
import ChargeContinuity.SkelSTest

/-!
# `StS5`, part 1: the deterministic steps

* `low F δ E`: the smallest internal distance `E(x,z;F)` of two points of the compact set `F` with `|x-z| ≥ δ`. It is a Borel function of the metric (`measurable_low`), and a bounded Weyl factor changes it by a bounded factor.
* `low_le_wdist`: a path of `U = B(c,R)` between two points of `B̄(c,r)` at distance `≥ a'` stays in `F = B̄(c,r')` or has a first exit; so `low F δ E ≤ (w·E)(x,y;U)`.
* `limit`: if `low` is not bounded below for parameters `s ∈ S` near `t`, then the extension of `M_s` vanishes at a pair `x ≠ z`, which is impossible if it is the extension along `S ∪ {t}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S5

variable {d : ℕ}

/-- the pairs of points of `F` at distance `≥ δ` -/
def Pr (F : Set (Space d)) (δ : ℝ) : Set (Space d × Space d) := {q | (q.1 ∈ F ∧ q.2 ∈ F) ∧ δ ≤ ‖q.1 - q.2‖}

theorem isCompact_Pr {F : Set (Space d)} (hF : IsCompact F) (δ : ℝ) : IsCompact (Pr F δ) :=
  (hF.prod hF).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)

/-- `inf {E(x,z;F) : x, z ∈ F, |x-z| ≥ δ}` -/
def low (F : Set (Space d)) (δ : ℝ) (E : ExtMetric (Space d)) : ℝ≥0∞ := ⨅ q : Pr F δ, intDist E F q.1.1 q.1.2

theorem low_le {F : Set (Space d)} {δ : ℝ} (E : ExtMetric (Space d)) {x z : Space d} (hx : x ∈ F) (hz : z ∈ F) (h : δ ≤ ‖x - z‖) : low F δ E ≤ intDist E F x z :=
  iInf_le (fun q : Pr F δ => intDist E F q.1.1 q.1.2) ⟨(x, z), ⟨hx, hz⟩, h⟩

theorem measurable_low {F : Set (Space d)} (hF : IsCompact F) (δ : ℝ) : Measurable fun M : LSCMetric (Space d) => low F δ M.toExtMetric := by
  have := Nrm.secondCountable_metrics (d := d)
  have : CompactSpace (Pr F δ) := isCompact_iff_compactSpace.1 (isCompact_Pr hF δ)
  exact (Appendix.lowerSemicontinuous_iInf_compact_parameter (S := LSCMetric (Space d)) (T := Pr F δ) (f := fun p => intDist p.1.toExtMetric F p.2.1.1 p.2.1.2)
    ((NonposCharge.Proofs.lsc_internal_joint hF).comp (g := fun p : LSCMetric (Space d) × Pr F δ => (p.1, p.2.1)) (by fun_prop))).measurable

theorem low_weyl_le {F : Set (Space d)} {δ Λ : ℝ} {E : ExtMetric (Space d)} {w : Space d → ℝ} (hE : Reg E) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hΛ : 0 < Λ) (h : ∀ x, w x ≤ Λ) :
    low F δ (weylMet E w) ≤ ENNReal.ofReal Λ * low F δ E := by
  rw [low, low, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun q => Tkt.intDist_weylMet_le hE hw hpos hΛ (fun z _ => h z) _ _

theorem le_low_weyl {F : Set (Space d)} {δ l : ℝ} {E : ExtMetric (Space d)} {w : Space d → ℝ} (hE : Reg E) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hl : 0 < l) (h : ∀ x, l ≤ w x) :
    ENNReal.ofReal l * low F δ E ≤ low F δ (weylMet E w) := by
  rw [low, low, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun q => Tkt.le_intDist_weylMet hE hw hpos hl (fun z _ => h z) _ _

/-- **first exit** -/
theorem low_le_wdist {E : ExtMetric (Space d)} (hE : Reg E) {w : Space d → ℝ} {U : Set (Space d)} (hw : ∀ x ∈ U, 1 ≤ w x) {c : Space d} {r r' a' δ : ℝ} (hr : r < r') (h1 : δ ≤ a') (h2 : δ ≤ r' - r)
    {x y : Space d} (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) (hxy : a' ≤ ‖x - y‖) : low (Metric.closedBall c r') δ E ≤ wdist E w U x y := by
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h3 => ?_
  have hc := NonposCharge.Proofs.isCurve_continuousOn hE hP.curve
  have huv := hP.curve.1
  have hlen : E.len P u v ≤ wlen E w P u v := by simpa using A6.le_wlen (c := 1) hP fun t ht => hw _ (hm ht)
  refine le_trans ?_ hlen
  have hxr : x ∈ Metric.closedBall c r' := Metric.closedBall_subset_closedBall hr.le hx
  by_cases hin : MapsTo P (Icc u v) (Metric.closedBall c r')
  · have h4 := Tkt.intDist_le_len' hP.curve hin le_rfl huv le_rfl
    rw [h0, h3] at h4
    exact (low_le E hxr (Metric.closedBall_subset_closedBall hr.le hy) (h1.trans hxy)).trans h4
  · simp only [MapsTo, not_forall, Metric.mem_closedBall, not_le] at hin
    obtain ⟨t, ht, hgt⟩ := hin
    have hg : ContinuousOn (fun s => dist (P s) c) (Icc u t) := (continuous_id.dist continuous_const).comp_continuousOn (hc.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨b, hb, hb1, hb2, -⟩ := NonposCharge.Proofs.exists_first_level_S11Res (r := r') hg ht.1 (by simpa [h0] using (Metric.mem_closedBall.1 hx).trans_lt hr) hgt.le
    have hcv : E.IsCurve P u b := ⟨hb.1.le, hP.curve.2.mono (Icc_subset_Icc_right (hb.2.trans ht.2))⟩
    have h4 := Tkt.intDist_le_len' (S := Metric.closedBall c r') hcv (fun s hs => Metric.mem_closedBall.2 (hb2 s hs)) le_rfl hb.1.le le_rfl
    rw [h0] at h4
    have h5 : r' - r ≤ ‖x - P b‖ := by
      have h6 := dist_triangle_left (P b) c x
      have h7 := Metric.mem_closedBall.1 hx
      rw [← dist_eq_norm]; linarith
    exact ((low_le E hxr (Metric.mem_closedBall.2 hb1.le) (h2.trans h5)).trans h4).trans (eVariationOn.mono _ (Icc_subset_Icc_right (hb.2.trans ht.2)))

/-- **No degenerate parameter**: the deterministic contradiction at `t`. -/
theorem limit {S' I : Set ℝ} {E : ℝ → LSCMetric (Space d)} {w : Space d → ℝ} {U F : Set (Space d)} (hU : IsOpen U) (hF : IsCompact F) (hFU : F ⊆ U) (hw : ContinuousOn w U) (hw1 : ∀ x ∈ U, 1 ≤ w x)
    {Fe : ℝ → Space d → Space d → ℝ≥0∞} (he : EpiExt S' I U (fun s => wdist (E s).toExtMetric w U) Fe) {t : ℝ} (ht : t ∈ S') (hI : t ∈ I)
    (hl : LowerSemicontinuousOn (fun q : Space d × Space d => wdist (E t).toExtMetric w U q.1 q.2) (U ×ˢ U)) {δ : ℝ} (hδ : 0 < δ)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ S') (hst : Tendsto s atTop (𝓝 t)) (h0 : ∀ n : ℕ, low F δ (E (s n)).toExtMetric < ENNReal.ofReal (1 / (n + 1))) : False := by
  choose q hq using fun n => iInf_lt_iff.1 (h0 n)
  obtain ⟨⟨x, z⟩, hxz, φ, hφ, hlim⟩ := (isCompact_Pr hF δ).tendsto_subseq fun n => (q n).2
  obtain ⟨B, hB⟩ := hF.bddAbove_image (hw.mono hFU)
  have hB0 : 0 < max B 1 := by positivity
  have hb : ∀ n, wdist (E (s n)).toExtMetric w U (q n).1.1 (q n).1.2 ≤ ENNReal.ofReal (max B 1) * ENNReal.ofReal (1 / (n + 1)) := fun n =>
    (P7.wdist_le_mul hB0 hFU (fun p hp => (hB (mem_image_of_mem w hp)).trans (le_max_left _ _)) _ _).trans (by gcongr; exact (hq n).le)
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (max B 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h2
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (max B 1)) h2 (Or.inr ENNReal.ofReal_ne_top)
  have h3 : Tendsto (fun n => wdist (E (s (φ n))).toExtMetric w U (q (φ n)).1.1 (q (φ n)).1.2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.comp hφ.tendsto_atTop) (fun _ => zero_le) fun n => hb (φ n)
  have hx := hFU hxz.1.1
  have hz := hFU hxz.1.2
  have h4 := (he t hI (s ∘ φ) (fun n => hs _) (hst.comp hφ.tendsto_atTop)).lower x hx z hz (fun n => (q (φ n)).1.1) (fun n => (q (φ n)).1.2)
    ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)
  have h5 : Fe t x z = 0 := le_zero_iff.1 (h4.trans h3.liminf_eq.le)
  rw [SkelS.Test.epiExt_self hU he ht hI hl x hx z hz] at h5
  have h6 : (E t).toExtMetric (x, z) = 0 := le_zero_iff.1 ((A6.le_wdist hw1 x z).trans h5.le)
  have h7 : x = z := ((E t).toExtMetric.eq_zero_iff _ _).1 h6
  have h8 : δ ≤ ‖x - z‖ := hxz.2
  rw [h7, sub_self, norm_zero] at h8
  exact hδ.not_ge h8

end ChargeContinuity.S5
