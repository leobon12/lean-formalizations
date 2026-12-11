import PositiveQMetric.S17.Comparison
import LQGMetric.Metric.Geodesic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SV-17.8: incidence-preserving endpoint attachment

Lemma 13.22(2), paper text lines 3787–3809. Short access paths are
concatenated to one original edge using a vanishing amount of parameter time.
The shared endpoint is used by every incident edge upstream. This file only
proves the deterministic concatenation, cost, and uniform-approximation facts;
it does not assume that a recovered network remains embedded.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric.S17

/-- Affine rescaling of a unit-interval path onto `[a,b]`. -/
def rescaleUnit {X : Type*} (P : ℝ → X) (a b : ℝ) : ℝ → X :=
  fun t => P ((t - a) / (b - a))

private theorem rescale_parameter_maps {a b : ℝ} (hab : a < b) :
    MapsTo (fun t => (t - a) / (b - a)) (Icc a b) (Icc (0 : ℝ) 1) := by
  intro t ht
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩

/-- Affine rescaling preserves continuity on the path interval. -/
theorem continuousOn_rescaleUnit {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} {a b : ℝ} (hab : a < b) (hP : ContinuousOn P (Icc (0 : ℝ) 1)) :
    ContinuousOn (rescaleUnit P a b) (Icc a b) := by
  exact hP.comp (by fun_prop) (rescale_parameter_maps hab)

@[simp] theorem rescaleUnit_left {X : Type*} (P : ℝ → X) {a b : ℝ} :
    rescaleUnit P a b a = P 0 := by simp [rescaleUnit]

@[simp] theorem rescaleUnit_right {X : Type*} (P : ℝ → X) {a b : ℝ} (hab : a < b) :
    rescaleUnit P a b b = P 1 := by simp [rescaleUnit, (sub_pos.mpr hab).ne']

/-- Affine rescaling preserves the shared metric partition length. -/
theorem len_rescaleUnit {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    {a b : ℝ} (hab : a < b) :
    D.len (rescaleUnit P a b) a b = D.len P 0 1 := by
  have h := curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ P)
    (φ := fun t => (t - a) / (b - a)) hab.le (by fun_prop)
    (fun s _ t _ hst => div_le_div_of_nonneg_right (sub_le_sub_right hst a)
      (sub_nonneg.mpr hab.le))
  simpa only [ExtMetric.len, rescaleUnit, Function.comp_def, sub_self, zero_div,
    div_self (sub_pos.mpr hab).ne'] using h

/-- The same affine rescaling preserves every common weighted length. -/
theorem weightedLen_rescaleUnit {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) {a b : ℝ} (hab : a < b) :
    D.weightedLen w (rescaleUnit P a b) a b = D.weightedLen w P 0 1 := by
  have h := weightedLength_comp_monotoneOn (w := w ∘ D.val) (P := D.pt ∘ P)
    (φ := fun t => (t - a) / (b - a)) hab.le (by fun_prop)
    (fun s _ t _ hst => div_le_div_of_nonneg_right (sub_le_sub_right hst a)
      (sub_nonneg.mpr hab.le))
  simpa only [ExtMetric.weightedLen, rescaleUnit, Function.comp_def, sub_self, zero_div,
    div_self (sub_pos.mpr hab).ne'] using h

/-- Concatenate a left access, the edge, and a right access, assigning time δ
to each access. The middle edge receives the interval `[δ,1-δ]`. -/
def attachPath {X : Type*} (delta : ℝ) (L P R : ℝ → X) : ℝ → X :=
  fun t => if t ≤ delta then rescaleUnit L 0 delta t
    else if t ≤ 1 - delta then rescaleUnit P delta (1 - delta) t
    else rescaleUnit R (1 - delta) 1 t

/-- Metric or ambient continuity is preserved by the actual three-piece path. -/
theorem continuousOn_attachPath {X : Type*} [PseudoEMetricSpace X]
    {L P R : ℝ → X} {delta : ℝ} (hd0 : 0 < delta) (hd2 : delta < 1 / 2)
    (hLP : L 1 = P 0) (hPR : P 1 = R 0)
    (hL : ContinuousOn L (Icc (0 : ℝ) 1)) (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    (hR : ContinuousOn R (Icc (0 : ℝ) 1)) :
    ContinuousOn (attachPath delta L P R) (Icc (0 : ℝ) 1) := by
  have hdm : delta < 1 - delta := by linarith
  have hdr : 1 - delta < 1 := by linarith
  have hmid := continuousOn_concat hdm.le hdr.le
    (by simpa only [rescaleUnit_right P hdm, rescaleUnit_left] using hPR)
    (continuousOn_rescaleUnit hdm hP) (continuousOn_rescaleUnit hdr hR)
  have hj : rescaleUnit L 0 delta delta =
      (if delta ≤ 1 - delta then rescaleUnit P delta (1 - delta) delta
        else rescaleUnit R (1 - delta) 1 delta) := by
    rw [rescaleUnit_right L hd0, ite_eq_left hdm.le, rescaleUnit_left]
    exact hLP
  exact continuousOn_concat hd0.le (by linarith) hj
    (continuousOn_rescaleUnit hd0 hL) hmid

@[simp] theorem attachPath_left {X : Type*} {L P R : ℝ → X} {delta : ℝ}
    (hd0 : 0 < delta) : attachPath delta L P R 0 = L 0 := by
  simp only [attachPath, ite_eq_left hd0.le, rescaleUnit_left]

@[simp] theorem attachPath_right {X : Type*} {L P R : ℝ → X} {delta : ℝ}
    (hd0 : 0 < delta) (hd2 : delta < 1 / 2) : attachPath delta L P R 1 = R 1 := by
  simp only [attachPath, ite_eq_right (show ¬(1 : ℝ) ≤ delta by linarith),
    ite_eq_right (show ¬(1 : ℝ) ≤ 1 - delta by linarith),
    rescaleUnit_right R (show 1 - delta < 1 by linarith)]

/-- A common open buffer, or any common constraint, contains the attached path. -/
theorem mapsTo_attachPath {X : Type*} {L P R : ℝ → X} {delta : ℝ}
    (hd0 : 0 < delta) (hd2 : delta < 1 / 2) {S : Set X}
    (hL : MapsTo L (Icc (0 : ℝ) 1) S) (hP : MapsTo P (Icc (0 : ℝ) 1) S)
    (hR : MapsTo R (Icc (0 : ℝ) 1) S) :
    MapsTo (attachPath delta L P R) (Icc (0 : ℝ) 1) S := by
  intro t ht
  by_cases htd : t ≤ delta
  · simp only [attachPath, ite_eq_left htd]
    exact hL (rescale_parameter_maps hd0 ⟨ht.1, htd⟩)
  · by_cases htm : t ≤ 1 - delta
    · simp only [attachPath, ite_eq_right htd, ite_eq_left htm]
      exact hP (rescale_parameter_maps (show delta < 1 - delta by linarith)
        ⟨(not_le.mp htd).le, htm⟩)
    · simp only [attachPath, ite_eq_right htd, ite_eq_right htm]
      exact hR (rescale_parameter_maps (show 1 - delta < 1 by linarith)
        ⟨(not_le.mp htm).le, ht.2⟩)

/-- The weighted concatenation formula is a direct specialization of additivity
and the existing local-in-the-curve property. -/
theorem weightedLen_concat {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    {P Q : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hPQ : P b = Q b) :
    D.weightedLen w (fun t => if t ≤ b then P t else Q t) a c =
      D.weightedLen w P a b + D.weightedLen w Q b c := by
  rw [← D.weightedLen_add w _ hab hbc]
  congr 1
  · apply weightedLength_congr
    intro t ht
    simp only [Function.comp_apply, ite_eq_left ht.2]
  · apply weightedLength_congr
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · simp only [Function.comp_apply, ite_eq_left le_rfl, hPQ]
    · simp only [Function.comp_apply, ite_eq_right h.not_ge]

/-- Attaching two access paths adds exactly their metric lengths. -/
theorem len_attachPath {X : Type*} (D : ExtMetric X) {L P R : ℝ → X}
    {delta : ℝ} (hd0 : 0 < delta) (hd2 : delta < 1 / 2)
    (hLP : L 1 = P 0) (hPR : P 1 = R 0) :
    D.len (attachPath delta L P R) 0 1 = D.len L 0 1 + D.len P 0 1 + D.len R 0 1 := by
  have hdm : delta < 1 - delta := by linarith
  have hdr : 1 - delta < 1 := by linarith
  have hPR' : rescaleUnit P delta (1 - delta) (1 - delta) =
      rescaleUnit R (1 - delta) 1 (1 - delta) := by
    simpa only [rescaleUnit_right P hdm, rescaleUnit_left] using hPR
  have hLP' : rescaleUnit L 0 delta delta =
      (if delta ≤ 1 - delta then rescaleUnit P delta (1 - delta) delta
        else rescaleUnit R (1 - delta) 1 delta) := by
    rw [rescaleUnit_right L hd0, ite_eq_left hdm.le, rescaleUnit_left]
    exact hLP
  have hfirst := curveLength_concat (X := D.Space)
    (P := D.pt ∘ rescaleUnit L 0 delta)
    (Q := D.pt ∘ (fun t => if t ≤ 1 - delta then rescaleUnit P delta (1 - delta) t
      else rescaleUnit R (1 - delta) 1 t)) hd0.le
    (show delta ≤ 1 by linarith) (congrArg D.pt hLP')
  have hsecond := curveLength_concat (X := D.Space)
    (P := D.pt ∘ rescaleUnit P delta (1 - delta))
    (Q := D.pt ∘ rescaleUnit R (1 - delta) 1) hdm.le hdr.le
    (congrArg D.pt hPR')
  have hfirst' : D.len (attachPath delta L P R) 0 1 =
      D.len (rescaleUnit L 0 delta) 0 delta +
      D.len (fun t => if t ≤ 1 - delta then rescaleUnit P delta (1 - delta) t
        else rescaleUnit R (1 - delta) 1 t) delta 1 := by
    exact hfirst
  rw [hfirst']
  have hsecond' : D.len (fun t => if t ≤ 1 - delta then rescaleUnit P delta (1 - delta) t
      else rescaleUnit R (1 - delta) 1 t) delta 1 =
      D.len (rescaleUnit P delta (1 - delta)) delta (1 - delta) +
      D.len (rescaleUnit R (1 - delta) 1) (1 - delta) 1 := hsecond
  rw [hsecond', len_rescaleUnit D L hd0, len_rescaleUnit D P hdm,
    len_rescaleUnit D R hdr, add_assoc]

/-- The same attachment identity holds for every common weight. -/
theorem weightedLen_attachPath {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    {L P R : ℝ → X} {delta : ℝ} (hd0 : 0 < delta) (hd2 : delta < 1 / 2)
    (hLP : L 1 = P 0) (hPR : P 1 = R 0) :
    D.weightedLen w (attachPath delta L P R) 0 1 =
      D.weightedLen w L 0 1 + D.weightedLen w P 0 1 + D.weightedLen w R 0 1 := by
  have hdm : delta < 1 - delta := by linarith
  have hdr : 1 - delta < 1 := by linarith
  have hPR' : rescaleUnit P delta (1 - delta) (1 - delta) =
      rescaleUnit R (1 - delta) 1 (1 - delta) := by
    simpa only [rescaleUnit_right P hdm, rescaleUnit_left] using hPR
  have hLP' : rescaleUnit L 0 delta delta =
      (if delta ≤ 1 - delta then rescaleUnit P delta (1 - delta) delta
        else rescaleUnit R (1 - delta) 1 delta) := by
    rw [rescaleUnit_right L hd0, ite_eq_left hdm.le, rescaleUnit_left]
    exact hLP
  rw [show attachPath delta L P R = (fun t => if t ≤ delta then rescaleUnit L 0 delta t
      else (fun u => if u ≤ 1 - delta then rescaleUnit P delta (1 - delta) u
        else rescaleUnit R (1 - delta) 1 u) t) from rfl,
    weightedLen_concat D w hd0.le (show delta ≤ 1 by linarith) hLP',
    weightedLen_concat D w hdm.le hdr.le hPR',
    weightedLen_rescaleUnit D w L hd0, weightedLen_rescaleUnit D w P hdm,
    weightedLen_rescaleUnit D w R hdr, add_assoc]

/-- Endpoint pieces confined to shrinking neighborhoods and assigned shrinking
time preserve the original edge in the uniform topology. -/
theorem tendstoUniformlyOn_attachPath {X : Type*} [MetricSpace X]
    {P : ℝ → X} (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    {L R : ℕ → ℝ → X} {delta eps : ℕ → ℝ}
    (hd0 : ∀ n, 0 < delta n) (hd2 : ∀ n, delta n < 1 / 2)
    (hdlim : Tendsto delta atTop (𝓝 0)) (helim : Tendsto eps atTop (𝓝 0))
    (hL : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (L n t) (P 0) ≤ eps n)
    (hR : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (R n t) (P 1) ≤ eps n) :
    TendstoUniformlyOn (fun n => attachPath (delta n) (L n) P (R n)) P atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  have hUC := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP)
  obtain ⟨eta, heta, hmod⟩ := hUC (e / 2) (by linarith)
  have hdsmall := hdlim.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 4) (eta / 2) by positivity))
  have hesmall := helim.eventually (gt_mem_nhds (show (0 : ℝ) < e / 2 by linarith))
  filter_upwards [hdsmall, hesmall] with n hdn hen
  have hd4 : delta n < 1 / 4 := hdn.trans_le (min_le_left _ _)
  have hdeta : 2 * delta n < eta := by
    have := hdn.trans_le (min_le_right _ _)
    linarith
  intro t ht
  by_cases htd : t ≤ delta n
  · have harg := rescale_parameter_maps (hd0 n) ⟨ht.1, htd⟩
    have htime : dist t (0 : ℝ) < eta := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [hd0 n]
    have hbase := hmod t ht 0 ⟨le_rfl, zero_le_one⟩ htime
    have hacc := hL n ((t - 0) / (delta n - 0)) harg
    have htri := dist_triangle (P t) (P 0) (L n ((t - 0) / (delta n - 0)))
    rw [dist_comm (P 0)] at htri
    simp only [attachPath, ite_eq_left htd, rescaleUnit]
    linarith
  · by_cases htm : t ≤ 1 - delta n
    · let r := (t - delta n) / ((1 - delta n) - delta n)
      have harg : r ∈ Icc (0 : ℝ) 1 :=
        rescale_parameter_maps (show delta n < 1 - delta n by linarith [hd2 n])
          ⟨(not_le.mp htd).le, htm⟩
      have hden : 0 < (1 - delta n) - delta n := by linarith [hd2 n]
      have hu : r ≤ t + 2 * delta n := by
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg (hd0 n).le
          (show 0 ≤ 3 - 2 * t - 4 * delta n by linarith [ht.2])
        nlinarith
      have hl : t - 2 * delta n ≤ r := by
        apply (le_div_iff₀ hden).mpr
        have hp := mul_nonneg (hd0 n).le
          (show 0 ≤ 1 + 2 * t - 4 * delta n by linarith [ht.1])
        nlinarith
      have htime : dist t r < eta := by
        rw [Real.dist_eq]
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hdeta
      have hbase := hmod t ht r harg htime
      simp only [attachPath, ite_eq_right htd, ite_eq_left htm, rescaleUnit]
      exact hbase.trans (by linarith)
    · have harg := rescale_parameter_maps (show 1 - delta n < 1 by linarith [hd0 n])
        ⟨(not_le.mp htm).le, ht.2⟩
      have htime : dist t (1 : ℝ) < eta := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
        linarith [not_le.mp htm, hd0 n]
      have hbase := hmod t ht 1 ⟨zero_le_one, le_rfl⟩ htime
      have hacc := hR n ((t - (1 - delta n)) / (1 - (1 - delta n))) harg
      have htri := dist_triangle (P t) (P 1)
        (R n ((t - (1 - delta n)) / (1 - (1 - delta n))))
      rw [dist_comm (P 1)] at htri
      simp only [attachPath, ite_eq_right htd, ite_eq_right htm, rescaleUnit]
      linarith

/-- A concrete strictly positive vanishing time allocated to each endpoint. -/
def attachmentTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

theorem attachmentTime_pos (n : ℕ) : 0 < attachmentTime n := by
  unfold attachmentTime
  positivity

theorem attachmentTime_lt_half (n : ℕ) : attachmentTime n < 1 / 2 := by
  unfold attachmentTime
  apply (div_lt_iff₀ (show (0 : ℝ) < (n : ℝ) + 4 by positivity)).mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem attachmentTime_tendsto : Tendsto attachmentTime atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0)
  have h : Tendsto (fun n : ℕ => 1 / ((n + 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 4).mpr tendsto_one_div_atTop_nhds_zero_nat
  simpa only [attachmentTime, Nat.cast_add, Nat.cast_ofNat] using h

/-- The concatenation is a curve in the original metric topology. -/
theorem isCurve_attachPath {X : Type*} (D : ExtMetric X) {L P R : ℝ → X}
    {delta : ℝ} (hd0 : 0 < delta) (hd2 : delta < 1 / 2)
    (hLP : L 1 = P 0) (hPR : P 1 = R 0)
    (hL : D.IsCurve L 0 1) (hP : D.IsCurve P 0 1) (hR : D.IsCurve R 0 1) :
    D.IsCurve (attachPath delta L P R) 0 1 := by
  exact ⟨zero_le_one, continuousOn_attachPath (X := D.Space)
    (L := D.pt ∘ L) (P := D.pt ∘ P) (R := D.pt ∘ R) hd0 hd2
    (congrArg D.pt hLP) (congrArg D.pt hPR) hL.2 hP.2 hR.2⟩

/-- SV-17.8's endpoint attachment lemma: incidence, ambient and metric
continuity, buffer containment, uniform convergence and all cost identities
hold for one and the same attached sequence. -/
theorem exists_attached_paths {X : Type*} [MetricSpace X] (D : ExtMetric X)
    {P : ℝ → X} (hP : D.IsCurve P 0 1) (hPa : ContinuousOn P (Icc (0 : ℝ) 1))
    {L R : ℕ → ℝ → X} (hL : ∀ n, D.IsCurve (L n) 0 1)
    (hR : ∀ n, D.IsCurve (R n) 0 1)
    (hLa : ∀ n, ContinuousOn (L n) (Icc (0 : ℝ) 1))
    (hRa : ∀ n, ContinuousOn (R n) (Icc (0 : ℝ) 1))
    (hLP : ∀ n, L n 1 = P 0) (hPR : ∀ n, P 1 = R n 0)
    {S : Set X} (hPS : MapsTo P (Icc (0 : ℝ) 1) S)
    (hLS : ∀ n, MapsTo (L n) (Icc (0 : ℝ) 1) S)
    (hRS : ∀ n, MapsTo (R n) (Icc (0 : ℝ) 1) S)
    {eps : ℕ → ℝ} (heps : Tendsto eps atTop (𝓝 0))
    (hLsmall : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (L n t) (P 0) ≤ eps n)
    (hRsmall : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (R n t) (P 1) ≤ eps n) :
    ∃ Q : ℕ → ℝ → X, TendstoUniformlyOn Q P atTop (Icc (0 : ℝ) 1) ∧
      ∀ n, D.IsCurve (Q n) 0 1 ∧ ContinuousOn (Q n) (Icc (0 : ℝ) 1) ∧
        MapsTo (Q n) (Icc (0 : ℝ) 1) S ∧ Q n 0 = L n 0 ∧ Q n 1 = R n 1 ∧
        D.len (Q n) 0 1 = D.len (L n) 0 1 + D.len P 0 1 + D.len (R n) 0 1 ∧
        ∀ w : X → ℝ, D.weightedLen w (Q n) 0 1 =
          D.weightedLen w (L n) 0 1 + D.weightedLen w P 0 1 + D.weightedLen w (R n) 0 1 := by
  refine ⟨fun n => attachPath (attachmentTime n) (L n) P (R n),
    tendstoUniformlyOn_attachPath hPa attachmentTime_pos attachmentTime_lt_half
      attachmentTime_tendsto heps hLsmall hRsmall, ?_⟩
  intro n
  refine ⟨isCurve_attachPath D (attachmentTime_pos n) (attachmentTime_lt_half n)
      (hLP n) (hPR n) (hL n) hP (hR n),
    continuousOn_attachPath (attachmentTime_pos n) (attachmentTime_lt_half n)
      (hLP n) (hPR n) (hLa n) hPa (hRa n),
    mapsTo_attachPath (attachmentTime_pos n) (attachmentTime_lt_half n) (hLS n) hPS (hRS n),
    attachPath_left (attachmentTime_pos n),
    attachPath_right (attachmentTime_pos n) (attachmentTime_lt_half n),
    len_attachPath D (attachmentTime_pos n) (attachmentTime_lt_half n) (hLP n) (hPR n), ?_⟩
  intro w
  exact weightedLen_attachPath D w (attachmentTime_pos n) (attachmentTime_lt_half n)
    (hLP n) (hPR n)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.continuousOn_attachPath
#print axioms PositiveQMetric.S17.mapsTo_attachPath
#print axioms PositiveQMetric.S17.len_attachPath
#print axioms PositiveQMetric.S17.weightedLen_attachPath
#print axioms PositiveQMetric.S17.tendstoUniformlyOn_attachPath
#print axioms PositiveQMetric.S17.isCurve_attachPath
#print axioms PositiveQMetric.S17.exists_attached_paths
