import PositiveQMetric.S17.Contract
import PositiveQMetric.S17.LocalWorkingEvent

/-!
# SV-17.20/22 localization: certificates imply the local per-code obligations

Blueprint SV-17.20 (local version) and SV-17.22, Lemma 13.26, paper pp. 75–76.
"A globally admissible finite competitor has this budget ≤ A … Conversely this
budget controls every original gate-arm segment … Thus the proof of steps
13–16, which only uses these gate-arm bounds and chronological order, holds for
the stronger universal class of locally admissible codes."

* `wSpan_of_localBudget`: the literal local budget `LocalBudget_{B,W} ≤ A`
  bounds the weighted length of every real-time interval whose image lies in
  `W ∩ B` (rational subintervals exhaust it; the weighted clock is continuous).
* `wCurve_of_localRectifiable`: local rectifiability gives metric continuity
  on every such interval.
* `WallCertificate.localPathObligation_of_valid`: a valid certificate whose
  wall constraint, closed gate buffers, body and `L` lie in the data buffer `B`
  gives the ordinary-path obligation of the local working event for every
  locally admissible code.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The local budget bounds every real-time weighted length in `W ∩ B`. -/
theorem wSpan_of_localBudget {X : Type*} [TopologicalSpace X] (D : LSCMetric X)
    (w : X → ℝ) (hwD : Continuous (w ∘ D.toExtMetric.val)) (hpos : ∀ x, 0 < w x)
    (B W : Set X) (A : ℝ) (P : ℝ → X) (hP : Continuous P)
    (hlocal : LocalRectifiableIn D.toExtMetric B P)
    (hbudget : LocalBudget D.toExtMetric w B W P ≤ ENNReal.ofReal A) :
    WSpan D.toExtMetric w (W ∩ B) A P := by
  intro s t hs0 hst ht1 hW
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [ExtMetric.weightedLen, weightedLength_self]
    exact bot_le
  have hBW : MapsTo P (Icc s t) (B ∩ W) := fun r hr => ⟨(hW hr).2, (hW hr).1⟩
  have hsJ : s ∈ Icc s t := left_mem_Icc.mpr hst
  have htJ : t ∈ Icc s t := right_mem_Icc.mpr hst
  have hDfin := hlocal s t hs0 hst ht1 (fun r hr => (hW hr).2)
  have hPD := D.continuousOn_of_finite_len hP.continuousOn hDfin
  let F := D.toExtMetric.weighted w hwD hpos
  obtain ⟨hPF, hFfin⟩ :=
    (D.toExtMetric.rectifiable_weighted_iff w hwD hpos hst).mpr ⟨hPD, hDfin.ne⟩
  let σ : ℝ → ℝ := variationOnFromTo (F.pt ∘ P) (Icc s t) s
  have hσ : ContinuousOn σ (Icc s t) := continuousOn_variationOnFromTo hst hPF hFfin
  obtain ⟨q, _, hq, hqlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
    (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hlt
  obtain ⟨r, _, hr, hrlim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hlt
  have hqJ (n : ℕ) : (q n : ℝ) ∈ Icc s t := Ioo_subset_Icc_self (hq n)
  have hrJ (n : ℕ) : (r n : ℝ) ∈ Icc s t := Ioo_subset_Icc_self (hr n)
  have hqσ : Tendsto (fun n => σ (q n)) atTop (𝓝 (σ s)) :=
    (hσ s hsJ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hqlim, Eventually.of_forall hqJ⟩)
  have hrσ : Tendsto (fun n => σ (r n)) atTop (𝓝 (σ t)) :=
    (hσ t htJ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hrlim, Eventually.of_forall hrJ⟩)
  have horder : ∀ᶠ n in atTop, (q n : ℝ) < r n := hqlim.eventually_lt hrlim hlt
  have hlenlim : Tendsto (fun n => D.toExtMetric.weightedLen w P (q n) (r n)) atTop
      (𝓝 (D.toExtMetric.weightedLen w P s t)) := by
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrσ.sub hqσ)
    have hslen : D.toExtMetric.weightedLen w P s t = ENNReal.ofReal (σ t - σ s) := by
      rw [← D.toExtMetric.len_weighted w hwD hpos hPD]
      exact len_eq_clock_increment F hFfin hsJ htJ hst
    rw [hslen]
    apply hlim.congr'
    filter_upwards [horder] with n hn
    have hnsub : Icc (q n : ℝ) (r n) ⊆ Icc s t := Icc_subset_Icc (hqJ n).1 (hrJ n).2
    rw [← D.toExtMetric.len_weighted w hwD hpos (hPD.mono hnsub)]
    exact (len_eq_clock_increment F hFfin (hqJ n) (hrJ n) hn.le).symm
  apply isClosed_Iic.mem_of_tendsto hlenlim
  filter_upwards [horder] with n hn
  have hnsub : Icc (q n : ℝ) (r n) ⊆ Icc s t := Icc_subset_Icc (hqJ n).1 (hrJ n).2
  exact (weightedLen_le_localBudget_rational D w B W P hP hlocal (hs0.trans (hqJ n).1)
    (by exact_mod_cast hn.le) ((hrJ n).2.trans ht1) (hBW.mono_left hnsub)).trans hbudget

/-- Local rectifiability gives metric continuity on intervals inside `B`. -/
theorem wCurve_of_localRectifiable {X : Type*} [TopologicalSpace X] (D : LSCMetric X)
    {B W : Set X} {P : ℝ → X} (hP : Continuous P)
    (hlocal : LocalRectifiableIn D.toExtMetric B P) : WCurve D.toExtMetric (W ∩ B) P :=
  fun s t hs hst ht hW => ⟨hst, D.continuousOn_of_finite_len hP.continuousOn
    (hlocal s t hs hst ht fun r hr => (hW hr).2)⟩

namespace WallCertificate

variable {X : Type*} [MetricSpace X] (cert : WallCertificate X)

/-- SV-17.20/22: a valid certificate gives the ordinary-path obligation of the
local working event for every locally admissible code, provided the data buffer
`B` contains the wall constraint, the closed gate buffers, the body and `L`. -/
theorem localPathObligation_of_valid {S : Type*} (Dm Em : S → LSCMetric X) (s : S)
    (eligible : Set (X × X)) (hv : cert.Valid (Dm s) (Em s) eligible)
    (hwD : Continuous (cert.weight ∘ (Dm s).toExtMetric.val))
    {B : Set X} (hconstrB : cert.outerWall.constraint ⊆ B)
    (hleafB : ∀ i, closure (cert.leafOuter i) ⊆ B)
    (hcutB : ∀ R s, closure (cert.cutOuter R s) ⊆ B)
    (hbodyB : cert.body ⊆ B) (hLB : cert.L ⊆ B) (P : C(unitInterval, X))
    (hP : (s, P) ∈ localAdmissibleCodes Dm Em cert.weight B cert.W cert.A) :
    (s, P) ∈ localPathObligation Dm Em cert.weight cert.U cert.b cert.c1 cert.profile
      cert.buffers (ENNReal.ofReal cert.ε₀) (ENNReal.ofReal cert.rRest) := by
  obtain ⟨⟨hlocD, hbudget, h0, h1⟩, hlocE⟩ := hP
  have hPc : Continuous (IccExtend zero_le_one P) := P.continuous.Icc_extend'
  have hpos : ∀ x, 0 < cert.weight x := fun x => Real.exp_pos _
  exact cert.pathClauses (Dm s) (Em s) eligible hv inter_subset_left
    (subset_inter cert.outer_constraint_W hconstrB)
    (fun i => subset_inter (cert.leafOuter_W i) (hleafB i))
    (fun R b => subset_inter (cert.cutOuter_W R b) (hcutB R b))
    (subset_inter cert.body_W hbodyB) (subset_inter cert.L_sub_W hLB) P
    (wCurve_of_localRectifiable (Dm s) hPc hlocD) (wCurve_of_localRectifiable (Em s) hPc hlocE)
    (wSpan_of_localBudget (Dm s) cert.weight hwD hpos B cert.W cert.A _ hPc hlocD hbudget) h0 h1

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.wSpan_of_localBudget
#print axioms PositiveQMetric.S17.wCurve_of_localRectifiable
#print axioms PositiveQMetric.S17.WallCertificate.localPathObligation_of_valid
