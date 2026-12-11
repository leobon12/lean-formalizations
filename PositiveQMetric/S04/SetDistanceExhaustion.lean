import PositiveQMetric.S04.CrossingConcentration
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# SV-04.3: localization of unrestricted compact-set distances

Paper Lemma 4.1 / (4.4), text lines 911–949. Each competing path has compact
image, so increasing bounded constraints recover the unrestricted infimum.
This adapter is needed before applying compact-region Gaussian concentration;
a global unconstrained distance is not a compact-sup functional.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Increasing constraints recover the genuine set distance whenever every
competing path eventually fits. The joinability premise excludes the real
library infimum's empty-path convention at every exhaustion stage. -/
theorem lfppSetDist_tendsto_of_exhaustion {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {A B V : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty)
    (U : ℕ → Set (Space d)) (hU : Monotone U) (hUV : ∀ k, U k ⊆ V)
    (hj : ∀ k, ∀ x ∈ A, ∀ y ∈ B, PcwJoined (U k) x y)
    (hex : ∀ x ∈ A, ∀ y ∈ B, ∀ P : ℝ → Space d, IsPcwC1Path P x y →
      MapsTo P (Icc 0 1) V → ∃ k, MapsTo P (Icc 0 1) (U k)) :
    Tendsto (fun k => lfppSetDist ξ φ (U k) A B) atTop (𝓝 (lfppSetDist ξ φ V A B)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_lfppDistOn_lt hA hB
    (show lfppSetDist ξ φ V A B < lfppSetDist ξ φ V A B + ε / 2 by linarith)
  obtain ⟨P, hP, hPV, hcost⟩ := exists_lfppLength_lt ((hj 0 x hx y hy).mono (hUV 0))
    (show lfppDistOn ξ φ V x y < lfppSetDist ξ φ V A B + ε by linarith)
  obtain ⟨k, hk⟩ := hex x hx y hy P hP hPV
  refine ⟨k, fun n hkn => ?_⟩
  have hlo := lfppSetDist_mono_domain (ξ := ξ) (φ := φ) hA hB (hUV n) (hj n)
  have hhi : lfppSetDist ξ φ (U n) A B ≤ lfppLength ξ φ P :=
    (lfppSetDist_le hx hy).trans (lfppDistOn_le_lfppLength hP (hk.mono_right (hU hkn)))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- A compact path image fits in one member of a growing closed-ball
exhaustion; the starting radius may already contain both endpoint sets. -/
theorem pcwPath_fits_closedBall_exhaustion {d : ℕ} {x y : Space d}
    {P : ℝ → Space d} (hP : IsPcwC1Path P x y) (R : ℝ) :
    ∃ k : ℕ, MapsTo P (Icc 0 1) (closedBall 0 (R + k)) := by
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hP.continuousOn).isBounded.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_ge (S - R)
  refine ⟨k, fun t ht => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hh := hS (P t) ⟨t, ht, rfl⟩
  linarith

/-- Source specialization: bounded cubes/balls exhaust the unrestricted
compact-set path distance. No compactness of the chosen endpoint sets is
needed beyond their containment in the initial ball. -/
theorem lfppSetDist_closedBall_tendsto {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {A B : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty) {R : ℝ}
    (hAR : A ⊆ closedBall 0 R) (hBR : B ⊆ closedBall 0 R) :
    Tendsto (fun k : ℕ => lfppSetDist ξ φ (closedBall 0 (R + k)) A B)
      atTop (𝓝 (lfppSetDist ξ φ univ A B)) := by
  apply lfppSetDist_tendsto_of_exhaustion ξ φ hA hB
    (fun k => closedBall 0 (R + k))
  · intro m n hmn
    exact closedBall_subset_closedBall (by exact_mod_cast add_le_add (le_refl R) (Nat.cast_le.mpr hmn))
  · exact fun _ => subset_univ _
  · intro k x hx y hy
    exact PcwJoined.of_convex (convex_closedBall _ _)
      (closedBall_subset_closedBall (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (hAR hx))
      (closedBall_subset_closedBall (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (hBR hy))
  · exact fun x _ y _ P hP _ => pcwPath_fits_closedBall_exhaustion hP R

/-- A single compact field supremum dominates all logarithms in the
exhaustion. The lower bound uses only a compact exit neighborhood of `A`,
even though competitors may wander arbitrarily far. -/
theorem log_lfppSetDist_closedBall_uniform_bound {d : ℕ} (ξ : ℝ)
    {A B : Set (Space d)} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsClosed B) (hBne : B.Nonempty) (hAB : Disjoint A B) {R : ℝ}
    (hAR : A ⊆ closedBall 0 R) (hBR : B ⊆ closedBall 0 R) :
    ∃ K : Set (Space d), IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : Space d → ℝ, Continuous φ → ∀ n : ℕ,
        |Real.log (lfppSetDist ξ φ (closedBall 0 (R + n)) A B)| ≤
          C + |ξ| * ⨆ z : K, |φ z| := by
  obtain ⟨δ, hδ, hdisj⟩ := hAB.exists_cthickenings hA hB
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have hxy : x ≠ y := by intro h; exact Set.disjoint_left.mp hAB hx (h ▸ hy)
  have hl : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  let K := Metric.cthickening δ A ∪ closedBall (0 : Space d) R
  have hK : IsCompact K := (hA.cthickening (r := δ)).union (isCompact_closedBall 0 R)
  refine ⟨K, hK, |Real.log δ| + |Real.log ‖y - x‖|, by positivity, ?_⟩
  intro φ hφ n
  let S := ⨆ z : K, |φ z|
  have hS : 0 ≤ S := iSup_abs_nonneg K φ
  have hφS : ∀ z ∈ K, |φ z| ≤ S := fun z hz => abs_le_iSup_abs_of_isCompact hK hφ hz
  have hsub : closedBall (0 : Space d) R ⊆ closedBall 0 (R + n) :=
    closedBall_subset_closedBall (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hj : ∀ a ∈ A, ∀ b ∈ B, PcwJoined (closedBall 0 (R + n)) a b :=
    fun a ha b hb => PcwJoined.of_convex (convex_closedBall _ _) (hsub (hAR ha)) (hsub (hBR hb))
  have hsep : ∀ a ∈ A, ∀ b ∈ B, δ ≤ ‖b - a‖ := by
    intro a ha b hb
    by_contra h
    have hb' : b ∈ Metric.cthickening δ A :=
      Metric.closedBall_subset_cthickening ha δ (by
        rw [mem_closedBall, dist_eq_norm]; exact (lt_of_not_ge h).le)
    exact Set.disjoint_left.mp hdisj hb' (Metric.self_subset_cthickening B hb)
  have hlo : Real.exp (-|ξ| * S) * δ ≤ lfppSetDist ξ φ (closedBall 0 (R + n)) A B := by
    apply exp_mul_le_lfppSetDist hφ ⟨x, hx⟩ ⟨y, hy⟩ hsep _ hj
    intro a ha z hz
    have hh := hφS z (Or.inl (Metric.closedBall_subset_cthickening ha δ hz))
    have hab := neg_abs_le (ξ * φ z)
    rw [abs_mul] at hab
    nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg ξ)]
  have hhi : lfppSetDist ξ φ (closedBall 0 (R + n)) A B ≤ Real.exp (|ξ| * S) * ‖y - x‖ := by
    refine (lfppSetDist_le hx hy).trans ?_
    apply lfppDistOn_le_of_segment hφ
      ((mapsTo_segPath (convex_closedBall 0 R) (hAR hx) (hBR hy)).mono_right hsub)
    intro t ht
    apply Real.exp_le_exp.mpr
    have hh := hφS _ (Or.inr (mapsTo_segPath (convex_closedBall 0 R) (hAR hx) (hBR hy) ht))
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hh (abs_nonneg ξ))
  have hpos : 0 < lfppSetDist ξ φ (closedBall 0 (R + n)) A B :=
    (mul_pos (Real.exp_pos _) hδ).trans_le hlo
  have hloglo := Real.log_le_log (mul_pos (Real.exp_pos _) hδ) hlo
  have hloghi := Real.log_le_log hpos hhi
  rw [Real.log_mul (Real.exp_pos _).ne' hδ.ne', Real.log_exp] at hloglo
  rw [Real.log_mul (Real.exp_pos _).ne' hl.ne', Real.log_exp] at hloghi
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self (Real.log δ), neg_abs_le (Real.log δ),
    le_abs_self (Real.log ‖y - x‖), neg_abs_le (Real.log ‖y - x‖)]

/-- SV-04.3's unrestricted-set sharp-band concentration and integrability.
The compact exhaustion is inside the proof; no global compact-sup premise is
imposed on the unrestricted distance. -/
theorem unrestricted_log_setDistance_concentration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {Y : Space d → Ω → ℝ}
    (hY : IsBandVersion P W K.1 a b Y) (ξ : ℝ)
    {A B : Set (Space d)} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) (hAB : Disjoint A B) :
    Integrable (fun ω => Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B)) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B) -
        ∫ ω, Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * Real.log (b / a)))) := by
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨R, hR, hbound⟩ := (hA.union hB).isBounded.exists_pos_norm_le
  have hAR : A ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    exact hbound z (Or.inl hz)
  have hBR : B ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    exact hbound z (Or.inr hz)
  obtain ⟨V, hV, C, hC, hdom⟩ :=
    log_lfppSetDist_closedBall_uniform_bound ξ hA hAne hB.isClosed hBne hAB hAR hBR
  let Zk := fun k : ℕ => fun ω => Real.log (lfppSetDist ξ (fun z => Y z ω) (closedBall 0 (R + k)) A B)
  let Z := fun ω => Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B)
  let G := fun ω => C + |ξ| * ⨆ z : V, |Y z ω|
  have hG : Integrable G P := (integrable_const C).add
    ((hY.integrable_iSup_abs_of_isCompact K.2 hW ha hV).const_mul |ξ|)
  have hdom' : ∀ k ω, |Zk k ω| ≤ G ω := fun k ω => hdom _ (hY.continuous ω) k
  have hmeask : ∀ k, Measurable (Zk k) := fun k =>
    measurable_log_of_logLipschitz hY (isCompact_closedBall 0 (R + k)) ξ
      (isSupLipschitzOn_log_lfppSetDist ξ (Subset.refl _) A B)
  have hpos : ∀ ω, 0 < lfppSetDist ξ (fun z => Y z ω) univ A B := fun ω =>
    lfppSetDist_pos (hY.continuous ω) hA hAne hB.isClosed hBne hAB
      (fun x _ y _ => pcwJoined_univ x y)
  have hlim : ∀ ω, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω)) := fun ω =>
    (Real.continuousAt_log (hpos ω).ne').tendsto.comp
      (lfppSetDist_closedBall_tendsto ξ (fun z => Y z ω) hAne hBne hAR hBR)
  have hm : Measurable Z :=
    (measurable_lfppSetDist hY.continuous hY.measurable isOpen_univ convex_univ.isPreconnected
      (subset_univ _) (subset_univ _) ξ).log
  have hglobal : ∀ ω, |Z ω| ≤ G ω := fun ω =>
    le_of_tendsto (hlim ω).abs (Eventually.of_forall fun k => hdom' k ω)
  refine ⟨Integrable.mono' hG hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs] using hglobal ω
  · intro t ht
    exact measure_abs_sub_integral_ge_le_of_tendsto
      (fun k => (hmeask k).aestronglyMeasurable) hG hdom' hlim (by fun_prop)
      (fun k u hu => measure_abs_log_lfppSetDist_sub_ge_le K.2 hW ha hab hY ξ
        (isCompact_closedBall 0 (R + k)) (Subset.refl _) A B hu) ht

/-- Fixed lower quantiles of an unrestricted compact-set distance lie in
the same Gaussian mean window. Atoms in the law are permitted. -/
theorem unrestricted_setDistance_quantile_mean_window {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Space d → Ω → ℝ}
    (hY : IsBandVersion P W K.1 a b Y) {ξ : ℝ} (hξ : ξ ≠ 0)
    {A B : Set (Space d)} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) (hAB : Disjoint A B)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    |Real.log (LQGMetric.lowerQuantile (P.map fun ω =>
        lfppSetDist ξ (fun z => Y z ω) univ A B) (ENNReal.ofReal q)) -
      ∫ ω, Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B) ∂P| ≤
      quantileConst q * |ξ| * Real.sqrt (Real.log (b / a)) := by
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hm := measurable_lfppSetDist hY.continuous hY.measurable isOpen_univ
    convex_univ.isPreconnected (subset_univ A) (subset_univ B) ξ
  have hpos : ∀ᵐ ω ∂P, 0 < lfppSetDist ξ (fun z => Y z ω) univ A B := ae_of_all _ fun ω =>
    lfppSetDist_pos (hY.continuous ω) hA hAne hB.isClosed hBne hAB
      (fun x _ y _ => pcwJoined_univ x y)
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hσ : 0 < |ξ| * Real.sqrt (Real.log (b / a)) := mul_pos (abs_pos.mpr hξ)
    (Real.sqrt_pos.mpr hlog)
  have ht := (unrestricted_log_setDistance_concentration hW K ha hab.le hY ξ hA hAne hB hBne hAB).2
  have ht' : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ |Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B) -
      ∫ ω, Real.log (lfppSetDist ξ (fun z => Y z ω) univ A B) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (|ξ| * Real.sqrt (Real.log (b / a))) ^ 2))) := by
    simpa only [mul_pow, sq_abs, Real.sq_sqrt hlog.le, mul_assoc] using ht
  have hh := abs_lowerQuantile_sub_le_of_tail hm.aemeasurable.log hσ ht'
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  rw [← log_lowerQuantile_map_eq hm.aemeasurable hpos (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)] at hh
  simpa only [ENNReal.toReal_ofReal hq0.le, mul_comm, mul_left_comm, mul_assoc] using hh

end PositiveQMetric

#print axioms PositiveQMetric.lfppSetDist_tendsto_of_exhaustion
#print axioms PositiveQMetric.pcwPath_fits_closedBall_exhaustion
#print axioms PositiveQMetric.lfppSetDist_closedBall_tendsto
#print axioms PositiveQMetric.log_lfppSetDist_closedBall_uniform_bound
#print axioms PositiveQMetric.unrestricted_log_setDistance_concentration
#print axioms PositiveQMetric.unrestricted_setDistance_quantile_mean_window
