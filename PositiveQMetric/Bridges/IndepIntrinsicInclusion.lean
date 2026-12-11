import PositiveQMetric.Bridges.IndepIntrinsic
import PositiveQMetric.S14.ArmArclength

/-!
# INDEP-1, repair F1 (I): the intrinsic test implies literal mixed success

"The strict reserve above ensures that the intrinsic success tests … imply actual paths with
the displayed bounds" (text lines 3209–3211).

Let `D, E` be separating metrics on `Fin d → ℝ` whose identity maps to the Euclidean topology
are continuous, and suppose the local data are the true constrained metrics:
`dA = D[A]`, `eA = E[A]` on the closed test band `A = testBand z r`, and `eKlim eK j = E[K_j]`
for compact sets `K_j` inside the working annulus. Then
`IntrinsicSuccess dA eA eK ε A C z r → S14.MixedSuccess D E ε A C z r`
(`mixedSuccess_of_intrinsic`). Ingredients:

* `exists_armCode_of_rectArm`: every rectifiable arm has a unit-interval code (its arclength
  reparametrization, rescaled) that passes the Borel arm test, has no larger constrained length,
  and only visits points of the arm;
* `actualConnector_of_internalEDist_lt`: an internal distance below a cost in a subset of the
  working annulus gives an actual connector with that cost;
* the seed penalty forces a Euclidean-separated contact, which certifies nonsingularity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

/-- The internal distance in `Y` is at most the length of a metric-continuous curve in `Y`. -/
theorem internalEDist_le_curveLength_of_mapsTo {Z : Type*} [PseudoEMetricSpace Z] {Y : Set Z}
    {Q : ℝ → Z} {a b : ℝ} (hab : a ≤ b) (hQ : ContinuousOn Q (Icc a b))
    (hY : MapsTo Q (Icc a b) Y) : internalEDist Y (Q a) (Q b) ≤ curveLength Q a b := by
  obtain ⟨γ, hγ, hrange⟩ := exists_path_of_curve hab hQ
  refine (internalEDist_le_pathLength γ fun t => ?_).trans hγ.le
  obtain ⟨s, hs, hst⟩ := hrange ⟨t, rfl⟩
  rw [← hst]
  exact hY hs

/-- The constrained metric of an extended metric is at most the length of a contained curve. -/
theorem internalEDist_le_len {α : Type*} (D : ExtMetric α) {Y : Set α} {P : ℝ → α} {a b : ℝ}
    (hab : a ≤ b) (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hY : MapsTo P (Icc a b) Y) :
    internalEDist (D.pt '' Y) (D.pt (P a)) (D.pt (P b)) ≤ D.len P a b :=
  internalEDist_le_curveLength_of_mapsTo hab hP fun t ht => ⟨P t, hY ht, rfl⟩

/-- An internal distance below `c` in a subset of the working annulus gives an actual
connector of cost `c`. -/
theorem actualConnector_of_internalEDist_lt {d : ℕ} (E : ExtMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r : ℝ} {Y : Set (Fin d → ℝ)} (hY : Y ⊆ workingAnnulus z r)
    {x y : Fin d → ℝ} {c : ℝ≥0∞} (h : internalEDist (E.pt '' Y) (E.pt x) (E.pt y) < c) :
    ActualConnector E z r x y c := by
  unfold internalEDist at h
  obtain ⟨⟨γ, hγY⟩, hlt⟩ := iInf_lt_iff.mp h
  refine ⟨fun t => E.val (γ.extend t), 0, 1, ⟨zero_le_one, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact γ.continuous_extend.continuousOn
  · simp only [Path.extend_zero]
    rfl
  · simp only [Path.extend_one]
    rfl
  · intro t ht
    obtain ⟨w, hw, hwe⟩ := hγY ⟨t, ht⟩
    have : E.val (γ.extend t) = w := by
      rw [Path.extend_apply γ ht, ← hwe]
      rfl
    show E.val (γ.extend t) ∈ workingAnnulus z r
    rw [this]
    exact hY hw
  · exact hlt.le

/-- **Coding an arm.** Every rectifiable arm of `D` has a unit-interval code passing the Borel
arm test for the true constrained metric `D[A]`, with constrained length at most the arm's
length, and visiting only points of the arm. -/
theorem exists_armCode_of_rectArm {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (hval : Continuous D.val)
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hδ : ∀ x y, δ x y = internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (AD : RectArm D z r) :
    ∃ P : ArmCodeSpace d, ArmOK δ z r P ∧ armLen δ P ≤ D.len AD.curve 0 AD.duration ∧
      ∀ u, ∃ t ∈ Icc (0 : ℝ) AD.duration, P u = AD.curve t := by
  set T := AD.duration with hTdef
  have hT : 0 ≤ T := AD.duration_pos.le
  set Pm : ℝ → D.Space := D.pt ∘ AD.curve with hPm
  have hcont : ContinuousOn Pm (Icc 0 T) := AD.metric_curve.2
  have hL : curveLength Pm 0 T ≠ ∞ := AD.finite_length.ne
  set Λ : ℝ := (curveLength Pm 0 T).toReal with hΛdef
  have hΛ : 0 < Λ := ENNReal.toReal_pos (AD.length_pos hr).ne' hL
  set Q : ℝ → D.Space := lengthParam Pm 0 T with hQdef
  have himg := variationOnFromTo_image_Icc hT hcont hL
  have hvals : ∀ u ∈ Icc (0 : ℝ) Λ, ∃ t ∈ Icc (0 : ℝ) T, Q u = Pm t := by
    intro u hu
    rw [← himg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact ⟨t, ht, lengthParam_variationOnFromTo hL ht⟩
  have hQc : ContinuousOn Q (Icc 0 Λ) := (lipschitzOnWith_lengthParam hT hcont hL).continuousOn
  have hunit := hasUnitSpeedOn_lengthParam hT hcont hL
  have hQ0 : Q 0 = Pm 0 := by
    have h := lengthParam_variationOnFromTo hL (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Icc 0 T)
    rwa [variationOnFromTo.self] at h
  have hQΛ : Q Λ = Pm T := by
    have h := lengthParam_variationOnFromTo hL (⟨hT, le_rfl⟩ : T ∈ Icc 0 T)
    rwa [variationOnFromTo.eq_of_le _ _ hT, inter_self] at h
  have hmem : ∀ τ : unitInterval, Λ * (τ : ℝ) ∈ Icc (0 : ℝ) Λ := fun τ =>
    ⟨mul_nonneg hΛ.le τ.2.1, by nlinarith [τ.2.2, τ.2.1]⟩
  let P : ArmCodeSpace d :=
    ⟨fun τ => D.val (Q (Λ * (τ : ℝ))), (hval.comp_continuousOn hQc).comp_continuous
      (continuous_const.mul continuous_subtype_val) hmem⟩
  have hPv : ∀ τ : unitInterval, ∃ t ∈ Icc (0 : ℝ) T, P τ = AD.curve t := by
    intro τ
    obtain ⟨t, ht, he⟩ := hvals _ (hmem τ)
    exact ⟨t, ht, congrArg D.val he⟩
  have hband : ∀ u ∈ Icc (0 : ℝ) Λ, D.val (Q u) ∈ testBand z r := by
    intro u hu
    obtain ⟨t, ht, he⟩ := hvals u hu
    rw [he]
    exact AD.contained ht
  -- the speed bound with the real constant Λ
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1, armPath P s = D.val (Q (Λ * s)) := by
    intro s hs
    simp only [armPath, IccExtend_of_mem _ _ hs]
    rfl
  have hmem' : ∀ s ∈ Icc (0 : ℝ) 1, Λ * s ∈ Icc (0 : ℝ) Λ := fun s hs =>
    ⟨mul_nonneg hΛ.le hs.1, by nlinarith [hs.1, hs.2]⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      δ (armPath P s) (armPath P t) ≤ ENNReal.ofReal ((Λ.toNNReal : ℝ) * dist s t) := by
    intro s hs t ht hst
    rw [hpath s hs, hpath t ht, hδ]
    have hst' : Λ * s ≤ Λ * t := mul_le_mul_of_nonneg_left hst hΛ.le
    have hsub : MapsTo Q (Icc (Λ * s) (Λ * t)) (D.pt '' testBand z r) := by
      intro u hu
      exact ⟨D.val (Q u), hband u ⟨(hmem' s hs).1.trans hu.1, hu.2.trans (hmem' t ht).2⟩, rfl⟩
    have hQc' : ContinuousOn Q (Icc (Λ * s) (Λ * t)) :=
      hQc.mono (Icc_subset_Icc (hmem' s hs).1 (hmem' t ht).2)
    have h1 := internalEDist_le_curveLength_of_mapsTo hst' hQc' hsub
    calc internalEDist (D.pt '' testBand z r) (D.pt (D.val (Q (Λ * s))))
          (D.pt (D.val (Q (Λ * t)))) = internalEDist (D.pt '' testBand z r) (Q (Λ * s))
          (Q (Λ * t)) := rfl
      _ ≤ curveLength Q (Λ * s) (Λ * t) := h1
      _ = ENNReal.ofReal (Λ * t - Λ * s) :=
          curveLength_of_hasUnitSpeedOn hunit (hmem' s hs) (hmem' t ht)
      _ = ENNReal.ofReal ((Λ.toNNReal : ℝ) * dist s t) := by
          rw [Real.coe_toNNReal _ hΛ.le, Real.dist_eq, abs_of_nonpos (by linarith)]
          ring_nf
  have hspeed : Appendix.MetricSpeedBound δ (armPath P) Λ.toNNReal 0 1 := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact key s hs t ht hst
    · rw [hδ, internalEDist_comm, ← hδ, dist_comm]
      exact key t ht s hs hts
  have hP0 : P 0 = AD.curve 0 := by
    change D.val (Q (Λ * ((0 : unitInterval) : ℝ))) = AD.curve 0
    rw [Set.Icc.coe_zero, mul_zero, hQ0]
    rfl
  have hP1 : P 1 = AD.curve T := by
    change D.val (Q (Λ * ((1 : unitInterval) : ℝ))) = AD.curve T
    rw [Set.Icc.coe_one, mul_one, hQΛ]
    rfl
  refine ⟨P, ⟨⟨?_, ?_, ⌈Λ⌉₊, ?_⟩, fun τ => ?_⟩, ?_, hPv⟩
  · change ‖P 0 - z‖ = r
    rw [hP0]
    exact AD.inner
  · change ‖P 1 - z‖ = 2 * r
    rw [hP1]
    exact AD.outer
  · intro s hs t ht
    refine (hspeed s hs t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    have : Λ ≤ (⌈Λ⌉₊ : ℝ) := Nat.le_ceil Λ
    simpa [Real.coe_toNNReal _ hΛ.le] using this
  · exact hband _ (hmem τ)
  · calc armLen δ P ≤ ENNReal.ofReal ((Λ.toNNReal : ℝ) * (1 - 0)) :=
          Appendix.MetricSpeedBound.curveLength_le hspeed
      _ = curveLength Pm 0 T := by
          rw [sub_zero, mul_one, Real.coe_toNNReal _ hΛ.le, hΛdef, ENNReal.ofReal_toReal hL]
      _ = D.len AD.curve 0 AD.duration := rfl

/-- **(I) The intrinsic test implies literal mixed success** for the true local data. -/
theorem mixedSuccess_of_intrinsic {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (hvalD : Continuous D.val) (hvalE : Continuous E.val) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ)) (hKV : ∀ j, K j ⊆ workingAnnulus z r)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x y, dA x y = internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heA : ∀ x y, eA x y = internalEDist (E.pt '' testBand z r) (E.pt x) (E.pt y))
    (heK : ∀ j x y, eKlim eK j x y = internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {ε A C : ℝ} (h : IntrinsicSuccess dA eA eK ε A C z r) : MixedSuccess D E ε A C z r := by
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm D hvalD hr dA hdA AD
    obtain ⟨R, hR, hRlen, hRv⟩ := exists_armCode_of_rectArm E hvalE hr eA heA AE
    obtain ⟨j, t, u, hlt⟩ := h.1 P R hP hR
    obtain ⟨v', hv', hRt⟩ := hRv t
    obtain ⟨u', hu', hPu⟩ := hPv u
    refine ⟨u', hu', v', hv', ?_⟩
    rw [heK, hRt, hPu] at hlt
    refine (actualConnector_of_internalEDist_lt E (hKV j) hlt).mono_cost ?_
    exact add_le_add (mul_le_mul' le_rfl hRlen) (mul_le_mul' le_rfl hPlen)
  · obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm D hvalD hr dA hdA AD
    obtain ⟨j, n, q, hq, u, hlt⟩ := h.2 P hP
    obtain ⟨u', hu', hPu⟩ := hPv u
    have hpen : sepPen n q (P u) = 0 := by
      by_contra hne
      have htop : sepPen n q (P u) = ⊤ := by
        unfold sepPen at hne ⊢
        split_ifs at hne ⊢ with hc
        · rfl
        · exact absurd rfl hne
      rw [htop, add_top] at hlt
      exact not_top_lt hlt
    have hsep := (sepPen_eq_zero_iff n q (P u)).mp hpen
    have hne : q ≠ P u := by
      intro heq
      rw [heq, sub_self, norm_zero] at hsep
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hpen, add_zero, heK] at hlt
    have hcost : ENNReal.ofReal A * armLen dA P ≤ ENNReal.ofReal A * D.len AD.curve 0 AD.duration :=
      mul_le_mul' le_rfl hPlen
    have hfin : ENNReal.ofReal A * D.len AD.curve 0 AD.duration < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top AD.finite_length
    refine ⟨q, ⟨P u, hne.symm, ?_⟩, ?_, u', hu', ?_⟩
    · exact lt_of_le_of_lt (edist_le_internalEDist _ (E.pt q) (E.pt (P u)))
        ((hlt.trans_le hcost).trans hfin)
    · have := Metric.mem_closedBall.mp hq
      rwa [dist_eq_norm] at this
    · rw [← hPu]
      exact (actualConnector_of_internalEDist_lt E (hKV j) hlt).mono_cost hcost

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.actualConnector_of_internalEDist_lt
#print axioms PositiveQMetric.Bridges.exists_armCode_of_rectArm
#print axioms PositiveQMetric.Bridges.mixedSuccess_of_intrinsic
