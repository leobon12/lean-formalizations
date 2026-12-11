import PositiveQMetric.S21.LabelCover
import PositiveQMetric.S21.MenuTransfer
import PositiveQMetric.S21.Attainment
import PositiveQMetric.S15.ContactCarrier

/-!
# SV-21.6 → SV-21.7 → SV-21.9: visited mass on the endpoint problem

Blueprint SV-21.9, proof: "Choose a [minimizing] constrained competitor geodesic
of SV-21.7. The endpoint set infimum bound gives its endpoint `E[K]` cost at
least `CL − δS`, so SV-21.2 removes at most `10δS/C` bad time … Sum covering
interval lengths bounded by `A s_i`." Deterministic, for one realization:

* `s21_cappedConstraint_isCompact`: the closed annular constraint is compact;
* `s21_continuousOn_of_metric`: on a compact set, a path continuous for a lower
  semicontinuous metric is Euclidean continuous;
* `s21_exists_unitSpeed_setGeodesic`: SV-21.7's minimizer reparametrized by
  arclength: a unit-speed, Euclidean-continuous constrained geodesic on
  `[0, L]`, `L = D[K](K₁,K₂)`, from `K₁` to `K₂`;
* `s21_visited_mass_of_menu_data`: on an endpoint problem satisfying (13.38) at
  accuracy `δS ≤ Cℓ₀S/320` and the visited-mass property of SV-21.9's
  environment, this geodesic carries working labels with disjoint visit
  intervals and unit mass `> 7L/(48A_H) ≥ 7ℓ₀S/(48A_H)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

theorem s21_cappedConstraint_isCompact {d : ℕ} (R : ℝ) :
    IsCompact (cappedConstraint (0 : Space d) R) := by
  have hf : Continuous fun x : Space d => cubicalRadius (x - 0) :=
    continuous_cubicalRadius.comp (continuous_sub_right 0)
  have hclosed : IsClosed (cappedConstraint (0 : Space d) R) :=
    (isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mpr
    ⟨Real.sqrt d * (4 * R), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := norm_le_sqrt_mul_cubicalRadius x
  have h2 : cubicalRadius x ≤ 4 * R := by simpa using hx.2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- On a compact set, a path continuous for a lower semicontinuous metric is
Euclidean continuous. -/
theorem s21_continuousOn_of_metric {d : ℕ} (A : LSCMetric (Space d)) {K : Set (Space d)}
    (hK : IsCompact K) (Q : ℝ → K) {S : Set ℝ}
    (hA : ContinuousOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) S) :
    ContinuousOn (fun t => (Q t : Space d)) S := by
  intro τ hτ
  apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => (Q t).2)
  intro y _ hcl
  by_contra hne
  have hpos : 0 < A.toExtMetric ((Q τ : Space d), y) := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hne ((A.toExtMetric.eq_zero_iff _ _).mp h0).symm
  obtain ⟨ε, hε0, hεlt⟩ := exists_between hpos
  have hlsc : ∀ᶠ p in 𝓝 ((Q τ : Space d), y), ε < A.toExtMetric p :=
    A.lowerSemicontinuous _ ε hεlt
  have hU : ∀ᶠ u in 𝓝 y, ε < A.toExtMetric ((Q τ : Space d), u) :=
    ((continuous_const.prodMk continuous_id).tendsto y).eventually hlsc
  have hfreq := hcl.frequently hU
  have hev : ∀ᶠ t in 𝓝[S] τ, A.toExtMetric ((Q τ : Space d), (Q t : Space d)) < ε := by
    have h := EMetric.tendsto_nhds.mp (hA τ hτ) ε hε0
    filter_upwards [h] with t ht
    rw [edist_comm] at ht
    exact ht
  obtain ⟨t, h1, h2⟩ := (hfreq.and_eventually hev).exists
  exact absurd (h1.trans h2) (lt_irrefl _)

/-- **SV-21.7's minimizer, by arclength.** -/
theorem s21_exists_unitSpeed_setGeodesic {d : ℕ} (A : LSCMetric (Space d))
    {K K₁ K₂ : Set (Space d)} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K) (hfin : s21SetDist A.toExtMetric K K₁ K₂ < ⊤)
    (hpos : 0 < (s21SetDist A.toExtMetric K K₁ K₂).toReal) :
    ∃ Q : ℝ → K, (Q 0 : Space d) ∈ K₁ ∧
      (Q (s21SetDist A.toExtMetric K K₁ K₂).toReal : Space d) ∈ K₂ ∧
      ConstrainedGeodesic A.toExtMetric K Q 0 (s21SetDist A.toExtMetric K K₁ K₂).toReal ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d))
        (Icc 0 (s21SetDist A.toExtMetric K K₁ K₂).toReal) ∧
      ContinuousOn (fun t => (Q t : Space d))
        (Icc 0 (s21SetDist A.toExtMetric K K₁ K₂).toReal) := by
  set L := s21SetDist A.toExtMetric K K₁ K₂ with hLdef
  set Lr := L.toReal with hLr
  have hLeq : L = ENNReal.ofReal Lr := (ENNReal.ofReal_toReal hfin.ne).symm
  obtain ⟨P, hP0, hP1, hspeed⟩ :=
    s21_exists_constrained_minimizing_path A hK hK₁ hK₂ hK₁K hK₂K hfin
  let φ : ℝ → unitInterval := fun τ => projIcc 0 1 zero_le_one (τ / Lr)
  let Q : ℝ → K := fun τ => P (φ τ)
  have hφ (τ : ℝ) (hτ : τ ∈ Icc 0 Lr) : (φ τ : ℝ) = τ / Lr := by
    have : τ / Lr ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hτ.1 hpos.le, (div_le_one hpos).mpr hτ.2⟩
    simp only [φ, projIcc_of_mem zero_le_one this]
  have hQ0 : Q 0 = P 0 := by
    show P (φ 0) = P 0
    congr 1; ext; rw [hφ 0 ⟨le_rfl, hpos.le⟩, zero_div]; rfl
  have hQL : Q Lr = P 1 := by
    show P (φ Lr) = P 1
    congr 1; ext; rw [hφ Lr ⟨hpos.le, le_rfl⟩, div_self hpos.ne']; rfl
  -- 1-Lipschitz
  have hLip : LipschitzOnWith 1 (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 Lr) := by
    intro u hu v hv
    change A.toExtMetric ((Q u : Space d), (Q v : Space d)) ≤ _
    have h := hspeed (φ u) (φ v)
    rw [← hLdef, hLeq] at h
    have hdist : edist (φ u) (φ v) = ENNReal.ofReal (|u - v| / Lr) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, hφ u hu, hφ v hv, ← sub_div, abs_div,
        abs_of_pos hpos]
    rw [hdist, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne'] at h
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact h
  have hAcont : ContinuousOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 Lr) :=
    hLip.continuousOn
  have hcurve : A.toExtMetric.IsCurve (fun t => (Q t : Space d)) 0 Lr := ⟨hpos.le, hAcont⟩
  have hle (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Lr) :
      curveLength (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) a b ≤ ENNReal.ofReal (b - a) := by
    have hsub : Icc a b ⊆ Icc 0 Lr := Icc_subset_Icc ha hb
    calc curveLength (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) a b
        = eVariationOn ((A.toExtMetric.pt ∘ fun t => (Q t : Space d)) ∘ id) (Icc a b) := rfl
      _ ≤ (1 : ℝ≥0) * eVariationOn id (Icc a b) :=
          (hLip.mono hsub).comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (b - a) := by rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul]
  -- the total length is at least the set distance
  have hint_ge : L ≤ A.toExtMetric.internal K (Q 0, Q Lr) := by
    have hm0 : (Q 0 : Space d) ∈ K₁ := by rw [hQ0]; exact hP0
    have hm1 : (Q Lr : Space d) ∈ K₂ := by rw [hQL]; exact hP1
    exact (iInf₂_le _ hm0).trans (iInf₂_le _ hm1)
  have hint_le : A.toExtMetric.internal K (Q 0, Q Lr) ≤
      A.toExtMetric.len (fun t => (Q t : Space d)) 0 Lr :=
    A.toExtMetric.internal_le_len K hcurve (fun t _ => (Q t).2)
  have htot : ENNReal.ofReal Lr ≤ curveLength (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) 0 Lr :=
    hLeq ▸ hint_ge.trans hint_le
  have hunit : HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 Lr) := by
    apply hasUnitSpeedOn_Icc_iff'.mpr
    intro a b ha hab hb
    refine le_antisymm (hle a b ha hab hb) ?_
    set F := A.toExtMetric.pt ∘ fun t => (Q t : Space d)
    have hsplit : curveLength F 0 a + curveLength F a b + curveLength F b Lr =
        curveLength F 0 Lr := by
      rw [curveLength_add F ha hab, curveLength_add F (ha.trans hab) hb]
    have h1 := hle 0 a le_rfl ha (hab.trans hb)
    have h3 := hle b Lr (ha.trans hab) hb le_rfl
    have hx := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have hy := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle a b ha hab hb)
    have hz := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
    have htot' := htot
    rw [← hsplit] at htot'
    have hreal : Lr ≤ (curveLength F 0 a).toReal + (curveLength F a b).toReal +
        (curveLength F b Lr).toReal := by
      have := ENNReal.toReal_mono (by finiteness) htot'
      rwa [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_add (by finiteness) hz,
        ENNReal.toReal_add hx hy] at this
    have hx' : (curveLength F 0 a).toReal ≤ a - 0 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hz' : (curveLength F b Lr).toReal ≤ Lr - b := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rw [← ENNReal.ofReal_toReal hy]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hgeo : ConstrainedGeodesic A.toExtMetric K Q 0 Lr := by
    refine ⟨hcurve, le_antisymm ?_ hint_le⟩
    have hlen : A.toExtMetric.len (fun t => (Q t : Space d)) 0 Lr = ENNReal.ofReal Lr := by
      have := curveLength_of_hasUnitSpeedOn hunit ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩
      rw [sub_zero] at this
      exact this
    rw [hlen, ← hLeq]
    exact hint_ge
  refine ⟨Q, by rw [hQ0]; exact hP0, by rw [hQL]; exact hP1, hgeo, hunit,
    s21_continuousOn_of_metric A hK Q hAcont⟩

/-- **SV-21.9 on the endpoint problem.** -/
theorem s21_visited_mass_of_menu_data {d : ℕ} (A : LSCMetric (Space d))
    (B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S δ ℓ₀ AH : ℝ} (J : Set ℤ) (hC : 0 < C) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ)
    (hδ : 320 * δ ≤ C * ℓ₀)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ cappedConstraint 0 R) (hK₂K : K₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hlow : ENNReal.ofReal (ℓ₀ * S) ≤ s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂)
    (hup : s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂ ≤ ENNReal.ofReal (AH * S))
    (hdisp : ENNReal.ofReal (C * (s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂).toReal -
      δ * S) ≤ s21SetDist B (cappedConstraint 0 R) K₁ K₂)
    (hvis : S21VisitedMassProperty A.toExtMetric B s Work R C AH J) :
    ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
      (Q 0 : Space d) ∈ K₁ ∧ (Q L : Space d) ∈ K₂ ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 := by
  set K := cappedConstraint (0 : Space d) R with hKdef
  set Ld := s21SetDist A.toExtMetric K K₁ K₂ with hLd
  have hfin : Ld < ⊤ := hup.trans_lt ENNReal.ofReal_lt_top
  have hLlow : ℓ₀ * S ≤ Ld.toReal := by
    have := ENNReal.toReal_mono hfin.ne hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hLup : Ld.toReal ≤ AH * S := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    have hAH : 0 ≤ AH * S := by
      by_contra hneg
      push_neg at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at hup
      have : Ld = 0 := le_antisymm hup bot_le
      rw [this] at hlow
      have h0 := (ENNReal.ofReal_eq_zero.mp (le_antisymm hlow bot_le))
      nlinarith [mul_pos hℓ₀ hS]
    rwa [ENNReal.toReal_ofReal hAH] at h
  have hLpos : 0 < Ld.toReal := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
  obtain ⟨Q, hQ0, hQL, hgeo, hunit, hcont⟩ := s21_exists_unitSpeed_setGeodesic A
    (s21_cappedConstraint_isCompact R) hK₁ hK₂ hK₁K hK₂K hfin hLpos
  set L := Ld.toReal with hL
  -- near-maximality of the minimizer
  have hfinB : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A.toExtMetric B K Q hC hcomp hgeo.1 hunit hx hy
  have hnear : C * L - δ * S ≤ (B.internal K (Q 0, Q L)).toReal := by
    have h1 : s21SetDist B K K₁ K₂ ≤ B.internal K (Q 0, Q L) :=
      (iInf₂_le _ hQ0).trans (iInf₂_le _ hQL)
    have h2 := ENNReal.toReal_mono (hfinB 0 ⟨le_rfl, hLpos.le⟩ L ⟨hLpos.le, le_rfl⟩)
      (hdisp.trans h1)
    have h3 : C * L - δ * S ≤ (ENNReal.ofReal (C * L - δ * S)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    exact h3.trans h2
  have hBad := badTimes_volume_le_of_unitSpeed A.toExtMetric B K Q hC (by positivity : 0 ≤ δ * S)
    (by positivity : (0 : ℝ) < C / 2) hcomp hgeo.1 hunit hnear
  have hBad' : volume {t | ¬ S21GoodTime B K Q L C (C / 2) t} ≤ ENNReal.ofReal (L / 32) := by
    refine (measure_mono fun t ht => ?_).trans (hBad.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hb
      exact ht (s21_goodTime_of_not_bad B K Q hfinB hb)
    · rw [div_le_iff₀ (by positivity)]
      have : 320 * δ * S ≤ C * ℓ₀ * S := mul_le_mul_of_nonneg_right hδ hS.le
      nlinarith
  obtain ⟨F, hF1, hF2, hF3⟩ := hvis L Q hLpos hgeo hunit hcont hBad'
  exact ⟨L, Q, hLlow, hLup, hQ0, hQL, hgeo, hunit, F, hF1, hF2, hF3⟩

/-- Endpoint sets with a compact buffer are compact (A.2 lower semicontinuity of
compact-constrained distances, `S15.lowerSemicontinuous_internalEDist_compact`). -/
theorem s21EndpointSet_isCompact_of_compact {d : ℕ} (B : LSCMetric (Space d))
    {V U : Set (Space d)} (hV : IsCompact V) (hU : IsCompact U) (q : Space d) (r : ℝ) :
    IsCompact (s21EndpointSet B.toExtMetric V U q r) := by
  apply s21EndpointSet_isCompact B.toExtMetric q r hV
  have h := LowerSemicontinuous.comp (S15.lowerSemicontinuous_internalEDist_compact B hU)
    (continuous_id.prodMk (continuous_const (y := q)))
  exact LowerSemicontinuous.lowerSemicontinuousOn h V

/-- **SV-21.6 ∘ SV-21.7 ∘ SV-21.9 for one realization**: menu endpoint data
(13.38) and the visited-mass property give a menu pair, its arclength minimizer
between the endpoint sets and working labels of unit mass `> 7L/(48A_H)`. -/
theorem s21_visited_mass_of_menu_endpoint {d : ℕ} (A B : LSCMetric (Space d))
    (sLoc : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {R C S η δ ℓ₀ AH : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ) (hδ : 320 * δ ≤ C * ℓ₀)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)} (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂)
    (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B.toExtMetric (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hdata : S21MenuEndpointData A.toExtMetric B.toExtMetric (cappedConstraint 0 R) V₁ V₂ U₁ U₂
      M₁ M₂ C S η δ ℓ₀ AH)
    (hvis : S21VisitedMassProperty A.toExtMetric B.toExtMetric sLoc Work R C AH J) :
    ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
      (Q 0 : Space d) ∈ s21EndpointSet B.toExtMetric V₁ U₁ q₁ (η * S) ∧
      (Q L : Space d) ∈ s21EndpointSet B.toExtMetric V₂ U₂ q₂ (η * S) ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * L / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2 := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hlow, hup, hdisp⟩ := hdata
  have hK₁ := (s21EndpointSet_isCompact_of_compact B hV₁c hU₁c q₁ (η * S)).isClosed
  have hK₂ := (s21EndpointSet_isCompact_of_compact B hV₂c hU₂c q₂ (η * S)).isClosed
  obtain ⟨L, Q, h1, h2, h3, h4, h5, h6, h7⟩ := s21_visited_mass_of_menu_data A B.toExtMetric sLoc
    Work J hC hS hℓ₀ hδ0 hδ hK₁ hK₂ ((s21EndpointSet_subset _ _ _ _ _).trans hV₁K)
    ((s21EndpointSet_subset _ _ _ _ _).trans hV₂K) hcomp hlow hup hdisp hvis
  exact ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, h3, h4, h5, h6, h7⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_cappedConstraint_isCompact
#print axioms PositiveQMetric.s21_continuousOn_of_metric
#print axioms PositiveQMetric.s21_exists_unitSpeed_setGeodesic
#print axioms PositiveQMetric.s21_visited_mass_of_menu_data
#print axioms PositiveQMetric.s21EndpointSet_isCompact_of_compact
#print axioms PositiveQMetric.s21_visited_mass_of_menu_endpoint
