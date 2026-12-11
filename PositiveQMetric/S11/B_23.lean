import PositiveQMetric.S11.B_Inputs
import LQGMetric.Metric.InternalOps
import LQGMetric.Metric.Geodesic
import Mathlib.Data.Finset.Max

/-!
# SV-11.23: bounded-path germ access

Lemma 12.10, PDF p. 45, text lines 2397–2407. This is a conditional
internal provider, using the precisely named earlier-step inputs in B_Inputs.
All choices preceding the tested path are made on one fixed realization.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- Lengths of subintervals with disjoint closed time intervals are charged
only once to the original curve. No continuity assumption is needed. -/
theorem B_sum_disjoint_lengths_le {X ι : Type*} [PseudoEMetricSpace X]
    (P : ℝ → X) (s : Finset ι) (u v : ι → ℝ) {a b : ℝ}
    (huv : ∀ i ∈ s, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b)
    (hdisj : (s : Set ι).Pairwise (fun i j => Disjoint (Icc (u i) (v i)) (Icc (u j) (v j)))) :
    ∑ i ∈ s, curveLength P (u i) (v i) ≤ curveLength P a b := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := s.exists_min_image u hs
      have hleft : ∀ j ∈ s.erase i, v i ≤ u j := by
        intro j hj
        have hjs := Finset.mem_of_mem_erase hj
        have hji := Finset.ne_of_mem_erase hj
        have hui := (huv i hi).2.1
        have huj := (huv j hjs).2.1
        by_contra h
        have huvj : u j ≤ v i := le_of_lt (lt_of_not_ge h)
        exact Set.disjoint_left.mp (hdisj hi hjs hji.symm)
          ⟨hmin j hjs, huvj⟩ ⟨le_rfl, huj⟩
      have hrest := ih (s.erase i) (Finset.erase_ssubset hi)
        (a := v i) (fun j hj => ⟨hleft j hj, (huv j (Finset.mem_of_mem_erase hj)).2⟩)
        (hdisj.mono (Finset.erase_subset i s))
      rw [← Finset.add_sum_erase _ _ hi]
      calc
        curveLength P (u i) (v i) + ∑ j ∈ s.erase i, curveLength P (u j) (v j)
          ≤ curveLength P (u i) (v i) + curveLength P (v i) b := add_le_add le_rfl hrest
        _ = curveLength P (u i) b := curveLength_add P (huv i hi).2.1 (huv i hi).2.2
        _ ≤ curveLength P a b := curveLength_mono P (huv i hi).1 le_rfl
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, zero_le]

/-- The last inner-boundary visit before the first outer exit gives a complete
crossing contained in the closed band. This is the dimension-generic adapter
of `LQGMetric.DG.exists_cross_subpath`; unlike that planar declaration it also
records exclusion of the open inner hole throughout the crossing. -/
theorem B_exists_crossing {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {I O : Set X} (hI : IsOpen I) (hO : IsOpen O) (hIO : closure I ⊆ O)
    (ha : P a ∈ I) (hb : P b ∉ O) :
    ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧
      P s ∈ frontier I ∧ P t ∈ frontier O ∧
      MapsTo P (Icc s t) (closure O \ I) := by
  obtain ⟨t, ht, htO, hbefore⟩ := exists_first_hit hP hO.isClosed_compl
    ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hat : a < t := lt_of_le_of_ne ht.1 fun h => by
    subst t
    exact htO (hIO (subset_closure ha))
  have htcl : P t ∈ closure O := by
    have hc : ContinuousWithinAt P (Ico a t) t :=
      (hP t ht).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have hn : (𝓝[Ico a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]
      exact ⟨hat.le, le_rfl⟩
    exact mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun r hr =>
      not_not.mp (hbefore r hr))
  let S : Set ℝ := Icc a t ∩ P ⁻¹' closure I
  have hSc : IsClosed S := (hP.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_closure
  have haS : a ∈ S := ⟨⟨le_rfl, ht.1⟩, subset_closure ha⟩
  have hSb : BddAbove S := ⟨t, fun r hr => hr.1.2⟩
  let s := sSup S
  have hs : s ∈ S := hSc.csSup_mem ⟨a, haS⟩ hSb
  have hst : s < t := lt_of_le_of_ne hs.1.2 fun h => by
    have : P t ∈ closure I := h ▸ hs.2
    exact htO (hIO this)
  have hafter : ∀ r ∈ Ioc s t, P r ∉ closure I := by
    intro r hr hri
    have hrs : r ≤ s := le_csSup hSb ⟨⟨hs.1.1.trans hr.1.le, hr.2⟩, hri⟩
    exact (not_le_of_gt hr.1) hrs
  have hsnot : P s ∉ I := by
    have hc : ContinuousWithinAt P (Ioc s t) s :=
      (hP s ⟨hs.1.1, hs.1.2.trans ht.2⟩).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1.1 ht.2))
    have hn : (𝓝[Ioc s t] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hst.ne]
      exact ⟨le_rfl, hst.le⟩
    have hmem : P s ∈ closure Iᶜ := mem_closure_of_tendsto hc
      (eventually_nhdsWithin_of_forall fun r hr hi => hafter r hr (subset_closure hi))
    rwa [hI.isClosed_compl.closure_eq] at hmem
  refine ⟨s, t, hs.1.1, hs.1.2, ht.2, ?_, ?_, ?_⟩
  · rw [hI.frontier_eq]
    exact ⟨hs.2, hsnot⟩
  · rw [hO.frontier_eq]
    exact ⟨htcl, htO⟩
  · intro r hr
    constructor
    · rcases hr.2.lt_or_eq with hrt | rfl
      · exact subset_closure (not_not.mp (hbefore r ⟨hs.1.1.trans hr.1, hrt⟩))
      · exact htcl
    · rcases hr.1.eq_or_lt with rfl | hsr
      · exact hsnot
      · exact fun hri => hafter r ⟨hsr, hr.2⟩ (subset_closure hri)

/-- Extract an arm in either orientation when a curve meets the inner hole
and the complement of the outer cube. The original time interval is retained. -/
theorem B_extract_arm {d : ℕ} (D : ExtMetric (Space d))
    {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b)
    (hPe : ContinuousOn P (Icc a b)) (hfin : D.len P a b < ∞)
    (I O : RationalCube d) (hIO : closure I.openSet ⊆ O.openSet)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huI : P u ∈ I.openSet) (hvO : P v ∉ O.openSet) :
    ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ B_IsArm D I O P s t := by
  have hmake (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
      (hband : MapsTo P (Icc s t) (closure O.openSet \ I.openSet))
      (hends : (P s ∈ frontier I.openSet ∧ P t ∈ frontier O.openSet) ∨
        (P t ∈ frontier I.openSet ∧ P s ∈ frontier O.openSet)) :
      B_IsArm D I O P s t := by
    refine ⟨⟨hst, hP.2.mono (Icc_subset_Icc hs ht)⟩,
      (curveLength_mono (D.pt ∘ P) hs ht).trans_lt hfin, ?_, hends⟩
    simpa only [B_band, O.closure_openSet_eq_closedSet] using hband
  rcases le_total u v with huv | hvu
  · obtain ⟨s, t, hus, hst, htv, hsI, htO, hband⟩ := B_exists_crossing huv
      (hPe.mono (Icc_subset_Icc hu.1 hv.2)) I.isOpen O.isOpen hIO huI hvO
    exact ⟨s, t, hu.1.trans hus, hst, htv.trans hv.2,
      hmake s t (hu.1.trans hus) hst (htv.trans hv.2) hband (Or.inl ⟨hsI, htO⟩)⟩
  · have hc : ContinuousOn (fun t => P (-t)) (Icc (-u) (-v)) :=
      hPe.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith [hv.1, ht.2], by linarith [hu.2, ht.1]⟩)
    obtain ⟨s, t, hus, hst, htv, hsI, htO, hband⟩ :=
      B_exists_crossing (neg_le_neg hvu) hc I.isOpen O.isOpen hIO
        (by simpa only [neg_neg] using huI) (by simpa only [neg_neg] using hvO)
    have has : a ≤ -t := by linarith [hv.1]
    have hst' : -t ≤ -s := neg_le_neg hst
    have htb : -s ≤ b := by linarith [hu.2]
    refine ⟨-t, -s, has, hst', htb, hmake (-t) (-s) has hst' htb ?_ (Or.inr ⟨hsI, htO⟩)⟩
    intro r hr
    simpa only [neg_neg] using hband (show -r ∈ Icc s t by constructor <;> linarith [hr.1, hr.2])

/-- A nonsingular point admits a nonconstant reference geodesic germ of
arbitrarily small length, contained in the prescribed ambient neighborhood. -/
theorem B_short_reference {d : ℕ} (D : ExtMetric (Space d))
    (hG : B_GeodesicInput D) (hval : Continuous D.val)
    {x : Space d} (hx : D.Nonsingular x) {U : Set (Space d)}
    (hU : IsOpen U) (hxU : x ∈ U) (C0 : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℝ → Space d) (t : ℝ), 0 < t ∧ D.IsCurve P 0 t ∧
      P 0 = x ∧ P t ≠ x ∧ MapsTo P (Icc 0 t) U ∧ D.len P 0 t < ∞ ∧
      (1 + (C0 : ℝ)) * (D.len P 0 t).toReal < η / 2 := by
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨P, hP, h0, h1, hlen, hspeed⟩ := hG x y hxy
  have hPe : ContinuousOn P (Icc (0 : ℝ) 1) := hval.comp_continuousOn hP.2
  have hnhds : P ⁻¹' U ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
    (hPe 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hU.mem_nhds (h0 ▸ hxU))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let L := (D (x, y)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hden : 0 < 2 * (1 + (C0 : ℝ)) * (L + 1) := by positivity
  obtain ⟨t, ht, htbound⟩ := exists_between
    (lt_min hε (lt_min zero_lt_one (div_pos hη hden)))
  have ht1 : t ≤ 1 := (htbound.trans_le (min_le_right _ _ |>.trans (min_le_left _ _))).le
  have htε : t < ε := htbound.trans_le (min_le_left _ _)
  have htsmall : t < η / (2 * (1 + (C0 : ℝ)) * (L + 1)) :=
    htbound.trans_le (min_le_right _ _ |>.trans (min_le_right _ _))
  have hgeolen : curveLength (D.pt ∘ P) 0 1 = edist ((D.pt ∘ P) 0) ((D.pt ∘ P) 1) := by
    simpa only [Function.comp_apply, h0, h1, ExtMetric.edist_pt, ExtMetric.len] using hlen
  have hlenprefix : D.len P 0 t = D (x, y) * ENNReal.ofReal t := by
    have h := curveLength_eq_edist_of_subinterval hgeolen
      (by simpa only [Function.comp_apply, h0, h1, ExtMetric.edist_pt] using hxy.ne)
      le_rfl ht.le ht1
    change D.len P 0 t = D (P 0, P t) at h
    rw [h, hspeed 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht.le, ht1⟩]
    simp only [zero_sub, abs_neg, abs_of_pos ht]
  have hfin : D.len P 0 t < ∞ :=
    (curveLength_mono (D.pt ∘ P) le_rfl ht1).trans_lt (show D.len P 0 1 < ∞ by rw [hlen]; exact hxy)
  refine ⟨P, t, ht, ⟨ht.le, hP.2.mono (Icc_subset_Icc le_rfl ht1)⟩, h0, ?_, ?_, hfin, ?_⟩
  · intro htx
    have hzero : D.len P 0 t = 0 := by
      have hh := curveLength_eq_edist_of_subinterval hgeolen
        (by simpa only [Function.comp_apply, h0, h1, ExtMetric.edist_pt] using hxy.ne)
        le_rfl ht.le ht1
      simpa only [Function.comp_apply, h0, htx, ExtMetric.edist_pt, D.self, ExtMetric.len] using hh
    have hpos : 0 < D (x, y) * ENNReal.ofReal t := ENNReal.mul_pos
      (fun h => hy ((D.eq_zero_iff _ _).mp h).symm)
      (ne_of_gt (ENNReal.ofReal_pos.mpr ht))
    rw [← hlenprefix, hzero] at hpos
    exact (lt_irrefl _) hpos
  · intro s hs
    exact hεU ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      using hs.2.trans_lt htε, ⟨hs.1, hs.2.trans ht1⟩⟩
  · rw [hlenprefix, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
    have hnum := (lt_div_iff₀ hden).mp htsmall
    change (1 + (C0 : ℝ)) * (L * t) < η / 2
    nlinarith [C0.coe_nonneg, mul_nonneg (show 0 ≤ (C0 : ℝ) + 1 by positivity) ht.le]

/-- A closed coordinate cube of arbitrarily small positive radius fits in
any ambient open neighborhood. Cubes use the source coordinate convention. -/
theorem B_small_cube {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {x : Space d} (hx : x ∈ U) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r < s ∧ closure (HigherDimLFPP.DGZ.obox x r) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hd : 0 < Real.sqrt d + 1 := by positivity
  obtain ⟨r, hr, hrsmall⟩ := exists_between (lt_min hs (div_pos hε hd))
  refine ⟨r, hr, hrsmall.trans_le (min_le_left _ _), ?_⟩
  have hcl : closure (HigherDimLFPP.DGZ.obox x r) ⊆ HigherDimLFPP.DGZ.cbox x r :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x r) (HigherDimLFPP.DGZ.isClosed_cbox x r)
  intro y hy
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hn := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (hcl hy)
  have hrε := (lt_div_iff₀ hd).mp (hrsmall.trans_le (min_le_right _ _))
  exact hn.trans_lt (by nlinarith)

/-- A finite family of disjoint arm intervals contains an arm costing at
most the total curve length divided by the number of intervals. -/
theorem B_cheap_arm {X : Type*} [PseudoEMetricSpace X]
    (P : ℝ → X) {a b : ℝ} {N : ℕ} (hN : 0 < N) (u v : Fin N → ℝ)
    (huv : ∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b)
    (hd : Pairwise (fun i j => Disjoint (Icc (u i) (v i)) (Icc (u j) (v j))))
    (hfin : curveLength P a b < ∞) {T : ℝ} (hT : (curveLength P a b).toReal ≤ T) :
    ∃ i, (curveLength P (u i) (v i)).toReal ≤ T / N := by
  classical
  have hf (i : Fin N) : curveLength P (u i) (v i) ≠ ∞ :=
    ne_of_lt ((curveLength_mono P (huv i).1 (huv i).2.2).trans_lt hfin)
  have hsum := B_sum_disjoint_lengths_le P Finset.univ u v
    (fun i _ => huv i) (fun i _ j _ hij => hd hij)
  have hreal : ∑ i, (curveLength P (u i) (v i)).toReal ≤ T := by
    rw [← ENNReal.toReal_sum (fun i _ => hf i)]
    exact (ENNReal.toReal_mono hfin.ne hsum).trans hT
  by_contra h
  simp only [not_exists, not_le] at h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin N))
    (fun i _ => h i)
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_div_cancel₀ T hNreal] at hs
  exact (not_lt_of_ge hreal) hs

/-- A cubical annular band surrounds the entire outer closed cube. Thus
containment of its working set in a convex neighborhood also confines its hole.
This is geometry, rather than an additional metric-construction input. -/
theorem B_outer_subset_band_hull {d : ℕ} (hd : 0 < d) (I O : RationalCube d)
    (hIO : closure I.openSet ⊆ O.openSet) :
    O.closedSet ⊆ convexHull ℝ (B_band I O) := by
  classical
  intro y hy
  let j : Fin d := ⟨0, hd⟩
  let c := HigherDimLFPP.ratPt O.1
  let r : ℝ := O.2.1
  have hr : 0 < r := by dsimp [r]; exact_mod_cast O.2.2
  let lo : Space d := WithLp.toLp 2 (fun i => if i = j then c i - r else y i)
  let hi : Space d := WithLp.toLp 2 (fun i => if i = j then c i + r else y i)
  have hlo : lo ∈ O.closedSet := by
    intro i
    by_cases hij : i = j
    · simp only [lo, hij, ite_true]
      change |c j - r - c j| ≤ r
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    · simpa only [lo, WithLp.ofLp_toLp, ite_eq_right hij] using hy i
  have hhi : hi ∈ O.closedSet := by
    intro i
    by_cases hij : i = j
    · simp only [hi, hij, ite_true]
      change |c j + r - c j| ≤ r
      rw [add_sub_cancel_left, abs_of_pos hr]
    · simpa only [hi, WithLp.ofLp_toLp, ite_eq_right hij] using hy i
  have hlonot : lo ∉ O.openSet := by
    intro h
    have hh := h j
    change |(if j = j then c j - r else y j) - c j| < r at hh
    simp only [ite_true, sub_sub_cancel_left, abs_neg, abs_of_pos hr] at hh
    exact (lt_irrefl r) hh
  have hhinot : hi ∉ O.openSet := by
    intro h
    have hh := h j
    change |(if j = j then c j + r else y j) - c j| < r at hh
    simp only [ite_true, add_sub_cancel_left, abs_of_pos hr] at hh
    exact (lt_irrefl r) hh
  have hloband : lo ∈ B_band I O := ⟨hlo, fun h => hlonot (hIO (subset_closure h))⟩
  have hhiband : hi ∈ B_band I O := ⟨hhi, fun h => hhinot (hIO (subset_closure h))⟩
  let θ : ℝ := (y j - c j + r) / (2 * r)
  have hyj : |y j - c j| ≤ r := hy j
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [(abs_le.mp hyj).1]) (by positivity)
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity : 0 < 2 * r)).mpr
    (by linarith [(abs_le.mp hyj).2])
  have hcombo := convex_convexHull ℝ (B_band I O)
    (subset_convexHull ℝ _ hloband) (subset_convexHull ℝ _ hhiband)
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  have heq : (1 - θ) • lo + θ • hi = y := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lo, hi]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      dsimp [θ]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      ring
  rwa [heq] at hcombo

/-- SV-11.23 / Lemma 12.10, conditional on the named predecessor conclusions.
The output includes an actual access path and the actual internal-distance
bound in U ∩ W. Radii are chosen before quantifying over tested curves. -/
theorem bounded_path_germ_access_conditional {d : ℕ} {A : Type*}
    (hd : 3 ≤ d) (D : LSCMetric (Space d)) (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : B_AnnularDensityInput inner work success)
    (hGeo : B_GeodesicInput D.toExtMetric)
    (hBound : B_BoundedBallsInput D.toExtMetric)
    (hConn : B_ActualConnectorInput D.toExtMetric inner outer work success C0)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x)
    {U W : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U)
    (hW : IsOpen W) (hxW : x ∈ W) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧
      closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b →
        D.toExtMetric.len P a b < ∞ → (D.toExtMetric.len P a b).toReal ≤ T →
        ((P '' Icc a b) ∩ HigherDimLFPP.DGZ.obox x ρ).Nonempty →
        ((P '' Icc a b) \ HigherDimLFPP.DGZ.obox x r).Nonempty →
        ∃ (y : Space d), y ∈ P '' Icc a b ∧ ∃ hy : y ∈ U ∩ W,
          ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
            (∀ u, D.toExtMetric.val (γ u) ∈ U ∩ W) ∧
            pathLength γ < ENNReal.ofReal η ∧
            D.toExtMetric.internal (U ∩ W) (⟨x, hxU, hxW⟩, ⟨y, hy⟩) < ENNReal.ofReal η := by
  classical
  let E := D.toExtMetric
  have hval : Continuous E.val := D.continuous_val_of_bounded_balls fun z => by
    have hb := hBound z 1 zero_le_one
    change Bornology.IsBounded {y | E (y, z) ≤ 1}
    have heq : {y | E (y, z) ≤ 1} = {y | E (z, y) ≤ ENNReal.ofReal 1} := by
      ext y
      change E (y, z) ≤ 1 ↔ E (z, y) ≤ ENNReal.ofReal 1
      rw [E.comm y z, ENNReal.ofReal_one]
    rw [heq]
    exact hb
  obtain ⟨R, tR, htR, hR, hR0, hRne, hRU, hRfin, hRsmall⟩ :=
    B_short_reference E hGeo hval hx (hU.inter hW) ⟨hxU, hxW⟩ C0 hη
  have hcoord : ∃ j : Fin d, R tR j ≠ x j := by
    by_contra h
    push Not at h
    exact hRne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hcoord
  have hjpos : 0 < |R tR j - x j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  obtain ⟨r, hr, hrj, hrUW⟩ := B_small_cube (hU.inter hW) ⟨hxU, hxW⟩ hjpos
  have hRout : R tR ∉ HigherDimLFPP.DGZ.obox x r := fun h =>
    (not_lt_of_gt hrj) (h j)
  let T0 := max T 0
  have hT0 : 0 ≤ T0 := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (C0 : ℝ) * T0 / η)
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hbudget : (C0 : ℝ) * (T0 / N) < η / 2 := by
    have hnn : 2 * (C0 : ℝ) * T0 < η * (n : ℝ) := by simpa only [mul_comm η] using (div_lt_iff₀ hη).mp hn
    have hNn : (n : ℝ) < N := by dsimp [N]; exact_mod_cast Nat.lt_succ_self n
    have hmul : (C0 : ℝ) * T0 < (η / 2) * N := by nlinarith
    calc (C0 : ℝ) * (T0 / N) = ((C0 : ℝ) * T0) / N := by ring
         _ < η / 2 := (div_lt_iff₀ hNr).mpr hmul
  obtain ⟨ann, hsuccess, hinner, hwork, hdisj⟩ := hDensity x N r hr
  have houter (i : Fin N) : (outer (ann i)).closedSet ⊆ HigherDimLFPP.DGZ.obox x r :=
    (B_outer_subset_band_hull (by omega) _ _ (hIO (ann i))).trans
      ((convexHull_mono (hband (ann i))).trans
        (convexHull_min (hwork i) (HigherDimLFPP.DGZ.convex_obox x r)))
  have hRarm (i : Fin N) : ∃ s t : ℝ,
      0 ≤ s ∧ s ≤ t ∧ t ≤ tR ∧ B_IsArm E (inner (ann i)) (outer (ann i)) R s t :=
    B_extract_arm E hR (hval.comp_continuousOn hR.2) hRfin _ _ (hIO (ann i))
      ⟨le_rfl, htR.le⟩ ⟨htR.le, le_rfl⟩ (hR0 ▸ hinner i)
      (fun h => hRout (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose rs rt hrs using hRarm
  have hholes : IsOpen (⋂ i : Fin N, (inner (ann i)).openSet) :=
    isOpen_iInter_of_finite fun i => (inner (ann i)).isOpen
  obtain ⟨ρ, hρ, hρr, hρholes⟩ := B_small_cube hholes (mem_iInter.mpr hinner) hr
  refine ⟨ρ, r, hρ, hρr, hrUW, ?_⟩
  intro P a b hP hfin hT hhit hexit
  obtain ⟨_, ⟨u, hu, rfl⟩, huρ⟩ := hhit
  obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := hexit
  have hPe : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hPcl (i : Fin N) : ∃ s t : ℝ,
      a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ B_IsArm E (inner (ann i)) (outer (ann i)) P s t :=
    B_extract_arm E hP hPe hfin _ _ (hIO (ann i)) hu hv
      (mem_iInter.mp (hρholes (subset_closure huρ)) i)
      (fun h => hvr (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose ps pt hps using hPcl
  have htimeDisj : Pairwise (fun i j => Disjoint (Icc (ps i) (pt i)) (Icc (ps j) (pt j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro s hsi hsj
    exact Set.disjoint_left.mp (hdisj hij)
      (hband _ ((hps i).2.2.2.2.2.1 hsi)) (hband _ ((hps j).2.2.2.2.2.1 hsj))
  obtain ⟨i, hcheap⟩ := B_cheap_arm (E.pt ∘ P) hN ps pt
    (fun i => ⟨(hps i).1, (hps i).2.1, (hps i).2.2.1⟩) htimeDisj hfin
    (hT.trans (le_max_left T 0))
  have hRP : B_IsArm E (inner (ann i)) (outer (ann i)) R (rs i) (rt i) := (hrs i).2.2.2
  have hPP : B_IsArm E (inner (ann i)) (outer (ann i)) P (ps i) (pt i) := (hps i).2.2.2
  obtain ⟨s, hs, t, ht, γ, hγwork, hγlen⟩ := hConn (ann i) (hsuccess i)
    R P (rs i) (rt i) (ps i) (pt i) hRP hPP
  have hs0 : 0 ≤ s := (hrs i).1.trans hs.1
  have hstR : s ≤ tR := hs.2.trans (hrs i).2.2.1
  have htbig : t ∈ Icc a b := ⟨(hps i).1.trans ht.1, ht.2.trans (hps i).2.2.1⟩
  obtain ⟨β, hβlen, hβrange⟩ := exists_path_of_curve hs0
    (hR.2.mono (Icc_subset_Icc le_rfl hstR))
  let β' : Path (E.pt x) (E.pt (R s)) := β.cast (congrArg E.pt hR0).symm rfl
  let access := β'.trans γ
  have hβ'len : pathLength β' = E.len R 0 s := hβlen
  have hδ : E.len R 0 s ≤ E.len R 0 tR := curveLength_mono (E.pt ∘ R) le_rfl hstR
  have hδarm : E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    curveLength_mono (E.pt ∘ R) (hrs i).1 (hrs i).2.2.1
  have haccess : pathLength access ≤ E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) := by
    rw [pathLength_trans, hβ'len]
    exact add_le_add hδ (hγlen.trans (mul_le_mul le_rfl (add_le_add hδarm le_rfl) (bot_le) (bot_le)))
  have hPifin : E.len P (ps i) (pt i) ≠ ∞ := hPP.2.1.ne
  have hrhsfin : E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨hRfin.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)⟩
  have hlength : pathLength access < ENNReal.ofReal η := by
    have hreal := ENNReal.toReal_mono hrhsfin haccess
    rw [ENNReal.toReal_add hRfin.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)), ENNReal.toReal_mul,
      ENNReal.toReal_add hRfin.ne hPifin, ENNReal.coe_toReal] at hreal
    have hless : (pathLength access).toReal < η := by
      change (E.len P (ps i) (pt i)).toReal ≤ T0 / N at hcheap
      have hc := mul_le_mul_of_nonneg_left hcheap C0.coe_nonneg
      nlinarith
    exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hrhsfin haccess)
      ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal hη.le] using hless)
  have haccessU : ∀ u, E.val (access u) ∈ U ∩ W := by
    intro z
    have hz : access z ∈ range (β'.trans γ) := mem_range_self z
    rw [Path.trans_range] at hz
    rcases hz with hβ | hγ
    · obtain ⟨q, hq, hqe⟩ := hβrange hβ
      change E.pt (R q) = access z at hqe
      rw [← hqe]
      exact hRU ⟨hq.1, hq.2.trans hstR⟩
    · obtain ⟨q, hqe⟩ := hγ
      rw [← hqe]
      exact hrUW (subset_closure (hwork i (hγwork q)))
  have hy : P t ∈ U ∩ W := by
    have h := haccessU 1
    change E.val (access 1) ∈ U ∩ W at h
    rw [Path.target] at h
    exact h
  refine ⟨P t, mem_image_of_mem P htbig, hy, access, haccessU, hlength, ?_⟩
  change internalEDist (E.pt '' (U ∩ W)) (E.pt x) (E.pt (P t)) < ENNReal.ofReal η
  exact (internalEDist_le_pathLength (Y := E.pt '' (U ∩ W)) access (fun q => ⟨E.val (access q), haccessU q, rfl⟩)).trans_lt hlength

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.bounded_path_germ_access_conditional
