import AllChargeCovariance.PlaneInternal
import LQGMetric.Meas.UM

/-!
# The internal metric of a compact set (every dimension)

`D` is a separating extended metric on `E` which is lower semicontinuous for the ambient topology; its balls need not be compact, distances may be infinite.
For a compact set `K`:

* `intDist_le_of_family`: a family of points of `K`, indexed by a dense set of times and Lipschitz for `D`, extends to a path: limits along ultrafilters.
* `lsc_intDist`: `(x, y) ↦ D(x, y; K)` is lower semicontinuous.
* `umeasurable_intDist`: if `D` depends measurably on a parameter `s`, the event "`D_s(x, y; K) < a` for some `(x, y) ∈ O`" is universally measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open PositiveQMetric LQGMetric.MetricGeometry

namespace AllChargeCovariance.Plane

variable {E : Type*} [MetricSpace E]

theorem intDist_le_of_family (D : LSCMetric E) {K : Set E} (hK : IsCompact K) {I : Type*} {τ : I → ℝ} {P : I → E} {L : ℝ} (hL : 0 ≤ L)
    (hPK : ∀ i, P i ∈ K) (hP : ∀ i j, D (P i, P j) ≤ ENNReal.ofReal (L * |τ i - τ j|)) (hd : ∀ t ∈ Icc (0 : ℝ) 1, (comap τ (𝓝 t)).NeBot)
    {i₀ i₁ : I} (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) : intDist D.toExtMetric K (P i₀) (P i₁) ≤ ENNReal.ofReal L := by
  have hex : ∀ t : ℝ, ∃ x ∈ K, t ∈ Icc (0 : ℝ) 1 → ∃ U : Ultrafilter I, Tendsto τ U (𝓝 t) ∧ Tendsto P U (𝓝 x) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have := hd t ht
      obtain ⟨x, hx, hx2⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK ((Ultrafilter.of (comap τ (𝓝 t))).map P)
        (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' hPK)))
      exact ⟨x, hx, fun _ => ⟨Ultrafilter.of (comap τ (𝓝 t)), tendsto_iff_comap.2 (Ultrafilter.of_le _), hx2⟩⟩
    · exact ⟨P i₀, hPK _, fun h => absurd h ht⟩
  choose R hRK hR using hex
  have key : ∀ (U V : Ultrafilter I) (s t : ℝ) (x y : E), Tendsto τ U (𝓝 s) → Tendsto P U (𝓝 x) → Tendsto τ V (𝓝 t) → Tendsto P V (𝓝 y) →
      D (x, y) ≤ ENNReal.ofReal (L * |s - t|) := by
    intro U V s t x y h1 h2 h3 h4
    have hp : Tendsto (fun q : I × I => ((P q.1, P q.2), ENNReal.ofReal (L * |τ q.1 - τ q.2|))) ((U : Filter I) ×ˢ (V : Filter I))
        (𝓝 ((x, y), ENNReal.ofReal (L * |s - t|))) := by
      refine ((h2.comp tendsto_fst).prodMk_nhds (h4.comp tendsto_snd)).prodMk_nhds (ENNReal.tendsto_ofReal ?_)
      exact (((h1.comp tendsto_fst).sub (h3.comp tendsto_snd)).abs).const_mul L
    exact D.lowerSemicontinuous.isClosed_epigraph.mem_of_tendsto hp (Eventually.of_forall fun q => hP q.1 q.2)
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D (R s, R t) ≤ ENNReal.ofReal (L * |s - t|) := fun s hs t ht => by
    obtain ⟨U, hU1, hU2⟩ := hR s hs
    obtain ⟨V, hV1, hV2⟩ := hR t ht
    exact key U V s t _ _ hU1 hU2 hV1 hV2
  have hend : ∀ i, τ i ∈ Icc (0 : ℝ) 1 → R (τ i) = P i := fun i hi => by
    obtain ⟨U, hU1, hU2⟩ := hR (τ i) hi
    have h2 := key U (pure i) (τ i) (τ i) (R (τ i)) (P i) hU1 hU2 (tendsto_pure_nhds τ i) (tendsto_pure_nhds P i)
    rw [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] at h2
    exact (D.toExtMetric.eq_zero_iff _ _).1 (le_antisymm h2 bot_le)
  have hc : D.toExtMetric.IsCurve R 0 1 := by
    refine ⟨zero_le_one, fun t ht => tendsto_iff_edist_tendsto_0.2 ?_⟩
    have h3 : Tendsto (fun s : ℝ => ENNReal.ofReal (L * |s - t|)) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h4 : Tendsto (fun s : ℝ => ENNReal.ofReal (L * |s - t|)) (𝓝[Icc 0 1] t) (𝓝 (ENNReal.ofReal (L * |t - t|))) :=
        ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ => L * |s - t|)).tendsto t).mono_left nhdsWithin_le_nhds
      rwa [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using hlip s hs t ht
  have h2 := intDist_le_len D.toExtMetric hc (S := K) fun t _ => hRK t
  rw [← h0, ← h1, hend i₀ (by rw [h0]; exact ⟨le_rfl, zero_le_one⟩), hend i₁ (by rw [h1]; exact ⟨zero_le_one, le_rfl⟩), h0, h1] at h2
  refine h2.trans ?_
  rw [ExtMetric.len_eq_partitionLengthSup]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun ht0 => iSup_le fun htn => ?_
  have hm : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨ht0 ▸ ht.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hi) (Nat.zero_le _), htn ▸ ht.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
  have h5 : ∀ k ≤ n, ∑ i ∈ Finset.range k, edist ((D.toExtMetric.pt ∘ R) (t (i + 1))) ((D.toExtMetric.pt ∘ R) (t i)) ≤ ENNReal.ofReal (L * t k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hle : t k ≤ t (k + 1) := ht.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 hk) (by omega)
      rw [Finset.sum_range_succ]
      refine (add_le_add (ih (by omega)) (hlip _ (hm (k + 1) hk) _ (hm k (by omega)))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hL (hm k (by omega)).1) (mul_nonneg hL (abs_nonneg _)), abs_of_nonneg (sub_nonneg.2 hle)]
      congr 1; ring
  simpa [htn] using h5 n le_rfl

omit [MetricSpace E] in
/-- Conversely, points at finite internal distance are joined by a Lipschitz path. -/
theorem exists_lipschitz (D : ExtMetric E) {K : Set E} {x y : E} {L : ℝ} (h : intDist D K x y < ENNReal.ofReal L) :
    ∃ P : ℝ → E, (∀ t ∈ Icc (0 : ℝ) 1, P t ∈ K) ∧ P 0 = x ∧ P 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D (P s, P t) ≤ ENNReal.ofReal (L * |s - t|) := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  have hfin : pathLength γ.1 ≠ ∞ := (hγ.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨P, hu, hc, h0, h1, hr⟩ := exists_unitSpeed_of_path γ.1 hfin
  set l := (pathLength γ.1).toReal with hl
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hlL : l ≤ L := by
    have h2 : ENNReal.ofReal l < ENNReal.ofReal L := by rw [hl, ENNReal.ofReal_toReal hfin]; exact hγ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl0).1 h2 |>.le
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, l * t ∈ Icc 0 l := fun t ht => ⟨mul_nonneg hl0 ht.1, mul_le_of_le_one_right hl0 ht.2⟩
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → edist (P (l * s)) (P (l * t)) ≤ ENNReal.ofReal (L * |s - t|) := by
    intro s hs t ht hst
    have h2 : l * s ≤ l * t := mul_le_mul_of_nonneg_left hst hl0
    refine (edist_le_curveLength P h2).trans ?_
    have h3 : curveLength P (l * s) (l * t) = ENNReal.ofReal (l * t - l * s) := by
      have h4 := hu (hI s hs) (hI t ht)
      rw [NNReal.coe_one, one_mul, inter_eq_right.2 (Icc_subset_Icc (hI s hs).1 (hI t ht).2)] at h4
      exact h4
    rw [h3, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), ← mul_sub]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlL (sub_nonneg.2 hst))
  refine ⟨fun t => D.val (P (l * t)), fun t ht => ?_, ?_, ?_, fun s hs t ht => ?_⟩
  · obtain ⟨u, hu⟩ := hr _ (hI t ht)
    obtain ⟨v, hv, hv2⟩ := γ.2 u
    have : D.val (P (l * t)) = v := by rw [← hu, ← hv2]; rfl
    simp only [this, hv]
  · simp only [mul_zero, h0]; rfl
  · simp only [mul_one, h1]; rfl
  · rcases le_total s t with h | h
    · exact hle s hs t ht h
    · rw [D.comm, abs_sub_comm]; exact hle t ht s hs h

/-- **The internal metric of a compact set is lower semicontinuous.** -/
theorem lsc_intDist (D : LSCMetric E) {K : Set E} (hK : IsCompact K) : LowerSemicontinuous fun p : E × E => intDist D.toExtMetric K p.1 p.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  refine isClosed_iff_ultrafilter.2 fun p U hU hUs => ?_
  change intDist D.toExtMetric K p.1 p.2 ≤ c
  refine le_of_forall_gt fun c' hc' => ?_
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc'
  set L : ℝ := (q : ℝ) with hL
  have hL0 : 0 ≤ L := by rw [hL]; exact_mod_cast hq0
  refine lt_of_le_of_lt ?_ hq2
  have hex : ∀ r : E × E, ∃ P : ℝ → E, intDist D.toExtMetric K r.1 r.2 ≤ c → (∀ t ∈ Icc (0 : ℝ) 1, P t ∈ K) ∧ P 0 = r.1 ∧ P 1 = r.2 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D (P s, P t) ≤ ENNReal.ofReal (L * |s - t|) := fun r => by
    by_cases hr : intDist D.toExtMetric K r.1 r.2 ≤ c
    · obtain ⟨P, hP⟩ := exists_lipschitz D.toExtMetric (hr.trans_lt hq1)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ => r.1, fun h => absurd h hr⟩
  choose P hP using hex
  have hUs' : ∀ᶠ r in (U : Filter (E × E)), intDist D.toExtMetric K r.1 r.2 ≤ c := hUs
  have hlim : ∀ t : Icc (0 : ℝ) 1, ∃ z ∈ K, Tendsto (fun r => P r t) U (𝓝 z) := fun t =>
    isCompact_iff_ultrafilter_le_nhds.1 hK (U.map fun r => P r t) (le_principal_iff.2 (Filter.mem_map.2 (hUs'.mono fun r hr => (hP r hr).1 t t.2)))
  choose R hRK hR using hlim
  have h0 : R ⟨0, le_rfl, zero_le_one⟩ = p.1 := tendsto_nhds_unique (hR _) (((continuous_fst.tendsto p).mono_left hU).congr' (hUs'.mono fun r hr => ((hP r hr).2.1).symm))
  have h1 : R ⟨1, zero_le_one, le_rfl⟩ = p.2 := tendsto_nhds_unique (hR _) (((continuous_snd.tendsto p).mono_left hU).congr' (hUs'.mono fun r hr => ((hP r hr).2.2.1).symm))
  rw [← h0, ← h1]
  refine intDist_le_of_family D hK (τ := Subtype.val) hL0 hRK (fun s t => ?_) (fun t ht => ?_) rfl rfl
  · exact D.lowerSemicontinuous.isClosed_epigraph.mem_of_tendsto (((hR s).prodMk_nhds (hR t)).prodMk_nhds tendsto_const_nhds)
      (hUs'.mono fun r hr => (hP r hr).2.2.2 s s.2 t t.2)
  · exact comap_neBot_iff.2 fun O hO => ⟨⟨t, ht⟩, mem_of_mem_nhds hO⟩

/-! ### Measurability -/

/-- Rational times in `[0, 1]`. -/
abbrev RatTime : Type := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

theorem ratTime_dense {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (comap (fun q : RatTime => ((q : ℚ) : ℝ)) (𝓝 t)).NeBot := by
  refine comap_neBot_iff.2 fun O hO => ?_
  obtain ⟨e, he, hO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - e) < min 1 (t + e) from
    max_lt (lt_min one_pos (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)))
  have h1 := (le_max_left _ _).trans_lt hq1
  have h2 := hq2.trans_le (min_le_left _ _)
  refine ⟨⟨q, by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩, hO ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_max_right 0 (t - e)).trans_lt hq1, hq2.trans_le (min_le_right 1 (t + e))]

theorem umeasurable_intDist [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {D : S → LSCMetric E} (hD : Measurable fun q : S × (E × E) => D q.1 q.2) {K : Set E} (hK : IsCompact K) {O : Set (E × E)} (hO : IsOpen O) (a : ℝ≥0∞) :
    LQGMetric.UMeasurableSet {s : S | ∃ p ∈ O, intDist (D s).toExtMetric K p.1 p.2 < a} := by
  let i₀ : RatTime := ⟨0, le_rfl, zero_le_one⟩
  let i₁ : RatTime := ⟨1, zero_le_one, le_rfl⟩
  let T : ℚ → Set (S × (RatTime → E)) := fun q => {b | (∀ i, b.2 i ∈ K) ∧ (b.2 i₀, b.2 i₁) ∈ O ∧
    ∀ i j : RatTime, D b.1 (b.2 i, b.2 j) ≤ ENNReal.ofReal ((q : ℝ) * |((i : ℚ) : ℝ) - ((j : ℚ) : ℝ)|)}
  have hT : ∀ q, MeasurableSet (T q) := by
    intro q
    have he : ∀ i : RatTime, Measurable fun b : S × (RatTime → E) => b.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
    refine ((MeasurableSet.iInter fun i => (he i) hK.isClosed.measurableSet).inter (((he i₀).prodMk (he i₁)) hO.measurableSet)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le (f := fun b : S × (RatTime → E) => D b.1 (b.2 i, b.2 j)) (g := fun _ => ENNReal.ofReal ((q : ℝ) * |((i : ℚ) : ℝ) - ((j : ℚ) : ℝ)|))
          (hD.comp (measurable_fst.prodMk ((he i).prodMk (he j)))) measurable_const) |>.congr ?_
    ext b
    simp only [T, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, and_assoc]
  have h : {s : S | ∃ p ∈ O, intDist (D s).toExtMetric K p.1 p.2 < a} =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ ENNReal.ofReal (q : ℝ) < a}, {s | ∃ P, (s, P) ∈ T q} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨p, hp, hlt⟩
      obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_lipschitz (D s).toExtMetric (L := (q : ℝ)) hq1
      have hI : ∀ i : RatTime, ((i : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun i => ⟨by exact_mod_cast i.2.1, by exact_mod_cast i.2.2⟩
      refine ⟨⟨q, hq0, hq2⟩, fun i => P ((i : ℚ) : ℝ), fun i => hP1 _ (hI i), ?_, fun i j => hP4 _ (hI i) _ (hI j)⟩
      simpa [i₀, i₁, hP2, hP3] using hp
    · rintro ⟨⟨q, hq0, hq⟩, P, h1, h2, h3⟩
      exact ⟨_, h2, (intDist_le_of_family (D s) hK (τ := fun i : RatTime => ((i : ℚ) : ℝ)) (by exact_mod_cast hq0) h1 h3
        (fun t ht => ratTime_dense ht) (by simp [i₀]) (by simp [i₁])).trans_lt hq⟩
  rw [h]
  exact LQGMetric.UMeasurableSet.iUnion fun q => LQGMetric.UMeasurableSet.setOf_exists (hT q)

end AllChargeCovariance.Plane
