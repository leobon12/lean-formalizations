import ThickPoints.VaSc

/-!
# Gaussian tail for the averages over a compact set of radii and centres

`sup_tail`: smooth densities; `sph_tail`: averages over spheres. Both are centred at the smooth average at radius `1` and centre `0`, and hold for all whole-space fields at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology Metric
open PositiveQMetric hiding Test
open NonposCharge.Proofs (supD)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric
open StrongConfluence (PinDensity)
open StrongConfluence.Nrm (Test rho0 avg avg_sim measurable_avg)
open StrongConfluence.Gbd (exists_supp avg_eq mem_cbox_of_norm_le)
open scoped ENNReal NNReal

namespace ThickPoints.Va
variable {d : ℕ}

theorem sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (χ : Test d) (hχ : ∫ x, χ x = 0) :
    ∫ ω, h ω χ ^ 2 ∂P = logCovRd χ χ := by
  have h1 := hh.covariance_eq ⟨χ, hχ⟩ ⟨χ, hχ⟩
  have h0 := hh.centered ⟨χ, hχ⟩
  have := hh.gaussian.isProbabilityMeasure
  have hg := hh.gaussian.hasGaussianLaw_eval (⟨χ, hχ⟩ : TestRd0 d)
  rw [covariance_self hg.aemeasurable, variance_eq_integral hg.aemeasurable] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [h0, sub_zero])

/-- **Gaussian tail for the averages against a smooth density, over compact sets of radii and centres.** -/
theorem sup_tail (hd : 1 ≤ d) (φ : PinDensity (Space d)) {a : ℝ} (b R : ℝ) (ha : 0 < a) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ v : ℝ, 0 ≤ v →
      P {ω | ∃ s ∈ Icc a b, ∃ u : Space d, ‖u‖ ≤ R ∧ v < |h ω (sc φ s u) - avg (h ω) 1 0|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  set L : Set (ℝ × Space d) := Icc a b ×ˢ closedBall (0 : Space d) R with hLdef
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  rcases L.eq_empty_or_nonempty with he | hne
  · refine ⟨1, 1, one_pos, one_pos, fun {Ω _ P h} _ v _ => ?_⟩
    have : {ω | ∃ s ∈ Icc a b, ∃ u : Space d, ‖u‖ ≤ R ∧ v < |h ω (sc φ s u) - avg (h ω) 1 0|} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨s, hs, u, hu, _⟩ => by
        have : (s, u) ∈ L := ⟨hs, by simpa using hu⟩
        rw [he] at this; exact this
    rw [this, measure_empty]; exact zero_le
  obtain ⟨p₀, hp₀⟩ := hne
  have hb : 0 ≤ b := ha.le.trans (hp₀.1.1.trans hp₀.1.2)
  have hu : ∀ p : L, ‖p.1.2‖ ≤ R := fun p => by simpa using p.2.2
  have hR : 0 ≤ R := (norm_nonneg _).trans (hu ⟨p₀, hp₀⟩)
  have : Nonempty L := ⟨⟨p₀, hp₀⟩⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have hpos : ∀ p : L, 0 < p.1.1 := fun p => ha.trans_le p.2.1.1
  obtain ⟨K, hK0, hK⟩ := exists_logCov_bound hd φ ha hb hR
  let χ : L → TestRd0 d := fun p => ⟨sc φ p.1.1 p.1.2 - sc (rho0 d) 1 0, integral_sc_sub φ (rho0 d) (hpos p) one_pos _ _⟩
  set E₀ := logCovRd (χ ⟨p₀, hp₀⟩).1 (χ ⟨p₀, hp₀⟩).1 with hE₀
  set Q := max b R with hQ
  have hQ0 : 0 ≤ Q := hb.trans (le_max_left _ _)
  have hn : ∀ p : L, ‖sphCoord p.1‖ ≤ Q := fun p => (norm_sphCoord_le p.1).trans (by
    rw [Prod.norm_def, Real.norm_of_nonneg (hpos p).le]
    exact max_le_max p.2.1.2 (hu p))
  set V := 2 * (K * (4 * Q)) + 2 * |E₀| + 1 with hV
  have hV0 : 0 < V := by positivity
  set Lc := √(K * (d + 1)) with hLcdef
  have hLc2 : Lc ^ 2 = K * (d + 1) := Real.sq_sqrt (by positivity)
  set M : ℝ := 20 * √5 * Lc * √(((d + 1 : ℕ) + 1) * (2 * Q)) with hM
  refine ⟨1 / (2 * (2 * V)), 2 * Real.exp (M ^ 2 / (2 * V)), by positivity, by positivity, fun {Ω _ P h} hh v hv => ?_⟩
  have := hh.gaussian.isProbabilityMeasure
  let X : L → Ω → ℝ := fun p ω => h ω (χ p).1
  have hXe : ∀ p ω, X p ω = h ω (sc φ p.1.1 p.1.2) - avg (h ω) 1 0 := fun p ω => by rw [avg_eq_sc]; exact map_sub (h ω) _ _
  have hXc : ∀ ω, Continuous fun p => X p ω := fun ω => by
    simp only [hXe]; exact (continuous_sc φ ha (h ω)).sub continuous_const
  have hXG : IsGaussianProcess X P := hh.gaussian.comp_right χ
  have hX0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => hh.centered (χ p)
  have hinc : ∀ p q : L, ∫ ω, (X p ω - X q ω) ^ 2 ∂P ≤ K * (‖p.1.2 - q.1.2‖ + |p.1.1 - q.1.1|) := fun p q => by
    have e : ∀ ω, X p ω - X q ω = h ω (sc φ p.1.1 p.1.2 - sc φ q.1.1 q.1.2) := fun ω => by rw [hXe, hXe, map_sub]; ring
    simp only [e]
    rw [sq_eq hh _ (integral_sc_sub φ φ (hpos p) (hpos q) _ _)]
    exact hK _ p.2.1 _ q.2.1 _ _ (hu p) (hu q) _ rfl
  have hinc2 : ∀ p q : L, ∫ ω, (X p ω - X q ω) ^ 2 ∂P ≤ Lc ^ 2 * ‖sphCoord p.1 - sphCoord q.1‖ := fun p q => by
    refine (hinc p q).trans ?_
    rw [hLc2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sphCoord_dist_le p.1 q.1) hK0
  have hdiam : ∀ p q : L, ‖sphCoord p.1 - sphCoord q.1‖ ≤ 2 * Q := fun p q => (norm_sub_le _ _).trans (by linarith [hn p, hn q])
  have hchain : ∀ (Z : L → Ω → ℝ), IsGaussianProcess Z P → (∀ p, ∫ ω, Z p ω ∂P = 0) →
      (∀ p q : L, ∫ ω, (Z p ω - Z q ω) ^ 2 ∂P ≤ Lc ^ 2 * ‖sphCoord p.1 - sphCoord q.1‖) → ∀ (n : ℕ) (t : Fin (n + 1) → L), ∫ ω, ⨆ i, Z (t i) ω ∂P ≤ M :=
    fun Z hZ hZ0 hZi n t => LQGMetric.SupTail.integral_iSup_family_le hZ hZ0 (Nat.succ_pos n) t (fun p : L => sphCoord p.1) (Real.sqrt_nonneg _)
      (fun i j => hdiam (t i) (t j)) (fun i j => hZi (t i) (t j))
  have hXG' := LQGMetric.SupTail.isGaussianProcess_neg hXG
  have hX0' : ∀ p, ∫ ω, -X p ω ∂P = 0 := fun p => by rw [integral_neg, hX0, neg_zero]
  obtain ⟨hint, hMb⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hXG hXc (hchain X hXG hX0 hinc2)
  obtain ⟨hint', hMb'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hXG' (fun ω => (hXc ω).neg) (hchain _ hXG' hX0' fun p q => by
    have e : ∀ ω, (-X p ω - -X q ω) ^ 2 = (X p ω - X q ω) ^ 2 := fun ω => by ring
    simp only [e]; exact hinc2 p q)
  have hm2 : ∀ p, MemLp (X p) 2 P := fun p => (hXG.hasGaussianLaw_eval p).memLp_two
  have hvar : ∀ p : L, Var[X p; P] ≤ √V ^ 2 := fun p => by
    set q₀ : L := ⟨p₀, hp₀⟩
    rw [Real.sq_sqrt hV0.le, variance_eq_integral (hXG.hasGaussianLaw_eval p).aemeasurable, hX0]
    simp only [sub_zero]
    have h1 : ∫ ω, X q₀ ω ^ 2 ∂P = E₀ := sq_eq hh _ (χ q₀).2
    have h2 : ‖p.1.2 - q₀.1.2‖ + |p.1.1 - q₀.1.1| ≤ 4 * Q := by
      have a1 := (norm_sub_le p.1.2 q₀.1.2).trans (add_le_add (hu p) (hu q₀))
      have a2 : |p.1.1 - q₀.1.1| ≤ b + b := (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (hpos p)]; exact p.2.1.2) (by rw [abs_of_pos (hpos q₀)]; exact q₀.2.1.2))
      linarith [le_max_left b R, le_max_right b R]
    have i1 : Integrable (fun ω => 2 * (X p ω - X q₀ ω) ^ 2) P := ((hm2 p).sub (hm2 q₀)).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * X q₀ ω ^ 2) P := (hm2 q₀).integrable_sq.const_mul 2
    calc ∫ ω, X p ω ^ 2 ∂P ≤ ∫ ω, (2 * (X p ω - X q₀ ω) ^ 2 + 2 * X q₀ ω ^ 2) ∂P :=
          integral_mono (hm2 p).integrable_sq (i1.add i2) fun ω => by
            change X p ω ^ 2 ≤ _
            nlinarith [sq_nonneg (X p ω - 2 * X q₀ ω)]
      _ = 2 * ∫ ω, (X p ω - X q₀ ω) ^ 2 ∂P + 2 * E₀ := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, h1]
      _ ≤ V := by
          have := (hinc p q₀).trans (mul_le_mul_of_nonneg_left h2 hK0)
          linarith [le_abs_self E₀]
  have htail := LQGMetric.SupTail.tail_iSup_abs_le_gaussian hXG hX0 hXc hint hint' hMb hMb' hvar hv
  rw [Real.sq_sqrt hV0.le, show -v ^ 2 / (2 * (2 * V)) = -(1 / (2 * (2 * V))) * v ^ 2 by ring] at htail
  refine (measure_mono ?_).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal htail))
  rintro ω ⟨s, hs, u, hu', hlt⟩
  have hb : BddAbove (range fun p => |X p ω|) := (isCompact_range (hXc ω).abs).bddAbove
  have h1 := le_ciSup hb ⟨(s, u), hs, by simpa using hu'⟩
  simp only [hXe] at h1
  exact hlt.le.trans (by simpa only [hXe] using h1)

theorem link_tail (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ v : ℝ, 0 ≤ v →
      P {ω | v < |sphereAvg (h ω) 1 0 - avg (h ω) 1 0|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₀, hC₀, hC⟩ := exists_integral_sq_sphMol_sub_le hd
  have hint0 : ∀ ε : ℝ, 0 < ε → ∫ x, (sphMol ε (0 : Space d) 1 - sc (rho0 d) 1 0) x = 0 := fun ε hε => by
    change ∫ x, sphMol ε (0 : Space d) 1 x - sc (rho0 d) 1 0 x = 0
    rw [integral_sub (integrable_testOn _) (integrable_testOn _), integral_sphMol hd1 hε, integral_sc _ one_pos, sub_self]
  let χ : ℝ → Test d := fun ε => sphMol ε (0 : Space d) 1 - sc (rho0 d) 1 0
  set E₀ := logCovRd (χ 1) (χ 1) with hE₀
  set V := 2 * C₀ + 2 * |E₀| + 1 with hV
  have hV0 : 0 < V := by positivity
  refine ⟨1 / (8 * V), 2, by positivity, two_pos, fun {Ω _ P h} hh v hv => ?_⟩
  have := hh.gaussian.isProbabilityMeasure
  rcases hv.eq_or_lt with rfl | hv0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp : ∀ n : ℕ, (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := fun n => by positivity
  let X : ℕ → Ω → ℝ := fun n ω => h ω (χ ((2 : ℝ) ^ n)⁻¹)
  let Y : Ω → ℝ := fun ω => sphereAvg (h ω) 1 0 - avg (h ω) 1 0
  have hXe : ∀ n ω, X n ω = sphereAvgSeq (h ω) 1 0 n - avg (h ω) 1 0 := fun n ω => by
    rw [avg_eq_sc, sphereAvgSeq_eq_apply_sphMol]; exact map_sub (h ω) _ _
  have hG : ∀ (ε : ℝ) (_ : 0 < ε), HasGaussianLaw (fun ω => h ω (χ ε)) P := fun ε hε => hh.gaussian.hasGaussianLaw_eval (⟨χ ε, hint0 ε hε⟩ : TestRd0 d)
  have hmean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun n => hh.centered ⟨χ _, hint0 _ (hp n)⟩
  have hvar : ∀ n, Var[X n; P] ≤ V := fun n => by
    rw [variance_eq_integral (hG _ (hp n)).aemeasurable, hmean]
    simp only [sub_zero]
    have m1 : MemLp (X n) 2 P := (hG _ (hp n)).memLp_two
    have m2 : MemLp (fun ω => h ω (χ 1)) 2 P := (hG _ one_pos).memLp_two
    have h1 : ∫ ω, h ω (χ 1) ^ 2 ∂P = E₀ := sq_eq hh _ (hint0 1 one_pos)
    have h2 : ∫ ω, (X n ω - h ω (χ 1)) ^ 2 ∂P ≤ C₀ := by
      obtain ⟨-, -, hb⟩ := hC hh (hp n) one_pos (one_pos (α := ℝ)) one_pos (0 : Space d) 0
      have e : ∀ ω, X n ω - h ω (χ 1) = h ω (sphMol ((2 : ℝ) ^ n)⁻¹ 0 1) - h ω (sphMol 1 0 1) := fun ω => by
        simp only [X, χ, map_sub]; ring
      simp only [e]
      refine hb.trans ?_
      have h3 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have h4 : |((2 : ℝ) ^ n)⁻¹ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hp n], by linarith⟩
      simp only [sub_self, norm_zero, abs_zero, zero_add, min_self, div_one]
      exact mul_le_of_le_one_right hC₀ h4
    have i1 : Integrable (fun ω => 2 * (X n ω - h ω (χ 1)) ^ 2) P := (m1.sub m2).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * h ω (χ 1) ^ 2) P := m2.integrable_sq.const_mul 2
    calc ∫ ω, X n ω ^ 2 ∂P ≤ ∫ ω, (2 * (X n ω - h ω (χ 1)) ^ 2 + 2 * h ω (χ 1) ^ 2) ∂P :=
          integral_mono m1.integrable_sq (i1.add i2) fun ω => by
            change X n ω ^ 2 ≤ _
            nlinarith [sq_nonneg (X n ω - 2 * h ω (χ 1))]
      _ = 2 * ∫ ω, (X n ω - h ω (χ 1)) ^ 2 ∂P + 2 * E₀ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul, h1]
      _ ≤ V := by linarith [le_abs_self E₀]
  have htail : ∀ n, P {ω | v / 2 < |X n ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (8 * V)) * v ^ 2)) := fun n => by
    refine (w2_gaussian_abs_tail (hG _ (hp n)) (hmean n) (hvar n) (T := v / 2) (s := v / (2 * V)) (by positivity)).trans (le_of_eq ?_)
    congr 3; field_simp; ring
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd (one_pos (α := ℝ)) 0] with ω hω
    simp only [hXe]
    exact (tendsto_sphereAvgSeq_sphereAvg hω).sub_const _
  have hm := tendstoInMeasure_of_tendsto_ae (fun n => (hG _ (hp n)).aemeasurable.aestronglyMeasurable) hlim
  have hm2 := tendstoInMeasure_iff_dist.1 hm (v / 2) (by positivity)
  have hle : ∀ n, P {ω | v < |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (8 * V)) * v ^ 2)) + P {ω | v / 2 ≤ dist (X n ω) (Y ω)} := fun n => by
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (htail n) le_rfl))
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hc hω
    have h1 := abs_sub_abs_le_abs_sub (Y ω) (X n ω)
    rw [Real.dist_eq, abs_sub_comm] at hc
    linarith [hc.1, hc.2]
  have := ge_of_tendsto (tendsto_const_nhds.add hm2) (Eventually.of_forall hle)
  rwa [add_zero] at this

/-- **Gaussian tail for the sphere averages, over compact sets of radii and centres, centred at the smooth average.** -/
theorem sph_tail (hd : 2 ≤ d) {a : ℝ} (b R : ℝ) (ha : 0 < a) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ v : ℝ, 0 ≤ v →
      P {ω | ∃ s ∈ Icc a b, ∃ u : Space d, ‖u‖ ≤ R ∧ v < |sphereAvg (h ω) s u - avg (h ω) 1 0|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  set L : Set (ℝ × Space d) := Icc a b ×ˢ closedBall (0 : Space d) R with hLdef
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ p ∈ L, 0 < p.1 := fun p hp => ha.trans_le hp.1.1
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := exists_tail_iSup_sphereAvg_sub_le hd hLc hL0
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := link_tail hd
  refine ⟨min c₁ c₂ / 4, C₁ + C₂, by positivity, by positivity, fun {Ω _ P h} hh v hv => ?_⟩
  have hsub : {ω | ∃ s ∈ Icc a b, ∃ u : Space d, ‖u‖ ≤ R ∧ v < |sphereAvg (h ω) s u - avg (h ω) 1 0|} ≤ᵐ[P]
      ({ω | v / 2 ≤ ⨆ p : L, |sphereAvg (h ω) p.1.1 p.1.2 - sphereAvg (h ω) 1 0|} ∪ {ω | v / 2 < |sphereAvg (h ω) 1 0 - avg (h ω) 1 0|} : Set Ω) := by
    filter_upwards [hh.ae_continuousOn_sphereAvg hd] with ω hω
    rintro ⟨s, hs, u, hu, hlt⟩
    by_cases hc : v / 2 < |sphereAvg (h ω) 1 0 - avg (h ω) 1 0|
    · exact Or.inr hc
    refine Or.inl ?_
    have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
    have hcont : Continuous fun p : L => |sphereAvg (h ω) p.1.1 p.1.2 - sphereAvg (h ω) 1 0| :=
      ((continuousOn_iff_continuous_domRestrict.1 (hω.2.mono fun p hp => ⟨hL0 p hp, mem_univ _⟩)).sub continuous_const).abs
    have h1 := le_ciSup (isCompact_range hcont).bddAbove ⟨(s, u), hs, by simpa using hu⟩
    refine le_trans ?_ h1
    have h2 := abs_sub_le (sphereAvg (h ω) s u) (sphereAvg (h ω) 1 0) (avg (h ω) 1 0)
    simp only
    linarith [not_lt.1 hc]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add (h₁ hh _ (by positivity)) (h₂ hh _ (by positivity))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hexp : ∀ c, min c₁ c₂ ≤ c → Real.exp (-c * (v / 2) ^ 2) ≤ Real.exp (-(min c₁ c₂ / 4) * v ^ 2) := fun c h => Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (v / 2))
    have e : -(min c₁ c₂ / 4) * v ^ 2 = -(min c₁ c₂ * (v / 2) ^ 2) := by ring
    rw [e]; linarith)
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (hexp _ (min_le_left _ _)) hC₁.le) (mul_le_mul_of_nonneg_left (hexp _ (min_le_right _ _)) hC₂.le))

end ThickPoints.Va
