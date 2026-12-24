import StrongConfluence.StatementCheckLFPP
import NonposCharge.Proofs.S14AxPath

/-!
# Limits of LFPP, pathwise part 1: what passes to an epigraph limit of LFPP metrics

`F_n = a_n⁻¹ · lfpp ξ φ_n → D` in the epigraph topology, `D` an lsc separating metric. No probability here.

* `exists_sphere_lfpp_le`: a path which leaves a ball pays for the sphere; `lfpp_le_of_barrier`: cheap paths stay in a ball, so only the weight there matters.
* `barrier`: the limit keeps the first fact. `continuousOn_of_barrier`: so `D`-continuous curves are Euclidean continuous ("(M1) path condition").
* `uniform_barrier`: distances between disjoint compact sets are bounded below for all large `n`.
* `local_compare`: two limits with fields `φ_n`, `ψ_n ≤ φ_n + m` near a point satisfy `D' ≤ e^{ξm} D` for close pairs near this point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

theorem continuousOn_of_eucl {P : ℝ → Space d} {a b : ℝ} (hP : (eucl (Space d)).IsCurve P a b) : ContinuousOn P (Icc a b) :=
  isometry_val_eucl.continuous.comp_continuousOn hP.2

/-- a path whose cost is below a given bound -/
theorem exists_path_of_weyl_lt {α : Type*} {D : ExtMetric α} {w : α → ℝ} {p : α × α} {e : ℝ≥0∞} (h : weyl D w p < e) :
    ∃ (P : ℝ → α) (a b : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞), P a = p.1 ∧ P b = p.2 ∧ arcIntegral D w P hP hL < e := by
  by_contra hne
  push Not at hne
  exact absurd (le_weyl fun P a b hP hL ha hb => hne P a b hP hL ha hb) (not_le.2 h)

theorem exists_mem_sphere {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) {x₀ : Space d} {r : ℝ} (ha : dist (P a) x₀ ≤ r) (hb : r ≤ dist (P b) x₀) :
    ∃ t ∈ Icc a b, P t ∈ Metric.sphere x₀ r := by
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hab (continuousOn_iff_continuous_domRestrict.2 ((continuousOn_iff_continuous_domRestrict.1 hP).dist continuous_const) : ContinuousOn (fun t => dist (P t) x₀) (Icc a b)) ⟨ha, hb⟩
  exact ⟨t, ht, h⟩

/-- A path from a ball to its outside costs at least the distance to some point of the sphere. -/
theorem exists_sphere_lfpp_le (ξ : ℝ) (φ : C(Space d, ℝ)) {x₀ x y : Space d} {r : ℝ} (hx : dist x x₀ ≤ r) (hy : r ≤ dist y x₀) :
    ∃ z ∈ Metric.sphere x₀ r, lfpp ξ φ (x, z) ≤ lfpp ξ φ (x, y) := by
  have hne : (Metric.sphere x₀ r).Nonempty := by
    obtain ⟨t, -, h⟩ := exists_mem_sphere (P := fun t => AffineMap.lineMap x y t) zero_le_one (by fun_prop) (by simpa using hx) (by simpa using hy) (x₀ := x₀) (r := r)
    exact ⟨_, h⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn hne (f := fun z => lfpp ξ φ (x, z)) ((continuous_lfpp ξ φ).comp (by fun_prop)).continuousOn
  refine ⟨z, hz, le_weyl fun P a b hP hL ha hb => ?_⟩
  simp only at ha hb
  obtain ⟨t, ht, hts⟩ := exists_mem_sphere hP.1 (continuousOn_of_eucl hP) (ha ▸ hx) (hb ▸ hy)
  refine (hmin hts).trans ?_
  change lfpp ξ φ (x, P t) ≤ _
  rw [← ha]
  exact Proofs.weyl_le_sub (eucl (Space d)) _ hP hL le_rfl ht.1 ht.2

/-- If the sphere is too expensive, the cost of a pair only sees the field in the ball. -/
theorem lfpp_le_of_barrier {ξ : ℝ} (hξ : 0 ≤ ξ) {φ ψ : C(Space d, ℝ)} {x₀ x y : Space d} {R m : ℝ} (hx : dist x x₀ ≤ R) (hm : ∀ z ∈ Metric.closedBall x₀ R, ψ z ≤ φ z + m) {κ : ℝ≥0∞}
    (hκ : lfpp ξ φ (x, y) < κ) (hb : ∀ z ∈ Metric.sphere x₀ R, κ ≤ lfpp ξ φ (x, z)) : lfpp ξ ψ (x, y) ≤ ENNReal.ofReal (Real.exp (ξ * m)) * lfpp ξ φ (x, y) := by
  have he : ENNReal.ofReal (Real.exp (ξ * m)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff he ENNReal.ofReal_ne_top]
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, a, b, hP, hL, hPa, hPb, hcost⟩ := exists_path_of_weyl_lt (lt_min hc hκ)
  simp only at hPa hPb
  have hcP := continuousOn_of_eucl hP
  have hball : ∀ t ∈ Icc a b, P t ∈ Metric.closedBall x₀ R := fun t ht => by
    by_contra h
    rw [Metric.mem_closedBall, not_le] at h
    obtain ⟨s, hs, hsS⟩ := exists_mem_sphere (r := R) ht.1 (hcP.mono (Icc_subset_Icc le_rfl ht.2)) (hPa ▸ hx) h.le
    have h1 := Proofs.weyl_le_sub (eucl (Space d)) (fun x => Real.exp (ξ * φ x)) hP hL le_rfl hs.1 (hs.2.trans ht.2)
    rw [hPa] at h1
    exact absurd ((hb _ hsS).trans h1) (not_le.2 (hcost.trans_le (min_le_right _ _)))
  refine lt_of_le_of_lt ?_ (hcost.trans_le (min_le_left _ _))
  rw [ENNReal.div_le_iff he ENNReal.ofReal_ne_top, ← hPa, ← hPb]
  refine (weyl_le (eucl (Space d)) _ hP hL).trans ?_
  unfold arcIntegral
  rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (hm _ (hball t ⟨ht.1.le, ht.2⟩)) hξ
  linarith

/-- The value of `F = A · lfpp ξ φ`. -/
theorem lfppEpi_apply (ξ a : ℝ) (φ : C(Space d, ℝ)) (p : Space d × Space d) : lfppEpi ξ a φ p = ENNReal.ofReal a⁻¹ * lfpp ξ φ p := rfl

theorem lfppEpi_le_of_barrier {ξ : ℝ} (hξ : 0 ≤ ξ) {A : ℝ} (hA : 0 < A) {φ ψ : C(Space d, ℝ)} {x₀ x y : Space d} {R m : ℝ} (hx : dist x x₀ ≤ R) (hm : ∀ z ∈ Metric.closedBall x₀ R, ψ z ≤ φ z + m)
    {κ : ℝ≥0∞} (hκ : lfppEpi ξ A φ (x, y) < κ) (hb : ∀ z ∈ Metric.sphere x₀ R, κ ≤ lfppEpi ξ A φ (x, z)) :
    lfppEpi ξ A ψ (x, y) ≤ ENNReal.ofReal (Real.exp (ξ * m)) * lfppEpi ξ A φ (x, y) := by
  have h0 : ENNReal.ofReal A⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hA)).ne'
  have ht : ENNReal.ofReal A⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [lfppEpi_apply] at *
  rw [mul_left_comm]
  gcongr
  refine lfpp_le_of_barrier hξ hx hm (κ := κ / ENNReal.ofReal A⁻¹) ?_ fun z hz => ?_
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ht), mul_comm]; exact hκ
  · rw [ENNReal.div_le_iff h0 ht, mul_comm]; exact hb z hz

/-! ### Epigraph limits -/

/-- the lower bound along a subsequence and moving points -/
theorem le_liminf {F : ℕ → Appendix.EpigraphFun (Space d × Space d)} {D : LSCMetric (Space d)} (hF : Tendsto F atTop (𝓝 D.toEpigraph)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {p : ℕ → Space d × Space d}
    {q : Space d × Space d} (hp : Tendsto p atTop (𝓝 q)) : D q ≤ liminf (fun n => F (φ n) (p n)) atTop :=
  ((LFPP.tendsto_iff (F ∘ φ) D).1 (hF.comp hφ)).1 p q hp

theorem le_of_frequently {F : ℕ → Appendix.EpigraphFun (Space d × Space d)} {D : LSCMetric (Space d)} (hF : Tendsto F atTop (𝓝 D.toEpigraph)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {p : ℕ → Space d × Space d}
    {q : Space d × Space d} (hp : Tendsto p atTop (𝓝 q)) {v : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hv : Tendsto v atTop (𝓝 c)) (h : ∀ᶠ n in atTop, F (φ n) (p n) ≤ v n) : D q ≤ c :=
  (le_liminf hF hφ hp).trans ((liminf_le_liminf h).trans hv.liminf_eq.le)

/-- **The limit keeps the barrier**: from `x` to a point at distance more than `r` one pays for the sphere of radius `r` about `x`. -/
def Barrier (D : LSCMetric (Space d)) : Prop := ∀ (x y : Space d) (r : ℝ), 0 < r → r < dist y x → ∃ z ∈ Metric.sphere x r, D (x, z) ≤ D (x, y)

theorem barrier {ξ : ℝ} {a : ℕ → ℝ} {φ : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (hF : Tendsto (fun n => lfppEpi ξ (a n) (φ n)) atTop (𝓝 D.toEpigraph)) : Barrier D := by
  intro x y r hr hy
  obtain ⟨p, hp, hpD⟩ := ((LFPP.tendsto_iff _ D).1 hF).2 (x, y)
  have h1 : ∀ᶠ n in atTop, dist (p n).1 x < r := (tendsto_iff_dist_tendsto_zero.1 hp.fst_nhds).eventually (gt_mem_nhds hr)
  have h2 : ∀ᶠ n in atTop, r < dist (p n).2 x := (hp.snd_nhds.dist tendsto_const_nhds).eventually (lt_mem_nhds hy)
  have h3 : ∀ n, ∃ z, dist (p n).1 x < r ∧ r < dist (p n).2 x → z ∈ Metric.sphere x r ∧ lfppEpi ξ (a n) (φ n) ((p n).1, z) ≤ lfppEpi ξ (a n) (φ n) (p n) := fun n => by
    by_cases h : dist (p n).1 x < r ∧ r < dist (p n).2 x
    · obtain ⟨z, hz, hle⟩ := exists_sphere_lfpp_le ξ (φ n) h.1.le h.2.le
      exact ⟨z, fun _ => ⟨hz, mul_le_mul' le_rfl hle⟩⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose z hz using h3
  obtain ⟨w, hw, ψ, hψ, hlim⟩ := (isCompact_sphere x r).tendsto_subseq' ((h1.and h2).mono fun n hn => (hz n hn).1).frequently
  refine ⟨w, hw, le_of_frequently hF hψ.tendsto_atTop ((hp.fst_nhds.comp hψ.tendsto_atTop).prodMk_nhds hlim) (hpD.comp hψ.tendsto_atTop) ?_⟩
  exact (hψ.tendsto_atTop.eventually (h1.and h2)).mono fun n hn => (hz _ hn).2

/-- Points close to `x` for `D` are close to `x` in space. -/
theorem Barrier.exists_pos {D : LSCMetric (Space d)} (hB : Barrier D) (x : Space d) {r : ℝ} (hr : 0 < r) : ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ y, D (x, y) < κ → dist y x ≤ r := by
  have hK : IsCompact ((fun z => (x, z)) '' Metric.sphere x r) := (isCompact_sphere x r).image (by fun_prop)
  refine ⟨_, Proofs.iInf_compact_pos D hK ?_, fun y hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ h
    simp only at h
    rw [← h, mem_sphere_iff_norm, sub_self, norm_zero] at hz
    exact hr.ne hz
  · by_contra h
    obtain ⟨z, hz, hle⟩ := hB x y r hr (not_le.1 h)
    exact absurd (hle.trans_lt hy) (not_lt.2 (iInf₂_le (x, z) ⟨z, hz, rfl⟩))

/-- **Convergence in the limiting metric implies spatial convergence, giving the path condition of (M1).** -/
theorem Barrier.continuousOn {D : LSCMetric (Space d)} (hB : Barrier D) {P : ℝ → Space d} {S : Set ℝ} (hP : ContinuousOn (D.toExtMetric.pt ∘ P) S) : ContinuousOn P S := by
  intro t ht
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨κ, hκ, h⟩ := hB.exists_pos (P t) (half_pos hε)
  filter_upwards [(EMetric.tendsto_nhds.1 (hP t ht)) κ hκ] with s hs
  refine (h (P s) ?_).trans_lt (half_lt_self hε)
  rw [edist_comm] at hs; exact hs

/-- **Distances between any two disjoint spatial compact sets are bounded below uniformly for all sufficiently small cutoffs.** -/
theorem uniform_barrier {F : ℕ → Appendix.EpigraphFun (Space d × Space d)} {D : LSCMetric (Space d)} (hF : Tendsto F atTop (𝓝 D.toEpigraph)) {K : Set (Space d × Space d)} (hK : IsCompact K)
    (hne : ∀ p ∈ K, p.1 ≠ p.2) : ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᶠ n in atTop, ∀ p ∈ K, κ ≤ F n p := by
  obtain ⟨κ, hκ, hκm⟩ := exists_between (Proofs.iInf_compact_pos D hK hne)
  refine ⟨κ, hκ, ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h
  choose p hp hlt using h
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := hK.tendsto_subseq hp
  have h1 : D q ≤ κ := le_of_frequently hF (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hlim (v := fun _ => κ) tendsto_const_nhds (Eventually.of_forall fun n => (hlt (ψ n)).le)
  exact absurd (hκm.trans_le (iInf₂_le q hq)) (not_lt.2 h1)

/-- **The local comparison**: if `ψ_n ≤ φ_n + m` near `x₀`, then `D' ≤ e^{ξm} D` for pairs near `x₀` which are close for `D`. -/
theorem local_compare {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {φ ψ : ℕ → C(Space d, ℝ)} {D D' : LSCMetric (Space d)}
    (hF : Tendsto (fun n => lfppEpi ξ (a n) (φ n)) atTop (𝓝 D.toEpigraph)) (hF' : Tendsto (fun n => lfppEpi ξ (a n) (ψ n)) atTop (𝓝 D'.toEpigraph)) {x₀ : Space d} {R m : ℝ} (hR : 0 < R)
    (hm : ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x₀ R, ψ n z ≤ φ n z + m) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y, D (x, y) < κ → D' (x, y) ≤ ENNReal.ofReal (Real.exp (ξ * m)) * D (x, y) := by
  obtain ⟨κ, hκ, hev⟩ := uniform_barrier hF (K := Metric.closedBall x₀ (R / 2) ×ˢ Metric.sphere x₀ R) ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) (by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ (rfl : u = v)
    rw [Metric.mem_closedBall] at hu; rw [Metric.mem_sphere] at hv; linarith)
  refine ⟨κ, hκ, fun x hx y hxy => ?_⟩
  obtain ⟨p, hp, hpD⟩ := ((LFPP.tendsto_iff _ D).1 hF).2 (x, y)
  refine le_of_frequently hF' tendsto_id hp (ENNReal.Tendsto.const_mul hpD (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [hev, hm, hp.fst_nhds.eventually (Metric.isOpen_ball.mem_nhds hx), hpD.eventually (gt_mem_nhds hxy)] with n h1 h2 h3 h4
  have h5 : dist (p n).1 x₀ < R / 2 := h3
  exact lfppEpi_le_of_barrier hξ (ha n) (by linarith) h2 h4 fun z hz => h1 ((p n).1, z) ⟨Metric.mem_closedBall.2 h5.le, hz⟩

end StrongConfluence.Lfp
