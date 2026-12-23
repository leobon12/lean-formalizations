import NonposCharge.Proofs.S02BandNoise

/-!
# The band kernels are a smooth map into `L²`

For `φ ∈ C_c^∞(ℝ^d)`, `0 < a` and `r ∈ ℝ` let `V(u,y) = 1_{(a,b)}(u) u^r φ((x-y)/u)`. The map `x ↦ V` is a smooth map from `ℝ^d` to
`L²(ℝ × ℝ^d)`, and its derivatives are given by the pointwise derivatives. This is the analytic part of Lemma 2.15 (`lem:bandsmooth`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `1_{(a,b)}(u) u^r φ((x-y)/u)`; the scale `u` is the first coordinate. -/
def bandFun (a b r : ℝ) (φ : Space d → ℝ) (x : Space d) (p : ℝ × Space d) : ℝ :=
  (Ioo a b).indicator (fun u => u ^ r * φ (u⁻¹ • (x - p.2))) p.1

/-- `φ ∈ C_c^∞`. -/
structure IsBump (φ : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  supp : HasCompactSupport φ

theorem IsBump.dir {φ : Space d → ℝ} (h : IsBump φ) (e : Space d) : IsBump fun x => fderiv ℝ φ x e :=
  ⟨contDiff_dir h.smooth e, h.supp.fderiv_apply (𝕜 := ℝ) e⟩

theorem IsBump.exists_radius {φ : Space d → ℝ} (h : IsBump φ) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ y, ρ ≤ ‖y‖ → φ y = 0) ∧ ∀ y, ρ ≤ ‖y‖ → fderiv ℝ φ y = 0 := by
  obtain ⟨ρ, hρ⟩ := h.supp.isCompact.isBounded.subset_ball 0
  have hn : ∀ y : Space d, max ρ 1 ≤ ‖y‖ → y ∉ tsupport φ := fun y hy hy' => by
    have := hρ hy'
    rw [Metric.mem_ball, dist_zero_right] at this
    exact absurd ((le_max_left _ _).trans hy) (not_le.2 this)
  exact ⟨max ρ 1, by positivity, fun y hy => image_eq_zero_of_notMem_tsupport (hn y hy),
    fun y hy => fderiv_of_notMem_tsupport (𝕜 := ℝ) (hn y hy)⟩

theorem measurable_bandFun (a b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    Measurable (bandFun a b r φ x) := by
  have h1 : bandFun a b r φ x =
      (Ioo a b ×ˢ univ).indicator fun p : ℝ × Space d => p.1 ^ r * φ (p.1⁻¹ • (x - p.2)) := by
    funext p
    by_cases hp : p.1 ∈ Ioo a b
    · rw [bandFun, indicator_of_mem hp, indicator_of_mem (mk_mem_prod hp (mem_univ p.2))]
    · rw [bandFun, indicator_of_notMem hp, indicator_of_notMem fun h => hp (mem_prod.1 h).1]
  rw [h1]
  refine Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
  exact (measurable_fst.pow_const _).mul
    (h.smooth.continuous.measurable.comp (measurable_fst.inv.smul (measurable_const.sub measurable_snd)))

/-- The box `(a,b) × B(0,S)` which carries all functions below. -/
def box (d : ℕ) (a b S : ℝ) : Set (ℝ × Space d) := Ioo a b ×ˢ Metric.closedBall 0 S

theorem measurableSet_box (a b S : ℝ) : MeasurableSet (box d a b S) :=
  measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet

theorem volume_box_ne_top (a b S : ℝ) : volume (box d a b S) ≠ ⊤ := by
  rw [box, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (isCompact_closedBall _ _).measure_lt_top.ne

theorem exists_rpow_bound {a : ℝ} (ha : 0 < a) (b r : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioo a b, |u ^ r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun u : ℝ => u ^ r) (continuousOn_id.rpow_const fun u hu => Or.inl (ha.trans_le hu.1).ne')
  exact ⟨max M 0, le_max_right _ _, fun u hu => (hM u ⟨hu.1.le, hu.2.le⟩).trans (le_max_left _ _)⟩

theorem radius_le {b u ρ : ℝ} (hu : 0 < u) (hub : u < b) (hρ : 0 < ρ) {x y : Space d} (h : ‖x‖ + ρ * b < ‖y‖) :
    ρ ≤ ‖u⁻¹ • (x - y)‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le), inv_mul_eq_div, le_div_iff₀ hu]
  have h1 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h1
  nlinarith [mul_lt_mul_of_pos_left hub hρ]

theorem memLp_bandFun {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    MemLp (bandFun a b r φ x) 2 volume := by
  obtain ⟨M, hM0, hM⟩ := exists_rpow_bound ha b r
  obtain ⟨A, hA⟩ := h.supp.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨ρ, hρ0, hρ, -⟩ := h.exists_radius
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine (memLp_indicator_const 2 (measurableSet_box a b (‖x‖ + ρ * b)) (M * A)
    (Or.inr (volume_box_ne_top a b (‖x‖ + ρ * b)))).of_le (measurable_bandFun a b r h x).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ∈ Ioo a b
  · by_cases hq : p.2 ∈ Metric.closedBall (0 : Space d) (‖x‖ + ρ * b)
    · rw [indicator_of_mem (show p ∈ box d a b _ from ⟨hp, hq⟩), bandFun, indicator_of_mem hp, norm_mul,
        Real.norm_of_nonneg (mul_nonneg hM0 hA0)]
      exact mul_le_mul (hM _ hp) (hA _) (norm_nonneg _) hM0
    · rw [mem_closedBall_zero_iff, not_le] at hq
      rw [bandFun, indicator_of_mem hp, hρ _ (radius_le (ha.trans hp.1) hp.2 hρ0 hq), mul_zero, norm_zero]
      exact norm_nonneg _
  · rw [bandFun, indicator_of_notMem hp, norm_zero]; exact norm_nonneg _

/-- The element of `L²` given by `bandFun`. -/
def bandLp {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) : WhiteNoiseIndex d :=
  (memLp_bandFun ha b r h x).toLp _

theorem coeFn_bandLp {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    (bandLp ha b r h x : ℝ × Space d → ℝ) =ᵐ[volume] bandFun a b r φ x := MemLp.coeFn_toLp _

/-- Second order Taylor bound. -/
theorem IsBump.exists_taylor {φ : Space d → ℝ} (h : IsBump φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w k : Space d, |φ (w + k) - φ w - fderiv ℝ φ w k| ≤ L * ‖k‖ ^ 2 := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (h.supp.fderiv (𝕜 := ℝ))
    (contDiff_infty_iff_fderiv.1 h.smooth).2 (by simp)
  refine ⟨L, L.2, fun w k => ?_⟩
  have h1 := (convex_closedBall w ‖k‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := φ) (φ := fderiv ℝ φ w)
    (C := L * ‖k‖) (x := w) (y := w + k) (fun z _ => (h.smooth.differentiable (by simp)) z) (fun z hz => ?_) ?_ ?_
  · rw [add_sub_cancel_left, Real.norm_eq_abs] at h1
    exact h1.trans_eq (by ring)
  · refine (hL.norm_sub_le z w).trans (mul_le_mul_of_nonneg_left ?_ L.2)
    simpa [dist_eq_norm] using hz
  · simp
  · simp

/-- The pointwise derivative in direction `e`: the exponent `r` becomes `r - 1` and `φ` becomes `∂_e φ`. -/
theorem hasFDerivAt_bandFun {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (p : ℝ × Space d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => bandFun a b r φ x p) ∧
    ∀ x e, fderiv ℝ (fun x => bandFun a b r φ x p) x e = bandFun a b (r - 1) (fun x => fderiv ℝ φ x e) x p := by
  by_cases hp : p.1 ∈ Ioo a b
  · have hu : 0 < p.1 := ha.trans hp.1
    have h1 : (fun x => bandFun a b r φ x p) = fun x => p.1 ^ r * φ (p.1⁻¹ • (x - p.2)) := by
      funext x; rw [bandFun, indicator_of_mem hp]
    rw [h1]
    refine ⟨contDiff_const.mul (h.smooth.comp ((contDiff_id.sub contDiff_const).const_smul p.1⁻¹)), fun x e => ?_⟩
    have h2 : HasFDerivAt (fun x : Space d => p.1⁻¹ • (x - p.2)) (p.1⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
      ((hasFDerivAt_id x).sub_const p.2).const_smul p.1⁻¹
    have h3 := (((h.smooth.differentiable (by simp)) (p.1⁻¹ • (x - p.2))).hasFDerivAt.comp x h2).const_mul (p.1 ^ r)
    have h4 := h3.fderiv
    simp only [Function.comp_def] at h4
    rw [h4, bandFun, indicator_of_mem hp, Real.rpow_sub_one hu.ne']
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul]
    ring
  · have h1 : ∀ (r : ℝ) (φ : Space d → ℝ) (x : Space d), bandFun a b r φ x p = 0 := fun r φ x => by
      rw [bandFun, indicator_of_notMem hp]
    simp only [h1]
    exact ⟨contDiff_const, fun x e => by simp⟩

/-- The remainder is of second order in `L²`. -/
theorem exists_remainder {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    ∃ C : ℝ, ∀ e : Space d, ‖e‖ ≤ 1 →
      ‖bandLp ha b r h (x + e) - bandLp ha b r h x - bandLp ha b (r - 1) (h.dir e) x‖ ≤ C * ‖e‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_rpow_bound ha b r
  obtain ⟨L, hL0, hL⟩ := h.exists_taylor
  obtain ⟨ρ, hρ0, hρ, hρ'⟩ := h.exists_radius
  set S := ‖x‖ + 1 + ρ * b
  set I : WhiteNoiseIndex d := indicatorConstLp 2 (measurableSet_box a b S) (volume_box_ne_top a b S) (1 : ℝ)
  refine ⟨M * (L * a⁻¹ ^ 2) * ‖I‖, fun e he => ?_⟩
  have hc : 0 ≤ M * (L * a⁻¹ ^ 2) * ‖e‖ ^ 2 := by positivity
  have hle : ‖bandLp ha b r h (x + e) - bandLp ha b r h x - bandLp ha b (r - 1) (h.dir e) x‖ ≤
      ‖(M * (L * a⁻¹ ^ 2) * ‖e‖ ^ 2) • I‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (bandLp ha b r h (x + e) - bandLp ha b r h x) (bandLp ha b (r - 1) (h.dir e) x),
      Lp.coeFn_sub (bandLp ha b r h (x + e)) (bandLp ha b r h x), coeFn_bandLp ha b r h (x + e), coeFn_bandLp ha b r h x,
      coeFn_bandLp ha b (r - 1) (h.dir e) x, Lp.coeFn_smul (M * (L * a⁻¹ ^ 2) * ‖e‖ ^ 2) I,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_box (d := d) a b S) (hμs := volume_box_ne_top a b S) (c := (1 : ℝ))]
      with p h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6, Pi.smul_apply, h7, smul_eq_mul]
    by_cases hp : p.1 ∈ Ioo a b
    · have hu : 0 < p.1 := ha.trans hp.1
      simp only [bandFun, indicator_of_mem hp]
      by_cases hq : p.2 ∈ Metric.closedBall (0 : Space d) S
      · rw [indicator_of_mem (show p ∈ box d a b S from ⟨hp, hq⟩), mul_one, Real.norm_of_nonneg hc]
        have h8 := hL (p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e)
        have h9 : p.1⁻¹ • (x + e - p.2) = p.1⁻¹ • (x - p.2) + p.1⁻¹ • e := by rw [← smul_add]; congr 1; abel
        have h10 : p.1 ^ r * φ (p.1⁻¹ • (x + e - p.2)) - p.1 ^ r * φ (p.1⁻¹ • (x - p.2)) -
            p.1 ^ (r - 1) * fderiv ℝ φ (p.1⁻¹ • (x - p.2)) e = p.1 ^ r * (φ (p.1⁻¹ • (x - p.2) + p.1⁻¹ • e) -
              φ (p.1⁻¹ • (x - p.2)) - fderiv ℝ φ (p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e)) := by
          rw [h9, Real.rpow_sub_one hu.ne', map_smul, smul_eq_mul]; ring
        rw [h10, norm_mul, mul_assoc M]
        refine mul_le_mul (hM _ hp) (h8.trans ?_) (norm_nonneg _) hM0
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hL0
        rw [← mul_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le)]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (inv_anti₀ ha hp.1.le) (norm_nonneg _)) 2
      · rw [mem_closedBall_zero_iff, not_le] at hq
        have hq1 : ‖x + e‖ + ρ * b < ‖p.2‖ := by
          have := norm_add_le x e; simp only [S] at hq; linarith
        have hq2 : ‖x‖ + ρ * b < ‖p.2‖ := by simp only [S] at hq; linarith
        rw [hρ _ (radius_le hu hp.2 hρ0 hq1), hρ _ (radius_le hu hp.2 hρ0 hq2), hρ' _ (radius_le hu hp.2 hρ0 hq2)]
        simp only [mul_zero, sub_zero, zero_apply, norm_zero]
        exact norm_nonneg _
    · simp only [bandFun, indicator_of_notMem hp, sub_zero, norm_zero]
      exact norm_nonneg _
  refine hle.trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg hc]; ring

/-- The derivative of `x ↦ bandLp x` as a linear map. -/
def bandLpDeriv {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    Space d →L[ℝ] WhiteNoiseIndex d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => bandLp ha b (r - 1) (h.dir e) x
      map_add' := fun e e' => by
        refine Lp.ext ?_
        filter_upwards [coeFn_bandLp ha b (r - 1) (h.dir (e + e')) x, coeFn_bandLp ha b (r - 1) (h.dir e) x,
          coeFn_bandLp ha b (r - 1) (h.dir e') x,
          Lp.coeFn_add (bandLp ha b (r - 1) (h.dir e) x) (bandLp ha b (r - 1) (h.dir e') x)] with p h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp only [bandFun, map_add, mul_add, indicator_add]
      map_smul' := fun c e => by
        refine Lp.ext ?_
        filter_upwards [coeFn_bandLp ha b (r - 1) (h.dir (c • e)) x, coeFn_bandLp ha b (r - 1) (h.dir e) x,
          Lp.coeFn_smul c (bandLp ha b (r - 1) (h.dir e) x)] with p h1 h2 h3
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, smul_eq_mul]
        by_cases hp : p.1 ∈ Ioo a b
        · simp only [bandFun, indicator_of_mem hp, map_smul, smul_eq_mul]; ring
        · simp only [bandFun, indicator_of_notMem hp, mul_zero] }

theorem hasFDerivAt_bandLp {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (x : Space d) :
    HasFDerivAt (bandLp ha b r h) (bandLpDeriv ha b r h x) x := by
  obtain ⟨C, hC⟩ := exists_remainder ha b r h x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun e : Space d => bandLp ha b r h (x + e) - bandLp ha b r h x - bandLpDeriv ha b r h x e)
      =O[𝓝 0] fun e => ‖e‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space d) one_pos] with e he
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC e (by simpa using he)
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

theorem fderiv_bandLp {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) (e : Space d) :
    (fun x => fderiv ℝ (bandLp ha b r h) x e) = bandLp ha b (r - 1) (h.dir e) := by
  funext x; rw [(hasFDerivAt_bandLp ha b r h x).fderiv]; rfl

/-- `x ↦ bandLp x` is smooth. -/
theorem contDiff_bandLp {a : ℝ} (ha : 0 < a) (b r : ℝ) {φ : Space d → ℝ} (h : IsBump φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandLp ha b r h) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing r φ with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_bandLp ha b r h x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (hasFDerivAt_bandLp ha b r h x).differentiableAt,
      fun h => absurd h (WithTop.natCast_ne_top n), fun e => ?_⟩
    rw [fderiv_bandLp]
    exact ih (r - 1) (h.dir e)

/-- The derivatives of `x ↦ bandLp x` are given by the pointwise derivatives. -/
theorem iteratedFDeriv_bandLp {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) : ∀ (r : ℝ) {φ : Space d → ℝ} (h : IsBump φ)
    (x : Space d) (m : Fin n → Space d),
    ((iteratedFDeriv ℝ n (bandLp ha b r h) x m : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume]
      fun p => iteratedFDeriv ℝ n (fun x' => bandFun a b r φ x' p) x m := by
  induction n with
  | zero => intro r φ h x m; simp only [iteratedFDeriv_zero_apply]; exact coeFn_bandLp ha b r h x
  | succ n ih =>
    intro r φ h x m
    rw [iteratedFDeriv_succ_dir (contDiff_bandLp ha b r h), fderiv_bandLp]
    refine (ih (r - 1) (h.dir (m (Fin.last n))) x (Fin.init m)).trans (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [iteratedFDeriv_succ_dir (hasFDerivAt_bandFun ha b r h p).1]
    congr 2
    funext y
    exact ((hasFDerivAt_bandFun ha b r h p).2 y _).symm

end NonposCharge.Proofs
