import ParameterizedWalk.Brownian.PCAFUniqueness

/-!
# Weak convergence of the Green-weighted mollified densities

Blueprint W5, Proposition 9.9.B, proof of (9.5). For `W ⊆ D` open and `x ∈ W`, the finite measures `μ^{ε_k} dm_W` converge weakly to
`G_W(x, ·) μ` on `W`. Vague convergence comes from `tendsto_integral_measureDensity_mul`, and convergence of the masses from the
Revuz identity, so no regularity of `∂W` is needed.

* `DecayCondition.setup`: the passage from the frozen decay condition to (9.1);
* `tendsto_lintegral_density_occupationMeasure`: convergence of the masses;
* `integral_occupationMeasure_eq_domainGreen`: `∫ ψ dm_W = ∫_W G_W(x,y) ψ(y) dy`;
* `tendsto_integral_mul_density_occupationMeasure`: `∫ ψ μ^{ε_k} dm_W → ∫_W G_W(x,y) ψ(y) μ(dy)`, `ψ` bounded continuous.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The data of the construction, from the frozen decay condition. -/
theorem DecayCondition.setup {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ} (hd : 1 ≤ d)
    (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) :
    IsFiniteMeasure μ ∧ ∃ R A : ℝ, 0 < A ∧ D ⊆ ball 0 R ∧ μ (closedBall 0 R)ᶜ = 0 ∧ GlobalDecay μ A ((d : ℝ) - δ) := by
  obtain ⟨A, hA, hglobal⟩ := h.globalDecay hd hDb hμ
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  refine ⟨⟨?_⟩, R, A, hA, hR, measure_mono_null (compl_subset_compl.2 (hR.trans ball_subset_closedBall)) hμ, hglobal⟩
  calc μ univ ≤ μ (D ∪ Dᶜ) := measure_mono (by simp)
    _ ≤ μ D + μ Dᶜ := measure_union_le _ _
    _ < ⊤ := by
      rw [hμ, add_zero]
      exact measure_lt_top_of_isBounded h hDb

section Green

variable {D W : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ} {x : Euc d}

/-- `∫ ψ dm_W = ∫_W G_W(x,y) ψ(y) dy`, for every `ψ`. -/
theorem integral_occupationMeasure_eq_domainGreen (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hx : x ∈ W) (ψ : Euc d → ℝ) :
    ∫ y, ψ y ∂occupationMeasure W x = ∫ y in W, domainGreen W x y * ψ y := by
  have := nontrivial_euc (d := d) (by omega)
  rw [occupationMeasure_eq_withDensity hd hW hb hx, integral_withDensity_eq_integral_toReal_smul
    (measurable_domainGreen hW x).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with y hyx hy
  rw [ENNReal.toReal_ofReal (domainGreen_nonneg hd hW hb hx hy hyx), smul_eq_mul]

variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
  (h : DecayCondition D μ δ C) (hW : IsOpen W) (hWD : W ⊆ D) (hx : x ∈ W)
include hd hD hDb hμ h hW hWD hx

/-- **Convergence of the masses**: `E_x[A^k_{τ_W}] → ∫_W G_W(x,y) μ(dy)`. -/
theorem tendsto_lintegral_density_occupationMeasure :
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (measureDensity μ (dyadicScale k) y) ∂occupationMeasure W x) atTop
      (𝓝 (greenPotential W μ x)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, R, A, hA, hR, hρ, hglobal⟩ := h.setup hd1 hDb hμ
  have hb : Bornology.IsBounded W := hDb.subset hWD
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le_of_subset hd hW hb hWD h
  obtain ⟨b, hb0, hclose⟩ := exists_lintegral_measurePCAF_close hd hρ hA.le h.1 h.2.1 hglobal hD hR
  have hEq : ∫⁻ ω, (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ≥0∞)
      ∂euclideanWienerLaw d = greenPotential W μ x :=
    le_antisymm (lintegral_measurePCAF_exit_le hd hρ hA.le h.1 h.2.1 hglobal hD hR hW hWD hx)
      (lintegral_measurePCAF_exit_ge hd hρ hA.le h.1 h.2.1 hglobal hD hR hW hWD hx)
  have hIfin : greenPotential W μ x ≠ ⊤ := ne_top_of_le_ne_top hK (hv x hx)
  rw [ENNReal.tendsto_nhds hIfin]
  intro ε hε
  have hev := hb0.eventually_lt_const (pos_iff_ne_zero.2 hε.ne')
  filter_upwards [hev] with k hk
  have hc := hclose x (hWD hx) (fun ω => (pathExitTime W (startAt x ω)).toNNReal) k
  rw [lintegral_pcafApprox_exit hd1 (dyadicScale_ne_zero k) hW hb hWD x, hEq] at hc
  constructor
  · exact tsub_le_iff_right.2 (hc.2.trans (add_le_add le_rfl hk.le))
  · exact hc.1.trans (add_le_add le_rfl hk.le)

omit hD in
/-- `G_W(x, ·)` is `μ`-integrable on `W`. -/
theorem integrable_domainGreen_restrict : Integrable (domainGreen W x) (μ.restrict W) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, R, A, hA, hR, hρ, hglobal⟩ := h.setup hd1 hDb hμ
  have hb : Bornology.IsBounded W := hDb.subset hWD
  obtain ⟨K, hK, hv⟩ := exists_greenPotential_le_of_subset hd hW hb hWD h
  have hs0 : 0 < (d : ℝ) - δ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith [h.2.1]
  have hne : ∀ᵐ y ∂μ.restrict W, y ≠ x :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hglobal.measure_singleton hs0 x))
  have hnn : 0 ≤ᵐ[μ.restrict W] domainGreen W x := by
    filter_upwards [hne, ae_restrict_mem hW.measurableSet] with y hy hyW
    exact domainGreen_nonneg hd hW hb hx hyW hy
  refine ⟨(measurable_domainGreen hW x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  exact (hv x hx).trans_lt hK.lt_top

omit hD hμ h in
/-- `G_W(x, ·)` is Lebesgue-integrable on `W`. -/
theorem integrable_domainGreen_volume : Integrable (domainGreen W x) (volume.restrict W) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hb : Bornology.IsBounded W := hDb.subset hWD
  have hnn : 0 ≤ᵐ[volume.restrict W] domainGreen W x := by
    filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with y hy hyW
    exact domainGreen_nonneg hd hW hb hx hyW hy
  refine ⟨(measurable_domainGreen hW x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have h1 : ∫⁻ y in W, ENNReal.ofReal (domainGreen W x y) = occupationMeasure W x univ := by
    rw [occupationMeasure_eq_withDensity hd hW hb hx, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [h1, occupationMeasure_univ hW]
  exact (lintegral_pathExitTime_ne_top hd1 hb x).lt_top

omit hD in
/-- **Lower semicontinuity**, for bounded continuous `ψ ≥ 0`. -/
theorem eventually_lt_integral_mul_density {ψ : Euc d → ℝ} (hψ : Continuous ψ) {M : ℝ} (hψ0 : ∀ y, 0 ≤ ψ y)
    (hψM : ∀ y, ψ y ≤ M) {a : ℝ} (ha : a < ∫ y in W, domainGreen W x y * ψ y ∂μ) :
    ∀ᶠ k in atTop, a < ∫ y, ψ y * measureDensity μ (dyadicScale k) y ∂occupationMeasure W x := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  obtain ⟨hfin, R, A, hA, hR, hρ, hglobal⟩ := h.setup hd1 hDb hμ
  have hb : Bornology.IsBounded W := hDb.subset hWD
  have hs0 : 0 < (d : ℝ) - δ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith [h.2.1]
  set O : Set (Euc d) := W \ {x} with hO
  have hOo : IsOpen O := hW.sdiff isClosed_singleton
  have hOb : Bornology.IsBounded O := hb.subset sdiff_subset
  have hne : (Oᶜ).Nonempty := ⟨x, fun h => h.2 rfl⟩
  have hgi := integrable_domainGreen_restrict hd hDb hμ h hW hWD hx
  have hψabs : ∀ y, |ψ y| ≤ M := fun y => by rw [abs_of_nonneg (hψ0 y)]; exact hψM y
  have hzero : ∀ n y, y ∉ W → exhaustionCutoff O n y = 0 := fun n y hy =>
    exhaustionCutoff_eq_zero_of_notMem n fun h => hy h.1
  -- step 1: the cutoffs
  have hstep1 : Tendsto (fun n => ∫ y, domainGreen W x y * exhaustionCutoff O n y * ψ y ∂μ) atTop
      (𝓝 (∫ y in W, domainGreen W x y * ψ y ∂μ)) := by
    have hset : ∀ n, ∫ y, domainGreen W x y * exhaustionCutoff O n y * ψ y ∂μ =
        ∫ y in W, domainGreen W x y * exhaustionCutoff O n y * ψ y ∂μ := fun n =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hzero n y hy]).symm
    simp only [hset]
    have hne' : ∀ᵐ y ∂μ.restrict W, y ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hglobal.measure_singleton hs0 x))
    refine tendsto_integral_of_dominated_convergence (fun y => |domainGreen W x y| * M) ?_
      (hgi.norm.mul_const M) ?_ ?_
    · exact fun n => (((measurable_domainGreen hW x).mul (continuous_exhaustionCutoff O n).measurable).mul
        hψ.measurable).aestronglyMeasurable
    · refine fun n => Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (exhaustionCutoff_nonneg O n y)]
      refine mul_le_mul ?_ (hψabs y) (abs_nonneg _) (abs_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) (exhaustionCutoff_le_one O n y)
    · filter_upwards [hne', ae_restrict_mem hW.measurableSet] with y hy hyW
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_exhaustionCutoff hOo hne (show y ∈ O from ⟨hyW, hy⟩)] with n hn
      rw [hn, mul_one]
  obtain ⟨n, hna, hn0⟩ := ((hstep1.eventually_const_lt ha).and (eventually_gt_atTop 0)).exists
  obtain ⟨hgc, hgcs, hgnn, -⟩ := domainGreen_mul_cutoff hd hW hb hx (continuous_exhaustionCutoff O n)
    (hasCompactSupport_exhaustionCutoff hOb hn0) (tsupport_exhaustionCutoff_subset_self hn0)
    (exhaustionCutoff_nonneg O n) (exhaustionCutoff_le_one O n)
  have hφc : Continuous fun y => domainGreen W x y * exhaustionCutoff O n y * ψ y := hgc.mul hψ
  have hφcs : HasCompactSupport fun y => domainGreen W x y * exhaustionCutoff O n y * ψ y := hgcs.mul_right
  have hlim := (tendsto_integral_measureDensity_mul (μ := μ) hd1 hφc hφcs).comp tendsto_dyadicScale
  filter_upwards [hlim.eventually_const_lt hna] with k hk
  refine hk.trans_le ?_
  simp only [Function.comp]
  have hdens := continuous_measureDensity (μ := μ) hd1 (dyadicScale_ne_zero k)
  obtain ⟨Cd, hCd⟩ : ∃ Cd, ∀ y, |measureDensity μ (dyadicScale k) y| ≤ Cd :=
    ⟨regularizedLaplacian d (dyadicScale k) 0 * μ.real univ, fun y => by
      rw [abs_of_nonneg (measureDensity_nonneg hd1 (dyadicScale_ne_zero k) y)]
      exact measureDensity_le hd1 (dyadicScale_ne_zero k) y⟩
  rw [integral_occupationMeasure_eq_domainGreen hd hW hb hx]
  have hset : ∫ y, domainGreen W x y * exhaustionCutoff O n y * ψ y * measureDensity μ (dyadicScale k) y =
      ∫ y in W, domainGreen W x y * exhaustionCutoff O n y * ψ y * measureDensity μ (dyadicScale k) y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hzero n y hy]).symm
  rw [hset]
  have hgv := integrable_domainGreen_volume hd hDb hW hWD hx
  have hbd : ∀ y, ‖ψ y * measureDensity μ (dyadicScale k) y‖ ≤ M * Cd := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hψabs y) (hCd y) (abs_nonneg _) ((abs_nonneg _).trans (hψabs y))
  have hi₂ : Integrable (fun y => domainGreen W x y * (ψ y * measureDensity μ (dyadicScale k) y))
      (volume.restrict W) := by
    have := hgv.bdd_mul (c := M * Cd) (f := fun y => ψ y * measureDensity μ (dyadicScale k) y)
      (hψ.mul hdens).aestronglyMeasurable (Eventually.of_forall hbd)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    ring
  have hi₁ : Integrable (fun y => domainGreen W x y * exhaustionCutoff O n y * ψ y *
      measureDensity μ (dyadicScale k) y) (volume.restrict W) :=
    ((hφc.mul hdens).integrable_of_hasCompactSupport hφcs.mul_right).restrict
  refine integral_mono_ae hi₁ hi₂ ?_
  filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with y hy hyW
  have hG := domainGreen_nonneg hd hW hb hx hyW hy
  have hP : 0 ≤ ψ y * measureDensity μ (dyadicScale k) y :=
    mul_nonneg (hψ0 y) (measureDensity_nonneg hd1 (dyadicScale_ne_zero k) y)
  have hχ := exhaustionCutoff_le_one O n y
  calc domainGreen W x y * exhaustionCutoff O n y * ψ y * measureDensity μ (dyadicScale k) y
      = exhaustionCutoff O n y * (domainGreen W x y * (ψ y * measureDensity μ (dyadicScale k) y)) := by ring
    _ ≤ 1 * (domainGreen W x y * (ψ y * measureDensity μ (dyadicScale k) y)) :=
        mul_le_mul_of_nonneg_right hχ (mul_nonneg hG hP)
    _ = _ := one_mul _

/-- **Weak convergence**: `∫ ψ μ^{ε_k} dm_W → ∫_W G_W(x,y) ψ(y) μ(dy)`, for `ψ` bounded and continuous (Paper Proposition 9.9.B,
proof of (9.5)). -/
theorem tendsto_integral_mul_density_occupationMeasure {ψ : Euc d → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hψM : ∀ y, |ψ y| ≤ M) :
    Tendsto (fun k => ∫ y, ψ y * measureDensity μ (dyadicScale k) y ∂occupationMeasure W x) atTop
      (𝓝 (∫ y in W, domainGreen W x y * ψ y ∂μ)) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  obtain ⟨hfin, R, A, hA, hR, hρ, hglobal⟩ := h.setup hd1 hDb hμ
  have hb : Bornology.IsBounded W := hDb.subset hWD
  have hmfin : IsFiniteMeasure (occupationMeasure W x) := isFiniteMeasure_occupationMeasure hd1 hW hb x
  have hgi := integrable_domainGreen_restrict hd hDb hμ h hW hWD hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψM 0)
  set m := occupationMeasure W x with hm
  have hdens : ∀ k, Continuous (measureDensity μ (dyadicScale k)) := fun k =>
    continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hdi : ∀ k, Integrable (measureDensity μ (dyadicScale k)) m := fun k =>
    Integrable.of_bound (C := regularizedLaplacian d (dyadicScale k) 0 * μ.real univ)
      (hdens k).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (measureDensity_nonneg hd1 (dyadicScale_ne_zero k) y)]
        exact measureDensity_le hd1 (dyadicScale_ne_zero k) y)
  have hψdi : ∀ k, Integrable (fun y => ψ y * measureDensity μ (dyadicScale k) y) m := fun k => by
    refine (hdi k).bdd_mul (c := M) hψ.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hψM y
  have hψgi : Integrable (fun y => domainGreen W x y * ψ y) (μ.restrict W) := by
    have := hgi.bdd_mul (c := M) (f := ψ) hψ.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hψM y)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    ring
  -- the masses
  set mass : ℝ := ∫ y in W, domainGreen W x y ∂μ with hmass
  have hmasslim : Tendsto (fun k => ∫ y, measureDensity μ (dyadicScale k) y ∂m) atTop (𝓝 mass) := by
    have hL := tendsto_lintegral_density_occupationMeasure hd hD hDb hμ h hW hWD hx
    have hIfin : greenPotential W μ x ≠ ⊤ := by
      obtain ⟨K, hK, hv⟩ := exists_greenPotential_le_of_subset hd hW hb hWD h
      exact ne_top_of_le_ne_top hK (hv x hx)
    have hs0 : 0 < (d : ℝ) - δ := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith [h.2.1]
    have hne' : ∀ᵐ y ∂μ.restrict W, y ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hglobal.measure_singleton hs0 x))
    have hmv : mass = (greenPotential W μ x).toReal := by
      rw [greenPotential, hmass]
      refine integral_eq_lintegral_of_nonneg_ae ?_ hgi.aestronglyMeasurable
      filter_upwards [hne', ae_restrict_mem hW.measurableSet] with y hy hyW
      exact domainGreen_nonneg hd hW hb hx hyW hy
    rw [hmv]
    refine ((ENNReal.tendsto_toReal hIfin).comp hL).congr fun k => ?_
    simp only [Function.comp]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (measureDensity_nonneg hd1 (dyadicScale_ne_zero k)))
      (hdens k).aestronglyMeasurable).symm
  set r : ℝ := ∫ y in W, domainGreen W x y * ψ y ∂μ with hr
  have hsplit : ∀ (c : ℝ) (e : ℝ) (k : ℕ), ∫ y, (c + e * ψ y) * measureDensity μ (dyadicScale k) y ∂m =
      c * (∫ y, measureDensity μ (dyadicScale k) y ∂m) + e * ∫ y, ψ y * measureDensity μ (dyadicScale k) y ∂m := by
    intro c e k
    have e1 : ∀ y, (c + e * ψ y) * measureDensity μ (dyadicScale k) y =
        c * measureDensity μ (dyadicScale k) y + e * (ψ y * measureDensity μ (dyadicScale k) y) := fun y => by ring
    simp only [e1]
    rw [integral_add ((hdi k).const_mul c) ((hψdi k).const_mul e), integral_const_mul, integral_const_mul]
  have hsplit' : ∀ (c e : ℝ), ∫ y in W, domainGreen W x y * (c + e * ψ y) ∂μ = c * mass + e * r := by
    intro c e
    have e1 : ∀ y, domainGreen W x y * (c + e * ψ y) =
        c * domainGreen W x y + e * (domainGreen W x y * ψ y) := fun y => by ring
    simp only [e1]
    rw [integral_add (hgi.const_mul c) (hψgi.const_mul e), integral_const_mul, integral_const_mul]
  have hplus : Continuous fun y => M + 1 * ψ y := continuous_const.add (continuous_const.mul hψ)
  have hminus : Continuous fun y => M + -1 * ψ y := continuous_const.add (continuous_const.mul hψ)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set ε : ℝ := (r - a) / 2 with hε
    have hε0 : 0 < ε := by simp only [hε]; linarith
    have hlt : M * mass + 1 * r - ε < ∫ y in W, domainGreen W x y * (M + 1 * ψ y) ∂μ := by
      rw [hsplit']
      linarith
    have h1 := eventually_lt_integral_mul_density hd hDb hμ h hW hWD hx hplus (M := 2 * M)
      (fun y => by have := abs_le.mp (hψM y); linarith) (fun y => by have := abs_le.mp (hψM y); linarith) hlt
    have h2 := (hmasslim.const_mul M).eventually_lt_const (show M * mass < M * mass + ε by linarith)
    filter_upwards [h1, h2] with k hk1 hk2
    rw [hsplit] at hk1
    simp only [hε] at hk1 hk2 ⊢
    linarith
  · set ε : ℝ := (a - r) / 2 with hε
    have hε0 : 0 < ε := by simp only [hε]; linarith
    have hlt : M * mass + -1 * r - ε < ∫ y in W, domainGreen W x y * (M + -1 * ψ y) ∂μ := by
      rw [hsplit']
      linarith
    have h1 := eventually_lt_integral_mul_density hd hDb hμ h hW hWD hx hminus (M := 2 * M)
      (fun y => by have := abs_le.mp (hψM y); linarith) (fun y => by have := abs_le.mp (hψM y); linarith) hlt
    have h2 := (hmasslim.const_mul M).eventually_lt_const (show M * mass < M * mass + ε by linarith)
    filter_upwards [h1, h2] with k hk1 hk2
    rw [hsplit] at hk1
    simp only [hε] at hk1 hk2 ⊢
    linarith

end Green

end ParameterizedWalk
