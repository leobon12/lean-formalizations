import ParameterizedWalk.Brownian.MeasurePotential

/-!
# The PCAF of a measure with the decay condition: construction by mollifier limits

Blueprint W5, Proposition 9.9.B. For `D` open and bounded, and `μ` finite, carried by a bounded set, with (9.1):

* `pcafApprox μ ε D f t = ∫_0^{t ∧ τ_D(f)} μ^ε(f(s)) ds`, a functional of the absolute path, with its deterministic properties;
* `exists_lintegral_sq_pcafApprox_sub_le`: the estimate **(9.5a)**,
  `E_x[sup_t |A^ε_t - A^{ε'}_t|²] ≤ c L²`, for `‖∇w^ε - ∇w^{ε'}‖_∞ ≤ L` (Dynkin's formula and `L²` Doob);
* `measurePCAF μ D f t = limsup_k A^{2^{-k}}_t(f)`: the limit functional (`measurable_measurePCAF`, `measurePCAF_adapted`);
* `ae_uniform_limit_pcafApprox`: for every `x ∈ D`, `P_x`-a.s. the limit is uniform in `t`;
* `measurePCAF_pathwise`: the path properties of the frozen `IsRevuzPCAF` (continuity, monotonicity, frozen after `τ_D`,
  additivity before `τ_D`).
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The approximating functional -/

/-- `A^ε_t(f) = ∫_0^{t ∧ τ_D(f)} μ^ε(f(s)) ds`. -/
noncomputable def pcafApprox (μ : Measure (Euc d)) (ε : ℝ) (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : ℝ :=
  timeIntegral (fun u => measureDensity μ ε (f u)) (stopTimeAt (pathExitTime D) t f)

section Deterministic

variable {μ : Measure (Euc d)} {ε : ℝ} {D : Set (Euc d)} {f : BrownianPath d}

lemma continuous_density_comp (hd : 1 ≤ d) [IsFiniteMeasure μ] (hε : ε ≠ 0) (f : BrownianPath d) :
    Continuous fun u => measureDensity μ ε (f u) :=
  (continuous_measureDensity hd hε).comp f.continuous

lemma pcafApprox_zero (t₀ : ℝ≥0) (ht₀ : t₀ = 0) : pcafApprox μ ε D f t₀ = 0 := by
  subst ht₀
  have : stopTimeAt (pathExitTime D) 0 f = 0 := by
    rw [← ENNReal.coe_inj, coe_stopTimeAt]
    simp
  rw [pcafApprox, this, timeIntegral_zero]

lemma monotone_pcafApprox (hd : 1 ≤ d) [IsFiniteMeasure μ] (hε : ε ≠ 0) (f : BrownianPath d) :
    Monotone (pcafApprox μ ε D f) := fun _ _ hst =>
  timeIntegral_mono_time (continuous_density_comp hd hε f) (fun _ => measureDensity_nonneg hd hε _)
    (stopTimeAt_mono _ hst f)

lemma pcafApprox_nonneg (hd : 1 ≤ d) (hε : ε ≠ 0) (f : BrownianPath d) (t : ℝ≥0) :
    0 ≤ pcafApprox μ ε D f t :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => measureDensity_nonneg hd hε _

lemma continuous_pcafApprox (hd : 1 ≤ d) [IsFiniteMeasure μ] (hε : ε ≠ 0) (f : BrownianPath d) :
    Continuous (pcafApprox μ ε D f) :=
  (continuous_timeIntegral (continuous_density_comp hd hε f)).comp (continuous_stopTimeAt _ f)

/-- For `t ≥ τ_D(f)`, the functional has stopped. -/
lemma pcafApprox_of_le {t : ℝ≥0} (ht : pathExitTime D f ≤ t) :
    pcafApprox μ ε D f t =
      timeIntegral (fun u => measureDensity μ ε (f u)) (pathExitTime D f).toNNReal := by
  rw [pcafApprox]
  congr 1
  rw [stopTimeAt, min_eq_left ht]

/-- Additivity of `A^ε` before `τ_D`. -/
lemma pcafApprox_add (hd : 1 ≤ d) [IsFiniteMeasure μ] (hε : ε ≠ 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < pathExitTime D f) (t : ℝ≥0) :
    pcafApprox μ ε D f (s + t) = pcafApprox μ ε D f s + pcafApprox μ ε D (shiftPath s f) t := by
  have h1 : stopTimeAt (pathExitTime D) s f = s := by
    rw [← ENNReal.coe_inj, coe_stopTimeAt, min_eq_right hs.le]
  have h2 : stopTimeAt (pathExitTime D) (s + t) f = s + stopTimeAt (pathExitTime D) t (shiftPath s f) := by
    rw [← ENNReal.coe_inj, coe_stopTimeAt, ENNReal.coe_add, ENNReal.coe_add, coe_stopTimeAt,
      ← add_pathExitTime_shiftPath hs, min_add_add_left]
  rw [pcafApprox, h2, pcafApprox, h1, pcafApprox,
    timeIntegral_path_add (continuous_measureDensity hd hε) f]

/-- `A^ε_t` only depends on the path up to time `t`. -/
lemma pcafApprox_adapted (ε : ℝ) (D : Set (Euc d)) (μ : Measure (Euc d)) (t : ℝ≥0) (f g : BrownianPath d)
    (hfg : ∀ s ≤ t, f s = g s) : pcafApprox μ ε D f t = pcafApprox μ ε D g t := by
  have hmin : stopTimeAt (pathExitTime D) t f = stopTimeAt (pathExitTime D) t g := by
    rw [← ENNReal.coe_inj, coe_stopTimeAt, coe_stopTimeAt, min_comm, min_comm _ (t : ℝ≥0∞),
      ← coe_lebesguePCAF, ← coe_lebesguePCAF, lebesguePCAF_adapted D t f g hfg]
  rw [pcafApprox, pcafApprox, hmin]
  refine timeIntegral_path_congr fun s hs => hfg s (hs.trans (stopTimeAt_le _ _ _))

lemma measurable_pcafApprox (hd : 1 ≤ d) [IsFiniteMeasure μ] (hε : ε ≠ 0) (hD : IsOpen D) (t : ℝ≥0) :
    Measurable fun f : BrownianPath d => pcafApprox μ ε D f t := by
  exact measurable_comp_toNNReal_aux (τ := fun f : BrownianPath d => min (pathExitTime D f) t)
    (X := fun u f => timeIntegral (fun v => measureDensity μ ε (f v)) u)
    (fun f => continuous_timeIntegral (continuous_density_comp hd hε f))
    (fun u => measurable_timeIntegral_path (continuous_measureDensity hd hε) u)
    ((measurable_pathExitTime hD).min measurable_const)

end Deterministic

/-! ### The estimate (9.5a) -/

section Cauchy

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ r L ε ε' : ℝ} {D : Set (Euc d)} {x : Euc d}

/-- `|f(a) - f(b)| ≤ L ‖a - b‖` from a uniform bound of the gradient. -/
lemma abs_sub_le_of_norm_gradient_le {φ : Euc d → ℝ} (hφ : Differentiable ℝ φ) (hL : ∀ y, ‖gradient φ y‖ ≤ L)
    (a b : Euc d) : |φ a - φ b| ≤ L * ‖a - b‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := φ) (C := L)
    (fun y _ => hφ y) (fun y _ => ?_) (mem_univ b) (mem_univ a)
  · simpa [Real.norm_eq_abs] using h
  · have h1 := hL y
    rw [(hφ y).hasFDerivAt.hasGradientAt.gradient] at h1
    simpa using h1

/-- **(9.5a)**: the running square of `A^ε - A^{ε'}` up to `τ_D` is dominated by a variable with mean `≤ c L²`, for `x ∈ D`,
`D ⊆ B_r(0)` open, `L` bounding `∇w^ε - ∇w^{ε'}`. -/
theorem exists_lintegral_sq_pcafApprox_sub_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hε : ε ≠ 0)
    (hε' : ε' ≠ 0) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) (hx : x ∈ D) (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖measureGradient μ ε y - measureGradient μ ε' y‖ ≤ L) :
    ∃ Z : BrownianPath d → ℝ≥0∞, Measurable Z ∧
      ∫⁻ ω, Z ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal ((8 / d + 8) * r ^ 2 * L ^ 2) ∧
      ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0,
        ENNReal.ofReal ((pcafApprox μ ε D (startAt x ω) t - pcafApprox μ ε' D (startAt x ω) t) ^ 2) ≤ Z ω := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hsub
  have hr : 0 < r := by
    have h0 := hsub hx
    rw [mem_ball] at h0
    exact dist_nonneg.trans_lt h0
  set φ : Euc d → ℝ := fun y => measurePotential μ ε y - measurePotential μ ε' y with hφdef
  have hc1 := contDiff_measurePotential hd hε hρ
  have hc2 := contDiff_measurePotential hd hε' hρ
  have hφ : ContDiff ℝ 2 φ := hc1.sub hc2
  have hgrad : ∀ y, gradient φ y = measureGradient μ ε y - measureGradient μ ε' y := by
    intro y
    refine gradient_eq_of_hasFDerivAt ?_
    refine ((hasFDerivAt_measurePotential hd hε hρ y).fun_sub
      (hasFDerivAt_measurePotential hd hε' hρ y)).congr_fderiv ?_
    rw [map_sub]
  have hlap : ∀ y, Δ φ y = -(measureDensity μ ε y - measureDensity μ ε' y) := by
    intro y
    have h1 : ContDiffAt ℝ 2 (measurePotential μ ε) y := hc1.contDiffAt
    have h2 : ContDiffAt ℝ 2 (measurePotential μ ε') y := hc2.contDiffAt
    rw [show φ = measurePotential μ ε - measurePotential μ ε' from rfl, h1.laplacian_sub h2,
      laplacian_measurePotential hd hε hρ, laplacian_measurePotential hd hε' hρ]
    ring
  obtain ⟨ψ, hψ, hψc, hEq⟩ := exists_compactSupport_eq_on_closure (K := closure D) (W := univ) hDb.isCompact_closure
    isOpen_univ (subset_univ _) hφ.contDiffOn
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime D (startAt x ω) with hτ
  have hK : ∀ y ∈ closure D, ‖gradient ψ y‖ ^ 2 ≤ L ^ 2 := by
    intro y hy
    rw [(hEq y hy).2.2, hgrad y]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL y) 2
  obtain ⟨hmax, -⟩ := lintegral_iSup_iSupSq_exit_le hd1 hD hsub hψ hψc (sq_nonneg L) hK hx
  set Z₀ : BrownianPath d → ℝ≥0∞ := fun ω => ⨆ T : ℕ, iSupSq (stoppedAt (dynkinProcess ψ x) τ) (T : ℝ≥0) ω
    with hZ₀
  have hτs := isStoppingTime_pathExitTime hD x
  have hZ₀m : Measurable Z₀ := by
    refine Measurable.iSup fun T => measurable_iSupSq (𝓕 := speedTwoFiltration d) ?_ ?_ _
    · exact stronglyAdapted_stoppedAt (stronglyAdapted_dynkinProcess hψ x) (continuous_dynkinProcess hψ x) hτs
    · exact continuous_stoppedAt (continuous_dynkinProcess hψ x) τ
  refine ⟨fun ω => 2 * Z₀ ω + ENNReal.ofReal (8 * r ^ 2 * L ^ 2), (hZ₀m.const_mul 2).add measurable_const, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hZ₀m, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right hmax 2) le_rfl).trans (le_of_eq ?_)
    have e1 : (2 : ℝ≥0∞) * (8 * ENNReal.ofReal (L ^ 2 * (r ^ 2 / (2 * d)))) =
        ENNReal.ofReal (2 * (8 * (L ^ 2 * (r ^ 2 / (2 * d))))) := by
      rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 8) (by norm_num)]
      simp
    rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  · filter_upwards [ae_forall_le_exit_mem_closure hD hx, ae_startAt_zero x] with ω hω h0 t
    set s : ℝ≥0 := stopTimeAt τ t ω with hs
    have hst : (s : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) := by
      rw [hs, coe_stopTimeAt]
      exact min_le_left _ _
    have hcl : ∀ u ≤ s, startAt x ω u ∈ closure D := fun u hu =>
      hω u ((ENNReal.coe_le_coe.mpr hu).trans hst)
    have hcontE : Continuous fun u => measureDensity μ ε (startAt x ω u) :=
      continuous_density_comp hd1 hε _
    have hcontE' : Continuous fun u => measureDensity μ ε' (startAt x ω u) :=
      continuous_density_comp hd1 hε' _
    have hint : timeIntegral (fun u => Δ ψ (startAt x ω u)) s =
        -(timeIntegral (fun u => measureDensity μ ε (startAt x ω u)) s -
          timeIntegral (fun u => measureDensity μ ε' (startAt x ω u)) s) := by
      have h1 : timeIntegral (fun u => Δ ψ (startAt x ω u)) s =
          timeIntegral (fun u => -(measureDensity μ ε (startAt x ω u) - measureDensity μ ε' (startAt x ω u))) s :=
        timeIntegral_congr fun u hu => by rw [(hEq _ (hcl u hu)).2.1, hlap]
      rw [h1, ← timeIntegral_sub_fun hcontE hcontE']
      simp only [timeIntegral, intervalIntegral.integral_neg]
    have hM : dynkinProcess ψ x s ω = φ (startAt x ω s) - φ x +
        (pcafApprox μ ε D (startAt x ω) t - pcafApprox μ ε' D (startAt x ω) t) := by
      rw [dynkinProcess, hint, (hEq _ (hcl s le_rfl)).1, (hEq x (subset_closure hx)).1]
      have hs' : stopTimeAt (pathExitTime D) t (startAt x ω) = s := rfl
      simp only [pcafApprox, hs']
      ring
    have hLip := abs_sub_le_of_norm_gradient_le (φ := φ) (L := L) (hφ.differentiable two_ne_zero)
      (fun y => by rw [hgrad]; exact hL y) (startAt x ω s) x
    have hbound : ‖startAt x ω s - x‖ ≤ 2 * r := by
      have h1 := hcl s le_rfl
      have h2 : startAt x ω s ∈ closedBall (0 : Euc d) r :=
        closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall h1
      have h3 := hsub hx
      rw [mem_closedBall_zero_iff] at h2
      rw [mem_ball_zero_iff] at h3
      have := norm_sub_le (startAt x ω s) x
      linarith
    have hφb : |φ (startAt x ω s) - φ x| ≤ 2 * r * L := by
      calc _ ≤ L * ‖startAt x ω s - x‖ := hLip
        _ ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hbound hL0
        _ = _ := by ring
    set N := pcafApprox μ ε D (startAt x ω) t - pcafApprox μ ε' D (startAt x ω) t with hN
    have hNsq : N ^ 2 ≤ 2 * dynkinProcess ψ x s ω ^ 2 + 8 * r ^ 2 * L ^ 2 := by
      have hsq : (φ (startAt x ω s) - φ x) ^ 2 ≤ (2 * r * L) ^ 2 := sq_le_sq' (abs_le.mp hφb).1
        (abs_le.mp hφb).2
      rw [hM]
      have h3 : (2 * r * L) ^ 2 = 4 * r ^ 2 * L ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (φ (startAt x ω s) - φ x) + N)]
    have hZ : ENNReal.ofReal (dynkinProcess ψ x s ω ^ 2) ≤ Z₀ ω := by
      obtain ⟨T, hT⟩ := exists_nat_ge t
      refine le_iSup_of_le T (ofReal_sq_le_iSupSq (stoppedAt (dynkinProcess ψ x) τ) hT ω |>.trans' ?_)
      exact le_rfl
    calc ENNReal.ofReal (N ^ 2) ≤ ENNReal.ofReal (2 * dynkinProcess ψ x s ω ^ 2 + 8 * r ^ 2 * L ^ 2) :=
          ENNReal.ofReal_le_ofReal hNsq
      _ = 2 * ENNReal.ofReal (dynkinProcess ψ x s ω ^ 2) + ENNReal.ofReal (8 * r ^ 2 * L ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ 2 * Z₀ ω + ENNReal.ofReal (8 * r ^ 2 * L ^ 2) := by
          gcongr

end Cauchy

/-! ### A deterministic limit lemma -/

/-- A uniform geometric tail gives a uniform limit. -/
theorem exists_tendstoUniformly_of_tail_geometric {a : ℕ → ℝ≥0 → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ t, |a k t - a (k + 1) t| ≤ r ^ k) : ∃ ℓ : ℝ≥0 → ℝ, TendstoUniformly a ℓ atTop := by
  have hshift : ∀ t n, dist (a (n + k₀) t) (a (n + 1 + k₀) t) ≤ r ^ k₀ * r ^ n := by
    intro t n
    rw [Real.dist_eq, show n + 1 + k₀ = n + k₀ + 1 by ring, ← pow_add, add_comm k₀ n]
    exact h _ (Nat.le_add_left _ _) t
  have hcauchy : ∀ t, CauchySeq fun n => a (n + k₀) t := fun t =>
    cauchySeq_of_le_geometric r (r ^ k₀) hr1 (hshift t)
  choose ℓ hℓ using fun t => cauchySeq_tendsto_of_complete (hcauchy t)
  refine ⟨ℓ, ?_⟩
  have hbound : ∀ t n, dist (a (n + k₀) t) (ℓ t) ≤ r ^ k₀ * r ^ n / (1 - r) := fun t n =>
    dist_le_of_le_geometric_of_tendsto r (r ^ k₀) hr1 (hshift t) (hℓ t) n
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have hlim : Tendsto (fun n : ℕ => r ^ k₀ * r ^ n / (1 - r)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (r ^ k₀)).div_const (1 - r)
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hη)
  filter_upwards [eventually_ge_atTop (N + k₀)] with m hm t
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k₀ := ⟨m - k₀, by omega⟩
  rw [dist_comm]
  exact (hbound t n).trans_lt (hN n (by omega))

/-! ### The limit functional -/

/-- The mollification scales `ε_k = 2^{-k}`. -/
noncomputable def dyadicScale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by unfold dyadicScale; positivity

lemma dyadicScale_ne_zero (k : ℕ) : dyadicScale k ≠ 0 := (dyadicScale_pos k).ne'

lemma dyadicScale_anti {j k : ℕ} (h : j ≤ k) : dyadicScale k ≤ dyadicScale j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- **The PCAF of `μ` on `D`** (Paper Proposition 9.9.B): `A_t(f) = limsup_k A^{2^{-k}}_t(f)`, with the junk value `0` on the
null set where the limit is infinite. By construction it is measurable and adapted for every path. -/
noncomputable def measurePCAF (μ : Measure (Euc d)) (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  (limsup (fun k => ENNReal.ofReal (pcafApprox μ (dyadicScale k) D f t)) atTop).toNNReal

section Limit

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {f : BrownianPath d}

theorem measurable_measurePCAF (hd : 1 ≤ d) [IsFiniteMeasure μ] (hD : IsOpen D) (t : ℝ≥0) :
    Measurable fun f : BrownianPath d => measurePCAF μ D f t :=
  ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k =>
    (measurable_pcafApprox hd (dyadicScale_ne_zero k) hD t).ennreal_ofReal)

theorem measurePCAF_adapted (μ : Measure (Euc d)) (D : Set (Euc d)) (t : ℝ≥0) (f g : BrownianPath d)
    (hfg : ∀ s ≤ t, f s = g s) : measurePCAF μ D f t = measurePCAF μ D g t := by
  simp only [measurePCAF, pcafApprox_adapted _ D μ t f g hfg]

lemma measurePCAF_eq_toNNReal_of_tendsto {t : ℝ≥0} {L : ℝ}
    (h : Tendsto (fun k => pcafApprox μ (dyadicScale k) D f t) atTop (𝓝 L)) :
    measurePCAF μ D f t = L.toNNReal := by
  have hl : Tendsto (fun k => ENNReal.ofReal (pcafApprox μ (dyadicScale k) D f t)) atTop
      (𝓝 (ENNReal.ofReal L)) := ENNReal.tendsto_ofReal h
  rw [measurePCAF, hl.limsup_eq]
  simp [ENNReal.ofReal]

/-- `a(σ) = sup_{t ≤ σ} a(t)` for nondecreasing `a` and finite `σ`. -/
theorem valueUpTo_of_monotone {a : ℝ≥0 → ℝ≥0} (ha : Monotone a) {σ : ℝ≥0∞} (hσ : σ ≠ ⊤) :
    valueUpTo a σ = a σ.toNNReal := by
  rw [valueUpTo]
  refine le_antisymm (iSup_le fun t => ?_) ?_
  · split_ifs with h
    · refine ENNReal.coe_le_coe.mpr (ha ?_)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hσ]
      exact h
    · exact zero_le
  · refine le_iSup_of_le σ.toNNReal ?_
    have hle : ((σ.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ σ := by rw [ENNReal.coe_toNNReal hσ]
    split_ifs
    exact le_rfl

/-- The path properties of the limit functional along a path on which the approximations converge uniformly. -/
theorem measurePCAF_path_of_tendstoUniformly (hd : 1 ≤ d) [IsFiniteMeasure μ] {ℓ : ℝ≥0 → ℝ}
    (h : TendstoUniformly (fun k t => pcafApprox μ (dyadicScale k) D f t) ℓ atTop) :
    (∀ t, (measurePCAF μ D f t : ℝ) = ℓ t) ∧ measurePCAF μ D f 0 = 0 ∧ Monotone (measurePCAF μ D f) ∧
      Continuous (measurePCAF μ D f) ∧
      (∀ t : ℝ≥0, pathExitTime D f ≤ t →
        (measurePCAF μ D f t : ℝ≥0∞) = valueUpTo (measurePCAF μ D f) (pathExitTime D f)) ∧
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D f →
        measurePCAF μ D f (s + t) = measurePCAF μ D f s + measurePCAF μ D (shiftPath s f) t := by
  have hpt : ∀ t, Tendsto (fun k => pcafApprox μ (dyadicScale k) D f t) atTop (𝓝 (ℓ t)) :=
    fun t => h.tendsto_at t
  have hnn : ∀ t, 0 ≤ ℓ t := fun t =>
    ge_of_tendsto' (hpt t) fun k => pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t
  have hA : ∀ t, measurePCAF μ D f t = (ℓ t).toNNReal := fun t =>
    measurePCAF_eq_toNNReal_of_tendsto (hpt t)
  have hval : ∀ t, (measurePCAF μ D f t : ℝ) = ℓ t := fun t => by
    rw [hA, Real.coe_toNNReal _ (hnn t)]
  have hzero : ℓ 0 = 0 :=
    tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun k => (pcafApprox_zero 0 rfl).symm)
  have hmonoℓ : Monotone ℓ := fun s t hst =>
    le_of_tendsto_of_tendsto' (hpt s) (hpt t) fun k => monotone_pcafApprox hd (dyadicScale_ne_zero k) f hst
  have hcont : Continuous ℓ := h.continuous (Frequently.of_forall fun k =>
    continuous_pcafApprox hd (dyadicScale_ne_zero k) f)
  have hmono : Monotone (measurePCAF μ D f) := fun s t hst => by
    rw [hA, hA]
    exact Real.toNNReal_le_toNNReal (hmonoℓ hst)
  refine ⟨hval, ?_, hmono, ?_, ?_, ?_⟩
  · rw [hA, hzero, Real.toNNReal_zero]
  · have : measurePCAF μ D f = fun t => (ℓ t).toNNReal := funext hA
    rw [this]
    exact continuous_real_toNNReal.comp hcont
  · intro t ht
    have hfin : pathExitTime D f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    rw [valueUpTo_of_monotone hmono hfin, hA, hA]
    have hT : pathExitTime D f ≤ ((pathExitTime D f).toNNReal : ℝ≥0∞) := by rw [ENNReal.coe_toNNReal hfin]
    have : ℓ t = ℓ (pathExitTime D f).toNNReal := by
      refine tendsto_nhds_unique (hpt t) ((hpt _).congr fun k => ?_)
      rw [pcafApprox_of_le ht, pcafApprox_of_le hT]
    rw [this]
  · intro s t hs
    have hshift : Tendsto (fun k => pcafApprox μ (dyadicScale k) D (shiftPath s f) t) atTop
        (𝓝 (ℓ (s + t) - ℓ s)) := by
      refine ((hpt (s + t)).sub (hpt s)).congr fun k => ?_
      rw [pcafApprox_add hd (dyadicScale_ne_zero k) hs]
      ring
    rw [measurePCAF_eq_toNNReal_of_tendsto hshift, hA, hA, ← Real.toNNReal_add (hnn s)
      (sub_nonneg.2 (hmonoℓ (le_add_of_nonneg_right zero_le)))]
    congr 1
    ring

end Limit

/-! ### Almost sure uniform convergence -/

section Convergence

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ r A δ : ℝ} {D : Set (Euc d)} {x : Euc d}

/-- `ε_k^{1-δ} = q^k` for `q = (1/2)^{1-δ}`. -/
lemma dyadicScale_rpow (β : ℝ) (k : ℕ) : dyadicScale k ^ β = ((1 / 2 : ℝ) ^ β) ^ k :=
  GlobalDecay.two_pow_rpow (1 / 2) (by norm_num) k β

/-- **Proposition 9.9.B, the limit**: for `x ∈ D`, `P_x`-a.s. `A^{2^{-k}} → A` uniformly in `t`. -/
theorem ae_tendstoUniformly_pcafApprox (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∃ ℓ : ℝ≥0 → ℝ,
      TendstoUniformly (fun k t => pcafApprox μ (dyadicScale k) D (startAt x ω) t) ℓ atTop := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_measureGradient_sub_le hd hρ hA hδ0 hδ1 h
  set q : ℝ := (1 / 2 : ℝ) ^ (1 - δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hgrad : ∀ k y, ‖measureGradient μ (dyadicScale k) y - measureGradient μ (dyadicScale (k + 1)) y‖ ≤
      K * q ^ k := fun k y => by
    have := hK _ _ (dyadicScale_pos (k + 1)) (dyadicScale_anti (Nat.le_succ k)) y
    rwa [dyadicScale_rpow] at this
  choose Z hZm hZi hZb using fun k =>
    exists_lintegral_sq_pcafApprox_sub_le hd hρ (dyadicScale_ne_zero k) (dyadicScale_ne_zero (k + 1)) hD hsub hx
      (by positivity) (hgrad k)
  set c : ℝ := (8 / d + 8) * r ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set w : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((q⁻¹) ^ k) with hw
  have hterm : ∀ k, ∫⁻ ω, w k * Z k ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (c * K ^ 2 * q ^ k) := by
    intro k
    rw [lintegral_const_mul _ (hZm k)]
    refine (mul_le_mul_right (hZi k) _).trans (le_of_eq ?_)
    rw [hw]
    simp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (q⁻¹) ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
    calc (q⁻¹) ^ k * (c * (K * q ^ k) ^ 2) = ((q⁻¹) ^ k * q ^ k) * (c * K ^ 2 * q ^ k) := by ring
      _ = c * K ^ 2 * q ^ k := by rw [this, one_mul]
  have htotal : ∫⁻ ω, ∑' k, w k * Z k ω ∂euclideanWienerLaw d ≠ ⊤ := by
    rw [lintegral_tsum fun k => ((hZm k).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [GlobalDecay.tsum_ofReal_geometric (by positivity) hq0.le hq1]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top (Measurable.tsum fun k => (hZm k).const_mul _) htotal
  filter_upwards [hfin, ae_all_iff.2 hZb] with ω hω hbound
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const one_pos)
  set s : ℝ := Real.sqrt q with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg q
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]
    simpa using hq1
  refine exists_tendstoUniformly_of_tail_geometric hs0 hs1 (k₀ := k₀) fun k hk t => ?_
  have h1 := hk₀ k hk
  have h2 := hbound k t
  set y := pcafApprox μ (dyadicScale k) D (startAt x ω) t -
    pcafApprox μ (dyadicScale (k + 1)) D (startAt x ω) t with hy
  have h3 : w k * ENNReal.ofReal (y ^ 2) < 1 := (mul_le_mul_right h2 _).trans_lt h1
  have hwk : 0 < (q⁻¹) ^ k := by positivity
  rw [hw] at h3
  simp only at h3
  rw [← ENNReal.ofReal_mul hwk.le, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h3
  have h4 : y ^ 2 ≤ q ^ k := by
    have e : (q⁻¹) ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
    have hqk : 0 < q ^ k := by positivity
    by_contra hlt
    rw [not_le] at hlt
    have : (q⁻¹) ^ k * q ^ k < (q⁻¹) ^ k * y ^ 2 := mul_lt_mul_of_pos_left hlt hwk
    linarith
  have e2 : (s ^ k) ^ 2 = q ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, hs, Real.sq_sqrt hq0.le]
  exact abs_le_of_sq_le_sq (by rw [e2]; exact h4) (by positivity)

end Convergence

/-! ### `L²` convergence to the limit -/

section Expectation

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ r A δ : ℝ} {D : Set (Euc d)}

/-- **(9.5a) for the limit**: `E_x[sup_t |A_t - A^{2^{-k}}_t|²] ≤ K' q^{2k}`, `q = 2^{-(1-δ)}`, uniformly in `x ∈ D`. -/
theorem exists_lintegral_sq_measurePCAF_sub_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x ∈ D, ∀ k : ℕ, ∃ Y : BrownianPath d → ℝ≥0∞, Measurable Y ∧
      ∫⁻ ω, Y ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (K' * (((1 / 2 : ℝ) ^ (1 - δ)) ^ k) ^ 2) ∧
      ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, ENNReal.ofReal
        (((measurePCAF μ D (startAt x ω) t : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) t) ^ 2) ≤ Y ω := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK0, hK⟩ := exists_norm_measureGradient_sub_le hd hρ hA hδ0 hδ1 h
  set q : ℝ := (1 / 2 : ℝ) ^ (1 - δ) with hq
  refine ⟨(8 / d + 8) * r ^ 2 * K ^ 2, by positivity, fun x hx k => ?_⟩
  have hgrad : ∀ j y, ‖measureGradient μ (dyadicScale k) y - measureGradient μ (dyadicScale (j + k)) y‖ ≤
      K * q ^ k := fun j y => by
    have := hK _ _ (dyadicScale_pos (j + k)) (dyadicScale_anti (Nat.le_add_left k j)) y
    rwa [dyadicScale_rpow] at this
  choose Z hZm hZi hZb using fun j =>
    exists_lintegral_sq_pcafApprox_sub_le hd hρ (dyadicScale_ne_zero k) (dyadicScale_ne_zero (j + k)) hD hsub hx
      (by positivity) (hgrad j)
  refine ⟨fun ω => liminf (fun j => Z j ω) atTop, Measurable.liminf hZm, ?_, ?_⟩
  · refine (lintegral_liminf_le hZm).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun j => (hZi j).trans (le_of_eq ?_))
    congr 1
    ring
  · filter_upwards [ae_tendstoUniformly_pcafApprox hd hρ hA hδ0 hδ1 h hD hsub hx, ae_all_iff.2 hZb]
      with ω ⟨ℓ, hℓ⟩ hb t
    have hval := (measurePCAF_path_of_tendstoUniformly hd1 hℓ).1 t
    rw [hval]
    have hpt : Tendsto (fun j => pcafApprox μ (dyadicScale (j + k)) D (startAt x ω) t) atTop (𝓝 (ℓ t)) :=
      (hℓ.tendsto_at t).comp (tendsto_add_atTop_nat k)
    have hT : Tendsto (fun j => ENNReal.ofReal ((pcafApprox μ (dyadicScale k) D (startAt x ω) t -
        pcafApprox μ (dyadicScale (j + k)) D (startAt x ω) t) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((pcafApprox μ (dyadicScale k) D (startAt x ω) t - ℓ t) ^ 2))) :=
      ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub hpt).pow 2)
    have hle : liminf (fun j => ENNReal.ofReal ((pcafApprox μ (dyadicScale k) D (startAt x ω) t -
        pcafApprox μ (dyadicScale (j + k)) D (startAt x ω) t) ^ 2)) atTop ≤ liminf (fun j => Z j ω) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j => hb j t)
    rw [hT.liminf_eq] at hle
    rwa [show (ℓ t - pcafApprox μ (dyadicScale k) D (startAt x ω) t) ^ 2 =
      (pcafApprox μ (dyadicScale k) D (startAt x ω) t - ℓ t) ^ 2 by ring]

/-- **Convergence of means**: `E_x[A^{2^{-k}}_σ] → E_x[A_σ]` uniformly in `x ∈ D` and in the random time `σ`. -/
theorem exists_lintegral_measurePCAF_close (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) :
    ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧ ∀ x ∈ D, ∀ (σ : BrownianPath d → ℝ≥0) (k : ℕ),
      ∫⁻ ω, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω)) ∂euclideanWienerLaw d ≤
          ∫⁻ ω, (measurePCAF μ D (startAt x ω) (σ ω) : ℝ≥0∞) ∂euclideanWienerLaw d + b k ∧
      ∫⁻ ω, (measurePCAF μ D (startAt x ω) (σ ω) : ℝ≥0∞) ∂euclideanWienerLaw d ≤
          ∫⁻ ω, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω)) ∂euclideanWienerLaw d + b k := by
  obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_sq_measurePCAF_sub_le hd hρ hA hδ0 hδ1 h hD hsub
  set q : ℝ := (1 / 2 : ℝ) ^ (1 - δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  refine ⟨fun k => ENNReal.ofReal ((K' + 1) * q ^ k / 2), ?_, ?_⟩
  · have := ENNReal.tendsto_ofReal (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (K' + 1)).div_const 2)
    simpa using this
  intro x hx σ k
  obtain ⟨Y, hYm, hYi, hYb⟩ := hK' x hx k
  have hqk : 0 < q ^ k := by positivity
  set U : BrownianPath d → ℝ≥0∞ := fun ω => ENNReal.ofReal ((q ^ k)⁻¹ / 2) * Y ω + ENNReal.ofReal (q ^ k / 2) with hU
  have hUm : Measurable U := (hYm.const_mul _).add measurable_const
  have hUi : ∫⁻ ω, U ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal ((K' + 1) * q ^ k / 2) := by
    rw [hU, lintegral_add_right _ measurable_const, lintegral_const_mul _ hYm, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right hYi _) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  have hpt : ∀ᵐ ω ∂euclideanWienerLaw d,
      ENNReal.ofReal |(measurePCAF μ D (startAt x ω) (σ ω) : ℝ) -
        pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω)| ≤ U ω := by
    filter_upwards [hYb] with ω hω
    set y := (measurePCAF μ D (startAt x ω) (σ ω) : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω) with hy
    have hle : |y| ≤ (q ^ k)⁻¹ / 2 * y ^ 2 + q ^ k / 2 := by
      have h1 : 0 ≤ (|y| - q ^ k) ^ 2 := sq_nonneg _
      have h2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [h2]
      have h3 : (q ^ k)⁻¹ / 2 * |y| ^ 2 + q ^ k / 2 - |y| = (q ^ k)⁻¹ / 2 * (|y| - q ^ k) ^ 2 := by
        field_simp
        ring
      have h4 : 0 ≤ (q ^ k)⁻¹ / 2 * (|y| - q ^ k) ^ 2 := by positivity
      linarith
    calc ENNReal.ofReal |y| ≤ ENNReal.ofReal ((q ^ k)⁻¹ / 2 * y ^ 2 + q ^ k / 2) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ((q ^ k)⁻¹ / 2) * ENNReal.ofReal (y ^ 2) + ENNReal.ofReal (q ^ k / 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ U ω := by
          simp only [hU]
          gcongr
          exact hω _
  constructor
  · calc ∫⁻ ω, ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω)) ∂euclideanWienerLaw d
        ≤ ∫⁻ ω, ((measurePCAF μ D (startAt x ω) (σ ω) : ℝ≥0∞) + U ω) ∂euclideanWienerLaw d := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with ω hω
          rw [← ENNReal.ofReal_coe_nnreal]
          refine le_trans ?_ (add_le_add le_rfl hω)
          rw [← ENNReal.ofReal_add (NNReal.coe_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := neg_abs_le ((measurePCAF μ D (startAt x ω) (σ ω) : ℝ) -
            pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω))
          linarith
      _ = _ := lintegral_add_right _ hUm
      _ ≤ _ := add_le_add le_rfl hUi
  · calc ∫⁻ ω, (measurePCAF μ D (startAt x ω) (σ ω) : ℝ≥0∞) ∂euclideanWienerLaw d
        ≤ ∫⁻ ω, (ENNReal.ofReal (pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω)) + U ω) ∂euclideanWienerLaw d := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with ω hω
          rw [← ENNReal.ofReal_coe_nnreal]
          refine le_trans ?_ (add_le_add le_rfl hω)
          rw [← ENNReal.ofReal_add (pcafApprox_nonneg (by omega) (dyadicScale_ne_zero k) _ _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := le_abs_self ((measurePCAF μ D (startAt x ω) (σ ω) : ℝ) -
            pcafApprox μ (dyadicScale k) D (startAt x ω) (σ ω))
          linarith
      _ = _ := lintegral_add_right _ hUm
      _ ≤ _ := add_le_add le_rfl hUi

end Expectation

/-- **`L¹` convergence, uniformly in time**: a variable with small mean dominates `sup_t |A_t - A^{2^{-k}}_t|`, uniformly in
`x ∈ D`. -/
theorem exists_lintegral_abs_measurePCAF_sub_le {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ r A δ : ℝ}
    {D : Set (Euc d)} (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ (∀ k, 0 ≤ b k) ∧ ∀ x ∈ D, ∀ k : ℕ, ∃ U : BrownianPath d → ℝ≥0∞, Measurable U ∧
      ∫⁻ ω, U ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (b k) ∧
      ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, ENNReal.ofReal
        |(measurePCAF μ D (startAt x ω) t : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) t| ≤ U ω := by
  obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_sq_measurePCAF_sub_le hd hρ hA hδ0 hδ1 h hD hsub
  set q : ℝ := (1 / 2 : ℝ) ^ (1 - δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  refine ⟨fun k => (K' + 1) * q ^ k / 2, ?_, fun k => by positivity, ?_⟩
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (K' + 1)).div_const 2
  intro x hx k
  obtain ⟨Y, hYm, hYi, hYb⟩ := hK' x hx k
  have hqk : 0 < q ^ k := by positivity
  refine ⟨fun ω => ENNReal.ofReal ((q ^ k)⁻¹ / 2) * Y ω + ENNReal.ofReal (q ^ k / 2),
    (hYm.const_mul _).add measurable_const, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hYm, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right hYi _) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  · filter_upwards [hYb] with ω hω t
    set y := (measurePCAF μ D (startAt x ω) t : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) t with hy
    have hle : |y| ≤ (q ^ k)⁻¹ / 2 * y ^ 2 + q ^ k / 2 := by
      have h1 : 0 ≤ (|y| - q ^ k) ^ 2 := sq_nonneg _
      have h2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [h2]
      have h3 : (q ^ k)⁻¹ / 2 * |y| ^ 2 + q ^ k / 2 - |y| = (q ^ k)⁻¹ / 2 * (|y| - q ^ k) ^ 2 := by
        field_simp
        ring
      have h4 : 0 ≤ (q ^ k)⁻¹ / 2 * (|y| - q ^ k) ^ 2 := by positivity
      linarith
    calc ENNReal.ofReal |y| ≤ ENNReal.ofReal ((q ^ k)⁻¹ / 2 * y ^ 2 + q ^ k / 2) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ((q ^ k)⁻¹ / 2) * ENNReal.ofReal (y ^ 2) + ENNReal.ofReal (q ^ k / 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          gcongr
          exact hω t

/-- **Path properties of the PCAF** (Proposition 9.9.B): for `x ∈ D`, `P_x`-a.s., the limit functional is null at `0`,
nondecreasing, continuous, frozen after `τ_D` and additive before `τ_D`. This is the `pathwise` field of `IsRevuzPCAF`. -/
theorem measurePCAF_pathwise {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ r A δ : ℝ} {D : Set (Euc d)}
    (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) :
    ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
      measurePCAF μ D (startAt x ω) 0 = 0 ∧ Monotone (measurePCAF μ D (startAt x ω)) ∧
      Continuous (measurePCAF μ D (startAt x ω)) ∧
      (∀ t : ℝ≥0, pathExitTime D (startAt x ω) ≤ t →
        (measurePCAF μ D (startAt x ω) t : ℝ≥0∞) =
          valueUpTo (measurePCAF μ D (startAt x ω)) (pathExitTime D (startAt x ω))) ∧
      ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D (startAt x ω) →
        measurePCAF μ D (startAt x ω) (s + t) =
          measurePCAF μ D (startAt x ω) s + measurePCAF μ D (shiftPath s (startAt x ω)) t := by
  intro x hx
  filter_upwards [ae_tendstoUniformly_pcafApprox hd hρ hA hδ0 hδ1 h hD hsub hx] with ω ⟨ℓ, hℓ⟩
  have := measurePCAF_path_of_tendstoUniformly (by omega) hℓ
  exact this.2

end ParameterizedWalk
