import StrongConfluence.MshCost

/-!
# The mesh, part 3: the tails of the costs

* `cst0_exists_finite`: a.s. the cost is finite for large `R` (one finite component).
* `tail_top`: `P(cost = ∞) → 0` as `R → ∞`; `tail_large`: for fixed `R`, `P(M < cost < ∞) → 0` as `M → ∞`. Both uniform over all setups with the kernel `K`, all `z` and all `r`.
* `cost_to_D`: from a cost of `𝓛_r` to the distance `D(h)^{[F]}`, if `H_r ≤ u` on `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Msh

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem ae_good (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) : ∀ᵐ ω ∂P, Good (nrm ξ ρ D (field S ω)) := by
  have := isProb S
  exact (as_good hD).field inv_good P _ (isWholeSpaceField S)

omit [NeZero d] in
/-- two points of `𝒞` have finite distance in a large cube -/
theorem exists_intDist_lt_top {M : LSCMetric (Space d)} (h : Good M) {x y : Space d} (hx : x ∈ finitePoints M.toExtMetric) (hy : y ∈ finitePoints M.toExtMetric) : ∃ n : ℕ, intDist M.toExtMetric (cbox 0 n) x y < ∞ := by
  have h1 := h.component.finite x hx y hy
  rw [Sca.apply_eq_iInf h.regular, iInf_lt_iff] at h1
  obtain ⟨n, hn⟩ := h1
  exact ⟨n, (Tkt.intDist_anti (closedBall_subset_cbox 0 _) x y).trans_lt hn⟩

theorem cst0_anti (S : Setup K P) (y : Space d) (s : PosReal) (ω : Ω) : Antitone fun R => cst0 ξ q ρ D S R y s ω := fun _ _ h => Tkt.intDist_anti (cbox_mono 0 h) _ _

theorem cst0_exists_finite (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) (y : Space d) (s : PosReal) : ∀ᵐ ω ∂P, ∃ n : ℕ, cst0 ξ q ρ D S n y s ω < ∞ := by
  filter_upwards [ae_good hD S, pt_mem_finitePoints hD S 0 1, pt_mem_finitePoints hD S y s, strip_lt_top hD S one_pos] with ω h1 h2 h3 h4
  obtain ⟨n, hn⟩ := exists_intDist_lt_top h1 h2 h3
  exact ⟨n, (h4 _ (isCompact_cbox 0 _) _ _).2 hn⟩

variable (K) in
/-- **`P(cost = ∞) → 0` as `R → ∞`, uniformly in `(z,r)`.** -/
theorem tail_top (hD : IsExponentialMetric ξ q ρ D) (y : Space d) (s : PosReal) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r : PosReal), P {ω | cst ξ q ρ D S R z r y s ω = ∞} ≤ ε := by
  have := isProb (canon K)
  have hanti : Antitone fun n : ℕ => cst0 ξ q ρ D (canon K) n y s ⁻¹' {∞} := fun m n hmn ω hω =>
    top_le_iff.1 ((show cst0 ξ q ρ D (canon K) n y s ω = ∞ from hω) ▸ cst0_anti (canon K) y s ω (Nat.cast_le.2 hmn))
  have hlim := tendsto_measure_iInter_atTop (μ := P₀ d) (fun n : ℕ => (law_cst0 hD (canon K) (canon K) n y s).1.nullMeasurableSet_preimage (measurableSet_singleton ∞)) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : P₀ d (⋂ n : ℕ, cst0 ξ q ρ D (canon K) n y s ⁻¹' {∞}) = 0 :=
by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (cst0_exists_finite hD (canon K) y s))
    rintro ⟨n, hn⟩
    exact hn.ne (mem_iInter.1 hω n)
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR Ω _ P S z r
  refine (prob_cst hD S (canon K) R z r y s (measurableSet_singleton ∞)).trans_le ((measure_mono fun ω hω => ?_).trans hn.le)
  exact top_le_iff.1 ((show cst0 ξ q ρ D (canon K) R y s ω = ∞ from hω) ▸ cst0_anti (canon K) y s ω hR)

variable (K) in
/-- **For fixed `R`, `P(M < cost < ∞) → 0` as `M → ∞`, uniformly in `(z,r)`.** -/
theorem tail_large (hD : IsExponentialMetric ξ q ρ D) (R : ℝ) (y : Space d) (s : PosReal) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r : PosReal), P {ω | ENNReal.ofReal M < cst ξ q ρ D S R z r y s ω ∧ cst ξ q ρ D S R z r y s ω < ∞} ≤ ε := by
  have := isProb (canon K)
  have hanti : Antitone fun n : ℕ => cst0 ξ q ρ D (canon K) R y s ⁻¹' Ioo (ENNReal.ofReal n) ∞ := fun m n hmn =>
    preimage_mono (Ioo_subset_Ioo_left (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hmn)))
  have hlim := tendsto_measure_iInter_atTop (μ := P₀ d) (fun n : ℕ => (law_cst0 hD (canon K) (canon K) R y s).1.nullMeasurableSet_preimage (measurableSet_Ioo (a := ENNReal.ofReal n) (b := ∞))) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : (⋂ n : ℕ, cst0 ξ q ρ D (canon K) R y s ⁻¹' Ioo (ENNReal.ofReal n) ∞) = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    have h1 : cst0 ξ q ρ D (canon K) R y s ω < ∞ := (mem_iInter.1 hω 0).2
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h1.ne
    have h2 : ENNReal.ofReal n < cst0 ξ q ρ D (canon K) R y s ω := (mem_iInter.1 hω n).1
    rw [ENNReal.ofReal_natCast] at h2
    exact lt_asymm hn h2
  rw [h0, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (n : ℝ)] with M hM Ω _ P S z r
  exact (prob_cst hD S (canon K) R z r y s measurableSet_Ioo).trans_le ((measure_mono (preimage_mono (Ioo_subset_Ioo_left (ENNReal.ofReal_le_ofReal hM)))).trans hn.le)

/-- **From `𝓛_r` to `D(h)`**: if `H_r ≤ u` on `F`, then `D(h)^{[F]} ≤ r^{ξq} e^{ξu} 𝓛_r^{[F]}`. -/
theorem cost_to_D (hD : IsExponentialMetric ξ q ρ D) (hξ : 0 ≤ ξ) (S : Setup K P) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∀ (F : Set (Space d)) (u : ℝ), (∀ x ∈ F, H S r ω x ≤ u) → ∀ x y,
    intDist (nrm ξ ρ D (field S ω)).toExtMetric F x y ≤ ENNReal.ofReal (r ^ (ξ * q) * Real.exp (ξ * u)) * intDist (strip ξ q ρ D S r ω) F x y := by
  filter_upwards [nrm_reg hD S] with ω h F u hu x y
  have hl : (0 : ℝ) < r ^ (-(ξ * q)) * Real.exp (-ξ * u) := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
  have h1 := Tkt.le_intDist_weylMet h (continuous_wt ξ q S r ω) (wt_pos ξ q S hr ω) hl (S := F) (fun z hz => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hu z hz) hξ])) (Real.rpow_pos_of_pos hr _).le) x y
  have h2 : r ^ (ξ * q) * Real.exp (ξ * u) * (r ^ (-(ξ * q)) * Real.exp (-ξ * u)) = 1 := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, ← Real.exp_add]; simp
  calc intDist (nrm ξ ρ D (field S ω)).toExtMetric F x y = ENNReal.ofReal (r ^ (ξ * q) * Real.exp (ξ * u)) * (ENNReal.ofReal (r ^ (-(ξ * q)) * Real.exp (-ξ * u)) * intDist (nrm ξ ρ D (field S ω)).toExtMetric F x y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h2, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

end StrongConfluence.Msh
