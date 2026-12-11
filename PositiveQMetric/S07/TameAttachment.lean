import PositiveQMetric.S07.RawChain
import PositiveQMetric.S07.TameArithmetic
import PositiveQMetric.S05.Barrier

/-!
# SV-07.8, part 2: tame attachment in combined-envelope units

Paper Lemma 7.2, last clause (text lines 1553–1556, PDF p. 29): the
conclusion of Lemma 5.5 holds with the combined envelope `B` of (7.1)
instead of `Bpoint`, and `Q` instead of `Q_p`. For every `ε₁ > 0` there
are errors `e_m → 0` such that for all `n ≥ m` and every deterministic
center `z` in the compact working set, an event `E_{m,n,z}` of failure
`≤ e_m` has, simultaneously for all `x` with `|x-z|_∞ ≤ C₀2^{-m}` and all
`u ≥ 0`,
`Z_{m,n,z}(x) ≤ u ⇒ Dₙ(x,z;U) ≤ Bₙ exp(-(ξQ log 2 - ε₁)m + ξu)`.

`Z` is the literal barrier of (5.9) (`PositiveQMetric.barrier`, packet
SV-05.10), with the sharp band fields. The proof re-runs SV-05.15: the
raw chain in `B` units (`combinedEnvelope_raw_chain`, part 1), the
polynomial-tube oscillation events of Lemma 2.5(3) at every level
`k = m,…,n`, the terminal residual, and the deterministic-center events of
SV-05.14, all imposed **before** `x,u` are chosen; then the geometric series
`tame_chain_sum_le`. There is no union over centers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

theorem maxDistance_le_of_mem_tube_singleton {d : ℕ} {A : ℝ} {k : ℕ} {x y : Space d}
    (hy : y ∈ tube A k {x}) : maxDistance y x ≤ A * (1 + k : ℝ) ^ 2 * rscale k := by
  obtain ⟨hA, hy⟩ := hy
  have hr : 0 ≤ A * (1 + k : ℝ) ^ 2 * rscale k := by
    have := (rscale_pos k).le; positivity
  rw [Set.image_singleton, Metric.cthickening_singleton _ hr] at hy
  exact hy

theorem maxDistance_triangle {d : ℕ} (x y z : Space d) :
    maxDistance x z ≤ maxDistance x y + maxDistance y z :=
  dist_triangle _ _ _

theorem maxDistance_self {d : ℕ} (x : Space d) : maxDistance x x = 0 := dist_self _

theorem maxDistance_nonneg {d : ℕ} (x y : Space d) : 0 ≤ maxDistance x y := dist_nonneg

theorem norm_sub_le_sqrt_mul_maxDistance {d : ℕ} (x y : Space d) :
    ‖y - x‖ ≤ Real.sqrt d * maxDistance y x := by
  apply HigherDimLFPP.Osc.norm_sub_le_of_mem_box (maxDistance_nonneg y x)
  exact (maxDistance_le_iff (maxDistance_nonneg y x)).mp le_rfl

theorem mem_tube_singleton_self {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (x : Space d) :
    x ∈ tube A k {x} := subset_tube A hA k {x} rfl

/-- `(1+k)² 2⁻ᵏ → 0`. -/
theorem tendsto_poly_rscale (A : ℝ) :
    Tendsto (fun k : ℕ => A * (1 + k : ℝ) ^ 2 * rscale k) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |(2:ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * (2:ℝ)⁻¹ ^ k + 2 * ((k : ℝ) ^ 1 * (2:ℝ)⁻¹ ^ k)
      + (k : ℝ) ^ 0 * (2:ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0
      (show |(2:ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
    have h1' := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (show |(2:ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
    simpa using (h.add (h1'.const_mul 2)).add h0
  have h2 := h1.const_mul A
  rw [mul_zero] at h2
  refine h2.congr (fun k => ?_)
  simp only [rscale, inv_pow, pow_zero, pow_one, one_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **SV-07.8, tame attachment (Lemma 7.2 / Lemma 5.5 with `B` and `Q`).**
`W` is the working region of the raw chain, `U` the open domain, and
`Kwork` the compact set of deterministic centers, with a uniform buffer
`ρ` inside `U ∩ W` and inside the fixed box `cbox 0 R` of the oscillation
estimate. -/
theorem combinedEnvelope_tame_attachment {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q p α : ℝ) (hξ : 0 < ξ) (hp : 0 < p) (hα : 0 < α) (hαQ : α < Q)
    (H Y : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ n, Measurable (H n))
    (hY : ∀ n, Measurable (Y n))
    (W : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ H Y W C₀)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => Y n ω x) ξ p Q)
    (Cenv : ℕ → ℝ) (hCenv : ∀ n, 0 < Cenv n)
    (hratio : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧ ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    (hOsc : E21PolynomialOscillationInput P (fun k x ω => H k ω x))
    (hRes : S02TerminalResidualInput P H Y)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρ →
      y ∈ U ∩ W ∧ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R)
    (hCenter : S05CenterBarrierInput P H α Kwork)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u → barrier α m n (fun k y => H k ω y) z x ≤ u →
          weightedDistanceIn ξ (Y n ω) U x z ≤ ENNReal.ofReal
            (combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) := by
  set B : ℕ → ℝ := combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv
    with hBdef
  have hBpos : ∀ n, 0 < B n := combinedEnvelope_pos hCenv
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- slacks: θ log-units each for the chain, the tubes and the center
  set g0 : ℝ := ξ*(Q-α)*Real.log 2 with hg0
  have hg0pos : 0 < g0 := by rw [hg0]; have := sub_pos.mpr hαQ; positivity
  set θ : ℝ := min (ε1/6) (g0/4) with hθ
  have hθpos : 0 < θ := lt_min (by linarith) (by linarith)
  have hθ1 : θ ≤ ε1/6 := min_le_left _ _
  have hθ2 : θ ≤ g0/4 := min_le_right _ _
  set ε : ℝ := θ / Real.log 2 with hεdef
  set γ : ℝ := θ / ξ with hγdef
  set a0 : ℝ := θ / (2*ξ) with ha0def
  have hεpos : 0 < ε := div_pos hθpos hlog
  have hγpos : 0 < γ := div_pos hθpos hξ
  have ha0pos : 0 < a0 := div_pos hθpos (by positivity)
  have hεl : ε * Real.log 2 = θ := by rw [hεdef]; field_simp
  have hξγ : ξ * γ = θ := by rw [hγdef]; field_simp
  have hξa0 : 2 * ξ * a0 = θ := by rw [ha0def]; field_simp
  set d0 : ℝ := (ξ*(Q-α) - ε) * Real.log 2 - ξ*γ with hd0def
  have hd0 : 0 < d0 := by
    have : d0 = g0 - 2*θ := by rw [hd0def, hg0, sub_mul, hεl, hξγ]; ring
    rw [this]; linarith
  -- the raw chain in `B` units with slack `ε`
  obtain ⟨Cc, hCc, A, hA, Ech, hEchm, hEchfail, hchain⟩ :=
    combinedEnvelope_raw_chain hd P ξ Q p hp H Y hY W C₀ hraw hMoment Cenv hCenv hratio hεpos
  -- oscillation events at every level, threshold `γ/2`
  obtain ⟨Co, co, hCo, hco, mo, hosc⟩ := hOsc R (Real.sqrt d * A + 1) 2 hR (by positivity)
    (by norm_num) (γ/2) (by positivity)
  set oscBad : ℕ → Set Ω := fun k => {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
        ‖x - y‖ ≤ (Real.sqrt d * A + 1) * (1 + (k : ℝ)) ^ (2:ℝ) * rscale k ∧
        γ/2 * k < |H k ω x - H k ω y|} with hoscBad
  set fo : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (Co * Real.exp (-co * (k : ℝ)^2 / Real.log (k + 2))) with hfo
  have hfo_sum : Summable (fun k : ℕ => Co * Real.exp (-co * (k : ℝ)^2 / Real.log (k + 2))) := by
    have := (summable_exp_linear_sub_quadratic_log 0 hco).mul_left Co
    refine this.congr fun k => ?_
    congr 2
    ring
  have hfo_tsum : (∑' k, fo k) ≠ ∞ := by
    show (∑' k : ℕ, ENNReal.ofReal (Co * Real.exp (-co * (k : ℝ)^2 / Real.log (k + 2)))) ≠ ∞
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hfo_sum]
    exact ENNReal.ofReal_ne_top
  have hoscErr : Tendsto (fun m : ℕ => ∑' k, fo (k + m)) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add fo hfo_tsum
  -- terminal residual events, threshold `γ/2`
  obtain ⟨hresm, hreslim⟩ := hRes R (γ/2) hR (by positivity)
  set resBad : ℕ → Set Ω := fun n => {ω | ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      γ/2 * n < |Y n ω y - H n ω y|} with hresBad
  have hresErr : Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (resBad n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hreslim) δ hδ
    exact ⟨N, fun m hm => iSup_le fun n => hN n (hm.trans n.2)⟩
  -- deterministic-center events at tolerance `a₀`
  obtain ⟨Cα, hCα, hcenter⟩ := hCenter
  have hexp0 : ∀ c b : ℝ, 0 < b →
      Tendsto (fun m : ℕ => ENNReal.ofReal (c * Real.exp (-b * m))) atTop (𝓝 0) := by
    intro c b hb
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
    have h2 := (h1.const_mul c)
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun m => ?_
    simp only [Function.comp_apply, neg_mul]
  set centerErr : ℕ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal (2 * Real.exp (-(a0^2/(2*Real.log 2)) * m)) +
      ENNReal.ofReal (Cα * Real.exp (-(α*a0) * m)) with hcenterErr
  have hcenterLim : Tendsto centerErr atTop (𝓝 0) := by
    have := (hexp0 2 (a0^2/(2*Real.log 2)) (by positivity)).add
      (hexp0 Cα (α*a0) (by positivity))
    rwa [add_zero] at this
  -- geometric and constant thresholds
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp
    ((tendsto_poly_rscale A).eventually (ge_mem_nhds (half_pos hρ)))
  have hr0 : Tendsto (fun m : ℕ => C₀ * rscale m) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul C₀
    rw [mul_zero] at this
    exact this.congr fun m => by simp only [rscale, inv_pow]
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp (hr0.eventually (ge_mem_nhds (half_pos hρ)))
  set Kθ : ℝ := Cc / (1 - Real.exp (-d0)) with hKθ
  have hexpTop : Tendsto (fun m : ℕ => Real.exp (ε1/2 * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  obtain ⟨M3, hM3⟩ := eventually_atTop.mp (hexpTop.eventually (eventually_ge_atTop Kθ))
  set M : ℕ := max (max M1 M2) (max M3 (max mo 1)) with hMdef
  set chainErr : ℕ → ℝ≥0∞ := fun m => ⨆ n : {n : ℕ // m ≤ n}, P (Ech m n)ᶜ with hchainErr
  refine ⟨fun m => chainErr m + (∑' k, fo (k + m)) +
      (⨆ n : {n : ℕ // m ≤ n}, P (resBad n)) + centerErr m + (if m < M then 1 else 0),
    ?_, ?_⟩
  · have hind : Tendsto (fun m : ℕ => if m < M then (1 : ℝ≥0∞) else 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm => by
        simp only [not_lt.mpr hm, if_false]⟩)
    have := ((((hEchfail.add hoscErr).add hresErr).add hcenterLim).add hind)
    simpa only [add_zero] using this
  intro m n hmn z hz
  by_cases hmM : m < M
  · refine ⟨∅, MeasurableSet.empty, ?_, fun ω hω => absurd hω (Set.notMem_empty ω)⟩
    calc P (∅ : Set Ω)ᶜ ≤ 1 := prob_le_one
      _ = if m < M then 1 else 0 := by simp only [hmM, if_true]
      _ ≤ _ := le_add_self
  have hMm : M ≤ m := not_lt.mp hmM
  have hm1 : M1 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hMm)
  have hm2 : M2 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hMm)
  have hm3 : M3 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hMm)
  have hmo : mo ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMm))
  have hmpos : 1 ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMm))
  -- the center events
  set cBad1 : Set Ω := {ω | a0 * m < |H m ω z|} with hcBad1
  set cBad2 : Set Ω := {ω | ∃ j ≤ n - m, a0 * m < H (m + j) ω z - H m ω z -
    α * j * Real.log 2} with hcBad2
  obtain ⟨hc1, hc2⟩ := hcenter a0 ha0pos z hz m hmpos n hmn
  have hevalm : ∀ k, Measurable (fun ω => H k ω z) := fun k =>
    (continuous_eval_const z).measurable.comp (hH k)
  have hcBad1m : MeasurableSet cBad1 :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hevalm m))
  have hcBad2m : MeasurableSet cBad2 := by
    have heq : cBad2 = ⋃ j : ℕ, ⋃ (_ : j ≤ n - m), {ω | a0 * m < H (m + j) ω z - H m ω z -
        α * j * Real.log 2} := by
      ext ω; simp only [hcBad2, mem_setOf_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (((hevalm _).sub (hevalm m)).sub measurable_const)
  set E : Set Ω := Ech m n ∩ (⋂ k ∈ Finset.Icc m n, (oscBad k)ᶜ) ∩ (resBad n)ᶜ ∩
    (cBad1 ∪ cBad2)ᶜ with hE
  refine ⟨E, ?_, ?_, ?_⟩
  · refine (((hEchm m n).inter ?_).inter (hresm n).compl).inter (hcBad1m.union hcBad2m).compl
    exact Finset.measurableSet_biInter _ fun k hk =>
      ((hosc k (hmo.trans (Finset.mem_Icc.mp hk).1)).1).compl
  · have hsub : Eᶜ ⊆ (Ech m n)ᶜ ∪ (⋃ k ∈ Finset.Icc m n, oscBad k) ∪ resBad n ∪
        (cBad1 ∪ cBad2) := by
      intro ω hω
      simp only [hE, compl_inter, compl_iInter, compl_compl, mem_union, mem_iUnion] at hω ⊢
      tauto
    have hosc_sum : P (⋃ k ∈ Finset.Icc m n, oscBad k) ≤ ∑' k, fo (k + m) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc m n, P (oscBad k) ≤ ∑ k ∈ Finset.Icc m n, fo k :=
            Finset.sum_le_sum fun k hk => (hosc k (hmo.trans (Finset.mem_Icc.mp hk).1)).2
        _ = ∑ j ∈ Finset.range (n + 1 - m), fo (j + m) := by
            rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun j _ => by rw [add_comm]
        _ ≤ ∑' j, fo (j + m) := ENNReal.sum_le_tsum _
    have hcen : P (cBad1 ∪ cBad2) ≤ centerErr m := by
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · refine hc1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        congr 2; ring
      · refine hc2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        congr 2; ring
    calc P Eᶜ ≤ P ((Ech m n)ᶜ ∪ (⋃ k ∈ Finset.Icc m n, oscBad k) ∪ resBad n ∪
          (cBad1 ∪ cBad2)) := measure_mono hsub
      _ ≤ P (Ech m n)ᶜ + P (⋃ k ∈ Finset.Icc m n, oscBad k) + P (resBad n) +
          P (cBad1 ∪ cBad2) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ chainErr m + (∑' k, fo (k + m)) + (⨆ n : {n : ℕ // m ≤ n}, P (resBad n)) +
          centerErr m := by
          gcongr
          · exact le_iSup (fun n' : {n' : ℕ // m ≤ n'} => P (Ech m n')ᶜ) ⟨n, hmn⟩
          · exact le_iSup (fun n' : {n' : ℕ // m ≤ n'} => P (resBad n')) ⟨n, hmn⟩
      _ ≤ _ := le_self_add
  -- the pathwise estimate
  intro ω hω x hxz u hu hbar
  obtain ⟨⟨⟨hωch, hωosc⟩, hωres⟩, hωcen⟩ := hω
  simp only [mem_iInter, mem_compl_iff] at hωosc
  have hωc1 : ω ∉ cBad1 := fun h => hωcen (Or.inl h)
  have hωc2 : ω ∉ cBad2 := fun h => hωcen (Or.inr h)
  have hHz : |H m ω z| ≤ a0 * m := not_lt.mp hωc1
  have hHzj : ∀ j ≤ n - m, H (m + j) ω z ≤ H m ω z + α * j * Real.log 2 + a0 * m := by
    intro j hj
    have := not_lt.mp (fun h => hωc2 ⟨j, hj, h⟩)
    linarith
  have hbarj := (barrier_le_iff α m n (fun k y => H k ω y) z x hu).mp hbar
  have hC0r : C₀ * rscale m ≤ ρ/2 := hM2 m hm2
  have hxz' : maxDistance x z ≤ ρ/2 := hxz.trans hC0r
  -- buffer membership
  have hbufx : ∀ k, m ≤ k → ∀ y ∈ tube A k {x}, maxDistance y z ≤ ρ := by
    intro k hk y hy
    have h1 := maxDistance_le_of_mem_tube_singleton hy
    have h2 := hM1 k (hm1.trans hk)
    linarith [maxDistance_triangle y x z]
  have hbufz : ∀ k, m ≤ k → ∀ y ∈ tube A k {z}, maxDistance y z ≤ ρ := by
    intro k hk y hy
    have h1 := maxDistance_le_of_mem_tube_singleton hy
    have h2 := hM1 k (hm1.trans hk)
    linarith
  have hxW : x ∈ W := (hbuf z hz x (by linarith)).1.2
  have hzW : z ∈ W := (hbuf z hz z (by rw [maxDistance_self]; exact hρ.le)).1.2
  have hxR : x ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R := (hbuf z hz x (by linarith)).2
  have hzR : z ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R :=
    (hbuf z hz z (by rw [maxDistance_self]; exact hρ.le)).2
  have hfit : ∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {z}) ⊆ U ∩ W := by
    intro k hk y hy
    have hk' := (Finset.mem_Icc.mp hk).1
    rcases hy with hy | hy
    · exact (hbuf z hz y (hbufx k hk' y hy)).1
    · exact (hbuf z hz y (hbufz k hk' y hy)).1
  have hch := hchain m n hmn ω hωch x hxW z hzW U hU hxz hfit
  -- oscillation at a level `k ∈ [m,n]` around a tube center
  have hosc_at : ∀ k ∈ Finset.Icc m n, ∀ c y : Space d, y ∈ tube A k {c} →
      c ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R →
      y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R → H k ω y ≤ H k ω c + γ/2 * k := by
    intro k hk c y hy hc hyR
    have hgood := hωosc k hk
    have hnorm : ‖y - c‖ ≤ (Real.sqrt d * A + 1) * (1 + (k : ℝ)) ^ (2:ℝ) * rscale k := by
      have h1 := norm_sub_le_sqrt_mul_maxDistance c y
      have h2 := maxDistance_le_of_mem_tube_singleton hy
      have hrk := (rscale_pos k).le
      rw [Real.rpow_two]
      have : Real.sqrt d * maxDistance y c ≤
          Real.sqrt d * (A * (1 + k : ℝ) ^ 2 * rscale k) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (1 + (k:ℝ)), mul_nonneg (sq_nonneg (1 + (k:ℝ))) hrk]
    have hγk : 0 ≤ γ/2 * (k:ℝ) := by positivity
    by_contra hcon
    have hcon' : H k ω c + γ/2 * k < H k ω y := lt_of_not_ge hcon
    apply hgood
    exact ⟨y, hyR, c, hc, hnorm, by rw [abs_of_pos (by linarith)]; linarith⟩
  -- residual at the cutoff
  have hres_at : ∀ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      Y n ω y ≤ H n ω y + γ/2 * n := by
    intro y hy
    have hγn : 0 ≤ γ/2 * (n:ℝ) := by positivity
    by_contra hcon
    have hcon' : H n ω y + γ/2 * n < Y n ω y := lt_of_not_ge hcon
    exact hωres ⟨y, hy, by rw [abs_of_pos (by linarith)]; linarith⟩
  -- the bound on every chain supremum
  set S : ℕ → ℝ := fun k => if k = n then sSup ((Y n ω) '' (tube A n {x} ∪ tube A n {z}))
    else sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z})) with hSdef
  have hAnn : 0 ≤ A := hA.le
  have hS : ∀ k ∈ Finset.Icc m n,
      S k ≤ H m ω z + α*((k-m : ℕ) : ℝ)*Real.log 2 + u + a0*m + γ*k := by
    intro k hk
    have hmk := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    have hj : k - m ≤ n - m := Nat.sub_le_sub_right hkn m
    have hmj : m + (k - m) = k := Nat.add_sub_cancel' hmk
    have hbx : H k ω x ≤ H m ω z + α * ((k - m : ℕ) : ℝ) * Real.log 2 + u := by
      have := hbarj (k - m) hj
      rwa [hmj] at this
    have hbz : H k ω z ≤ H m ω z + α * ((k - m : ℕ) : ℝ) * Real.log 2 + a0 * m := by
      have := hHzj (k - m) hj
      rwa [hmj] at this
    have ha0m : 0 ≤ a0 * m := by positivity
    have hγk : 0 ≤ γ/2 * k := by positivity
    have hne : ((H k ω) '' (tube A k {x} ∪ tube A k {z})).Nonempty :=
      ⟨H k ω x, mem_image_of_mem _ (mem_union_left _ (mem_tube_singleton_self hAnn k x))⟩
    by_cases hkn' : k = n
    · subst hkn'
      simp only [hSdef, if_true]
      have hneY : ((Y k ω) '' (tube A k {x} ∪ tube A k {z})).Nonempty :=
        ⟨Y k ω x, mem_image_of_mem _ (mem_union_left _ (mem_tube_singleton_self hAnn k x))⟩
      apply csSup_le hneY
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with hy | hy
      · have hyR := (hbuf z hz y (hbufx k hmk y hy)).2
        have h1 := hres_at y hyR
        have h2 := hosc_at k hk x y hy hxR hyR
        linarith
      · have hyR := (hbuf z hz y (hbufz k hmk y hy)).2
        have h1 := hres_at y hyR
        have h2 := hosc_at k hk z y hy hzR hyR
        linarith
    · simp only [hSdef, hkn', if_false]
      apply csSup_le hne
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with hy | hy
      · have hyR := (hbuf z hz y (hbufx k hmk y hy)).2
        have h2 := hosc_at k hk x y hy hxR hyR
        linarith
      · have hyR := (hbuf z hz y (hbufz k hmk y hy)).2
        have h2 := hosc_at k hk z y hy hzR hyR
        linarith
  have hHzle : H m ω z ≤ a0 * m := (le_abs_self _).trans hHz
  have hsum := tame_chain_sum_le (ξ := ξ) (Q := Q) (α := α) (ε := ε) (γ := γ) (a0 := a0)
    (u := u) (C := Cc) hmn hξ hCc.le hd0 hHzle S hS
  -- rewrite the chain in terms of `S`
  have hchainS : Cc * (∑ k ∈ Finset.Ico m n,
      (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
        (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {z}))) +
      (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
        (ξ * sSup ((Y n ω) '' (tube A n {x} ∪ tube A n {z})))) =
      Cc * (∑ k ∈ Finset.Ico m n, (2:ℝ)^(-(ξ*Q-ε)*k) * Real.exp (ξ * S k) +
        (2:ℝ)^(-(ξ*Q-ε)*n) * Real.exp (ξ * S n)) := by
    congr 2
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ n := (Finset.mem_Ico.mp hk).2.ne
      simp only [hSdef, this, if_false]
    · simp only [hSdef, if_true]
  rw [hchainS] at hch
  -- final comparison
  have hBn := hBpos n
  have hdiv := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hBn).ne'
    ENNReal.ofReal_ne_top).mp hch
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_mul (by
    have := hsum; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hKθm : Kθ ≤ Real.exp (ε1/2 * m) := hM3 m hm3
  have h3θ : ε*Real.log 2 + ξ*γ + 2*ξ*a0 = 3*θ := by rw [hεl, hξγ, hξa0]; ring
  calc Cc * (∑ k ∈ Finset.Ico m n, (2:ℝ)^(-(ξ*Q-ε)*k) * Real.exp (ξ * S k) +
        (2:ℝ)^(-(ξ*Q-ε)*n) * Real.exp (ξ * S n)) * B n
      ≤ (Kθ * Real.exp (ξ*u) *
          Real.exp (-(ξ*Q*Real.log 2)*m + (ε*Real.log 2 + ξ*γ + 2*ξ*a0)*m)) * B n :=
        mul_le_mul_of_nonneg_right hsum hBn.le
    _ ≤ (Real.exp (ε1/2 * m) * Real.exp (ξ*u) *
          Real.exp (-(ξ*Q*Real.log 2)*m + (3*θ)*m)) * B n := by
        rw [h3θ]; gcongr
    _ ≤ B n * Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u) := by
        rw [mul_comm _ (B n)]
        apply mul_le_mul_of_nonneg_left _ hBn.le
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.combinedEnvelope_tame_attachment
