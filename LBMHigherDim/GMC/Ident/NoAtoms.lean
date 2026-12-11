import LBMHigherDim.GMC.Ident.SecondMoment

/-!
# No atoms for the canonical GMC, `L²` phase (blueprint L1, Theorem L1.7 (iii))

With `b_{z,ρ}` a continuous bump (`= 1` on `B̄(z,ρ)`, `= 0` off `B(z,2ρ)`) and `s = B̄(0,R+3)`:
* for every atom `x₀ ∈ B̄(0,R)`: `|B̄(0,ρ)| Ψ{x₀}² ≤ ∫_{B̄(0,R+1)} (∫_s b_{z,ρ} dΨ)² dz` (`b_{z,ρ}(x₀) = 1` for `z ∈ B̄(x₀,ρ)`);
* `E (∫ b_{z,ρ} dΨ)² ≤ C ∬ b b |x−y|^{−β²} ≤ C |B̄(0,2ρ)| J(4ρ)`, `J(r) = ∫_{B̄(0,r)} |u|^{−β²} du → 0`
  (`IsNormalizedLGF.lintegral_sq_canonGMC_le`, file `SecondMoment.lean`).
Dividing by `|B̄(0,ρ)|` (`|B̄(0,2ρ)| = 2^d |B̄(0,ρ)|`) and Fatou along `ρ_k ↓ 0` give a.s. `Ψ{x₀} = 0` for all `x₀`. This is the
blueprint's partition argument with a continuous family of centres in place of partitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- The bump `b_{z,ρ}(x) = max 0 (min 1 (2 − |x − z|/ρ))`. -/
noncomputable def bumpFn (ρ : ℝ) (z x : Rd d) : ℝ := max 0 (min 1 (2 - ‖x - z‖ / ρ))

theorem continuous_bumpFn (ρ : ℝ) : Continuous fun p : Rd d × Rd d => bumpFn ρ p.1 p.2 := by
  unfold bumpFn
  fun_prop

theorem continuous_bumpFn_right (ρ : ℝ) (z : Rd d) : Continuous (bumpFn ρ z) := by
  unfold bumpFn
  fun_prop

theorem bumpFn_nonneg (ρ : ℝ) (z x : Rd d) : 0 ≤ bumpFn ρ z x := le_max_left _ _

theorem bumpFn_le_one (ρ : ℝ) (z x : Rd d) : bumpFn ρ z x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem bumpFn_eq_one {ρ : ℝ} (hρ : 0 < ρ) {z x : Rd d} (h : ‖x - z‖ ≤ ρ) : bumpFn ρ z x = 1 := by
  unfold bumpFn
  have : ‖x - z‖ / ρ ≤ 1 := (div_le_one hρ).2 h
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem norm_sub_lt_of_bumpFn_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {z x : Rd d} (h : bumpFn ρ z x ≠ 0) :
    ‖x - z‖ < 2 * ρ := by
  by_contra hc
  push_neg at hc
  apply h
  unfold bumpFn
  have : 2 ≤ ‖x - z‖ / ρ := (le_div_iff₀ hρ).2 (by linarith)
  rw [max_eq_left (min_le_of_right_le (by linarith))]

theorem hasCompactSupport_bumpFn {ρ : ℝ} (hρ : 0 < ρ) (z : Rd d) : HasCompactSupport (bumpFn ρ z) :=
  HasCompactSupport.intro (isCompact_closedBall z (2 * ρ)) fun x hx => by
    by_contra h
    exact hx (mem_closedBall.2 ((dist_eq_norm x z).symm ▸ (norm_sub_lt_of_bumpFn_ne_zero hρ h).le))

/-- `J(r) = ∫_{B̄(0,r)} |u|^{−κ} du`. -/
noncomputable def rzBall (d : ℕ) (κ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : Rd d, (closedBall (0 : Rd d) r).indicator (fun u => ENNReal.ofReal (rz κ u)) u

theorem tendsto_rzBall (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) :
    Tendsto (fun k : ℕ => rzBall d κ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have hfin : ∫⁻ u : Rd d, (closedBall (0 : Rd d) 1).indicator (fun u => ENNReal.ofReal (rz κ u)) u ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_closedBall]
    exact ((integrableOn_rz hd hκ 1).lintegral_lt_top).ne
  have h0 : (0 : ℝ≥0∞) = ∫⁻ u : Rd d, (0 : ℝ≥0∞) := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence _ (fun k => (Measurable.ennreal_ofReal
    (measurable_rz κ)).indicator measurableSet_closedBall) (fun k => ae_of_all _ fun u => ?_) hfin ?_
  · refine indicator_le_indicator_of_subset (closedBall_subset_closedBall ?_) (fun _ => bot_le) u
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · filter_upwards [ae_ne_point hd (0 : Rd d)] with u hu
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos))] with k hk
    rw [indicator_of_notMem]
    simp only [mem_closedBall, dist_zero_right, not_le]
    exact hk

/-- The deterministic double integral of two bumps against `|x − y|^{−κ}`. -/
theorem lintegral_bumpFn_rz_le {ρ : ℝ} (hρ : 0 < ρ) (κ : ℝ) (z : Rd d) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bumpFn ρ z x) * ENNReal.ofReal (bumpFn ρ z y) * ENNReal.ofReal (rz κ (x - y)) ≤
      volume (closedBall z (2 * ρ)) * rzBall d κ (4 * ρ) := by
  set F : Rd d → ℝ≥0∞ := (closedBall (0 : Rd d) (4 * ρ)).indicator fun u => ENNReal.ofReal (rz κ u)
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (bumpFn ρ z x) * ENNReal.ofReal (bumpFn ρ z y) *
      ENNReal.ofReal (rz κ (x - y)) ≤ (closedBall z (2 * ρ)).indicator (fun _ => rzBall d κ (4 * ρ)) x := by
    intro x
    by_cases hx : bumpFn ρ z x = 0
    · simp [hx]
    have hxz := norm_sub_lt_of_bumpFn_ne_zero hρ hx
    rw [indicator_of_mem (mem_closedBall.2 ((dist_eq_norm x z).symm ▸ hxz.le)), rzBall]
    rw [← lintegral_sub_left_eq_self F x]
    refine lintegral_mono fun y => ?_
    by_cases hy : bumpFn ρ z y = 0
    · simp [hy]
    have hyz := norm_sub_lt_of_bumpFn_ne_zero hρ hy
    have hxy : ‖x - y‖ ≤ 4 * ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub x z y
      rw [norm_sub_rev z y] at this
      linarith
    simp only [F]
    rw [indicator_of_mem (mem_closedBall.2 ((dist_zero_right (x - y)).symm ▸ hxy))]
    calc ENNReal.ofReal (bumpFn ρ z x) * ENNReal.ofReal (bumpFn ρ z y) * ENNReal.ofReal (rz κ (x - y))
        ≤ 1 * 1 * ENNReal.ofReal (rz κ (x - y)) := by
          gcongr <;> exact ENNReal.ofReal_le_one.2 (bumpFn_le_one ρ z _)
      _ = ENNReal.ofReal (rz κ (x - y)) := by ring
  refine (lintegral_mono hin).trans ?_
  rw [lintegral_indicator_const measurableSet_closedBall]
  rw [mul_comm]

theorem ofReal_setIntegral_bumpFn {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] (ρ : ℝ) (z : Rd d) (R : ℝ) :
    ENNReal.ofReal (∫ x in closedBall (0 : Rd d) R, bumpFn ρ z x ∂μ) =
      ∫⁻ x in closedBall (0 : Rd d) R, ENNReal.ofReal (bumpFn ρ z x) ∂μ := by
  have hc : ContinuousOn (bumpFn ρ z) (closedBall (0 : Rd d) R) := (continuous_bumpFn_right ρ z).continuousOn
  exact ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_compact (isCompact_closedBall 0 R))
    (ae_of_all _ (bumpFn_nonneg ρ z))

theorem volume_closedBall_eq (x : Rd d) (r : ℝ) :
    volume (closedBall x r) = volume (closedBall (0 : Rd d) r) := by
  have e : closedBall x r = (fun y => y + -x) ⁻¹' closedBall (0 : Rd d) r := by
    ext y
    simp [dist_eq_norm, sub_eq_add_neg]
  rw [e, measure_preimage_add_right]

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Theorem L1.7 (iii), no atoms, `L²` phase**: a.s. the canonical GMC has no atoms (`d ≥ 2`, `β² < d`). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.ae_canonGMC_singleton_eq_zero_of_sq_lt (hH : IsNormalizedLGF h P)
    (hd : 2 ≤ d) {β : ℝ} (hβ : β ^ 2 < d) : ∀ᵐ ω ∂P, ∀ x : Rd d, canonGMC β (h ω) {x} = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd hH
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd β (h ω)
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hC.measurable
  suffices H : ∀ Rn : ℕ, ∀ᵐ ω ∂P, ∀ x : Rd d, ‖x‖ ≤ Rn → canonGMC β (h ω) {x} = 0 by
    filter_upwards [ae_all_iff.2 H] with ω hω x
    exact hω ⌈‖x‖⌉₊ x (Nat.le_ceil _)
  intro Rn
  set R : ℝ := (Rn : ℝ) with hRdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg Rn
  set s : Set (Rd d) := closedBall 0 (R + 3) with hs
  set B : Set (Rd d) := closedBall 0 (R + 1) with hB
  set ρs : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1)) with hρsdef
  have hρpos : ∀ k, 0 < ρs k := fun k => by simp only [hρsdef]; positivity
  have hρ1 : ∀ k, ρs k ≤ 1 := fun k => by
    simp only [hρsdef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h4ρ : ∀ k, 4 * ρs k = 1 / ((k : ℝ) + 1) := fun k => by
    simp only [hρsdef]
    field_simp
  set Gr : ℕ → Ω → Rd d → ℝ := fun k ω z => ∫ x in s, bumpFn (ρs k) z x ∂(canonGMC β (h ω)) with hGr
  have hGr_meas : ∀ k, Measurable fun p : Ω × Rd d => Gr k p.1 p.2 := by
    intro k
    have hcont : ∀ ω, Continuous fun z => Gr k ω z := fun ω => by
      haveI := hlf ω
      exact continuous_parametric_integral_of_continuous (μ := canonGMC β (h ω))
        (f := fun z x => bumpFn (ρs k) z x) (continuous_bumpFn _) (isCompact_closedBall 0 (R + 3))
    have hmeas : ∀ z, Measurable fun ω => Gr k ω z := fun z => by
      have hc : Measurable fun x => ENNReal.ofReal (bumpFn (ρs k) z x) :=
        (continuous_bumpFn_right (ρs k) z).measurable.ennreal_ofReal
      have e : (fun ω => Gr k ω z) = fun ω =>
          (∫⁻ x, s.indicator (fun x => ENNReal.ofReal (bumpFn (ρs k) z x)) x ∂(canonGMC β (h ω))).toReal := by
        funext ω
        haveI := hlf ω
        rw [lintegral_indicator measurableSet_closedBall, ← ofReal_setIntegral_bumpFn,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ => bumpFn_nonneg _ _ _)]
      rw [e]
      exact ((Measure.measurable_lintegral (hc.indicator measurableSet_closedBall)).comp hΨm).ennreal_toReal
    have h1 : Measurable fun p : Rd d × Ω => Gr k p.2 p.1 :=
      measurable_uncurry_of_continuous_of_measurable (u := fun z ω => Gr k ω z) hcont hmeas
    exact Measurable.comp (g := fun p : Rd d × Ω => Gr k p.2 p.1) (f := fun p : Ω × Rd d => (p.2, p.1)) h1
      measurable_swap
  set Y : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ z in B, ENNReal.ofReal (Gr k ω z) ^ 2 with hY
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    Measurable.lintegral_prod_right' (f := fun p : Ω × Rd d => ENNReal.ofReal (Gr k p.1 p.2) ^ 2)
      ((hGr_meas k).ennreal_ofReal.pow_const 2)
  set V : ℕ → ℝ≥0∞ := fun k => volume (closedBall (0 : Rd d) (ρs k)) with hV
  have hV0 : ∀ k, V k ≠ 0 := fun k => (measure_closedBall_pos volume 0 (hρpos k)).ne'
  have hVtop : ∀ k, V k ≠ ⊤ := fun k => measure_closedBall_lt_top.ne
  -- lower bound
  have hlow : ∀ k ω (x : Rd d), ‖x‖ ≤ R → canonGMC β (h ω) {x} ^ 2 ≤ Y k ω / V k := by
    intro k ω x hx
    haveI := hlf ω
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hV0 k)) (Or.inl (hVtop k))]
    have hsub : closedBall x (ρs k) ⊆ B := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have := norm_le_insert' z x
      have h2 := hρ1 k
      rw [sub_zero]
      linarith [norm_sub_rev z x]
    have hkey : ∀ z ∈ closedBall x (ρs k), canonGMC β (h ω) {x} ≤ ENNReal.ofReal (Gr k ω z) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hxs : x ∈ s := by
        rw [hs, mem_closedBall, dist_zero_right]
        linarith
      simp only [hGr]
      rw [ofReal_setIntegral_bumpFn]
      calc canonGMC β (h ω) {x} = ENNReal.ofReal (bumpFn (ρs k) z x) * canonGMC β (h ω) {x} := by
            rw [bumpFn_eq_one (hρpos k) (by rw [norm_sub_rev]; exact hz), ENNReal.ofReal_one, one_mul]
        _ = ∫⁻ y in {x}, ENNReal.ofReal (bumpFn (ρs k) z y) ∂(canonGMC β (h ω)) :=
            (lintegral_singleton (μ := canonGMC β (h ω)) (fun y => ENNReal.ofReal (bumpFn (ρs k) z y)) x).symm
        _ ≤ _ := lintegral_mono_set (singleton_subset_iff.2 hxs)
    calc canonGMC β (h ω) {x} ^ 2 * V k = ∫⁻ z in closedBall x (ρs k), canonGMC β (h ω) {x} ^ 2 := by
          rw [setLIntegral_const, volume_closedBall_eq x (ρs k), mul_comm]
      _ ≤ ∫⁻ z in closedBall x (ρs k), ENNReal.ofReal (Gr k ω z) ^ 2 :=
          setLIntegral_mono' measurableSet_closedBall fun z hz => pow_le_pow_left₀ bot_le (hkey z hz) 2
      _ ≤ Y k ω := lintegral_mono_set hsub
  -- expectation bound
  set cst : ℝ≥0∞ := ENNReal.ofReal (cAK d β (R + 3)) with hcst
  have hE : ∀ k, ∫⁻ ω, Y k ω ∂P ≤
      volume B * (cst * (volume (closedBall (0 : Rd d) (2 * ρs k)) * rzBall d (β ^ 2) (4 * ρs k))) := by
    intro k
    simp only [hY]
    rw [lintegral_lintegral_swap ((hGr_meas k).ennreal_ofReal.pow_const 2).aemeasurable]
    refine (setLIntegral_mono' measurableSet_closedBall fun z hz => ?_).trans (setLIntegral_const _ _).le
      |>.trans (le_of_eq (mul_comm _ _))
    rw [mem_closedBall, dist_zero_right] at hz
    have hc : Continuous fun x => bumpFn (ρs k) z x := continuous_bumpFn_right (ρs k) z
    have hbnd : ∀ x, bumpFn (ρs k) z x ≠ 0 → ‖x‖ ≤ R + 3 := fun x hx => by
      have h1 := norm_sub_lt_of_bumpFn_ne_zero (hρpos k) hx
      have h2 := norm_le_insert' x z
      have h3 := hρ1 k
      linarith
    have hsm := hH.lintegral_sq_canonGMC_le hd hβ hc (hasCompactSupport_bumpFn (hρpos k) z)
      (bumpFn_nonneg _ z) hbnd
    calc ∫⁻ ω, ENNReal.ofReal (Gr k ω z) ^ 2 ∂P
        ≤ ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (bumpFn (ρs k) z x) ∂(canonGMC β (h ω))) ^ 2 ∂P := by
          refine lintegral_mono fun ω => pow_le_pow_left₀ bot_le ?_ 2
          haveI := hlf ω
          simp only [hGr]
          rw [ofReal_setIntegral_bumpFn]
          exact setLIntegral_le_lintegral _ _
      _ ≤ _ := hsm
      _ ≤ cst * (volume (closedBall (0 : Rd d) (2 * ρs k)) * rzBall d (β ^ 2) (4 * ρs k)) := by
          rw [← volume_closedBall_eq z (2 * ρs k)]
          gcongr
          exact lintegral_bumpFn_rz_le (hρpos k) _ z
  have hvol2 : ∀ k, volume (closedBall (0 : Rd d) (2 * ρs k)) = ENNReal.ofReal (2 ^ d) * V k := by
    intro k
    simp only [hV]
    rw [Measure.addHaar_closedBall volume 0 (by linarith [hρpos k]),
      Measure.addHaar_closedBall volume 0 (hρpos k).le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [finrank_euclideanSpace_fin]
    ring
  have hEZ : ∀ k, ∫⁻ ω, Y k ω / V k ∂P ≤
      volume B * cst * ENNReal.ofReal (2 ^ d) * rzBall d (β ^ 2) (1 / ((k : ℝ) + 1)) := by
    intro k
    have ediv : ∀ ω, Y k ω / V k = Y k ω * (V k)⁻¹ := fun ω => div_eq_mul_inv _ _
    simp_rw [ediv]
    rw [lintegral_mul_const _ (hYm k)]
    calc (∫⁻ ω, Y k ω ∂P) * (V k)⁻¹
        ≤ volume B * (cst * (ENNReal.ofReal (2 ^ d) * V k * rzBall d (β ^ 2) (4 * ρs k))) * (V k)⁻¹ := by
          rw [← hvol2 k]
          gcongr
          exact hE k
      _ = volume B * cst * ENNReal.ofReal (2 ^ d) * rzBall d (β ^ 2) (4 * ρs k) * (V k * (V k)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (hV0 k) (hVtop k), mul_one, h4ρ]
  have hlimE : Tendsto (fun k : ℕ => volume B * cst * ENNReal.ofReal (2 ^ d) * rzBall d (β ^ 2) (1 / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hfin : volume B * cst * ENNReal.ofReal (2 ^ d) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have := ENNReal.Tendsto.const_mul (tendsto_rzBall hd1 hβ) (Or.inr hfin)
    simpa using this
  have hliminf : ∫⁻ ω, liminf (fun k => Y k ω / V k) atTop ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ ω, liminf (fun k => Y k ω / V k) atTop ∂P ≤ liminf (fun k => ∫⁻ ω, Y k ω / V k ∂P) atTop :=
          lintegral_liminf_le (f := fun k ω => Y k ω / V k) fun k => (hYm k).div_const _
      _ ≤ liminf (fun k : ℕ => volume B * cst * ENNReal.ofReal (2 ^ d) * rzBall d (β ^ 2) (1 / ((k : ℝ) + 1)))
          atTop := liminf_le_liminf (Eventually.of_forall hEZ)
      _ = 0 := hlimE.liminf_eq
  have hae0 : ∀ᵐ ω ∂P, liminf (fun k => Y k ω / V k) atTop = 0 :=
    (lintegral_eq_zero_iff (Measurable.liminf fun k => (hYm k).div_const _)).1 hliminf
  filter_upwards [hae0] with ω hω x hx
  have h1 : canonGMC β (h ω) {x} ^ 2 ≤ liminf (fun k => Y k ω / V k) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => hlow k ω x hx)
  rw [hω] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 bot_le)

end Normalized

/-- **The named input (N3), Theorem L1.7 (iii), `L²` phase**: for `d ≥ 2` and `α² < d`, a.s. `Ψ_α(h)` has no atoms. -/
theorem canonNoAtomsInput_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonNoAtomsInput.{u} d α :=
  fun hh => hh.ae_canonGMC_singleton_eq_zero_of_sq_lt hd hα

end LBMHigherDim
