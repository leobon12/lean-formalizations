import PositiveQMetric.S04.Discharges

/-!
# SV-04.15 uniformly over buffered families

Lemma 4.5, (4.10), paper pp. 21–22, source text lines 1113–1172; blueprint SV-04.15:
"For a family, all route/tube/core constants were chosen from its common quantitative data,
so the bound is uniform." This file makes that explicit: the constant of
`point_moment_upper_of_mesh` depends on a buffered point geometry only through its working
radius `R`, its clearance `β` and an upper bound `L` on its Euclidean (zero-field) distance.

* `eventually_fits_uniform`: the depth `j₀` of `BufferedPointGeometry.eventually_fits`
  depends only on `β`.
* `point_moment_upper_of_mesh_uniform`, `point_moment_upper_source_uniform` (no named input).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The fitting depth of a buffered point geometry depends only on its clearance. -/
theorem eventually_fits_uniform {d : ℕ} {A : ℝ}
    (hA : 0 ≤ A) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (ρ : Mollifier d)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {β : ℝ} (hβ : 0 < β) :
    ∃ j₀ : ℕ, ∀ G : BufferedPointGeometry d, G.β = β → ∀ r : ℕ, j₀ ≤ r →
      cbox G.x (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      cbox G.y (4 * (1 + (r : ℝ)) ^ 2 * rscale r) ⊆ G.V ∧
      (∀ w ∈ G.V, obox w ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ⊆ G.U) ∧
      (∀ j, r ≤ j → tube A j {G.x} ⊆ G.U ∩ cbox 0 G.R ∧ tube A j {G.y} ⊆ G.U ∩ cbox 0 G.R) ∧
      (∀ n, edgeMollifierBuffer ρ n G.U ⊆ cbox 0 (G.R + Rρ)) := by
  -- the polynomial-times-dyadic radius tends to zero
  have hlim : Filter.Tendsto (fun m : ℕ => (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num))
    have h2 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (show |(2 : ℝ)⁻¹| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)))
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num))
    have hsum := ((h.add (h2.const_mul 2)).add h0).const_mul (A + 8)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun m => ?_)
    simp only [rscale, pow_one]
    ring
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds hβ))
  refine ⟨j₀, fun G hGβ r hr => ?_⟩
  subst hGβ
  have hrad : ∀ m, j₀ ≤ m → (A + 8) * (1 + (m : ℝ)) ^ 2 * rscale m < G.β := fun m hm => hj₀ m hm
  have hpow : ∀ m : ℕ, 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m; positivity
  have hone : ∀ m : ℕ, rscale m ≤ (1 + (m : ℝ)) ^ 2 * rscale m := fun m => by
    have := rscale_pos m
    have : (1 : ℝ) ≤ (1 + (m : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have h4 : 4 * (1 + (r : ℝ)) ^ 2 * rscale r ≤ G.β := by
    have := hrad r hr; have := hpow r; nlinarith
  refine ⟨(HigherDimLQGMetric.DGZ.cbox_mono (h4)).trans G.x_box, (HigherDimLQGMetric.DGZ.cbox_mono h4).trans G.y_box, ?_, ?_, ?_⟩
  · intro w hw z hz
    apply G.buffer w hw
    intro i
    have hzi := (hz i).le
    have hb : ((((2 * (1 + r) ^ 2 : ℕ) : ℝ) + 4) * rscale r) ≤ G.β := by
      have := hrad r hr; have := hpow r; have := hone r
      push_cast
      nlinarith
    linarith
  · intro j hj
    have hrad' : A * (1 + (j : ℝ)) ^ 2 * rscale j ≤ G.β := by
      have := hrad j (hr.trans hj); have := hpow j; nlinarith
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.x hz)
      exact ⟨G.buffer G.x G.x_mem_V hz', G.U_sub (G.buffer G.x G.x_mem_V hz')⟩
    · have hz' := HigherDimLQGMetric.DGZ.cbox_mono hrad' (tube_singleton_subset_cbox hA j G.y hz)
      exact ⟨G.buffer G.y G.y_mem_V hz', G.U_sub (G.buffer G.y G.y_mem_V hz')⟩
  · intro n z hz
    simp only [edgeMollifierBuffer, mem_iUnion] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have h1 := mollifierTest_tsupport_subset ρ hρ n u hzu
    have h2 := G.U_sub hu
    have hr1 : rscale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
    have : Rρ * rscale n ≤ Rρ := by nlinarith
    calc |z i| ≤ |z i - u i| + |u i| := by
          have := abs_sub_abs_le_abs_sub (z i) (u i); linarith
      _ ≤ Rρ + G.R := by linarith
      _ = G.R + Rρ := by ring


/-- SV-04.15 with a constant uniform over buffered geometries with common `R, β, L`. -/
theorem point_moment_upper_of_mesh_uniform {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (hX : ∀ t, Measurable (X t)) {Rρ : ℝ}
    (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hHs : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun z ω => H k ω z))
    (hXloc : E21LocalSupMomentInput P (fun k z ω => H k ω z) (fun k z ω => X k ω z))
    (hXglob : E21TerminalGlobalSupInput P (fun k z ω => X k ω z))
    {ξ : ℝ} (hξ : 0 < ξ) {R β L : ℝ} (hR : 0 < R) (hβ : 0 < β) (hL : 0 ≤ L)
    (hmesh0 : ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) R) M n) ∧
        (P (sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) R) M n,
          ω ∈ regularSplitEvent P ρ H X F ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (cbox (0 : Space d) R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (cbox (0 : Space d) R) n m v}
              (B * (1 + m) ^ 2)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      IsBoundedUnder (· ≤ ·) atTop
        (fun m : ℕ => Real.log (pointQuantile P (fun k => X k) ξ q m) / Real.log 2 / m) →
      0 < 1 + upperPointExponent P (fun k => X k) ξ q →
      ∀ p : ℝ, 0 < p → p < 2 * (1 + upperPointExponent P (fun k => X k) ξ q) / ξ ^ 2 →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ G : BufferedPointGeometry d, G.R = R → G.β = β →
        IsPreconnected G.V → lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y ≤ L → ∀ n : ℕ,
        ∫⁻ ω, weightedDistanceIn ξ (X n ω) G.U G.x G.y ^ p ∂P ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (p * (upperPointExponent P (fun k => X k) ξ q + δ) * n)) := by
  have hd0 : 0 < d := by omega
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨q₀, cm, Cm, B, hq₀, hq₀1, hcm, hCm, hB, hmesh⟩ := hmesh0
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hbdd hγ p hp hpQ δ hδ => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  set γ := upperPointExponent P (fun k => X k) ξ q with hγdef
  set b := pointQuantile P (fun k => X k) ξ q with hbdef
  have hbpos : ∀ m, 0 < b m := point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1
  obtain ⟨Cb, hCb, hgrowth0⟩ := exists_pow_growth_of_limsup hbpos hbdd hδ
  set κ : ℝ := 1 + γ + δ with hκdef
  have hκ : 0 < κ := by linarith
  have hgrowth : ∀ m : ℕ, b m ≤ Cb * (2 : ℝ) ^ ((κ - 1) * m) := by
    intro m
    have h := hgrowth0 m
    have he : κ - 1 = γ + δ := by rw [hκdef]; ring
    rw [he]
    exact h
  set A := rawTubeConstant Rρ with hAdef
  have hA0 : 0 < A := by rw [hAdef]; unfold rawTubeConstant; linarith
  obtain ⟨j₀, hfits⟩ := eventually_fits_uniform (d := d) hA0.le hRρ ρ hρ hβ
  -- the events and the selected depth
  let E' : ℕ → ℕ → Set Ω := fun n j =>
    if j ≤ n then sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 R) j n else univ
  have hE'm : ∀ n j, MeasurableSet (E' n j) := by
    intro n j
    by_cases hjn : j ≤ n
    · simp only [E', hjn, if_true]; exact (hmesh ξ q hq hq1 j n hjn).1
    · simp only [E', hjn, if_false]; exact MeasurableSet.univ
  let M : ℕ → Ω → ℕ := fun n => firstGoodDepth j₀ n (E' n)
  have hMm : ∀ n, Measurable (M n) := fun n => measurable_firstGoodDepth j₀ n (hE'm n)
  -- Gaussian failure bound and the depth tail
  obtain ⟨C₁, hC₁, hser⟩ := mesh_series_gaussian d hcm
  obtain ⟨C₀, hC₀, hweight⟩ := gaussian_le_goodDepth_weight (c := cm) (C := Cm * C₁) hcm
    (by positivity) (j₀ + 1)
  have htail : ∀ n j : ℕ, P {ω | j ≤ M n ω} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(cm / 8) * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))) := by
    intro n j
    have hw := hweight j
    by_cases hjJ : j ≤ j₀ + 1
    · rw [if_pos hjJ] at hw
      exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw)
    · rw [if_neg hjJ] at hw
      by_cases hjn : n + 1 < j
      · have hempty : {ω | j ≤ M n ω} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro ω hω
          have := firstGoodDepth_le_succ j₀ n (E' n) ω
          simp only [mem_setOf_eq] at hω
          change j ≤ firstGoodDepth j₀ n (E' n) ω at hω
          omega
        rw [hempty, measure_empty]; exact bot_le
      · push Not at hjn
        have hj1n : j - 1 ≤ n := by omega
        have hsub : {ω | j ≤ M n ω} ⊆ (E' n (j - 1))ᶜ := by
          intro ω hω
          have h := firstGoodDepth_tail_subset (E := E' n) (j₀ := j₀) (n := n) (j := j - 1)
            (by omega) hj1n
          apply h
          simp only [mem_setOf_eq] at hω ⊢
          change j ≤ firstGoodDepth j₀ n (E' n) ω at hω
          omega
        have hE : E' n (j - 1) = sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 R) (j - 1) n := by
          simp only [E', hj1n, if_true]
        rw [hE] at hsub
        have hm := (hmesh ξ q hq hq1 (j - 1) n hj1n).2.1
        have hs := hser (j - 1 - 1)
        have hcast : ((j - 1 - 1 : ℕ) : ℝ) = (j : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast] at hs
        have hbound : (P (sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 R) (j - 1) n)ᶜ).toReal ≤
            Cm * C₁ * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2) := by
          calc _ ≤ _ := hm
            _ ≤ Cm * (C₁ * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2)) :=
                mul_le_mul_of_nonneg_left hs hCm.le
            _ = _ := by ring
        have hP : P (sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 R) (j - 1) n)ᶜ ≤
            ENNReal.ofReal (Cm * C₁ * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2)) :=
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hbound
        exact (measure_mono hsub).trans (hP.trans (ENNReal.ofReal_le_ofReal hw))
  -- the normalization
  set sn : ℕ → ℝ := fun n => (2 : ℝ) ^ ((κ - 1) * n) with hsndef
  have hsn0 : ∀ n, 0 < sn n := fun n => by positivity
  -- (a) endpoint series
  set Q : ℝ := (1 + γ) / ξ with hQdef
  have hξQ : ξ * Q + δ = κ := by rw [hQdef, hκdef]; field_simp
  have hpQ' : p < 2 * Q / ξ := by
    rw [hQdef, show 2 * ((1 + γ) / ξ) / ξ = 2 * (1 + γ) / ξ ^ 2 by field_simp]; exact hpQ
  obtain ⟨Kser, hKser, hseries⟩ := sharp_endpoint_series_moment_bound K (ξ := ξ) (Q := Q)
    (p := p) (δ := δ) (A := A) (t := 2) (a := ((2 * d : ℕ) : ℝ)) hξ hp hpQ' hδ hA0
    (by norm_num) (by positivity)
  have hSx : ∀ x : Space d, ∫⁻ ω, endpointSeries H ξ κ A x ω ^ p ∂P ≤ ENNReal.ofReal Kser := by
    intro x
    have h := hseries hW (H := fun k z ω => H k ω z) hHs x
    convert h using 4 with ω
    unfold endpointSeries
    congr 1
    funext k
    rw [Real.rpow_natCast, hξQ, rscale_eq_rpow, show (1 + (k : ℝ)) ^ (2 : ℝ) = (1 + (k : ℝ)) ^ 2
      from Real.rpow_two _]
    congr 3
    ring
  have hSmeas : ∀ x : Space d, AEMeasurable (endpointSeries H ξ κ A x) P := by
    intro x
    unfold endpointSeries
    exact AEMeasurable.ennreal_tsum fun k => ((ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_iSup_box (H k) (hHs k).measurable x
        (mul_nonneg (mul_nonneg hA0.le (by positivity)) (rscale_pos k).le)).const_mul ξ))).const_mul
          _).aemeasurable
  -- (b) terminal terms
  have hVxy : Bornology.IsBounded (cbox (0 : Space d) R) := (HigherDimLQGMetric.DGZ.isCompact_cbox 0 R).isBounded
  obtain ⟨Ct, bt, hCt, hbt, hterm⟩ := hXloc (p * ξ) (by positivity) A hA0 2 (by norm_num)
    (cbox (0 : Space d) R) hVxy
  set ε : ℝ := p * κ - p ^ 2 * ξ ^ 2 / 2 with hεdef
  have hε : 0 < ε := by
    have h1 : p * ξ ^ 2 / 2 < 1 + γ := by
      have hξ2 : 0 < ξ ^ 2 := by positivity
      have := (lt_div_iff₀ hξ2).mp (by simpa [mul_comm] using hpQ)
      nlinarith
    have h2 : p * ξ ^ 2 / 2 < κ := by rw [hκdef]; linarith
    rw [hεdef]
    have := mul_lt_mul_of_pos_left h2 hp
    nlinarith
  obtain ⟨Cpoly, hCpoly, hpoly⟩ := s04_polynomial_le_dyadic ⌈2 * d * p + bt⌉₊ hε
  set Kterm : ℝ := Ct * Cpoly with hKterm
  have hT : ∀ x ∈ cbox (0 : Space d) R, ∀ n : ℕ,
      ∫⁻ ω, terminalTerm X ξ κ A x n ω ^ p ∂P ≤ ENNReal.ofReal Kterm := by
    intro x hx n
    obtain ⟨-, hint, hle⟩ := hterm n x hx
    set g : ℝ := (1 + (n : ℝ)) ^ (2 * d) * (2 : ℝ) ^ (-(κ * n)) with hgdef
    have hg : 0 ≤ g := by positivity
    have hbox : (A * (1 + (n : ℝ)) ^ (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) =
        A * (1 + (n : ℝ)) ^ 2 * rscale n := by
      rw [Real.rpow_two, rscale_eq_rpow]
    have hpow : ∀ ω, (ENNReal.ofReal (Real.exp (ξ * ⨆ z : Osc.box x (A * (1 + (n : ℝ)) ^ 2 *
        rscale n), X n ω z))) ^ p = ENNReal.ofReal (Real.exp (p * ξ * ⨆ z : Osc.box x
          (A * (1 + (n : ℝ)) ^ 2 * rscale n), X n ω z)) := by
      intro ω
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul]
      congr 2; ring
    unfold terminalTerm
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpow]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    rw [hbox] at hint hle
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall
      fun ω => (Real.exp_pos _).le), ENNReal.ofReal_rpow_of_nonneg hg hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hint0 : 0 ≤ ∫ ω, Real.exp (p * ξ * ⨆ z : Osc.box x (A * (1 + (n : ℝ)) ^ 2 * rscale n),
        X n ω z) ∂P := integral_nonneg fun ω => (Real.exp_pos _).le
    calc g ^ p * ∫ ω, Real.exp (p * ξ * ⨆ z : Osc.box x (A * (1 + (n : ℝ)) ^ 2 * rscale n),
          X n ω z) ∂P
        ≤ g ^ p * (Ct * (1 + (n : ℝ)) ^ bt * (2 : ℝ) ^ ((p * ξ) ^ 2 * (n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Ct * ((1 + (n : ℝ)) ^ (2 * d * p + bt) * (2 : ℝ) ^ (-(ε * n))) := by
          rw [hgdef, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
          rw [show (1 + (n : ℝ)) ^ (2 * d * p + bt) = (1 + (n : ℝ)) ^ ((2 * d : ℕ) * p) *
            (1 + (n : ℝ)) ^ bt by rw [← Real.rpow_add (by positivity)]; push_cast; ring_nf]
          rw [show (2 : ℝ) ^ (-(ε * n)) = (2 : ℝ) ^ (-(κ * n) * p) * (2 : ℝ) ^ ((p * ξ) ^ 2 *
            (n : ℝ) / 2) by rw [← Real.rpow_add two_pos]; congr 1; rw [hεdef]; ring]
          ring
      _ ≤ Ct * ((1 + (n : ℝ)) ^ (⌈2 * d * p + bt⌉₊ : ℕ) * (2 : ℝ) ^ (-(ε * n))) := by
          apply mul_le_mul_of_nonneg_left _ hCt.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (Nat.le_ceil _)
      _ ≤ Ct * (Cpoly * (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (-(ε * n))) := by
          apply mul_le_mul_of_nonneg_left _ hCt.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hpoly n
      _ = Kterm := by
          rw [mul_assoc Cpoly, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero,
            mul_one, hKterm]
  have hTmeas : ∀ x : Space d, ∀ n, AEMeasurable (terminalTerm X ξ κ A x n) P := by
    intro x n
    unfold terminalTerm
    exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_iSup_box (X n)
      (fun z => (ContinuousMap.measurable_iff_eval.1 (hX n)) z) x
        (mul_nonneg (mul_nonneg hA0.le (by positivity)) (rscale_pos n).le)).const_mul ξ))).const_mul
          _).aemeasurable
  -- (c) the selected core
  set cc : ℝ := d * Real.log 4 with hccdef
  set Rc : ℝ := R + Rρ with hRcdef
  have hRc : 0 ≤ Rc := by have := hR; rw [hRcdef]; linarith
  obtain ⟨Cc, hCc, hcoreMom⟩ := sharp_core_mass_moment_le K (R := Rc) (c := cc) hRc
    (by rw [hccdef]; positivity) hξ (u := 2 * p) (by positivity)
  obtain ⟨Kc, hKc, hsel⟩ := exists_selected_core_moment_bound (C₀ := C₀) (c := cm / 8)
    (A := Cc) hC₀.le (by positivity)
  let Z : ℕ → ℕ → Ω → ℝ≥0∞ := fun n j ω => if j < n then coreVariable H ξ cc Rc j ω else 0
  have hcoreMeas : ∀ j, Measurable (coreVariable H ξ cc Rc j) := fun j =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.add
      ((measurable_iSup_box (H j) (hHs j).measurable 0 hRc).const_mul ξ)))
  have hZmeas : ∀ n j, AEMeasurable (Z n j) P := by
    intro n j
    by_cases hj : j < n
    · simp only [Z, hj, if_true]; exact (hcoreMeas j).aemeasurable
    · simp only [Z, hj, if_false]; exact aemeasurable_const
  have hZmom : ∀ n j, ∫⁻ ω, Z n j ω ^ (2 * p) ∂P ≤
      ENNReal.ofReal (Real.exp (Cc * ((j : ℝ) + 1))) := by
    intro n j
    obtain ⟨hint, hle⟩ := hcoreMom hW (H := fun k z ω => H k ω z) hHs j 0
    have hpt : ∀ ω, Z n j ω ^ (2 * p) ≤ ENNReal.ofReal (Real.exp (2 * p *
        (cc * ((j : ℝ) + 1) + ξ * ⨆ z : Osc.box (0 : Space d) Rc, H j ω z))) := by
      intro ω
      by_cases hj : j < n
      · simp only [Z, hj, if_true, coreVariable]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
        apply le_of_eq; congr 2; ring
      · simp only [Z, hj, if_false]
        rw [ENNReal.zero_rpow_of_pos (by positivity)]
        exact bot_le
    calc ∫⁻ ω, Z n j ω ^ (2 * p) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p *
          (cc * ((j : ℝ) + 1) + ξ * ⨆ z : Osc.box (0 : Space d) Rc, H j ω z))) ∂P :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, Real.exp (2 * p *
          (cc * ((j : ℝ) + 1) + ξ * ⨆ z : Osc.box (0 : Space d) Rc, H j ω z)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hle
  have hcore : ∀ n, ∫⁻ ω, Z n (M n ω) ω ^ p ∂P ≤ ENNReal.ofReal Kc := by
    intro n
    refine hsel P (hMm n) (hZmeas n) p (fun j => ?_) (hZmom n)
    refine (measure_mono fun ω hω => ?_).trans (htail n j)
    simp only [mem_setOf_eq] at hω ⊢
    exact hω.symm.le
  -- (d) the fallback
  set L₀ : ℝ := L with hL₀def
  have hL₀ : 0 ≤ L₀ := hL
  obtain ⟨Cg, hCg, hglob⟩ := hXglob R hR (2 * p * ξ) (by positivity)
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal
    (Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) R, X n ω z) * L₀ / sn n)
  let EF : ℕ → Set Ω := fun n => {ω | n ≤ M n ω}
  have hEF : ∀ n, MeasurableSet (EF n) := fun n => measurableSet_le measurable_const (hMm n)
  let Fall : ℕ → Ω → ℝ≥0∞ := fun n => (EF n).indicator (Y n)
  have hsupX : ∀ n, Measurable fun ω => ⨆ z : Osc.box (0 : Space d) R, X n ω z := fun n =>
    measurable_iSup_box (X n) (fun z => (ContinuousMap.measurable_iff_eval.1 (hX n)) z) 0
      hR.le
  have hYmeas : ∀ n, AEMeasurable (Y n) P := fun n =>
    (ENNReal.measurable_ofReal.comp (((Real.measurable_exp.comp ((hsupX n).const_mul ξ)).mul_const
      L₀).div_const _)).aemeasurable
  set c₀ : ℝ := cm / 8 with hc₀
  set C' : ℝ := Cg - 2 * p * (κ - 1) * Real.log 2 with hC'
  have hsumm := summable_goodDepth_weight (c := c₀) (C := C') (by positivity)
  set Tw : ℝ := ∑' j : ℕ, Real.exp (C' * (j : ℝ) - c₀ * (j : ℝ) ^ 2 / Real.log ((j : ℝ) + 2))
  have hTw : 0 ≤ Tw := tsum_nonneg fun j => (Real.exp_pos _).le
  set Kf : ℝ := (C₀ * L₀ ^ (2 * p) * Real.exp Cg * Tw) ^ (1 / 2 : ℝ) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  have hFall : ∀ n, ∫⁻ ω, Fall n ω ^ p ∂P ≤ ENNReal.ofReal Kf := by
    intro n
    have hpt : ∀ ω, Fall n ω ^ p ≤ (EF n).indicator (fun ω => Y n ω ^ p) ω := by
      intro ω
      by_cases hω : ω ∈ EF n
      · simp only [Fall, Set.indicator_of_mem hω, le_refl]
      · simp only [Fall, Set.indicator_of_notMem hω, ENNReal.zero_rpow_of_pos hp, le_refl]
    have hcs := lintegral_indicator_rpow_le_cauchySchwarz P (hEF n) (hYmeas n) p
    have hP := htail n n
    have hY2 : ∫⁻ ω, Y n ω ^ (2 * p) ∂P ≤
        ENNReal.ofReal ((L₀ / sn n) ^ (2 * p) * Real.exp (Cg * ((n : ℝ) + 1))) := by
      obtain ⟨hint, hle⟩ := hglob n
      have hpt2 : ∀ ω, Y n ω ^ (2 * p) = ENNReal.ofReal ((L₀ / sn n) ^ (2 * p)) *
          ENNReal.ofReal (Real.exp (2 * p * ξ * ⨆ z : Osc.box (0 : Space d) R, X n ω z)) := by
        intro ω
        simp only [Y]
        rw [ENNReal.ofReal_rpow_of_nonneg (by have := hsn0 n; positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le (by have := hsn0 n; positivity),
          ← Real.exp_mul]
        rw [mul_comm]; congr 2; ring
      simp_rw [hpt2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by have := hsn0 n; positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle
        (by have := hsn0 n; positivity))
    have hprod : (C₀ * Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))) *
        ((L₀ / sn n) ^ (2 * p) * Real.exp (Cg * ((n : ℝ) + 1))) ≤
        C₀ * L₀ ^ (2 * p) * Real.exp Cg * Tw := by
      have hterm := hsumm.le_tsum n (fun j _ => (Real.exp_pos _).le)
      have hsn : (L₀ / sn n) ^ (2 * p) = L₀ ^ (2 * p) *
          Real.exp (-(2 * p * (κ - 1) * Real.log 2) * n) := by
        rw [Real.div_rpow hL₀ (hsn0 n).le, div_eq_mul_inv]
        congr 1
        rw [hsndef, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          Real.rpow_def_of_pos two_pos]
        congr 1; ring
      rw [hsn]
      have hexp : Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) *
          (Real.exp (-(2 * p * (κ - 1) * Real.log 2) * n) * Real.exp (Cg * ((n : ℝ) + 1))) =
          Real.exp Cg * Real.exp (C' * (n : ℝ) - c₀ * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; rw [hC', hc₀]; ring
      calc C₀ * Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) *
            (L₀ ^ (2 * p) * Real.exp (-(2 * p * (κ - 1) * Real.log 2) * n) *
              Real.exp (Cg * ((n : ℝ) + 1)))
          = C₀ * L₀ ^ (2 * p) * (Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) *
            (Real.exp (-(2 * p * (κ - 1) * Real.log 2) * n) * Real.exp (Cg * ((n : ℝ) + 1)))) := by
            ring
        _ = C₀ * L₀ ^ (2 * p) * Real.exp Cg *
            Real.exp (C' * (n : ℝ) - c₀ * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) := by
            rw [hexp]; ring
        _ ≤ C₀ * L₀ ^ (2 * p) * Real.exp Cg * Tw :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
    calc ∫⁻ ω, Fall n ω ^ p ∂P ≤ ∫⁻ ω, (EF n).indicator (fun ω => Y n ω ^ p) ω ∂P :=
          lintegral_mono hpt
      _ ≤ P (EF n) ^ (1 / 2 : ℝ) * (∫⁻ ω, Y n ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := hcs
      _ ≤ (ENNReal.ofReal (C₀ * Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)))) ^
            (1 / 2 : ℝ) * (ENNReal.ofReal ((L₀ / sn n) ^ (2 * p) *
              Real.exp (Cg * ((n : ℝ) + 1)))) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal (((C₀ * Real.exp (-(cm / 8) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))) *
            ((L₀ / sn n) ^ (2 * p) * Real.exp (Cg * ((n : ℝ) + 1)))) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by have := hsn0 n; positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          exact (Real.mul_rpow (x := C₀ * Real.exp (-(cm / 8) * (n : ℝ) ^ 2 /
            Real.log ((n : ℝ) + 2))) (y := (L₀ / sn n) ^ (2 * p) * Real.exp (Cg * ((n : ℝ) + 1)))
            (by positivity) (by have := hsn0 n; positivity)).symm
      _ ≤ ENNReal.ofReal Kf := by
          apply ENNReal.ofReal_le_ofReal
          rw [hKf]
          exact Real.rpow_le_rpow (by have := hsn0 n; positivity) hprod (by norm_num)
  -- pointwise domination

  set Kc' : ℝ := (2 * R + 11) ^ d * Cb with hKc'
  set Ks' : ℝ := (47 : ℝ) ^ d * Cb with hKs'
  set Kt' : ℝ := 15 * Real.sqrt d with hKt'
  have hKc'0 : 0 ≤ Kc' := by have := hR; rw [hKc']; positivity
  have hKs'0 : 0 ≤ Ks' := by rw [hKs']; positivity
  have hKt'0 : 0 ≤ Kt' := by rw [hKt']; positivity
  -- integrating the pieces
  set Kterm2 : ℝ := Kt' ^ p * ((2 : ℝ) ^ p * (Kterm + Kterm)) with hKterm2
  set Kser2 : ℝ := Ks' ^ p * ((2 : ℝ) ^ p * (Kser + Kser)) with hKser2
  set KTS : ℝ := (2 : ℝ) ^ p * (Kterm2 + Kser2) with hKTS
  set KTSF : ℝ := (2 : ℝ) ^ p * (KTS + Kf) with hKTSF
  set Kall : ℝ := (2 : ℝ) ^ p * (KTSF + Kc' ^ p * Kc) with hKall
  have hKterm0 : 0 ≤ Kterm := by rw [hKterm]; positivity
  refine ⟨Kall + 1, by positivity, fun G hGR hGβ hGc hGL => ?_⟩
  subst hGR
  let TS : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal Kt' * (terminalTerm X ξ κ A G.x n ω + terminalTerm X ξ κ A G.y n ω) +
      ENNReal.ofReal Ks' * (endpointSeries H ξ κ A G.x ω + endpointSeries H ξ κ A G.y ω)
  let Ytot : ℕ → Ω → ℝ≥0∞ := fun n ω => (TS n ω + Fall n ω) + ENNReal.ofReal Kc' * Z n (M n ω) ω
  have hdom : ∀ (n : ℕ) (ω : Ω), weightedDistanceIn ξ (X n ω) G.U G.x G.y ≤
      ENNReal.ofReal (sn n) * Ytot n ω := by
    intro n ω
    by_cases hMn : M n ω < n
    · have hgood := firstGoodDepth_good (j₀ := j₀) (n := n) (E := E' n) (ω := ω)
        (show M n ω ≤ n by omega)
      have hE : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) (M n ω) n := by
        have h := hgood.2
        change ω ∈ (if M n ω ≤ n then sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) (M n ω) n
          else univ) at h
        rw [if_pos (by omega)] at h
        exact h
      have hb := normalized_chain_bound hd P ρ H X F hX hξ hq0 hq1 hRρ hρ G hCb hκ hgrowth hMn
        hE (hfits G hGβ _ hgood.1)
      refine hb.trans (mul_le_mul' le_rfl ?_)
      have hZ : Z n (M n ω) ω = coreVariable H ξ cc Rc (M n ω) ω := by
        simp only [Z, hMn, if_true]
      change _ ≤ (TS n ω + Fall n ω) + ENNReal.ofReal Kc' * Z n (M n ω) ω
      rw [hZ]
      simp only [TS]
      calc ENNReal.ofReal ((2 * G.R + 11) ^ d * Cb) * coreVariable H ξ (d * Real.log 4)
            (G.R + Rρ) (M n ω) ω +
          ENNReal.ofReal (47 ^ d * Cb) * (endpointSeries H ξ κ A G.x ω +
            endpointSeries H ξ κ A G.y ω) +
          ENNReal.ofReal (15 * Real.sqrt d) * (terminalTerm X ξ κ A G.x n ω +
            terminalTerm X ξ κ A G.y n ω)
          = (ENNReal.ofReal Kt' * (terminalTerm X ξ κ A G.x n ω + terminalTerm X ξ κ A G.y n ω) +
              ENNReal.ofReal Ks' * (endpointSeries H ξ κ A G.x ω + endpointSeries H ξ κ A G.y ω) +
              0) + ENNReal.ofReal Kc' * coreVariable H ξ cc Rc (M n ω) ω := by
            rw [hKc', hKs', hKt', hccdef, hRcdef]; ring
        _ ≤ _ := by gcongr; exact bot_le
    · push Not at hMn
      have hfb0 := fallback_distance_le G hGc hξ.le (X n ω)
      have hfb : weightedDistanceIn ξ (X n ω) G.U G.x G.y ≤ ENNReal.ofReal
          (Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) G.R, X n ω z) * L₀) :=
        hfb0.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hGL (Real.exp_pos _).le))
      have hF : Fall n ω = Y n ω := by
        simp only [Fall]
        exact Set.indicator_of_mem (show ω ∈ EF n from hMn) _
      have hY : ENNReal.ofReal (sn n) * Y n ω = ENNReal.ofReal
          (Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) G.R, X n ω z) * L₀) := by
        simp only [Y]
        rw [← ENNReal.ofReal_mul (hsn0 n).le]
        congr 1
        field_simp [(hsn0 n).ne']
      calc weightedDistanceIn ξ (X n ω) G.U G.x G.y ≤ ENNReal.ofReal (sn n) * Y n ω := by
            rw [hY]; exact hfb
        _ ≤ ENNReal.ofReal (sn n) * Ytot n ω := by
            refine mul_le_mul' le_rfl ?_
            change Y n ω ≤ (TS n ω + Fall n ω) + ENNReal.ofReal Kc' * Z n (M n ω) ω
            rw [hF]
            exact le_add_right (le_add_self)
  have hx2 : G.x ∈ cbox (0 : Space d) G.R := G.V_sub G.x_mem_V
  have hy2 : G.y ∈ cbox (0 : Space d) G.R := G.V_sub G.y_mem_V
  have hYtot : ∀ n, ∫⁻ ω, Ytot n ω ^ p ∂P ≤ ENNReal.ofReal Kall := by
    intro n
    have hTmeas2 : AEMeasurable (fun ω => terminalTerm X ξ κ A G.x n ω +
        terminalTerm X ξ κ A G.y n ω) P := (hTmeas G.x n).add (hTmeas G.y n)
    have hSmeas2 : AEMeasurable (fun ω => endpointSeries H ξ κ A G.x ω +
        endpointSeries H ξ κ A G.y ω) P := (hSmeas G.x).add (hSmeas G.y)
    have hT2 := lintegral_const_mul_rpow_le_ofReal hp hKt'0 (by positivity)
      (lintegral_add_rpow_le_ofReal (hTmeas G.x n) hp hKterm0 hKterm0
        (hT G.x hx2 n) (hT G.y hy2 n))
    have hS2 := lintegral_const_mul_rpow_le_ofReal hp hKs'0 (by positivity)
      (lintegral_add_rpow_le_ofReal (hSmeas G.x) hp hKser.le hKser.le (hSx G.x) (hSx G.y))
    have hTS := lintegral_add_rpow_le_ofReal (hTmeas2.const_mul _) hp (by positivity)
      (by positivity) hT2 hS2
    have hTSmeas : AEMeasurable (TS n) P := (hTmeas2.const_mul _).add (hSmeas2.const_mul _)
    have hTSF := lintegral_add_rpow_le_ofReal hTSmeas hp (by positivity) hKf0 hTS (hFall n)
    have hTSFmeas : AEMeasurable (fun ω => TS n ω + Fall n ω) P :=
      hTSmeas.add ((hYmeas n).indicator (hEF n))
    have hZ := lintegral_const_mul_rpow_le_ofReal hp hKc'0 hKc.le (hcore n)
    exact lintegral_add_rpow_le_ofReal hTSFmeas hp (by positivity) (by positivity) hTSF hZ
  intro n
  have hint := lintegral_rpow_le_of_le_mul (P := P) (hsn0 n).le hp (hdom n)
  have hsnp : sn n ^ p = (2 : ℝ) ^ (p * (γ + δ) * n) := by
    rw [hsndef, ← Real.rpow_mul (by norm_num)]
    congr 1; rw [hκdef]; ring
  calc ∫⁻ ω, weightedDistanceIn ξ (X n ω) G.U G.x G.y ^ p ∂P
      ≤ ENNReal.ofReal (sn n ^ p) * ∫⁻ ω, Ytot n ω ^ p ∂P := hint
    _ ≤ ENNReal.ofReal (sn n ^ p) * ENNReal.ofReal Kall := by gcongr; exact hYtot n
    _ = ENNReal.ofReal (Kall * (2 : ℝ) ^ (p * (γ + δ) * n)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hsnp, mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end PositiveQMetric

#print axioms PositiveQMetric.eventually_fits_uniform
#print axioms PositiveQMetric.point_moment_upper_of_mesh_uniform
