import PositiveQMetric.S04.PointMomentsSource
import PositiveQMetric.S03.Exponent

/-!
# SV-04.15: point moments from limsup growth, (4.10)

Lemma 4.5, (4.10), paper pp. 21–22, source text lines 1113–1172, in §3's
convolution model. For every `0 < p < 2Q_p/ξ` and `δ > 0`,
`E D_n(x,y;U)^p ≤ C 2^{p(γ_p+δ)n}`, i.e. `‖D_n‖_p ≤ C 2^{-(χ_p-δ)n}`.

The proof follows the corrected blueprint: the selected depth `M_n` (first good
depth, SV-04.14) has a Gaussian tail uniform in `n`; on `M_n < n` the distance is
bounded by the normalized core `Z_{M_n}` plus the two endpoint series and the two
terminal terms (`normalized_chain_bound`); on `M_n ≥ n` by the fallback route. The
core is integrated with the weighted Cauchy–Schwarz bound
(`exists_selected_core_moment_bound`), the endpoint series by the sharp tilted
moment estimate (`sharp_endpoint_series_moment_bound`, preserving `u²k/2`), the
terminal terms by the convolution half of (4.13), and the fallback by
Cauchy–Schwarz against its superexponentially small probability.

Named inputs: §3's three field inputs (through `good_mesh_event`), the sharpness of
§3's coarse field `H` (`hHs`), the convolution half of Lemma 2.5(2)
(`E21LocalSupMomentInput`) and Lemma 2.5(1) for the terminal field
(`E21TerminalGlobalSupInput`). The finiteness of `γ_p` (bounded normalized
logarithms) and `Q_p > 0` are hypotheses of the source statement.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- Suprema of continuous measurable fields over a cube are measurable. -/
theorem measurable_iSup_box {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → C(Space d, ℝ)) (hm : ∀ z, Measurable fun ω => f ω z) (x : Space d) {R : ℝ}
    (hR : 0 ≤ R) : Measurable fun ω => ⨆ z : Osc.box x R, f ω z := by
  haveI : CompactSpace (Osc.box x R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  haveI : Nonempty (Osc.box x R) := ⟨⟨x, fun i => by simp [hR]⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Osc.box x R)
  have hc : ∀ ω, Continuous fun t : Osc.box x R => f ω t :=
    fun ω => (f ω).continuous.comp continuous_subtype_val
  have heq : (fun ω => ⨆ z : Osc.box x R, f ω z) = fun ω => ⨆ k, f ω (u k) := by
    funext ω
    exact LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun (t : Osc.box x R) ω => f ω t) hc hu ω
  rw [heq]
  exact Measurable.iSup fun k => hm (u k)

theorem lintegral_add_rpow_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p K₁ K₂ : ℝ} (hp : 0 < p)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : ∫⁻ ω, f ω ^ p ∂P ≤ ENNReal.ofReal K₁) (h₂ : ∫⁻ ω, g ω ^ p ∂P ≤ ENNReal.ofReal K₂) :
    ∫⁻ ω, (f ω + g ω) ^ p ∂P ≤ ENNReal.ofReal ((2 : ℝ) ^ p * (K₁ + K₂)) := by
  calc ∫⁻ ω, (f ω + g ω) ^ p ∂P ≤ 2 ^ p * (∫⁻ ω, f ω ^ p ∂P + ∫⁻ ω, g ω ^ p ∂P) := by
        calc ∫⁻ ω, (f ω + g ω) ^ p ∂P ≤ ∫⁻ ω, 2 ^ p * (f ω ^ p + g ω ^ p) ∂P :=
              lintegral_mono fun ω => ENNReal.add_rpow_le_two_rpow _ _ hp
          _ = 2 ^ p * ∫⁻ ω, (f ω ^ p + g ω ^ p) ∂P := lintegral_const_mul' _ _ (by
              exact ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))
          _ = 2 ^ p * (∫⁻ ω, f ω ^ p ∂P + ∫⁻ ω, g ω ^ p ∂P) := by
              rw [lintegral_add_left' (hf.pow_const p)]
    _ ≤ 2 ^ p * (ENNReal.ofReal K₁ + ENNReal.ofReal K₂) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (K₁ + K₂)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hK₁ hK₂,
          ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem lintegral_const_mul_rpow_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} {p c K : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : ∫⁻ ω, f ω ^ p ∂P ≤ ENNReal.ofReal K) :
    ∫⁻ ω, (ENNReal.ofReal c * f ω) ^ p ∂P ≤ ENNReal.ofReal (c ^ p * K) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top),
    ENNReal.ofReal_rpow_of_nonneg hc hp.le, ENNReal.ofReal_mul (by positivity)]
  gcongr

theorem lintegral_rpow_le_of_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D Y : Ω → ℝ≥0∞} {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p)
    (h : ∀ ω, D ω ≤ ENNReal.ofReal s * Y ω) :
    ∫⁻ ω, D ω ^ p ∂P ≤ ENNReal.ofReal (s ^ p) * ∫⁻ ω, Y ω ^ p ∂P := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hs hp.le,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro ω
  simp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow (h ω) hp.le

/-- SV-04.15, (4.10), convolution model of §3, from the conclusion of (3.4) on the
macroscopic cube `B̄_R(0)` of the geometry (`good_mesh_event`, or its input-free form
`good_mesh_event_unconditional`): point moments from limsup growth. -/
theorem point_moment_upper_of_mesh {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (hX : ∀ t, Measurable (X t)) {Rρ : ℝ}
    (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hHs : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun z ω => H k ω z))
    (hXloc : E21LocalSupMomentInput P (fun k z ω => H k ω z) (fun k z ω => X k ω z))
    (hXglob : E21TerminalGlobalSupInput P (fun k z ω => X k ω z))
    {ξ : ℝ} (hξ : 0 < ξ) (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V)
    (hmesh0 : ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) G.R) M n) ∧
        (P (sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) G.R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox (0 : Space d) G.R) M n,
          ω ∈ regularSplitEvent P ρ H X F ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (cbox (0 : Space d) G.R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (cbox (0 : Space d) G.R) n m v}
              (B * (1 + m) ^ 2)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      IsBoundedUnder (· ≤ ·) atTop
        (fun m : ℕ => Real.log (pointQuantile P (fun k => X k) ξ q m) / Real.log 2 / m) →
      0 < 1 + upperPointExponent P (fun k => X k) ξ q →
      ∀ p : ℝ, 0 < p → p < 2 * (1 + upperPointExponent P (fun k => X k) ξ q) / ξ ^ 2 →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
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
  obtain ⟨j₀, hfits⟩ := G.eventually_fits hA0.le hRρ ρ hρ
  -- the events and the selected depth
  let E' : ℕ → ℕ → Set Ω := fun n j =>
    if j ≤ n then sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) j n else univ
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
        have hE : E' n (j - 1) = sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) (j - 1) n := by
          simp only [E', hj1n, if_true]
        rw [hE] at hsub
        have hm := (hmesh ξ q hq hq1 (j - 1) n hj1n).2.1
        have hs := hser (j - 1 - 1)
        have hcast : ((j - 1 - 1 : ℕ) : ℝ) = (j : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast] at hs
        have hbound : (P (sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) (j - 1) n)ᶜ).toReal ≤
            Cm * C₁ * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2) := by
          calc _ ≤ _ := hm
            _ ≤ Cm * (C₁ * Real.exp (-(cm / 2) * ((j : ℝ) - 2) ^ 2)) :=
                mul_le_mul_of_nonneg_left hs hCm.le
            _ = _ := by ring
        have hP : P (sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 G.R) (j - 1) n)ᶜ ≤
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
  have hVxy : Bornology.IsBounded ({G.x, G.y} : Set (Space d)) :=
    (Set.toFinite _).isBounded
  obtain ⟨Ct, bt, hCt, hbt, hterm⟩ := hXloc (p * ξ) (by positivity) A hA0 2 (by norm_num)
    ({G.x, G.y} : Set (Space d)) hVxy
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
  have hT : ∀ x ∈ ({G.x, G.y} : Set (Space d)), ∀ n : ℕ,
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
  set Rc : ℝ := G.R + Rρ with hRcdef
  have hRc : 0 ≤ Rc := by have := G.R_pos; rw [hRcdef]; linarith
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
  set L₀ : ℝ := lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y with hL₀def
  have hL₀ : 0 ≤ L₀ := lfppDistOn_nonneg _ _ _ _ _
  obtain ⟨Cg, hCg, hglob⟩ := hXglob G.R G.R_pos (2 * p * ξ) (by positivity)
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal
    (Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) G.R, X n ω z) * L₀ / sn n)
  let EF : ℕ → Set Ω := fun n => {ω | n ≤ M n ω}
  have hEF : ∀ n, MeasurableSet (EF n) := fun n => measurableSet_le measurable_const (hMm n)
  let Fall : ℕ → Ω → ℝ≥0∞ := fun n => (EF n).indicator (Y n)
  have hsupX : ∀ n, Measurable fun ω => ⨆ z : Osc.box (0 : Space d) G.R, X n ω z := fun n =>
    measurable_iSup_box (X n) (fun z => (ContinuousMap.measurable_iff_eval.1 (hX n)) z) 0
      G.R_pos.le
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
          ENNReal.ofReal (Real.exp (2 * p * ξ * ⨆ z : Osc.box (0 : Space d) G.R, X n ω z)) := by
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
  set Kc' : ℝ := (2 * G.R + 11) ^ d * Cb with hKc'
  set Ks' : ℝ := (47 : ℝ) ^ d * Cb with hKs'
  set Kt' : ℝ := 15 * Real.sqrt d with hKt'
  have hKc'0 : 0 ≤ Kc' := by have := G.R_pos; rw [hKc']; positivity
  have hKs'0 : 0 ≤ Ks' := by rw [hKs']; positivity
  have hKt'0 : 0 ≤ Kt' := by rw [hKt']; positivity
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
        hE (hfits _ hgood.1)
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
      have hfb := fallback_distance_le G hGc hξ.le (X n ω)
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
  -- integrating the pieces
  set Kterm2 : ℝ := Kt' ^ p * ((2 : ℝ) ^ p * (Kterm + Kterm)) with hKterm2
  set Kser2 : ℝ := Ks' ^ p * ((2 : ℝ) ^ p * (Kser + Kser)) with hKser2
  set KTS : ℝ := (2 : ℝ) ^ p * (Kterm2 + Kser2) with hKTS
  set KTSF : ℝ := (2 : ℝ) ^ p * (KTS + Kf) with hKTSF
  set Kall : ℝ := (2 : ℝ) ^ p * (KTSF + Kc' ^ p * Kc) with hKall
  have hKterm0 : 0 ≤ Kterm := by rw [hKterm]; positivity
  have hx2 : G.x ∈ ({G.x, G.y} : Set (Space d)) := by simp
  have hy2 : G.y ∈ ({G.x, G.y} : Set (Space d)) := by simp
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
  refine ⟨Kall + 1, by positivity, fun n => ?_⟩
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

/-- SV-04.15, (4.10), convolution model of §3 with §3's three abstract field inputs. -/
theorem point_moment_upper_conv {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    (hX : ∀ t, Measurable (X t)) {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ)
    (hRρ : 0 ≤ Rρ) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hHs : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun z ω => H k ω z))
    (hXloc : E21LocalSupMomentInput P (fun k z ω => H k ω z) (fun k z ω => X k ω z))
    (hXglob : E21TerminalGlobalSupInput P (fun k z ω => X k ω z))
    {ξ : ℝ} (hξ : 0 < ξ) (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      IsBoundedUnder (· ≤ ·) atTop
        (fun m : ℕ => Real.log (pointQuantile P (fun k => X k) ξ q m) / Real.log 2 / m) →
      0 < 1 + upperPointExponent P (fun k => X k) ξ q →
      ∀ p : ℝ, 0 < p → p < 2 * (1 + upperPointExponent P (fun k => X k) ξ q) / ξ ^ 2 →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ∫⁻ ω, weightedDistanceIn ξ (X n ω) G.U G.x G.y ^ p ∂P ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (p * (upperPointExponent P (fun k => X k) ξ q + δ) * n)) :=
  point_moment_upper_of_mesh hd P hW K hX hRρ hρ hHs hXloc hXglob hξ G hGc
    (good_mesh_event hd P hW h210 hsym hX hloc (0 : Space d) G.R)

end PositiveQMetric

#print axioms PositiveQMetric.point_moment_upper_of_mesh
#print axioms PositiveQMetric.point_moment_upper_conv
