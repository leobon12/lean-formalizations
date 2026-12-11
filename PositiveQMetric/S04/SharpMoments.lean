import PositiveQMetric.S04.SourceChains
import PositiveQMetric.S04.PointEnvelopeSource
import PositiveQMetric.Prelim.E21TailMoment
import PositiveQMetric.Prelim.E21SupMean
import PositiveQMetric.Prelim.E21StationaryDifference
import PositiveQMetric.Prelim.E21PointExponents

/-!
# SV-04.15–04.16 in the sharp model

Lemma 4.5, (4.10)–(4.11), paper pp. 21–22, source text lines 1113–1172, for the sharp
model ("for each model", blueprint SV-04.15). The sharp distance is compared with the
convolution distance on the same white noise:

* pathwise, `D_n^H(x,y;U) ≤ e^{ξ S_n} D_n^X(x,y;U)` with `S_n = sup_{B̄_R} |H_n - X_n|`
  (`lfppDistOn_le_exp_sup_diff`);
* `E e^{u S_n} ≤ C_ε 2^{ε n}` for every `u, ε > 0` (`sharp_stationary_sup_diff_exp_moment`):
  the difference has bounded variance and cutoff-scale increments (E-21), its supremum
  has mean `O(√(n+1))` (Dudley, `supMean_le_sqrt_log`) and a Gaussian tail;
* Hölder's inequality with the convolution moment (4.10) at a larger order `p' < 2Q_p/ξ`;
* the sharp and convolution point exponents coincide (E-21's pinned comparison of the
  point quantiles and the sharp limit SV-04.12).

Consequently `SV04PointMomentsInput` holds for the sharp model with `Q = Q_p`, and SV-04.16
holds for the sharp model with no named input.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

namespace PositiveQMetric

section Comparison

variable {d : ℕ} [NeZero d]

/-- Pathwise comparison of two weights: `D^φ ≤ e^{ξ sup|φ-ψ|} D^ψ` inside a box. -/
theorem lfppDistOn_le_exp_sup_diff {ξ : ℝ} (hξ : 0 ≤ ξ) (φ ψ : C(Space d, ℝ))
    {U : Set (Space d)} {R : ℝ} (hU : U ⊆ Osc.box (0 : Space d) R) (x y : Space d) :
    lfppDistOn ξ φ U x y ≤
      Real.exp (ξ * ⨆ z : Osc.box (0 : Space d) R, |φ z - ψ z|) * lfppDistOn ξ ψ U x y := by
  haveI : CompactSpace (Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (Osc.isCompact_box _ _)
  have hbdd : BddAbove (range fun z : Osc.box (0 : Space d) R => |φ z - ψ z|) :=
    (isCompact_range ((φ.continuous.sub ψ.continuous).abs.comp
      continuous_subtype_val)).bddAbove
  apply lfppDistOn_le_mul_of_exp_le φ.continuous ψ.continuous (Real.exp_pos _).le
  intro z hz
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := le_ciSup hbdd ⟨z, hU hz⟩
  have h2 := le_abs_self (φ z - ψ z)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hξ
  linarith

/-- The exponential moments of `sup_{B̄_R(0)} |H_n - X_n|` grow subexponentially. -/
theorem sharp_stationary_sup_diff_exp_moment (K : NoiseKernel d) (ρ : Mollifier d)
    {R : ℝ} (hR : 0 ≤ R) {u : ℝ} (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {Hfine : Ω → Distribution d},
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine →
      ∀ (n : ℕ) {H : Space d → Ω → ℝ}, IsSharpVersion P W K (n : ℝ≥0) H →
      Integrable (fun ω => Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
        |H z ω - stationaryField ρ (n : ℝ≥0) (Hfine ω) z|)) P ∧
      ∫ ω, Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
        |H z ω - stationaryField ρ (n : ℝ≥0) (Hfine ω) z|) ∂P ≤ C * (2 : ℝ) ^ (ε * n) := by
  obtain ⟨V₁, L', hV₁, hL', hdb⟩ := stationary_sharp_difference_bounds K ρ
  obtain ⟨Cm, hCm, hmean⟩ := supMean_le_sqrt_log d (L := L') (V := V₁) hR
  set A := u * Cm with hA
  have hA0 : 0 < A := mul_pos hu hCm
  let εL := ε * Real.log 2
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hεL : 0 < εL := mul_pos hε hL2
  refine ⟨(1 + 2 * u) * Real.exp (A ^ 2 / (4 * ε) + ε + V₁ * (u + 1) ^ 2 / 2),
    by positivity, fun {Ω} _ {P W} hW {Hfine} hF n {H} hH => ?_⟩
  have := hW.isProbabilityMeasure
  let a := (dyadicScale (n : ℝ≥0)).1
  have ha : 0 < a := (dyadicScale (n : ℝ≥0)).2
  have ha1 : a ≤ 1 := dyadicScale_le_one _
  have hloga : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
    simpa using log_inv_dyadicScale (n : ℝ≥0)
  let X : Space d → Ω → ℝ := fun z ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z
  have hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  let cv := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale (n : ℝ≥0))
  have hXrep : ∀ z, X z =ᵐ[P] W (cv z) := fun z =>
    stationaryField_ae_eq_integral K ρ (n : ℝ≥0) hp z
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    continuous_stationaryField ρ _ (Hfine ω)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const)
  let vD : Space d → WhiteNoiseIndex d := fun z => HigherDimLFPP.bandVec K.1 a 1 z - cv z
  have hvD : ∀ z, ‖vD z‖ ^ 2 ≤ V₁ := fun z => by
    have h := (hdb (n : ℝ≥0) z z).1
    rw [norm_sub_rev] at h
    exact h
  have hvDL : ∀ z w, ‖vD z - vD w‖ ^ 2 ≤ L' * ‖z - w‖ ^ 2 / a ^ 2 := fun z w => by
    have h := (hdb (n : ℝ≥0) z w).2
    have he : vD z - vD w = -((cv z - HigherDimLFPP.bandVec K.1 a 1 z) -
        (cv w - HigherDimLFPP.bandVec K.1 a 1 w)) := by
      simp only [vD]; abel
    rw [he, norm_neg]
    exact h
  let D : Space d → Ω → ℝ := fun z ω => H z ω - X z ω
  have hDc : ∀ ω, Continuous fun z => D z ω := fun ω => (hH.continuous ω).sub (hXc ω)
  have hDm : ∀ z, Measurable (D z) := fun z => (hH.measurable z).sub (hXm z)
  have hDrep : ∀ z, D z =ᵐ[P] W (vD z) := by
    intro z
    filter_upwards [hXrep z, hH.ae_eq z, hW.sub_ae (HigherDimLFPP.bandVec K.1 a 1 z) (cv z)]
      with ω h1 h2 h3
    show H z ω - X z ω = W (vD z) ω
    rw [h3, h1, h2]
  let B := Osc.box (0 : Space d) R
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box _ _)
  haveI : Nonempty B := ⟨⟨0, fun i => by simp [hR]⟩⟩
  let S : Ω → ℝ := fun ω => ⨆ z : B, |D z ω|
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hSm : Measurable S := by
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq B
    have hseq : S = fun ω => ⨆ k : ℕ, |D (q k) ω| := by
      funext ω
      exact LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun (z : B) ω => |D z ω|)
        (fun ω => ((hDc ω).comp continuous_subtype_val).abs) hq ω
    rw [hseq]
    exact Measurable.iSup fun k => continuous_abs.measurable.comp (hDm (q k))
  let M := HigherDimLFPP.SupB.supMean d L' V₁ (d * Real.log (2 * R / a + 1))
  have hMb : M ≤ Cm * Real.sqrt (Real.log (1 / a) + 1) := hmean ha ha1
  have hM0 : 0 ≤ M := by
    have hlog : 0 ≤ Real.log (2 * R / a + 1) := Real.log_nonneg (by
      have : 0 ≤ 2 * R / a := by positivity
      linarith)
    have hblock := HigherDimLFPP.Osc.blockConst_nonneg d (L := L') (Real.sqrt_nonneg (d : ℝ))
    dsimp only [M]
    unfold HigherDimLFPP.SupB.supMean
    positivity
  have htail : ∀ s : ℝ, 0 ≤ s → P.real {ω | M + s ≤ S ω} ≤
      2 * Real.exp (-s ^ 2 / (2 * V₁)) := fun s hs =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (HigherDimLQGMetric.vecSup_tail hW vD ha hL' hV₁ hvD hvDL hDc hDm hDrep 0 hR hs)
  obtain ⟨hiE, hE⟩ := exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable hM0 hV₁ hu htail
  refine ⟨hiE, hE.trans ?_⟩
  rw [hloga] at hMb
  set x := (n : ℝ) * Real.log 2 + 1 with hx
  have hx0 : 0 ≤ x := by positivity
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have h1 : u * M ≤ A * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_left hMb hu.le
    rw [hA]; linarith [this]
  have h2 : A * Real.sqrt x * (4 * ε) ≤ A ^ 2 + 4 * ε ^ 2 * x := by
    nlinarith [sq_nonneg (A - 2 * ε * Real.sqrt x)]
  have h3 : A * Real.sqrt x ≤ A ^ 2 / (4 * ε) + ε * x := by
    have h4 : A * Real.sqrt x ≤ (A ^ 2 + 4 * ε ^ 2 * x) / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]; exact h2
    have h5 : (A ^ 2 + 4 * ε ^ 2 * x) / (4 * ε) = A ^ 2 / (4 * ε) + ε * x := by
      field_simp
    linarith
  have hεx : ε * x = εL * n + ε := by simp only [hx, εL]; ring
  have hexp : u * M + V₁ * (u + 1) ^ 2 / 2 ≤
      (A ^ 2 / (4 * ε) + ε + V₁ * (u + 1) ^ 2 / 2) + εL * n := by
    linarith [h1, h3, hεx]
  have h2pow : (2 : ℝ) ^ (ε * (n : ℝ)) = Real.exp (εL * n) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    simp only [εL]
    ring
  rw [h2pow, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

end Comparison

section SharpPointMoments

variable {d : ℕ} [NeZero d]

theorem tendsto_sqrt_succ_div_nat :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
    rwa [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hg
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  rw [div_le_iff₀ hn0]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * n := by rw [mul_pow, hsq]; norm_num
    rw [h4]
    linarith
  have : 2 * (Real.sqrt (n : ℝ))⁻¹ * n = 2 * Real.sqrt (n : ℝ) := by
    field_simp
    nlinarith [hsq]
  rw [this]
  exact hle

/-- The sharp and convolution point exponents coincide, for every level. -/
theorem sharp_upperPointExponent_eq_conv (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Fd : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hpre : IsPrePinnedVersion P W K (fineCoarseSum Fd g))
    (hmeas : Measurable (spherePinnedField Fd g))
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q =
      upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q := by
  have hW := hY.whiteNoise
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto hd K hξ
  have hS := (hγ hq0 hq1 hY).1
  obtain ⟨C, hC, h⟩ := point_quantiles_sharp_stationary_pinned hd K ρ hW hF hg hpre hmeas
    (H := Y) (fun n => isSharpVersion_of_dyadicRealization hY n) hξ
    (p := ENNReal.ofReal q) (q := 2⁻¹)
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) (by norm_num) (by norm_num)
  set bS := pointQuantile P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q
  set bX := pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q
  have hdiff : ∀ n : ℕ, |Real.log (bS n) - Real.log (bX n)| ≤
      2 * C * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have h1 := (h n).1
    have h2 := (h n).2 0 zero_le_one
    simp only [add_zero] at h2
    have eS : bS n = LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => Y n z ω)) (ENNReal.ofReal q) := by
      simp only [bS, pointQuantile]
      congr 2
      funext ω
      exact (HigherDimLFPP.lfppDistance_eq_lfppDistOn d ξ _).symm
    have eX : bX n = LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => stationaryField ρ (n : ℝ≥0) (Fd ω) z)) (ENNReal.ofReal q) :=
      pointQuantile_source_eq hW K hF hF ρ ξ q n
    rw [eS, eX]
    have := abs_sub_le (Real.log (LQGMetric.lowerQuantile (P.map fun ω =>
        HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) (ENNReal.ofReal q)))
      (Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField Fd g ω) z)) 2⁻¹))
      (Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => stationaryField ρ (n : ℝ≥0) (Fd ω) z)) (ENNReal.ofReal q)))
    rw [abs_sub_comm (Real.log (LQGMetric.lowerQuantile (P.map fun ω =>
        HigherDimLFPP.lfppDistance d ξ (fun z => mollify ρ (dyadicScale (n : ℝ≥0))
          (spherePinnedField Fd g ω) z)) 2⁻¹))] at this
    linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hzero : Tendsto (fun n : ℕ => Real.log (bS n) / Real.log 2 / n -
      Real.log (bX n) / Real.log 2 / n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 2 * C / Real.log 2 * (Real.sqrt ((n : ℝ) + 1) / n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_sqrt_succ_div_nat.const_mul (2 * C / Real.log 2)
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hL2,
      abs_of_pos hn0]
    have := hdiff n
    rw [div_div, div_le_iff₀ (mul_pos hL2 hn0)]
    have he : 2 * C / Real.log 2 * (Real.sqrt ((n : ℝ) + 1) / n) * (Real.log 2 * n) =
        2 * C * Real.sqrt ((n : ℝ) + 1) := by
      field_simp
    rw [he]
    exact this
  have hX : Tendsto (fun n : ℕ => Real.log (bX n) / Real.log 2 / n) atTop (𝓝 γ) := by
    have h := hS.sub hzero
    simp only [sub_zero, sub_sub_cancel] at h
    exact h
  change limsup _ atTop = limsup _ atTop
  rw [hS.limsup_eq, hX.limsup_eq]

/-- **SV-04.15 for the sharp model, real moment-root form**, for one buffered geometry
with open domain and connected buffer; the mollifier `ρ` is auxiliary (any one works). -/
theorem point_moment_root_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {ξ : ℝ} (hξ : 0 < ξ) (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V)
    (hGU : IsOpen G.U) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P
          (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Integrable (fun ω => (lfppDistOn ξ
          (sharpPointField Y (dyadicRealization_continuous hY) n ω) G.U G.x G.y) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (sharpPointField Y (dyadicRealization_continuous hY) n ω)
          G.U G.x G.y) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
            (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) - δ) * (n : ℝ)) := by
  have hW := hY.whiteNoise
  haveI := hW.isProbabilityMeasure
  obtain ⟨Fd, g, hF, -, hg, hpre, hh⟩ := exists_source_field (by omega) hW K
  have hmeas : Measurable (spherePinnedField Fd g) := hh.1.measurable
  choose Hs hHs using fun t : ℝ≥0 => exists_sharpVersion hW K t
  obtain ⟨RK, hRK, hRKb⟩ := K.2.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hK : ∀ v, RK + 1 ≤ ‖v‖ → K.1 v = 0 := fun v hv => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hRKb v hmem
    linarith
  obtain ⟨Rρ, hRρ, hRρb⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ := fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hRρb v hv
  obtain ⟨q₀, hq₀, hq₀1, hconv⟩ :=
    point_moment_upper_source hd hW K hF ρ hHs hK hRρ.le hρ hξ G hGc
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγS p hp hpQ δ hδ => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  have hγ := sharp_upperPointExponent_eq_conv hd K ρ hY hF hg hpre hmeas hξ hq0 hq1
  rw [hγ] at hγS hpQ ⊢
  set γ := upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q with hγdef
  set Xs := sharpPointField Y (dyadicRealization_continuous hY) with hXs
  -- exponents
  set pmax := 2 * (1 + γ) / ξ ^ 2 with hpmax_def
  have hpmax : p < pmax := by
    have he : 2 * ((1 + γ) / ξ) / ξ = pmax := by rw [hpmax_def]; field_simp
    rwa [he] at hpQ
  set p' := (p + pmax) / 2 with hp'_def
  have hpp' : p < p' := by rw [hp'_def]; linarith
  have hp'max : p' < pmax := by rw [hp'_def]; linarith
  have hp'0 : 0 < p' := hp.trans hpp'
  set r' := p' / p with hr'_def
  have hr' : 1 < r' := by rw [hr'_def, one_lt_div hp]; exact hpp'
  set r := Real.conjExponent r' with hr_def
  have hconj : r.HolderConjugate r' := (Real.HolderConjugate.conjExponent hr').symm
  have hr0 : 0 < r := hconj.pos
  have hr'0 : 0 < r' := by linarith
  have hpr' : p * r' = p' := by rw [hr'_def]; field_simp
  obtain ⟨C₂, hC₂, hX⟩ := hconv q hq hq1 hγS p' hp'0
    (by rw [← hpmax_def]; exact hp'max) (δ / 2) (by positivity)
  obtain ⟨C₁, hC₁, hS⟩ := sharp_stationary_sup_diff_exp_moment K ρ G.R_pos.le
    (u := p * r * ξ) (by positivity) (ε := p * r * δ / 2) (by positivity)
  refine ⟨(C₁ ^ (1 / r) * C₂ ^ (1 / r')) ^ (1 / p), by positivity, fun n => ?_⟩
  -- the three random variables
  let DS : Ω → ℝ := fun ω => lfppDistOn ξ (Xs n ω) G.U G.x G.y
  let DX : Ω → ℝ := fun ω => lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y
  let S : Ω → ℝ := fun ω => ⨆ z : Osc.box (0 : Space d) G.R,
    |Y n z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|
  have hXsm : Measurable (Xs n) :=
    measurable_contField (fun ω => (hY.band n).continuous ω) (hY.band n).measurable
  have hDSm : Measurable DS :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp hXsm
  have hDXm : Measurable DX :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp
      (measurable_sourceStationary ρ hF.measurable n)
  have hSm : Measurable S := by
    let f : Ω → C(Space d, ℝ) := fun ω =>
      ⟨fun z => |Y n z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|,
        (((hY.band n).continuous ω).sub (continuous_stationaryField ρ _ _)).abs⟩
    exact measurable_iSup_box f (fun z => (((hY.band n).measurable z).sub
      ((measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))).abs)
      0 G.R_pos.le
  have hDS0 : ∀ ω, 0 ≤ DS ω := fun ω => lfppDistOn_nonneg _ _ _ _ _
  have hDX0 : ∀ ω, 0 ≤ DX ω := fun ω => lfppDistOn_nonneg _ _ _ _ _
  -- pathwise comparison
  have hpath : ∀ ω, DS ω ≤ Real.exp (ξ * S ω) * DX ω := fun ω =>
    lfppDistOn_le_exp_sup_diff hξ.le (Xs n ω) (sourceStationary ρ Fd n ω) G.U_sub G.x G.y
  -- joinedness converts the convolution moment bound
  have hVU : G.V ⊆ G.U := fun w hw => G.buffer w hw (fun i => by simp [G.β_pos.le])
  have hj : PcwJoined G.U G.x G.y :=
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected G.isOpen_V hGc G.x_mem_V
      G.y_mem_V).mono hVU
  have hXb : ∫⁻ ω, ENNReal.ofReal (DX ω) ^ p' ∂P ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ (p' * (γ + δ / 2) * n)) := by
    refine le_trans (le_of_eq ?_) (hX n)
    apply lintegral_congr
    intro ω
    rw [weightedDistanceIn_eq_ofReal ξ (sourceStationary ρ Fd n ω).continuous hj]
  -- the exponential factor
  obtain ⟨hSi, hSb⟩ := hS hW hF n (isSharpVersion_of_dyadicRealization hY n)
  have hSb' : ∫⁻ ω, ENNReal.ofReal (Real.exp (p * r * ξ * S ω)) ∂P ≤
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ (p * r * δ / 2 * n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSi
      (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hSb
  -- Hölder
  set A : ℝ := C₁ * (2 : ℝ) ^ (p * r * δ / 2 * n) with hAdef
  set B : ℝ := C₂ * (2 : ℝ) ^ (p' * (γ + δ / 2) * n) with hBdef
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmain : ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤
      ENNReal.ofReal (A ^ (1 / r) * B ^ (1 / r')) := by
    let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * S ω)) ^ p
    let g' : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (DX ω) ^ p
    have hfm : AEMeasurable f P :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (hSm.const_mul ξ))).pow_const p).aemeasurable
    have hgm : AEMeasurable g' P :=
      ((ENNReal.measurable_ofReal.comp hDXm).pow_const p).aemeasurable
    have hstep1 : ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤ ∫⁻ ω, (f * g') ω ∂P := by
      apply lintegral_mono
      intro ω
      simp only [Pi.mul_apply, f, g']
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpath ω)) hp.le
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hfm hgm
    have hf' : ∫⁻ ω, f ω ^ r ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (p * r * ξ * S ω)) ∂P := by
      apply lintegral_congr
      intro ω
      simp only [f]
      rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
        (by positivity), ← Real.exp_mul]
      congr 2
      ring
    have hg'' : ∫⁻ ω, g' ω ^ r' ∂P = ∫⁻ ω, ENNReal.ofReal (DX ω) ^ p' ∂P := by
      apply lintegral_congr
      intro ω
      simp only [g']
      rw [← ENNReal.rpow_mul, hpr']
    rw [hf', hg''] at hH
    calc ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤ ∫⁻ ω, (f * g') ω ∂P := hstep1
      _ ≤ _ := hH
      _ ≤ ENNReal.ofReal A ^ (1 / r) * ENNReal.ofReal B ^ (1 / r') := by
          gcongr
      _ = ENNReal.ofReal (A ^ (1 / r) * B ^ (1 / r')) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hB0 (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hK0 : 0 ≤ A ^ (1 / r) * B ^ (1 / r') := by positivity
  obtain ⟨hint, hroot⟩ := moment_root_of_lintegral_le hDSm hDS0 hp hK0 hmain
  refine ⟨hint, hroot.trans (le_of_eq ?_)⟩
  -- exponent bookkeeping
  have hAr : A ^ (1 / r) = C₁ ^ (1 / r) * (2 : ℝ) ^ (p * δ / 2 * n) := by
    rw [hAdef, Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 2
    field_simp
  have hBr : B ^ (1 / r') = C₂ ^ (1 / r') * (2 : ℝ) ^ (p * (γ + δ / 2) * n) := by
    rw [hBdef, Real.mul_rpow hC₂.le (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 2
    rw [← hpr']
    field_simp
  rw [hAr, hBr]
  have hprod : C₁ ^ (1 / r) * (2 : ℝ) ^ (p * δ / 2 * n) *
      (C₂ ^ (1 / r') * (2 : ℝ) ^ (p * (γ + δ / 2) * n)) =
      (C₁ ^ (1 / r) * C₂ ^ (1 / r')) * (2 : ℝ) ^ (p * (γ + δ) * n) := by
    have h2 : (2 : ℝ) ^ (p * δ / 2 * n) * (2 : ℝ) ^ (p * (γ + δ / 2) * n) =
        (2 : ℝ) ^ (p * (γ + δ) * n) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [← h2]
    ring
  rw [hprod, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
  congr 2
  field_simp
  ring

/-- **`SV04PointMomentsInput` holds for the sharp model** (dyadic realization `Y`), for
every finite family of buffered point geometries (open domain, connected buffer), at
`Q = Q_p = (1+γ_p)/ξ`, for every level `q` above a threshold `q₀ < 1` with `Q_p > 0`. -/
theorem sv04PointMomentsInput_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {ξ : ℝ} (hξ : 0 < ξ)
    (Gs : Finset (Space d × Space d × Set (Space d)))
    (hGs : ∀ g ∈ Gs, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q →
      SV04PointMomentsInput P ξ
        ((1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q)
          / ξ) (sharpPointField Y (dyadicRealization_continuous hY)) Gs := by
  classical
  set Xs := sharpPointField Y (dyadicRealization_continuous hY) with hXs
  have hper : ∀ g ∈ Gs, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P Xs ξ q →
      ∀ p : ℝ, 0 < p → p < 2 * ((1 + upperPointExponent P Xs ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Integrable (fun ω => (lfppDistOn ξ (Xs n ω) g.2.2 g.1 g.2.1) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (Xs n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P Xs ξ q) / ξ) - δ) * (n : ℝ)) := by
    intro g hg
    obtain ⟨B, hBc, hBU, hx, hy, hU⟩ := hGs g hg
    rw [← hx, ← hy, ← hU]
    exact point_moment_root_sharp hd K ρ hY hξ B hBc hBU
  choose! q₀f hq₀f using hper
  let q₀ : ℝ := Gs.fold max (1 / 2 : ℝ) q₀f
  have hq₀ge : ∀ g ∈ Gs, q₀f g ≤ q₀ := fun g hg =>
    (Finset.le_fold_max (q₀f g)).mpr (Or.inr ⟨g, hg, le_rfl⟩)
  have hq₀pos : 0 < q₀ :=
    lt_of_lt_of_le (by norm_num) ((Finset.le_fold_max (1 / 2 : ℝ)).mpr (Or.inl le_rfl))
  have hq₀1 : q₀ < 1 :=
    (Finset.fold_max_lt (1 : ℝ)).mpr ⟨by norm_num, fun g hg => (hq₀f g hg).2.1⟩
  refine ⟨q₀, hq₀pos, hq₀1, fun q hq hq1 hγ p hp hpQ δ hδ => ?_⟩
  have hC : ∀ g ∈ Gs, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω => (lfppDistOn ξ (Xs n ω) g.2.2 g.1 g.2.1) ^ p) P ∧
      (∫ ω, (lfppDistOn ξ (Xs n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p) ≤
        C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P Xs ξ q) / ξ) - δ) * (n : ℝ)) :=
    fun g hg => (hq₀f g hg).2.2 q (lt_of_le_of_lt (hq₀ge g hg) hq) hq1 hγ p hp hpQ δ hδ
  choose! Cf hCf using hC
  have hCf0 : ∀ g ∈ Gs, 0 ≤ Cf g := fun g hg => (hCf g hg).1.le
  refine ⟨1 + ∑ g ∈ Gs, Cf g, by linarith [Finset.sum_nonneg hCf0], fun n g hg => ?_⟩
  obtain ⟨hint, hle⟩ := (hCf g hg).2 n
  refine ⟨hint, hle.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Finset.single_le_sum hCf0 hg]

end SharpPointMoments

section SharpEnvelope

variable {d : ℕ} [NeZero d]

/-- **SV-04.16, all assertions of (4.11), for the sharp model, with no named input.** -/
theorem pointMomentEnvelope_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {ξ : ℝ} (hξ : 0 < ξ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hGs : ∀ g ∈ G, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q →
      ∀ {p : ℝ}, 0 < p →
        p < 2 * ((1 + upperPointExponent P
          (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) / ξ →
      ∀ {η : ℝ}, 0 < η →
      let X := sharpPointField Y (dyadicRealization_continuous hY)
      let χ := -upperPointExponent P X ξ q
      let A := s04PointMomentMaximum P ξ X p G hG
      (∀ n, 0 < A n) ∧
      (∀ n, (1 - q) ^ (1 / p) * pointQuantile P X ξ q n ≤ A n) ∧
      (∀ n, A n ≤ pointMomentEnvelope A χ η n) ∧
      (∀ n k : ℕ, k ≤ n →
        pointMomentEnvelope A χ η (n - k) / pointMomentEnvelope A χ η n ≤
          (2 : ℝ) ^ ((χ + η) * k)) ∧
      limsup (fun n : ℕ => Real.log (A n) / Real.log 2 / n) atTop = -χ ∧
      limsup (fun n : ℕ => Real.log (pointMomentEnvelope A χ η n) / Real.log 2 / n)
        atTop = -χ := by
  obtain ⟨q₀, hq₀, hq₀1, hmom⟩ := sv04PointMomentsInput_sharp hd K ρ hY hξ G hGs
  exact ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p hp hpQ η hη =>
    pointMomentEnvelope_source hd K hξ (hq₀.trans hq) hq1 hY G hG href
      (hmom q hq hq1 hγ) hp hpQ hη⟩

/-- SV-04.17, (4.12), for the sharp model: the point-moment input is discharged; the
only remaining input is the sharp-model Proposition 3.3 (`SV03RawSuccessiveMeshInput`
with `Y = H`), which §3 states but proves only for the convolution model. -/
theorem simultaneous_sharp_pointEnvelope_chain_of_raw (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    (ρ : Mollifier d) {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {ξ : ℝ} (hξ : 0 < ξ) (Wk : Set (Space d)) (C₀ : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hGs : ∀ g ∈ G, ∃ B : BufferedPointGeometry d, IsPreconnected B.V ∧ IsOpen B.U ∧
      B.x = g.1 ∧ B.y = g.2.1 ∧ B.U = g.2.2)
    (hraw : SV03RawSuccessiveMeshInput P ξ (sharpPointField Y (dyadicRealization_continuous hY))
      (sharpPointField Y (dyadicRealization_continuous hY)) Wk C₀) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q →
      ∀ {p ε : ℝ}, 0 < p →
        p < 2 * ((1 + upperPointExponent P
          (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) / ξ → 0 < ε →
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
          (∀ m n, MeasurableSet (E m n)) ∧
          Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
          (∀ m n, m ≤ n → ∀ ω ∈ E m n,
            ∀ x ∈ Wk, ∀ y ∈ Wk, ∀ U : Set (Space d), IsOpen U →
            maxDistance x y ≤ C₀ * rscale m →
            (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ Wk) →
            weightedDistanceIn ξ (sharpPointField Y (dyadicRealization_continuous hY) n ω) U x y /
              ENNReal.ofReal (pointMomentEnvelope (s04PointMomentMaximum P ξ
                (sharpPointField Y (dyadicRealization_continuous hY)) p G hG)
                (1 - ξ * ((1 + upperPointExponent P
                  (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ)) η n) ≤
              ENNReal.ofReal
              (C * ∑ k ∈ Finset.Icc m n,
                (2 : ℝ) ^ (-(ξ * ((1 + upperPointExponent P
                  (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) - ε) * k) *
                  Real.exp (ξ * sSup ((sharpPointField Y (dyadicRealization_continuous hY) k ω) ''
                    (tube A k {x} ∪ tube A k {y}))))) := by
  have hW := hY.whiteNoise
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, hq₀, hq₀1, hmom⟩ := sv04PointMomentsInput_sharp hd K ρ hY hξ G hGs
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p ε hp hpQ hε => ?_⟩
  exact simultaneous_sharp_pointEnvelope_chain hd P ξ _
    (sharpPointField Y (dyadicRealization_continuous hY))
    (fun n => measurable_contField (fun ω => (hY.band n).continuous ω) (hY.band n).measurable)
    Wk C₀ G hG href hraw (hmom q hq hq1 hγ) hp hpQ hε

end SharpEnvelope

end PositiveQMetric

#print axioms PositiveQMetric.sharp_stationary_sup_diff_exp_moment
#print axioms PositiveQMetric.sharp_upperPointExponent_eq_conv
#print axioms PositiveQMetric.point_moment_root_sharp
#print axioms PositiveQMetric.sv04PointMomentsInput_sharp
#print axioms PositiveQMetric.pointMomentEnvelope_sharp
#print axioms PositiveQMetric.simultaneous_sharp_pointEnvelope_chain_of_raw
