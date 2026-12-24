import ThickPoints.OfCore
import ThickPoints.OfUniv
import ThickPoints.LaMain
import ThickPoints.SkelRT1
import ThickPoints.SkelRT4
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckBall
import HigherDimLQGMetric.DGZ.FKG

/-!
# Steps L8a, L8b, L8bPlane and P16

What is used of Section 2: `RT1.StF9b` (Lemma 2.2, for L8a) and `RT1.StF8as` (Lemma 2.1 almost surely, for L8b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist abs_log_acrossDist_sub_le isWhiteNoise_neg isBandVersion_neg)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (addConst sphereAvg)
open scoped unitInterval ENNReal

namespace ThickPoints.Of

variable {d : ℕ}

theorem isBandSequence_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) :
    IsBandSequence P (fun f ω => -W f ω) K (fun n x ω => -H n x ω) := fun n => isBandVersion_neg (hH n)

theorem tendsto_error (C c ξ : ℝ) : Tendsto (fun n : ℕ => ξ * (C * √n + c) / bandTime n) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (((h2.const_div_atTop C).add (Lf.tendsto_bandTime.const_div_atTop (c * Real.log 2))).const_mul (ξ / Real.log 2))
  rw [add_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn'.le).symm
  rw [bandTime]
  generalize √(n : ℝ) = s at *
  rw [e]
  field_simp

/-- L8a, first half, for probability spaces in `Type`. -/
theorem shell_type (h9 : RT1.StF9b) (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) {K : Space d → ℝ} (hK : IsBandKernel K) (z : Space d) {r : ℝ} (hr : 0 < r)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => -H n x ω) z (2 * r) r) / bandTime n) atTop (𝓝 (ξ * q - 1)) := by
  obtain ⟨ϱ, a, ha, ha', rfl⟩ := hq
  have hP : IsProbabilityMeasure P := HigherDimLFPP.IsWhiteNoise.isProbabilityMeasure hW
  obtain ⟨h, hh, hc⟩ := h9 K (AffineIsometry.id : Space d →ᵃⁱ[ℝ] Space d) hK (one_le_two.trans hd) P _ _ ⟨isWhiteNoise_neg hW, isBandSequence_neg hH⟩
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh).1
  obtain ⟨B, hB⟩ := (NonposCharge.isCompact_cbox z (2 * r)).isBounded.exists_norm_le
  filter_upwards [hc (ST.ofMollifier ϱ), La.main_L1 hd hξ ϱ ha ha' P _ hn z hr] with ω h1 h2
  obtain ⟨C, hC⟩ := h1 B
  let c : ℝ := -sphereAvg (h ω) 1 0
  change Tendsto (fun n : ℕ => Real.log (acrossDist ξ (mollify ϱ (RT6.rad n) (addConst (h ω) c)) z (2 * r) r) / bandTime n) atTop _ at h2
  have h3 := tendsto_error |C| |c| ξ
  have hb : ∀ᶠ n : ℕ in atTop, |Real.log (acrossDist ξ (fun x => -H n x ω) z (2 * r) r) / bandTime n - Real.log (acrossDist ξ (mollify ϱ (RT6.rad n) (addConst (h ω) c)) z (2 * r) r) / bandTime n| ≤
      ξ * (|C| * √n + |c|) / bandTime n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← sub_div, abs_div, abs_of_pos (bandTime_pos hn)]
    refine div_le_div_of_nonneg_right ?_ (bandTime_pos hn).le
    have hcont : Continuous (mollify ϱ (RT6.rad n) (addConst (h ω) c)) := (AlmostSureLFPP.ST.continuous_mollify_joint ϱ _).comp (Continuous.prodMk_right (RT6.rad n))
    refine (abs_log_acrossDist_sub_le ((hH n).continuous ω).neg hcont (by linarith) (M := |C| * √n + |c|) (by positivity) fun x hx => ?_).trans_eq (by rw [abs_of_pos hξ])
    have h4 := hC n hn (RT6.rad n) (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) le_rfl x (hB x hx.1)
    rw [← ST.smoothed_ofMollifier, ST.smoothed_addConst]
    change |smoothed (ST.ofMollifier ϱ) (RT6.rad n) (h ω) x - -H n x ω| ≤ _ at h4
    have h5 : C * √(n : ℝ) ≤ |C| * √n := by gcongr; exact le_abs_self C
    change |-H n x ω - _| ≤ _
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [neg_abs_le c, le_abs_self c, h4.1, h4.2]
  have h6 := (squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) h3).add h2
  rw [zero_add] at h6
  exact h6.congr fun n => by ring

/-- L8a for one shell, in every universe, with `A_n^ξ`. -/
theorem main_L8a (h9 : RT1.StF9b) : RT6.StL8a := by
  intro d hd ξ q hξ hq K hK Ω _ P W H hW hH
  have h1 : ∀ (z : Space d) (r : ℝ), 0 < r → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => -H n x ω) z (2 * r) r) / bandTime n) atTop (𝓝 (ξ * q - 1)) := fun z r hr =>
    ae_every_universe (Φ := fun f => Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => -f n x) z (2 * r) r) / bandTime n) atTop (𝓝 (ξ * q - 1)))
      (fun P W H hW hH => shell_type h9 hd hξ hq hK z hr P W H hW hH) P W H hW hH
  refine ⟨h1, ?_⟩
  filter_upwards [h1 0 1 one_pos] with ω h
  rw [mul_one] at h
  exact tendsto_passageHeight (by omega) hξ (fun n => (hH n).continuous ω) h

/-- Lemma 2.1, almost sure form: the oscillation is `o(n)`. -/
theorem ae_smallOsc (h8 : RT1.StF8as) {K : Space d → ℝ} (hK : IsBandKernel K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P, SmallOsc fun n x => H n x ω := by
  refine ae_every_universe (Φ := SmallOsc) (fun P W H hW hH => ?_) P W H hW hH
  filter_upwards [h8 K hK P W H ⟨hW, hH⟩] with ω h
  exact smallOsc_of_sqrt fun R κ => (h R κ).imp fun C hC n x hx => (hC n x hx).2

/-- **The comparison without a slope**: almost surely `A_n / t_n` is in the end in `[-q - η, -q + d/ξ + η]`, for every `η > 0`. With all `ξ` it gives the existence of the slope. -/
theorem ae_annularHeight_near (h9 : RT1.StF9b) (h8 : RT1.StF8as) (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) {K : Space d → ℝ} (hK : IsBandKernel K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ n : ℕ in atTop, -q - η ≤ annularHeight (fun x => H n x ω) / bandTime n ∧ annularHeight (fun x => H n x ω) / bandTime n ≤ -q + d / ξ + η := by
  filter_upwards [(main_L8a h9 hd hξ hq K hK P W H hW hH).2, ae_smallOsc h8 hK P W H hW hH] with ω h1 h2 η hη
  exact annularHeight_near (by omega) hξ (fun n => (hH n).continuous ω) h2 h1 hη

theorem main_L8b (h9 : RT1.StF9b) (h8 : RT1.StF8as) : RT6.StL8b := by
  intro d hd ξ q a hξ hq K hK ha
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have hP := HigherDimLFPP.IsWhiteNoise.isProbabilityMeasure hW
  obtain ⟨ω, h1, h2, h3⟩ := ((main_L8a h9 hd hξ hq K hK _ W H hW hH).2.and ((ae_smallOsc h8 hK _ W H hW hH).and (ha _ W H hW hH))).exists
  exact slope_bounds (by omega) hξ (fun n => (hH n).continuous ω) h2 h1 h3

/-- L8b in the plane follows from L8b, since the planar charge is positive. -/
theorem plane_of (h : RT6.StL8b) : RT6.StL8bPlane := by
  intro K a hK ha
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier one_le_two
  have hs : 0 < √((2 : ℕ) : ℝ) := by positivity
  have h1 : 0 < 1 / (200 * √((2 : ℕ) : ℝ)) := by positivity
  have h2 : 1 / (200 * √((2 : ℕ) : ℝ)) < 1 / (100 * √((2 : ℕ) : ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hξ : 0 < 2 / η := by positivity
  have h3 := (h le_rfl hξ ⟨ϱ, _, h1, h2, rfl⟩ K hK ha).1
  have h4 := (AlmostSureLFPP.Proofs.lfppCharge_plane (show 2 / η ∈ Ioi (0 : ℝ) from hξ) ϱ h1 h2).2
  have h5 : ((2 : ℕ) : ℝ) / (2 / η) = η := by push_cast; field_simp
  rw [h5] at h3
  linarith

theorem main_L8bPlane (h9 : RT1.StF9b) (h8 : RT1.StF8as) : RT6.StL8bPlane := plane_of (main_L8b h9 h8)

/-- P16: in the plane the slope is at most `0`. -/
theorem main_P16 (h9 : RT1.StF9b) (h8 : RT1.StF8as) : RT4.StP16 := fun a ha =>
  main_L8bPlane h9 h8 (ballKernel 2) a (ST.isBandKernel_ballKernel) ha

end ThickPoints.Of
