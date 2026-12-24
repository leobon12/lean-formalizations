import ThickPoints.SkelX
import ThickPoints.StatementCheckBall
import ThickPoints.StatementCheckThreshold

/-!
# The slope of the annular heights: uniqueness, all universes, independence of the kernel

* `bandSlope_univ`: `RT4.BandSlope` speaks of probability spaces in `Type`; the same holds on probability spaces in every universe (the noise and the bands are pushed forward to a space of paths in `Type`).
* `bandSlope_unique`: a band kernel has at most one slope (so `BandSlope` is not empty talk).
* `main_P15 : X.StS1 → RT4.StP15`: the kernel does not matter, since `S1` puts every slope between `-q(ξ)` and `-q(ξ) + d/ξ`, with the same charge `q(ξ)`, for every `ξ > 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Oj

variable {d : ℕ}

/-! ### Every universe -/

/-- The values of a noise and of its continuous bands: a space in `Type`. -/
abbrev PathSpace (d : ℕ) : Type := {p : (WhiteNoiseIndex d → ℝ) × (ℕ → Space d → ℝ) // ∀ n, Continuous (p.2 n)}

/-- `RT4.BandSlope` on a probability space in any universe. -/
theorem bandSlope_univ {K : Space d → ℝ} {a : ℝ} (ha : RT4.BandSlope d K a) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a) := by
  let Φ : Ω → PathSpace d := fun ω => ⟨(fun v => W v ω, fun n x => H n x ω), fun n => (hH n).continuous ω⟩
  have e1 : Measurable fun ω => fun v : WhiteNoiseIndex d => W v ω := Measurable.of_eval fun v => hW.measurable v
  have e2 : Measurable fun ω => fun (n : ℕ) (x : Space d) => H n x ω := Measurable.of_eval fun n => Measurable.of_eval fun x => (hH n).measurable x
  have hΦ : Measurable Φ := (e1.prodMk e2).subtype_mk
  have mW : ∀ v : WhiteNoiseIndex d, Measurable fun p : PathSpace d => p.1.1 v := fun v => (measurable_pi_apply v).comp (measurable_fst.comp measurable_subtype_coe)
  have mH : ∀ (n : ℕ) (x : Space d), Measurable fun p : PathSpace d => p.1.2 n x := fun n x =>
    (measurable_pi_apply x).comp ((measurable_pi_apply n).comp (measurable_snd.comp measurable_subtype_coe))
  have hW' : IsWhiteNoise (P.map Φ) fun (v : WhiteNoiseIndex d) (p : PathSpace d) => p.1.1 v := by
    refine ⟨mW, fun f c => ⟨(Finset.measurable_sum _ fun i _ => (mW (f i)).const_mul (c i)).aemeasurable, ?_⟩⟩
    rw [Measure.map_map (Finset.measurable_sum _ fun i _ => (mW (f i)).const_mul (c i)) hΦ]
    exact (hW.hasLaw f c).map_eq
  have hH' : IsBandSequence (P.map Φ) (fun (v : WhiteNoiseIndex d) (p : PathSpace d) => p.1.1 v) K fun n x p => p.1.2 n x := fun n =>
    ⟨fun p => p.2 n, mH n, fun x => (ae_map_iff hΦ.aemeasurable (measurableSet_eq_fun (mH n x) (mW _))).2 ((hH n).ae_eq x)⟩
  exact ae_of_ae_map hΦ.aemeasurable (ha (P.map Φ) _ _ hW' hH')

/-! ### Uniqueness -/

/-- A band kernel has at most one slope. -/
theorem bandSlope_unique {K : Space d → ℝ} (hK : IsBandKernel K) {a b : ℝ} (ha : RT4.BandSlope d K a) (hb : RT4.BandSlope d K b) : a = b := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have := hW.isProbabilityMeasure
  obtain ⟨ω, h1, h2⟩ := ((ha _ W H hW hH).and (hb _ W H hW hH)).exists
  exact tendsto_nhds_unique h1 h2

/-! ### Independence of the kernel -/

theorem exists_isCharge (hd : 1 ≤ d) (ξ : ℝ) : ∃ q, RT6.IsCharge d ξ q := by
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier hd
  have h1 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (0 : ℝ) < 1 / (100 * √d) := by positivity
  exact ⟨_, ϱ, 1 / (100 * √d) / 2, half_pos h2, half_lt_self h2, rfl⟩

/-- **P15** from S1: every band kernel has the same slope. -/
theorem main_P15 (h1 : X.StS1) : RT4.StP15 := by
  intro d K K' a hd hK hK' ha
  obtain ⟨b, hb, hbq⟩ := h1 hd K hK
  obtain ⟨b', hb', hbq'⟩ := h1 hd K' hK'
  obtain rfl := bandSlope_unique hK ha hb
  suffices h : a = b' by rwa [h]
  have key : ∀ ξ : ℝ, 0 < ξ → |a - b'| ≤ d / ξ := fun ξ hξ => by
    obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
    have e1 := hbq hξ hq
    have e2 := hbq' hξ hq
    exact abs_le.2 ⟨by linarith [e1.2, e2.1], by linarith [e1.1, e2.2]⟩
  have h2 : Tendsto (fun ξ : ℝ => (d : ℝ) / ξ) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have h3 : |a - b'| ≤ 0 := ge_of_tendsto h2 ((eventually_gt_atTop 0).mono key)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)

end ThickPoints.Oj
