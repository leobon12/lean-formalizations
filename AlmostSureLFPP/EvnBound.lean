import AlmostSureLFPP.SlfLevel
import AlmostSureLFPP.MnwMain
import AlmostSureLFPP.SkelC5
import AlmostSureLFPP.EvnMeas
import AlmostSureLFPP.NerNear

/-!
# Step B1 (noise model), part 7: the coarse field of the scale one is bounded

`exists_bound`: for every `p > 0` there is `B` such that in every noise world with the kernel `K` the sharp cutoff at depth `l` is in `Wgt d B` off probability `p`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel
variable {d : ℕ}

theorem wgt_of_contDiff {f : C(Space d, ℝ)} (hf : ContDiff ℝ 1 f) : ∃ n : ℕ, f ∈ Wgt d n := by
  obtain ⟨b, hb⟩ := (isCompact_cbox (0 : Space d) 80).exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  let f' : C(Space d, ℝ) := f - ContinuousMap.const _ (f 0)
  have hf' : Differentiable ℝ f' := (hf.differentiable one_ne_zero).sub_const _
  have h1 : f' ∈ Wgt d (max b 0 * (√(d : ℝ) * 80 + 1)) := Mnw.wgt_of_fderiv hf' (sub_self _) (le_max_right _ _) (fun x hx => by
    have e : fderiv ℝ f' x = fderiv ℝ f x := fderiv_sub_const (f 0)
    rw [e]; exact (hb x hx).trans (le_max_left _ _)) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_ge (max b 0 * (√(d : ℝ) * 80 + 1) + |f 0|)
  have h0 := abs_nonneg (f 0)
  refine ⟨n, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h2 : |f x - f 0| ≤ _ := h1.1 x hx
    have h3 := abs_add_le (f x - f 0) (f 0)
    rw [sub_add_cancel] at h3
    linarith
  · have h2 := h1.2 x hx y hy
    have e : f' x - f' y = f x - f y := sub_sub_sub_cancel_right _ _ _
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable [NeZero d]

theorem ae_contDiff_ht {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) : ∀ᵐ ω ∂P, ContDiff ℝ 1 (S.ht n ω) := by
  have hv := S.band_le (s := 0) (t := n) (Nat.cast_nonneg n)
  filter_upwards [ae_contDiff_of_contDiff S.whiteNoise (contDiff_bandKer K 0 n) hv.continuous hv.ae_eq, S.ae_contDiff_g] with ω h h'
  exact (h.of_le (by exact_mod_cast le_top)).add ((h'.of_le (by exact_mod_cast le_top)).sub contDiff_const)

/-- **The coarse field of the scale one is bounded**, with a bound which depends only on the kernel, the depth `l` and `p`. -/
theorem exists_bound (hd : 3 ≤ d) (K : NoiseKernel d) (l : ℕ) {p : ℝ} (hp : 0 < p) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = some K →
    P {ω | W.cut none (dep l) ω ∉ Wgt d B} ≤ ENNReal.ofReal p := by
  obtain ⟨Ω₀, _, P₀, _, S, hS, hker⟩ := exists_noise hd K
  set W₀ : World (d := d) P₀ := .noise hd K S hS with hW₀
  have hcut : ∀ ω, W₀.cut none (dep l) ω = S.ht l ω := fun ω => S.hcut_sphere (l : ℝ≥0) ω
  have hl : (dep (l : ℝ)).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 l.cast_nonneg)
  let A : ℕ → Set Ω₀ := fun n => {ω | W₀.cut none (dep l) ω ∉ Wgt d n}
  have hm := (Slf.main_law d (by omega) P₀ P₀ W₀ W₀ rfl none 0 trivial (dep l) (Or.inr hl)).1.snd
  have hA : Tendsto (fun n => P₀ (A n)) atTop (𝓝 0) := by
    refine Ner.tendsto_measure_zero (fun n => hm.nullMeasurableSet_preimage (isClosed_wgt n).measurableSet.compl) ?_
    filter_upwards [ae_contDiff_ht S l] with ω hω
    obtain ⟨n, hn⟩ := wgt_of_contDiff hω
    filter_upwards [eventually_ge_atTop n] with m hm h
    refine h ?_
    rw [hcut]
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨fun x hx => (hn.1 x hx).trans hnm, fun x hx y hy => (hn.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hnm (norm_nonneg _))⟩
  obtain ⟨n, hn⟩ := (hA.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hp))).exists
  refine ⟨n, n.cast_nonneg, fun {Ω} _ P _ W hW => ?_⟩
  have h1 := Slf.main_law d (by omega) P₀ P W₀ W (hker.trans hW.symm) none 0 trivial (dep l) (Or.inr hl)
  have hW' : W.Adm none 0 := by cases W with
    | field _ _ => cases hW
    | noise _ _ _ _ => trivial
  have h2 := (Slf.main_law d (by omega) P P W W rfl none 0 hW' (dep l) (Or.inr hl)).1
  have hs : MeasurableSet {p : Distribution d × C(Space d, ℝ) | p.2 ∉ Wgt d n} := measurable_snd (isClosed_wgt n).measurableSet.compl
  have e := congrArg (fun μ => μ {p : Distribution d × C(Space d, ℝ) | p.2 ∉ Wgt d n}) h1.2
  simp only [Measure.map_apply_of_aemeasurable h1.1 hs, Measure.map_apply_of_aemeasurable h2 hs] at e
  exact e.symm.le.trans hn

end AlmostSureLFPP.Evn
