import AlmostSureLFPP.RwsCpm
import AlmostSureLFPP.RwsCoc
import AlmostSureLFPP.DirLaw

/-!
# C7: limits of rows are schemes on the space of noises

* `row_law`: the laws in a row of `S` are the laws of the same metrics for the setup `setup₀ S` on the space of noises.
* `sch_of_mem`: every element of `rowSet` which has the properties of C6 is an `IsSch` for the noise law of `S`.
* `sch_fin`: under its laws there are almost surely two different points at finite `D`-distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLQGMetric (addFun ofCont)
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_fine (S : Setup K P) : ∀ᵐ ω ∂P, S.Hfine ω = (setup₀ S).Hfine fun v => S.W v ω := by
  have hm := (measurable_noise S).aemeasurable (μ := P)
  have hF : IsFineVersion P S.W K ⟨1, zero_lt_one⟩ fun ω => (setup₀ S).Hfine fun v => S.W v ω := by
    refine ⟨(setup₀ S).fine.measurable.comp (measurable_noise S), fun φ => ?_⟩
    have h := (setup₀ S).fine.ae_pairing φ
    rw [setup₀_W] at h
    exact ae_of_ae_map hm h
  exact S01.fineVersion_ae_eq S.fine hF

theorem ae_finF (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) : ∀ᵐ ω ∂P, finF S θ o t ω = finF (setup₀ S) θ o t fun v => S.W v ω := by
  filter_upwards [ae_fine S, ae_sharp S (setup₀ S) (measurable_noise S).aemeasurable rfl (fun v ω => by rw [setup₀_W]) t] with ω h1 h2
  cases o with
  | none => rw [finF_none, finF_none, h2]
  | some κ =>
    rw [finF_some, finF_some]
    cases θ with
    | true => exact congrArg _ h1
    | false => exact congrArg (fun f => mollifiedField κ (dep t) (ofCont f)) h2

theorem row_law (S : Setup K P) {ψ : ℝ} (hψ : 0 ≤ ψ) {D : Distribution d → LSCMetric (Space d)} {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) (θ : Bool) (o : Option (Mollifier d)) (b : ℝ) (t : ℝ≥0) :
    (S.lawWith fun ω => ((S.barMet D ω).fam, (pathMet ψ (nfld ψ b (finF S θ o t ω))).fam)) = (setup₀ S).lawWith fun w => ((B w).fam, (pathMet ψ (nfld ψ b (finF (setup₀ S) θ o t w))).fam) := by
  refine NoiseLaw.ext ?_
  have hg : Measurable fun w : Noise d => (w, (B w).fam, (pathMet ψ (nfld ψ b (finF (setup₀ S) θ o t w))).fam) :=
    measurable_id.prodMk ((measurable_fam.comp hB.measurable).prodMk (((continuous_pathFam hψ).comp (continuous_nfld ψ b)).measurable.comp ((fin_low (setup₀ S) θ o t).mono (HigherDimLQGMetric.wnsComplete_le _ _) le_rfl)))
  rw [lawWith_self (setup₀_W S)]
  refine Eq.trans (Measure.map_congr ?_) (Measure.map_map hg (measurable_noise S)).symm
  filter_upwards [hB.ae_setup S, ae_finF S θ o t] with ω h1 h2
  change (_, _, _) = (_, _, _)
  rw [h1, h2]

omit [NeZero d] in
theorem scale_small {ρ : ℕ → ℝ} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (h : Tendsto (fun n => vk (ρ n) / t n) atTop (𝓝 0)) : Tendsto (fun n => (2 : ℝ) ^ (-(t n : ℝ)) * max (ρ n) 0) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (2 : ℝ) ^ (-((t n : ℝ) - vk (ρ n)))) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (far ht h))
    exact h2
  refine squeeze_zero (fun n => mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (le_max_right _ _)) (fun n => ?_) h1
  have h3 : (2 : ℝ) ^ vk (ρ n) = 16 * max (ρ n) 0 + 16 := Real.rpow_logb two_pos (by norm_num) (by have := le_max_right (ρ n) 0; positivity)
  have h4 := le_max_right (ρ n) 0
  rw [neg_sub, sub_eq_neg_add, Real.rpow_add two_pos, h3]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos two_pos _).le

theorem rad_of_adm [IsProbabilityMeasure P] (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) (θ : Bool) {o : Option (Mollifier d)} {ρ : ℝ} (h : (wld S hd hS θ).Adm o ρ) : Rad o (max ρ 0) := by
  rintro κ rfl
  have h1 : tsupport κ.1 ⊆ Metric.closedBall 0 ρ := by cases θ <;> exact h
  exact h1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))

/-- what is used of a sequence of cutoffs -/
structure Dat [IsProbabilityMeasure P] (S : Setup K P) (θ : Bool) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ : ℕ → ℝ) : Prop where
  rad : ∀ n, Rad (o n) (max (ρ n) 0)
  pos : ∀ n ε, 0 < a n ε

theorem sch_of_mem [IsProbabilityMeasure P] (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (hq : charge K ψ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ψ (charge K ψ) D) (S : Setup K P) {θ : Bool}
    {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) {o : ℕ → Option (Mollifier d)} {a : ℕ → Scale → ℝ} {ρ v : ℕ → ℝ} (hdat : Dat S θ o a ρ) {e : Env d} (he : e ∈ rowSet S θ ψ D o a ρ v)
    (hlo : ∀ j, ∀ᵐ p ∂(e.2.2 j).toMeasure, LimO p.2.1 ∧ LimO p.2.2) :
    ∃ (E : ℕ → ℕ → Noise d → ExtMetric (Space d)) (k : ℕ → ℕ → PosReal), IsSch (setup₀ S) ψ (fun _ _ => B) E (fun _ j => twoPow (chi K ψ * j)) k e.1 e.2.1 e.2.2 := by
  obtain ⟨m, t, -, ht, hr, -, h⟩ := he
  refine ⟨cE (setup₀ S) θ ψ (fun n => o (m n)) (fun n => a (m n)) t, cK (fun n => a (m n)) t, setup₀_W S, isCpt_bar hd hψ hq hD S hB,
    isCpt_cut hd (setup₀_W S) θ hψ (fun n => hdat.pos (m n)) (fun n => hdat.rad (m n)) ht (scale_small ht hr), fun j => ?_, fun j => ?_, fun j => ?_, hlo⟩
  · exact (((continuous_apply j).comp continuous_fst).tendsto e).comp h
  · exact (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto e).comp h
  · refine ((((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h).congr fun n => ?_
    exact row_law S hψ.le hB θ (o (m n)) (a (m n) (dep (t n - j : ℝ≥0))) (t n - j)

/-- the metric `D` has pairs of different points at finite distance -/
theorem bar_fin (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hD' : IsStrongExpMetric ψ (charge K ψ) D) (S : Setup K P)
    {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) : ∀ᵐ w ∂noiseLaw S, ∃ x y, x ≠ y ∧ B w (x, y) < ∞ := by
  filter_upwards [Dir.ae_fin (by omega) hD (noiseLaw S) (setup₀ S).h ((setup₀ S).isNormalizedLGF_h hd), ae_weylMet hd hψ hD' (setup₀ S), hB.ae_eq] with w ⟨⟨x, y⟩, h0, h1⟩ h2 h3
  refine ⟨x, y, fun hxy => h0 ?_, ?_⟩
  · subst hxy; exact (D ((setup₀ S).h w)).toExtMetric.isExtMetric.1 x
  · set f := ψ • (setup₀ S).G w with hf
    have h4 : (D ((setup₀ S).h w)).toExtMetric = weylMet (B w) (ew f) := by rw [h3]; exact h2 _
    have h5 : weylMet (B w) (ew f) (x, y) < ∞ := by rw [← h4]; exact lt_top_iff_ne_top.2 h1
    have h6 := weyl_lt_top (weylMet_isLocallyRegular (hB.regular w) (ew_cont f) (ew_pos f)) (-f) h5
    have h7 : (fun x => ew (-f) x * ew f x) = fun _ => 1 := funext fun x => by rw [ew, ew, ← Real.exp_add, ContinuousMap.neg_apply, neg_add_cancel, Real.exp_zero]
    rwa [weylMet_weylMet (hB.regular w) (ew_cont f) (ew_pos f) (ew_cont _) (ew_pos _), h7, weylMet_one (hB.regular w)] at h6

/-- the first metric of the limit is the metric `D` of the noise -/
theorem sch_fin {S : Setup K P} {ψ : ℝ} {B : Noise d → ExtMetric (Space d)} (hreg : ∀ w, IsLocallyRegular (B w)) {E : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal} {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}
    (H : IsSch (setup₀ S) ψ (fun _ _ => B) E k₁ k κ₁ κ₂ ν) (h : ∀ᵐ w ∂noiseLaw S, ∃ x y, x ≠ y ∧ B w (x, y) < ∞) : ∀ᵐ p ∂(ν 0).toMeasure, ∃ x y, x ≠ y ∧ famMet p.2.1 (x, y) < ∞ := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := S10Can.std (d := d)
  have hBm := H.c₁.meas 0 0
  have h1 := marg_eq (setup₀ S) (fun n => (H.c₁.meas n 0).prodMk (H.c₂.meas n 0)) (H.lim 0) (g := Prod.fst) continuous_fst measurable_fst (ρ := (setup₀ S).lawWith fun w => (B w).fam) tendsto_const_nhds
  rw [lawWith_self (setup₀_W S)] at h1
  have h2 : ∀ᵐ q ∂(noiseLaw S).map (fun w => (w, (B w).fam)), q.2 = (B q.1).fam :=
    (ae_map_iff (measurable_id.prodMk hBm).aemeasurable (measurableSet_eq_fun measurable_snd (hBm.comp measurable_fst))).2 (Eventually.of_forall fun _ => rfl)
  rw [← h1] at h2
  have h3 := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h2
  have h4 : ∀ᵐ p ∂(ν 0).toMeasure, ∃ x y, x ≠ y ∧ B p.1 (x, y) < ∞ := ae_of_ae_map measurable_fst.aemeasurable (by rw [H.fst 0]; exact h)
  filter_upwards [h3, h4] with p h5 ⟨x, y, hxy, h6⟩
  refine ⟨x, y, hxy, ?_⟩
  have h7 : p.2.1 = (B p.1).fam := h5
  rwa [h7, NonposCharge.famMet_fam (hreg _)]

end AlmostSureLFPP.Rws
