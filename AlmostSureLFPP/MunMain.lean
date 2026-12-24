import AlmostSureLFPP.MunDet
import AlmostSureLFPP.MedCrit
import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.SkelD2

/-!
# Step D2: the median of every normalizer of the limit is unique

`Z(v) = N(D_{h + v(f - ⟨f,σ⟩)})`, `f` the function of `exists_direction`. By the Weyl axiom `Z(v) = N(e^{ψv(f-⟨f,σ⟩)}·D_h)` almost surely for all `v` at once, so `Z` is continuous and tends to `∞`; by Cameron-Martin (`Dir.law_shift`) the law of `Z(v)` is absolutely continuous
with respect to the law of `Z(0)`. The criterion `Med.crit` (J17) gives the unique median.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mun

variable {d : ℕ}

/-- **`N(D_h) < ∞` almost surely**, with the charge of the libraries (`Skel.IsCh`). -/
theorem ae_finite (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {N : InternalDist d → ℝ≥0∞} (hq : Skel.IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hN : IsNormalizer q N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, N (AllChargeCovariance.intDist (D (h ω)).toExtMetric) < ∞ := by
  cases hN with
  | shell ha _ => exact Nzr.ae_shell_lt_top P h hd hD hh ha
  | square => exact Nzr.ae_square_lt_top P h hD hh
  | point hq0 =>
    have hU : IsConnected ((⟨obox 0 2, Nzr.isOpen_obox 0 2⟩ : TopologicalSpace.Opens (Space d)) : Set (Space d)) := (Nzr.convex_obox 0 2).isConnected ⟨0, Nzr.zero_mem_obox⟩
    have hne : (0 : Space d) ≠ HigherDimLFPP.e₁ d := (HigherDimLFPP.e₁_ne_zero (by omega)).symm
    cases hD with
    | plane hψ hD =>
      rcases hq with ⟨h3, -⟩ | ⟨-, hψ', hq⟩
      · omega
      have h4 := Nzr.ae_internal_lt_top_plane hq hD (U := Nzr.pullOpen ⟨obox 0 2, Nzr.isOpen_obox 0 2⟩) (hU.image _ planeIso.symm.continuous.continuousOn) ⟨_, mem_image_of_mem _ Nzr.zero_mem_obox⟩ ⟨_, mem_image_of_mem _ Nzr.e₁_mem_obox⟩
        (fun he => hne (planeIso.symm.injective he)) P _ (ST.isWholePlaneGFF_toPlane hh.1)
      filter_upwards [h4] with ω hω
      rw [← LSCMetric.ofPlanar_internal] at hω
      change AllChargeCovariance.intDist _ _ _ _ < ∞
      rw [Nzr.intDist_ofPlane]
      exact hω
    | higher hψ hd3 hD =>
      rcases hq with ⟨-, h3⟩ | ⟨h2, -⟩
      · obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
        rw [← h3 K] at hD hq0
        exact Nzr.ae_intDist_lt_top_higher hd3 K hψ hq0 hD hU Nzr.zero_mem_obox Nzr.e₁_mem_obox P h hh
      · omega

/-- A map whose image law has fewer sets of positive measure, and a function which is only almost everywhere measurable. -/
theorem comp_ac {E : Type*} [MeasurableSpace E] {μ : Measure E} {F : E → ℝ≥0∞} (hF : AEMeasurable F μ) {T : E → E} (hT : Measurable T) (hac : μ.map T ≪ μ) : AEMeasurable (fun x => F (T x)) μ ∧ μ.map (fun x => F (T x)) ≪ μ.map F := by
  have h1 : AEMeasurable (fun x => F (T x)) μ := (hF.mono_ac hac).comp_measurable hT
  refine ⟨h1, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hF hs] at h0
  rw [Measure.map_apply_of_aemeasurable h1 hs]
  exact le_antisymm ((Measure.le_map_apply hT.aemeasurable _).trans (hac h0).le) bot_le

/-- the weighted metrics `D_{g + vG}`, almost surely for all `v` at once -/
theorem ae_path (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {N : InternalDist d → ℝ≥0∞} (hD : IsLQGMetric ψ q D) (hN : IsNormalizer q N) {A B : Set (Space d)} (hA : IsCompact A) (hne : A.Nonempty)
    (hset : ∀ D : ExtMetric (Space d), setDist D A B ≤ N (AllChargeCovariance.intDist D)) {r : ℝ} (hr : 0 < r) (hrB : ∀ y ∈ B, 3 * r ≤ Metric.infDist y A) {G : C(Space d, ℝ)} (hG : ∀ x, |G x| ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (hGA : ∀ x, Metric.infDist x A ≤ 3 * r → κ ≤ G x) :
    ∀ᵐ g ∂(normLGFLaw d), Continuous (fun v : ℝ => N (AllChargeCovariance.intDist (D (addFun g (v • G))).toExtMetric)) ∧ Tendsto (fun v : ℝ => N (AllChargeCovariance.intDist (D (addFun g (v • G))).toExtMetric)) atTop (𝓝 ∞) := by
  obtain ⟨_, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hψ := Dir.pos_of_isLQGMetric hD
  filter_upwards [Dir.ae_weyl hD hid, Nzr.ae_continuous_val (normLGFLaw d) id hD hid] with g hw hc
  have hE : ∀ (v : ℝ) p, (fun v : ℝ => (D (addFun g (v • G))).toExtMetric) v p = expWeight ψ (fun x => v * G x) (D g) p := fun v p => hw (v • G) p
  exact ⟨normalizer_continuous hN hψ hG hE, normalizer_tendsto hA hne hset hr hrB hψ hκ hGA hc hE⟩

/-- `0 < N(D_h) < ∞` almost surely -/
theorem ae_pos_finite (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {N : InternalDist d → ℝ≥0∞} (hq : Skel.IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hN : IsNormalizer q N) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) (hset : ∀ D : ExtMetric (Space d), setDist D A B ≤ N (AllChargeCovariance.intDist D)) :
    ∀ᵐ g ∂(normLGFLaw d), 0 < N (AllChargeCovariance.intDist (D g).toExtMetric) ∧ N (AllChargeCovariance.intDist (D g).toExtMetric) < ∞ := by
  obtain ⟨_, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  refine (ae_finite hd hq hD hN (normLGFLaw d) id hid).mono fun g hg => ⟨?_, hg⟩
  have h1 : 0 < setDist (D g).toExtMetric A B := NonposCharge.Proofs.setDist_pos_of_disjoint (D g) hA hB hAB
  exact h1.trans_le (hset _)

/-- **D2 with the bounds**: the median of `N(D_h)` is unique, positive and finite. -/
theorem uniqMed (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {N : InternalDist d → ℝ≥0∞} (hq : Skel.IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hN : IsNormalizer q N)
    (hG : AEMeasurable (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) (normLGFLaw d)) :
    Skel.UniqMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) ∧ 0 < lowerMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) ∧
      lowerMed (normLGFLaw d) (fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)) < ∞ := by
  obtain ⟨_, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨A, B, hA, hB, hne, hAB, he, hset⟩ := exists_sets (by omega) hN
  obtain ⟨r, f, hr, hrB, hf, hcs, h01, h1, hs⟩ := exists_direction (by omega) hA hB hne hAB he
  -- the direction with its average removed
  set G : C(Space d, ℝ) := f - ContinuousMap.const _ (Dir.sav f) with hGd
  have hGx : ∀ x, G x = f x - Dir.sav f := fun x => rfl
  have hGv : ∀ v : ℝ, v • G = v • f - ContinuousMap.const _ (Dir.sav (v • f)) := fun v => by
    have h2 : Dir.sav (v • f) = v * Dir.sav f := integral_const_mul v _
    ext x
    change v * (f x - Dir.sav f) = v * f x - Dir.sav (v • f)
    rw [h2, mul_sub]
  let F : Distribution d → ℝ≥0∞ := fun g => N (AllChargeCovariance.intDist (D g).toExtMetric)
  let Z : ℝ → Distribution d → ℝ≥0∞ := fun v g => F (addFun g (v • G))
  have hZ0 : Z 0 = F := funext fun g => by change F (addFun g ((0 : ℝ) • G)) = F g; rw [zero_smul, HigherDimLQGMetric.addFun_zero]
  have hac : ∀ v : ℝ, (normLGFLaw d).map (fun g => addFun g (v • G)) ≪ normLGFLaw d := fun v => by
    have h2 := (Dir.law_shift hd (normLGFLaw d) hid (v • f) (contDiff_const.smul hf) (hcs.smul_left (f := fun _ => v))).1
    rw [← hGv, Measure.map_id] at h2
    exact h2
  have hZ := fun v : ℝ => comp_ac hG (HigherDimLQGMetric.measurable_addFun_left (v • G)) (hac v)
  have hG1 : ∀ x, |G x| ≤ 1 := fun x => by
    have h3 : 0 ≤ Dir.sav f := integral_nonneg fun x => (h01 x).1
    rw [hGx, abs_le]
    constructor <;> linarith [(h01 x).1, (h01 x).2]
  have key : Skel.UniqMed (normLGFLaw d) (Z 0) ∧ 0 < lowerMed (normLGFLaw d) (Z 0) ∧ lowerMed (normLGFLaw d) (Z 0) < ∞ := by
    refine Med.crit (fun v => (hZ v).1) ?_ ?_ fun v => ?_
    · rw [hZ0]; exact ae_pos_finite hd hq hD hN hA hB hAB hset
    · exact ae_path hd hD hN hA hne hset hr hrB hG1 (sub_pos.2 hs) fun x hx => by rw [hGx, h1 x hx]
    · rw [hZ0]; exact (hZ v).2
  rwa [hZ0] at key

/-- **Step D2.** -/
theorem main (d : ℕ) : Skel.StD2 d := fun hd _ _ _ _ hq hD hN hG => (uniqMed hd hq hD hN hG).1

end AlmostSureLFPP.Mun
