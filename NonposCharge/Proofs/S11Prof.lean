import NonposCharge.Proofs.S11ProfMean
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lemma 11.11 (`lem:profile`): profiles
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isClosed_cbox isOpen_obox obox_subset_cbox)
open HigherDimLQGMetric.DGZ
open scoped Manifold ContDiff

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Prof

/-- A smooth cutoff: `1` near the compact set `A ⊆ int A⁺`, `0` near the complement of `A⁺`, with a margin `δ`. -/
theorem exists_cutoff {A Ap : Set (Space d)} (hA : IsCompact A) (h : A ⊆ interior Ap) :
    ∃ (ψ : Space d → ℝ) (S : Set (Space d)) (δ : ℝ), ContDiff ℝ ∞ ψ ∧ IsCompact S ∧ S ⊆ Ap ∧ 0 < δ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ S, ψ x = 0) ∧ (∀ x ∈ A, ∀ y, dist y x < δ → ψ y = 1) ∧ ∀ x ∉ Ap, ∀ y, dist y x < δ → ψ y = 0 := by
  obtain ⟨S, hS, hAS, hSU⟩ := exists_compact_between hA isOpen_interior h
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, Space d) hA.isClosed hAS
  obtain ⟨U, hUo, hAU, hU⟩ := mem_nhdsSet_iff_exists.1 hf1
  obtain ⟨δ₁, hδ₁, h1⟩ := hA.exists_thickening_subset_open hUo hAU
  obtain ⟨δ₂, hδ₂, h2⟩ := hS.exists_thickening_subset_open isOpen_interior hSU
  refine ⟨f, S, min δ₁ δ₂, f.contMDiff.contDiff, hS, hSU.trans interior_subset, lt_min hδ₁ hδ₂, hf, hf0, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · exact hU (h1 (mem_thickening_iff.2 ⟨x, hx, hy.trans_le (min_le_left _ _)⟩))
  · refine hf0 y fun hyS => hx (interior_subset (h2 (mem_thickening_iff.2 ⟨y, hyS, ?_⟩)))
    rw [dist_comm]
    exact hy.trans_le (min_le_right _ _)

/-- For smooth `φ` with compact support in `S` there are test functions `v = α ⊗ φ`, supported at arbitrarily small scales, for which `Tv(x)` is a weighted mean of the values of `φ` near `x`. -/
theorem exists_testNoise (K : NoiseKernel d) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) {S : Set (Space d)} (hS : IsCompact S)
    (hφS : ∀ y ∉ S, φ y = 0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ v : TestNoise d, tsupport v.toFun ⊆ Ioo 0 ε ×ˢ S ∧ Continuous (v.T K) ∧
      ∀ (x : Space d) (m M : ℝ), (∀ y, dist y x < δ → φ y ∈ Icc m M) → v.T K x ∈ Icc m M := by
  obtain ⟨R, hR0, hK⟩ := exists_radius K
  obtain ⟨u₀, hu₀, hu1, hue, huR⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ < 1 ∧ u₀ < ε ∧ u₀ * R < δ := by
    have h1 : 0 < min (min 1 ε) (δ / (R + 1)) := by positivity
    obtain ⟨u, hu, hu'⟩ := exists_between h1
    refine ⟨u, hu, hu'.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hu'.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    have := (lt_div_iff₀ (by positivity : 0 < R + 1)).1 (hu'.trans_le (min_le_right _ _))
    nlinarith
  let α : ContDiffBump (3 / 4 * u₀) := ⟨u₀ / 8, u₀ / 4, by positivity, by linarith⟩
  have hα0 : ∀ u, 0 ≤ α u := fun u => α.nonneg
  have hαs : ∀ u, α u ≠ 0 → u ∈ Icc (u₀ / 2) u₀ := fun u hu => by
    have : u ∈ ball (3 / 4 * u₀) (u₀ / 4) := by
      have h := α.support_eq (E := ℝ)
      exact h ▸ (Function.mem_support.2 hu)
    rw [mem_ball, Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hα1 : 0 < α (3 / 4 * u₀) := α.pos_of_mem_ball (mem_ball_self α.rOut_pos)
  have hN := integral_meanWt_pos K (half_pos hu₀) α.continuous hα0 hαs (u₁ := 3 / 4 * u₀) ⟨by positivity, by linarith⟩ hα1
  set N := ∫ p, meanWt K α (0 : Space d) p with hNdef
  let F : ℝ × Space d → ℝ := fun p => α p.1 * φ p.2 / N
  have hFsm : ContDiff ℝ ∞ F := ((α.contDiff.comp contDiff_fst).mul (hφ.comp contDiff_snd)).div_const N
  have hFs : ∀ p, F p ≠ 0 → p ∈ Icc (u₀ / 2) u₀ ×ˢ S := fun p hp => by
    have h1 : α p.1 * φ p.2 ≠ 0 := fun h => hp (by simp only [F, h, zero_div])
    exact ⟨hαs _ (left_ne_zero_of_mul h1), by_contra fun h => right_ne_zero_of_mul h1 (hφS _ h)⟩
  have hts : tsupport F ⊆ Icc (u₀ / 2) u₀ ×ˢ S := closure_minimal hFs (isClosed_Icc.prod hS.isClosed)
  let v : TestNoise d := ⟨F, hFsm, (isCompact_Icc.prod hS).of_isClosed_subset (isClosed_tsupport _) hts,
    fun p hp => ⟨(half_pos hu₀).trans_le (hts hp).1.1, mem_univ _⟩⟩
  refine ⟨v, fun p hp => ⟨⟨(half_pos hu₀).trans_le (hts hp).1.1, (hts hp).1.2.trans_lt hue⟩, (hts hp).2⟩,
    continuous_T K v (half_pos hu₀) fun p hp => (hFs p hp).1.1, fun x m M h => ?_⟩
  have hT : v.T K x = (∫ p, meanWt K α x p * φ p.2) / N := by
    rw [TestNoise.T, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [v, F, meanWt]
    ring
  have hi := integrable_meanWt K (half_pos hu₀) α.continuous hαs x
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro hS hφS).exists_bound_of_continuous hφ.continuous
  rw [hT]
  refine mean_mem_Icc (meanWt_nonneg K hα0 x) hi ?_ ((integral_meanWt_eq K α x).trans hNdef.symm) hN fun p hp => h _ ?_
  · exact hi.mul_bdd (hφ.continuous.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun p => hB p.2)
  · exact (dist_le_of_meanWt_ne_zero K hR0 hK (fun u hu => by_contra fun h => absurd (hαs u h).2 (not_le.2 hu)) hp).trans_lt huR

theorem isCompact_of_cubical {A Ap : Set (Space d)} (hA : ∃ T, A = cubeUnion T) (h : A ⊆ interior Ap) (hs : Ap ⊆ obox (0 : Space d) 6.4) :
    IsCompact A := by
  obtain ⟨T, rfl⟩ := hA
  exact (isCompact_cbox 0 6.4).of_isClosed_subset (isClosed_cubeUnion T) ((h.trans interior_subset).trans (hs.trans (obox_subset_cbox _ _)))

end Prof

open Prof

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Lemma 11.11** (`lem:profile`). -/
theorem exists_profile (hd : 3 ≤ d) (hξ : 0 < ξ) (b₀ : ℕ) (A Ap V Vp : Set (Space d)) (lam mu : ℝ) (h : IsProfileData A Ap V Vp lam mu) :
    ∃ v : TestNoise d, IsProfile K ξ b₀ A Ap V Vp lam mu v := by
  have hAc : IsCompact A := isCompact_of_cubical (h.cubical A (by simp)) h.core fun x hx => (h.shell (Or.inl hx)).1
  have hVc : IsCompact V := isCompact_of_cubical (h.cubical V (by simp)) h.mark fun x hx => (h.shell (Or.inr hx)).1
  obtain ⟨ψ, S, δ, hψ, hS, hSA, hδ, hψI, hψS, hψ1, hψ0⟩ := exists_cutoff hAc h.core
  obtain ⟨χ, S', δ', hχ, hS', hSV, hδ', hχI, hχS, hχ1, hχ0⟩ := exists_cutoff hVc h.mark
  have hmu : 0 < mu := h.pos.trans h.lt
  have hL1 : 0 < -Real.log mu := neg_pos.2 (Real.log_neg hmu h.lt_one)
  have hL2 : 0 < Real.log mu - Real.log lam := sub_pos.2 (Real.log_lt_log h.pos h.lt)
  set L1 := -Real.log mu with hL1d
  set L2 := Real.log mu - Real.log lam with hL2d
  let φ : Space d → ℝ := fun y => (L1 * (1 - (1 - ψ y) * (1 - χ y)) + L2 * ψ y) / ξ
  have hφ : ContDiff ℝ ∞ φ :=
    ((contDiff_const.mul (contDiff_const.sub ((contDiff_const.sub hψ).mul (contDiff_const.sub hχ)))).add (contDiff_const.mul hψ)).div_const ξ
  have hφS : ∀ y ∉ S ∪ S', φ y = 0 := fun y hy => by
    simp only [φ, hψS y fun h => hy (Or.inl h), hχS y fun h => hy (Or.inr h)]
    simp
  obtain ⟨v, hvs, hvc, hv⟩ := exists_testNoise K hφ (hS.union hS') hφS (lt_min hδ hδ') (ε := (2 : ℝ) ^ (-(b₀ : ℝ))) (by positivity)
  have hw : ∀ y, 0 ≤ 1 - (1 - ψ y) * (1 - χ y) ∧ 1 - (1 - ψ y) * (1 - χ y) ≤ 1 := fun y => by
    have h1 := hψI y; have h2 := hχI y
    constructor
    · nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg h1.1 h2.1, mul_nonneg (sub_nonneg.2 h1.2) h2.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)]
  have hall : ∀ y, φ y ∈ Icc 0 ((L1 + L2) / ξ) := fun y => by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg hL1.le (hw y).1) (mul_nonneg hL2.le (hψI y).1)) hξ.le, ?_⟩
    refine div_le_div_of_nonneg_right ?_ hξ.le
    nlinarith [mul_le_mul_of_nonneg_left (hw y).2 hL1.le, mul_le_mul_of_nonneg_left (hψI y).2 hL2.le]
  have hall' : ∀ x, v.T K x ∈ Icc 0 ((L1 + L2) / ξ) := fun x => hv x _ _ fun y _ => hall y
  have hzero : ∀ x ∉ Ap ∪ Vp, v.T K x = 0 := fun x hx => by
    have := hv x 0 0 fun y hy => by
      simp only [φ, hψ0 x (fun h => hx (Or.inl h)) y (hy.trans_le (min_le_left _ _)),
        hχ0 x (fun h => hx (Or.inr h)) y (hy.trans_le (min_le_right _ _))]
      simp
    exact le_antisymm this.2 this.1
  have e1 : lam = Real.exp (-ξ * ((L1 + L2) / ξ)) := by
    rw [show -ξ * ((L1 + L2) / ξ) = Real.log lam by rw [hL1d, hL2d]; field_simp; ring, Real.exp_log h.pos]
  have e2 : mu = Real.exp (-ξ * (L1 / ξ)) := by
    rw [show -ξ * (L1 / ξ) = Real.log mu by rw [hL1d]; field_simp, Real.exp_log hmu]
  have anti : ∀ s t : ℝ, s ≤ t → Real.exp (-ξ * t) ≤ Real.exp (-ξ * s) := fun s t hst => Real.exp_le_exp.2 (by nlinarith)
  refine ⟨v, ⟨fun p hp => ⟨(hvs hp).1, ?_⟩, ⟨hvc, fun x => (hall' x).1, fun x hx => hzero x fun hx' => hx ?_⟩, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · have := h.shell (union_subset_union hSA hSV (hvs hp).2)
    exact ⟨fun i => (this.1 i).le.trans (by norm_num), fun h => this.2 fun i => (h i).le.trans (by norm_num)⟩
  · have := h.shell hx'
    exact ⟨fun h => this.2 fun i => (h i).trans (by norm_num), fun i => (this.1 i).trans (by norm_num)⟩
  · exact e1.le.trans (anti _ _ (hall' x).2)
  · simpa using anti 0 _ (hall' x).1
  · have := hv x ((L1 + L2) / ξ) ((L1 + L2) / ξ) fun y hy => by
      simp only [φ, hψ1 x hx y (hy.trans_le (min_le_left _ _))]
      simp
    rw [le_antisymm this.2 this.1, ← e1]
  · have := hv x (L1 / ξ) ((L1 + L2) / ξ) fun y hy => by
      refine ⟨?_, (hall y).2⟩
      simp only [φ, hχ1 x hx y (hy.trans_le (min_le_right _ _))]
      refine div_le_div_of_nonneg_right ?_ hξ.le
      simpa using mul_nonneg hL2.le (hψI y).1
    exact (anti _ _ this.1).trans e2.ge
  · have := hv x 0 (L1 / ξ) fun y hy => by
      refine ⟨(hall y).1, ?_⟩
      simp only [φ, hψ0 x hx y (hy.trans_le (min_le_left _ _))]
      refine div_le_div_of_nonneg_right ?_ hξ.le
      simpa using mul_le_mul_of_nonneg_left (hχI y).2 hL1.le
    exact e2.le.trans (anti _ _ this.2)
  · rw [hzero x hx, mul_zero, Real.exp_zero]

end NonposCharge.Proofs
