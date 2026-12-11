import PositiveQMetric.S03.MeshLabels
import HigherDimLQGMetric.WNSplit.Sigma

/-!
# Fine-label probabilities, deterministic support and finite dependence

SV-03.6–7, paper (3.3), text lines 770–792 (PDF p. 15). All labels are the
literal, deterministically modified labels of `MeshLabels`. No independence
between different mesh levels is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox nbr)
open HigherDimLQGMetric.DGZ (two_smul_apply)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A finite union over the `2d` signed neighbors; edge independence is unnecessary. -/
theorem meshGood_failure_of_distance_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℝ) (F : Ω → C(Space d, ℝ))
    {s : ℝ} (hs : 0 < s) (b : ℝ) (Wplus : Set (Space d)) (D : Ω → ℝ)
    (hD : Measurable D) {q : ℝ≥0∞} (hcdf : q ≤ P {ω | D ω ≤ b})
    (hlaw : ∀ (v : Zd d) (i : Fin d) (neg : Bool),
      IdentDistrib (fun ω => lfppDistOn ξ (F ω) (obox (latPt s v) (2 * s))
        (latPt s v) (latPt s (nbr v i neg))) (fun ω => s * D ω) P P) (v : Zd d) :
    P (meshGood ξ F s b Wplus v)ᶜ ≤ 2 * d * (1 - q) := by
  have hone : P {ω | b < D ω} ≤ 1 - q := by
    have he : {ω | b < D ω} = {ω | D ω ≤ b}ᶜ := by ext ω; simp
    rw [he, prob_compl_eq_one_sub (measurableSet_le hD measurable_const)]
    exact tsub_le_tsub_left hcdf 1
  have hsub : (meshGood ξ F s b Wplus v)ᶜ ⊆
      ⋃ i : Fin d, ⋃ neg : Bool, {ω | s * b < lfppDistOn ξ (F ω)
        (obox (latPt s v) (2 * s)) (latPt s v) (latPt s (nbr v i neg))} := by
    intro ω hω
    have hh : ∃ w, LAdj v w ∧ s * b < lfppDistOn ξ (F ω)
        (obox (latPt s v) (2 * s)) (latPt s v) (latPt s w) := by
      by_contra h
      apply hω
      right
      intro w hw
      exact le_of_not_gt (fun hlt => h ⟨w, hw, hlt⟩)
    obtain ⟨w, hw, hcost⟩ := hh
    obtain ⟨i, neg, rfl⟩ := DGZ.exists_eq_nbr hw
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨neg, hcost⟩⟩
  have hedge (i : Fin d) (neg : Bool) :
      P {ω | s * b < lfppDistOn ξ (F ω) (obox (latPt s v) (2 * s))
        (latPt s v) (latPt s (nbr v i neg))} ≤ 1 - q := by
    have h := (hlaw v i neg).measure_mem_eq (measurableSet_Ioi (a := s * b))
    have he : (fun ω => s * D ω) ⁻¹' Ioi (s * b) = {ω | b < D ω} := by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_setOf_eq, mul_lt_mul_iff_right₀ hs]
    rw [he] at h
    exact h.le.trans hone
  calc P (meshGood ξ F s b Wplus v)ᶜ
      ≤ P (⋃ i : Fin d, ⋃ neg : Bool, {ω | s * b < lfppDistOn ξ (F ω)
        (obox (latPt s v) (2 * s)) (latPt s v) (latPt s (nbr v i neg))}) := measure_mono hsub
    _ ≤ ∑ i : Fin d, ∑ neg : Bool, P {ω | s * b < lfppDistOn ξ (F ω)
        (obox (latPt s v) (2 * s)) (latPt s v) (latPt s (nbr v i neg))} :=
      (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin d, ∑ _neg : Bool, (1 - q) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun neg _ => hedge i neg
    _ = 2 * d * (1 - q) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring

/-- Equation (3.3), with the actual fine-convolution field and its literal lower quantile. -/
theorem meshGood_failure {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (hmn : m ≤ n)
    (Wplus : Set (Space d)) (v : Zd d) :
    P (meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
      (pointQuantile P (fun k => X k) ξ q (n - m)) Wplus v)ᶜ ≤
        2 * d * (1 - ENNReal.ofReal q) := by
  exact meshGood_failure_of_distance_law P ξ _ (rscale_pos m) _ Wplus _
    (measurable_pointDistance ξ (fun k => X k) (fun k => hX k) (n - m))
    (point_quantile_cdf P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 (n - m))
    (fun v i neg => fine_neighbor_distance_law hd h210 hsym hmn ξ v i neg) v

/-- The fixed inspection cube gives a deterministic containing lattice box. -/
theorem meshGood_bad_boxF {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (F : Ω → C(Space d, ℝ)) {s : ℝ} (hs : 0 < s) (b : ℝ)
    {Wplus : Set (Space d)} {z : Space d} {R : ℝ} (hW : Wplus ⊆ cbox z R)
    {N : ℕ} (hN : ‖z‖ + R ≤ s * (N : ℝ)) (ω : Ω) :
    {v | ω ∉ meshGood ξ F s b Wplus v} ⊆ (↑(boxF (0 : Zd d) N) : Set (Zd d)) := by
  intro v hv
  apply mem_boxF.mpr
  intro i
  have hmem := hW (meshGood_bad_subset ξ F s b Wplus ω hv)
  have ht := abs_sub_le (latPt s v i) (z i) 0
  have hz := DGZ.abs_apply_le_norm z i
  have ht' : |latPt s v i| ≤ R + ‖z‖ := by
    have h := ht.trans (by simpa only [sub_zero] using add_le_add (hmem i) hz)
    simpa only [sub_zero] using h
  have hb : |s * (v i : ℝ)| ≤ s * (N : ℝ) := by
    simpa only [DGZ.latPt_apply] using ht'.trans (by linarith)
  have hb' : |(v i : ℝ)| ≤ (N : ℝ) := by
    rw [abs_mul, abs_of_pos hs] at hb
    nlinarith
  simpa only [Pi.zero_apply, sub_zero] using (show |v i| ≤ (N : ℤ) by exact_mod_cast hb')

/-- Finite bad support holds for every outcome. -/
theorem meshGood_bad_finite {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (F : Ω → C(Space d, ℝ)) {s : ℝ} (hs : 0 < s) (b : ℝ)
    {Wplus : Set (Space d)} {z : Space d} {R : ℝ} (hW : Wplus ⊆ cbox z R) (ω : Ω) :
    {v | ω ∉ meshGood ξ F s b Wplus v}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((‖z‖ + R) / s)
  apply (boxF 0 N).finite_toSet.subset
  exact meshGood_bad_boxF ξ F hs b hW (by simpa only [mul_comm s] using (div_le_iff₀ hs).mp hN) ω

/-- The site count of a fixed physical inspection box is `O(2^(dm))`. -/
theorem dyadic_inspection_card_bound (d N m : ℕ) :
    (boxF (0 : Zd d) (N * 2 ^ m)).card ≤ (2 * N + 1) ^ d * 2 ^ (d * m) := by
  rw [card_boxF]
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  calc (2 * (N * 2 ^ m) + 1) ^ d ≤ ((2 * N + 1) * 2 ^ m) ^ d := by
        gcongr
        nlinarith
    _ = (2 * N + 1) ^ d * 2 ^ (d * m) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm m d]

/-- Enlarging a space-scale noise region enlarges its completed sigma algebra. -/
theorem noiseSigma_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    {A B : Set (Space d)} (hAB : A ⊆ B) {a b : ℝ} (hab : a ≤ b) :
    HigherDimLQGMetric.wnsSigma P W A a ≤ HigherDimLQGMetric.wnsSigma P W B b := by
  have hspace : HigherDimLQGMetric.wnsNoiseSpace A a ⊆
      HigherDimLQGMetric.wnsNoiseSpace B b := by
    intro f hf
    change ∀ᵐ p ∂volume, p ∉ Ioo 0 b ×ˢ B → (f : ℝ × Space d → ℝ) p = 0
    filter_upwards [hf] with p hp hnot
    apply hp
    intro hmem
    exact hnot ⟨⟨hmem.1.1, hmem.1.2.trans_le hab⟩, hAB hmem.2⟩
  let mb := HigherDimLQGMetric.wnsSigma0 W B b
  have hm : Measurable[mb]
      (fun ω (f : HigherDimLQGMetric.wnsNoiseSpace A a) => W f ω) := by
    letI : MeasurableSpace Ω := mb
    exact measurable_pi_iff.mpr fun f => HigherDimLQGMetric.measurable_wnsSigma0 W (hspace f.2)
  intro E hE
  obtain ⟨hE, T, hT, hET⟩ := hE
  exact ⟨hE, T, hm.comap_le T hT, hET⟩

/-- The exact `R_g=2+R_K+Rρ` noise footprint of a good fine label. -/
theorem meshGood_noise_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    {F : CutoffPair → Ω → C(Space d, ℝ)} {R_K Rρ : ℝ}
    (hloc : FineRestrictionInput P W F R_K Rρ) {m n : ℕ} (hmn : m ≤ n)
    (ξ b : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (rscale m) v) ((2 + R_K + Rρ) * rscale m)) (rscale m)]
      (meshGood ξ (F (natCutoffs m n hmn)) (rscale m) b Wplus v) := by
  let mb := HigherDimLQGMetric.wnsSigma P W
    (cbox (latPt (rscale m) v) ((2 + R_K + Rρ) * rscale m)) (rscale m)
  have hm : Measurable[mb]
      (fun ω (x : cbox (latPt (rscale m) v) (2 * rscale m)) =>
        F (natCutoffs m n hmn) ω x) := by
    letI : MeasurableSpace Ω := mb
    apply measurable_pi_iff.mpr
    intro x
    have h := hloc (natCutoffs m n hmn) (latPt (rscale m) v)
      (2 * rscale m) (mul_nonneg (by norm_num) (rscale_pos m).le) x x.2
    have hscale : (dyadicScale (natCutoffs m n hmn).1.1).1 = rscale m := dyadicScale_nat m
    have hr : 2 * rscale m + (R_K + Rρ) * rscale m =
        (2 + R_K + Rρ) * rscale m := by ring
    rw [hscale, hr] at h
    exact h
  exact hm.comap_le _ (meshGood_local ξ _ (rscale_pos m) b Wplus v)

/-- A finer footprint at any of the `13^d` inspected vertices stays in the
literal `3s+R_g s/2` coarse footprint. -/
theorem fine_footprint_subset {d : ℕ} {s Rg Rn : ℝ} (hs : 0 < s)
    (hRn : 3 + Rg / 2 ≤ Rn) (v w : Zd d) (hw : WithinInf 6 w (2 • v)) :
    cbox (latPt (s / 2) w) (Rg * (s / 2)) ⊆ cbox (latPt s v) (Rn * s) := by
  intro x hx i
  have hwi : |(w i : ℝ) - 2 * (v i : ℝ)| ≤ 6 := by
    have h := hw i
    simp only [two_smul_apply] at h
    exact_mod_cast h
  have hc : |latPt (s / 2) w i - latPt s v i| ≤ 3 * s := by
    simp only [DGZ.latPt_apply]
    rw [show s / 2 * (w i : ℝ) - s * (v i : ℝ) =
      s / 2 * ((w i : ℝ) - 2 * (v i : ℝ)) by ring,
      abs_mul, abs_of_pos (half_pos hs)]
    nlinarith
  have ht := abs_sub_le (x i) (latPt (s / 2) w i) (latPt s v i)
  have hr := mul_le_mul_of_nonneg_right hRn hs.le
  exact ht.trans ((add_le_add (hx i) hc).trans (by nlinarith))

/-- Nice labels use one common coarse-scale noise footprint; no cross-level
independence is needed or asserted. -/
theorem meshNice_noise_local_of_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    (Good Fine : Zd d → Set Ω) {s Rg Rn : ℝ} (hs : 0 < s)
    (hRn1 : Rg ≤ Rn) (hRn2 : 3 + Rg / 2 ≤ Rn)
    (hGood : ∀ v, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt s v) (Rg * s)) s] (Good v))
    (hFine : ∀ w, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (s / 2) w) (Rg * (s / 2))) (s / 2)] (Fine w)) (v : Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt s v) (Rn * s)) s] (meshNice Good Fine v) := by
  apply MeasurableSet.inter
  · apply noiseSigma_mono P W _ le_rfl _ (hGood v)
    intro x hx i
    exact (hx i).trans (mul_le_mul_of_nonneg_right hRn1 hs.le)
  · apply MeasurableSet.iInter
    intro w
    exact noiseSigma_mono P W (fine_footprint_subset hs hRn2 v w w.2)
      (by linarith) _ (hFine w)

/-- Cubical noise footprints are disjoint once the lattice sites are separated
by more than twice their mesh-unit radius. -/
theorem noise_footprints_disjoint {d : ℕ} {s R : ℝ} (hs : 0 < s) {r : ℤ}
    (hR : 2 * R ≤ (r : ℝ)) {v w : Zd d} (hvw : ¬ WithinInf r v w) :
    Disjoint (cbox (latPt s v) (R * s)) (cbox (latPt s w) (R * s)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi⟩ := not_forall.mp hvw
  have hsep : (r : ℝ) < |(v i : ℝ) - (w i : ℝ)| := by
    have h := lt_of_not_ge hi
    exact_mod_cast h
  have hcent : s * |(v i : ℝ) - (w i : ℝ)| ≤ R * s + R * s := by
    calc s * |(v i : ℝ) - (w i : ℝ)| = |latPt s v i - latPt s w i| := by
          simp only [DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos hs]
      _ ≤ |latPt s v i - x i| + |x i - latPt s w i| := abs_sub_le _ _ _
      _ ≤ R * s + R * s := add_le_add (by simpa only [abs_sub_comm] using hx i) (hy i)
  have hlt := mul_lt_mul_of_pos_left hsep hs
  have hle := mul_le_mul_of_nonneg_right hR hs.le
  nlinarith

/-- Exact separated-set product bound, derived from the actual white noise. -/
theorem productBound_of_noise_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (Bad : Zd d → Set Ω) {s R : ℝ} (hs : 0 < s) {r : ℤ}
    (hR : 2 * R ≤ (r : ℝ))
    (hlocal : ∀ v, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt s v) (R * s)) s] (Bad v)) : ProductBound P Bad r := by
  intro S hS
  have hind := HigherDimLQGMetric.iIndep_wnsSigma hW
    (S := fun v : S => cbox (latPt s v) (R * s)) (by
      intro v w hne
      apply noise_footprints_disjoint hs hR
      exact hS v v.2 w w.2 (fun he => hne (Subtype.ext he))) s
  have h := hind.meas_iInter (s := fun v : S => Bad v) (fun v => hlocal v)
  have he : (⋂ v ∈ S, Bad v) = ⋂ v : S, Bad v := by ext ω; simp only [mem_iInter, Subtype.forall]
  rw [he, h, Finset.prod_coe_sort S (fun v => P (Bad v))]

private theorem mesh_rscale_succ (m : ℕ) : rscale (m + 1) = rscale m / 2 := by
  simp only [rscale, pow_succ, div_eq_mul_inv]

private theorem mesh_rscale_mul_two_pow (m : ℕ) : rscale m * (2 : ℝ) ^ m = 1 := by
  rw [rscale, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

/-- The deterministic lattice support bound at integer cutoffs. -/
theorem meshGood_bad_dyadic_boxF {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (F : Ω → C(Space d, ℝ)) (m : ℕ) (b : ℝ)
    {Wplus : Set (Space d)} {z : Space d} {R : ℝ} (hW : Wplus ⊆ cbox z R)
    {N : ℕ} (hN : ‖z‖ + R ≤ (N : ℝ)) (ω : Ω) :
    {v | ω ∉ meshGood ξ F (rscale m) b Wplus v} ⊆
      (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d)) := by
  apply meshGood_bad_boxF ξ F (rscale_pos m) b hW
  have he : rscale m * ((N * 2 ^ m : ℕ) : ℝ) = (N : ℝ) := by
    push_cast
    nlinarith [mesh_rscale_mul_two_pow m]
  rwa [he]

/-- A quantified version of the finite-support niceness adapter. -/
theorem meshNice_bad_boxF {d : ℕ} {Ω : Type*} (Good Fine : Zd d → Set Ω)
    {A B : ℕ} (hG : ∀ ω, {v | ω ∉ Good v} ⊆ (↑(boxF (0 : Zd d) A) : Set (Zd d)))
    (hF : ∀ ω, {v | ω ∉ Fine v} ⊆ (↑(boxF (0 : Zd d) B) : Set (Zd d))) (ω : Ω) :
    {v | ω ∉ meshNice Good Fine v} ⊆
      (↑(boxF (0 : Zd d) (max A (B + 6))) : Set (Zd d)) := by
  intro v hv
  apply mem_boxF.mpr
  by_cases hvg : ω ∈ Good v
  · have hw : ∃ w, WithinInf 6 w (2 • v) ∧ ω ∉ Fine w := by
      by_contra h
      apply hv
      refine ⟨hvg, ?_⟩
      simp only [mem_iInter]
      intro w
      by_contra hwf
      exact h ⟨w, w.2, hwf⟩
    obtain ⟨w, hwv, hwf⟩ := hw
    intro i
    have hw' := (mem_boxF.mp (hF ω hwf)) i
    have hv' := hwv i
    simp only [two_smul_apply, Pi.zero_apply, sub_zero] at hw' hv' ⊢
    rw [abs_le] at hw' hv' ⊢
    have hmax : (B : ℤ) + 6 ≤ (max A (B + 6) : ℕ) := by exact_mod_cast le_max_right A (B + 6)
    omega
  · exact (mem_boxF.mp (hG ω hvg)).mono (by exact_mod_cast le_max_left A (B + 6))

/-- Both modified levels fit in one fixed inspection box of `O(2^(dm))` sites. -/
theorem meshNice_bad_dyadic_boxF {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (F G : Ω → C(Space d, ℝ)) (m : ℕ) (b c : ℝ)
    {Wplus : Set (Space d)} {z : Space d} {R : ℝ} (hW : Wplus ⊆ cbox z R)
    {N : ℕ} (hN : ‖z‖ + R ≤ (N : ℝ)) (ω : Ω) :
    {v | ω ∉ meshNice (meshGood ξ F (rscale m) b Wplus)
      (meshGood ξ G (rscale (m + 1)) c Wplus) v} ⊆
      (↑(boxF (0 : Zd d) ((2 * N + 6) * 2 ^ m)) : Set (Zd d)) := by
  intro v hv
  have h := meshNice_bad_boxF _ _
    (meshGood_bad_dyadic_boxF ξ F m b hW hN)
    (meshGood_bad_dyadic_boxF ξ G (m + 1) c hW hN) ω hv
  apply mem_boxF.mpr
  apply (mem_boxF.mp h).mono
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hmax : max (N * 2 ^ m) (N * 2 ^ (m + 1) + 6) ≤ (2 * N + 6) * 2 ^ m := by
    rw [max_le_iff, pow_succ]
    constructor <;> nlinarith
  exact_mod_cast hmax

/-- The source nice label has the common `max(R_g,3+R_g/2)` noise footprint. -/
theorem meshNice_noise_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    {F : CutoffPair → Ω → C(Space d, ℝ)} {R_K Rρ : ℝ}
    (hloc : FineRestrictionInput P W F R_K Rρ) {m n : ℕ} (hmn : m < n)
    (ξ b c : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (rscale m) v)
        (max (2 + R_K + Rρ) (3 + (2 + R_K + Rρ) / 2) * rscale m)) (rscale m)]
      (meshNice (meshGood ξ (F (natCutoffs m n hmn.le)) (rscale m) b Wplus)
        (meshGood ξ (F (natCutoffs (m + 1) n hmn)) (rscale (m + 1)) c Wplus) v) := by
  apply meshNice_noise_local_of_local P W _ _ (rscale_pos m)
    (le_max_left _ _) (le_max_right _ _)
    (meshGood_noise_local P W hloc hmn.le ξ b Wplus)
  intro w
  have h := meshGood_noise_local P W hloc (show m + 1 ≤ n from hmn) ξ c Wplus w
  rw [mesh_rscale_succ] at h
  exact h

/-- The probability bound for the common successive-level nice label. -/
theorem meshNice_failure_quantile {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (hmn : m < n)
    (Wplus : Set (Space d)) (v : Zd d) :
    P (meshNice
      (meshGood ξ (F (natCutoffs m n hmn.le)) (rscale m)
        (pointQuantile P (fun k => X k) ξ q (n - m)) Wplus)
      (meshGood ξ (F (natCutoffs (m + 1) n hmn)) (rscale (m + 1))
        (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) Wplus) v)ᶜ ≤
      (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) := by
  exact meshNice_failure P _ _
    (meshGood_failure hd P h210 hsym hX ξ q hq0 hq1 hmn.le Wplus)
    (meshGood_failure hd P h210 hsym hX ξ q hq0 hq1 (show m + 1 ≤ n from hmn) Wplus) v

/-- A single deterministic range and inspection count work for every cutoff
and every quantile level. These are the exact Peierls premises for (3.4). -/
theorem fine_mesh_label_properties {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ)
    (z : Space d) (R : ℝ) :
    ∃ Rstar N : ℕ, ∀ ξ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
      let Good : (m : ℕ) → m ≤ n → Zd d → Set Ω := fun m hmn =>
        meshGood ξ (F (natCutoffs m n hmn)) (rscale m)
          (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R)
      let pbad : ℝ≥0∞ := (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q))
      (∀ (m : ℕ) (hmn : m ≤ n), (∀ v, MeasurableSet (Good m hmn v)) ∧
        (∀ v, P (Good m hmn v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Good m hmn v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Good m hmn v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) ∧
      (∀ (m : ℕ) (hmn : m < n),
        let Nice := meshNice (Good m hmn.le) (Good (m + 1) hmn)
        (∀ v, MeasurableSet (Nice v)) ∧ (∀ v, P (Nice v)ᶜ ≤ pbad) ∧
        ProductBound P (fun v => (Nice v)ᶜ) (Rstar : ℤ) ∧
        ∀ ω, {v | ω ∉ Nice v} ⊆
          (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))) := by
  let Rg := 2 + R_K + Rρ
  let Rn := max Rg (3 + Rg / 2)
  let Rstar : ℕ := ⌈2 * Rn⌉₊ + 2
  let N₀ : ℕ := ⌈‖z‖ + R⌉₊ + 1
  let N : ℕ := 2 * N₀ + 6
  have hstar : 2 * Rn ≤ ((Rstar : ℤ) : ℝ) := by
    have h := Nat.le_ceil (2 * Rn)
    dsimp only [Rstar]
    push_cast
    linarith
  have hstarg : 2 * Rg ≤ ((Rstar : ℤ) : ℝ) :=
    (by linarith [le_max_left Rg (3 + Rg / 2)] : 2 * Rg ≤ 2 * Rn).trans hstar
  have hN₀ : ‖z‖ + R ≤ (N₀ : ℝ) := by
    have h := Nat.le_ceil (‖z‖ + R)
    dsimp only [N₀]
    push_cast
    linarith
  have hN : ‖z‖ + R ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ (N₀ : ℝ))]
  refine ⟨Rstar, N, ?_⟩
  intro ξ q hq0 hq1 n
  dsimp only
  constructor
  · intro m hmn
    have hlocal := meshGood_noise_local P W hloc hmn ξ
      (pointQuantile P (fun k => X k) ξ q (n - m)) (cbox z R)
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · intro v
      have hg := meshGood_failure hd P h210 hsym hX ξ q hq0 hq1 hmn (cbox z R) v
      apply hg.trans
      calc 2 * (d : ℝ≥0∞) * (1 - ENNReal.ofReal q) =
          1 * (2 * d * (1 - ENNReal.ofReal q)) := by simp
        _ ≤ (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) := by
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0∞) ≤ (13 : ℝ≥0∞) ^ d))
            (by positivity)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstarg
        (fun v => (hlocal v).compl)
    · exact meshGood_bad_dyadic_boxF ξ _ m _ (Subset.refl _) hN
  · intro m hmn
    have hlocal := meshNice_noise_local P W hloc hmn ξ
      (pointQuantile P (fun k => X k) ξ q (n - m))
      (pointQuantile P (fun k => X k) ξ q (n - (m + 1))) (cbox z R)
    refine ⟨(fun v => (hlocal v).1), ?_, ?_, ?_⟩
    · exact meshNice_failure_quantile hd P h210 hsym hX ξ q hq0 hq1 hmn (cbox z R)
    · exact productBound_of_noise_local hW _ (rscale_pos m) hstar
        (fun v => (hlocal v).compl)
    · exact meshNice_bad_dyadic_boxF ξ _ _ m _ _ (Subset.refl _) hN₀

/-- Full setwise finite dependence: the sigma fields generated by any two
separated collections of labels are independent, including infinite collections. -/
theorem indep_label_sigma_of_noise_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (Label : Zd d → Set Ω) {s R : ℝ} (hs : 0 < s) {r : ℤ}
    (hR : 2 * R ≤ (r : ℝ))
    (hlocal : ∀ v, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt s v) (R * s)) s] (Label v))
    (A B : Set (Zd d)) (hsep : ∀ v ∈ A, ∀ w ∈ B, ¬ WithinInf r v w) :
    Indep (MeasurableSpace.generateFrom (Label '' A))
      (MeasurableSpace.generateFrom (Label '' B)) P := by
  let SA := ⋃ v ∈ A, cbox (latPt s v) (R * s)
  let SB := ⋃ v ∈ B, cbox (latPt s v) (R * s)
  have hdis : Disjoint SA SB := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (noise_footprints_disjoint hs hR (hsep v hv w hw)) hx hy
  have hi := HigherDimLQGMetric.iIndep_wnsSigma hW
    (S := fun i : Bool => if i then SB else SA) (by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hij rfl).elim) s
  have hind : Indep (HigherDimLQGMetric.wnsSigma P W SA s)
      (HigherDimLQGMetric.wnsSigma P W SB s) P := hi.indep (i := false) (j := true) (by decide)
  apply indep_of_indep_of_le hind
  · apply MeasurableSpace.generateFrom_le
    rintro E ⟨v, hv, rfl⟩
    apply noiseSigma_mono P W _ le_rfl _ (hlocal v)
    exact subset_iUnion₂_of_subset v hv Subset.rfl
  · apply MeasurableSpace.generateFrom_le
    rintro E ⟨v, hv, rfl⟩
    apply noiseSigma_mono P W _ le_rfl _ (hlocal v)
    exact subset_iUnion₂_of_subset v hv Subset.rfl

#print axioms meshGood_failure
#print axioms meshNice_failure_quantile
#print axioms meshGood_bad_finite
#print axioms meshNice_bad_dyadic_boxF
#print axioms dyadic_inspection_card_bound
#print axioms meshGood_noise_local
#print axioms meshNice_noise_local
#print axioms productBound_of_noise_local
#print axioms fine_mesh_label_properties
#print axioms indep_label_sigma_of_noise_local

end PositiveQMetric
