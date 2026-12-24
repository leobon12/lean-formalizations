import StrongConfluence.MshMain
import StrongConfluence.UsaCount

/-!
# Usable sites, part 2: finitely many edge tests at every site

A test `τ = (i, a, j, e)` at the site `z` of level `k` is the edge which starts at the site `2^i z + a` of level `k + i` and goes to the site with offset `e` of level `k + i + j`; its cost is `tcost … τ`. It fails if its cost is `> M`.

* `tcost_region`: its noise is in `{t < 2^{-k}}`, near the cube `site k z + B̄_{C 2^{-k}}`; `C` depends on `τ`, and on `R` only for the failures `M < cost < ∞`.
* `productBound_region`: events of the noise near such cubes have finite range `⌈2C + 2c⌉` in lattice units.
* **`tests_tail`**: for every finite set `T` of tests and every rate `κ`: for `R ≥ R₀` and `M ≥ M₀(R)`, at every level `k`, a `∗`-connected set of at least `m` sites which fail a test of `T` contains a given site with probability at most `e^{-κm}`.
  Order of the choices: `κ`; then the probability needed for the first kind (its range does not depend on `R`); then `R`; then the range of the second kind; then `M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox latPt latPt_apply)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Usa

variable {d : ℕ}

/-- the site `2^i z + a` -/
def ch (i : ℕ) (z a : Zd d) : Zd d := fun l => 2 ^ i * z l + a l

theorem off_ch (i : ℕ) (z a : Zd d) : off i z (ch i z a) = a := funext fun l => by simp [off, ch]

/-- a kind of test: `(i, a, j, e)` -/
abbrev Tst (d : ℕ) := ℕ × Zd d × ℕ × Zd d

theorem region_shift (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (k i : ℕ) (z a : Zd d) :
    region c (cbox (site (k + i) (ch i z a)) (s * 2⁻¹ ^ (k + i))) (2⁻¹ ^ (k + i)) ⊆ region c (cbox (site k z) ((‖site i a‖ + s) * 2⁻¹ ^ k)) (2⁻¹ ^ k) := by
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have h1 : (2⁻¹ : ℝ) ^ (k + i) ≤ 2⁻¹ ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k i)
  refine region_mono le_rfl (fun x hx l => ?_) h1
  have h2 := hx l
  have h3 : |site i a l| ≤ ‖site i a‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ l
  have h4 : x l - site k z l = (x l - site (k + i) (ch i z a) l) + 2⁻¹ ^ k * site i a l := by
    rw [site_add k i z, off_ch]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_rad]; ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hr]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr.le, mul_le_mul_of_nonneg_left h1 hs]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **the cost of the test `τ` at the site `z` of level `k`** -/
def tcost (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (τ : Tst d) (ω : Ω) : ℝ≥0∞ :=
  ecost ξ q ρ D S R (k + τ.1) (ch τ.1 z τ.2.1) τ.2.2.1 (ch τ.2.2.1 (ch τ.1 z τ.2.1) τ.2.2.2) ω

omit [NeZero d] in
theorem rng_nonneg (j : ℕ) (e : Zd d) : 0 ≤ rng j e := by unfold rng; positivity

/-- the first kind of failure: range without `R` -/
theorem tcost_finite_region (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R : ℝ) (k : ℕ) (z : Zd d) (τ : Tst d) {C : ℝ} (hC : ‖site τ.1 τ.2.1‖ + rng τ.2.2.1 τ.2.2.2 ≤ C) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W (region c (cbox (site k z) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k))] B ∧ ∀ᵐ ω ∂P, tcost ξ q ρ D S R k z τ ω = ∞ ↔ ω ∈ B := by
  obtain ⟨B, h1, h2⟩ := ecost_finite_local hd hD hc S R (k + τ.1) (ch τ.1 z τ.2.1) τ.2.2.1 (ch τ.2.2.1 (ch τ.1 z τ.2.1) τ.2.2.2)
  rw [off_ch] at h1
  have hm := NonposCharge.Proofs.Sys.noise_mono (P := P) (W := S.W) ((region_shift c (rng_nonneg τ.2.2.1 τ.2.2.2) k τ.1 z τ.2.1).trans
    (region_mono le_rfl (cbox_mono _ (mul_le_mul_of_nonneg_right hC (by positivity))) le_rfl))
  exact ⟨Bᶜ, (hm _ h1).compl, h2.mono fun ω h => by rw [mem_compl_iff, ← h, lt_top_iff_ne_top, not_not]; rfl⟩

/-- the second kind of failure -/
theorem tcost_large_region (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (R M : ℝ) (k : ℕ) (z : Zd d) (τ : Tst d) {C : ℝ} (hC : ‖site τ.1 τ.2.1‖ + max R (rng τ.2.2.1 τ.2.2.2) ≤ C) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W (region c (cbox (site k z) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k))] B ∧ ∀ᵐ ω ∂P, (ENNReal.ofReal M < tcost ξ q ρ D S R k z τ ω ∧ tcost ξ q ρ D S R k z τ ω < ∞) ↔ ω ∈ B := by
  obtain ⟨G, h1, h2⟩ := ecost_local hd hD hc S R (k + τ.1) (ch τ.1 z τ.2.1) τ.2.2.1 (ch τ.2.2.1 (ch τ.1 z τ.2.1) τ.2.2.2)
  rw [off_ch] at h1
  have hm := NonposCharge.Proofs.Sys.noise_mono (P := P) (W := S.W) ((region_shift c (le_max_of_le_right (rng_nonneg τ.2.2.1 τ.2.2.2)) k τ.1 z τ.2.1).trans
    (region_mono le_rfl (cbox_mono _ (mul_le_mul_of_nonneg_right hC (by positivity))) le_rfl))
  exact ⟨G ⁻¹' Ioo (ENNReal.ofReal M) ∞, hm _ (h1 measurableSet_Ioo), h2.mono fun ω h => by rw [tcost, h]; rfl⟩

/-- **Finite range in lattice units.** -/
theorem productBound_region {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) (k : ℕ) (C : ℝ) {B : Zd d → Set Ω} (hB : ∀ z, MeasurableSet[noiseBlockSigma P S.W (region c (cbox (site k z) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k))] (B z)) :
    ProductBound P B (⌈2 * C + 2 * c⌉₊ : ℕ) := fun A hA => by
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hdis : Pairwise fun i j : A => Disjoint (region c (cbox (site k (i : Zd d)) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k)) (region c (cbox (site k (j : Zd d)) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k)) := fun i j hij => by
    have h1 : ¬ ∀ l, |(i : Zd d) l - (j : Zd d) l| ≤ ((⌈2 * C + 2 * c⌉₊ : ℕ) : ℤ) := hA i i.2 j j.2 fun h => hij (Subtype.ext h)
    push Not at h1
    obtain ⟨l, hl⟩ := h1
    have hl' : (⌈2 * C + 2 * c⌉₊ : ℝ) < |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| := by exact_mod_cast hl
    have hl2 : 2 * C + 2 * c < |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| := (Nat.le_ceil _).trans_lt hl'
    refine disjoint_region (zero_lt_one.trans_le hc.1) fun x hx x' hx' => ?_
    have h2 := hx l; have h3 := hx' l
    have h4 : |(x - x') l| ≤ ‖x - x'‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ l
    have h5 : (2⁻¹ : ℝ) ^ k * |((i : Zd d) l : ℝ) - ((j : Zd d) l : ℝ)| = |site k (i : Zd d) l - site k (j : Zd d) l| := by
      change _ = |2⁻¹ ^ k * _ - 2⁻¹ ^ k * _|; rw [← mul_sub, abs_mul, abs_of_pos hr]
    have h6 := mul_lt_mul_of_pos_left hl2 hr
    rw [h5] at h6
    have h7 := abs_sub_le (site k (i : Zd d) l) (x l) (site k (j : Zd d) l)
    have h8 := abs_sub_le (x l) (x' l) (site k (j : Zd d) l)
    rw [abs_sub_comm (site k (i : Zd d) l) (x l)] at h7
    have h9 : (x - x') l = x l - x' l := rfl
    rw [h9] at h4
    linarith
  have hi := (iIndep_noise S (fun i : A => region c (cbox (site k (i : Zd d)) (C * 2⁻¹ ^ k)) (2⁻¹ ^ k)) hdis).meas_iInter (s := fun i : A => B i) fun i => hB i
  rw [show (⋂ x ∈ A, B x) = ⋂ i : A, B i from by ext; simp, hi]
  exact (Finset.prod_coe_sort A fun x => P (B x)).le

/-- the sites of level `k` which fail one of the tests of `T` -/
def failing (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M : ℝ) (T : Finset (Tst d)) (k : ℕ) (ω : Ω) : Set (Zd d) := {z | ∃ τ ∈ T, ENNReal.ofReal M < tcost ξ q ρ D S R k z τ ω}

/-- one kind of failure, all tests of `T` together -/
theorem exists_kind (S : Setup K P) (V : Zd d → Set (ℝ × Space d)) (T : Finset (Tst d)) {ε : ℝ≥0∞} {p : Zd d → Tst d → Ω → Prop} (h : ∀ z, ∀ τ ∈ T, ∃ B, MeasurableSet[noiseBlockSigma P S.W (V z)] B ∧ ∀ᵐ ω ∂P, p z τ ω ↔ ω ∈ B)
    (hp : ∀ z, ∀ τ ∈ T, P {ω | p z τ ω} ≤ ε) :
    ∃ B : Zd d → Set Ω, (∀ z, MeasurableSet[noiseBlockSigma P S.W (V z)] (B z)) ∧ (∀ᵐ ω ∂P, ∀ z, (∃ τ ∈ T, p z τ ω) ↔ ω ∈ B z) ∧ ∀ z, P (B z) ≤ T.card * ε := by
  choose! B h1 h2 using h
  have h3 : ∀ᵐ ω ∂P, ∀ z, ∀ τ ∈ T, p z τ ω ↔ ω ∈ B z τ := ae_all_iff.2 fun z => (Finset.eventually_all T).2 (h2 z)
  refine ⟨fun z => ⋃ τ ∈ T, B z τ, fun z => Finset.measurableSet_biUnion T (h1 z), h3.mono fun ω h z => ?_, fun z => ?_⟩
  · simp only [mem_iUnion, exists_prop]
    exact exists_congr fun τ => and_congr_right fun hτ => h z τ hτ
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun τ hτ => ?_).trans_eq (nsmul_eq_mul _ _))
    exact (measure_congr ((h2 z τ hτ).mono fun ω h => propext h)).symm.trans_le (hp z τ hτ)

variable (K) in
/-- **The tail for finitely many tests.** -/
theorem tests_tail (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (T : Finset (Tst d)) (κ : ℝ) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k m : ℕ) (x : Zd d),
    P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ failing ξ q ρ D S R M T k ω} ≤ ENNReal.ofReal (Real.exp (-κ * m)) := by
  classical
  obtain ⟨c, hc⟩ := exists_kernelRadius K
  -- the target probability
  let φ : ℝ≥0∞ := min 1 (ENNReal.ofReal (Real.exp (-κ)) / (2 * 9 ^ d))
  have h9 : (2 * 9 ^ d : ℝ≥0∞) ≠ 0 := by positivity
  have h9' : (2 * 9 ^ d : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))
  have hφ1 : φ ≤ 1 := min_le_left _ _
  have hφ0 : 0 < φ := lt_min one_pos (ENNReal.div_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h9')
  have hφ2 : 2 * 9 ^ d * φ ≤ ENNReal.ofReal (Real.exp (-κ)) := (mul_le_mul_right (min_le_right _ _) _).trans (ENNReal.mul_div_cancel h9 h9').le
  have hε : ∀ r : ℕ, 0 < (φ ^ 2) ^ ((r + 1) ^ d) / (T.card + 1) := fun r => ENNReal.div_pos (ENNReal.pow_pos (ENNReal.pow_pos hφ0 _) _).ne' (by finiteness)
  have hε' : ∀ r : ℕ, (T.card : ℝ≥0∞) * ((φ ^ 2) ^ ((r + 1) ^ d) / (T.card + 1)) ≤ (φ ^ 2) ^ ((r + 1) ^ d) := fun r =>
    (mul_le_mul_left le_self_add _).trans (ENNReal.mul_div_le)
  let T' : Finset (ℕ × Zd d) := T.image fun τ => τ.2.2
  -- the first kind: its range, then R
  obtain ⟨C₁, hC₁⟩ := (T.image fun τ => ‖site τ.1 τ.2.1‖ + rng τ.2.2.1 τ.2.2.2).exists_le
  replace hC₁ : ∀ τ ∈ T, ‖site τ.1 τ.2.1‖ + rng τ.2.2.1 τ.2.2.2 ≤ C₁ := fun τ hτ => hC₁ _ (Finset.mem_image.2 ⟨τ, hτ, rfl⟩)
  obtain ⟨R₀, hR₀⟩ := (ecost_tail (ρ := ρ) K hD T' (hε ⌈2 * C₁ + 2 * c⌉₊)).1
  refine ⟨R₀, fun R hR => ?_⟩
  -- the second kind: its range, then M
  obtain ⟨C₂, hC₂⟩ := (T.image fun τ => ‖site τ.1 τ.2.1‖ + max R (rng τ.2.2.1 τ.2.2.2)).exists_le
  replace hC₂ : ∀ τ ∈ T, ‖site τ.1 τ.2.1‖ + max R (rng τ.2.2.1 τ.2.2.2) ≤ C₂ := fun τ hτ => hC₂ _ (Finset.mem_image.2 ⟨τ, hτ, rfl⟩)
  obtain ⟨M₀, hM₀⟩ := (ecost_tail (ρ := ρ) K hD T' (hε ⌈2 * C₂ + 2 * c⌉₊)).2 R
  refine ⟨M₀, fun M hM Ω _ P S k m x => ?_⟩
  have := isProb S
  have hmem : ∀ z : Zd d, ∀ τ ∈ T, (τ.2.2.1, off τ.2.2.1 (ch τ.1 z τ.2.1) (ch τ.2.2.1 (ch τ.1 z τ.2.1) τ.2.2.2)) ∈ T' := fun z τ hτ => by
    rw [off_ch]; exact Finset.mem_image_of_mem _ hτ
  obtain ⟨B₁, h1, h2, h3⟩ := exists_kind S (fun z => region c (cbox (site k z) (C₁ * 2⁻¹ ^ k)) (2⁻¹ ^ k)) T (p := fun z τ ω => tcost ξ q ρ D S R k z τ ω = ∞)
    (fun z τ hτ => tcost_finite_region hd hD hc S R k z τ (hC₁ τ hτ)) fun z τ hτ => hR₀ R hR S _ _ _ _ (hmem z τ hτ)
  obtain ⟨B₂, h4, h5, h6⟩ := exists_kind S (fun z => region c (cbox (site k z) (C₂ * 2⁻¹ ^ k)) (2⁻¹ ^ k)) T (p := fun z τ ω => ENNReal.ofReal M < tcost ξ q ρ D S R k z τ ω ∧ tcost ξ q ρ D S R k z τ ω < ∞)
    (fun z τ hτ => tcost_large_region hd hD hc S R M k z τ (hC₂ τ hτ)) fun z τ hτ => hM₀ M hM S _ _ _ _ (hmem z τ hτ)
  have hmain := measure_conn_le hφ1 (fun z => (h3 z).trans (hε' _)) (fun z => (h6 z).trans (hε' _)) (productBound_region hc S k C₁ h1) (productBound_region hc S k C₂ h4) x m
  calc _ ≤ P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ ∀ y ∈ C, ω ∈ B₁ y ∪ B₂ y} := measure_mono_ae (by
        filter_upwards [h2, h5] with ω h7 h8
        rintro ⟨C, hx, hC, hm, hF⟩
        refine ⟨C, hx, hC, hm, fun y hy => ?_⟩
        obtain ⟨τ, hτ, h⟩ := hF hy
        rcases eq_top_or_lt_top (tcost ξ q ρ D S R k y τ ω) with h' | h'
        · exact Or.inl ((h7 y).1 ⟨τ, hτ, h'⟩)
        · exact Or.inr ((h8 y).1 ⟨τ, hτ, h, h'⟩))
    _ ≤ (2 * 9 ^ d * φ) ^ m := hmain
    _ ≤ ENNReal.ofReal (Real.exp (-κ)) ^ m := pow_le_pow_left' hφ2 m
    _ = ENNReal.ofReal (Real.exp (-κ * m)) := by rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]

end StrongConfluence.Usa
