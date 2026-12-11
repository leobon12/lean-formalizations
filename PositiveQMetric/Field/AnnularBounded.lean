import HigherDimLQGMetric.ShellDec.Zero

/-!
# Annular restrictions and the prescribed-exponent Gaussian block bound

Restriction modulo constants uses the library's actual test-pairing sigma field.
A shifted annular template is contained in a slightly larger concentric annulus;
this permits direct reuse of the proved covariance-decay theorem, uniformly in
all the shifts, without repeating its Sobolev argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric

/-- Sigma field of the restriction to `U`, modulo additive constants. -/
abbrev restrictionSigma {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (h : Ω → DistRd d) (U : Set (Rd d)) : MeasurableSpace Ω :=
  fieldSigma0 h U

/-- Restricting the set of test functions restricts the generated sigma field. -/
theorem restrictionSigma_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (h : Ω → DistRd d) {U V : Set (Rd d)} (hUV : U ⊆ V) :
    restrictionSigma h U ≤ restrictionSigma h V := by
  have hsrc : Measurable[restrictionSigma h V]
      (fun ω (ψ : {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ V}) =>
        h ω ψ.1.1) := Measurable.of_comap_le le_rfl
  apply Measurable.comap_le
  refine (@measurable_pi_iff _ _ _ (restrictionSigma h V) _ _).2 fun φ => ?_
  exact (measurable_pi_apply
    (⟨φ.1, φ.2.trans hUV⟩ : {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ V})).comp hsrc

/-- A small relative displacement is absorbed into fixed concentric buffers. -/
theorem shifted_annulus_subset {d : ℕ} {a b r : ℝ} (hr : 0 < r)
    {x z : Rd d} (hz : ‖z - x‖ ≤ a / 2 * r) :
    ann z (a * r) (b * r) ⊆
      ann x (min (a / 2) (1 / 2) * r) (max (2 * b) 2 * r) := by
  intro y hy
  change a * r < ‖y - z‖ ∧ ‖y - z‖ < b * r at hy
  change min (a / 2) (1 / 2) * r < ‖y - x‖ ∧
    ‖y - x‖ < max (2 * b) 2 * r
  have htri := norm_sub_le (y - x) (z - x)
  have hsmall : a / 2 * r < ‖y - x‖ := by
    have heq : y - x - (z - x) = y - z := by abel
    rw [heq] at htri
    linarith
  have htri' := norm_sub_le (y - z) (x - z)
  have hlarge : ‖y - x‖ < 2 * b * r := by
    have heq : y - z - (x - z) = y - x := by abel
    rw [heq, norm_sub_rev x z] at htri'
    have hab : a < b := by
      have hnonneg := norm_nonneg (z - x)
      nlinarith [norm_nonneg (y - z)]
    nlinarith
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le) hsmall,
    lt_of_lt_of_le hlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)⟩

/-- The explicit shell covariance bound yields any prescribed exponent `p > 1`.
The constants are selected before the field law, radii and number of blocks. -/
theorem annular_bounded_exponent {d : ℕ} (hd : 1 ≤ d)
    {a b p : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (hp : 1 < p) :
    ∃ L : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      ∀ (n : ℕ) (F : Fin n → Ω → ℝ),
      (∀ i : Fin n, Measurable[restrictionSigma h (ann x (a * r i) (b * r i))] (F i)) →
      (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
  obtain ⟨C, ε, hC, hε, hbound⟩ :=
    shellUniformCoordinateBound hd ha (ha1.trans hb1)
  have hden : 0 < 2 * C + p - 1 := by linarith
  have hp0 : 0 < p - 1 := by linarith
  have hδ : 0 < min ε ((p - 1) / (2 * C + p - 1)) := lt_min hε (div_pos hp0 hden)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let q : ℝ := (1 / 2 : ℝ) ^ L
  have hq : 0 < q := by positivity
  have hqε : q ≤ ε := (hL.trans_le (min_le_left _ _)).le
  have hqfrac : q < (p - 1) / (2 * C + p - 1) := hL.trans_le (min_le_right _ _)
  have hq1 : q < 1 := by
    have hfrac : (p - 1) / (2 * C + p - 1) < 1 := (div_lt_one hden).2 (by linarith)
    exact hqfrac.trans hfrac
  let C' : ℝ := (p - 1) * (1 - q) / (2 * q)
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hCC' : C ≤ C' := by
    have hh := (lt_div_iff₀ hden).1 hqfrac
    apply (le_div_iff₀ (by positivity : 0 < 2 * q)).2
    nlinarith
  have hexp : (2 * (1 : ℕ) - 1 : ℝ) + 2 * C' * q ^ (1 : ℕ) / (1 - q) = p := by
    dsimp [C']
    have hqne : q ≠ 0 := hq.ne'
    have h1ne : 1 - q ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨L, ?_⟩
  intro Ω _ P _ h hh x r hpos hstep n F hFm hF01
  let h' : Ω → DistRd d := fun ω => affineComp 1 x (h ω)
  have hh' : IsWholeSpaceLGF h' P := hh.affineComp one_pos x
  let Y : Fin n → ℕ → Ω → ℝ := fun i k ω =>
    h' ω (shellCountableTest hd ha ha1 hb1 (hpos i) 0 (Nat.unpair k)).1.1
  let X : Fin n → ℕ → Lp ℝ 2 P := fun i k =>
    lgfPairLp hh' (shellCountableTest hd ha ha1 hb1 (hpos i) 0 (Nat.unpair k)).1
  have hYm : ∀ i k, Measurable (Y i k) := fun i k =>
    (measurable_distOn_apply _).comp hh'.measurable
  have hXY : ∀ i k, (X i k : Ω → ℝ) =ᵐ[P] Y i k := by
    intro i k
    exact ((hh'.gaussian.hasGaussianLaw_eval
      (shellCountableTest hd ha ha1 hb1 (hpos i) 0 (Nat.unpair k)).1).memLp_two).coeFn_toLp
  have hX : ∀ (i : Fin n) k, X i k ∈ annularBlock hh' a b (r i) := fun i k =>
    lgfPairLp_mem_annularBlock hh' _
      (shellCountableTest hd ha ha1 hb1 (hpos i) 0 (Nat.unpair k)).2
  have hFm' : ∀ i, Measurable[MeasurableSpace.comap
      (fun ω (k : ℕ) => Y i k ω) MeasurableSpace.pi] (F i) := by
    intro i
    change Measurable[MeasurableSpace.comap
      (fun ω (k : ℕ) => h' ω
        (shellCountableTest hd ha ha1 hb1 (hpos i) 0 (Nat.unpair k)).1.1)
      MeasurableSpace.pi] (F i)
    rw [← fieldSigma0_ann_eq_comap_shellNat hd h' ha ha1 hb1 (hpos i) 0,
      fieldSigma0_ann_translate h x]
    exact hFm i
  have hbound' := fun q hq hq1 k hk hqk r hpos hstep n m X hX horth w =>
    (hbound hh' q hq hq1 k hk hqk r hpos hstep n m X hX horth w).trans
      (show ((2 * k - 1 : ℝ) + 2 * C * q ^ k / (1 - q)) *
        ∑ i : Fin n, ∑ k : Fin (m i), (w i k) ^ 2 ≤
        ((2 * k - 1 : ℝ) + 2 * C' * q ^ k / (1 - q)) *
        ∑ i : Fin n, ∑ k : Fin (m i), (w i k) ^ 2 from by
          gcongr)
  have hb := shellCountableHolder hh' hC' hbound' hq hq1 (by omega : 1 ≤ (1 : ℕ))
    (by simpa using hqε) r hpos hstep n Y hYm X hXY hX F hFm'
    (fun i ω => (hF01 i ω).1) (fun i ω => (hF01 i ω).2)
  simpa only [hexp] using hb

/-- Lemma 2.3 for bounded functions on arbitrary fixed annular templates, including
centers displaced by a sufficiently small multiple of their own radius. -/
theorem annular_bounded_shifted {d : ℕ} (hd : 1 ≤ d)
    {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (z : ℕ → Rd d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      (∀ i, ‖z i - x‖ ≤ κ * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (F : Fin n → Ω → ℝ),
      (∀ i, U i ⊆ ann (z i) (a * r i) (b * r i)) →
      (∀ i, Measurable[restrictionSigma h (U i)] (F i)) →
      (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
  have hA : 0 < min (a / 2) (1 / 2 : ℝ) := by positivity
  have hA1 : min (a / 2) (1 / 2 : ℝ) < 1 :=
    (min_le_right _ _).trans_lt (by norm_num)
  have hB1 : 1 < max (2 * b) (2 : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
  obtain ⟨L, hL⟩ := annular_bounded_exponent hd hA hA1 hB1 hp
  refine ⟨a / 2, by positivity, L, ?_⟩
  intro Ω _ P _ h hh x z r hpos hstep hz n U F hU hFm hF01
  apply hL P h hh x r hpos hstep n F _ hF01
  intro i
  exact (hFm i).mono (restrictionSigma_mono h
    ((hU i).trans (shifted_annulus_subset (hpos i) (hz i)))) le_rfl

end PositiveQMetric
