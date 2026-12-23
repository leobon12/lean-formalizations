import NonposCharge.Proofs.S16EscFld
import NonposCharge.Proofs.S16Roo
import NonposCharge.Proofs.S02LipMargins
import NonposCharge.Proofs.S08Clo

/-!
# Lemma 16.24 (`lem:escmoment`): costs between consecutive cubes

The Cauchy-Schwarz and Jensen inequalities of the text are replaced by `ab ≤ l⁻¹ a² + l b²`, `l = 2^{-c₂k}`, under the integrals.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S16Esc

/-- `ab ≤ l⁻¹ a² + l b²`. -/
theorem mul_le_weighted (a b : ℝ≥0∞) {l : ℝ} (hl : 0 < l) : a * b ≤ ENNReal.ofReal l⁻¹ * a ^ 2 + ENNReal.ofReal l * b ^ 2 := by
  have e : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hl).le, inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  rcases le_total a (ENNReal.ofReal l * b) with h | h
  · refine (mul_le_mul' h le_rfl).trans (le_trans (le_of_eq ?_) le_add_self)
    rw [sq, mul_assoc]
  · have h1 : b ≤ ENNReal.ofReal l⁻¹ * a := by
      calc b = ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l * b) := by rw [← mul_assoc, e, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl h
    refine (mul_le_mul' le_rfl h1).trans (le_trans (le_of_eq ?_) le_self_add)
    rw [sq, mul_left_comm]

/-- The numbers of Step 3. -/
theorem numbers {ξ q r C₁ C₀ ρ : ℝ} (hξ : 0 < ξ) (hr : 0 < r) (hr2 : r ≤ -q / (4 * ξ)) (hC₁ : 0 < C₁) (k : ℕ) (hρ : 0 ≤ ρ)
    (h : ρ ≤ C₁ * (2 : ℝ) ^ (-((1 - ξ * q) - -(ξ * q) / 4) * (k : ℝ))) :
    ((2 : ℝ) ^ k * ρ) ^ (2 * r) * Real.exp ((k * Real.log 2 + C₀) * (2 * r * ξ) ^ 2 / 2) ≤
      C₁ ^ (2 * r) * Real.exp (C₀ * (2 * r * ξ) ^ 2 / 2) * ((2 : ℝ) ^ (-(r * ξ * -q / 2 * (k : ℝ)))) ^ 2 := by
  have hL := Real.log_pos one_lt_two
  set L := Real.log 2 with hLdef
  have h2 : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (L * x) := fun x => Real.rpow_def_of_pos two_pos x
  have h1 : (2 : ℝ) ^ k * ρ ≤ C₁ * Real.exp (L * (3 / 4 * (ξ * q) * k)) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, h2, h2, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have h3 : ((2 : ℝ) ^ k * ρ) ^ (2 * r) ≤ C₁ ^ (2 * r) * Real.exp (L * (3 / 4 * (ξ * q) * k) * (2 * r)) := by
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC₁.le (Real.exp_pos _).le, ← Real.exp_mul]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [h2, ← Real.exp_nat_mul, mul_assoc (C₁ ^ (2 * r)) (Real.exp _) (Real.exp _), mul_assoc (C₁ ^ (2 * r)) (Real.exp _) (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h4 : r * ξ ^ 2 ≤ -(ξ * q) / 4 := by
    have := mul_le_mul_of_nonneg_right hr2 (sq_nonneg ξ)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h5 : 2 * r * (r * ξ ^ 2) * (k * L) ≤ 2 * r * (-(ξ * q) / 4) * (k * L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
  push_cast
  linarith

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The tilted grid measure is the image of the one for the scaled field. -/
theorem tilted_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (b : ℝ) (j n k : ℕ) {ω : Ω} {g : C(Space d, ℝ)} {c : ℝ}
    (h : ∀ x : Space d, S.ht n ω ((2 : ℝ) ^ k • x) = g x + c) :
    ((gridNu (j + k) n).tilted fun u => -b * S.ht n ω u) = ((gridNu j (n + k)).tilted fun u => -b * g u).map (dil d k) := by
  rw [gridNu_eq_map, tilted_map_equiv]
  congr 1
  rw [← tilted_add_const _ (fun u => -b * g u) (-b * c)]
  congr 1
  funext u
  rw [dil_apply, h]; ring

/-- One outcome. -/
theorem outcome_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ω : Ω} {g : C(Space d, ℝ)} {c a' : ℝ} (ha' : 0 < a')
    (h : ∀ x : Space d, S.ht n ω ((2 : ℝ) ^ k • x) = g x + c) {r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
    ∫⁻ x, ∫⁻ y, intDist (S.dTilde ξ n ω) (interior (escF k)) x y ^ r ∂((gridNu (k + 1) n).tilted fun u => -b * S.ht n ω u)
        ∂((gridNu k n).tilted fun u => -b * S.ht n ω u) ≤
      ENNReal.ofReal (l⁻¹ * sig ξ k c (S.a ξ n) a' ^ (2 * r)) +
        ENNReal.ofReal l * ∫⁻ x, ∫⁻ y, (ENNReal.ofReal a'⁻¹ * weightedDistanceIn ξ g (omg d) x y) ^ (2 * r)
          ∂((gridNu 1 (n + k)).tilted fun u => -b * g u) ∂((gridNu 0 (n + k)).tilted fun u => -b * g u) := by
  have ha := S.a_pos hξ (n : ℝ≥0)
  have hσ : 0 < sig ξ k c (S.a ξ n) a' := by unfold sig; positivity
  have hp : ∀ j, IsProbabilityMeasure ((gridNu (d := d) j (n + k)).tilted fun u => -b * g u) := fun j => by
    have hs := isSpread_gridNu (d := d) j (n := n + k) (by omega)
    have := hs.isProbabilityMeasure
    obtain ⟨F, hF⟩ := hs.finite_support
    exact isProbabilityMeasure_tilted (integrable_exp_finsupp hF b g)
  have := hp 0
  have := hp 1
  have e0 := tilted_grid S b 0 n k h
  have e1 := tilted_grid S b 1 n k h
  rw [zero_add] at e0
  rw [add_comm 1 k] at e1
  rw [e0, e1, lintegral_map_equiv]
  simp only [lintegral_map_equiv]
  set σ := sig ξ k c (S.a ξ n) a' with hσdef
  have hpt : ∀ x y : Space d, intDist (S.dTilde ξ n ω) (interior (escF k)) (dil d k x) (dil d k y) ^ r ≤
      ENNReal.ofReal (l⁻¹ * σ ^ (2 * r)) + ENNReal.ofReal l * (ENNReal.ofReal a'⁻¹ * weightedDistanceIn ξ g (omg d) x y) ^ (2 * r) := fun x y => by
    refine (ENNReal.rpow_le_rpow (dist_scaled_le S hξ n k ha' h x y) hr.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    refine (mul_le_weighted _ _ hl).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast, ENNReal.ofReal_mul (inv_pos.2 hl).le, ENNReal.ofReal_rpow_of_pos hσ]
    push_cast
    rw [mul_comm r 2]
  refine (lintegral_mono fun x => lintegral_mono fun y => hpt x y).trans (le_of_eq ?_)
  simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end S16Esc

open S16Esc in
/-- **Lemma 16.24** (`lem:escmoment`), costs between consecutive cubes. -/
theorem escape_moment {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n k : ℕ), 2 ≤ n →
      ∫⁻ ω, ∫⁻ x, ∫⁻ y, intDist (S.dTilde ξ n ω) (interior (escF k)) x y ^ r
        ∂((gridNu (k + 1) n).tilted fun u => -betaPar d ξ * S.ht n ω u) ∂((gridNu k n).tilted fun u => -betaPar d ξ * S.ht n ω u) ∂P ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-(c₂ * k))) := by
  -- the constants
  obtain ⟨-, -, ⟨hβ, hβ2⟩, -, -, hqβ, -⟩ := parameter_margins hd K hξ hq.le
  have hqβ' : -charge K ξ < betaPar d ξ := by
    have : 0 < charge K ξ + betaPar d ξ := (mul_pos_iff_of_pos_left hξ).1 (by linarith)
    linarith
  have hβ3 : betaPar d ξ ^ 2 < 2 * ((Finset.univ : Finset (Fin d)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Real.lt_sqrt hβ.le).1 hβ2
  have hK₁ : (escQ 0 : Set (Space d)) ⊆ (geoE d).core := by rw [escQ_zero]; exact subset_union_left
  have hK₂ : (escQ 1 : Set (Space d)) ⊆ (geoE d).core := by rw [escQ_one]; exact subset_union_right.trans subset_union_right
  obtain ⟨r₀, hr₀, C₃, hC₃, havg⟩ := tilted_average_distance hd hξ hq.le (geoE d) (K₁ := escQ 0) (K₂ := escQ 1)
    (by rw [escQ_zero]; exact isCompact_cbox _ _) (by rw [escQ_one]; exact isCompact_cbox _ _) hK₁ hK₂ disjoint_escQ
    (I₁ := Finset.univ) (I₂ := Finset.univ) Finset.univ_nonempty rfl hβ.le hqβ' hβ3 (A := 4 ^ d) (one_le_pow₀ (by norm_num))
  obtain ⟨C₁, hC₁, hrat⟩ := Clo.exists_ratio hd K hξ hq.le (δ := -(ξ * charge K ξ) / 4) (by linarith [mul_neg_of_pos_of_neg hξ hq])
  obtain ⟨C₀, hC₀, hgau⟩ := exp_sphere_moment (d := d) (K := K) hd
  set q := charge K ξ with hqdef
  set r := min (r₀ / 2) (-q / (4 * ξ)) with hrdef
  have hr : 0 < r := lt_min (half_pos hr₀.1) (div_pos (by linarith) (by linarith))
  have hr1 : r ≤ r₀ / 2 := min_le_left _ _
  have hr2 : r ≤ -q / (4 * ξ) := min_le_right _ _
  set C₂ := C₁ ^ (2 * r) * Real.exp (C₀ * (2 * r * ξ) ^ 2 / 2) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨r, ⟨hr, by linarith [hr₀.2]⟩, r * ξ * -q / 2, C₂ + C₃, by have := mul_pos (mul_pos hr hξ) (neg_pos.2 hq); linarith, by linarith,
    fun {Ω _ P} S n k hn => ?_⟩
  -- the scaled setup
  obtain ⟨S', hS'⟩ := Setup.exists_setup (noise_scaling hd S (-(k : ℝ)) 0 (LinearIsometryEquiv.refl ℝ (Space d))).1 K
  have hsc := (pinned_scaling hd S (-(k : ℝ)) 0 S' hS').2 (n : ℝ≥0) ((n + k : ℕ) : ℝ≥0) (by push_cast; ring)
  simp only [neg_neg, Real.rpow_natCast, zero_add] at hsc
  set l : ℝ := (2 : ℝ) ^ (-(r * ξ * -q / 2 * (k : ℝ))) with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos two_pos _
  have ha' := S'.a_pos hξ ((n + k : ℕ) : ℝ≥0)
  have ha := S.a_pos hξ (n : ℝ≥0)
  have hmX : Measurable fun ω => sphereAvg (S.h ω) ((2 : ℝ) ^ k) 0 := (measurable_sphereAvg_left _ 0).comp (S.isNormalizedLGF_h hd).1.measurable
  set A : ℝ := (2 : ℝ) ^ k * (S'.a ξ ((n + k : ℕ) : ℝ≥0) / S.a ξ n) with hA
  have hA0 : 0 < A := by positivity
  have hsig : ∀ c : ℝ, l⁻¹ * sig ξ k c (S.a ξ n) (S'.a ξ ((n + k : ℕ) : ℝ≥0)) ^ (2 * r) = l⁻¹ * A ^ (2 * r) * Real.exp (2 * r * ξ * c) := fun c => by
    rw [sig, ← hA, Real.mul_rpow hA0.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
    congr 2; ring
  refine (lintegral_mono_ae (hsc.mono fun ω hω => outcome_le S hξ (betaPar d ξ) hn k ha' hω hr hl0)).trans ?_
  simp only [hsig]
  rw [lintegral_add_left ((hmX.const_mul _).exp.const_mul _).ennreal_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · simp only [ENNReal.ofReal_mul (show 0 ≤ l⁻¹ * A ^ (2 * r) by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hgau S k (2 * r * ξ))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hrat S (n : ℝ≥0) (k : ℝ≥0)).2
    rw [← Nat.cast_add, S.a_eq S' ξ ((n + k : ℕ) : ℝ≥0)] at h1
    have h2 := numbers (ρ := S'.a ξ ((n + k : ℕ) : ℝ≥0) / S.a ξ n) (C₀ := C₀) hξ hr hr2 hC₁ k (by positivity) (by simpa only [chi, NNReal.coe_natCast] using h1)
    rw [← hA, ← hC₂, ← hl] at h2
    calc _ = l⁻¹ * (A ^ (2 * r) * Real.exp ((k * Real.log 2 + C₀) * (2 * r * ξ) ^ 2 / 2)) := mul_assoc _ _ _
      _ ≤ l⁻¹ * (C₂ * l ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hl0).le
      _ = _ := by field_simp
  · rw [mul_comm C₃, ENNReal.ofReal_mul hl0.le]
    exact mul_le_mul' le_rfl (havg (2 * r) ⟨by linarith, by linarith⟩ S' ((n + k : ℕ) : ℝ≥0) (gridNu 0 (n + k)) (gridNu 1 (n + k))
      (isSpread_gridNu 0 (by omega)) (isSpread_gridNu 1 (by omega)) (gridNu_compl 0 _) (gridNu_compl 1 _))

end NonposCharge.Proofs
