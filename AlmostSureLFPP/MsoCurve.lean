import AlmostSureLFPP.MsoWorld

/-!
# Step B5, part 8: from the shells to the curves, in one world

`long_of`: one expensive shell of a level in `[k+2,2k]` at every mesh point makes all curves of diameter `≥ 2^{-k}` expensive. `site_T`: at a good level `cost_T ≥ Λ⁻² κ_v(j) cost_D`, `κ_v(j) = s_T/s_D`.
`l_world`: two exceptional sets of at most a third of the levels leave a level which is good for both; this gives the bound for the curves of `D` and of `T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

/-- a mesh point close to a point of `Q_R` (as `Cmp.exists_mesh`) -/
theorem exists_mesh (m : ℕ) {R : ℝ} {x : Space d} (hx : x ∈ cbox 0 R) : ∃ z ∈ mesh d m ∩ cbox 0 (R + 1), x ∈ cbox z (rad m) := by
  have h0 : (0 : ℝ) < rad m := (rad m).2
  have h1 : (rad m : ℝ) ≤ 1 := Low.rad_le_one m
  have hh : (0 : ℝ) < rad m / 100 := by linarith
  have key : ∀ i, |(round (x i / (rad m / 100)) : ℝ) * (rad m / 100) - x i| ≤ rad m := fun i => by
    have h2 := abs_sub_round (x i / (rad m / 100))
    have h3 : (round (x i / (rad m / 100)) : ℝ) * (rad m / 100) - x i = -((x i / (rad m / 100) - round (x i / (rad m / 100))) * (rad m / 100)) := by field_simp; ring
    rw [h3, abs_neg, abs_mul, abs_of_pos hh]
    nlinarith
  refine ⟨WithLp.toLp 2 fun i => (round (x i / (rad m / 100)) : ℝ) * (rad m / 100), ⟨⟨fun i => round (x i / (rad m / 100)), fun i => rfl⟩, fun i => ?_⟩, fun i => by rw [abs_sub_comm]; exact key i⟩
  have h2 := hx i
  have h3 := key i
  simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast h))

/-- one expensive shell of a level in `[k+2,2k]` at every mesh point: all long curves are expensive -/
theorem long_of {F : ExtMetric (Space d)} (hE : EucCont F) {R s : ℝ} {k : ℕ} (h : ∀ z ∈ mesh d (2 * k) ∩ cbox 0 (R + 1), ∃ j ∈ Finset.Icc (k + 2) (2 * k), ENNReal.ofReal s ≤ cr F z (rad j)) : LongGE F R (rad k) s := by
  intro Q a b hQ hW
  have ha : a ∈ Icc a b := left_mem_Icc.2 hQ.curve.1
  obtain ⟨z, hz, hx⟩ := exists_mesh (2 * k) (hQ.mapsTo ha)
  obtain ⟨j, hj, hs⟩ := h z hz
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have h3 : 4 * (rad j : ℝ) ≤ rad k := by
    have h4 := rad_anti h1
    have h5 : (rad (k + 2) : ℝ) = rad k / 4 := by rw [rad_eq, rad_eq, pow_add]; ring
    rw [h5] at h4
    linarith
  exact hs.trans (cr_le_len (rad j).2 hQ.curve (hE Q a b hQ.curve hQ.finite) ⟨a, ha, fun i => (hx i).trans (rad_anti h2)⟩ (Low.leaves h3 hW z))

theorem LongGE_mono {F : ExtMetric (Space d)} {R l s s' : ℝ} (h : LongGE F R l s) (hs : s' ≤ s) : LongGE F R l s' := fun Q a b h1 h2 => (ENNReal.ofReal_le_ofReal hs).trans (h Q a b h1 h2)

/-- **The cost of `T` from the cost of `D`** at a good level -/
theorem site_T {ψ q v Λ s u : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hΛ : 0 < Λ) {D T : ExtMetric (Space d)} (h1 : D.IsLength) (h2 : EucCont D) (h3 : T.IsLength) (h4 : EucCont T) {z : Space d} {j m : ℕ} (hj : j ≤ m)
    (h : (Tst.pkg Λ).At ψ q a v D T z j) (hD : ENNReal.ofReal s ≤ cr D z (rad j)) (hu0 : 0 ≤ u) (hu : u ≤ sT a v j) : ENNReal.ofReal (Λ⁻¹ * Λ⁻¹ * u * (2 : ℝ) ^ (-(|ψ * q| * m)) * s) ≤ cr T z (rad j) := by
  obtain ⟨c, -, k2, k3, -⟩ := cr_level h1 h2 h3 h4 h
  have hp : (0 : ℝ) < 2 ^ (-(ψ * q * j)) := by positivity
  have k4 : s ≤ Λ * (uD ψ q j c : ℝ) := (ENNReal.ofReal_le_ofReal_iff (mul_pos hΛ (uD ψ q j c).2).le).1 (hD.trans k2)
  rw [uD_val] at k4
  refine (ENNReal.ofReal_le_ofReal ?_).trans k3
  rw [uT_val ha]
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have n1 : (2 : ℝ) ^ (-(|ψ * q| * m)) * 2 ^ (-(ψ * q * j)) ≤ 1 := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
    have e1 : -(ψ * q) * (j : ℝ) ≤ |ψ * q| * j := mul_le_mul_of_nonneg_right (neg_le_abs _) j.cast_nonneg
    have e2 : |ψ * q| * (j : ℝ) ≤ |ψ * q| * m := mul_le_mul_of_nonneg_left hjm (abs_nonneg _)
    linarith
  have hx : (0 : ℝ) < Real.exp (ψ * c) := Real.exp_pos _
  calc Λ⁻¹ * Λ⁻¹ * u * (2 : ℝ) ^ (-(|ψ * q| * m)) * s ≤ Λ⁻¹ * Λ⁻¹ * u * (2 : ℝ) ^ (-(|ψ * q| * m)) * (Λ * (2 ^ (-(ψ * q * j)) * Real.exp (ψ * c))) := by gcongr
    _ = Λ⁻¹ * (u * Real.exp (ψ * c)) * ((2 : ℝ) ^ (-(|ψ * q| * m)) * 2 ^ (-(ψ * q * j))) := by field_simp
    _ ≤ Λ⁻¹ * (u * Real.exp (ψ * c)) * 1 := mul_le_mul_of_nonneg_left n1 (by positivity)
    _ ≤ Λ⁻¹ * (sT a v j * Real.exp (ψ * c)) := by rw [mul_one]; gcongr

/-- the exponent `A₀` -/
theorem numbers_l {Λ' A₁ A₂ A₀ w : ℝ} (hΛ1 : 1 ≤ Λ') (hA₁ : 1 ≤ A₁) (hw : 0 ≤ w) (hA₀' : (2 : ℝ) ^ (-A₀) ≤ Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ * (2 : ℝ) ^ (-(2 * A₁ + 2 * w + 2 * A₂))) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (-(A₀ * k)) ≤ (2 : ℝ) ^ (-(A₂ * ((2 * k : ℕ) : ℝ))) ∧
      (2 : ℝ) ^ (-(A₀ * k)) ≤ Λ'⁻¹ * Λ'⁻¹ * (A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * ((2 * k : ℕ) : ℝ)))) * (2 : ℝ) ^ (-(w * ((2 * k : ℕ) : ℝ))) * (2 : ℝ) ^ (-(A₂ * ((2 * k : ℕ) : ℝ))) := by
  have hΛ'0 : 0 < Λ' := by linarith
  have hA₁0 : 0 < A₁ := by linarith
  have hK0 : 0 < Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ := by positivity
  have i1 : Λ'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
  have i2 : A₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA₁
  have hK1 : Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ ≤ 1 := by
    have i3 : Λ'⁻¹ * Λ'⁻¹ ≤ 1 := (mul_le_of_le_one_left (inv_pos.2 hΛ'0).le i1).trans i1
    exact (mul_le_of_le_one_left (inv_pos.2 hA₁0).le i3).trans i2
  let A₃ : ℝ := 2 * A₁ + 2 * w + 2 * A₂
  have hAk : (2 : ℝ) ^ (-(A₀ * k)) ≤ Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ * (2 : ℝ) ^ (-(A₃ * k)) := by
    have n1 : (2 : ℝ) ^ (-(A₀ * k)) = ((2 : ℝ) ^ (-A₀)) ^ k := by rw [← neg_mul]; exact Real.rpow_mul_natCast two_pos.le _ _
    have n2 : (2 : ℝ) ^ (-(A₃ * k)) = ((2 : ℝ) ^ (-A₃)) ^ k := by rw [← neg_mul]; exact Real.rpow_mul_natCast two_pos.le _ _
    rw [n1, n2]
    refine (pow_le_pow_left₀ (by positivity) hA₀' k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hK0.le hK1 (by omega)) (by positivity)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  constructor
  · refine hAk.trans ((mul_le_of_le_one_left (by positivity) hK1).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)))
    have : 0 ≤ (2 * A₁ + 2 * w) * (k : ℝ) := by positivity
    simp only [A₃]; push_cast; linarith
  · refine hAk.trans (le_of_eq ?_)
    have e1 : (2 : ℝ) ^ (-(A₃ * k)) = 2 ^ (-(A₁ * ((2 * k : ℕ) : ℝ))) * 2 ^ (-(w * ((2 * k : ℕ) : ℝ))) * 2 ^ (-(A₂ * ((2 * k : ℕ) : ℝ))) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; simp only [A₃]; push_cast; ring
    rw [e1]; ring

/-- a level which is good for both exceptional sets -/
theorem both {J : Finset ℕ} (hJ : (0 : ℝ) < J.card) {p r : ℕ → Prop} (h1 : ({j | j ∈ J ∧ ¬ p j}.ncard : ℝ) ≤ 1 / 3 * J.card) (h2 : ∀ S ∈ J.powerset, 1 / 3 * (J.card : ℝ) < S.card → ¬ ∀ j ∈ S, ¬ r j) : ∃ j ∈ J, p j ∧ r j := by
  classical
  let S : Finset ℕ := J.filter fun j => ¬ r j
  have k4 : (S.card : ℝ) ≤ 1 / 3 * J.card := not_lt.1 fun h => h2 S (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h fun j hj => (Finset.mem_filter.1 hj).2
  have k5 : (S.card : ℝ) + (J \ S).card = J.card := by
    have h' : (J \ S).card + S.card = J.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [add_comm]; exact_mod_cast h'
  obtain ⟨j, hj, hp⟩ := exists_level_of (S := J \ S) (p := p) Finset.sdiff_subset (h1.trans_lt (by linarith))
  obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
  exact ⟨j, hj1, hp, not_not.1 fun h => hj2 (Finset.mem_filter.2 ⟨hj1, h⟩)⟩

/-- **The curves, in one world** -/
theorem l_world [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ)
    {Λ' A₁ A₂ A₀ C₁ C₂ : ℝ} (hΛ1 : 1 ≤ Λ') (hA₁ : 1 ≤ A₁) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hA₀' : (2 : ℝ) ^ (-A₀) ≤ Λ'⁻¹ * Λ'⁻¹ * A₁⁻¹ * (2 : ℝ) ^ (-(2 * A₁ + 2 * |ψ * q| + 2 * A₂)))
    {k : ℕ} (hk2 : 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) {J : Finset ℕ} (hJe : J = Finset.Icc (k + 2) (2 * k)) (hJ0 : (0 : ℝ) < J.card) (hU : ∀ j ∈ J, A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * j)) ≤ sT a v j)
    (P1 : P {ω | ∃ z ∈ mesh d (2 * k) ∩ cbox 0 (R + 1), 1 / 3 * (J.card : ℝ) < ({j | j ∈ J ∧ ¬ (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C₁ * (R + 1) ^ d * (2 : ℝ) ^ (-(1 * ((2 * k : ℕ) : ℝ)))))
    (P2 : normLGFLaw d (Bad D (2 * k) J (R + 1) ((2 : ℝ) ^ (-(A₂ * ((2 * k : ℕ) : ℝ))))) ≤ ENNReal.ofReal (C₂ * (R + 1) ^ d * ((2 : ℝ) ^ (2 * k))⁻¹)) :
    P {ω | ¬ (LongGE (W.M D ω) R (rad k) ((2 : ℝ) ^ (-(A₀ * k))) ∧ LongGE (W.T o ψ a v ω) R (rad k) ((2 : ℝ) ^ (-(A₀ * k))))} ≤ ENNReal.ofReal ((C₁ + C₂) * 2 ^ d * R ^ d * ((2 : ℝ) ^ k)⁻¹) := by
  have hΛ'0 : 0 < Λ' := by linarith
  have hA₁0 : 0 < A₁ := by linarith
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hJ : ∀ j ∈ J, j ≤ 2 * k := fun j hj => by rw [hJe] at hj; exact (Finset.mem_Icc.1 hj).2
  obtain ⟨hsD, hsT⟩ := numbers_l hΛ1 hA₁ (abs_nonneg (ψ * q)) hA₀' (by omega : 1 ≤ k)
  rw [← law_h (P := P) hd W (measurableSet_bad hD (2 * k) J hR1 _)] at P2
  set s₀ : ℝ := (2 : ℝ) ^ (-(A₂ * ((2 * k : ℕ) : ℝ))) with hs₀
  let u : ℝ := A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * ((2 * k : ℕ) : ℝ)))
  have hu0 : 0 < u := by positivity
  -- outside the exceptional sets
  have hall : ∀ᵐ ω ∂P, ¬ (LongGE (W.M D ω) R (rad k) ((2 : ℝ) ^ (-(A₀ * k))) ∧ LongGE (W.T o ψ a v ω) R (rad k) ((2 : ℝ) ^ (-(A₀ * k)))) →
      ω ∈ {ω | ∃ z ∈ mesh d (2 * k) ∩ cbox 0 (R + 1), 1 / 3 * (J.card : ℝ) < ({j | j ∈ J ∧ ¬ (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ∪ {ω | W.h ω ∈ Bad D (2 * k) J (R + 1) s₀} := by
    filter_upwards [ST.ae_isLength hD P W.h W.isNormalizedLGF, Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF] with ω g2 g3
    contrapose!
    intro hω
    rw [mem_union, not_or] at hω
    obtain ⟨k1, k2⟩ := hω
    have key : ∀ z ∈ mesh d (2 * k) ∩ cbox 0 (R + 1), ∃ j ∈ J, (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j ∧ ENNReal.ofReal s₀ ≤ cr (W.M D ω) z (rad j) := fun z hz =>
      both hJ0 (p := fun j => (Tst.pkg Λ').At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j) (r := fun j => ENNReal.ofReal s₀ ≤ cr (W.M D ω) z (rad j)) (not_lt.1 fun h => k1 ⟨z, hz, h⟩) fun S hS h h' => k2 ⟨z, hz, S, hS, h, h'⟩
    have hED : EucCont (W.M D ω) := eucCont_of g3
    have hET : EucCont (W.T o ψ a v ω) := eucCont_T ψ _
    refine ⟨LongGE_mono (long_of hED fun z hz => ?_) hsD, LongGE_mono (long_of hET fun z hz => ?_) hsT⟩
    · obtain ⟨j, hj, -, h⟩ := key z hz
      exact ⟨j, hJe ▸ hj, h⟩
    · obtain ⟨j, hj, hAt, h⟩ := key z hz
      refine ⟨j, hJe ▸ hj, site_T ha hΛ'0 g2 hED (NonposCharge.pathMet_isLength ψ _) hET (hJ j hj) hAt h hu0.le ?_⟩
      refine le_trans ?_ (hU j hj)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by linarith)))) (by positivity)
      exact_mod_cast hJ j hj
  refine (measure_mono_ae hall).trans ((measure_union_le _ _).trans ((add_le_add P1 P2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (2 : ℝ) ^ (-(1 * ((2 * k : ℕ) : ℝ))) = ((2 : ℝ) ^ (2 * k))⁻¹ := by rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have e2 : ((2 : ℝ) ^ (2 * k))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ hpk (pow_le_pow_right₀ one_le_two (by omega))
  have e3 : (R + 1) ^ d ≤ 2 ^ d * R ^ d := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) d
  rw [e1]
  calc C₁ * (R + 1) ^ d * ((2 : ℝ) ^ (2 * k))⁻¹ + C₂ * (R + 1) ^ d * ((2 : ℝ) ^ (2 * k))⁻¹ = (C₁ + C₂) * (R + 1) ^ d * ((2 : ℝ) ^ (2 * k))⁻¹ := by ring
    _ ≤ (C₁ + C₂) * (2 ^ d * R ^ d) * ((2 : ℝ) ^ k)⁻¹ := by gcongr
    _ = (C₁ + C₂) * 2 ^ d * R ^ d * ((2 : ℝ) ^ k)⁻¹ := by ring

end AlmostSureLFPP.Mso
