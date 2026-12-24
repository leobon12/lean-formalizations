import AlmostSureLFPP.SolStep
import AlmostSureLFPP.SolTail
import AlmostSureLFPP.SkelB3

/-!
# Step B4a (solid sets), part 4: from good levels to good shells with bounded units

* `shl_of_half`: the package on `A_1(0)` in the units of a level gives a good shell and a lower bound for the crossing cost.
* `level`: a good level `j ≤ n` at `z` gives good shells for `D` and `T`, with units `≤ ΛX` and `≤ ΛXB·Σ s_j`, if the balls at `(z,2^{-j})` are at distance `≤ X`.
* `exists_mesh`, `exists_good`: the mesh point near `q`, and a good level there if at most half of the levels are bad.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sol
variable {d : ℕ}

theorem affE_zero (r : PosReal) (z : Space d) : affE r z 0 = z := by rw [affE_apply, smul_zero, add_zero]

theorem image_cbox (r : PosReal) (z w : Space d) (t : ℝ) : affE r z '' cbox w t = cbox (z + (r : ℝ) • w) (r * t) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE r z).surjective y
  rw [(affE r z).injective.mem_set_image, ← affE_apply, Skel.affE_mem_cbox]

theorem image_lsph (r : PosReal) (z : Space d) (t : ℝ) : affE r z '' lsph 0 t = lsph z (r * t) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE r z).surjective y
  have h := affE_mem_lsph (ϱ := r) (z := z) (w := 0) (x := x) (t := t)
  rw [affE_zero] at h
  rw [(affE r z).injective.mem_set_image, h]

theorem inv_mul_ofReal (c : PosReal) (X : ℝ≥0∞) : ENNReal.ofReal c * (ENNReal.ofReal (c⁻¹ : PosReal) * X) = X := by
  have h : ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ : PosReal) = 1 := by
    rw [← ENNReal.ofReal_mul c.2.le, ← ENNReal.ofReal_one]
    exact congrArg _ (mul_inv_cancel₀ c.2.ne')
  rw [← mul_assoc, h, one_mul]

theorem shl_of_half {F : ExtMetric (Space d)} {c r : PosReal} {z : Space d} {Λ : ℝ} (h : Half (affMet c⁻¹ r z F) Λ) :
    Shl F z r c Λ ∧ ENNReal.ofReal (c * Λ⁻¹) ≤ intSetDist F (shl z r) (lsph z r) (lsph z (2 * r)) := by
  have hc := c.2.le
  refine ⟨⟨fun w hw w' hw' => ?_, ?_⟩, ?_⟩
  · have h1 := mul_le_mul_right (h.solid w hw w' hw') (ENNReal.ofReal c)
    rwa [intSetDist_aff, inv_mul_ofReal, image_buf, image_cbox, image_cbox, affE_zero, mul_one, mul_one_div, ← ENNReal.ofReal_mul hc, mul_comm (c : ℝ) Λ] at h1
  · have h1 := contact_aff.1 h.contact
    rwa [affE_zero, mul_one] at h1
  · have h1 := mul_le_mul_right h.cross_lower (ENNReal.ofReal c)
    rwa [intSetDist_aff, inv_mul_ofReal, image_shl, image_lsph, image_lsph, affE_zero, mul_one, mul_comm (r : ℝ) 2, ← ENNReal.ofReal_mul hc] at h1

/-- `2^{n|ψq|}`, a bound for `r^{-ψq}` at the levels `≤ n` -/
def ubd (ψ q : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (n * |ψ * q|)

theorem one_le_ubd (ψ q : ℝ) (n : ℕ) : 1 ≤ ubd ψ q n := Real.one_le_rpow one_le_two (by positivity)

theorem rad_rpow_le {ψ q : ℝ} {j n : ℕ} (h : j ≤ n) : 1 ≤ ubd ψ q n * (rad j : ℝ) ^ (ψ * q) := by
  have h1 : (rad j : ℝ) ^ (ψ * q) = (2 : ℝ) ^ (-(j : ℝ) * (ψ * q)) := by
    change ((2 : ℝ) ^ (-(j : ℝ))) ^ (ψ * q) = _
    rw [← Real.rpow_mul two_pos.le]
  rw [h1, ubd, ← Real.rpow_add two_pos]
  refine Real.one_le_rpow one_le_two ?_
  have h2 : (j : ℝ) * (ψ * q) ≤ n * |ψ * q| := by
    have h3 : (j : ℝ) ≤ n := by exact_mod_cast h
    calc (j : ℝ) * (ψ * q) ≤ j * |ψ * q| := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  linarith

theorem sT_pos {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (j : ℕ) : 0 < sT a v j := mul_pos (rad j).2 (div_pos (ha _) (ha _))

/-- **A good level gives good shells with bounded units.** -/
theorem level (hd : 1 ≤ d) {D : Distribution d → LSCMetric (Space d)} {g : Distribution d} {T : ExtMetric (Space d)} (hl : (D g).toExtMetric.IsLength) (hc : EucCont (D g).toExtMetric)
    {ψ q v Λ X : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hΛ : 1 ≤ Λ) (hX : 0 < X) {z : Space d} {j m₀ n : ℕ} (hj : j ∈ Finset.Icc m₀ n)
    (h : (Tst.pkg Λ).At ψ q a v (D g).toExtMetric T z j) (hb : bd D z (rad j) g ≤ ENNReal.ofReal X) :
    (∃ s ≤ Λ * X, Shl (D g).toExtMetric z (rad j) s Λ) ∧ ∃ s ≤ Λ * X * ubd ψ q n * ∑ j ∈ Finset.Icc m₀ n, sT a v j, Shl T z (rad j) s Λ := by
  obtain ⟨c, h⟩ := h
  have hΛ0 : 0 < Λ := by linarith
  have h : PkgEv (affMet (uD ψ q j c)⁻¹ (rad j) z (D g).toExtMetric) (affMet (uT ψ a v j c)⁻¹ (rad j) z T) Λ (gap (v - j)) := h
  obtain ⟨h1, h2⟩ := shl_of_half h.half_D
  obtain ⟨h3, -⟩ := shl_of_half h.half_T
  have h4 : (uD ψ q j c : ℝ) ≤ Λ * X := by
    have h5 := (ENNReal.ofReal_le_ofReal_iff hX.le).1 (h2.trans ((cross_le hd hl hc z (rad j).2).trans hb))
    rwa [← div_eq_mul_inv, div_le_iff₀ hΛ0, mul_comm X] at h5
  refine ⟨⟨_, h4, h1⟩, _, ?_, h3⟩
  have he := Real.exp_pos (ψ * c)
  have hs := sT_pos ha v j
  have h6 : Real.exp (ψ * c) ≤ Λ * X * ubd ψ q n := by
    have h7 := rad_rpow_le (ψ := ψ) (q := q) (Finset.mem_Icc.1 hj).2
    have h8 : (rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * c) ≤ Λ * X := h4
    have h9 : 0 < ubd ψ q n := by linarith [one_le_ubd ψ q n]
    calc Real.exp (ψ * c) ≤ ubd ψ q n * (rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * c) := le_mul_of_one_le_left he.le h7
      _ = ubd ψ q n * ((rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * c)) := mul_assoc _ _ _
      _ ≤ ubd ψ q n * (Λ * X) := by gcongr
      _ = _ := mul_comm _ _
  have h10 : (uT ψ a v j c : ℝ) = Real.exp (ψ * c) * sT a v j := by
    rw [uT, coe_toPos (mul_pos (div_pos (ha _) (ha _)) (mul_pos (rad j).2 he)), sT]; ring
  rw [h10]
  have h11 : sT a v j ≤ ∑ j ∈ Finset.Icc m₀ n, sT a v j := Finset.single_le_sum (f := fun j => sT a v j) (fun i _ => (sT_pos ha v i).le) hj
  exact mul_le_mul h6 h11 hs.le (he.le.trans h6)

theorem rad_anti {j m : ℕ} (h : j ≤ m) : (rad m : ℝ) ≤ rad j :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (by have : (j : ℝ) ≤ m := by exact_mod_cast h
                                                  linarith)

theorem rad_le_one (j : ℕ) : (rad j : ℝ) ≤ 1 := by simpa [rad] using rad_anti (Nat.zero_le j)

theorem exists_mesh {R R' : ℝ} (hR : R' + 1 ≤ R) {q : Space d} (hq : q ∈ cbox 0 R') (m : ℕ) : ∃ z ∈ mesh d m ∩ cbox 0 R, ∀ j ≤ m, q ∈ cbox z (rad j / 20) := by
  set h : ℝ := (2 : ℝ) ^ (-(m : ℝ)) / 100 with hh
  have hr : (0 : ℝ) < rad m := (rad m).2
  have hh' : h = rad m / 100 := rfl
  have h0 : 0 < h := by rw [hh']; positivity
  have key : ∀ i, |q i - round (q i / h) * h| ≤ h / 2 := fun i => by
    have h1 := abs_sub_round (q i / h)
    have h2 : q i - round (q i / h) * h = (q i / h - round (q i / h)) * h := by rw [sub_mul, div_mul_cancel₀ _ h0.ne']
    rw [h2, abs_mul, abs_of_pos h0]; nlinarith
  refine ⟨WithLp.toLp 2 fun i => round (q i / h) * h, ⟨⟨fun i => round (q i / h), fun i => rfl⟩, fun i => ?_⟩, fun j hj i => (key i).trans ?_⟩
  · have h1 := abs_le.1 (key i); have h2 := abs_le.1 (hq i)
    have h3 := rad_le_one m
    simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have := rad_anti hj
    linarith

/-- the levels of one group -/
def grp (k : ℕ) : Finset ℕ := Finset.Icc k (2 * k)

theorem card_grp (k : ℕ) : (grp k).card = k + 1 := by rw [grp, Nat.card_Icc]; omega

/-- **A group of levels gives good shells** near every point, for both metrics. -/
theorem many_of_good (hd : 1 ≤ d) {D : Distribution d → LSCMetric (Space d)} {g : Distribution d} {T : ExtMetric (Space d)} (hl : (D g).toExtMetric.IsLength) (hc : EucCont (D g).toExtMetric)
    {ψ q v Λ X R R' : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hΛ : 1 ≤ Λ) (hX : 0 < X) (hR : R' + 1 ≤ R) {k m₀ n : ℕ} (hk : m₀ ≤ k) (hkn : 2 * k ≤ n)
    (hG : ¬ ∃ z ∈ mesh d (2 * k) ∩ cbox 0 R, 1 / 2 * ((grp k).card : ℝ) < ({j | j ∈ grp k ∧ ¬ (Tst.pkg Λ).At ψ q a v (D g).toExtMetric T z j}.ncard : ℝ))
    (hb : ∀ z ∈ mesh d (2 * k) ∩ cbox 0 R, ∀ j ≤ 2 * k, bd D z (rad j) g ≤ ENNReal.ofReal X) :
    Many (D g).toExtMetric Λ R' (rad (2 * k)) (rad k) (Λ * X) ∧ Many T Λ R' (rad (2 * k)) (rad k) (Λ * X * ubd ψ q n * ∑ j ∈ Finset.Icc m₀ n, sT a v j) := by
  have key : ∀ y ∈ cbox (0 : Space d) R', ∃ z ∈ mesh d (2 * k) ∩ cbox 0 R, ∃ j ∈ grp k, y ∈ cbox z (rad j / 20) ∧ (Tst.pkg Λ).At ψ q a v (D g).toExtMetric T z j := fun y hy => by
    obtain ⟨z, hz, h1⟩ := exists_mesh hR hy (2 * k)
    by_contra! hcon
    refine hG ⟨z, hz, ?_⟩
    have h2 : {j | j ∈ grp k ∧ ¬ (Tst.pkg Λ).At ψ q a v (D g).toExtMetric T z j} = (grp k : Set ℕ) :=
      Set.ext fun j => ⟨fun h => h.1, fun h => ⟨h, hcon z hz j h (h1 j (Finset.mem_Icc.1 h).2)⟩⟩
    rw [h2, ncard_coe_finset, card_grp]
    push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hin : ∀ j ∈ grp k, j ∈ Finset.Icc m₀ n := fun j hj => by
    have := Finset.mem_Icc.1 hj
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  constructor <;> intro y hy <;> obtain ⟨z, hz, j, hj, h1, h2⟩ := key y hy <;> have hj' := Finset.mem_Icc.1 hj <;>
    obtain ⟨⟨s, hs, h3⟩, ⟨s', hs', h3'⟩⟩ := level hd hl hc ha hΛ hX (hin j hj) h2 (hb z hz j hj'.2)
  · exact ⟨z, rad j, s, h1, rad_anti hj'.2, rad_anti hj'.1, hs, h3⟩
  · exact ⟨z, rad j, s', h1, rad_anti hj'.2, rad_anti hj'.1, hs', h3'⟩

end AlmostSureLFPP.Sol
