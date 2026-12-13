import LFPPSmallDisorder.Hess.Tensor

/-!
# H7a, part 1 — the deterministic ascent step (`HESS:lemA1`, `HESS:lemA3`)

Packet P-LS-H7a (ruling LS18; LS-HESS §6, blueprint `blueprint/LS-HESS.md` L482–L569). Everything here is pathwise, on
the good tensor event `Γ = goodTensorEvent m M K` (H3b), for the polynomial energy
`F(u) = polyEnergy m M K c a h J u = Σ_j H_j(u_j) − (a/2h) Σ_j |u_{j+1} − u_j|²`.

* Configurations `u : Fin M → Rd m`, `|u|² = sqn u = Σ_j |u_j|²`; `prj v y = y − (⟨v,y⟩/|v|²) v` (projection onto `v^⊥`).
* `bil … t J u a b = Σ_j D²H_j(u_j)[a_j, b_j] − t Σ_j ⟨a_{j+1} − a_j, b_{j+1} − b_j⟩` is the Hessian of `F` at `u`
  (`t = a/h`), `lin … t J u w` its gradient. `abs_bil_le`: `|bil u a b| ≤ Λ_Q |a||b|`, `Λ_Q = Λ₂ + 4t`
  (`HESS:lemA1#opnorm-bound`); `abs_bil_sub_le`: `|bil u' a a − bil u a a| ≤ (Λ₃/√m) D |a|²` when every
  `|u'_j − u_j| ≤ D` (H3b's Hessian Lipschitz bound; the elastic part cancels).
* `energy_taylor` (`HESS:lemA3#taylor`): `|F(u+w) − F(u) − lin u w − ½ bil u w w| ≤ Σ_j (Λ₃/(6√m)) |w_j|³`;
  `climb`: a step `±w` with `w_j ⊥ u_j`, `|w_j|² = Δm` gains `½ bil u w w − (MΛ₃/6) Δ^{3/2} m`.
* `ascent_step` (**Lemma A1 transfer + Lemma A3**): from a balanced direction `x` at a nearby point `û` of the same
  sphere (the net point; `x_j ⊥ û_j`, `|M|x_j|² − |x|²| ≤ β₁|x|²`, `bil û x x ≥ λ|x|²`, `|u'_j − û_j| ≤ η|u'_j|`), the
  per-site normalized projections `w_j = √(Δm) P_{u'_j} x_j / |P_{u'_j} x_j|` give a step at `u'` gaining
  `½(λ − 2(β₁ + η² + 2η)Λ_Q − Λ₃η√q) ΔmM − (MΛ₃/6) Δ^{3/2} m`. This replaces the band/functional-calculus transfer of
  the blueprint's Lemma A1 by H7's route note (one balanced vector, moved by `Π_{u'}`; bilinear bounds only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open HigherDimLFPP (Rd)

namespace LFPPSmallDisorder

namespace H7a

variable {m M : ℕ}

/-! ### Configurations and projections -/

/-- `|w|² = Σ_j |w_j|²` on `(ℝ^m)^M`. -/
def sqn (w : Fin M → Rd m) : ℝ := ∑ j, ‖w j‖ ^ 2

theorem sqn_nonneg (w : Fin M → Rd m) : 0 ≤ sqn w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqn_smul (s : ℝ) (w : Fin M → Rd m) : sqn (s • w) = s ^ 2 * sqn w := by
  simp only [sqn, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

/-- Cauchy–Schwarz: `Σ_j |a_j||b_j| ≤ |a||b|`. -/
theorem sum_norm_mul_norm_le (a b : Fin M → Rd m) :
    ∑ j, ‖a j‖ * ‖b j‖ ≤ Real.sqrt (sqn a) * Real.sqrt (sqn b) :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `Σ_j |a_{j+1} − a_j|² ≤ 4|a|²`. -/
theorem sum_norm_rot_sub_sq_le (a : Fin M → Rd m) :
    ∑ j, ‖a (finRotate M j) - a j‖ ^ 2 ≤ 4 * sqn a := by
  have h2 : ∑ j, ‖a (finRotate M j)‖ ^ 2 = sqn a :=
    Equiv.sum_comp (finRotate M) (fun j => ‖a j‖ ^ 2)
  have : ∀ j, ‖a (finRotate M j) - a j‖ ^ 2 ≤ 2 * ‖a (finRotate M j)‖ ^ 2 + 2 * ‖a j‖ ^ 2 := fun j => by
    have := norm_sub_le (a (finRotate M j)) (a j)
    nlinarith [norm_nonneg (a (finRotate M j) - a j), norm_nonneg (a (finRotate M j)), norm_nonneg (a j),
      sq_nonneg (‖a (finRotate M j)‖ - ‖a j‖)]
  calc _ ≤ ∑ j, (2 * ‖a (finRotate M j)‖ ^ 2 + 2 * ‖a j‖ ^ 2) := Finset.sum_le_sum fun j _ => this j
    _ = 4 * sqn a := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2]; unfold sqn; ring

/-- `‖x‖ ≤ √r` from `‖x‖² ≤ r`. -/
theorem norm_le_sqrt_of_sq_le {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ} (h : ‖x‖ ^ 2 ≤ r) :
    ‖x‖ ≤ Real.sqrt r := by
  simpa [abs_of_nonneg (norm_nonneg x)] using Real.abs_le_sqrt h

/-- `P_v y = y − (⟨v,y⟩/|v|²) v`, the orthogonal projection of `y` onto `v^⊥` (`P_0 = id`). -/
def prj (v y : Rd m) : Rd m := y - (inner ℝ v y / ‖v‖ ^ 2) • v

theorem inner_prj (v y : Rd m) : inner ℝ v (prj v y) = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [prj]
  · have hv' : ‖v‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hv; positivity
    rw [prj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv',
      sub_self]

theorem sub_prj (v y : Rd m) : y - prj v y = (inner ℝ v y / ‖v‖ ^ 2) • v := by
  simp [prj]

/-- Pythagoras for the projection. -/
theorem norm_prj_sq_add (v y : Rd m) : ‖prj v y‖ ^ 2 + ‖y - prj v y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h0 : inner ℝ (prj v y) (y - prj v y) = 0 := by
    rw [sub_prj, real_inner_smul_right, real_inner_comm v (prj v y), inner_prj, mul_zero]
  have h := norm_add_sq_real (prj v y) (y - prj v y)
  have hyy : prj v y + (y - prj v y) = y := by abel
  rw [hyy, h0] at h
  linarith

/-- If `y ⊥ u` and `|v − u| ≤ η|v|`, the projection onto `v^⊥` moves `y` by at most `η|y|`. -/
theorem norm_sub_prj_le {u v y : Rd m} {η : ℝ} (hη : 0 ≤ η) (huy : inner ℝ u y = 0)
    (hv : ‖v - u‖ ≤ η * ‖v‖) : ‖y - prj v y‖ ≤ η * ‖y‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [sub_prj, inner_zero_left, zero_div, zero_smul, norm_zero]; positivity
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rw [sub_prj, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖v‖ ^ 2)]
    have hin : inner ℝ v y = inner ℝ (v - u) y := by rw [inner_sub_left, huy, sub_zero]
    have hcs : |inner ℝ (v - u) y| ≤ ‖v - u‖ * ‖y‖ := abs_real_inner_le_norm _ _
    rw [hin, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc |inner ℝ (v - u) y| * ‖v‖ ≤ (η * ‖v‖ * ‖y‖) * ‖v‖ := by
          gcongr; exact hcs.trans (by gcongr)
      _ = η * ‖y‖ * ‖v‖ ^ 2 := by ring

/-! ### The Hessian and the gradient of `F` -/

variable (m M) in
/-- The Hessian of `F` at `u` as a bilinear form:
`Σ_j D²H_j(u_j)[a_j, b_j] − t Σ_j ⟨a_{j+1} − a_j, b_{j+1} − b_j⟩` (`t = a/h`; `H_j` the field of site `j`). -/
def bil (K : ℕ) (c : ℕ → ℝ) (t : ℝ) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (u a b : Fin M → Rd m) : ℝ :=
  ∑ j, fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (a j) (b j)
    - t * ∑ j, inner ℝ (a (finRotate M j) - a j) (b (finRotate M j) - b j)

variable (m M) in
/-- The gradient of `F` at `u` in the direction `w`. -/
def lin (K : ℕ) (c : ℕ → ℝ) (t : ℝ) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (u w : Fin M → Rd m) : ℝ :=
  ∑ j, fderiv ℝ (polyField m K c (polySite m M K J j)) (u j) (w j)
    - t * ∑ j, inner ℝ (u (finRotate M j) - u j) (w (finRotate M j) - w j)

section Forms

variable {K : ℕ} {c : ℕ → ℝ} {t : ℝ} {J : EuclideanSpace ℝ (Fin M × polyIdx m K)}

theorem bil_smul_smul (s : ℝ) (u a b : Fin M → Rd m) :
    bil m M K c t J u (s • a) (s • b) = s ^ 2 * bil m M K c t J u a b := by
  unfold bil
  have h1 : ∀ j, fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) ((s • a) j) ((s • b) j)
      = s ^ 2 * fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (a j) (b j) := fun j => by
    simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]; ring
  have h2 : ∀ j, inner ℝ ((s • a) (finRotate M j) - (s • a) j) ((s • b) (finRotate M j) - (s • b) j)
      = s ^ 2 * inner ℝ (a (finRotate M j) - a j) (b (finRotate M j) - b j) := fun j => by
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

theorem bil_neg_neg (u a : Fin M → Rd m) : bil m M K c t J u (-a) (-a) = bil m M K c t J u a a := by
  have h := bil_smul_smul (J := J) (c := c) (t := t) (-1) u a a
  simpa using h

theorem lin_neg (u w : Fin M → Rd m) : lin m M K c t J u (-w) = -lin m M K c t J u w := by
  unfold lin
  have h2 : ∀ j, inner ℝ (u (finRotate M j) - u j) ((-w) (finRotate M j) - (-w) j)
      = -inner ℝ (u (finRotate M j) - u j) (w (finRotate M j) - w j) := fun j => by
    simp only [Pi.neg_apply]
    rw [show -w (finRotate M j) - -w j = -(w (finRotate M j) - w j) by abel, inner_neg_right]
  simp_rw [h2, Pi.neg_apply, map_neg, Finset.sum_neg_distrib]
  ring

theorem bil_sub_sub (u a b : Fin M → Rd m) :
    bil m M K c t J u a a - bil m M K c t J u b b
      = bil m M K c t J u (a - b) a + bil m M K c t J u b (a - b) := by
  unfold bil
  have h1 : ∀ j, fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (a j) (a j)
        - fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (b j) (b j)
      = fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) ((a - b) j) (a j)
        + fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (b j) ((a - b) j) :=
    fun j => by simp only [Pi.sub_apply, map_sub, sub_apply]; ring
  have h2 : ∀ j, inner ℝ (a (finRotate M j) - a j) (a (finRotate M j) - a j)
        - inner ℝ (b (finRotate M j) - b j) (b (finRotate M j) - b j)
      = inner ℝ ((a - b) (finRotate M j) - (a - b) j) (a (finRotate M j) - a j)
        + inner ℝ (b (finRotate M j) - b j) ((a - b) (finRotate M j) - (a - b) j) := fun j => by
    simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]; ring
  have e1 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h1 j
  have e2 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h2 j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at e1 e2
  linear_combination e1 - t * e2

/-- The Hessian part of `bil` in H3b's `iteratedFDeriv` form. -/
theorem fderiv_fderiv_eq_iteratedFDeriv (H : Rd m → ℝ) (z v w : Rd m) :
    fderiv ℝ (fderiv ℝ H) z v w = iteratedFDeriv ℝ 2 H z ![v, w] := by
  rw [iteratedFDeriv_two_apply]; rfl

end Forms

section Bounds

variable {K : ℕ} {c : ℕ → ℝ} {q : ℝ}

/-- Lemma T2 at `r = 2`, bilinear form: `|D²H(z)[v,w]| ≤ Λ₂ |v||w|` on `Γ`, `|z| ≤ √(qm)`. -/
theorem abs_hess_apply_le (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (J' : EuclideanSpace ℝ (polyIdx m K))
    (hJ : IsGoodTensor m K J') {z : Rd m} (hz : ‖z‖ ≤ Real.sqrt (q * m)) (v w : Rd m) :
    |fderiv ℝ (fderiv ℝ (polyField m K c J')) z v w| ≤ polyLam c K 2 q * (‖v‖ * ‖w‖) := by
  have h := abs_iteratedFDeriv_polyField_apply_le m K hm c hc hq J' hJ (r := 2) (by norm_num) hz ![v, w]
  rw [← fderiv_fderiv_eq_iteratedFDeriv] at h
  have hp : ∏ i : Fin 2, ‖(![v, w] : Fin 2 → Rd m) i‖ = ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two]
  rw [hp] at h
  have h1 : (m : ℝ) ^ (1 - ((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rwa [h1, mul_one] at h

/-- **`HESS:lemA1#opnorm-bound`**: `|bil u a b| ≤ (Λ₂ + 4t)|a||b|` on `Γ` when every `|u_j| ≤ √(qm)`. -/
theorem abs_bil_le (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (hJ : J ∈ goodTensorEvent m M K) {t : ℝ} (ht : 0 ≤ t) {u : Fin M → Rd m}
    (hu : ∀ j, ‖u j‖ ≤ Real.sqrt (q * m)) (a b : Fin M → Rd m) :
    |bil m M K c t J u a b| ≤ (polyLam c K 2 q + 4 * t) * (Real.sqrt (sqn a) * Real.sqrt (sqn b)) := by
  unfold bil
  set S1 := ∑ j, fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (a j) (b j)
  set S2 := ∑ j, inner ℝ (a (finRotate M j) - a j) (b (finRotate M j) - b j)
  have hS1 : |S1| ≤ polyLam c K 2 q * (Real.sqrt (sqn a) * Real.sqrt (sqn b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, polyLam c K 2 q * (‖a j‖ * ‖b j‖) :=
          Finset.sum_le_sum fun j _ => abs_hess_apply_le hm hc hq _ (hJ j) (hu j) _ _
      _ = polyLam c K 2 q * ∑ j, ‖a j‖ * ‖b j‖ := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; · exact polyLam_nonneg _ _ _ _
                  · exact sum_norm_mul_norm_le a b
  have hS2 : |S2| ≤ 4 * (Real.sqrt (sqn a) * Real.sqrt (sqn b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, ‖a (finRotate M j) - a j‖ * ‖b (finRotate M j) - b j‖ :=
          Finset.sum_le_sum fun j _ => abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ j, ‖a (finRotate M j) - a j‖ ^ 2)
            * Real.sqrt (∑ j, ‖b (finRotate M j) - b j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (4 * sqn a) * Real.sqrt (4 * sqn b) := by
          gcongr
          · exact sum_norm_rot_sub_sq_le a
          · exact sum_norm_rot_sub_sq_le b
      _ = 4 * (Real.sqrt (sqn a) * Real.sqrt (sqn b)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]; ring
  calc |S1 - t * S2| ≤ |S1| + |t * S2| := abs_sub _ _
    _ = |S1| + t * |S2| := by rw [abs_mul, abs_of_nonneg ht]
    _ ≤ polyLam c K 2 q * (Real.sqrt (sqn a) * Real.sqrt (sqn b))
          + t * (4 * (Real.sqrt (sqn a) * Real.sqrt (sqn b))) := by gcongr
    _ = _ := by ring

/-- **Hessian transfer** (`HESS:lemA1`): `|bil u' a a − bil u a a| ≤ (Λ₃/√m) D |a|²` on `Γ` when every
`|u'_j − u_j| ≤ D` (the elastic part cancels; H3b's Hessian Lipschitz bound). -/
theorem abs_bil_sub_le (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (hJ : J ∈ goodTensorEvent m M K) (t : ℝ) {u u' : Fin M → Rd m}
    (hu : ∀ j, ‖u j‖ ≤ Real.sqrt (q * m)) (hu' : ∀ j, ‖u' j‖ ≤ Real.sqrt (q * m)) {D : ℝ}
    (hD : ∀ j, ‖u' j - u j‖ ≤ D) (a : Fin M → Rd m) :
    |bil m M K c t J u' a a - bil m M K c t J u a a| ≤ polyLam c K 3 q / Real.sqrt m * D * sqn a := by
  unfold bil
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold sqn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [fderiv_fderiv_eq_iteratedFDeriv, fderiv_fderiv_eq_iteratedFDeriv]
  refine (abs_hess_polyField_sub_apply_le m K hm c hc hq _ (hJ j) (hu' j) (hu j) (a j) (a j)).trans ?_
  have hL : 0 ≤ polyLam c K 3 q / Real.sqrt m := div_nonneg (polyLam_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  calc polyLam c K 3 q / Real.sqrt m * ‖u' j - u j‖ * (‖a j‖ * ‖a j‖)
      ≤ polyLam c K 3 q / Real.sqrt m * D * (‖a j‖ * ‖a j‖) := by gcongr; exact hD j
    _ = _ := by ring

end Bounds

/-! ### Taylor expansion of `F` and one climb -/

section Taylor

variable {K : ℕ} {c : ℕ → ℝ} {q : ℝ}

/-- The elastic part is an exact quadratic, so `F(u+w) − F(u) − lin u w − ½ bil u w w` is the sum of the
site Taylor remainders. -/
theorem energy_sub_eq (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (a h : ℝ) (u w : Fin M → Rd m) :
    polyEnergy m M K c a h J (u + w) - polyEnergy m M K c a h J u - lin m M K c (a / h) J u w
        - 1 / 2 * bil m M K c (a / h) J u w w
      = ∑ j, (polyField m K c (polySite m M K J j) (u j + w j) - polyField m K c (polySite m M K J j) (u j)
          - fderiv ℝ (polyField m K c (polySite m M K J j)) (u j) (w j)
          - 1 / 2 * iteratedFDeriv ℝ 2 (polyField m K c (polySite m M K J j)) (u j) ![w j, w j]) := by
  rw [polyEnergy_eq_sum, polyEnergy_eq_sum]
  unfold lin bil
  have hel : ∀ j, ‖(u + w) (finRotate M j) - (u + w) j‖ ^ 2
      = ‖u (finRotate M j) - u j‖ ^ 2 + 2 * inner ℝ (u (finRotate M j) - u j) (w (finRotate M j) - w j)
        + inner ℝ (w (finRotate M j) - w j) (w (finRotate M j) - w j) := fun j => by
    rw [real_inner_self_eq_norm_sq, ← norm_add_sq_real]
    congr 2
    simp only [Pi.add_apply]; abel
  have e1 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hel j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  simp only [Pi.add_apply] at e1 ⊢
  simp only [← fderiv_fderiv_eq_iteratedFDeriv, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e1]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- **`HESS:lemA3#taylor`**: on `Γ`, with every `|u_j|, |u_j + w_j| ≤ √(qm)`,
`|F(u+w) − F(u) − lin u w − ½ bil u w w| ≤ Σ_j (Λ₃/(6√m)) |w_j|³`. -/
theorem energy_taylor (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (hJ : J ∈ goodTensorEvent m M K) (a h : ℝ) {u w : Fin M → Rd m}
    (hu : ∀ j, ‖u j‖ ≤ Real.sqrt (q * m)) (huw : ∀ j, ‖u j + w j‖ ≤ Real.sqrt (q * m)) :
    |polyEnergy m M K c a h J (u + w) - polyEnergy m M K c a h J u - lin m M K c (a / h) J u w
        - 1 / 2 * bil m M K c (a / h) J u w w|
      ≤ ∑ j, polyLam c K 3 q / (6 * Real.sqrt m) * ‖w j‖ ^ 3 := by
  rw [energy_sub_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact polyField_taylor3 m K hm c hc hq _ (hJ j) (hu j) (huw j)

/-- **One climb**: for `w_j ⊥ u_j`, `|u_j|² = pm`, `|w_j|² = Δm`, `p + Δ ≤ q`, one of `±w` has
`F(u ± w) ≥ F(u) + ½ bil u w w − (MΛ₃/6) Δ^{3/2} m`. -/
theorem climb (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q) (J : EuclideanSpace ℝ (Fin M × polyIdx m K))
    (hJ : J ∈ goodTensorEvent m M K) (a h : ℝ) {p Δ : ℝ} (hΔ : 0 ≤ Δ) (hpq : p + Δ ≤ q)
    {u w : Fin M → Rd m} (hu : ∀ j, ‖u j‖ ^ 2 = p * m) (hw : ∀ j, ‖w j‖ ^ 2 = Δ * m)
    (hperp : ∀ j, inner ℝ (u j) (w j) = 0) :
    ∃ w' : Fin M → Rd m, (∀ j, inner ℝ (u j) (w' j) = 0) ∧ (∀ j, ‖w' j‖ ^ 2 = Δ * m) ∧
      polyEnergy m M K c a h J u + 1 / 2 * bil m M K c (a / h) J u w w
          - M * (polyLam c K 3 q / 6) * (Δ * Real.sqrt Δ) * m
        ≤ polyEnergy m M K c a h J (u + w') := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  -- the Taylor bound for any `w'` with the same site norms, orthogonal to `u`
  have key : ∀ w' : Fin M → Rd m, (∀ j, inner ℝ (u j) (w' j) = 0) → (∀ j, ‖w' j‖ ^ 2 = Δ * m) →
      polyEnergy m M K c a h J u + lin m M K c (a / h) J u w' + 1 / 2 * bil m M K c (a / h) J u w' w'
          - M * (polyLam c K 3 q / 6) * (Δ * Real.sqrt Δ) * m
        ≤ polyEnergy m M K c a h J (u + w') := by
    intro w' hp' hw'
    have hu' : ∀ j, ‖u j‖ ≤ Real.sqrt (q * m) := fun j =>
      norm_le_sqrt_of_sq_le (by rw [hu j]; nlinarith)
    have huw : ∀ j, ‖u j + w' j‖ ≤ Real.sqrt (q * m) := fun j => by
      refine norm_le_sqrt_of_sq_le ?_
      rw [norm_add_sq_real, hp' j, hu j, hw' j]; nlinarith
    have hT := energy_taylor hm hc hq J hJ a h hu' huw
    have hnorm : ∀ j, ‖w' j‖ = Real.sqrt Δ * Real.sqrt m := fun j => by
      rw [← Real.sqrt_mul hΔ, ← hw' j, Real.sqrt_sq (norm_nonneg _)]
    have hR : ∑ j, polyLam c K 3 q / (6 * Real.sqrt m) * ‖w' j‖ ^ 3
        = M * (polyLam c K 3 q / 6) * (Δ * Real.sqrt Δ) * m := by
      simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
      field_simp
      rw [show Real.sqrt Δ ^ 3 = Real.sqrt Δ ^ 2 * Real.sqrt Δ by ring, h1, h2]
      ring
    rw [hR] at hT
    have := (abs_le.1 hT).1
    linarith
  rcases le_total 0 (lin m M K c (a / h) J u w) with hl | hl
  · refine ⟨w, hperp, hw, ?_⟩
    have := key w hperp hw
    linarith
  · refine ⟨-w, fun j => by simp [hperp j], fun j => by simp [hw j], ?_⟩
    have := key (-w) (fun j => by simp [hperp j]) (fun j => by simp [hw j])
    rw [lin_neg, bil_neg_neg] at this
    linarith

end Taylor

/-! ### One step of the ascent (Lemma A1's transfer + Lemma A3) -/

/-- **`HESS:lemA3#rescale`** at one site: if `z ⊥ u`, `||z|² − A²| ≤ β₁A²` and `|v − u| ≤ η|v|`, then
`w = A P_v z / |P_v z|` has `|w| = A`, `w ⊥ v` and `|w − z| ≤ (β₁ + η² + 2η) A`. -/
theorem site_normalize {A β₁ η : ℝ} (hA0 : 0 < A) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hβ : 0 ≤ β₁)
    (hβ1 : β₁ ≤ 1 / 2) {u v z : Rd m} (hperp : inner ℝ u z = 0) (hclose : ‖v - u‖ ≤ η * ‖v‖)
    (hbal : |‖z‖ ^ 2 - A ^ 2| ≤ β₁ * A ^ 2) :
    ∃ w : Rd m, ‖w‖ = A ∧ inner ℝ v w = 0 ∧ ‖w - z‖ ≤ (β₁ + η ^ 2 + 2 * η) * A := by
  have hdist : ‖z - prj v z‖ ≤ η * ‖z‖ := norm_sub_prj_le hη hperp hclose
  have hpy : ‖prj v z‖ ^ 2 + ‖z - prj v z‖ ^ 2 = ‖z‖ ^ 2 := norm_prj_sq_add _ _
  have h1 := abs_le.1 hbal
  have hz_le : ‖z‖ ≤ 2 * A := by nlinarith [norm_nonneg z]
  have hr2 : |‖prj v z‖ ^ 2 - A ^ 2| ≤ (β₁ + η ^ 2) * A ^ 2 := by
    have h4 : ‖z - prj v z‖ ^ 2 ≤ η ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have h5 : 0 ≤ ‖z - prj v z‖ ^ 2 := sq_nonneg _
    have h6 : 0 ≤ (1 - η ^ 2) * (‖z‖ ^ 2 - (1 - β₁) * A ^ 2) :=
      mul_nonneg (by nlinarith) (by linarith [h1.1])
    have h7 : 0 ≤ η ^ 2 * β₁ * A ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  set r := ‖prj v z‖
  have hr_pos : 0 < r := by
    have h1' := (abs_le.1 hr2).1
    have hη2 : η ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : 0 < r ^ 2 := by nlinarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)
  have hr : |r - A| ≤ (β₁ + η ^ 2) * A := by
    have hsum : 0 < r + A := by linarith
    have e : r - A = (r ^ 2 - A ^ 2) / (r + A) := by field_simp; ring
    rw [e, abs_div, abs_of_pos hsum, div_le_iff₀ hsum]
    have h8 : 0 ≤ (β₁ + η ^ 2) * (A * r) := by positivity
    calc |r ^ 2 - A ^ 2| ≤ (β₁ + η ^ 2) * A ^ 2 := hr2
      _ ≤ (β₁ + η ^ 2) * A * (r + A) := by nlinarith
  refine ⟨(A / r) • prj v z, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hA0, abs_of_pos hr_pos]
    exact div_mul_cancel₀ A hr_pos.ne'
  · rw [real_inner_smul_right, inner_prj, mul_zero]
  · have hwy : ‖(A / r) • prj v z - prj v z‖ = |r - A| := by
      rw [show (A / r) • prj v z - prj v z = (A / r - 1) • prj v z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, div_sub_one hr_pos.ne', abs_div, abs_of_pos hr_pos,
        div_mul_cancel₀ _ hr_pos.ne', abs_sub_comm]
    calc ‖(A / r) • prj v z - z‖ = ‖((A / r) • prj v z - prj v z) + (prj v z - z)‖ := by
          congr 1; abel
      _ ≤ ‖(A / r) • prj v z - prj v z‖ + ‖prj v z - z‖ := norm_add_le _ _
      _ ≤ (β₁ + η ^ 2) * A + η * (2 * A) := by
          gcongr
          · rw [hwy]; exact hr
          · rw [norm_sub_rev]; exact hdist.trans (by gcongr)
      _ = (β₁ + η ^ 2 + 2 * η) * A := by ring

section Step

variable {K : ℕ} {c : ℕ → ℝ} {q : ℝ}

/-- `√(M (γA)²) = γA√M`-type bookkeeping: `√(sqn d) ≤ γA√M` when every `|d_j| ≤ γA`. -/
theorem sqrt_sqn_le_of_forall {γA : ℝ} (hγA : 0 ≤ γA) {d : Fin M → Rd m} (hd : ∀ j, ‖d j‖ ≤ γA) :
    Real.sqrt (sqn d) ≤ γA * Real.sqrt M := by
  have : sqn d ≤ M * γA ^ 2 := by
    unfold sqn
    calc ∑ j, ‖d j‖ ^ 2 ≤ ∑ _j : Fin M, γA ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
      _ = M * γA ^ 2 := by simp
  calc Real.sqrt (sqn d) ≤ Real.sqrt (M * γA ^ 2) := Real.sqrt_le_sqrt this
    _ = γA * Real.sqrt M := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hγA]; ring

theorem sqrt_sqn_eq_of_forall {A : ℝ} (hA : 0 ≤ A) {d : Fin M → Rd m} (hd : ∀ j, ‖d j‖ = A) :
    Real.sqrt (sqn d) = A * Real.sqrt M := by
  have : sqn d = M * A ^ 2 := by unfold sqn; simp [hd]
  rw [this, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA]; ring

/-- The quadratic-form estimate of the step: with `xt` balanced at scale `A` (`|xt|² = MA²`), `w0` within `γA` of
`xt` site by site with `|w0_j| = A`, and `|u'_j − û_j| ≤ D`:
`bil u' w0 w0 ≥ bil û xt xt − 2γΛ_Q MA² − (Λ₃/√m) D MA²`. -/
theorem bil_step_lower (hm : 1 ≤ m) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (hJ : J ∈ goodTensorEvent m M K) {t : ℝ} (ht : 0 ≤ t)
    {A γ D : ℝ} (hA0 : 0 ≤ A) (hγ0 : 0 ≤ γ) {u' û xt w0 : Fin M → Rd m}
    (hu'q : ∀ j, ‖u' j‖ ≤ Real.sqrt (q * m)) (hûq : ∀ j, ‖û j‖ ≤ Real.sqrt (q * m))
    (hD : ∀ j, ‖u' j - û j‖ ≤ D) (hxt : sqn xt = M * A ^ 2) (hw0 : ∀ j, ‖w0 j‖ = A)
    (hwx : ∀ j, ‖w0 j - xt j‖ ≤ γ * A) :
    bil m M K c t J û xt xt - 2 * γ * (polyLam c K 2 q + 4 * t) * (M * A ^ 2)
        - polyLam c K 3 q / Real.sqrt m * D * (M * A ^ 2)
      ≤ bil m M K c t J u' w0 w0 := by
  have hMM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hΛ0 : 0 ≤ polyLam c K 2 q + 4 * t := by have := polyLam_nonneg c K 2 q; positivity
  have hdiff := sqrt_sqn_le_of_forall (mul_nonneg hγ0 hA0) (d := w0 - xt) fun j => hwx j
  have hsw := sqrt_sqn_eq_of_forall hA0 hw0
  have hsx : Real.sqrt (sqn xt) = A * Real.sqrt M := by
    rw [hxt, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA0]; ring
  have e0 := bil_sub_sub (J := J) (c := c) (t := t) u' w0 xt
  have e1 := abs_bil_le hm hc hq J hJ ht hu'q (w0 - xt) w0
  have e2 := abs_bil_le hm hc hq J hJ ht hu'q xt (w0 - xt)
  rw [hsw] at e1
  rw [hsx] at e2
  have f1 := (abs_le.1 e1).1
  have f2 := (abs_le.1 e2).1
  have g1 : (polyLam c K 2 q + 4 * t) * (Real.sqrt (sqn (w0 - xt)) * (A * Real.sqrt M))
      ≤ (polyLam c K 2 q + 4 * t) * (γ * A * Real.sqrt M * (A * Real.sqrt M)) := by gcongr
  have g2 : (polyLam c K 2 q + 4 * t) * (A * Real.sqrt M * Real.sqrt (sqn (w0 - xt)))
      ≤ (polyLam c K 2 q + 4 * t) * (A * Real.sqrt M * (γ * A * Real.sqrt M)) := by gcongr
  have i1 : (polyLam c K 2 q + 4 * t) * (γ * A * Real.sqrt M * (A * Real.sqrt M))
      = γ * (polyLam c K 2 q + 4 * t) * (M * A ^ 2) := by
    linear_combination (γ * (polyLam c K 2 q + 4 * t) * A ^ 2) * hMM
  have i2 : (polyLam c K 2 q + 4 * t) * (A * Real.sqrt M * (γ * A * Real.sqrt M))
      = γ * (polyLam c K 2 q + 4 * t) * (M * A ^ 2) := by
    linear_combination (γ * (polyLam c K 2 q + 4 * t) * A ^ 2) * hMM
  have e3 := abs_bil_sub_le hm hc hq J hJ t hûq hu'q hD xt
  rw [hxt] at e3
  have f3 := (abs_le.1 e3).1
  linarith

/-- **`HESS:lemA3`** (with the transfer of **`HESS:lemA1`**). Let `x` be a balanced direction at a point `û` of the
sphere `{|·_j|² = pm}` (`x_j ⊥ û_j`, `|M|x_j|² − |x|²| ≤ β₁|x|²`, `bil û x x ≥ λ|x|²`), and `u'` a point of the same
sphere with `|u'_j − û_j| ≤ η|u'_j|`. Then the step `w_j = ±√(Δm) P_{u'_j} x_j / |P_{u'_j} x_j|`
(**`HESS:lemA3#band-direction`**, **`#rescale`**) has `w_j ⊥ u'_j`, `|w_j|² = Δm` and
`F(u' + w) ≥ F(u') + ½(λ − 2(β₁ + η² + 2η)Λ_Q − Λ₃η√q) ΔmM − (MΛ₃/6) Δ^{3/2} m`, `Λ_Q = Λ₂ + 4a/h`. -/
theorem ascent_step (hm : 1 ≤ m) (hM : 1 ≤ M) (hc : ∀ k, 0 ≤ c k) (hq : 0 ≤ q)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (hJ : J ∈ goodTensorEvent m M K) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) {p Δ η β₁ lam : ℝ} (hp : 0 ≤ p) (hΔ : 0 < Δ) (hpq : p + Δ ≤ q) (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) (hβ : 0 ≤ β₁) (hβ1 : β₁ ≤ 1 / 2) {u' û x : Fin M → Rd m}
    (hu' : ∀ j, ‖u' j‖ ^ 2 = p * m) (hû : ∀ j, ‖û j‖ ^ 2 = p * m)
    (hclose : ∀ j, ‖u' j - û j‖ ≤ η * ‖u' j‖) (hperp : ∀ j, inner ℝ (û j) (x j) = 0) (hx : 0 < sqn x)
    (hbal : ∀ j, |(M : ℝ) * ‖x j‖ ^ 2 - sqn x| ≤ β₁ * sqn x)
    (hQ : lam * sqn x ≤ bil m M K c (a / h) J û x x) :
    ∃ w : Fin M → Rd m, (∀ j, inner ℝ (u' j) (w j) = 0) ∧ (∀ j, ‖w j‖ ^ 2 = Δ * m) ∧
      polyEnergy m M K c a h J u'
          + 1 / 2 * (lam - 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h))
              - polyLam c K 3 q * η * Real.sqrt q) * (Δ * m * M)
          - M * (polyLam c K 3 q / 6) * (Δ * Real.sqrt Δ) * m
        ≤ polyEnergy m M K c a h J (u' + w) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : 0 ≤ a / h := div_nonneg ha hh
  obtain ⟨A, hA0, hA2⟩ : ∃ A : ℝ, 0 < A ∧ A ^ 2 = Δ * m :=
    ⟨Real.sqrt (Δ * m), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 = M * A ^ 2 / sqn x :=
    ⟨Real.sqrt (M * A ^ 2 / sqn x), Real.sq_sqrt (by positivity)⟩
  -- the globally rescaled direction `xt = s x` (`|xt|² = MA²`) is balanced at scale `A²`
  have hbal' : ∀ j, |‖(s • x) j‖ ^ 2 - A ^ 2| ≤ β₁ * A ^ 2 := fun j => by
    have e : ‖(s • x) j‖ ^ 2 - A ^ 2 = s ^ 2 / M * ((M : ℝ) * ‖x j‖ ^ 2 - sqn x) := by
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2]; field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc s ^ 2 / M * |(M : ℝ) * ‖x j‖ ^ 2 - sqn x| ≤ s ^ 2 / M * (β₁ * sqn x) := by gcongr; exact hbal j
      _ = β₁ * A ^ 2 := by rw [hs2]; field_simp
  have hperp' : ∀ j, inner ℝ (û j) ((s • x) j) = 0 := fun j => by
    simp [real_inner_smul_right, hperp j]
  choose w0 hw0n hw0perp hwx using fun j =>
    site_normalize hA0 hη hη1 hβ hβ1 (hperp' j) (hclose j) (hbal' j)
  have hw0sq : ∀ j, ‖w0 j‖ ^ 2 = Δ * m := fun j => by rw [hw0n, hA2]
  have hsqn_xt : sqn (s • x) = M * A ^ 2 := by
    rw [sqn_smul, hs2]; field_simp
  have hu'q : ∀ j, ‖u' j‖ ≤ Real.sqrt (q * m) := fun j =>
    norm_le_sqrt_of_sq_le (by rw [hu' j]; nlinarith)
  have hûq : ∀ j, ‖û j‖ ≤ Real.sqrt (q * m) := fun j =>
    norm_le_sqrt_of_sq_le (by rw [hû j]; nlinarith)
  have hD : ∀ j, ‖u' j - û j‖ ≤ η * Real.sqrt (p * m) := fun j => by
    have := hclose j
    rwa [show ‖u' j‖ = Real.sqrt (p * m) by rw [← hu' j, Real.sqrt_sq (norm_nonneg _)]] at this
  have hB := bil_step_lower hm hc hq J hJ ht hA0.le (by positivity) hu'q hûq hD hsqn_xt hw0n hwx
  -- `(Λ₃/√m) η √(pm) ≤ Λ₃ η √q`
  have g : polyLam c K 3 q / Real.sqrt m * (η * Real.sqrt (p * m)) ≤ polyLam c K 3 q * η * Real.sqrt q := by
    rw [Real.sqrt_mul hp, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hm0)]
    have : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt (by linarith)
    have h3 := polyLam_nonneg c K 3 q
    calc polyLam c K 3 q * (η * (Real.sqrt p * Real.sqrt m))
        = polyLam c K 3 q * η * Real.sqrt p * Real.sqrt m := by ring
      _ ≤ polyLam c K 3 q * η * Real.sqrt q * Real.sqrt m := by gcongr
  have g' := mul_le_mul_of_nonneg_right g (by positivity : (0 : ℝ) ≤ M * A ^ 2)
  -- the quadratic form of `xt` at `û`
  have hB3 : lam * (M * A ^ 2) ≤ bil m M K c (a / h) J û (s • x) (s • x) := by
    rw [bil_smul_smul]
    have : s ^ 2 * sqn x = M * A ^ 2 := by rw [hs2]; field_simp
    calc lam * (M * A ^ 2) = s ^ 2 * (lam * sqn x) := by rw [← this]; ring
      _ ≤ s ^ 2 * bil m M K c (a / h) J û x x := by gcongr
  obtain ⟨w, hwp, hwn, hF⟩ := climb hm hc hq J hJ a h hΔ.le hpq hu' hw0sq hw0perp
  refine ⟨w, hwp, hwn, ?_⟩
  have hMA : M * A ^ 2 = Δ * m * M := by rw [hA2]; ring
  rw [hMA] at hB g' hB3
  nlinarith

end Step

end H7a

end LFPPSmallDisorder
