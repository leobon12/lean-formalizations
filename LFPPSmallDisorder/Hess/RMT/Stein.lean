import LFPPSmallDisorder.Hess.RMT.Resolvent
import LQGDimension.Gaussian.SteinIBP

/-!
# H5a / HR2 — Gaussian integration by parts for the GOE resolvent (`HESS:RM2`)

Packet P-LS-H5a (ruling LS14) of `planning/PACKETS-LS.md` (LS-HESS §5 RM2, §9 HR2; blueprint `blueprint/LS-HESS.md`
§5.1). Setting: `A(ζ) = blockA m M σ t (goeBlocks m M ζ) = σ W − t L ⊗ I_m` with `ζ ∼ stdCoord (Fin M × Fin m × Fin m)`,
`G(ζ) = resolvGOE m M σ t z ζ = (z − A(ζ))⁻¹`, `Im z > 0`.

* `integral_coord_mul_stdCoord` (real) / `integral_coord_mul_stdCoord_complex`: `E[ζ_k h(ζ)] = E[∂_k h(ζ)]` for `stdCoord`,
  transferred from the host `LQGDimension.SteinIBP.integral_coord_mul_pi` along `κ ≃ Fin N`
  (`measurePreserving_piCongrLeft`).
* `integral_coord_mul_resolvGOE`: `E[ζ_k G_uy] = E[(G (∂A/∂ζ_k) G)_uy]` (derivative from `hasDerivAt_resolvGOE_apply`).
* **RM2** `stein_goe_block`: `E[(σ W G)_xy] = σ² E[g_{x.1} G_xy] + (σ²/m) E[(Bd(G) G)_xy]` with
  `g_j = blockTrace G j = m⁻¹ ∑_b G_{(j,b),(j,b)}` and `Bd(G) = blockDiagPart G`. The coordinates `(j,a,b)` and `(j,b,a)` both
  feed `(G_j)_ab = (ζ_{jab} + ζ_{jba})/√(2m)` (`goeBlocks`), and `Gᵀ = G` turns `G_{(j,b),(j,a)}` into `G_{(j,a),(j,b)}`.
* **RM2, resolvent form** `integral_resolvGOE_dyson`: `z E[G_xy] − δ_xy + t ∑_{j'} L_{x.1 j'} E[G_{(j',x.2),y}] = σ² E[g_{x.1} G_xy]
  + (σ²/m) E[(Bd(G) G)_xy]`, i.e. `((z − D⊗I) E G − I)_xy = …` with `D = −tL` — the input of the approximate Dyson equation.
* Helpers: `isProbabilityMeasure_stdCoord` (instance), integrability of `G` entries, of products of two entries, of
  `ζ_k G_uy`, of `g_j G_xy`, `(Bd(G) G)_xy`, `g_j`; `norm_blockTrace_resolvGOE_le` (`|g_j| ≤ 1/Im z`) and
  `im_integral_blockTrace_resolvGOE_nonpos` (`Im E g_j ≤ 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology

namespace LFPPSmallDisorder

/-! ### Gaussian integration by parts on `stdCoord` -/

instance isProbabilityMeasure_stdCoord (κ : Type) [Fintype κ] :
    IsProbabilityMeasure (stdCoord κ) := by
  unfold stdCoord; infer_instance

/-- **Stein identity in one coordinate** of `stdCoord κ` (transfer of
`LQGDimension.SteinIBP.integral_coord_mul_pi` along `κ ≃ Fin N`). -/
theorem integral_coord_mul_stdCoord {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ)
    {h h' : (κ → ℝ) → ℝ} {C C' : ℝ}
    (hh : ∀ c t, HasDerivAt (fun s : ℝ => h (c + s • Pi.single k 1)) (h' (c + t • Pi.single k 1)) t)
    (hh_cont : Continuous h) (hh'_meas : Measurable h')
    (hh_bdd : ∀ c, |h c| ≤ C) (hh'_bdd : ∀ c, |h' c| ≤ C') :
    ∫ c, c k * h c ∂stdCoord κ = ∫ c, h' c ∂stdCoord κ := by
  set e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm
  have hΦ : ∀ (g : Fin (Fintype.card κ) → ℝ) (a : κ), Φ g a = g (e a) := by
    intro g a
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : κ => ℝ) e.symm g (e a)
    simp only [Equiv.symm_apply_apply] at this
    rw [← this]; rfl
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin (Fintype.card κ) => gaussianReal 0 1)
      (stdCoord κ) :=
    measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e.symm
  have hlin : ∀ (g : Fin (Fintype.card κ) → ℝ) (s : ℝ),
      Φ (g + s • Pi.single (e k) 1) = Φ g + s • Pi.single k 1 := by
    intro g s
    funext a
    simp only [hΦ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq]
  have hΦc : Continuous Φ := by
    have : (Φ : (Fin (Fintype.card κ) → ℝ) → κ → ℝ) = fun g a => g (e a) := funext fun g =>
      funext fun a => hΦ g a
    rw [this]; fun_prop
  rw [← hmp.integral_comp' (fun c => c k * h c), ← hmp.integral_comp' h']
  have e1 : (fun g => Φ g k * h (Φ g)) = fun g => g (e k) * h (Φ g) := by
    funext g; rw [hΦ]
  rw [e1]
  refine LQGDimension.SteinIBP.integral_coord_mul_pi (e k) (h := fun g => h (Φ g))
    (h' := fun g => h' (Φ g)) (C := C) (C' := C') (fun c t => ?_) (hh_cont.comp hΦc)
    (hh'_meas.comp Φ.measurable) (fun c => hh_bdd _) (fun c => hh'_bdd _)
  simp only [hlin]
  exact hh (Φ c) t

theorem integrable_coord_stdCoord {κ : Type} [Fintype κ] (k : κ) :
    Integrable (fun c : κ → ℝ => c k) (stdCoord κ) :=
  integrable_eval (μ := fun _ : κ => gaussianReal 0 1) IsGaussian.integrable_id

/-- A continuous bounded complex function is integrable for `stdCoord κ`. -/
theorem integrable_of_continuous_bdd {κ : Type} [Fintype κ] {f : (κ → ℝ) → ℂ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ c, ‖f c‖ ≤ C) : Integrable f (stdCoord κ) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- `ζ_k f(ζ)` is integrable for `f` continuous and bounded. -/
theorem integrable_coord_mul_of_continuous_bdd {κ : Type} [Fintype κ] (k : κ)
    {f : (κ → ℝ) → ℂ} (hf : Continuous f) {C : ℝ} (hC : ∀ c, ‖f c‖ ≤ C) :
    Integrable (fun c => (c k : ℂ) * f c) (stdCoord κ) := by
  have h1 : Integrable (fun c : κ → ℝ => ((c k : ℝ) : ℂ)) (stdCoord κ) :=
    (integrable_coord_stdCoord k).ofReal
  exact h1.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hC)

/-- Complex form of `integral_coord_mul_stdCoord`. -/
theorem integral_coord_mul_stdCoord_complex {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ)
    {h h' : (κ → ℝ) → ℂ} {C C' : ℝ}
    (hh : ∀ c t, HasDerivAt (fun s : ℝ => h (c + s • Pi.single k 1)) (h' (c + t • Pi.single k 1)) t)
    (hh_cont : Continuous h) (hh'_meas : Measurable h')
    (hh_bdd : ∀ c, ‖h c‖ ≤ C) (hh'_bdd : ∀ c, ‖h' c‖ ≤ C') :
    ∫ c, (c k : ℂ) * h c ∂stdCoord κ = ∫ c, h' c ∂stdCoord κ := by
  have hI1 := integrable_coord_mul_of_continuous_bdd k hh_cont hh_bdd
  have hI2 : Integrable h' (stdCoord κ) :=
    Integrable.of_bound hh'_meas.aestronglyMeasurable C' (ae_of_all _ hh'_bdd)
  have hre : ∀ c t, HasDerivAt (fun s : ℝ => (h (c + s • Pi.single k 1)).re)
      (h' (c + t • Pi.single k 1)).re t := fun c t => by
    have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (hh c t)
    exact this
  have him : ∀ c t, HasDerivAt (fun s : ℝ => (h (c + s • Pi.single k 1)).im)
      (h' (c + t • Pi.single k 1)).im t := fun c t => by
    have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t (hh c t)
    exact this
  apply Complex.ext
  · have e1 := integral_re hI1
    have e2 := integral_re hI2
    simp only [RCLike.re_to_complex] at e1 e2
    rw [← e1, ← e2]
    have := integral_coord_mul_stdCoord k (h := fun c => (h c).re) (h' := fun c => (h' c).re)
      (C := C) (C' := C') hre (Complex.continuous_re.comp hh_cont)
      (Complex.continuous_re.measurable.comp hh'_meas)
      (fun c => (Complex.abs_re_le_norm _).trans (hh_bdd c))
      (fun c => (Complex.abs_re_le_norm _).trans (hh'_bdd c))
    simpa using this
  · have e1 := integral_im hI1
    have e2 := integral_im hI2
    simp only [RCLike.im_to_complex] at e1 e2
    rw [← e1, ← e2]
    have := integral_coord_mul_stdCoord k (h := fun c => (h c).im) (h' := fun c => (h' c).im)
      (C := C) (C' := C') him (Complex.continuous_im.comp hh_cont)
      (Complex.continuous_im.measurable.comp hh'_meas)
      (fun c => (Complex.abs_im_le_norm _).trans (hh_bdd c))
      (fun c => (Complex.abs_im_le_norm _).trans (hh'_bdd c))
    simpa using this


/-! ### Block traces and the block-diagonal part -/

section GOE

variable {m M : ℕ}

/-- The normalized trace of the site-`j` diagonal block, `g_j = m⁻¹ ∑_b X_{(j,b),(j,b)}`. -/
def blockTrace (X : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (j : Fin M) : ℂ :=
  (m : ℂ)⁻¹ * ∑ b, X (j, b) (j, b)

/-- The block-diagonal part `Bd(X) = ⊕_j X_jj`. -/
def blockDiagPart (X : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then X x y else 0

theorem norm_mul_mul_apply_le {ι : Type*} [Fintype ι] (X Y Z : Matrix ι ι ℂ) {a c : ℝ}
    (hX : ∀ p q, ‖X p q‖ ≤ a) (hZ : ∀ p q, ‖Z p q‖ ≤ c) (u y : ι) :
    ‖(X * Y * Z) u y‖ ≤ ∑ q, ∑ p, a * ‖Y p q‖ * c := by
  simp only [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have h1 : ‖∑ p, X u p * Y p q‖ ≤ ∑ p, a * ‖Y p q‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hX u p) (norm_nonneg _)
  rw [norm_mul, ← Finset.sum_mul]
  exact mul_le_mul h1 (hZ q y) (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem continuous_resolvGOE_mul_mul_apply (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (Y : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (u y : Fin M × Fin m) :
    Continuous fun ζ => (resolvGOE m M σ t z ζ * Y * resolvGOE m M σ t z ζ) u y := by
  simp only [mul_apply]
  refine continuous_finsetSum _ fun q _ => ?_
  refine Continuous.mul ?_ (continuous_resolvGOE_apply σ t hz q y)
  refine continuous_finsetSum _ fun p _ => ?_
  exact (continuous_resolvGOE_apply σ t hz u p).mul continuous_const

/-- **Stein identity for one Gaussian coordinate** of the GOE resolvent:
`E[ζ_k G_uy] = E[(G (∂A/∂ζ_k) G)_uy]`. -/
theorem integral_coord_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (k : Fin M × Fin m × Fin m) (u y : Fin M × Fin m) :
    ∫ ζ, (ζ k : ℂ) * resolvGOE m M σ t z ζ u y ∂stdCoord (Fin M × Fin m × Fin m) =
      ∫ ζ, (resolvGOE m M σ t z ζ * (goeDir m M σ k).map ((↑) : ℝ → ℂ) *
        resolvGOE m M σ t z ζ) u y ∂stdCoord (Fin M × Fin m × Fin m) := by
  refine integral_coord_mul_stdCoord_complex k (C := 1 / z.im)
    (C' := ∑ q, ∑ p, 1 / z.im * ‖(goeDir m M σ k).map ((↑) : ℝ → ℂ) p q‖ * (1 / z.im))
    (fun c s => hasDerivAt_resolvGOE_apply σ t hz c k u y s)
    (continuous_resolvGOE_apply σ t hz u y)
    (continuous_resolvGOE_mul_mul_apply σ t hz _ u y).measurable
    (fun c => norm_resolvGOE_apply_le σ t hz c u y) (fun c => ?_)
  exact norm_mul_mul_apply_le _ _ _ (norm_resolvGOE_apply_le σ t hz c)
    (norm_resolvGOE_apply_le σ t hz c) u y

/-- Entries of `∂A/∂ζ_{(j,a,b)} = σ (2m)^{-1/2} (E_{(j,a),(j,b)} + E_{(j,b),(j,a)})`. -/
theorem goeDir_apply (σ : ℝ) (j : Fin M) (a b : Fin m) (p q : Fin M × Fin m) :
    goeDir m M σ (j, a, b) p q = σ / Real.sqrt (2 * m) *
      ((if p = (j, a) ∧ q = (j, b) then 1 else 0) + (if p = (j, b) ∧ q = (j, a) then 1 else 0)) := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [goeDir, blockDiagM, goeBlocks, Matrix.smul_apply, of_apply, Pi.single_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases h : p1 = q1
  · subst h
    have e1 : ((p1 = j ∧ p2 = a) ∧ p1 = j ∧ q2 = b) ↔ (p1 = j ∧ p2 = a ∧ q2 = b) := by tauto
    have e2 : ((p1 = j ∧ p2 = b) ∧ p1 = j ∧ q2 = a) ↔ (p1 = j ∧ q2 = a ∧ p2 = b) := by tauto
    simp only [e1, e2, if_true]
    ring
  · rw [if_neg h, if_neg (by rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact h (h1.trans h2.symm)),
      if_neg (by rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact h (h1.trans h2.symm))]
    ring

theorem goeDir_map_apply (σ : ℝ) (j : Fin M) (a b : Fin m) (p q : Fin M × Fin m) :
    (goeDir m M σ (j, a, b)).map ((↑) : ℝ → ℂ) p q = ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
      ((if p = (j, a) ∧ q = (j, b) then 1 else 0) + (if p = (j, b) ∧ q = (j, a) then 1 else 0)) := by
  rw [Matrix.map_apply, goeDir_apply]
  split_ifs <;> push_cast <;> ring

theorem sum_sum_mul_ite_and {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (P Q u y : ι) :
    ∑ q, (∑ p, G u p * (if p = P ∧ q = Q then (1 : ℂ) else 0)) * G q y = G u P * G Q y := by
  rw [Finset.sum_eq_single Q, Finset.sum_eq_single P]
  · simp
  · intro p _ hp; simp [hp]
  · simp
  · intro q _ hq; simp [hq]
  · simp

theorem resolv_mul_goeDir_mul_apply (G : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (σ : ℝ)
    (j : Fin M) (a b : Fin m) (u y : Fin M × Fin m) :
    (G * (goeDir m M σ (j, a, b)).map ((↑) : ℝ → ℂ) * G) u y =
      ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) * (G u (j, a) * G (j, b) y + G u (j, b) * G (j, a) y) := by
  simp only [mul_apply, goeDir_map_apply]
  have h1 := sum_sum_mul_ite_and G (j, a) (j, b) u y
  have h2 := sum_sum_mul_ite_and G (j, b) (j, a) u y
  have e : ∀ q, (∑ p, G u p * (((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
      ((if p = (j, a) ∧ q = (j, b) then 1 else 0) + (if p = (j, b) ∧ q = (j, a) then 1 else 0)))) *
      G q y = ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        ((∑ p, G u p * (if p = (j, a) ∧ q = (j, b) then (1 : ℂ) else 0)) * G q y +
         (∑ p, G u p * (if p = (j, b) ∧ q = (j, a) then (1 : ℂ) else 0)) * G q y) := by
    intro q
    rw [← add_mul, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [Finset.sum_congr rfl fun q _ => e q, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]

/-- `((σ ⊕_j G_j) G)_{(j,a),y} = ∑_b σ (2m)^{-1/2} (ζ_{jab} + ζ_{jba}) G_{(j,b),y}`. -/
theorem blockDiagM_goe_mul_apply (σ : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ)
    (G : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (x y : Fin M × Fin m) :
    ((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) * G) x y =
      ∑ b, ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        (((ζ (x.1, x.2, b) : ℂ) + ζ (x.1, b, x.2)) * G (x.1, b) y) := by
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, blockDiagM, goeBlocks, of_apply,
      smul_eq_mul]
    rw [if_pos trivial]
    push_cast
    ring
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [blockDiagM, Ne.symm hj']
  · simp

theorem blockDiagPart_mul_apply (G H : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ)
    (x y : Fin M × Fin m) : (blockDiagPart G * H) x y = ∑ b, G x (x.1, b) * H (x.1, b) y := by
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · simp [blockDiagPart]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [blockDiagPart, Ne.symm hj']
  · simp

theorem blockTrace_mul_add_blockDiagPart_mul (G : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ)
    (σ : ℝ) (x y : Fin M × Fin m) :
    (σ : ℂ) ^ 2 * (blockTrace G x.1 * G x y) + (σ : ℂ) ^ 2 / m * (blockDiagPart G * G) x y =
      (σ : ℂ) ^ 2 / m * ∑ b, (G x (x.1, b) * G (x.1, b) y + G (x.1, b) (x.1, b) * G x y) := by
  rw [blockDiagPart_mul_apply, blockTrace, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring


theorem resolvGOE_apply_comm (σ t : ℝ) (z : ℂ) (ζ : Fin M × Fin m × Fin m → ℝ)
    (x y : Fin M × Fin m) : resolvGOE m M σ t z ζ y x = resolvGOE m M σ t z ζ x y :=
  resolv_apply_comm (blockA_goeBlocks_isHermitian σ t ζ) z x y

theorem integrable_resolvGOE_apply (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (p q : Fin M × Fin m) :
    Integrable (fun ζ => resolvGOE m M σ t z ζ p q) (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_of_continuous_bdd (continuous_resolvGOE_apply σ t hz p q)
    (fun ζ => norm_resolvGOE_apply_le σ t hz ζ p q)

theorem integrable_resolvGOE_mul_apply (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (p q p' q' : Fin M × Fin m) :
    Integrable (fun ζ => resolvGOE m M σ t z ζ p q * resolvGOE m M σ t z ζ p' q')
      (stdCoord (Fin M × Fin m × Fin m)) := by
  refine integrable_of_continuous_bdd
    ((continuous_resolvGOE_apply σ t hz p q).mul (continuous_resolvGOE_apply σ t hz p' q'))
    (C := 1 / z.im * (1 / z.im)) (fun ζ => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_resolvGOE_apply_le σ t hz ζ p q) (norm_resolvGOE_apply_le σ t hz ζ p' q')
    (norm_nonneg _) (by have := hz; positivity)

theorem integrable_coord_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (k : Fin M × Fin m × Fin m) (p q : Fin M × Fin m) :
    Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ => (ζ k : ℂ) * resolvGOE m M σ t z ζ p q)
      (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_coord_mul_of_continuous_bdd k (continuous_resolvGOE_apply σ t hz p q)
    (fun ζ => norm_resolvGOE_apply_le σ t hz ζ p q)

theorem integrable_blockTrace_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M)
    (x y : Fin M × Fin m) :
    Integrable (fun ζ => blockTrace (resolvGOE m M σ t z ζ) j * resolvGOE m M σ t z ζ x y)
      (stdCoord (Fin M × Fin m × Fin m)) := by
  have e : (fun ζ => blockTrace (resolvGOE m M σ t z ζ) j * resolvGOE m M σ t z ζ x y) =
      fun ζ => (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) * resolvGOE m M σ t z ζ x y := by
    funext ζ; rw [blockTrace, mul_assoc, Finset.sum_mul]
  rw [e]
  exact (integrable_finsetSum _ fun b _ => integrable_resolvGOE_mul_apply σ t hz _ _ _ _).const_mul _

theorem integrable_blockDiagPart_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (x y : Fin M × Fin m) :
    Integrable (fun ζ => (blockDiagPart (resolvGOE m M σ t z ζ) * resolvGOE m M σ t z ζ) x y)
      (stdCoord (Fin M × Fin m × Fin m)) := by
  simp_rw [blockDiagPart_mul_apply]
  exact integrable_finsetSum _ fun b _ => integrable_resolvGOE_mul_apply σ t hz _ _ _ _

/-- The left side of RM2 as a sum of `E[ζ_k G]`. -/
theorem integral_blockDiagM_goe_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M)
    (a : Fin m) (y : Fin M × Fin m) :
    ∫ ζ, ((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) * resolvGOE m M σ t z ζ) (j, a) y
        ∂stdCoord (Fin M × Fin m × Fin m) =
      ∑ b, ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        (∫ ζ, (ζ (j, a, b) : ℂ) * resolvGOE m M σ t z ζ (j, b) y ∂stdCoord (Fin M × Fin m × Fin m) +
          ∫ ζ, (ζ (j, b, a) : ℂ) * resolvGOE m M σ t z ζ (j, b) y
            ∂stdCoord (Fin M × Fin m × Fin m)) := by
  simp_rw [blockDiagM_goe_mul_apply]
  have hI : ∀ b : Fin m, Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ =>
      ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) * (((ζ (j, a, b) : ℂ) + ζ (j, b, a)) *
        resolvGOE m M σ t z ζ (j, b) y)) (stdCoord (Fin M × Fin m × Fin m)) := fun b => by
    refine (((integrable_coord_mul_resolvGOE σ t hz (j, a, b) (j, b) y).add
      (integrable_coord_mul_resolvGOE σ t hz (j, b, a) (j, b) y)).const_mul
        ((σ / Real.sqrt (2 * m) : ℝ) : ℂ)).congr (ae_of_all _ fun ζ => ?_)
    simp only [Pi.add_apply]; ring
  rw [integral_finsetSum Finset.univ (fun b _ => hI b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, ← integral_add (integrable_coord_mul_resolvGOE σ t hz _ _ _)
    (integrable_coord_mul_resolvGOE σ t hz _ _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only
  ring

/-- The pair of coordinates `(j,a,b)`, `(j,b,a)` by the Stein identity. -/
theorem integral_coord_pair_mul_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M)
    (a b : Fin m) (y : Fin M × Fin m) :
    ∫ ζ, (ζ (j, a, b) : ℂ) * resolvGOE m M σ t z ζ (j, b) y ∂stdCoord (Fin M × Fin m × Fin m) +
        ∫ ζ, (ζ (j, b, a) : ℂ) * resolvGOE m M σ t z ζ (j, b) y ∂stdCoord (Fin M × Fin m × Fin m) =
      2 * ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        ∫ ζ, (resolvGOE m M σ t z ζ (j, a) (j, b) * resolvGOE m M σ t z ζ (j, b) y +
          resolvGOE m M σ t z ζ (j, b) (j, b) * resolvGOE m M σ t z ζ (j, a) y)
          ∂stdCoord (Fin M × Fin m × Fin m) := by
  rw [integral_coord_mul_resolvGOE σ t hz (j, a, b), integral_coord_mul_resolvGOE σ t hz (j, b, a)]
  have e1 : ∫ ζ, (resolvGOE m M σ t z ζ * (goeDir m M σ (j, a, b)).map ((↑) : ℝ → ℂ) *
      resolvGOE m M σ t z ζ) (j, b) y ∂stdCoord (Fin M × Fin m × Fin m) =
      ∫ ζ, ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        (resolvGOE m M σ t z ζ (j, a) (j, b) * resolvGOE m M σ t z ζ (j, b) y +
          resolvGOE m M σ t z ζ (j, b) (j, b) * resolvGOE m M σ t z ζ (j, a) y)
        ∂stdCoord (Fin M × Fin m × Fin m) := by
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only
    rw [resolv_mul_goeDir_mul_apply, resolvGOE_apply_comm σ t z ζ (j, a) (j, b)]
  have e2 : ∫ ζ, (resolvGOE m M σ t z ζ * (goeDir m M σ (j, b, a)).map ((↑) : ℝ → ℂ) *
      resolvGOE m M σ t z ζ) (j, b) y ∂stdCoord (Fin M × Fin m × Fin m) =
      ∫ ζ, ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) *
        (resolvGOE m M σ t z ζ (j, a) (j, b) * resolvGOE m M σ t z ζ (j, b) y +
          resolvGOE m M σ t z ζ (j, b) (j, b) * resolvGOE m M σ t z ζ (j, a) y)
        ∂stdCoord (Fin M × Fin m × Fin m) := by
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only
    rw [resolv_mul_goeDir_mul_apply, resolvGOE_apply_comm σ t z ζ (j, a) (j, b)]
    ring
  rw [e1, e2, integral_const_mul]
  ring

/-- The right side of RM2 as `(σ²/m) ∑_b E[G_{x,(j,b)} G_{(j,b),y} + G_{(j,b),(j,b)} G_xy]`. -/
theorem integral_rhs_stein_goe (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (x y : Fin M × Fin m) :
    (σ : ℂ) ^ 2 * ∫ ζ, blockTrace (resolvGOE m M σ t z ζ) x.1 * resolvGOE m M σ t z ζ x y
          ∂stdCoord (Fin M × Fin m × Fin m) +
        (σ : ℂ) ^ 2 / m * ∫ ζ, (blockDiagPart (resolvGOE m M σ t z ζ) * resolvGOE m M σ t z ζ) x y
          ∂stdCoord (Fin M × Fin m × Fin m) =
      (σ : ℂ) ^ 2 / m * ∑ b, ∫ ζ, (resolvGOE m M σ t z ζ x (x.1, b) *
          resolvGOE m M σ t z ζ (x.1, b) y +
        resolvGOE m M σ t z ζ (x.1, b) (x.1, b) * resolvGOE m M σ t z ζ x y)
          ∂stdCoord (Fin M × Fin m × Fin m) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_blockTrace_mul_resolvGOE σ t hz _ _ _).const_mul _)
      ((integrable_blockDiagPart_mul_resolvGOE σ t hz _ _).const_mul _)]
  simp_rw [blockTrace_mul_add_blockDiagPart_mul]
  have hI : ∀ b : Fin m, Integrable (fun ζ => resolvGOE m M σ t z ζ x (x.1, b) *
      resolvGOE m M σ t z ζ (x.1, b) y +
        resolvGOE m M σ t z ζ (x.1, b) (x.1, b) * resolvGOE m M σ t z ζ x y)
      (stdCoord (Fin M × Fin m × Fin m)) := fun b =>
    (integrable_resolvGOE_mul_apply σ t hz _ _ _ _).add (integrable_resolvGOE_mul_apply σ t hz _ _ _ _)
  rw [integral_const_mul, integral_finsetSum _ (fun b _ => hI b)]

theorem two_mul_sq_ofReal_div_sqrt (σ : ℝ) {m : ℕ} (hm : 0 < m) :
    ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) * (2 * ((σ / Real.sqrt (2 * m) : ℝ) : ℂ)) =
      (σ : ℂ) ^ 2 / m := by
  have h2m : (0 : ℝ) < 2 * m := by positivity
  have h : (σ / Real.sqrt (2 * m)) ^ 2 = σ ^ 2 / (2 * m) := by
    rw [div_pow, Real.sq_sqrt h2m.le]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  calc ((σ / Real.sqrt (2 * m) : ℝ) : ℂ) * (2 * ((σ / Real.sqrt (2 * m) : ℝ) : ℂ))
      = 2 * (((σ / Real.sqrt (2 * m)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = (σ : ℂ) ^ 2 / m := by rw [h]; push_cast; field_simp

/-- **RM2 (Stein identity for GOE blocks)**, entrywise:
`E[(σ W G)_xy] = σ² E[g_{x.1} G_xy] + (σ²/m) E[(Bd(G) G)_xy]`, where `W = ⊕_j G_j` (`goeBlocks`),
`G = (z − A)⁻¹` (`resolvGOE`), `g_j` = `blockTrace G j` and `Bd(G)` = `blockDiagPart G`. -/
theorem stein_goe_block (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (x y : Fin M × Fin m) :
    ∫ ζ, ((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) * resolvGOE m M σ t z ζ) x y
        ∂stdCoord (Fin M × Fin m × Fin m) =
      (σ : ℂ) ^ 2 * ∫ ζ, blockTrace (resolvGOE m M σ t z ζ) x.1 * resolvGOE m M σ t z ζ x y
          ∂stdCoord (Fin M × Fin m × Fin m) +
        (σ : ℂ) ^ 2 / m * ∫ ζ, (blockDiagPart (resolvGOE m M σ t z ζ) * resolvGOE m M σ t z ζ) x y
          ∂stdCoord (Fin M × Fin m × Fin m) := by
  have hm : 0 < m := Fin.pos x.2
  rw [integral_rhs_stein_goe σ t hz x y]
  obtain ⟨j, a⟩ := x
  rw [integral_blockDiagM_goe_mul_resolvGOE σ t hz j a y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_coord_pair_mul_resolvGOE σ t hz j a b y, ← two_mul_sq_ofReal_div_sqrt σ hm]
  ring

/-! ### RM2 in resolvent form (the input of the approximate Dyson equation) -/

theorem lapKron_map_mul_apply (G : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (x y : Fin M × Fin m) :
    ((lapKron m M).map ((↑) : ℝ → ℂ) * G) x y = ∑ j', (cycleLap M x.1 j' : ℂ) * G (j', x.2) y := by
  rw [mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single x.2]
  · simp [lapKron]
  · intro b _ hb
    simp [lapKron, Ne.symm hb]
  · simp

/-- `(σ W) G = z G + t (L ⊗ I) G − I`, from `(z − A) G = I` and `A = σ W − t L ⊗ I`. -/
theorem blockDiagM_goe_mul_resolvGOE_eq (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) :
    (σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) * resolvGOE m M σ t z ζ =
      z • resolvGOE m M σ t z ζ +
        (t : ℂ) • ((lapKron m M).map ((↑) : ℝ → ℂ) * resolvGOE m M σ t z ζ) - 1 := by
  have h := zSubC_mul_resolv (blockA_goeBlocks_isHermitian σ t ζ) hz
  have e : (σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) =
      z • (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) + (t : ℂ) • (lapKron m M).map ((↑) : ℝ → ℂ) -
        zSubC (blockA m M σ t (goeBlocks m M ζ)) z := by
    rw [zSubC, blockA_eq_sub]
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [e, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  unfold resolvGOE
  rw [h]

/-- **RM2, resolvent form**: with `D = −tL`,
`((z − D ⊗ I) E G − I)_xy = σ² E[g_{x.1} G_xy] + (σ²/m) E[(Bd(G) G)_xy]`, written out:
`z E[G_xy] − δ_xy + t ∑_{j'} L_{x.1 j'} E[G_{(j',x.2),y}] = …`. -/
theorem integral_resolvGOE_dyson (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (x y : Fin M × Fin m) :
    z * ∫ ζ, resolvGOE m M σ t z ζ x y ∂stdCoord (Fin M × Fin m × Fin m) -
        (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) x y +
        (t : ℂ) * ∑ j', (cycleLap M x.1 j' : ℂ) *
          ∫ ζ, resolvGOE m M σ t z ζ (j', x.2) y ∂stdCoord (Fin M × Fin m × Fin m) =
      (σ : ℂ) ^ 2 * ∫ ζ, blockTrace (resolvGOE m M σ t z ζ) x.1 * resolvGOE m M σ t z ζ x y
          ∂stdCoord (Fin M × Fin m × Fin m) +
        (σ : ℂ) ^ 2 / m * ∫ ζ, (blockDiagPart (resolvGOE m M σ t z ζ) * resolvGOE m M σ t z ζ) x y
          ∂stdCoord (Fin M × Fin m × Fin m) := by
  rw [← stein_goe_block σ t hz x y]
  have hpt : ∀ ζ, ((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) *
      resolvGOE m M σ t z ζ) x y = (z * resolvGOE m M σ t z ζ x y +
        (t : ℂ) * ∑ j', (cycleLap M x.1 j' : ℂ) * resolvGOE m M σ t z ζ (j', x.2) y) -
        (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) x y := fun ζ => by
    rw [blockDiagM_goe_mul_resolvGOE_eq σ t hz ζ, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, lapKron_map_mul_apply, smul_eq_mul, smul_eq_mul]
  simp_rw [hpt]
  have hI1 : Integrable (fun ζ => z * resolvGOE m M σ t z ζ x y) (stdCoord (Fin M × Fin m × Fin m)) :=
    (integrable_resolvGOE_apply σ t hz x y).const_mul z
  have hI2 : ∀ j' : Fin M, Integrable (fun ζ => (cycleLap M x.1 j' : ℂ) *
      resolvGOE m M σ t z ζ (j', x.2) y) (stdCoord (Fin M × Fin m × Fin m)) := fun j' =>
    (integrable_resolvGOE_apply σ t hz _ y).const_mul _
  have hI3 : Integrable (fun ζ => (t : ℂ) * ∑ j', (cycleLap M x.1 j' : ℂ) *
      resolvGOE m M σ t z ζ (j', x.2) y) (stdCoord (Fin M × Fin m × Fin m)) :=
    (integrable_finsetSum _ fun j' _ => hI2 j').const_mul _
  have hI12 : Integrable (fun ζ => z * resolvGOE m M σ t z ζ x y + (t : ℂ) * ∑ j',
      (cycleLap M x.1 j' : ℂ) * resolvGOE m M σ t z ζ (j', x.2) y)
      (stdCoord (Fin M × Fin m × Fin m)) := hI1.add hI3
  rw [integral_sub hI12 (integrable_const _), integral_add hI1 hI3, integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun j' _ => hI2 j')]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-! ### The block traces `g_j` -/

theorem norm_blockTrace_resolvGOE_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) (j : Fin M) :
    ‖blockTrace (resolvGOE m M σ t z ζ) j‖ ≤ 1 / z.im := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [blockTrace]; positivity
  rw [blockTrace, norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)‖ ≤ m * (1 / z.im) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖resolvGOE m M σ t z ζ (j, b) (j, b)‖ ≤ ∑ _b : Fin m, 1 / z.im :=
          Finset.sum_le_sum fun b _ => norm_resolvGOE_apply_le σ t hz ζ _ _
      _ = m * (1 / z.im) := by simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (m : ℝ)⁻¹ * ‖∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)‖ ≤ (m : ℝ)⁻¹ * (m * (1 / z.im)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / z.im := by field_simp

theorem continuous_blockTrace_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Continuous fun ζ => blockTrace (resolvGOE m M σ t z ζ) j := by
  unfold blockTrace
  exact continuous_const.mul (continuous_finsetSum _ fun b _ => continuous_resolvGOE_apply σ t hz _ _)

theorem integrable_blockTrace_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Integrable (fun ζ => blockTrace (resolvGOE m M σ t z ζ) j) (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_of_continuous_bdd (continuous_blockTrace_resolvGOE σ t hz j)
    (fun ζ => norm_blockTrace_resolvGOE_le σ t hz ζ j)

theorem im_blockTrace_resolvGOE_nonpos (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) (j : Fin M) : (blockTrace (resolvGOE m M σ t z ζ) j).im ≤ 0 := by
  have e : ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [blockTrace, e, Complex.im_ofReal_mul, Complex.im_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun b _ =>
    im_resolv_apply_self_nonpos (blockA_goeBlocks_isHermitian σ t ζ) hz _)

/-- `Im E[g_j] ≤ 0` (so `Im (z − σ² E g_j) ≥ Im z`). -/
theorem im_integral_blockTrace_resolvGOE_nonpos (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    (∫ ζ, blockTrace (resolvGOE m M σ t z ζ) j ∂stdCoord (Fin M × Fin m × Fin m)).im ≤ 0 := by
  have h := integral_im (integrable_blockTrace_resolvGOE (m := m) σ t hz j)
  simp only [RCLike.im_to_complex] at h
  rw [← h]
  exact integral_nonpos fun ζ => im_blockTrace_resolvGOE_nonpos σ t hz ζ j

/-- `Im w ≥ Im z` for `w = z − σ² s` when `Im s ≤ 0` (RM1: `Im w ≥ η`). -/
theorem im_le_im_sub_sq_mul {z s : ℂ} (σ : ℝ) (hs : s.im ≤ 0) : z.im ≤ (z - (σ : ℂ) ^ 2 * s).im := by
  have e : ((σ : ℂ) ^ 2 * s).im = σ ^ 2 * s.im := by
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rw [Complex.sub_im, e]
  nlinarith [sq_nonneg σ]

theorem integrable_trace_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ζ => (resolvGOE m M σ t z ζ).trace) (stdCoord (Fin M × Fin m × Fin m)) := by
  simp only [trace, diag]
  exact integrable_finsetSum _ fun x _ => integrable_resolvGOE_apply σ t hz x x

/-- `Im E[tr G] ≤ 0`. -/
theorem im_integral_trace_resolvGOE_nonpos (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (∫ ζ, (resolvGOE m M σ t z ζ).trace ∂stdCoord (Fin M × Fin m × Fin m)).im ≤ 0 := by
  have h := integral_im (integrable_trace_resolvGOE (m := m) (M := M) σ t hz)
  simp only [RCLike.im_to_complex] at h
  rw [← h]
  exact integral_nonpos fun ζ => im_trace_resolv_nonpos (blockA_goeBlocks_isHermitian σ t ζ) hz

end GOE

/-- **RM2, integrand form** — literally the body of H5b's early-start `SteinGOEStmt`
(`planning/drafts/P-LS-H5/H5b_Dyson.lean`), so that `SteinGOEStmt` is discharged by this term. -/
theorem stein_goe_block_integral_form : ∀ (m M : ℕ) (σ t : ℝ) (z : ℂ), 0 < m → 0 < z.im →
    ∀ x y : Fin M × Fin m,
    ∫ ζ, (((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ)) * resolvGOE m M σ t z ζ) x y
        ∂stdCoord (Fin M × Fin m × Fin m)
      = ∫ ζ, ((σ : ℂ) ^ 2 * (((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (x.1, b) (x.1, b))
              * resolvGOE m M σ t z ζ x y)
            + (σ : ℂ) ^ 2 / m * ∑ b, resolvGOE m M σ t z ζ x (x.1, b) * resolvGOE m M σ t z ζ (x.1, b) y)
        ∂stdCoord (Fin M × Fin m × Fin m) := by
  intro m M σ t z _ hz x y
  rw [stein_goe_block σ t hz x y, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_blockTrace_mul_resolvGOE σ t hz _ _ _).const_mul _)
      ((integrable_blockDiagPart_mul_resolvGOE σ t hz _ _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [blockTrace, blockDiagPart_mul_apply]

end LFPPSmallDisorder
