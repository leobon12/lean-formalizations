import NonposCharge.Proofs.S08MeanGra
import NonposCharge.Proofs.S08MeanGm

/-!
# Proposition 8.5 (`prop:conc`), part 8: the density `𝖬`

`Mk u f q = ξ ∫ k_{0,n,z+u}(q) ν(f)(dz)`, `ν(f) = 1{g_κ < cap} θ_{G_ι}`. `grad_Mk`: the gradient of `x ↦ g_κ(τ_u(h + ⟨V x, k⟩))` in terms of `Mk`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)

/-- `𝖬` -/
def Mk (u : Space d) (f : Fld d) (q : ℝ × Space d) : ℝ :=
  pick S ξ η a M G k (fun l => ξ * ((Jr S ξ η a M f (G l))⁻¹ * gm K ξ a M.n (G l) u f q)) f

variable {S ξ η a M G k}

theorem measurableSet_sel (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (l : ℕ) : MeasurableSet (sel S ξ η a M G k l) := by
  have h1 := (continuous_gk (S := S) (η := η) (a := a) (k := k) hξ hM hG).measurable
  have h2 := (continuous_Fr (S := S) (η := η) (a := a) (k := k) hξ hM hG).measurable
  have h3 := fun l => (continuous_Jr (S := S) (η := η) (a := a) hξ hM (hG l)).measurable
  have h4 : sel S ξ η a M G k l = {f | gk S ξ η a M G k f < cap S ξ η M} ∩ ({f | Jr S ξ η a M f (G l) = Fr S ξ η a M G k f} ∩
      ⋂ l' ∈ Finset.range l, {f | Jr S ξ η a M f (G l') = Fr S ξ η a M G k f}ᶜ) := by
    ext f; simp [sel]
  rw [h4]
  exact (measurableSet_lt h1 measurable_const).inter ((measurableSet_eq_fun (h3 l) h2).inter
    (Finset.measurableSet_biInter _ fun l' _ => (measurableSet_eq_fun (h3 l') h2).compl))

theorem measurable_Mk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) :
    Measurable fun p : (Space d × Fld d) × (ℝ × Space d) => Mk S ξ η a M G k p.1.1 p.1.2 p.2 := by
  unfold Mk pick
  refine Finset.measurable_fun_sum _ fun l _ => ?_
  have h1 : Measurable fun p : (Space d × Fld d) × (ℝ × Space d) => p.1.2 := measurable_fst.snd
  have h2 := (((continuous_Jr (S := S) (η := η) (a := a) hξ hM (hG l)).measurable.comp h1).inv.mul (measurable_gm K ξ a M.n (hG l))).const_mul ξ
  exact h2.indicator (h1 (measurableSet_sel (S := S) (η := η) (a := a) (k := k) hξ hM hG l))

theorem Mk_nonneg (hξ : 0 < ξ) (u : Space d) (f : Fld d) (q : ℝ × Space d) : 0 ≤ Mk S ξ η a M G k u f q := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, h⟩ | ⟨-, h⟩
  · rw [Mk, h]; exact mul_nonneg hξ.le (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (gm_nonneg _ _ _ _))
  · rw [Mk, h]

theorem lr_le_Jr (hξ : 0 < ξ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : lr ξ a M.n f A ≤ Jr S ξ η a M f A := by
  rw [Jr_eq hξ f hA]; linarith [mk_nonneg (S := S) (η := η) (M := M) hξ f A]

theorem Mk_le (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z q, bk K M.n z q ≤ B) (u : Space d) (f : Fld d) (q : ℝ × Space d) :
    Mk S ξ η a M G k u f q ≤ ξ * B := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, h⟩ | ⟨-, h⟩
  · rw [Mk, h]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    rw [inv_mul_le_iff₀ (Jr_pos hξ hM f (hG l))]
    exact (gm_le hB (hG l) u f q).trans (mul_le_mul_of_nonneg_right (lr_le_Jr hξ f (hG l)) hB0)
  · rw [Mk, h]; positivity

theorem Mk_region {R : ℝ} (hR : IsKernelRadius K R) (hG : ∀ l, G l ∈ segGraphs d) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) (f : Fld d)
    {q : ℝ × Space d} (hq : q ∉ region d M.n R) : Mk S ξ η a M G k u f q = 0 := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, h⟩ | ⟨-, h⟩
  · rw [Mk, h, gm_region hR (hG l) hu f hq, mul_zero, mul_zero]
  · rw [Mk, h]

theorem integral_Mk {R : ℝ} (hR : IsKernelRadius K R) (hG : ∀ l, G l ∈ segGraphs d) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) (f : Fld d) (v : WhiteNoiseIndex d) :
    ∫ q, Mk S ξ η a M G k u f q * v q = pick S ξ η a M G k (fun l => (Jr S ξ η a M f (G l))⁻¹ * dlen K ξ a M.n f (G l) (tr u v)) f := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, h⟩ | ⟨-, h⟩
  · simp only [Mk, h]
    rw [← integral_gm hR (hG l) hu f v, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    ring
  · simp only [Mk, h, zero_mul, integral_zero]

omit [NeZero d] in
theorem dlen_sum (n : ℕ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) {N : ℕ} (y : Fin N → ℝ) (v : Fin N → WhiteNoiseIndex d) :
    dlen K ξ a n f A (∑ i, y i • v i) = ∑ i, y i * dlen K ξ a n f A (v i) := by
  simp only [dlen, sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← integral_const_mul (y i)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  · refine ((integrableOn_dlen K ξ a n f hA (v i)).const_mul (y i)).congr (ae_of_all _ fun x => ?_)
    ring

/-- `x ↦ ∑ x_i e_i` -/
def Vb {N : ℕ} (e : Fin N → WhiteNoiseIndex d) : GSpace N →L[ℝ] WhiteNoiseIndex d := ∑ i, (EuclideanSpace.proj i : GSpace N →L[ℝ] ℝ).smulRight (e i)

omit [NeZero d] in
theorem Vb_apply {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (x : GSpace N) : Vb e x = ∑ i, x i • e i := by
  simp [Vb]

omit [NeZero d] in
theorem norm_Vb {N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) (x : GSpace N) : ‖Vb e x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Vb_apply, ← real_inner_self_eq_norm_sq, he.inner_sum, EuclideanSpace.real_norm_sq_eq]
  simp [sq]

/-- **The gradient of `g_κ(τ_u W)` in the coordinates.** -/
theorem grad_Mk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {c : ℝ} (hc : 0 < c)
    (hmk : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d) (A : Set (Space d)), mk S ξ η M (h + kf K v) A ≤ Real.exp (c * M.lam * ‖v - v'‖) * mk S ξ η M (h + kf K v') A)
    {R : ℝ} (hR : IsKernelRadius K R) {N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) (h : Fld d) (x : GSpace N)
    (hd : DifferentiableAt ℝ (fun x => gk S ξ η a M G k (sh u (h + kf K (Vb e x)))) x) (y : GSpace N) :
    |fderiv ℝ (fun x => gk S ξ η a M G k (sh u (h + kf K (Vb e x)))) x y - ∑ i, y i * ∫ q, Mk S ξ η a M G k u (sh u (h + kf K (Vb e x))) q * e i q| ≤ c * M.lam * ‖y‖ := by
  set V' : GSpace N →L[ℝ] WhiteNoiseIndex d := ((tr u).toContinuousLinearEquiv : WhiteNoiseIndex d →L[ℝ] WhiteNoiseIndex d).comp (Vb e) with hV'
  have hV : ∀ x, V' x = tr u (Vb e x) := fun x => rfl
  have h1 : (fun x => gk S ξ η a M G k (sh u (h + kf K (Vb e x)))) = fun x => gk S ξ η a M G k (sh u h + kf K (V' x)) := by
    funext x; rw [sh_add_kf, hV]
  have h2 := sh_add_kf K u h (Vb e x)
  rw [h1] at hd ⊢
  have h3 := fderiv_gk (S := S) (η := η) (a := a) (G := G) (k := k) hξ hM hG hc hmk V' (sh u h) x hd y
  rw [← hV] at h2
  rw [h2]
  rw [show ‖V' y‖ = ‖y‖ by rw [hV, LinearIsometryEquiv.norm_map, norm_Vb he]] at h3
  convert h3 using 3
  set f := sh u h + kf K (V' x)
  simp only [integral_Mk hR hG hu f]
  have h4 : V' y = ∑ i, y i • tr u (e i) := by rw [hV, Vb_apply, map_sum]; simp only [map_smul]
  rw [h4]
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, hp⟩ | ⟨-, hp⟩
  · simp only [hp]
    rw [dlen_sum _ _ (hG l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [hp, mul_zero, Finset.sum_const_zero]

end NonposCharge.Proofs.Mean
