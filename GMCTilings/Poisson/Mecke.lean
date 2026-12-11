import GMCTilings.Poisson.Unique

/-!
# The Mecke formula for a finite intensity

For a finite intensity `M`, with `L = finiteLaw M`, and a measurable `F ≥ 0`:

* `lintegral_mecke`: `E ∫ F(x, N) N(dx) = ∫ E F(x, N + δ_x) M(dx)`;
* `lintegral_mecke_two`: for `F` vanishing on the diagonal, `E ∫∫ F(x, y, N) N(dy) N(dx) = ∫∫ E F(x, y, N + δ_x + δ_y) M(dy) M(dx)`.
  The double integral against `N ⊗ N` of a function vanishing on the diagonal is the sum over ordered pairs of distinct atoms; this is
  the two-point formula of T3 (4.3) and T7 (Lemma 7.9).

The map `N ↦ ∫ F(x, N) N(dx)` need not be measurable on all of `Measure X`, whose elements can fail to be s-finite. It is measurable on
finite measures, which carry `L`: this is `finPart`, a measurable s-finite kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

section FinPart

open Classical in
/-- `N` if `N` is finite, and `0` otherwise. -/
noncomputable def finPart (N : Config X) : Config X := if N univ ≠ ⊤ then N else 0

lemma finPart_of_ne_top {N : Config X} (h : N univ ≠ ⊤) : finPart N = N := by simp [finPart, h]

lemma finPart_of_eq_top {N : Config X} (h : N univ = ⊤) : finPart N = 0 := by simp [finPart, h]

lemma measurableSet_univ_ne_top : MeasurableSet {N : Config X | N univ ≠ ⊤} :=
  (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ⊤).compl

lemma measurable_finPart : Measurable (finPart : Config X → Config X) := by
  classical
  exact Measurable.ite measurableSet_univ_ne_top measurable_id measurable_const

open Classical in
/-- The slice of `finPart` where the mass lies in `[m, m + 1)`. -/
noncomputable def finSlice (m : ℕ) : Kernel (Config X) X where
  toFun N := if N univ ∈ Ico (m : ℝ≥0∞) (m + 1) then N else 0
  measurable' := Measurable.ite ((Measure.measurable_coe MeasurableSet.univ) measurableSet_Ico) measurable_id measurable_const

open Classical in
lemma finSlice_apply (m : ℕ) (N : Config X) :
    finSlice m N = if N univ ∈ Ico (m : ℝ≥0∞) (m + 1) then N else 0 := rfl

instance isFiniteKernel_finSlice (m : ℕ) : IsFiniteKernel (finSlice (X := X) m) := by
  classical
  refine ⟨⟨m + 1, by finiteness, fun N => ?_⟩⟩
  rw [finSlice_apply]
  split_ifs with h
  · exact h.2.le
  · simp

/-- `finPart` as a kernel. -/
noncomputable def finPartKernel : Kernel (Config X) X := ⟨finPart, measurable_finPart⟩

instance isSFiniteKernel_finPartKernel : IsSFiniteKernel (finPartKernel (X := X)) := by
  have heq : finPartKernel (X := X) = Kernel.sum (fun m : ℕ => finSlice m) := by
    ext N s hs
    rw [Kernel.sum_apply' _ _ hs]
    show finPart N s = _
    by_cases hN : N univ = ⊤
    · rw [finPart_of_eq_top hN]
      have : ∀ m : ℕ, finSlice (X := X) m N = 0 := fun m => by
        rw [finSlice_apply, ite_eq_right]
        simp [hN]
      simp [this]
    · rw [finPart_of_ne_top hN]
      set m := ⌊(N univ).toNNReal⌋₊ with hm
      have hmem : N univ ∈ Ico (m : ℝ≥0∞) (m + 1) := by
        have h1 := Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (N univ).toNNReal)
        have h2 := Nat.lt_floor_add_one (N univ).toNNReal
        have hc : ((N univ).toNNReal : ℝ≥0∞) = N univ := ENNReal.coe_toNNReal hN
        constructor
        · rw [← hc]
          exact_mod_cast h1
        · rw [← hc]
          exact_mod_cast h2
      rw [tsum_eq_single m]
      · rw [finSlice_apply, ite_eq_left hmem]
      · intro k hk
        have hnot : N univ ∉ Ico (k : ℝ≥0∞) (k + 1) := by
          intro hk'
          apply hk
          have hlt₁ : (m : ℝ≥0∞) < k + 1 := lt_of_le_of_lt hmem.1 hk'.2
          have hlt₂ : (k : ℝ≥0∞) < m + 1 := lt_of_le_of_lt hk'.1 hmem.2
          have h₁ : m < k + 1 := by exact_mod_cast hlt₁
          have h₂ : k < m + 1 := by exact_mod_cast hlt₂
          omega
        rw [finSlice_apply, ite_eq_right hnot]
        simp
  rw [heq]
  infer_instance

/-- The integral against `N`, on finite configurations. -/
lemma measurable_lintegral_finPart {F : X → Config X → ℝ≥0∞} (hF : Measurable fun p : X × Config X => F p.1 p.2) :
    Measurable fun N : Config X => ∫⁻ x, F x N ∂finPart N :=
  Measurable.lintegral_kernel_prod_right' (κ := finPartKernel)
    (f := fun p : Config X × X => F p.2 p.1) (hF.comp measurable_swap)

/-- The same, with a measurable parameter. -/
lemma measurable_lintegral_finPart_param {Y : Type*} [MeasurableSpace Y] {F : Y → X → Config X → ℝ≥0∞}
    (hF : Measurable fun p : Y × X × Config X => F p.1 p.2.1 p.2.2) :
    Measurable fun p : Y × Config X => ∫⁻ x, F p.1 x p.2 ∂finPart p.2 := by
  have hk : Measurable fun q : (Y × Config X) × X => F q.1.1 q.2 q.1.2 :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact Measurable.lintegral_kernel_prod_right' (κ := finPartKernel.comap Prod.snd measurable_snd) hk

end FinPart

/-- Under `E_n`, a configuration is finite, of mass `n`. -/
lemma ae_janossy_univ_ne_top (M : Measure X) [IsFiniteMeasure M] (n : ℕ) : ∀ᵐ N ∂janossy M n, N univ ≠ ⊤ := by
  filter_upwards [ae_janossy_apply_eq M MeasurableSet.univ (by simp) n] with N hN
  rw [hN]
  exact ENNReal.natCast_ne_top n

lemma ae_finiteLaw_univ_ne_top (M : Measure X) [IsFiniteMeasure M] : ∀ᵐ N ∂finiteLaw M, N univ ≠ ⊤ :=
  ae_finiteLaw_of_forall M (ae_janossy_univ_ne_top M)

lemma add_dirac_univ_ne_top {N : Config X} (hN : N univ ≠ ⊤) (x : X) : (N + Measure.dirac x) univ ≠ ⊤ := by
  simp [Measure.add_apply, hN]

lemma measurable_add_dirac_left (x : X) : Measurable fun N : Config X => N + Measure.dirac x :=
  measurable_config_add_dirac.comp (measurable_id.prodMk measurable_const)

lemma lintegral_finPart_add_dirac {F : X → Config X → ℝ≥0∞} (hF : Measurable fun p : X × Config X => F p.1 p.2)
    {N : Config X} (hN : N univ ≠ ⊤) (y : X) :
    ∫⁻ x, F x (N + Measure.dirac y) ∂finPart (N + Measure.dirac y) =
      ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N + F y (N + Measure.dirac y) := by
  have hm : Measurable fun x : X => F x (N + Measure.dirac y) := hF.comp (measurable_id.prodMk measurable_const)
  rw [finPart_of_ne_top (add_dirac_univ_ne_top hN y), finPart_of_ne_top hN, lintegral_add_measure, lintegral_dirac' _ hm]

/-- The induction behind the Mecke formula: the term `n + 1` of the Janossy sum is the term `n` of the shifted one. -/
theorem lintegral_janossy_succ_mecke (M : Measure X) [IsFiniteMeasure M] (n : ℕ) {F : X → Config X → ℝ≥0∞}
    (hF : Measurable fun p : X × Config X => F p.1 p.2) :
    ∫⁻ N, ∫⁻ x, F x N ∂finPart N ∂janossy M (n + 1) = ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂janossy M n ∂M := by
  -- the shifted functions
  have hshift : Measurable fun p : X × X × Config X => F p.2.1 (p.2.2 + Measure.dirac p.1) :=
    hF.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_config_add_dirac.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  have hshift_y : ∀ y : X, Measurable fun p : X × Config X => F p.1 (p.2 + Measure.dirac y) := fun y =>
    hF.comp (measurable_fst.prodMk ((measurable_add_dirac_left y).comp measurable_snd))
  have hG := measurable_lintegral_finPart hF
  have hdiag : Measurable fun p : Config X × X => F p.2 (p.1 + Measure.dirac p.2) :=
    hF.comp (measurable_snd.prodMk measurable_config_add_dirac)
  have hdiagN : ∀ x : X, Measurable fun N : Config X => F x (N + Measure.dirac x) := fun x =>
    hF.comp (measurable_const.prodMk (measurable_add_dirac_left x))
  have hparam : Measurable fun p : X × Config X => ∫⁻ x, F x (p.2 + Measure.dirac p.1) ∂finPart p.2 :=
    measurable_lintegral_finPart_param (F := fun y x N => F x (N + Measure.dirac y)) hshift
  -- the first summand
  have hfirst : ∫⁻ y, ∫⁻ N, ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N ∂janossy M n ∂M =
      (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂janossy M n ∂M := by
    cases n with
    | zero =>
      have : ∀ y : X, ∫⁻ N, ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N ∂janossy M 0 = 0 := fun y => by
        rw [lintegral_janossy_zero M (measurable_lintegral_finPart (hshift_y y)), finPart_of_ne_top (by simp)]
        simp
      simp [this]
    | succ k =>
      have ih := fun y : X => lintegral_janossy_succ_mecke M k (F := fun x N => F x (N + Measure.dirac y)) (hshift_y y)
      simp_rw [ih]
      have h1 : AEMeasurable (Function.uncurry fun y x : X =>
          ∫⁻ N, F x (N + Measure.dirac x + Measure.dirac y) ∂janossy M k) (M.prod M) := by
        refine Measurable.aemeasurable ?_
        refine Measurable.lintegral_prod_right' (ν := janossy M k)
          (f := fun q : (X × X) × Config X => F q.1.2 (q.2 + Measure.dirac q.1.2 + Measure.dirac q.1.1)) ?_
        exact hF.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_config_add_dirac.comp
          ((measurable_config_add_dirac.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).prodMk
            (measurable_fst.comp measurable_fst))))
      have hmeasR : Measurable fun x : X => ∫⁻ N, F x (N + Measure.dirac x) ∂janossy M (k + 1) :=
        Measurable.lintegral_prod_right' (ν := janossy M (k + 1))
          (f := fun q : X × Config X => F q.1 (q.2 + Measure.dirac q.1))
          (hF.comp (measurable_fst.prodMk (measurable_config_add_dirac.comp (measurable_snd.prodMk measurable_fst))))
      rw [lintegral_lintegral_swap h1, ← lintegral_const_mul _ hmeasR]
      refine lintegral_congr fun x => ?_
      have h2 : AEMeasurable (Function.uncurry fun (y : X) (N : Config X) =>
          F x (N + Measure.dirac x + Measure.dirac y)) (M.prod (janossy M k)) := by
        refine Measurable.aemeasurable ?_
        exact hF.comp (measurable_const.prodMk (measurable_config_add_dirac.comp
          ((measurable_config_add_dirac.comp (measurable_snd.prodMk measurable_const)).prodMk measurable_fst)))
      rw [← lintegral_lintegral_add_dirac M k (hdiagN x), lintegral_lintegral_swap h2]
      refine lintegral_congr fun N => lintegral_congr fun y => ?_
      rw [add_right_comm]
  rw [lintegral_janossy_succ M n hG]
  have hae : ∫⁻ N, ∫⁻ y, ∫⁻ x, F x (N + Measure.dirac y) ∂finPart (N + Measure.dirac y) ∂M ∂janossy M n =
      ∫⁻ N, (∫⁻ y, ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N ∂M + ∫⁻ y, F y (N + Measure.dirac y) ∂M) ∂janossy M n := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_janossy_univ_ne_top M n] with N hN
    simp_rw [lintegral_finPart_add_dirac hF hN]
    rw [lintegral_add_left]
    exact hparam.comp (measurable_id.prodMk measurable_const)
  have hparamN : Measurable fun N : Config X => ∫⁻ y, ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N ∂M :=
    (hparam.comp measurable_swap).lintegral_prod_right'
  have hs1 : AEMeasurable (Function.uncurry fun (N : Config X) (y : X) => ∫⁻ x, F x (N + Measure.dirac y) ∂finPart N)
      ((janossy M n).prod M) := (hparam.comp measurable_swap).aemeasurable
  have hs2 : AEMeasurable (Function.uncurry fun (N : Config X) (y : X) => F y (N + Measure.dirac y))
      ((janossy M n).prod M) := hdiag.aemeasurable
  rw [hae, lintegral_add_left hparamN, lintegral_lintegral_swap hs1, hfirst, lintegral_lintegral_swap hs2, ← add_one_mul]
  have hcast : ((n + 1 : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) + 1 := by push_cast; rfl
  rw [← hcast, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- **The Mecke formula** for the finite law, on finite configurations. -/
theorem lintegral_mecke_finPart (M : Measure X) [IsFiniteMeasure M] {F : X → Config X → ℝ≥0∞}
    (hF : Measurable fun p : X × Config X => F p.1 p.2) :
    ∫⁻ N, ∫⁻ x, F x N ∂finPart N ∂finiteLaw M = ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂finiteLaw M ∂M := by
  simp only [lintegral_finiteLaw]
  have hdiagN : ∀ n : ℕ, Measurable fun x : X => ∫⁻ N, F x (N + Measure.dirac x) ∂janossy M n := fun n =>
    (hF.comp (measurable_fst.prodMk (measurable_config_add_dirac.comp
      (measurable_snd.prodMk measurable_fst)))).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum fun n => (hdiagN n).aemeasurable, tsum_eq_zero_add' ENNReal.summable]
  have h0 : ∫⁻ N, ∫⁻ x, F x N ∂finPart N ∂janossy M 0 = 0 := by
    rw [lintegral_janossy_zero M (measurable_lintegral_finPart hF), finPart_of_ne_top (by simp)]
    simp
  simp_rw [lintegral_janossy_succ_mecke M _ hF]
  rw [h0, zero_add]

/-- **The Mecke formula** for the finite law. -/
theorem lintegral_mecke (M : Measure X) [IsFiniteMeasure M] {F : X → Config X → ℝ≥0∞}
    (hF : Measurable fun p : X × Config X => F p.1 p.2) :
    ∫⁻ N, ∫⁻ x, F x N ∂N ∂finiteLaw M = ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂finiteLaw M ∂M := by
  rw [← lintegral_mecke_finPart M hF]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finiteLaw_univ_ne_top M] with N hN
  rw [finPart_of_ne_top hN]

/-- **The first moment**: `E N(B) = M(B)`. -/
theorem lintegral_apply_finiteLaw (M : Measure X) [IsFiniteMeasure M] {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ N, N B ∂finiteLaw M = M B := by
  have hF : Measurable fun p : X × Config X => B.indicator (1 : X → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hB).comp measurable_fst
  have h := lintegral_mecke M (F := fun x _ => B.indicator 1 x) hF
  simp only [lintegral_indicator_one hB] at h
  rw [h]
  simp [lintegral_indicator_one hB]

/-- **The two-point Mecke formula** for the finite law. `F` vanishes on the diagonal, so only pairs of distinct atoms count. -/
theorem lintegral_mecke_two (M : Measure X) [IsFiniteMeasure M] {F : X → X → Config X → ℝ≥0∞}
    (hF : Measurable fun p : X × X × Config X => F p.1 p.2.1 p.2.2) (hdiag : ∀ x N, F x x N = 0) :
    ∫⁻ N, ∫⁻ x, ∫⁻ y, F x y N ∂N ∂N ∂finiteLaw M =
      ∫⁻ x, ∫⁻ y, ∫⁻ N, F x y (N + Measure.dirac x + Measure.dirac y) ∂finiteLaw M ∂M ∂M := by
  have hG := measurable_lintegral_finPart_param hF
  have hstep : ∫⁻ N, ∫⁻ x, ∫⁻ y, F x y N ∂N ∂N ∂finiteLaw M =
      ∫⁻ x, ∫⁻ N, ∫⁻ y, F x y (N + Measure.dirac x) ∂finPart (N + Measure.dirac x) ∂finiteLaw M ∂M := by
    rw [← lintegral_mecke M (F := fun x N => ∫⁻ y, F x y N ∂finPart N) hG]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_finiteLaw_univ_ne_top M] with N hN
    rw [finPart_of_ne_top hN]
  rw [hstep]
  refine lintegral_congr fun x => ?_
  have hFx : Measurable fun p : X × Config X => F x p.1 (p.2 + Measure.dirac x) :=
    hF.comp (measurable_const.prodMk (measurable_fst.prodMk ((measurable_add_dirac_left x).comp measurable_snd)))
  have hae : ∫⁻ N, ∫⁻ y, F x y (N + Measure.dirac x) ∂finPart (N + Measure.dirac x) ∂finiteLaw M =
      ∫⁻ N, ∫⁻ y, F x y (N + Measure.dirac x) ∂N ∂finiteLaw M := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_finiteLaw_univ_ne_top M] with N hN
    have hyF : Measurable fun p : X × Config X => F x p.1 p.2 :=
      hF.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    rw [lintegral_finPart_add_dirac hyF hN, hdiag, add_zero, finPart_of_ne_top hN]
  rw [hae, lintegral_mecke M hFx]
  refine lintegral_congr fun y => lintegral_congr fun N => ?_
  rw [add_right_comm]

end GMCTilings.Poisson
