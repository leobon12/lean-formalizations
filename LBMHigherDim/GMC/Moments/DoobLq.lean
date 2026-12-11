import Mathlib

/-!
# Doob's `L^q` maximal inequality, `q > 1` (packet LBM-MOM2 (2); blueprint L1, Proposition L1.10, Lemma A.2)

GMC2's `GMC/Doob.lean` has the `L²` case. Here the general case, from the weak-type inequality:

* `lintegral_rpow_le_of_weak`: if `M, X ≥ 0` satisfy `t μ{t ≤ M} ≤ ∫_{t ≤ M} X dμ` for every `t > 0`, then
  `∫ M^q ≤ (q/(q−1))^q ∫ X^q` (`q > 1`; layer cake, Tonelli, Hölder, and a truncation `M ∧ N`);
* `Submartingale.lintegral_sup'_rpow_le`: `E (max_{k ≤ n} a_k)^q ≤ (q/(q−1))^q E a_n^q` for a nonnegative
  submartingale (Mathlib's `Submartingale.maximal_ineq`);
* `lintegral_iSup_rpow_le_of_condExp`: for `a_n = E[X | ℱ_n]`, `X ≥ 0` integrable,
  `E sup_n a_n^q ≤ (q/(q−1))^q E X^q`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace LBMHigherDim

section Core

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- `∫_{t > 0} 1{t ≤ m} t^{p−1} dt = m^p / p` (`p > 0`, `m ≥ 0`), in `[0, ∞]` (the layer cake for a Dirac mass). -/
theorem lintegral_Ioi_indicator_rpow {p : ℝ} (hp : 0 < p) {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | t ≤ m}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t =
      ENNReal.ofReal (m ^ p) / ENNReal.ofReal p := by
  have h := lintegral_rpow_eq_lintegral_meas_le_mul (Measure.dirac (0 : ℝ)) (f := fun _ => m)
    (Eventually.of_forall fun _ => hm) aemeasurable_const hp
  simp only [lintegral_dirac] at h
  rw [h, mul_comm, ENNReal.mul_div_cancel_right (by simpa using hp) ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  by_cases htm : t ≤ m
  · rw [indicator_of_mem (show t ∈ {t : ℝ | t ≤ m} from htm)]
    have : {a : ℝ | t ≤ m} = univ := by ext; simp [htm]
    rw [this, measure_univ, one_mul]
  · rw [indicator_of_notMem (show t ∉ {t : ℝ | t ≤ m} from htm)]
    have : {a : ℝ | t ≤ m} = ∅ := by ext; simp [htm]
    rw [this, measure_empty, zero_mul]

/-- **Step A** (layer cake + Tonelli): `∫ M^q ≤ (q/(q−1)) ∫ X M^{q−1}` under the weak-type inequality. -/
theorem lintegral_rpow_le_mul_of_weak {M X : α → ℝ} (hM : Measurable M) (hX : Measurable X) (hM0 : ∀ a, 0 ≤ M a) {q : ℝ} (hq : 1 < q)
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {a | t ≤ M a} ≤ ∫⁻ a in {a | t ≤ M a}, ENNReal.ofReal (X a) ∂μ) :
    ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ ≤
      ENNReal.ofReal (q / (q - 1)) * ∫⁻ a, ENNReal.ofReal (X a) * ENNReal.ofReal (M a ^ (q - 1)) ∂μ := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set F : α → ℝ → ℝ≥0∞ := fun a t =>
    ENNReal.ofReal (X a) * {s : ℝ | s ≤ M a}.indicator (fun s => ENNReal.ofReal (s ^ (q - 1 - 1))) t with hF
  have hA : ∀ t ∈ Ioi (0 : ℝ), μ {a | t ≤ M a} * ENNReal.ofReal (t ^ (q - 1)) ≤ ∫⁻ a, F a t ∂μ := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have e1 : ∫⁻ a, F a t ∂μ = ENNReal.ofReal (t ^ (q - 1 - 1)) * ∫⁻ a in {a | t ≤ M a}, ENNReal.ofReal (X a) ∂μ := by
      rw [← lintegral_indicator (measurableSet_le measurable_const hM), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun a => ?_
      by_cases hta : t ≤ M a
      · simp only [hF]
        rw [indicator_of_mem (show t ∈ {s : ℝ | s ≤ M a} from hta),
          indicator_of_mem (show a ∈ {a | t ≤ M a} from hta), mul_comm]
      · simp only [hF]
        rw [indicator_of_notMem (show t ∉ {s : ℝ | s ≤ M a} from hta),
          indicator_of_notMem (show a ∉ {a | t ≤ M a} from hta), mul_zero, mul_zero]
    rw [e1]
    have e2 : ENNReal.ofReal (t ^ (q - 1)) = ENNReal.ofReal (t ^ (q - 1 - 1)) * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ← Real.rpow_add_one ht0.ne']
      congr 2; ring
    rw [e2, mul_comm, mul_assoc]
    gcongr
    rw [mul_comm]; exact (mul_comm (μ {a | t ≤ M a}) _ ▸ hweak t ht0 :)
  have hFm : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = fun p : α × ℝ => ENNReal.ofReal (X p.1) *
        {p : α × ℝ | p.2 ≤ M p.1}.indicator (fun p => ENNReal.ofReal (p.2 ^ (q - 1 - 1))) p := by
      funext p
      simp only [Function.uncurry, hF]
      by_cases hp : p.2 ≤ M p.1
      · rw [indicator_of_mem (show p.2 ∈ {s : ℝ | s ≤ M p.1} from hp),
          indicator_of_mem (show p ∈ {p : α × ℝ | p.2 ≤ M p.1} from hp)]
      · rw [indicator_of_notMem (show p.2 ∉ {s : ℝ | s ≤ M p.1} from hp),
          indicator_of_notMem (show p ∉ {p : α × ℝ | p.2 ≤ M p.1} from hp)]
    rw [e]
    exact (ENNReal.measurable_ofReal.comp (hX.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).indicator
        (measurableSet_le measurable_snd (hM.comp measurable_fst)))
  have hind : ∀ a, Measurable fun t : ℝ => {s : ℝ | s ≤ M a}.indicator
      (fun s => ENNReal.ofReal (s ^ (q - 1 - 1))) t := fun a =>
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator (measurableSet_le measurable_id
      measurable_const)
  calc ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ
      = ENNReal.ofReal q * ∫⁻ t in Ioi 0, μ {a | t ≤ M a} * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_rpow_eq_lintegral_meas_le_mul μ (Eventually.of_forall hM0) hM.aemeasurable hq0
    _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi 0, ∫⁻ a, F a t ∂μ :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi hA) zero_le
    _ = ENNReal.ofReal q * ∫⁻ a, (∫⁻ t in Ioi (0 : ℝ), F a t) ∂μ := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
    _ = ENNReal.ofReal q * ∫⁻ a, ENNReal.ofReal (X a) * ENNReal.ofReal (M a ^ (q - 1)) *
          (ENNReal.ofReal (q - 1))⁻¹ ∂μ := by
        congr 1
        refine lintegral_congr fun a => ?_
        simp only [hF]
        rw [lintegral_const_mul _ (hind a), lintegral_Ioi_indicator_rpow hq1 (hM0 a), div_eq_mul_inv, mul_assoc]
    _ = ENNReal.ofReal (q / (q - 1)) * ∫⁻ a, ENNReal.ofReal (X a) * ENNReal.ofReal (M a ^ (q - 1)) ∂μ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by simpa using hq1)), ENNReal.ofReal_div_of_pos hq1,
          div_eq_mul_inv]
        ring

/-- **Doob–Hardy, finite case**: under the weak-type inequality and `∫ M^q < ∞`, `∫ M^q ≤ (q/(q−1))^q ∫ X^q`. -/
theorem lintegral_rpow_le_of_weak_of_ne_top {M X : α → ℝ} (hM : Measurable M) (hX : Measurable X)
    (hM0 : ∀ a, 0 ≤ M a) (hX0 : ∀ a, 0 ≤ X a) {q : ℝ} (hq : 1 < q)
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {a | t ≤ M a} ≤ ∫⁻ a in {a | t ≤ M a}, ENNReal.ofReal (X a) ∂μ)
    (hfin : ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ ≠ ⊤) :
    ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ ≤ ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ a, ENNReal.ofReal (X a ^ q) ∂μ := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set I := ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ with hI
  set J := ∫⁻ a, ENNReal.ofReal (X a ^ q) ∂μ with hJ
  set q' := q / (q - 1) with hq'
  have hpq : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  have hA := lintegral_rpow_le_mul_of_weak hM hX hM0 hq hweak
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun a => ENNReal.ofReal (X a))
    (g := fun a => ENNReal.ofReal (M a ^ (q - 1))) hX.ennreal_ofReal.aemeasurable
    (hM.pow_const _).ennreal_ofReal.aemeasurable
  have e1 : ∀ a, ENNReal.ofReal (X a) ^ q = ENNReal.ofReal (X a ^ q) := fun a =>
    ENNReal.ofReal_rpow_of_nonneg (hX0 a) hq0.le
  have e2 : ∀ a, ENNReal.ofReal (M a ^ (q - 1)) ^ q' = ENNReal.ofReal (M a ^ q) := fun a => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hM0 a) _) (by positivity), ← Real.rpow_mul (hM0 a)]
    congr 2; rw [hq']; field_simp
  simp only [Pi.mul_apply, e1, e2] at hH
  rw [← hI, ← hJ] at hH
  have hmain : I ≤ ENNReal.ofReal q' * (J ^ (1 / q) * I ^ (1 / q')) := hA.trans (mul_le_mul_of_nonneg_left hH zero_le)
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hsplit : I = I ^ (1 / q) * I ^ (1 / q') := by
    rw [← ENNReal.rpow_add _ _ h0 hfin, one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hI' : I ^ (1 / q') ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hfin, hpq.symm.pos]
  have hI'' : I ^ (1 / q') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity [hpq.symm.pos]) hfin
  have hroot : I ^ (1 / q) ≤ ENNReal.ofReal q' * J ^ (1 / q) := by
    have h2 : I ^ (1 / q) * I ^ (1 / q') ≤ ENNReal.ofReal q' * J ^ (1 / q) * I ^ (1 / q') := by
      rw [← hsplit, mul_assoc]; exact hmain
    exact (ENNReal.mul_le_mul_iff_left hI' hI'').1 h2
  calc I = (I ^ (1 / q)) ^ q := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal q' * J ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hroot hq0.le
    _ = ENNReal.ofReal (q' ^ q) * J := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]

/-- **Doob–Hardy inequality** (weak type `⇒` strong type `L^q`, `q > 1`): if `t μ{t ≤ M} ≤ ∫_{t ≤ M} X dμ` for every
`t > 0`, then `∫ M^q ≤ (q/(q−1))^q ∫ X^q` (truncation `M ∧ N` and monotone convergence). -/
theorem lintegral_rpow_le_of_weak {M X : α → ℝ} (hM : Measurable M) (hX : Measurable X)
    (hM0 : ∀ a, 0 ≤ M a) (hX0 : ∀ a, 0 ≤ X a) {q : ℝ} (hq : 1 < q)
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {a | t ≤ M a} ≤ ∫⁻ a in {a | t ≤ M a}, ENNReal.ofReal (X a) ∂μ) :
    ∫⁻ a, ENNReal.ofReal (M a ^ q) ∂μ ≤ ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ a, ENNReal.ofReal (X a ^ q) ∂μ := by
  have hq0 : 0 < q := by linarith
  set MN : ℕ → α → ℝ := fun N a => min (M a) N with hMN_def
  have hMNm : ∀ N, Measurable (MN N) := fun N => hM.min measurable_const
  have hMN0 : ∀ N a, 0 ≤ MN N a := fun N a => le_min (hM0 a) N.cast_nonneg
  have hMN : ∀ N, ∫⁻ a, ENNReal.ofReal (MN N a ^ q) ∂μ ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ a, ENNReal.ofReal (X a ^ q) ∂μ := fun N => by
    refine lintegral_rpow_le_of_weak_of_ne_top (hMNm N) hX (hMN0 N) hX0 hq (fun t ht => ?_) ?_
    · by_cases htN : t ≤ N
      · have e : {a | t ≤ MN N a} = {a | t ≤ M a} := by
          ext a; simp only [hMN_def, mem_setOf_eq, le_min_iff, htN, and_true]
        rw [e]; exact hweak t ht
      · have e : {a | t ≤ MN N a} = ∅ := by
          ext a; simp only [hMN_def, mem_setOf_eq, le_min_iff, htN, and_false, mem_empty_iff_false]
        rw [e, measure_empty, mul_zero]; exact zero_le
    · refine ne_top_of_le_ne_top (b := ∫⁻ _a, ENNReal.ofReal ((N : ℝ) ^ q) ∂μ) ?_ (lintegral_mono fun a =>
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hMN0 N a) (min_le_right _ _) hq0.le))
      rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hsup : ∀ a, ENNReal.ofReal (M a ^ q) = ⨆ N : ℕ, ENNReal.ofReal (MN N a ^ q) := fun a => by
    refine le_antisymm (le_iSup_of_le ⌈M a⌉₊ ?_) (iSup_le fun N => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (hMN0 N a) (min_le_left _ _) hq0.le))
    rw [hMN_def]; simp only [min_eq_left (Nat.le_ceil (M a)), le_refl]
  have hmono : Monotone fun N a => ENNReal.ofReal (MN N a ^ q) := fun N N' hNN' a =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hMN0 N a) (min_le_min le_rfl (by exact_mod_cast hNN')) hq0.le)
  rw [lintegral_congr hsup, lintegral_iSup (fun N => ((hMNm N).pow_const q).ennreal_ofReal) hmono]
  exact iSup_le hMN

end Core

/-! ### Martingale forms -/

section Mart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℕ m}

/-- **Doob's `L^q` inequality for a closed martingale** (`q > 1`): if `a_n = E[X | ℱ_n]` a.s., `a_n ≥ 0` adapted and
`X ≥ 0` integrable, then `E sup_n a_n^q ≤ (q/(q−1))^q E X^q` (in `[0, ∞]`). -/
theorem lintegral_iSup_rpow_le_of_condExp [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hXi : Integrable X P) (hX0 : ∀ ω, 0 ≤ X ω) {a : ℕ → Ω → ℝ} (hadapt : StronglyAdapted 𝒢 a)
    (hnn : ∀ n ω, 0 ≤ a n ω) (hcond : ∀ n, a n =ᵐ[P] P[X | 𝒢 n]) {q : ℝ} (hq : 1 < q) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (a n ω ^ q) ∂P ≤ ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂P := by
  have hq0 : 0 < q := by linarith
  have hmart : Martingale a 𝒢 P := by
    refine ⟨hadapt, fun i j hij => ?_⟩
    calc P[a j | 𝒢 i] =ᵐ[P] P[P[X | 𝒢 j] | 𝒢 i] := condExp_congr_ae (hcond j)
      _ =ᵐ[P] P[X | 𝒢 i] := condExp_condExp_of_le (𝒢.mono hij) (𝒢.le j)
      _ =ᵐ[P] a i := (hcond i).symm
  have hsub := hmart.submartingale
  set M : ℕ → Ω → ℝ := fun n ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => a k ω
    with hM_def
  have hMm : ∀ n, Measurable[𝒢 n] (M n) := fun n => by
    letI : MeasurableSpace Ω := 𝒢 n
    exact Finset.measurable_range_sup'' fun k hk => ((hadapt k).mono (𝒢.mono hk)).measurable
  have hM0 : ∀ n ω, 0 ≤ M n ω := fun n ω =>
    (hnn 0 ω).trans (Finset.le_sup' (fun k => a k ω) (Finset.mem_range.2 (Nat.succ_pos n)))
  have hMn : ∀ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ q) ∂P ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂P := by
    intro n
    refine lintegral_rpow_le_of_weak ((hMm n).mono (𝒢.le n) le_rfl) hXm (hM0 n) hX0 hq fun t ht => ?_
    have hmax := MeasureTheory.maximal_ineq hsub (fun k ω => hnn k ω) (ε := t.toNNReal) n
    have hS : MeasurableSet[𝒢 n] {ω | t ≤ M n ω} := measurableSet_le measurable_const (hMm n)
    have hint : ∫ ω in {ω | t ≤ M n ω}, a n ω ∂P = ∫ ω in {ω | t ≤ M n ω}, X ω ∂P := by
      rw [setIntegral_congr_ae (𝒢.le n _ hS) ((hcond n).mono fun ω h _ => h),
        setIntegral_condExp (𝒢.le n) hXi hS]
    have e : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
    rw [e, hint] at hmax
    calc ENNReal.ofReal t * P {ω | t ≤ M n ω} = (t.toNNReal : ℝ≥0∞) * P {ω | t ≤ M n ω} := rfl
      _ ≤ ENNReal.ofReal (∫ ω in {ω | t ≤ M n ω}, X ω ∂P) := hmax
      _ = ∫⁻ ω in {ω | t ≤ M n ω}, ENNReal.ofReal (X ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hXi.integrableOn (Eventually.of_forall hX0)
  have hsup : ∀ ω, ⨆ n, ENNReal.ofReal (a n ω ^ q) = ⨆ n, ENNReal.ofReal (M n ω ^ q) := fun ω => by
    refine le_antisymm (iSup_le fun n => le_iSup_of_le n (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hnn n ω)
      (Finset.le_sup' (fun k => a k ω) (Finset.mem_range.2 (Nat.lt_succ_self n))) hq0.le)))
      (iSup_le fun n => ?_)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => a k ω)
    exact le_iSup_of_le k (by simp only [hM_def]; rw [hk])
  have hmono : Monotone fun n ω => ENNReal.ofReal (M n ω ^ q) := fun n n' hnn' ω =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hM0 n ω) (Finset.sup'_mono _
      (Finset.range_subset_range.2 (by omega)) _) hq0.le)
  rw [lintegral_congr hsup, lintegral_iSup (fun n => (((hMm n).mono (𝒢.le n) le_rfl).pow_const q).ennreal_ofReal)
    hmono]
  exact iSup_le hMn

/-- **Doob's `L^q` inequality for a nonnegative submartingale** (`q > 1`):
`E (max_{k ≤ n} a_k)^q ≤ (q/(q−1))^q E a_n^q` (in `[0, ∞]`). -/
theorem Submartingale.lintegral_sup'_rpow_le [IsFiniteMeasure P] {a : ℕ → Ω → ℝ} (ha : Submartingale a 𝒢 P)
    (hnn : ∀ n ω, 0 ≤ a n ω) {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => a k ω) ^ q) ∂P ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ ω, ENNReal.ofReal (a n ω ^ q) ∂P := by
  have hm : ∀ k, Measurable (a k) := fun k => ((ha.1 k).mono (𝒢.le k)).measurable
  refine lintegral_rpow_le_of_weak (Finset.measurable_range_sup'' fun k _ => hm k) (hm n)
    (fun ω => (hnn 0 ω).trans (Finset.le_sup' (fun k => a k ω) (Finset.mem_range.2 (Nat.succ_pos n))))
    (hnn n) hq fun t ht => ?_
  have hmax := MeasureTheory.maximal_ineq ha (fun k ω => hnn k ω) (ε := t.toNNReal) n
  rw [Real.coe_toNNReal _ ht.le] at hmax
  calc ENNReal.ofReal t * P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => a k ω}
      = (t.toNNReal : ℝ≥0∞) * P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => a k ω} := rfl
    _ ≤ _ := hmax
    _ = _ := ofReal_integral_eq_lintegral_ofReal (ha.2.2 n).integrableOn (Eventually.of_forall (hnn n))

end Mart

end LBMHigherDim
