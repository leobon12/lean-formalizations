import LBMHigherDim.TimeChange.Spectral.Killed
import LBMHigherDim.TimeChange.Spectral.Gamma

/-!
# Resolvents of the killed process (blueprint L2A, Lemma L2A.5)

For a time weight `a ≥ 0`, `tint κ R a f x = ∫_0^∞ a(t) P^R_t f(x) dt`; the killed Green operator is `tint κ R 1`
(`G^R`), the killed resolvent is `tint κ R e_λ` with `e_λ(t) = e^{−λt}` (`R^R_λ`).

* `tint_tint`: `tint a (tint b f) = tint (a ⋆ b) f` (semigroup law + Tonelli + `lintegral_conv`);
* `green_eq_res_add`, `green_eq_res_add'`: the resolvent identities `G = R_λ + λ R_λ G = R_λ + λ G R_λ`
  (Lemma L2A.5(b)), in `[0, ∞]`, for every Borel `f ≥ 0` and every `x`;
* `iterate_res_eq`: `(λ R_λ)^{n+1} f = ∫ gammaDens n λ (t) P^R_t f dt` (Lemma L2A.5(c));
* `tintKernel`: the kernel `A ↦ tint a 1_A x`, with `lintegral_tintKernel`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ} {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ]

/-- `∫_0^∞ a(t) P^R_t f(x) dt`. -/
noncomputable def tint (κ : Kernel (Euc d) (PathSpace d)) (R : ℝ) (a : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞) (x : Euc d) :
    ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, a t * ksg κ R t.toNNReal f x

theorem measurable_ksg_real (R : ℝ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ × Euc d => ksg κ R q.1.toNNReal f q.2 :=
  (measurable_ksg_uncurry R hf).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem measurable_tint (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (tint κ R a f) := by
  have h : Measurable fun q : Euc d × ℝ => a q.2 * ksg κ R q.2.toNNReal f q.1 :=
    (ha.comp measurable_snd).mul ((measurable_ksg_real R hf).comp (measurable_snd.prodMk measurable_fst))
  exact h.lintegral_prod_right'

/-- `P^R_v (∫ a(u) P^R_u f du) = ∫ a(u) P^R_{v+u} f du` (Tonelli and the semigroup law). -/
theorem ksg_tint (hκ : IsMarkovPathFamily κ) (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) (v : ℝ≥0)
    {f : Euc d → ℝ≥0∞} (hf : Measurable f) (x : Euc d) :
    ksg κ R v (tint κ R a f) x = ∫⁻ u in Ioi 0, a u * ksg κ R (v + u.toNNReal) f x := by
  have e : ∀ p : PathSpace d, killVal R (tint κ R a f) v p =
      ∫⁻ u in Ioi 0, a u * killVal R (ksg κ R u.toNNReal f) v p := by
    intro p
    unfold killVal
    by_cases hp : (v : ℝ≥0∞) < pexit R p
    · simp only [indicator_of_mem (show p ∈ {p : PathSpace d | (v : ℝ≥0∞) < pexit R p} from hp)]
      rfl
    · simp only [indicator_of_notMem (show p ∉ {p : PathSpace d | (v : ℝ≥0∞) < pexit R p} from hp), mul_zero,
        lintegral_zero]
  have hm : Measurable (Function.uncurry fun (p : PathSpace d) (u : ℝ) =>
      a u * killVal R (ksg κ R u.toNNReal f) v p) := by
    have h1 : Measurable fun q : PathSpace d × ℝ => ksg κ R q.2.toNNReal f (q.1.path v) :=
      (measurable_ksg_real R hf).comp (measurable_snd.prodMk ((PathSpace.measurable_eval v).comp measurable_fst))
    have h2 : Measurable fun q : PathSpace d × ℝ =>
        {p : PathSpace d | (v : ℝ≥0∞) < pexit R p}.indicator (fun _ => (1 : ℝ≥0∞)) q.1 :=
      (measurable_const.indicator (measurableSet_lt_pexit' R v)).comp measurable_fst
    convert (ha.comp measurable_snd).mul (h2.mul h1) using 1
    funext q
    obtain ⟨p, u⟩ := q
    simp only [Function.uncurry_apply_pair, killVal, Pi.mul_apply, Function.comp_apply, Set.indicator]
    split_ifs <;> first | rfl | simp
  unfold ksg
  simp_rw [e]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [lintegral_const_mul _ (measurable_killVal R (measurable_ksg R hf _) v)]
  congr 1
  exact (ksg_add hκ R v u.toNNReal hf x).symm

/-- `tint a (tint b f) = tint (a ⋆ b) f`. -/
theorem tint_tint (hκ : IsMarkovPathFamily κ) (R : ℝ) {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {f : Euc d → ℝ≥0∞} (hf : Measurable f) (x : Euc d) :
    tint κ R a (tint κ R b f) x = tint κ R (fun w => ∫⁻ v in Ioo 0 w, a v * b (w - v)) f x := by
  have hF : Measurable fun w : ℝ => ksg κ R w.toNNReal f x :=
    (measurable_ksg_real R hf).comp (measurable_id.prodMk measurable_const)
  show ∫⁻ t in Ioi 0, a t * ksg κ R t.toNNReal (tint κ R b f) x =
    ∫⁻ t in Ioi 0, (∫⁻ v in Ioo 0 t, a v * b (t - v)) * ksg κ R t.toNNReal f x
  simp_rw [ksg_tint hκ R hb _ hf x]
  have e : ∀ v ∈ Ioi (0 : ℝ), a v * ∫⁻ u in Ioi 0, b u * ksg κ R (v.toNNReal + u.toNNReal) f x =
      a v * ∫⁻ u in Ioi 0, b u * ksg κ R (u + v).toNNReal f x := by
    intro v hv
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [Real.toNNReal_add (le_of_lt hu) (le_of_lt hv), add_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_conv ha hb hF]
  refine setLIntegral_congr_fun measurableSet_Ioi fun w _ => mul_comm _ _

/-- The weight `e^{−λt}`. -/
noncomputable def expW (lam t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-lam * t))

theorem measurable_expW (lam : ℝ) : Measurable (expW lam) := by
  unfold expW; fun_prop

theorem expW_zero (t : ℝ) : expW 0 t = 1 := by simp [expW]

theorem expW_le_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) : expW lam t ≤ 1 := by
  unfold expW
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  nlinarith

/-- Symmetry of the convolution on `(0, w)`. -/
theorem lintegral_Ioo_conv_comm {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (w : ℝ) :
    ∫⁻ v in Ioo 0 w, a v * b (w - v) = ∫⁻ v in Ioo 0 w, b v * a (w - v) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have hg : Measurable fun v => (Ioo 0 w).indicator (fun v => b v * a (w - v)) v :=
    (hb.mul (ha.comp (measurable_const.sub measurable_id))).indicator measurableSet_Ioo
  rw [← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) _ w]
  refine lintegral_congr fun v => ?_
  have hmem : v ∈ Ioo 0 w ↔ w - v ∈ Ioo 0 w := by
    simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases hv : v ∈ Ioo 0 w
  · rw [indicator_of_mem hv, indicator_of_mem (hmem.1 hv), sub_sub_cancel, mul_comm]
  · rw [indicator_of_notMem hv, indicator_of_notMem (fun h => hv (hmem.2 h))]

theorem const_mul_tint (R : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (a : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞) (x : Euc d) :
    c * tint κ R a f x = tint κ R (fun t => c * a t) f x := by
  unfold tint
  rw [← lintegral_const_mul' _ _ hc]
  simp_rw [mul_assoc]

theorem tint_congr (R : ℝ) {a b : ℝ → ℝ≥0∞} (h : ∀ t, 0 < t → a t = b t) (f : Euc d → ℝ≥0∞) (x : Euc d) :
    tint κ R a f x = tint κ R b f x :=
  setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h t ht]

theorem tint_mono (R : ℝ) {a b : ℝ → ℝ≥0∞} (h : ∀ t, 0 < t → a t ≤ b t) (f : Euc d → ℝ≥0∞) (x : Euc d) :
    tint κ R a f x ≤ tint κ R b f x :=
  setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => mul_le_mul' (h t ht) le_rfl)

/-- `λ e^{−λ·} ⋆ 1 = 1 − e^{−λ·}` on `(0, ∞)`. -/
theorem conv_expW_one {lam : ℝ} (hlam : 0 ≤ lam) {w : ℝ} (hw : 0 < w) :
    ∫⁻ v in Ioo 0 w, ENNReal.ofReal lam * expW lam v * 1 = ENNReal.ofReal (1 - Real.exp (-lam * w)) := by
  rw [← lintegral_Ioo_exp hlam hw.le]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  rw [mul_one, expW, ← ENNReal.ofReal_mul hlam]

/-- **Resolvent identity** (Lemma L2A.5(b)): `G f = R_λ f + λ R_λ (G f)`, in `[0, ∞]`. -/
theorem green_eq_res_add (hκ : IsMarkovPathFamily κ) (R : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {f : Euc d → ℝ≥0∞}
    (hf : Measurable f) (x : Euc d) :
    tint κ R 1 f x = tint κ R (expW lam) f x + ENNReal.ofReal lam * tint κ R (expW lam) (tint κ R 1 f) x := by
  rw [const_mul_tint R ENNReal.ofReal_ne_top, tint_tint hκ R (a := fun t => ENNReal.ofReal lam * expW lam t) (b := 1)
      ((measurable_expW lam).const_mul _) measurable_one hf,
    tint, tint, tint]
  have hm0 : Measurable fun t : ℝ => expW lam t * ksg κ R t.toNNReal f x :=
    (measurable_expW lam).mul ((measurable_ksg_real R hf).comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_add_left hm0]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [Pi.one_apply]
  rw [conv_expW_one hlam ht, ← add_mul, expW, ← ENNReal.ofReal_add (Real.exp_pos _).le
    (by rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [(show (0 : ℝ) < t from ht).le]), add_sub_cancel,
    ENNReal.ofReal_one]

/-- **Resolvent identity**, other order: `G f = R_λ f + λ G (R_λ f)`. -/
theorem green_eq_res_add' (hκ : IsMarkovPathFamily κ) (R : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {f : Euc d → ℝ≥0∞}
    (hf : Measurable f) (x : Euc d) :
    tint κ R 1 f x = tint κ R (expW lam) f x + ENNReal.ofReal lam * tint κ R 1 (tint κ R (expW lam) f) x := by
  have hm : Measurable fun t => ENNReal.ofReal lam * expW lam t := (measurable_expW lam).const_mul _
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal lam * (1 : ℝ → ℝ≥0∞) t := measurable_const
  have h1 : ENNReal.ofReal lam * tint κ R 1 (tint κ R (expW lam) f) x =
      ENNReal.ofReal lam * tint κ R (expW lam) (tint κ R 1 f) x := by
    rw [const_mul_tint R ENNReal.ofReal_ne_top, const_mul_tint R ENNReal.ofReal_ne_top,
      tint_tint hκ R hm1 (measurable_expW lam) hf, tint_tint hκ R hm measurable_one hf]
    refine tint_congr R (fun w _ => ?_) f x
    rw [lintegral_Ioo_conv_comm hm1 (measurable_expW lam)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    simp only [Pi.one_apply]
    ring
  rw [h1]
  exact green_eq_res_add hκ R hlam hf x

theorem ofReal_mul_expW {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    ENNReal.ofReal lam * expW lam t = ENNReal.ofReal (lam * Real.exp (-lam * t)) := by
  rw [expW, ← ENNReal.ofReal_mul hlam]

/-- **Gamma mixtures** (Lemma L2A.5(c)): `(λ R_λ)^{n+1} f = ∫_0^∞ gammaDens n λ (t) P^R_t f dt`. -/
theorem iterate_res_eq (hκ : IsMarkovPathFamily κ) (R : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {f : Euc d → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) :
    (fun g x => ENNReal.ofReal lam * tint κ R (expW lam) g x)^[n + 1] f =
      tint κ R (fun t => ENNReal.ofReal (gammaDens n lam t)) f := by
  induction n with
  | zero =>
    funext x
    show ENNReal.ofReal lam * tint κ R (expW lam) f x = _
    rw [const_mul_tint R ENNReal.ofReal_ne_top]
    exact tint_congr R (fun t _ => by rw [ofReal_mul_expW hlam, gammaDens_zero]) f x
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, const_mul_tint R ENNReal.ofReal_ne_top,
      tint_tint hκ R ((measurable_expW lam).const_mul _)
        ((continuous_gammaDens n lam).measurable.ennreal_ofReal) hf]
    refine tint_congr R (fun w hw => ?_) f x
    rw [← lintegral_Ioo_exp_gammaDens n hlam hw.le]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    rw [ofReal_mul_expW hlam]

/-! ### The resolvent kernels -/

/-- The density `a(t) 1{t < e_D(p)}` on `PathSpace × ℝ`. -/
noncomputable def tintDens (R : ℝ) (a : ℝ → ℝ≥0∞) (q : PathSpace d × ℝ) : ℝ≥0∞ :=
  a q.2 * {q : PathSpace d × ℝ | (q.2.toNNReal : ℝ≥0∞) < pexit R q.1}.indicator 1 q

theorem measurable_tintDens (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) : Measurable (tintDens (d := d) R a) := by
  have hS : MeasurableSet {q : PathSpace d × ℝ | (q.2.toNNReal : ℝ≥0∞) < pexit R q.1} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd))
      ((measurable_pexit R).comp measurable_fst)
  exact (ha.comp measurable_snd).mul (measurable_one.indicator hS)

theorem measurable_evalReal : Measurable fun q : PathSpace d × ℝ => q.1.path q.2.toNNReal :=
  measurable_path_eval_of measurable_fst (measurable_real_toNNReal.comp measurable_snd)

/-- The kernel `x ↦ (A ↦ ∫_0^∞ a(t) P^R_t(x, A) dt)`. -/
noncomputable def tintKernel (κ : Kernel (Euc d) (PathSpace d)) [IsMarkovKernel κ] (R : ℝ) (a : ℝ → ℝ≥0∞) :
    Kernel (Euc d) (Euc d) :=
  ((κ ×ₖ Kernel.const (Euc d) (volume.restrict (Ioi (0 : ℝ)))).withDensity fun _ q => tintDens R a q).map
    fun q => q.1.path q.2.toNNReal

theorem lintegral_tintKernel (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) {h : Euc d → ℝ≥0∞} (hh : Measurable h)
    (x : Euc d) : ∫⁻ y, h y ∂tintKernel κ R a x = tint κ R a h x := by
  have hd : Measurable (Function.uncurry fun (_ : Euc d) (q : PathSpace d × ℝ) => tintDens R a q) :=
    (measurable_tintDens R ha).comp measurable_snd
  have hm2 : Measurable fun q : PathSpace d × ℝ => h (q.1.path q.2.toNNReal) := hh.comp measurable_evalReal
  have hm3 : Measurable fun q : PathSpace d × ℝ => tintDens R a q * h (q.1.path q.2.toNNReal) :=
    (measurable_tintDens R ha).mul hm2
  rw [tintKernel, Kernel.lintegral_map _ measurable_evalReal _ hh, Kernel.withDensity_apply _ hd,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tintDens R ha) hm2]
  simp only [Pi.mul_apply]
  rw [Kernel.lintegral_prod _ _ _ hm3]
  simp only [Kernel.const_apply, Pi.mul_apply, Function.comp_apply]
  have hm : Measurable (Function.uncurry fun (p : PathSpace d) (t : ℝ) => tintDens R a (p, t) * h (p.path t.toNNReal)) :=
    (measurable_tintDens R ha).mul (hh.comp measurable_evalReal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold ksg
  rw [← lintegral_const_mul _ (measurable_killVal R hh _)]
  refine lintegral_congr fun p => ?_
  simp only [tintDens, killVal, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs <;> simp

theorem tintKernel_apply (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) {A : Set (Euc d)} (hA : MeasurableSet A)
    (x : Euc d) : tintKernel κ R a x A = tint κ R a (A.indicator 1) x := by
  rw [← lintegral_indicator_one hA, lintegral_tintKernel R ha (measurable_one.indicator hA)]

end LBMHigherDim.Spectral
