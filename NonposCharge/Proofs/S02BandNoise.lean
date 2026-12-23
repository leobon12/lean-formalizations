import PositiveQMetric.Field.CoarseSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# White noise along a smooth map into `L²`

If `u : ℝ^d → L²` is smooth and `X` is a continuous version of `x ↦ W(u(x))`, then `X` is almost surely smooth
(`ae_contDiff_of_contDiff`), and `D^n X(x)(m) = W(D^n u(x)(m))` almost surely, for all `n`, `x`, `m`
(`ae_iteratedFDeriv_eq`). This is the probabilistic part of Lemma 2.15 (`lem:bandsmooth`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric

namespace NonposCharge.Proofs

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- Two processes which are continuous for every outcome and agree almost surely at every point agree almost surely everywhere. -/
theorem ae_forall_eq_of_continuous {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    {X Y : T → Ω → ℝ} (hX : ∀ ω, Continuous fun t => X t ω) (hY : ∀ ω, Continuous fun t => Y t ω)
    (he : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable S := hSc.to_subtype
  have h : ∀ᵐ ω ∂P, ∀ t : S, X t ω = Y t ω := ae_all_iff.2 fun t => he t
  filter_upwards [h] with ω hω
  exact fun t => congrFun (Continuous.ext_on hSd (hX ω) (hY ω) fun t ht => hω ⟨t, ht⟩) t

/-- A `C¹` map into `L²` is Lipschitz on balls. -/
theorem exists_lipschitz_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space d → F}
    (hu : ContDiff ℝ 1 u) (S : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space d, ‖x‖ ≤ S → ‖y‖ ≤ S → ‖u x - u y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Space d) S).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x y hx hy => ?_⟩
  refine (convex_closedBall (0 : Space d) S).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hu.differentiable one_ne_zero) z) (fun z hz => (hL z hz).trans (le_max_left _ _)) ?_ ?_
  · simpa using hy
  · simpa using hx

/-- Continuous versions for index maps which are Lipschitz on balls. -/
theorem exists_version_of_lipschitz (hW : IsWhiteNoise P W) {m : ℕ} (f : (Fin m → ℝ) → WhiteNoiseIndex d)
    (hf : ∀ R : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ q q' : Fin m → ℝ, ‖q‖ ≤ R → ‖q'‖ ≤ R → ‖f q - f q'‖ ≤ L * ‖q - q'‖) :
    ∃ Y : (Fin m → ℝ) → Ω → ℝ, (∀ ω, Continuous fun q => Y q ω) ∧
      (∀ q, Measurable (Y q)) ∧ ∀ q, Y q =ᵐ[P] W (f q) := by
  refine exists_whiteNoiseVersion_of_local_bound hW f fun R => ?_
  obtain ⟨L, hL0, hL⟩ := hf R
  refine ⟨L ^ 2, sq_nonneg _, fun q hq q' hq' => ?_⟩
  have h := hL q q' ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 hq)
    ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 hq')
  calc ‖f q - f q'‖ ^ 2 ≤ (L * ‖q - q'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = L ^ 2 * ‖q - q'‖ ^ 2 := mul_pow _ _ _

/-- A `C¹` map into `L²` has a continuous version. -/
theorem exists_version_of_contDiff (hW : IsWhiteNoise P W) {u : Space d → WhiteNoiseIndex d} (hu : ContDiff ℝ 1 u) :
    ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧ ∀ x, Y x =ᵐ[P] W (u x) := by
  obtain ⟨Y, hYc, hYm, hY⟩ := exists_version_of_lipschitz hW (fun q : Fin d → ℝ => u (WithLp.toLp 2 q)) fun R => by
    obtain ⟨L, hL0, hL⟩ := exists_lipschitz_ball hu (√(d : ℝ) * R)
    refine ⟨L * √(d : ℝ), by positivity, fun q q' hq hq' => ?_⟩
    have hb : ∀ a : Fin d → ℝ, ‖a‖ ≤ R → ‖(WithLp.toLp 2 a : Space d)‖ ≤ √(d : ℝ) * R := fun a ha =>
      (norm_toLp_le_sqrt_dim_mul_norm a).trans (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
    refine (hL _ _ (hb q hq) (hb q' hq')).trans ?_
    rw [← WithLp.toLp_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_dim_mul_norm _) hL0
  exact ⟨fun x => Y (WithLp.ofLp x), fun ω => (hYc ω).comp (PiLp.continuous_ofLp 2 _), fun x => hYm _, fun x => by
    simpa using hY (WithLp.ofLp x)⟩

/-- The difference quotient of `u` in direction `e`, where `v = ∂_e u`; its value at `h = 0` is `v x`. -/
def dq (v : Space d → WhiteNoiseIndex d) (e x : Space d) (h : ℝ) : WhiteNoiseIndex d :=
  ∫ θ in (0 : ℝ)..1, v (x + (θ * h) • e)

theorem dq_zero (v : Space d → WhiteNoiseIndex d) (e x : Space d) : dq v e x 0 = v x := by
  simp [dq]

theorem smul_dq {u : Space d → WhiteNoiseIndex d} (hu : ContDiff ℝ 1 u) (e x : Space d) (h : ℝ) :
    u (x + h • e) - u x = h • dq (fun y => fderiv ℝ u y e) e x h := by
  have hc : Continuous fun θ : ℝ => h • fderiv ℝ u (x + (θ * h) • e) e :=
    (((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const).const_smul h
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => u (x + (θ * h) • e)) (h • fderiv ℝ u (x + (θ * h) • e) e) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => x + (θ * h) • e) (h • e) θ := by
      simpa using (((hasDerivAt_id θ).mul_const h).smul_const e).const_add x
    have h2 := ((hu.differentiable one_ne_zero) (x + (θ * h) • e)).hasFDerivAt.comp_hasDerivAt θ h1
    rwa [map_smul] at h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h3
  rw [dq, h3]; simp

/-- Jointly continuous version of the difference quotients. -/
theorem exists_version_dq (hW : IsWhiteNoise P W) {v : Space d → WhiteNoiseIndex d} (hv : ContDiff ℝ 1 v) (e : Space d) :
    ∃ D : Space d → ℝ → Ω → ℝ, (∀ ω, Continuous fun p : Space d × ℝ => D p.1 p.2 ω) ∧
      ∀ x h, D x h =ᵐ[P] W (dq v e x h) := by
  obtain ⟨Y, hYc, -, hY⟩ := exists_version_of_lipschitz hW
      (fun q : Fin (d + 1) → ℝ => dq v e (WithLp.toLp 2 (Fin.tail q)) (q 0)) fun R => by
    obtain ⟨L, hL0, hL⟩ := exists_lipschitz_ball hv ((√(d : ℝ) + ‖e‖) * R)
    refine ⟨L * (√(d : ℝ) + ‖e‖), by positivity, fun q q' hq hq' => ?_⟩
    have hpt : ∀ (a : Fin (d + 1) → ℝ) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
        ‖(WithLp.toLp 2 (Fin.tail a) : Space d) + (θ * a 0) • e‖ ≤ (√(d : ℝ) + ‖e‖) * ‖a‖ := by
      intro a θ hθ
      have h1 := (norm_toLp_le_sqrt_dim_mul_norm (Fin.tail a)).trans
        (mul_le_mul_of_nonneg_left (norm_fin_tail_le a) (Real.sqrt_nonneg _))
      have h2 : ‖(θ * a 0) • e‖ ≤ ‖a‖ * ‖e‖ := by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg hθ.1]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc θ * ‖a 0‖ ≤ 1 * ‖a 0‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ ≤ ‖a‖ := by rw [one_mul]; exact norm_le_pi_norm a 0
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ √(d : ℝ) * ‖a‖ + ‖a‖ * ‖e‖ := add_le_add h1 h2
        _ = _ := by ring
    have hc : ∀ a : Fin (d + 1) → ℝ, IntervalIntegrable
        (fun θ : ℝ => v ((WithLp.toLp 2 (Fin.tail a) : Space d) + (θ * a 0) • e)) volume 0 1 := fun a =>
      (hv.continuous.comp (by fun_prop)).intervalIntegrable 0 1
    have hK : 0 ≤ √(d : ℝ) + ‖e‖ := by positivity
    simp only [dq]
    rw [← intervalIntegral.integral_sub (hc q) (hc q')]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (√(d : ℝ) + ‖e‖) * ‖q - q'‖)
      fun θ hθ => ?_).trans (by simp)
    have hθ' : θ ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at hθ; exact ⟨hθ.1.le, hθ.2⟩
    refine (hL _ _ ((hpt q θ hθ').trans (mul_le_mul_of_nonneg_left hq hK))
      ((hpt q' θ hθ').trans (mul_le_mul_of_nonneg_left hq' hK))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have he : (WithLp.toLp 2 (Fin.tail q) : Space d) + (θ * q 0) • e -
        ((WithLp.toLp 2 (Fin.tail q') : Space d) + (θ * q' 0) • e) =
        (WithLp.toLp 2 (Fin.tail (q - q')) : Space d) + (θ * (q - q') 0) • e := by
      have : Fin.tail (q - q') = Fin.tail q - Fin.tail q' := rfl
      rw [this, WithLp.toLp_sub, Pi.sub_apply, mul_sub, sub_smul]; abel
    rw [he]; exact hpt (q - q') θ hθ'
  have hp : Continuous fun p : Space d × ℝ => (Fin.cons p.2 (WithLp.ofLp p.1) : Fin (d + 1) → ℝ) := by
    refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using (continuous_snd : Continuous fun p : Space d × ℝ => p.2)
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_fst : Continuous fun p : Space d × ℝ => p.1))
  refine ⟨fun x h => Y (Fin.cons h (WithLp.ofLp x)), fun ω => (hYc ω).comp hp, fun x h => ?_⟩
  simpa only [Fin.tail_cons, Fin.cons_zero, WithLp.toLp_ofLp] using hY (Fin.cons h (WithLp.ofLp x))

/-- One derivative: a continuous version of `W(∂_e u)` is almost surely the derivative in direction `e` of a continuous version of
`W(u)`, at all points simultaneously. -/
theorem ae_hasDerivAt (hW : IsWhiteNoise P W) {u : Space d → WhiteNoiseIndex d} (hu : ContDiff ℝ 2 u) (e : Space d)
    {X Z : Space d → Ω → ℝ} (hXc : ∀ ω, Continuous fun x => X x ω) (hX : ∀ x, X x =ᵐ[P] W (u x))
    (hZc : ∀ ω, Continuous fun x => Z x ω) (hZ : ∀ x, Z x =ᵐ[P] W (fderiv ℝ u x e)) :
    ∀ᵐ ω ∂P, ∀ x, HasDerivAt (fun t : ℝ => X (x + t • e) ω) (Z x ω) 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv : ContDiff ℝ 1 fun y => fderiv ℝ u y e := (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  obtain ⟨D, hDc, hD⟩ := exists_version_dq hW hv e
  have h1 : ∀ᵐ ω ∂P, ∀ p : Space d × ℝ, X (p.1 + p.2 • e) ω - X p.1 ω = p.2 * D p.1 p.2 ω := by
    refine ae_forall_eq_of_continuous (fun ω => ?_) (fun ω => continuous_snd.mul (hDc ω)) fun p => ?_
    · exact ((hXc ω).comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub ((hXc ω).comp continuous_fst)
    · have hs := hW.sub_ae (u (p.1 + p.2 • e)) (u p.1)
      rw [smul_dq hu1] at hs
      filter_upwards [hX (p.1 + p.2 • e), hX p.1, hD p.1 p.2, hs, hW.smul_ae p.2 (dq (fun y => fderiv ℝ u y e) e p.1 p.2)]
        with ω h1 h2 h3 h4 h5
      rw [h1, h2, h3]
      exact h4.symm.trans h5
  have h2 : ∀ᵐ ω ∂P, ∀ x : Space d, D x 0 ω = Z x ω := by
    refine ae_forall_eq_of_continuous (fun ω => (hDc ω).comp (continuous_id.prodMk continuous_const)) hZc fun x => ?_
    have h := hD x 0
    rw [dq_zero] at h
    exact h.trans (hZ x).symm
  filter_upwards [h1, h2] with ω h1 h2 x
  have hlim : Tendsto (fun t : ℝ => D x t ω) (𝓝 0) (𝓝 (Z x ω)) := by
    have hc : Continuous fun t : ℝ => D x t ω := (hDc ω).comp ((continuous_const : Continuous fun _ : ℝ => x).prodMk continuous_id)
    have ht := hc.tendsto (0 : ℝ)
    rwa [h2 x] at ht
  refine hasDerivAt_iff_tendsto_slope.2 ((hlim.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ (0 : ℝ) := ht
  simp only [slope, sub_zero, zero_smul, add_zero, smul_eq_mul, vsub_eq_sub]
  rw [h1 (x, t)]
  field_simp

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The map `D^n u (·)(e_{v 0}, …)`: iterated derivative in coordinate directions. -/
def jet (u : Space d → WhiteNoiseIndex d) : (n : ℕ) → (Fin n → Fin d) → Space d → WhiteNoiseIndex d
  | 0, _ => u
  | n + 1, v => fun x => fderiv ℝ (jet u n (Fin.tail v)) x (WithLp.toLp 2 (Pi.single (v 0) (1 : ℝ)))

theorem contDiff_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space d → F}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (e : Space d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => fderiv ℝ u x e :=
  (contDiff_infty_iff_fderiv.1 hu).2.clm_apply contDiff_const

theorem contDiff_jet {u : Space d → WhiteNoiseIndex d} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ∀ (n : ℕ) (v : Fin n → Fin d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jet u n v)
  | 0, _ => hu
  | n + 1, v => contDiff_dir (contDiff_jet hu n (Fin.tail v)) _

/-- **Smoothness.** A continuous version of `W(u)`, `u` smooth, is almost surely smooth. -/
theorem ae_contDiff_of_contDiff (hW : IsWhiteNoise P W) {u : Space d → WhiteNoiseIndex d}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) {X : Space d → Ω → ℝ} (hXc : ∀ ω, Continuous fun x => X x ω)
    (hX : ∀ x, X x =ᵐ[P] W (u x)) : ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => X x ω := by
  have hj := contDiff_jet hu
  choose Y hYc _ hY using fun (n : ℕ) (v : Fin n → Fin d) =>
    exists_version_of_contDiff hW ((hj n v).of_le (by exact_mod_cast le_top))
  have h0 : ∀ᵐ ω ∂P, ∀ x, X x ω = Y 0 Fin.elim0 x ω :=
    ae_forall_eq_of_continuous hXc (hYc 0 Fin.elim0) fun x => (hX x).trans (hY 0 Fin.elim0 x).symm
  have h1 : ∀ᵐ ω ∂P, ∀ (n : ℕ) (v : Fin n → Fin d) (i : Fin d) (x : Space d),
      HasDerivAt (fun t : ℝ => Y n v (x + t • WithLp.toLp 2 (Pi.single i (1 : ℝ))) ω) (Y (n + 1) (Fin.cons i v) x ω) 0 :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun v => ae_all_iff.2 fun i =>
      ae_hasDerivAt hW ((hj n v).of_le two_le_infty) _ (hYc n v) (hY n v) (hYc _ _) fun x => by
        simpa only [jet, Fin.tail_cons, Fin.cons_zero] using hY (n + 1) (Fin.cons i v) x
  filter_upwards [h0, h1] with ω h0 h1
  rw [show (fun x => X x ω) = fun x => Y 0 Fin.elim0 x ω from funext h0]
  exact contDiff_of_continuous_coordinate_derivatives (fun n v x => Y n v x ω) (fun n v => hYc n v ω) h1

/-- `D^{n+1} f(x)(m) = D^n(∂_{m_n} f)(x)(m_0,…,m_{n-1})`. -/
theorem iteratedFDeriv_succ_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space d → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (x : Space d) (m : Fin (n + 1) → Space d) :
    iteratedFDeriv ℝ (n + 1) f x m =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (m (Fin.last n))) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_clm_apply_const_apply (contDiff_infty_iff_fderiv.1 hf).2
    (by exact_mod_cast le_top)]

/-- **Derivatives.** `D^n X(x)(m) = W(D^n u(x)(m))` almost surely. -/
theorem ae_iteratedFDeriv_eq (hW : IsWhiteNoise P W) (n : ℕ) : ∀ {u : Space d → WhiteNoiseIndex d}
    (_ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) {X : Space d → Ω → ℝ} (_ : ∀ ω, Continuous fun x => X x ω)
    (_ : ∀ x, X x =ᵐ[P] W (u x)) (x : Space d) (m : Fin n → Space d),
    ∀ᵐ ω ∂P, iteratedFDeriv ℝ n (fun y => X y ω) x m = W (iteratedFDeriv ℝ n u x m) ω := by
  induction n with
  | zero => intro u _ X _ hX x m; simp only [iteratedFDeriv_zero_apply]; exact hX x
  | succ n ih =>
    intro u hu X hXc hX x m
    set e := m (Fin.last n)
    have hv := contDiff_dir hu e
    obtain ⟨Z, hZc, -, hZ⟩ := exists_version_of_contDiff hW (hv.of_le (by exact_mod_cast le_top))
    filter_upwards [ae_contDiff_of_contDiff hW hu hXc hX, ih hv hZc hZ x (Fin.init m),
      ae_hasDerivAt hW (hu.of_le two_le_infty) e hXc hX hZc hZ] with ω h1 h2 h3
    rw [iteratedFDeriv_succ_dir h1, iteratedFDeriv_succ_dir hu, ← h2]
    congr 2
    funext y
    have h4 : HasDerivAt (fun t : ℝ => X (y + t • e) ω) (fderiv ℝ (fun x => X x ω) y e) 0 :=
      ((h1.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt e
    exact h4.unique (h3 y)

end NonposCharge.Proofs
