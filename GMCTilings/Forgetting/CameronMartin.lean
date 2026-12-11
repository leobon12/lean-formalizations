import GMCTilings.Forgetting.Invert
import GMCTilings.Field.MovingAverageLaw
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# Cameron–Martin in total variation for Brownian motion

`Y` is a Brownian motion on `[0,∞)`, as a random element of `C(ℝ,ℝ)` (flat on `(-∞,0]`). For `f` continuous of exponential decay put
`ξ = ∫_0^∞ f Y`, a pathwise integral, and `H(t) = Cov(Y_t, ξ) = ∫_0^∞ f(s) min(t,s) ds`. The pair `(Y, ξ)` is a Gaussian process, as an a.s. limit
of Riemann sums, so the Cameron–Martin bound of `QuantumZipper` applies with `σ = δ_ξ`:

`|P(Y + H ∈ A) - P(Y ∈ A)| ≤ (exp(∫ f H) - 1)^{1/2}` for Borel `A ⊆ C(ℝ,ℝ)`: `abs_real_shift_sub_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open QuantumZipper.CameronMartin (covShift covNorm covK abs_measureReal_shift_sub_le)

namespace GMCTilings.Forgetting

/-- A Brownian motion on `[0,∞)`, flat on `(-∞, 0]`, as a random continuous path. -/
structure IsFutBM {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop where
  measurable : Measurable Y
  gaussian : IsGaussianProcess (fun (t : ℝ) ω => Y ω t) P
  centered : ∀ t, ∫ ω, Y ω t ∂P = 0
  cov : ∀ s t, cov[fun ω => Y ω s, fun ω => Y ω t; P] = min (max s 0) (max t 0)
  polyGrowth : ∀ᵐ ω ∂P, PolyGrowth (Y ω)

/-- Exponential decay at rate `2`. -/
def ExpDecay (f : ℝ → ℝ) : Prop := ∃ K, ∀ s, |f s| ≤ K * exp (-2 * s)

section Riemann

variable {f : ℝ → ℝ}

lemma one_add_pow_le_exp (N : ℕ) {s : ℝ} (hs : 0 < s) : (1 + s) ^ N ≤ (N.factorial : ℝ) * exp 1 * exp s := by
  have := Real.pow_div_factorial_le_exp (1 + s) (by linarith) N
  rw [div_le_iff₀ (by positivity), exp_add] at this
  linarith

lemma integrableOn_expDecay_mul (hf : Continuous f) (hd : ExpDecay f) {G : ℝ → ℝ} (hG : Continuous G) (hg : PolyGrowth G) :
    IntegrableOn (fun s => f s * G s) (Ioi 0) := by
  obtain ⟨K, hK⟩ := hd
  obtain ⟨C, N, hC⟩ := hg
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hi : IntegrableOn (fun s : ℝ => K * C * ((N.factorial : ℝ) * exp 1) * exp (-1 * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
  refine hi.mono' (hf.mul hG).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
  have hs0 : (0 : ℝ) < s := hs
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := hK s
  have h2 := hC s
  rw [abs_of_pos hs0] at h2
  have h3 := one_add_pow_le_exp N hs0
  have e : exp (-1 * s) = exp (-2 * s) * exp s := by rw [← exp_add]; congr 1; ring
  calc |f s| * |G s| ≤ (K * exp (-2 * s)) * (C * ((N.factorial : ℝ) * exp 1 * exp s)) :=
        mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hC0)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [e]; ring

/-- The weights of the Riemann sums. -/
noncomputable def gw (f : ℝ → ℝ) (n j : ℕ) : ℝ := ∫ x in id ⁻¹' gridCell n j, f x ∂(volume.restrict (Ioi (0 : ℝ)))

theorem tendsto_riemann (hf : Continuous f) (hd : ExpDecay f) {F : ℝ → ℝ} (hF : Continuous F) (hg : PolyGrowth F) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * F (gridPt n j)) atTop
      (𝓝 (∫ s in Ioi 0, f s * F s)) := by
  obtain ⟨C, N, hC⟩ := hg
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  set G : ℝ → ℝ := fun x => C * (2 + |x|) ^ N with hGdef
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hGg : PolyGrowth G := by
    refine ⟨C * 2 ^ N, N, fun t => ?_⟩
    simp only [hGdef]
    rw [abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
    linarith [abs_nonneg t]
  have hf1 : ExpDecay f := hd
  have h1 : Integrable f (volume.restrict (Ioi (0 : ℝ))) := by
    have := integrableOn_expDecay_mul hf hd (G := fun _ => 1) continuous_const ⟨1, 0, by simp⟩
    simp only [mul_one] at this
    exact this
  have h2 : Integrable (fun x => f x * G x) (volume.restrict (Ioi (0 : ℝ))) := integrableOn_expDecay_mul hf hd hGc hGg
  exact tendsto_sum_gridCell (μ := volume.restrict (Ioi (0 : ℝ))) (w := f) (r := id) (G := G) (F := F) measurable_id
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => hu)) hF.continuousOn h1 h2
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu _ τ h3 h4 => by
      have hu0 : (0 : ℝ) < u := hu
      simp only [id] at h3 h4
      refine (hC τ).trans ?_
      simp only [hGdef]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
      rw [abs_of_pos (hu0.trans_le h3), abs_of_pos hu0]
      linarith))

end Riemann

/-- `ξ(y) = ∫_0^∞ f y`. -/
noncomputable def xiF (f : ℝ → ℝ) (y : C(ℝ, ℝ)) : ℝ := ∫ s in Ioi 0, f s * y s

lemma measurable_xiF {f : ℝ → ℝ} (hf : Measurable f) : Measurable (xiF f) := by
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => f p.2 * p.1 p.2 :=
    (hf.comp measurable_snd).mul (continuous_eval.measurable)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- The covariance kernel of `Y`. -/
noncomputable def kBM (s t : ℝ) : ℝ := min (max s 0) (max t 0)

lemma continuous_kBM (t : ℝ) : Continuous (kBM t) := by unfold kBM; fun_prop

lemma polyGrowth_kBM (t : ℝ) : PolyGrowth (kBM t) := by
  refine ⟨|t|, 0, fun s => ?_⟩
  simp only [pow_zero, mul_one, kBM]
  have h0 : 0 ≤ max s 0 := le_max_right _ _
  have h1 : 0 ≤ max t 0 := le_max_right _ _
  rw [abs_of_nonneg (le_min h1 h0)]
  refine (min_le_left _ _).trans ?_
  exact max_le (le_abs_self _) (abs_nonneg _)

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ, ℝ)} {P : Measure Ω} {f : ℝ → ℝ}

/-- `(Y, ξ)`. -/
noncomputable def Xp (Y : Ω → C(ℝ, ℝ)) (f : ℝ → ℝ) : ℝ ⊕ Unit → Ω → ℝ :=
  Sum.elim (fun t ω => Y ω t) (fun _ ω => xiF f (Y ω))

/-- The Riemann sum of `ξ`. -/
noncomputable def xiN (Y : Ω → C(ℝ, ℝ)) (f : ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * Y ω (gridPt n j)

/-- `(Y, ξ_n)`. -/
noncomputable def XpN (Y : Ω → C(ℝ, ℝ)) (f : ℝ → ℝ) (n : ℕ) : ℝ ⊕ Unit → Ω → ℝ :=
  Sum.elim (fun t ω => Y ω t) (fun _ ω => xiN Y f n ω)

lemma IsFutBM.isProbabilityMeasure (hY : IsFutBM Y P) : IsProbabilityMeasure P := hY.gaussian.isProbabilityMeasure

lemma IsFutBM.measurable_eval (hY : IsFutBM Y P) (t : ℝ) : Measurable fun ω => Y ω t :=
  (continuous_eval_const t).measurable.comp hY.measurable

lemma IsFutBM.memLp_eval (hY : IsFutBM Y P) (t : ℝ) : MemLp (fun ω => Y ω t) 2 P := by
  have := hY.isProbabilityMeasure
  exact (hY.gaussian.hasGaussianLaw_eval t).memLp_two

lemma isGaussianProcess_XpN (hY : IsFutBM Y P) (n : ℕ) : IsGaussianProcess (XpN Y f n) P := by
  refine isGaussianProcess_finsetSum hY.gaussian (ι := ℕ)
    (Sum.elim (fun _ => {0}) (fun _ => Finset.range ((n + 1) ^ 2)))
    (Sum.elim (fun _ _ => 1) (fun _ j => gw f n j))
    (Sum.elim (fun t _ => t) (fun _ j => gridPt n j)) ?_
  rintro (t | _) ω
  · simp [XpN]
  · simp [XpN, xiN]

lemma integral_xiN (hY : IsFutBM Y P) (n : ℕ) : ∫ ω, xiN Y f n ω ∂P = 0 := by
  have := hY.isProbabilityMeasure
  have hI : ∀ a, Integrable (fun ω => Y ω a) P := fun a => (hY.memLp_eval a).integrable one_le_two
  unfold xiN
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hY.centered, mul_zero]
  · exact fun j _ => (hI _).const_mul _

lemma integral_XpN (hY : IsFutBM Y P) (n : ℕ) (i : ℝ ⊕ Unit) : ∫ ω, XpN Y f n i ω ∂P = 0 := by
  rcases i with t | _
  · exact hY.centered t
  · exact integral_xiN hY n

lemma measurable_Xp (hY : IsFutBM Y P) (hf : Measurable f) (i : ℝ ⊕ Unit) : Measurable (Xp Y f i) := by
  rcases i with t | _
  · exact hY.measurable_eval t
  · exact (measurable_xiF hf).comp hY.measurable

lemma ae_tendsto_XpN (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) (i : ℝ ⊕ Unit) :
    ∀ᵐ ω ∂P, Tendsto (fun n => XpN Y f n i ω) atTop (𝓝 (Xp Y f i ω)) := by
  rcases i with t | _
  · exact ae_of_all _ fun ω => tendsto_const_nhds
  · filter_upwards [hY.polyGrowth] with ω hω
    exact tendsto_riemann hf hd (Y ω).continuous hω

theorem isGaussianProcess_Xp (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) : IsGaussianProcess (Xp Y f) P := by
  have := hY.isProbabilityMeasure
  exact LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := XpN Y f) (fun n => isGaussianProcess_XpN hY n)
    (fun n i => integral_XpN hY n i) (measurable_Xp hY hf.measurable) (ae_tendsto_XpN hY hf hd)

lemma integral_Xp (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) (i : ℝ ⊕ Unit) : ∫ ω, Xp Y f i ω ∂P = 0 := by
  have := hY.isProbabilityMeasure
  have hL := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (fun n => (isGaussianProcess_XpN (f := f) hY n).hasGaussianLaw_eval i)
    (fun n => integral_XpN hY n i) (measurable_Xp hY hf.measurable i).aemeasurable (ae_tendsto_XpN hY hf hd i)
  exact hL.2.1

/-- `Cov(Y_t, ξ) = ∫ f(s) min(t,s) ds`. -/
theorem cov_eval_xi (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) (t : ℝ) :
    cov[fun ω => Y ω t, fun ω => xiF f (Y ω); P] = ∫ s in Ioi 0, f s * kBM t s := by
  have := hY.isProbabilityMeasure
  have h1 := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := XpN Y f) (fun n => isGaussianProcess_XpN hY n)
    (fun n i => integral_XpN hY n i) (measurable_Xp hY hf.measurable) (ae_tendsto_XpN hY hf hd) (Sum.inl t) (Sum.inr ())
  have hval : ∀ n, cov[XpN Y f n (Sum.inl t), XpN Y f n (Sum.inr ()); P] =
      ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * kBM t (gridPt n j) := fun n => by
    have hX : ∀ j ∈ Finset.range ((n + 1) ^ 2), MemLp (fun ω => gw f n j * Y ω (gridPt n j)) 2 P :=
      fun j _ => (hY.memLp_eval _).const_mul _
    show cov[fun ω => Y ω t, fun ω => ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * Y ω (gridPt n j); P] = _
    rw [covariance_fun_sum_right' hX (hY.memLp_eval t)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_right, hY.cov]
    rfl
  simp_rw [hval] at h1
  exact tendsto_nhds_unique h1 (tendsto_riemann hf hd (continuous_kBM t) (polyGrowth_kBM t))

lemma integrable_expDecay (hf : Continuous f) (hd : ExpDecay f) : IntegrableOn f (Ioi 0) := by
  have := integrableOn_expDecay_mul hf hd (G := fun _ => 1) continuous_const ⟨1, 0, by simp⟩
  simp only [mul_one] at this
  exact this

lemma polyGrowth_of_formula (hf : Continuous f) (hd : ExpDecay f) {H : ℝ → ℝ} (hH : ∀ t, H t = ∫ s in Ioi 0, f s * kBM t s) :
    PolyGrowth H := by
  refine ⟨∫ s in Ioi 0, |f s|, 1, fun t => ?_⟩
  have hI : IntegrableOn (fun s => |f s|) (Ioi 0) := (integrable_expDecay hf hd).abs
  have h0 : 0 ≤ ∫ s in Ioi 0, |f s| := integral_nonneg fun s => abs_nonneg _
  rw [hH t, ← Real.norm_eq_abs]
  have hb : ‖∫ s in Ioi 0, f s * kBM t s‖ ≤ ∫ s in Ioi 0, |f s| * |t| := by
    refine norm_integral_le_of_norm_le (hI.mul_const _) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := (polyGrowth_kBM t)
    simp only [kBM]
    have h0 : 0 ≤ max s 0 := le_max_right _ _
    have h1 : 0 ≤ max t 0 := le_max_right _ _
    rw [abs_of_nonneg (le_min h1 h0)]
    exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  rw [integral_mul_const] at hb
  refine hb.trans ?_
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (by linarith) h0

/-- `Var ξ = ∫ f H`. -/
theorem cov_xi_xi (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) {H : ℝ → ℝ} (hHc : Continuous H)
    (hH : ∀ t, H t = ∫ s in Ioi 0, f s * kBM t s) :
    cov[fun ω => xiF f (Y ω), fun ω => xiF f (Y ω); P] = ∫ s in Ioi 0, f s * H s := by
  have := hY.isProbabilityMeasure
  have hXG := isGaussianProcess_Xp hY hf hd
  let Zn : ℕ → Bool → Ω → ℝ := fun n b ω => if b then xiN Y f n ω else xiF f (Y ω)
  have hZG : ∀ n, IsGaussianProcess (Zn n) P := fun n => by
    refine isGaussianProcess_finsetSum hXG (ι := ℕ) (fun b => if b then Finset.range ((n + 1) ^ 2) else {0})
      (fun b j => if b then gw f n j else 1) (fun b j => if b then Sum.inl (gridPt n j) else Sum.inr ()) ?_
    rintro (_ | _) ω
    · simp [Zn, Xp]
    · simp [Zn, xiN, Xp]
  have hxi0 : ∫ ω, xiF f (Y ω) ∂P = 0 := integral_Xp hY hf hd (Sum.inr ())
  have h1 := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := Zn) (Y := fun _ ω => xiF f (Y ω)) hZG
    (fun n b => by
      cases b
      · simpa [Zn] using hxi0
      · simpa [Zn] using integral_xiN (f := f) hY n)
    (fun _ => (measurable_xiF hf.measurable).comp hY.measurable)
    (fun b => by
      cases b
      · exact ae_of_all _ fun ω => by simp [Zn]
      · exact ae_tendsto_XpN (f := f) hY hf hd (Sum.inr ()))
    true false
  have hxiL : MemLp (fun ω => xiF f (Y ω)) 2 P := (hXG.hasGaussianLaw_eval (Sum.inr ())).memLp_two
  have hval : ∀ n, cov[Zn n true, Zn n false; P] = ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * H (gridPt n j) := fun n => by
    have hX : ∀ j ∈ Finset.range ((n + 1) ^ 2), MemLp (fun ω => gw f n j * Y ω (gridPt n j)) 2 P :=
      fun j _ => (hY.memLp_eval _).const_mul _
    show cov[fun ω => ∑ j ∈ Finset.range ((n + 1) ^ 2), gw f n j * Y ω (gridPt n j), fun ω => xiF f (Y ω); P] = _
    rw [covariance_comm, covariance_fun_sum_right' hX hxiL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_right, covariance_comm, cov_eval_xi hY hf hd, hH]
  simp_rw [hval] at h1
  exact tendsto_nhds_unique h1 (tendsto_riemann hf hd hHc (polyGrowth_of_formula hf hd hH))

lemma exists_pi_set {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) :
    ∃ A₀ : Set (ℝ → ℝ), MeasurableSet A₀ ∧ A = (fun g : C(ℝ, ℝ) => (g : ℝ → ℝ)) ⁻¹' A₀ := by
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap (fun g : C(ℝ, ℝ) => (g : ℝ → ℝ)) MeasurableSpace.pi := by
    show borel C(ℝ, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine le_iSup_of_le t ?_
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  obtain ⟨A₀, h0, rfl⟩ := hmeas A hA
  exact ⟨A₀, h0, rfl⟩

/-- **Cameron–Martin in total variation.** -/
theorem abs_real_shift_sub_le (hY : IsFutBM Y P) (hf : Continuous f) (hd : ExpDecay f) (H : C(ℝ, ℝ))
    (hH : ∀ t, H t = ∫ s in Ioi 0, f s * kBM t s) {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) :
    |P.real {ω | Y ω + H ∈ A} - P.real {ω | Y ω ∈ A}| ≤ Real.sqrt (exp (∫ s in Ioi 0, f s * H s) - 1) := by
  classical
  have := hY.isProbabilityMeasure
  obtain ⟨A₀, hA₀, rfl⟩ := exists_pi_set hA
  have hXG := isGaussianProcess_Xp hY hf hd
  have hXm := measurable_Xp hY hf.measurable
  let σ : ℝ ⊕ Unit →₀ ℝ := Finsupp.single (Sum.inr ()) 1
  have hsup : σ.support = {Sum.inr ()} := Finsupp.support_single _ one_ne_zero
  have hsig : σ (Sum.inr ()) = 1 := Finsupp.single_eq_same
  have hshift : ∀ j, covShift (Xp Y f) P σ j = cov[Xp Y f j, fun ω => xiF f (Y ω); P] := fun j => by
    simp only [covShift, hsup, Finset.sum_singleton, hsig, one_mul, covK]
    rfl
  have hshiftL : ∀ t, covShift (Xp Y f) P σ (Sum.inl t) = H t := fun t => by
    rw [hshift, hH]
    exact cov_eval_xi hY hf hd t
  have hnorm : covNorm (Xp Y f) P σ = ∫ s in Ioi 0, f s * H s := by
    simp only [covNorm, hsup, Finset.sum_singleton, hsig, one_mul]
    rw [hshift]
    exact cov_xi_xi hY hf hd H.continuous hH
  let A' : Set (ℝ ⊕ Unit → ℝ) := (fun x t => x (Sum.inl t)) ⁻¹' A₀
  have hA' : MeasurableSet A' := (measurable_pi_iff.2 fun t => measurable_pi_apply _) hA₀
  have hp : Measurable fun ω (j : ℝ ⊕ Unit) => Xp Y f j ω := measurable_pi_iff.2 hXm
  have hp' : Measurable fun ω (j : ℝ ⊕ Unit) => Xp Y f j ω + covShift (Xp Y f) P σ j :=
    measurable_pi_iff.2 fun j => (hXm j).add_const _
  have hmain := abs_measureReal_shift_sub_le hXG hXm (integral_Xp hY hf hd) σ A' hA'
  rw [hnorm] at hmain
  have e1 : (P.map fun ω (j : ℝ ⊕ Unit) => Xp Y f j ω + covShift (Xp Y f) P σ j).real A' =
      P.real {ω | Y ω + H ∈ (fun g : C(ℝ, ℝ) => (g : ℝ → ℝ)) ⁻¹' A₀} := by
    rw [map_measureReal_apply hp' hA']
    congr 1
    ext ω
    simp only [mem_preimage, Set.mem_ofPred_eq, A']
    have : (fun t => Xp Y f (Sum.inl t) ω + covShift (Xp Y f) P σ (Sum.inl t)) = ((Y ω + H : C(ℝ, ℝ)) : ℝ → ℝ) := by
      funext t
      rw [hshiftL]
      rfl
    rw [this]
  have e2 : (P.map fun ω (j : ℝ ⊕ Unit) => Xp Y f j ω).real A' =
      P.real {ω | Y ω ∈ (fun g : C(ℝ, ℝ) => (g : ℝ → ℝ)) ⁻¹' A₀} := by
    rw [map_measureReal_apply hp hA']
    rfl
  rw [e1, e2] at hmain
  exact hmain

end Process

end GMCTilings.Forgetting
