import LocalMeasureNonexistence.Shell.Defs
import HigherDimLFPP.Field.LawTransfer
import HigherDimLFPP.Field.Version
import HigherDimLFPP.Field.Exists
import ConformalDimension.Chaos.BandKernel
import Mathlib.Probability.Independence.InfinitePi

/-!
# SH-BAND: the shells `F_n` of LM (7) on a white noise (packet P-LM-SH-BAND)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, (7) l. 169–171, 255; `Var F_0(0) = 1` l. 127, 211; the kernel
l. 101–105. Blueprint `LM-A` A9; plan `planning/PACKETS-LM.md` card SH-BAND; contract GCR C2 (continuous, not `C^∞`, versions).

Convention (checked against DEF-SHELL): `shellVec d n x = k_{e^{-n-1}, e^{-n}, e^{-n} x}` (HigherDimLFPP's `bandVec` for
`κ₀ = kappa0 d`), so `F_n(e^n x)` is the band `(e^{-n-1}, e^{-n})` at `x`, and by `HigherDimLFPP.inner_bandVec` and the
substitution `t = e^{-n} r`, `⟪shellVec n x, shellVec n y⟫ = ∫_{(e^{-1},1)} k(r⁻¹(x − y)) dr/r = ∫₀¹ k(e^t (x − y)) dt`
with `k = κ₀ ⋆ κ₀ = kk d` (`inner_shellVec_self`): exactly (7), and `Var F_n(x) = log e = 1` (`norm_shellVec_sq`).
Different shells use disjoint scale bands, hence are orthogonal (`inner_shellVec_of_ne`).

* `shellKernel_spec` (node `LM:def-kernel`): `ϕ = κ₀`, `k = ϕ ∗ ϕ̌` smooth, radial, positive definite, `k(0) = 1`, compact
  support (radius 2, not 1: see its docstring);
* `exists_shellLaw` (headline): continuous versions on any white noise (`HigherDimLFPP.exists_isBandVersion`), independent
  (`IsWhiteNoise.iIndepFun_of_ae_eq` + the Borel σ-algebra of `C(ℝ^d, ℝ)` is the pullback of the product σ-algebra), with a
  common law: the law of a white-noise family depends only on its Gram matrix (`map_eq_of_inner_eq`, from
  `QuantumZipper.WedgeRes.map_eq_of_gaussian_vec` and `LQGMetric.WhiteNoise.map_eq_of_forall_finset'`);
* `shell_eq7` (node `LM:eq7`), `exists_shellField` (node `ext:smooth-gaussian-field`, GCR C2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Field (kk isLFPPKernel_kappa0)

namespace LocalMeasureNonexistence.Shell

variable {d : ℕ}

/-! ## The kernel `k = κ₀ ⋆ κ̌₀` (node `LM:def-kernel`) -/

/-- Positive definiteness of `k = kk d`. -/
theorem kk_posDef {ι : Type*} [Fintype ι] (c : ι → ℝ) (p : ι → Rd d) :
    0 ≤ ∑ i, ∑ j, c i * c j * kk d (p i - p j) := by
  have hκ := isLFPPKernel_kappa0 (d := d)
  set κ := kappa0 d with hκdef
  have hint : ∀ i j, Integrable (fun u : Rd d => κ (u - p i) * κ (u - p j)) := by
    intro i j
    have h := (hκ.integrable_mul_add (p i - p j)).comp_sub_right (p i)
    refine h.congr (ae_of_all _ fun u => ?_)
    simp only
    congr 2
    abel
  have hk : ∀ i j, kk d (p i - p j) = ∫ u, κ (u - p i) * κ (u - p j) := by
    intro i j
    rw [ConformalDimension.Field.kk, HigherDimLFPP.autoCorr,
      ← integral_sub_right_eq_self (fun y => κ y * κ (y + (p i - p j))) (p i)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    congr 2
    abel
  have hsq : ∀ u : Rd d, (∑ i, c i * κ (u - p i)) ^ 2 =
      ∑ i, ∑ j, c i * c j * (κ (u - p i) * κ (u - p j)) := by
    intro u
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h0 : 0 ≤ ∫ u, (∑ i, c i * κ (u - p i)) ^ 2 := integral_nonneg fun u => sq_nonneg _
  simp_rw [hsq] at h0
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _] at h0
  simp_rw [integral_finsetSum _ fun j _ => (hint _ j).const_mul _, integral_const_mul] at h0
  simp_rw [hk]
  exact h0

/-- **Node `LM:def-kernel`** (LM l. 101–105). The profile `ϕ = κ₀` (`kappa0 d`, HigherDimLFPP's `bumpKernel`) is smooth,
nonnegative, radial, supported in the closed unit ball, with `‖ϕ‖_{L²} = 1`; `k = ϕ ∗ ϕ̌` (`kk d`, HigherDimLFPP's
`autoCorr κ₀`) is smooth, radial, positive definite, vanishes outside `B(0, 2)`, and `k(0) = 1`.

Convention: the source takes `ϕ ∈ C_c^∞(B(0, 1/2))`, hence `supp k ⊂ B(0, 1)`; the library kernel fixed by DEF-SHELL has
`supp ϕ ⊂ B̄(0, 1)`, `supp k ⊂ B(0, 2)`. Under the plan's routes (GCRs B1–B3) the radius is never used. -/
theorem shellKernel_spec :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kappa0 d) ∧ (∀ x, 0 ≤ kappa0 d x) ∧
      (∀ x : Rd d, 1 ≤ ‖x‖ → kappa0 d x = 0) ∧ (∀ x y : Rd d, ‖x‖ = ‖y‖ → kappa0 d x = kappa0 d y) ∧
      ∫ x, kappa0 d x ^ 2 = 1 ∧
      (∀ x : Rd d, kk d x = ∫ y, kappa0 d y * kappa0 d (-(x - y))) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kk d) ∧ (∀ x y : Rd d, ‖x‖ = ‖y‖ → kk d x = kk d y) ∧
      (∀ (n : ℕ) (c : Fin n → ℝ) (p : Fin n → Rd d), 0 ≤ ∑ i, ∑ j, c i * c j * kk d (p i - p j)) ∧
      (∀ x : Rd d, 2 ≤ ‖x‖ → kk d x = 0) ∧ kk d 0 = 1 := by
  have hκ := isLFPPKernel_kappa0 (d := d)
  refine ⟨hκ.contDiff, hκ.nonneg, fun x hx => ConformalDimension.Field.kappa0_eq_zero hx, hκ.radial,
    hκ.integral_sq, fun x => ?_, ConformalDimension.Field.contDiff_kk,
    fun x y h => ConformalDimension.Field.kk_eq_of_norm_eq h, fun n c p => kk_posDef c p,
    fun x hx => ConformalDimension.Field.kk_eq_zero hx, ConformalDimension.Field.kk_zero⟩
  show HigherDimLFPP.autoCorr (kappa0 d) x = _
  rw [← HigherDimLFPP.autoCorr_neg, HigherDimLFPP.autoCorr]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [neg_sub]
  congr 2

/-! ## The Gram matrix of the shells -/

/-- Shells of different index are orthogonal (disjoint scale bands). -/
theorem inner_shellVec_of_ne {n m : ℤ} (h : n ≠ m) (x y : Rd d) :
    ⟪shellVec d n x, shellVec d m y⟫ = 0 := by
  refine HigherDimLFPP.inner_bandVec_eq_zero_of_le isLFPPKernel_kappa0 (Real.exp_pos _) (Real.exp_pos _) ?_ _ _
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr h
    exact (min_le_right _ _).trans ((Real.exp_le_exp.2 (by linarith)).trans (le_max_left _ _))
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr h
    exact (min_le_left _ _).trans ((Real.exp_le_exp.2 (by linarith)).trans (le_max_right _ _))

/-- The covariance (7): `⟪shellVec n x, shellVec n y⟫ = ∫₀¹ k(e^t (x − y)) dt`. -/
theorem inner_shellVec_self (n : ℤ) (x y : Rd d) :
    ⟪shellVec d n x, shellVec d n y⟫ = ∫ t in (0 : ℝ)..1, kk d (Real.exp t • (x - y)) := by
  rw [← ConformalDimension.Chaos.bandG_eq_integral_exp zero_le_one,
    ConformalDimension.Chaos.bandG_eq_intervalIntegral zero_le_one, shellVec, shellVec,
    HigherDimLFPP.inner_bandVec isLFPPKernel_kappa0 (Real.exp_pos _) (Real.exp_pos _), max_self, min_self,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (Real.exp_le_exp.2 (by linarith))]
  set c : ℝ := Real.exp (-(n : ℝ)) with hc
  have hc0 : c ≠ 0 := (Real.exp_pos _).ne'
  set g : ℝ → ℝ := fun r => kk d (r⁻¹ • (x - y)) / r with hg
  have e1 : ∀ t : ℝ, HigherDimLFPP.autoCorr (kappa0 d) (t⁻¹ • (c • x - c • y)) / t = g (t / c) / c := by
    intro t
    rw [hg]
    dsimp only
    rw [← smul_sub, smul_smul, inv_div, inv_mul_eq_div, div_div, div_mul_cancel₀ t hc0]
  calc (∫ t in Real.exp (-(n : ℝ) - 1)..c, HigherDimLFPP.autoCorr (kappa0 d) (t⁻¹ • (c • x - c • y)) / t)
      = ∫ t in Real.exp (-(n : ℝ) - 1)..c, g (t / c) / c := intervalIntegral.integral_congr fun t _ => e1 t
    _ = (∫ t in Real.exp (-(n : ℝ) - 1)..c, g (t / c)) / c := by rw [intervalIntegral.integral_div]
    _ = (c • ∫ t in Real.exp (-(n : ℝ) - 1) / c..c / c, g t) / c := by
        rw [intervalIntegral.integral_comp_div g hc0]
    _ = ∫ t in Real.exp (-1)..1, g t := by
        rw [smul_eq_mul, mul_div_cancel_left₀ _ hc0, div_self hc0, hc, ← Real.exp_sub]
        congr 2
        ring

/-- `Var F_n(x) = 1`: `‖shellVec n x‖² = 1` (LM l. 127, 211). -/
theorem norm_shellVec_sq (n : ℤ) (x : Rd d) : ‖shellVec d n x‖ ^ 2 = 1 := by
  rw [shellVec, HigherDimLFPP.norm_bandVec_sq isLFPPKernel_kappa0 (Real.exp_pos _)
    (Real.exp_le_exp.2 (by linarith)), ← Real.exp_sub]
  simp

/-! ## Law transfer between white noises with equal Gram matrices -/

section Transfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {W : WN d → Ω → ℝ} {W' : WN d → Ω' → ℝ}

/-- Two white-noise families with the same Gram matrix have the same law (product σ-algebra). -/
theorem map_eq_of_inner_eq (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {T : Type*} (u : T → WN d)
    (v : T → WN d) (huv : ∀ s t, ⟪u s, u t⟫ = ⟪v s, v t⟫) :
    P.map (fun ω t => W (u t) ω) = P'.map (fun ω t => W' (v t) ω) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  refine LQGMetric.WhiteNoise.map_eq_of_forall_finset'
    (measurable_pi_iff.2 fun t => hW.measurable (u t)).aemeasurable
    (measurable_pi_iff.2 fun t => hW'.measurable (v t)).aemeasurable fun I => ?_
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec (ι := I) (U := fun i => W (u i))
    (V := fun i => W' (v i)) (hW.hasGaussianLaw_fintype fun i : I => u i)
    (hW'.hasGaussianLaw_fintype fun i : I => v i) (fun i => hW.measurable _)
    (fun i => hW'.measurable _) (fun i => hW.memLp _ 2 ENNReal.ofNat_ne_top)
    (fun i => hW'.memLp _ 2 ENNReal.ofNat_ne_top) (fun i => hW.integral_eq_zero _)
    (fun i => hW'.integral_eq_zero _) fun i j => by rw [hW.cov_eq, hW'.cov_eq, huv]

/-- Continuous versions of two white-noise fields on `ℝ^d` with the same Gram matrix have the same law on
`C(ℝ^d, ℝ)`. -/
theorem map_contField_eq_of_inner_eq (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {u v : Rd d → WN d}
    (huv : ∀ s t, ⟪u s, u t⟫ = ⟪v s, v t⟫) {Y : Rd d → Ω → ℝ} {Y' : Rd d → Ω' → ℝ}
    (hYc : ∀ ω, Continuous fun z => Y z ω) (hYm : ∀ z, Measurable (Y z)) (hY : ∀ z, Y z =ᵐ[P] W (u z))
    (hY'c : ∀ ω, Continuous fun z => Y' z ω) (hY'm : ∀ z, Measurable (Y' z))
    (hY' : ∀ z, Y' z =ᵐ[P'] W' (v z)) :
    P.map (HigherDimLFPP.contField Y hYc) = P'.map (HigherDimLFPP.contField Y' hY'c) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  refine HigherDimLFPP.map_contField_eq_of_map_eq hYc hYm hY'c hY'm ?_
  rw [map_eq_of_forall_ae_eq (measurable_pi_iff.2 hYm).aemeasurable
      (measurable_pi_iff.2 fun t => hW.measurable (u t)).aemeasurable hY,
    map_eq_of_forall_ae_eq (measurable_pi_iff.2 hY'm).aemeasurable
      (measurable_pi_iff.2 fun t => hW'.measurable (v t)).aemeasurable hY']
  exact map_eq_of_inner_eq hW hW' u v huv

end Transfer

/-! ## Continuous shell versions on a white noise -/

/-- A continuous version of the shell field `x ↦ W(shellVec d n x)`. -/
theorem exists_shellVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (n : ℤ) :
    ∃ Y : Rd d → Ω → ℝ, (∀ ω, Continuous fun z => Y z ω) ∧ (∀ z, Measurable (Y z)) ∧
      ∀ z, Y z =ᵐ[P] W (shellVec d n z) := by
  obtain ⟨H, hH⟩ := HigherDimLFPP.exists_isBandVersion isLFPPKernel_kappa0 hW
    (Real.exp_pos (-(n : ℝ) - 1)) (Real.exp (-(n : ℝ)))
  exact ⟨fun z ω => H (Real.exp (-(n : ℝ)) • z) ω,
    fun ω => (hH.continuous ω).comp (continuous_const_smul _), fun z => hH.measurable _,
    fun z => hH.ae_eq _⟩

/-- The comap of a random element of `C(ℝ^d, ℝ)` along its Borel σ-algebra is the σ-algebra of the process. -/
theorem comap_continuousMap {Ω : Type*} (G : Ω → C(Rd d, ℝ)) :
    MeasurableSpace.comap G ContinuousMap.measurableSpace =
      MeasurableSpace.comap (fun ω z => G ω z) MeasurableSpace.pi := by
  rw [HigherDimLFPP.measurableSpace_continuousMap_eq_comap, MeasurableSpace.comap_comp]
  rfl

/-- Random elements of `C(ℝ^d, ℝ)` that are versions of two white-noise fields with the same Gram matrix have the
same law. -/
theorem map_field_eq_of_inner_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {W : WN d → Ω → ℝ} {W' : WN d → Ω' → ℝ} (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W')
    {u v : Rd d → WN d} (huv : ∀ s t, ⟪u s, u t⟫ = ⟪v s, v t⟫) {G : Ω → C(Rd d, ℝ)} {G' : Ω' → C(Rd d, ℝ)}
    (hGm : Measurable G) (hG'm : Measurable G') (hG : ∀ z, (fun ω => G ω z) =ᵐ[P] W (u z))
    (hG' : ∀ z, (fun ω => G' ω z) =ᵐ[P'] W' (v z)) : P.map G = P'.map G' :=
  map_contField_eq_of_inner_eq hW hW' huv (Y := fun z ω => G ω z) (Y' := fun z ω => G' ω z)
    (fun ω => (G ω).continuous) (fun z => (ContinuousMap.measurable_eval z).comp hGm) hG
    (fun ω => (G' ω).continuous) (fun z => (ContinuousMap.measurable_eval z).comp hG'm) hG'

/-- A measurable family of continuous shells on any white noise. -/
theorem exists_shellFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) :
    ∃ F : Ω → ℤ → C(Rd d, ℝ), Measurable F ∧ ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x) := by
  choose Y hYc hYm hY using fun n : ℤ => exists_shellVersion hW n
  exact ⟨fun ω n => HigherDimLFPP.contField (Y n) (hYc n) ω,
    measurable_pi_iff.2 fun n => HigherDimLFPP.measurable_contField (hYc n) (hYm n), fun n x => hY n x⟩

section Shells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- Shells of any white-noise realization are independent. -/
theorem iIndepFun_shell (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)}
    (hF : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) :
    iIndepFun (fun n ω => F ω n) P := by
  have h0 := hW.iIndepFun_of_ae_eq (K := ℤ) (S := fun _ => Rd d) (fun n z => shellVec d n z)
    (fun n m hnm s t => inner_shellVec_of_ne hnm s t) (X := fun n z ω => F ω n z) hF
  rw [iIndepFun_iff_iIndep] at h0 ⊢
  convert h0 using 1
  funext n
  exact comap_continuousMap (fun ω => F ω n)

/-- The law of a shell does not depend on the white noise nor on the index. -/
theorem map_shell_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W' : WN d → Ω' → ℝ}
    (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {F : Ω → ℤ → C(Rd d, ℝ)} {F' : Ω' → ℤ → C(Rd d, ℝ)}
    (hFm : Measurable F) (hF'm : Measurable F')
    (hF : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x))
    (hF' : ∀ (n : ℤ) (x : Rd d), (fun ω => F' ω n x) =ᵐ[P'] W' (shellVec d n x)) (n m : ℤ) :
    P.map (fun ω => F ω n) = P'.map (fun ω => F' ω m) :=
  map_field_eq_of_inner_eq hW hW' (fun s t => by rw [inner_shellVec_self, inner_shellVec_self])
    ((measurable_pi_apply n).comp hFm) ((measurable_pi_apply m).comp hF'm) (hF n) (hF' m)

theorem measurable_comp_addRight (a : Rd d) :
    Measurable fun f : C(Rd d, ℝ) => f.comp (ContinuousMap.addRight a) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => ContinuousMap.measurable_eval _

/-- Stationarity: the law of a shell is invariant under translations of `ℝ^d`. -/
theorem map_shell_comp_transl (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)} (hFm : Measurable F)
    (hF : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) (n : ℤ) (a : Rd d) :
    (P.map fun ω => F ω n).map (fun f : C(Rd d, ℝ) => f.comp (ContinuousMap.addRight a)) = P.map fun ω => F ω n := by
  have hm : Measurable fun ω => F ω n := (measurable_pi_apply n).comp hFm
  rw [Measure.map_map (measurable_comp_addRight a) hm]
  exact map_field_eq_of_inner_eq hW hW (u := fun z => shellVec d n (z + a)) (v := fun z => shellVec d n z)
    (fun s t => by rw [inner_shellVec_self, inner_shellVec_self, add_sub_add_right_eq_sub])
    ((measurable_comp_addRight a).comp hm) hm (fun z => hF n (z + a)) (hF n)

/-- **Node `LM:eq7`** (LM (7), l. 169–171; `Var F_0(0) = 1`, l. 127, 211). The shells `F_n(x) = W(shellVec d n x)` of
any white-noise realization (continuous versions, measurable as a sequence in `C(ℝ^d, ℝ)`) are independent, identically
distributed, stationary, centered Gaussian fields with `Var F_n(x) = 1` and
`Cov(F_n(x), F_n(y)) = ∫₀¹ k(e^t (x − y)) dt`, `k = kk d` the kernel of `shellKernel_spec`.
(Continuous, not `C^∞`, sample paths: contract GCR C2.) -/
theorem shell_eq7 (hW : IsWhiteNoise P W) {F : Ω → ℤ → C(Rd d, ℝ)} (hFm : Measurable F)
    (hF : ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) :
    iIndepFun (fun n ω => F ω n) P ∧ (∀ n m : ℤ, P.map (fun ω => F ω n) = P.map (fun ω => F ω m)) ∧
      ∀ n : ℤ, (∀ a : Rd d, (P.map fun ω => F ω n).map (fun f : C(Rd d, ℝ) => f.comp (ContinuousMap.addRight a)) =
          P.map fun ω => F ω n) ∧
        IsGaussianProcess (fun x ω => F ω n x) P ∧ (∀ x, ∫ ω, F ω n x ∂P = 0) ∧
        (∀ x, Var[fun ω => F ω n x; P] = 1) ∧
        ∀ x y, cov[fun ω => F ω n x, fun ω => F ω n y; P] = ∫ t in (0 : ℝ)..1, kk d (Real.exp t • (x - y)) := by
  refine ⟨iIndepFun_shell hW hF, map_shell_eq hW hW hFm hFm hF hF, fun n =>
    ⟨map_shell_comp_transl hW hFm hF n, (hW.isGaussianProcess_comp (shellVec d n)).congr fun x => (hF n x).symm,
      fun x => ?_, fun x => ?_, fun x y => ?_⟩⟩
  · rw [integral_congr_ae (hF n x), hW.integral_eq_zero]
  · rw [variance_congr (hF n x), hW.variance_eq, norm_shellVec_sq]
  · rw [HigherDimLFPP.covariance_congr_ae (hF n x) (hF n y), hW.cov_eq, inner_shellVec_self]

end Shells

/-! ## The headline -/

/-- The shell law with all its properties: `μF` is the law of `F_0` on a reference white noise. -/
theorem exists_shellLaw_spec :
    ∃ μF : Measure C(Rd d, ℝ), IsProbabilityMeasure μF ∧ μF.map (fun f => f 0) = gaussianReal 0 1 ∧
      (∀ a : Rd d, μF.map (fun f : C(Rd d, ℝ) => f.comp (ContinuousMap.addRight a)) = μF) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∃ F : Ω → ℤ → C(Rd d, ℝ), Measurable F ∧
          P.map F = Measure.infinitePi (fun _ : ℤ => μF) ∧
          ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x) := by
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise d
  have := hW₀.isProbabilityMeasure
  obtain ⟨F₀, hF₀m, hF₀⟩ := exists_shellFamily hW₀
  have hm₀ : Measurable fun ω => F₀ ω 0 := (measurable_pi_apply 0).comp hF₀m
  refine ⟨LQGDimension.ExistAsm.stdP.map fun ω => F₀ ω 0, inferInstance, ?_,
    fun a => map_shell_comp_transl hW₀ hF₀m hF₀ 0 a, ?_⟩
  · rw [Measure.map_map (ContinuousMap.measurable_eval 0) hm₀]
    have e : ((fun f : C(Rd d, ℝ) => f 0) ∘ fun ω => F₀ ω 0) = fun ω => F₀ ω 0 0 := rfl
    rw [e, Measure.map_congr (hF₀ 0 0), (hW₀.hasLaw_single _).map_eq, norm_shellVec_sq]
    simp
  · intro Ω _ P _ W hW
    obtain ⟨F, hFm, hF⟩ := exists_shellFamily hW
    refine ⟨F, hFm, ?_, hF⟩
    have hX : ∀ n, Measurable fun ω => F ω n := fun n => (measurable_pi_apply n).comp hFm
    rw [(iIndepFun_shell hW hF).map_fun_eq_infinitePi_map hX]
    congr 1
    funext n
    exact map_shell_eq hW hW₀ hFm hF₀m hF hF₀ n 0

/-- **SH-BAND headline** (A9, `LM:eq7`; probe `planning/drafts/PLAN-LM/Probe.lean` l. 306–312): iid shells with a law
`μF` on `C(ℝ^d, ℝ)`, `F_0(0) ∼ N(0,1)`, on every white noise. -/
theorem exists_shellLaw (hd : 2 ≤ d) [NeZero d] :
    ∃ μF : Measure C(Rd d, ℝ), IsProbabilityMeasure μF ∧ μF.map (fun f => f 0) = gaussianReal 0 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∃ F : Ω → ℤ → C(Rd d, ℝ), Measurable F ∧
          P.map F = Measure.infinitePi (fun _ : ℤ => μF) ∧
          ∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x) := by
  have _ := hd
  obtain ⟨μF, h1, h2, -, h4⟩ := exists_shellLaw_spec (d := d)
  exact ⟨μF, h1, h2, h4⟩

/-- **Node `ext:smooth-gaussian-field`** (external, LM l. 169; as amended by contract GCR C2: continuous, not `C^∞`,
versions). There are iid stationary centered Gaussian fields `(F_n)_{n ∈ ℤ}` on `ℝ^d` with continuous sample paths and
`Cov(F_n(x), F_n(y)) = ∫₀¹ k(e^t (x − y)) dt`: realized on every white noise, with a common law `μF` on `C(ℝ^d, ℝ)`
(translation invariant). -/
theorem exists_shellField :
    ∃ μF : Measure C(Rd d, ℝ), IsProbabilityMeasure μF ∧
      (∀ a : Rd d, μF.map (fun f : C(Rd d, ℝ) => f.comp (ContinuousMap.addRight a)) = μF) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∃ F : Ω → ℤ → C(Rd d, ℝ), Measurable F ∧
          P.map F = Measure.infinitePi (fun _ : ℤ => μF) ∧
          ∀ n : ℤ, IsGaussianProcess (fun x ω => F ω n x) P ∧ (∀ x, ∫ ω, F ω n x ∂P = 0) ∧
            ∀ x y, cov[fun ω => F ω n x, fun ω => F ω n y; P] =
              ∫ t in (0 : ℝ)..1, kk d (Real.exp t • (x - y)) := by
  obtain ⟨μF, h1, -, h3, h4⟩ := exists_shellLaw_spec (d := d)
  refine ⟨μF, h1, h3, fun {Ω} _ P _ W hW => ?_⟩
  obtain ⟨F, hFm, hlaw, hF⟩ := h4 P W hW
  obtain ⟨-, -, h⟩ := shell_eq7 hW hFm hF
  exact ⟨F, hFm, hlaw, fun n => ⟨(h n).2.1, (h n).2.2.1, (h n).2.2.2.2⟩⟩

end LocalMeasureNonexistence.Shell
