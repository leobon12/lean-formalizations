import SmallParameterAllDim.Conformal.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The Möbius pullback of test functions (packet C2 of `blueprint/C.md`)

[C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`) p. 2 after (1.7): the distributional
composition `(h∘ϕ⁻¹, ρ) = (h, (ρ∘ϕ) J_ϕ)`; G (1.3), p. 3. With `J_ϕ = σ^d` (`IsMobNbhd.abs_det_fderiv`, packet C1) the
pullback of a test function `g` is `τg = 1_W σ^d (g∘ϕ)` (`IsMobPull`, `Conformal/Defs.lean`).

Port of SmallGammaGeodesics' planar `CC/Pullback.lean` (CC1) and `CC/LocalPull.lean` (CC12a) from `ℂ` with `|ϕ'|²` to
`ℝ^d` with `σ^d`. Throughout, `IsMobNbhd ϕ σ W V` and `ψ` is any left inverse of `ϕ` on `W`
(`hψ : ∀ x ∈ W, ψ (ϕ x) = x`, e.g. `Function.invFunOn ϕ W`; AUD-C0 m1).

* `mobPullFun ϕ σ W g = 1_W σ^d (g∘ϕ)` (function level); `isMobPull_iff`;
* **`exists_mobPull`**: for `tsupport g ⊆ ϕ '' V` there is a test function `τg` with `IsMobPull ϕ σ W g τg`, and
  `tsupport τg ⊆ V` (`mobPullTest`, explicit; `IsMobPull.tsupport_subset`: `tsupport τg ⊆ ψ '' tsupport g`);
  `IsMobPull.eq` (uniqueness);
* **`IsMobPull.integral_mul`** (change of variables `y = ϕ x`, Mathlib's `integral_image_eq_integral_abs_det_fderiv_smul`
  with Jacobian `|det Dϕ| = σ^d`): `∫ τg · u = ∫ g · (u∘ψ)` for **every** `u : ℝ^d → ℝ` (no integrability needed);
  consequences `IsMobPull.integral_eq` (`∫ τg = ∫ g`) and `IsMobPull.integral_log_mul`
  (`∫ log σ · τg = ∫ log σ(ψ y) · g(y) dy = −∫ log σ_ψ · g` with `σ_ψ = 1/σ∘ψ`, the drift term of `IsMobCoupling`);
* composition: `IsMobPull.inv_of`, `IsMobPull.of_inv`, `IsMobPull.comp_inv` (pulling back along `ψ` with scale
  `(σ∘ψ)⁻¹` on `ϕ '' W`, the class of `IsMobNbhd.inverse`, undoes the pullback);
* **continuity on `𝓓_K`**: the seminorm estimate `mobPullFun_iteratedFDeriv_bound`, the continuous linear maps
  `mobPullK : 𝓓_K → 𝓓_{ψ(K)}` and `mobPullOnCLM : 𝓓(O) → 𝓓(ℝ^d)` (`O ⊆ ϕ(W)` open), and the packet forms
  `exists_mobPullCLM` (a continuous linear `T : 𝓓_K → 𝓓(ℝ^d)` with `IsMobPull ϕ σ W g (T g)`, `K ⊆ ϕ(V)`),
  `IsMobPull.tendsto` (`g_i → g` in `𝓓_K` ⇒ `τg_i → τg` in `𝓓(ℝ^d)`) and `IsMobPull.tendsto_apply`
  (`h(τg_i) → h(τg)` for every distribution `h`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Function TopologicalSpace
open scoped Distributions

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

private lemma natCast_le_top_c2 (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

/-- A function smooth on an open `U` and vanishing off a compact `K ⊆ U` is smooth (the `ℝ^d` copy of
`QuantumZipper.K3.contDiff_of_contDiffOn_of_support_subset`, which is stated on `ℂ`). -/
theorem contDiff_of_contDiffOn_of_eq_zero {d : ℕ} {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : Rd d → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hzero : ∀ z ∉ K, f z = 0) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hcompl : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f Kᶜ :=
      ContDiffOn.congr contDiffOn_const fun z hz => hzero z hz
    exact hcompl.contDiffAt (hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKU h))

variable {d : ℕ} {ϕ ψ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-! ## 1. Left inverses -/

theorem leftInv_mem (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {y : Rd d} (hy : y ∈ ϕ '' W) : ψ y ∈ W := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hψ x hx]
  exact hx

theorem apply_leftInv (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {y : Rd d} (hy : y ∈ ϕ '' W) : ϕ (ψ y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hψ x hx]

theorem IsMobNbhd.subset (hϕ : IsMobNbhd ϕ σ W V) : V ⊆ W :=
  subset_closure.trans hϕ.closure_subset

theorem IsMobNbhd.image_subset (hϕ : IsMobNbhd ϕ σ W V) : ϕ '' V ⊆ ϕ '' W :=
  image_mono hϕ.subset

theorem IsMobNbhd.continuousOn_leftInverse (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) :
    ContinuousOn ψ (ϕ '' W) :=
  (hϕ.contDiffOn_leftInverse hψ).continuousOn

/-! ## 2. The pullback of functions -/

/-- **The Möbius pullback of a function**: `τg = 1_W · σ^d · (g∘ϕ)` ([C] p. 2, `J_ϕ = σ^d`). -/
def mobPullFun (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W : Set (Rd d)) (g : Rd d → ℝ) : Rd d → ℝ :=
  W.indicator fun y => σ y ^ d * g (ϕ y)

theorem isMobPull_iff {g τg : TestRd d} : IsMobPull ϕ σ W g τg ↔ ⇑τg = mobPullFun ϕ σ W g :=
  ⟨fun h => funext h, fun h x => congrFun h x⟩

section PullFun

variable {g : Rd d → ℝ}

theorem mobPullFun_of_mem {x : Rd d} (hx : x ∈ W) : mobPullFun ϕ σ W g x = σ x ^ d * g (ϕ x) := by
  rw [mobPullFun, indicator_of_mem hx]

theorem mobPullFun_of_notMem {x : Rd d} (hx : x ∉ W) : mobPullFun ϕ σ W g x = 0 := by
  rw [mobPullFun, indicator_of_notMem hx]

/-- `τg` vanishes off `ψ '' tsupport g`. -/
theorem mobPullFun_eq_zero (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {x : Rd d} (hx : x ∉ ψ '' tsupport g) :
    mobPullFun ϕ σ W g x = 0 := by
  by_cases hxW : x ∈ W
  · rw [mobPullFun_of_mem hxW]
    have : g (ϕ x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨ϕ x, h, hψ x hxW⟩
    rw [this, mul_zero]
  · exact mobPullFun_of_notMem hxW

/-- `ψ '' tsupport g ⊆ S` when `tsupport g ⊆ ϕ '' S` and `S ⊆ W`. -/
theorem leftInv_image_tsupport_subset (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {S : Set (Rd d)} (hS : S ⊆ W)
    (hg : tsupport g ⊆ ϕ '' S) : ψ '' tsupport g ⊆ S := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hg hy
  rw [hψ x (hS hx)]
  exact hx

theorem isCompact_leftInv_image_tsupport (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (hgc : HasCompactSupport g) (hg : tsupport g ⊆ ϕ '' W) : IsCompact (ψ '' tsupport g) :=
  hgc.isCompact.image_of_continuousOn ((hϕ.continuousOn_leftInverse hψ).mono hg)

theorem hasCompactSupport_mobPullFun (hϕ : IsMobNbhd ϕ σ W V) (hgc : HasCompactSupport g)
    (hg : tsupport g ⊆ ϕ '' W) : HasCompactSupport (mobPullFun ϕ σ W g) :=
  HasCompactSupport.intro
    (isCompact_leftInv_image_tsupport hϕ (fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx) hgc hg)
    fun _ hx => mobPullFun_eq_zero (fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx) hx

/-- **`tsupport τg ⊆ ψ '' tsupport g`**. -/
theorem tsupport_mobPullFun_subset (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (hgc : HasCompactSupport g) (hg : tsupport g ⊆ ϕ '' W) :
    tsupport (mobPullFun ϕ σ W g) ⊆ ψ '' tsupport g :=
  closure_minimal (fun _ hx => by_contra fun h => hx (mobPullFun_eq_zero hψ h))
    (isCompact_leftInv_image_tsupport hϕ hψ hgc hg).isClosed

/-- the weight `σ^d (g∘ϕ)` is smooth on `W` -/
theorem contDiffOn_mobWeight (hϕ : IsMobNbhd ϕ σ W V) (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => σ y ^ d * g (ϕ y)) W :=
  (hϕ.contDiffOn_scale.pow d).mul (hgd.comp_contDiffOn hϕ.contDiffOn_map)

/-- **`τg` is smooth** when `g` is smooth with compact support in `ϕ '' W`. -/
theorem contDiff_mobPullFun (hϕ : IsMobNbhd ϕ σ W V) (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g) (hg : tsupport g ⊆ ϕ '' W) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mobPullFun ϕ σ W g) := by
  have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  refine contDiff_of_contDiffOn_of_eq_zero hϕ.isOpen_W
    (isCompact_leftInv_image_tsupport hϕ hψ hgc hg)
    ((leftInv_image_tsupport_subset hψ subset_rfl) hg) ?_ fun x hx => mobPullFun_eq_zero hψ hx
  exact (contDiffOn_mobWeight hϕ hgd).congr fun x hx => mobPullFun_of_mem hx

/-! ### Change of variables -/

/-- **Change of variables** `y = ϕ x`: `∫ τg · u = ∫ g · (u∘ψ)` for **every** `u`, when `g` vanishes off `ϕ '' W`.
No integrability is needed: Mathlib's `integral_image_eq_integral_abs_det_fderiv_smul` holds for every integrand, and the
Jacobian is `|det Dϕ(x)| = σ(x)^d` (`IsMobNbhd.abs_det_fderiv`). -/
theorem integral_mobPullFun_mul (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (hg : ∀ y ∉ ϕ '' W, g y = 0) (u : Rd d → ℝ) :
    ∫ x, mobPullFun ϕ σ W g x * u x = ∫ y, g y * u (ψ y) := by
  have hWm : MeasurableSet W := hϕ.isOpen_W.measurableSet
  have h1 : ∫ x, mobPullFun ϕ σ W g x * u x = ∫ x in W, mobPullFun ϕ σ W g x * u x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [mobPullFun_of_notMem hx, zero_mul]
  have hderiv : ∀ x ∈ W, HasFDerivWithinAt ϕ (fderiv ℝ ϕ x) W x := fun x hx =>
    (hϕ.hasFDerivAt hx).hasFDerivWithinAt
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hWm hderiv hϕ.injOn
    (fun y => g y * u (ψ y))
  have h3 : ∫ y in ϕ '' W, g y * u (ψ y) = ∫ y, g y * u (ψ y) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [hg y hy, zero_mul]
  rw [h1, ← h3, h2]
  refine setIntegral_congr_fun hWm fun x hx => ?_
  rw [hϕ.abs_det_fderiv hx, smul_eq_mul, mobPullFun_of_mem hx, hψ x hx]
  ring

/-! ### Composition -/

/-- `τ_ϕ (τ_ψ g) = 1_W · g`, where `τ_ψ g = 1_{ϕ(W)} (σ∘ψ)^{-d} (g∘ψ)` is the pullback along `ψ` in the inverse class
(`IsMobNbhd.inverse`). -/
theorem mobPullFun_mobPullFun_leftInv (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (g : Rd d → ℝ) :
    mobPullFun ϕ σ W (mobPullFun ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) g) = W.indicator g := by
  funext x
  by_cases hx : x ∈ W
  · rw [mobPullFun_of_mem hx, mobPullFun_of_mem (mem_image_of_mem ϕ hx), hψ x hx, indicator_of_mem hx,
      inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hϕ.scale_pos x hx).ne'), one_mul]
  · rw [mobPullFun_of_notMem hx, indicator_of_notMem hx]

/-- `τ_ψ (τ_ϕ g) = 1_{ϕ(W)} · g`. -/
theorem mobPullFun_leftInv_mobPullFun (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (g : Rd d → ℝ) :
    mobPullFun ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (mobPullFun ϕ σ W g) = (ϕ '' W).indicator g := by
  funext y
  by_cases hy : y ∈ ϕ '' W
  · rw [mobPullFun_of_mem hy, mobPullFun_of_mem (leftInv_mem hψ hy), apply_leftInv hψ hy, indicator_of_mem hy,
      inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hϕ.scale_pos _ (leftInv_mem hψ hy)).ne'), one_mul]
  · rw [mobPullFun_of_notMem hy, indicator_of_notMem hy]

end PullFun

/-! ## 3. Test functions: existence, supports, change of variables, composition -/

section TestFunctions

/-- **The Möbius pullback of a test function** supported in `ϕ '' W`. -/
def mobPullTest (hϕ : IsMobNbhd ϕ σ W V) (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) : TestRd d where
  toFun := mobPullFun ϕ σ W g
  contDiff' := contDiff_mobPullFun hϕ g.contDiff g.hasCompactSupport hg
  hasCompactSupport' := hasCompactSupport_mobPullFun hϕ g.hasCompactSupport hg
  tsupport_subset' := subset_univ _

theorem coe_mobPullTest (hϕ : IsMobNbhd ϕ σ W V) (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) :
    ⇑(mobPullTest hϕ g hg) = mobPullFun ϕ σ W g :=
  rfl

theorem isMobPull_mobPullTest (hϕ : IsMobNbhd ϕ σ W V) (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) :
    IsMobPull ϕ σ W g (mobPullTest hϕ g hg) :=
  fun _ => rfl

/-- The pullback is unique. -/
theorem IsMobPull.eq {g τ₁ τ₂ : TestRd d} (h₁ : IsMobPull ϕ σ W g τ₁) (h₂ : IsMobPull ϕ σ W g τ₂) : τ₁ = τ₂ :=
  TestFunction.ext fun x => (h₁ x).trans (h₂ x).symm

/-- **`tsupport τg ⊆ ψ '' tsupport g`**. -/
theorem IsMobPull.tsupport_subset (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hτ : IsMobPull ϕ σ W g τg) :
    tsupport (τg : Rd d → ℝ) ⊆ ψ '' tsupport g := by
  rw [isMobPull_iff.1 hτ]
  exact tsupport_mobPullFun_subset hϕ hψ g.hasCompactSupport hg

/-- **`tsupport τg ⊆ V`** when `tsupport g ⊆ ϕ '' V`. -/
theorem IsMobPull.tsupport_subset_V (hϕ : IsMobNbhd ϕ σ W V) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V) (hτ : IsMobPull ϕ σ W g τg) : tsupport (τg : Rd d → ℝ) ⊆ V := by
  have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  exact (hτ.tsupport_subset hϕ hψ (hg.trans hϕ.image_subset)).trans
    (leftInv_image_tsupport_subset hψ hϕ.subset hg)

/-- **C2, existence** ([C] p. 2 after (1.7)): the Möbius pullback `τg = 1_W σ^d (g∘ϕ)` of a test function supported in
`ϕ(V)` is a test function on `ℝ^d` (smooth, compactly supported), supported in `V`. -/
theorem exists_mobPull (hϕ : IsMobNbhd ϕ σ W V) (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V) :
    ∃ τg : TestRd d, IsMobPull ϕ σ W g τg ∧ tsupport (τg : Rd d → ℝ) ⊆ V :=
  ⟨mobPullTest hϕ g (hg.trans hϕ.image_subset), isMobPull_mobPullTest _ _ _,
    (isMobPull_mobPullTest hϕ g _).tsupport_subset_V hϕ hg⟩

/-- the version for `tsupport g ⊆ ϕ '' W` (the support of `τg` is then the compact `ψ '' tsupport g ⊆ W`) -/
theorem exists_mobPull_of_subset (hϕ : IsMobNbhd ϕ σ W V) (g : TestRd d) (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) :
    ∃ τg : TestRd d, IsMobPull ϕ σ W g τg :=
  ⟨mobPullTest hϕ g hg, isMobPull_mobPullTest _ _ _⟩

theorem eq_zero_of_notMem_image {g : Rd d → ℝ} (hg : tsupport g ⊆ ϕ '' W)
    {y : Rd d} (hy : y ∉ ϕ '' W) : g y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (hg h)

/-- **C2, change of variables, general form**: for `tsupport g ⊆ ϕ '' W`, `∫ τg · u = ∫ g · (u∘ψ)` for every `u`. -/
theorem IsMobPull.integral_mul' (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hτ : IsMobPull ϕ σ W g τg) (u : Rd d → ℝ) :
    ∫ x, τg x * u x = ∫ y, g y * u (ψ y) := by
  rw [isMobPull_iff.1 hτ]
  exact integral_mobPullFun_mul hϕ hψ (fun _ hy => eq_zero_of_notMem_image hg hy) u

/-- **C2, change of variables** (`y = ϕ x`, Jacobian `|det Dϕ| = σ^d`): for `tsupport g ⊆ ϕ '' V` and the pullback
`τg = 1_W σ^d (g∘ϕ)`, `∫ τg(x) u(x) dx = ∫ g(y) u(ψ y) dy` for **every** `u : ℝ^d → ℝ` (both sides are Bochner
integrals; no integrability hypothesis is needed). -/
theorem IsMobPull.integral_mul (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V) (hτ : IsMobPull ϕ σ W g τg) (u : Rd d → ℝ) :
    ∫ x, τg x * u x = ∫ y, g y * u (ψ y) :=
  hτ.integral_mul' hϕ hψ (hg.trans hϕ.image_subset) u

/-- `∫ τg = ∫ g` (mean-zero tests pull back to mean-zero tests). -/
theorem IsMobPull.integral_eq (hϕ : IsMobNbhd ϕ σ W V) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hτ : IsMobPull ϕ σ W g τg) : ∫ x, τg x = ∫ y, g y := by
  have h := hτ.integral_mul' hϕ (fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx) hg (fun _ => 1)
  simpa only [mul_one] using h

/-- **The drift term of the coupling**: `∫ log σ · τg = ∫ g · log σ(ψ ·)`. -/
theorem IsMobPull.integral_log_mul (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hτ : IsMobPull ϕ σ W g τg) :
    ∫ x, Real.log (σ x) * τg x = ∫ y, Real.log (σ (ψ y)) * g y := by
  have h := hτ.integral_mul' hϕ hψ hg (fun x => Real.log (σ x))
  simp_rw [mul_comm (Real.log _) (τg _), h, mul_comm (g _)]

/-- **The drift term, with `σ_ψ = 1/σ∘ψ`** ([C] (1.7), G (1.3)): `∫ log σ · τg = −∫ log σ_ψ · g`. -/
theorem IsMobPull.integral_log_mul_eq_neg (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    {g τg : TestRd d} (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hτ : IsMobPull ϕ σ W g τg) :
    ∫ x, Real.log (σ x) * τg x = -∫ y, Real.log (σ (ψ y))⁻¹ * g y := by
  rw [hτ.integral_log_mul hϕ hψ hg, ← integral_neg]
  congr 1
  funext y
  rw [Real.log_inv]
  ring

/-- **Composition**: if `τψg` is the `ψ`-pullback (inverse class, scale `(σ∘ψ)⁻¹` on `ϕ '' W`) of a `g` vanishing off
`W`, then `g` is the `ϕ`-pullback of `τψg`. -/
theorem IsMobPull.of_inv (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τψg : TestRd d}
    (hg : ∀ x ∉ W, g x = 0) (h₁ : IsMobPull ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) g τψg) :
    IsMobPull ϕ σ W τψg g := by
  intro x
  have h := congrFun (mobPullFun_mobPullFun_leftInv hϕ hψ g) x
  rw [← isMobPull_iff.1 h₁] at h
  change g x = mobPullFun ϕ σ W τψg x
  rw [h]
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hg x hx]

/-- **Composition**: `τ_ϕ (τ_ψ g) = g` for `g` supported in `V`. -/
theorem IsMobPull.comp_inv (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τψg ττg : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ V) (h₁ : IsMobPull ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) g τψg)
    (h₂ : IsMobPull ϕ σ W τψg ττg) : ττg = g :=
  h₂.eq (h₁.of_inv hϕ hψ fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (hϕ.subset (hg h)))

/-- **Composition, other order**: if `τg` is the `ϕ`-pullback of `g` (vanishing off `ϕ '' W`), then `g` is the
`ψ`-pullback of `τg` in the inverse class. -/
theorem IsMobPull.inv_of (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {g τg : TestRd d}
    (hg : ∀ y ∉ ϕ '' W, g y = 0) (h₁ : IsMobPull ϕ σ W g τg) :
    IsMobPull ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) τg g := by
  intro y
  have h := congrFun (mobPullFun_leftInv_mobPullFun hϕ hψ g) y
  rw [← isMobPull_iff.1 h₁] at h
  change g y = mobPullFun ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) τg y
  rw [h]
  by_cases hy : y ∈ ϕ '' W
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, hg y hy]

end TestFunctions

/-! ## 4. Continuity on `𝓓_K` -/

section Bound

/-- On `W`, the pullback is locally the smooth function `σ^d (g∘ϕ)`, so its iterated derivatives are those of that
function within `W`. -/
theorem iteratedFDeriv_mobPullFun_eq (hW : IsOpen W) (g : Rd d → ℝ) (n : ℕ) {x : Rd d} (hx : x ∈ W) :
    iteratedFDeriv ℝ n (mobPullFun ϕ σ W g) x =
      iteratedFDerivWithin ℝ n (fun y => σ y ^ d * (g ∘ ϕ) y) W x := by
  rw [iteratedFDerivWithin_of_isOpen n hW hx]
  refine Filter.EventuallyEq.eq_of_nhds ?_
  refine Filter.EventuallyEq.iteratedFDeriv ℝ ?_ n
  filter_upwards [hW.mem_nhds hx] with y hy
  rw [mobPullFun_of_mem hy]
  rfl

/-- **Seminorm estimate for the Möbius pullback.** On a compact `A ⊆ W`, `‖Dⁿ(τg)(x)‖ ≤ C · S` whenever
`‖Dʲ g‖ ≤ S` for all `j ≤ n` (Leibniz and Faà di Bruno within the open set `W`). -/
theorem mobPullFun_iteratedFDeriv_bound (hϕ : IsMobNbhd ϕ σ W V) {A : Set (Rd d)} (hA : IsCompact A)
    (hAW : A ⊆ W) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Rd d → ℝ) (S : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ S) →
      ∀ x ∈ A, ‖iteratedFDeriv ℝ n (mobPullFun ϕ σ W g) x‖ ≤ C * S := by
  have hW := hϕ.isOpen_W
  have hWu : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  have hφ := hϕ.contDiffOn_map
  have ha : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => σ y ^ d) W := hϕ.contDiffOn_scale.pow d
  choose C₁ hC₁ using fun j : ℕ => hA.exists_bound_of_continuousOn
    ((hφ.continuousOn_iteratedFDerivWithin (natCast_le_top_c2 j) hWu).mono hAW)
  choose C₂ hC₂ using fun j : ℕ => hA.exists_bound_of_continuousOn
    ((ha.continuousOn_iteratedFDerivWithin (natCast_le_top_c2 j) hWu).mono hAW)
  set B := ∑ j ∈ Finset.range (n + 1), (|C₁ j| + |C₂ j|) with hBdef
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hbound : ∀ j ≤ n, ∀ x ∈ A,
      ‖iteratedFDerivWithin ℝ j ϕ W x‖ ≤ B ∧
        ‖iteratedFDerivWithin ℝ j (fun y => σ y ^ d) W x‖ ≤ B := by
    intro j hj x hx
    have hs : |C₁ j| + |C₂ j| ≤ B := Finset.single_le_sum
      (f := fun j => |C₁ j| + |C₂ j|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    constructor
    · exact (hC₁ j x hx).trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₂ j)]))
    · exact (hC₂ j x hx).trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₁ j)]))
  set E := 1 + B with hEdef
  have hE : 1 ≤ E := by rw [hEdef]; linarith
  refine ⟨∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * B * ((n - k).factorial * E ^ (n - k)),
    Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro g S hg hS x hx
  have hxW : x ∈ W := hAW hx
  rw [iteratedFDeriv_mobPullFun_eq hW g n hxW]
  refine (norm_iteratedFDerivWithin_mul_le ha (hg.comp_contDiffOn hφ) hWu hxW
    (natCast_le_top_c2 n)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h₁ : ‖iteratedFDerivWithin ℝ k (fun y => σ y ^ d) W x‖ ≤ B := (hbound k hk' x hx).2
  have h₂ : ‖iteratedFDerivWithin ℝ (n - k) (g ∘ ϕ) W x‖ ≤
      (n - k).factorial * S * E ^ (n - k) := by
    refine norm_iteratedFDerivWithin_comp_le (hg.contDiffOn (s := univ)) hφ
      (natCast_le_top_c2 _) uniqueDiffOn_univ hWu (mapsTo_univ _ _) hxW
      (fun j hj => ?_) (fun j hj₁ hjk => ?_)
    · rw [iteratedFDerivWithin_univ]
      exact hS j (hj.trans (Nat.sub_le n k)) _
    · refine ((hbound j (hjk.trans (Nat.sub_le n k)) x hx).1).trans ?_
      calc B ≤ E := by rw [hEdef]; linarith
        _ = E ^ 1 := (pow_one E).symm
        _ ≤ E ^ j := pow_le_pow_right₀ hE hj₁
  calc (n.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (fun y => σ y ^ d) W x‖ *
        ‖iteratedFDerivWithin ℝ (n - k) (g ∘ ϕ) W x‖
      ≤ (n.choose k : ℝ) * B * ((n - k).factorial * S * E ^ (n - k)) := by gcongr
    _ = (n.choose k : ℝ) * B * ((n - k).factorial * E ^ (n - k)) * S := by ring

end Bound

section Linear

theorem mobPullFun_add (g₁ g₂ : Rd d → ℝ) :
    mobPullFun ϕ σ W (g₁ + g₂) = mobPullFun ϕ σ W g₁ + mobPullFun ϕ σ W g₂ := by
  funext x
  by_cases hx : x ∈ W
  · simp only [mobPullFun_of_mem hx, Pi.add_apply, mul_add]
  · simp only [mobPullFun_of_notMem hx, Pi.add_apply, add_zero]

theorem mobPullFun_smul (c : ℝ) (g : Rd d → ℝ) :
    mobPullFun ϕ σ W (c • g) = c • mobPullFun ϕ σ W g := by
  funext x
  by_cases hx : x ∈ W
  · simp only [mobPullFun_of_mem hx, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [mobPullFun_of_notMem hx, Pi.smul_apply, smul_zero]

end Linear

section CLM

/-- The compact `ψ(K)` carrying the pullbacks of test functions supported in a compact `K ⊆ ϕ(W)`. -/
def mobK (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' W) : Compacts (Rd d) :=
  ⟨ψ '' K, K.isCompact.image_of_continuousOn ((hϕ.continuousOn_leftInverse hψ).mono hK)⟩

theorem coe_mobK (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' W) : (mobK hϕ hψ K hK : Set (Rd d)) = ψ '' K :=
  rfl

theorem mobK_subset (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' W) : (mobK hϕ hψ K hK : Set (Rd d)) ⊆ W := by
  rintro _ ⟨y, hy, rfl⟩
  exact leftInv_mem hψ (hK hy)

/-- `ψ(K) ⊆ V` when `K ⊆ ϕ(V)`. -/
theorem mobK_subset_V (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' V) :
    (mobK hϕ hψ K (hK.trans hϕ.image_subset) : Set (Rd d)) ⊆ V := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hK hy
  rw [hψ x (hϕ.subset hx)]
  exact hx

theorem mobPullFun_eq_zero_of_notMem_mobK (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (K : Compacts (Rd d)) (hK : (K : Set (Rd d)) ⊆ ϕ '' W) {g : Rd d → ℝ} (hg : tsupport g ⊆ K) {x : Rd d}
    (hx : x ∉ (mobK hϕ hψ K hK : Set (Rd d))) : mobPullFun ϕ σ W g x = 0 :=
  mobPullFun_eq_zero hψ fun hx' => hx (image_mono hg hx')

/-- **Continuity on `𝓓_K`**: the Möbius pullback as a continuous linear map `𝓓_K(ℝ^d) → 𝓓_{ψ(K)}(ℝ^d)`, for a compact
`K ⊆ ϕ(W)`. -/
def mobPullK (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' W) :
    𝓓^{⊤}_{K}(Rd d, ℝ) →L[ℝ] 𝓓^{⊤}_{mobK hϕ hψ K hK}(Rd d, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f => mobPullFun ϕ σ W f)
    (fun f g x => by
      change mobPullFun ϕ σ W (⇑f + ⇑g) x = _
      rw [mobPullFun_add]
      rfl)
    (fun c f x => by
      change mobPullFun ϕ σ W (c • ⇑f) x = _
      rw [mobPullFun_smul]
      rfl)
    (fun f => contDiff_mobPullFun hϕ f.contDiff f.hasCompactSupport (f.tsupport_subset.trans hK))
    (fun f x hx => mobPullFun_eq_zero_of_notMem_mobK hϕ hψ K hK f.tsupport_subset hx)
    (fun i _ => by
      obtain ⟨C, hC, hbound⟩ := mobPullFun_iteratedFDeriv_bound hϕ
        (mobK hϕ hψ K hK).isCompact (mobK_subset hϕ hψ K hK) i
      refine ⟨Finset.Iic i, C, hC, fun f x hx => ?_⟩
      refine hbound f _ f.contDiff (fun j hj y => ?_) x hx
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_def.1 (Finset.le_sup
          (f := ContDiffMapSupportedIn.seminorm ℝ (Rd d) ℝ ⊤ K) (Finset.mem_Iic.2 hj)) f))

@[simp] theorem coe_mobPullK (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) (K : Compacts (Rd d))
    (hK : (K : Set (Rd d)) ⊆ ϕ '' W) (f : 𝓓^{⊤}_{K}(Rd d, ℝ)) :
    ⇑(mobPullK hϕ hψ K hK f) = mobPullFun ϕ σ W f :=
  rfl

/-- The pullback of a test function on an open `O ⊆ ϕ(W)`, as a test function on `ℝ^d`. -/
def mobPullOn (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W) (φ : TestOn O) :
    TestRd d where
  toFun := mobPullFun ϕ σ W φ
  contDiff' := contDiff_mobPullFun hϕ φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hO)
  hasCompactSupport' := hasCompactSupport_mobPullFun hϕ φ.hasCompactSupport (φ.tsupport_subset.trans hO)
  tsupport_subset' := subset_univ _

theorem coe_mobPullOn (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W)
    (φ : TestOn O) : ⇑(mobPullOn hϕ O hO φ) = mobPullFun ϕ σ W φ :=
  rfl

/-- **Continuity on `𝓓(O)`**: the Möbius pullback as a continuous linear map `𝓓(O) → 𝓓(ℝ^d)`, for an open `O ⊆ ϕ(W)`
(on each `𝓓_K`, `K ⊆ O` compact, it factors through `mobPullK`). -/
def mobPullOnCLM (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W) :
    TestOn O →L[ℝ] TestRd d :=
  TestFunction.mkCLM ℝ (mobPullOn hϕ O hO)
    (fun φ ψ' => by
      ext x
      change mobPullFun ϕ σ W (⇑φ + ⇑ψ') x = _
      rw [mobPullFun_add]
      rfl)
    (fun c φ => by
      ext x
      change mobPullFun ϕ σ W (c • ⇑φ) x = _
      rw [mobPullFun_smul]
      rfl)
    (fun K hK => by
      have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
      have hKW : (K : Set (Rd d)) ⊆ ϕ '' W := hK.trans hO
      have hK' : (mobK hϕ hψ K hKW : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d)) := subset_univ _
      have he : mobPullOn hϕ O hO ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedInCLM ℝ hK' ∘ mobPullK hϕ hψ K hKW := by
        funext f
        ext x
        rfl
      rw [he]
      exact (TestFunction.ofSupportedInCLM ℝ hK').continuous.comp (mobPullK hϕ hψ K hKW).continuous)

@[simp] theorem mobPullOnCLM_apply (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W)
    (φ : TestOn O) : mobPullOnCLM hϕ O hO φ = mobPullOn hϕ O hO φ :=
  rfl

theorem coe_mobPullOnCLM (hϕ : IsMobNbhd ϕ σ W V) (O : Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W)
    (φ : TestOn O) : ⇑(mobPullOnCLM hϕ O hO φ) = mobPullFun ϕ σ W φ :=
  rfl

/-- **C2, continuity (packet form)**: for a compact `K ⊆ ϕ(V)`, the pullback restricted to test functions supported
in `K` is a continuous linear map `T : 𝓓_K(ℝ^d) → 𝓓(ℝ^d)`; `T g` is the pullback of `g` and is supported in `V`. -/
theorem exists_mobPullCLM (hϕ : IsMobNbhd ϕ σ W V) (K : Compacts (Rd d)) (hK : (K : Set (Rd d)) ⊆ ϕ '' V) :
    ∃ T : 𝓓^{⊤}_{K}(Rd d, ℝ) →L[ℝ] TestRd d, ∀ f : 𝓓^{⊤}_{K}(Rd d, ℝ),
      IsMobPull ϕ σ W (TestFunction.ofSupportedIn
        (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) f) (T f) ∧
      tsupport (T f : Rd d → ℝ) ⊆ V := by
  have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hKW : (K : Set (Rd d)) ⊆ ϕ '' W := hK.trans hϕ.image_subset
  have hK' : (mobK hϕ hψ K hKW : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d)) := subset_univ _
  refine ⟨(TestFunction.ofSupportedInCLM ℝ hK').comp (mobPullK hϕ hψ K hKW), fun f => ⟨fun _ => rfl, ?_⟩⟩
  exact ((isMobPull_iff (τg := (TestFunction.ofSupportedInCLM ℝ hK').comp (mobPullK hϕ hψ K hKW) f)).2 rfl
    |>.tsupport_subset_V hϕ (show tsupport (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) f : Rd d → ℝ) ⊆ ϕ '' V
      from f.tsupport_subset.trans hK))

/-- **C2, continuity (sequential form)**: if `g_i → g₀` in `𝓓_K` (`K ⊆ ϕ(W)` compact) and `τ_i`, `τ₀` are the
pullbacks, then `τ_i → τ₀` in `𝓓(ℝ^d)`. -/
theorem IsMobPull.tendsto (hϕ : IsMobNbhd ϕ σ W V) (K : Compacts (Rd d)) (hK : (K : Set (Rd d)) ⊆ ϕ '' W)
    {ι : Type*} {l : Filter ι} {g : ι → 𝓓^{⊤}_{K}(Rd d, ℝ)} {g₀ : 𝓓^{⊤}_{K}(Rd d, ℝ)} (hg : Tendsto g l (𝓝 g₀))
    {τ : ι → TestRd d} {τ₀ : TestRd d}
    (hτ : ∀ i, IsMobPull ϕ σ W (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) (g i)) (τ i))
    (hτ₀ : IsMobPull ϕ σ W (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) g₀) τ₀) :
    Tendsto τ l (𝓝 τ₀) := by
  have hψ : ∀ x ∈ W, invFunOn ϕ W (ϕ x) = x := fun _ hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hK' : (mobK hϕ hψ K hK : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d)) := subset_univ _
  set T := (TestFunction.ofSupportedInCLM ℝ hK').comp (mobPullK hϕ hψ K hK) with hT
  have hTi : ∀ f, IsMobPull ϕ σ W (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) f) (T f) := fun _ _ => rfl
  have h1 : τ = fun i => T (g i) := funext fun i => (hτ i).eq (hTi (g i))
  have h0 : τ₀ = T g₀ := hτ₀.eq (hTi g₀)
  rw [h1, h0]
  exact (T.continuous.tendsto g₀).comp hg

/-- **C2, continuity, consequence**: if `g_i → g₀` in `𝓓_K` (`K ⊆ ϕ(W)` compact), then `h(τg_i) → h(τg₀)` for every
distribution `h` (used by C4 to get the coupling for all `g` from countably many). -/
theorem IsMobPull.tendsto_apply (hϕ : IsMobNbhd ϕ σ W V) (K : Compacts (Rd d)) (hK : (K : Set (Rd d)) ⊆ ϕ '' W)
    {ι : Type*} {l : Filter ι} {g : ι → 𝓓^{⊤}_{K}(Rd d, ℝ)} {g₀ : 𝓓^{⊤}_{K}(Rd d, ℝ)} (hg : Tendsto g l (𝓝 g₀))
    {τ : ι → TestRd d} {τ₀ : TestRd d}
    (hτ : ∀ i, IsMobPull ϕ σ W (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) (g i)) (τ i))
    (hτ₀ : IsMobPull ϕ σ W (TestFunction.ofSupportedIn
      (subset_univ _ : (K : Set (Rd d)) ⊆ ((⊤ : Opens (Rd d)) : Set (Rd d))) g₀) τ₀) (h : DistRd d) :
    Tendsto (fun i => h (τ i)) l (𝓝 (h τ₀)) :=
  ((map_continuous h).tendsto τ₀).comp (IsMobPull.tendsto hϕ K hK hg hτ hτ₀)

end CLM

end SmallParameterAllDim.Mob
