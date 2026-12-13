import LFPPSmallDisorder.Hess.Tensor
import LFPPSmallDisorder.Hess.Edge
import LQGDimension.Gaussian.Basic

/-!
# H7b — Assembly of the Hessian ascent (`HESS:thmHESS#net`, `#step2`, `#step4`, `#step5`, `#limit-small`,
`#riemann`, `#route-riemann-monotone`)

Packet P-LS-H7b of `planning/PACKETS-LS.md` (ruling LS18; LS-HESS §7.1 Steps 2–5, blueprint `blueprint/LS-HESS.md`).

**Headline.** H7's probe headline `P_H7_ascent_poly`, in the early-start form `P_H7_ascent_poly_of`: its only
hypothesis is H7a's intermediate statement (the pathwise ascent on events `G_m` with `P(G_mᶜ) → 0`), copied verbatim
from `LFPPSmallDisorder/Hess/Ascent.lean` as the `Prop` `H7aStmtCopy` (the orchestrator checks
`H7aStmtCopy = H7aPathwiseAscentStmt` by `rfl`).

**Proof** (LS-HESS §7.1):
* **Gram bridge** (`#step4`, `H7b.gem_polyCov_eq`): `polyCov` is the Gram kernel of `Ψ = polyFeatSites` (H3), so the
  expected maximum is `E max_{u ∈ S} (⟨Ψ(u), J⟩ + perDrift(u))`, `J` standard Gaussian; on `sphereProd` this is
  `polyEnergy(J, u) − µ₀h/2 · Mqm` (`H7b.inner_add_perDrift_of_mem`).
* **Net** (`#net`, `H7b.exists_sphereProd_net`): `S` = a constant configuration together with the product of
  `ρ√m`-nets of the sphere of radius `√(qm)` (H3b, `tensor_exists_sphere_net_radius`). On the good tensor event the
  energy moves by at most `mMρ(Λ₁ + 4(a/h)√q)` between a point and its net point (`H7b.polyEnergy_net_le`, from H3b's
  `polyField_lipschitz_ball` and the elastic term).
* **Expectation off `G_m`** (`#step2`, `#step5`, `H7b.integral_iSup_ge_of_event`): `max_S F ≥ F(J,0) + A` on `G_m`
  and `max_S F ≥ F(J,u₀)` everywhere; the lower bound `⟨Ψ0,J⟩ + A·1_G + (B − m)·1_{Gᶜ} − ⟨Ψu₀ − Ψ0, J⟩²/m`
  integrates to `A·P(G) + (B − m)·P(Gᶜ) − ‖Ψu₀ − Ψ0‖²/m` (`H7b.gem_lower`).
* **Riemann sums** (`#riemann`, `#route-riemann-monotone`, `H7b.integral_le_riemann`): `p ↦ 𝖾(ξ_K''(p))` is
  nondecreasing on `[0, q]` (H1's `edgeFn_monotoneOn`), so `∫₀^q ≤ Σ_k Δ 𝖾(ξ_K''(kΔ)) + Δ(𝖾(ξ_K''(q)) − 𝖾(ξ_K''(0)))`.
* **Small parameters** (`#limit-small`): `δ, β, ρ` and `1/N_s` are chosen so that every error is `≤ hθ/8`, then `m`
  large absorbs `P(G_mᶜ)` and `‖Ψu₀ − Ψ0‖²/m² = O(1/m)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

namespace LFPPSmallDisorder

/-- Verbatim copy of H7a's intermediate headline `H7aPathwiseAscentStmt` (`LFPPSmallDisorder/Hess/Ascent.lean`):
the pathwise Hessian ascent on the good events `G_m`, with `P(G_mᶜ) → 0`. `Δ = q/N_s`, `p_k = kΔ`,
`ξ_K''(p) = Σ_{i ≤ K} c_i i(i−1) p^{i−2}`, `t = a/h`, `Λ_Q = Λ₂ + 4t`, `Λ_r = polyLam c K r q`, `Δ^{3/2} = Δ √Δ`. -/
def H7aStmtCopy : Prop :=
  ∀ (M : ℕ), 3 ≤ M → ∀ {a h q : ℝ}, 0 < a → 0 < h → 0 < q →
    ∀ (c : ℕ → ℝ), (∀ k, 0 ≤ c k) → ∀ (K : ℕ), 0 < c 2 → 2 ≤ K →
    ∀ (Ns : ℕ), 1 ≤ Ns → ∀ {δ β : ℝ}, 0 < δ → 0 < β →
    ∃ G : (m : ℕ) → Set (EuclideanSpace ℝ (Fin M × polyIdx m K)),
      (∀ m, MeasurableSet (G m)) ∧ (∀ m, G m ⊆ goodTensorEvent m M K) ∧
      Tendsto (fun m => (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real (G m)ᶜ) atTop (𝓝 0) ∧
      ∀ m, ∀ J ∈ G m, ∃ u ∈ sphereProd m M q,
        polyEnergy m M K c a h J 0
            + (m * M / 2 : ℝ) * ∑ k ∈ Finset.range Ns, q / Ns *
                (edgeFn M (a / h)
                    (∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2))
                  - 2 * δ - 2 * β * (polyLam c K 2 q + 4 * (a / h)))
            - M * polyLam c K 3 q / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) * m
          ≤ polyEnergy m M K c a h J u

namespace H7b

/-! ### Step 5: a lower bound for `E max` from a pathwise bound on an event -/

/-- **Expectation off the good event** (`HESS:thmHESS#step2`, `#step5`). If `max_F (⟨v_i, x⟩ + b_i) ≥ ⟨w₀, x⟩ + A` on
a measurable event `G` and `≥ ⟨w₀ + w₁, x⟩ + B` everywhere, then for every `T > 0`
`E max ≥ A·P(G) + (B − T)·P(Gᶜ) − ‖w₁‖²/T` (`x` standard Gaussian). -/
theorem integral_iSup_ge_of_event {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} (F : Finset ι)
    (v : ι → E) (b : ι → ℝ) {G : Set E} (hG : MeasurableSet G) (w₀ w₁ : E) {A B T : ℝ} (hT : 0 < T)
    (h1 : ∀ x ∈ G, inner ℝ w₀ x + A ≤ ⨆ i : F, inner ℝ (v i) x + b i)
    (h2 : ∀ x, inner ℝ (w₀ + w₁) x + B ≤ ⨆ i : F, inner ℝ (v i) x + b i) :
    A * (stdGaussian E).real G + (B - T) * (stdGaussian E).real Gᶜ - ‖w₁‖ ^ 2 / T
      ≤ ∫ x, (⨆ i : F, inner ℝ (v i) x + b i) ∂(stdGaussian E) := by
  set μ := stdGaussian E
  have hi0 : Integrable (fun x : E => inner ℝ w₀ x) μ := IsGaussian.integrable_id.const_inner w₀
  have hiA : Integrable (G.indicator fun _ => A) μ := (integrable_const A).indicator hG
  have hiB : Integrable (Gᶜ.indicator fun _ => B - T) μ :=
    (integrable_const (B - T)).indicator hG.compl
  have hi1 : Integrable (fun x : E => inner ℝ w₁ x ^ 2 / T) μ :=
    ((IsGaussian.memLp_two_id (μ := μ)).const_inner w₁).integrable_sq.div_const T
  have h0 : ∫ x, inner ℝ w₀ x ∂μ = 0 := by
    have := integral_inner (𝕜 := ℝ) (μ := μ) (f := fun x : E => x) IsGaussian.integrable_id w₀
    rw [this, integral_id_stdGaussian, inner_zero_right]
  have hsq : ∫ x, inner ℝ w₁ x ^ 2 ∂μ = ‖w₁‖ ^ 2 := by
    simp_rw [sq]
    rw [integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq, sq]
  have hL : ∫ x, (inner ℝ w₀ x + G.indicator (fun _ => A) x + Gᶜ.indicator (fun _ => B - T) x
      - inner ℝ w₁ x ^ 2 / T) ∂μ
      = A * μ.real G + (B - T) * μ.real Gᶜ - ‖w₁‖ ^ 2 / T := by
    have hi0A : Integrable (fun x => inner ℝ w₀ x + G.indicator (fun _ => A) x) μ := hi0.add hiA
    have hiL : Integrable (fun x => inner ℝ w₀ x + G.indicator (fun _ => A) x
        + Gᶜ.indicator (fun _ => B - T) x) μ := hi0A.add hiB
    rw [integral_sub hiL hi1, integral_add hi0A hiB, integral_add hi0 hiA, integral_indicator_const _ hG, integral_indicator_const _ hG.compl,
      integral_div, h0, hsq, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hL]
  refine integral_mono (((hi0.add hiA).add hiB).sub hi1)
    (LQGDimension.integrable_iSup_inner_add F v b) fun x => ?_
  by_cases hx : x ∈ G
  · have hx' : x ∉ Gᶜ := fun h => h hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hx']
    have := h1 x hx
    have : 0 ≤ inner ℝ w₁ x ^ 2 / T := by positivity
    linarith
  · have hx' : x ∈ Gᶜ := hx
    simp only [Set.indicator_of_mem hx', Set.indicator_of_notMem hx]
    have h := h2 x
    rw [inner_add_left] at h
    have hy : 0 ≤ inner ℝ w₁ x ^ 2 / T + inner ℝ w₁ x + T := by
      have : inner ℝ w₁ x ^ 2 / T + inner ℝ w₁ x + T
          = ((inner ℝ w₁ x + T / 2) ^ 2 + 3 * T ^ 2 / 4) / T := by
        field_simp; ring
      rw [this]; positivity
    linarith

/-! ### Step 4: the Gram bridge and the drift on the product of spheres -/

/-- `Σ_j |u_j|² = M q m` on `sphereProd m M q`. -/
theorem sum_norm_sq_of_mem {m M : ℕ} {q : ℝ} {u : Fin M → Rd m} (hu : u ∈ sphereProd m M q) :
    ∑ j, ‖u j‖ ^ 2 = M * (q * m) := by
  rw [Finset.sum_congr rfl fun j _ => hu j]
  simp

/-- On `sphereProd m M q`: `⟨Ψ(u), J⟩ + perDrift(u) = polyEnergy(J, u) − µ₀h/2 · Mqm`. -/
theorem inner_add_perDrift_of_mem {m M K : ℕ} (c : ℕ → ℝ) {h a μ0 q : ℝ} {u : Fin M → Rd m}
    (hu : u ∈ sphereProd m M q) (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) :
    inner ℝ (polyFeatSites m M K c u) J + perDrift m M h a μ0 u
      = polyEnergy m M K c a h J u - μ0 * h / 2 * (M * (q * m)) := by
  rw [perDrift, polyEnergy, sum_norm_sq_of_mem hu]
  ring

/-- **Gram bridge** (`HESS:thmHESS#step4`): the expected maximum for `polyCov` is
`E max_{u ∈ S} (⟨Ψ(u), J⟩ + b(u))`, `J` standard Gaussian on `⊕_j E_{m,K}`. -/
theorem gem_polyCov_eq {m M K : ℕ} (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (S : Finset (Fin M → Rd m))
    (b : (Fin M → Rd m) → ℝ) :
    gaussianExpectedMax S (polyCov m M c K) b
      = ∫ J, (⨆ u : S, inner ℝ (polyFeatSites m M K c u) J + b u)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))) := by
  rw [LQGDimension.gaussianExpectedMax_congr S b
    (C' := fun u w => inner ℝ (polyFeatSites m M K c u) (polyFeatSites m M K c w))
    fun u _ w _ => (inner_polyFeatSites m M K c hc u w).symm]
  exact LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax S _ b

/-- `‖Ψ(u)‖² = M m ξ_K(p)` on `sphereProd m M p` (`m ≥ 1`). -/
theorem norm_sq_polyFeatSites {m M K : ℕ} (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) {p : ℝ}
    {u : Fin M → Rd m} (hu : u ∈ sphereProd m M p) :
    ‖polyFeatSites m M K c u‖ ^ 2 = M * (m * ∑ k ∈ Finset.range (K + 1), c k * p ^ k) := by
  rw [← real_inner_self_eq_norm_sq, inner_polyFeatSites m M K c hc, polyCov]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hp : ∀ j, inner ℝ (u j) (u j) / m = p := fun j => by
    rw [real_inner_self_eq_norm_sq, hu j]; field_simp
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The net -/

/-- **Net** (`HESS:thmHESS#net`): a finite `S ⊆ sphereProd m M q` containing a constant configuration, such that every
point of `sphereProd m M q` is within `ρ√m` of `S` in every site (product of `ρ√m`-nets of the sphere of radius
`√(qm)`, H3b). -/
theorem exists_sphereProd_net {m M : ℕ} (hm : 1 ≤ m) {q ρ : ℝ} (hq : 0 ≤ q) (hρ : 0 < ρ) :
    ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
      (∃ x₀ : Rd m, (fun _ => x₀) ∈ S) ∧
      ∀ u ∈ sphereProd m M q, ∃ u' ∈ S, ∀ j, ‖u j - u' j‖ ≤ ρ * Real.sqrt m := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hqm : 0 ≤ q * m := by positivity
  obtain ⟨N, hN, hNc, -⟩ := tensor_exists_sphere_net_radius m (R := Real.sqrt (q * m))
    (Real.sqrt_nonneg _) (η := ρ * Real.sqrt m) (by positivity)
  set x₀ : Rd m := EuclideanSpace.single (⟨0, hm⟩ : Fin m) (Real.sqrt (q * m))
  have hx₀ : ‖x₀‖ = Real.sqrt (q * m) := by
    simp only [x₀, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨insert (fun _ => x₀) (Fintype.piFinset fun _ => N), ?_, ⟨x₀, Finset.mem_insert_self _ _⟩, ?_⟩
  · intro u hu j
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [hx₀, Real.sq_sqrt hqm]
    · rw [hN _ (Fintype.mem_piFinset.1 hu j), Real.sq_sqrt hqm]
  · intro u hu
    have hn : ∀ j, ‖u j‖ = Real.sqrt (q * m) := fun j => by
      rw [← hu j, Real.sqrt_sq (norm_nonneg _)]
    choose y hyN hy using fun j => hNc (u j) (hn j)
    exact ⟨y, Finset.mem_insert_of_mem (Fintype.mem_piFinset.2 hyN), fun j => (hy j).le⟩

/-- **Net error.** On the good tensor event, for `u, u' ∈ sphereProd m M q` with `|u_j − u'_j| ≤ η` in every site:
`F(u') ≥ F(u) − Mη(Λ₁√m + 4(a/h)√(qm))` (H3b's `polyField_lipschitz_ball` and the elastic term). -/
theorem polyEnergy_net_le {m M K : ℕ} (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) {a h q η : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hq : 0 ≤ q) {J : EuclideanSpace ℝ (Fin M × polyIdx m K)}
    (hJ : J ∈ goodTensorEvent m M K) {u u' : Fin M → Rd m} (hu : u ∈ sphereProd m M q)
    (hu' : u' ∈ sphereProd m M q) (hη : ∀ j, ‖u j - u' j‖ ≤ η) :
    polyEnergy m M K c a h J u
        - M * η * (polyLam c K 1 q * Real.sqrt m + 4 * (a / h) * Real.sqrt (q * m))
      ≤ polyEnergy m M K c a h J u' := by
  set R := Real.sqrt (q * m)
  have hn : ∀ j, ‖u j‖ = R := fun j => by
    rw [show R = Real.sqrt (q * m) from rfl, ← hu j, Real.sqrt_sq (norm_nonneg _)]
  have hn' : ∀ j, ‖u' j‖ = R := fun j => by
    rw [show R = Real.sqrt (q * m) from rfl, ← hu' j, Real.sqrt_sq (norm_nonneg _)]
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  -- the field part
  have hfield : ∑ j, polyField m K c (polySite m M K J j) (u j)
      - ∑ j, polyField m K c (polySite m M K J j) (u' j)
      ≤ M * (polyLam c K 1 q * Real.sqrt m * η) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _j : Fin M, polyLam c K 1 q * Real.sqrt m * η := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hL := polyField_lipschitz_ball m K hm c hc hq (polySite m M K J j) (hJ j)
            (hn j).le (hn' j).le
          have h0 : 0 ≤ polyLam c K 1 q * Real.sqrt m := by
            have := polyLam_nonneg c K 1 q; positivity
          calc _ ≤ |polyField m K c (polySite m M K J j) (u j)
                - polyField m K c (polySite m M K J j) (u' j)| := le_abs_self _
            _ ≤ _ := hL
            _ ≤ _ := mul_le_mul_of_nonneg_left (hη j) h0
      _ = _ := by simp
  -- the elastic part
  have helast : ∑ j, ‖u' (finRotate M j) - u' j‖ ^ 2 - ∑ j, ‖u (finRotate M j) - u j‖ ^ 2
      ≤ M * (8 * η * R) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _j : Fin M, 8 * η * R := by
          refine Finset.sum_le_sum fun j _ => ?_
          set d := u (finRotate M j) - u j
          set d' := u' (finRotate M j) - u' j
          have hd : ‖d‖ ≤ 2 * R := by
            calc ‖d‖ ≤ ‖u (finRotate M j)‖ + ‖u j‖ := norm_sub_le _ _
              _ = 2 * R := by rw [hn, hn]; ring
          have hd' : ‖d'‖ ≤ 2 * R := by
            calc ‖d'‖ ≤ ‖u' (finRotate M j)‖ + ‖u' j‖ := norm_sub_le _ _
              _ = 2 * R := by rw [hn', hn']; ring
          have hdd : ‖d' - d‖ ≤ 2 * η := by
            calc ‖d' - d‖ = ‖(u j - u' j) - (u (finRotate M j) - u' (finRotate M j))‖ := by
                  congr 1; simp only [d, d']; abel
              _ ≤ ‖u j - u' j‖ + ‖u (finRotate M j) - u' (finRotate M j)‖ := norm_sub_le _ _
              _ ≤ η + η := add_le_add (hη j) (hη _)
              _ = 2 * η := by ring
          have h1 : ‖d'‖ - ‖d‖ ≤ ‖d' - d‖ := norm_sub_norm_le _ _
          have hsum : 0 ≤ ‖d'‖ + ‖d‖ := by positivity
          have : ‖d'‖ ^ 2 - ‖d‖ ^ 2 = (‖d'‖ - ‖d‖) * (‖d'‖ + ‖d‖) := by ring
          rw [this]
          calc (‖d'‖ - ‖d‖) * (‖d'‖ + ‖d‖) ≤ (2 * η) * (‖d'‖ + ‖d‖) :=
                mul_le_mul_of_nonneg_right (h1.trans hdd) hsum
            _ ≤ (2 * η) * (4 * R) := by
                have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη j)
                exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 8 * η * R := by ring
      _ = _ := by simp
  rw [polyEnergy_eq_sum, polyEnergy_eq_sum]
  have hah : 0 ≤ a / (2 * h) := by positivity
  have := mul_le_mul_of_nonneg_left helast hah
  have e : a / (2 * h) * (M * (8 * η * R)) = M * η * (4 * (a / h) * R) := by
    field_simp; ring
  nlinarith [this, hfield, e]

/-! ### The bound at fixed `m` -/

/-- **Theorem HESS at fixed `m`** (`HESS:thmHESS#net`, `#step2`, `#step4`, `#step5`): from a pathwise ascent
`F(J, u) ≥ F(J, 0) + A₀` on a measurable `G ⊆ Γ`, some finite `S ⊆ sphereProd m M q` has
`gEM ≥ (A₀ − mMρ(Λ₁ + 4(a/h)√q))(1 − P(Gᶜ)) − µ₀h/2·Mqm − m P(Gᶜ) − 2M(ξ_K(q) + ξ_K(0))`. -/
theorem gem_lower {m M K : ℕ} (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) {a h μ0 q ρ : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hq : 0 ≤ q) (hρ : 0 < ρ)
    {G : Set (EuclideanSpace ℝ (Fin M × polyIdx m K))} (hG : MeasurableSet G)
    (hGΓ : G ⊆ goodTensorEvent m M K) (A₀ : ℝ)
    (hasc : ∀ J ∈ G, ∃ u ∈ sphereProd m M q,
      polyEnergy m M K c a h J 0 + A₀ ≤ polyEnergy m M K c a h J u) :
    ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
      (A₀ - m * M * (ρ * (polyLam c K 1 q + 4 * (a / h) * Real.sqrt q)))
          * (1 - (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real Gᶜ)
        - μ0 * h / 2 * (M * (q * m))
        - m * (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real Gᶜ
        - M * (2 * (∑ k ∈ Finset.range (K + 1), c k * q ^ k
            + ∑ k ∈ Finset.range (K + 1), c k * (0 : ℝ) ^ k))
        ≤ gaussianExpectedMax S (polyCov m M c K) (perDrift m M h a μ0) := by
  obtain ⟨S, hS, ⟨x₀, hx₀⟩, hnet⟩ := exists_sphereProd_net (M := M) hm hq hρ
  refine ⟨S, hS, ?_⟩
  rw [gem_polyCov_eq c hc S]
  set μ := stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))
  set Ψ := polyFeatSites m M K c
  set u₀ : Fin M → Rd m := fun _ => x₀
  set D := μ0 * h / 2 * (M * (q * m))
  set Λ₁ := polyLam c K 1 q
  set err := m * M * (ρ * (Λ₁ + 4 * (a / h) * Real.sqrt q))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
  have herr : M * (ρ * Real.sqrt m) * (Λ₁ * Real.sqrt m + 4 * (a / h) * Real.sqrt (q * m)) = err := by
    rw [Real.sqrt_mul hq]
    calc _ = M * ρ * (Real.sqrt m * Real.sqrt m) * (Λ₁ + 4 * (a / h) * Real.sqrt q) := by ring
      _ = err := by rw [hmm]; ring
  have hval : ∀ u ∈ S, ∀ J, polyEnergy m M K c a h J u - D
      ≤ ⨆ i : S, inner ℝ (Ψ i) J + perDrift m M h a μ0 i := fun u hu J => by
    have := le_ciSup (Finite.bddAbove_range fun i : S => inner ℝ (Ψ i) J + perDrift m M h a μ0 i)
      ⟨u, hu⟩
    simp only at this
    rw [inner_add_perDrift_of_mem c (hS u hu) J] at this
    exact this
  have hF0 : ∀ J, polyEnergy m M K c a h J 0 = inner ℝ (Ψ 0) J := fun J => by
    simp [polyEnergy, Ψ]
  have hFu₀ : ∀ J, polyEnergy m M K c a h J u₀ = inner ℝ (Ψ u₀) J := fun J => by
    simp [polyEnergy, Ψ, u₀]
  have key := integral_iSup_ge_of_event S Ψ (perDrift m M h a μ0) hG (Ψ 0) (Ψ u₀ - Ψ 0)
    (A := A₀ - err - D) (B := -D) (T := m) hm0
    (fun J hJ => by
      obtain ⟨u, hu, hasc⟩ := hasc J hJ
      obtain ⟨u', hu'S, hu'⟩ := hnet u hu
      have hn := polyEnergy_net_le hm c hc ha hh hq (hGΓ hJ) hu (hS u' hu'S) hu'
      have hv := hval u' hu'S J
      rw [herr] at hn
      rw [hF0] at hasc
      linarith)
    (fun J => by
      rw [add_sub_cancel]
      have hv := hval u₀ hx₀ J
      rw [hFu₀] at hv
      linarith)
  -- the norm of `Ψu₀ − Ψ0`
  have h0mem : (0 : Fin M → Rd m) ∈ sphereProd m M 0 := fun j => by simp
  have hnorm : ‖Ψ u₀ - Ψ 0‖ ^ 2 / m
      ≤ M * (2 * (∑ k ∈ Finset.range (K + 1), c k * q ^ k
            + ∑ k ∈ Finset.range (K + 1), c k * (0 : ℝ) ^ k)) := by
    rw [div_le_iff₀ hm0]
    have h1 := norm_sq_polyFeatSites (K := K) hm c hc (hS u₀ hx₀)
    have h2 := norm_sq_polyFeatSites (K := K) hm c hc h0mem
    have h3 : ‖Ψ u₀ - Ψ 0‖ ≤ ‖Ψ u₀‖ + ‖Ψ 0‖ := norm_sub_le _ _
    have h4 : ‖Ψ u₀ - Ψ 0‖ ^ 2 ≤ 2 * ‖Ψ u₀‖ ^ 2 + 2 * ‖Ψ 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Ψ u₀‖ - ‖Ψ 0‖), norm_nonneg (Ψ u₀ - Ψ 0)]
    simp only [Ψ] at h4 ⊢
    rw [h1, h2] at h4
    linarith
  have hPG : μ.real G = 1 - μ.real Gᶜ := by
    rw [measureReal_compl hG, probReal_univ]; ring
  rw [hPG] at key
  have e : (A₀ - err - D) * (1 - μ.real Gᶜ) + (-D - m) * μ.real Gᶜ
      = (A₀ - err) * (1 - μ.real Gᶜ) - D - m * μ.real Gᶜ := by ring
  linarith

/-! ### Riemann sums of a monotone integrand -/

/-- **Riemann sums** (`HESS:thmHESS#riemann`, `#route-riemann-monotone`): for `g` nondecreasing on `[0, q]` and
`N_s ≥ 1`, `Δ = q/N_s`: `∫₀^q g ≤ Σ_{k < N_s} Δ g(kΔ) + Δ (g(q) − g(0))`. -/
theorem integral_le_riemann {g : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hg : MonotoneOn g (Set.Icc 0 q))
    {Ns : ℕ} (hNs : 1 ≤ Ns) :
    ∫ p in (0 : ℝ)..q, g p
      ≤ ∑ k ∈ Finset.range Ns, q / Ns * g (k * (q / Ns)) + q / Ns * (g q - g 0) := by
  set Δ := q / Ns
  have hN0 : (0 : ℝ) < Ns := by exact_mod_cast hNs
  have hΔ : 0 ≤ Δ := by positivity
  have hNΔ : (Ns : ℝ) * Δ = q := by simp only [Δ]; field_simp
  have grid : ∀ k : ℕ, k ≤ Ns → (k : ℝ) * Δ ∈ Set.Icc 0 q := fun k hk => by
    refine ⟨by positivity, ?_⟩
    rw [← hNΔ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hΔ
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * Δ = k * Δ + Δ := fun k => by push_cast; ring
  have hint : ∀ k < Ns, IntervalIntegrable g volume ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := by
    intro k hk
    refine MonotoneOn.intervalIntegrable (hg.mono ?_)
    rw [Set.uIcc_of_le (by rw [hstep]; linarith)]
    exact Set.Icc_subset_Icc (grid k hk.le).1 (grid (k + 1) hk).2
  have hI : ∫ p in (0 : ℝ)..q, g p = ∫ p in ((0 : ℕ) : ℝ) * Δ..((Ns : ℕ) : ℝ) * Δ, g p := by
    rw [hNΔ]; simp
  rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * Δ) hint]
  have hterm : ∀ k ∈ Finset.range Ns,
      ∫ p in (k : ℝ) * Δ..((k + 1 : ℕ) : ℝ) * Δ, g p ≤ Δ * g (((k + 1 : ℕ) : ℝ) * Δ) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ := by rw [hstep]; linarith
    calc _ ≤ ∫ _p in (k : ℝ) * Δ..((k + 1 : ℕ) : ℝ) * Δ, g (((k + 1 : ℕ) : ℝ) * Δ) :=
          intervalIntegral.integral_mono_on hle (hint k hk) intervalIntegrable_const
            fun x hx => hg ⟨(grid k hk.le).1.trans hx.1, hx.2.trans (grid (k + 1) hk).2⟩
              (grid (k + 1) hk) hx.2
      _ = Δ * g (((k + 1 : ℕ) : ℝ) * Δ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hstep]; ring
  have htel := Finset.sum_range_sub (fun k : ℕ => Δ * g ((k : ℝ) * Δ)) Ns
  simp only [Nat.cast_zero, zero_mul] at htel
  rw [hNΔ] at htel
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at htel
  linarith

/-- `ξ_K''(p) = Σ_{i ≤ K} c_i i(i−1) p^{i−2}`, the argument of `𝖾` in the headline. -/
def xi2 (c : ℕ → ℝ) (K : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)

theorem coef_nonneg (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (k : ℕ) : 0 ≤ c k * k * ((k : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := hc k
    have : 0 ≤ (k : ℝ) - 1 := by linarith
    positivity

theorem xi2_nonneg (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ xi2 c K p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (coef_nonneg c hc k) (pow_nonneg hp _)

theorem xi2_mono (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) {p p' : ℝ} (hp : 0 ≤ p) (hpp' : p ≤ p') :
    xi2 c K p ≤ xi2 c K p' :=
  Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpp' _) (coef_nonneg c hc k)

/-- `p ↦ 𝖾(ξ_K''(p))` is nondecreasing on `[0, q]` (H1's `edgeFn_monotoneOn`). -/
theorem edgeFn_xi2_monotoneOn {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (K : ℕ) (q : ℝ) : MonotoneOn (fun p => edgeFn M t (xi2 c K p)) (Set.Icc 0 q) := by
  intro p hp p' hp' hpp'
  exact edgeFn_monotoneOn M hM ht (Set.mem_Ici.2 (xi2_nonneg c hc K hp.1))
    (Set.mem_Ici.2 (xi2_nonneg c hc K hp'.1)) (xi2_mono c hc K hp.1 hpp')

/-- The Riemann sum of H7a's statement: `Σ_{k < N_s} Δ (𝖾(ξ_K''(kΔ)) − 2δ − 2βΛ_Q)`, `Δ = q/N_s`, `Λ_Q = Λ₂ + 4a/h`
(the text of `H7aPathwiseAscentStmt`, verbatim). -/
def riemannTerm (M : ℕ) (a h q : ℝ) (c : ℕ → ℝ) (K Ns : ℕ) (δ β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range Ns, q / Ns *
    (edgeFn M (a / h) (∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2))
      - 2 * δ - 2 * β * (polyLam c K 2 q + 4 * (a / h)))

/-- **Riemann sums** for the headline integrand (`HESS:thmHESS#riemann`, `#route-riemann-monotone`):
`∫₀^q 𝖾(ξ_K'') ≤ riemannTerm + q(2δ + 2βΛ_Q) + Δ(𝖾(ξ_K''(q)) − 𝖾(ξ_K''(0)))`. -/
theorem integral_le_riemannTerm {M : ℕ} (hM0 : 0 < M) {a h q δ β : ℝ} (ht : 0 ≤ a / h) (hq : 0 ≤ q)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K Ns : ℕ) (hNs : 1 ≤ Ns) :
    (∫ p in (0 : ℝ)..q, edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)))
      ≤ riemannTerm M a h q c K Ns δ β + q * (2 * δ + 2 * β * (polyLam c K 2 q + 4 * (a / h)))
        + q / Ns * (edgeFn M (a / h) (xi2 c K q) - edgeFn M (a / h) (xi2 c K 0)) := by
  have hR := integral_le_riemann hq (edgeFn_xi2_monotoneOn hM0 ht c hc K q) hNs
  have hN0 : (0 : ℝ) < Ns := by exact_mod_cast hNs
  have hNq : (Ns : ℝ) * (q / Ns) = q := by field_simp
  have hsplit : riemannTerm M a h q c K Ns δ β
      = ∑ k ∈ Finset.range Ns, q / Ns * edgeFn M (a / h) (xi2 c K (k * (q / Ns)))
        - q * (2 * δ + 2 * β * (polyLam c K 2 q + 4 * (a / h))) := by
    rw [riemannTerm]
    have : ∀ k ∈ Finset.range Ns, q / Ns *
        (edgeFn M (a / h) (∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2))
          - 2 * δ - 2 * β * (polyLam c K 2 q + 4 * (a / h)))
        = q / Ns * edgeFn M (a / h) (xi2 c K (k * (q / Ns)))
          - q / Ns * (2 * δ + 2 * β * (polyLam c K 2 q + 4 * (a / h))) := fun k _ => by
      rw [xi2]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, hNq]
  calc (∫ p in (0 : ℝ)..q,
        edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)))
      = ∫ p in (0 : ℝ)..q, edgeFn M (a / h) (xi2 c K p) := rfl
    _ ≤ _ := hR
    _ = _ := by rw [hsplit]; ring

/-- The final arithmetic of the headline (`HESS:thmHESS#limit-small`): from the bound at fixed `m`, the
small-parameter estimate `aS ≥ I/2 − ε` and the large-`m` estimate `(|aS| + 1/M)P + κ/m < ε`, `ε = hθ/2`. -/
theorem final_arith {m M h μ0 q θ ε I aS P κ X : ℝ} (hm0 : 0 < m) (hM : 0 < M) (hh : 0 < h) (hP0 : 0 ≤ P)
    (hbound : m * M * aS * (1 - P) - μ0 * h / 2 * (M * (q * m)) - m * P - M * κ ≤ X)
    (haS : I / 2 - ε ≤ aS) (hlt : (|aS| + 1 / M) * P + κ / m < ε) (hε : ε = h * θ / 2) :
    -μ0 * q / 2 + (2 * h)⁻¹ * I - θ ≤ X / (m * (M * h)) := by
  rw [le_div_iff₀ (by positivity)]
  have f1 : 0 ≤ m * M * (aS - (I / 2 - ε)) := mul_nonneg (by positivity) (by linarith)
  have f2 : m * M * (aS * P) ≤ m * M * (|aS| * P) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self aS) hP0) (by positivity)
  have f3 : m * M * ((|aS| + 1 / M) * P + κ / m) ≤ m * M * ε :=
    mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have e1 : m * M * ((|aS| + 1 / M) * P + κ / m) = m * M * (|aS| * P) + m * P + M * κ := by
    field_simp
  have e2 : (2 * h)⁻¹ * I * (m * (M * h)) = m * M * (I / 2) := by field_simp
  have e3 : θ * (m * (M * h)) = m * M * (2 * ε) := by rw [hε]; field_simp
  have e4 : (-μ0 * q / 2 + (2 * h)⁻¹ * I - θ) * (m * (M * h))
      = -(μ0 * h / 2 * (M * (q * m))) + (2 * h)⁻¹ * I * (m * (M * h)) - θ * (m * (M * h)) := by ring
  rw [e4, e2, e3]
  linarith

end H7b

/-! ### The headline -/

set_option linter.unusedVariables false in
/-- **H7, the Hessian ascent** (`HESS:thmHESS#net`, `#step2`, `#step4`, `#step5`, `#limit-small`, `#riemann`,
`#route-riemann-monotone`), early-start form: the hypothesis `hH7a` is H7a's intermediate statement
`H7aPathwiseAscentStmt` (verbatim copy `H7aStmtCopy`); the conclusion is H7's probe headline `P_H7_ascent_poly`,
verbatim. -/
theorem P_H7_ascent_poly_of (hH7a : H7aStmtCopy)
    (M : ℕ) (hM : 3 ≤ M) {a h μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hμ : 0 ≤ μ0) (hq : 0 < q)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) (hc2 : 0 < c 2) (hK : 2 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
      -μ0 * q / 2 + (2 * h)⁻¹ * (∫ p in (0 : ℝ)..q,
          edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2))) - θ
        ≤ gaussianExpectedMax S (polyCov m M c K) (perDrift m M h a μ0) / (m * (M * h)) := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have ht : 0 ≤ a / h := by positivity
  -- the constants
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ x, x = polyLam c K 1 q := ⟨_, rfl⟩
  obtain ⟨Λ₃, hΛ₃⟩ : ∃ x, x = polyLam c K 3 q := ⟨_, rfl⟩
  obtain ⟨ΛQ, hΛQ⟩ : ∃ x, x = polyLam c K 2 q + 4 * (a / h) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x, x = polyLam c K 1 q + 4 * (a / h) * Real.sqrt q := ⟨_, rfl⟩
  obtain ⟨gq, hgq⟩ : ∃ x, x = edgeFn M (a / h) (H7b.xi2 c K q) := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ x, x = edgeFn M (a / h) (H7b.xi2 c K 0) := ⟨_, rfl⟩
  have hΛ₃0 : 0 ≤ Λ₃ := hΛ₃ ▸ polyLam_nonneg _ _ _ _
  have hΛQ0 : 0 ≤ ΛQ := by rw [hΛQ]; have := polyLam_nonneg c K 2 q; positivity
  have hL0 : 0 ≤ L := by rw [hL]; have := polyLam_nonneg c K 1 q; positivity
  -- the small parameters (`HESS:thmHESS#limit-small`)
  obtain ⟨ε, hε⟩ : ∃ x, x = h * θ / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨δ, hδ⟩ : ∃ x, x = ε / (4 * q) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ x, x = ε / (4 * q * (ΛQ + 1)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ x, x = ε / (4 * (L + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hqδ : q * δ = ε / 4 := by rw [hδ]; field_simp
  have hqβ : q * β * ΛQ ≤ ε / 4 := by
    rw [hβ, show q * (ε / (4 * q * (ΛQ + 1))) * ΛQ = ε / 4 * (ΛQ / (ΛQ + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hρL : ρ * L ≤ ε / 4 := by
    rw [hρ, show ε / (4 * (L + 1)) * L = ε / 4 * (L / (L + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  -- the number of steps
  have hφ : Tendsto (fun n : ℕ => q / n * ((gq - g0) / 2) + Λ₃ / 6 * (q * Real.sqrt (q / n)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => q / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat q
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (q / n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at this
      exact this
    have := (h1.mul_const ((gq - g0) / 2)).add ((h2.const_mul q).const_mul (Λ₃ / 6))
    simp only [zero_mul, mul_zero, add_zero] at this
    exact this
  obtain ⟨Ns, hNs, hNs1⟩ :=
    ((hφ.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4))).and
      (eventually_ge_atTop 1)).exists
  have hN0 : (0 : ℝ) < Ns := by exact_mod_cast hNs1
  have h3 : Λ₃ / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) = Λ₃ / 6 * (q * Real.sqrt (q / Ns)) := by
    have : (Ns : ℝ) * (q / Ns) = q := by field_simp
    calc _ = Λ₃ / 6 * ((Ns * (q / Ns)) * Real.sqrt (q / Ns)) := by ring
      _ = _ := by rw [this]
  -- H7a (the pathwise ascent)
  obtain ⟨G, hGm, hGΓ, hGlim, hGasc⟩ := hH7a M hM ha hh hq c hc K hc2 hK Ns hNs1 hδ0 hβ0
  obtain ⟨R, hR⟩ : ∃ x, x = H7b.riemannTerm M a h q c K Ns δ β := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ x, x = ∫ p in (0 : ℝ)..q,
      edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)) := ⟨_, rfl⟩
  have hRiem : I ≤ R + q * (2 * δ + 2 * β * ΛQ) + q / Ns * (gq - g0) := by
    rw [hI, hR, hΛQ, hgq, hg0]
    exact H7b.integral_le_riemannTerm hM0 ht hq.le c hc K Ns hNs1
  obtain ⟨aS, haS_def⟩ : ∃ x, x = R / 2 - Λ₃ / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) - ρ * L :=
    ⟨_, rfl⟩
  have haS : I / 2 - ε ≤ aS := by
    rw [haS_def, h3]
    have : q * (2 * δ + 2 * β * ΛQ) = 2 * (q * δ) + 2 * (q * β * ΛQ) := by ring
    linarith
  -- large `m`
  obtain ⟨κ, hκ⟩ : ∃ x, x = 2 * (∑ k ∈ Finset.range (K + 1), c k * q ^ k
      + ∑ k ∈ Finset.range (K + 1), c k * (0 : ℝ) ^ k) := ⟨_, rfl⟩
  have hev : Tendsto (fun m : ℕ => (|aS| + 1 / M)
      * (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real (G m)ᶜ + κ / m) atTop (𝓝 0) := by
    have := (hGlim.const_mul (|aS| + 1 / M)).add (tendsto_const_div_atTop_nhds_zero_nat κ)
    rw [mul_zero, zero_add] at this
    exact this
  filter_upwards [hev.eventually (eventually_lt_nhds hε0), eventually_ge_atTop 1] with m hlt hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set P := (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real (G m)ᶜ with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  obtain ⟨S, hS, hbound⟩ := H7b.gem_lower (K := K) (μ0 := μ0) hm c hc ha.le hh hq.le hρ0 (hGm m) (hGΓ m)
    ((m * M / 2 : ℝ) * R - M * Λ₃ / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) * m)
    (fun J hJ => by
      obtain ⟨u, hu, hJu⟩ := hGasc m J hJ
      refine ⟨u, hu, ?_⟩
      rw [hR, hΛ₃, H7b.riemannTerm]
      linarith)
  refine ⟨S, hS, ?_⟩
  rw [← hL, ← hκ, ← hP] at hbound
  have hA : (m * M / 2 : ℝ) * R - M * Λ₃ / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) * m
      - m * M * (ρ * L) = m * M * aS := by rw [haS_def]; ring
  rw [hA] at hbound
  rw [← hI]
  exact H7b.final_arith hm0 hMr hh hP0 hbound haS hlt hε

end LFPPSmallDisorder
