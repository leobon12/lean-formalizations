import LFPPSmallDisorder.Lower.Prop31
import HigherDimLFPP.Var.Coord

/-!
# The atom family and the interpolant limit: SD (3.5), (3.8) (packet P-LS-LB2)

Source: `source/lfpp-small-disorder-constant.pdf` l. 599–629 (§3.1, (3.4)–(3.5)) and l. 668–675 (§3.3, (3.8)).
Plan `planning/PACKETS-LS.md`, packet LB2; the headline statement is copied verbatim from the probe
`planning/drafts/PLAN-LS/Probe.lean`.

* `P_LB2_atom_bound` (headline): `c_ϕ^{2/3} (2π² z/3)^{1/3} J₂(z)/(4 log 2) ≤ κ₂` for `z > 0`, `c_ϕ = cGeoPhi > 0`.

Proof.
* **Part 1 (Proposition 3.1 without `n ≤ b`).** The landed `P_LB1_prop31` assumes `n ≤ b`, but the interpolants
  `ϕ_k ∈ V_k` must be used with `k → ∞` at the fixed scale gap `b = 4`. `LB2.Ag_ge_sym` / `LB2.prop31_sym` prove
  Prop 3.1 (for `d = 2`, via `A_{n,2} = A_n(ℝ)`) for every symmetric family `F = −F` and every `n`: the comparison
  process and Sudakov–Fernique step are those of `LB1.Ag_ge`; the energy of a block path is not separable when
  `n > b`, but its average over the `2^{#blocks}` sign flips of the labels is (`LB2.sum_energy_sgn`, from the
  discrete energy formula), the flips preserve the comparison Gram matrix (`gCov(−f, −g) = gCov(f, g)`), and
  averaging the drift lowers the expected maximum (`LB2.vecEM_avg_le`). This replaces SD's symmetric
  measurable-selector argument (l. 583–590) by a deterministic one.
* **Part 2 ((3.4)–(3.5), metric comparison).** `LB2.Sgeo b ψ` and `LB2.cGeo b R ψ` are (3.4) for a general atom
  `ψ ∈ V_n(ℝ)`, `ψ ≥ 0`. `LB2.atom_mass_le_l1` / `LB2.blockSeparated_atom`: amplitude families with separation
  `m` and diameter `R m` satisfy (3.3) with the constant `c_ψ` (tree grouping from the root as in packet LA;
  pointwise bound `LB2.atom_diff_bound`; monotonicity of `[δψ − RmS]₊/(δ + mK)` in `δ ≥ m`).
* **Part 3 ((3.8), Brownian scaling).** `LB2.gammaF_atomFam`: for the five-point family `{0, ±u, ±2u}·ψ` and
  `σ² = 2π u L_ψ`, `Γ_F = σ J₂(u² E(ψ)/σ)` (explicit Gram vectors in `EuclideanSpace ℝ (Fin 4)` and
  `map_pi_eq_stdGaussian`).
* **Part 4 (the interpolant limit).** `LB2.phiK k` (dyadic interpolant of `t(1 − t)`): `0 ≤ ϕ − ϕ_k ≤ η_k = 4⁻ᵏ/4`
  on `[0,1]`, `E(ϕ_k) = (1 − 4⁻ᵏ)/6`, `1/6 − η_k ≤ L_{ϕ_k} ≤ 1/6`, and `c_ϕ − 6η_k ≤ c_{ϕ_k}`
  (`LB2.cGeo_phiK_ge`). Only these three scalars converge; no covariance continuity is needed.
* **Headline.** Choose `σ_k³ = 4π² L_k² z/E_k`, `u_k = σ_k²/(2π L_k)` (so `z_k = z`), apply Parts 1–3 to
  `F_k = {0, ±u_k, ±2u_k}·ϕ_k`, bound `c_{ϕ_k}^{2/3} σ_k` from below and let `k → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg gCov energy A Ag kappa)
open LQGDimension (gaussianExpectedMax vecExpectedMax PSDOn)

namespace LB2

open LB1 (Arr Blk)

/-! ## Part 1. SD Proposition 3.1 without `n ≤ b`: averaging over sign flips -/

/-- The sign `±1` of a Boolean. -/
def sgn (e : Bool) : ℝ := if e then -1 else 1

lemma sgn_mul_self (e : Bool) : sgn e * sgn e = 1 := by cases e <;> norm_num [sgn]

lemma sgn_not (e : Bool) : sgn (!e) = -sgn e := by cases e <;> norm_num [sgn]

/-- Flipping one coordinate of a sign vector. -/
def flipAt {K : Type*} [DecidableEq K] (I : K) (ε : K → Bool) : K → Bool :=
  Function.update ε I (!ε I)

lemma flipAt_invol {K : Type*} [DecidableEq K] (I : K) : Function.Involutive (flipAt I) := by
  intro ε
  funext J
  by_cases h : J = I
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

/-- `Σ_ε s(ε_I) s(ε_J) = 2^{|K|} δ_{IJ}`. -/
lemma sum_sgn_mul {K : Type*} [Fintype K] [DecidableEq K] (I J : K) :
    ∑ ε : K → Bool, sgn (ε I) * sgn (ε J) =
      if I = J then (Fintype.card (K → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_mul_self]
  · have h1 := Equiv.sum_comp (Function.Involutive.toPerm (flipAt I) (flipAt_invol I))
      (fun ε : K → Bool => sgn (ε I) * sgn (ε J))
    have hJ : J ≠ I := fun e => h e.symm
    have h2 : ∀ ε : K → Bool, sgn (flipAt I ε I) * sgn (flipAt I ε J) =
        -(sgn (ε I) * sgn (ε J)) := by
      intro ε
      simp only [flipAt, Function.update_self, Function.update_of_ne hJ, sgn_not]
      ring
    simp only [Function.Involutive.coe_toPerm, h2, Finset.sum_neg_distrib] at h1
    linarith

section Energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Averaging the energy over all sign flips kills the cross terms:
`Σ_ε E(Σ_I ε_I g_I) = 2^{|K|} Σ_I E(g_I)` for `g_I ∈ V_N(E)`. -/
lemma sum_energy_sgn {K : Type*} [Fintype K] [DecidableEq K] {N : ℕ} (g : K → ℝ → E)
    (hg : ∀ I, g I ∈ Vg E N) :
    ∑ ε : K → Bool, energy (∑ I, sgn (ε I) • g I) =
      (Fintype.card (K → Bool) : ℝ) * ∑ I, energy (g I) := by
  have hmem : ∀ ε : K → Bool, (∑ I, sgn (ε I) • g I) ∈ Vg E N := fun ε =>
    LA.sum_mem_Vg _ _ fun I _ => HigherDimLFPP.Var.smul_mem_Vg (hg I) _
  set Δ : K → ℕ → E := fun I k => g I (((k : ℝ) + 1) / 2 ^ N) - g I ((k : ℝ) / 2 ^ N) with hΔ
  have hinc : ∀ (ε : K → Bool) (k : ℕ), (∑ I, sgn (ε I) • g I) (((k : ℝ) + 1) / 2 ^ N) -
      (∑ I, sgn (ε I) • g I) ((k : ℝ) / 2 ^ N) = ∑ I, sgn (ε I) • Δ I k := by
    intro ε k
    simp only [Finset.sum_apply, Pi.smul_apply, hΔ, smul_sub, Finset.sum_sub_distrib]
  have hsq : ∀ (ε : K → Bool) (k : ℕ), ‖∑ I, sgn (ε I) • Δ I k‖ ^ 2 =
      ∑ I, ∑ J, sgn (ε I) * sgn (ε J) * ⟪Δ I k, Δ J k⟫ := by
    intro ε k
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have key : ∀ k : ℕ, ∑ ε : K → Bool, ∑ I, ∑ J, sgn (ε I) * sgn (ε J) * ⟪Δ I k, Δ J k⟫ =
      (Fintype.card (K → Bool) : ℝ) * ∑ I, ‖Δ I k‖ ^ 2 := by
    intro k
    calc ∑ ε : K → Bool, ∑ I, ∑ J, sgn (ε I) * sgn (ε J) * ⟪Δ I k, Δ J k⟫
        = ∑ I, ∑ J, ∑ ε : K → Bool, sgn (ε I) * sgn (ε J) * ⟪Δ I k, Δ J k⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ I, ∑ J, (if I = J then (Fintype.card (K → Bool) : ℝ) else 0) * ⟪Δ I k, Δ J k⟫ := by
          simp_rw [← Finset.sum_mul, sum_sgn_mul]
      _ = (Fintype.card (K → Bool) : ℝ) * ∑ I, ‖Δ I k‖ ^ 2 := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            real_inner_self_eq_norm_sq, Finset.mul_sum]
  simp_rw [HigherDimLFPP.Var.Vg_energy (hmem _), HigherDimLFPP.Var.Vg_energy (hg _), hinc, hsq]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  simp_rw [key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [hΔ]
  ring

/-- The energy of one rescaled block: `E(c 2⁻ᴺ f(2ᴺ · − k)) = c² 2⁻ᴺ E(f)`. -/
lemma energy_shift {N m : ℕ} {f : ℝ → E} (hf : f ∈ Vg E m) (k : Fin (2 ^ N)) (c : ℝ) :
    energy (fun t => (c * (2 : ℝ)⁻¹ ^ N) • f ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))) =
      c ^ 2 * ((2 : ℝ)⁻¹ ^ N * energy f) := by
  classical
  have h := LA.energy_add_glue (N := N) (m := m) (HigherDimLFPP.Var.zero_mem_Vg N)
    (fun k' => if k' = k then f else 0)
    (fun k' => by
      by_cases hk : k' = k
      · simp only [hk, ite_true]; exact hf
      · simp only [hk, ite_false]; exact HigherDimLFPP.Var.zero_mem_Vg m) c
  have e : (fun t => (0 : ℝ → E) t + ∑ k' : Fin (2 ^ N), (c * (2 : ℝ)⁻¹ ^ N) •
      (fun k' => if k' = k then f else 0) k' ((2 : ℝ) ^ N * t - ((k' : ℕ) : ℝ))) =
      fun t => (c * (2 : ℝ)⁻¹ ^ N) • f ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ)) := by
    funext t
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · simp
  rw [e] at h
  rw [h, HigherDimLFPP.Var.energy_zero, zero_add, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [hk', HigherDimLFPP.Var.energy_zero]
  · simp

end Energy

/-- The averaging step: if a group of reindexings `π g` of the index set preserves the Gram matrix
of `W`, then replacing the drift by its average over the group can only lower the expected maximum
(the maximum of an average is at most the average of the maxima). -/
lemma vecEM_avg_le {ι Γ H : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Γ] [Nonempty Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H]
    [BorelSpace H] (W : ι → H) (β : ι → ℝ) (π : Γ → ι ≃ ι)
    (hgram : ∀ g σ τ, ⟪W (π g σ), W (π g τ)⟫ = ⟪W σ, W τ⟫) :
    vecExpectedMax (Finset.univ : Finset ι) W (fun σ => (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ)) ≤
      vecExpectedMax (Finset.univ : Finset ι) W β := by
  have hre : ∀ g, vecExpectedMax (Finset.univ : Finset ι) W β =
      vecExpectedMax (Finset.univ : Finset ι) W (fun σ => β (π g σ)) := by
    intro g
    have h1 := LQGDimension.Subadd.vecEM_comp_image (Finset.univ : Finset ι) (π g) W β
    rw [Finset.image_univ_equiv] at h1
    rw [← h1]
    exact LQGDimension.vecExpectedMax_eq_of_gram_eq _ _ _ _ fun σ _ τ _ => hgram g σ τ
  have hcard : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hsum : vecExpectedMax (Finset.univ : Finset ι) W β = (Fintype.card Γ : ℝ)⁻¹ *
      ∑ g, vecExpectedMax (Finset.univ : Finset ι) W (fun σ => β (π g σ)) := by
    simp_rw [← hre]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hsum]
  have : Nonempty (Finset.univ : Finset ι) := ⟨⟨Classical.arbitrary ι, Finset.mem_univ _⟩⟩
  have hpt : ∀ x : H, (⨆ σ : (Finset.univ : Finset ι),
      ⟪W σ, x⟫ + (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ)) ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ g, ⨆ σ : (Finset.univ : Finset ι), ⟪W σ, x⟫ + β (π g σ) := by
    intro x
    refine ciSup_le fun σ => ?_
    have e : ⟪W σ, x⟫ + (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ) =
        (Fintype.card Γ : ℝ)⁻¹ * ∑ g, (⟪W σ, x⟫ + β (π g σ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (by positivity)
    exact le_ciSup (f := fun σ : (Finset.univ : Finset ι) => ⟪W σ, x⟫ + β (π g σ))
      (Finite.bddAbove_range _) σ
  have hint : ∀ g : Γ, Integrable (fun x : H => ⨆ σ : (Finset.univ : Finset ι),
      ⟪W σ, x⟫ + β (π g σ)) (stdGaussian H) := fun g =>
    LQGDimension.integrable_iSup_inner_add (Finset.univ : Finset ι) W (fun σ => β (π g σ))
  calc vecExpectedMax (Finset.univ : Finset ι) W
        (fun σ => (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ))
      = ∫ x, (⨆ σ : (Finset.univ : Finset ι),
          ⟪W σ, x⟫ + (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ)) ∂(stdGaussian H) := rfl
    _ ≤ ∫ x, (Fintype.card Γ : ℝ)⁻¹ * ∑ g, (⨆ σ : (Finset.univ : Finset ι),
          ⟪W σ, x⟫ + β (π g σ)) ∂(stdGaussian H) :=
        by
          refine integral_mono ?_ ?_ fun x => hpt x
          · exact LQGDimension.integrable_iSup_inner_add (Finset.univ : Finset ι) W
              (fun σ => (Fintype.card Γ : ℝ)⁻¹ * ∑ g, β (π g σ))
          · exact (integrable_finsetSum _ fun g _ => hint g).const_mul _
    _ = (Fintype.card Γ : ℝ)⁻¹ * ∑ g, vecExpectedMax (Finset.univ : Finset ι) W
          (fun σ => β (π g σ)) := by
        rw [integral_const_mul, integral_finsetSum _ fun g _ => hint g]
        rfl

/-- `gCov` is invariant under the simultaneous sign change `(f, g) ↦ (s f, s g)`, `s = ±1`. -/
lemma gCov_sgn_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Bool) (f g : ℝ → E) :
    gCov (sgn e • f) (sgn e • g) = gCov f g := by
  cases e
  · simp [sgn]
  · simp only [sgn, ite_true]
    unfold gCov
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pi.smul_apply, neg_smul, one_smul, norm_neg]
    rw [neg_sub_neg, norm_sub_rev]

/-- SD Prop 3.1 at depth `p` with amplitude `u = c^{1/3}`, for a symmetric family `F = −F` and **without**
`n ≤ b`: `p u² Γ_F ≤ A_{b(p−1)+n}`. Same comparison process and Sudakov–Fernique step as `LB1.Ag_ge`; the
energy is no longer separable, but its average over the `2^{#blocks}` sign flips of the labels is
(`sum_energy_sgn`), the flips preserve the comparison Gram matrix, and averaging the drift lowers the
expected maximum (`vecEM_avg_le`). This is SD's symmetric-selector argument (l. 583–590) without selectors. -/
theorem Ag_ge_sym {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n b p : ℕ) (F : Finset (Vg E n)) (hF : F.Nonempty)
    (hsym : ∀ f ∈ F, ∃ g ∈ F, (g : ℝ → E) = -(f : ℝ → E)) {c : ℝ} (hc : 0 < c)
    (hsep : BlockSeparated F b c) :
    (((p : ℝ) * (c ^ (1 / 3 : ℝ)) ^ 2 * gammaF F : ℝ) : EReal) ≤ Ag E (b * (p - 1) + n) := by
  classical
  set u : ℝ := c ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc _
  have hu3 : u ^ 3 = c := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  set N := b * (p - 1) + n with hN
  have hlev : ∀ j : Fin p, b * (j : ℕ) + n ≤ N := fun j => by
    have : (j : ℕ) ≤ p - 1 := by have := j.2; omega
    have := Nat.mul_le_mul_left b this
    omega
  -- the block paths (SD (3.2))
  let X : Arr b p F → ℝ → E := fun σ => blockPath b p u fun j k => ((σ j k : Vg E n) : ℝ → E)
  have hX : ∀ σ, X σ ∈ Vg E N := fun σ =>
    LA.blockPath_mem b p n N u _ (fun j k => (σ j k : Vg E n).2) hlev
  -- a Gram representation of `gCov` on the labels
  set S0 : Finset (ℝ → E) := F.image (fun f : Vg E n => (f : ℝ → E)) with hS0def
  obtain ⟨T0, hT0⟩ := LQGDimension.exists_gram_of_psdOn S0 (fun f g => gCov f g)
    (HigherDimLFPP.Var.gCov_psdOn_of_continuous S0 (by
      intro f hf
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
      exact HigherDimLFPP.Var.Vg_continuous g.2))
  have hS0 : ∀ f ∈ F, (f : ℝ → E) ∈ S0 := fun f hf => Finset.mem_image_of_mem _ hf
  -- a Gram representation of `gCov` on the block paths
  set S : Finset (ℝ → E) := (Finset.univ : Finset (Arr b p F)).image X with hSdef
  obtain ⟨T, hT⟩ := LQGDimension.exists_gram_of_psdOn S (fun f g => gCov f g)
    (HigherDimLFPP.Var.gCov_psdOn_of_continuous S (by
      intro f hf
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hf
      exact HigherDimLFPP.Var.Vg_continuous (hX σ)))
  have hXS : ∀ σ, X σ ∈ S := fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  -- `Γ_F` as a vector expected maximum
  have hΓ : gammaF F = vecExpectedMax F (fun f : Vg E n => T0 (f : ℝ → E))
      (fun f => -energy (f : ℝ → E)) := by
    unfold gammaF
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    exact LQGDimension.gaussianExpectedMax_congr F _ fun f hf g hg =>
      (hT0 _ (hS0 f hf) _ (hS0 g hg)).symm
  -- the finite family of block paths
  let φ : Arr b p F → Vg E N := fun σ => ⟨X σ, hX σ⟩
  have hfam : vecExpectedMax (Finset.univ : Finset (Arr b p F)) (fun σ => T (X σ))
      (fun σ => -energy (X σ)) =
      gaussianExpectedMax ((Finset.univ : Finset (Arr b p F)).image φ)
        (fun f g => gCov (f : ℝ → E) g) (fun f => -energy (f : ℝ → E)) := by
    refine (LQGDimension.Subadd.vecEM_comp_image (Finset.univ : Finset (Arr b p F)) φ
      (fun f : Vg E N => T (f : ℝ → E)) (fun f => -energy (f : ℝ → E))).trans ?_
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    refine LQGDimension.gaussianExpectedMax_congr _ _ fun f hf g hg => ?_
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hg
    exact hT _ (hXS σ) _ (hXS τ)
  -- the comparison process: independent copies on the blocks
  let w : Blk b p → ℝ := fun I => u ^ 2 * (2 : ℝ)⁻¹ ^ (b * (I.1 : ℕ))
  have hw0 : ∀ I, 0 ≤ w I := fun I => by positivity
  let W : Arr b p F → PiLp 2 (fun _ : Blk b p => EuclideanSpace ℝ S0) :=
    fun σ => WithLp.toLp 2 (fun I => w I • T0 ((σ I.1 I.2 : Vg E n) : ℝ → E))
  -- Sudakov–Fernique
  have hSF : vecExpectedMax (Finset.univ : Finset (Arr b p F)) W (fun σ => -energy (X σ)) ≤
      vecExpectedMax (Finset.univ : Finset (Arr b p F)) (fun σ => T (X σ))
        (fun σ => -energy (X σ)) := by
    refine LQGDimension.sudakovFernique (Arr b p F) _ (EuclideanSpace ℝ S)
      (Finset.univ : Finset (Arr b p F)) W (fun σ => T (X σ)) _ fun σ _ τ _ => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 : ‖W σ - W τ‖ ^ 2 = ∑ I : Blk b p, w I ^ 2 *
        (2 * Real.pi * l1 ((σ I.1 I.2 : Vg E n) : ℝ → E) (τ I.1 I.2)) := by
      rw [← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        HigherDimLFPP.Var.gCov_dist_sq T0 (HigherDimLFPP.Var.Vg_continuous (σ I.1 I.2 : Vg E n).2)
          (HigherDimLFPP.Var.Vg_continuous (τ I.1 I.2 : Vg E n).2)
          (hT0 _ (hS0 _ (σ I.1 I.2).2) _ (hS0 _ (σ I.1 I.2).2))
          (hT0 _ (hS0 _ (τ I.1 I.2).2) _ (hS0 _ (τ I.1 I.2).2))
          (hT0 _ (hS0 _ (σ I.1 I.2).2) _ (hS0 _ (τ I.1 I.2).2))]
      rfl
    have h2 : ‖T (X σ) - T (X τ)‖ ^ 2 = 2 * Real.pi * l1 (X σ) (X τ) :=
      HigherDimLFPP.Var.gCov_dist_sq T (HigherDimLFPP.Var.Vg_continuous (hX σ))
        (HigherDimLFPP.Var.Vg_continuous (hX τ)) (hT _ (hXS σ) _ (hXS σ))
        (hT _ (hXS τ) _ (hXS τ)) (hT _ (hXS σ) _ (hXS τ))
    have h3 := l1_blockPath_ge_smul hsep p u σ τ
    rw [h1, h2]
    calc ∑ I : Blk b p, w I ^ 2 * (2 * Real.pi * l1 ((σ I.1 I.2 : Vg E n) : ℝ → E) (τ I.1 I.2))
        = 2 * Real.pi * (c * |u| * ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 *
            l1 ((σ j k : Vg E n) : ℝ → E) (τ j k)) := by
          rw [Fintype.sum_sigma, abs_of_pos hu0, ← hu3, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [w]
          ring
      _ ≤ 2 * Real.pi * l1 (X σ) (X τ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  -- the sign flips of the labels (`F = −F`)
  have hneg : ∀ f : F, ∃ g : F, ((g : Vg E n) : ℝ → E) = -((f : Vg E n) : ℝ → E) := fun f => by
    obtain ⟨g, hg, e⟩ := hsym f f.2
    exact ⟨⟨g, hg⟩, e⟩
  choose negF hnegF using hneg
  have hnegneg : ∀ f, negF (negF f) = f := fun f => by
    apply Subtype.ext; apply Subtype.ext; rw [hnegF, hnegF, neg_neg]
  let flip : (Blk b p → Bool) → Arr b p F → Arr b p F := fun ε σ j k =>
    if ε ⟨j, k⟩ then negF (σ j k) else σ j k
  have hflip : ∀ ε, Function.Involutive (flip ε) := fun ε σ => by
    funext j k
    simp only [flip]
    by_cases h : ε ⟨j, k⟩
    · simp only [h, ite_true, hnegneg]
    · simp only [h, Bool.false_eq_true, ite_false]
  let π : (Blk b p → Bool) → Arr b p F ≃ Arr b p F := fun ε =>
    Function.Involutive.toPerm (flip ε) (hflip ε)
  have hπ : ∀ ε σ, π ε σ = flip ε σ := fun ε σ => rfl
  have hflip_coe : ∀ ε σ (j : Fin p) (k : Fin (2 ^ (b * (j : ℕ)))),
      ((flip ε σ j k : Vg E n) : ℝ → E) = sgn (ε ⟨j, k⟩) • ((σ j k : Vg E n) : ℝ → E) := by
    intro ε σ j k
    simp only [flip]
    by_cases h : ε ⟨j, k⟩
    · simp only [h, ite_true, hnegF, sgn, neg_one_smul]
    · simp only [h, Bool.false_eq_true, ite_false, sgn, one_smul]
  -- the block pieces of `X σ`
  let g : Arr b p F → Blk b p → ℝ → E := fun σ I t => (u * (2 : ℝ)⁻¹ ^ (b * (I.1 : ℕ))) •
    ((σ I.1 I.2 : Vg E n) : ℝ → E) ((2 : ℝ) ^ (b * (I.1 : ℕ)) * t - ((I.2 : ℕ) : ℝ))
  have hXg : ∀ σ, X σ = ∑ I, g σ I := by
    intro σ
    funext t
    simp only [X, blockPath, Finset.sum_apply, g]
    rw [Fintype.sum_sigma]
  have hgflip : ∀ ε σ I, g (flip ε σ) I = sgn (ε I) • g σ I := by
    intro ε σ I
    funext t
    simp only [g, Pi.smul_apply]
    rw [hflip_coe]
    simp only [Pi.smul_apply]
    rw [smul_comm]
  have hgmem : ∀ σ I, g σ I ∈ Vg E N := fun σ I =>
    HigherDimLFPP.Var.smul_mem_Vg (HigherDimLFPP.Var.Vg_mono (hlev I.1)
      (LA.shift_mem_Vg (σ I.1 I.2 : Vg E n).2 I.2.2)) _
  have hgE : ∀ σ I, energy (g σ I) =
      u ^ 2 * ((2 : ℝ)⁻¹ ^ (b * (I.1 : ℕ)) * energy ((σ I.1 I.2 : Vg E n) : ℝ → E)) :=
    fun σ I => energy_shift (σ I.1 I.2 : Vg E n).2 I.2 u
  -- the averaged drift is separable
  have havg : ∀ σ, (Fintype.card (Blk b p → Bool) : ℝ)⁻¹ * ∑ ε, -energy (X (π ε σ)) =
      ∑ I : Blk b p, w I * -energy ((σ I.1 I.2 : Vg E n) : ℝ → E) := by
    intro σ
    have h1 : ∑ ε, energy (X (π ε σ)) =
        (Fintype.card (Blk b p → Bool) : ℝ) * ∑ I, energy (g σ I) := by
      simp_rw [hπ, hXg, hgflip]
      exact sum_energy_sgn (g σ) (hgmem σ)
    have hcard : (Fintype.card (Blk b p → Bool) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_neg_distrib, h1, mul_neg, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hgE]
    simp only [w]
    ring
  -- the flips preserve the comparison Gram matrix
  have hgram : ∀ ε σ τ, ⟪W (π ε σ), W (π ε τ)⟫ = ⟪W σ, W τ⟫ := by
    intro ε σ τ
    simp only [W]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hT0 _ (hS0 _ (π ε σ I.1 I.2).2) _ (hS0 _ (π ε τ I.1 I.2).2),
      hT0 _ (hS0 _ (σ I.1 I.2).2) _ (hS0 _ (τ I.1 I.2).2), hπ, hπ, hflip_coe, hflip_coe,
      gCov_sgn_smul]
  have hprod := LB1.vecEM_arr_eq F hF (fun (σ : Arr b p F) (I : Blk b p) => σ I.1 I.2)
    (fun a => ⟨fun j k => a ⟨j, k⟩, rfl⟩) w hw0 (fun f : Vg E n => T0 (f : ℝ → E))
    (fun f => -energy (f : ℝ → E))
  have hw : ∑ I, w I = u ^ 2 * p := by
    simp only [w]
    rw [← Finset.mul_sum, LB1.sum_blk_len]
  have : Nonempty F := hF.to_subtype
  have hreal : (p : ℝ) * u ^ 2 * gammaF F ≤
      gaussianExpectedMax ((Finset.univ : Finset (Arr b p F)).image φ)
        (fun f g => gCov (f : ℝ → E) g) (fun f => -energy (f : ℝ → E)) := by
    rw [← hfam, hΓ]
    calc (p : ℝ) * u ^ 2 * vecExpectedMax F (fun f : Vg E n => T0 (f : ℝ → E))
          (fun f => -energy (f : ℝ → E))
        = (∑ I, w I) * vecExpectedMax F (fun f : Vg E n => T0 (f : ℝ → E))
          (fun f => -energy (f : ℝ → E)) := by rw [hw]; ring
      _ = vecExpectedMax (Finset.univ : Finset (Arr b p F)) W
          (fun σ => ∑ I : Blk b p, w I * -energy ((σ I.1 I.2 : Vg E n) : ℝ → E)) := hprod.symm
      _ = vecExpectedMax (Finset.univ : Finset (Arr b p F)) W
          (fun σ => (Fintype.card (Blk b p → Bool) : ℝ)⁻¹ * ∑ ε, -energy (X (π ε σ))) :=
          HigherDimLFPP.Var.vecEM_congr_drift _ W fun σ _ => (havg σ).symm
      _ ≤ vecExpectedMax (Finset.univ : Finset (Arr b p F)) W (fun σ => -energy (X σ)) :=
          vecEM_avg_le W (fun σ => -energy (X σ)) π hgram
      _ ≤ _ := hSF
  exact (EReal.coe_le_coe_iff.2 hreal).trans (HigherDimLFPP.Var.le_Ag _)

/-- **SD Proposition 3.1 for `d = 2` without `n ≤ b`** (symmetric family `F = −F` in `V_n(ℝ)`; scalar
paths suffice since `A_{n,2} = A_n(ℝ)`): block separation with constant `c > 0` gives
`c^{2/3} Γ_F / (b log 2) ≤ κ₂`. -/
theorem prop31_sym (n b : ℕ) (hb : 1 ≤ b) (F : Finset (Vg ℝ n)) (hF : F.Nonempty)
    (hsym : ∀ f ∈ F, ∃ g ∈ F, (g : ℝ → ℝ) = -(f : ℝ → ℝ)) {c : ℝ} (hc : 0 < c)
    (hsep : BlockSeparated F b c) :
    c ^ (2 / 3 : ℝ) * gammaF F / (b * Real.log 2) ≤ kappa 2 := by
  obtain ⟨hfin, -, hlim, -, -⟩ := HigherDimLFPP.theorem11 2 le_rfl
  have hc23 : (c ^ (1 / 3 : ℝ)) ^ 2 = c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : ∀ q : ℕ, ((q : ℝ) + 1) * c ^ (2 / 3 : ℝ) * gammaF F ≤ (A (b * q + n) 2).toReal := by
    intro q
    have h := Ag_ge_sym n b (q + 1) F hF hsym hc hsep
    rw [Nat.add_sub_cancel, hc23, ← HigherDimLFPP.Var.A_two_eq] at h
    have h' : ((((q + 1 : ℕ) : ℝ) * c ^ (2 / 3 : ℝ) * gammaF F : ℝ) : EReal) ≤ A (b * q + n) 2 := h
    have := EReal.toReal_le_toReal h' (EReal.coe_ne_bot _) (hfin _).2
    rw [EReal.toReal_coe] at this
    simpa using this
  have hφ : Tendsto (fun q : ℕ => b * q + n) atTop atTop :=
    tendsto_atTop_mono (fun q => by simp only [id]; nlinarith) tendsto_id
  have hlim' := hlim.comp hφ
  have hg : Tendsto (fun q : ℕ => ((q : ℝ) + 1) * c ^ (2 / 3 : ℝ) * gammaF F /
      (((b * q + n : ℕ) : ℝ) * Real.log 2)) atTop
      (𝓝 (c ^ (2 / 3 : ℝ) * gammaF F / (b * Real.log 2))) := by
    have := (LB1.tendsto_ratio b n hb).const_mul (c ^ (2 / 3 : ℝ) * gammaF F / Real.log 2)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show c ^ (2 / 3 : ℝ) * gammaF F / Real.log 2 * (1 / (b : ℝ)) =
      c ^ (2 / 3 : ℝ) * gammaF F / (b * Real.log 2) by field_simp] at this
    refine this.congr fun q => ?_
    push_cast
    rw [mul_comm ((b : ℝ) * q + n) (Real.log 2), ← div_div]
    ring
  refine le_of_tendsto_of_tendsto' hg hlim' fun q => ?_
  exact div_le_div_of_nonneg_right (hA q) (by positivity)

/-! ## Part 2. The atom: geometric factor (3.4) and the metric comparison (3.5) -/

/-- SD (3.4): `S_ψ(t) = Σ_{h ≥ 1} B^{−h} ψ({B^h t})`, `B = 2^b`. -/
def Sgeo (b : ℕ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' h : ℕ, (2 : ℝ)⁻¹ ^ (b * (h + 1)) * ψ (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t))

/-- SD (3.4): `c_ψ = ∫₀¹ [ψ − R S_ψ]₊ / (L_ψ (1 + R/(B − 1)))`, `L_ψ = ∫₀¹ ψ`. -/
def cGeo (b : ℕ) (R : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, max 0 (ψ t - R * Sgeo b ψ t)) /
    ((∫ t in (0 : ℝ)..1, ψ t) * (1 + R / ((2 : ℝ) ^ b - 1)))

section Sgeo

variable {b : ℕ}

lemma pow_b_succ (b h : ℕ) :
    (2 : ℝ)⁻¹ ^ (b * (h + 1)) = (2 : ℝ)⁻¹ ^ b * ((2 : ℝ)⁻¹ ^ b) ^ h := by
  rw [pow_mul, pow_succ, mul_comm]

lemma one_lt_two_pow (hb : 1 ≤ b) : (1 : ℝ) < 2 ^ b := one_lt_pow₀ (by norm_num) (by omega)

lemma summable_geo (hb : 1 ≤ b) : Summable fun h : ℕ => (2 : ℝ)⁻¹ ^ (b * (h + 1)) := by
  simp_rw [pow_b_succ]
  exact (summable_geometric_of_lt_one (by positivity) (LA.two_inv_pow_lt_one hb)).mul_left _

lemma tsum_geo (hb : 1 ≤ b) : ∑' h : ℕ, (2 : ℝ)⁻¹ ^ (b * (h + 1)) = 1 / ((2 : ℝ) ^ b - 1) := by
  simp_rw [pow_b_succ]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (LA.two_inv_pow_lt_one hb)]
  have h2 := one_lt_two_pow hb
  rw [inv_pow]
  have : (1 : ℝ) - (2 ^ b)⁻¹ ≠ 0 := by
    have : ((2 : ℝ) ^ b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
    linarith
  field_simp

lemma summable_Sgeo (hb : 1 ≤ b) {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 0 ≤ x → x < 1 → |g x| ≤ M)
    (t : ℝ) : Summable fun h : ℕ =>
      (2 : ℝ)⁻¹ ^ (b * (h + 1)) * g (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t)) := by
  refine Summable.of_norm_bounded ((summable_geo hb).mul_right M) fun h => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM _ (Int.fract_nonneg _) (Int.fract_lt_one _)) (by positivity)

lemma abs_Sgeo_le (hb : 1 ≤ b) {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 0 ≤ x → x < 1 → |g x| ≤ M)
    (t : ℝ) : |Sgeo b g t| ≤ M / ((2 : ℝ) ^ b - 1) := by
  have hs := summable_Sgeo hb hM t
  have h1 := norm_tsum_le_tsum_norm hs.norm
  simp only [Real.norm_eq_abs] at h1
  calc |Sgeo b g t| ≤ ∑' h : ℕ,
        |(2 : ℝ)⁻¹ ^ (b * (h + 1)) * g (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t))| := h1
    _ ≤ ∑' h : ℕ, (2 : ℝ)⁻¹ ^ (b * (h + 1)) * M := by
        refine Summable.tsum_le_tsum (fun h => ?_) hs.abs ((summable_geo hb).mul_right M)
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM _ (Int.fract_nonneg _) (Int.fract_lt_one _))
          (by positivity)
    _ = M / ((2 : ℝ) ^ b - 1) := by
        rw [tsum_mul_right, tsum_geo hb]
        ring

lemma Sgeo_sub (hb : 1 ≤ b) {g g' : ℝ → ℝ} {M M' : ℝ} (hM : ∀ x, 0 ≤ x → x < 1 → |g x| ≤ M)
    (hM' : ∀ x, 0 ≤ x → x < 1 → |g' x| ≤ M') (t : ℝ) :
    Sgeo b g t - Sgeo b g' t = Sgeo b (fun x => g x - g' x) t := by
  unfold Sgeo
  rw [← Summable.tsum_sub (summable_Sgeo hb hM t) (summable_Sgeo hb hM' t)]
  congr 1
  funext h
  ring

lemma Sgeo_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (t : ℝ) : 0 ≤ Sgeo b g t :=
  tsum_nonneg fun h => mul_nonneg (by positivity) (hg _)

lemma sum_le_Sgeo (hb : 1 ≤ b) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {M : ℝ}
    (hM : ∀ x, 0 ≤ x → x < 1 → |g x| ≤ M) (p : ℕ) (t : ℝ) :
    ∑ h ∈ Finset.range p, (2 : ℝ)⁻¹ ^ (b * (h + 1)) * g (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t)) ≤
      Sgeo b g t :=
  Summable.sum_le_tsum _ (fun h _ => mul_nonneg (by positivity) (hg _)) (summable_Sgeo hb hM t)

lemma continuous_Sgeo (hb : 1 ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hg01 : g 0 = g 1)
    {M : ℝ} (hM : ∀ x, 0 ≤ x → x < 1 → |g x| ≤ M) : Continuous (Sgeo b g) := by
  refine continuous_tsum (fun h => ?_) ((summable_geo hb).mul_right M) (fun h t => ?_)
  · exact continuous_const.mul ((hg.comp_fract'' hg01).comp (continuous_const.mul continuous_id))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ (Int.fract_nonneg _) (Int.fract_lt_one _)) (by positivity)

end Sgeo

section Atom

/-- Members of `V_n(ℝ)` are bounded on `[0,1]`. -/
lemma Vg_bounded {n : ℕ} {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n) :
    ∃ M, ∀ x, 0 ≤ x → x < 1 → |ψ x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (HigherDimLFPP.Var.Vg_continuous hψ).continuousOn (s := Icc (0 : ℝ) 1)
  exact ⟨C, fun x h0 h1 => by simpa [Real.norm_eq_abs] using hC x ⟨h0, h1.le⟩⟩

lemma continuous_Sgeo_Vg {b n : ℕ} (hb : 1 ≤ b) {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n) :
    Continuous (Sgeo b ψ) := by
  obtain ⟨M, hM⟩ := Vg_bounded hψ
  exact continuous_Sgeo hb (HigherDimLFPP.Var.Vg_continuous hψ).continuousOn
    (by rw [hψ.1, hψ.2.1]) hM

/-- On `[0,1]`, the rescaled copies of a `V_n` path sum to its periodization:
`Σ_{k < 2ᴺ} ψ(2ᴺ t − k) = ψ({2ᴺ t})`. -/
lemma sum_shift_fract {n N : ℕ} {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ k : Fin (2 ^ N), ψ ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ)) = ψ (Int.fract ((2 : ℝ) ^ N * t)) := by
  obtain ⟨k, hk, hkt⟩ := LA.exists_cell N ht
  have h := LA.sum_shift_eq_single (fun _ => ψ) (fun _ => hψ) (fun _ => (1 : ℝ)) ⟨k, hk⟩ hkt
  simp only [one_smul] at h
  rw [h]
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (k : ℝ) ≤ 2 ^ N * t := by
    have := hkt.1; rw [div_le_iff₀ hN] at this; linarith
  have h2 : 2 ^ N * t ≤ (k : ℝ) + 1 := by
    have := hkt.2; rw [le_div_iff₀ hN] at this; linarith
  rcases eq_or_lt_of_le h2 with h3 | h3
  · have e : Int.fract ((2 : ℝ) ^ N * t) = 0 := by
      rw [h3]; exact_mod_cast Int.fract_natCast (k + 1)
    show ψ (2 ^ N * t - (k : ℝ)) = _
    rw [e, h3, add_sub_cancel_left, hψ.1, hψ.2.1]
  · congr 1
    symm
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, k, by push_cast; ring⟩

lemma blockPath_atom_apply (b p : ℕ) (ψ : ℝ → ℝ) (α : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → ℝ)
    (t : ℝ) : blockPath b p 1 (fun j k => α j k • ψ) t =
      ∑ j : Fin p, ∑ k, (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) *
        (α j k * ψ ((2 : ℝ) ^ (b * (j : ℕ)) * t - ((k : ℕ) : ℝ))) := by
  simp [blockPath]

lemma l1_smul_atom {ψ : ℝ → ℝ} (hψ0 : ∀ t, 0 ≤ ψ t) (a a' : ℝ) :
    l1 (a • ψ) (a' • ψ) = |a - a'| * ∫ t in (0 : ℝ)..1, ψ t := by
  unfold l1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [← sub_mul, abs_mul, abs_of_nonneg (hψ0 t)]

/-- SD (3.5), pointwise: on `[0,1]` the block path difference is the root difference plus at most
`D S_ψ`, where `D` bounds all amplitude differences. -/
lemma atom_diff_bound {b n p : ℕ} (hb : 1 ≤ b) {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n)
    (hψ0 : ∀ t, 0 ≤ ψ t) {D : ℝ} (α β : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → ℝ)
    (hD : ∀ j k, |α j k - β j k| ≤ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(blockPath b (p + 1) 1 (fun j k => α j k • ψ) t -
        blockPath b (p + 1) 1 (fun j k => β j k • ψ) t) -
      (LA.root b p α - LA.root b p β) * ψ t| ≤ D * Sgeo b ψ t := by
  obtain ⟨M, hM⟩ := Vg_bounded hψ
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨0, by positivity⟩)
  rw [blockPath_atom_apply, blockPath_atom_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have h0 : ∑ k : Fin (2 ^ (b * ((0 : Fin (p + 1)) : ℕ))),
      (2 : ℝ)⁻¹ ^ (b * ((0 : Fin (p + 1)) : ℕ)) *
        (α 0 k * ψ ((2 : ℝ) ^ (b * ((0 : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) -
      ∑ k : Fin (2 ^ (b * ((0 : Fin (p + 1)) : ℕ))),
      (2 : ℝ)⁻¹ ^ (b * ((0 : Fin (p + 1)) : ℕ)) *
        (β 0 k * ψ ((2 : ℝ) ^ (b * ((0 : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) =
      (LA.root b p α - LA.root b p β) * ψ t := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem ⟨0, by positivity⟩ (Finset.mem_univ _) fun k _ hk => by
      exfalso
      apply hk
      ext
      have := k.2
      simp only [Fin.val_zero, mul_zero, pow_zero] at this
      simp only
      omega]
    simp [LA.root]
    ring
  rw [h0, add_sub_cancel_left]
  -- the descendants
  have hrow : ∀ i : Fin p, |∑ k, (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
        (α i.succ k * ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) -
      ∑ k, (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
        (β i.succ k * ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ)))| ≤
      D * ((2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
        ψ (Int.fract ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t))) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_shift_fract (N := b * ((i.succ : Fin (p + 1)) : ℕ)) hψ ht, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_nonneg (hψ0 _)]
    have := hD i.succ k
    calc (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * (|α i.succ k - β i.succ k| *
          ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ)))
        ≤ (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * (D *
          ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) := by
          gcongr
          exact hψ0 _
      _ = D * ((2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
          ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) := by ring
  calc |∑ i : Fin p, (∑ k, (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
        (α i.succ k * ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))) -
      ∑ k, (2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
        (β i.succ k * ψ ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t - ((k : ℕ) : ℝ))))|
      ≤ ∑ i : Fin p, D * ((2 : ℝ)⁻¹ ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) *
          ψ (Int.fract ((2 : ℝ) ^ (b * ((i.succ : Fin (p + 1)) : ℕ)) * t))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hrow i)
    _ = D * ∑ h ∈ Finset.range p, (2 : ℝ)⁻¹ ^ (b * (h + 1)) *
          ψ (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t)) := by
        simp only [Fin.val_succ]
        rw [← Finset.mul_sum]
        exact congrArg (D * ·) (Fin.sum_univ_eq_sum_range (fun h => (2 : ℝ)⁻¹ ^ (b * (h + 1)) *
          ψ (Int.fract ((2 : ℝ) ^ (b * (h + 1)) * t))) p)
    _ ≤ D * Sgeo b ψ t := mul_le_mul_of_nonneg_left (sum_le_Sgeo hb hψ0 hM p t) hD0

/-- SD (3.5), the metric comparison for an atom family: amplitude arrays with separation `m` and
diameter `R m` satisfy (3.3) with the constant `c_ψ` of (3.4). Tree grouping from the root as in
packet LA; on a differing root, `|X_σ − X_τ| ≥ [δψ − R m S_ψ]₊`, the block mass is at most
`L_ψ (δ + m R/(B − 1))`, and `[δψ − RmS]₊/(δ + mK)` is nondecreasing in `δ ≥ m`. -/
theorem atom_mass_le_l1 {b n : ℕ} (hb : 1 ≤ b) {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n)
    (hψ0 : ∀ t, 0 ≤ ψ t) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) :
    ∀ (p : ℕ) (α β : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → ℝ),
    (∀ j k, α j k ≠ β j k → m ≤ |α j k - β j k|) → (∀ j k, |α j k - β j k| ≤ R * m) →
    cGeo b R ψ * LA.mass b p (fun j k => α j k • ψ) (fun j k => β j k • ψ) ≤
      l1 (blockPath b p 1 fun j k => α j k • ψ) (blockPath b p 1 fun j k => β j k • ψ)
  | 0, α, β, _, _ => by simp [LA.mass, l1, blockPath]
  | p + 1, α, β, hsep, hD => by
    have hσ : ∀ j k, α j k • ψ ∈ Vg ℝ n := fun j k => HigherDimLFPP.Var.smul_mem_Vg hψ _
    have hτ : ∀ j k, β j k • ψ ∈ Vg ℝ n := fun j k => HigherDimLFPP.Var.smul_mem_Vg hψ _
    obtain ⟨-, -, heq⟩ := LA.l1_top b p n (fun j k => α j k • ψ) (fun j k => β j k • ψ) hσ hτ
    rw [LA.mass_succ]
    by_cases h0 : LA.root b p α = LA.root b p β
    · have h0' : LA.root b p (fun j k => α j k • ψ) = LA.root b p (fun j k => β j k • ψ) := by
        show LA.root b p α • ψ = LA.root b p β • ψ
        rw [h0]
      rw [heq h0', h0', LA.l1_self, zero_add, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ => ?_) (by positivity)
      exact atom_mass_le_l1 hb hψ hψ0 hm hR p (LA.subArr b p α k₁) (LA.subArr b p β k₁)
        (fun j k => hsep _ _) (fun j k => hD _ _)
    · set L := ∫ t in (0 : ℝ)..1, ψ t with hL
      have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun t _ => hψ0 t
      have h2b := one_lt_two_pow hb
      set K := R / ((2 : ℝ) ^ b - 1) with hK
      have hK0 : 0 ≤ K := div_nonneg hR (by linarith)
      set δ := |LA.root b p α - LA.root b p β| with hδ
      have hδm : m ≤ δ := hsep 0 ⟨0, by positivity⟩ h0
      have hS0 : ∀ t, 0 ≤ Sgeo b ψ t := Sgeo_nonneg hψ0
      have hSc : Continuous (Sgeo b ψ) := continuous_Sgeo_Vg hb hψ
      have hψc : Continuous ψ := HigherDimLFPP.Var.Vg_continuous hψ
      set N₁ := ∫ t in (0 : ℝ)..1, max 0 (ψ t - R * Sgeo b ψ t) with hN₁
      set N₂ := ∫ t in (0 : ℝ)..1, max 0 (δ * ψ t - R * m * Sgeo b ψ t) with hN₂
      have hN₂0 : 0 ≤ N₂ := intervalIntegral.integral_nonneg zero_le_one fun t _ => le_max_left _ _
      have hcdef : cGeo b R ψ = N₁ / (L * (1 + K)) := rfl
      have hc0 : 0 ≤ cGeo b R ψ := by
        rw [hcdef]
        exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun t _ => le_max_left _ _)
          (mul_nonneg hL0 (by linarith))
      -- the block mass of the tree
      have hroot : l1 (LA.root b p fun j k => α j k • ψ) (LA.root b p fun j k => β j k • ψ) =
          δ * L := l1_smul_atom hψ0 _ _
      have hsub : ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
          LA.mass b p (LA.subArr b p (fun j k => α j k • ψ) k₁)
            (LA.subArr b p (fun j k => β j k • ψ) k₁) ≤ m * K * L := by
        have hmass : ∀ k₁ : Fin (2 ^ b), LA.mass b p (LA.subArr b p (fun j k => α j k • ψ) k₁)
            (LA.subArr b p (fun j k => β j k • ψ) k₁) ≤ R * m * L / (1 - (2 : ℝ)⁻¹ ^ b) :=
          fun k₁ => LA.mass_le b hb (R * m * L) (by positivity) p _ _ fun j k => by
            show l1 (α _ _ • ψ) (β _ _ • ψ) ≤ R * m * L
            rw [l1_smul_atom hψ0]
            exact mul_le_mul_of_nonneg_right (hD _ _) hL0
        calc ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
              LA.mass b p (LA.subArr b p (fun j k => α j k • ψ) k₁)
                (LA.subArr b p (fun j k => β j k • ψ) k₁)
            ≤ ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b), R * m * L / (1 - (2 : ℝ)⁻¹ ^ b) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ => hmass k₁) (by positivity)
          _ = m * K * L := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK, inv_pow]
              push_cast
              have hB1 : (2 : ℝ) ^ b - 1 ≠ 0 := by linarith
              have hB2 : (1 : ℝ) - ((2 : ℝ) ^ b)⁻¹ ≠ 0 := by
                have : ((2 : ℝ) ^ b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2b
                linarith
              field_simp
      -- the pointwise lower bound on the root interval
      have hl1 : N₂ ≤ l1 (blockPath b (p + 1) 1 fun j k => α j k • ψ)
          (blockPath b (p + 1) 1 fun j k => β j k • ψ) := by
        have hXc : Continuous fun t => ‖blockPath b (p + 1) 1 (fun j k => α j k • ψ) t -
            blockPath b (p + 1) 1 (fun j k => β j k • ψ) t‖ :=
          ((HigherDimLFPP.Var.Vg_continuous (LA.blockPath_mem_top b (p + 1) n 1 _ hσ)).sub
            (HigherDimLFPP.Var.Vg_continuous (LA.blockPath_mem_top b (p + 1) n 1 _ hτ))).norm
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.max ((continuous_const.mul hψc).sub
            (continuous_const.mul hSc))).intervalIntegrable _ _)
          (hXc.intervalIntegrable _ _) fun t ht => ?_
        have hb' := atom_diff_bound hb hψ hψ0 α β hD ht
        have hab := abs_sub_abs_le_abs_sub ((LA.root b p α - LA.root b p β) * ψ t)
          (blockPath b (p + 1) 1 (fun j k => α j k • ψ) t -
            blockPath b (p + 1) 1 (fun j k => β j k • ψ) t)
        rw [abs_sub_comm ((LA.root b p α - LA.root b p β) * ψ t), abs_mul,
          abs_of_nonneg (hψ0 t)] at hab
        rw [Real.norm_eq_abs]
        refine max_le (abs_nonneg _) ?_
        linarith
      -- monotonicity in the root amplitude
      have hcmp : cGeo b R ψ * (δ * L + m * K * L) ≤ N₂ := by
        rcases eq_or_lt_of_le hL0 with hL' | hL'
        · rw [hcdef, ← hL', zero_mul, div_zero, zero_mul]
          exact hN₂0
        · have hpt : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (ψ t - R * Sgeo b ψ t) * (δ + m * K) ≤
              (1 + K) * max 0 (δ * ψ t - R * m * Sgeo b ψ t) := by
            intro t _
            rcases le_or_gt (ψ t - R * Sgeo b ψ t) 0 with h | h
            · rw [max_eq_left h, zero_mul]
              exact mul_nonneg (by linarith) (le_max_left _ _)
            · have hψt := hψ0 t
              have hSt := hS0 t
              have h' : 0 < δ * ψ t - R * m * Sgeo b ψ t := by nlinarith
              rw [max_eq_right h.le, max_eq_right h'.le]
              nlinarith [mul_nonneg (sub_nonneg.2 hδm)
                (add_nonneg (mul_nonneg hK0 hψt) (mul_nonneg hR hSt))]
          have hint : N₁ * (δ + m * K) ≤ (1 + K) * N₂ := by
            rw [hN₁, hN₂, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hpt
            · exact ((continuous_const.max (hψc.sub (continuous_const.mul hSc))).mul
                continuous_const).intervalIntegrable _ _
            · exact (continuous_const.mul (continuous_const.max ((continuous_const.mul hψc).sub
                (continuous_const.mul hSc)))).intervalIntegrable _ _
          rw [hcdef, show δ * L + m * K * L = L * (δ + m * K) by ring, div_mul_eq_mul_div,
            div_le_iff₀ (by positivity)]
          calc N₁ * (L * (δ + m * K)) = L * (N₁ * (δ + m * K)) := by ring
            _ ≤ L * ((1 + K) * N₂) := mul_le_mul_of_nonneg_left hint hL0
            _ = N₂ * (L * (1 + K)) := by ring
      calc cGeo b R ψ * (l1 (LA.root b p fun j k => α j k • ψ) (LA.root b p fun j k => β j k • ψ) +
            ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
              LA.mass b p (LA.subArr b p (fun j k => α j k • ψ) k₁)
                (LA.subArr b p (fun j k => β j k • ψ) k₁))
          ≤ cGeo b R ψ * (δ * L + m * K * L) := by
            refine mul_le_mul_of_nonneg_left ?_ hc0
            rw [hroot]
            linarith
        _ ≤ N₂ := hcmp
        _ ≤ _ := hl1

/-- SD (3.5): a family of multiples `a ψ` of an atom, with amplitude separation `m` and diameter
`R m`, is block separated with the constant `c_ψ` of (3.4). -/
theorem blockSeparated_atom {b n : ℕ} (hb : 1 ≤ b) {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n)
    (hψ0 : ∀ t, 0 ≤ ψ t) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (F : Finset (Vg ℝ n))
    (amp : Vg ℝ n → ℝ) (hamp : ∀ f ∈ F, (f : ℝ → ℝ) = amp f • ψ)
    (hsepA : ∀ f ∈ F, ∀ g ∈ F, amp f ≠ amp g → m ≤ |amp f - amp g|)
    (hdiamA : ∀ f ∈ F, ∀ g ∈ F, |amp f - amp g| ≤ R * m) :
    BlockSeparated F b (cGeo b R ψ) := by
  intro p σ τ
  have h := atom_mass_le_l1 hb hψ hψ0 hm hR p (fun j k => amp (σ j k)) (fun j k => amp (τ j k))
    (fun j k => hsepA _ (σ j k).2 _ (τ j k).2) (fun j k => hdiamA _ (σ j k).2 _ (τ j k).2)
  have eσ : (fun j k => ((σ j k : Vg ℝ n) : ℝ → ℝ)) = fun j k => amp (σ j k) • ψ := by
    funext j k; exact hamp _ (σ j k).2
  have eτ : (fun j k => ((τ j k : Vg ℝ n) : ℝ → ℝ)) = fun j k => amp (τ j k) • ψ := by
    funext j k; exact hamp _ (τ j k).2
  have hm' : ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 *
      l1 ((σ j k : Vg ℝ n) : ℝ → ℝ) (τ j k) =
      LA.mass b p (fun j k => amp (σ j k) • ψ) (fun j k => amp (τ j k) • ψ) := by
    unfold LA.mass
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hamp _ (σ j k).2, hamp _ (τ j k).2]
  rw [hm', eσ, eτ]
  exact h

end Atom

/-! ## Part 3. The exact Gaussian structure of the amplitude family (SD (3.8), Brownian scaling) -/

/-- The amplitude pattern `{0, 1, 2, −1, −2}`. -/
def c5 : Fin 5 → ℝ := ![0, 1, 2, -1, -2]

/-- Gram vectors (in units of `σ`) of the five members: `0, e₀, e₀ + e₁, e₂, e₂ + e₃`. -/
def w5 : Fin 5 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1]]

/-- The amplitudes `{0, u, 2u, −u, −2u}`. -/
def amp5 (u : ℝ) (i : Fin 5) : ℝ := u * c5 i

/-- The negation of amplitude indices. -/
def neg5 : Fin 5 → Fin 5 := ![0, 3, 4, 1, 2]

lemma c5_gram (i j : Fin 5) : |c5 i| + |c5 j| - |c5 i - c5 j| = 2 * ∑ k, w5 i k * w5 j k := by
  fin_cases i <;> fin_cases j <;> norm_num [c5, w5, Fin.sum_univ_four]

lemma c5_sep (i j : Fin 5) (h : c5 i ≠ c5 j) : 1 ≤ |c5 i - c5 j| ∧ |c5 i - c5 j| ≤ 4 := by
  fin_cases i <;> fin_cases j <;> (try norm_num [c5] at h) <;> norm_num [c5]

lemma c5_diam (i j : Fin 5) : |c5 i - c5 j| ≤ 4 := by
  fin_cases i <;> fin_cases j <;> norm_num [c5]

lemma c5_neg (i : Fin 5) : c5 (neg5 i) = -c5 i := by
  fin_cases i <;> norm_num [c5, neg5]

open scoped Classical in
/-- The atom family `F = {a ψ : a ∈ {0, ±u, ±2u}}` as a `Finset` of `V_n(ℝ)` (SD l. 666–668). -/
def atomFam {n : ℕ} {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n) (u : ℝ) : Finset (Vg ℝ n) :=
  Finset.univ.image fun i : Fin 5 => (⟨amp5 u i • ψ, HigherDimLFPP.Var.smul_mem_Vg hψ _⟩ : Vg ℝ n)

section AtomFam

variable {n : ℕ} {ψ : ℝ → ℝ} (hψ : ψ ∈ Vg ℝ n)

lemma mem_atomFam {u : ℝ} {f : Vg ℝ n} (hf : f ∈ atomFam hψ u) :
    ∃ i : Fin 5, (f : ℝ → ℝ) = amp5 u i • ψ := by
  classical
  unfold atomFam at hf
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
  exact ⟨i, rfl⟩

lemma atomFam_mem (u : ℝ) (i : Fin 5) :
    (⟨amp5 u i • ψ, HigherDimLFPP.Var.smul_mem_Vg hψ _⟩ : Vg ℝ n) ∈ atomFam hψ u := by
  classical
  unfold atomFam
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma atomFam_nonempty (u : ℝ) : (atomFam hψ u).Nonempty := ⟨_, atomFam_mem hψ u 0⟩

lemma atomFam_symm (u : ℝ) : ∀ f ∈ atomFam hψ u, ∃ g ∈ atomFam hψ u,
    (g : ℝ → ℝ) = -(f : ℝ → ℝ) := by
  intro f hf
  obtain ⟨i, hi⟩ := mem_atomFam hψ hf
  refine ⟨_, atomFam_mem hψ u (neg5 i), ?_⟩
  show amp5 u (neg5 i) • ψ = _
  rw [hi, amp5, amp5, c5_neg, ← neg_smul]
  ring_nf

/-- SD (3.5) for the five-point family: block separation with the constant `c_ψ` of (3.4) at `R = 4`. -/
theorem blockSeparated_atomFam {b : ℕ} (hb : 1 ≤ b) (hψ0 : ∀ t, 0 ≤ ψ t) {u : ℝ} (hu : 0 < u) :
    BlockSeparated (atomFam hψ u) b (cGeo b 4 ψ) := by
  classical
  let amp : Vg ℝ n → ℝ := fun f =>
    if h : ∃ i : Fin 5, (f : ℝ → ℝ) = amp5 u i • ψ then amp5 u (Classical.choose h) else 0
  have hamp : ∀ f ∈ atomFam hψ u, (f : ℝ → ℝ) = amp f • ψ := by
    intro f hf
    have h := mem_atomFam hψ hf
    simp only [amp, h, dite_true]
    exact Classical.choose_spec h
  have hampi : ∀ f ∈ atomFam hψ u, ∃ i, amp f = amp5 u i := by
    intro f hf
    have h := mem_atomFam hψ hf
    exact ⟨Classical.choose h, by simp only [amp, h, dite_true]⟩
  refine blockSeparated_atom hb hψ hψ0 hu (by norm_num) _ amp hamp (fun f hf g hg hne => ?_)
    (fun f hf g hg => ?_)
  · obtain ⟨i, hi⟩ := hampi f hf
    obtain ⟨j, hj⟩ := hampi g hg
    rw [hi, hj, amp5, amp5, ← mul_sub, abs_mul, abs_of_pos hu]
    rw [hi, hj, amp5, amp5] at hne
    have hne' : c5 i ≠ c5 j := fun e => hne (by rw [e])
    nlinarith [(c5_sep i j hne').1]
  · obtain ⟨i, hi⟩ := hampi f hf
    obtain ⟨j, hj⟩ := hampi g hg
    rw [hi, hj, amp5, amp5, ← mul_sub, abs_mul, abs_of_pos hu]
    nlinarith [c5_diam i j]

lemma gCov_smul_atom (hψ0 : ∀ t, 0 ≤ ψ t) (a a' : ℝ) :
    gCov (a • ψ) (a' • ψ) = Real.pi * (|a| + |a'| - |a - a'|) * ∫ t in (0 : ℝ)..1, ψ t := by
  have h : ∫ x in (0 : ℝ)..1, (‖(a • ψ) x‖ + ‖(a' • ψ) x‖ - ‖(a • ψ) x - (a' • ψ) x‖) =
      (|a| + |a'| - |a - a'|) * ∫ t in (0 : ℝ)..1, ψ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hψ0 t)]
    ring
  unfold gCov
  rw [h]
  ring

/-- SD (3.8), Brownian scaling: for an atom `ψ ≥ 0` and `σ² = 2π u L_ψ`, the five-point family has
`Γ_F = σ J₂(z)`, `z = u² E(ψ)/σ`: on each amplitude ray `a ↦ G(aψ)` is a Brownian motion of rate
`2π L_ψ` and the two rays are independent (Gram vectors `σ(0, e₀, e₀ + e₁, e₂, e₂ + e₃)`). -/
theorem gammaF_atomFam (hψ0 : ∀ t, 0 ≤ ψ t) {u σ : ℝ} (hu : 0 ≤ u) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = 2 * Real.pi * u * ∫ t in (0 : ℝ)..1, ψ t) :
    gammaF (atomFam hψ u) = σ * J2 (u ^ 2 * energy ψ / σ) := by
  classical
  set L := ∫ t in (0 : ℝ)..1, ψ t with hL
  set z := u ^ 2 * energy ψ / σ with hz
  have hσz : σ * z = u ^ 2 * energy ψ := by rw [hz]; field_simp
  let φ : Fin 5 → Vg ℝ n := fun i => ⟨amp5 u i • ψ, HigherDimLFPP.Var.smul_mem_Vg hψ _⟩
  let v : Fin 5 → EuclideanSpace ℝ (Fin 4) := fun i => σ • WithLp.toLp 2 (w5 i)
  have hv : ∀ i (y : Fin 4 → ℝ), ⟪v i, WithLp.toLp 2 y⟫ = σ * ∑ k, w5 i k * y k := by
    intro i y
    simp only [v]
    rw [real_inner_smul_left, PiLp.inner_apply]
    simp [mul_comm]
  have hgram : ∀ i j, gCov (φ i : ℝ → ℝ) (φ j) = ⟪v i, v j⟫ := by
    intro i j
    show gCov (amp5 u i • ψ) (amp5 u j • ψ) = _
    rw [gCov_smul_atom hψ0, amp5, amp5, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu]
    simp only [v]
    rw [real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply]
    have hc := c5_gram i j
    simp only [RCLike.inner_apply, conj_trivial]
    have e : ∑ k, w5 j k * w5 i k = ∑ k, w5 i k * w5 j k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e]
    calc Real.pi * (u * |c5 i| + u * |c5 j| - u * |c5 i - c5 j|) * L
        = Real.pi * u * L * (|c5 i| + |c5 j| - |c5 i - c5 j|) := by ring
      _ = Real.pi * u * L * (2 * ∑ k, w5 i k * w5 j k) := by rw [hc]
      _ = σ * (σ * ∑ k, w5 i k * w5 j k) := by rw [← mul_assoc σ σ, ← sq, hσ2]; ring
  have hdrift : ∀ i, -energy (φ i : ℝ → ℝ) = -(c5 i ^ 2 * (σ * z)) := by
    intro i
    show -energy (amp5 u i • ψ) = _
    rw [HigherDimLFPP.Var.energy_smul hψ, amp5, hσz]
    ring
  -- `Γ_F` as a vector expected maximum over the five indices
  have h1 : gammaF (atomFam hψ u) = vecExpectedMax (Finset.univ : Finset (Fin 5)) v
      (fun i => -(c5 i ^ 2 * (σ * z))) := by
    unfold gammaF atomFam
    rw [HigherDimLFPP.Var.gEM_image _ φ _ _ (HigherDimLFPP.Var.gCov_psdOn_Vg n _),
      ← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    rw [LQGDimension.gaussianExpectedMax_congr _ _ fun i _ j _ => hgram i j]
    congr 1
    funext i
    exact hdrift i
  -- the integrand
  have hpt : ∀ y : Fin 4 → ℝ, (⨆ i : (Finset.univ : Finset (Fin 5)),
      ⟪v i, WithLp.toLp 2 y⟫ + -(c5 i ^ 2 * (σ * z))) =
      σ * max 0 (max (max (y 0 - z) (y 0 + y 1 - 4 * z)) (max (y 2 - z) (y 2 + y 3 - 4 * z))) := by
    intro y
    set d : Fin 5 → ℝ := ![0, y 0 - z, y 0 + y 1 - 4 * z, y 2 - z, y 2 + y 3 - 4 * z] with hd
    have hterm : ∀ i : Fin 5, ⟪v i, WithLp.toLp 2 y⟫ + -(c5 i ^ 2 * (σ * z)) = σ * d i := by
      intro i
      rw [hv]
      fin_cases i <;> simp [w5, c5, d, Fin.sum_univ_four] <;> ring
    simp_rw [hterm]
    rw [← Real.mul_iSup_of_nonneg hσ.le]
    congr 1
    have hb : BddAbove (Set.range fun i : (Finset.univ : Finset (Fin 5)) => d i) :=
      Finite.bddAbove_range _
    have hle : ∀ k : Fin 5, d k ≤ ⨆ i : (Finset.univ : Finset (Fin 5)), d i := fun k =>
      le_ciSup (f := fun i : (Finset.univ : Finset (Fin 5)) => d i) hb ⟨k, Finset.mem_univ k⟩
    have : Nonempty (Finset.univ : Finset (Fin 5)) := ⟨⟨0, Finset.mem_univ _⟩⟩
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      obtain ⟨i, -⟩ := i
      fin_cases i <;> simp [d]
    · have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      have h3 := hle 3
      have h4 := hle 4
      simp only [d] at h0 h1 h2 h3 h4
      exact max_le h0 (max_le (max_le h1 h2) (max_le h3 h4))
  rw [h1]
  unfold vecExpectedMax J2 stdCoord
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
    ((Measurable.iSup fun i => by fun_prop).aestronglyMeasurable)]
  simp_rw [hpt]
  rw [integral_const_mul]

end AtomFam

/-! ## Part 4. The dyadic interpolants of the atom `ϕ(t) = t(1 − t)` (SD l. 623–627) -/

/-- `ϕ` cut off outside `[0,1]`. -/
def phiCut (t : ℝ) : ℝ := max 0 (phiAtom t)

/-- The dyadic affine interpolant `ϕ_k ∈ V_k(ℝ)` of `ϕ` at the nodes `j 2⁻ᵏ`. -/
def phiK (k : ℕ) : ℝ → ℝ := HigherDimLFPP.Var.coarse k phiCut

/-- The interpolation error `η_k = 4⁻ᵏ/4`. -/
def etaK (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹ ^ 2 / 4

lemma phiAtom_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ phiAtom t :=
  mul_nonneg h0 (by linarith)

lemma phiAtom_le (t : ℝ) : phiAtom t ≤ 1 / 4 := by
  unfold phiAtom; nlinarith [sq_nonneg (t - 1 / 2)]

lemma phiCut_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : phiCut t = phiAtom t :=
  max_eq_right (phiAtom_nonneg h0 h1)

lemma phiCut_out {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : phiCut t = 0 := by
  unfold phiCut phiAtom
  apply max_eq_left
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h
  · nlinarith
  · nlinarith

lemma phiK_mem (k : ℕ) : phiK k ∈ Vg ℝ k :=
  HigherDimLFPP.Var.coarse_mem k (by simp [phiCut, phiAtom]) (by simp [phiCut, phiAtom])
    fun _ hx => phiCut_out hx

lemma phiK_nonneg (k : ℕ) (t : ℝ) : 0 ≤ phiK k t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · obtain ⟨j, -, hj⟩ := LA.exists_cell k ht
    have hN : (0 : ℝ) < 2 ^ k := by positivity
    have h1 : (j : ℝ) ≤ 2 ^ k * t := by
      have := hj.1; rw [div_le_iff₀ hN] at this; linarith
    have h2 : 2 ^ k * t ≤ (j : ℝ) + 1 := by
      have := hj.2; rw [le_div_iff₀ hN] at this; linarith
    unfold phiK
    rw [HigherDimLFPP.Var.coarse_piece_nat k phiCut j hj, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (le_max_left _ _))
      (mul_nonneg (by linarith) (le_max_left _ _))
  · rw [(phiK_mem k).2.2.1 t ht]

/-- On `[0,1]`: `0 ≤ ϕ − ϕ_k ≤ η_k`; on the cell `[a, a + h]`, `ϕ − ϕ_k = (t − a)(a + h − t)`. -/
lemma phiK_err (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ phiAtom x - phiK k x ∧ phiAtom x - phiK k x ≤ etaK k := by
  obtain ⟨j, hjk, hj⟩ := LA.exists_cell k hx
  set N : ℝ := (2 : ℝ) ^ k with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have h1 : (j : ℝ) / N ≤ x := hj.1
  have h2 : x ≤ ((j : ℝ) + 1) / N := hj.2
  have hjN : ((j : ℝ) + 1) ≤ N := by
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hjk
    push_cast at this; linarith
  have ha0 : 0 ≤ (j : ℝ) / N := by positivity
  have ha1 : (j : ℝ) / N ≤ 1 := by rw [div_le_one hN]; linarith
  have hb0 : 0 ≤ ((j : ℝ) + 1) / N := by positivity
  have hb1 : ((j : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN]; linarith
  have key : phiAtom x - phiK k x = (x - (j : ℝ) / N) * (((j : ℝ) + 1) / N - x) := by
    unfold phiK
    rw [HigherDimLFPP.Var.coarse_piece_nat k phiCut j hj, smul_eq_mul, smul_eq_mul,
      phiCut_eq ha0 ha1, phiCut_eq hb0 hb1]
    unfold phiAtom
    rw [← hNdef]
    field_simp
    ring
  rw [key]
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  have e : etaK k = (1 / N) ^ 2 / 4 := by rw [etaK, hNdef, one_div]
  rw [e]
  have hh : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := by ring
  rw [hh] at h2 ⊢
  nlinarith [sq_nonneg (x - (j : ℝ) / N - 1 / N / 2)]

lemma etaK_nonneg (k : ℕ) : 0 ≤ etaK k := by unfold etaK; positivity

lemma etaK_le (k : ℕ) (hk : 1 ≤ k) : etaK k ≤ 1 / 16 := by
  unfold etaK
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have h0 : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  nlinarith

lemma tendsto_etaK : Tendsto etaK atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have := (h.pow 2).div_const 4
  rw [show (0 : ℝ) ^ 2 / 4 = 0 by norm_num] at this
  exact this

lemma abs_phiK_le (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : |phiK k x| ≤ 1 / 4 := by
  rw [abs_of_nonneg (phiK_nonneg k x)]
  have := (phiK_err k ⟨h0, h1.le⟩).1
  linarith [phiAtom_le x]

lemma abs_phiAtom_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : |phiAtom x| ≤ 1 / 4 := by
  rw [abs_of_nonneg (phiAtom_nonneg h0 h1.le)]
  exact phiAtom_le x

lemma continuous_phiAtom : Continuous phiAtom := by
  unfold phiAtom; fun_prop

lemma integral_phiAtom : ∫ t in (0 : ℝ)..1, phiAtom t = 1 / 6 := by
  have e : (fun t => phiAtom t) = fun t => t - t ^ 2 := by funext t; unfold phiAtom; ring
  rw [e, intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t ^ 2)
    (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  norm_num

/-- `1/6 − η_k ≤ L_{ϕ_k} ≤ 1/6`. -/
lemma integral_phiK (k : ℕ) : 1 / 6 - etaK k ≤ ∫ t in (0 : ℝ)..1, phiK k t ∧
    ∫ t in (0 : ℝ)..1, phiK k t ≤ 1 / 6 := by
  have hc : Continuous (phiK k) := HigherDimLFPP.Var.Vg_continuous (phiK_mem k)
  constructor
  · rw [← integral_phiAtom]
    have : (∫ t in (0 : ℝ)..1, phiAtom t) - etaK k = ∫ t in (0 : ℝ)..1, (phiAtom t - etaK k) := by
      rw [intervalIntegral.integral_sub (continuous_phiAtom.intervalIntegrable _ _)
        intervalIntegrable_const]
      simp
    rw [this]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_phiAtom.sub continuous_const).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun t ht => ?_
    linarith [(phiK_err k ht).2]
  · rw [← integral_phiAtom]
    exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (continuous_phiAtom.intervalIntegrable _ _) fun t ht => by linarith [(phiK_err k ht).1]

/-- The interpolant takes the values of `ϕ` at the nodes. -/
lemma phiK_node (k j : ℕ) (hj : j < 2 ^ k) :
    phiK k (((j : ℝ) + 1) / 2 ^ k) - phiK k ((j : ℝ) / 2 ^ k) =
      phiAtom (((j : ℝ) + 1) / 2 ^ k) - phiAtom ((j : ℝ) / 2 ^ k) := by
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hjN : ((j : ℝ) + 1) ≤ 2 ^ k := by
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at this; linarith
  have hle : (j : ℝ) / 2 ^ k ≤ ((j : ℝ) + 1) / 2 ^ k := by gcongr; linarith
  have ha0 : 0 ≤ (j : ℝ) / 2 ^ k := by positivity
  have ha1 : (j : ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one hN]; linarith
  have hb0 : 0 ≤ ((j : ℝ) + 1) / 2 ^ k := by positivity
  have hb1 : ((j : ℝ) + 1) / 2 ^ k ≤ 1 := by rw [div_le_one hN]; linarith
  unfold phiK
  rw [HigherDimLFPP.Var.coarse_piece_nat k phiCut j (right_mem_Icc.2 hle),
    HigherDimLFPP.Var.coarse_piece_nat k phiCut j (left_mem_Icc.2 hle),
    phiCut_eq ha0 ha1, phiCut_eq hb0 hb1]
  have e1 : (2 : ℝ) ^ k * (((j : ℝ) + 1) / 2 ^ k) - j = 1 := by field_simp; ring
  have e0 : (2 : ℝ) ^ k * ((j : ℝ) / 2 ^ k) - j = 0 := by field_simp; ring
  rw [e1, e0]
  simp

/-- The energy of the interpolant: `E(ϕ_k) = (1 − 4⁻ᵏ)/6` (telescoping with `G(t) = −(1 − 2t)³/6`). -/
lemma energy_phiK (k : ℕ) : energy (phiK k) = (1 - ((2 : ℝ) ^ k)⁻¹ ^ 2) / 6 := by
  rw [HigherDimLFPP.Var.Vg_energy (phiK_mem k)]
  set N : ℝ := (2 : ℝ) ^ k with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have hcast : ((2 ^ k : ℕ) : ℝ) = N := by rw [hNdef]; push_cast; ring
  let G : ℝ → ℝ := fun t => -(1 - 2 * t) ^ 3 / 6
  have hterm : ∀ j ∈ Finset.range (2 ^ k), N / 2 *
      ‖phiK k (((j : ℝ) + 1) / N) - phiK k ((j : ℝ) / N)‖ ^ 2 =
      1 / 2 * (G (((j + 1 : ℕ) : ℝ) / N) - G ((j : ℝ) / N)) - 1 / (6 * N ^ 3) := by
    intro j hj
    rw [hNdef, phiK_node k j (Finset.mem_range.1 hj), ← hNdef, Real.norm_eq_abs, sq_abs]
    simp only [G, phiAtom]
    push_cast
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun j : ℕ => G ((j : ℝ) / N)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hcast]
  simp only [G, Nat.cast_zero, zero_div]
  rw [div_self hN.ne']
  field_simp
  ring

/-- `S_ϕ` of the probe is `Sgeo 4 ϕ`. -/
lemma SphiAtom_eq : SphiAtom = Sgeo 4 phiAtom := by
  funext t
  unfold SphiAtom Sgeo
  refine tsum_congr fun h => ?_
  rw [pow_mul, pow_mul]
  norm_num

/-- SD l. 625–627, the geometric factor converges: `c_ϕ − 6 η_k ≤ c_{ϕ_k}` (`R = 4`, `b = 4`). -/
lemma cGeo_phiK_ge (k : ℕ) (hk : 1 ≤ k) : cGeoPhi - 6 * etaK k ≤ cGeo 4 4 (phiK k) := by
  set η := etaK k with hη
  have hη0 : 0 ≤ η := etaK_nonneg k
  have hη1 : η ≤ 1 / 16 := etaK_le k hk
  obtain ⟨hL1, hL2⟩ := integral_phiK k
  set L := ∫ t in (0 : ℝ)..1, phiK k t with hL
  have hL0 : 0 < L := by linarith
  have h15 : (1 : ℝ) + 4 / ((2 : ℝ) ^ 4 - 1) = 19 / 15 := by norm_num
  set Sk := Sgeo 4 (phiK k) with hSk
  set S0 := Sgeo 4 phiAtom with hS0
  have hSkc : Continuous Sk := continuous_Sgeo_Vg (by norm_num) (phiK_mem k)
  have hS0c : Continuous S0 := continuous_Sgeo (by norm_num) continuous_phiAtom.continuousOn
    (by simp [phiAtom]) abs_phiAtom_le
  have hψc : Continuous (phiK k) := HigherDimLFPP.Var.Vg_continuous (phiK_mem k)
  -- `|S_{ϕ_k} − S_ϕ| ≤ η/15`
  have hS : ∀ t, |Sk t - S0 t| ≤ η / 15 := by
    intro t
    rw [hSk, hS0, Sgeo_sub (by norm_num) (abs_phiK_le k) abs_phiAtom_le]
    have := abs_Sgeo_le (b := 4) (by norm_num) (g := fun x => phiK k x - phiAtom x) (M := η)
      (fun x h0 h1 => by
        rw [abs_sub_comm, abs_of_nonneg (phiK_err k ⟨h0, h1.le⟩).1]
        exact (phiK_err k ⟨h0, h1.le⟩).2) t
    norm_num at this ⊢
    exact this
  -- the numerators
  set N0 := ∫ t in (0 : ℝ)..1, max 0 (phiAtom t - 4 * S0 t) with hN0
  set Nk := ∫ t in (0 : ℝ)..1, max 0 (phiK k t - 4 * Sk t) with hNk
  have hNk0 : 0 ≤ Nk := intervalIntegral.integral_nonneg zero_le_one fun t _ => le_max_left _ _
  have hNkN0 : N0 - 19 / 15 * η ≤ Nk := by
    have c1 : Continuous fun t => max 0 (phiAtom t - 4 * S0 t) :=
      continuous_const.max (continuous_phiAtom.sub (continuous_const.mul hS0c))
    have e : N0 - 19 / 15 * η = ∫ t in (0 : ℝ)..1, (max 0 (phiAtom t - 4 * S0 t) - 19 / 15 * η) := by
      rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      rfl
    rw [e]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.max (continuous_phiAtom.sub (continuous_const.mul hS0c))).sub
        continuous_const).intervalIntegrable _ _)
      ((continuous_const.max (hψc.sub (continuous_const.mul hSkc))).intervalIntegrable _ _)
      fun t ht => ?_
    have h1 := (phiK_err k ht).2
    have h2 := (abs_le.1 (hS t)).2
    have : phiAtom t - 4 * S0 t ≤ max 0 (phiK k t - 4 * Sk t) + 19 / 15 * η := by
      have := le_max_right 0 (phiK k t - 4 * Sk t)
      rw [← hη] at h1
      linarith
    exact sub_le_iff_le_add.2 (max_le (by positivity) this)
  have hcK : cGeo 4 4 (phiK k) = Nk / (L * (19 / 15)) := by
    show Nk / (L * (1 + 4 / ((2 : ℝ) ^ 4 - 1))) = _
    rw [h15]
  have hc0 : cGeoPhi = N0 / ((1 / 6) * (19 / 15)) := by
    unfold cGeoPhi
    rw [SphiAtom_eq]
    norm_num
    rfl
  rw [hcK]
  rcases le_or_gt (N0 - 19 / 15 * η) 0 with hneg | hpos
  · have : cGeoPhi - 6 * η ≤ 0 := by
      rw [hc0]
      have : N0 / ((1 / 6) * (19 / 15)) - 6 * η = (N0 - 19 / 15 * η) / ((1 / 6) * (19 / 15)) := by
        field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg hneg (by norm_num)
    exact this.trans (div_nonneg hNk0 (by positivity))
  · calc cGeoPhi - 6 * η = (N0 - 19 / 15 * η) / ((1 / 6) * (19 / 15)) := by
          rw [hc0]; field_simp
      _ ≤ Nk / ((1 / 6) * (19 / 15)) := by gcongr
      _ ≤ Nk / (L * (19 / 15)) := by
          gcongr

end LB2

/-! ## Headline -/

/-- **SD (3.5) and (3.8)** (packet P-LS-LB2, probe statement): for every `z > 0`,
`c_ϕ^{2/3} (2π² z/3)^{1/3} J₂(z)/(4 log 2) ≤ κ₂`, where `c_ϕ = cGeoPhi` is the geometric factor (3.4) of the
atom `ϕ(t) = t(1 − t)` at `(R, B) = (4, 16)`. For the dyadic interpolant `ϕ_k` (mesh `2⁻ᵏ`) and the
amplitudes `{0, ±u_k, ±2u_k}` chosen so that `z_k = z`, Proposition 3.1 (here without `n ≤ b`,
`LB2.prop31_sym`) with the atom comparison (3.5) (`LB2.blockSeparated_atomFam`) and the Brownian scaling
`Γ_F = σ_k J₂(z)` (`LB2.gammaF_atomFam`) give `c_{ϕ_k}^{2/3} σ_k J₂(z)/(4 log 2) ≤ κ₂`; then
`c_{ϕ_k} ≥ c_ϕ − 6η_k` and `σ_k³ = 4π² L_k² z/E_k ≥ 24π² z (1/6 − η_k)²`, `η_k → 0`. -/
theorem P_LB2_atom_bound {z : ℝ} (hz : 0 < z) (hc : 0 < cGeoPhi) :
    cGeoPhi ^ (2 / 3 : ℝ) * (2 * Real.pi ^ 2 * z / 3) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2) ≤ kappa 2 := by
  have hJ : 0 ≤ J2 z := integral_nonneg fun x => le_max_left _ _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the bound at mesh `2⁻ᵏ`
  have hk_bound : ∀ k : ℕ, 1 ≤ k → 6 * LB2.etaK k < cGeoPhi →
      (cGeoPhi - 6 * LB2.etaK k) ^ (2 / 3 : ℝ) *
        (24 * Real.pi ^ 2 * z * (1 / 6 - LB2.etaK k) ^ 2) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2)
        ≤ kappa 2 := by
    intro k hk hηc
    set η := LB2.etaK k with hη
    have hη0 : 0 ≤ η := LB2.etaK_nonneg k
    have hη1 : η ≤ 1 / 16 := LB2.etaK_le k hk
    have hψ : LB2.phiK k ∈ Vg ℝ k := LB2.phiK_mem k
    have hψ0 : ∀ t, 0 ≤ LB2.phiK k t := LB2.phiK_nonneg k
    obtain ⟨hL1, hL2⟩ := LB2.integral_phiK k
    rw [← hη] at hL1
    set L := ∫ t in (0 : ℝ)..1, LB2.phiK k t with hL
    have hL0 : 0 < L := by linarith
    have hE : energy (LB2.phiK k) = (1 - ((2 : ℝ) ^ k)⁻¹ ^ 2) / 6 := LB2.energy_phiK k
    have h4η : ((2 : ℝ) ^ k)⁻¹ ^ 2 = 4 * η := by rw [hη, LB2.etaK]; ring
    rw [h4η] at hE
    set E := energy (LB2.phiK k) with hEdef
    have hE1 : E ≤ 1 / 6 := by rw [hE]; linarith
    have hE0 : 0 < E := by rw [hE]; linarith
    have hX : 0 < 4 * Real.pi ^ 2 * L ^ 2 * z / E := by positivity
    set σ := (4 * Real.pi ^ 2 * L ^ 2 * z / E) ^ (1 / 3 : ℝ) with hσdef
    have hσ : 0 < σ := Real.rpow_pos_of_pos hX _
    have hσ3 : σ ^ 3 = 4 * Real.pi ^ 2 * L ^ 2 * z / E := by
      rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
    set u := σ ^ 2 / (2 * Real.pi * L) with hudef
    have hu : 0 < u := by positivity
    have hσ2 : σ ^ 2 = 2 * Real.pi * u * L := by rw [hudef]; field_simp
    have hz' : u ^ 2 * E / σ = z := by
      calc u ^ 2 * E / σ = σ ^ 3 * E / (4 * Real.pi ^ 2 * L ^ 2) := by
            rw [hudef]; field_simp; ring
        _ = z := by rw [hσ3]; field_simp
    have hΓ := LB2.gammaF_atomFam hψ hψ0 hu.le hσ hσ2
    rw [← hEdef, hz'] at hΓ
    have hcK := LB2.cGeo_phiK_ge k hk
    rw [← hη] at hcK
    have hcpos : 0 < LB2.cGeo 4 4 (LB2.phiK k) := by linarith
    have hP := LB2.prop31_sym k 4 (by norm_num) (LB2.atomFam hψ u) (LB2.atomFam_nonempty hψ u)
      (LB2.atomFam_symm hψ u) hcpos (LB2.blockSeparated_atomFam hψ (by norm_num) hψ0 hu)
    rw [hΓ] at hP
    push_cast at hP
    refine le_trans ?_ hP
    have h1 : (cGeoPhi - 6 * η) ^ (2 / 3 : ℝ) ≤ (LB2.cGeo 4 4 (LB2.phiK k)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hcK (by norm_num)
    have hA : 0 ≤ 24 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2 := by positivity
    have h2 : (24 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2) ^ (1 / 3 : ℝ) ≤ σ := by
      refine Real.rpow_le_rpow hA ?_ (by norm_num)
      rw [le_div_iff₀ hE0]
      calc 24 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2 * E
          ≤ 24 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2 * (1 / 6) := mul_le_mul_of_nonneg_left hE1 hA
        _ = 4 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 * z * L ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL1 2) (by positivity)
        _ = 4 * Real.pi ^ 2 * L ^ 2 * z := by ring
    have h4 : 0 ≤ (24 * Real.pi ^ 2 * z * (1 / 6 - η) ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hA _
    rw [← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 h4 (Real.rpow_nonneg hcpos.le _)) hJ) (by positivity)
  -- the interpolation mesh tends to zero
  have hη := LB2.tendsto_etaK
  have hg : Tendsto (fun k : ℕ => (cGeoPhi - 6 * LB2.etaK k) ^ (2 / 3 : ℝ) *
        (24 * Real.pi ^ 2 * z * (1 / 6 - LB2.etaK k) ^ 2) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2))
      atTop (𝓝 ((cGeoPhi - 6 * 0) ^ (2 / 3 : ℝ) *
        (24 * Real.pi ^ 2 * z * (1 / 6 - 0) ^ 2) ^ (1 / 3 : ℝ) * J2 z / (4 * Real.log 2))) :=
    ((((tendsto_const_nhds.sub (hη.const_mul 6)).rpow_const (Or.inr (by norm_num))).mul
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub hη).pow 2)).rpow_const
        (Or.inr (by norm_num)))).mul tendsto_const_nhds).div_const _
  have e1 : cGeoPhi - 6 * 0 = cGeoPhi := by ring
  have e2 : 24 * Real.pi ^ 2 * z * (1 / 6 - 0) ^ 2 = 2 * Real.pi ^ 2 * z / 3 := by ring
  rw [e1, e2] at hg
  refine le_of_tendsto hg ?_
  filter_upwards [eventually_ge_atTop 1,
    hη.eventually (gt_mem_nhds (show (0 : ℝ) < cGeoPhi / 6 by positivity))] with k hk hηk
  exact hk_bound k hk (by linarith)

end LFPPSmallDisorder
