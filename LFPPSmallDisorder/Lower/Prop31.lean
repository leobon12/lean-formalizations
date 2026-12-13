import LFPPSmallDisorder.Lower.BlockPath
import HigherDimLFPP.Var.Blocks
import HigherDimLFPP.Frozen.MainTheorem

/-!
# SD Proposition 3.1, abstract form (packet P-LS-LB1)

Source: `source/lfpp-small-disorder-constant.pdf` l. 541–597 (Proposition 3.1 and its proof).
Plan `planning/PACKETS-LS.md`, packet LB1; the headline statement is copied verbatim from the probe
`planning/drafts/PLAN-LS/Probe.lean`.

* `P_LB1_prop31` (headline): for a finite family `F ⊆ V_n(ℝ^{d−1})` that is block separated with constant `c > 0`
  (SD (3.3), `BlockSeparated F b c`), `c^{2/3} Γ_F / (b log 2) ≤ κ_d`.

Proof (nodes of `SD:prop3.1`).
* `#comparison-process`: label arrays `σ` (one label of `F` per block `I = (j, k)` of level `j < p`), block paths
  `X_σ = blockPath b p u σ` with `u = c^{1/3}` (in `V_{b(p−1)+n}` by packet LA), and the comparison vectors
  `W_σ = (u² ℓ_I T₀(σ_I))_I`, `T₀` a Gram representation of `gCov` on `F`: independent copies on the blocks.
* `#sf-comparison`: `‖W_σ − W_τ‖² = Σ_I u⁴ ℓ_I² 2π‖σ_I − τ_I‖₁ ≤ 2π‖X_σ − X_τ‖₁` by (3.3) at amplitude `u`
  (`l1_blockPath_ge_smul`, `u⁴ = c u`), so Sudakov–Fernique with the drift `−E(X_σ)` gives
  `A_{b(p−1)+n} ≥ E max_σ (⟪W_σ, x⟫ − E(X_σ))` (`LB1.Ag_ge`).
* `#selector-energy`: `E(X_σ) = u² Σ_I ℓ_I E(σ_I)` for EVERY array (packet LA, `n ≤ b`); no selector, symmetry or
  independence argument is needed (SIMPLER than SD l. 583–590).
* `#blockwise-maximizer` / `#selector-evaluation`: the drifted comparison process is the separable sum
  `Σ_I u² ℓ_I (⟪T₀ σ_I, x_I⟫ − E(σ_I))`, so its maximum over arrays is the sum of the blockwise maxima
  (`LB1.iSup_sum_eq`) and its expectation is `u² (Σ_I ℓ_I) Γ_F = p u² Γ_F` (`LB1.vecEM_arr_eq`).
* `#comparison-to-bound`: `A_{bq+n}/((bq+n) log 2) ≥ (q+1) c^{2/3} Γ_F/((bq+n) log 2) → c^{2/3} Γ_F/(b log 2)` and the
  left side tends to `κ_d` (`HigherDimLFPP.theorem11`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg gCov energy A Ag kappa)
open LQGDimension (gaussianExpectedMax vecExpectedMax PSDOn)

namespace LB1

/-- Label arrays of depth `p`: one label in `α` per block `(j, k)`, `k < 2^{bj}`. -/
abbrev Arr (b p : ℕ) (α : Type) : Type := (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → α

/-- The blocks `(j, k)`, `j < p`, `k < 2^{bj}`. -/
abbrev Blk (b p : ℕ) : Type := (j : Fin p) × Fin (2 ^ (b * (j : ℕ)))

/-- SD Prop 3.1, blockwise maximizer: over a family of arrays realizing every choice of labels, the maximum of a
separable sum is the sum of the blockwise maxima. -/
lemma iSup_sum_eq {ι K α : Type*} [Finite ι] [Fintype K] [Finite α] [Nonempty α]
    (π : ι → K → α) (hπ : ∀ a : K → α, ∃ σ, π σ = a) (h : K → α → ℝ) :
    (⨆ σ : ι, ∑ I, h I (π σ I)) = ∑ I, ⨆ a : α, h I a := by
  have hmax : ∀ I, ∃ a : α, h I a = ⨆ a : α, h I a := fun I =>
    exists_eq_ciSup_of_finite (f := fun a : α => h I a)
  choose a ha using hmax
  obtain ⟨σ₀, hσ₀⟩ := hπ a
  have : Nonempty ι := ⟨σ₀⟩
  apply le_antisymm
  · exact ciSup_le fun σ => Finset.sum_le_sum fun I _ =>
      le_ciSup (f := fun a : α => h I a) (Finite.bddAbove_range _) (π σ I)
  · calc ∑ I, ⨆ a : α, h I a = ∑ I, h I (π σ₀ I) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [hσ₀, ha I]
      _ ≤ ⨆ σ : ι, ∑ I, h I (π σ I) :=
          le_ciSup (f := fun σ : ι => ∑ I, h I (π σ I)) (Finite.bddAbove_range _) σ₀

lemma inner_single_left' {K H : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (I : K) (y : H) (x : PiLp 2 (fun _ : K => H)) :
    ⟪(PiLp.single 2 I y : PiLp 2 (fun _ : K => H)), x⟫ = ⟪y, x I⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single I]
  · simp [PiLp.single_eq_same]
  · intro j _ hj; simp [hj]
  · simp

/-- SD Prop 3.1, selector evaluation: for independent copies on the blocks with weights `w_I ≥ 0`, the expected
maximum over arrays of the separable sum is `(Σ_I w_I) · E max_{a ∈ F} (⟪T a, x⟫ + β a)`. -/
theorem vecEM_arr_eq {ι K κ H : Type} [Fintype ι] [Fintype K] [DecidableEq K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H]
    [BorelSpace H] (F : Finset κ) (hF : F.Nonempty) (π : ι → K → F)
    (hπ : ∀ a : K → F, ∃ σ, π σ = a) (w : K → ℝ) (hw : ∀ I, 0 ≤ w I) (T : κ → H) (β : κ → ℝ) :
    vecExpectedMax (Finset.univ : Finset ι)
      (fun σ => (WithLp.toLp 2 (fun I => w I • T (π σ I)) : PiLp 2 (fun _ : K => H)))
      (fun σ => ∑ I, w I * β (π σ I)) = (∑ I, w I) * vecExpectedMax F T β := by
  classical
  have : Nonempty F := hF.to_subtype
  have hpt : ∀ x : PiLp 2 (fun _ : K => H),
      (⨆ σ : (Finset.univ : Finset ι),
        ⟪(WithLp.toLp 2 (fun I => w I • T (π σ I)) : PiLp 2 (fun _ : K => H)), x⟫ +
          ∑ I, w I * β (π σ I)) =
      ∑ I, w I * ⨆ a : F, ⟪(PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H)), x⟫ + β a := by
    intro x
    have e : ∀ σ : ι,
        ⟪(WithLp.toLp 2 (fun I => w I • T (π σ I)) : PiLp 2 (fun _ : K => H)), x⟫ +
          ∑ I, w I * β (π σ I) =
        ∑ I, w I * (⟪(PiLp.single 2 I (T (π σ I)) : PiLp 2 (fun _ : K => H)), x⟫ +
          β (π σ I)) := by
      intro σ
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [inner_single_left', PiLp.toLp_apply, real_inner_smul_left]
      ring
    simp_rw [e]
    refine Eq.trans (iSup_sum_eq (fun σ : (Finset.univ : Finset ι) => π σ) (fun a => ?_)
      (fun I a => w I * (⟪(PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H)), x⟫ + β a))) ?_
    · obtain ⟨σ, hσ⟩ := hπ a
      exact ⟨⟨σ, Finset.mem_univ σ⟩, hσ⟩
    · refine Finset.sum_congr rfl fun I _ => ?_
      exact (Real.mul_iSup_of_nonneg (hw I) _).symm
  have hint : ∀ I : K, Integrable (fun x : PiLp 2 (fun _ : K => H) =>
      ⨆ a : F, ⟪(PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H)), x⟫ + β a)
      (stdGaussian (PiLp 2 (fun _ : K => H))) := fun I =>
    LQGDimension.integrable_iSup_inner_add F
      (fun a => (PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H))) β
  have hI : ∀ I : K, ∫ x, (⨆ a : F, ⟪(PiLp.single 2 I (T a) :
      PiLp 2 (fun _ : K => H)), x⟫ + β a) ∂(stdGaussian (PiLp 2 (fun _ : K => H))) =
      vecExpectedMax F T β := fun I =>
    LQGDimension.vecExpectedMax_eq_of_gram_eq F
      (fun a => (PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H))) T β
      (fun a _ b _ => LQGDimension.Subadd.inner_single_single I _ _)
  calc vecExpectedMax (Finset.univ : Finset ι)
        (fun σ => (WithLp.toLp 2 (fun I => w I • T (π σ I)) : PiLp 2 (fun _ : K => H)))
        (fun σ => ∑ I, w I * β (π σ I))
      = ∫ x, (∑ I, w I * ⨆ a : F, ⟪(PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H)), x⟫ + β a)
          ∂(stdGaussian (PiLp 2 (fun _ : K => H))) := by
        unfold vecExpectedMax
        simp_rw [hpt]
    _ = ∑ I, w I * ∫ x, (⨆ a : F, ⟪(PiLp.single 2 I (T a) : PiLp 2 (fun _ : K => H)), x⟫ + β a)
          ∂(stdGaussian (PiLp 2 (fun _ : K => H))) := by
        rw [integral_finsetSum Finset.univ fun I _ => (hint I).const_mul (w I)]
        simp_rw [integral_const_mul]
    _ = ∑ I, w I * vecExpectedMax F T β := by simp_rw [hI]
    _ = (∑ I, w I) * vecExpectedMax F T β := by rw [Finset.sum_mul]

/-- `Σ_I ℓ_I = p`: the interval lengths sum to one at each level. -/
lemma sum_blk_len (b p : ℕ) : ∑ I : Blk b p, (2 : ℝ)⁻¹ ^ (b * (I.1 : ℕ)) = p := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  simp

/-- SD Prop 3.1 at depth `p` with amplitude `u = c^{1/3}`: `p u² Γ_F ≤ A_{b(p−1)+n}` (comparison process,
Sudakov–Fernique, energy, blockwise maximizer and selector evaluation). -/
theorem Ag_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n b p : ℕ) (hbn : n ≤ b) (F : Finset (Vg E n)) (hF : F.Nonempty) {c : ℝ} (hc : 0 < c)
    (hsep : BlockSeparated F b c) :
    (((p : ℝ) * (c ^ (1 / 3 : ℝ)) ^ 2 * gammaF F : ℝ) : EReal) ≤ Ag E (b * (p - 1) + n) := by
  classical
  set u : ℝ := c ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc _
  have hu3 : u ^ 3 = c := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  set N := b * (p - 1) + n with hN
  -- the block paths (SD (3.2))
  let X : Arr b p F → ℝ → E := fun σ => blockPath b p u fun j k => ((σ j k : Vg E n) : ℝ → E)
  have hX : ∀ σ, X σ ∈ Vg E N := by
    intro σ
    refine LA.blockPath_mem b p n N u _ (fun j k => (σ j k : Vg E n).2) fun j => ?_
    have : (j : ℕ) ≤ p - 1 := by have := j.2; omega
    have := Nat.mul_le_mul_left b this
    omega
  have hXE : ∀ σ, energy (X σ) = u ^ 2 * ∑ j : Fin p, ∑ k,
      (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * energy ((σ j k : Vg E n) : ℝ → E) :=
    fun σ => LA.energy_blockPath n b p hbn u _ (fun j k => (σ j k : Vg E n).2)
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
  -- the drift is separable (energy orthogonality, packet LA)
  have hdrift : ∀ σ ∈ (Finset.univ : Finset (Arr b p F)), -energy (X σ) =
      ∑ I : Blk b p, w I * -energy ((σ I.1 I.2 : Vg E n) : ℝ → E) := by
    intro σ _
    rw [hXE σ, Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w]
    ring
  have hprod := vecEM_arr_eq F hF (fun (σ : Arr b p F) (I : Blk b p) => σ I.1 I.2)
    (fun a => ⟨fun j k => a ⟨j, k⟩, rfl⟩) w hw0 (fun f : Vg E n => T0 (f : ℝ → E))
    (fun f => -energy (f : ℝ → E))
  have hw : ∑ I, w I = u ^ 2 * p := by
    simp only [w]
    rw [← Finset.mul_sum, sum_blk_len]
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
      _ = vecExpectedMax (Finset.univ : Finset (Arr b p F)) W (fun σ => -energy (X σ)) :=
          (HigherDimLFPP.Var.vecEM_congr_drift _ W hdrift).symm
      _ ≤ _ := hSF
  exact (EReal.coe_le_coe_iff.2 hreal).trans (HigherDimLFPP.Var.le_Ag _)

/-- `(q + 1)/(bq + n) → 1/b`. -/
lemma tendsto_ratio (b n : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun q : ℕ => ((q : ℝ) + 1) / ((b : ℝ) * q + n)) atTop (𝓝 (1 / (b : ℝ))) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : Tendsto (fun q : ℕ => (1 : ℝ) / q) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun q : ℕ => (1 + 1 / (q : ℝ)) / ((b : ℝ) + n * (1 / q))) atTop
      (𝓝 ((1 + 0) / ((b : ℝ) + n * 0))) :=
    (tendsto_const_nhds.add h1).div (tendsto_const_nhds.add (h1.const_mul _)) (by simpa using hb0)
  rw [show (1 + 0 : ℝ) / ((b : ℝ) + n * 0) = 1 / b by simp] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd : (b : ℝ) * q + n ≠ 0 := by positivity
  field_simp

end LB1

/-! ## Headline -/

set_option linter.unusedVariables false in
/-- **SD Proposition 3.1** (packet P-LS-LB1, probe statement): a finite family `F ⊆ V_n(ℝ^{d−1})` which is block
separated with constant `c > 0` (SD (3.3)) gives `c^{2/3} Γ_F / (b log 2) ≤ κ_d`. -/
theorem P_LB1_prop31 (d : ℕ) (hd : 2 ≤ d) (n b : ℕ) (hb : 1 ≤ b) (hbn : n ≤ b) (F : Finset (Vg (Rd (d - 1)) n))
    (h0 : ∃ f ∈ F, (f : ℝ → Rd (d - 1)) = 0)
    (hsym : ∀ f ∈ F, ∃ g ∈ F, (g : ℝ → Rd (d - 1)) = -(f : ℝ → Rd (d - 1))) (hF : 2 ≤ F.card)
    {c : ℝ} (hc : 0 < c) (hsep : BlockSeparated F b c) :
    c ^ (2 / 3 : ℝ) * gammaF F / (b * Real.log 2) ≤ kappa d := by
  obtain ⟨hfin, -, hlim, -, -⟩ := HigherDimLFPP.theorem11 d hd
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  have hc23 : (c ^ (1 / 3 : ℝ)) ^ 2 = c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the lower bound along `N = bq + n`
  have hA : ∀ q : ℕ, ((q : ℝ) + 1) * c ^ (2 / 3 : ℝ) * gammaF F ≤ (A (b * q + n) d).toReal := by
    intro q
    have h := LB1.Ag_ge n b (q + 1) hbn F hFne hc hsep
    rw [Nat.add_sub_cancel, hc23] at h
    have h' : ((((q + 1 : ℕ) : ℝ) * c ^ (2 / 3 : ℝ) * gammaF F : ℝ) : EReal) ≤ A (b * q + n) d := h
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

end LFPPSmallDisorder
