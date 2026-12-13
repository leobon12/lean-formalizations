import LFPPSmallDisorder.Lower.BlockPath
import HigherDimLFPP.Var.Blocks
import HigherDimLFPP.Var.Coord
import HigherDimLFPP.Frozen.MainTheorem

/-!
# SD Proposition 4.1: finite lower approximations of `κ_d` (packet P-LS-P4)

Source: `source/lfpp-small-disorder-constant.pdf` l. 773–795 (Proposition 4.1 and its proof).
Plan `planning/PACKETS-LS.md`, packet P4; the headline is copied verbatim from the probe
`planning/drafts/PLAN-LS/Probe.lean`.

* `P_P4_prop41` (headline, node `SD:prop4.1`): for `F ⊆ V_{n,d}` with `|F| ≥ 2`, `E(f) ≤ 1`, separation
  `a`, diameter `D`, `b ≥ n` and `θ = D 2⁻ᵇ/(a(1 − 2⁻ᵇ)) < 1`:
  `3 c^{2/3} (w_F/4)^{4/3}/(b log 2) ≤ κ_d` with `c = (1 − θ)/(1 + θ)`.
* `P4.gEM_blocks_lower` (node `SD:prop4.1#sf-lower`): at depth `q` and amplitude `v = s²`,
  `q (√c s w_F − s⁴) ≤ A_{b(q−1)+n}` for every block-separated `F` (SD (3.3)).  Sudakov–Fernique
  (`LQGDimension.sudakovFernique`) compares `G_d(X_σ)` with `√(cv) Σ_I ℓ_I G_I(f_I)` (independent copies of
  the `F`-family on the blocks; increments dominated by (3.3), `l1_blockPath_ge_smul`); the drift is
  `−E(X_σ) ≥ −q v²` by energy orthogonality (`LA.energy_blockPath`, uses `n ≤ b`); and the expected
  maximum over the product family is `(Σ_I √(cv) ℓ_I) w_F = q √(cv) w_F` (`P4.vecEM_pi_weighted`).
* The headline: `v = s²` with `s³ = √c w_F/4` gives `√(cv) w_F − v² = 3 c^{2/3} (w_F/4)^{4/3} = L`; with
  `N = bp + n ≤ b(p + 1)` (this is where `n ≤ b` is used a second time), `L/(b log 2) ≤ A_N/(N log 2)`,
  and `A_N/(N log 2) → κ_d` (`HigherDimLFPP.theorem11`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A kappa Vg Ag gCov energy)
open LQGDimension (gaussianExpectedMax vecExpectedMax PSDOn)

namespace P4

/-- Over a product family indexed by any finite type, the maximum of a separable sum is the sum
of the maxima (the host `HigherDimLFPP.Var.iSup_piFinset_sum` is stated for `Fin m`). -/
lemma iSup_piFinset_sum {K κ : Type*} [Fintype K] [DecidableEq K] (F : Finset κ)
    (hF : F.Nonempty) (h : K → κ → ℝ) :
    (⨆ σ : (Fintype.piFinset fun _ : K => F), ∑ j, h j ((σ : K → κ) j)) =
      ∑ j, ⨆ a : F, h j a := by
  classical
  have hne : Nonempty F := hF.to_subtype
  have hP : (Fintype.piFinset fun _ : K => F).Nonempty :=
    Fintype.piFinset_nonempty.2 fun _ => hF
  have hneP : Nonempty (Fintype.piFinset fun _ : K => F) := hP.to_subtype
  apply le_antisymm
  · refine ciSup_le fun σ => Finset.sum_le_sum fun j _ => ?_
    have hσ : (σ : K → κ) j ∈ F := Fintype.mem_piFinset.1 σ.2 j
    exact le_ciSup (f := fun a : F => h j a) (Finite.bddAbove_range _) ⟨_, hσ⟩
  · have hmax : ∀ j, ∃ a : F, h j a = ⨆ a : F, h j a := fun j =>
      exists_eq_ciSup_of_finite (f := fun a : F => h j a)
    choose a ha using hmax
    have hmem : (fun j => ((a j : F) : κ)) ∈ Fintype.piFinset fun _ : K => F :=
      Fintype.mem_piFinset.2 fun j => (a j).2
    calc ∑ j, ⨆ a : F, h j a = ∑ j, h j (a j) := Finset.sum_congr rfl fun j _ => (ha j).symm
      _ ≤ ⨆ σ : (Fintype.piFinset fun _ : K => F), ∑ j, h j ((σ : K → κ) j) :=
        le_ciSup (f := fun σ : (Fintype.piFinset fun _ : K => F) =>
          ∑ j, h j ((σ : K → κ) j)) (Finite.bddAbove_range _) ⟨_, hmem⟩

/-- **Weighted product equality.** For independent copies of one Gaussian family, weighted by
`w j ≥ 0`, over a product family: `E max_σ Σⱼ wⱼ ⟪T σⱼ, xⱼ⟫ = (Σⱼ wⱼ) E max_a ⟪T a, x⟫`. -/
theorem vecEM_pi_weighted {K κ H : Type} [Fintype K] [DecidableEq K] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (F : Finset κ) (hF : F.Nonempty) (T : κ → H) (w : K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    vecExpectedMax (Fintype.piFinset fun _ : K => F)
      (fun σ => (WithLp.toLp 2 (fun j => w j • T (σ j)) : PiLp 2 (fun _ : K => H)))
      (fun _ => 0) = (∑ j, w j) * vecExpectedMax F T (fun _ => 0) := by
  classical
  have key : ∀ x : PiLp 2 (fun _ : K => H),
      (⨆ σ : (Fintype.piFinset fun _ : K => F),
        ⟪(WithLp.toLp 2 (fun j => w j • T ((σ : K → κ) j)) : PiLp 2 (fun _ : K => H)), x⟫ +
          (fun _ => (0 : ℝ)) σ) =
      ∑ j, ⨆ a : F, ⟪(PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H)), x⟫ +
          (fun _ => (0 : ℝ)) a := by
    intro x
    have e : ∀ σ : K → κ,
        ⟪(WithLp.toLp 2 (fun j => w j • T (σ j)) : PiLp 2 (fun _ : K => H)), x⟫ + (0 : ℝ) =
        ∑ j, (⟪(PiLp.single 2 j (w j • T (σ j)) : PiLp 2 (fun _ : K => H)), x⟫ + (0 : ℝ)) := by
      intro σ
      rw [Finset.sum_add_distrib, LQGDimension.Subadd.toLp_eq_sum_single, sum_inner]
      simp
    simp only [e]
    exact iSup_piFinset_sum F hF
      (fun j a => ⟪(PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H)), x⟫ + 0)
  have hint : ∀ j : K, Integrable (fun x : PiLp 2 (fun _ : K => H) =>
      ⨆ a : F, ⟪(PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H)), x⟫ +
        (fun _ => (0 : ℝ)) a) (stdGaussian (PiLp 2 (fun _ : K => H))) := fun j =>
    LQGDimension.integrable_iSup_inner_add F
      (fun a => (PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H))) (fun _ => 0)
  have hj : ∀ j : K, ∫ x, (⨆ a : F, ⟪(PiLp.single 2 j (w j • T a) :
      PiLp 2 (fun _ : K => H)), x⟫ + (fun _ => (0 : ℝ)) a)
        ∂(stdGaussian (PiLp 2 (fun _ : K => H))) = w j * vecExpectedMax F T (fun _ => 0) := by
    intro j
    have h1 := LQGDimension.vecExpectedMax_eq_of_gram_eq F
      (fun a => (PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H))) (fun a => w j • T a)
      (fun _ => 0) (fun a _ b _ => LQGDimension.Subadd.inner_single_single j _ _)
    have h2 := LQGDimension.Subadd.vecEM_smul F T (fun _ => (0 : ℝ)) (hw j)
    simp only [mul_zero] at h2
    rw [← h2, ← h1]
    rfl
  unfold vecExpectedMax
  calc ∫ x, (⨆ σ : (Fintype.piFinset fun _ : K => F),
        ⟪(WithLp.toLp 2 (fun j => w j • T ((σ : K → κ) j)) : PiLp 2 (fun _ : K => H)), x⟫ +
          (fun _ => (0 : ℝ)) σ) ∂(stdGaussian (PiLp 2 (fun _ : K => H)))
      = ∫ x, ∑ j, (⨆ a : F, ⟪(PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H)), x⟫ +
          (fun _ => (0 : ℝ)) a) ∂(stdGaussian (PiLp 2 (fun _ : K => H))) := by
        congr 1
        funext x
        exact key x
    _ = ∑ j, ∫ x, (⨆ a : F, ⟪(PiLp.single 2 j (w j • T a) : PiLp 2 (fun _ : K => H)), x⟫ +
          (fun _ => (0 : ℝ)) a) ∂(stdGaussian (PiLp 2 (fun _ : K => H))) :=
        integral_finsetSum Finset.univ fun j _ => hint j
    _ = ∑ j, w j * vecExpectedMax F T (fun _ => 0) := Finset.sum_congr rfl fun j _ => hj j
    _ = (∑ j, w j) * ∫ x, (⨆ i : F, ⟪T i, x⟫ + (fun _ => (0 : ℝ)) i) ∂(stdGaussian H) := by
        rw [← Finset.sum_mul]
        rfl

/-- Changing the drift by at most `γ` changes the expected maximum by at most `γ`. -/
lemma vecEM_le_of_drift_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (G : Finset ι) (hG : G.Nonempty)
    (v : ι → H) (c c' : ι → ℝ) {γ : ℝ} (h : ∀ q ∈ G, c q ≤ c' q + γ) :
    vecExpectedMax G v c ≤ vecExpectedMax G v c' + γ := by
  have : Nonempty G := hG.to_subtype
  have hpt : ∀ x : H, (⨆ q : G, ⟪v q, x⟫ + c q) ≤ (⨆ q : G, ⟪v q, x⟫ + c' q) + γ := by
    intro x
    refine ciSup_le fun q => ?_
    have h1 : ⟪v q, x⟫ + c' q ≤ ⨆ q : G, ⟪v q, x⟫ + c' q :=
      le_ciSup (f := fun q : G => ⟪v q, x⟫ + c' q) (Set.finite_range _).bddAbove q
    linarith [h q q.2]
  unfold vecExpectedMax
  calc ∫ x, (⨆ q : G, ⟪v q, x⟫ + c q) ∂(stdGaussian H)
      ≤ ∫ x, ((⨆ q : G, ⟪v q, x⟫ + c' q) + γ) ∂(stdGaussian H) :=
        integral_mono (LQGDimension.integrable_iSup_inner_add G v c)
          ((LQGDimension.integrable_iSup_inner_add G v c').add (integrable_const γ)) hpt
    _ = _ := by
        rw [integral_add (LQGDimension.integrable_iSup_inner_add G v c') (integrable_const γ),
          integral_const]
        simp

/-- A centred expected maximum over a nonempty family is nonnegative. -/
lemma vecEM_zero_nonneg {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (F : Finset ι) (hF : F.Nonempty)
    (T : ι → H) : 0 ≤ vecExpectedMax F T (fun _ => 0) := by
  obtain ⟨i₀, hi₀⟩ := hF
  have : Nonempty F := ⟨⟨i₀, hi₀⟩⟩
  have hlin : Integrable (fun x : H => ⟪T i₀, x⟫) (stdGaussian H) :=
    IsGaussian.integrable_id.const_inner (T i₀)
  have h0 : ∫ x, ⟪T i₀, x⟫ ∂(stdGaussian H) = 0 := by
    have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian H)) (T i₀)
    simp only [id] at h
    rw [h, integral_id_stdGaussian, inner_zero_right]
  unfold vecExpectedMax
  calc (0 : ℝ) = ∫ x, ⟪T i₀, x⟫ ∂(stdGaussian H) := h0.symm
    _ ≤ _ := by
      refine integral_mono hlin (LQGDimension.integrable_iSup_inner_add F T (fun _ => (0 : ℝ))) fun x => ?_
      refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i₀, hi₀⟩ ?_
      simp

/-- **SD Prop 4.1 at one depth `q`** (`SD:prop4.1#sf-lower`): for a block-separated family with
energies at most one and any `s ≥ 0`, the block paths of depth `q` at amplitude `v = s²` give
`q (√c s w_F − s⁴) ≤ A_{b(q−1)+n}`.  Sudakov–Fernique against independent copies of the
`F`-family on the blocks (increments dominated by (3.3)), the energy bound `E(X_σ) ≤ q s⁴`
(energy orthogonality, `n ≤ b`), and the weighted product equality. -/
theorem gEM_blocks_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (b q : ℕ) (hbn : n ≤ b) (F : Finset (Vg E n))
    (hFne : F.Nonempty) (hE : ∀ f ∈ F, energy (f : ℝ → E) ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hsep : BlockSeparated F b c) {s : ℝ} (hs : 0 ≤ s) :
    (((q : ℝ) * (Real.sqrt c * s * wF F - s ^ 4) : ℝ) : EReal) ≤ Ag E (b * (q - 1) + n) := by
  classical
  set N := b * (q - 1) + n with hN
  let K := (j : Fin q) × Fin (2 ^ (b * (j : ℕ)))
  let ℓ : K → ℝ := fun I => (2 : ℝ)⁻¹ ^ (b * (I.1 : ℕ))
  let arr : (K → Vg E n) → (j : Fin q) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E) :=
    fun σ j k => (σ ⟨j, k⟩ : ℝ → E)
  have harr : ∀ σ : K → Vg E n, ∀ j k, arr σ j k ∈ Vg E n := fun σ j k => (σ ⟨j, k⟩).2
  have hmemN : ∀ σ : K → Vg E n, blockPath b q (s ^ 2) (arr σ) ∈ Vg E N := fun σ =>
    LA.blockPath_mem b q n N (s ^ 2) (arr σ) (harr σ) fun j => by
      have h1 : (j : ℕ) ≤ q - 1 := by have := j.2; omega
      have := Nat.mul_le_mul_left b h1
      omega
  let enc : (K → Vg E n) → Vg E N := fun σ => ⟨blockPath b q (s ^ 2) (arr σ), hmemN σ⟩
  set P : Finset (K → Vg E n) := Fintype.piFinset fun _ : K => F with hPdef
  have hσmem : ∀ σ ∈ P, ∀ I, σ I ∈ F := fun σ hσ I => Fintype.mem_piFinset.1 hσ I
  have hPne : P.Nonempty := Fintype.piFinset_nonempty.2 fun _ => hFne
  have hle := HigherDimLFPP.Var.le_Ag (P.image enc)
  rw [HigherDimLFPP.Var.gEM_image P enc _ _ (HigherDimLFPP.Var.gCov_psdOn_Vg N _)] at hle
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hle
  -- Gram representations
  obtain ⟨V, hV⟩ := LQGDimension.exists_gram_of_psdOn P
    (fun σ τ => gCov ((enc σ : Vg E N) : ℝ → E) (enc τ))
    (HigherDimLFPP.Var.gCov_psdOn P (fun σ => ((enc σ : Vg E N) : ℝ → E))
      (fun σ _ => HigherDimLFPP.Var.Vg_intervalIntegrable (enc σ).2 0 1))
  obtain ⟨T, hT⟩ := LQGDimension.exists_gram_of_psdOn F (fun f g => gCov (f : ℝ → E) g)
    (HigherDimLFPP.Var.gCov_psdOn_Vg n F)
  have hw : wF F = vecExpectedMax F T (fun _ => 0) := by
    unfold wF
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    exact LQGDimension.gaussianExpectedMax_congr F _ (fun f hf g hg => (hT f hf g hg).symm)
  have hPV : gaussianExpectedMax P (fun σ τ => gCov ((enc σ : Vg E N) : ℝ → E) (enc τ))
      (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) =
      vecExpectedMax P V (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    exact LQGDimension.gaussianExpectedMax_congr P _ (fun σ hσ τ hτ => (hV σ hσ τ hτ).symm)
  -- the comparison family: independent copies on the blocks, weighted by `√c s ℓ_I`
  let W : (K → Vg E n) → PiLp 2 (fun _ : K => EuclideanSpace ℝ F) :=
    fun σ => WithLp.toLp 2 (fun I => (Real.sqrt c * s * ℓ I) • T (σ I))
  have hSF : vecExpectedMax P W (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) ≤
      vecExpectedMax P V (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) := by
    refine LQGDimension.sudakovFernique _ _ _ P W V _ fun σ hσ τ hτ => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hW : ‖W σ - W τ‖ ^ 2 = ∑ I : K, (Real.sqrt c * s * ℓ I) ^ 2 *
        (2 * Real.pi * l1 (σ I : ℝ → E) (τ I)) := by
      simp only [l1]
      rw [← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        HigherDimLFPP.Var.gram_dist_sq T (fun f : Vg E n => (f : ℝ → E))
          (HigherDimLFPP.Var.Vg_continuous (σ I).2) (HigherDimLFPP.Var.Vg_continuous (τ I).2)
          (hT _ (hσmem σ hσ I) _ (hσmem σ hσ I)) (hT _ (hσmem τ hτ I) _ (hσmem τ hτ I))
          (hT _ (hσmem σ hσ I) _ (hσmem τ hτ I))]
    have hVd : ‖V σ - V τ‖ ^ 2 = 2 * Real.pi * l1 ((enc σ : Vg E N) : ℝ → E) (enc τ) :=
      HigherDimLFPP.Var.gram_dist_sq V (fun σ => ((enc σ : Vg E N) : ℝ → E))
        (HigherDimLFPP.Var.Vg_continuous (enc σ).2) (HigherDimLFPP.Var.Vg_continuous (enc τ).2)
        (hV σ hσ σ hσ) (hV τ hτ τ hτ) (hV σ hσ τ hτ)
    rw [hW, hVd]
    -- the block comparison (3.3) at amplitude `s²`
    let σ' : (j : Fin q) → Fin (2 ^ (b * (j : ℕ))) → F := fun j k => ⟨σ ⟨j, k⟩, hσmem σ hσ _⟩
    let τ' : (j : Fin q) → Fin (2 ^ (b * (j : ℕ))) → F := fun j k => ⟨τ ⟨j, k⟩, hσmem τ hτ _⟩
    have h33 : c * |s ^ 2| * ∑ j : Fin q, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 *
          l1 (σ' j k : ℝ → E) (τ' j k) ≤
        l1 ((enc σ : Vg E N) : ℝ → E) (enc τ) := l1_blockPath_ge_smul hsep q (s ^ 2) σ' τ'
    have hsum : ∑ I : K, (Real.sqrt c * s * ℓ I) ^ 2 * (2 * Real.pi * l1 (σ I : ℝ → E) (τ I)) =
        2 * Real.pi * (c * |s ^ 2| * ∑ j : Fin q, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 *
          l1 (σ' j k : ℝ → E) (τ' j k)) := by
      rw [Fintype.sum_sigma, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hc, abs_of_nonneg (sq_nonneg s)]
      ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left h33 (by positivity)
  -- the level weights sum to one at each level
  have hsumℓ : ∑ j : Fin q, ∑ _k : Fin (2 ^ (b * (j : ℕ))), (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) = q := by
    have h1 : ∀ j : Fin q, ∑ _k : Fin (2 ^ (b * (j : ℕ))), (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) = 1 := by
      intro j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (two_ne_zero), one_pow]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- the energy of a block path is at most `q s⁴` (energy orthogonality, `n ≤ b`)
  have hEN : ∀ σ ∈ P, energy ((enc σ : Vg E N) : ℝ → E) ≤ q * s ^ 4 := by
    intro σ hσ
    calc energy ((enc σ : Vg E N) : ℝ → E)
        = (s ^ 2) ^ 2 * ∑ j : Fin q, ∑ k, (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * energy (arr σ j k) :=
          LA.energy_blockPath n b q hbn (s ^ 2) (arr σ) (harr σ)
      _ ≤ (s ^ 2) ^ 2 * ∑ j : Fin q, ∑ _k : Fin (2 ^ (b * (j : ℕ))),
            (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_) (by positivity)
          have h1 := hE _ (hσmem σ hσ ⟨j, k⟩)
          have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) := by positivity
          calc (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * energy (arr σ j k)
              ≤ (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * 1 := mul_le_mul_of_nonneg_left h1 hpos
            _ = _ := mul_one _
      _ = q * s ^ 4 := by rw [hsumℓ]; ring
  have hdrift := vecEM_le_of_drift_le P hPne W (fun _ => 0)
    (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) (γ := q * s ^ 4)
    (fun σ hσ => by linarith [hEN σ hσ])
  have hprod : vecExpectedMax P W (fun _ => 0) =
      (∑ I : K, Real.sqrt c * s * ℓ I) * vecExpectedMax F T (fun _ => 0) :=
    vecEM_pi_weighted F hFne T (fun I : K => Real.sqrt c * s * ℓ I) (fun I => by positivity)
  have hsumW : ∑ I : K, Real.sqrt c * s * ℓ I = Real.sqrt c * s * q := by
    rw [← Finset.mul_sum, Fintype.sum_sigma]
    exact congrArg _ hsumℓ
  calc (q : ℝ) * (Real.sqrt c * s * wF F - s ^ 4)
      = vecExpectedMax P W (fun _ => 0) - q * s ^ 4 := by rw [hprod, hsumW, hw]; ring
    _ ≤ vecExpectedMax P W (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) := by linarith
    _ ≤ vecExpectedMax P V (fun σ => -energy ((enc σ : Vg E N) : ℝ → E)) := hSF
    _ = _ := hPV.symm

end P4

/-- **SD Proposition 4.1** (`SD:prop4.1`; statement verbatim from the probe).  For a finite family
`F ⊆ V_{n,d}` of at least two paths with `E(f) ≤ 1`, separation `a`, diameter `D`, and `b ≥ n`
with `θ = D 2⁻ᵇ/(a(1 − 2⁻ᵇ)) < 1`: `3 c^{2/3} (w_F/4)^{4/3}/(b log 2) ≤ κ_d`, `c = (1 − θ)/(1 + θ)`. -/
theorem P_P4_prop41 (d : ℕ) (hd : 2 ≤ d) (n b : ℕ) (hbn : n ≤ b) (hb : 1 ≤ b)
    (F : Finset (Vg (Rd (d - 1)) n)) (hF : 2 ≤ F.card) (hE : ∀ f ∈ F, energy (f : ℝ → Rd (d - 1)) ≤ 1)
    (a D : ℝ) (ha : 0 < a)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → a ≤ l1 (f : ℝ → Rd (d - 1)) g)
    (hdiam : ∀ f ∈ F, ∀ g ∈ F, l1 (f : ℝ → Rd (d - 1)) g ≤ D)
    (hθ : D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b)) < 1) :
    3 * ((1 - D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b))) / (1 + D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b))))
        ^ (2 / 3 : ℝ) * (wF F / 4) ^ (4 / 3 : ℝ) / (b * Real.log 2) ≤ kappa d := by
  have hsepB := l1_blockPath_ge F b hb a D ha hsep hdiam
  set θ := D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b)) with hθdef
  set c := (1 - θ) / (1 + θ) with hcdef
  have hr0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ b < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.1 hF
  have hDa : a ≤ D := (hsep f hf g hg hfg).trans (hdiam f hf g hg)
  have hθ0 : 0 ≤ θ :=
    div_nonneg (mul_nonneg (by linarith) hr0.le) (mul_nonneg ha.le (by linarith))
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hFne : F.Nonempty := ⟨f, hf⟩
  -- `w_F ≥ 0`
  have hw0 : 0 ≤ wF F := by
    obtain ⟨T, hT⟩ := LQGDimension.exists_gram_of_psdOn F
      (fun f g => gCov (f : ℝ → Rd (d - 1)) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n F)
    have hw : wF F = vecExpectedMax F T (fun _ => 0) := by
      unfold wF
      rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
      exact LQGDimension.gaussianExpectedMax_congr F _ (fun f hf g hg => (hT f hf g hg).symm)
    rw [hw]
    exact P4.vecEM_zero_nonneg F hFne T
  set w := wF F with hwdef
  -- the optimal amplitude `v = s²`, `s³ = √c w/4`
  set x := Real.sqrt c * w / 4 with hxdef
  have hx0 : 0 ≤ x := by positivity
  set s := x ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hx0 _
  have hs3 : s ^ 3 = x := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hs4 : s ^ 4 = c ^ (2 / 3 : ℝ) * (w / 4) ^ (4 / 3 : ℝ) := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0, hxdef, mul_div_assoc,
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hc0.le]
    norm_num
  have hval : Real.sqrt c * s * w - s ^ 4 = 3 * c ^ (2 / 3 : ℝ) * (w / 4) ^ (4 / 3 : ℝ) := by
    have e : Real.sqrt c * w = 4 * s ^ 3 := by rw [hs3, hxdef]; ring
    calc Real.sqrt c * s * w - s ^ 4 = s * (Real.sqrt c * w) - s ^ 4 := by ring
      _ = 3 * s ^ 4 := by rw [e]; ring
      _ = _ := by rw [hs4]; ring
  set L := 3 * c ^ (2 / 3 : ℝ) * (w / 4) ^ (4 / 3 : ℝ) with hLdef
  have hL0 : 0 ≤ L :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hc0.le _))
      (Real.rpow_nonneg (by linarith) _)
  -- `(p + 1) L ≤ A_{bp+n}` at every depth `p + 1`
  obtain ⟨h1, -, h3, -, -⟩ := HigherDimLFPP.theorem11 d hd
  have hlev : ∀ p : ℕ, ((p : ℝ) + 1) * L ≤ (A (b * p + n) d).toReal := by
    intro p
    have h := P4.gEM_blocks_lower (E := Rd (d - 1)) b (p + 1) hbn F hFne hE hc0.le hsepB hs0
    rw [hval, Nat.add_sub_cancel] at h
    have e : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
    rw [e] at h
    change (((p + 1) * L : ℝ) : EReal) ≤ A (b * p + n) d at h
    have hfin := h1 (b * p + n)
    rw [← EReal.coe_toReal hfin.2 hfin.1] at h
    exact EReal.coe_le_coe_iff.1 h
  -- pass to the limit along `N = bp + n`
  have hNt : Tendsto (fun p : ℕ => b * p + n) atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ b * p + n by nlinarith) tendsto_id
  have hlim := h3.comp hNt
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  simp only [Function.comp]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) < ((b * p + n : ℕ) : ℝ) := by
    have : 1 ≤ b * p + n := by nlinarith
    exact_mod_cast this
  have hNle : ((b * p + n : ℕ) : ℝ) ≤ b * ((p : ℝ) + 1) := by
    have : b * p + n ≤ b * (p + 1) := by nlinarith
    exact_mod_cast this
  calc L / (b * Real.log 2)
      ≤ ((p : ℝ) + 1) * L / (((b * p + n : ℕ) : ℝ) * Real.log 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc L * (((b * p + n : ℕ) : ℝ) * Real.log 2)
            = (L * ((b * p + n : ℕ) : ℝ)) * Real.log 2 := by ring
          _ ≤ (L * (b * ((p : ℝ) + 1))) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNle hL0) hlog.le
          _ = ((p : ℝ) + 1) * L * (b * Real.log 2) := by ring
    _ ≤ (A (b * p + n) d).toReal / (((b * p + n : ℕ) : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right (hlev p) (by positivity)

end LFPPSmallDisorder
