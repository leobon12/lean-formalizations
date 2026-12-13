import LFPPSmallDisorder.Entropy.Modulus
import HigherDimLFPP.Var.Lemma22

/-!
# S1b — Route S1: reduction of `A_n` to a net in the energy ball

Packet P-LS-S1b of `planning/PACKETS-LS.md`; nodes `L2:S1-NET`, `L2:S1-NET#energy-restriction`,
`L2:S1-NET#net`, `L2:S1-NET#rescale-5.24` (LS-L2 §6 Steps 3–4; blueprint `blueprint/LS-L2.md` §6).

Headline `P_S1b_net`: for `d ≥ 2` there are `B, C` such that for every `n ≥ 1` one finite family
`N ⊆ V_n(ℝ^{d−1})` in the energy ball `{E ≤ B n}`, with `log |N| ≤ C 2ⁿ n`, satisfies
`A_{n,d} ≤ 𝕄_N(gCov, −E) + C √n`.

* `S1b.exists_ball_net` (`#net`): a maximal `η`-separated family of the ball `{E ≤ R}` in the energy
  norm (`Nat.findGreatest` over separated families, bounded by E1 `P_E1_packing` through the
  isometry `Modulus.slopeVec`) is an `η`-net of the whole ball, of size `≤ (1 + 2R^{1/2}/η)^{2ⁿ m}`.
* `S1b.shell_tail` (`#energy-restriction`): the shell argument of [1] Lemma 2.2 (host
  `HigherDimLFPP.Var.gEM_le_shell`) at `γ = 1/2`, keeping the gain `(7/16) k` on the shell
  `k ≤ E < k + 1`: the part of the family with `E > R` contributes at most `log 2 + 16 c_shell/7`
  once `6 e_n + 1/8 ≤ (7/16)(R − 1)`.
* `S1b.pair_vecEM_le` (`#rescale-5.24`): E2 (`Modulus.modulus_le`, SD (5.24) with `C = 100`) on the
  ball of energy `c²`, by `f ↦ c⁻¹ f` and `gCov(c⁻¹f, c⁻¹g) = c⁻¹ gCov(f, g)`.
* `S1b.gEM_le_net` (`L2:S1-NET`, one family): on one Gram realization of `F ∪ N`, pointwise
  `max_F (G − E) ≤ max_N (G − E) + max_{(f, πf)} (G f − G πf) + (2cη + η²) + P`.
* `P_S1b_net`: `B = 16 max(C_L, 0) + 17` (`e_{n,d} ≤ C_L n`, host `HigherDimLFPP.lemma22a`), `R = Bn`,
  `c = R^{1/2}`, `η = 2⁻ⁿ`, `a = η/c`, `N = {0} ∪` the net; error `≤ C √n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A Vg gCov energy)
open LQGDimension (gaussianExpectedMax vecExpectedMax)

namespace S1b

open Modulus (slopeVec slopeVec_sub norm_slopeVec_sq)

/-- **Global energy-norm net** (`L2:S1-NET#net`) of the energy ball `{E ≤ R}` of `V_n(ℝ^m)`: a
maximal `η`-separated family (separation in the energy norm), of size `≤ (1 + 2√R/η)^{2ⁿ m}` by
E1 (`P_E1_packing`), which is then an `η`-net of the whole ball. -/
theorem exists_ball_net (m n : ℕ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ N : Finset (Vg (Rd m) n), (∀ p ∈ N, energy (p : ℝ → Rd m) ≤ R) ∧
      (N.card : ℝ) ≤ (1 + 2 * Real.sqrt R / η) ^ (2 ^ n * m) ∧
      ∀ f : Vg (Rd m) n, energy (f : ℝ → Rd m) ≤ R →
        ∃ p ∈ N, energy ((f : ℝ → Rd m) - (p : ℝ → Rd m)) ≤ η ^ 2 := by
  classical
  set Φ : Vg (Rd m) n → EuclideanSpace ℝ (Fin (2 ^ n * m)) := fun f => slopeVec m n f with hΦ
  set Sep : Finset (Vg (Rd m) n) → Prop := fun T =>
    (∀ f ∈ T, energy (f : ℝ → Rd m) ≤ R) ∧ ∀ f ∈ T, ∀ g ∈ T, f ≠ g → η ≤ ‖Φ f - Φ g‖ with hSep
  set K : ℝ := (1 + 2 * Real.sqrt R / η) ^ (2 ^ n * m) with hK
  have hsqR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hnormsub : ∀ f g : Vg (Rd m) n,
      ‖Φ f - Φ g‖ ^ 2 = energy ((f : ℝ → Rd m) - (g : ℝ → Rd m)) := by
    intro f g
    rw [hΦ]
    simp only
    rw [← slopeVec_sub, norm_slopeVec_sq (HigherDimLFPP.Var.sub_mem_Vg f.2 g.2)]
  -- every separated family has at most `K` points
  have hbound : ∀ T, Sep T → (T.card : ℝ) ≤ K := by
    rintro T ⟨hTb, hTs⟩
    set c : ℝ := (Real.sqrt R)⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 hsqR
    have hinj2 : Set.InjOn (fun f => c • Φ f) T := by
      intro x hx y hy hxy
      by_contra hxy'
      have h1 := hTs x hx y hy hxy'
      have h2 : Φ x = Φ y := smul_right_injective _ hc0.ne' hxy
      rw [h2, sub_self, norm_zero] at h1
      linarith
    rw [← Finset.card_image_of_injOn hinj2]
    have hK' : K = (1 + 2 / (η * c)) ^ (2 ^ n * m) := by
      rw [hK, hc]
      congr 2
      field_simp
    rw [hK']
    refine P_E1_packing (2 ^ n * m) (by positivity) _ ?_ ?_
    · intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      have h1 : ‖Φ f‖ ^ 2 = energy (f : ℝ → Rd m) := norm_slopeVec_sq f.2
      have h2 := hTb f hf
      have h3 : ‖Φ f‖ ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq (norm_nonneg (Φ f)), h1]
        exact Real.sqrt_le_sqrt h2
      rw [norm_smul, Real.norm_of_nonneg hc0.le, hc, inv_mul_le_iff₀ hsqR]
      linarith
    · intro x hx y hy hxy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
      have hfg : f ≠ g := fun h => hxy (by rw [h])
      have h1 := hTs f hf g hg hfg
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, mul_comm η c]
      exact mul_le_mul_of_nonneg_left h1 hc0.le
  set Kn : ℕ := ⌊K⌋₊ with hKn
  set P : ℕ → Prop := fun k => ∃ T, Sep T ∧ T.card = k with hP
  have hP0 : P 0 := ⟨∅, ⟨fun f hf => absurd hf (Finset.notMem_empty f),
    fun f hf => absurd hf (Finset.notMem_empty f)⟩, rfl⟩
  have hcardle : ∀ T, Sep T → T.card ≤ Kn := fun T hT => Nat.le_floor (hbound T hT)
  obtain ⟨T, hTsep, hTcard⟩ : P (Nat.findGreatest P Kn) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨T, hTsep.1, hbound T hTsep, ?_⟩
  intro f hf
  by_contra hcon
  push Not at hcon
  have hfar : ∀ p ∈ T, η ≤ ‖Φ f - Φ p‖ := by
    intro p hp
    have h1 := hcon p hp
    rw [← hnormsub] at h1
    by_contra h2
    push Not at h2
    have h3 : ‖Φ f - Φ p‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    linarith
  have hfT : f ∉ T := fun h => by
    have := hfar f h
    rw [sub_self, norm_zero] at this
    linarith
  have hsep' : Sep (insert f T) := by
    refine ⟨fun g hg => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.1 hg with h | h
      · rw [h]; exact hf
      · exact hTsep.1 g h
    · rcases Finset.mem_insert.1 hx with hxf | hxT <;>
        rcases Finset.mem_insert.1 hy with hyf | hyT
      · exact absurd (hxf.trans hyf.symm) hxy
      · rw [hxf]; exact hfar y hyT
      · rw [hyf, norm_sub_rev]; exact hfar x hxT
      · exact hTsep.2 x hxT y hyT hxy
  have hle := hcardle _ hsep'
  rw [Finset.card_insert_of_notMem hfT] at hle
  have hP1 : P (T.card + 1) := ⟨insert f T, hsep', Finset.card_insert_of_notMem hfT⟩
  have := Nat.le_findGreatest hle hP1
  omega

/-! ## Energy restriction (`L2:S1-NET#energy-restriction`) -/

section Shell

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- **The high-energy part** (LS-L2 §6 Step 3; the shell argument of [1] Lemma 2.2, host
`HigherDimLFPP.Var.gEM_le_shell`, rerun at `γ = 1/2` with the gain `(7/16) k` kept on the shell
`k ≤ E < k + 1`).  For a finite family `F` of `V_n(E)` in the region `E ≥ T`, realized by Gram
vectors `v`, there is an integrable `P ≥ 0` dominating `⟪v f, x⟫ − E(f)` on `F` with
`E P ≤ log 2 + 16 c / 7` (`c = cShell`), provided `6 q⁴ + 1/8 ≤ (7/16)(T − 1)`, where `w = 4 q³`
bounds the energy-ball maxima. -/
theorem shell_tail {n : ℕ} (F : Finset (Vg E n)) (v : Vg E n → H)
    (hv : ∀ f ∈ F, ∀ g ∈ F, ⟪v f, v g⟫ = gCov (f : ℝ → E) g)
    {q T : ℝ} (hq : 0 ≤ q)
    (hW : ∀ G : Finset (Vg E n), ∀ s : ℝ, 0 < s → (∀ f ∈ G, energy (f : ℝ → E) ≤ s ^ 4) →
      gaussianExpectedMax G (fun f g => gCov (f : ℝ → E) g) 0 ≤ s * (4 * q ^ 3))
    (hT : 6 * q ^ 4 + 1 / 8 ≤ 7 / 16 * (T - 1))
    (hF : ∀ f ∈ F, T ≤ energy (f : ℝ → E)) :
    ∃ P : H → ℝ, Integrable P (stdGaussian H) ∧ (∀ x, 0 ≤ P x) ∧
      (∀ x, ∀ f ∈ F, ⟪v f, x⟫ - energy (f : ℝ → E) ≤ P x) ∧
      ∫ x, P x ∂(stdGaussian H) ≤ Real.log 2 + 16 * HigherDimLFPP.Var.cShell / 7 := by
  classical
  have hc := HigherDimLFPP.Var.cShell_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨fun _ => 0, integrable_const _, fun _ => le_rfl, ?_, ?_⟩
    · intro x f hf
      rw [hFe] at hf
      exact absurd hf (Finset.notMem_empty f)
    · simp only [integral_zero]
      positivity
  set τ : ℝ := 7 / 16 with hτ
  set sh : Vg E n → ℕ := fun f => ⌊energy (f : ℝ → E)⌋₊ with hsh
  set K : Finset ℕ := F.image sh with hK
  have hKne : K.Nonempty := hFne.image sh
  set Fk : ℕ → Finset (Vg E n) := fun k => F.filter (fun f => sh f = k) with hFk
  have hFkF : ∀ k, Fk k ⊆ F := fun k => Finset.filter_subset _ _
  have hEk : ∀ k, ∀ f ∈ Fk k, energy (f : ℝ → E) ≤ (k : ℝ) + 1 := by
    intro k f hf
    have h1 : sh f = k := (Finset.mem_filter.1 hf).2
    have h2 := Nat.lt_floor_add_one (energy (f : ℝ → E))
    have h3 : ⌊energy (f : ℝ → E)⌋₊ = k := h1
    rw [h3] at h2
    exact h2.le
  set mk : ℕ → ℝ := fun k => vecExpectedMax (Fk k) v (fun _ => 0) with hmk
  set Y : ℕ → H → ℝ := fun k x => (⨆ f : Fk k, ⟪v f, x⟫) - mk k - τ * k with hY
  -- the mean of the shell maximum (AM–GM at `γ = 1/2`)
  have hmean : ∀ k : ℕ, mk k ≤ ((k : ℝ) + 1) / 8 + 6 * q ^ 4 := by
    intro k
    have hs : 0 < ((k : ℝ) + 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hs4 : (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 4 = (k : ℝ) + 1 := by
      have := Real.rpow_inv_natCast_pow (x := (k : ℝ) + 1) (n := 4) (by positivity) (by norm_num)
      rwa [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at this
    have hE : ∀ f ∈ Fk k, energy (f : ℝ → E) ≤ (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 4 := by
      intro f hf
      rw [hs4]
      exact hEk k f hf
    have h1 := hW (Fk k) _ hs hE
    rw [HigherDimLFPP.Var.gEM_eq_vec_of_subset (hFkF k) _ v hv] at h1
    have h2 := HigherDimLFPP.Var.amgm_four hq hs.le (by norm_num : (0 : ℝ) < 1 / 2)
      (s := ((k : ℝ) + 1) ^ (1 / 4 : ℝ))
    rw [hs4] at h2
    have h3 : mk k ≤ (1 / 2 : ℝ) ^ 3 * ((k : ℝ) + 1) + 3 * q ^ 4 / (1 / 2) := h1.trans h2
    have e : (1 / 2 : ℝ) ^ 3 * ((k : ℝ) + 1) + 3 * q ^ 4 / (1 / 2) =
        ((k : ℝ) + 1) / 8 + 6 * q ^ 4 := by ring
    linarith
  -- the index set with an extra zero entry
  set K' : Finset (Option ℕ) := insert none (K.image some) with hK'
  set Y' : Option ℕ → H → ℝ := fun j x => Option.elim j 0 (fun k => Y k x) with hY'
  set a' : Option ℕ → ℝ := fun j =>
    Option.elim j 1 (fun k => Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k)) with ha'
  have hnoneK : none ∈ K' := Finset.mem_insert_self _ _
  have hsomeK : ∀ k ∈ K, some k ∈ K' :=
    fun k hk => Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hk)
  have hYint : ∀ k, Integrable (Y k) (stdGaussian H) := fun k =>
    ((LQGDimension.L23.integrable_fsup_inner (Fk k) v).sub (integrable_const _)).sub
      (integrable_const _)
  have hY'int : ∀ j ∈ K', Integrable (Y' j) (stdGaussian H) := by
    intro j _
    rcases j with _ | k
    · exact integrable_const _
    · exact hYint k
  have hYe : ∀ k, Integrable (fun x => Real.exp (Y k x)) (stdGaussian H) := by
    intro k
    have h := LQGDimension.L23.integrable_exp_mul_fsup (Fk k) v (fun _ => 0) zero_le_one
      (mk k + τ * k)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hY, add_zero, one_mul]
    congr 1
    ring
  have hY'e : ∀ j ∈ K', Integrable (fun x => Real.exp (Y' j x)) (stdGaussian H) := by
    intro j _
    rcases j with _ | k
    · exact (integrable_const (Real.exp 0) : Integrable (fun _ : H => Real.exp 0) (stdGaussian H))
    · exact hYe k
  have hexp : ∀ k : ℕ, ∫ x, Real.exp (Y k x) ∂(stdGaussian H) ≤
      Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k) := by
    intro k
    have hσ : ∀ f ∈ Fk k, ‖v f‖ ≤ √(2 * Real.pi * √((k : ℝ) + 1)) := by
      intro f hf
      apply Real.le_sqrt_of_sq_le
      have hfF := hFkF k hf
      rw [← real_inner_self_eq_norm_sq, hv f hfF f hfF]
      have h1 := HigherDimLFPP.Var.gCov_self_le f.2
      have h3 : √(energy (f : ℝ → E)) ≤ √((k : ℝ) + 1) := Real.sqrt_le_sqrt (hEk k f hf)
      calc gCov (f : ℝ → E) f ≤ 2 * Real.pi * √(energy (f : ℝ → E)) := h1
        _ ≤ 2 * Real.pi * √((k : ℝ) + 1) := by gcongr
    have hconc := LQGDimension.L23.integral_exp_mul_fsup_sub_le LQGDimension.maxConcentration
      (Fk k) v hσ 1
    have e : ∀ x, Real.exp (Y k x) = Real.exp (-(τ * k)) *
        Real.exp (1 * ((⨆ f : Fk k, ⟪v f, x⟫) - vecExpectedMax (Fk k) v (fun _ => 0))) := by
      intro x
      rw [← Real.exp_add]
      congr 1
      simp only [hY, hmk]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
    have hσ2 : √(2 * Real.pi * √((k : ℝ) + 1)) ^ 2 = 2 * Real.pi * √((k : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    calc Real.exp (-(τ * k)) * ∫ x, Real.exp (1 * ((⨆ f : Fk k, ⟪v f, x⟫) -
          vecExpectedMax (Fk k) v (fun _ => 0))) ∂(stdGaussian H)
        ≤ Real.exp (-(τ * k)) *
          Real.exp (Real.pi ^ 2 / 8 * 1 ^ 2 * √(2 * Real.pi * √((k : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hconc (Real.exp_pos _).le
      _ = Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k) := by
          rw [← Real.exp_add, hσ2]
          congr 1
          ring
  have hY'exp : ∀ j ∈ K', ∫ x, Real.exp (Y' j x) ∂(stdGaussian H) ≤ a' j := by
    intro j _
    rcases j with _ | k
    · simp [hY', ha']
    · exact hexp k
  have hsum : ∑ j ∈ K', a' j =
      1 + ∑ k ∈ K, Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k) := by
    rw [hK', Finset.sum_insert (by simp),
      Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
    rfl
  have hSpos : 0 < ∑ k ∈ K, Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) hKne
  have hlse := HigherDimLFPP.Var.integral_fsup_le_log_sum K' ⟨none, hnoneK⟩ Y' hY'int hY'e a'
    hY'exp (by rw [hsum]; linarith)
  have hser := HigherDimLFPP.Var.log_sum_exp_shell_le K hKne (τ := τ) (by norm_num)
    (by norm_num)
  refine ⟨fun x => ⨆ j : K', Y' j x, LQGDimension.L23.integrable_fsup K' Y' hY'int,
    fun x => ?_, fun x f hf => ?_, ?_⟩
  · have h := LQGDimension.L23.le_fsup (fun j => Y' j x) hnoneK
    simpa [hY'] using h
  · have hfk : f ∈ Fk (sh f) := Finset.mem_filter.2 ⟨hf, rfl⟩
    have hkK : sh f ∈ K := Finset.mem_image_of_mem sh hf
    have h1 : ⟪v f, x⟫ ≤ ⨆ g : Fk (sh f), ⟪v g, x⟫ :=
      LQGDimension.L23.le_fsup (fun g => ⟪v g, x⟫) hfk
    have h2 : ((sh f : ℕ) : ℝ) ≤ energy (f : ℝ → E) :=
      Nat.floor_le (HigherDimLFPP.Var.energy_nonneg _)
    have h2' : energy (f : ℝ → E) < ((sh f : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : Y' (some (sh f)) x ≤ ⨆ j : K', Y' j x :=
      LQGDimension.L23.le_fsup (fun j => Y' j x) (hsomeK _ hkK)
    have h4 := hmean (sh f)
    have h5 : Y' (some (sh f)) x = (⨆ g : Fk (sh f), ⟪v g, x⟫) - mk (sh f) - τ * (sh f : ℕ) :=
      rfl
    have h6 := hF f hf
    show ⟪v f, x⟫ - energy (f : ℝ → E) ≤ ⨆ j : K', Y' j x
    have h7 : 7 / 16 * (T - 1) ≤ 7 / 16 * ((sh f : ℕ) : ℝ) := by linarith
    rw [hτ] at h5
    linarith
  · have hS := Real.exp_pos (HigherDimLFPP.Var.cShell / τ)
    set S := ∑ k ∈ K, Real.exp (Real.pi ^ 3 / 4 * √((k : ℝ) + 1) - τ * k) with hSdef
    have hS1 : S ≤ Real.exp (HigherDimLFPP.Var.cShell / τ) := by
      calc S = Real.exp (Real.log S) := (Real.exp_log hSpos).symm
        _ ≤ Real.exp (HigherDimLFPP.Var.cShell / τ) := Real.exp_le_exp.2 hser
    have hone : 1 ≤ Real.exp (HigherDimLFPP.Var.cShell / τ) :=
      Real.one_le_exp (by positivity)
    have h1 : Real.log (1 + S) ≤ Real.log (2 * Real.exp (HigherDimLFPP.Var.cShell / τ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hS.ne', Real.log_exp] at h1
    rw [hsum] at hlse
    have e : HigherDimLFPP.Var.cShell / τ = 16 * HigherDimLFPP.Var.cShell / 7 := by
      rw [hτ]; ring
    linarith

end Shell

/-! ## SD (5.24) on the ball of energy `c²` (`L2:S1-NET#rescale-5.24`) -/

section Pair

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

open HigherDimLFPP.Var (dilate dilate_coe dilate_dilate_inv) in
/-- **SD (5.24) rescaled to the ball of energy `c²`** (LS-L2 §6 Step 4): for pairs `(f, g)` with
`E(f), E(g) ≤ c²` and `‖f − g‖₁ ≤ c a`, realized by Gram vectors `v` of `gCov`,
`E max (G(f) − G(g)) ≤ c^{1/2} · 100 (m 2ⁿ a log(100/a))^{1/2}`.  Proof: `f ↦ c⁻¹ f` maps the pairs
into the unit energy ball with `‖·‖₁ ≤ a`, where E2 (`Modulus.modulus_le`) applies; the pair
covariance scales by `c⁻¹` (`HigherDimLFPP.Var.gCov_smul`). -/
theorem pair_vecEM_le {m n : ℕ} (hm : 1 ≤ m) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1)
    (S : Finset (Vg (Rd m) n × Vg (Rd m) n)) (G : Finset (Vg (Rd m) n)) (v : Vg (Rd m) n → H)
    (hSG : ∀ p ∈ S, p.1 ∈ G ∧ p.2 ∈ G)
    (hv : ∀ f ∈ G, ∀ g ∈ G, ⟪v f, v g⟫ = gCov (f : ℝ → Rd m) g)
    (hS : ∀ p ∈ S, energy (p.1 : ℝ → Rd m) ≤ c ^ 2 ∧ energy (p.2 : ℝ → Rd m) ≤ c ^ 2 ∧
      l1 (p.1 : ℝ → Rd m) p.2 ≤ c * a) :
    vecExpectedMax S (fun p => v p.1 - v p.2) (fun _ => 0) ≤
      Real.sqrt c * (100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a))) := by
  classical
  set φ : Vg (Rd m) n × Vg (Rd m) n → Vg (Rd m) n × Vg (Rd m) n :=
    fun p => (dilate n c⁻¹ p.1, dilate n c⁻¹ p.2) with hφ
  set S' := S.image φ with hS'
  have hc0 : c ≠ 0 := hc.ne'
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hball : ∀ f : Vg (Rd m) n, energy (f : ℝ → Rd m) ≤ c ^ 2 →
      energy (c⁻¹ • (f : ℝ → Rd m)) ≤ 1 := by
    intro f hf
    rw [HigherDimLFPP.Var.energy_smul f.2]
    calc c⁻¹ ^ 2 * energy (f : ℝ → Rd m) ≤ c⁻¹ ^ 2 * c ^ 2 := by gcongr
      _ = 1 := by field_simp
  -- the rescaled pairs lie in the unit energy ball
  have hS'b : ∀ p ∈ S', energy (p.1 : ℝ → Rd m) ≤ 1 ∧ energy (p.2 : ℝ → Rd m) ≤ 1 ∧
      l1 (p.1 : ℝ → Rd m) p.2 ≤ a := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨h1, h2, h3⟩ := hS p hp
    simp only [hφ, dilate_coe]
    refine ⟨hball p.1 h1, hball p.2 h2, ?_⟩
    have e : l1 (c⁻¹ • (p.1 : ℝ → Rd m)) (c⁻¹ • (p.2 : ℝ → Rd m)) =
        c⁻¹ * l1 (p.1 : ℝ → Rd m) p.2 := by
      unfold l1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hci]
    rw [e, inv_mul_le_iff₀ hc]
    exact h3
  have hmod := Modulus.modulus_le hm ha ha1 S' hS'b
  -- Gram vectors for the rescaled pairs
  set u : Vg (Rd m) n × Vg (Rd m) n → H := fun p => v p.1 - v p.2 with hu
  set u' : Vg (Rd m) n × Vg (Rd m) n → H :=
    fun p => (Real.sqrt c)⁻¹ • u (dilate n c p.1, dilate n c p.2) with hu'
  have hφinv : ∀ p, (dilate n c (φ p).1, dilate n c (φ p).2) = p := by
    intro p
    simp only [hφ, dilate_dilate_inv n hc0]
  have hsq : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le]
  have hgram : ∀ p ∈ S', ∀ p' ∈ S',
      gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
        - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2 = ⟪u' p, u' p'⟫ := by
    intro p hp p' hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨hq1, hq2⟩ := hSG q hq
    obtain ⟨hq1', hq2'⟩ := hSG q' hq'
    have e1 : u' (φ q) = (Real.sqrt c)⁻¹ • (v q.1 - v q.2) := by
      simp only [hu']
      rw [hφinv q]
    have e2 : u' (φ q') = (Real.sqrt c)⁻¹ • (v q'.1 - v q'.2) := by
      simp only [hu']
      rw [hφinv q']
    rw [e1, e2, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, hv _ hq1 _ hq1', hv _ hq1 _ hq2', hv _ hq2 _ hq1', hv _ hq2 _ hq2']
    simp only [hφ, dilate_coe, HigherDimLFPP.Var.gCov_smul hci]
    rw [← mul_assoc, hsq]
    ring
  have h1 : gaussianExpectedMax S'
      (fun p p' => gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
        - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2) (fun _ => 0) =
      vecExpectedMax S' u' (fun _ => 0) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    exact LQGDimension.gaussianExpectedMax_congr S' _ hgram
  have h2 : vecExpectedMax S' u' (fun _ => 0) =
      vecExpectedMax S (fun q => (Real.sqrt c)⁻¹ • u q) (fun _ => (Real.sqrt c)⁻¹ * 0) := by
    rw [hS', ← LQGDimension.Subadd.vecEM_comp_image S φ u' (fun _ => 0)]
    congr 1
    · funext q
      simp only [hu']
      rw [hφinv q]
    · funext q
      simp
  have h3 := LQGDimension.Subadd.vecEM_smul S u (fun _ => 0) (inv_nonneg.2 hsc.le)
  rw [h1, h2, h3] at hmod
  have e : vecExpectedMax S u (fun _ => 0) =
      Real.sqrt c * ((Real.sqrt c)⁻¹ * vecExpectedMax S u (fun _ => 0)) := by
    field_simp
  show vecExpectedMax S u (fun _ => 0) ≤ _
  rw [e]
  exact mul_le_mul_of_nonneg_left hmod hsc.le

end Pair

/-! ## The reduction for one finite family (`L2:S1-NET`) -/

/-- Nearby points of the energy ball have nearby energies:
`E(p) ≤ E(f) + 2cη + η²` when `E(f) ≤ c²` and `E(f − p) ≤ η²`. -/
lemma energy_le_of_near {m n : ℕ} {f p : Vg (Rd m) n} {R c η : ℝ} (hc : 0 ≤ c)
    (hcR : c ^ 2 = R) (hη : 0 ≤ η) (hf : energy (f : ℝ → Rd m) ≤ R)
    (hfp : energy ((f : ℝ → Rd m) - (p : ℝ → Rd m)) ≤ η ^ 2) :
    energy (p : ℝ → Rd m) ≤ energy (f : ℝ → Rd m) + (2 * c * η + η ^ 2) := by
  have h1 : ‖slopeVec m n f‖ ^ 2 = energy (f : ℝ → Rd m) := norm_slopeVec_sq f.2
  have h2 : ‖slopeVec m n p‖ ^ 2 = energy (p : ℝ → Rd m) := norm_slopeVec_sq p.2
  have h3 : ‖slopeVec m n f - slopeVec m n p‖ ^ 2 =
      energy ((f : ℝ → Rd m) - (p : ℝ → Rd m)) := by
    rw [← slopeVec_sub, norm_slopeVec_sq (HigherDimLFPP.Var.sub_mem_Vg f.2 p.2)]
  have h4 : ‖slopeVec m n f - slopeVec m n p‖ ≤ η :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hη two_ne_zero).1 (by rw [h3]; exact hfp)
  have h5 : ‖slopeVec m n f‖ ≤ c :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 (by rw [h1, hcR]; exact hf)
  have h6 : ‖slopeVec m n p‖ ≤ ‖slopeVec m n f‖ + ‖slopeVec m n f - slopeVec m n p‖ := by
    have := norm_sub_le (slopeVec m n f) (slopeVec m n f - slopeVec m n p)
    rwa [sub_sub_cancel] at this
  have h7 : ‖slopeVec m n p‖ ≤ ‖slopeVec m n f‖ + η := by linarith
  have h8 : ‖slopeVec m n p‖ ^ 2 ≤ (‖slopeVec m n f‖ + η) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h7 2
  have h9 : 2 * η * ‖slopeVec m n f‖ ≤ 2 * η * c :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  nlinarith

/-- `‖f − p‖₁ ≤ E(f − p)^{1/2}` on `V_n`. -/
lemma l1_le_sqrt_energy {m n : ℕ} (f p : Vg (Rd m) n) :
    l1 (f : ℝ → Rd m) p ≤ Real.sqrt (energy ((f : ℝ → Rd m) - (p : ℝ → Rd m))) :=
  HigherDimLFPP.Var.integral_norm_le_sqrt_energy (HigherDimLFPP.Var.sub_mem_Vg f.2 p.2)

/-- **The reduction for one finite family** (LS-L2 §6 Steps 3–4, on one Gram realization of
`F ∪ N`).  Let `N` be an `η`-net of the energy ball `{E ≤ R}` (`R = c²`) containing `0`.  Then
`𝕄_F(gCov, −E) ≤ 𝕄_N(gCov, −E) + D + (2cη + η²) + (log 2 + 16 c_shell/7)`, where
`D = c^{1/2} · 100 (m 2ⁿ a log(100/a))^{1/2}` (rescaled SD (5.24), `pair_vecEM_le`) bounds the move
`f ↦ π f` to the nearest net point, `2cη + η²` the change of the drift, and the last term the
high-energy part `E > R` (`shell_tail`). -/
theorem gEM_le_net {m n : ℕ} (hm : 1 ≤ m) {q R c a η : ℝ} (hq : 0 ≤ q)
    (hW : ∀ G : Finset (Vg (Rd m) n), ∀ s : ℝ, 0 < s →
      (∀ f ∈ G, energy (f : ℝ → Rd m) ≤ s ^ 4) →
      gaussianExpectedMax G (fun f g => gCov (f : ℝ → Rd m) g) 0 ≤ s * (4 * q ^ 3))
    (hT : 6 * q ^ 4 + 1 / 8 ≤ 7 / 16 * (R - 1))
    (hc : 0 < c) (hcR : c ^ 2 = R) (hη : 0 ≤ η) (ha : 0 < a) (ha1 : a ≤ 1) (hηa : η ≤ c * a)
    (N : Finset (Vg (Rd m) n))
    (h0 : (⟨0, HigherDimLFPP.Var.zero_mem_Vg n⟩ : Vg (Rd m) n) ∈ N)
    (hN : ∀ p ∈ N, energy (p : ℝ → Rd m) ≤ R)
    (hcov : ∀ f : Vg (Rd m) n, energy (f : ℝ → Rd m) ≤ R →
      ∃ p ∈ N, energy ((f : ℝ → Rd m) - (p : ℝ → Rd m)) ≤ η ^ 2)
    (F : Finset (Vg (Rd m) n)) :
    gaussianExpectedMax F (fun f g => gCov (f : ℝ → Rd m) g) (fun f => -energy (f : ℝ → Rd m)) ≤
      gaussianExpectedMax N (fun f g => gCov (f : ℝ → Rd m) g)
          (fun f => -energy (f : ℝ → Rd m))
        + (Real.sqrt c * (100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)))
          + (2 * c * η + η ^ 2) + (Real.log 2 + 16 * HigherDimLFPP.Var.cShell / 7)) := by
  classical
  set z : Vg (Rd m) n := ⟨0, HigherDimLFPP.Var.zero_mem_Vg n⟩ with hz
  set G : Finset (Vg (Rd m) n) := F ∪ N with hG
  obtain ⟨v, hv, -⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax G
    (fun f g => gCov (f : ℝ → Rd m) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n G)
  have hFG : F ⊆ G := Finset.subset_union_left
  have hNG : N ⊆ G := Finset.subset_union_right
  rw [HigherDimLFPP.Var.gEM_eq_vec_of_subset hFG _ v hv,
    HigherDimLFPP.Var.gEM_eq_vec_of_subset hNG _ v hv]
  have hzE : energy (z : ℝ → Rd m) = 0 := HigherDimLFPP.Var.energy_zero
  have hz0 : v z = 0 := by
    have h := hv z (hNG h0) z (hNG h0)
    rw [HigherDimLFPP.Var.gCov_self] at h
    have e : ∫ x in (0 : ℝ)..1, ‖(z : ℝ → Rd m) x‖ = 0 := by simp [hz]
    rw [e, mul_zero] at h
    exact inner_self_eq_zero.1 h
  -- the high-energy part
  set Fhi := F.filter (fun f : Vg (Rd m) n => R < energy (f : ℝ → Rd m)) with hFhi
  set Flo := F.filter (fun f : Vg (Rd m) n => energy (f : ℝ → Rd m) ≤ R) with hFlo
  obtain ⟨P, hPint, hP0, hPdom, hPle⟩ := shell_tail Fhi v
    (fun f hf g hg => hv f (hFG (Finset.filter_subset _ _ hf)) g
      (hFG (Finset.filter_subset _ _ hg)))
    hq hW hT (fun f hf => (Finset.mem_filter.1 hf).2.le)
  -- nearest net points
  set π : Vg (Rd m) n → Vg (Rd m) n := fun f =>
    if h : energy (f : ℝ → Rd m) ≤ R then (hcov f h).choose else z with hπ
  have hπN : ∀ f : Vg (Rd m) n, energy (f : ℝ → Rd m) ≤ R →
      π f ∈ N ∧ energy ((f : ℝ → Rd m) - (π f : ℝ → Rd m)) ≤ η ^ 2 := by
    intro f hf
    have e : π f = (hcov f hf).choose := dite_eq_left hf
    rw [e]
    exact (hcov f hf).choose_spec
  -- the pairs `(f, π f)`, and `(0, 0)`
  set S : Finset (Vg (Rd m) n × Vg (Rd m) n) := insert (z, z) (Flo.image fun f => (f, π f))
    with hS
  have hzS : (z, z) ∈ S := Finset.mem_insert_self _ _
  have hfS : ∀ f ∈ Flo, (f, π f) ∈ S := fun f hf =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf)
  have hSG : ∀ p ∈ S, p.1 ∈ G ∧ p.2 ∈ G := by
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]
      exact ⟨hNG h0, hNG h0⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      have hfR := (Finset.mem_filter.1 hf).2
      exact ⟨hFG (Finset.filter_subset _ _ hf), hNG (hπN f hfR).1⟩
  have hSb : ∀ p ∈ S, energy (p.1 : ℝ → Rd m) ≤ c ^ 2 ∧ energy (p.2 : ℝ → Rd m) ≤ c ^ 2 ∧
      l1 (p.1 : ℝ → Rd m) p.2 ≤ c * a := by
    intro p hp
    have hca : 0 ≤ c * a := by positivity
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]
      refine ⟨by rw [hzE]; positivity, by rw [hzE]; positivity, ?_⟩
      have e : l1 (z : ℝ → Rd m) z = 0 := by simp [l1, hz]
      rw [e]
      exact hca
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      have hfR := (Finset.mem_filter.1 hf).2
      obtain ⟨hpN, hfp⟩ := hπN f hfR
      refine ⟨by rw [hcR]; exact hfR, by rw [hcR]; exact hN _ hpN, ?_⟩
      calc l1 (f : ℝ → Rd m) (π f) ≤ Real.sqrt (energy ((f : ℝ → Rd m) - (π f : ℝ → Rd m))) :=
            l1_le_sqrt_energy f (π f)
        _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hfp
        _ = η := Real.sqrt_sq hη
        _ ≤ c * a := hηa
  have hD := pair_vecEM_le hm hc ha ha1 S G v hSG hv hSb
  set δ : ℝ := 2 * c * η + η ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the four integrands
  set μ := stdGaussian (EuclideanSpace ℝ G) with hμ
  set gF : EuclideanSpace ℝ G → ℝ := fun x =>
    ⨆ f : F, ⟪v f, x⟫ + -energy ((f : Vg (Rd m) n) : ℝ → Rd m) with hgF
  set gN : EuclideanSpace ℝ G → ℝ := fun x =>
    ⨆ p : N, ⟪v p, x⟫ + -energy ((p : Vg (Rd m) n) : ℝ → Rd m) with hgN
  set gS : EuclideanSpace ℝ G → ℝ := fun x =>
    ⨆ q : S, ⟪v (q : Vg (Rd m) n × Vg (Rd m) n).1 - v (q : Vg (Rd m) n × Vg (Rd m) n).2, x⟫
      + 0 with hgS
  have eF : vecExpectedMax F v (fun f => -energy (f : ℝ → Rd m)) = ∫ x, gF x ∂μ := rfl
  have eN : vecExpectedMax N v (fun f => -energy (f : ℝ → Rd m)) = ∫ x, gN x ∂μ := rfl
  have eS : vecExpectedMax S (fun p => v p.1 - v p.2) (fun _ => 0) = ∫ x, gS x ∂μ := rfl
  have hintF : Integrable gF μ :=
    LQGDimension.integrable_iSup_inner_add F v (fun f => -energy (f : ℝ → Rd m))
  have hintN : Integrable gN μ :=
    LQGDimension.integrable_iSup_inner_add N v (fun f => -energy (f : ℝ → Rd m))
  have hintS : Integrable gS μ :=
    LQGDimension.integrable_iSup_inner_add S (fun p => v p.1 - v p.2) (fun _ => 0)
  -- the pointwise bound
  have hpt : ∀ x, gF x ≤ gN x + gS x + δ + P x := by
    intro x
    have hN0 : 0 ≤ gN x := by
      have h : ⟪v z, x⟫ + -energy (z : ℝ → Rd m) ≤ gN x := LQGDimension.L23.le_fsup
        (fun p : Vg (Rd m) n => ⟪v p, x⟫ + -energy (p : ℝ → Rd m)) h0
      have e : ⟪v z, x⟫ + -energy (z : ℝ → Rd m) = 0 := by
        rw [hz0, inner_zero_left, hzE]
        ring
      rw [e] at h
      exact h
    have hS0 : 0 ≤ gS x := by
      have h : ⟪v (z, z).1 - v (z, z).2, x⟫ + 0 ≤ gS x := LQGDimension.L23.le_fsup
        (fun q : Vg (Rd m) n × Vg (Rd m) n => ⟪v q.1 - v q.2, x⟫ + 0) hzS
      have e : ⟪v (z, z).1 - v (z, z).2, x⟫ + 0 = 0 := by
        simp only [sub_self, inner_zero_left, add_zero]
      rw [e] at h
      exact h
    have hP := hP0 x
    show (⨆ f : F, ⟪v f, x⟫ + -energy ((f : Vg (Rd m) n) : ℝ → Rd m)) ≤ _
    refine LQGDimension.L23.fsup_le (g := fun f : Vg (Rd m) n => ⟪v f, x⟫ + -energy (f : ℝ → Rd m))
      (by linarith) fun f hf => ?_
    by_cases hfR : energy (f : ℝ → Rd m) ≤ R
    · obtain ⟨hpN, hfp⟩ := hπN f hfR
      have hflo : f ∈ Flo := Finset.mem_filter.2 ⟨hf, hfR⟩
      have h1 : ⟪v (π f), x⟫ + -energy (π f : ℝ → Rd m) ≤ gN x :=
        LQGDimension.L23.le_fsup
          (fun p : Vg (Rd m) n => ⟪v p, x⟫ + -energy (p : ℝ → Rd m)) hpN
      have h2 : ⟪v (f, π f).1 - v (f, π f).2, x⟫ + 0 ≤ gS x :=
        LQGDimension.L23.le_fsup
          (fun q : Vg (Rd m) n × Vg (Rd m) n => ⟪v q.1 - v q.2, x⟫ + 0) (hfS f hflo)
      have h3 := energy_le_of_near hc.le hcR hη hfR hfp
      have h4 : ⟪v (f, π f).1 - v (f, π f).2, x⟫ = ⟪v f, x⟫ - ⟪v (π f), x⟫ := inner_sub_left _ _ _
      show ⟪v f, x⟫ + -energy (f : ℝ → Rd m) ≤ gN x + gS x + δ + P x
      linarith
    · have hfhi : f ∈ Fhi := Finset.mem_filter.2 ⟨hf, lt_of_not_ge hfR⟩
      have h1 := hPdom x f hfhi
      show ⟪v f, x⟫ + -energy (f : ℝ → Rd m) ≤ gN x + gS x + δ + P x
      linarith
  -- integrate
  have hi1 : Integrable (fun x => gN x + gS x) μ := hintN.add hintS
  have hi2 : Integrable (fun x => gN x + gS x + δ) μ := hi1.add (integrable_const δ)
  have hi3 : Integrable (fun x => gN x + gS x + δ + P x) μ := hi2.add hPint
  have hint : ∫ x, gF x ∂μ ≤ ∫ x, (gN x + gS x + δ + P x) ∂μ := integral_mono hintF hi3 hpt
  have hsplit : ∫ x, (gN x + gS x + δ + P x) ∂μ =
      (∫ x, gN x ∂μ) + (∫ x, gS x ∂μ) + δ + ∫ x, P x ∂μ := by
    rw [integral_add hi2 hPint, integral_add hi1 (integrable_const δ), integral_add hintN hintS,
      integral_const]
    simp
  rw [eF, eN]
  rw [eS] at hD
  linarith

/-- `log (u v w) ≤ log u + log v + log w` for positive reals, in the form used for the counts. -/
lemma log_mul3 {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Real.log (u * v * w) = Real.log u + Real.log v + Real.log w := by
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul hu.ne' hv.ne']

/-- `log (K · n · 2ⁿ) ≤ (K + 2) n` for `K > 0`, `n ≥ 1`. -/
lemma log_mul_two_pow_le {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (K * n * 2 ^ n) ≤ (K + 2) * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [log_mul3 hK (by linarith) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hK
  have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h4 : (n : ℝ) * Real.log 2 ≤ n := by nlinarith
  nlinarith

/-- The pair term at the parameters of `P_S1b_net`: with `c = (Bn)^{1/2}`, `η = 2⁻ⁿ`, `a = η/c`,
`c^{1/2} · 100 (M 2ⁿ a log(100/a))^{1/2} ≤ 100 (M (100 B + 2))^{1/2} n^{1/2}`. -/
lemma err_pair_le {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (Real.sqrt (B * n)) * (100 * Real.sqrt (M * 2 ^ n *
      (((2 : ℝ) ^ n)⁻¹ / Real.sqrt (B * n)) *
        Real.log (100 / (((2 : ℝ) ^ n)⁻¹ / Real.sqrt (B * n))))) ≤
      100 * Real.sqrt (M * (100 * B + 2)) * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : 1 ≤ B * n := by nlinarith
  set c : ℝ := Real.sqrt (B * n) with hcdef
  have hc1 : 1 ≤ c := Real.one_le_sqrt.2 hR1
  have hc0 : 0 < c := by linarith
  have hcR : c ^ 2 = B * n := Real.sq_sqrt (by linarith)
  have hcleR : c ≤ B * n := by nlinarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set a : ℝ := ((2 : ℝ) ^ n)⁻¹ / c with hadef
  have ha0 : 0 < a := by positivity
  set L : ℝ := Real.log (100 / a) with hL
  have hlog : L ≤ (100 * B + 2) * n := by
    have e : 100 / a = 100 * c * 2 ^ n := by
      rw [hadef]
      field_simp
    have h1 : 100 * c * 2 ^ n ≤ (100 * B) * n * 2 ^ n := by
      have := mul_le_mul_of_nonneg_right hcleR h2n.le
      nlinarith
    calc L ≤ Real.log ((100 * B) * n * 2 ^ n) := by
          rw [hL, e]
          exact Real.log_le_log (by positivity) h1
      _ ≤ (100 * B + 2) * n := log_mul_two_pow_le (by positivity) hn
  have hca : c * (M * 2 ^ n * a * L) = M * L := by
    rw [hadef]
    field_simp
  have e1 : Real.sqrt c * (100 * Real.sqrt (M * 2 ^ n * a * L)) = 100 * Real.sqrt (M * L) := by
    rw [mul_left_comm, ← Real.sqrt_mul hc0.le, hca]
  rw [e1, mul_assoc, ← Real.sqrt_mul (by nlinarith)]
  have h2 : M * L ≤ M * (100 * B + 2) * n := by
    have := mul_le_mul_of_nonneg_left hlog hM
    linarith
  have h3 := Real.sqrt_le_sqrt h2
  linarith

/-- The size of the net at the parameters of `P_S1b_net`: if `1 ≤ k ≤ (1 + 2 (Bn)^{1/2} 2ⁿ)^{2ⁿ M} + 1`
then `log k ≤ (1 + M (3B + 2)) 2ⁿ n`. -/
lemma log_card_le {M : ℕ} {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 0 < k)
    (hkle : (k : ℝ) ≤ (1 + 2 * Real.sqrt (B * n) / ((2 : ℝ) ^ n)⁻¹) ^ (2 ^ n * M) + 1) :
    Real.log k ≤ (1 + (M : ℝ) * (3 * B + 2)) * 2 ^ n * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : 1 ≤ B * n := by nlinarith
  set c : ℝ := Real.sqrt (B * n) with hcdef
  have hc1 : 1 ≤ c := Real.one_le_sqrt.2 hR1
  have hcR : c ^ 2 = B * n := Real.sq_sqrt (by linarith)
  have hcleR : c ≤ B * n := by nlinarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  set X : ℝ := 1 + 2 * c / ((2 : ℝ) ^ n)⁻¹ with hXdef
  have eX : X = 1 + 2 * c * 2 ^ n := by
    rw [hXdef]
    field_simp
  have hX1 : 1 ≤ X := by
    rw [eX]
    have : 0 ≤ 2 * c * 2 ^ n := by positivity
    linarith
  set K : ℝ := X ^ (2 ^ n * M) with hK
  have hK1 : 1 ≤ K := one_le_pow₀ hX1
  have hX : X ≤ (3 * B) * n * 2 ^ n := by
    rw [eX]
    have h1 : (1 : ℝ) ≤ c * 2 ^ n := by nlinarith
    have h2 : c * 2 ^ n ≤ B * n * 2 ^ n := mul_le_mul_of_nonneg_right hcleR h2n.le
    nlinarith
  have hlogX : Real.log X ≤ (3 * B + 2) * n :=
    (Real.log_le_log (by linarith) hX).trans (log_mul_two_pow_le (by positivity) hn)
  have hlogK : Real.log K ≤ ((2 : ℝ) ^ n * (M : ℝ)) * ((3 * B + 2) * n) := by
    rw [hK, Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left hlogX (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log k ≤ Real.log (2 * K) := Real.log_le_log hkpos (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h2nn : (1 : ℝ) ≤ 2 ^ n * n := by nlinarith
  have e : (1 + (M : ℝ) * (3 * B + 2)) * 2 ^ n * n =
      2 ^ n * n + ((2 : ℝ) ^ n * (M : ℝ)) * ((3 * B + 2) * n) := by ring
  rw [e]
  linarith

end S1b

open S1b in
/-- **S1b** (`L2:S1-NET`; LS-L2 §6 Steps 3–4): for `d ≥ 2` there are `B, C` such that for every
`n ≥ 1`, `A_{n,d}` is at most the expected maximum over one finite energy-norm net `N` of the
energy ball `{E ≤ B n}` of `V_n(ℝ^{d−1})`, up to `C √n`, with `log |N| ≤ C 2ⁿ n`.

Proof: `B = 16 max(C_L, 0) + 17` with `e_{n,d} ≤ C_L n` ([1] (2.8), host `HigherDimLFPP.lemma22a`),
`R = B n`, `c = R^{1/2}`, `η = 2⁻ⁿ`, `a = η / c`; `N = {0} ∪` a maximal `η`-separated family of the
ball (`exists_ball_net`), and the per-family reduction `gEM_le_net` for every finite `F`. -/
theorem P_S1b_net (d : ℕ) (hd : 2 ≤ d) : ∃ B C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∃ N : Finset (Vg (Rd (d - 1)) n), (∀ f ∈ N, energy (f : ℝ → Rd (d - 1)) ≤ B * n) ∧
      Real.log N.card ≤ C * 2 ^ n * n ∧
      (A n d).toReal ≤ gaussianExpectedMax N (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
        (fun f => -energy (f : ℝ → Rd (d - 1))) + C * Real.sqrt n := by
  classical
  have hm : 1 ≤ d - 1 := by omega
  obtain ⟨CL, hCL⟩ := HigherDimLFPP.lemma22a d hd
  obtain ⟨C₀, hC₀0, hCLC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ CL ≤ C₀ := ⟨max CL 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 16 * C₀ + 17 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hc := HigherDimLFPP.Var.cShell_pos
  have hM0 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨Ccard, hCcard⟩ : ∃ C : ℝ, C = 1 + ((d - 1 : ℕ) : ℝ) * (3 * B + 2) := ⟨_, rfl⟩
  obtain ⟨Cerr, hCerr⟩ : ∃ C : ℝ, C = 100 * Real.sqrt (((d - 1 : ℕ) : ℝ) * (100 * B + 2))
      + 2 * Real.sqrt B + 2 + 16 * HigherDimLFPP.Var.cShell / 7 := ⟨_, rfl⟩
  have hCcard0 : 0 ≤ Ccard := by rw [hCcard]; positivity
  have hCerr0 : 0 ≤ Cerr := by rw [hCerr]; positivity
  refine ⟨B, Ccard + Cerr, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.2 hn1
  have hR1 : 1 ≤ B * n := one_le_mul_of_one_le_of_one_le hB1 hn1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.sqrt (B * n) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := hcdef ▸ Real.one_le_sqrt.2 hR1
  have hc0 : 0 < c := by linarith
  have hcR : c ^ 2 = B * n := hcdef ▸ Real.sq_sqrt (by linarith)
  have hcsplit : c = Real.sqrt B * Real.sqrt n := hcdef ▸ Real.sqrt_mul (by linarith) n
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ((2 : ℝ) ^ n)⁻¹ := ⟨_, rfl⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hη1 : η ≤ 1 := hηdef ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = η / c := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; positivity
  have ha1 : a ≤ 1 := by
    rw [hadef, div_le_one hc0]
    linarith
  have hca : c * a = η := by
    rw [hadef]
    field_simp
  obtain ⟨T, hTb, hTcard, hTcov⟩ := exists_ball_net (d - 1) n (by linarith : 0 < B * n) hη0
  set z : Vg (Rd (d - 1)) n := ⟨0, HigherDimLFPP.Var.zero_mem_Vg n⟩ with hz
  have hzN : z ∈ insert z T := Finset.mem_insert_self _ _
  have hNb : ∀ p ∈ insert z T, energy (p : ℝ → Rd (d - 1)) ≤ B * n := by
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h, show ((z : Vg (Rd (d - 1)) n) : ℝ → Rd (d - 1)) = 0 from rfl,
        HigherDimLFPP.Var.energy_zero]
      linarith
    · exact hTb p h
  have hNcov : ∀ f : Vg (Rd (d - 1)) n, energy (f : ℝ → Rd (d - 1)) ≤ B * n →
      ∃ p ∈ insert z T, energy ((f : ℝ → Rd (d - 1)) - (p : ℝ → Rd (d - 1))) ≤ η ^ 2 := by
    intro f hf
    obtain ⟨p, hp, hfp⟩ := hTcov f hf
    exact ⟨p, Finset.mem_insert_of_mem hp, hfp⟩
  -- the ball bound `w = 4 q³` and the threshold `6 q⁴ + 1/8 ≤ (7/16)(R − 1)`
  have hq := HigherDimLFPP.Var.qN_nonneg n d
  have hW : ∀ G : Finset (Vg (Rd (d - 1)) n), ∀ s : ℝ, 0 < s →
      (∀ f ∈ G, energy (f : ℝ → Rd (d - 1)) ≤ s ^ 4) →
      gaussianExpectedMax G (fun f g => gCov (f : ℝ → Rd (d - 1)) g) 0 ≤
        s * (4 * HigherDimLFPP.Var.qN n d ^ 3) := by
    intro G s hs hG
    rw [← HigherDimLFPP.Var.wN_eq]
    exact HigherDimLFPP.Var.gEM_le_of_energy_le hd G hs hG
  have he : HigherDimLFPP.eN n d ≤ C₀ * n :=
    (hCL n hn).2.2.trans (mul_le_mul_of_nonneg_right hCLC₀ (by linarith))
  have hT : 6 * HigherDimLFPP.Var.qN n d ^ 4 + 1 / 8 ≤ 7 / 16 * (B * n - 1) := by
    rw [← HigherDimLFPP.Var.eN_eq]
    have e : 7 / 16 * (B * n - 1) = 7 * C₀ * n + 7 / 16 * (17 * n - 1) := by
      rw [hB]
      ring
    rw [e]
    have hC₀n : 0 ≤ C₀ * n := mul_nonneg hC₀0 (by linarith)
    linarith
  -- the error terms
  have hD := err_pair_le hM0 hB1 hn
  rw [← hcdef, ← hηdef, ← hadef] at hD
  have hδ : 2 * c * η + η ^ 2 ≤ (2 * Real.sqrt B + 1) * Real.sqrt n := by
    have h1 : 2 * c * η ≤ 2 * c := mul_le_of_le_one_right (by linarith) hη1
    have h2 : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
    have h3 : (2 * Real.sqrt B + 1) * Real.sqrt n = 2 * c + Real.sqrt n := by
      rw [hcsplit]
      ring
    rw [h3]
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hP : Real.log 2 + 16 * HigherDimLFPP.Var.cShell / 7 ≤
      (1 + 16 * HigherDimLFPP.Var.cShell / 7) * Real.sqrt n := by
    have h0 : 0 ≤ 1 + 16 * HigherDimLFPP.Var.cShell / 7 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsn h0
    linarith
  have herr : Real.sqrt c * (100 * Real.sqrt (((d - 1 : ℕ) : ℝ) * 2 ^ n * a * Real.log (100 / a)))
      + (2 * c * η + η ^ 2) + (Real.log 2 + 16 * HigherDimLFPP.Var.cShell / 7)
      ≤ Cerr * Real.sqrt n := by
    have e : Cerr * Real.sqrt n = 100 * Real.sqrt (((d - 1 : ℕ) : ℝ) * (100 * B + 2)) * Real.sqrt n
        + (2 * Real.sqrt B + 1) * Real.sqrt n
        + (1 + 16 * HigherDimLFPP.Var.cShell / 7) * Real.sqrt n := by
      rw [hCerr]
      ring
    rw [e]
    linarith
  refine ⟨insert z T, hNb, ?_, ?_⟩
  · -- the size of the net
    have hcard1 : ((insert z T).card : ℝ) ≤ (T.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le z T
    have hk : 0 < (insert z T).card := Finset.card_pos.2 ⟨z, hzN⟩
    have hle := log_card_le (M := d - 1) hB1 hn hk (by rw [← hηdef]; linarith)
    rw [← hCcard] at hle
    have h2nn : (0 : ℝ) ≤ 2 ^ n * n := by positivity
    have : (Ccard + Cerr) * 2 ^ n * n = Ccard * 2 ^ n * n + Cerr * (2 ^ n * n) := by ring
    have h3 : 0 ≤ Cerr * (2 ^ n * n) := mul_nonneg hCerr0 h2nn
    linarith
  · -- the reduction
    have hfam : ∀ F : Finset (Vg (Rd (d - 1)) n),
        gaussianExpectedMax F (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
          (fun f => -energy (f : ℝ → Rd (d - 1))) ≤
        gaussianExpectedMax (insert z T) (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
          (fun f => -energy (f : ℝ → Rd (d - 1))) + Cerr * Real.sqrt n := by
      intro F
      have h := gEM_le_net hm hq hW hT hc0 hcR hη0.le ha0 ha1 hca.ge (insert z T) hzN hNb hNcov F
      linarith
    have h : A n d ≤ ((gaussianExpectedMax (insert z T) (fun f g => gCov (f : ℝ → Rd (d - 1)) g)
        (fun f => -energy (f : ℝ → Rd (d - 1))) + Cerr * Real.sqrt n : ℝ) : EReal) :=
      HigherDimLFPP.Var.Ag_le_of_forall fun F => EReal.coe_le_coe_iff.2 (hfam F)
    rw [← HigherDimLFPP.Var.A_coe_toReal hd n] at h
    have h' := EReal.coe_le_coe_iff.1 h
    have hsn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have : (Ccard + Cerr) * Real.sqrt n = Ccard * Real.sqrt n + Cerr * Real.sqrt n := by ring
    have h3 : 0 ≤ Ccard * Real.sqrt n := mul_nonneg hCcard0 hsn0
    linarith

end LFPPSmallDisorder
