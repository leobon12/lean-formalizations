import LFPPSmallDisorder.Defs.Lower
import HigherDimLFPP.Var.SubadditiveAux

/-!
# SD (3.2)–(3.3): multiscale block paths (packet P-LS-LA)

Source: `source/lfpp-small-disorder-constant.pdf` l. 554–574 (Prop 3.1 proof: (3.2), the tree grouping, the
descendant bound, (3.3)) and l. 783–787 (Prop 4.1 proof: energy orthogonality for `b ≥ n`).
Plan `planning/PACKETS-LS.md`, packet LA; headline statement copied verbatim from the probe
`planning/drafts/PLAN-LS/Probe.lean`.

* `P_LA_blockPath` (headline): `blockPath b p v σ ∈ V_{b(p−1)+n}(E)` and, for `n ≤ b`,
  `E(blockPath) = v² Σ_I ℓ_I E(f_I)` (nodes `SD:eq3.2`, `SD:prop4.1#energy-orthogonality`).
  Proof: every rescaled copy `t ↦ f(2ᴺ t − k)` of `f ∈ V_n` lies in `V_{N+n}` (`LA.shift_mem_Vg`); the energy is
  computed level by level from the finest one, by the host coarse/fine decomposition
  `HigherDimLFPP.Var.energy_decomp`: the coarse part of `A + glue` is `A` and its fine pieces are the glued
  profiles (`LA.energy_add_glue`).
* `l1_blockPath_ge` (export for P4/LB1): SD (3.3) as `BlockSeparated F b ((1 − θ)/(1 + θ))`,
  `θ = D 2⁻ᵇ/(a(1 − 2⁻ᵇ))` (nodes `SD:eq3.3`, `SD:eq3.3#tree-grouping`, `SD:eq3.3#descendant-bound`).
  The tree grouping is done recursively from the root: `X_σ = σ_root + Σ_{k₁} 2⁻ᵇ X_{σ^{(k₁)}}(2ᵇ · − k₁)`
  (`LA.blockPath_top`), so on `[0,1]` the difference is the root difference plus disjointly supported rescaled
  sub-array differences (`LA.l1_top`); equal roots pass to the sub-arrays, a differing root is a tree root and the
  descendant mass is at most `θ a ≤ θ ×` root (`LA.mass_le`, `LA.l1_le_mass`).
* `l1_blockPath_ge_smul`: the same comparison at amplitude `v` (`c |v| Σ ≤ ‖X^v_σ − X^v_τ‖₁`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace LFPPSmallDisorder

open HigherDimLFPP (Vg energy)
open HigherDimLFPP.Var (Vg_piece Vg_zero_of_le Vg_continuous zero_mem_Vg smul_mem_Vg add_mem_Vg
  sub_mem_Vg Vg_mono energy_smul energy_zero coarse fine coarse_piece_nat coarse_mem energy_decomp)

namespace LA

/-! ## Rescaled copies on dyadic cells -/

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Off the `k`-th dyadic cell of mesh `2⁻ᴺ`, the argument of the `k'`-th rescaled copy leaves `(0,1)`. -/
lemma arg_out_of_ne {N k k' : ℕ} {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / 2 ^ N) (((k : ℝ) + 1) / 2 ^ N)) (hne : k' ≠ k) :
    (2 : ℝ) ^ N * t - k' ≤ 0 ∨ 1 ≤ (2 : ℝ) ^ N * t - k' := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (k : ℝ) ≤ 2 ^ N * t := by
    have := ht.1; rw [div_le_iff₀ hN] at this; linarith
  have h2 : 2 ^ N * t ≤ (k : ℝ) + 1 := by
    have := ht.2; rw [le_div_iff₀ hN] at this; linarith
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right
    have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · left
    have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
    linarith

/-- On the `k`-th dyadic cell only the `k`-th rescaled copy survives. -/
lemma sum_shift_eq_single {N m : ℕ} (h : Fin (2 ^ N) → ℝ → E) (hh : ∀ k, h k ∈ Vg E m)
    (c : Fin (2 ^ N) → ℝ) (k : Fin (2 ^ N)) {t : ℝ}
    (ht : t ∈ Icc (((k : ℕ) : ℝ) / 2 ^ N) ((((k : ℕ) : ℝ) + 1) / 2 ^ N)) :
    ∑ k' : Fin (2 ^ N), c k' • h k' ((2 : ℝ) ^ N * t - ((k' : ℕ) : ℝ)) =
      c k • h k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ)) := by
  refine Finset.sum_eq_single k (fun k' _ hne => ?_) (fun hk => absurd (Finset.mem_univ k) hk)
  have hne' : (k' : ℕ) ≠ k := fun e => hne (Fin.ext e)
  rw [Vg_zero_of_le (hh k') (arg_out_of_ne ht hne'), smul_zero]

/-- The rescaled copies vanish at every dyadic node `j 2⁻ᴺ`. -/
lemma sum_shift_node {N m : ℕ} (h : Fin (2 ^ N) → ℝ → E) (hh : ∀ k, h k ∈ Vg E m) (c : ℝ)
    (j : ℤ) :
    ∑ k : Fin (2 ^ N), c • h k ((2 : ℝ) ^ N * ((j : ℝ) / 2 ^ N) - ((k : ℕ) : ℝ)) = 0 := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  refine Finset.sum_eq_zero fun k _ => ?_
  have e : (2 : ℝ) ^ N * ((j : ℝ) / 2 ^ N) - ((k : ℕ) : ℝ) = ((j - ((k : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e, Vg_zero_of_le (hh k), smul_zero]
  rcases le_or_gt (j - ((k : ℕ) : ℤ)) 0 with h0 | h0
  · left; exact_mod_cast h0
  · right
    have h1 : (1 : ℤ) ≤ j - ((k : ℕ) : ℤ) := h0
    exact_mod_cast h1

/-- A rescaled copy `t ↦ g(2ᴺ t − k)` of `g ∈ V_m(E)` lies in `V_{N+m}(E)`. -/
lemma shift_mem_Vg {N m : ℕ} {g : ℝ → E} (hg : g ∈ Vg E m) {k : ℕ} (hk : k < 2 ^ N) :
    (fun t : ℝ => g ((2 : ℝ) ^ N * t - k)) ∈ Vg E (N + m) := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hM : (0 : ℝ) < 2 ^ m := by positivity
  have hk' : (k : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_, ?_⟩
  · show g _ = 0
    exact Vg_zero_of_le hg (Or.inl (by simp))
  · show g _ = 0
    exact Vg_zero_of_le hg (Or.inr (by linarith))
  · intro x hx
    show g _ = 0
    apply Vg_zero_of_le hg
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · left; nlinarith
    · right; nlinarith
  · intro i hi
    -- the cell `[i 2⁻⁽ᴺ⁺ᵐ⁾, (i+1) 2⁻⁽ᴺ⁺ᵐ⁾]` seen through `y = 2ᴺ x − k`
    have hcell : ∀ x ∈ Icc ((i : ℝ) / 2 ^ (N + m)) (((i : ℝ) + 1) / 2 ^ (N + m)),
        (i : ℝ) ≤ (2 ^ N * x) * 2 ^ m ∧ (2 ^ N * x) * 2 ^ m ≤ (i : ℝ) + 1 := by
      intro x hx
      have h1 := hx.1
      have h2 := hx.2
      rw [div_le_iff₀ (by positivity), pow_add] at h1
      rw [le_div_iff₀ (by positivity), pow_add] at h2
      constructor <;> nlinarith
    by_cases h1 : i + 1 ≤ k * 2 ^ m
    · refine ⟨0, 0, fun x hx => ?_⟩
      simp only [smul_zero, add_zero]
      apply Vg_zero_of_le hg
      left
      obtain ⟨-, hx2⟩ := hcell x hx
      have h1' : (i : ℝ) + 1 ≤ k * 2 ^ m := by exact_mod_cast h1
      have : (2 ^ N * x - k) * 2 ^ m ≤ 0 := by nlinarith
      by_contra hcon
      nlinarith [mul_pos (not_le.1 hcon) hM]
    · by_cases h2 : (k + 1) * 2 ^ m ≤ i
      · refine ⟨0, 0, fun x hx => ?_⟩
        simp only [smul_zero, add_zero]
        apply Vg_zero_of_le hg
        right
        obtain ⟨hx1, -⟩ := hcell x hx
        have h2' : ((k : ℝ) + 1) * 2 ^ m ≤ i := by exact_mod_cast h2
        have : 0 ≤ (2 ^ N * x - k - 1) * 2 ^ m := by nlinarith
        by_contra hcon
        have hcon' := not_le.1 hcon
        nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (2 ^ N * x - k)) hM]
      · rw [not_le] at h1 h2
        obtain ⟨r, hr⟩ : ∃ r, i = k * 2 ^ m + r := ⟨i - k * 2 ^ m, by omega⟩
        have hrm : r < 2 ^ m := by
          have : (k + 1) * 2 ^ m = k * 2 ^ m + 2 ^ m := by ring
          omega
        obtain ⟨α, β, hab⟩ := hg.2.2.2 r hrm
        refine ⟨(2 : ℝ) ^ N • α, β - (k : ℝ) • α, fun x hx => ?_⟩
        obtain ⟨hx1, hx2⟩ := hcell x hx
        have hic : (i : ℝ) = k * 2 ^ m + r := by rw [hr]; push_cast; ring
        have hy : (2 : ℝ) ^ N * x - k ∈ Icc ((r : ℝ) / 2 ^ m) (((r : ℝ) + 1) / 2 ^ m) := by
          constructor
          · rw [div_le_iff₀ hM]; nlinarith
          · rw [le_div_iff₀ hM]; nlinarith
        show g _ = _
        rw [hab _ hy]
        module

/-- A finite sum of members of `V_M(E)` is in `V_M(E)`. -/
lemma sum_mem_Vg {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, f i ∈ Vg E M) : ∑ i ∈ s, f i ∈ Vg E M :=
  Finset.sum_induction f (· ∈ Vg E M) (fun _ _ ha hb => add_mem_Vg ha hb) (zero_mem_Vg M) hf

/-- The block path as a sum of functions. -/
lemma blockPath_eq_sum (b p : ℕ) (v : ℝ) (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) :
    blockPath b p v σ = ∑ j : Fin p, ∑ k : Fin (2 ^ (b * (j : ℕ))),
      (v * (2 : ℝ)⁻¹ ^ (b * (j : ℕ))) •
        (fun t : ℝ => σ j k ((2 : ℝ) ^ (b * (j : ℕ)) * t - ((k : ℕ) : ℝ))) := by
  funext t
  simp only [blockPath, Finset.sum_apply, Pi.smul_apply]

/-- SD (3.2), membership: the block path lies in `V_M(E)` as soon as every level `j` has
`b j + n ≤ M`. -/
lemma blockPath_mem (b p n M : ℕ) (v : ℝ) (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E))
    (hσ : ∀ j k, σ j k ∈ Vg E n) (hM : ∀ j : Fin p, b * (j : ℕ) + n ≤ M) :
    blockPath b p v σ ∈ Vg E M := by
  rw [blockPath_eq_sum]
  exact sum_mem_Vg _ _ fun j _ => sum_mem_Vg _ _ fun k _ =>
    smul_mem_Vg (Vg_mono (hM j) (shift_mem_Vg (hσ j k) k.2)) _

/-! ## The coarse interpolant of `A + glue` -/

lemma exists_cell (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ N ∧ x ∈ Icc ((k : ℝ) / 2 ^ N) (((k : ℝ) + 1) / 2 ^ N) := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · refine ⟨2 ^ N - 1, Nat.sub_lt (by positivity) one_pos, ?_⟩
    have e : ((2 ^ N - 1 : ℕ) : ℝ) = 2 ^ N - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]; norm_num
    rw [e, h1]
    constructor
    · rw [div_le_one hN]; linarith
    · rw [sub_add_cancel, div_self hN.ne']
  · have h0 : (0 : ℝ) ≤ 2 ^ N * x := mul_nonneg hN.le hx.1
    refine ⟨⌊(2 : ℝ) ^ N * x⌋₊, ?_, ?_, ?_⟩
    · have : ⌊(2 : ℝ) ^ N * x⌋₊ < ((2 ^ N : ℕ) : ℝ) := by
        refine lt_of_le_of_lt (Nat.floor_le h0) ?_
        push_cast; nlinarith
      exact_mod_cast this
    · rw [div_le_iff₀ hN]; have := Nat.floor_le h0; linarith
    · rw [le_div_iff₀ hN]; have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * x); linarith

lemma coarse_self {N : ℕ} {A : ℝ → E} (hA : A ∈ Vg E N) : coarse N A = A := by
  funext x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · obtain ⟨k, hk, hxk⟩ := exists_cell N hx
    rw [coarse_piece_nat N A k hxk, Vg_piece hA hk hxk]
    module
  · rw [(coarse_mem N hA.1 hA.2.1 hA.2.2.1).2.2.1 x hx, hA.2.2.1 x hx]

lemma coarse_congr {N : ℕ} {f g : ℝ → E}
    (h : ∀ j : ℤ, f ((j : ℝ) / 2 ^ N) = g ((j : ℝ) / 2 ^ N)) : coarse N f = coarse N g := by
  funext x
  have h2 := h (⌊(2 : ℝ) ^ N * x⌋ + 1)
  push_cast at h2
  simp only [coarse, h, h2]

/-- The fine pieces of `A + glue` are the glued profiles. -/
lemma fine_add_glue {N m : ℕ} {A : ℝ → E} (hA : A ∈ Vg E N) (g : Fin (2 ^ N) → ℝ → E)
    (hg : ∀ k, g k ∈ Vg E m) (c : ℝ) (k : Fin (2 ^ N)) :
    fine N (fun t => A t + ∑ k' : Fin (2 ^ N),
      (c * (2 : ℝ)⁻¹ ^ N) • g k' ((2 : ℝ) ^ N * t - ((k' : ℕ) : ℝ))) (k : ℕ) = c • g k := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  funext t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hle : ((k : ℕ) : ℝ) / 2 ^ N ≤ (((k : ℕ) : ℝ) + 1) / 2 ^ N := by gcongr; linarith
    have hx : (((k : ℕ) : ℝ) + t) / 2 ^ N ∈
        Icc (((k : ℕ) : ℝ) / 2 ^ N) ((((k : ℕ) : ℝ) + 1) / 2 ^ N) :=
      ⟨by gcongr; linarith [ht.1], by gcongr; linarith [ht.2]⟩
    have e : (2 : ℝ) ^ N * ((((k : ℕ) : ℝ) + t) / 2 ^ N) - ((k : ℕ) : ℝ) = t := by
      field_simp; ring
    have e0 : (2 : ℝ) ^ N * (((k : ℕ) : ℝ) / 2 ^ N) - ((k : ℕ) : ℝ) = 0 := by
      field_simp; ring
    have e1 : (2 : ℝ) ^ N * ((((k : ℕ) : ℝ) + 1) / 2 ^ N) - ((k : ℕ) : ℝ) = 1 := by
      field_simp; ring
    have hc : (2 : ℝ) ^ N * (c * (2 : ℝ)⁻¹ ^ N) = c := by
      rw [inv_pow]; field_simp
    simp only [fine, ht, ↓reduceIte]
    rw [sum_shift_eq_single g hg (fun _ => c * (2 : ℝ)⁻¹ ^ N) k hx,
      sum_shift_eq_single g hg (fun _ => c * (2 : ℝ)⁻¹ ^ N) k (left_mem_Icc.2 hle),
      sum_shift_eq_single g hg (fun _ => c * (2 : ℝ)⁻¹ ^ N) k (right_mem_Icc.2 hle),
      e, e0, e1, (hg k).1, (hg k).2.1, Vg_piece hA k.2 hx, e]
    simp only [smul_zero, add_zero]
    have hX : ((A (((k : ℕ) : ℝ) / 2 ^ N) + t • (A ((((k : ℕ) : ℝ) + 1) / 2 ^ N) -
        A (((k : ℕ) : ℝ) / 2 ^ N))) + (c * (2 : ℝ)⁻¹ ^ N) • g k t) -
        ((1 - t) • A (((k : ℕ) : ℝ) / 2 ^ N) + t • A ((((k : ℕ) : ℝ) + 1) / 2 ^ N)) =
        (c * (2 : ℝ)⁻¹ ^ N) • g k t := by
      module
    rw [hX, smul_smul, hc]
    rfl
  · simp only [fine, ht, ↓reduceIte, Pi.smul_apply]
    rw [(hg k).2.2.1 t ht, smul_zero]

end Normed

/-! ## Energy orthogonality (SD Prop 4.1 proof, l. 783–787) -/

section Inner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gluing rescaled copies of `g k ∈ V_m(E)` on the cells of `A ∈ V_N(E)` adds their energies:
`E(A + Σₖ c 2⁻ᴺ g_k(2ᴺ · − k)) = E(A) + c² Σₖ 2⁻ᴺ E(g_k)`. The cross terms vanish because every
cell of mesh `2⁻ᴺ` lies inside an affine piece of `A`. -/
lemma energy_add_glue {N m : ℕ} {A : ℝ → E} (hA : A ∈ Vg E N) (g : Fin (2 ^ N) → ℝ → E)
    (hg : ∀ k, g k ∈ Vg E m) (c : ℝ) :
    energy (fun t => A t + ∑ k : Fin (2 ^ N),
      (c * (2 : ℝ)⁻¹ ^ N) • g k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))) =
      energy A + c ^ 2 * ∑ k : Fin (2 ^ N), (2 : ℝ)⁻¹ ^ N * energy (g k) := by
  have hG : (fun t => ∑ k : Fin (2 ^ N),
      (c * (2 : ℝ)⁻¹ ^ N) • g k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))) ∈ Vg E (N + m) := by
    have e : (fun t => ∑ k : Fin (2 ^ N),
        (c * (2 : ℝ)⁻¹ ^ N) • g k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))) =
        ∑ k : Fin (2 ^ N), (c * (2 : ℝ)⁻¹ ^ N) •
          (fun t => g k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))) := by
      funext t; simp only [Finset.sum_apply, Pi.smul_apply]
    rw [e]
    exact sum_mem_Vg _ _ fun k _ => smul_mem_Vg (shift_mem_Vg (hg k) k.2) _
  set f : ℝ → E := fun t => A t + ∑ k : Fin (2 ^ N),
      (c * (2 : ℝ)⁻¹ ^ N) • g k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ)) with hf_def
  have hf : f ∈ Vg E (N + m) := add_mem_Vg (Vg_mono (Nat.le_add_right N m) hA) hG
  rw [energy_decomp (n := N) (m := m) hf]
  have hcoarse : coarse N f = A := by
    rw [coarse_congr (g := A), coarse_self hA]
    intro j
    simp only [hf_def, sum_shift_node g hg _ j, add_zero]
  rw [hcoarse, Finset.sum_range (fun k => 1 / (2 : ℝ) ^ N * energy (fine N f k))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hf_def, fine_add_glue hA g hg c k, energy_smul (hg k) c, one_div, inv_pow]
  ring

/-- Peeling off the finest level of a block path. -/
lemma blockPath_succ (b p : ℕ) (v : ℝ)
    (σ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) :
    blockPath b (p + 1) v σ = fun t => blockPath b p v (fun j => σ (Fin.castSucc j)) t +
      ∑ k : Fin (2 ^ (b * p)), (v * (2 : ℝ)⁻¹ ^ (b * p)) •
        σ (Fin.last p) k ((2 : ℝ) ^ (b * p) * t - ((k : ℕ) : ℝ)) := by
  funext t
  simp only [blockPath]
  rw [Fin.sum_univ_castSucc]
  rfl

/-- SD Prop 4.1, energy orthogonality: for `n ≤ b` the block path's energy is the weighted sum of
the block energies. -/
theorem energy_blockPath (n b p : ℕ) (hbn : n ≤ b) (v : ℝ)
    (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) (hσ : ∀ j k, σ j k ∈ Vg E n) :
    energy (blockPath b p v σ) =
      v ^ 2 * ∑ j : Fin p, ∑ k, (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * energy (σ j k) := by
  induction p with
  | zero =>
    have : blockPath b 0 v σ = 0 := by funext t; simp [blockPath]
    simp [this, energy_zero]
  | succ p ih =>
    have hA : blockPath b p v (fun j => σ (Fin.castSucc j)) ∈ Vg E (b * p) := by
      refine blockPath_mem b p n (b * p) v _ (fun j k => hσ _ _) fun j => ?_
      calc b * (j : ℕ) + n ≤ b * (j : ℕ) + b := by omega
        _ = b * ((j : ℕ) + 1) := by ring
        _ ≤ b * p := Nat.mul_le_mul_left b j.2
    rw [blockPath_succ, energy_add_glue (N := b * p) (m := n) hA (σ (Fin.last p))
      (fun k => hσ (Fin.last p) k) v, ih (fun j => σ j.castSucc) (fun j k => hσ _ _),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

end Inner

/-! ## Top-down recursion: the root and its `2ᵇ` sub-arrays (SD l. 562, tree grouping) -/

lemma lt_mul_of_lt_lt {k₁ k₂ m q : ℕ} (h1 : k₁ < m) (h2 : k₂ < q) : k₁ * q + k₂ < m * q :=
  calc k₁ * q + k₂ < k₁ * q + q := by omega
    _ = (k₁ + 1) * q := by ring
    _ ≤ m * q := Nat.mul_le_mul_right q h1

lemma pow_mul_succ (b j : ℕ) : 2 ^ (b * (j + 1)) = 2 ^ b * 2 ^ (b * j) := by
  rw [mul_add, mul_one, pow_add, mul_comm]

/-- Reindexing `Fin (m q)` as `Fin m × Fin q`, row-major. -/
lemma sum_fin_mul {M : Type*} [AddCommMonoid M] {N m q : ℕ} (hN : N = m * q) (h : Fin N → M) :
    ∑ k : Fin N, h k = ∑ k₁ : Fin m, ∑ k₂ : Fin q,
      h ⟨(k₁ : ℕ) * q + k₂, by rw [hN]; exact lt_mul_of_lt_lt k₁.2 k₂.2⟩ := by
  subst hN
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun x => ?_).symm
  congr 1
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- The sub-array below the `k₁`-th child of the root cell: level `j` of the child is level
`j + 1` of the parent, cell `k₁ 2^{bj} + k₂`. -/
def subArr {α : Type*} (b p : ℕ) (σ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → α)
    (k₁ : Fin (2 ^ b)) : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → α :=
  fun j k₂ => σ j.succ ⟨(k₁ : ℕ) * 2 ^ (b * (j : ℕ)) + k₂, by
    rw [Fin.val_succ, pow_mul_succ]; exact lt_mul_of_lt_lt k₁.2 k₂.2⟩

/-- The root cell (level `0`, the whole interval). -/
def root {α : Type*} (b p : ℕ) (σ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → α) : α :=
  σ 0 ⟨0, by positivity⟩

/-- Sums over all cells of a depth-`(p+1)` array split into the root and the `2ᵇ` sub-arrays. -/
lemma sum_levels_succ {M : Type*} [AddCommMonoid M] (b p : ℕ)
    (F : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → M) :
    ∑ j : Fin (p + 1), ∑ k, F j k = root b p F +
      ∑ j : Fin p, ∑ k₁ : Fin (2 ^ b), ∑ k₂ : Fin (2 ^ (b * (j : ℕ))), subArr b p F k₁ j k₂ := by
  rw [Fin.sum_univ_succ]
  congr 1
  · refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun k _ hk => ?_
    exfalso
    apply hk
    ext
    have := k.2
    simp only [Fin.val_zero, mul_zero, pow_zero] at this
    simp only
    omega
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact sum_fin_mul (by rw [Fin.val_succ, pow_mul_succ]) _

section Normed2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- SD (3.2), self-similarity: `X_σ = v σ_root + Σ_{k₁} 2⁻ᵇ X_{σ^{(k₁)}}(2ᵇ · − k₁)`. -/
lemma blockPath_top (b p : ℕ) (v : ℝ)
    (σ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) (t : ℝ) :
    blockPath b (p + 1) v σ t = v • root b p σ t + ∑ k₁ : Fin (2 ^ b),
      (2 : ℝ)⁻¹ ^ b • blockPath b p v (subArr b p σ k₁) ((2 : ℝ) ^ b * t - ((k₁ : ℕ) : ℝ)) := by
  simp only [blockPath]
  rw [sum_levels_succ b p (fun j k => (v * (2 : ℝ)⁻¹ ^ (b * (j : ℕ))) •
    σ j k ((2 : ℝ) ^ (b * (j : ℕ)) * t - ((k : ℕ) : ℝ)))]
  congr 1
  · simp [root]
  · simp only [Finset.smul_sum, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [subArr, Fin.val_succ]
    congr 1
    · rw [mul_add, mul_one, pow_add]; ring
    · congr 1
      push_cast
      rw [mul_add, mul_one, pow_add]
      ring

/-- The weighted block mass `Σ_I ℓ_I² ‖f_I − g_I‖₁` of two label arrays (the left side of (3.3)). -/
def mass (b p : ℕ) (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) : ℝ :=
  ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 * l1 (σ j k) (τ j k)

omit [NormedSpace ℝ E] in
lemma mass_succ (b p : ℕ) (σ τ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) :
    mass b (p + 1) σ τ = l1 (root b p σ) (root b p τ) +
      ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b), mass b p (subArr b p σ k₁) (subArr b p τ k₁) := by
  unfold mass
  rw [sum_levels_succ b p (fun j k => ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 * l1 (σ j k) (τ j k))]
  congr 1
  · simp [root]
  · simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [subArr, Fin.val_succ]
    have e : (2 : ℝ)⁻¹ ^ (b * ((j : ℕ) + 1)) = (2 : ℝ)⁻¹ ^ b * (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [e]
    ring

omit [NormedSpace ℝ E] in
lemma l1_nonneg (f g : ℝ → E) : 0 ≤ l1 f g :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

omit [NormedSpace ℝ E] in
lemma l1_self (f : ℝ → E) : l1 f f = 0 := by
  simp [l1]

/-- `L¹` mass of disjointly supported rescaled copies: `∫₀¹ ‖Σₖ c h_k(2ᴺ t − k)‖ dt =
|c| 2⁻ᴺ Σₖ ∫₀¹ ‖h_k‖`. -/
lemma integral_norm_sum_shift {N m : ℕ} (h : Fin (2 ^ N) → ℝ → E) (hh : ∀ k, h k ∈ Vg E m)
    (c : ℝ) :
    ∫ t in (0 : ℝ)..1, ‖∑ k : Fin (2 ^ N), c • h k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))‖ =
      |c| * (2 : ℝ)⁻¹ ^ N * ∑ k : Fin (2 ^ N), ∫ y in (0 : ℝ)..1, ‖h k y‖ := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have hcont : Continuous fun t : ℝ =>
      ‖∑ k : Fin (2 ^ N), c • h k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))‖ := by
    refine (continuous_finsetSum _ fun k _ => ?_).norm
    exact ((Vg_continuous (hh k)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).const_smul c
  set a : ℕ → ℝ := fun i => (i : ℝ) / 2 ^ N with ha
  have split := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a)
    (n := 2 ^ N)
    (f := fun t : ℝ => ‖∑ k : Fin (2 ^ N), c • h k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))‖)
    (fun i _ => hcont.intervalIntegrable _ _)
  have h0 : a 0 = 0 := by simp [ha]
  have h1 : a (2 ^ N) = 1 := by simp [ha, hN.ne']
  rw [h0, h1] at split
  rw [← split, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : a k ≤ a (k + 1) := by simp only [ha]; gcongr; linarith
  rw [intervalIntegral.integral_congr
    (g := fun t => |c| * ‖h k ((2 : ℝ) ^ N * t - ((k : ℕ) : ℝ))‖) ?_]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (fun y => ‖h k y‖) hN.ne' ((k : ℕ) : ℝ)]
    have e1 : (2 : ℝ) ^ N * a k - ((k : ℕ) : ℝ) = 0 := by simp only [ha]; field_simp; ring
    have e2 : (2 : ℝ) ^ N * a (k + 1) - ((k : ℕ) : ℝ) = 1 := by
      simp only [ha]; push_cast; field_simp; ring
    rw [e1, e2, smul_eq_mul, inv_pow]
    ring
  · intro t ht
    rw [uIcc_of_le hle] at ht
    have ht' : t ∈ Icc (((k : ℕ) : ℝ) / 2 ^ N) ((((k : ℕ) : ℝ) + 1) / 2 ^ N) := by
      simpa [ha] using ht
    simp only
    rw [sum_shift_eq_single h hh (fun _ => c) k ht', norm_smul, Real.norm_eq_abs]

lemma blockPath_mem_top (b p n : ℕ) (v : ℝ)
    (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) (hσ : ∀ j k, σ j k ∈ Vg E n) :
    blockPath b p v σ ∈ Vg E (b * p + n) :=
  blockPath_mem b p n _ v σ hσ fun j => by
    have := Nat.mul_le_mul_left b j.2.le
    omega

/-- SD (3.3), tree grouping at the root: with `A` the root difference and `S` the rescaled
sub-array differences, `A − S ≤ ‖X_σ − X_τ‖₁ ≤ A + S`, and `‖X_σ − X_τ‖₁ = S` if the roots agree. -/
lemma l1_top (b p n : ℕ) (σ τ : (j : Fin (p + 1)) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E))
    (hσ : ∀ j k, σ j k ∈ Vg E n) (hτ : ∀ j k, τ j k ∈ Vg E n) :
    l1 (root b p σ) (root b p τ) - ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
        l1 (blockPath b p 1 (subArr b p σ k₁)) (blockPath b p 1 (subArr b p τ k₁)) ≤
      l1 (blockPath b (p + 1) 1 σ) (blockPath b (p + 1) 1 τ) ∧
    l1 (blockPath b (p + 1) 1 σ) (blockPath b (p + 1) 1 τ) ≤
      l1 (root b p σ) (root b p τ) + ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
        l1 (blockPath b p 1 (subArr b p σ k₁)) (blockPath b p 1 (subArr b p τ k₁)) ∧
    (root b p σ = root b p τ →
      l1 (blockPath b (p + 1) 1 σ) (blockPath b (p + 1) 1 τ) = ((2 : ℝ)⁻¹ ^ b) ^ 2 *
        ∑ k₁ : Fin (2 ^ b),
          l1 (blockPath b p 1 (subArr b p σ k₁)) (blockPath b p 1 (subArr b p τ k₁))) := by
  set Δ : Fin (2 ^ b) → ℝ → E := fun k₁ s =>
    blockPath b p 1 (subArr b p σ k₁) s - blockPath b p 1 (subArr b p τ k₁) s with hΔ
  have hΔmem : ∀ k₁, Δ k₁ ∈ Vg E (b * p + n) := fun k₁ =>
    sub_mem_Vg (blockPath_mem_top b p n 1 _ fun j k => hσ _ _)
      (blockPath_mem_top b p n 1 _ fun j k => hτ _ _)
  set G : ℝ → E := fun t =>
    ∑ k₁ : Fin (2 ^ b), (2 : ℝ)⁻¹ ^ b • Δ k₁ ((2 : ℝ) ^ b * t - ((k₁ : ℕ) : ℝ)) with hGdef
  set R : ℝ → E := fun t => root b p σ t - root b p τ t with hR
  have hdiff : ∀ t, blockPath b (p + 1) 1 σ t - blockPath b (p + 1) 1 τ t = R t + G t := by
    intro t
    rw [blockPath_top, blockPath_top, one_smul, one_smul]
    simp only [hR, hGdef, hΔ, smul_sub, Finset.sum_sub_distrib]
    abel
  have hGc : Continuous G :=
    continuous_finsetSum _ fun k₁ _ => ((Vg_continuous (hΔmem k₁)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).const_smul _
  have hRc : Continuous R :=
    (Vg_continuous (hσ 0 ⟨0, by positivity⟩)).sub (Vg_continuous (hτ 0 ⟨0, by positivity⟩))
  have hS : ∫ t in (0 : ℝ)..1, ‖G t‖ = ((2 : ℝ)⁻¹ ^ b) ^ 2 * ∑ k₁ : Fin (2 ^ b),
      l1 (blockPath b p 1 (subArr b p σ k₁)) (blockPath b p 1 (subArr b p τ k₁)) := by
    rw [hGdef, integral_norm_sum_shift Δ hΔmem, abs_of_pos (by positivity)]
    simp only [l1, hΔ]
    ring
  have hA : ∫ t in (0 : ℝ)..1, ‖R t‖ = l1 (root b p σ) (root b p τ) := rfl
  have hl1 : l1 (blockPath b (p + 1) 1 σ) (blockPath b (p + 1) 1 τ) =
      ∫ t in (0 : ℝ)..1, ‖R t + G t‖ := by
    unfold l1
    exact intervalIntegral.integral_congr fun t _ => by simp only [hdiff]
  have iR : IntervalIntegrable (fun t => ‖R t‖) volume 0 1 := hRc.norm.intervalIntegrable _ _
  have iG : IntervalIntegrable (fun t => ‖G t‖) volume 0 1 := hGc.norm.intervalIntegrable _ _
  have iRG : IntervalIntegrable (fun t => ‖R t + G t‖) volume 0 1 :=
    (hRc.add hGc).norm.intervalIntegrable _ _
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [hl1, ← hA, ← hS, ← intervalIntegral.integral_sub iR iG]
    refine intervalIntegral.integral_mono_on zero_le_one (iR.sub iG) iRG fun t _ => ?_
    have := norm_add_le (R t + G t) (-G t)
    rw [add_neg_cancel_right, norm_neg] at this
    linarith
  · rw [hl1, ← hA, ← hS, ← intervalIntegral.integral_add iR iG]
    exact intervalIntegral.integral_mono_on zero_le_one iRG (iR.add iG)
      fun t _ => norm_add_le _ _
  · rw [hl1, ← hS]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hR, h0, sub_self, zero_add]

/-- Triangle inequality for block paths: `‖X_σ − X_τ‖₁ ≤ Σ_I ℓ_I² ‖f_I − g_I‖₁`. -/
lemma l1_le_mass (b n : ℕ) : ∀ (p : ℕ) (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)),
    (∀ j k, σ j k ∈ Vg E n) → (∀ j k, τ j k ∈ Vg E n) →
    l1 (blockPath b p 1 σ) (blockPath b p 1 τ) ≤ mass b p σ τ
  | 0, σ, τ, _, _ => by simp [l1, blockPath, mass]
  | p + 1, σ, τ, hσ, hτ => by
    obtain ⟨-, hup, -⟩ := l1_top b p n σ τ hσ hτ
    rw [mass_succ]
    refine hup.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ =>
      l1_le_mass b n p (subArr b p σ k₁) (subArr b p τ k₁) (fun j k => hσ _ _)
        (fun j k => hτ _ _)) (sq_nonneg _)))

lemma two_inv_pow_lt_one {b : ℕ} (hb : 1 ≤ b) : (2 : ℝ)⁻¹ ^ b < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

omit [NormedSpace ℝ E] in
/-- SD (3.3), descendant bound: the total block mass is at most `D_F Σ_{h ≥ 0} rʰ = D/(1 − r)`. -/
lemma mass_le (b : ℕ) (hb : 1 ≤ b) (D : ℝ) (hD0 : 0 ≤ D) :
    ∀ (p : ℕ) (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)),
    (∀ j k, l1 (σ j k) (τ j k) ≤ D) → mass b p σ τ ≤ D / (1 - (2 : ℝ)⁻¹ ^ b)
  | 0, σ, τ, _ => by
    have := two_inv_pow_lt_one hb
    simp only [mass, Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg hD0 (by linarith)
  | p + 1, σ, τ, hD => by
    have hρ1 := two_inv_pow_lt_one hb
    have hρ : ((2 : ℝ)⁻¹ ^ b) ^ 2 * (2 : ℝ) ^ b = (2 : ℝ)⁻¹ ^ b := by
      rw [sq, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
    rw [mass_succ]
    have hsum : ∑ k₁ : Fin (2 ^ b), mass b p (subArr b p σ k₁) (subArr b p τ k₁) ≤
        (2 : ℝ) ^ b * (D / (1 - (2 : ℝ)⁻¹ ^ b)) := by
      refine (Finset.sum_le_sum fun k₁ _ =>
        mass_le b hb D hD0 p (subArr b p σ k₁) (subArr b p τ k₁) fun j k => hD _ _).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    calc l1 (root b p σ) (root b p τ) + ((2 : ℝ)⁻¹ ^ b) ^ 2 *
          ∑ k₁ : Fin (2 ^ b), mass b p (subArr b p σ k₁) (subArr b p τ k₁)
        ≤ D + ((2 : ℝ)⁻¹ ^ b) ^ 2 * ((2 : ℝ) ^ b * (D / (1 - (2 : ℝ)⁻¹ ^ b))) :=
          add_le_add (hD 0 ⟨0, by positivity⟩) (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = D / (1 - (2 : ℝ)⁻¹ ^ b) := by
          have hne : 1 - (2 : ℝ)⁻¹ ^ b ≠ 0 := (by linarith : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ b).ne'
          rw [← mul_assoc, hρ]
          generalize (2 : ℝ)⁻¹ ^ b = ρ at hne ⊢
          field_simp
          ring

/-- SD (3.3) for label arrays satisfying the separation `a ≤ ‖f − g‖₁` (`f ≠ g`) and the
diameter bound `‖f − g‖₁ ≤ D`: `c Σ_I ℓ_I² ‖f_I − g_I‖₁ ≤ ‖X_σ − X_τ‖₁`,
`c = (1 − θ)/(1 + θ)`, `θ = D r/(a(1 − r))`, `r = 2⁻ᵇ`. -/
lemma mass_le_l1 (b n : ℕ) (hb : 1 ≤ b) (a D : ℝ) (ha : 0 < a) :
    ∀ (p : ℕ) (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)),
    (∀ j k, σ j k ∈ Vg E n) → (∀ j k, τ j k ∈ Vg E n) →
    (∀ j k, σ j k ≠ τ j k → a ≤ l1 (σ j k) (τ j k)) → (∀ j k, l1 (σ j k) (τ j k) ≤ D) →
    (1 - D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b))) /
        (1 + D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b))) * mass b p σ τ ≤
      l1 (blockPath b p 1 σ) (blockPath b p 1 τ)
  | 0, σ, τ, _, _, _, _ => by simp [mass, l1, blockPath]
  | p + 1, σ, τ, hσ, hτ, hsep, hD => by
    obtain ⟨hlow, -, heq⟩ := l1_top b p n σ τ hσ hτ
    rw [mass_succ]
    by_cases h0 : root b p σ = root b p τ
    · rw [heq h0, h0, l1_self, zero_add, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ => ?_) (by positivity)
      exact mass_le_l1 b n hb a D ha p (subArr b p σ k₁) (subArr b p τ k₁) (fun j k => hσ _ _)
        (fun j k => hτ _ _)
        (fun j k => hsep _ _) (fun j k => hD _ _)
    · set ρ : ℝ := (2 : ℝ)⁻¹ ^ b with hρdef
      have hρ1 : ρ < 1 := two_inv_pow_lt_one hb
      have hρ0 : 0 < ρ := by positivity
      have hA : a ≤ l1 (root b p σ) (root b p τ) := hsep 0 ⟨0, by positivity⟩ h0
      have hDa : a ≤ D := hA.trans (hD 0 ⟨0, by positivity⟩)
      set θ : ℝ := D * ρ / (a * (1 - ρ)) with hθdef
      have hθ0 : 0 ≤ θ :=
        div_nonneg (mul_nonneg (by linarith) hρ0.le) (mul_pos ha (by linarith)).le
      have hθa : θ * a = ρ * (D / (1 - ρ)) := by
        rw [hθdef]
        field_simp
      have hρ2 : ρ ^ 2 * (2 : ℝ) ^ b = ρ := by
        rw [hρdef, sq, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one]
      set S' : ℝ := ρ ^ 2 * ∑ k₁ : Fin (2 ^ b), mass b p (subArr b p σ k₁) (subArr b p τ k₁)
        with hS'def
      have hS'θ : S' ≤ θ * l1 (root b p σ) (root b p τ) := by
        have hsum : ∑ k₁ : Fin (2 ^ b), mass b p (subArr b p σ k₁) (subArr b p τ k₁) ≤
            (2 : ℝ) ^ b * (D / (1 - ρ)) := by
          refine (Finset.sum_le_sum fun k₁ _ =>
            mass_le b hb D (by linarith) p (subArr b p σ k₁) (subArr b p τ k₁)
              fun j k => hD _ _).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        calc S' ≤ ρ ^ 2 * ((2 : ℝ) ^ b * (D / (1 - ρ))) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = θ * a := by rw [← mul_assoc, hρ2, hθa]
          _ ≤ θ * l1 (root b p σ) (root b p τ) := mul_le_mul_of_nonneg_left hA hθ0
      have hS'up : ρ ^ 2 * ∑ k₁ : Fin (2 ^ b),
          l1 (blockPath b p 1 (subArr b p σ k₁)) (blockPath b p 1 (subArr b p τ k₁)) ≤ S' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ =>
          l1_le_mass b n p (subArr b p σ k₁) (subArr b p τ k₁) (fun j k => hσ _ _)
            (fun j k => hτ _ _)) (sq_nonneg _)
      have key : (1 - θ) / (1 + θ) * (l1 (root b p σ) (root b p τ) + S') ≤
          l1 (root b p σ) (root b p τ) - S' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      exact key.trans (by linarith)

/-- Scaling of block paths in the amplitude: `X^v_σ = v X^1_σ`. -/
lemma blockPath_smul (b p : ℕ) (v : ℝ) (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E)) :
    blockPath b p v σ = v • blockPath b p 1 σ := by
  funext t
  simp only [blockPath, Pi.smul_apply, Finset.smul_sum, smul_smul, one_mul]

lemma l1_smul (v : ℝ) (f g : ℝ → E) : l1 (v • f) (v • g) = |v| * l1 f g := by
  unfold l1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]

end Normed2

end LA

/-! ## Headlines -/

set_option linter.unusedVariables false in
/-- **SD (3.2) and the energy orthogonality of SD Prop 4.1** (packet P-LS-LA, probe statement):
for labels in `V_n(E)` and `n ≤ b`, the block path lies in `V_{b(p−1)+n}(E)` and its energy is
`v² Σ_I ℓ_I E(f_I)`. -/
theorem P_LA_blockPath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n b p : ℕ) (hbn : n ≤ b)
    (hp : 1 ≤ p) (v : ℝ) (σ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → (ℝ → E))
    (hσ : ∀ j k, σ j k ∈ Vg E n) :
    blockPath b p v σ ∈ Vg E (b * (p - 1) + n) ∧
      energy (blockPath b p v σ) = v ^ 2 * ∑ j : Fin p, ∑ k, (2 : ℝ)⁻¹ ^ (b * (j : ℕ)) * energy (σ j k) := by
  refine ⟨LA.blockPath_mem b p n _ v σ hσ fun j => ?_, LA.energy_blockPath n b p hbn v σ hσ⟩
  have : (j : ℕ) ≤ p - 1 := by have := j.2; omega
  have := Nat.mul_le_mul_left b this
  omega

/-- **SD (3.3)** (the `L¹` tree comparison, exported for P4 and LB1): if distinct members of `F`
are `a`-separated in `L¹` and `D` bounds all `L¹` distances, then `F` is block separated with
`c = (1 − θ)/(1 + θ)`, `θ = D 2⁻ᵇ/(a(1 − 2⁻ᵇ))`. Neither `θ < 1` nor `n ≤ b` is needed. -/
theorem l1_blockPath_ge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (F : Finset (Vg E n)) (b : ℕ) (hb : 1 ≤ b) (a D : ℝ) (ha : 0 < a)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → a ≤ l1 (f : ℝ → E) g)
    (hdiam : ∀ f ∈ F, ∀ g ∈ F, l1 (f : ℝ → E) g ≤ D) :
    BlockSeparated F b ((1 - D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b))) /
      (1 + D * (2 : ℝ)⁻¹ ^ b / (a * (1 - (2 : ℝ)⁻¹ ^ b)))) := by
  intro p σ τ
  refine LA.mass_le_l1 b n hb a D ha p (fun j k => (σ j k : ℝ → E)) (fun j k => (τ j k : ℝ → E))
    (fun j k => (σ j k : Vg E n).2) (fun j k => (τ j k : Vg E n).2) (fun j k hne => ?_)
    (fun j k => hdiam _ (σ j k).2 _ (τ j k).2)
  refine hsep _ (σ j k).2 _ (τ j k).2 fun h => hne ?_
  rw [h]

/-- (3.3) at amplitude `v`: block separation scales to `c |v| Σ_I ℓ_I² ‖f_I − g_I‖₁ ≤
‖X^v_σ − X^v_τ‖₁`. -/
theorem l1_blockPath_ge_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {F : Finset (Vg E n)} {b : ℕ} {c : ℝ} (hsep : BlockSeparated F b c) (p : ℕ) (v : ℝ)
    (σ τ : (j : Fin p) → Fin (2 ^ (b * (j : ℕ))) → F) :
    c * |v| * ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 * l1 (σ j k : ℝ → E) (τ j k) ≤
      l1 (blockPath b p v fun j k => (σ j k : ℝ → E)) (blockPath b p v fun j k => (τ j k : ℝ → E)) := by
  rw [LA.blockPath_smul b p v, LA.blockPath_smul b p v, LA.l1_smul]
  calc c * |v| * ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 * l1 (σ j k : ℝ → E) (τ j k)
      = |v| * (c * ∑ j : Fin p, ∑ k, ((2 : ℝ)⁻¹ ^ (b * (j : ℕ))) ^ 2 *
          l1 (σ j k : ℝ → E) (τ j k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsep p σ τ) (abs_nonneg v)

end LFPPSmallDisorder
