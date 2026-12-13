import LFPPSmallDisorder.Asym.Nodal
import LFPPSmallDisorder.Asym.Evaluation
import LFPPSmallDisorder.Defs.Periodic
import HigherDimLFPP.Var.Ag

/-!
# P5e — The embedding (5.17) and SD Proposition 5.1

Packet P-LS-P5e of `planning/PACKETS-LS.md`.  Nodes: `SD:eq5.17#parameters`, `SD:eq5.17#near-maximizer`,
`SD:eq5.17#cyclic-cut`, `SD:eq5.17#connectors`, `SD:eq5.17#energy-accounting`, `SD:eq5.17`, `SD:prop5.1`,
`SD:prop5.1#nodal-lower` (SD l. 874–877, 1055–1098; LS-PROOFS-45 P45-5.5a–b).

* `nodeInterp n y` is the piecewise linear path of `V_n` with node values `y`; `pathNodes p u c` are the
  node values of the embedded path: a linear connector from `0` to `u_c` on `p` mesh steps, the loop `u`
  read from the cut `c` on `M` steps, a linear connector back to `0` on `p` steps (`2p + M = 2ⁿ`).
* `gEM_per_le_Seps` (SD (5.17), finite-family form, the SIMPLER route of LS-PROOFS-45 P45-5.5a): for
  each cut the nodal increments dominate the periodic ones (Sudakov–Fernique; the connector nodes only
  add nonnegative terms), the energy of the embedded path is the periodic energy plus `|u_c|²/δ`, and
  averaging the drift over the `M` cuts (`E max` of an average ≤ average of `E max`) the mass term
  `µ₀ h/2 Σ|u_j|²` pays for the connectors.  No random cut, measurable maximizer or environment rotation.
* `Seps_le_explicit`: P5a's bound (5.5) with the explicit trapezoid constant `√(π/2)/ε`
  (`P_P5a_Seps_le` only gives `∃ L` for each `ε`, which is not uniform in `n` when `ε = n 2⁻ⁿ`).
* `P_P5e_prop51_of`: SD Proposition 5.1 in the eventual form of the probe, from P5c (landed) and the
  probe statement of H8 as a hypothesis (early start; H8's unconditional headline is not in the tree).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg energy gCov A)
open LQGDimension (gaussianExpectedMax vecExpectedMax PSDOn)

namespace P5e

section Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise linear interpolant on the dyadic mesh `2⁻ⁿ` of node values `y : ℕ → E`. -/
def nodeInterp (n : ℕ) (y : ℕ → E) (x : ℝ) : E :=
  if x ∈ Icc (0 : ℝ) 1 then
    y ⌊(2 : ℝ) ^ n * x⌋₊ + ((2 : ℝ) ^ n * x - ⌊(2 : ℝ) ^ n * x⌋₊) •
      (y (⌊(2 : ℝ) ^ n * x⌋₊ + 1) - y ⌊(2 : ℝ) ^ n * x⌋₊)
  else 0

lemma nodeInterp_node (n : ℕ) (y : ℕ → E) {j : ℕ} (hj : j ≤ 2 ^ n) :
    nodeInterp n y ((j : ℝ) / 2 ^ n) = y j := by
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  have hj' : (j : ℝ) ≤ 2 ^ n := by exact_mod_cast hj
  have hmem : (j : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hL).2 hj'⟩
  have e : (2 : ℝ) ^ n * ((j : ℝ) / 2 ^ n) = j := by field_simp
  simp only [nodeInterp, hmem, ↓reduceIte, e, Nat.floor_natCast, sub_self, zero_smul, add_zero]

lemma nodeInterp_cell (n : ℕ) (y : ℕ → E) {k : ℕ} (hk : k < 2 ^ n) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)) :
    nodeInterp n y x = y k + ((2 : ℝ) ^ n * x - k) • (y (k + 1) - y k) := by
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
  have h1 : (k : ℝ) ≤ 2 ^ n * x := by
    have := hx.1; rw [div_le_iff₀ hL] at this; linarith
  have h2 : 2 ^ n * x ≤ (k : ℝ) + 1 := by
    have := hx.2; rw [le_div_iff₀ hL] at this; linarith
  have hmem : x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have : (0 : ℝ) ≤ 2 ^ n * x := le_trans (Nat.cast_nonneg k) h1
      exact nonneg_of_mul_nonneg_right (by linarith) hL
    · have : 2 ^ n * x ≤ 2 ^ n * 1 := by linarith
      exact le_of_mul_le_mul_left this hL
  simp only [nodeInterp, hmem, ↓reduceIte]
  rcases eq_or_lt_of_le h2 with h2 | h2
  · have hfl : ⌊(2 : ℝ) ^ n * x⌋₊ = k + 1 := by
      rw [h2]; exact_mod_cast Nat.floor_natCast (k + 1)
    rw [hfl, h2]
    push_cast
    simp only [sub_self, zero_smul, add_zero, add_sub_cancel_left, one_smul]
    abel
  · have hfl : ⌊(2 : ℝ) ^ n * x⌋₊ = k := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h1)]
      exact ⟨h1, h2⟩
    rw [hfl]

lemma nodeInterp_mem (n : ℕ) (y : ℕ → E) (h0 : y 0 = 0) (hN : y (2 ^ n) = 0) :
    nodeInterp n y ∈ Vg E n := by
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := nodeInterp_node n y (j := 0) (Nat.zero_le _)
    simpa [h0] using this
  · have := nodeInterp_node n y (j := 2 ^ n) le_rfl
    push_cast at this
    rw [div_self hL.ne'] at this
    rw [this, hN]
  · intro x hx
    simp only [nodeInterp, hx, ↓reduceIte]
  · intro k hk
    refine ⟨(2 : ℝ) ^ n • (y (k + 1) - y k), y k - (k : ℝ) • (y (k + 1) - y k), fun x hx => ?_⟩
    rw [nodeInterp_cell n y hk hx, sub_smul, smul_smul]
    module

lemma nodeInterp_energy (n : ℕ) (y : ℕ → E) (h0 : y 0 = 0) (hN : y (2 ^ n) = 0) :
    energy (nodeInterp n y) =
      ((2 : ℝ) ^ n / 2) * ∑ k ∈ Finset.range (2 ^ n), ‖y (k + 1) - y k‖ ^ 2 := by
  rw [HigherDimLFPP.Var.Vg_energy (nodeInterp_mem n y h0 hN)]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, nodeInterp_node n y hk', nodeInterp_node n y hk'.le]

end Interp


section Loop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The periodic extension of a loop `u : Fin M → E` to `ℕ`. -/
def loopVal {M : ℕ} (hM : 0 < M) (u : Fin M → E) (i : ℕ) : E := u ⟨i % M, Nat.mod_lt _ hM⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma loopVal_add_period {M : ℕ} (hM : 0 < M) (u : Fin M → E) (i : ℕ) :
    loopVal hM u (M + i) = loopVal hM u i := by
  simp only [loopVal, Nat.add_mod_left]

/-- Reindexing a cyclic sum by a cut `c`. -/
lemma sum_range_loop {M : ℕ} (hM : 0 < M) (G : Fin M → ℝ) (c : ℕ) :
    ∑ i ∈ Finset.range M, G ⟨(i + c) % M, Nat.mod_lt _ hM⟩ = ∑ j : Fin M, G j := by
  have : NeZero M := ⟨hM.ne'⟩
  set c' : Fin M := ⟨c % M, Nat.mod_lt _ hM⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => G ⟨(i + c) % M, Nat.mod_lt _ hM⟩) M]
  rw [← Equiv.sum_comp (Equiv.addRight c') G]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext
  simp only [Equiv.coe_addRight, Fin.val_add, c', Nat.add_mod_mod]

/-- Node values of the embedded path: connector `[0, p]`, loop `[p, p + M]` cut at `c`,
connector `[p + M, 2p + M]`. -/
def pathNodes (p : ℕ) {M : ℕ} (hM : 0 < M) (u : Fin M → E) (c : ℕ) (j : ℕ) : E :=
  if j < p then ((j : ℝ) / p) • loopVal hM u c
  else if j ≤ p + M then loopVal hM u (j - p + c)
  else ((((2 * p + M : ℕ) : ℝ) - j) / p) • loopVal hM u c

variable {p M : ℕ} (hp : 1 ≤ p) (hM : 0 < M) (u : Fin M → E) (c : ℕ)
include hp

lemma pathNodes_left {j : ℕ} (hj : j ≤ p) :
    pathNodes p hM u c j = ((j : ℝ) / p) • loopVal hM u c := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold pathNodes
  rcases lt_or_eq_of_le hj with h | h
  · simp only [h, ↓reduceIte]
  · subst h
    simp only [lt_irrefl, ↓reduceIte, show j ≤ j + M by omega, Nat.sub_self, zero_add, div_self hp0,
      one_smul]

omit hp in
lemma pathNodes_mid {j : ℕ} (hj1 : p ≤ j) (hj2 : j ≤ p + M) :
    pathNodes p hM u c j = loopVal hM u (j - p + c) := by
  unfold pathNodes
  simp only [show ¬ j < p by omega, hj2, ↓reduceIte]

lemma pathNodes_right {j : ℕ} (hj : p + M ≤ j) :
    pathNodes p hM u c j = ((((2 * p + M : ℕ) : ℝ) - j) / p) • loopVal hM u c := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold pathNodes
  rcases lt_or_eq_of_le hj with h | h
  · simp only [show ¬ j < p by omega, show ¬ j ≤ p + M by omega, ↓reduceIte]
  · subst h
    simp only [show ¬ p + M < p by omega, le_rfl, ↓reduceIte, show p + M - p + c = M + c by omega,
      loopVal_add_period]
    have e : (((2 * p + M : ℕ) : ℝ) - ((p + M : ℕ) : ℝ)) / p = 1 := by
      push_cast
      rw [show (2 * (p : ℝ) + M - (p + M)) = p by ring, div_self hp0]
    rw [e, one_smul]

lemma pathNodes_zero : pathNodes p hM u c 0 = 0 := by
  rw [pathNodes_left hp hM u c (Nat.zero_le _)]; simp

lemma pathNodes_end : pathNodes p hM u c (2 * p + M) = 0 := by
  rw [pathNodes_right hp hM u c (by omega)]; simp

lemma sum_sq_pathNodes :
    ∑ k ∈ Finset.range (2 * p + M), ‖pathNodes p hM u c (k + 1) - pathNodes p hM u c k‖ ^ 2 =
      2 * ‖loopVal hM u c‖ ^ 2 / p +
        ∑ i ∈ Finset.range M, ‖loopVal hM u (i + 1 + c) - loopVal hM u (i + c)‖ ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  rw [show 2 * p + M = (p + M) + p by ring, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ k ∈ Finset.range p,
      ‖pathNodes p hM u c (k + 1) - pathNodes p hM u c k‖ ^ 2 = ‖loopVal hM u c‖ ^ 2 / p ^ 2 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [pathNodes_left hp hM u c (by omega), pathNodes_left hp hM u c hk'.le, ← sub_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast
    rw [show ((k : ℝ) + 1) / p - k / p = 1 / p by field_simp; ring]
    field_simp
  have h2 : ∀ i ∈ Finset.range M,
      ‖pathNodes p hM u c (p + i + 1) - pathNodes p hM u c (p + i)‖ ^ 2 =
        ‖loopVal hM u (i + 1 + c) - loopVal hM u (i + c)‖ ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [pathNodes_mid hM u c (by omega) (by omega), pathNodes_mid hM u c (by omega) (by omega),
      show p + i + 1 - p + c = i + 1 + c by omega, show p + i - p + c = i + c by omega]
  have h3 : ∀ k ∈ Finset.range p,
      ‖pathNodes p hM u c (p + M + k + 1) - pathNodes p hM u c (p + M + k)‖ ^ 2 =
        ‖loopVal hM u c‖ ^ 2 / p ^ 2 := by
    intro k hk
    rw [pathNodes_right hp hM u c (by omega), pathNodes_right hp hM u c (by omega), ← sub_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast
    rw [show (2 * (p : ℝ) + M - (p + M + k + 1)) / p - (2 * p + M - (p + M + k)) / p = -(1 / p) by
      field_simp; ring]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, Finset.sum_congr rfl h2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

end Loop


section Embed

/-- `(finRotate M x).val = (x.val + 1) % M`. -/
lemma val_finRotate {M : ℕ} (x : Fin M) : ((finRotate M x : Fin M) : ℕ) = ((x : ℕ) + 1) % M := by
  rcases M with _ | M
  · exact x.elim0
  · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma sum_range_loop_rotate {E : Type*} [NormedAddCommGroup E] {M : ℕ} (hM : 0 < M)
    (u : Fin M → E) (c : ℕ) :
    ∑ i ∈ Finset.range M, ‖loopVal hM u (i + 1 + c) - loopVal hM u (i + c)‖ ^ 2 =
      ∑ j : Fin M, ‖u (finRotate M j) - u j‖ ^ 2 := by
  rw [← sum_range_loop hM (fun j => ‖u (finRotate M j) - u j‖ ^ 2) c]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (⟨(i + 1 + c) % M, Nat.mod_lt _ hM⟩ : Fin M) =
      finRotate M ⟨(i + c) % M, Nat.mod_lt _ hM⟩ := by
    ext
    rw [val_finRotate]
    simp only
    rw [Nat.mod_add_mod, show i + 1 + c = i + c + 1 by ring]
  simp only [loopVal, e]


/-- The embedded path (SD §5.5): connectors on `[0, δ]` and `[1 − δ, 1]` (`δ = p 2⁻ⁿ`), the loop
`u` cut at `c` on `[δ, 1 − δ]`. -/
def embPath {m : ℕ} (n p : ℕ) {M : ℕ} (hM : 0 < M) (u : Fin M → Rd m) (c : ℕ) : ℝ → Rd m :=
  nodeInterp n (pathNodes p hM u c)

variable {m n p M : ℕ} (hp : 1 ≤ p) (hM : 0 < M) (hN : 2 * p + M = 2 ^ n)
include hp hN

lemma embPath_mem (u : Fin M → Rd m) (c : ℕ) : embPath n p hM u c ∈ Vg (Rd m) n :=
  nodeInterp_mem n _ (pathNodes_zero hp hM u c) (by rw [← hN]; exact pathNodes_end hp hM u c)

omit hp hN in
lemma embPath_node (u : Fin M → Rd m) (c : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    embPath n p hM u c ((j : ℝ) / 2 ^ n) = pathNodes p hM u c j :=
  nodeInterp_node n _ hj

lemma energy_embPath (u : Fin M → Rd m) (c : ℕ) :
    energy (embPath n p hM u c) = ((2 : ℝ) ^ n / 2) *
      (2 * ‖loopVal hM u c‖ ^ 2 / p + ∑ j : Fin M, ‖u (finRotate M j) - u j‖ ^ 2) := by
  unfold embPath
  rw [nodeInterp_energy n _ (pathNodes_zero hp hM u c) (by rw [← hN]; exact pathNodes_end hp hM u c),
    ← hN, sum_sq_pathNodes hp hM u c, sum_range_loop_rotate]

/-- SD §5.5, energy accounting: `−E(f_{u,c}) = −E^per(u) − µ₀h/2 Σ|u_j|² + µ₀h/2 Σ|u_j|² − |u_c|²/δ`. -/
lemma neg_energy_embPath (μ0 : ℝ) (u : Fin M → Rd m) (c : ℕ) :
    -(1 * energy (embPath n p hM u c)) = perDrift m M ((2 : ℝ)⁻¹ ^ n) 1 μ0 u
      + μ0 * (2 : ℝ)⁻¹ ^ n / 2 * ∑ j, ‖u j‖ ^ 2 - (2 : ℝ) ^ n / p * ‖loopVal hM u c‖ ^ 2 := by
  rw [energy_embPath hp hM hN, perDrift]
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [inv_pow]
  field_simp
  ring

end Embed

section Increment

/-- The increment `C(u,u) + C(v,v) − 2C(u,v)` of `perCov` in `qfun` form. -/
lemma perCov_dist (m M : ℕ) (h : ℝ) (B : ℝ → ℝ) (u v : Fin M → Rd m) :
    perCov m M h B u u + perCov m M h B v v - 2 * perCov m M h B u v =
      h * ∑ j, P5a.qfun B m (u j - v j) := by
  unfold perCov P5a.qfun
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div]
  ring

lemma qfun_nonneg {B : ℝ → ℝ} (hB : IsCompactMixture B) (m : ℕ) (x : Rd m) :
    0 ≤ P5a.qfun B m x := by
  unfold P5a.qfun
  have : B (‖x‖ ^ 2 / m) ≤ B 0 := hB.le_zero (by positivity)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

variable {m n p M : ℕ} (hp : 1 ≤ p) (hM : 0 < M) (hN : 2 * p + M = 2 ^ n)
include hp hN

/-- SD §5.5, cyclic cut: the nodal increments of the embedded paths dominate the periodic ones
(the loop nodes are counted exactly once; the connector nodes only add nonnegative terms). -/
lemma perCov_dist_le_nodalCov_dist {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (u v : Fin M → Rd m)
    (c : ℕ) :
    perCov m M ((2 : ℝ)⁻¹ ^ n) (Beps ε) u u + perCov m M ((2 : ℝ)⁻¹ ^ n) (Beps ε) v v
        - 2 * perCov m M ((2 : ℝ)⁻¹ ^ n) (Beps ε) u v ≤
      nodalCov m n ε (embPath n p hM u c) (embPath n p hM u c)
        + nodalCov m n ε (embPath n p hM v c) (embPath n p hM v c)
        - 2 * nodalCov m n ε (embPath n p hM u c) (embPath n p hM v c) := by
  have hB := (P_U2_Beps_mixture hε).1
  rw [perCov_dist, P5a.nodalCov_dist]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Finset.Ico p (p + M) ⊆ Finset.Ioo 0 (2 ^ n) := by
    intro j hj
    simp only [Finset.mem_Ico, Finset.mem_Ioo] at hj ⊢
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => qfun_nonneg hB m _)
  rw [Finset.sum_Ico_eq_sum_range, show p + M - p = M by omega,
    ← sum_range_loop hM (fun j => P5a.qfun (Beps ε) m (u j - v j)) c]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hj : p + i ≤ 2 ^ n := by omega
  simp only [Pi.sub_apply]
  rw [show ((p + i : ℕ) : ℝ) = ((p + i : ℕ) : ℝ) from rfl, embPath_node hM u c hj,
    embPath_node hM v c hj, pathNodes_mid hM u c (by omega) (by omega),
    pathNodes_mid hM v c (by omega) (by omega), show p + i - p + c = i + c by omega]
  rfl

end Increment

section Gauss

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Raising the drift raises `E max`. -/
lemma vecEM_mono_drift (G : Finset ι) (v : ι → E) {b b' : ι → ℝ} (h : ∀ i ∈ G, b i ≤ b' i) :
    vecExpectedMax G v b ≤ vecExpectedMax G v b' := by
  unfold vecExpectedMax
  refine integral_mono (LQGDimension.integrable_iSup_inner_add G v b)
    (LQGDimension.integrable_iSup_inner_add G v b') fun x => ?_
  rcases isEmpty_or_nonempty G with hG | hG
  · simp only [Real.iSup_of_isEmpty, le_refl]
  · refine ciSup_le fun i => ?_
    calc ⟪v i, x⟫ + b i ≤ ⟪v i, x⟫ + b' i := by linarith [h i i.2]
      _ ≤ ⨆ i : G, ⟪v i, x⟫ + b' i :=
          le_ciSup (f := fun i : G => ⟪v i, x⟫ + b' i) (Finite.bddAbove_range _) i

/-- `E max` of an averaged drift is at most the average of the `E max` (`K |T| = 1`). -/
lemma vecEM_avg_drift_le (G : Finset ι) (v : ι → E) (T : Finset κ) (b : κ → ι → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hKT : K * T.card = 1) :
    vecExpectedMax G v (fun i => K * ∑ s ∈ T, b s i) ≤ K * ∑ s ∈ T, vecExpectedMax G v (b s) := by
  have hpt : ∀ x : E, (⨆ i : G, ⟪v i, x⟫ + K * ∑ s ∈ T, b s i) ≤
      K * ∑ s ∈ T, (⨆ i : G, ⟪v i, x⟫ + b s i) := by
    intro x
    rcases isEmpty_or_nonempty G with hG | hG
    · simp only [Real.iSup_of_isEmpty, Finset.sum_const_zero, mul_zero, le_refl]
    · refine ciSup_le fun i => ?_
      have e : ⟪v i, x⟫ + K * ∑ s ∈ T, b s i = K * ∑ s ∈ T, (⟪v i, x⟫ + b s i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, hKT,
          one_mul]
      rw [e]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hK
      exact le_ciSup (f := fun i : G => ⟪v i, x⟫ + b s i) (Finite.bddAbove_range _) i
  have hint : ∀ s, Integrable (fun x : E => ⨆ i : G, ⟪v i, x⟫ + b s i) (stdGaussian E) :=
    fun s => LQGDimension.integrable_iSup_inner_add G v (b s)
  have hsum : ∫ x, (∑ s ∈ T, (⨆ i : G, ⟪v i, x⟫ + b s i)) ∂(stdGaussian E) =
      ∑ s ∈ T, vecExpectedMax G v (b s) := by
    rw [integral_finsetSum T fun s _ => hint s]; rfl
  rw [← hsum, ← integral_const_mul]
  have h1 := LQGDimension.integrable_iSup_inner_add G v (fun i => K * ∑ s ∈ T, b s i)
  have h2 := (integrable_finsetSum T fun s _ => hint s).const_mul K
  exact integral_mono h1 h2 hpt

/-- SD §5.5, uniform cyclic cut, in finite-family form: the drift averaged over the cuts is
beaten by one of the cuts (`max` of an average ≤ average of `max`). -/
lemma exists_vecEM_avg_le (G : Finset ι) (v : ι → E) (T : Finset κ) (hT : T.Nonempty)
    (b : κ → ι → ℝ) :
    ∃ t ∈ T, vecExpectedMax G v (fun i => (T.card : ℝ)⁻¹ * ∑ s ∈ T, b s i) ≤
      vecExpectedMax G v (b t) := by
  have hK : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 hT)
  have hmain := vecEM_avg_drift_le G v T b (inv_nonneg.2 hK.le) (inv_mul_cancel₀ hK.ne')
  refine Finset.exists_le_of_sum_le hT ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hmain hK.le
  rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at this

end Gauss

/-- **SD (5.17)**, finite-family form: for a loop family `S` of the massive periodic model with
`M` vertices of mesh `h = 2⁻ⁿ`, embedded with connectors of `p` mesh steps (`2p + M = 2ⁿ`), the
expected maximum is at most the nodal `S_ε(1)`, provided the mass pays for the connectors
(`2 ≤ µ₀ M p h²`, i.e. `1/δ ≤ µ₀ h M/2` with `δ = p h`). -/
theorem gEM_per_le_Seps {m n p M : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hM : 0 < M)
    (hN : 2 * p + M = 2 ^ n) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {μ0 : ℝ}
    (hμ : 2 ≤ μ0 * M * p * ((2 : ℝ)⁻¹ ^ n) ^ 2) (S : Finset (Fin M → Rd m)) :
    ((gaussianExpectedMax S (perCov m M ((2 : ℝ)⁻¹ ^ n) (Beps ε))
        (perDrift m M ((2 : ℝ)⁻¹ ^ n) 1 μ0) : ℝ) : EReal) ≤ Seps m n ε 1 := by
  classical
  have hempty : ∀ {ι' : Type} (C : ι' → ι' → ℝ) (b : ι' → ℝ),
      gaussianExpectedMax (∅ : Finset ι') C b = 0 := by
    intro ι' C b
    unfold gaussianExpectedMax
    have : ∀ x : EuclideanSpace ℝ (∅ : Finset ι'), (⨆ i : (∅ : Finset ι'), x i + b i) = 0 :=
      fun x => Real.iSup_of_isEmpty _
    simp only [this, integral_zero]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [hempty]
    refine le_trans ?_ (le_iSup _ (∅ : Finset (Vg (Rd m) n)))
    rw [hempty]
  set h : ℝ := (2 : ℝ)⁻¹ ^ n with hh
  have hh0 : 0 < h := by positivity
  have hB := (P_U2_Beps_mixture hε).1
  obtain ⟨V, hV, hVE⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax S _
    (P_U2_perCov_psd m M hm hh0.le (Beps ε) hB S)
  set b : Fin M → (Fin M → Rd m) → ℝ := fun c u => -(1 * energy (embPath n p hM u c)) with hb
  -- the average over the cuts dominates the periodic drift
  have hcard : ((Finset.univ : Finset (Fin M)).card : ℝ) = M := by
    rw [Finset.card_univ, Fintype.card_fin]
  have havg : ∀ u ∈ S, perDrift m M h 1 μ0 u ≤
      ((Finset.univ : Finset (Fin M)).card : ℝ)⁻¹ * ∑ c : Fin M, b c u := by
    intro u _
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
    have hL : (0 : ℝ) < 2 ^ n := by positivity
    have e : ∀ c : Fin M, b c u = perDrift m M h 1 μ0 u + μ0 * h / 2 * ∑ j, ‖u j‖ ^ 2
        - (2 : ℝ) ^ n / p * ‖u c‖ ^ 2 := by
      intro c
      simp only [hb]
      rw [neg_energy_embPath hp hM hN μ0 u c]
      have : loopVal hM u c = u c := by
        simp only [loopVal, Nat.mod_eq_of_lt c.2]
      rw [this]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    set X : ℝ := ∑ j, ‖u j‖ ^ 2
    have hX : 0 ≤ X := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcoef : (2 : ℝ) ^ n / p ≤ M * (μ0 * h / 2) := by
      have h2 : (2 : ℝ) ^ n = h⁻¹ := by rw [hh, inv_pow, inv_inv]
      rw [h2, div_le_iff₀ hp0, inv_le_iff_one_le_mul₀ hh0]
      nlinarith
    have key := mul_le_mul_of_nonneg_right hcoef hX
    rw [le_inv_mul_iff₀ hM0]
    nlinarith
  obtain ⟨c, -, hc⟩ := exists_vecEM_avg_le S V (Finset.univ : Finset (Fin M))
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hM⟩⟩) b
  -- the embedded family at the cut `c`
  set φ : (Fin M → Rd m) → Vg (Rd m) n := fun u => ⟨embPath n p hM u c, embPath_mem hp hM hN u c⟩
    with hφ
  obtain ⟨W, hW, hWE⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax S
    (fun u v => nodalCov m n ε (embPath n p hM u c) (embPath n p hM v c))
    (nodalCov_psdOn m n hε S (fun u => embPath n p hM u c))
  have hSF : vecExpectedMax S V (b c) ≤ vecExpectedMax S W (b c) := by
    refine LQGDimension.sudakovFernique _ _ _ S V W _ fun u hu v hv => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hV u hu u hu, hV v hv v hv, hV u hu v hv, hW u hu u hu,
      hW v hv v hv, hW u hu v hv]
    have := perCov_dist_le_nodalCov_dist hp hM hN hε u v c
    rw [← hh] at this
    linarith
  have hImg : vecExpectedMax S W (b c) = gaussianExpectedMax (S.image φ)
      (fun f g : Vg (Rd m) n => nodalCov m n ε (f : ℝ → Rd m) g)
      (fun f => -(1 * energy (f : ℝ → Rd m))) := by
    rw [HigherDimLFPP.Var.gEM_image S φ _ _ (nodalCov_psdOn m n hε _ _), ← hWE]
  rw [hVE]
  calc ((vecExpectedMax S V (perDrift m M h 1 μ0) : ℝ) : EReal)
      ≤ ((vecExpectedMax S W (b c) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        exact (vecEM_mono_drift S V havg).trans (hc.trans hSF)
    _ ≤ Seps m n ε 1 := by
        rw [hImg]
        exact le_iSup (fun F : Finset (Vg (Rd m) n) => ((gaussianExpectedMax F
          (fun f g : Vg (Rd m) n => nodalCov m n ε (f : ℝ → Rd m) g)
          (fun f => -(1 * energy (f : ℝ → Rd m))) : ℝ) : EReal)) (S.image φ)


section Explicit

variable {ε : ℝ}

lemma beps_iteratedDeriv_eq (hε : ε ∈ Ioo (0 : ℝ) 1) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (Beps ε) s = ∫ l, (-l) ^ k * Real.exp (-s * l) ∂(bepsMixMeasure ε) := by
  have := bepsMixMeasure_isFiniteMeasure hε
  rw [IsCompactMixture.eq_mixMoment (beps_eq_integral_bepsMixMeasure hε),
    mixMoment_iteratedDeriv (bepsMixMeasure_compl hε), zero_add, mixMoment]

lemma bepsMix_integrable_id (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun l : ℝ => l) (bepsMixMeasure ε) := by
  have := bepsMixMeasure_isFiniteMeasure hε
  have h := (mixMoment_integrable (bepsMixMeasure_compl hε) 1 0).neg
  refine h.congr (Filter.Eventually.of_forall fun l => ?_)
  simp

/-- The first moment of the mixing measure of `B_ε`: `∫ l ν_ε(dl) = √(π/2) (ε⁻¹ − 1) ≤ √(π/2)/ε`. -/
lemma bepsMix_first_moment_le (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ l, l ∂(bepsMixMeasure ε) ≤ Real.sqrt (Real.pi / 2) / ε := by
  have hε2 := bepsMix_eps_sq hε
  rw [integral_bepsMixMeasure hε (g := fun l => l) continuous_id]
  have hcongr : ∀ u ∈ uIcc (ε ^ 2) 1, Real.sqrt (Real.pi / 2) * u ^ (-(1 / 2 : ℝ)) * (1 / (2 * u)) =
      Real.sqrt (Real.pi / 2) / 2 * u ^ (-(3 / 2 : ℝ)) := by
    intro u hu
    rw [uIcc_of_le hε2.2] at hu
    have hu0 : 0 < u := hε2.1.trans_le hu.1
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + -1 by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]
    field_simp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, fun h0 => ?_⟩)]
  · rw [Real.one_rpow]
    have he : (ε ^ 2) ^ (-(3 / 2 : ℝ) + 1) = ε⁻¹ := by
      rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg ε),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hε.1.le]
    rw [he]
    have hs : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
    have hεi : 0 < ε⁻¹ := inv_pos.2 hε.1
    rw [div_eq_mul_inv (Real.sqrt (Real.pi / 2)) ε]
    have : (1 - ε⁻¹) / (-(3 / 2 : ℝ) + 1) = 2 * ε⁻¹ - 2 := by
      rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2) by norm_num]; field_simp; ring
    rw [this]
    nlinarith
  · rw [uIcc_of_le hε2.2] at h0
    linarith [h0.1, hε2.1]

/-- SD (5.3), the constants of the trapezoid estimate made explicit in `ε`:
`|B_ε'| ≤ √(π/2)/ε` and `s B_ε''(s) ≤ √(π/2)/ε` on `[0, ∞)`. -/
lemma beps_deriv_consts (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (∀ s, 0 ≤ s → |iteratedDeriv 1 (Beps ε) s| ≤ Real.sqrt (Real.pi / 2) / ε) ∧
      (∀ s, 0 ≤ s → s * iteratedDeriv 2 (Beps ε) s ≤ Real.sqrt (Real.pi / 2) / ε) := by
  have := bepsMixMeasure_isFiniteMeasure hε
  have hsupp := bepsMixMeasure_compl hε
  have hid := bepsMix_integrable_id hε
  have hmom := bepsMix_first_moment_le hε
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [beps_iteratedDeriv_eq hε]
    refine le_trans ?_ hmom
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hid ?_
    filter_upwards [mixMoment_ae_mem hsupp] with l hl
    rw [pow_one, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl.1,
      abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-s * l) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hl.1])
    calc l * Real.exp (-s * l) ≤ l * 1 := mul_le_mul_of_nonneg_left this hl.1
      _ = l := mul_one l
  · rw [beps_iteratedDeriv_eq hε, ← integral_const_mul]
    refine le_trans (integral_mono_ae ((mixMoment_integrable hsupp 2 s).const_mul s) hid ?_) hmom
    filter_upwards [mixMoment_ae_mem hsupp] with l hl
    have hx : s * l * Real.exp (-(s * l)) ≤ 1 := by
      have h1 := Real.add_one_le_exp (s * l)
      have h2 : Real.exp (s * l) * Real.exp (-(s * l)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(s * l)), mul_nonneg hs hl.1]
    have e : s * ((-l) ^ 2 * Real.exp (-s * l)) = l * (s * l * Real.exp (-(s * l))) := by
      rw [neg_mul]; ring
    rw [e]
    calc l * (s * l * Real.exp (-(s * l))) ≤ l * 1 := mul_le_mul_of_nonneg_left hx hl.1
      _ = l := mul_one l

/-- SD (5.3)–(5.4) on the nodes of a dyadic path, with the explicit constant `√(π/2)/ε`. -/
theorem nodal_trap_explicit (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ (m n : ℕ), 1 ≤ m → ∀ w : ℝ → Rd m, w ∈ Vg (Rd m) n →
      (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), P5a.qfun (Beps ε) m (w ((j : ℝ) / 2 ^ n))
        ≤ 2 * Real.pi * Real.sqrt m * (∫ x in (0 : ℝ)..1, ‖w x‖)
          + Real.sqrt (Real.pi / 2) / ε * (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (2 ^ n),
              ‖w (((k : ℝ) + 1) / 2 ^ n) - w ((k : ℝ) / 2 ^ n)‖ ^ 2 := by
  intro m n hm w hw
  have hB := (P_U2_Beps_mixture hε).1
  obtain ⟨hc1, hc3⟩ := beps_deriv_consts hε
  have hB1 : ∀ s, HasDerivAt (Beps ε) (iteratedDeriv 1 (Beps ε) s) s := by
    intro s; simpa using hB.hasDerivAt_iteratedDeriv 0 s
  have hB2 : ∀ s, HasDerivAt (iteratedDeriv 1 (Beps ε)) (iteratedDeriv 2 (Beps ε) s) s :=
    fun s => hB.hasDerivAt_iteratedDeriv 1 s
  have hS := P5a.sum_pieces_le hB1 hB2 hc1 (fun s _ => hB.iteratedDeriv_two_nonneg s) hc3 hm hw
  have hBc : Continuous (Beps ε) := hB.continuous
  have hwc := HigherDimLFPP.Var.Vg_continuous hw
  have hI : ∫ x in (0 : ℝ)..1, P5a.qfun (Beps ε) m (w x) ≤
      2 * Real.pi * Real.sqrt m * ∫ x in (0 : ℝ)..1, ‖w x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (((P5a.continuous_qfun hBc m).comp hwc).intervalIntegrable _ _)
      ((continuous_const.mul hwc.norm).intervalIntegrable _ _)
      (fun x _ => P5a.qfun_beps_le hε hm (w x))
  linarith

/-- SD (5.5) with the explicit trapezoid constant: the form of `P_P5a_Seps_le` with
`L = 12 √(π/2)/ε` (needed uniformly in `n` when `ε = n 2⁻ⁿ`). -/
theorem Seps_le_explicit (hε : ε ∈ Ioo (0 : ℝ) 1) {m n : ℕ} (hm : 1 ≤ m) {a η : ℝ} (hη : 0 < η)
    (hηa : η < a) :
    Seps m n ε a ≤ (((m : ℝ) ^ (1 / 3 : ℝ) * (a - η) ^ (-(1 / 3) : ℝ) * (A n (m + 1)).toReal
      + Real.sqrt (Real.pi / 2) / ε * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (m * 2 ^ n) / (2 * η) : ℝ) : EReal) := by
  have hc : 0 < Real.sqrt (Real.pi / 2) / ε :=
    div_pos (Real.sqrt_pos.2 (by positivity)) hε.1
  refine iSup_le fun F => ?_
  rw [EReal.coe_le_coe_iff]
  exact P5a.gEM_nodal_le hε hc (nodal_trap_explicit hε) hm hη hηa F

end Explicit


/-- SD §5.5, parameters: `δ = 2^{-⌊log₂ n⌋}` (here `p = δ 2ⁿ` mesh steps per connector) and
`M = 2ⁿ − 2p` loop vertices, so `T = M 2⁻ⁿ = 1 − 2δ ≥ 1 − 4/n` and the mass `µ₀ = n²/2` pays for
the connectors. -/
lemma exists_params {n : ℕ} (hn : 8 ≤ n) : ∃ p M : ℕ, 1 ≤ p ∧ 3 ≤ M ∧ 2 * p + M = 2 ^ n ∧
    2 ≤ ((n : ℝ) ^ 2 / 2) * M * p * ((2 : ℝ)⁻¹ ^ n) ^ 2 ∧
    1 - 4 / (n : ℝ) ≤ (M : ℝ) * (2 : ℝ)⁻¹ ^ n ∧ (M : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
  set k := Nat.log 2 n with hkdef
  have hk1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk3 : 3 ≤ k := by
    by_contra hcon
    have : 2 ^ (k + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hkn : k ≤ n := by
    have : 2 ^ k < 2 ^ n := lt_of_le_of_lt hk1 (Nat.lt_two_pow_self)
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
  have hD8 : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    simpa using this
  set p := 2 ^ (n - k) with hpdef
  have hpk : p * 2 ^ k = 2 ^ n := by rw [hpdef, ← pow_add, Nat.sub_add_cancel hkn]
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have h2p : 2 * p ≤ 2 ^ n := by rw [← hpk]; nlinarith
  refine ⟨p, 2 ^ n - 2 * p, hp1, ?_, by omega, ?_⟩
  · have : 8 * p ≤ 2 ^ n := by rw [← hpk]; nlinarith
    omega
  -- real arithmetic in terms of `P = p` and `D = 2^k`
  have hNr : (2 : ℝ) ^ n = (p : ℝ) * 2 ^ k := by exact_mod_cast hpk.symm
  have hMr : ((2 ^ n - 2 * p : ℕ) : ℝ) = (p : ℝ) * 2 ^ k - 2 * p := by
    rw [Nat.cast_sub h2p]; push_cast
    rw [hNr]
  have hP : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hD : (8 : ℝ) ≤ 2 ^ k := by exact_mod_cast hD8
  have hDn : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hk1
  have hnD : (n : ℝ) < 2 * 2 ^ k := by
    have : (n : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hk2
    rw [Nat.cast_pow, pow_succ] at this; push_cast at this; linarith
  have hh : (2 : ℝ)⁻¹ ^ n = 1 / ((p : ℝ) * 2 ^ k) := by rw [inv_pow, hNr, one_div]
  rw [hMr, hh]
  have hD0 : (0 : ℝ) < 2 ^ k := by positivity
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hD0 hDn
  refine ⟨?_, ?_, ?_⟩
  · rw [show (n : ℝ) ^ 2 / 2 * (p * 2 ^ k - 2 * p) * p * (1 / (p * 2 ^ k)) ^ 2 =
      (n : ℝ) ^ 2 * (2 ^ k - 2) / (2 * (2 ^ k) ^ 2) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hD0.le hDn 2
    nlinarith
  · rw [show ((p : ℝ) * 2 ^ k - 2 * p) * (1 / (p * 2 ^ k)) = 1 - 2 / 2 ^ k by field_simp]
    have : 2 / (2 : ℝ) ^ k ≤ 4 / n := by
      rw [div_le_div_iff₀ hD0 hn0]; linarith
    linarith
  · rw [show ((p : ℝ) * 2 ^ k - 2 * p) * (1 / (p * 2 ^ k)) = 1 - 2 / 2 ^ k by field_simp]
    have : 0 ≤ 2 / (2 : ℝ) ^ k := by positivity
    linarith



/-- The real arithmetic closing SD Proposition 5.1 (`T = 1 − O(1/n)`, `(1 − 1/n)^{1/3} ≥ 1 − 1/n`). -/
lemma prop51_arith {n m T X θ G Aval Ci L2 Ln C' K₀ m13 m23 s r : ℝ}
    (hn : 8 ≤ n) (hm : 0 < m) (hT1 : 1 - 4 / n ≤ T) (hT2 : T ≤ 1)
    (hS2 : (X - θ) * (m * T) ≤ G) (hG : G ≤ m13 * r * Aval + K₀ * m)
    (hm13 : m13 * m23 = m) (hm23 : 0 < m23)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hsx : 1 - 1 / n ≤ s) (hr : r = s⁻¹)
    (hX : Ci * n * L2 - C' * Ln ≤ X) (hC' : 0 ≤ C') (hCi : 0 < Ci) (hL2 : 0 < L2) (hLn : L2 ≤ Ln)
    (hK₀ : 0 ≤ K₀) (hθ : 0 < θ) :
    Ci * n * L2 - (C' + K₀ / L2 + 5 * Ci) * Ln - θ ≤ Aval / m23 := by
  have hn0 : 0 < n := by linarith
  have hT0 : 0 < T := by
    have : 4 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  set Q : ℝ := Aval / m23 with hQ
  have hAQ : m13 * Aval = m * Q := by
    rw [hQ, ← hm13]; field_simp
  -- `(X − θ) T − K₀ ≤ s⁻¹ Q`
  have hmain : (X - θ) * T - K₀ ≤ s⁻¹ * Q := by
    have h1 : m * ((X - θ) * T - K₀) ≤ m * (s⁻¹ * Q) := by
      have e1 : m * ((X - θ) * T - K₀) = (X - θ) * (m * T) - K₀ * m := by ring
      have e2 : m13 * r * Aval = m * (s⁻¹ * Q) := by
        rw [hr, mul_comm m13, mul_assoc, hAQ]; ring
      rw [e1, ← e2]; linarith
    exact le_of_mul_le_mul_left h1 hm
  have hsQ : s * ((X - θ) * T - K₀) ≤ Q := by
    calc s * ((X - θ) * T - K₀) ≤ s * (s⁻¹ * Q) := mul_le_mul_of_nonneg_left hmain hs0.le
      _ = Q := by rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  have hLn0 : 0 ≤ Ln := hL2.le.trans hLn
  set Y : ℝ := Ci * n * L2 - C' * Ln with hY
  have hYle : Y ≤ Ci * n * L2 := by
    have : 0 ≤ C' * Ln := mul_nonneg hC' hLn0
    rw [hY]; linarith
  have hCl : 0 ≤ Ci * L2 := (mul_pos hCi hL2).le
  have hT4 : 1 - T ≤ 4 / n := by linarith
  have hstepA : Y - θ - 4 * (Ci * L2) ≤ (X - θ) * T := by
    have hXY : (Y - θ) * T ≤ (X - θ) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le
    refine le_trans ?_ hXY
    rcases le_or_gt 0 (Y - θ) with hpos | hneg
    · have hb : (Y - θ) * (1 - T) ≤ (Ci * n * L2) * (4 / n) :=
        mul_le_mul (by linarith) hT4 (by linarith) (by positivity)
      have e : (Ci * n * L2) * (4 / n) = 4 * (Ci * L2) := by field_simp
      have e2 : (Y - θ) * T = (Y - θ) - (Y - θ) * (1 - T) := by ring
      rw [e2]; linarith
    · have : (Y - θ) * 1 ≤ (Y - θ) * T := mul_le_mul_of_nonpos_left hT2 hneg.le
      linarith
  set Z₀ : ℝ := Y - θ - 4 * (Ci * L2) - K₀ with hZ₀
  have hZ : Z₀ ≤ (X - θ) * T - K₀ := by rw [hZ₀]; linarith
  have hZle : Z₀ ≤ Ci * n * L2 := by rw [hZ₀]; linarith
  have hstepB : Z₀ - Ci * L2 ≤ s * Z₀ := by
    rcases le_or_gt 0 Z₀ with hpos | hneg
    · have h1 : (1 - 1 / n) * Z₀ ≤ s * Z₀ := mul_le_mul_of_nonneg_right hsx hpos
      have h2 : Z₀ / n ≤ Ci * L2 := by
        rw [div_le_iff₀ hn0]; linarith
      have e : (1 - 1 / n) * Z₀ = Z₀ - Z₀ / n := by ring
      linarith
    · have : 1 * Z₀ ≤ s * Z₀ := mul_le_mul_of_nonpos_right hs1 hneg.le
      linarith
  have hQ' : Z₀ - Ci * L2 ≤ Q :=
    hstepB.trans ((mul_le_mul_of_nonneg_left hZ hs0.le).trans hsQ)
  have hCL : (K₀ / L2 + 5 * Ci) * L2 ≤ (K₀ / L2 + 5 * Ci) * Ln :=
    mul_le_mul_of_nonneg_left hLn (by positivity)
  have e : (K₀ / L2 + 5 * Ci) * L2 = K₀ + 5 * (Ci * L2) := by field_simp
  have e3 : (C' + K₀ / L2 + 5 * Ci) * Ln = C' * Ln + (K₀ / L2 + 5 * Ci) * Ln := by ring
  rw [e3]
  rw [hZ₀, hY] at hQ'
  linarith


end P5e

set_option linter.unusedVariables false in
open P5e in
/-- **P5e** (SD Proposition 5.1, (5.2) in the eventual form), conditional on the probe statement of
H8 (`P_H8_thmHESS`), with P5c (`P_P5c_integral_lower`) used directly. -/
theorem P_P5e_prop51_of
    (hH8 : ∀ (M : ℕ) (hM : 3 ≤ M) {a h ε μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hε : ε ∈ Ioo (0 : ℝ) 1)
      (hμ : 0 ≤ μ0) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ),
      ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m),
        -μ0 * q / 2 + (∫ z in (0 : ℝ)..q, edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h)) - θ
          ≤ gaussianExpectedMax S (perCov m M h (Beps ε)) (perDrift m M h a μ0) / (m * (M * h))) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, 0 < θ →
      ∀ᶠ m : ℕ in atTop,
        Cinf * n * Real.log 2 - C * Real.log (n + 2) - θ ≤ (A n (m + 1)).toReal / (m : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₅, n₅, h5⟩ := P_P5c_integral_lower
  have hCi := P5c_Cinf_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK₀0 : 0 ≤ Real.sqrt (Real.pi / 2) / 2 := by positivity
  refine ⟨max C₅ 0 + Real.sqrt (Real.pi / 2) / 2 / Real.log 2 + 5 * Cinf, max n₅ 8,
    fun n hn θ hθ => ?_⟩
  have hn5 : n₅ ≤ n := le_of_max_le_left hn
  have hn8 : 8 ≤ n := le_of_max_le_right hn
  obtain ⟨p, M, hp, hM3, hN, hμ, hT1, hT2⟩ := exists_params hn8
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hh0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have h2h : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hε : (n : ℝ) * (2 : ℝ)⁻¹ ^ n ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have : (n : ℝ) * (2 : ℝ)⁻¹ ^ n < 2 ^ n * (2 : ℝ)⁻¹ ^ n := mul_lt_mul_of_pos_right h1 hh0
    linarith
  have hX := h5 n hn5 M hM3
  have h8 := hH8 M hM3 (a := 1) (h := (2 : ℝ)⁻¹ ^ n) (ε := (n : ℝ) * (2 : ℝ)⁻¹ ^ n)
    (μ0 := (n : ℝ) ^ 2 / 2) (q := ((n : ℝ)⁻¹) ^ 2) one_pos hh0 hε (by positivity) (by positivity) hθ
  filter_upwards [h8, eventually_ge_atTop 1] with m hS hm
  obtain ⟨S, hS⟩ := hS
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- SD (5.17) and SD (5.5) with `a = 1`, `η = 1/n`
  have hη : (0 : ℝ) < 1 / n := by positivity
  have hη1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; linarith
  have hgem := gEM_per_le_Seps hm hp (by omega) hN hε hμ S
  have hP5a := Seps_le_explicit hε hm hη hη1 (n := n)
  have hG := EReal.coe_le_coe_iff.1 (hgem.trans hP5a)
  have herr : Real.sqrt (Real.pi / 2) / ((n : ℝ) * (2 : ℝ)⁻¹ ^ n) * ((2 : ℝ)⁻¹ ^ n) ^ 2 *
      (m * 2 ^ n) / (2 * (1 / (n : ℝ))) = Real.sqrt (Real.pi / 2) / 2 * m := by
    field_simp
    rw [← mul_pow]; norm_num
  rw [herr] at hG
  have hm23 : 0 < (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm0 _
  have hm13 : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = m := by
    rw [← Real.rpow_add hm0]; norm_num
  have hx0 : 0 < 1 - 1 / (n : ℝ) := by linarith
  have hx1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith
  have hs0 : 0 < (1 - 1 / (n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hs1 : (1 - 1 / (n : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
  have hsx : 1 - 1 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hr : (1 - 1 / (n : ℝ)) ^ (-(1 / 3) : ℝ) = ((1 - 1 / (n : ℝ)) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg hx0.le _
  have hlog : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := hl2.le.trans hlog
  have hX' := le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left C₅ 0) hlog0) _) hX
  have hS2 := (le_div_iff₀ (by positivity : (0 : ℝ) < m * ((M : ℝ) * (2 : ℝ)⁻¹ ^ n))).1 hS
  have hG' := hG.trans_eq (by ring : _ = (m : ℝ) ^ (1 / 3 : ℝ) * (1 - 1 / (n : ℝ)) ^ (-(1 / 3) : ℝ) *
    (A n (m + 1)).toReal + Real.sqrt (Real.pi / 2) / 2 * m)
  exact prop51_arith hnr hm0 hT1 hT2 hS2 hG' hm13 hm23 hs0 hs1 hsx hr hX' (le_max_right _ _) hCi hl2
    hlog hK₀0 hθ

end LFPPSmallDisorder
