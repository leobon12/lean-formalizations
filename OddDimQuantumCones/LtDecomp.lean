import LBMHigherDim.Frozen.CopyIsBMPath
import OddDimQuantumCones.LtKernel
import OddDimQuantumCones.LtODE
import OddDimQuantumCones.VkIsometry

/-!
# The output of a finite linear system: decomposition and second moments

`∫_0^t cᵀ Y = D_t + N_t` with `D_t = ∫_0^t cᵀ e^{sA} Y_0 ds`, `N_t = ∫_0^t κ(t-v) W_v dv`, `κ(t) = cᵀ e^{tA} b`. For the `j`-th
difference `Δ_r^j` at `0`: `E|Δ^j D|² ≤ C r^{2j}`; and either `E|Δ^{l+2} N|² ≥ c r^{2l+3}` for some `l ≤ m - 2`, or `E|Δ^m N|² ≤
C r^{2m+1}`. The radial process `S` satisfies neither alternative, by the bounds in `FdMain`; this gives Proposition 7.2 (ii).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

namespace OddDimQuantumCones.Lt

variable {n : ℕ}

/-- The part of the output which comes from the initial state `y`. -/
def Dpart (A : Matrix (Fin n) (Fin n) ℝ) (c y : Fin n → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, kap A c y s

/-- The part of the output which comes from the noise path `w`. -/
def Npart (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t, kap A c b (t - v) * w v

/-- `Γ(t) = ∫_0^t cᵀ e^{sA} b ds` and its derivatives `cᵀ e^{tA} A^i b`. -/
def gch (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) : ℕ → ℝ → ℝ
  | 0 => Dpart A c b
  | i + 1 => kap A c ((A ^ i).mulVec b)

lemma isChain_gch (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) : IsChain (gch A b c) := by
  intro i t
  cases i with
  | zero =>
    have hc := continuous_kap A c b
    have h : HasDerivAt (Dpart A c b) (kap A c b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    simpa [gch] using h
  | succ i =>
    have h := hasDerivAt_kap A c ((A ^ i).mulVec b) t
    rwa [Matrix.mulVec_mulVec, ← pow_succ'] at h

/-! ### The part of the initial state -/

lemma kap_eq_sum_single (A : Matrix (Fin n) (Fin n) ℝ) (c y : Fin n → ℝ) (t : ℝ) :
    kap A c y t = ∑ i, y i * kap A c (Pi.single i 1) t := by
  have h : ∀ i, kap A c (Pi.single i 1) t = ∑ k, c k * NormedSpace.exp (t • A) k i := fun i => by
    simp [kap_eq_sum, Pi.single_apply]
  simp only [h, kap_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma Dpart_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (c y : Fin n → ℝ) :
    Dpart A c y = ∑ i, y i • gch A (Pi.single i 1) c 0 := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gch, Dpart]
  simp only [kap_eq_sum_single A c y]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    ((continuous_kap A c _).const_mul (y i)).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]

lemma fwdDiff_Dpart (A : Matrix (Fin n) (Fin n) ℝ) (c y : Fin n → ℝ) (j : ℕ) (r : ℝ) :
    (fwdDiff r)^[j] (Dpart A c y) 0 = ∑ i, y i * (fwdDiff r)^[j] (gch A (Pi.single i 1) c 0) 0 := by
  rw [Dpart_eq_sum, fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integrable_fwdDiff_Dpart (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {y : Ω → Fin n → ℝ}
    (hy : ∀ i, MemLp (fun ω => y ω i) 2 P) (j : ℕ) (r : ℝ) :
    Integrable (fun ω => (fwdDiff r)^[j] (Dpart A c (y ω)) 0 ^ 2) P := by
  simp only [fwdDiff_Dpart]
  exact (memLp_finsetSum _ fun i _ => (hy i).mul_const _).integrable_sq

/-- `E|Δ_r^j D|² ≤ C r^{2j}`. -/
theorem integral_sq_fwdDiff_Dpart_le (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {y : Ω → Fin n → ℝ}
    (hy : ∀ i, MemLp (fun ω => y ω i) 2 P) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, (fwdDiff r)^[j] (Dpart A c (y ω)) 0 ^ 2 ∂P ≤ C * r ^ (2 * j) := by
  have hb : ∀ i : Fin n, ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) j, ‖gch A (Pi.single i 1) c j x‖ ≤ M := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn ((isChain_gch A (Pi.single i 1) c).continuous j).continuousOn
  choose M hM using hb
  refine ⟨(∫ ω, ∑ i, y ω i ^ 2 ∂P) * ∑ i, M i ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have hr0 : 0 ≤ r := hr.1.le
  have hjr : (j : ℝ) * r ≤ j := by nlinarith [hr.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have ha : ∀ i, (fwdDiff r)^[j] (gch A (Pi.single i 1) c 0) 0 ^ 2 ≤ r ^ (2 * j) * M i ^ 2 := by
    intro i
    have h := (isChain_gch A (Pi.single i 1) c).abs_fwdDiff_le (j := j) (x := 0) hr0 (M := M i) fun x hx =>
      hM i x ⟨hx.1, by linarith [hx.2]⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hint : Integrable (fun ω => ∑ i, y ω i ^ 2) P := integrable_finsetSum _ fun i _ => (hy i).integrable_sq
  calc _ ≤ ∫ ω, (∑ i, y ω i ^ 2) * (r ^ (2 * j) * ∑ i, M i ^ 2) ∂P := by
        refine integral_mono (integrable_fwdDiff_Dpart A c hy j r) (hint.mul_const _) fun ω => ?_
        simp only [fwdDiff_Dpart]
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => ha i
    _ = _ := by rw [integral_mul_const]; ring

/-! ### The part of the noise -/

lemma fwdDiff_eq_sum (f : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    (fwdDiff r)^[j] f 0 = ∑ i ∈ Finset.range (j + 1), co j i * f (i * r) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [co, zsmul_eq_mul]

lemma kPrim_kap (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (x : ℝ) :
    Vk.kPrim (kap A c b) x = gch A b c 0 (max x 0) := by
  rcases le_total x 0 with hx | hx
  · rw [Vk.kPrim_of_nonpos _ hx, max_eq_right hx]
    simp [gch, Dpart]
  · rw [Vk.kPrim_of_nonneg _ hx, max_eq_left hx]
    rfl

variable {W : Ω → C(ℝ, ℝ)}

lemma integrable_fwdDiff_Npart (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (hW : GMCTilings.IsBMPath W P)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω => (fwdDiff r)^[j] (Npart A b c (W ω)) 0 ^ 2) P := by
  simp only [fwdDiff_eq_sum, Npart]
  exact (Vk.memLp_oneSided hW (Finset.range (j + 1)) (co j) (fun i => i * r) (fun i _ => by positivity)
    fun i _ => (continuous_kap A c b).intervalIntegrable _ _).integrable_sq

/-- The isometry: `E|Δ_r^j N|² = ∫_0^∞ (∑_i (-1)^{j-i} (j choose i) Γ((ir-s)⁺))² ds`. -/
theorem integral_sq_fwdDiff_Npart (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (hW : GMCTilings.IsBMPath W P)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∫ ω, (fwdDiff r)^[j] (Npart A b c (W ω)) 0 ^ 2 ∂P =
      ∫ s in Ioi (0 : ℝ), comb (gch A b c 0) j r s ^ 2 := by
  simp only [fwdDiff_eq_sum, Npart]
  rw [Vk.integral_sq_oneSided_finset hW (Finset.range (j + 1)) (co j) (fun i => i * r) (fun i _ => by positivity)
    fun i _ => (continuous_kap A c b).intervalIntegrable _ _]
  simp only [kPrim_kap, comb]

/-- The two cases for the noise part. -/
theorem integral_sq_fwdDiff_Npart_cases (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (hW : GMCTilings.IsBMPath W P) {m : ℕ} (hm : 1 ≤ m) :
    (∃ l, l + 2 ≤ m ∧ ∃ k : ℝ, 0 < k ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        k * r ^ (2 * l + 3) ≤ ∫ ω, (fwdDiff r)^[l + 2] (Npart A b c (W ω)) 0 ^ 2 ∂P) ∨
      ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, (fwdDiff r)^[m] (Npart A b c (W ω)) 0 ^ 2 ∂P ≤ C * r ^ (2 * m + 1) := by
  classical
  have hg := isChain_gch A b c
  have hg0 : gch A b c 0 0 = 0 := by simp [gch, Dpart]
  by_cases h : ∃ l, l + 2 ≤ m ∧ gch A b c (l + 1) 0 ≠ 0
  · left
    obtain ⟨hl, hne⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hl, ?_⟩
    have h0 : ∀ i < Nat.find h + 1, gch A b c i 0 = 0 := by
      intro i hi
      cases i with
      | zero => exact hg0
      | succ i =>
        by_contra hne'
        exact Nat.find_min h (m := i) (by omega) ⟨by omega, hne'⟩
    obtain ⟨k, hk, hev⟩ := hg.comb_lower h0 hne
    refine ⟨k, hk, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    rwa [integral_sq_fwdDiff_Npart A b c hW _ (le_of_lt hr0)]
  · right
    push Not at h
    have h0 : ∀ i < m, gch A b c i 0 = 0 := by
      intro i hi
      cases i with
      | zero => exact hg0
      | succ i => exact h i (by omega)
    obtain ⟨C, hev⟩ := hg.comb_upper hm h0
    refine ⟨C, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    rwa [integral_sq_fwdDiff_Npart A b c hW _ (le_of_lt hr0)]

/-! ### The decomposition -/

variable {Y : Ω → C(ℝ, Fin n → ℝ)}

/-- The decomposition of the output, path by path, in the form used in Proposition 7.2 (ii). -/
theorem output_eq (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (hW0 : ∀ᵐ ω ∂P, W ω 0 = 0)
    (hsde : ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
      Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u = Dpart A c (Y ω 0) t + Npart A b c (W ω) t := by
  filter_upwards [hW0, hsde] with ω h0 h t ht
  refine integral_output_eq A b c (Y ω).continuous (W ω).continuous ht fun s hs => ?_
  have h1 := h 0 s hs.1
  rw [h0, sub_zero] at h1
  rw [add_assoc, ← h1]
  abel

/-- **The decomposition.** The integrated output of a finite linear system driven by a Brownian motion is `D + N`, with the
second moment bounds of the differences at `0`. Stationarity of `Y` and measurability of `Y` as a path are not needed. -/
theorem lti_decomp {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (hW : LBMHigherDim.Copy.IsBMPath W P)
    (hY : IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P)
    (hsde : ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
      Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) :
    ∃ D N : Ω → ℝ → ℝ,
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u = D ω t + N ω t) ∧
      (∀ j r, 0 < r → Integrable (fun ω => (fwdDiff r)^[j] (D ω) 0 ^ 2) P) ∧
      (∀ j r, 0 < r → Integrable (fun ω => (fwdDiff r)^[j] (N ω) 0 ^ 2) P) ∧
      (∀ j, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, (fwdDiff r)^[j] (D ω) 0 ^ 2 ∂P ≤ C * r ^ (2 * j)) ∧
      ((∃ l, l + 2 ≤ m ∧ ∃ k : ℝ, 0 < k ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
          k * r ^ (2 * l + 3) ≤ ∫ ω, (fwdDiff r)^[l + 2] (N ω) 0 ^ 2 ∂P) ∨
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, (fwdDiff r)^[m] (N ω) 0 ^ 2 ∂P ≤ C * r ^ (2 * m + 1)) := by
  have hW' : GMCTilings.IsBMPath W P := ⟨hW.1, hW.2, hW.3, hW.4, hW.5⟩
  have hy : ∀ i, MemLp (fun ω => Y ω 0 i) 2 P := fun i => (hY.hasGaussianLaw_eval (0, i)).memLp_two
  exact ⟨fun ω => Dpart A c (Y ω 0), fun ω => Npart A b c (W ω), output_eq A b c hW.zero hsde,
    fun j r _ => integrable_fwdDiff_Dpart A c hy j r,
    fun j r hr => integrable_fwdDiff_Npart A b c hW' j hr.le,
    integral_sq_fwdDiff_Dpart_le A c hy, integral_sq_fwdDiff_Npart_cases A b c hW' hm⟩

end Prob

end OddDimQuantumCones.Lt
