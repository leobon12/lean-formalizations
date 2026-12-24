import ThickPoints.OmProb

/-! # G10, part 5: the lattice point, the Gram bound at the noise scales, the size of the net -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT2
open scoped ENNReal

namespace ThickPoints.Om

variable {d : ℕ} {K : Space d → ℝ}

/-- The chains of G10, for the level `lev`. -/
def chains (X : Finset (Space d)) (ρ lev : ℝ) : Set (EuclideanSpace ℝ X) :=
  {h | ∃ (r : ℕ) (γ : ℕ → X), (γ 0 : Space d) ∈ cube 1 ∧ (γ r : Space d) ∉ cube 2 ∧ (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧ ∀ i ≤ r, lev ≤ h (γ i)}

/-- The chains of length at least `7/2` in one coordinate, which start in `Q_{5/2}`. -/
def longChains (X : Finset (Space d)) (ρ lev : ℝ) : Set (EuclideanSpace ℝ X) :=
  {h | ∃ (r : ℕ) (γ : ℕ → X), (∀ i, |(γ 0 : Space d) i| ≤ 5 / 2) ∧ (∃ i, 7 / 2 ≤ |(γ r : Space d) i - (γ 0 : Space d) i|) ∧
    (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧ ∀ i ≤ r, lev ≤ h (γ i)}

/-- The lattice points near `Q_{5/2}`. -/
abbrev Lat (d : ℕ) : Type := Fin d → Finset.Icc (-3 : ℤ) 3

def Lat.pt (z : Lat d) : Space d := WithLp.toLp 2 fun i => ((z i : ℤ) : ℝ)

theorem card_lat_pos : 0 < Fintype.card (Lat d) := by
  have : Nonempty (Lat d) := ⟨fun _ => ⟨0, by simp⟩⟩
  exact Fintype.card_pos

/-- **Translation.** One of the lattice points sees a crossing from `Q_1` to the outside of `Q_2` with a fixed part of the probability. -/
theorem translate (N : ℕ) (X : Finset (Space d)) (hX : (Matrix.of fun x y : X => bandCov K 0 N x y).PosSemidef) (ρ lev : ℝ) {p : ℝ}
    (h : ENNReal.ofReal p ≤ multivariateGaussian 0 (Matrix.of fun x y : X => bandCov K 0 N x y) (longChains X ρ lev)) :
    ∃ X' : Finset (Space d), ENNReal.ofReal (p / Fintype.card (Lat d)) ≤ multivariateGaussian 0 (Matrix.of fun x y : X' => bandCov K 0 N x y) (chains X' ρ lev) := by
  classical
  let Xz : Lat d → Finset (Space d) := fun z => X.image fun x => x - z.pt
  let e : ∀ z, Xz z → X := fun z y => ⟨(y : Space d) + z.pt, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.2
    rw [← hxy, sub_add_cancel]; exact hx⟩
  let f : ∀ z, X → Xz z := fun z x => ⟨(x : Space d) - z.pt, Finset.mem_image_of_mem _ x.2⟩
  have hef : ∀ z x, e z (f z x) = x := fun z x => Subtype.ext (sub_add_cancel _ _)
  let R : ∀ z, EuclideanSpace ℝ X → EuclideanSpace ℝ (Xz z) := fun z h => WithLp.toLp 2 fun y => h (e z y)
  set μ := multivariateGaussian 0 (Matrix.of fun x y : X => bandCov K 0 N x y) with hμ
  have hR : ∀ z, μ.map (R z) = multivariateGaussian 0 (Matrix.of fun x y : Xz z => bandCov K 0 N x y) := by
    intro z
    refine (map_relabel hX (e z)).trans ?_
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [← bandCov_sub 0 N _ _ z.pt, add_sub_cancel_right, add_sub_cancel_right]
  have hsub : longChains X ρ lev ⊆ ⋃ z, R z ⁻¹' chains (Xz z) ρ lev := by
    rintro h ⟨r, γ, h0, ⟨i, hi⟩, h2, h3⟩
    have hz : ∀ i, round ((γ 0 : Space d) i) ∈ Finset.Icc (-3 : ℤ) 3 := by
      intro i
      have h4 := abs_le.1 (h0 i)
      have h5 := abs_le.1 (abs_sub_round ((γ 0 : Space d) i))
      have h6 : (-4 : ℝ) < round ((γ 0 : Space d) i) := by linarith [h4.1, h5.2]
      have h7 : (round ((γ 0 : Space d) i) : ℝ) < 4 := by linarith [h4.2, h5.1]
      have h6' : (-4 : ℤ) < round ((γ 0 : Space d) i) := by exact_mod_cast h6
      have h7' : round ((γ 0 : Space d) i) < 4 := by exact_mod_cast h7
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    let z : Lat d := fun i => ⟨_, hz i⟩
    have hco : ∀ (x : Space d) i, (x - z.pt) i = x i - round ((γ 0 : Space d) i) := fun x i => rfl
    refine mem_iUnion.2 ⟨z, r, fun j => f z (γ j), fun i => ?_, fun hr => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · change |((γ 0 : Space d) - z.pt) i| ≤ 1
      rw [hco]; exact (abs_sub_round _).trans (by norm_num)
    · have h4 : |((γ r : Space d) - z.pt) i| ≤ 2 := hr i
      rw [hco] at h4
      have h5 := abs_sub_round ((γ 0 : Space d) i)
      have h6 : |(γ r : Space d) i - (γ 0 : Space d) i| ≤ 2 + 1 / 2 := by
        rw [show (γ r : Space d) i - (γ 0 : Space d) i = ((γ r : Space d) i - round ((γ 0 : Space d) i)) - ((γ 0 : Space d) i - round ((γ 0 : Space d) i)) by ring]
        exact (abs_sub _ _).trans (add_le_add h4 h5)
      linarith
    · change ‖((γ (j + 1) : Space d) - z.pt) - ((γ j : Space d) - z.pt)‖ ≤ ρ
      rw [sub_sub_sub_cancel_right]; exact h2 j hj
    · change lev ≤ h (e z (f z (γ j)))
      rw [hef]; exact h3 j hj
  have hc : (0 : ℝ) < Fintype.card (Lat d) := by exact_mod_cast card_lat_pos
  by_contra hno
  simp only [not_exists, not_le] at hno
  have h1 : ∀ z, μ (R z ⁻¹' chains (Xz z) ρ lev) < ENNReal.ofReal (p / Fintype.card (Lat d)) := by
    intro z
    refine lt_of_le_of_lt ?_ (hno (Xz z))
    rw [← hR z]
    exact Measure.le_map_apply (by fun_prop) _
  have : Nonempty (Lat d) := ⟨fun _ => ⟨0, by simp⟩⟩
  have h2 : μ (longChains X ρ lev) < ENNReal.ofReal p := by
    calc μ (longChains X ρ lev) ≤ ∑ z, μ (R z ⁻¹' chains (Xz z) ρ lev) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ < ∑ _z : Lat d, ENNReal.ofReal (p / Fintype.card (Lat d)) := ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => h1 z
      _ = ENNReal.ofReal p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
  exact absurd h (not_le.2 h2)

/-- The size of the net. -/
theorem net_numbers {M n Q : ℕ} {B p : ℝ} (hQ1 : (1 : ℝ) ≤ Q) (hQ : 16 * B ≤ Q) (hsq : √p = (1 / 4 : ℝ) ^ (M + 2)) (hn : 4 * (Q : ℝ) ^ 2 * (1 / 2) ^ n ≤ 1 / 4) :
    ∃ m₁ : ℕ, 1 ≤ m₁ ∧ 4 * B * 2 ^ ((M + 1) * n) * (4 / m₁) ≤ 1 ∧ (m₁ + 1 : ℝ) ^ 2 * (2 * √p) ^ n ≤ 1 / 4 := by
  set E : ℝ := 2 ^ ((M + 1) * n) with hE
  have hE1 : 1 ≤ E := one_le_pow₀ one_le_two
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, m₁ = Q * 2 ^ ((M + 1) * n) := ⟨_, rfl⟩
  have hm₁c : (m₁ : ℝ) = Q * E := by rw [hm₁, hE]; push_cast; rfl
  have hm₁1 : (1 : ℝ) ≤ m₁ := by rw [hm₁c]; nlinarith
  have hnet : 4 * B * 2 ^ ((M + 1) * n) * (4 / m₁) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by linarith), hm₁c, ← hE]
    nlinarith [mul_le_mul_of_nonneg_right hQ (by linarith : (0 : ℝ) ≤ E)]
  have hsmall : (m₁ + 1 : ℝ) ^ 2 * (2 * √p) ^ n ≤ 1 / 4 := by
    have h1 : (m₁ + 1 : ℝ) ^ 2 ≤ 4 * Q ^ 2 * E ^ 2 := by
      calc (m₁ + 1 : ℝ) ^ 2 ≤ (2 * m₁) ^ 2 := by gcongr; linarith
        _ = _ := by rw [hm₁c]; ring
    have h2 : E ^ 2 * (2 * √p) ^ n ≤ (1 / 2) ^ n := by
      have h3 : E ^ 2 = (4 ^ (M + 1)) ^ n := by
        rw [hE, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      rw [h3, ← mul_pow, hsq]
      refine pow_le_pow_left₀ (by positivity) (le_of_eq ?_) n
      rw [one_div, inv_pow, pow_succ (4 : ℝ) (M + 1)]
      field_simp; norm_num
    calc _ ≤ 4 * (Q : ℝ) ^ 2 * E ^ 2 * (2 * √p) ^ n := by gcongr
      _ = 4 * (Q : ℝ) ^ 2 * (E ^ 2 * (2 * √p) ^ n) := by ring
      _ ≤ 4 * (Q : ℝ) ^ 2 * (1 / 2) ^ n := by gcongr
      _ ≤ _ := hn
  exact ⟨m₁, by exact_mod_cast hm₁1, hnet, hsmall⟩

/-- **The Gram bound** of G8 for the functions `χ_{k,j}D_k` at the noise scales `ℓ_k/L`, `L = 2^{a+1}`. -/
theorem Surf.gram {n : ℕ} {J : Type} [Fintype J] {C κ A : ℝ} {N₁ M : ℕ} {c : Fin n → J → Space d} {χ : Fin n → J → Space d → ℝ} {D : Fin n → (Fin n → J → ℝ) → Space d → ℝ}
    {pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d} (hS : Surf C κ A N₁ M c χ D pos) (hC0 : 0 ≤ C) (hM : 1 ≤ M) {a : ℕ} {L τ : ℝ} (hL : L = 2 ^ (a + 1)) {N : ℕ}
    (hnM : M * n ≤ N - (a + 1)) (hNa : a + 1 ≤ N)
    (hcov : ∀ (s : Fin n → ℝ) (c : Fin n → J → Space d) (φ : Fin n → J → Space d → ℝ),
      (∀ k, (2 : ℝ)⁻¹ ^ N ≤ s k ∧ 2 * s k ≤ 1) → (∀ k k', k < k' → 2 * s k' ≤ s k) →
      (∀ k j, Measurable (φ k j)) → (∀ k j x, |φ k j x| ≤ C) → (∀ k j x, φ k j x ≠ 0 → ‖x - c k j‖ ≤ L * s k) → (∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ L * s k} ≤ N₁) →
      ∀ (X : Finset (Space d)) (a : Space d → ℝ),
        ∑ k, ∑ j, (∑ x ∈ X, a x * (τ * avgOp K (s k) (φ k j) x)) ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, a x * a y * bandCov K 0 N x y) :
    ∀ η : Fin n → J → ℝ, (∀ k j, |η k j| ≤ A) → ∀ (X : Finset (Space d)) (b : Space d → ℝ),
      ∑ k : Fin n, ∑ j, (∑ x ∈ X, b x * (τ * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k η y) x)) ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, b x * b y * bandCov K 0 N x y := by
  have hL0 : 0 < L := by rw [hL]; positivity
  have hpow : ∀ k : ℕ, L * ((2 : ℝ)⁻¹ ^ (M * k) / L) = (2 : ℝ)⁻¹ ^ (M * k) := fun k => mul_div_cancel₀ _ hL0.ne'
  have hscale : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (M * k) / L = (2 : ℝ)⁻¹ ^ (M * k + (a + 1)) := fun k => by
    rw [pow_add, hL, inv_pow 2 (a + 1), div_eq_mul_inv]
  have hhalf0 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hhalf1 : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  have hsep : ∀ k k' : ℕ, k < k' → 2 * ((2 : ℝ)⁻¹ ^ (M * k') / L) ≤ (2 : ℝ)⁻¹ ^ (M * k) / L := by
    intro k k' hk
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h1 : M * k + 1 ≤ M * k' := by nlinarith
    calc 2 * (2 : ℝ)⁻¹ ^ (M * k') ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k + 1) := by gcongr 2 * ?_; exact pow_le_pow_of_le_one hhalf0 hhalf1 h1
      _ = _ := by rw [pow_succ]; ring
  intro η hη X b
  refine hcov (fun k => (2 : ℝ)⁻¹ ^ (M * k.1) / L) c (fun k j y => χ k j y * D k η y) (fun k => ⟨?_, ?_⟩) (fun k k' hk => hsep k k' hk) (fun k j => ?_)
    (hS.bound η hη) (fun k j x hx => ?_) (fun k x => ?_) X b
  · simp only [hscale]
    refine pow_le_pow_of_le_one hhalf0 hhalf1 ?_
    have h1 : M * (k.1 + 1) ≤ M * n := Nat.mul_le_mul_left _ k.2
    have h2 : M * (k.1 + 1) = M * k.1 + M := by ring
    omega
  · simp only [hscale]
    rw [← add_assoc, pow_succ, mul_comm (2 : ℝ), mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    exact pow_le_one₀ hhalf0 hhalf1
  · have h1 : LipschitzWith (Real.toNNReal (C * 2 ^ (M * k.1))) fun y => χ k j y * D k η y := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact hS.lip η hη k j x y
    exact h1.continuous.measurable
  · simp only [hpow]; exact (hS.cutoff k j x).2 (left_ne_zero_of_mul hx)
  · simp only [hpow]
    refine (Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)).trans (hS.overlap k x)
    have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (M * k.1) := by positivity
    have h2 : ‖x - c k j‖ ≤ (2 : ℝ)⁻¹ ^ (M * k.1) := hj
    change ‖x - c k j‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k.1)
    linarith

end ThickPoints.Om
