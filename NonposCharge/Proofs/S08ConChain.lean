import NonposCharge.Proofs.S08ConLev

/-!
# The chain of Proposition 5.6 with half of the cost

`chain_half`: for `x ∈ 𝖪` and `M_t ≤ k ≤ t` the mesh point `X^k_{v_k(x)}` and `x` are joined in `C_{P₀(k)2^{-k}}(x)` by a polygonal path with `len_{H_t} ≤ ½ 𝔤_k(x)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

open Sha

variable {d : ℕ}

/-- Paths along a finite chain. -/
theorem joined_sum {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) {V : Set (Space d)} {p : ℕ → Space d} {g : ℕ → ℝ≥0∞} {k n : ℕ} (hkn : k ≤ n)
    (h : ∀ j, k ≤ j → j ≤ n → Joined ξ f V (p j) (p (j + 1)) (g j)) : Joined ξ f V (p k) (p (n + 1)) (∑ j ∈ Finset.Icc k n, g j) := by
  induction n, hkn using Nat.le_induction with
  | base => simpa using h k le_rfl le_rfl
  | succ n hkn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    exact (ih fun j h1 h2 => h j h1 (by omega)).trans hf (h _ (by omega) le_rfl)

/-- `P₀(k)2^{-k}` is nonincreasing for large `k`. -/
theorem exists_rad_succ_le {P₀ : Polynomial ℝ} (h : ∀ i, 0 ≤ P₀.coeff i) : ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
    P₀.eval ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_eval_succ_le h
  refine ⟨m, fun k hk => ?_⟩
  have h1 := hm k hk
  have h2 : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    nth_rewrite 2 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have h3 := Sha.two_rpow_pos ((k + 1 : ℕ) : ℝ)
  rw [h2]
  push_cast at h1 h3 ⊢
  nlinarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem chain_half (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
      let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
      ∀ x ∈ G.core, ∀ k : ℕ, X.depth D t ω ≤ k → (k : ℝ≥0) ≤ t → ∀ w : Zd d, (X.labels D t ω).IsNear k x w →
        Joined ξ (S.sharp t ω) (cbox x (rad D k)) (X.pt t k w ω) x (ENNReal.ofReal (1 / 2 * S.gCost ξ D t k x ω)) := by
  obtain ⟨P₁, hP₁, hsharp⟩ := sharp_chains hd hP₀ hC₀
  obtain ⟨m₁, hm₁⟩ := hsharp K hξ hq G K₀
  obtain ⟨c, hc, hcB⟩ := Sha.exists_le_profile hd K hξ hq
  obtain ⟨m₂, hm₂⟩ := exists_poly_le P₁ (by norm_num : (0 : ℝ) < 1 / 50) one_half_pos
  obtain ⟨m₃, hm₃⟩ := exists_poly_le P₁ (by norm_num : (0 : ℝ) < 3 / 200) (by positivity : 0 < 1 / 2 * (1 + 1 / c)⁻¹)
  obtain ⟨m₄, hm₄⟩ := exists_rad_succ_le hP₀.coeff_nonneg
  refine ⟨max (max m₁ m₄) (max m₂ m₃), fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  have hm₀1 : m₁ ≤ m₀ := by omega
  filter_upwards [hm₁ m₀ hm₀1 X Θ B hB t ht, ae_band_split hd S t] with ω hω hsplit
  intro D x hx k hk hkt w hw
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hgood : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hk.trans (by exact_mod_cast hkj)) (hcast j hj)
  have hm₀k : m₀ ≤ k := (hgood k le_rfl (Nat.le_floor hkt)).1
  have hanti : ∀ j, k ≤ j → rad D j ≤ rad D k := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hm₄ n (by omega)).trans ih
  have hΘ : ∀ j : ℕ, t - j ∈ Θ := fun j => by
    rcases hB.index with h | h
    · rw [h] at ht ⊢
      obtain ⟨n, rfl⟩ := ht
      exact ⟨n - j, by simp⟩
    · rw [h]; trivial
  have hBpos : ∀ j : ℕ, 0 < B (t - j) := fun j => hB.pos _ (hΘ j)
  have hplus : ∀ y ∈ G.dom, y ∈ G.domPlus := fun y hy => ⟨y, hy, fun i => by simp⟩
  have hδ : ∀ j : ℝ, Real.exp (ξ * (Real.log 2 / (200 * ξ) * j)) = (2 : ℝ) ^ (1 / 200 * j) := fun j => by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  obtain ⟨Q, p, hpk, hpx, hQ⟩ := hω x hx k hk hkt w hw
  have hr0 : ∀ j : ℕ, 0 ≤ P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := fun j => by
    have h1 := hP₀.le_eval j j.cast_nonneg
    have h2 := one_le_rOne d
    exact mul_nonneg (by linarith) (Sha.two_rpow_pos _).le
  have hxV : ∀ j : ℕ, x ∈ cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) := fun j i => by
    simpa only [sub_self, abs_zero] using hr0 j
  have hlen : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤
      ENNReal.ofReal (1 / 2 * ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * B (t - j))) := fun j hkj hj => by
    obtain ⟨-, -, hdom, h1, h2⟩ := hQ j hkj hj
    have hmj := (hgood j hkj hj).1
    have hr := Sha.two_rpow_pos (j : ℝ)
    have hBj := hBpos j
    rcases hj.lt_or_eq with hlt | heq
    · refine (h1 hlt).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hBj.le
      calc P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 2 * (2 : ℝ) ^ (1 / 50 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (hm₂ j (by omega)) hr.le
        _ = _ := by rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
    · refine (h2 heq).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsup : supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) ≤ Real.log 2 / (200 * ξ) * j := by
        refine csSup_le ⟨_, x, hxV j, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (le_abs_self _).trans ((hgood j hkj hj).2.2.2.2 heq z (hplus z (hdom hz)))
      have hE := (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsup hξ.le)).trans_eq (hδ j)
      set E := Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))))
      set T := (2 : ℝ) ^ (1 / 200 * (j : ℝ)) with hT
      have hT1 : 1 ≤ T := Real.one_le_rpow one_le_two (by positivity)
      have hcBj : c ≤ B (t - j) := hcB hB _ (hΘ j) (by
        rw [heq, tsub_le_iff_left, add_comm]; exact (Nat.lt_floor_add_one t).le.trans_eq (by ring))
      have h3 : B (t - j) + E ≤ (1 + 1 / c) * (T * B (t - j)) := by
        have h4 : B (t - j) ≤ T * B (t - j) := le_mul_of_one_le_left hBj.le hT1
        have h5 : T ≤ 1 / c * (T * B (t - j)) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left hcBj (by linarith)
        linarith
      have h6 := hm₃ j (by omega)
      have hE0 : 0 < E := Real.exp_pos _
      have hci : 0 < 1 + 1 / c := by positivity
      calc P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (B (t - j) + E)
          ≤ 1 / 2 * (1 + 1 / c)⁻¹ * (2 : ℝ) ^ (3 / 200 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) * ((1 + 1 / c) * (T * B (t - j))) := by gcongr
        _ = 1 / 2 * (((1 + 1 / c)⁻¹ * (1 + 1 / c)) * ((2 : ℝ) ^ (3 / 200 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) * T) * B (t - j)) := by ring
        _ = _ := by
          rw [inv_mul_cancel₀ hci.ne', one_mul, hT, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 3; ring
  have hpos : ∀ j ∈ Finset.Icc k ⌊t⌋₊, 0 ≤ 1 / 2 * ((2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j x ω)) := fun j _ => by
    have := hBpos j; positivity
  have hmain := joined_sum (ξ := ξ) (S.sharp t ω).continuous (V := cbox x (rad D k)) (p := p)
    (g := fun j => ENNReal.ofReal (1 / 2 * ((2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j x ω))))
    (Nat.le_floor hkt) fun j hkj hj => by
      obtain ⟨h1, h2, hdom, -, -⟩ := hQ j hkj hj
      refine ⟨Q j, h1, h2.mono_right (cbox_le (hanti j hkj)), ?_⟩
      refine (Sha.length_le_of_split (ξ := ξ) hξ (g := fun z => S.H j t z ω) (b := S.H 0 j x ω + Real.log 2 / (200 * ξ) * j) fun s hs => ?_).trans ?_
      · have h3 := hsplit j (hcast j hj) (Q j s)
        have h4 := (hgood j hkj hj).2.2.2.1 (Q j s) (hplus _ (hdom (h2 hs))) x (hplus _ (hdom (hxV j))) fun i => (h2 hs i).trans (by
          have h8 := hr0 j
          change _ ≤ 16 * P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))
          linarith)
        rw [Setup.sharp_apply, h3]
        linarith [(abs_le.1 h4).2]
      · refine (mul_le_mul' le_rfl (hlen j hkj hj)).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, Real.exp_add, hδ]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h9 : (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) = (2 : ℝ) ^ (1 / 200 * (j : ℝ)) * (2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [h9]; ring
  rw [hpk, hpx, ← ENNReal.ofReal_sum_of_nonneg hpos, ← Finset.mul_sum] at hmain
  exact hmain

end NonposCharge.Proofs.Con
