import NonposCharge.Proofs.S16Sha
import NonposCharge.Proofs.S03Rat

/-!
# Proposition 5.6 (`prop:chain`): chains

From Proposition 16.19 (`sharp_chains`), the events `𝓞_j` and the lower bound `𝔅_s ≥ c` for `s < 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

open Sha

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- An upper profile is at least `c > 0` on `Θ ∩ [0,1]`; `c` depends on `d, K, ξ` only. -/
theorem Sha.exists_le_profile (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {Θ : Set ℝ≥0} {K₀ : ℝ} {B : ℝ≥0 → ℝ},
      IsUpperProfile S ξ Θ K₀ B → ∀ s ∈ Θ, s ≤ 1 → c ≤ B s := by
  obtain ⟨h1, ⟨c, hc, h2⟩, -, -⟩ := inserted_distance_comparison.{_, _, 0, 0} hd K hξ hq
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega) K
  have ha : 0 < S₀.a ξ 1 := ((normalizer_upper_ratio hd hξ S₀).1 1).2.2
  have hp : 0 < (2 : ℝ) ^ (ξ ^ 2 / 2) := Real.rpow_pos_of_pos two_pos _
  refine ⟨c * S₀.a ξ 1 / (2 : ℝ) ^ (ξ ^ 2 / 2), by positivity, fun {Ω _ P S Θ K₀ B} hB s hs hs1 => ?_⟩
  rw [div_le_iff₀ hp]
  have h3 := h2 S 1
  have h4 := (h1 S s (1 - s)).2
  rw [add_tsub_cancel_of_le hs1] at h4
  have h5 : (2 : ℝ) ^ (ξ ^ 2 * ((1 - s : ℝ≥0) : ℝ) / 2) ≤ (2 : ℝ) ^ (ξ ^ 2 / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((1 - s : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (tsub_le_self : (1 : ℝ≥0) - s ≤ 1)
    nlinarith [sq_nonneg ξ]
  have h6 : ENNReal.ofReal (c * S.a ξ 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 / 2) * B s) := by
    rw [ENNReal.ofReal_mul hp.le]
    exact h3.trans (h4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h5) (hB.A_le s hs)))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.le (hB.pos s hs).le), S.a_eq S₀ ξ 1] at h6
  linarith

omit [NeZero d] in
/-- The triangle inequality along a chain. -/
theorem Sha.dist_chain_le {f : Space d → ℝ} (hf : Continuous f) {U : Set (Space d)} {p : ℕ → Space d} {g : ℕ → ℝ≥0∞} {k n : ℕ} (hkn : k ≤ n)
    (h : ∀ j, k ≤ j → j ≤ n → weightedDistanceIn ξ f U (p j) (p (j + 1)) ≤ g j) :
    weightedDistanceIn ξ f U (p k) (p (n + 1)) ≤ ∑ j ∈ Finset.Icc k n, g j := by
  induction n, hkn using Nat.le_induction with
  | base => simpa using h k le_rfl le_rfl
  | succ n hkn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    exact (weightedDistanceIn_triangle ξ hf U _ (p (n + 1)) _).trans
      (add_le_add (ih fun j h1 h2 => h j h1 (by omega)) (h _ (by omega) le_rfl))

omit [NeZero d] in
/-- The length for `H_t = H_j + H_{j,t}`, if `H_j ≤ b` on the path. -/
theorem Sha.length_le_of_split (hξ : 0 < ξ) {f g : Space d → ℝ} {Q : ℝ → Space d} {b : ℝ}
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, f (Q s) ≤ b + g (Q s)) :
    weightedLength ξ f Q ≤ ENNReal.ofReal (Real.exp (ξ * b)) * weightedLength ξ g Q := by
  change lfppLen ξ f Q ≤ _ * lfppLen ξ g Q
  unfold lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  nlinarith [hQ s hs]

/-- **Proposition 5.6** (`prop:chain`). -/
theorem chains (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
      let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
      ∀ x ∈ G.core, ∀ k : ℕ, X.depth D t ω ≤ k → (k : ℝ≥0) ≤ t → ∀ w : Zd d, (X.labels D t ω).IsNear k x w →
        (∃ (Q : ℕ → ℝ → Space d) (p : ℕ → Space d), p k = X.pt t k w ω ∧ p (⌊t⌋₊ + 1) = x ∧
          ∀ j : ℕ, k ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (p j) (p (j + 1)) ∧
            MapsTo (Q j) (Icc 0 1) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) ∧
            cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ G.dom ∧
            weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * B (t - j))) ∧
        weightedDistanceIn ξ (S.sharp t ω) G.dom (X.pt t k w ω) x ≤ ENNReal.ofReal (S.gCost ξ D t k x ω) ∧
        S.gCost ξ D t k x ω ≤ K₀ * B t *
          ∑ j ∈ Finset.Icc k ⌊t⌋₊, (2 : ℝ) ^ ((-(ξ * charge K ξ) + 1 / 25) * (j : ℝ)) * Real.exp (ξ * S.H 0 j x ω) := by
  obtain ⟨P₁, hP₁, hsharp⟩ := sharp_chains hd hP₀ hC₀
  obtain ⟨m₁, hm₁⟩ := hsharp K hξ hq G K₀
  obtain ⟨c, hc, hcB⟩ := Sha.exists_le_profile hd K hξ hq
  obtain ⟨m₂, hm₂⟩ := exists_poly_le P₁ (by norm_num : (0 : ℝ) < 1 / 50) one_pos
  obtain ⟨m₃, hm₃⟩ := exists_poly_le P₁ (by norm_num : (0 : ℝ) < 3 / 200) (by positivity : 0 < (1 + 1 / c)⁻¹)
  refine ⟨max m₁ (max m₂ m₃), fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  have hm₀1 : m₁ ≤ m₀ := (le_max_left _ _).trans hm₀
  have hm₀2 : m₂ ≤ m₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀
  have hm₀3 : m₃ ≤ m₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hm₀
  filter_upwards [hm₁ m₀ hm₀1 X Θ B hB t ht, ae_band_split hd S t] with ω hω hsplit
  intro D x hx k hk hkt w hw
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hgood : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hk.trans (by exact_mod_cast hkj)) (hcast j hj)
  have hΘ : ∀ j : ℕ, t - j ∈ Θ := fun j => by
    rcases hB.index with h | h
    · rw [h] at ht ⊢
      obtain ⟨n, rfl⟩ := ht
      exact ⟨n - j, by simp⟩
    · rw [h]; trivial
  have hBpos : ∀ j : ℕ, 0 < B (t - j) := fun j => hB.pos _ (hΘ j)
  have hBt : 0 < B t := hB.pos t ht
  have hK₀ : 0 < K₀ := by
    have h := hB.sub_le t ht 0 (by simp)
    simp only [Nat.cast_zero, tsub_zero, mul_zero, Real.rpow_zero, mul_one] at h
    exact pos_of_mul_pos_left (hBt.trans_le h) hBt.le
  have hplus : ∀ y ∈ G.dom, y ∈ G.domPlus := fun y hy => ⟨y, hy, fun i => by simp⟩
  have hδ : ∀ j : ℝ, Real.exp (ξ * (Real.log 2 / (200 * ξ) * j)) = (2 : ℝ) ^ (1 / 200 * j) := fun j => by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  obtain ⟨Q, p, hpk, hpx, hQ⟩ := hω x hx k hk hkt w hw
  have hxV : ∀ j : ℕ, x ∈ cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) := fun j i => by
    have h1 := hP₀.le_eval j j.cast_nonneg
    have h2 := one_le_rOne d
    have h3 := Sha.two_rpow_pos (j : ℝ)
    have : 0 ≤ P₀.eval (j : ℝ) := by linarith
    simp only [sub_self, abs_zero]; positivity
  -- (5.3)
  have hlen : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * B (t - j)) := fun j hkj hj => by
    obtain ⟨-, -, hdom, h1, h2⟩ := hQ j hkj hj
    have hmj := (hgood j hkj hj).1
    have hr := Sha.two_rpow_pos (j : ℝ)
    have hBj := hBpos j
    rcases hj.lt_or_eq with hlt | heq
    · refine (h1 hlt).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hBj.le))
      calc P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 * (2 : ℝ) ^ (1 / 50 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (hm₂ j (hm₀2.trans hmj)) hr.le
        _ = _ := by rw [one_mul, ← Real.rpow_add two_pos]; congr 1; ring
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
      have h6 := hm₃ j (hm₀3.trans hmj)
      have hE0 : 0 < E := Real.exp_pos _
      have hci : 0 < 1 + 1 / c := by positivity
      calc P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (B (t - j) + E)
          ≤ (1 + 1 / c)⁻¹ * (2 : ℝ) ^ (3 / 200 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) * ((1 + 1 / c) * (T * B (t - j))) := by gcongr
        _ = ((1 + 1 / c)⁻¹ * (1 + 1 / c)) * ((2 : ℝ) ^ (3 / 200 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) * T) * B (t - j) := by ring
        _ = _ := by
          rw [inv_mul_cancel₀ hci.ne', one_mul, hT, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 2; ring
  refine ⟨⟨Q, p, hpk, hpx, fun j hkj hj => ⟨(hQ j hkj hj).1, (hQ j hkj hj).2.1, (hQ j hkj hj).2.2.1, hlen j hkj hj⟩⟩, ?_, ?_⟩
  · -- the first inequality of (5.4)
    have hpos : ∀ j ∈ Finset.Icc k ⌊t⌋₊, 0 ≤ (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j x ω) := fun j _ => by
      have := hBpos j; positivity
    rw [← hpk, ← hpx]
    change _ ≤ ENNReal.ofReal (∑ j ∈ Finset.Icc k ⌊t⌋₊, (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j (p (⌊t⌋₊ + 1)) ω))
    rw [hpx, ENNReal.ofReal_sum_of_nonneg hpos, ← hpx]
    refine Sha.dist_chain_le (S.sharp t ω).continuous (Nat.le_floor hkt) fun j hkj hj => ?_
    rw [hpx]
    obtain ⟨h1, h2, hdom, -, -⟩ := hQ j hkj hj
    refine (fieldDistIn_le_lfppLen (IsPolygonal.isPcw h1) (h2.mono_right hdom)).trans ?_
    refine (Sha.length_le_of_split (ξ := ξ) hξ (g := fun z => S.H j t z ω) (b := S.H 0 j x ω + Real.log 2 / (200 * ξ) * j) fun s hs => ?_).trans ?_
    · have h3 := hsplit j (hcast j hj) (Q j s)
      have h4 := (hgood j hkj hj).2.2.2.1 (Q j s) (hplus _ (hdom (h2 hs))) x (hplus _ (hdom (hxV j))) fun i => (h2 hs i).trans (by
        have h5 := hP₀.le_eval j j.cast_nonneg
        have h6 := one_le_rOne d
        have h7 := Sha.two_rpow_pos (j : ℝ)
        have h8 : 0 ≤ P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := mul_nonneg (by linarith) h7.le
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
  · -- the second inequality of (5.4)
    change ∑ j ∈ Finset.Icc k ⌊t⌋₊, (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j) * Real.exp (ξ * S.H 0 j x ω) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 := hB.sub_le t ht j (hcast j hj.2)
    calc (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * B (t - j)
        ≤ (2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * (K₀ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ)) * B t) := by gcongr
      _ = K₀ * B t * ((2 : ℝ) ^ (-(1 - 1 / 40) * (j : ℝ)) * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ))) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add two_pos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        unfold chi; nlinarith

end NonposCharge.Proofs
