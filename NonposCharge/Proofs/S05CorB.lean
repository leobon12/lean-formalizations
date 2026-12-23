import NonposCharge.Proofs.S05CorA

/-!
# Proposition 5.8 (`prop:core`), first part: the length bound
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S05Cor

open Sha NonposCharge.Proofs.Con

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The constant `C₁` in `Y`. -/
def cOne (K : NoiseKernel d) (ξ : ℝ) : ℝ := 2 * d + |chi K ξ + 1 / 100| + 1

omit [NeZero d] in
theorem cOne_pos (K : NoiseKernel d) (ξ : ℝ) : 0 < cOne K ξ := by unfold cOne; positivity

/-- A `Good` from the good depth, with given vertices at the points of `𝖪` on the level `l`. -/
theorem exists_good (hd : 3 ≤ d) (hξ : 0 < ξ) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P, ∀ l : ℕ, X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ l → l ≤ ⌊t⌋₊ →
        ∀ v₀ : Space d → Zd d, (∀ x ∈ G.core, (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).IsNear l x (v₀ x)) →
          ∃ v : ℕ → Space d → Zd d, (∀ x ∈ G.core, v l x = v₀ x) ∧ Good X ⟨G, C₀, P₀, m₀, B⟩ t ω l v := by
  classical
  obtain ⟨m₂, hm₂⟩ := exists_rad_succ_le hP₀.coeff_nonneg
  obtain ⟨m₃, hm₃⟩ := exists_poly_le P₀ one_pos G.rad_pos
  obtain ⟨m₄, hm₄⟩ := exists_poly_le ((Polynomial.C 12 * P₀ + 1) * P₀ * Polynomial.C (2 * C₀)) (by norm_num : (0 : ℝ) < 1 / 50)
    (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨max m₂ (max m₃ m₄), fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  filter_upwards [ae_band_split hd S t] with ω hsplit
  intro l hl hlT v₀ hv₀
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hgood : ∀ j, l ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hl.trans (by exact_mod_cast hkj)) (hcast j hj)
  have hm₀l : m₀ ≤ l := (hgood l le_rfl hlT).1
  have hv : ∀ (i : ℕ) (x : Space d), ∃ w : Zd d, (l ≤ i → i ≤ ⌊t⌋₊ → (X.labels D t ω).IsNear i x w) ∧ (i = l → x ∈ G.core → w = v₀ x) := fun i x => by
    by_cases h : l ≤ i ∧ i ≤ ⌊t⌋₊
    · by_cases h' : i = l ∧ x ∈ G.core
      · exact ⟨v₀ x, fun _ _ => by rw [h'.1]; exact hv₀ x h'.2, fun _ _ => rfl⟩
      · obtain ⟨w, hw⟩ := (hP₀.component (X.labels D t ω) i G.isBounded_dom h.2 (hgood i h.1 h.2).2.1).2 x
        exact ⟨w, fun _ _ => hw, fun h1 h2 => absurd ⟨h1, h2⟩ h'⟩
    · exact ⟨v₀ x, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun _ _ => rfl⟩
  choose v hv using hv
  exact ⟨v, fun x hx => (hv l x).2 rfl hx,
    { hξ := hξ
      poly := hP₀
      C₀_pos := hC₀
      split := fun i hi z => hsplit i (hcast i hi) z
      B_pos := fun i => by
        refine hB.pos _ ?_
        rcases hB.index with h | h
        · rw [h] at ht ⊢
          obtain ⟨n, rfl⟩ := ht
          exact ⟨n - i, by simp⟩
        · rw [h]; trivial
      near := fun i hi hiT x => (hv i x).1 hi hiT
      evR := fun i hi hiT => (hgood i hi hiT).2.1
      evO := fun i hi hiT => (hgood i hi hiT).2.2.2
      rad_le := fun i hi => by
        have h1 := hm₃ i (by omega)
        have h2 : (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
        calc P₀.eval (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ)) ≤ G.rad * (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Sha.two_rpow_pos _).le
          _ = G.rad := by rw [mul_assoc, h2, mul_one]
      rad_succ := fun i hi => hm₂ i (by omega)
      bud := fun i hi => by simpa using hm₄ i (by omega) }⟩

/-- **Proposition 5.8** (`prop:core`), the graph and (5.5). -/
theorem core_length (hd : 3 ≤ d) (hξ : 0 < ξ) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
        (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
        let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
        ∀ M : ℕ, X.depth D t ω = M → ∀ v : Space d → Zd d, (∀ x ∈ G.core, (X.labels D t ω).IsNear M x (v x)) →
          ∃ (N : ℕ) (Q : Fin N → ℝ → Space d) (p p' : Fin N → Space d),
            (∀ i, IsPolygonal (Q i) (p i) (p' i) ∧ MapsTo (Q i) (Icc 0 1) G.dom) ∧
            IsConnected (⋃ i, Q i '' Icc 0 1) ∧ (∀ x ∈ G.core, X.pt t M (v x) ω ∈ ⋃ i, Q i '' Icc 0 1) ∧
            ∑ i, weightedLength ξ (S.sharp t ω) (Q i) ≤ ENNReal.ofReal (X.coreY D (cOne K ξ) t ω * B t) := by
  obtain ⟨m₁, hm₁⟩ := exists_good (K := K) hd hξ G K₀ hP₀ hC₀
  obtain ⟨N, hN⟩ := S05Mta.exists_geo_bound G
  obtain ⟨R, hR, hcR⟩ : ∃ R : ℝ, 1 ≤ R ∧ G.core ⊆ cbox 0 R := ⟨max 1 N, le_max_left _ _, fun x hx i => by
    rw [PiLp.zero_apply, sub_zero]
    exact (hN x (S05Mta.dom_sub_domPlus G (G.core_subset hx)) i).trans (le_max_right _ _)⟩
  set E : ℝ := (2 * N + 5) ^ d * (2 * (3 * (R + 1)) ^ d) * (2 * C₀) * K₀ with hE
  obtain ⟨m₂, hm₂⟩ := exists_poly_le (Polynomial.C E * P₀) one_pos one_pos
  refine ⟨max m₁ m₂, fun m₀ hm₀ Ω _ P S X Θ B hB t ht => ?_⟩
  filter_upwards [hm₁ m₀ ((le_max_left _ _).trans hm₀) X Θ B hB t ht] with ω hω
  intro D M hM v₀ hv₀
  obtain ⟨m, hm, hm0, hmt⟩ := X.depth_mem D t ω (by rw [hM]; exact ENat.natCast_lt_top M)
  have hmM : m = M := by rw [hM] at hm; exact_mod_cast hm.symm
  subst hmM
  have hlT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
  obtain ⟨v, hvv, h⟩ := hω m hM.le hlT v₀ hv₀
  set s := supOn (fun x => |S.H 0 (m : ℝ) x ω|) G.dom with hs
  have hbs : ∀ z ∈ D.geo.dom, S.H 0 m z ω ≤ s := fun z hz =>
    (le_abs_self _).trans (le_supOn (f := fun x => |S.H 0 (m : ℝ) x ω|) (S.continuous_H m.cast_nonneg ω).abs G.isBounded_dom hz)
  obtain ⟨n, Q, p, p', h1, h2, h3, h4⟩ := exists_star hd h hlT hR hcR hN hbs
  refine ⟨n, Q, p, p', h1, h2, fun x hx => by rw [← hvv x hx]; exact h3 x hx, h4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hY : X.coreY D (cOne K ξ) t ω = (2 : ℝ) ^ (cOne K ξ * (m : ℝ)) * Real.exp (ξ * s) := by
    unfold MeshPoints.coreY; rw [hM]; rfl
  have hBt := hB.pos t ht
  have hP := h.eval_ge m
  have hBl : D.B (t - m) ≤ K₀ * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * m) * B t := hB.sub_le t ht m hmt
  have hm0' : (0 : ℝ) ≤ m := m.cast_nonneg
  set T := (2 : ℝ) ^ (m : ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
  have e1 : Real.exp (d * Real.log 2 * m) = T ^ d := by
    rw [hT, ← Real.rpow_mul_natCast two_pos.le, Real.rpow_def_of_pos two_pos]; congr 1; ring
  have e2 : (2 : ℝ) ^ (-(m : ℝ)) = T⁻¹ := Real.rpow_neg two_pos.le _
  have hbud : E * P₀.eval (m : ℝ) ≤ T := by
    have := hm₂ m (((le_max_right _ _).trans hm₀).trans hm0)
    rwa [Polynomial.eval_mul, Polynomial.eval_C, one_mul, one_mul] at this
  have hchi : (2 : ℝ) ^ ((chi K ξ + 1 / 100) * m) ≤ (2 : ℝ) ^ (|chi K ξ + 1 / 100| * m) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (le_abs_self _) hm0')
  have e3 : (2 : ℝ) ^ (cOne K ξ * (m : ℝ)) = T ^ d * T ^ d * (2 : ℝ) ^ (|chi K ξ + 1 / 100| * m) * T := by
    rw [hT, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; unfold cOne; ring
  rw [hY, e1, e3]
  have hDC : D.C₀ = C₀ := rfl
  have hDP : D.P₀ = P₀ := rfl
  rw [hDP] at hP ⊢
  unfold Con.unit
  rw [e2, hDC, div_inv_eq_mul, mul_pow]
  have hR1 : 0 < R + 1 := by linarith
  set c := (2 : ℝ) ^ ((chi K ξ + 1 / 100) * m) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos two_pos _
  have hTinv : T⁻¹ ≤ 1 := by
    rw [hT, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  calc (2 * (N : ℝ) + 5) ^ d * T ^ d * (2 * ((3 * (R + 1)) ^ d * T ^ d) * (Real.exp (ξ * s) * (P₀.eval (m : ℝ) * (2 * C₀ * T⁻¹ * D.B (t - m)))))
      ≤ (2 * (N : ℝ) + 5) ^ d * T ^ d * (2 * ((3 * (R + 1)) ^ d * T ^ d) * (Real.exp (ξ * s) * (P₀.eval (m : ℝ) * (2 * C₀ * 1 * (K₀ * c * B t))))) := by
        have hB0 := h.B_pos m
        have : 0 ≤ K₀ * c * B t := hB0.le.trans hBl
        gcongr
    _ = (E * P₀.eval (m : ℝ)) * (T ^ d * T ^ d * c * Real.exp (ξ * s) * B t) := by rw [hE]; ring
    _ ≤ T * (T ^ d * T ^ d * c * Real.exp (ξ * s) * B t) := mul_le_mul_of_nonneg_right hbud (by positivity)
    _ ≤ T * (T ^ d * T ^ d * (2 : ℝ) ^ (|chi K ξ + 1 / 100| * m) * Real.exp (ξ * s) * B t) := by gcongr
    _ = _ := by ring

end NonposCharge.Proofs.S05Cor
