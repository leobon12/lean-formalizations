import ChargeContinuity.D1Route
import ChargeContinuity.SkelD

/-!
# `StD1`, part 6: from the data `Det` to the event `LocEv`

`exists_loc`: constants `C`, `Φ` for all `t ∈ [a,b]`, `N`, fields. `κ = a log 2/4`, `c₁ = min(1, 2κ)`, so `c₁` depends on `a` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1
open A1 (InT)

variable {d : ℕ}

theorem exists_rd {Λ' w₀ : ℝ} (hΛ : 0 ≤ Λ') (hw : 0 < w₀) : ∃ J : ℕ, 2 ≤ J ∧ ∀ j, J ≤ j → rd Λ' j ≤ w₀ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hw (by norm_num : (2 : ℝ)⁻¹ < 1)
  set k : ℕ := max 2 (max n ⌈16 * Λ'⌉₊)
  have h2 : 2 ≤ k := le_max_left _ _
  have h3 : n ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 16 * Λ' ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨k + sh k, by omega, fun j hj => (rd_anti hΛ (by omega) hj).trans ((rd_shift hΛ (by linarith)).trans ?_)⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3).trans hn.le

/-- **`Det` gives `LocEv`** -/
theorem exists_loc [NeZero d] {a b Λ θ R ρ L w₀ Λ' Ca C₀ A : ℝ} {Ψ : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b) (hΛ : 0 ≤ Λ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hL : 0 ≤ L) (hw₀ : 0 < w₀) (hΛ' : 0 ≤ Λ') (hCa : 0 ≤ Ca)
    (hC₀ : 0 < C₀) (hΨ : InT Ψ) (hA : 1 ≤ A) : ∃ (C : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ InT Φ ∧
    ∀ (M : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (χ : ℝ → ℝ) (t b₁ N : ℝ) (Rep : ℕ → Set (Space d)), t ∈ Icc a b → |χ t| ≤ Λ → 1 ≤ N → Tkt.Reg M →
      Det M Rep (fun k x => smoothAvg φ g k x) A Λ' R θ (χ t) t Ca N ρ Ψ →
      (∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ENNReal.ofReal (Real.exp (-(C₀ * N)) * min ‖x - y‖ 1 ^ b₁) ≤ M (x, y)) →
      LocEv M φ g χ t b₁ (min 1 (2 * (a * Real.log 2 / 4))) ρ L w₀ C N Φ := by
  set κ : ℝ := a * Real.log 2 / 4 with hκd
  have hκ : 0 < κ := by have := Real.log_pos one_lt_two; positivity
  have hb : 0 < b := ha.trans_le hab
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨A₀, hA₀, habs⟩ := absorb hκ
  obtain ⟨J, hJ2, hJ⟩ := exists_rd hΛ' hw₀
  set B : ℝ := (1 + 2 * b) / κ + 1 with hBd
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  set Q : ℝ := 2 + 16 * A + 16 * Λ' with hQ
  have hQ1 : 1 ≤ Q := by linarith
  set G : ℝ := 2 + Λ + b * Ca with hG
  have hG0 : 0 ≤ G := by positivity
  have hlθ : 0 ≤ -Real.log θ := neg_nonneg.2 (Real.log_nonpos hθ.le hθ1)
  let Φ₀ : ℝ → ℝ := fun x => Ψ ((B + 1) * x) + (A₀ * x ^ 5 + Q)
  let Φ₁ : ℝ → ℝ := fun x => Ψ (3 * x) + (2 * -Real.log θ + 1) * x
  let Φ₂ : ℝ → ℝ := fun x => (G + 1) * (Φ₀ x + ((J : ℝ) + 1)) + R * (5 + L + 1 / κ) * x
  have hΦ₀ : InT Φ₀ := (hΨ.comp (InT.id.const_mul (by linarith))).add (((InT.id.pow 5).const_mul hA₀).add (InT.const hQ1))
  have hΦ₁ : InT Φ₁ := (hΨ.comp (InT.id.const_mul (by norm_num))).add (InT.id.const_mul (by linarith))
  have hc5 : 1 ≤ R * (5 + L + 1 / κ) := one_le_mul_of_one_le_of_one_le hR (by have : 0 < 1 / κ := (by positivity); linarith)
  have hΦ₂ : InT Φ₂ := ((hΦ₀.add (InT.const (by have := J.cast_nonneg (α := ℝ); linarith))).const_mul (by linarith)).add (InT.id.const_mul hc5)
  set C : ℝ := 1 + (C₀ + (R + (b + (G + Ca)))) with hCd
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCC₀ : C₀ ≤ C := by have : 0 ≤ R + (b + (G + Ca)) := (by positivity); linarith
  have hCR : R ≤ C := by have : 0 ≤ b + (G + Ca) := (by positivity); linarith
  have hCb : b ≤ C := by linarith
  have hCG : G ≤ C := by linarith
  have hCa' : Ca ≤ C := by linarith
  refine ⟨C, fun x => Φ₀ x + (Φ₁ x + Φ₂ x), by linarith, hΦ₀.add (hΦ₁.add hΦ₂), fun M φ g χ t b₁ N Rep ht hχ hN hE D hlow => ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hρ2 : ∀ z ∈ Metric.closedBall (0 : Space d) ρ, z ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun z hz => Metric.closedBall_subset_closedBall (by linarith) hz
  have hge : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ Φ₀ x ∧ 1 ≤ Φ₁ x ∧ 1 ≤ Φ₂ x := fun hx => ⟨hΦ₀.one_le _ hx, hΦ₁.one_le _ hx, hΦ₂.one_le _ hx⟩
  have hinv : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ 1 / δ := fun h h' => by rw [le_div_iff₀ h]; linarith
  -- the accuracy for a given margin
  have hacc : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ m : ℕ, Acc a b t κ δ m ∧ Ψ m ≤ Ψ ((B + 1) * (1 / δ)) := fun {δ} hδ hδ1 => by
    have hx := hinv hδ hδ1
    have h1 : (0 : ℝ) < B * (1 / δ) := by positivity
    have hm : 1 ≤ ⌈B * (1 / δ)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h1).ne'
    have hm1 : (1 : ℝ) ≤ ⌈B * (1 / δ)⌉₊ := by exact_mod_cast hm
    refine ⟨⌈B * (1 / δ)⌉₊, ⟨ha, ht.1, ht.2, rfl, hδ, hm, ?_⟩, hΨ.le_of_le hm1 ?_⟩
    · rw [mul_one_div, div_le_iff₀ (by linarith)]
      calc 1 + 2 * b = κ * δ * ((1 + 2 * b) / κ * (1 / δ)) := by field_simp
        _ ≤ κ * δ * ⌈B * (1 / δ)⌉₊ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (Nat.le_ceil _)) (by positivity)
          rw [hBd]; gcongr; linarith
    · linarith [Nat.ceil_lt_add_one h1.le]
  -- the levels of `join` and `reach`
  have hlev : ∀ {δ k₀ : ℝ} {k : ℕ}, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → C * (N + k₀) + (Φ₀ (1 / δ) + (Φ₁ (1 / δ) + Φ₂ (1 / δ))) ≤ k → ∃ m : ℕ, Acc a b t κ δ m ∧ Lev A Λ' N k₀ δ κ Ψ m k ∧ 2 ≤ k := fun {δ k₀ k} hδ hδ1 hk₀ hk => by
    obtain ⟨m, hm, hm'⟩ := hacc hδ hδ1
    obtain ⟨-, g1, g2⟩ := hge (hinv hδ hδ1)
    have h1 : N + k₀ ≤ C * (N + k₀) := le_mul_of_one_le_left (by linarith) hC1
    have h2 : N + k₀ + (Ψ ((B + 1) * (1 / δ)) + (A₀ * (1 / δ) ^ 5 + Q)) ≤ k := by
      change C * (N + k₀) + ((Ψ ((B + 1) * (1 / δ)) + (A₀ * (1 / δ) ^ 5 + Q)) + _) ≤ _ at hk
      linarith
    have h3 : 1 ≤ Ψ ((B + 1) * (1 / δ)) := hΨ.one_le _ (one_le_mul_of_one_le_of_one_le (by linarith) (hinv hδ hδ1))
    have h4 : 0 ≤ A₀ * (1 / δ) ^ 5 := by positivity
    refine ⟨m, hm, ⟨by linarith, by linarith, by linarith, by linarith, habs δ k hδ hδ1 (by linarith)⟩, ?_⟩
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hfin : ∀ {δ H : ℝ} {k : ℕ}, 0 < δ → ENNReal.ofReal (R * Real.exp (t * H - 2 * κ * δ * k)) ≤ ENNReal.ofReal (C * Real.exp (t * H - min 1 (2 * κ) * δ * k)) := fun {δ H k} hδ => by
    have : min 1 (2 * κ) * δ * k ≤ 2 * κ * δ * k := by gcongr; exact min_le_right _ _
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hCR (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by linarith))
  refine ⟨fun x hx y hy => (ENNReal.ofReal_le_ofReal ?_).trans (hlow x hx y hy), fun k hk x hx => (D.av k hk x (hρ2 x hx)).trans (by gcongr), fun ε hε hε1 k hk x hx γ u v hγ h0 h1 => ?_, fun δ H k₀ hδ hδ1 hk₀ k hk x hx y hy hrx hry hxy => ?_,
    fun δ H k₀ hδ hδ1 hk₀ k hk x hx hrx => ?_, fun δ H k₀ hδ hδ1 hk₀ σ hσ hσρ hr0 hr1 => ?_⟩
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hCC₀ (zero_le_one.trans hN); linarith)) (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _)
  · have hx1 := hinv hε hε1
    obtain ⟨g0, -, g2⟩ := hge hx1
    have h2 : (0 : ℝ) < 2 * (1 / ε) := by positivity
    have hm : 1 ≤ ⌈2 * (1 / ε)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h2).ne'
    have hm1 : (1 : ℝ) ≤ ⌈2 * (1 / ε)⌉₊ := by exact_mod_cast hm
    have h3 : Ψ (⌈2 * (1 / ε)⌉₊ : ℝ) ≤ Ψ (3 * (1 / ε)) := hΨ.le_of_le hm1 (by linarith [Nat.ceil_lt_add_one h2.le])
    have h4 : N ≤ C * N := le_mul_of_one_le_left (by linarith) hC1
    have h5 : N + (Ψ (3 * (1 / ε)) + (2 * -Real.log θ + 1) * (1 / ε)) ≤ k := by
      change C * N + (_ + ((Ψ (3 * (1 / ε)) + (2 * -Real.log θ + 1) * (1 / ε)) + _)) ≤ _ at hk
      linarith
    have h6 : 1 ≤ Ψ (3 * (1 / ε)) := hΨ.one_le _ (by linarith)
    have h7 : 0 ≤ (2 * -Real.log θ + 1) * (1 / ε) := by positivity
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (D.ex ⌈2 * (1 / ε)⌉₊ k hm (by linarith) x (hρ2 x hx) γ u v hγ h0 h1)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (Real.rpow_pos_of_pos (msh_pos k) _) (Real.exp_pos _)).le
    have h8 : 1 / (⌈2 * (1 / ε)⌉₊ : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      calc 1 = ε / 2 * (2 * (1 / ε)) := by field_simp
        _ ≤ _ := by gcongr; exact Nat.le_ceil _
    have h9 : -Real.log θ ≤ ε / 2 * k := by
      calc -Real.log θ = ε / 2 * (2 * -Real.log θ * (1 / ε)) := by field_simp
        _ ≤ ε / 2 * k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (2 * -Real.log θ + 1) * (1 / ε) = 2 * -Real.log θ * (1 / ε) + 1 / ε := by ring
          linarith
    have h10 : 1 / (⌈2 * (1 / ε)⌉₊ : ℝ) * k ≤ ε / 2 * k := by gcongr
    calc Real.exp (-(ε * k)) ≤ Real.exp (Real.log θ + -(1 / (⌈2 * (1 / ε)⌉₊ : ℝ) * k)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hθ]
  · obtain ⟨m, hm, l, hk2⟩ := hlev hδ hδ1 hk₀ hk
    exact (join hE D hm hR0 hA hΛ' hx hy hrx hry l hk2 hxy).trans (hfin hδ)
  · obtain ⟨m, hm, l, hk2⟩ := hlev hδ hδ1 hk₀ hk
    obtain ⟨y, h1, h2⟩ := reach (e := EuclideanSpace.single 0 1) hE D hm hR0 hA hΛ' hx hrx l hk2 (by simp)
    exact ⟨y, h1, h2.trans (hfin hδ)⟩
  · obtain ⟨m, hm, hm'⟩ := hacc hδ hδ1
    have hx1 := hinv hδ hδ1
    obtain ⟨g0, g1, -⟩ := hge hx1
    have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
    have hz0 : 0 ≤ N + k₀ + Φ₀ (1 / δ) + J := by linarith
    set j : ℕ := ⌈N + k₀ + Φ₀ (1 / δ) + J⌉₊
    have hj1 : N + k₀ + Φ₀ (1 / δ) + J ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) ≤ N + k₀ + Φ₀ (1 / δ) + J + 1 := (Nat.ceil_lt_add_one hz0).le
    have h1 : Ψ ((B + 1) * (1 / δ)) ≤ Φ₀ (1 / δ) := le_add_of_nonneg_right (by positivity)
    have hJj : J ≤ j := by
      have : (J : ℝ) ≤ j := by linarith
      exact_mod_cast this
    refine (route hE D hm hR0 hA hΛ' hχ hCa hL hσ hσρ hr0 hr1 (j := j) (by linarith) (by linarith) (by linarith) (hJ2.trans hJj) (hJ j hJj)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h2 : b * |H| ≤ C * |H| := by gcongr
    have h3 : G * j ≤ C * (N + k₀) + (G + 1) * (Φ₀ (1 / δ) + (J + 1)) := by
      calc G * j ≤ G * (N + k₀ + Φ₀ (1 / δ) + J + 1) := by gcongr
        _ = G * (N + k₀) + G * (Φ₀ (1 / δ) + (J + 1)) := by ring
        _ ≤ _ := by gcongr; linarith
    have h4 : R * (2 * (1 + 1 / (3 * κ * δ)) + (L + 3)) ≤ R * (5 + L + 1 / κ) * (1 / δ) := by
      rw [mul_assoc R]
      refine mul_le_mul_of_nonneg_left ?_ hR0
      have e1 : 1 / (3 * κ * δ) = 1 / κ * (1 / δ) / 3 := by field_simp
      have e2 : 5 + L ≤ (5 + L) * (1 / δ) := le_mul_of_one_le_right (by positivity) hx1
      have e3 : 0 ≤ 1 / κ * (1 / δ) := by positivity
      rw [e1]; linarith
    change _ ≤ C * (N + k₀ + |H|) + (Φ₀ (1 / δ) + (Φ₁ (1 / δ) + ((G + 1) * (Φ₀ (1 / δ) + ((J : ℝ) + 1)) + R * (5 + L + 1 / κ) * (1 / δ))))
    linarith

end ChargeContinuity.D1
