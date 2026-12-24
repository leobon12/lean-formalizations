import ChargeContinuity.B9Geo

/-!
# `StB9`, part 4: the joining, one realization

`base`: exits and links of all levels `k ≥ M₀` in the band give `Good`. `StB8` attaches the arm of the source and the arm of the target to representatives of level `M₀`; two representatives are joined along a chain in the band with at most `N(M₀)` steps `≤ 2^{-M₀}`.
The arm lower bound is the exit at the level `M₀`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.B9
variable {d : ℕ} {E : ℝ → ExtMetric (Space d)} {T T' : Set ℝ} {u : ℕ → ℝ → Space d → ℝ} {Rep : ℕ → Set (Space d)} {σ : Sh} {a₁ b₁ b₂ a₂ cI ε δ θ R' ζ A Λ' ρ Υ η₀ : ℝ} {M₀ N : ℕ}

/-- **Both arms to the level `M₀`** (`StB8`) -/
theorem attach_one (hE : ∀ t ∈ T ∪ T', Reg (E t)) (hu : ∀ k t x, 0 < u k t x) (hθ : 0 < θ) (hR : 0 ≤ R') (hb : b₁ < b₂) (hM : 2 * msh M₀ ≤ b₂ - b₁)
    (hexit : ∀ t ∈ T ∪ T', ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (E t) Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ → ENNReal.ofReal (θ * Real.exp (-ε * k) * u k t x) ≤ (E t).len Q v v')
    (hratio : ∀ t ∈ T ∪ T', ∀ t' ∈ T', |t - t'| ≤ cI → ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, u k t' x ≤ Real.exp (δ * k) * u k t x)
    (hPi : Tendsto (fun k : ℕ => Λ' * (k + 1) ^ 2 * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Λ' * (k + 1) ^ 2 * msh k ≤ ρ)
    (htail : ∀ (R : ℝ) (Λ : ℕ → ℝ), (∀ k, M₀ ≤ k → 0 ≤ Λ k) → (∀ k, M₀ ≤ k → Λ k ≤ R * Real.exp ((ε + δ) * k)) →
      (Summable fun k : ℕ => msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧ ∑' k : ℕ, msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) ≤ R * η₀)
    (hη : 2 * η₀ ≤ ζ * θ * (b₂ - b₁)) {v : ℕ → Space d → Space d}
    (hv : ∀ t' ∈ T', ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, intDist (E t') (nr Λ' k x) (v k x) (v (k + 1) x) ≤ ENNReal.ofReal (R' * Real.exp (ε * k) * u k t' x))
    {t t' : ℝ} (ht : t ∈ T ∪ T') (ht' : t' ∈ T') (hc : |t - t'| ≤ cI) {P : ℝ → Space d} {w w' : ℝ} (hP : IsArm σ (E t) 0 1 b₁ b₂ P w w') :
    ∃ s ∈ Icc w w', intDist (E t') (Metric.closedBall (P s) ρ) (v M₀ (P s)) (P s) ≤ ENNReal.ofReal (R' * ζ) * (E t).len P w w' := by
  obtain ⟨hs, hT⟩ := htail (R' / θ) (fun k => R' / θ * Real.exp ((ε + δ) * k)) (fun k _ => by positivity) fun k _ => le_rfl
  obtain ⟨s, hs1, -, h2⟩ := B8.attach_arm (D := E t) (E := E t') (ε := ε) (ρ := ρ) (M₀ := M₀) (a := fun k x => θ * u k t x) (ℓ := fun k x => R' * Real.exp (ε * k) * u k t' x) (Λ := fun k => R' / θ * Real.exp ((ε + δ) * k))
    (Pi := fun k => Λ' * (k + 1) ^ 2) (v := v) (hE t ht) (hE t' (Or.inr ht')) (r := 1) (r₁ := b₁) (r₂ := b₂) (z := 0) (σ := σ) (by linarith) (by linarith)
    (fun k _ x _ => by have := hu k t x; positivity)
    (fun k hk x hx => by
      have h1 := hratio t ht t' ht' hc k hk x hx
      calc R' * Real.exp (ε * k) * u k t' x ≤ R' * Real.exp (ε * k) * (Real.exp (δ * k) * u k t x) := by gcongr
        _ = R' / θ * Real.exp ((ε + δ) * k) * (θ * u k t x) := by rw [add_mul, Real.exp_add]; field_simp)
    (fun k hk x hx Q q q' hQ h0 _ h1 => by
      have h3 := hexit t ht k hk x hx Q q q' hQ h0 (by rw [← dist_eq_norm, h1])
      refine le_of_eq_of_le (by congr 1; rw [neg_mul]; ring) h3)
    (fun k hk x hx => hv t' ht' k hk x hx) hPi hρ0 hρ (fun k _ => by positivity) hs hT hP
  refine ⟨s, hs1, h2.trans ?_⟩
  gcongr
  rw [one_mul, one_mul, div_le_iff₀ (by linarith), show 2 * (R' / θ * η₀) = R' / θ * (2 * η₀) by ring]
  calc R' / θ * (2 * η₀) ≤ R' / θ * (ζ * θ * (b₂ - b₁)) := by gcongr
    _ = _ := by field_simp

theorem base (hE : ∀ t ∈ T ∪ T', Reg (E t)) (hu : ∀ k t x, 0 < u k t x) (hθ : 0 < θ) (hR : 0 ≤ R') (hb : b₁ < b₂) (hM : 2 * msh M₀ ≤ b₂ - b₁)
    (hexit : ∀ t ∈ T ∪ T', ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (E t) Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ → ENNReal.ofReal (θ * Real.exp (-ε * k) * u k t x) ≤ (E t).len Q v v')
    (hlink : ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, Linked E T' Rep A Λ' (fun t => R' * Real.exp (ε * k) * u k t x) k x)
    (hratio : ∀ t ∈ T ∪ T', ∀ t' ∈ T', |t - t'| ≤ cI → ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, u k t' x ≤ Real.exp (δ * k) * u k t x)
    (hbd : ∀ t ∈ T ∪ T', ∀ x ∈ cband σ 0 1 b₁ b₂, Real.exp (-Υ) ≤ u M₀ t x ∧ u M₀ t x ≤ Real.exp Υ)
    (hPi : Tendsto (fun k : ℕ => Λ' * (k + 1) ^ 2 * msh k) atTop (𝓝 0)) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, M₀ ≤ k → Λ' * (k + 1) ^ 2 * msh k ≤ ρ) (hρA : A * (M₀ + 1) ^ 2 * msh M₀ ≤ ρ) (hA : 1 ≤ A)
    (hρ1 : ρ ≤ b₁ - a₁) (hρ2 : ρ ≤ a₂ - b₂)
    (htail : ∀ (R : ℝ) (Λ : ℕ → ℝ), (∀ k, M₀ ≤ k → 0 ≤ Λ k) → (∀ k, M₀ ≤ k → Λ k ≤ R * Real.exp ((ε + δ) * k)) →
      (Summable fun k : ℕ => msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k)) ∧ ∑' k : ℕ, msh (M₀ + k) * Real.exp (ε * (M₀ + k : ℕ)) * Λ (M₀ + k) ≤ R * η₀)
    (hη : 2 * η₀ ≤ ζ * θ * (b₂ - b₁)) (hcI : 0 ≤ cI)
    (hN : ∀ p ∈ cband σ (0 : Space d) 1 b₁ b₂, ∀ q ∈ cband σ (0 : Space d) 1 b₁ b₂, Rch (cband σ 0 1 b₁ b₂) (msh M₀) N p q) :
    Good E T T' cI ζ (N * Real.exp (ε * M₀ + Υ)) (θ * Real.exp (-ε * M₀ - Υ)) R' σ b₁ b₂ (cband σ 0 1 a₁ a₂) := by
  have hm := msh_pos M₀
  constructor
  · intro t ht Q w w' hQ
    have hx : Q w ∈ cband σ 0 1 b₁ b₂ := hQ.mapsTo (left_mem_Icc.2 hQ.curve.1)
    have h1 := (B8.lipschitz_gau σ (0 : Space d)).dist_le_mul (Q w') (Q w)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    have h2 : b₂ - b₁ ≤ |gau σ (Q w' - 0) - gau σ (Q w - 0)| := by
      rcases hQ.ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
      · exact (le_abs_self _).trans' (by linarith)
      · exact (neg_le_abs _).trans' (by linarith)
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hexit t ht M₀ le_rfl _ hx Q w w' hQ.toIsPath rfl (by linarith))
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    gcongr
    exact (hbd t ht _ hx).1
  · intro t ht t' ht' hc Q w w' Q' q q' hQ hQ'
    have hrep : ∀ (k : ℕ) (x : Space d), ∃ y, M₀ ≤ k → x ∈ cband σ 0 1 b₁ b₂ → y ∈ Rep k ∧ y ∈ nr A k x := fun k x => by
      by_cases h : M₀ ≤ k ∧ x ∈ cband σ 0 1 b₁ b₂
      · obtain ⟨y, h1, h2⟩ := (hlink k h.1 x h.2).rep; exact ⟨y, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose v hv using hrep
    have hv' : ∀ t' ∈ T', ∀ k, M₀ ≤ k → ∀ x ∈ cband σ 0 1 b₁ b₂, intDist (E t') (nr Λ' k x) (v k x) (v (k + 1) x) ≤ ENNReal.ofReal (R' * Real.exp (ε * k) * u k t' x) := fun t' ht' k hk x hx =>
      (hlink k hk x hx).link _ (hv k x hk hx).1 _ (hv (k + 1) x (by omega) hx).1 (hv k x hk hx).2 (hv (k + 1) x (by omega) hx).2 t' ht'
    obtain ⟨s, hs, h1⟩ := attach_one hE hu hθ hR hb hM hexit hratio hPi hρ0 hρ htail hη hv' (Or.inl ht) ht' hc hQ
    obtain ⟨s', hs', h2⟩ := attach_one hE hu hθ hR hb hM hexit hratio hPi hρ0 hρ htail hη hv' (Or.inr ht') ht' (by simpa using hcI) hQ'
    refine ⟨s, hs, s', hs', ?_⟩
    have hp := hQ.mapsTo hs
    have hq := hQ'.mapsTo hs'
    obtain ⟨x, x0, x1, x2, x3⟩ := hN _ hp _ hq
    have hball : ∀ y ∈ cband σ (0 : Space d) 1 b₁ b₂, Metric.closedBall y ρ ⊆ cband σ 0 1 a₁ a₂ := fun y hy => ball_subset_cband σ hρ1 hρ2 hy
    have hmid : ∀ i ≤ N, intDist (E t') (cband σ 0 1 a₁ a₂) (v M₀ (x 0)) (v M₀ (x i)) ≤ i * ENNReal.ofReal (R' * Real.exp (ε * M₀ + Υ)) := by
      intro i
      induction i with
      | zero =>
        intro h0
        rw [Tkt.intDist_self (hball _ (x2 0 h0) (Metric.closedBall_subset_closedBall hρA (hv M₀ _ le_rfl (x2 0 h0)).2))]; exact bot_le
      | succ i ih =>
        intro hi
        have g1 := x2 i (by omega)
        have g2 := x2 (i + 1) hi
        have hy : x (i + 1) ∈ nr A M₀ (x i) := by
          refine (x3 i (by omega)).trans ?_
          have : (1 : ℝ) ≤ A * (M₀ + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]))
          nlinarith
        have h3 := (hlink M₀ le_rfl _ g1).join _ hy _ (hv M₀ _ le_rfl g1).1 _ (hv M₀ _ le_rfl g2).1 (hv M₀ _ le_rfl g1).2 (hv M₀ _ le_rfl g2).2 t' ht'
        have h4 := (Tkt.intDist_anti ((Metric.closedBall_subset_closedBall (hρ M₀ le_rfl)).trans (hball _ g1)) _ _).trans h3
        have h5 : R' * Real.exp (ε * M₀) * u M₀ t' (x i) ≤ R' * Real.exp (ε * M₀ + Υ) := by
          rw [Real.exp_add, ← mul_assoc]
          have := (hbd t' (Or.inr ht') _ g1).2
          gcongr
        refine (Tkt.intDist_triangle _ (v M₀ (x i)) _).trans ((add_le_add (ih (by omega)) (h4.trans (ENNReal.ofReal_le_ofReal h5))).trans (le_of_eq ?_))
        push_cast; ring
    have hm1 := hmid N le_rfl
    rw [x0, x1] at hm1
    have h1' := (Tkt.intDist_anti (hball _ hp) _ _).trans h1
    have h2' := (Tkt.intDist_anti (hball _ hq) _ _).trans h2
    rw [Tkt.intDist_comm] at h1'
    refine (Tkt.intDist_triangle _ (v M₀ (Q s)) _).trans ((add_le_add h1' ((Tkt.intDist_triangle _ (v M₀ (Q' s')) _).trans (add_le_add hm1 h2'))).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul hR, ENNReal.ofReal_mul hR, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ring

end ChargeContinuity.B9
