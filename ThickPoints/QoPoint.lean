import ThickPoints.QoModel

/-!
# Step M17, part 5: the lower bound at one material point, path by path
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT8
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qo

variable {m n : ℕ} {J₀ : Finset (Fin m → ℤ)} {χ : Space m → ℝ} {S δ ε θ lam R : ℝ} {K g : ℕ} {X : Signs m → Space m → Space (m + 1)} {T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)}
  {ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1)} {q : ℕ → Signs m → Space m → ℝ} {x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ}

/-- The increments of `g` from `u` to its lattice neighbours. -/
def gIncr (S δ : ℝ) (u : Space m) (k : Fin m → Fin 3) : WhiteNoiseIndex (m + 1) := RT8.gVec S u - RT8.gVec S (δ • intPt (nb (δ⁻¹ • u) k))

theorem point_lower {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {ξ : WhiteNoiseIndex (m + 1) → Ω₀ → ℝ} (hξ : Qd.Isonormal P₀ ξ) (hχ : IsPart χ) (hθ : 0 < θ) (hδ : 0 < δ)
    (h : Sys χ S δ ε θ lam R K g n X T ρ q x) {v : Space m} (hv : ‖v‖ ≤ R) (hJ : ∀ (l : Fin n) k, nb (δ⁻¹ • (lam ^ (l : ℕ) • v)) k ∈ J₀) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => P₀),
      θ * (∑ l : {l : Fin n // IsReveal K g l}, (1 / 2 * |ξ (RT8.gVec S (lam ^ (l.1 : ℕ) • v)) (ω l)| - 2 * δ * incr ξ (gIncr S δ (lam ^ (l.1 : ℕ) • v)) δ (ω l))
        - ∑ l, ⨆ s', |ξ (errVec S lam K g X T ρ x v l (trunc K g l (sig n J₀ ξ S δ K g ω)) s') (ω l)| / θ) ≤
      ∑ l : Fin n, ξ (T l (dec (trunc K g l (sig n J₀ ξ S δ K g ω))) (RT8.kVec S (S ^ (l : ℕ) • X (dec (sig n J₀ ξ S δ K g ω)) v))) (ω l) - ∑ l : Fin n, ξ (RT8.pVec S lam (lam ^ (l : ℕ) • v)) (ω l) := by
  have hP := hξ.isProbabilityMeasure
  have h1 : ∀ l : Fin n, ∀ᵐ w ∂P₀, (∀ s : State n J₀, ξ (T l (dec s) (RT8.kVec S (S ^ (l : ℕ) • X (dec s) v))) w = ξ (RT8.pVec S lam (lam ^ (l : ℕ) • v)) w
      + (if IsReveal K g l then q l (dec s) (lam ^ (l : ℕ) • v) else 0) * ξ (RT8.gVec S (lam ^ (l : ℕ) • v)) w + ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s) w) ∧
      ∀ k, ξ (gIncr S δ (lam ^ (l : ℕ) • v) k) w = ξ (RT8.gVec S (lam ^ (l : ℕ) • v)) w - ξ (RT8.gVec S (δ • intPt (nb (δ⁻¹ • (lam ^ (l : ℕ) • v)) k))) w := fun l =>
    (ae_all_iff.2 fun s => ae_lin hξ (h.vec_eq hv l s)).and (ae_all_iff.2 fun k => ae_sub hξ _ _)
  filter_upwards [ae_pi h1] with ω hω
  set s := sig n J₀ ξ S δ K g ω with hs
  have e : ∑ l : {l : Fin n // IsReveal K g l}, (1 / 2 * |ξ (RT8.gVec S (lam ^ (l.1 : ℕ) • v)) (ω l)| - 2 * δ * incr ξ (gIncr S δ (lam ^ (l.1 : ℕ) • v)) δ (ω l)) =
      ∑ l : Fin n, if IsReveal K g l then (1 / 2 * |ξ (RT8.gVec S (lam ^ (l : ℕ) • v)) (ω l)| - 2 * δ * incr ξ (gIncr S δ (lam ^ (l : ℕ) • v)) δ (ω l)) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun l : Fin n => IsReveal K g l) (by simp) fun l : Fin n =>
      (1 / 2 * |ξ (RT8.gVec S (lam ^ (l : ℕ) • v)) (ω l)| - 2 * δ * incr ξ (gIncr S δ (lam ^ (l : ℕ) • v)) δ (ω l))).symm
  rw [e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨h2, h3⟩ := hω l
  have hT : T l (dec (trunc K g l s)) = T l (dec s) := h.T_trunc l s
  rw [hT, h2 s]
  have herr : -(θ * ⨆ s', |ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s') (ω l)| / θ) ≤ ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s) (ω l) := by
    have h4 : |ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s) (ω l)| / θ ≤ ⨆ s', |ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s') (ω l)| / θ :=
      le_ciSup (f := fun s' => |ξ (errVec S lam K g X T ρ x v l (trunc K g l s) s') (ω l)| / θ) (Set.finite_range _).bddAbove s
    rw [div_le_iff₀ hθ, mul_comm] at h4
    exact (neg_le_neg h4).trans (neg_abs_le _)
  by_cases hl : IsReveal K g l
  · simp only [ite_eq_left hl]
    set u := lam ^ (l : ℕ) • v with hu
    set D := ξ (RT8.gVec S u) (ω l) with hD
    set N := incr ξ (gIncr S δ u) δ (ω l) with hN
    have hN0 : 0 ≤ N := Real.iSup_nonneg fun k => by positivity
    have hk : ∀ k, |D - ξ (RT8.gVec S (δ • intPt (nb (δ⁻¹ • u) k))) (ω l)| ≤ δ * N := by
      intro k
      rw [hD, ← h3 k, mul_comm, ← div_le_iff₀ hδ]
      exact le_ciSup (f := fun k => |ξ (gIncr S δ u k) (ω l)| / δ) (Set.finite_range _).bddAbove k
    have hds : ∀ k, (dec s).1 l (nb (δ⁻¹ • u) k) = if 0 ≤ ξ (RT8.gVec S (δ • intPt (nb (δ⁻¹ • u) k))) (ω l) then 1 else -1 := fun k => dec_sig hl (hJ l k)
    have hstep : θ * (1 / 2 * |D| - 2 * δ * N) ≤ q l (dec s) u * D := by
      refine gain_step hθ hδ hN0 ((h.reveal l l.2 hl).2 (dec s) v hv).2.1 (abs_ySign_le hχ δ _ _ _) ?_
      by_cases hall : |D| ≤ δ * N
      · exact Or.inr (Or.inr hall)
      · rcases le_total 0 D with h0 | h0
        · refine Or.inl ⟨h0, ySign_eq hχ fun k => ?_⟩
          rw [hds k, ite_eq_left]
          by_contra hc
          refine hall ((le_of_eq (abs_of_nonneg h0)).trans (le_trans ?_ (hk k)))
          exact le_trans (by linarith [not_le.1 hc]) (le_abs_self _)
        · refine Or.inr (Or.inl ⟨h0, ySign_eq hχ fun k => ?_⟩)
          rw [hds k, ite_eq_right]
          intro hc
          refine hall ((le_of_eq (abs_of_nonpos h0)).trans (le_trans ?_ (hk k)))
          exact le_trans (by linarith) (neg_abs_le _ |> neg_le.1)
    linarith
  · simp only [ite_eq_right hl]
    linarith

end ThickPoints.Qo
