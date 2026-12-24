import ChargeContinuity.SkelRDef
import ChargeContinuity.A7Main

/-!
# `StR2`, the count: a path which is covered by finitely many of its arcs

`len_le_sum`: the length of a piece is at most the sum of the lengths of arcs which cover it. `exists_bin`: the pigeonhole over the bins.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory PositiveQMetric StrongConfluence
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R2
variable {d : ℕ} {M : ExtMetric (Space d)} {P : ℝ → Space d} {u v : ℝ}

theorem len_le_sum (hP : IsPath M P u v) {α β : ℝ} (hα : u ≤ α) (hαβ : α ≤ β) (hβ : β ≤ v) {ι : Type*} (K : Finset ι) (s t : ι → ℝ) (hst : ∀ k ∈ K, u ≤ s k ∧ s k ≤ t k ∧ t k ≤ v)
    (hcov : ∀ τ ∈ Icc α β, ∃ k ∈ K, s k ≤ τ ∧ τ ≤ t k) : M.len P α β ≤ ∑ k ∈ K, M.len P (s k) (t k) := by
  obtain ⟨-, σ, -, hσ, himg, -, -, -, hlen, -⟩ := A7.exists_arclength hP.curve hP.finite (mapsTo_univ _ _)
  have mα : α ∈ Icc u v := ⟨hα, hαβ.trans hβ⟩
  have mβ : β ∈ Icc u v := ⟨hα.trans hαβ, hβ⟩
  have hsub : Icc (σ α) (σ β) ⊆ ⋃ k ∈ K, Icc (σ (s k)) (σ (t k)) := fun x hx => by
    obtain ⟨τ, hτ, rfl⟩ : x ∈ σ '' Icc u v := by
      rw [himg]
      have h1 : σ α ∈ σ '' Icc u v := ⟨α, mα, rfl⟩
      have h2 : σ β ∈ σ '' Icc u v := ⟨β, mβ, rfl⟩
      rw [himg] at h1 h2
      exact ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩
    obtain ⟨τ', hτ', he⟩ : ∃ τ' ∈ Icc α β, σ τ' = σ τ := by
      rcases le_total τ α with h | h
      · exact ⟨α, left_mem_Icc.2 hαβ, le_antisymm hx.1 (hσ hτ mα h)⟩
      rcases le_total β τ with h' | h'
      · exact ⟨β, right_mem_Icc.2 hαβ, le_antisymm (hσ mβ hτ h') hx.2⟩
      · exact ⟨τ, ⟨h, h'⟩, rfl⟩
    obtain ⟨k, hk, h1, h2⟩ := hcov τ' hτ'
    obtain ⟨h3, h4, h5⟩ := hst k hk
    have hm : τ' ∈ Icc u v := ⟨h3.trans h1, h2.trans h5⟩
    rw [← he]
    exact mem_iUnion₂.2 ⟨k, hk, hσ ⟨h3, h4.trans h5⟩ hm h1, hσ hm ⟨h3.trans h4, h5⟩ h2⟩
  calc M.len P α β = volume (Icc (σ α) (σ β)) := by rw [Real.volume_Icc, hlen α mα β mβ hαβ]
    _ ≤ volume (⋃ k ∈ K, Icc (σ (s k)) (σ (t k))) := measure_mono hsub
    _ ≤ ∑ k ∈ K, volume (Icc (σ (s k)) (σ (t k))) := measure_biUnion_finset_le _ _
    _ = _ := Finset.sum_congr rfl fun k hk => by
      obtain ⟨h3, h4, h5⟩ := hst k hk
      rw [Real.volume_Icc, hlen _ ⟨h3, h4.trans h5⟩ _ ⟨h3.trans h4, h5⟩ h4]

theorem visits_bounds' {F : Set (Space d)} (hn : (visits P u v F).Nonempty) : u ≤ sInf (visits P u v F) ∧ sInf (visits P u v F) ≤ sSup (visits P u v F) ∧ sSup (visits P u v F) ≤ v :=
  ⟨le_csInf hn fun _ h => h.1.1, csInf_le_csSup hn ⟨u, fun _ h => h.1.1⟩ ⟨v, fun _ h => h.1.2⟩, csSup_le hn fun _ h => h.1.2⟩

/-- **The pigeonhole**: `good j` are the supplied centres of the bin `j`; every point of the crossing is in one of the spans. -/
theorem exists_bin (hP : IsPath M P u v) {α β : ℝ} (hα : u ≤ α) (hαβ : α ≤ β) (hβ : β ≤ v) {nb : ℕ} {r l : Fin nb → ℝ} (good : Fin nb → Finset (Space d)) {c₀ N : ℝ} (hc₀ : 0 < c₀) (hN : (nb : ℝ) ≤ N) (hl : ∀ j, 0 ≤ l j)
    (hc : ENNReal.ofReal c₀ ≤ M.len P α β) (hspn : ∀ j, ∀ z ∈ good j, spn M P u v (Metric.closedBall z (r j)) ≤ ENNReal.ofReal (l j))
    (hcov : ∀ τ ∈ Icc α β, ∃ j, ∃ z ∈ good j, P τ ∈ Metric.closedBall z (r j)) : ∃ j, c₀ / N ≤ (good j).card * l j := by
  classical
  let vis : (Σ _ : Fin nb, Space d) → Set ℝ := fun k => visits P u v (Metric.closedBall k.2 (r k.1))
  set K : Finset (Σ _ : Fin nb, Space d) := (Finset.univ.sigma good).filter fun k => (vis k).Nonempty with hK
  have h1 : M.len P α β ≤ ∑ k ∈ K, M.len P (sInf (vis k)) (sSup (vis k)) := by
    refine len_le_sum hP hα hαβ hβ K _ _ (fun k hk => visits_bounds' (Finset.mem_filter.1 hk).2) fun τ hτ => ?_
    obtain ⟨j, z, hz, h2⟩ := hcov τ hτ
    have h3 : τ ∈ vis ⟨j, z⟩ := ⟨⟨hα.trans hτ.1, hτ.2.trans hβ⟩, h2⟩
    exact ⟨⟨j, z⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, hz⟩, ⟨τ, h3⟩⟩, csInf_le ⟨u, fun _ h => h.1.1⟩ h3, le_csSup ⟨v, fun _ h => h.1.2⟩ h3⟩
  have h2 : ∑ k ∈ K, M.len P (sInf (vis k)) (sSup (vis k)) ≤ ∑ k ∈ Finset.univ.sigma good, ENNReal.ofReal (l k.1) := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
    have h5 := hspn k.1 k.2 (Finset.mem_sigma.1 h3).2
    rwa [spn, ite_eq_left h4] at h5
  have h3 : ∑ k ∈ Finset.univ.sigma good, ENNReal.ofReal (l k.1) = ENNReal.ofReal (∑ j, (good j).card * l j) := by
    rw [Finset.sum_sigma, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hl j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h4 : c₀ ≤ ∑ j, (good j).card * l j := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hl j))).1 (hc.trans (h1.trans (h2.trans_eq h3)))
  by_contra h5
  push Not at h5
  have hnb : 0 < nb := by
    rcases Nat.eq_zero_or_pos nb with rfl | h
    · simp at h4; linarith
    · exact h
  have hN0 : 0 < N := lt_of_lt_of_le (by exact_mod_cast hnb) hN
  have : Nonempty (Fin nb) := ⟨⟨0, hnb⟩⟩
  have h6 : ∑ j, (good j).card * l j < ∑ _j : Fin nb, c₀ / N := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h5 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  have h7 : nb * (c₀ / N) ≤ c₀ := by
    calc nb * (c₀ / N) ≤ N * (c₀ / N) := by gcongr
      _ = c₀ := by field_simp
  linarith

end ChargeContinuity.R2
