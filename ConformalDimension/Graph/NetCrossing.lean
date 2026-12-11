import ConformalDimension.Graph.NetWeights
import ConformalDimension.Graph.Admissible

/-!
# Horizontal crossings pay (8.6) (blueprint A §A8.2 Node A8.W6; packet PA-34)

**(8.6)** (`one_le_sum_rhoStar`): if `v_0, …, v_n` is a horizontal level-`j` chain (`v_{i} ∼ v_{i+1}`) whose first ball
`B_{4r_j}(x_{v_0})` meets `B_{r_{j−1}}(y)` and whose last ball `B_{4r_j}(x_{v_n})` is not contained in `B_{2r_{j−1}}(y)`,
then `Σ_{i<n} min(ρ_*(v_i), ρ_*(v_{i+1})) ≥ 1`, where `ρ_*(v) = inf_{w ∼ v} ρ(w)`; i.e. the blueprint's
`Σ_{i=1}^n min{ρ(w) : w ∼ v_{i−1} or w ∼ v_i} ≥ 1`. The proof uses Lemma 8.1 (`admissible_chain`, packet PA-2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ} {N : NetSystem D α ζ η R₀}

namespace Vtx

/-- The levels along a horizontal chain are constant. -/
theorem lev_chain {v : ℕ → Vtx N} {n : ℕ} (hadj : ∀ i < n, (v i).Adj (v (i + 1))) :
    ∀ i ≤ n, (v i).lev = (v 0).lev := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => rw [← (hadj i (by omega)).lev_eq]; exact ih (by omega)

/-- Distances along a horizontal level-`j` chain: `D(x_{v_0}, x_{v_k}) ≤ 8 r_j k`. -/
theorem metric_chain_le {v : ℕ → Vtx N} {n : ℕ} (hadj : ∀ i < n, (v i).Adj (v (i + 1))) :
    ∀ k ≤ n, D.1 ((v 0).pt, (v k).pt) ≤ 8 * rScale α R₀ (v 0).lev * k := by
  intro k hk
  induction k with
  | zero => simp [D.apply_self]
  | succ k ih =>
    have h1 := (hadj k (by omega)).2
    rw [lev_chain hadj k (by omega)] at h1
    have t := D.apply_triangle (v 0).pt (v k).pt (v (k + 1)).pt
    have := ih (by omega)
    push_cast
    linarith

/-- **(8.6)** A horizontal level-`j` chain from a ball meeting `B_{r_{j−1}}(y)` to a ball leaving `B_{2r_{j−1}}(y)`
has `Σ_{i<n} min(ρ_*(v_i), ρ_*(v_{i+1})) ≥ 1`. -/
theorem one_le_sum_rhoStar (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {j : ℤ} (y : Rd d) (v : ℕ → Vtx N) (n : ℕ) (hlev : (v 0).lev = j)
    (hadj : ∀ i < n, (v i).Adj (v (i + 1)))
    (h0 : ({p | D.1 ((v 0).pt, p) < 4 * rScale α R₀ j} ∩ {p | D.1 (y, p) < rScale α R₀ (j - 1)}).Nonempty)
    (hn : ¬{z | D.1 ((v n).pt, z) < 4 * rScale α R₀ j} ⊆ {z | D.1 (y, z) < 2 * rScale α R₀ (j - 1)}) :
    1 ≤ ∑ i ∈ Finset.range n, min (v i).rhoStar (v (i + 1)).rhoStar := by
  have hlevi : ∀ i ≤ n, (v i).lev = j := fun i hi => (lev_chain hadj i hi).trans hlev
  set r := rScale α R₀ j with hrdef
  set R := rScale α R₀ (j - 1) with hRdef
  have hr : 0 < r := hP.r_pos hR₀ j
  have hR : 0 < R := hP.r_pos hR₀ (j - 1)
  have hrR : r = α * R := hP.r_eq R₀ j
  have hα := hP.alpha_pos
  have hα' := hP.alpha_lt
  have hη0 := hP.eta_pos
  have hη : η ≤ 1 - η := Vtx.hη_le hP
  -- the chain is long: `1 < 8α(n + 1)`, in particular `n ≥ 2`
  obtain ⟨p, hp1, hp2⟩ := h0
  obtain ⟨q, hq1, hq2⟩ := not_subset.1 hn
  simp only [mem_ofPred_eq, not_lt] at hp1 hp2 hq1 hq2
  have hdn := metric_chain_le hadj n le_rfl
  rw [hlev] at hdn
  have hlong : R < 8 * r * (n + 1) := by
    have t1 := D.apply_triangle y p q
    have t2 := D.apply_triangle p (v 0).pt q
    have t3 := D.apply_triangle (v 0).pt (v n).pt q
    rw [D.apply_comm p (v 0).pt] at t2
    linarith
  have hlong' : 1 < 8 * α * (n + 1) := by
    rw [hrR] at hlong
    have : R * 1 < R * (8 * α * (n + 1)) := by linarith
    exact lt_of_mul_lt_mul_left this hR.le
  have hn2 : 2 ≤ n := by
    by_contra hcon
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    nlinarith
  have hterm0 : ∀ i ∈ Finset.range n, 0 ≤ min (v i).rhoStar (v (i + 1)).rhoStar := fun i _ =>
    le_min (rhoStar_nonneg hP hR₀ _) (rhoStar_nonneg hP hR₀ _)
  by_cases hj : j ≤ 0
  · -- levels `≤ 0`: every `ρ` equals `β = 32α`
    have hβ : ∀ i ≤ n, 32 * α ≤ (v i).rhoStar := by
      intro i hi
      refine le_rhoStar hP hR₀ fun w hw => ?_
      rw [rho_of_nonpos hP (by rw [← hw.lev_eq, hlevi i hi]; exact hj)]
    calc (1 : ℝ) ≤ ∑ _i ∈ Finset.range n, 32 * α := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          nlinarith
      _ ≤ ∑ i ∈ Finset.range n, min (v i).rhoStar (v (i + 1)).rhoStar := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          exact le_min (hβ i hi'.le) (hβ (i + 1) hi')
  · -- levels `≥ 1`: `ρ ≥ μ`, and `μ` dominates the `σ`'s of the chain
    have hj1 : 0 < j := by omega
    set σ : ℕ → ℝ := fun i => sigmaW D α ζ R₀ j (v i).pt with hσdef
    have hmem : ∀ i ≤ n, (v i).pt ∈ N.A j := fun i hi => hlevi i hi ▸ (v i).mem
    have hdist : ∀ i < n, D.1 ((v i).pt, (v (i + 1)).pt) < 8 * r := fun i hi => by
      have := (hadj i hi).2
      rwa [hlevi i hi.le] at this
    -- for `w ∼ v_i` or `w ∼ v_{i+1}`: `ν(w) ≥ 2 max(σ_i, σ_{i+1})`
    have hnu : ∀ i < n, ∀ w : Vtx N, (w.Adj (v i) ∨ w.Adj (v (i + 1))) →
        2 * max (σ i) (σ (i + 1)) ≤ N.nuW w.lev w.pt := by
      intro i hi w hw
      have hwl : w.lev = j := by
        rcases hw with hw | hw
        · rw [hw.lev_eq, hlevi i hi.le]
        · rw [hw.lev_eq, hlevi (i + 1) hi]
      rw [hwl, mul_max_of_nonneg _ _ two_pos.le]
      have hii : D.1 ((v i).pt, (v i).pt) < 8 * r := by rw [D.apply_self]; linarith
      have hi1 : D.1 ((v (i + 1)).pt, (v (i + 1)).pt) < 8 * r := by rw [D.apply_self]; linarith
      have hi1i : D.1 ((v (i + 1)).pt, (v i).pt) < 8 * r := by rw [D.apply_comm]; exact hdist i hi
      rcases hw with hw | hw
      · have hwd : D.1 (w.pt, (v i).pt) < 8 * r := by have := hw.2; rwa [hwl] at this
        exact max_le (N.two_sigmaW_le_nuW (hmem i hi.le) (hmem i hi.le) hwd hii)
          (N.two_sigmaW_le_nuW (hmem i hi.le) (hmem (i + 1) hi) hwd (hdist i hi))
      · have hwd : D.1 (w.pt, (v (i + 1)).pt) < 8 * r := by have := hw.2; rwa [hwl] at this
        exact max_le (N.two_sigmaW_le_nuW (hmem (i + 1) hi) (hmem i hi.le) hwd hi1i)
          (N.two_sigmaW_le_nuW (hmem (i + 1) hi) (hmem (i + 1) hi) hwd hi1)
    -- the lower bound `t_i` of the `i`-th term
    have hterm : ∀ i < n, min (max η (2 * max (σ i) (σ (i + 1)))) (1 - η) ≤
        min (v i).rhoStar (v (i + 1)).rhoStar := by
      intro i hi
      have key : ∀ w : Vtx N, (w.Adj (v i) ∨ w.Adj (v (i + 1))) →
          min (max η (2 * max (σ i) (σ (i + 1)))) (1 - η) ≤ w.rho := by
        intro w hw
        have hwl : 0 < w.lev := by
          rcases hw with hw | hw
          · rw [hw.lev_eq, hlevi i hi.le]; exact hj1
          · rw [hw.lev_eq, hlevi (i + 1) hi]; exact hj1
        exact (N.le_muW (hnu i hi w hw)).trans (mu_le_rho hP hwl)
      exact le_min (le_rhoStar hP hR₀ fun w hw => key w (Or.inl hw.symm))
        (le_rhoStar hP hR₀ fun w hw => key w (Or.inr hw.symm))
    have hσ0 : ∀ i, 0 ≤ σ i := fun i => sigmaW_nonneg _
    by_cases hbig : ∃ i < n, 1 - η ≤ 2 * max (σ i) (σ (i + 1))
    · obtain ⟨i, hi, hbi⟩ := hbig
      set i' := if i = 0 then 1 else 0 with hi'def
      have hi'n : i' < n := by simp only [hi'def]; split_ifs <;> omega
      have hii' : i ≠ i' := by simp only [hi'def]; split_ifs <;> omega
      have h1 : 1 - η ≤ min (v i).rhoStar (v (i + 1)).rhoStar := by
        have := hterm i hi
        rwa [min_eq_right (le_max_of_le_right hbi)] at this
      have h2 : η ≤ min (v i').rhoStar (v (i' + 1)).rhoStar :=
        (le_min (le_max_left _ _) hη).trans (hterm i' hi'n)
      have hsub : ({i, i'} : Finset ℕ) ⊆ Finset.range n := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.2 (by assumption)
      calc (1 : ℝ) ≤ min (v i).rhoStar (v (i + 1)).rhoStar + min (v i').rhoStar (v (i' + 1)).rhoStar := by
            linarith
        _ = ∑ k ∈ ({i, i'} : Finset ℕ), min (v k).rhoStar (v (k + 1)).rhoStar :=
            (Finset.sum_pair (f := fun k => min (v k).rhoStar (v (k + 1)).rhoStar) hii').symm
        _ ≤ ∑ k ∈ Finset.range n, min (v k).rhoStar (v (k + 1)).rhoStar :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hterm0 k hk
    · push Not at hbig
      -- each term is `≥ σ_i + σ_{i+1}`
      have hσterm : ∀ i < n, σ i + σ (i + 1) ≤ min (v i).rhoStar (v (i + 1)).rhoStar := by
        intro i hi
        have h1 := hterm i hi
        rw [min_eq_left ((max_le_iff).2 ⟨hη, (hbig i hi).le⟩)] at h1
        have h2 : σ i + σ (i + 1) ≤ 2 * max (σ i) (σ (i + 1)) := by
          have := le_max_left (σ i) (σ (i + 1))
          have := le_max_right (σ i) (σ (i + 1))
          linarith
        exact h2.trans ((le_max_right _ _).trans h1)
      -- Lemma 8.1 for the chain of centres
      have hov : ChainOverlap D (4 * rScale α R₀ j) (fun i => (v i).pt) n :=
        ChainOverlap.of_metric_lt hL fun i hi => by
          have := hdist i hi
          linarith
      have h81 := admissible_chain hL hP hR₀ j y (fun i => (v i).pt) n hov
        ⟨p, by simpa using hp1, by simpa using hp2⟩ (not_subset.2 ⟨q, by simpa using hq1, by simpa using hq2⟩)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      calc (1 : ℝ) ≤ ∑ i ∈ Finset.range (n' + 1 + 1), σ i := h81
        _ = ∑ i ∈ Finset.range (n' + 1), σ i + σ (n' + 1) := Finset.sum_range_succ _ _
        _ ≤ ∑ i ∈ Finset.range (n' + 1), σ i + ∑ i ∈ Finset.range (n' + 1), σ (i + 1) := by
            have : σ (n' + 1) ≤ ∑ i ∈ Finset.range (n' + 1), σ (i + 1) := by
              rw [Finset.sum_range_succ]
              linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range n') => hσ0 (i + 1)]
            linarith
        _ = ∑ i ∈ Finset.range (n' + 1), (σ i + σ (i + 1)) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ i ∈ Finset.range (n' + 1), min (v i).rhoStar (v (i + 1)).rhoStar :=
            Finset.sum_le_sum fun i hi => hσterm i (Finset.mem_range.1 hi)

end Vtx

end ConformalDimension.Graph
