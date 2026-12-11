import PositiveQMetric.S13.Cubical
import HigherDimLQGMetric.DGZ.SuperExpAcross

/-!
# A good microscopic shell in every macroscopic crossing

Blueprint SV-13.13, paper Lemma 13.2, text lines 2825–2836. The Euclidean
lattice discretization and small-cluster geometry are reused from
`HigherDimLQGMetric.DGZ.le_acrossDist_of_smallDiam`; the length comparison
here is for the actual separating extended length metric, allowing infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric.S13
variable {d : ℕ}

/-- SV-13.13's deterministic implication: small bad clusters force every
macroscopic curve to pay a good microscopic crossing. -/
theorem le_cross_of_smallDiam (hd : 1 ≤ d) (M : LSCMetric (Space d))
    (hL : M.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, M.toExtMetric.IsCurve P 0 1 →
      M.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    {r₁ r₂ s : ℝ} (hs : 0 < s) (hr₂ : 0 ≤ r₂) {O : Set (Zd d)} {D : ℕ}
    (hdiam : ∀ C, IsClosedCluster O C → ∀ y ∈ C, ∀ y' ∈ C, WithinInf (D : ℤ) y y')
    (hD : (D : ℝ) * s + 8 * s ≤ r₁ - r₂) {t : ℝ≥0∞}
    (hopen : ∀ x ∈ O, (∀ i, s * |(x i : ℝ)| ≤ r₁) →
      t ≤ cross M.toExtMetric (latPt s x) s (2 * s)) :
    t ≤ cross M.toExtMetric 0 r₂ r₁ := by
  have hD0 : (0 : ℝ) ≤ D * s := by positivity
  have hr₁ : 0 ≤ r₁ := by linarith
  have hshell : r₂ + 3 * s < r₁ - 3 * s := by linarith
  unfold cross
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  by_contra hn
  obtain ⟨γ, hγmetric, hγ0, hγ1, hlen⟩ :=
    exists_curve_len_lt M.toExtMetric hL (lt_of_not_ge hn)
  have hγ : ContinuousOn γ (Icc 0 1) := hcont hγmetric (hlen.trans_le le_top)
  -- the middle sub-crossing of `B̄_{r₁-3s} \ B_{r₂+3s}`
  have hx0 : γ 0 ∈ cbox (0 : Rd d) (r₂ + 3 * s) := by
    rw [hγ0]
    exact cbox_mono (by linarith) (mem_lsph.1 hx).1
  have hy1 : γ 1 ∉ obox (0 : Rd d) (r₁ - 3 * s) := by
    rw [hγ1]
    exact fun h => (mem_lsph.1 hy).2 (obox_mono (by linarith) h)
  obtain ⟨t₀, t₁, h0, h01, h1, ht₀, ht₁, hin, -⟩ :=
    (isShellPair_box (0 : Rd d) hshell).exists_crossing_of_le zero_le_one hγ hx0 hy1
  -- the discretization of the sub-crossing
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, ⌈r₁ / s⌉₊ + 1 = N := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hsN : r₁ < s * N := by
    have h1 : r₁ / s ≤ ⌈r₁ / s⌉₊ := Nat.le_ceil _
    have h2 : (N : ℝ) = ⌈r₁ / s⌉₊ + 1 := by rw [← hNdef]; push_cast; ring
    rw [div_le_iff₀ hs] at h1
    rw [h2]
    nlinarith
  have hmaps : MapsTo γ (Icc t₀ t₁) (obox (latPt s (0 : Zd d)) (s * N)) := by
    intro τ hτ i
    have h1 := ((hin τ hτ).1 i)
    rw [HigherDimLFPP.DGZ.latPt_zero]
    simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
    linarith
  obtain ⟨l, x₀, x₁, -, hl, hhead, hlast, hx₀, hx₁, hsites⟩ :=
    exists_discretization hs 0 hN1 h01.le
      (hγ.mono (Icc_subset_Icc h0 h1)) hmaps
  -- the discretized path is long
  have hfar : ¬ WithinInf (D : ℤ) x₀ x₁ := by
    obtain ⟨j, hj⟩ : ∃ j, r₁ - 3 * s ≤ |γ t₁ j| := by
      have h := ht₁.2
      rw [mem_obox] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simpa using hj⟩
    have h0j : |γ t₀ j| ≤ r₂ + 3 * s := by
      have := ht₀.1 j
      simpa using this
    have hx₀j : |γ t₀ j - s * (x₀ j : ℝ)| < s := hx₀ j
    have hx₁j : |γ t₁ j - s * (x₁ j : ℝ)| < s := hx₁ j
    intro hW
    have hWj : |((x₁ j : ℤ) : ℝ) - (x₀ j : ℝ)| ≤ D := by
      have := hW j
      rw [abs_sub_comm] at this
      exact_mod_cast this
    have h3 : s * |((x₁ j : ℤ) : ℝ) - (x₀ j : ℝ)| ≤ s * D := mul_le_mul_of_nonneg_left hWj hs.le
    have h4 : |s * (x₁ j : ℝ) - s * (x₀ j : ℝ)| = s * |((x₁ j : ℤ) : ℝ) - (x₀ j : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hs]
    have h5 := abs_sub_abs_le_abs_sub (γ t₁ j) (γ t₀ j)
    have key : |γ t₁ j - γ t₀ j| ≤ |γ t₁ j - s * (x₁ j : ℝ)| +
        |s * (x₁ j : ℝ) - s * (x₀ j : ℝ)| + |γ t₀ j - s * (x₀ j : ℝ)| := by
      rw [abs_sub_comm (γ t₀ j)]
      calc |γ t₁ j - γ t₀ j| = |(γ t₁ j - s * (x₁ j : ℝ)) + (s * (x₁ j : ℝ) - s * (x₀ j : ℝ)) +
            (s * (x₀ j : ℝ) - γ t₀ j)| := by ring_nf
        _ ≤ _ := abs_add_three _ _ _
    linarith
  -- an open site on the discretized path
  obtain ⟨u, hul, huO⟩ := exists_mem_open_of_connIn hdiam (connIn_of_isChain hl)
    ⟨x₀, List.mem_of_mem_head? hhead, x₁, List.mem_of_mem_getLast? hlast, hfar⟩
  obtain ⟨-, -, τ, hτ, hγτ⟩ := hsites u hul
  have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hτ.1, hτ.2.trans h1⟩
  have hτsh := hin τ hτ
  have hreg : ∀ i, s * |(u i : ℝ)| ≤ r₁ := by
    intro i
    have h1 : |γ τ i - s * (u i : ℝ)| < s := hγτ i
    have h2 : |γ τ i| ≤ r₁ - 3 * s := by
      have := hτsh.1 i
      simpa using this
    have h3 := abs_sub_abs_le_abs_sub (s * (u i : ℝ)) (γ τ i)
    rw [abs_sub_comm] at h1
    rw [abs_mul, abs_of_pos hs] at h3
    linarith
  -- the crossing of `B̄_{2s}(s u) \ B_s(s u)`
  have hout : γ 0 ∉ obox (latPt s u) (2 * s) := by
    rw [hγ0]
    intro hxo
    obtain ⟨j, hj⟩ : ∃ j, r₂ + 3 * s ≤ |γ τ j| := by
      have h := hτsh.2
      rw [mem_obox] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simpa using hj⟩
    have h1 : |γ τ j - s * (u j : ℝ)| < s := hγτ j
    have h2 : |x j - s * (u j : ℝ)| < 2 * s := hxo j
    have h3 : |x j| ≤ r₂ := by
      have := (mem_lsph.1 hx).1 j
      simpa using this
    have h4 := abs_sub_abs_le_abs_sub (γ τ j) (x j)
    have h5 := abs_sub_le (γ τ j) (s * (u j : ℝ)) (x j)
    rw [abs_sub_comm (s * (u j : ℝ)) (x j)] at h5
    linarith
  have hinner : linfDist (latPt s u) (γ τ) ≤ s :=
    (linfDist_le_iff hs.le).mpr (obox_subset_cbox _ _ hγτ)
  have houter : 2 * s ≤ linfDist (latPt s u) (γ 0) :=
    le_of_not_gt (fun h => hout ((linfDist_lt_iff (by positivity)).mp h))
  have hcross := radialCross_le_dist M hL hcont (continuous_linfDist (latPt s u))
    (by linarith : s ≤ 2 * s) hinner houter
  have hrad : (⨅ (x : {x // linfDist (latPt s u) x = s})
      (y : {y // linfDist (latPt s u) y = 2 * s}), M (x, y)) =
      cross M.toExtMetric (latPt s u) s (2 * s) :=
    (cross_eq_level_iInf M.toExtMetric (latPt s u) hs (mul_pos two_pos hs)).symm
  rw [hrad] at hcross
  have hends : M (γ τ, γ 0) ≤ M.toExtMetric.len γ 0 1 :=
    eVariationOn.edist_le (M.toExtMetric.pt ∘ γ) hτ01 (left_mem_Icc.mpr zero_le_one)
  exact not_lt_of_ge ((hopen u huO hreg).trans (hcross.trans hends)) hlen

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.le_cross_of_smallDiam
