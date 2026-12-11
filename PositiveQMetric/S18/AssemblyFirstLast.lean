import PositiveQMetric.S18.AssemblyLabelGeometry

/-!
# Restoration windows as first and last visits

`s18_firstLast_window`: along a path continuous on `[0, L]`, the first and last visits `ra ≤ rb`
of a closed region `B` containing an open region `W` that the path enters (and that contains
neither endpoint) satisfy: `ra < rb`, both are visits of `B` outside `W`, and every visit of `B`
lies in `[ra, rb]`. `s18_windows_disjoint`: first-to-last windows of two regions are disjoint if
the path never visits the second region between two visits of the first, and conversely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace PositiveQMetric

/-- **First and last visits** of a closed region along a path. -/
theorem s18_firstLast_window {X : Type*} [TopologicalSpace X] (P : ℝ → X) {L : ℝ}
    (hP : ContinuousOn P (Icc 0 L)) (B W : Set X) (hB : IsClosed B) (hW : IsOpen W)
    (hWB : W ⊆ B) (h0 : P 0 ∉ W) (hL : P L ∉ W) {τv : ℝ} (hτv : τv ∈ Icc 0 L) (hv : P τv ∈ W) :
    ∃ ra rb : ℝ, ra < rb ∧ 0 ≤ ra ∧ rb ≤ L ∧ P ra ∈ B ∧ P rb ∈ B ∧ P ra ∉ W ∧ P rb ∉ W ∧
      ∀ τ ∈ Icc 0 L, P τ ∈ B → τ ∈ Icc ra rb := by
  set T : Set ℝ := Icc 0 L ∩ P ⁻¹' B with hT
  have hTc : IsClosed T := hP.preimage_isClosed_of_isClosed isClosed_Icc hB
  have hTk : IsCompact T := isCompact_Icc.of_isClosed_subset hTc inter_subset_left
  have hTne : T.Nonempty := ⟨τv, hτv, hWB hv⟩
  have hbdd : BddBelow T := hTk.isBounded.bddBelow
  have hbdd' : BddAbove T := hTk.isBounded.bddAbove
  set ra := sInf T with hra
  set rb := sSup T with hrb
  have hraT : ra ∈ T := hTk.sInf_mem hTne
  have hrbT : rb ∈ T := hTk.sSup_mem hTne
  have hle : ∀ τ ∈ T, ra ≤ τ ∧ τ ≤ rb := fun τ hτ => ⟨csInf_le hbdd hτ, le_csSup hbdd' hτ⟩
  -- an `L`-interior-side approach: points of `W` near a visit time are visits
  have hnear : ∀ τ₀ ∈ Icc 0 L, P τ₀ ∈ W → ∃ ε > 0, ∀ τ ∈ Icc 0 L, |τ - τ₀| < ε → τ ∈ T := by
    intro τ₀ hτ₀ hW₀
    have hmem : P ⁻¹' W ∈ 𝓝[Icc 0 L] τ₀ := (hP τ₀ hτ₀).preimage_mem_nhdsWithin (hW.mem_nhds hW₀)
    obtain ⟨u, hu, hτu, hsub⟩ := mem_nhdsWithin.mp hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu τ₀ hτu
    refine ⟨ε, hε, fun τ hτ hd => ⟨hτ, hWB (hsub ⟨hball ?_, hτ⟩)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]; exact hd
  have hraW : P ra ∉ W := by
    intro hW₀
    have hra0 : 0 < ra := by
      rcases eq_or_lt_of_le hraT.1.1 with h | h
      · exact absurd (h ▸ hW₀) h0
      · exact h
    obtain ⟨ε, hε, hsub⟩ := hnear ra hraT.1 hW₀
    obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = max 0 (ra - ε / 2) := ⟨_, rfl⟩
    have hτ : τ ∈ Icc 0 L := by
      rw [hτdef]
      exact ⟨le_max_left _ _, max_le (hraT.1.1.trans hraT.1.2) (by linarith [hraT.1.2])⟩
    have hd : |τ - ra| < ε := by
      rw [hτdef, abs_lt]; constructor
      · have := le_max_right 0 (ra - ε / 2); linarith
      · rcases le_total 0 (ra - ε / 2) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    have hτlt : τ < ra := by rw [hτdef]; exact max_lt hra0 (by linarith)
    exact absurd (hle τ (hsub τ hτ hd)).1 (not_le.mpr hτlt)
  have hrbW : P rb ∉ W := by
    intro hW₀
    have hrbL : rb < L := by
      rcases eq_or_lt_of_le hrbT.1.2 with h | h
      · exact absurd (h ▸ hW₀) hL
      · exact h
    obtain ⟨ε, hε, hsub⟩ := hnear rb hrbT.1 hW₀
    obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = min L (rb + ε / 2) := ⟨_, rfl⟩
    have hτ : τ ∈ Icc 0 L := by
      rw [hτdef]
      exact ⟨le_min (hrbT.1.1.trans hrbL.le) (by linarith [hrbT.1.1]), min_le_left _ _⟩
    have hd : |τ - rb| < ε := by
      rw [hτdef, abs_lt]; constructor
      · rcases le_total L (rb + ε / 2) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · have := min_le_right L (rb + ε / 2); linarith
    have hτlt : rb < τ := by rw [hτdef]; exact lt_min hrbL (by linarith)
    exact absurd (hle τ (hsub τ hτ hd)).2 (not_le.mpr hτlt)
  have hvT : τv ∈ T := ⟨hτv, hWB hv⟩
  have hrav : ra < τv := by
    rcases eq_or_lt_of_le (hle τv hvT).1 with h | h
    · exact absurd (h ▸ hv) hraW
    · exact h
  exact ⟨ra, rb, hrav.trans_le (hle τv hvT).2, hraT.1.1, hrbT.1.2, hraT.2, hrbT.2, hraW, hrbW,
    fun τ hτ hτB => hle τ ⟨hτ, hτB⟩⟩

/-- **Disjoint windows from non-interleaving visits.** -/
theorem s18_windows_disjoint {X : Type*} (P : ℝ → X) {L : ℝ} (B B' : Set X)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (ha' : 0 ≤ a') (hb' : b' ≤ L)
    (hPa : P a ∈ B) (hPb : P b ∈ B) (hPa' : P a' ∈ B') (hPb' : P b' ∈ B')
    (hinter : ∀ τ₁ τ₂ τ₃, τ₁ ∈ Icc 0 L → τ₃ ∈ Icc 0 L → τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      P τ₁ ∈ B → P τ₂ ∈ B' → P τ₃ ∈ B → False)
    (hinter' : ∀ τ₁ τ₂ τ₃, τ₁ ∈ Icc 0 L → τ₃ ∈ Icc 0 L → τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      P τ₁ ∈ B' → P τ₂ ∈ B → P τ₃ ∈ B' → False) :
    Disjoint (Icc a b) (Icc a' b') := by
  refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
  rcases le_total a a' with h | h
  · exact hinter a a' b ⟨ha, hτ.1.trans (hτ.2.trans hb)⟩ ⟨ha.trans (h.trans (hτ'.1.trans hτ.2)),
      hb⟩ h (hτ'.1.trans hτ.2) hPa hPa' hPb
  · exact hinter' a' a b' ⟨ha', hτ'.1.trans (hτ'.2.trans hb')⟩
      ⟨ha'.trans (h.trans (hτ.1.trans hτ'.2)), hb'⟩ h (hτ.1.trans hτ'.2) hPa' hPa hPb'

end PositiveQMetric

#print axioms PositiveQMetric.s18_firstLast_window
#print axioms PositiveQMetric.s18_windows_disjoint
