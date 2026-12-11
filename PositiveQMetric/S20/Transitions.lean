import PositiveQMetric.S20.ContractBasics

/-!
# Cut transitions of a short middle (combinatorial core of SV-20.19)

SV-20.19, proof of Proposition 13.42, paper p. 94, text lines 4909–4920.

A path segment goes from a fixed open neighbourhood `OL` of one truncated branch of a
cut to a fixed neighbourhood `OR` of the other. The depth-`n` gate at the cut supplies a
trigger `Trig`, an outer chart `Out` and two disjoint open branch labels `L, R` covering
the closed tube outside the trigger. If every subsegment whose interior avoids the closed
tube has Euclidean displacement below the separation `δ` of the fixed neighbourhoods and
labels, then either the segment meets the trigger and leaves the outer chart, or it has a
genuine exterior excursion from the left label to the right label. Then the gate lemmas
of SV-20.11 (`trigger_contact`, `opposite_label_contacts`) apply to that very subpath.

This replaces the blueprint's subsequence extraction (SV-20.18) by an explicit
quantitative separation argument (SIMPLER): no limiting path is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace PositiveQMetric

/-- The two alternatives of a cut transition. -/
theorem s20_cut_transition {X : Type*} [MetricSpace X] {P : ℝ → X} {α β δ : ℝ}
    (hαβ : α ≤ β) (hP : ContinuousOn P (Icc α β))
    {OL OR Trig Out L R Nc : Set X} (hNc : IsClosed Nc) (hL : IsOpen L) (hR : IsOpen R)
    (hLR : Disjoint L R) (hcover : Nc \ Trig ⊆ L ∪ R)
    (hOLc : IsClosed OL) (hORc : IsClosed OR)
    (hOLOut : Disjoint OL Out)
    (hsepOLOR : ∀ x ∈ OL, ∀ y ∈ OR, δ ≤ dist x y)
    (hsepLOR : ∀ x ∈ L, ∀ y ∈ OR, δ ≤ dist x y)
    (hsepOLR : ∀ x ∈ OL, ∀ y ∈ R, δ ≤ dist x y)
    (hα : P α ∈ OL) (hβ : P β ∈ OR)
    (hexc : ∀ s s', α ≤ s → s ≤ s' → s' ≤ β → (∀ r ∈ Ioo s s', P r ∉ Nc) →
      dist (P s) (P s') < δ) :
    (∃ a b, α ≤ a ∧ a ≤ b ∧ b ≤ β ∧ (∃ r ∈ Icc a b, P r ∈ Trig) ∧
      ∃ r ∈ Icc a b, P r ∉ Out) ∨
    (∃ a b, α ≤ a ∧ a < b ∧ b ≤ β ∧ P a ∈ Nc ∩ L ∧ P b ∈ Nc ∩ R ∧
      ∀ r ∈ Ioo a b, P r ∉ Nc) := by
  -- first arrival in `OR`, last prior departure from `OL`
  obtain ⟨β', hβ', hPβ', hbefore⟩ := s20_first_time hP hORc ⟨β, ⟨hαβ, le_rfl⟩, hβ⟩
  obtain ⟨α', hα', hPα', hafter⟩ := s20_last_time (hP.mono (Icc_subset_Icc le_rfl hβ'.2))
    hOLc ⟨α, ⟨le_rfl, hβ'.1⟩, hα⟩
  have hdpos : ∀ {x y : X}, x ∈ OL → y ∈ OR → x ≠ y := fun hx hy hxy => by
    have := hsepOLOR _ hx _ hy
    have hexc' := hexc α α le_rfl le_rfl hαβ (fun r hr => absurd hr.2 (not_lt.mpr hr.1.le))
    rw [dist_self] at hexc'
    rw [hxy, dist_self] at this
    linarith
  have hα'β' : α' < β' := lt_of_le_of_ne hα'.2 (fun h => hdpos hPα' hPβ' (congrArg P h))
  by_cases htrig : ∃ r ∈ Icc α' β', P r ∈ Trig
  · left
    exact ⟨α', β', hα'.1, hα'β'.le, hβ'.2, htrig, α', ⟨le_rfl, hα'β'.le⟩,
      fun h => disjoint_left.mp hOLOut hPα' h⟩
  · right
    push Not at htrig
    have hPc : ContinuousOn P (Icc α' β') := hP.mono (Icc_subset_Icc hα'.1 hβ'.2)
    -- tube visits are labelled
    have hlab : ∀ r ∈ Icc α' β', P r ∈ Nc → P r ∈ L ∨ P r ∈ R := fun r hr hN =>
      hcover ⟨hN, htrig r hr⟩
    have hSR : IsClosed (Icc α' β' ∩ P ⁻¹' (Nc ∩ Lᶜ)) :=
      hPc.preimage_isClosed_of_isClosed isClosed_Icc (hNc.inter hL.isClosed_compl)
    have hSL : IsClosed (Icc α' β' ∩ P ⁻¹' (Nc ∩ Rᶜ)) :=
      hPc.preimage_isClosed_of_isClosed isClosed_Icc (hNc.inter hR.isClosed_compl)
    -- some tube visit lies in `R`
    have hexR : ∃ r ∈ Icc α' β', P r ∈ Nc ∩ Lᶜ := by
      by_contra hno
      push Not at hno
      by_cases hS : ∃ r ∈ Icc α' β', P r ∈ Nc
      · obtain ⟨r₀, hr₀, hPr₀, hlast⟩ := s20_last_time hPc hNc hS
        have hr₀L : P r₀ ∈ L := by
          by_contra h
          exact hno r₀ hr₀ ⟨hPr₀, h⟩
        have := hexc r₀ β' (hα'.1.trans hr₀.1) hr₀.2 hβ'.2 (fun r hr =>
          hlast r ⟨hr.1, hr.2.le⟩)
        linarith [hsepLOR _ hr₀L _ hPβ']
      · push Not at hS
        have := hexc α' β' hα'.1 hα'β'.le hβ'.2 (fun r hr => hS r (Ioo_subset_Icc_self hr))
        linarith [hsepOLOR _ hPα' _ hPβ']
    obtain ⟨τR, hτR, hPτR, hfirstR⟩ := s20_first_time hPc
      ((hNc.inter hL.isClosed_compl)) hexR
    have hτRR : P τR ∈ R := (hlab τR hτR hPτR.1).resolve_left hPτR.2
    -- some earlier tube visit lies in `L`
    have hexL : ∃ r ∈ Icc α' τR, P r ∈ Nc ∩ Rᶜ := by
      by_contra hno
      push Not at hno
      have hfree : ∀ r ∈ Ioo α' τR, P r ∉ Nc := fun r hr hN => by
        rcases hlab r ⟨hr.1.le, hr.2.le.trans hτR.2⟩ hN with hl | hr'
        · exact hno r (Ioo_subset_Icc_self hr) ⟨hN, fun h => disjoint_left.mp hLR hl h⟩
        · exact hfirstR r ⟨hr.1.le, hr.2⟩ ⟨hN, fun h => disjoint_left.mp hLR h hr'⟩
      have := hexc α' τR hα'.1 hτR.1 (hτR.2.trans hβ'.2) hfree
      linarith [hsepOLR _ hPα' _ hτRR]
    obtain ⟨τL, hτL, hPτL, hlastL⟩ := s20_last_time
      (hPc.mono (Icc_subset_Icc le_rfl hτR.2)) (hNc.inter hR.isClosed_compl) hexL
    have hτLL : P τL ∈ L := (hlab τL ⟨hτL.1, hτL.2.trans hτR.2⟩ hPτL.1).resolve_right hPτL.2
    have hτLR : τL < τR := lt_of_le_of_ne hτL.2 (fun h => by
      rw [h] at hτLL
      exact disjoint_left.mp hLR hτLL hτRR)
    refine ⟨τL, τR, hα'.1.trans hτL.1, hτLR, hτR.2.trans hβ'.2, ⟨hPτL.1, hτLL⟩,
      ⟨hPτR.1, hτRR⟩, fun r hr hN => ?_⟩
    rcases hlab r ⟨hτL.1.trans hr.1.le, hr.2.le.trans hτR.2⟩ hN with hl | hr'
    · exact hlastL r ⟨hr.1, hr.2.le⟩ ⟨hN, fun h => disjoint_left.mp hLR hl h⟩
    · exact hfirstR r ⟨hτL.1.trans hr.1.le, hr.2⟩
        ⟨hN, fun h => disjoint_left.mp hLR h hr'⟩

#print axioms s20_cut_transition

end PositiveQMetric
