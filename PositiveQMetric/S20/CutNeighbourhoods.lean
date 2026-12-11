import PositiveQMetric.S20.Excursions
import PositiveQMetric.S20.Transitions
import PositiveQMetric.S20.GermGates

/-!
# Fixed separated neighbourhoods of a cut and compatible depth-`n` gates

SV-20.19, paper p. 94, text lines 4911–4920 ("choose disjoint short two-stub
neighbourhoods ... shrink trigger/stub neighbourhoods and then `N_n` after the charts").

Before the discount depth is chosen, each cut `c` with branches `left ∪ right`
(`left ∩ right ⊆ {c}`) and a radius `θ > 0` receives fixed closed sets `OL, OR` (the far
parts of the branches, thickened by `δ`) and open sets `NL ⊇ left`, `NR ⊇ right`, with
uniform separation `δ` (`s20_exists_cut_neighbourhoods`). At every depth the gates at `c`
are chosen inside these fixed sets (`S20CutGate`). The single-cut transition
(`s20_cut_transition`) then yields an actual selected contact near the cut
(`S20CutGate.cut_contact`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- A coordinate difference is at most the Euclidean distance. -/
theorem s20_coord_le_dist {d : ℕ} (x y : Space d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (x - y) i
  simpa [Real.norm_eq_abs] using this

/-- Fixed separated neighbourhoods of the two branches of a cut. -/
theorem s20_exists_cut_neighbourhoods {d : ℕ} {left right : Set (Space d)} {c : Space d}
    (hL : IsCompact left) (hR : IsCompact right) (hLR : left ∩ right ⊆ {c})
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (δ : ℝ) (FL FR NL NR : Set (Space d)), 0 < δ ∧ IsClosed FL ∧ IsClosed FR ∧
      IsOpen NL ∧ IsOpen NR ∧ left ⊆ NL ∧ right ⊆ NR ∧
      Disjoint FL (obox c (θ / 2)) ∧ Disjoint FR (obox c (θ / 2)) ∧
      (∀ x ∈ FL, ∀ y ∈ FR, δ ≤ dist x y) ∧
      (∀ x ∈ NL, ∀ y ∈ FR, δ ≤ dist x y) ∧
      (∀ x ∈ FL, ∀ y ∈ NR, δ ≤ dist x y) ∧
      (∀ x ∈ left, x ∉ obox c θ → ∀ y, dist y x ≤ δ → y ∈ FL) ∧
      (∀ x ∈ right, x ∉ obox c θ → ∀ y, dist y x ≤ δ → y ∈ FR) := by
  set KL' := left \ obox c (θ / 4) with hKL'
  set KR' := right \ obox c (θ / 4) with hKR'
  have hKL'c : IsCompact KL' := hL.diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hKR'c : IsCompact KR' := hR.diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hdisj : Disjoint KL' KR' := by
    rw [disjoint_left]
    intro x hx hy
    have hxc : x = c := hLR ⟨hx.1, hy.1⟩
    exact hx.2 (hxc ▸ HigherDimLFPP.DGZ.mem_obox_self c (by positivity))
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hKL'c hKR'c.isClosed hdisj
  set δ : ℝ := min (r : ℝ) (θ / 4) / 3 with hδ
  have hδpos : 0 < δ := by
    have : 0 < min (r : ℝ) (θ / 4) := lt_min (by exact_mod_cast hr) (by positivity)
    positivity
  have hδr : 3 * δ ≤ r := by
    have : min (r : ℝ) (θ / 4) ≤ r := min_le_left _ _
    rw [hδ]; linarith
  have hδθ : 12 * δ ≤ θ := by
    have : min (r : ℝ) (θ / 4) ≤ θ / 4 := min_le_right _ _
    rw [hδ]; linarith
  have hsep' : ∀ x ∈ KL', ∀ y ∈ KR', 3 * δ ≤ dist x y := fun x hx y hy => by
    have h := hsep x hx y hy
    rw [edist_dist] at h
    have h' : (r : ℝ) < dist x y := by
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (r.2)).mp
        (by simpa [ENNReal.ofReal_coe_nnreal] using h)
      exact this
    linarith
  set KLf := left \ obox c θ with hKLf
  set KRf := right \ obox c θ with hKRf
  have hKLfc : IsCompact KLf := hL.diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hKRfc : IsCompact KRf := hR.diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hKLfsub : KLf ⊆ KL' := fun x hx => ⟨hx.1, fun h => hx.2 (fun i =>
    (h i).trans (by linarith))⟩
  have hKRfsub : KRf ⊆ KR' := fun x hx => ⟨hx.1, fun h => hx.2 (fun i =>
    (h i).trans (by linarith))⟩
  refine ⟨δ, cthickening δ KLf, cthickening δ KRf,
    thickening δ KL' ∪ obox c (θ / 4), thickening δ KR' ∪ obox c (θ / 4), hδpos,
    isClosed_cthickening, isClosed_cthickening,
    isOpen_thickening.union (HigherDimLFPP.DGZ.isOpen_obox _ _),
    isOpen_thickening.union (HigherDimLFPP.DGZ.isOpen_obox _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x hx
    by_cases hb : x ∈ obox c (θ / 4)
    · exact Or.inr hb
    · exact Or.inl (self_subset_thickening hδpos _ ⟨hx, hb⟩)
  · intro x hx
    by_cases hb : x ∈ obox c (θ / 4)
    · exact Or.inr hb
    · exact Or.inl (self_subset_thickening hδpos _ ⟨hx, hb⟩)
  · -- far thickenings miss the half box
    rw [disjoint_left]
    intro x hx hxb
    rw [hKLfc.cthickening_eq_biUnion_closedBall hδpos.le] at hx
    obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hi⟩ : ∃ i, θ ≤ |x' i - c i| := by
      by_contra h
      push Not at h
      exact hx'.2 h
    have h1 := s20_coord_le_dist x' x i
    have h2 := hxb i
    rw [mem_closedBall, dist_comm] at hxx'
    have h3 : |x' i - c i| ≤ |x' i - x i| + |x i - c i| := by
      calc |x' i - c i| = |(x' i - x i) + (x i - c i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · rw [disjoint_left]
    intro x hx hxb
    rw [hKRfc.cthickening_eq_biUnion_closedBall hδpos.le] at hx
    obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, hi⟩ : ∃ i, θ ≤ |x' i - c i| := by
      by_contra h
      push Not at h
      exact hx'.2 h
    have h1 := s20_coord_le_dist x' x i
    have h2 := hxb i
    rw [mem_closedBall, dist_comm] at hxx'
    have h3 : |x' i - c i| ≤ |x' i - x i| + |x i - c i| := by
      calc |x' i - c i| = |(x' i - x i) + (x i - c i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · intro x hx y hy
    rw [hKLfc.cthickening_eq_biUnion_closedBall hδpos.le] at hx
    rw [hKRfc.cthickening_eq_biUnion_closedBall hδpos.le] at hy
    obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨y', hy', hyy'⟩ := mem_iUnion₂.mp hy
    rw [mem_closedBall] at hxx' hyy'
    have := hsep' x' (hKLfsub hx') y' (hKRfsub hy')
    have h4 := dist_triangle4 x' x y y'
    rw [dist_comm x' x] at h4
    linarith
  · intro x hx y hy
    rw [hKRfc.cthickening_eq_biUnion_closedBall hδpos.le] at hy
    obtain ⟨y', hy', hyy'⟩ := mem_iUnion₂.mp hy
    rw [mem_closedBall] at hyy'
    rcases hx with hx | hx
    · obtain ⟨x', hx', hxx'⟩ := mem_thickening_iff.mp hx
      have := hsep' x' hx' y' (hKRfsub hy')
      have h4 := dist_triangle4 x' x y y'
      rw [dist_comm x' x] at h4
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, θ ≤ |y' i - c i| := by
        by_contra h
        push Not at h
        exact hy'.2 h
      have h1 := s20_coord_le_dist y' y i
      have h1' := s20_coord_le_dist y x i
      have h2 := hx i
      have h3 : |y' i - c i| ≤ |y' i - y i| + |y i - x i| + |x i - c i| := by
        calc |y' i - c i| = |(y' i - y i) + (y i - x i) + (x i - c i)| := by ring_nf
          _ ≤ |(y' i - y i) + (y i - x i)| + |x i - c i| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
      rw [dist_comm] at hyy'
      rw [dist_comm] at h1'
      linarith
  · intro x hx y hy
    rw [hKLfc.cthickening_eq_biUnion_closedBall hδpos.le] at hx
    obtain ⟨x', hx', hxx'⟩ := mem_iUnion₂.mp hx
    rw [mem_closedBall] at hxx'
    rcases hy with hy | hy
    · obtain ⟨y', hy', hyy'⟩ := mem_thickening_iff.mp hy
      have := hsep' x' (hKLfsub hx') y' hy'
      have h4 := dist_triangle4 x' x y y'
      rw [dist_comm x' x, dist_comm y y'] at h4
      rw [dist_comm y y'] at hyy'
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, θ ≤ |x' i - c i| := by
        by_contra h
        push Not at h
        exact hx'.2 h
      have h1 := s20_coord_le_dist x' x i
      have h1' := s20_coord_le_dist x y i
      have h2 := hy i
      have h3 : |x' i - c i| ≤ |x' i - x i| + |x i - y i| + |y i - c i| := by
        calc |x' i - c i| = |(x' i - x i) + (x i - y i) + (y i - c i)| := by ring_nf
          _ ≤ |(x' i - x i) + (x i - y i)| + |y i - c i| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
      rw [dist_comm] at hxx'
      linarith
  · intro x hx hxb y hy
    exact mem_cthickening_of_dist_le y x δ _ ⟨hx, hxb⟩ hy
  · intro x hx hxb y hy
    exact mem_cthickening_of_dist_le y x δ _ ⟨hx, hxb⟩ hy

/-- Depth-`n` gate geometry at one oriented cut, chosen inside the fixed neighbourhoods
`NL ⊇ left`, `NR ⊇ right` and the half box `obox c (θ/2)`. Its two path fields are exactly
the selected-contact conclusions of SV-20.11 (`trigger_contact`,
`opposite_label_contacts`) for this cut. -/
structure S20CutGate {d : ℕ} (E : ExtMetric (Space d)) (c : Space d)
    (left right Nc H NL NR : Set (Space d)) (B η θ : ℝ) where
  Trig : Set (Space d)
  Out : Set (Space d)
  L : Set (Space d)
  R : Set (Space d)
  L_open : IsOpen L
  R_open : IsOpen R
  LR : Disjoint L R
  cover : Nc \ Trig ⊆ L ∪ R
  Out_sub : Out ⊆ obox c (θ / 2)
  L_sub : L ⊆ NL
  R_sub : R ⊆ NR
  trigger : ∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b → ContinuousOn P (Icc a b) →
    E.len P a b ≤ ENNReal.ofReal B → (∃ t ∈ Icc a b, P t ∈ Trig) →
    (∃ t ∈ Icc a b, P t ∉ Out) →
    ∃ t ∈ Icc a b, ∃ hPt : P t ∈ H, ∃ hc : c ∈ H,
      E.internal H (⟨P t, hPt⟩, ⟨c, hc⟩) < ENNReal.ofReal η
  opposite : ∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b → ContinuousOn P (Icc a b) →
    E.len P a b ≤ ENNReal.ofReal B → P a ∈ Nc ∩ L → P b ∈ Nc ∩ R →
    ∃ x ∈ left, ∃ y ∈ right, ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
      ∃ hs : P s ∈ H, ∃ ht : P t ∈ H, ∃ hx : x ∈ H, ∃ hy : y ∈ H,
        E.internal H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal η ∧
        E.internal H (⟨P t, ht⟩, ⟨y, hy⟩) < ENNReal.ofReal η

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- A short locally dominated segment from the far left neighbourhood to the far right
neighbourhood of a cut has an actual selected contact near the cut: either a trigger
contact with access `< η` to the cut itself, or the earlier contact of an opposite-label
exterior excursion, with access `< η` to a left-branch anchor `x` while the later contact
accesses a right-branch anchor `y`. -/
theorem cut_contact {c : Space d} {left right NL NR : Set (Space d)} {θ : ℝ}
    (g : S20CutGate K.E c left right (closure K.N) K.H NL NR K.B K.η θ)
    {δ : ℝ} {FL FR : Set (Space d)} (hFL : IsClosed FL) (hFR : IsClosed FR)
    (hFLout : Disjoint FL (obox c (θ / 2)))
    (hsepFF : ∀ x ∈ FL, ∀ y ∈ FR, δ ≤ dist x y) (hsepNF : ∀ x ∈ NL, ∀ y ∈ FR, δ ≤ dist x y)
    (hsepFN : ∀ x ∈ FL, ∀ y ∈ NR, δ ≤ dist x y)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hU : MapsTo P (Icc α β) K.U)
    {m : ℝ} (hmass : μ (Icc α β) ≤ ENNReal.ofReal m)
    (hBlen : (K.C : ℝ) * (m / K.lam) ≤ K.B)
    (hexcsmall : ∀ s s', α ≤ s → s ≤ s' → s' ≤ β → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      dist (P s) (P s') < δ)
    (hPα : P α ∈ FL) (hPβ : P β ∈ FR) :
    ∃ s ∈ Icc α β, ∃ hs : P s ∈ K.H,
      (∃ hc : c ∈ K.H, K.E.internal K.H (⟨P s, hs⟩, ⟨c, hc⟩) < ENNReal.ofReal K.η) ∨
      (∃ x ∈ left, ∃ y ∈ right, ∃ hx : x ∈ K.H, ∃ hy : y ∈ K.H,
        K.E.internal K.H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal K.η ∧
        ∃ s' ∈ Icc α β, s < s' ∧ ∃ hs' : P s' ∈ K.H,
          K.E.internal K.H (⟨P s', hs'⟩, ⟨y, hy⟩) < ENNReal.ofReal K.η ∧
          ∃ τL τR : ℝ, α ≤ τL ∧ τL ≤ s ∧ s' ≤ τR ∧ τR ≤ β ∧
            ∀ r ∈ Ioo τL τR, P r ∉ closure K.N) := by
  have hPc : ContinuousOn P (Icc α β) := hP.mono (Icc_subset_Icc hα0 hβ1)
  -- metric continuity and the length cap on every subsegment
  have hsub : ∀ a b, α ≤ a → a ≤ b → b ≤ β →
      K.E.IsCurve P a b ∧ K.E.len P a b ≤ ENNReal.ofReal K.B := by
    intro a b ha hab hb
    have hUab : MapsTo P (Icc a b) K.U := fun t ht => hU ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hD := s20_isCurve_of_admissible K.D hadm K.hlam (hα0.trans ha) hab (hb.trans hβ1)
      hUab (fun t _ => K.hw_lo _)
    refine ⟨s20_isCurve_of_comparison K.E K.D K.hEC hD, ?_⟩
    have hlenD := s20_len_bound K.hlam (s20_len_le_of_admissible K.D hadm (hα0.trans ha) hab
      (hb.trans hβ1) hUab (fun t _ => K.hw_lo _))
      ((measure_mono (Icc_subset_Icc ha hb)).trans hmass)
    exact (s20_len_le_of_comparison K.E K.D K.hEC P a b).trans
      ((mul_le_mul_right hlenD _).trans (by
        rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hBlen))
  rcases s20_cut_transition hαβ hPc isClosed_closure g.L_open g.R_open g.LR g.cover hFL hFR
      (hFLout.mono_right g.Out_sub) hsepFF (fun x hx y hy => hsepNF x (g.L_sub hx) y hy)
      (fun x hx y hy => hsepFN x hx y (g.R_sub hy)) hPα hPβ hexcsmall with
    ⟨a, b, ha, hab, hb, hmeet, hleave⟩ | ⟨τL, τR, hτL, hτLR, hτR, hPτL, hPτR, hfree⟩
  · obtain ⟨hE, hlen⟩ := hsub a b ha hab hb
    obtain ⟨t, ht, hPt, hc, hacc⟩ := g.trigger P a b hE (hPc.mono (Icc_subset_Icc ha hb))
      hlen hmeet hleave
    exact ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, hPt, Or.inl ⟨hc, hacc⟩⟩
  · obtain ⟨hE, hlen⟩ := hsub τL τR hτL hτLR.le hτR
    obtain ⟨x, hx, y, hy, s, hs, s', hs', hss', hPs, hPs', hxH, hyH, haccx, haccy⟩ :=
      g.opposite P τL τR hE (hPc.mono (Icc_subset_Icc hτL hτR)) hlen hPτL hPτR
    exact ⟨s, ⟨hτL.trans hs.1, hs.2.trans hτR⟩, hPs, Or.inr ⟨x, hx, y, hy, hxH, hyH, haccx,
      s', ⟨hτL.trans hs'.1, hs'.2.trans hτR⟩, hss', hPs', haccy, τL, τR, hτL, hs.1, hs'.2, hτR,
      hfree⟩⟩

end S20BracketData

#print axioms s20_exists_cut_neighbourhoods
#print axioms S20BracketData.cut_contact

end PositiveQMetric
