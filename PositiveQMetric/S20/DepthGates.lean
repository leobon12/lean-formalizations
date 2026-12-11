import PositiveQMetric.S20.CutNeighbourhoods

/-!
# Depth gates inside fixed cut neighbourhoods (SV-20.11 / SV-20.16 at one depth)

Lemma 13.41 and the proof of Proposition 13.42, paper pp. 91–93, text lines 4819–4843 and
4888–4894: at a fixed depth, the global germ charts, the cut charts with their triggers
and the two branch-label covers are chosen first; the tube is chosen last. Here the cut
chart lies inside `obox c (θ/2)` and the two branch covers inside the fixed neighbourhoods
`NL ⊇ left`, `NR ⊇ right` (`s20_exists_cut_neighbourhoods`), which is what SV-20.19 needs
("shrink trigger/stub neighbourhoods and then `N_n` after the charts").

`s20_exists_depth_gates` returns the tube, the entry gate (selected contact before the
first tube contact for paths starting outside the chart buffers) and one `S20CutGate` per
oriented cut. The only analytic input is Lemma 13.12 (`GermAccessInput`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The gate pieces at one oriented cut, before the tube. -/
theorem s20_exists_cut_gate_pieces {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) {left right H NL NR : Set (Space d)} {c : Space d}
    (hL : IsCompact left) (hR : IsCompact right) (hLR : left ∩ right = {c})
    (hH : IsOpen H) (hLH : left ⊆ H) (hRH : right ⊆ H) (hNL : IsOpen NL) (hNR : IsOpen NR)
    (hLN : left ⊆ NL) (hRN : right ⊆ NR) (hns : ∀ x ∈ left ∪ right, E.Nonsingular x)
    {θ : ℝ} (hθ : 0 < θ) (B η : ℝ) (hη : 0 < η) :
    ∃ Trig Out L R : Set (Space d), IsOpen Trig ∧ IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧
      Out ⊆ obox c (θ / 2) ∧ L ⊆ NL ∧ R ⊆ NR ∧ left ∪ right ⊆ Trig ∪ L ∪ R ∧
      (∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b → ContinuousOn P (Icc a b) →
        E.len P a b ≤ ENNReal.ofReal B → (∃ t ∈ Icc a b, P t ∈ Trig) →
        (∃ t ∈ Icc a b, P t ∉ Out) →
        ∃ t ∈ Icc a b, ∃ hPt : P t ∈ H, ∃ hc : c ∈ H,
          E.internal H (⟨P t, hPt⟩, ⟨c, hc⟩) < ENNReal.ofReal η) ∧
      (∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b → ContinuousOn P (Icc a b) →
        E.len P a b ≤ ENNReal.ofReal B → P a ∈ L → P b ∈ R →
        ∃ x ∈ left, ∃ y ∈ right, ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
          ∃ hs : P s ∈ H, ∃ ht : P t ∈ H, ∃ hx : x ∈ H, ∃ hy : y ∈ H,
            E.internal H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal η ∧
            E.internal H (⟨P t, ht⟩, ⟨y, hy⟩) < ENNReal.ofReal η) := by
  classical
  have hcL : c ∈ left := (hLR.symm ▸ mem_singleton c : c ∈ left ∩ right).1
  have hcH : c ∈ H := hLH hcL
  -- the cut chart inside `H ∩ obox c (θ/2)`
  have hO : IsOpen (H ∩ obox c (θ / 2)) := hH.inter (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have hcO : c ∈ H ∩ obox c (θ / 2) := ⟨hcH, HigherDimLFPP.DGZ.mem_obox_self c (by positivity)⟩
  obtain ⟨chart⟩ := s20_exists_germ_chart E haccess (hns c (Or.inl hcL)) hO hcO B η hη
  set ρ : ℝ := chart.innerRadius / 8 with hρ
  have hρpos : 0 < ρ := by have := chart.inner_pos; positivity
  have hρin : ρ < chart.innerRadius := by have := chart.inner_pos; rw [hρ]; linarith
  -- truncated branches and their separated chart covers
  let branches : S20CutBranchDecomposition (left ∪ right) c :=
    ⟨left, right, hL, hR, rfl, hLR⟩
  obtain ⟨hLt, hRt, hdisj, hcover⟩ := s20_cut_branch_truncations branches hρpos
  obtain ⟨UL, UR, hUL, hUR, hLUL, hRUR, hsep⟩ :=
    SeparatedNhds.of_isCompact_isCompact hLt hRt hdisj
  set OL := UL ∩ H ∩ NL with hOL
  set OR' := UR ∩ H ∩ NR with hOR
  have hOLo : IsOpen OL := (hUL.inter hH).inter hNL
  have hORo : IsOpen OR' := (hUR.inter hH).inter hNR
  have hOLsep : Disjoint OL OR' :=
    hsep.mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  have hLtO : left \ obox c (ρ / 2) ⊆ OL := fun x hx =>
    ⟨⟨hLUL hx, hLH hx.1⟩, hLN hx.1⟩
  have hRtO : right \ obox c (ρ / 2) ⊆ OR' := fun x hx =>
    ⟨⟨hRUR hx, hRH hx.1⟩, hRN hx.1⟩
  obtain ⟨FL, leftCharts, hcovL⟩ := s20_exists_finite_cube_germ_charts E haccess
    (left \ obox c (ρ / 2)) OL hLt hOLo hLtO (fun x hx => hns x (Or.inl hx.1)) B η hη
  obtain ⟨FR, rightCharts, hcovR⟩ := s20_exists_finite_cube_germ_charts E haccess
    (right \ obox c (ρ / 2)) OR' hRt hORo hRtO (fun x hx => hns x (Or.inr hx.1)) B η hη
  set L := ⋃ x ∈ FL, obox (x : Space d) (leftCharts x).innerRadius with hLdef
  set R := ⋃ x ∈ FR, obox (x : Space d) (rightCharts x).innerRadius with hRdef
  have hLsub : L ⊆ OL := by
    intro z hz
    obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
    exact (leftCharts x).outer_closure_subset
      (subset_closure (fun i => (hx i).trans (leftCharts x).inner_lt_outer))
  have hRsub : R ⊆ OR' := by
    intro z hz
    obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
    exact (rightCharts x).outer_closure_subset
      (subset_closure (fun i => (hx i).trans (rightCharts x).inner_lt_outer))
  refine ⟨obox c ρ, obox c chart.outerRadius, L, R, HigherDimLFPP.DGZ.isOpen_obox _ _,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _,
    hOLsep.mono hLsub hRsub, ?_, fun z hz => (hLsub hz).2, fun z hz => (hRsub hz).2, ?_, ?_, ?_⟩
  · intro z hz
    exact (chart.outer_closure_subset (subset_closure hz)).2
  · intro z hz
    rcases hcover hz with (htr | hl) | hr
    · exact Or.inl (Or.inl htr)
    · exact Or.inl (Or.inr (hcovL hl))
    · exact Or.inr (hcovR hr)
  · intro P a b hP hc hlen hmeet hleave
    have hmeet' : ∃ t ∈ Icc a b, P t ∈ obox c chart.innerRadius := by
      obtain ⟨t, ht, hPt⟩ := hmeet
      exact ⟨t, ht, fun i => (hPt i).trans hρin⟩
    obtain ⟨t, ht, hPt, hacc⟩ := chart.contact P a b hP hc hlen hmeet' hleave
    exact ⟨t, ht, hPt.1, hcH,
      (E.internal_anti (inter_subset_left : H ∩ obox c (θ / 2) ⊆ H) ⟨P t, hPt⟩
        ⟨c, chart.anchor_mem⟩).trans_lt hacc⟩
  · intro P a b hP hc hlen ha hb
    obtain ⟨x, y, s, hs, t, ht, hst, hsH, htH, haccL, haccR⟩ :=
      s20_ordered_contacts_from_branch_covers E FL FR leftCharts rightCharts hOLo hORo hOLsep
        (fun z hz => hz.1.2) (fun z hz => hz.1.2) hP hc hlen ha hb
    exact ⟨x, x.2.1, y, y.2.1, s, hs, t, ht, hst, hsH, htH,
      ((leftCharts x).anchor_mem).1.2, ((rightCharts y).anchor_mem).1.2, haccL, haccR⟩

/-- SV-20.11/SV-20.16 at one depth: the tube, the entry gate and the cut gates, all inside
the prescribed open `H ⊇ T`, with the cut gates confined to the fixed neighbourhoods. -/
theorem s20_exists_depth_gates {d : ℕ} {J : Type*} [Finite J] (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) {T H : Set (Space d)} (hT : IsCompact T) (hH : IsOpen H)
    (hTH : T ⊆ H) (hns : ∀ x ∈ T, E.Nonsingular x)
    (cuts : J → Space d) (left right NL NR : J → Set (Space d)) (θ : J → ℝ)
    (hLc : ∀ j, IsCompact (left j)) (hRc : ∀ j, IsCompact (right j))
    (hLR : ∀ j, left j ∩ right j = {cuts j}) (hLRT : ∀ j, left j ∪ right j = T)
    (hNL : ∀ j, IsOpen (NL j)) (hNR : ∀ j, IsOpen (NR j))
    (hLN : ∀ j, left j ⊆ NL j) (hRN : ∀ j, right j ⊆ NR j) (hθ : ∀ j, 0 < θ j)
    (B η : ℝ) (hη : 0 < η) :
    ∃ (N Buf : Set (Space d)), IsOpen N ∧ T ⊆ N ∧ IsCompact (closure N) ∧ closure N ⊆ H ∧
      Buf ⊆ H ∧
      (∀ (Q : ℝ → Space d) (a e : ℝ), E.IsCurve Q a e → ContinuousOn Q (Icc a e) →
        E.len Q a e ≤ ENNReal.ofReal B → Q a ∉ Buf → Q e ∈ closure N →
        ∃ k ∈ T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ H, ∃ hk : k ∈ H,
          E.internal H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal η) ∧
      ∀ j, Nonempty (S20CutGate E (cuts j) (left j) (right j) (closure N) H (NL j) (NR j) B η
        (θ j)) := by
  classical
  -- global entry charts
  obtain ⟨F, charts, hcovT⟩ := s20_exists_finite_cube_germ_charts E haccess T H hT hH hTH
    hns B η hη
  set global := ⋃ x ∈ F, obox (x : Space d) (charts x).innerRadius with hglobal
  have hgo : IsOpen global :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _
  -- cut pieces
  have hpieces := fun j => s20_exists_cut_gate_pieces E haccess (hLc j) (hRc j) (hLR j) hH
    (fun x hx => hTH (hLRT j ▸ Or.inl hx)) (fun x hx => hTH (hLRT j ▸ Or.inr hx))
    (hNL j) (hNR j) (hLN j) (hRN j) (fun x hx => hns x (hLRT j ▸ hx)) (hθ j) B η hη
  choose Trig Out L R hTrig hL hR hLRd hOut hLsub hRsub hcov htrig hopp using hpieces
  obtain ⟨N, hN, hTN, hNc, hNH, hcuts⟩ := s20_exists_thin_tube_inside_cut_covers T H global
    Trig L R hT hH hgo hTH hcovT hTrig hL hR (fun j x hx => by
      have := hcov j (hLRT j ▸ hx)
      rcases this with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
  refine ⟨N, ⋃ x ∈ F, obox (x : Space d) (charts x).outerRadius, hN, hTN, hNc,
    fun z hz => (hNH hz).1, ?_, ?_, fun j => ⟨⟨Trig j, Out j, L j, R j, hL j, hR j, hLRd j,
      hcuts j, hOut j, hLsub j, hRsub j, htrig j, fun P a b hP hc hlen ha hb =>
        hopp j P a b hP hc hlen ha.2 hb.2⟩⟩⟩
  · intro z hz
    obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
    exact (charts x).outer_closure_subset (subset_closure hx)
  · intro Q a e hQ hc hlen hstart hentry
    obtain ⟨x, hxF, hx⟩ := mem_iUnion₂.mp (hNH hentry).2
    have hstart' : Q a ∉ obox (x : Space d) (charts x).outerRadius := fun h =>
      hstart (mem_iUnion₂.mpr ⟨x, hxF, h⟩)
    obtain ⟨t, ht, hQt, hacc⟩ := s20_selected_contact_before_entry E (charts x) hQ hc hlen
      hstart' hx
    exact ⟨x, x.2, t, ht, hQt, (charts x).anchor_mem, hacc⟩

#print axioms s20_exists_cut_gate_pieces
#print axioms s20_exists_depth_gates

end PositiveQMetric
