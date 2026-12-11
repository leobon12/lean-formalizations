import PositiveQMetric.S20.B2_Spine

/-!
# SV-20.10: the protected tree through the ports

Paper p. 92, text lines 4827–4844 (statement and proof of the subdivided protected tree and
(13.35)).

* `s20_exists_portCaterpillar` (first paragraph): for a nonempty connected open `U` and finitely
  many nonsingular ports in `U`, a caterpillar inside `U` through the ports, with geodesic-dense
  spine and pendants shorter than any prescribed `g > 0`. Inputs from other parts:
  Proposition 12.7's geodesic clause (`S18UnitSpeedGeodesicInput`), intrinsic rational density
  and connectivity (`S16RationalBufferedBoxInput`, `S16LocalRationalDensityInput`), and lower
  semicontinuity of `E`; Theorem B.8 is used in its proved form.
* `s20_10_exists_protected_tree` (the step): together with SV-20.9's conclusion
  (`S20SmallReplacements`), the protected tree as the `S20MarkedTree` consumed by SV-20.20,
  through the ports, with (13.35) at any `δ > 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- The one-point caterpillar. -/
def s20_pointCaterpillar (E : ExtMetric (Space d)) (p : Space d) : S20Caterpillar E PEmpty where
  L := 0
  γ := fun _ => p
  Λ := fun _ => 0
  ℓ := fun j => j.elim
  ψ := fun j => j.elim
  μ := fun j => j.elim
  τ := fun j => j.elim
  hL := le_rfl
  hγc := continuousOn_const
  hγi := fun a ha b hb _ => le_antisymm (ha.2.trans hb.1) (hb.2.trans ha.1)
  hγcurve := ⟨le_rfl, continuousOn_const⟩
  hΛ := fun a b _ _ _ => by
    rw [sub_self, ENNReal.ofReal_zero]
    exact eVariationOn.constant_on (Set.subsingleton_singleton.anti fun z hz => by
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
  hΛm := fun _ _ _ _ _ => le_rfl
  hΛc := continuousOn_const
  hℓ := fun j => j.elim
  hψc := fun j => j.elim
  hψi := fun j => j.elim
  hψcurve := fun j => j.elim
  hμ := fun j => j.elim
  hμ0 := fun j => j.elim
  hμm := fun j => j.elim
  hμc := fun j => j.elim
  hτ := fun j => j.elim
  hψ0 := fun j => j.elim
  hoff := fun j => j.elim
  hdisj := fun j => j.elim

/-- **SV-20.10, first paragraph.** A caterpillar through the ports inside `U`. -/
theorem s20_exists_portCaterpillar (hd : 3 ≤ d) (E : ExtMetric (Space d))
    (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {ports : Finset (Space d)} (hports : ∀ x ∈ ports, x ∈ U ∧ E.Nonsingular x)
    {g : ℝ} (hg : 0 < g) : Nonempty (S20PortCaterpillar E U ports g) := by
  classical
  have hEuc : Continuous E.val := hgeo.1
  rcases Finset.eq_empty_or_nonempty ports with hemp | hne
  · obtain ⟨p, hp⟩ := hUc.nonempty
    refine ⟨⟨PEmpty, inferInstance, inferInstance, s20_pointCaterpillar E p, ?_, ?_,
      fun j => j.elim, ?_, fun h => absurd hemp h.ne_empty⟩⟩
    · rintro x (⟨a, -, rfl⟩ | hx)
      · exact hp
      · obtain ⟨j, -⟩ := mem_iUnion.mp hx
        exact j.elim
    · intro x hx
      rw [hemp] at hx
      exact absurd hx (Finset.notMem_empty x)
    · intro a b ha hab hb
      exact absurd (hab.trans_le hb) (not_lt.mpr ha)
  -- enumerate the ports
  set k := ports.card with hk
  have hkpos : 0 < k := Finset.card_pos.mpr hne
  set e := ports.equivFin
  set q : ℕ → Space d := fun j => if h : j < k then (e.symm ⟨j, h⟩ : Space d) else 0 with hq
  have hqmem : ∀ j, j < k → q j ∈ ports := fun j hj => by
    simp only [q, dif_pos hj]
    exact (e.symm ⟨j, hj⟩).2
  have hqinj : ∀ i j, i < k → j < k → q i = q j → i = j := by
    intro i j hi hj h
    simp only [q, dif_pos hi, dif_pos hj] at h
    have := e.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  have hqsurj : ∀ x ∈ ports, ∃ j, j < k ∧ q j = x := by
    intro x hx
    have hjk : ((e ⟨x, hx⟩ : Fin k) : ℕ) < k := (e ⟨x, hx⟩).2
    refine ⟨(e ⟨x, hx⟩).val, hjk, ?_⟩
    simp only [q, dif_pos hjk, Fin.eta, Equiv.symm_apply_apply]
  -- a common radius: balls in `U`, pairwise far apart
  have hr : ∀ j : Fin k, ∃ r > 0, ball (q j) r ⊆ U := fun j =>
    Metric.isOpen_iff.mp hU _ (hports _ (hqmem j j.2)).1
  choose r hrpos hrU using hr
  obtain ⟨m, hm, hmle⟩ := s20_exists_pos_lower
    (fun i : Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2} => match i with
      | Sum.inl j => r j
      | Sum.inr p => dist (q p.1.1) (q p.1.2))
    (by
      rintro (j | ⟨⟨i, j⟩, hij⟩)
      · exact hrpos j
      · exact dist_pos.mpr fun h => hij (Fin.ext (hqinj _ _ i.2 j.2 h)))
  set ρ := m / 2 with hρdef
  have hρ : 0 < ρ := half_pos hm
  have hρ2 : 2 * ρ = m := by rw [hρdef]; ring
  -- stubs
  have hstub : ∀ j : ℕ, ∃ (J : ℝ → Space d) (η : ℝ), j < k → 0 < η ∧ η < g ∧
      S20UnitGeodesic E J η ∧ J 0 = q j ∧ MapsTo J (Icc 0 η) (ball (q j) ρ) := by
    intro j
    by_cases hj : j < k
    · obtain ⟨J, η, h⟩ := s20_exists_stub hgeo (hports _ (hqmem j hj)).2 hρ hg
      exact ⟨J, η, fun _ => h⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h hj⟩
  choose J η hJ using hstub
  have hJg : ∀ j, j < k → S20UnitGeodesic E (J j) (η j) := fun j hj => (hJ j hj).2.2.1
  have hηpos : ∀ j, j < k → 0 < η j := fun j hj => (hJ j hj).1
  have hJ0 : ∀ j, j < k → J j 0 = q j := fun j hj => (hJ j hj).2.2.2.1
  have hJball : ∀ j, j < k → MapsTo (J j) (Icc 0 (η j)) (ball (q j) ρ) :=
    fun j hj => (hJ j hj).2.2.2.2
  have hJU : ∀ j, j < k → J j '' Icc 0 (η j) ⊆ U := by
    rintro j hj _ ⟨σ, hσ, rfl⟩
    apply hrU ⟨j, hj⟩
    have h1 := hJball j hj hσ
    have h2 := hmle (Sum.inl ⟨j, hj⟩)
    simp only at h2
    exact ball_subset_ball (by linarith) h1
  have hdisj : ∀ i j, i < k → j < k → i ≠ j →
      Disjoint (J i '' Icc 0 (η i)) (J j '' Icc 0 (η j)) := by
    intro i j hi hj hij
    rw [disjoint_left]
    rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', hσe⟩
    have h1 := hJball i hi hσ
    have h2 := hJball j hj hσ'
    rw [mem_ball] at h1 h2
    rw [← hσe] at h1
    have h3 := hmle (Sum.inr ⟨(⟨i, hi⟩, ⟨j, hj⟩), fun h => hij (congrArg Fin.val h)⟩)
    simp only at h3
    have := dist_triangle (q i) (J j σ') (q j)
    rw [dist_comm (q i) (J j σ')] at this
    linarith
  -- the spine
  obtain ⟨S, hSU, hScov, hSmeet⟩ := s20_exists_spine hd E hgeo hElsc hbox hdense hU hUc k hkpos
    J η hJg hηpos hJU hdisj
  -- first contacts
  have hfirst : ∀ j : Fin k, ∃ τ' ∈ Icc 0 (η j), J j τ' ∈ S.carrier ∧
      ∀ σ ∈ Icc 0 (η j), J j σ ∈ S.carrier → τ' ≤ σ := by
    intro j
    set Cj : Set ℝ := Icc 0 (η j) ∩ J j ⁻¹' S.carrier with hCjdef
    have hCjc : IsClosed Cj := (hJg j j.2).2.1.preimage_isClosed_of_isClosed isClosed_Icc
      (S.isCompact hEuc).isClosed
    have hCj : IsCompact Cj := isCompact_Icc.of_isClosed_subset hCjc inter_subset_left
    obtain ⟨z, ⟨σ, hσ, rfl⟩, hzS⟩ := hSmeet j j.2
    have hne' : Cj.Nonempty := ⟨σ, hσ, hzS⟩
    have hmem := hCj.sInf_mem hne'
    exact ⟨sInf Cj, hmem.1, hmem.2, fun σ' hσ' hσ'S => csInf_le hCj.bddBelow ⟨hσ', hσ'S⟩⟩
  choose τ' hτ'mem hτ'S hτ'min using hfirst
  have hattach : ∀ j : Fin k, ∃ τ ∈ Icc (0 : ℝ) 1, S.curve τ = J j (τ' j) := fun j => by
    obtain ⟨τ, hτ, h⟩ := hτ'S j
    exact ⟨τ, hτ, h⟩
  choose τa hτa hτae using hattach
  obtain ⟨Λ, hΛ, hΛm, hΛc, -⟩ := s20_exists_lengthFun E S.isCurve S.finite
  have hmapsψ : ∀ j : Fin k, MapsTo (fun σ => τ' j - σ) (Icc 0 (τ' j)) (Icc 0 (η j)) :=
    fun j σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1, (hτ'mem j).2]⟩
  let C : S20Caterpillar E (Fin k) :=
    { L := 1
      γ := S.curve
      Λ := Λ
      ℓ := fun j => τ' j
      ψ := fun j σ => J j (τ' j - σ)
      μ := fun _ σ => σ
      τ := τa
      hL := zero_le_one
      hγc := hEuc.comp_continuousOn S.isCurve.2
      hγi := S.injective
      hγcurve := S.isCurve
      hΛ := hΛ
      hΛm := hΛm
      hΛc := hΛc
      hℓ := fun j => (hτ'mem j).1
      hψc := fun j => (hJg j j.2).2.1.comp (continuous_const.sub continuous_id).continuousOn
        (hmapsψ j)
      hψi := fun j a ha b hb hab => by
        have := (hJg j j.2).injOn (hmapsψ j ha) (hmapsψ j hb) hab
        linarith
      hψcurve := fun j => ⟨(hτ'mem j).1, (hJg j j.2).2.2.1.2.comp
        (continuous_const.sub continuous_id).continuousOn (hmapsψ j)⟩
      hμ := fun j a b ha hab hb => by
        change curveLength ((E.pt ∘ J j) ∘ fun σ => τ' j - σ) a b = _
        rw [curveLength_comp_of_continuousOn_antitoneOn (E.pt ∘ J j) (φ := fun σ => τ' j - σ) hab
          (continuous_const.sub continuous_id).continuousOn
          (fun u _ v _ huv => show τ' j - v ≤ τ' j - u by linarith)]
        change E.len (J j) (τ' j - b) (τ' j - a) = _
        rw [(hJg j j.2).len (by linarith) (by linarith) (by linarith [(hτ'mem j).2])]
        congr 1
        ring
      hμ0 := fun _ => rfl
      hμm := fun _ => monotoneOn_id
      hμc := fun _ => continuousOn_id
      hτ := hτa
      hψ0 := fun j => by
        simp only [sub_zero]
        exact (hτae j).symm
      hoff := fun j σ hσ a ha heq => by
        have hmem : J j (τ' j - σ) ∈ S.carrier := ⟨a, ha, heq.symm⟩
        have := hτ'min j (τ' j - σ) (hmapsψ j (Ioc_subset_Icc_self hσ)) hmem
        linarith [hσ.1]
      hdisj := fun j j' hjj σ hσ σ' hσ' heq => by
        have hne : (j : ℕ) ≠ j' := fun h => hjj (Fin.ext h)
        exact disjoint_left.mp (hdisj j j' j.2 j'.2 hne)
          ⟨τ' j - σ, hmapsψ j (Ioc_subset_Icc_self hσ), rfl⟩
          ⟨τ' j' - σ', hmapsψ j' (Ioc_subset_Icc_self hσ'), heq.symm⟩ }
  refine ⟨⟨Fin k, inferInstance, inferInstance, C, ?_, ?_, ?_, ?_, fun _ => zero_lt_one⟩⟩
  · rintro x (⟨a, ha, rfl⟩ | hx)
    · exact hSU ⟨a, ha, rfl⟩
    · obtain ⟨j, σ, hσ, rfl⟩ := mem_iUnion.mp hx
      exact hJU j j.2 ⟨τ' j - σ, hmapsψ j hσ, rfl⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hqsurj x hx
    refine Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, τ' ⟨j, hj⟩, ⟨(hτ'mem ⟨j, hj⟩).1, le_rfl⟩, ?_⟩)
    change J j (τ' ⟨j, hj⟩ - τ' ⟨j, hj⟩) = q j
    rw [sub_self]
    exact hJ0 j hj
  · intro j
    exact lt_of_le_of_lt (hτ'mem j).2 (hJ j j.2).2.1
  · exact s20_geodesicDense_of_covered (hEuc.comp_continuousOn S.isCurve.2) S.injective
      S.isCurve S.finite hScov

/-- **SV-20.10.** On a sample where SV-20.9's conclusion holds, for every nonempty connected
open `U`, finite set of nonsingular ports in `U` and `δ > 0`, there is a compact protected tree
`T ⊆ U` through the ports with strict marks: for every region `V ⊇ T` (taking `V = U` gives the
paper's statement) it is an `S20MarkedTree` with tree budget `δ`, so every route containing no
full protected middle has `E^V`-endpoint distance `< δ` (13.35). The output also carries a finite
route budget and every tree-side hypothesis of `s20_exists_fixed_choices`. -/
theorem s20_10_exists_protected_tree (hd : 3 ≤ d) (E D : ExtMetric (Space d)) {c₀ : ℝ}
    (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hrep : S20SmallReplacements E D c₀)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {ports : Finset (Space d)} (hports : ∀ x ∈ ports, x ∈ U ∧ E.Nonsingular x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Set (Space d),
      (∀ x ∈ ports, x ∈ T) ∧ IsCompact T ∧ T ⊆ U ∧
      (∃ LT : ℝ, S16CarrierRoutes E T (ENNReal.ofReal LT)) ∧
      (ports.Nonempty → ∀ x ∈ T, E.Nonsingular x) ∧
      ∀ V : Set (Space d), T ⊆ V → ∃ MT : S20MarkedTree E D V T c₀ δ,
      (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
      (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
      (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
      (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
      (∀ i, MT.Lu i ∪ MT.Ru i = T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = T) := by
  obtain ⟨P⟩ := s20_exists_portCaterpillar hd E hgeo hElsc hbox hdense hU hUc hports
    (show 0 < δ / 3 by positivity)
  exact s20_exists_protected_tree hrep hElsc hU P (by positivity) (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.s20_exists_portCaterpillar
#print axioms PositiveQMetric.s20_10_exists_protected_tree
#print axioms PositiveQMetric.s20_exists_protected_tree
#print axioms PositiveQMetric.S20Caterpillar.exists_marked
#print axioms PositiveQMetric.S20MarkedCaterpillar.exists_markedTree
#print axioms PositiveQMetric.s20_exists_spine
#print axioms PositiveQMetric.s20_geodesic_chain
#print axioms PositiveQMetric.s20_geodesicDense_of_covered
#print axioms PositiveQMetric.s20_geodesic_side_bridge
#print axioms PositiveQMetric.s20_modulus_of_near
