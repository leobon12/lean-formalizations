import AlmostSureLFPP.SkelC1

/-!
# Step J11(a): cutting of the micro-atoms of a curve

`main_a : Skel.StJ11a`. A finite family of cuts is a `Finset (ℝ × ℝ)` of time intervals (`Adm`). While a cube has mass `> η` on the rest, cut from the first to the last visit of the rest to the cube; the new cut
swallows the old ones which it meets (`step`), and the mass which is cut grows by `η`. So after finitely many steps the rest is good (`exists_good`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Atm

variable {d : ℕ}

/-- the times which are cut out by the family `F` -/
def cut (F : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ F, Ioo p.1 p.2

/-- the times of the rest in the cube `Q_r(x)` -/
def rest (P : ℝ → Space d) (a b r : ℝ) (F : Finset (ℝ × ℝ)) (x : Space d) : Set ℝ := (Icc a b ∩ P ⁻¹' cbox x r) \ cut F

/-- an admissible family of cuts -/
structure Adm (P : ℝ → Space d) (a b r η : ℝ) (μ : Measure ℝ) (F : Finset (ℝ × ℝ)) : Prop where
  valid : ∀ p ∈ F, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ ∃ x, P p.1 ∈ cbox x r ∧ P p.2 ∈ cbox x r
  disj : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1
  big : ∀ p ∈ F, ENNReal.ofReal η ≤ μ (Ioo p.1 p.2)

variable {P : ℝ → Space d} {a b r η : ℝ} {μ : Measure ℝ} {F : Finset (ℝ × ℝ)}

theorem isOpen_cut (F : Finset (ℝ × ℝ)) : IsOpen (cut F) := isOpen_biUnion fun _ _ => isOpen_Ioo

theorem mem_cut {τ : ℝ} : τ ∈ cut F ↔ ∃ p ∈ F, τ ∈ Ioo p.1 p.2 := by rw [cut, mem_iUnion₂]; exact exists_congr fun _ => exists_prop

theorem Adm.cut_subset (h : Adm P a b r η μ F) : cut F ⊆ Icc a b := fun τ hτ => by
  obtain ⟨p, hp, h1⟩ := mem_cut.1 hτ
  have h2 := h.valid p hp
  exact ⟨h2.1.trans h1.1.le, h1.2.le.trans h2.2.2.1⟩

theorem Adm.card_le (h : Adm P a b r η μ F) (hμ : μ (Icc a b) ≤ 1) : F.card * η ≤ 1 := by
  have h1 : μ (cut F) = ∑ p ∈ F, μ (Ioo p.1 p.2) := by
    refine measure_biUnion_finset (fun p hp q hq hpq => disjoint_left.2 fun τ h1 h2 => ?_) fun _ _ => measurableSet_Ioo
    rcases h.disj p hp q hq hpq with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h2 : (F.card : ℝ≥0∞) * ENNReal.ofReal η ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact ((Finset.sum_le_sum h.big).trans h1.ge).trans ((measure_mono h.cut_subset).trans hμ)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one] at h2
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h2

theorem isCompact_rest (hP : ContinuousOn P (Icc a b)) (F : Finset (ℝ × ℝ)) (x : Space d) : IsCompact (rest P a b r F x) :=
  (isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox x r)) inter_subset_left).diff (isOpen_cut F)

/-- One step: if the rest has mass `> η` in a cube, there is a new family which cuts out `η` more. -/
theorem step [NullSingletonClass μ] (hP : ContinuousOn P (Icc a b)) (h : Adm P a b r η μ F) {x : Space d} (hx : ENNReal.ofReal η < μ (rest P a b r F x)) :
    ∃ F', Adm P a b r η μ F' ∧ μ (cut F) + ENNReal.ofReal η ≤ μ (cut F') := by
  classical
  set E := rest P a b r F x with hE
  have hc : IsCompact E := isCompact_rest hP F x
  have hne : E.Nonempty := nonempty_of_measure_ne_zero (zero_le.trans_lt hx).ne'
  set s := sInf E
  set t := sSup E
  have hs : s ∈ E := hc.sInf_mem hne
  have ht : t ∈ E := hc.sSup_mem hne
  have hst : E ⊆ Icc s t := fun τ hτ => ⟨csInf_le hc.bddBelow hτ, le_csSup hc.bddAbove hτ⟩
  have hE' : μ (E \ {s, t}) = μ E := measure_sdiff_null ((Set.toFinite {s, t}).measure_zero μ)
  have hsub : E \ {s, t} ⊆ Ioo s t := fun τ hτ => by
    have h1 := hst hτ.1
    have h2 := hτ.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩
  have hbig : ENNReal.ofReal η < μ (Ioo s t) := (hx.trans_eq hE'.symm).trans_le (measure_mono hsub)
  have hlt : s < t := by
    obtain ⟨τ, hτ⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt hbig).ne'
    exact hτ.1.trans hτ.2
  have key : ∀ p ∈ F, ¬(s ≤ p.1 ∧ p.2 ≤ t) → p.2 ≤ s ∨ t ≤ p.1 := fun p hp hn => by
    have h1 : s ∉ Ioo p.1 p.2 := fun hh => hs.2 (mem_cut.2 ⟨p, hp, hh⟩)
    have h2 : t ∉ Ioo p.1 p.2 := fun hh => ht.2 (mem_cut.2 ⟨p, hp, hh⟩)
    simp only [mem_Ioo, not_and, not_lt, not_le] at h1 h2 hn
    rcases lt_or_ge p.1 s with h3 | h3
    · exact .inl (h1 h3)
    · refine .inr (le_of_not_gt fun h4 => ?_)
      linarith [h2 h4, hn h3]
  refine ⟨insert (s, t) (F.filter fun p => ¬(s ≤ p.1 ∧ p.2 ≤ t)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨hs.1.1.1, hlt, ht.1.1.2, x, hs.1.2, ht.1.2⟩
    · exact h.valid p (Finset.mem_filter.1 hp).1
  · intro p hp q hq hpq
    rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd rfl hpq
    · exact (key q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2).symm
    · exact key p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    · exact h.disj p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hbig.le
    · exact h.big p (Finset.mem_filter.1 hp).1
  · have hd : Disjoint (cut F) (E \ {s, t}) := disjoint_left.2 fun τ h1 h2 => h2.1.2 h1
    calc μ (cut F) + ENNReal.ofReal η ≤ μ (cut F) + μ (E \ {s, t}) := by rw [hE']; gcongr
      _ = μ (cut F ∪ E \ {s, t}) := (measure_union' hd (isOpen_cut F).measurableSet).symm
      _ ≤ _ := measure_mono ?_
    rintro τ (h1 | h1)
    · obtain ⟨p, hp, h2⟩ := mem_cut.1 h1
      by_cases h3 : s ≤ p.1 ∧ p.2 ≤ t
      · exact mem_cut.2 ⟨(s, t), Finset.mem_insert_self _ _, h3.1.trans_lt h2.1, h2.2.trans_le h3.2⟩
      · exact mem_cut.2 ⟨p, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, h3⟩), h2⟩
    · exact mem_cut.2 ⟨(s, t), Finset.mem_insert_self _ _, hsub h1⟩

/-- There is an admissible family whose rest has mass `≤ η` in every cube. -/
theorem exists_good [NullSingletonClass μ] (hP : ContinuousOn P (Icc a b)) (hμ : μ (Icc a b) ≤ 1) (hη : 0 < η) :
    ∃ F, Adm P a b r η μ F ∧ ∀ x, μ (rest P a b r F x) ≤ ENNReal.ofReal η := by
  by_contra! hcon
  have h : ∀ n : ℕ, ∃ F, Adm P a b r η μ F ∧ ENNReal.ofReal (n * η) ≤ μ (cut F) := by
    intro n
    induction n with
    | zero => exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
    | succ n ih =>
      obtain ⟨F, hF, hn⟩ := ih
      obtain ⟨x, hx⟩ := hcon F hF
      obtain ⟨F', hF', h1⟩ := step hP hF hx
      refine ⟨F', hF', le_trans ?_ h1⟩
      rw [Nat.cast_succ, add_one_mul, ENNReal.ofReal_add (by positivity) hη.le]
      gcongr
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
  obtain ⟨F, hF, h1⟩ := h n
  have h2 := h1.trans ((measure_mono hF.cut_subset).trans hμ)
  rw [ENNReal.ofReal_le_one] at h2
  exact (((div_lt_iff₀ hη).1 hn).trans_le h2).false

/-- **J11(a).** -/
theorem main_a : Skel.StJ11a := by
  intro d P a b _ hP μ hat hμ r η _ hη
  obtain ⟨F, hF, hr⟩ := exists_good (r := r) hP hμ hη
  let G : Finset (ℝ ×ₗ ℝ) := F.map toLex.toEmbedding
  have hG : G.card = F.card := Finset.card_map _
  let f : Fin F.card ↪o ℝ ×ₗ ℝ := G.orderEmbOfFin hG
  have hf : ∀ i, ofLex (f i) ∈ F := fun i => by
    obtain ⟨p, hp, h1⟩ := Finset.mem_map.1 (G.orderEmbOfFin_mem hG i)
    have h2 : ofLex (f i) = p := congrArg ofLex h1.symm
    rwa [h2]
  have hsurj : ∀ p ∈ F, ∃ i, ofLex (f i) = p := fun p hp => by
    have h1 : toLex p ∈ range f := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_map_of_mem _ hp)
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, congrArg ofLex hi⟩
  refine ⟨F.card, fun i => (ofLex (f i)).1, fun i => (ofLex (f i)).2, hF.card_le hμ, fun i => ?_, fun i j hij => ?_, fun x => ?_⟩
  · have h := hF.valid _ (hf i)
    exact ⟨h.1, h.2.1.le, h.2.2⟩
  · have h1 : f i < f j := f.strictMono hij
    have h2 : (ofLex (f i)).1 ≤ (ofLex (f j)).1 := by
      rcases Prod.Lex.lt_iff.1 h1 with h | h
      · exact h.le
      · exact h.1.le
    rcases hF.disj _ (hf i) _ (hf j) (fun h => h1.ne (ofLex.injective h)) with h | h
    · exact h
    · exact absurd ((hF.valid _ (hf j)).2.1.trans_le (h.trans h2)) (lt_irrefl _)
  · refine le_trans (measure_mono fun τ hτ => ?_) (hr x)
    refine ⟨⟨hτ.1, hτ.2.2⟩, fun h => ?_⟩
    obtain ⟨p, hp, h1⟩ := mem_cut.1 h
    obtain ⟨i, rfl⟩ := hsurj p hp
    exact hτ.2.1 i h1

end AlmostSureLFPP.Atm
