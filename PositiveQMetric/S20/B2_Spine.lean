import PositiveQMetric.S20.B2_Bridge
import PositiveQMetric.S20.B2_Tree

/-!
# The spine through the port stubs and the port caterpillar (SV-20.10, first paragraph)

Paper p. 92, text lines 4829–4834 ("Connect the finite ports inside `U` ... Add ports one at a
time ... Stop a new port path at its first contact with the current tree. It adds one branch
and no cycle").

Each port `q_j` receives a short canonical geodesic stub `M_j = J_j([0, η_j])` inside a small
ball; the balls are disjoint. A simple spine arc meeting every stub is built by induction: the
current spine is a simple arc `A` ending at `J_l(x)` followed by the final segment
`J_l([x, η_l])` of the last stub (`x < η_l/2`). If the next stub is not yet met, Theorem B.8
gives a geodesic bridge from its near half `J_m([0, η_m/2])` to the far window
`J_l([3η_l/4, η_l])`, avoiding `A`, `J_l([0, 3η_l/4])` and `J_m([η_m/2, η_m])`; the new spine
is `A`, then `J_l([x, s₀])`, then the reversed bridge, then `J_m([x', η_m])`. Only parts of the
last stub are ever cut, so every earlier contact survives. Finally each port is joined to the
spine by its stub up to the first contact (a short pendant), giving `S20PortCaterpillar`.

SIMPLER than the paper's general tree: the tree is a caterpillar with short pendants, so marks
are needed only on the spine, and (13.35) follows from the spine gap bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem S20UnitGeodesic.nonsingular {E : ExtMetric (Space d)} {J : ℝ → Space d} {ℓ : ℝ}
    (h : S20UnitGeodesic E J ℓ) (hℓ : 0 < ℓ) {s : ℝ} (hs : s ∈ Icc 0 ℓ) :
    E.Nonsingular (J s) := by
  by_cases hs0 : s = 0
  · refine ⟨J ℓ, ?_, ?_⟩
    · intro heq
      have := h.injOn ⟨hℓ.le, le_rfl⟩ hs heq
      linarith
    · change E (J s, J ℓ) < ∞
      rw [h.2.2.2 s hs ℓ ⟨hℓ.le, le_rfl⟩]
      exact ENNReal.ofReal_lt_top
  · refine ⟨J 0, ?_, ?_⟩
    · intro heq
      exact hs0 (h.injOn hs ⟨le_rfl, hℓ.le⟩ heq.symm)
    · change E (J s, J 0) < ∞
      rw [h.2.2.2 s hs 0 ⟨le_rfl, hℓ.le⟩]
      exact ENNReal.ofReal_lt_top

/-- **The spine.** A simple arc in `Ω`, covered by finitely many geodesics, meeting every
stub. -/
theorem s20_exists_spine (hd : 3 ≤ d) (E : ExtMetric (Space d))
    (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (k : ℕ) (hk : 0 < k) (J : ℕ → ℝ → Space d) (η : ℕ → ℝ)
    (hJ : ∀ j, j < k → S20UnitGeodesic E (J j) (η j)) (hη : ∀ j, j < k → 0 < η j)
    (hJΩ : ∀ j, j < k → J j '' Icc 0 (η j) ⊆ Ω)
    (hdisj : ∀ i j, i < k → j < k → i ≠ j →
      Disjoint (J i '' Icc 0 (η i)) (J j '' Icc 0 (η j))) :
    ∃ S : S16JoiningArc E, S.carrier ⊆ Ω ∧ S20GeoCovered E S.carrier ∧
      ∀ j, j < k → ∃ z ∈ J j '' Icc 0 (η j), z ∈ S.carrier := by
  classical
  have hEuc : Continuous E.val := hgeo.1
  set Mst : ℕ → Set (Space d) := fun j => J j '' Icc 0 (η j) with hMst
  -- the induction state
  let State : ℕ → Prop := fun m => ∃ (A : S16JoiningArc E) (l : ℕ) (x : ℝ), l < m ∧ 0 ≤ x ∧
    x < η l / 2 ∧ A.curve 1 = J l x ∧ (∀ σ ∈ Icc x (η l), J l σ ∈ A.carrier → σ = x) ∧
    A.carrier ⊆ Ω ∧ S20GeoCovered E A.carrier ∧
    ∀ j, j < m → ∃ z ∈ Mst j, z ∈ A.carrier ∪ J l '' Icc x (η l)
  have hbase : State 1 := by
    have h0 := hJ 0 hk
    have hη0 := hη 0 hk
    obtain ⟨A, hA0, hA1, hAc⟩ := s20_arc_of_unitGeodesic h0 le_rfl (by linarith : (0 : ℝ) < η 0 / 4)
      (by linarith)
    refine ⟨A, 0, η 0 / 4, Nat.one_pos, by linarith, by linarith, hA1, ?_, ?_, ?_, ?_⟩
    · intro σ hσ hσA
      rw [hAc] at hσA
      obtain ⟨σ', hσ', heq⟩ := hσA
      have := h0.injOn ⟨hσ'.1, hσ'.2.trans (by linarith)⟩ ⟨by linarith [hσ.1], hσ.2⟩ heq
      linarith [hσ.1, hσ'.2]
    · rw [hAc]
      exact (image_mono (Icc_subset_Icc le_rfl (by linarith))).trans (hJΩ 0 hk)
    · rw [hAc]
      exact S20GeoCovered.of_unitGeodesic h0 le_rfl (by linarith)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨J 0 0, ⟨0, ⟨le_rfl, hη0.le⟩, rfl⟩, Or.inl ?_⟩
      rw [hAc]
      exact ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩
  have hstep : ∀ m, 1 ≤ m → m < k → State m → State (m + 1) := by
    intro m hm1 hmk ⟨A, l, x, hl, hx0, hx, hA1, hAJ, hAΩ, hAcov, hmeet⟩
    have hlk : l < k := hl.trans hmk
    have hJl := hJ l hlk
    have hJm := hJ m hmk
    have hηl := hη l hlk
    have hηm := hη m hmk
    have hlm : l ≠ m := by omega
    have hdlm := hdisj l m hlk hmk hlm
    by_cases hnew : ∃ z ∈ Mst m, z ∈ A.carrier ∪ J l '' Icc x (η l)
    · refine ⟨A, l, x, by omega, hx0, hx, hA1, hAJ, hAΩ, hAcov, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j m with hjm | hjm
      · exact hmeet j hjm
      · have : j = m := by omega
        subst this
        exact hnew
    push Not at hnew
    -- the bridge data
    set C : Set (Space d) := J l '' Icc (3 * η l / 4) (η l) with hC
    set Mt : Set (Space d) := J m '' Icc 0 (η m / 2) with hMt
    set Z : Fin 3 → Set (Space d) :=
      ![A.carrier, J l '' Icc 0 (3 * η l / 4), J m '' Icc (η m / 2) (η m)] with hZ
    set F : Set (Space d) := A.carrier ∪ J l '' Icc 0 (3 * η l / 4) ∪
      J m '' Icc (η m / 2) (η m) with hF
    have hcpt : ∀ j, j < k → ∀ a b, 0 ≤ a → b ≤ η j → IsCompact (J j '' Icc a b) :=
      fun j hj a b ha hb => isCompact_Icc.image_of_continuousOn ((hJ j hj).2.1.mono
        (Icc_subset_Icc ha hb))
    have hemb : ∀ j, j < k → ∀ a b, 0 ≤ a → b ≤ η j →
        Appendix.IsEmbeddedIntervalSubset (J j '' Icc a b) :=
      fun j hj a b ha hb => s20_isEmbeddedIntervalSubset_image isCompact_Icc
        ((hJ j hj).2.1.mono (Icc_subset_Icc ha hb)) ((hJ j hj).injOn.mono (Icc_subset_Icc ha hb))
    have hZe : ∀ i, Appendix.IsEmbeddedIntervalSubset (Z i) := by
      intro i
      fin_cases i
      · simpa [Z, S16JoiningArc.carrier] using A.intervalObstacle hEuc le_rfl le_rfl
      · exact hemb l hlk 0 _ le_rfl (by linarith)
      · exact hemb m hmk _ _ (by linarith) le_rfl
    have hFc : IsClosed F := (((A.isCompact hEuc).union (hcpt l hlk 0 _ le_rfl (by linarith))).union
      (hcpt m hmk _ _ (by linarith) le_rfl)).isClosed
    have hFZ : F ∩ Ω ⊆ ⋃ i, Z i := by
      rintro z ⟨(hz | hz) | hz, -⟩
      · exact mem_iUnion.mpr ⟨0, hz⟩
      · exact mem_iUnion.mpr ⟨1, hz⟩
      · exact mem_iUnion.mpr ⟨2, hz⟩
    have hMtc : IsClosed Mt := (hcpt m hmk 0 _ le_rfl (by linarith)).isClosed
    have hCc : IsClosed C := (hcpt l hlk _ _ (by linarith) le_rfl).isClosed
    have hsubM : ∀ a b, 0 ≤ a → b ≤ η m → J m '' Icc a b ⊆ Mst m :=
      fun a b ha hb => image_mono (Icc_subset_Icc ha hb)
    have hsubL : ∀ a b, 0 ≤ a → b ≤ η l → J l '' Icc a b ⊆ Mst l :=
      fun a b ha hb => image_mono (Icc_subset_Icc ha hb)
    have hMtC : Disjoint Mt C :=
      (hdlm.symm.mono (hsubM 0 _ le_rfl (by linarith)) (hsubL _ _ (by linarith) le_rfl))
    -- anchors
    have hx0C : J l (η l) ∈ C := ⟨η l, ⟨by linarith, le_rfl⟩, rfl⟩
    have hx0F : J l (η l) ∉ F := by
      rintro ((h | ⟨σ, hσ, hσe⟩) | ⟨σ, hσ, hσe⟩)
      · have := hAJ (η l) ⟨by linarith, le_rfl⟩ h
        linarith
      · have := hJl.injOn ⟨hσ.1, hσ.2.trans (by linarith)⟩ ⟨hηl.le, le_rfl⟩ hσe
        linarith [hσ.2]
      · exact disjoint_left.mp hdlm ⟨η l, ⟨hηl.le, le_rfl⟩, rfl⟩
          ⟨σ, ⟨by linarith [hσ.1], hσ.2⟩, hσe⟩
    have hy0M : J m 0 ∈ Mt := ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩
    have hy0F : J m 0 ∉ F := by
      rintro ((h | ⟨σ, hσ, hσe⟩) | ⟨σ, hσ, hσe⟩)
      · exact hnew _ ⟨0, ⟨le_rfl, hηm.le⟩, rfl⟩ (Or.inl h)
      · exact disjoint_left.mp hdlm ⟨σ, ⟨hσ.1, hσ.2.trans (by linarith)⟩, hσe⟩
          ⟨0, ⟨le_rfl, hηm.le⟩, rfl⟩
      · have := hJm.injOn ⟨by linarith [hσ.1], hσ.2⟩ ⟨le_rfl, hηm.le⟩ hσe
        linarith [hσ.1]
    have hx0Ω : J l (η l) ∈ Ω := hJΩ l hlk ⟨η l, ⟨hηl.le, le_rfl⟩, rfl⟩
    have hy0Ω : J m 0 ∈ Ω := hJΩ m hmk ⟨0, ⟨le_rfl, hηm.le⟩, rfl⟩
    obtain ⟨e, he0, he1, heΩF, hemiss, hecov⟩ := s20_geodesic_side_bridge hd E hgeo hElsc hbox
      hdense hΩ hΩc Z hZe hFc hFZ hMtc hCc hMtC hx0Ω hx0F hy0Ω hy0F hx0C hy0M
      (hJl.nonsingular hηl ⟨hηl.le, le_rfl⟩) (hJm.nonsingular hηm ⟨le_rfl, hηm.le⟩)
    have he0F : e.curve 0 ∉ F := (heΩF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).2
    have he1F : e.curve 1 ∉ F := (heΩF ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩).2
    obtain ⟨x', hx'mem, hx'e⟩ := he0
    obtain ⟨s₀, hs₀mem, hs₀e⟩ := he1
    have hx'lt : x' < η m / 2 := by
      rcases lt_or_eq_of_le hx'mem.2 with h | h
      · exact h
      · exact absurd (Or.inr ⟨x', ⟨h.ge, by linarith⟩, hx'e⟩) he0F
    have hs₀gt : 3 * η l / 4 < s₀ := by
      rcases lt_or_eq_of_le hs₀mem.1 with h | h
      · exact h
      · exact absurd (Or.inl (Or.inr ⟨s₀, ⟨by linarith, h.ge⟩, hs₀e⟩)) he1F
    -- the carrier of the bridge misses the forbidden set
    have heF : ∀ z ∈ e.carrier, z ∉ F := fun z hz => (heΩF hz).2
    -- the cut segment of the last stub
    obtain ⟨Aseg, hAs0, hAs1, hAsc⟩ := s20_arc_of_unitGeodesic hJl hx0 (show x < s₀ by linarith)
      hs₀mem.2
    obtain ⟨A1, hA10, hA11, hA1c⟩ := s20_arc_join A Aseg (by rw [hA1, hAs0]) (by
      intro z hz hz'
      rw [hAsc] at hz'
      obtain ⟨σ, hσ, rfl⟩ := hz'
      rw [hAJ σ ⟨hσ.1, hσ.2.trans hs₀mem.2⟩ hz, hA1])
    obtain ⟨er, her0, her1, herc⟩ := s20_arc_reverse e
    obtain ⟨A', hA'0, hA'1, hA'c⟩ := s20_arc_join A1 er (by rw [hA11, hAs1, her0, hs₀e]) (by
      intro z hz hz'
      rw [herc] at hz'
      rw [hA11, hAs1]
      rw [hA1c, hAsc] at hz
      rcases hz with hzA | ⟨σ, hσ, rfl⟩
      · exact absurd (Or.inl (Or.inl hzA)) (heF _ hz')
      · by_cases hσ3 : σ ≤ 3 * η l / 4
        · exact absurd (Or.inl (Or.inr ⟨σ, ⟨hx0.trans hσ.1, hσ3⟩, rfl⟩)) (heF _ hz')
        · obtain ⟨t, ht, hte⟩ := hz'
          have hzC : J l σ ∈ C := ⟨σ, ⟨(not_le.mp hσ3).le, hσ.2.trans hs₀mem.2⟩, rfl⟩
          rcases eq_or_lt_of_le ht.1 with h0 | h0
          · subst h0
            rw [← hx'e] at hte
            exact absurd hzC (disjoint_left.mp hMtC ⟨x', hx'mem, hte⟩)
          rcases eq_or_lt_of_le ht.2 with h1 | h1
          · subst h1
            rw [← hte]
            exact hs₀e.symm
          · exact absurd (hte ▸ hzC) (hemiss t ⟨h0, h1⟩).2)
    refine ⟨A', m, x', Nat.lt_succ_self m, hx'mem.1, hx'lt, by rw [hA'1, her1, hx'e], ?_, ?_, ?_, ?_⟩
    · -- the new spine meets the new stub only at its junction
      intro σ hσ hσA
      rw [hA'c, hA1c, hAsc, herc] at hσA
      rcases hσA with (hA' | ⟨σ', hσ', hσe⟩) | ⟨t, ht, hte⟩
      · exact absurd (Or.inl hA') (hnew _ ⟨σ, ⟨by linarith [hσ.1, hx'mem.1], hσ.2⟩, rfl⟩)
      · exact (disjoint_left.mp hdlm ⟨σ', ⟨hx0.trans hσ'.1, hσ'.2.trans hs₀mem.2⟩, rfl⟩
          ⟨σ, ⟨by linarith [hσ.1, hx'mem.1], hσ.2⟩, hσe.symm⟩).elim
      · rcases eq_or_lt_of_le ht.1 with h0 | h0
        · subst h0
          rw [← hx'e] at hte
          exact (hJm.injOn ⟨hx'mem.1, by linarith [hx'mem.2]⟩
            ⟨by linarith [hσ.1, hx'mem.1], hσ.2⟩ hte).symm
        rcases eq_or_lt_of_le ht.2 with h1 | h1
        · subst h1
          rw [← hs₀e] at hte
          exact (disjoint_left.mp hdlm ⟨s₀, ⟨by linarith, hs₀mem.2⟩, rfl⟩
            ⟨σ, ⟨by linarith [hσ.1, hx'mem.1], hσ.2⟩, hte.symm⟩).elim
        · by_cases hσ2 : σ ≤ η m / 2
          · exact absurd ⟨σ, ⟨by linarith [hσ.1, hx'mem.1], hσ2⟩, hte.symm⟩
              (hemiss t ⟨h0, h1⟩).1
          · exact absurd (Or.inr ⟨σ, ⟨(not_le.mp hσ2).le, hσ.2⟩, rfl⟩)
              (heF _ ⟨t, ht, hte⟩)
    · rw [hA'c, hA1c, hAsc, herc]
      refine union_subset (union_subset hAΩ ?_) fun z hz => (heΩF hz).1
      exact (hsubL _ _ hx0 hs₀mem.2).trans (hJΩ l hlk)
    · rw [hA'c, hA1c, hAsc, herc]
      exact (hAcov.union (S20GeoCovered.of_unitGeodesic hJl hx0 hs₀mem.2)).union hecov
    · intro j hj
      rcases Nat.lt_or_ge j m with hjm | hjm
      · obtain ⟨z, hzj, hz⟩ := hmeet j hjm
        rcases hz with hzA | hzL
        · refine ⟨z, hzj, Or.inl ?_⟩
          rw [hA'c, hA1c]
          exact Or.inl (Or.inl hzA)
        · have hjl : j = l := by
            by_contra hne
            exact disjoint_left.mp (hdisj j l (hjm.trans hmk) hlk hne) hzj
              (hsubL _ _ hx0 le_rfl hzL)
          subst hjl
          refine ⟨J j x, ⟨x, ⟨hx0, by linarith⟩, rfl⟩, Or.inl ?_⟩
          rw [hA'c, hA1c, ← hA1]
          exact Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      · have : j = m := by omega
        subst this
        refine ⟨J j x', ⟨x', ⟨hx'mem.1, by linarith⟩, rfl⟩, Or.inl ?_⟩
        rw [hA'c, herc, hx'e]
        exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hall : ∀ m, 1 ≤ m → m ≤ k → State m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact hbase
    | succ m hm ih => intro hmk; exact hstep m hm hmk (ih (Nat.le_of_succ_le hmk))
  obtain ⟨A, l, x, hl, hx0, hx, hA1, hAJ, hAΩ, hAcov, hmeet⟩ := hall k hk le_rfl
  have hJl := hJ l hl
  have hηl := hη l hl
  obtain ⟨Aseg, hAs0, hAs1, hAsc⟩ := s20_arc_of_unitGeodesic hJl hx0 (show x < η l by linarith)
    le_rfl
  obtain ⟨S, hS0, hS1, hSc⟩ := s20_arc_join A Aseg (by rw [hA1, hAs0]) (by
    intro z hz hz'
    rw [hAsc] at hz'
    obtain ⟨σ, hσ, rfl⟩ := hz'
    rw [hAJ σ hσ hz, hA1])
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hSc, hAsc]
    exact union_subset hAΩ ((image_mono (Icc_subset_Icc hx0 le_rfl)).trans (hJΩ l hl))
  · rw [hSc, hAsc]
    exact hAcov.union (S20GeoCovered.of_unitGeodesic hJl hx0 le_rfl)
  · intro j hj
    obtain ⟨z, hzj, hz⟩ := hmeet j hj
    refine ⟨z, hzj, ?_⟩
    rw [hSc, hAsc]
    exact hz

end PositiveQMetric
