import PositiveQMetric.S20.S20CoreDefs
import LQGMetric.Meas.UM
import HigherDimLQGMetric.Field.StandardBorel

/-!
# S20-CoreSplit, piece 5: measurability of the supremum

Paper: Lemma 13.39's proof, text 4770–4775. The statement `S20cSupMeasurableInput` is open;
its locality half is proved here (`s20c_costLE_fiberConst`), so it reduces to the
null-measurability of the sublevel events, `S20cSupNullMeasInput`
(`s20cSupMeasurableInput_of_nullMeas`), which in turn follows from the Borel joint relation
`S20cSupBorelInput` (`s20cSupNullMeasInput_of_borel`, Lusin's theorem). See
`S20CoreAssembly.lean` and `planning/reports/S20-CoreSplit.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}

/-- **Piece 5 of Lemma 13.39's core: measurability of the supremum** (text 4770–4775). For a
valid frame and mark slots that are local and Borel at `ann 0 a b`, every sublevel event of the
cost supremum, `{g | S20cCostLE Fr Mk g K}` (every obstacle of the window fibre misses a filled
mark and has an admissible certificate, of certified cost `≤ K`), is completed-local at
`ann 0 a b`. Paper: each connector cost is the infimum of actual intrinsic distances over countably
many pairs of disjoint rational tubes satisfying the strict avoidance tests; the marks are taken
through Borel versions; "the existence of an obstacle whose cost exceeds a threshold is then an
analytic projection; completed measurability suffices". **Status: open**, reduced to its
measurability residual `S20cSupNullMeasInput` by `s20cSupMeasurableInput_of_nullMeas`. -/
def S20cSupMeasurableInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp → ∀ (c₀ a b : ℝ) (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω), S20cFrameValid Fr → S20cFrameLocal Fr a b →
    S20cMarksLocal Mk a b → ∀ K : ℝ, S20cCL p a b {g | S20cCostLE Fr Mk g K}

/-! ### The locality half of piece 5

The sublevel events are functions of the field modulo constants near the annulus: the window
fibre and the mark slots are local by hypothesis, and the certified cost only reads actual
internal distances in tubes inside the routing region and lengths of marks inside it, which are
determined by the internal metric on a neighbourhood of the routing region (PreStrong locality,
`e24_internal_eq_of_sameInternal`, `e24_curveLength_eq`). So piece 5 reduces to the
null-measurability of the sublevel events (`S20cSupNullMeasInput`). -/

/-- Internal distances in `T ⊆ V` agree for two metrics with the same internal metric on `V`. -/
theorem s20c_internal_eq {d : ℕ} {A A' : ExtMetric (Space d)} {V T : Set (Space d)}
    (hTV : T ⊆ V) (h : E24SameInternal A A' V) (x y x' y' : T)
    (hx : (x : Space d) = x') (hy : (y : Space d) = y') :
    A'.internal T (x', y') = A.internal T (x, y) := by
  unfold ExtMetric.internal
  rw [← hx, ← hy]
  exact e24_internal_eq_of_sameInternal hTV h x y

/-- **Transfer of an admissible certificate and its cost** between two samples whose internal
metrics agree on a set containing the routing region and whose mark slots agree. -/
theorem s20c_adm_transfer {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g g' : Distribution p.d} {V : Set (Space p.d)}
    (hΩV : Fr.Ω ⊆ V) (hE : E24SameInternal (Ecan g).toExtMetric (Ecan g').toExtMetric V)
    (hok : ∀ j, Mk.ok g j → Mk.ok g' j) (hm : ∀ j, Mk.m g j = Mk.m g' j)
    (hu : ∀ j, Mk.u g j = Mk.u g' j) (hv : ∀ j, Mk.v g j = Mk.v g' j)
    {o : Fr.Ob} (j : {j // Mk.ok g j}) (T₁ T₂ : Set (Space p.d))
    (h : (S20cFam Fr Mk g).Adm (Mk.cat Fr g) (j, T₁, T₂) o) :
    (S20cFam Fr Mk g').Adm (Mk.cat Fr g') (⟨j.1, hok j.1 j.2⟩, T₁, T₂) o ∧
      (S20cFam Fr Mk g').cost (Mk.cat Fr g') (⟨j.1, hok j.1 j.2⟩, T₁, T₂) o =
        (S20cFam Fr Mk g).cost (Mk.cat Fr g) (j, T₁, T₂) o := by
  obtain ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hd₁, hd₂, hc₁, hc₂, hcm, h₁, h₂, h₃, h₄, hf₁, hf₂⟩ := h
  have em : ((Mk.cat Fr g').m ⟨j.1, hok j.1 j.2⟩).curve = ((Mk.cat Fr g).m j).curve :=
    (hm j.1).symm
  have eu : (Mk.cat Fr g').u ⟨j.1, hok j.1 j.2⟩ = (Mk.cat Fr g).u j := (hu j.1).symm
  have ev : (Mk.cat Fr g').v ⟨j.1, hok j.1 j.2⟩ = (Mk.cat Fr g).v j := (hv j.1).symm
  have h₃' : ((Mk.cat Fr g').m ⟨j.1, hok j.1 j.2⟩).curve 0 ∈ T₁ := by rw [em]; exact h₃
  have h₄' : ((Mk.cat Fr g').m ⟨j.1, hok j.1 j.2⟩).curve 1 ∈ T₂ := by rw [em]; exact h₄
  have i₁ := s20c_internal_eq (hT₁Ω.trans hΩV) hE ⟨Fr.am o, h₁⟩ ⟨_, h₃⟩ ⟨Fr.am o, h₁⟩ ⟨_, h₃'⟩
    rfl (congrFun em 0).symm
  have i₂ := s20c_internal_eq (hT₂Ω.trans hΩV) hE ⟨_, h₄⟩ ⟨Fr.ap o, h₂⟩ ⟨_, h₄'⟩ ⟨Fr.ap o, h₂⟩
    (congrFun em 1).symm rfl
  -- the mark length
  have hjg := Mk.valid g j.1 j.2
  have hjg' := Mk.valid g' j.1 (hok j.1 j.2)
  have hsub : MapsTo (Mk.m g j.1) (Icc 0 1) V := fun t ht =>
    hΩV (hjg.2.2.2.2.2.2.1 ⟨t, ht, rfl⟩)
  have hc' : ContinuousOn ((Ecan g').toExtMetric.pt ∘ Mk.m g j.1) (Icc 0 1) := by
    rw [hm j.1]; exact hjg'.1.2
  have hlen : (Ecan g').toExtMetric.len ((Mk.cat Fr g').m ⟨j.1, hok j.1 j.2⟩).curve 0 1 =
      (Ecan g).toExtMetric.len ((Mk.cat Fr g).m j).curve 0 1 := by
    rw [em]
    exact e24_curveLength_eq hE hjg.1.2 hc' hsub
  refine ⟨⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, ?_, ?_, hc₁, hc₂, ?_, h₁, h₂, h₃', h₄', ?_, ?_⟩, ?_⟩
  · show Disjoint T₁ (Mk.m g' j.1 '' Icc (Mk.u g' j.1) 1)
    rw [← hm j.1, ← hu j.1]; exact hd₁
  · show Disjoint T₂ (Mk.m g' j.1 '' Icc 0 (Mk.v g' j.1))
    rw [← hm j.1, ← hv j.1]; exact hd₂
  · show ∃ δ > 0, ∀ x ∈ Mk.m g' j.1 '' Icc 0 1, ∀ y ∈ Fr.Tr o, δ ≤ dist x y
    rw [← hm j.1]; exact hcm
  · exact i₁.trans_lt hf₁
  · exact i₂.trans_lt hf₂
  · have e1 := S20ObstacleFamily.cost_eq (S20cFam Fr Mk g') (Mk.cat Fr g')
      (⟨j.1, hok j.1 j.2⟩, T₁, T₂) o h₁ h₂ h₃' h₄'
    have e2 := S20ObstacleFamily.cost_eq (S20cFam Fr Mk g) (Mk.cat Fr g) (j, T₁, T₂) o h₁ h₂ h₃ h₄
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ENNReal.toReal i₁)
      (congrArg ENNReal.toReal hlen)) (congrArg ENNReal.toReal i₂)

/-- The certified costs of two such samples agree. -/
theorem s20c_certCost_eq {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g g' : Distribution p.d} {V : Set (Space p.d)}
    (hΩV : Fr.Ω ⊆ V) (hE : E24SameInternal (Ecan g).toExtMetric (Ecan g').toExtMetric V)
    (hok : ∀ j, Mk.ok g j ↔ Mk.ok g' j) (hm : ∀ j, Mk.m g j = Mk.m g' j)
    (hu : ∀ j, Mk.u g j = Mk.u g' j) (hv : ∀ j, Mk.v g j = Mk.v g' j) (o : Fr.Ob) :
    S20cCertCost Fr Mk g' o = S20cCertCost Fr Mk g o := by
  unfold S20cCertCost S20ObstacleFamily.certifiedCost s20CertifiedCost
  rw [← sInf_range, ← sInf_range]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨⟨j, T₁, T₂⟩, hc⟩, rfl⟩
    obtain ⟨hA, hC⟩ := s20c_adm_transfer Fr Mk hΩV hE.symm (fun j => (hok j).2)
      (fun j => (hm j).symm) (fun j => (hu j).symm) (fun j => (hv j).symm) j T₁ T₂ hc
    exact ⟨⟨_, hA⟩, hC⟩
  · rintro ⟨⟨⟨j, T₁, T₂⟩, hc⟩, rfl⟩
    obtain ⟨hA, hC⟩ := s20c_adm_transfer Fr Mk hΩV hE (fun j => (hok j).1) hm hu hv j T₁ T₂ hc
    exact ⟨⟨_, hA⟩, hC⟩

/-- **One direction of the fibre constancy of the sublevel events.** -/
theorem s20c_costLE_transfer {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g g' : Distribution p.d} {V : Set (Space p.d)}
    (hΩV : Fr.Ω ⊆ V) (hE : E24SameInternal (Ecan g).toExtMetric (Ecan g').toExtMetric V)
    (hFib : Fr.Fib g = Fr.Fib g')
    (hMk : ∀ j, (Mk.ok g j ↔ Mk.ok g' j) ∧ Mk.m g j = Mk.m g' j ∧ Mk.u g j = Mk.u g' j ∧
      Mk.v g j = Mk.v g' j)
    {K : ℝ} (h : S20cCostLE Fr Mk g K) : S20cCostLE Fr Mk g' K := by
  intro o ho
  have ho' : o ∈ Fr.Fib g := hFib ▸ ho
  obtain ⟨⟨-, j, hj, δ, hδ, hcl⟩, ⟨⟨j', T₁, T₂⟩, hadm⟩, hK⟩ := h o ho'
  refine ⟨⟨ho, j, (hMk j).1.1 hj, δ, hδ, ?_⟩,
    ⟨_, (s20c_adm_transfer Fr Mk hΩV hE (fun j => (hMk j).1.1) (fun j => (hMk j).2.1)
      (fun j => (hMk j).2.2.1) (fun j => (hMk j).2.2.2) j' T₁ T₂ hadm).1⟩, ?_⟩
  · rw [← (hMk j).2.1]; exact hcl
  · rw [s20c_certCost_eq Fr Mk hΩV hE (fun j => (hMk j).1) (fun j => (hMk j).2.1)
      (fun j => (hMk j).2.2.1) (fun j => (hMk j).2.2.2) o]
    exact hK

/-- **Fibre constancy of the sublevel events** (the locality half of piece 5): for a strong
`Ecan`, a frame and mark slots local at `ann 0 a b`, outside a null set the events
`{S20cCostLE · K}` are functions of the field modulo constants on an open `V ⊆ ann 0 a b`. -/
theorem s20c_costLE_fiberConst {Ecan Dcomp : Rule p} (hE : Strong p Ecan) {c₀ a b : ℝ}
    (Fr : S20cFrame p Ecan) (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω)
    (hFr : S20cFrameLocal Fr a b) (hMk : S20cMarksLocal Mk a b) :
    ∃ (V : TopologicalSpace.Opens (Space p.d)) (Good : Distribution p.d → Prop),
      (V : Set (Space p.d)) ⊆ ann 0 a b ∧ (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
      ∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
        ∀ K, (S20cCostLE Fr Mk h K ↔ S20cCostLE Fr Mk h' K) := by
  obtain ⟨⟨VF, GF, hVF, hΩVF, hGF, hfibF⟩, -⟩ := hFr
  obtain ⟨⟨VM, GM, hVM, hGM, hfibM⟩, -⟩ := hMk
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FE, -, hFE⟩ := hE.2.1.locality (i11Law p) id hid.1.isLGFPlusCont VF
  let Good : Distribution p.d → Prop := fun h => GF h ∧ GM h ∧ sphereAvg h 1 0 = 0 ∧
    (∀ z : VF × VF, internal (Ecan h) VF z.1 z.2 = FE (restrictTo VF h) z)
  refine ⟨VF ⊔ VM, Good, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    exacts [hVF hx, hVM hx]
  · filter_upwards [hGF, hGM, hid.2, hFE] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · intro h h' hg hg' hrec K
    have hF : e24Recentered VF 0 1 h = e24Recentered VF 0 1 h' :=
      restrictTo_eq_of_le le_sup_left hrec
    have hM : e24Recentered VM 0 1 h = e24Recentered VM 0 1 h' :=
      restrictTo_eq_of_le le_sup_right hrec
    have hres : restrictTo VF h = restrictTo VF h' := by
      have h0 := hF
      simp only [e24Recentered, hg.2.2.1, hg'.2.2.1, neg_zero, addConst_zero] at h0
      exact h0
    have sE := s20l_sameInternal p Ecan VF FE hg.2.2.2 hg'.2.2.2 hres
    have hfib := hfibF h h' hg.1 hg'.1 hF
    have hmk := hfibM h h' hg.2.1 hg'.2.1 hM
    exact ⟨s20c_costLE_transfer Fr Mk hΩVF sE hfib
        (fun j => ⟨(hmk j).1, (hmk j).2.1, (hmk j).2.2.1, (hmk j).2.2.2.1⟩),
      s20c_costLE_transfer Fr Mk hΩVF sE.symm hfib.symm
        (fun j => ⟨(hmk j).1.symm, (hmk j).2.1.symm, (hmk j).2.2.1.symm,
          (hmk j).2.2.2.1.symm⟩)⟩

/-- **The residual of piece 5: null-measurability of the sublevel events** (text 4770–4775,
"the existence of an obstacle whose cost exceeds a threshold is then an analytic projection;
completed measurability suffices"). Same premises as `S20cSupMeasurableInput`. **Status: open.** -/
def S20cSupNullMeasInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp → ∀ (c₀ a b : ℝ) (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω), S20cFrameValid Fr → S20cFrameLocal Fr a b →
    S20cMarksLocal Mk a b → ∀ K : ℝ,
      NullMeasurableSet {g | S20cCostLE Fr Mk g K} (normLGFLaw p.d)

/-- **Piece 5 from its measurability residual**: the locality half is proved
(`s20c_costLE_fiberConst`). -/
theorem s20cSupMeasurableInput_of_nullMeas (h : S20cSupNullMeasInput p) :
    S20cSupMeasurableInput p := by
  intro Ecan hc hE hn Dcomp hD c₀ a b Fr Mk hval hFr hMk K
  obtain ⟨V, Good, hV, hGood, hfib⟩ := s20c_costLE_fiberConst hE Fr Mk hFr hMk
  exact ⟨V, Good, hV, h Ecan hc hE hn Dcomp hD c₀ a b Fr Mk hval hFr hMk K, hGood,
    fun g g' hg hg' heq => hfib g g' hg hg' heq K⟩

/-- **The Borel form of piece 5's residual** (text 4770–4775: "the existence of an obstacle whose
cost exceeds a threshold is then an analytic projection"): for every threshold `K` the bad
relation — `o` is in the window fibre of `g` but misses no filled mark, has no admissible
certificate, or has certified cost `> K` — agrees almost surely (in its `g`-sections) with a
Borel subset of `Distribution × Ob`. Same premises as `S20cSupMeasurableInput`. This is
PR-SV-20's open item "the Borel joint graph of the certified cost in the actual field/metric
code". **Status: open.** -/
def S20cSupBorelInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp → ∀ (c₀ a b : ℝ) (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω), S20cFrameValid Fr → S20cFrameLocal Fr a b →
    S20cMarksLocal Mk a b → ∀ K : ℝ,
      ∃ R : Set (Distribution p.d × Fr.Ob), MeasurableSet R ∧
        ∀ᵐ g ∂normLGFLaw p.d, ∀ o, (g, o) ∈ R ↔ (o ∈ Fr.Fib g ∧
          ¬ (o ∈ S20cFibM Fr Mk g ∧ S20cAdmExists Fr Mk g o ∧ S20cCertCost Fr Mk g o ≤ K))

/-- **The null-measurability residual from the Borel one**: the sublevel event is a.s. the
co-projection of a Borel relation between standard Borel spaces, hence universally measurable
(`LQGMetric.UMeasurableSet.setOf_forall`, Lusin's theorem). -/
theorem s20cSupNullMeasInput_of_borel (h : S20cSupBorelInput p) : S20cSupNullMeasInput p := by
  intro Ecan hc hE hn Dcomp hD c₀ a b Fr Mk hval hFr hMk K
  obtain ⟨R, hR, hae⟩ := h Ecan hc hE hn Dcomp hD c₀ a b Fr Mk hval hFr hMk K
  obtain ⟨-, hB, hP, -⟩ := hFr
  have hU := LQGMetric.UMeasurableSet.setOf_forall hR.compl
  refine (hU.nullMeasurableSet (normLGFLaw p.d)).congr ?_
  filter_upwards [hae] with g hg
  apply propext
  simp only [mem_compl_iff, hg]
  constructor
  · intro H o ho
    by_contra hno
    exact H o ⟨ho, hno⟩
  · rintro H o ⟨ho, hno⟩
    exact hno (H o ho)

/-- **Piece 5 from its Borel residual.** -/
theorem s20cSupMeasurableInput_of_borel (h : S20cSupBorelInput p) : S20cSupMeasurableInput p :=
  s20cSupMeasurableInput_of_nullMeas (s20cSupNullMeasInput_of_borel h)

end PositiveQMetric
