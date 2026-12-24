import ChargeContinuity.B9Def
import ChargeContinuity.A5Main
import StrongConfluence.SucMeas

/-!
# `StB9`, part 2: the good event is an event of the internal distances in the compact set `F`

`ArmR e f ℓ`: `f : [0,1] → F` is an arm of the band, `ℓ`-Lipschitz for the element `e` of `LSC(F × F)`. `exists_armR`, `ArmR.arm`: codes and arms of finite length are the same thing.
`exists_event`: if the internal distances in `F` are functions measurable for `m`, up to null sets, then `Good` is an event of `m`, up to a null set. (`StA5`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist LSCOn)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.B9
variable {d : ℕ} {F : Closeds (Space d)} {σ : Sh} {b₁ b₂ : ℝ}

theorem continuous_gau0 (σ : Sh) : Continuous fun x : Space d => gau σ (x - 0) := (B8.lipschitz_gau σ 0).continuous

theorem isClosed_cband (σ : Sh) (z : Space d) (r a b : ℝ) : IsClosed (cband σ z r a b) :=
  (isClosed_le continuous_const (B8.lipschitz_gau σ z).continuous).inter (isClosed_le (B8.lipschitz_gau σ z).continuous continuous_const)

/-- the pairs of points on the two spheres, in either order -/
def endS (σ : Sh) (d : ℕ) (b₁ b₂ : ℝ) : Set (Space d × Space d) :=
  {p | (gau σ (p.1 - 0) = 1 * b₁ ∧ gau σ (p.2 - 0) = 1 * b₂) ∨ (gau σ (p.1 - 0) = 1 * b₂ ∧ gau σ (p.2 - 0) = 1 * b₁)}

theorem isClosed_endS (σ : Sh) (b₁ b₂ : ℝ) : IsClosed (endS σ d b₁ b₂) := by
  have h1 : Continuous fun p : Space d × Space d => gau σ (p.1 - 0) := (continuous_gau0 σ).comp continuous_fst
  have h2 : Continuous fun p : Space d × Space d => gau σ (p.2 - 0) := (continuous_gau0 σ).comp continuous_snd
  exact ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)).union ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const))

structure ArmR (σ : Sh) (b₁ b₂ : ℝ) (e : LSCOn F) (f : C(unitInterval, F)) (ℓ : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  lip : ∀ s t : unitInterval, e (f s, f t) ≤ ENNReal.ofReal (ℓ * |(s : ℝ) - t|)
  mem : ∀ s, (f s : Space d) ∈ cband σ 0 1 b₁ b₂
  ends : ((f 0 : Space d), (f 1 : Space d)) ∈ endS σ d b₁ b₂

/-- the path of a code -/
def pth (f : C(unitInterval, F)) : ℝ → Space d := IccExtend zero_le_one fun s => (f s : Space d)

theorem pth_mem (f : C(unitInterval, F)) (s : ℝ) : ∃ p : unitInterval, pth f s = f p := ⟨projIcc 0 1 zero_le_one s, rfl⟩

theorem ArmR.arm {D : ExtMetric (Space d)} {e : LSCOn F} (he : ∀ p : F × F, e p = intDist D F p.1 p.2) {f : C(unitInterval, F)} {ℓ : ℝ} (h : ArmR σ b₁ b₂ e f ℓ) :
    IsArm σ D 0 1 b₁ b₂ (pth f) 0 1 ∧ D.len (pth f) 0 1 ≤ ENNReal.ofReal ℓ := by
  let f' : C(unitInterval, Space d) := ⟨fun s => (f s : Space d), by fun_prop⟩
  have hc : Suc.CS D (cband σ 0 1 b₁ b₂) univ univ f' ℓ := ⟨h.nonneg, fun s t => (Tkt.le_intDist.trans_eq (he (f s, f t)).symm).trans (h.lip s t), h.mem, mem_univ _, mem_univ _⟩
  have h1 := hc.isCrossing
  have h2 := hc.len_le le_rfl zero_le_one le_rfl
  rw [sub_zero, mul_one] at h2
  refine ⟨⟨⟨h1.curve, h1.finite⟩, h1.mapsTo, ?_⟩, h2⟩
  have e0 : pth f 0 = f 0 := IccExtend_left _ _
  have e1 : pth f 1 = f 1 := IccExtend_right _ _
  rw [e0, e1]; exact h.ends

theorem exists_armR {D : ExtMetric (Space d)} (hD : Reg D) {e : LSCOn F} (he : ∀ p : F × F, e p = intDist D F p.1 p.2) (hF : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d))) {Q : ℝ → Space d} {u v : ℝ}
    (hQ : IsArm σ D 0 1 b₁ b₂ Q u v) : ∃ (f : C(unitInterval, F)) (ℓ : ℝ), ArmR σ b₁ b₂ e f ℓ ∧ ENNReal.ofReal ℓ = D.len Q u v ∧ ∀ s, ∃ p ∈ Icc u v, (f s : Space d) = Q p := by
  obtain ⟨P, hP, h0, h1, himg⟩ := Tkt.exists_arc_of_curve hQ.curve hQ.finite hQ.mapsTo
  set l := (D.len Q u v).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have hmem : ∀ s : unitInterval, l * (s : ℝ) ∈ Icc 0 l := fun s => ⟨mul_nonneg hl s.2.1, mul_le_of_le_one_right hl s.2.2⟩
  have hc : Continuous fun s : unitInterval => P (l * s) := (hP.continuousOn hD).comp_continuous (by fun_prop) hmem
  refine ⟨⟨fun s => ⟨P (l * s), hF (hP.mapsTo (hmem s))⟩, hc.subtype_mk _⟩, l, ⟨hl, fun s t => ?_, fun s => hP.mapsTo (hmem s), ?_⟩, ENNReal.ofReal_toReal hQ.finite, fun s => ?_⟩
  · refine (he _).trans_le ((Tkt.intDist_anti hF _ _).trans ((hP.intDist_le (hmem s) (hmem t)).trans (le_of_eq ?_)))
    rw [← mul_sub, abs_mul, abs_of_nonneg hl]
  · change (P (l * ((0 : unitInterval) : ℝ)), P (l * ((1 : unitInterval) : ℝ))) ∈ endS σ d b₁ b₂
    rw [Icc.coe_zero, mul_zero, h0, Icc.coe_one, mul_one, h1]; exact hQ.ends
  · obtain ⟨p, hp, h⟩ := himg.subset (mem_image_of_mem P (hmem s))
    exact ⟨p, hp, h.symm⟩

theorem isClosed_armR (σ : Sh) (b₁ b₂ : ℝ) : IsClosed {q : LSCOn F × (C(unitInterval, F) × ℝ) | ArmR σ b₁ b₂ q.1 q.2.1 q.2.2} := by
  have h0 : LowerSemicontinuous fun p : LSCOn F × (F × F) => p.1 p.2 := Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F × F)
  have hev : ∀ s : unitInterval, Continuous fun q : LSCOn F × (C(unitInterval, F) × ℝ) => q.2.1 s := fun s => (continuous_eval_const s).comp (continuous_fst.comp continuous_snd)
  have h1 : IsClosed {q : LSCOn F × (C(unitInterval, F) × ℝ) | ∀ s t : unitInterval, q.1 (q.2.1 s, q.2.1 t) ≤ ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => A5.isClosed_le_lsc (h0.comp (g := fun q : LSCOn F × (C(unitInterval, F) × ℝ) => (q.1, (q.2.1 s, q.2.1 t))) (continuous_fst.prodMk ((hev s).prodMk (hev t))))
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  have h2 : IsClosed {q : LSCOn F × (C(unitInterval, F) × ℝ) | ∀ s, (q.2.1 s : Space d) ∈ cband σ 0 1 b₁ b₂} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => (isClosed_cband σ 0 1 b₁ b₂).preimage (continuous_subtype_val.comp (hev s))
  have h3 : IsClosed {q : LSCOn F × (C(unitInterval, F) × ℝ) | 0 ≤ q.2.2} := isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {q : LSCOn F × (C(unitInterval, F) × ℝ) | ((q.2.1 0 : Space d), (q.2.1 1 : Space d)) ∈ endS σ d b₁ b₂} :=
    (isClosed_endS σ b₁ b₂).preimage ((continuous_subtype_val.comp (hev 0)).prodMk (continuous_subtype_val.comp (hev 1)))
  convert ((h3.inter h1).inter h2).inter h4 using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩

/-- the allowed cost -/
def cost (R' ζ B ℓ ℓ' : ℝ) : ℝ≥0∞ := ENNReal.ofReal R' * (ENNReal.ofReal ζ * (ENNReal.ofReal ℓ + ENNReal.ofReal ℓ') + ENNReal.ofReal B)

/-- two codes which are not joined at the allowed cost -/
def badJ (F : Closeds (Space d)) (σ : Sh) (b₁ b₂ R' ζ B : ℝ) : Set ((LSCOn F × LSCOn F) × ((C(unitInterval, F) × ℝ) × (C(unitInterval, F) × ℝ))) :=
  {q | ArmR σ b₁ b₂ q.1.1 q.2.1.1 q.2.1.2 ∧ ArmR σ b₁ b₂ q.1.2 q.2.2.1 q.2.2.2 ∧ ∀ s s' : unitInterval, cost R' ζ B q.2.1.2 q.2.2.2 < q.1.2 (q.2.1.1 s, q.2.2.1 s')}

abbrev Par (F : Closeds (Space d)) : Type := (LSCOn F × LSCOn F) × ((C(unitInterval, F) × ℝ) × (C(unitInterval, F) × ℝ))

theorem measurableSet_badA (σ : Sh) (b₁ b₂ b₀ : ℝ) : MeasurableSet {q : LSCOn F × (C(unitInterval, F) × ℝ) | ArmR σ b₁ b₂ q.1 q.2.1 q.2.2 ∧ ENNReal.ofReal q.2.2 < ENNReal.ofReal b₀} := by
  have := Lem.secondCountable_code F
  exact (isClosed_armR σ b₁ b₂).measurableSet.inter (isOpen_lt (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const).measurableSet

theorem measurableSet_badJ (σ : Sh) (b₁ b₂ R' ζ B : ℝ) : MeasurableSet (badJ F σ b₁ b₂ R' ζ B) := by
  have := Lem.secondCountable_code F
  have h1 : IsClosed {q : Par F | ArmR σ b₁ b₂ q.1.1 q.2.1.1 q.2.1.2} := (isClosed_armR σ b₁ b₂).preimage (f := fun q : Par F => (q.1.1, q.2.1)) (by fun_prop)
  have h2 : IsClosed {q : Par F | ArmR σ b₁ b₂ q.1.2 q.2.2.1 q.2.2.2} := (isClosed_armR σ b₁ b₂).preimage (f := fun q : Par F => (q.1.2, q.2.2)) (by fun_prop)
  have h0 : LowerSemicontinuous fun p : LSCOn F × (F × F) => p.1 p.2 := Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F × F)
  have hc : Continuous fun q : Par F => cost R' ζ B q.2.1.2 q.2.2.2 := by
    unfold cost
    refine (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp ?_).add continuous_const)
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).add (ENNReal.continuous_ofReal.comp (by fun_prop))
  have h3 : IsClosed {p : Par F × (unitInterval × unitInterval) | p.1.1.2 (p.1.2.1.1 p.2.1, p.1.2.2.1 p.2.2) ≤ cost R' ζ B p.1.2.1.2 p.1.2.2.2} := by
    refine A5.isClosed_le_lsc (h0.comp (g := fun p : Par F × (unitInterval × unitInterval) => (p.1.1.2, (p.1.2.1.1 p.2.1, p.1.2.2.1 p.2.2))) ?_) (hc.comp continuous_fst)
    refine (by fun_prop : Continuous fun p : Par F × (unitInterval × unitInterval) => p.1.1.2).prodMk (Continuous.prodMk ?_ ?_)
    · exact continuous_eval.comp (by fun_prop : Continuous fun p : Par F × (unitInterval × unitInterval) => (p.1.2.1.1, p.2.1))
    · exact continuous_eval.comp (by fun_prop : Continuous fun p : Par F × (unitInterval × unitInterval) => (p.1.2.2.1, p.2.2))
  convert (h1.measurableSet.inter h2.measurableSet).inter (isClosedMap_fst_of_compactSpace _ h3).measurableSet.compl using 1
  ext q
  constructor
  · rintro ⟨a1, a2, a3⟩
    refine ⟨⟨a1, a2⟩, ?_⟩
    rintro ⟨⟨q', s, s'⟩, h, rfl⟩
    exact (a3 s s').not_ge h
  · rintro ⟨⟨a1, a2⟩, a3⟩
    exact ⟨a1, a2, fun s s' => not_le.1 fun h => a3 ⟨(q, (s, s')), h, rfl⟩⟩

/-- **The good event is an event of the internal distances in `F`.** -/
theorem exists_event {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {E : ℝ → Ω → ExtMetric (Space d)} {T T' : Set ℝ} (hT : T.Countable) (hT' : T'.Countable)
    (hE : ∀ t ∈ T ∪ T', ∀ᵐ ω ∂P, Reg (E t ω)) (hF : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d)))
    (he : ∀ t ∈ T ∪ T', ∃ e : Ω → LSCOn F, Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : F × F, e ω p = intDist (E t ω) F p.1 p.2) (cI ζ B b₀ R' : ℝ) :
    ∃ A : Set Ω, MeasurableSet[m] A ∧ ∀ᵐ ω ∂P, Good (fun t => E t ω) T T' cI ζ B b₀ R' σ b₁ b₂ F ↔ ω ∈ A := by
  classical
  have := hT.to_subtype
  have := hT'.to_subtype
  have := (hT.union hT').to_subtype
  have hcs : CompleteSpace F := F.isClosed.completeSpace_coe
  have hsb : StandardBorelSpace (C(unitInterval, F) × ℝ) := inferInstance
  have he' : ∀ t : ↥(T ∪ T'), ∃ e : Ω → LSCOn F, Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : F × F, e ω p = intDist (E t ω) F p.1 p.2 := fun t => he t t.2
  choose e hem hev using he'
  have H1 : ∀ t : ↥(T ∪ T'), ∃ A : Set Ω, MeasurableSet[m] A ∧ ∀ᵐ ω ∂P, (∃ q, (e t ω, q) ∈ {q : LSCOn F × (C(unitInterval, F) × ℝ) | ArmR σ b₁ b₂ q.1 q.2.1 q.2.2 ∧ ENNReal.ofReal q.2.2 < ENNReal.ofReal b₀}) ↔ ω ∈ A := fun t =>
    A5.exists_measurableSet_sub hm (hem t) (ae_eq_refl _) (measurableSet_badA σ b₁ b₂ b₀)
  have H2 : ∀ (t : T) (t' : T'), ∃ A : Set Ω, MeasurableSet[m] A ∧ ∀ᵐ ω ∂P, (∃ q, ((e ⟨t, Or.inl t.2⟩ ω, e ⟨t', Or.inr t'.2⟩ ω), q) ∈ badJ F σ b₁ b₂ R' ζ B) ↔ ω ∈ A := fun t t' =>
    A5.exists_measurableSet_sub hm ((hem ⟨t, Or.inl t.2⟩).prodMk (hem ⟨t', Or.inr t'.2⟩)) (ae_eq_refl _) (measurableSet_badJ σ b₁ b₂ R' ζ B)
  choose A1 hA1 hA1' using H1
  choose A2 hA2 hA2' using H2
  refine ⟨(⋂ t, (A1 t)ᶜ) ∩ ⋂ (t : T) (t' : T'), if |(t : ℝ) - t'| ≤ cI then (A2 t t')ᶜ else univ, ?_, ?_⟩
  · refine MeasurableSet.inter (.iInter fun t => (hA1 t).compl) (.iInter fun t => .iInter fun t' => ?_)
    split_ifs
    · exact (hA2 t t').compl
    · exact .univ
  have hE' : ∀ᵐ ω ∂P, ∀ t : ↥(T ∪ T'), Reg (E t ω) := ae_all_iff.2 fun t => hE t t.2
  filter_upwards [hE', ae_all_iff.2 hev, ae_all_iff.2 hA1', ae_all_iff.2 fun t => ae_all_iff.2 (hA2' t)] with ω r1 r2 r3 r4
  constructor
  · intro h
    refine ⟨mem_iInter.2 fun t hb => ?_, mem_iInter₂.2 fun t t' => ?_⟩
    · obtain ⟨⟨f, ℓ⟩, h1, h2⟩ := (r3 t).2 hb
      obtain ⟨h3, h4⟩ := h1.arm (r2 t)
      exact h2.not_ge ((h.arm t t.2 _ _ _ h3).trans h4)
    · split_ifs with hc
      · intro hb
        obtain ⟨⟨⟨f, ℓ⟩, ⟨f', ℓ'⟩⟩, h1, h1', h2⟩ := (r4 t t').2 hb
        obtain ⟨h3, h4⟩ := h1.arm (r2 _)
        obtain ⟨h3', h4'⟩ := h1'.arm (r2 _)
        obtain ⟨s, -, s', -, hj⟩ := h.join t t.2 t' t'.2 hc _ _ _ _ _ _ h3 h3'
        obtain ⟨p, hp⟩ := pth_mem f s
        obtain ⟨p', hp'⟩ := pth_mem f' s'
        rw [hp, hp'] at hj
        refine (h2 p p').not_ge (((r2 ⟨t', Or.inr t'.2⟩ (f p, f' p')).trans_le hj).trans ?_)
        unfold cost; gcongr
      · trivial
  · rintro ⟨h1, h2⟩
    constructor
    · intro t ht Q u v hQ
      by_contra hlt
      obtain ⟨f, ℓ, g1, g2, -⟩ := exists_armR (r1 ⟨t, ht⟩) (r2 ⟨t, ht⟩) hF hQ
      exact mem_iInter.1 h1 ⟨t, ht⟩ ((r3 ⟨t, ht⟩).1 ⟨(f, ℓ), g1, by rw [g2]; exact not_le.1 hlt⟩)
    · intro t ht t' ht' hc Q u v Q' u' v' hQ hQ'
      by_contra hn
      obtain ⟨f, ℓ, g1, g2, g3⟩ := exists_armR (r1 ⟨t, Or.inl ht⟩) (r2 ⟨t, Or.inl ht⟩) hF hQ
      obtain ⟨f', ℓ', g1', g2', g3'⟩ := exists_armR (r1 ⟨t', Or.inr ht'⟩) (r2 ⟨t', Or.inr ht'⟩) hF hQ'
      have h3 := mem_iInter₂.1 h2 ⟨t, ht⟩ ⟨t', ht'⟩
      rw [ite_eq_left hc] at h3
      refine h3 ((r4 ⟨t, ht⟩ ⟨t', ht'⟩).1 ⟨((f, ℓ), (f', ℓ')), g1, g1', fun s s' => not_le.1 fun hle => hn ?_⟩)
      obtain ⟨p, hp, ep⟩ := g3 s
      obtain ⟨p', hp', ep'⟩ := g3' s'
      refine ⟨p, hp, p', hp', ?_⟩
      rw [← ep, ← ep', ← g2, ← g2']
      exact (r2 ⟨t', Or.inr ht'⟩ (f s, f' s')).symm.trans_le hle

end ChargeContinuity.B9
