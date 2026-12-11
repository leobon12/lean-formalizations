import PositiveQMetric.Interfaces.I07Close
import PositiveQMetric.S10.RealCore
import PositiveQMetric.S10.B_16Approx
import PositiveQMetric.S11.CubeCoordinates
import PositiveQMetric.Field.Internal
import PositiveQMetric.Interfaces.I03FiniteCutoff

/-!
# IF-07-c: I07 from §10's proved route (b) of SV-10.13

`I07Close.lean` reduces `I07CappedCoreInput` to the hypotheses of §10's SV-10.14 theorem
`s10_cappedMenuInput`, whose core hypothesis is SV-10.13 in the concrete vocabulary
(`S10BFieldCore`, realized piecewise-C¹ edges, for **every** outcome). §10 proves SV-10.13 in
the abstract vocabulary instead: `s10_real_core_residual` (`S10/RealCore.lean`, route (b)),
cores `S10Core D U` whose edges bound the internal distance of an extended metric `D`, from
§8's `S08ResidualCommonCoreInput` and the normalizer comparisons of SV-10.8/10.10.

This file composes that route with the generic capping theorem `s10_capped_core_generic`
(`S10/CappedMenu.lean`) and realizes the capped cores afterwards:

* `D` is the actual LFPP metric of the pinned field (`i07cMetric`); for the open buffer its
  internal distance is the literal path infimum (`i07c_internal_eq`, from
  `S11.contExtMetric_internal_eq` and `fieldDistIn_eq_internal`);
* after capping, the budget is finite, so each abstract edge is realized by a piecewise-C¹
  path of length at most twice its budget plus a slack (`i07c_exists_fieldCore`); a set
  attachment is realized at a point of the arm at twice the coefficient
  (`i07c_attach_of_setDist`; arms have positive length because the two box frontiers are
  disjoint);
* the real-cutoff ratio bound `hratio` of `s10_real_core_residual` is derived from I06's
  `UniformEstimates` when the envelope exponent is below `χ`.

Remaining input: `I07cResidualCoreInput p` (§8's residual common core and §10's comparisons and
(8.3), pinned field, pinned units).
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## The pinned LFPP metric and the buffer -/

/-- The actual LFPP metric of the pinned field at real cutoff `t`, as an extended metric. -/
def i07cMetric (p : Parameters) (t : ℝ) (h : Distribution p.d) : ExtMetric (Space p.d) :=
  S11.contExtMetric (HigherDimLQGMetric.fieldLfppMetric p.ξ.1
    ⟨i07cField p t h, continuous_mollify p.ρ (i07cScale t) h⟩)

theorem i07c_isOpen_annularBuffer {d : ℕ} (A : Annulus d) : IsOpen (annularBuffer A) :=
  (HigherDimLFPP.DGZ.isOpen_obox A.center (2 * A.outer.1)).sdiff isClosed_closure

/-- On the open buffer, internal distances of the pinned LFPP metric are path infima. -/
theorem i07c_internal_eq (p : Parameters) (t : ℝ) (h : Distribution p.d) (A : Annulus p.d)
    (x y : annularBuffer A) :
    (i07cMetric p t h).internal (annularBuffer A) (x, y) =
      weightedDistanceIn p.ξ.1 (i07cField p t h) (annularBuffer A) x y := by
  rw [i07cMetric, S11.contExtMetric_internal_eq]
  exact (fieldDistIn_eq_internal p.ξ.1 (continuous_mollify p.ρ (i07cScale t) h)
    (i07c_isOpen_annularBuffer A) x y).symm

/-! ## Arms -/

/-- Crossing arms of `A` in the buffer, as an index type. -/
abbrev I07cArm (p : Parameters) (A : Annulus p.d) : Type :=
  {P : ℝ → Space p.d // S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P}

/-- The range of an arm, inside the buffer. -/
def i07cArmRange (p : Parameters) (A : Annulus p.d) (P : I07cArm p A) : Set (annularBuffer A) :=
  {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space p.d) = P.1 s}

/-- The LFPP length of an arm at real cutoff `t`. -/
def i07cArmLen (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (P : I07cArm p A) : ℝ≥0∞ :=
  weightedLength p.ξ.1 (i07cField p t h) P.1

/-- The inner and outer box frontiers of an annulus are disjoint. -/
theorem i07c_arm_ends_ne {d : ℕ} (A : Annulus d) {x y : Space d} (hx : x ∈ i07cInner A)
    (hy : y ∈ i07cOuter A) : x ≠ y := by
  rintro rfl
  have h1 := i03_frontier_subset_lsph A.inner.1 A.center hx
  have h2 := i03_frontier_subset_lsph A.outer.1 A.center hy
  exact h2.2 (fun i => (h1.1 i).trans_lt A.lt)

/-- Arms have positive finite length. -/
theorem i07c_armLen_pos (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (P : I07cArm p A) : 0 < i07cArmLen p A t h P ∧ i07cArmLen p A t h P < ⊤ := by
  have hφ : Continuous (i07cField p t h) := continuous_mollify p.ρ (i07cScale t) h
  obtain ⟨hP, -, h0, h1⟩ := P.2
  rw [i07cArmLen, s10b_weightedLength_eq hφ hP]
  exact ⟨ENNReal.ofReal_pos.mpr (s10b_lfppLength_pos hφ hP (i07c_arm_ends_ne A h0 h1)),
    ENNReal.ofReal_lt_top⟩

/-- A set attachment of an arm to a point is realized at a point of the arm, at twice the
coefficient. -/
theorem i07c_attach_of_setDist (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (P : I07cArm p A) (x : annularBuffer A) {κ : ℝ} (hκ : 0 < κ)
    (hd : (i07cMetric p t h).internalSetDist (annularBuffer A) (i07cArmRange p A P) {x} ≤
      ENNReal.ofReal κ * i07cArmLen p A t h P) :
    ∃ s ∈ Icc (0 : ℝ) 1, weightedDistanceIn p.ξ.1 (i07cField p t h) (annularBuffer A) (P.1 s) x ≤
      ENNReal.ofReal (2 * κ) * i07cArmLen p A t h P := by
  obtain ⟨hpos, hfin⟩ := i07c_armLen_pos p A t h P
  have hlt : ENNReal.ofReal κ * i07cArmLen p A t h P <
      ENNReal.ofReal (2 * κ) * i07cArmLen p A t h P :=
    ENNReal.mul_lt_mul_left hpos.ne' hfin.ne
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have h2 := hd.trans_lt hlt
  simp only [ExtMetric.internalSetDist, iInf_lt_iff] at h2
  obtain ⟨y, ⟨s, hs, hys⟩, z, hz, hlt'⟩ := h2
  rw [Set.mem_singleton_iff] at hz
  subst hz
  refine ⟨s, hs, ?_⟩
  rw [i07c_internal_eq] at hlt'
  rw [← hys]
  exact hlt'.le

/-! ## Realizing a capped abstract core -/

/-- A strict bound on the path infimum is witnessed by a path. -/
theorem i07c_exists_path_lt {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} {U : Set (Space d)}
    {x y : Space d} {c : ℝ≥0∞} (h : weightedDistanceIn ξ φ U x y < c) :
    ∃ γ : ℝ → Space d, HigherDimLFPP.IsPcwC1Path γ x y ∧ MapsTo γ (Icc 0 1) U ∧
      weightedLength ξ φ γ < c := by
  unfold weightedDistanceIn HigherDimLQGMetric.fieldDistIn at h
  obtain ⟨⟨γ, hγ, hU⟩, hlt⟩ := iInf_lt_iff.mp h
  exact ⟨γ, hγ, hU, hlt⟩

/-- The property of a realized edge path. -/
def I07cEdgeOK (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (x y : Space p.d) (c : ℝ≥0∞) (γ : ℝ → Space p.d) : Prop :=
  HigherDimLFPP.IsPcwC1Path γ x y ∧ MapsTo γ (Icc 0 1) (annularBuffer A) ∧
    weightedLength p.ξ.1 (i07cField p t h) γ < c

/-- Every edge of a core with finite budget is realized by a path of length below twice its
budget plus a positive slack. -/
theorem i07c_edge_exists (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (K : S10Core (i07cMetric p t h) (annularBuffer A)) {η : ℝ≥0∞} (hη : η ≠ 0)
    (hfin : K.budget ≠ ⊤) (u v : Fin K.k) (huv : K.G.Adj u v) :
    ∃ γ, I07cEdgeOK p A t h (K.loc u) (K.loc v) (2 * K.w s(u, v) + η) γ := by
  classical
  have hw : K.w s(u, v) ≤ K.budget := by
    unfold S10Core.budget
    exact Finset.single_le_sum (f := K.w) (fun _ _ => bot_le)
      (SimpleGraph.mem_edgeFinset.mpr huv)
  have hwt : K.w s(u, v) ≠ ⊤ := ne_top_of_le_ne_top hfin hw
  have hlt : K.w s(u, v) < 2 * K.w s(u, v) + η :=
    calc K.w s(u, v) < K.w s(u, v) + η := ENNReal.lt_add_right hwt hη
      _ ≤ 2 * K.w s(u, v) + η := by gcongr; rw [two_mul]; exact le_add_self
  have hd := (K.hedge u v huv).trans_lt hlt
  rw [i07c_internal_eq] at hd
  exact i07c_exists_path_lt hd

/-- **Realization of a capped abstract core.** A core of the pinned LFPP metric with finite
budget and nonempty eligible set gives a field core (realized piecewise-C¹ edges) with mass at
most twice the budget plus any positive slack `β`, with the same eligible locations. -/
theorem i07c_exists_fieldCore (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (K : S10Core (i07cMetric p t h) (annularBuffer A)) {β : ℝ} (hβ : 0 < β)
    (hfin : K.budget ≠ ⊤) (hne : K.eligible.Nonempty) :
    ∃ G : S10BFieldCore p.ξ.1 (i07cField p t h) (annularBuffer A),
      G.mass ≤ 2 * K.budget + ENNReal.ofReal β ∧
      (∀ v ∈ G.eligible, ∃ w ∈ K.eligible, G.vertex v = K.loc w) ∧
      (∀ w ∈ K.eligible, ∃ v ∈ G.eligible, G.vertex v = K.loc w) := by
  classical
  set N : ℕ := K.G.edgeFinset.card with hN
  set η : ℝ≥0∞ := ENNReal.ofReal (β / (N + 1)) with hηdef
  have hη : η ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let path : Fin K.k → Fin K.k → ℝ → Space p.d := fun u v =>
    Classical.epsilon (I07cEdgeOK p A t h (K.loc u) (K.loc v) (2 * K.w s(u, v) + η))
  have hpath : ∀ u v, K.G.Adj u v →
      I07cEdgeOK p A t h (K.loc u) (K.loc v) (2 * K.w s(u, v) + η) (path u v) :=
    fun u v huv => Classical.epsilon_spec (i07c_edge_exists p A t h K hη hfin u v huv)
  let G : S10BFieldCore p.ξ.1 (i07cField p t h) (annularBuffer A) :=
    { vertexCount := K.k
      graph := K.G
      connected := K.conn
      vertex := fun v => K.loc v
      vertex_mem := fun v => (K.loc v).2
      edgePath := path
      edge_path := fun u v huv => (hpath u v huv).1
      edge_mem := fun u v huv => (hpath u v huv).2.1
      edgeCost := fun e => 2 * K.w e + η
      edge_cost_le := fun u v huv => (hpath u v huv).2.2.le
      eligible := K.eligible
      eligible_nonempty := hne }
  refine ⟨G, ?_, fun v hv => ⟨v, hv, rfl⟩, fun w hw => ⟨w, hw, rfl⟩⟩
  have hmass : G.mass = 2 * K.budget + (N : ℝ≥0∞) * η := by
    show (∑ e ∈ K.G.edgeFinset, (2 * K.w e + η)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hmass]
  gcongr
  rw [hηdef, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- A one-vertex field core at a point of the buffer (used only when no arm exists). -/
def i07cPointCore (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (x : annularBuffer A) : S10BFieldCore p.ξ.1 (i07cField p t h) (annularBuffer A) where
  vertexCount := 1
  graph := ⊥
  connected := SimpleGraph.Connected.of_subsingleton
  vertex := fun _ => x
  vertex_mem := fun _ => x.2
  edgePath := fun _ _ _ => x
  edge_path := fun _ _ huv => absurd huv (by simp)
  edge_mem := fun _ _ huv => absurd huv (by simp)
  edgeCost := fun _ => 0
  edge_cost_le := fun _ _ huv => absurd huv (by simp)
  eligible := {0}
  eligible_nonempty := Finset.singleton_nonempty 0

theorem i07cPointCore_mass (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    (x : annularBuffer A) : (i07cPointCore p A t h x).mass = 0 := by
  classical
  unfold S10BFieldCore.mass
  simp [i07cPointCore]

/-! ## The real-cutoff ratio bound from `UniformEstimates` -/

/-- `hratio` of `s10_real_core_residual` for the pinned median, at any exponent below `χ`. -/
theorem i07c_ratio_of_uniform (p : Parameters) (hU : UniformEstimates p) {a₀ : ℝ}
    (ha₀ : a₀ < χ p) : ∃ cη : ℝ, 0 < cη ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      cη * pow2 (a₀ * (t - s)) ≤ i07cNormalizer p s / i07cNormalizer p t := by
  obtain ⟨c, C, hc, -, hrat⟩ := hU.1 (χ p - a₀) (by linarith)
  refine ⟨c, hc, fun s t hs hst => ?_⟩
  have ht : 0 ≤ t := hs.trans hst
  have h := (hrat (Real.toNNReal s) (Real.toNNReal t) (Real.toNNReal_le_toNNReal hst)).1
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, sub_sub_cancel] at h
  exact h

/-! ## The generic composition: any probability space carrying the field, any normalizer -/

/-- The crossing of `A` at real cutoff `t`, truncated at the normalizer `b t`, as a real
random variable (the `cross` slot of `s10_capped_core_generic`). -/
def i07cCrossWith (p : Parameters) (A : Annulus p.d) (b : ℝ → ℝ) (t : ℝ)
    (h : Distribution p.d) : ℝ :=
  (min (crossing p (i07cScale t) A h) (ENNReal.ofReal (b t))).toReal

theorem i07c_crossWith_le_arm (p : Parameters) (A : Annulus p.d) (b : ℝ → ℝ) (t : ℝ)
    (h : Distribution p.d) {P : ℝ → Space p.d}
    (hP : S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P) :
    ENNReal.ofReal (i07cCrossWith p A b t h) ≤ weightedLength p.ξ.1 (i07cField p t h) P := by
  unfold i07cCrossWith
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
  exact (min_le_left _ _).trans (i07c_crossing_le_arm p (i07cScale t) A h hP)

/-- A crossing lower tail in `b` units gives the tail of the truncated crossing. -/
theorem i07c_crossWith_tail (p : Parameters) (A : Annulus p.d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Ω → Distribution p.d) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    (hlow : ∀ η : ℝ, 0 < η → ∃ lower : ℝ, 0 < lower ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | crossing p (i07cScale t) A (F ω) < ENNReal.ofReal (lower * b t)} ≤
        ENNReal.ofReal η) :
    ∀ ε' : ℝ, 0 < ε' → ∃ a' : ℝ, 0 < a' ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | i07cCrossWith p A b t (F ω) < a' * b t} ≤ ENNReal.ofReal ε' := by
  intro ε' hε'
  obtain ⟨lower, hlower, htail⟩ := hlow ε' hε'
  refine ⟨min lower (1 / 2), by positivity, fun t ht => ?_⟩
  have hbt : 0 < b t := hb t ht
  refine (measure_mono fun ω hω => ?_).trans (htail t ht)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  apply (not_le.mpr hω)
  unfold i07cCrossWith
  have hmin : ENNReal.ofReal (min lower (1 / 2) * b t) ≤
      min (crossing p (i07cScale t) A (F ω)) (ENNReal.ofReal (b t)) := by
    refine le_min ?_ ?_
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcon
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hbt.le
    · refine ENNReal.ofReal_le_ofReal ?_
      have : min lower (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
      nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))).mp hmin

/-- **§10's route (b) of SV-10.13, capped by SV-10.14, with the cores realized**, for any
probability space carrying a distribution-valued field `F` (the pinned field under
`normLGFLaw`, or the fine field of a white noise) and any positive normalizer `b`. The inputs
are exactly the hypotheses of `s10_real_core_residual` for the LFPP metric of
`mollify ρ (2^{-t}) F`, (8.3), the grid, and the crossing lower tail (SV-10.11) in `b` units. -/
theorem i07c_cappedMenu_of_residual (p : Parameters) (A : Annulus p.d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → Distribution p.d)
    (hFm : Measurable F) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {Aθ cθ : ℝ → ℕ → ℝ} {a₀ : ℝ} {L₀ : ℕ} {C c : ℝ} {Mdep : ℝ → ℕ → Ω → ℕ}
    {S : ℕ → ℕ → Set (Space p.d)} {K₁ k₁ J cη : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hres : S08ResidualCommonCoreInput P (fun t ω => i07cMetric p t (F ω)) (annularBuffer A)
      (i07cArmRange p A) (fun t ω => i07cArmLen p A t (F ω)) Aθ cθ a₀ L₀ C c Mdep S)
    (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁) (hcη : 0 < cη)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * b (n + θ))
    (hratio : ∀ s t : ℝ, 0 ≤ s → s ≤ t → cη * pow2 (a₀ * (t - s)) ≤ b s / b t)
    (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → P.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ annularBuffer A)
    (hlow : ∀ η : ℝ, 0 < η → ∃ lower : ℝ, 0 < lower ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | crossing p (i07cScale t) A (F ω) < ENNReal.ofReal (lower * b t)} ≤
        ENNReal.ofReal η) :
    S10BCappedMenuInput P p.ξ.1 (fun t ω => i07cField p t (F ω)) (annularBuffer A)
      (i07cInner A) (i07cOuter A) b := by
  classical
  obtain ⟨Cq, Kb, hKb, hcoreAbs⟩ := s10_real_core_residual (μ := P)
    (fun t ω => i07cMetric p t (F ω)) (annularBuffer A) (i07cArmRange p A)
    (fun t ω => i07cArmLen p A t (F ω)) Aθ cθ b hb hC Mdep S hres hK₁ hk₁ hcη hA hc₁ hcJ hratio
  -- a point of the buffer (cores have vertices)
  obtain ⟨x₀⟩ : Nonempty (annularBuffer A) := by
    obtain ⟨ω₀, -⟩ := nonempty_of_measure_ne_zero (μ := P) (s := univ) (by simp)
    obtain ⟨Y₀, -, -, hω⟩ := hcoreAbs L₀ le_rfl 0 le_rfl
    obtain ⟨K, -⟩ := hω ω₀
    obtain ⟨v⟩ := K.conn.nonempty
    exact ⟨K.loc v⟩
  choose Y hYm hYmom hcoreY using hcoreAbs
  let Y' : ℝ → ℕ → Ω → ℝ≥0∞ := fun t L ω =>
    if hL : L₀ ≤ L then if ht : 0 ≤ t then Y L hL t ht ω else 0 else 0
  have hY'm : ∀ t L, Measurable (Y' t L) := by
    intro t L
    simp only [Y']
    split_ifs with hL ht
    · exact hYm L hL t ht
    · exact measurable_const
    · exact measurable_const
  have hY'mom : ∀ L : ℕ, L₀ ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, Y' t L ω ∂P) ≤ ENNReal.ofReal K := by
    intro L hL
    refine ⟨Kb * Real.exp (Cq 1 * L), by positivity, fun t ht => ?_⟩
    have h1 := hYmom L hL t ht 1 one_pos
    simp only [ENNReal.rpow_one, Real.rpow_one] at h1
    simp only [Y', hL, ht, ↓reduceDIte]
    exact h1.trans (by rw [← ENNReal.ofReal_mul hKb])
  set Cc := C * max 1 (K₁ / (k₁ * cη)) with hCc
  -- the generic capping theorem of SV-10.14, abstract cores
  intro ε pStar hε hp0 _hp1
  obtain ⟨L, M₀, t₀, T, a, -, -, hMt₀, hfin, hT, ha, hev⟩ :=
    s10_capped_core_generic (μ := P)
      (fun t ω => S10Core (i07cMetric p t (F ω)) (annularBuffer A)) (fun K => K.budget)
      (fun K => (fun v => (K.loc v : Space p.d)) '' (K.eligible : Set (Fin K.k)))
      (fun {t ω} K κ => ∀ Q : I07cArm p A, i07cArmLen p A t (F ω) Q < ⊤ →
        ∃ v ∈ K.eligible, (i07cMetric p t (F ω)).internalSetDist (annularBuffer A)
          (i07cArmRange p A Q) {K.loc v} ≤ ENNReal.ofReal κ * i07cArmLen p A t (F ω) Q)
      (fun t ω K κ κ' hκ hAtt Q hQ => by
        obtain ⟨v, hv, hd⟩ := hAtt Q hQ
        exact ⟨v, hv, hd.trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal hκ) bot_le)⟩)
      (fun t ω => i07cCrossWith p A b t (F ω))
      (fun t => (((i08_measurable_crossing p (i07cScale t) A).comp hFm).min
        measurable_const).ennreal_toReal)
      b hb (C := Cc) hc Y' hY'm hY'mom Mdep hMm hMtail S hS
      (fun L hL t ht ω => by
        obtain ⟨K, hbud, hvert, hatt⟩ := hcoreY L hL t ht ω
        refine ⟨K, ?_, fun M hM hMt => ?_, hatt⟩
        · simpa only [Y', hL, ht, ↓reduceDIte] using hbud
        · rintro _ ⟨v, hv, rfl⟩
          exact hvert M hM hMt v hv)
      (i07c_crossWith_tail p A P F b hb hlow) (ε := ε / 2) (by positivity) hp0
  -- the deterministic menu: the grid union and the fallback point
  refine ⟨insert (x₀ : Space p.d) hfin.toFinset, t₀, 2 * T + 1, a, ?_, by positivity, ha,
    fun t ht => ?_⟩
  · intro z hz
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset, mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact x₀.2
    · exact hSV L M₀ hz
  obtain ⟨Gt, hGm, hGp, hG⟩ := hev t ht
  refine ⟨Gt, hGm, hGp, fun ω hω => ?_⟩
  obtain ⟨K, helig, hbud, hcr, hatt⟩ := hG ω hω
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
    linarith
  have hbt : 0 < b t := hb t ht0
  have hcross : ∀ Q, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) Q →
      ENNReal.ofReal (a * b t) ≤ weightedLength p.ξ.1 (i07cField p t (F ω)) Q :=
    fun Q hQ => (ENNReal.ofReal_le_ofReal hcr).trans (i07c_crossWith_le_arm p A b t (F ω) hQ)
  by_cases hne : K.eligible.Nonempty
  · -- realize the capped abstract core
    have hbudfin : K.budget ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbud
    obtain ⟨G, hmass, hGK, hKG⟩ := i07c_exists_fieldCore p A t (F ω) K hbt hbudfin hne
    refine ⟨G, fun v hv => ?_, ?_, hcross, fun Q hQ => ?_⟩
    · obtain ⟨w, hw, hvw⟩ := hGK v hv
      rw [hvw]
      simp only [Finset.mem_insert, Set.Finite.mem_toFinset]
      exact Or.inr (helig ⟨w, hw, rfl⟩)
    · refine hmass.trans ?_
      calc 2 * K.budget + ENNReal.ofReal (b t)
          ≤ 2 * ENNReal.ofReal (T * b t) + ENNReal.ofReal (b t) := by gcongr
        _ = ENNReal.ofReal ((2 * T + 1) * b t) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) hbt.le]
            congr 1
            ring
    · obtain ⟨w, hw, hd⟩ := hatt ⟨Q, hQ⟩ (i07c_armLen_pos p A t (F ω) ⟨Q, hQ⟩).2
      obtain ⟨s, hs, hds⟩ :=
        i07c_attach_of_setDist p A t (F ω) ⟨Q, hQ⟩ (K.loc w) (by positivity) hd
      obtain ⟨v, hv, hvw⟩ := hKG w hw
      refine ⟨v, hv, s, hs, ?_⟩
      rw [hvw]
      have h2 : (2 : ℝ) * (ε / 2) = ε := by ring
      rw [h2] at hds
      exact hds
  · -- no eligible vertex: then there is no arm, and the one-point core serves
    refine ⟨i07cPointCore p A t (F ω) x₀, fun v _ => ?_, ?_, hcross, fun Q hQ => ?_⟩
    · simp [i07cPointCore]
    · rw [i07cPointCore_mass]
      exact bot_le
    · exfalso
      obtain ⟨w, hw, -⟩ := hatt ⟨Q, hQ⟩ (i07c_armLen_pos p A t (F ω) ⟨Q, hQ⟩).2
      exact hne ⟨w, hw⟩

/-! ## The pinned instance -/

/-- **Remaining input: §8's residual common core and §10's comparisons, pinned form.** For every
assembly annulus `A`: the hypotheses of §10's `s10_real_core_residual` (route (b) of SV-10.13,
`S10/RealCore.lean`) for the pinned LFPP metric `i07cMetric p` on the buffer, the piecewise-C¹
crossing arms with their LFPP lengths, and the pinned normalizer `a p (2^{-t})`:

* `S08ResidualCommonCoreInput` (SV-08.13, Proposition 8.2 along the cutoff sequences `N+θ`, with
  the dyadic-grid vertex witness; producer PR-SV-08 / PR-SV-10);
* the envelope comparisons `hA`, `hc₁`, `hcJ` of SV-10.8/10.10 (each θ-shifted record and
  crossing sequence is comparable to the normalizer);
* the envelope exponent `a₀ < χ` (then `hratio` follows from `UniformEstimates`);
* (8.3), the first-good-depth tail, and the finiteness of the grid unions `S L M ⊆` buffer.
The crossing lower tail (SV-10.11) is taken from `UniformEstimates`. -/
def I07cResidualCoreInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p → ∀ A : Annulus p.d,
    ∃ (Aθ cθ : ℝ → ℕ → ℝ) (a₀ : ℝ) (L₀ : ℕ) (C c : ℝ)
      (Mdep : ℝ → ℕ → Distribution p.d → ℕ) (S : ℕ → ℕ → Set (Space p.d)) (K₁ k₁ J : ℝ),
      0 ≤ C ∧ 0 < c ∧ a₀ < χ p ∧
      S08ResidualCommonCoreInput (HigherDimLQGMetric.normLGFLaw p.d) (i07cMetric p)
        (annularBuffer A) (i07cArmRange p A) (i07cArmLen p A) Aθ cθ a₀ L₀ C c Mdep S ∧
      0 ≤ K₁ ∧ 0 < k₁ ∧
      (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * i07cNormalizer p (n + θ)) ∧
      (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * i07cNormalizer p (n + θ) ≤ cθ θ n) ∧
      (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * i07cNormalizer p (n + θ)) ∧
      (∀ t L, Measurable (Mdep t L)) ∧
      (∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ m : ℕ, L ≤ m → (HigherDimLQGMetric.normLGFLaw p.d).real {h | m < Mdep t L h} ≤
          Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2))) ∧
      (∀ L M, (S L M).Finite) ∧ (∀ L M, S L M ⊆ annularBuffer A)

/-- §10's SV-10.13 (route (b)) composed with SV-10.14 (generic capping) for the pinned field,
with the capped abstract cores realized: the pinned capped menu of `I07Close.lean`. -/
theorem i07cCappedMenuInput_of_residualCore (p : Parameters)
    (hRes : I07cResidualCoreInput p) : I07cCappedMenuInput p := by
  have := i07c_isProbability p
  intro hQ hU A
  obtain ⟨Aθ, cθ, a₀, L₀, C, c, Mdep, S, K₁, k₁, J, hC, hc, ha₀, hres, hK₁, hk₁, hA, hc₁, hcJ,
    hMm, hMtail, hS, hSV⟩ := hRes hQ hU A
  obtain ⟨cη, hcη, hratio⟩ := i07c_ratio_of_uniform p hU ha₀
  have hscale : ∀ t : ℝ, (i07cScale t).1 ≤ 1 := fun t => by
    show (2 : ℝ) ^ (-((Real.toNNReal t : ℝ))) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  exact i07c_cappedMenu_of_residual p A (HigherDimLQGMetric.normLGFLaw p.d) id measurable_id
    (i07cNormalizer p) (fun t _ => (i01_holds p).1 _) hC hc hres hK₁ hk₁ hcη hA hc₁ hcJ hratio
    hMm hMtail hS hSV (fun η hη => by
      obtain ⟨lower, hlower, htail⟩ := i07c_crossing_lower_tail p hU A hη
      exact ⟨lower, hlower, fun t _ => htail (i07cScale t) (hscale t)⟩)

/-- **`I07CappedCoreInput` from §10's route (b) of SV-10.13 and SV-10.14.** -/
theorem i07CappedCoreInput_of_residualCore (p : Parameters) (hRes : I07cResidualCoreInput p) :
    I07CappedCoreInput p :=
  i07CappedCoreInput_of_cappedMenu p (i07cCappedMenuInput_of_residualCore p hRes)

/-- **Interface I07 from §10's route (b) of SV-10.13** (remaining input: §8's residual common
core with §10's comparisons and (8.3), pinned form). -/
theorem i07_holds_of_residualCore (p : Parameters) (hQ : 0 < Q p)
    (hRes : I07cResidualCoreInput p) : ConnectorsStatement p :=
  i07_holds p hQ (i07CappedCoreInput_of_residualCore p hRes)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i07c_internal_eq
#print axioms PositiveQMetric.Interfaces.i07c_attach_of_setDist
#print axioms PositiveQMetric.Interfaces.i07c_exists_fieldCore
#print axioms PositiveQMetric.Interfaces.i07c_ratio_of_uniform
#print axioms PositiveQMetric.Interfaces.i07c_cappedMenu_of_residual
#print axioms PositiveQMetric.Interfaces.i07cCappedMenuInput_of_residualCore
#print axioms PositiveQMetric.Interfaces.i07_holds_of_residualCore
