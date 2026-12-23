import NonposCharge.Defs.ABField
import NonposCharge.Defs.Epigraph

/-!
# Approximate metrics, crossings, medians and the charge (the paper, Section 1.1, page 2)

| paper | Lean |
|---|---|
| `D_g(x,y) = inf ∫_P e^{ξg} \|dz\|` over piecewise linear paths | `plDist ξ g x y` (`Defs/Crossing.lean` uses piecewise `C¹` paths; same value for continuous `g`, `plDist_eq`) |
| `D_h^ε` as an element of the lsc functions | `S.distE pin ξ ε ω` |
| `C_r(z)`, `S_r(z) = ∂C_r(z)` | `cbox z r`, `lsph z r` (maximum norm) |
| `D(A,B)` | `setDist D A B` |
| `T(D) = D(C_ρ, S_{2ρ})` | `crossT D ρ (2*ρ)`; `T_D(a,b)` of Section 20 is `crossT D a b`. `Defs/Crossing.lean` has `D(∂C_1, ∂C_2)` instead |
| `Med`, the lower 1/2-quantile | `lowerMed P X`, for `X` with values in `[0,∞]` |
| `𝔞_ε = Med T(D_h^ε)` | `S.aeps pin ρ ξ ε` (a real number; the text has `(E[T_t^{-1}])^{-1}` with the unpinned field `H_t`) |
| `q = Q̃(ξ)` (1.2) | `S.charge pin ρ ξ`, defined with the limsup (`Defs/Crossing.lean` takes the exponent from a theorem of `PositiveQMetric`) |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP (polygonPath lfppLength IsPcwC1Path exists_ratPoly_le ratPoly ratVert ratVert_zero ratVert_last
  isPcwC1Path_polygonPath)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ## The path metric -/

/-- `D_f(x,y) = inf_{P : x → y} ∫_P e^{ξ f} |dz|`, the infimum over piecewise linear paths, page 2. A piecewise linear path is given by
its vertices `p 0 = x, p 1, …, p N = y`; `polygonPath p N : [0,1] → ℝ^d` runs through them along segments. -/
def plDist (ξ : ℝ) (f : Space d → ℝ) (x y : Space d) : ℝ≥0∞ :=
  ⨅ (N : ℕ) (p : ℕ → Space d) (_ : p 0 = x) (_ : p N = y), weightedLength ξ f (polygonPath p N)

/-- "Piecewise linear paths suffice", page 2: for a continuous exponent the infimum over piecewise `C¹` paths is the same. -/
theorem plDist_eq (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (x y : Space d) :
    plDist ξ f x y = weightedDistanceIn ξ f univ x y := by
  apply le_antisymm
  · refine le_iInf fun γ => ?_
    have hγ := γ.2.1
    change _ ≤ lfppLen ξ f γ.1
    rw [lfppLen_eq_ofReal hf hγ]
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨q, -, hq⟩ := exists_ratPoly_le isOpen_univ hf hγ (mapsTo_univ _ _) (ζ := ξ) (NNReal.coe_pos.2 hη)
    have h1 : plDist ξ f x y ≤ weightedLength ξ f (ratPoly x y q) :=
      iInf_le_of_le (q.1 + 1) <| iInf_le_of_le (ratVert x y q) <| iInf_le_of_le (ratVert_zero x y q) <|
        iInf_le_of_le (ratVert_last x y q) le_rfl
    refine h1.trans ?_
    change lfppLen ξ f (ratPoly x y q) ≤ _
    rw [lfppLen_eq_ofReal hf (HigherDimLFPP.isPcwC1Path_ratPoly x y q), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (HigherDimLFPP.lfppLength_nonneg _ _ _) η.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hq
  · refine le_iInf fun M => le_iInf fun p => le_iInf fun h0 => le_iInf fun hN => ?_
    have h := isPcwC1Path_polygonPath p M
    rw [h0, hN] at h
    exact fieldDistIn_le_lfppLen h (mapsTo_univ _ _)

theorem plDist_eq_ofReal (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (x y : Space d) :
    plDist ξ f x y = ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ f univ x y) := by
  rw [plDist_eq ξ hf, weightedDistanceIn_eq_ofReal ξ hf (pcwJoined_univ x y)]

theorem continuous_plDist (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) :
    Continuous fun p : Space d × Space d => plDist ξ f p.1 p.2 := by
  simpa only [plDist_eq ξ hf] using continuous_weightedDistanceIn_univ ξ hf

theorem plDist_lt_top (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (x y : Space d) : plDist ξ f x y < ∞ := by
  rw [plDist_eq_ofReal ξ hf]; exact ENNReal.ofReal_lt_top

theorem plDist_pos (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {x y : Space d} (hxy : x ≠ y) : 0 < plDist ξ f x y := by
  rw [plDist_eq_ofReal ξ hf]
  exact ENNReal.ofReal_pos.2 (HigherDimLFPP.lfppDistOn_pos hf hxy (pcwJoined_univ x y))

/-! ## Distances of sets, crossings -/

/-- `D(A,B) = inf_{x ∈ A, y ∈ B} D(x,y)`, page 2 ("We omit `U` in the whole space"). -/
def setDist (D : Space d × Space d → ℝ≥0∞) (A B : Set (Space d)) : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, D (x, y)

/-- `T_D(a,b) = D(C_a, S_b)`, the cost of the cubical annulus with radii `a < b` about zero (Section 20.1, page 110). The reference
crossing (1.2) is `T(D) = crossT D ρ (2 * ρ)`. -/
def crossT (D : Space d × Space d → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ := setDist D (cbox 0 a) (lsph 0 b)

theorem setDist_eq_iInf_prod (D : Space d × Space d → ℝ≥0∞) (A B : Set (Space d)) :
    setDist D A B = ⨅ p ∈ A ×ˢ B, D p := by
  apply le_antisymm
  · exact le_iInf₂ fun p hp => iInf₂_le_of_le p.1 hp.1 (iInf₂_le_of_le p.2 hp.2 le_rfl)
  · exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf₂_le_of_le (x, y) ⟨hx, hy⟩ le_rfl

/-- The infimum of a lower semicontinuous function over nonempty compact sets is attained. -/
theorem exists_setDist_eq {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) {A B : Set (Space d)}
    (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, setDist D A B = D (x, y) := by
  obtain ⟨p, hp, hmin⟩ := (hD.lowerSemicontinuousOn (A ×ˢ B)).exists_isMinOn (hA'.prod hB') (hA.prod hB)
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  rw [setDist_eq_iInf_prod]
  exact le_antisymm (iInf₂_le p hp) (le_iInf₂ fun q hq => hmin hq)

theorem setDist_mul (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ∞) (D : Space d × Space d → ℝ≥0∞) (A B : Set (Space d)) :
    setDist (fun p => c * D p) A B = c * setDist D A B := by
  simp only [setDist, ENNReal.mul_iInf_of_ne hc0 hc]

/-- `D ↦ D(A,B)` is a Borel function on the lsc functions, for compact `A`, `B`. -/
theorem measurable_setDist_epigraph {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) :
    @Measurable (LSC d) ℝ≥0∞ (borel _) _ fun F => setDist F A B := by
  let _ : MeasurableSpace (LSC d) := borel _
  have : BorelSpace (LSC d) := ⟨rfl⟩
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  refine measurable_of_Iic fun r => ?_
  rcases (A ×ˢ B).eq_empty_or_nonempty with he | hne
  · have : ∀ F : LSC d, setDist F A B = ∞ := fun F => by rw [setDist_eq_iInf_prod, he]; simp
    simp only [this]
    exact measurable_const measurableSet_Iic
  · refine IsClosed.measurableSet (IsSeqClosed.isClosed fun F F₀ hF hlim => ?_)
    have h1 : ∀ n, ∃ p ∈ A ×ˢ B, F n p ≤ r := fun n => by
      obtain ⟨x, hx, y, hy, h⟩ := exists_setDist_eq (F n).2 hA hB hne.fst hne.snd
      exact ⟨(x, y), ⟨hx, hy⟩, h ▸ hF n⟩
    choose p hp hpr using h1
    obtain ⟨p₀, hp₀, φ, hφ, hpφ⟩ := (hA.prod hB).tendsto_subseq hp
    have h2 := ((lsc_tendsto_iff (fun n => F (φ n)) F₀).1 (hlim.comp hφ.tendsto_atTop)).1 (fun n => p (φ n)) p₀ hpφ
    have h3 : liminf (fun n => F (φ n) (p (φ n))) atTop ≤ r :=
      (liminf_le_liminf (Eventually.of_forall fun n => hpr (φ n))).trans_eq (by simp)
    change setDist F₀ A B ≤ r
    rw [setDist_eq_iInf_prod]
    exact (iInf₂_le p₀ hp₀).trans (h2.trans h3)

/-! ## Medians -/

/-- `Med X`, the lower `1/2`-quantile `inf {m : P[X ≤ m] ≥ 1/2}`, page 2. The set contains `∞`, so the infimum in `[0,∞]` is not a
default value. -/
def lowerMed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) : ℝ≥0∞ := sInf {m | 2⁻¹ ≤ P {ω | X ω ≤ m}}

/-- `m` is a quantile of order `τ` of `X`: `P[X ≤ m] ≥ τ` and `P[X ≥ m] ≥ 1 - τ`. -/
def IsQuantileOf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) (τ m : ℝ≥0∞) : Prop :=
  τ ≤ P {ω | X ω ≤ m} ∧ 1 - τ ≤ P {ω | m ≤ X ω}

section Median

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ≥0∞}

theorem lowerMed_congr (h : X =ᵐ[P] Y) : lowerMed P X = lowerMed P Y := by
  have : ∀ m, P {ω | X ω ≤ m} = P {ω | Y ω ≤ m} := fun m => measure_congr <| by
    filter_upwards [h] with ω hω
    exact congrArg (· ≤ m) hω |>.to_iff |> propext
  simp only [lowerMed, this]

/-- The lower median depends only on the law. -/
theorem lowerMed_comp {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω'] {P' : Measure Ω'} {f : Ω → E} {f' : Ω' → E}
    (hf : Measurable f) (hf' : Measurable f') (h : P.map f = P'.map f') {T : E → ℝ≥0∞} (hT : Measurable T) :
    lowerMed P (fun ω => T (f ω)) = lowerMed P' (fun ω => T (f' ω)) := by
  have : ∀ m, P {ω | T (f ω) ≤ m} = P' {ω | T (f' ω) ≤ m} := fun m => by
    have hs : MeasurableSet {x | T x ≤ m} := hT measurableSet_Iic
    have h1 := Measure.map_apply (μ := P) hf hs
    have h2 := Measure.map_apply (μ := P') hf' hs
    rw [h] at h1
    exact h1.symm.trans h2
  simp only [lowerMed, this]

theorem lowerMed_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) : lowerMed P (fun ω => c * X ω) = c * lowerMed P X := by
  have h1 : ∀ x m : ℝ≥0∞, c * x ≤ m ↔ x ≤ c⁻¹ * m := fun x m => by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc), mul_comm]
  have h2 : ∀ m : ℝ≥0∞, c⁻¹ * (c * m) = m := fun m => by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
  have h3 : ∀ m : ℝ≥0∞, c * (c⁻¹ * m) = m := fun m => by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]
  unfold lowerMed
  rw [sInf_eq_iInf, sInf_eq_iInf, ENNReal.mul_iInf_of_ne hc0 hc]
  simp only [ENNReal.mul_iInf_of_ne hc0 hc]
  apply le_antisymm
  · refine le_iInf₂ fun m hm => iInf₂_le (c * m) ?_
    have hm' : 2⁻¹ ≤ P {ω | X ω ≤ m} := hm
    change 2⁻¹ ≤ P {ω | c * X ω ≤ c * m}
    simpa only [h1, h2] using hm'
  · refine le_iInf₂ fun m hm => iInf₂_le_of_le (c⁻¹ * m) ?_ (h3 m).le
    have hm' : 2⁻¹ ≤ P {ω | c * X ω ≤ m} := hm
    change 2⁻¹ ≤ P {ω | X ω ≤ c⁻¹ * m}
    simpa only [h1] using hm'

/-- The infimum in `lowerMed` is attained: `P[X ≤ Med X] ≥ 1/2`. -/
theorem half_le_measure_le_lowerMed [IsProbabilityMeasure P] (hX : Measurable X) : 2⁻¹ ≤ P {ω | X ω ≤ lowerMed P X} := by
  have hne : {m : ℝ≥0∞ | 2⁻¹ ≤ P {ω | X ω ≤ m}}.Nonempty := ⟨∞, by
    simp only [mem_ofPred_eq, le_top, ofPred_true, measure_univ]
    exact ENNReal.inv_le_one.2 one_le_two⟩
  obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  have h1 : {ω | X ω ≤ lowerMed P X} = ⋂ n, {ω | X ω ≤ u n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n => h.trans (sInf_le (hmem n)), fun h => ge_of_tendsto' hlim h⟩
  have h2 := tendsto_measure_iInter_atTop (μ := P) (s := fun n => {ω | X ω ≤ u n})
    (fun n => (hX measurableSet_Iic).nullMeasurableSet) (fun m n hmn ω h => h.trans (hu hmn)) ⟨0, measure_ne_top _ _⟩
  rw [h1]
  exact ge_of_tendsto' h2 hmem

/-- The lower median is a median. -/
theorem isQuantileOf_lowerMed [IsProbabilityMeasure P] (hX : Measurable X) : IsQuantileOf P X 2⁻¹ (lowerMed P X) := by
  refine ⟨half_le_measure_le_lowerMed hX, ?_⟩
  rw [ENNReal.one_sub_inv_two]
  have key : P {ω | X ω < lowerMed P X} ≤ 2⁻¹ := by
    rcases eq_or_ne (lowerMed P X) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
      have h1 : {ω | X ω < lowerMed P X} = ⋃ n, {ω | X ω ≤ u n} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds h)).exists
          exact ⟨n, hn.le⟩
        · rintro ⟨n, hn⟩
          exact hn.trans_lt (hlt n).2
      rw [h1, (monotone_nat_of_le_succ fun n ω h => le_trans h (hu n.lt_succ_self).le :
        Monotone fun n => {ω | X ω ≤ u n}).measure_iUnion]
      exact iSup_le fun n => le_of_lt (not_le.1 fun h => (notMem_of_lt_csInf (hlt n).2 (OrderBot.bddBelow _)) h)
  have h2 : {ω | lowerMed P X ≤ X ω} = {ω | X ω < lowerMed P X}ᶜ := by ext ω; simp
  have hs : MeasurableSet {ω | X ω < lowerMed P X} := hX measurableSet_Iio
  rw [h2, prob_compl_eq_one_sub hs, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left key 1

theorem lowerMed_pos [IsProbabilityMeasure P] (hX : Measurable X) (h : ∀ᵐ ω ∂P, 0 < X ω) : 0 < lowerMed P X := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := half_le_measure_le_lowerMed (P := P) hX
  have h2 : P {ω | X ω ≤ lowerMed P X} = 0 := by
    rw [h0]
    exact measure_mono_null (fun ω hω => not_lt.2 hω) (ae_iff.1 h)
  rw [h2] at h1
  exact absurd h1 (by simp)

theorem lowerMed_lt_top [IsProbabilityMeasure P] (h : ∀ᵐ ω ∂P, X ω < ∞) : lowerMed P X < ∞ := by
  have hU : P (⋃ n : ℕ, {ω | X ω ≤ n}) = 1 := by
    have h1 : ∀ᵐ ω ∂P, ω ∈ ⋃ n : ℕ, {ω | X ω ≤ n} := by
      filter_upwards [h] with ω hω
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
      exact mem_iUnion.2 ⟨n, hn.le⟩
    rw [← measure_univ (μ := P)]
    exact measure_congr (eventuallyEqSet_univ.2 h1)
  have hm : Monotone fun n : ℕ => {ω | X ω ≤ n} := fun m n hmn ω h =>
    le_trans (show X ω ≤ m from h) (Nat.cast_le.2 hmn : (m : ℝ≥0∞) ≤ n)
  have ht := tendsto_measure_iUnion_atTop (μ := P) hm
  rw [hU] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))).exists
  exact (sInf_le (show (n : ℝ≥0∞) ∈ {m | 2⁻¹ ≤ P {ω | X ω ≤ m}} from hn.le)).trans_lt (ENNReal.natCast_lt_top n)

end Median

/-! ## The approximate metric, its normalizer and the charge -/

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `D_h^ε(x,y) = inf ∫_P e^{ξ h_t} |dz|`, `ε = 2^{-t}`, page 2, as a (continuous, hence) lower semicontinuous function. -/
def distE (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (ω : Ω) : LSC d :=
  ⟨fun p => plDist ξ (S.hcut pin ε ω) p.1 p.2, (continuous_plDist ξ (S.hcut pin ε ω).continuous).lowerSemicontinuous⟩

/-- `D_h^ε(A,B)` is a random variable, for all `A`, `B`. -/
theorem measurable_setDist_distE (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (A B : Set (Space d)) :
    Measurable fun ω => setDist (S.distE pin ξ ε ω) A B := by
  obtain ⟨t, hts, htc, hst⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (A ×ˢ B)).exists_countable_dense_subset
  have h : ∀ ω, setDist (S.distE pin ξ ε ω) A B = ⨅ p ∈ t, S.distE pin ξ ε ω p := fun ω => by
    rw [setDist_eq_iInf_prod]
    refine le_antisymm (le_iInf₂ fun p hp => iInf₂_le p (hts hp)) (le_iInf₂ fun p hp => ?_)
    have hcl : IsClosed {q : Space d × Space d | ⨅ p ∈ t, S.distE pin ξ ε ω p ≤ S.distE pin ξ ε ω q} :=
      isClosed_le continuous_const (continuous_plDist ξ (S.hcut pin ε ω).continuous)
    have hsub : t ⊆ {q : Space d × Space d | ⨅ p ∈ t, S.distE pin ξ ε ω p ≤ S.distE pin ξ ε ω q} :=
      fun q hq => by
        change ⨅ p ∈ t, (S.distE pin ξ ε ω : _ → ℝ≥0∞) p ≤ (S.distE pin ξ ε ω : _ → ℝ≥0∞) q
        exact iInf₂_le (f := fun p (_ : p ∈ t) => (S.distE pin ξ ε ω : _ → ℝ≥0∞) p) q hq
    exact closure_minimal hsub hcl (hst hp)
  simp only [h]
  refine Measurable.biInf t htc fun p _ => ?_
  have h2 : (fun ω => S.distE pin ξ ε ω p) =
      fun ω => ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ (S.hcut pin ε ω) univ p.1 p.2) :=
    funext fun ω => plDist_eq_ofReal ξ (S.hcut pin ε ω).continuous p.1 p.2
  rw [h2]
  exact ((HigherDimLFPP.measurable_lfppDistOn_continuousMap isOpen_univ ξ p.1 p.2).comp
    (S.measurable_hcut pin ε)).ennreal_ofReal

theorem setDist_distE_pos (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) {A B : Set (Space d)} (hA : IsCompact A)
    (hB : IsCompact B) (hAB : Disjoint A B) (ω : Ω) : 0 < setDist (S.distE pin ξ ε ω) A B := by
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · simp [setDist]
  rcases B.eq_empty_or_nonempty with rfl | hB'
  · simp [setDist]
  obtain ⟨x, hx, y, hy, h⟩ := exists_setDist_eq (S.distE pin ξ ε ω).2 hA hB hA' hB'
  rw [h]
  exact plDist_pos ξ (S.hcut pin ε ω).continuous fun hxy : x = y => Set.disjoint_left.1 hAB hx (hxy ▸ hy)

theorem setDist_distE_lt_top (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) {A B : Set (Space d)} (hA' : A.Nonempty)
    (hB' : B.Nonempty) (ω : Ω) : setDist (S.distE pin ξ ε ω) A B < ∞ := by
  obtain ⟨x, hx⟩ := hA'
  obtain ⟨y, hy⟩ := hB'
  exact (iInf₂_le_of_le x hx (iInf₂_le y hy)).trans_lt (plDist_lt_top ξ (S.hcut pin ε ω).continuous x y)

/-- `Med D_h^ε(A,B)` as a real number. For disjoint nonempty compact `A`, `B` the median is in `(0,∞)` (`medDist_pos`,
`ofReal_medDist`), so `toReal` loses nothing. -/
def medDist (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) (A B : Set (Space d)) : ℝ :=
  (lowerMed P fun ω => setDist (S.distE pin ξ ε ω) A B).toReal

theorem medDist_pos (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) {A B : Set (Space d)} (hA : IsCompact A)
    (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAB : Disjoint A B) : 0 < S.medDist pin ξ ε A B := by
  have := S.isProbabilityMeasure
  have hm := S.measurable_setDist_distE pin ξ ε A B
  exact ENNReal.toReal_pos (lowerMed_pos hm (ae_of_all _ (S.setDist_distE_pos pin ξ ε hA hB hAB))).ne'
    (lowerMed_lt_top (ae_of_all _ (S.setDist_distE_lt_top pin ξ ε hA' hB'))).ne

theorem ofReal_medDist (S : Setup K P) (pin : Pinning d) (ξ ε : ℝ) {A B : Set (Space d)} (hA' : A.Nonempty)
    (hB' : B.Nonempty) :
    ENNReal.ofReal (S.medDist pin ξ ε A B) = lowerMed P fun ω => setDist (S.distE pin ξ ε ω) A B := by
  have := S.isProbabilityMeasure
  exact ENNReal.ofReal_toReal (lowerMed_lt_top
    (ae_of_all _ (S.setDist_distE_lt_top pin ξ ε hA' hB'))).ne

/-- `𝔞_ε = Med T(D_h^ε)`, `T(D) = D(C_ρ, S_{2ρ})`, (1.2) on page 2. It is a positive real number for `ρ > 0` (`aeps_pos`). -/
def aeps (S : Setup K P) (pin : Pinning d) (ρ ξ ε : ℝ) : ℝ := S.medDist pin ξ ε (cbox 0 ρ) (lsph 0 (2 * ρ))

/-- **The charge** (1.2), page 2: `q = Q̃(ξ) = ξ^{-1} (1 + limsup_{ε ↓ 0} log 𝔞_ε / log(1/ε))`. The limsup is the one of the real
numbers; if the quotient were unbounded it would be the default value `0` and `q = 1/ξ > 0`, which the hypothesis `q ≤ 0` excludes.
Moreover `thmA_limit` says that the limsup is a limit, for all `ξ > 0`. The definition mentions the setup and the kernel; that `q` does
not depend on them is `thmA_kernel`. -/
def charge (S : Setup K P) (pin : Pinning d) (ρ ξ : ℝ) : ℝ :=
  1 / ξ * (1 + limsup (fun ε : ℝ => Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε)) (𝓝[>] 0))

/-- `𝔞_ε^{-1} D_h^ε` as a random lower semicontinuous function. -/
def scaledE (S : Setup K P) (pin : Pinning d) (ρ ξ ε : ℝ) (ω : Ω) : LSC d :=
  ⟨fun p => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * S.distE pin ξ ε ω p,
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (continuous_plDist ξ (S.hcut pin ε ω).continuous)).lowerSemicontinuous⟩

end Setup

/-! ## The reference annulus is not degenerate -/

theorem isCompact_cbox (z : Space d) (r : ℝ) : IsCompact (cbox z r) := HigherDimLFPP.Osc.isCompact_box z r

theorem isCompact_lsph (z : Space d) (r : ℝ) : IsCompact (lsph z r) := by
  refine (isCompact_cbox z r).of_isClosed_subset ?_ (lsph_subset_cbox z r)
  have : lsph z r = {x | (∀ i, |x i - z i| ≤ r) ∧ ∃ i, |x i - z i| = r} := by ext x; exact mem_lsph_iff
  rw [this]
  have hc : ∀ i, Continuous fun x : Space d => |x i - z i| := fun i => by fun_prop
  have h1 : IsClosed {x : Space d | ∀ i, |x i - z i| ≤ r} := by
    simp only [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (hc i) continuous_const
  have h2 : IsClosed {x : Space d | ∃ i, |x i - z i| = r} := by
    simp only [ofPred_exists]; exact isClosed_iUnion_of_finite fun i => isClosed_eq (hc i) continuous_const
  exact h1.inter h2

theorem disjoint_cbox_lsph {a b : ℝ} (hab : a < b) : Disjoint (cbox (0 : Space d) a) (lsph 0 b) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, hi⟩ := (mem_lsph_iff.1 hx').2
  exact absurd (hx i) (not_le.2 (hi ▸ hab))

theorem cbox_nonempty {a : ℝ} (ha : 0 ≤ a) : (cbox (0 : Space d) a).Nonempty := ⟨0, fun i => by simpa using ha⟩

theorem lsph_nonempty (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) : (lsph (0 : Space d) b).Nonempty :=
  ⟨_, add_smul_e₁_mem_lsph hd 0 hb⟩

/-- `0 < 𝔞_ε`: the normalizer is a positive real number, for every `ε`. -/
theorem Setup.aeps_pos [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (pin : Pinning d) {ρ : ℝ} (hρ : 0 < ρ) (ξ ε : ℝ) : 0 < S.aeps pin ρ ξ ε :=
  S.medDist_pos pin ξ ε (isCompact_cbox 0 ρ) (isCompact_lsph 0 (2 * ρ)) (cbox_nonempty hρ.le)
    (lsph_nonempty (Nat.pos_of_ne_zero (NeZero.ne d)) (by positivity)) (disjoint_cbox_lsph (by linarith))

/-- `T(D_h^ε)` has the lower median `𝔞_ε`. -/
theorem Setup.ofReal_aeps [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (pin : Pinning d) {ρ : ℝ} (hρ : 0 < ρ) (ξ ε : ℝ) :
    ENNReal.ofReal (S.aeps pin ρ ξ ε) = lowerMed P fun ω => crossT (S.distE pin ξ ε ω) ρ (2 * ρ) :=
  S.ofReal_medDist pin ξ ε (cbox_nonempty hρ.le) (lsph_nonempty (Nat.pos_of_ne_zero (NeZero.ne d)) (by positivity))

/-- "Trimming a path at its last inner and first outer hits gives the same cost as crossing the closed shell", page 2. -/
theorem crossT_plDist_eq_shell (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    crossT (fun p => plDist ξ f p.1 p.2) a b = weightedSetDistanceIn ξ f (cbox 0 b \ obox 0 a) (lsph 0 a) (lsph 0 b) := by
  rw [← closed_crossing_eq_shell ξ hf 0 hab, closed_crossing_eq_unrestricted ξ hf 0 hab]
  simp only [crossT, setDist, plDist_eq ξ hf, weightedSetDistanceIn, iInf_prod, iInf_subtype]

end NonposCharge
