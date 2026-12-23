import NonposCharge.Proofs.S09CorSta
import NonposCharge.Proofs.S09CorBnd

/-!
# Corollary 9.12 (`cor:certapprox`), part 4: the events `𝓑_j^ε`

The set of outcomes for which the band field is certified need not be measurable a priori. Its neighborhood of radius `1` for the distance of finitely many fields in `C(𝐀)` is measurable
(`measurableSet_near`), and by stability the label is still certified there, with a larger `Λ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cor

/-- Every neighborhood of radius `1` of a set of outcomes is measurable, whatever the set. -/
theorem measurableSet_near {Ω ι E : Type*} {m : MeasurableSpace Ω} [Fintype ι] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E} (hX : ∀ i, Measurable (X i)) (G : Set Ω) :
    MeasurableSet {ω | ∃ ω' ∈ G, ∀ i, dist (X i ω) (X i ω') < 1} := by
  have h1 : IsOpen (⋃ ω' ∈ G, Metric.ball (fun i => X i ω') (1 : ℝ)) := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have h2 : Measurable fun ω => fun i => X i ω := measurable_pi_iff.2 hX
  convert h2 h1.measurableSet using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_iUnion, Metric.mem_ball, dist_pi_lt_iff one_pos, exists_prop]

variable {d : ℕ}

theorem isCompact_annA : IsCompact (annA : Set (Space d)) := by
  refine (HigherDimLFPP.Osc.isCompact_box (0 : Space d) 16).diff ?_
  have : obox (0 : Space d) (1 / 16) = ⋂ i, {x : Space d | |x i - (0 : Space d) i| < 1 / 16} := by ext x; simp [obox]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

instance : CompactSpace (annA : Set (Space d)) := isCompact_iff_compactSpace.1 isCompact_annA

theorem measurable_of_pts {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → C((annA : Set (Space d)), ℝ)} (h : ∀ x, Measurable fun ω => f ω x) : Measurable f :=
  ContinuousMap.measurable_iff_eval.2 h

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The `σ`-algebra of Lemma 9.10 for the label `(z,j)`. -/
@[reducible] def sig (S : Setup K P) (c j : ℕ) (z : Space d) : MeasurableSpace Ω :=
  (⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
    (S.H (c : ℝ) ((j : ℝ) + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) Real.measurableSpace) ⊔
  ⨆ x ∈ cbox (0 : Space d) 17, MeasurableSpace.comap (S.H (c : ℝ) (j : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) Real.measurableSpace

theorem measurable_bf (S : Setup K P) (c j : ℕ) (z : Space d) {l : ℝ} (hl : 0 ≤ l) {x : Space d} (hx : x ∈ (annA : Set (Space d))) :
    Measurable[sig S c j z] (bf S c j z l x) := by
  have h1 : Measurable[sig S c j z] (S.H (c : ℝ) ((j : ℝ) + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) :=
    Measurable.of_comap_le (le_trans (le_iSup_of_le l (le_iSup_of_le hl (le_iSup₂ (f := fun (x : Space d) (_ : x ∈ (annA : Set (Space d))) =>
      MeasurableSpace.comap (S.H (c : ℝ) ((j : ℝ) + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) Real.measurableSpace) x hx))) le_sup_left)
  have h2 : Measurable[sig S c j z] (S.H (c : ℝ) (j : ℝ) z) := by
    have h0 : (0 : Space d) ∈ cbox (0 : Space d) 17 := Sta.self_mem_cbox 0 (by norm_num)
    have h3 : Measurable[sig S c j z] (S.H (c : ℝ) (j : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • (0 : Space d))) :=
      Measurable.of_comap_le (le_trans (le_iSup₂ (f := fun (x : Space d) (_ : x ∈ cbox (0 : Space d) 17) =>
        MeasurableSpace.comap (S.H (c : ℝ) (j : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) Real.measurableSpace) 0 h0) le_sup_right)
    rwa [smul_zero, add_zero] at h3
  exact Measurable.sub h1 h2

/-- The restriction of `Ĥ'_l` to `𝐀`. -/
def bfA (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (l : ℝ≥0) (ω : Ω) : C((annA : Set (Space d)), ℝ) := (bfC S h z l ω).restrict annA

theorem measurable_bfA (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (l : ℝ≥0) : Measurable[sig S c j z] (bfA S h z l) :=
  @measurable_of_pts _ _ (sig S c j z) _ fun x => measurable_bf S c j z l.2 x.2

theorem abs_of_dist (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (l : ℝ≥0) {ω ω' : Ω}
    (hd : dist (bfA S h z l ω) (bfA S h z l ω') < 1) {x : Space d} (hx : x ∈ (annA : Set (Space d))) :
    |bf S c j z l x ω - bf S c j z l x ω'| ≤ 1 := by
  have h1 := (ContinuousMap.dist_apply_le_dist (f := bfA S h z l ω) (g := bfA S h z l ω') ⟨x, hx⟩).trans hd.le
  rw [Real.dist_eq] at h1
  exact h1

/-- The complement of `𝓑_j^ε`. -/
theorem exists_event (S : Setup K P) (ξ : ℝ) {c j : ℕ} (h : c ≤ j) (z : Space d) (t : ℝ≥0) (L : ℕ) :
    ∃ A : Set Ω, MeasurableSet[sig S c j z] A ∧ good S ξ h z t L ⊆ A ∧ ∀ ω ∈ A, ∃ ω' ∈ good S ξ h z t L,
      (∀ i : ℕ, i ≤ ⌊t⌋₊ - j → ∀ x ∈ (annA : Set (Space d)), |bf S c j z i x ω - bf S c j z i x ω'| ≤ 1) ∧
      (∀ x ∈ (annA : Set (Space d)), |bf S c j z (t - j : ℝ≥0) x ω - bf S c j z (t - j : ℝ≥0) x ω'| ≤ 1) ∧
      ∀ i : ℕ, L ≤ i → ∀ x ∈ (annA : Set (Space d)), |bf S c j z i x ω| ≤ L * i := by
  let lev : Option (Fin (⌊t⌋₊ - j + 1)) → ℝ≥0 := fun o => o.elim (t - j) fun i => ((i : ℕ) : ℝ≥0)
  refine ⟨{ω | ∃ ω' ∈ good S ξ h z t L, ∀ o, dist (bfA S h z (lev o) ω) (bfA S h z (lev o) ω') < 1} ∩
    ⋂ (i : ℕ) (_ : L ≤ i), {ω | bfA S h z (i : ℝ≥0) ω ∈ Metric.closedBall 0 ((L : ℝ) * i)}, ?_, ?_, ?_⟩
  · refine @MeasurableSet.inter _ (sig S c j z) _ _ (@measurableSet_near _ _ _ (sig S c j z) _ _ _ _ _ _ (fun o => measurable_bfA S h z (lev o)) _) ?_
    refine @MeasurableSet.iInter _ _ (sig S c j z) _ _ fun i => @MeasurableSet.iInter _ _ (sig S c j z) _ _ fun _ => ?_
    exact measurable_bfA S h z i Metric.isClosed_closedBall.measurableSet
  · refine fun ω hω => ⟨⟨ω, hω, fun o => by rw [dist_self]; exact one_pos⟩, mem_iInter₂.2 fun i hi => ?_⟩
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, ContinuousMap.norm_le _ (by positivity)]
    intro x
    have h1 := Certified.bound hω i hi x x.2
    rw [Real.norm_eq_abs]
    simpa only [bfA, bfC, ContinuousMap.restrict_apply, ContinuousMap.coe_mk, NNReal.coe_natCast] using h1
  · rintro ω ⟨⟨ω', hω', hdist⟩, hb⟩
    refine ⟨ω', hω', fun i hi x hx => ?_, fun x hx => abs_of_dist S h z _ (hdist none) hx, fun i hi x hx => ?_⟩
    · have h1 := abs_of_dist S h z _ (hdist (some ⟨i, Nat.lt_succ_of_le hi⟩)) hx
      simpa only [lev, Option.elim, NNReal.coe_natCast] using h1
    · have h1 := mem_iInter₂.1 hb i hi
      rw [mem_ofPred_eq, mem_closedBall_zero_iff, ContinuousMap.norm_le _ (by positivity)] at h1
      have h2 := h1 ⟨x, hx⟩
      rw [Real.norm_eq_abs] at h2
      simpa only [bfA, bfC, ContinuousMap.restrict_apply, ContinuousMap.coe_mk, NNReal.coe_natCast] using h2

/-- The new `Λ`. -/
def lam' (ξ ε : ℝ) (L : ℕ) : ℕ := lvl ξ (2 * (1 + ε)) (lvl ξ (1 + ε) L)

theorem le_lam' {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (L : ℕ) : L ≤ lam' ξ ε L := by
  have h1 := add_le_lvl hξ (by linarith : (0 : ℝ) ≤ 1 + ε) L
  have h2 := add_le_lvl hξ (by linarith : (0 : ℝ) ≤ 2 * (1 + ε)) (lvl ξ (1 + ε) L)
  exact Nat.cast_le (α := ℝ) |>.1 (by rw [lam']; linarith)

/-- On such an event, if `‖g_j‖_* ≤ ε`, the label is certified. -/
theorem label_certified (hd : 3 ≤ d) (S : Setup K P) {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (b j : ℕ) (z : Space d) (t : ℝ≥0) (L : ℕ)
    (hjt : (j : ℝ≥0) ≤ t) {A : Set Ω}
    (hA : ∀ ω ∈ A, ∃ ω' ∈ good S ξ (Nat.sub_le j b) z t L,
      (∀ i : ℕ, i ≤ ⌊t⌋₊ - j → ∀ x ∈ (annA : Set (Space d)), |bf S (j - b) j z i x ω - bf S (j - b) j z i x ω'| ≤ 1) ∧
      (∀ x ∈ (annA : Set (Space d)), |bf S (j - b) j z (t - j : ℝ≥0) x ω - bf S (j - b) j z (t - j : ℝ≥0) x ω'| ≤ 1) ∧
      ∀ i : ℕ, L ≤ i → ∀ x ∈ (annA : Set (Space d)), |bf S (j - b) j z i x ω| ≤ L * i) :
    ∀ᵐ ω ∂P, ω ∈ A → starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal ε →
      LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) (lam' ξ ε L) ((⌊t⌋₊ - j : ℕ) : ℕ∞) z j := by
  filter_upwards [label_eq_bf hd S b z j t hjt] with ω hω hωA hstar
  obtain ⟨ω', hω', h1, h2, h3⟩ := hA ω hωA
  have hg : ∀ x ∈ (annA : Set (Space d)), |S.coarseIncr b z j ω x| ≤ ε := fun x hx => by
    have h4 : ENNReal.ofReal |S.coarseIncr b z j ω x| ≤ ENNReal.ofReal ε :=
      ((le_max_left _ _).trans (le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) =>
        max (ENNReal.ofReal |S.coarseIncr b z j ω x|) (ENNReal.ofReal ‖fderiv ℝ (S.coarseIncr b z j ω) x‖)) x (annA_subset hx))).trans hstar
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h4
  have hgc : Continuous (S.coarseIncr b z j ω) :=
    ((S.continuous_H (Nat.cast_nonneg _) ω).comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)).sub continuous_const
  let Φ : C(Space d, ℝ) := bfC S (Nat.sub_le j b) z (t - j) ω + ⟨_, hgc⟩
  have hM : 0 ≤ 1 + ε := by linarith
  have key : ∀ u v g : ℝ, |u - v| ≤ 1 → |g| ≤ ε → |u + g - v| ≤ 1 + ε := fun u v g h h' => by
    rw [show u + g - v = (u - v) + g by ring]; exact (abs_add_le _ _).trans (add_le_add h h')
  rw [LabelCertified, labelMet_dMet S ξ z j t ω Φ hω.2]
  refine certified_transfer hξ hM _ (fun x hx => key _ _ _ (h2 x hx) (hg x hx)) (fun i hi x hx => ?_) (fun i hi x hx => ?_) hω'
  · rw [hω.1]
    exact key _ _ _ (h1 i (Nat.cast_le.1 hi) x hx) (hg x hx)
  · rw [hω.1]
    exact (abs_add_le _ _).trans (add_le_add (h3 i hi x hx) ((hg x hx).trans (by linarith)))

end NonposCharge.Proofs.Cor
