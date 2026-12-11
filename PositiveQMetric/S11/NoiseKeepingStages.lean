import PositiveQMetric.S11.NoiseKeepingSource

/-!
# Rational stages, retained coordinates and the source noise model

SV-12.16's finite stages (Proposition 12.17, paper pp. 49–50) on the white-noise source model.

* `RatStage d`: finitely many rational polycube buffers `U_i` and a dyadic fine scale `b = 2^{-s}`;
  `stageRegion st j` are S12's fine footprints `fineBlockRegion` of the closed buffers (margin
  `δ = b`), with the complement at `j = none`. `StageValid st`: the footprints are separated
  (`2(R b + b) < Δ`).
* `srcNoise d`: the retained real noise coordinates (dense coordinates of every stage region's full
  restriction, and the encodings of every coarse correction); `srcFineVal p ε`: the retained fine
  coordinates `a_ε⁻¹ D^ε_{F_b + 𝒢_j}(u, v; V)`; `srcModel p ε : S11NoiseModel p`.
* `srcCoarse_eq_dec`: each coarse correction is read off the noise coordinates.
* `srcFineVal_ae`: each fine coordinate equals `a_ε⁻¹ D^ε_{h + (𝒢_j − G_b)}(u, v; V)` for the field
  `h` almost surely (perturbation identity).
* `stage_prelimit_independence`: for a valid stage and fine cutoffs, the blocks (block noise, block
  fine coordinates) are mutually independent and independent of the complementary noise.
* `stage_noise_rel`: all retained noise coordinates are a.s. a measurable function of a valid
  stage's block and complementary noise coordinates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont wnsComplete)

namespace PositiveQMetric.S11

open Assembly

variable (d : ℕ) [NeZero d]

/-! ### Stages and their regions -/

/-- Rational stage codes: finitely many rational polycube buffers and a dyadic scale index. -/
abbrev RatStage (d : ℕ) := Σ n : ℕ, (Fin n → RationalPolycube d) × ℕ

variable {d}

/-- The closed buffers of a stage. -/
def RatStage.K (st : RatStage d) (i : Fin st.1) : Set (Space d) := closure (st.2.1 i).openSet

/-- The fine scale of a stage. -/
def RatStage.b (st : RatStage d) : ℝ := (dyScale st.2.2).1

theorem RatStage.b_pos (st : RatStage d) : 0 < st.b := (dyScale st.2.2).2

/-- The fine footprints of a stage and the complementary region. -/
def stageRegion (st : RatStage d) : Option (Fin st.1) → Set (ℝ × Space d) :=
  fineBlockRegion st.K (srcR d) st.b st.b

/-- Separation of a stage's buffers relative to its fine scale. -/
def StageValid (st : RatStage d) : Prop :=
  ∃ Δ : ℝ, 2 * (srcR d * st.b + st.b) < Δ ∧
    ∀ i j, i ≠ j → ∀ x ∈ st.K i, ∀ y ∈ st.K j, Δ ≤ dist x y

theorem measurableSet_stageRegion (st : RatStage d) (j : Option (Fin st.1)) :
    MeasurableSet (stageRegion st j) := by
  have hfine : ∀ i, MeasurableSet (fineRegion (st.K i) (srcR d) st.b st.b) := fun i =>
    measurableSet_Ioo.prod isOpen_thickening.measurableSet
  rcases j with _ | i
  · exact (MeasurableSet.iUnion hfine).compl
  · exact hfine i

theorem stageRegion_pairwise (st : RatStage d) (hst : StageValid st) :
    Pairwise fun i j => Disjoint (stageRegion st i) (stageRegion st j) := by
  obtain ⟨Δ, hclear, hsep⟩ := hst
  exact pairwise_disjoint_fineBlockRegion st.K hclear hsep

theorem stageRegion_cover (st : RatStage d) : ⋃ j, stageRegion st j = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : x ∈ ⋃ i, fineRegion (st.K i) (srcR d) st.b st.b
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

variable (d)

/-- Dense coordinates of the full noise restriction to each stage region. -/
def stageCoord (st : RatStage d) (j : Option (Fin st.1)) : ℕ → supportedNoiseVectors (stageRegion st j) :=
  (exists_countable_full_noise_coordinates (srcW_spec d) (stageRegion st j)).choose

theorem stageCoord_spec (st : RatStage d) (j : Option (Fin st.1)) :
    wnsComplete (MeasurableSpace.comap (fullNoiseRestriction (srcW d) (stageRegion st j))
        MeasurableSpace.pi) srcP =
      wnsComplete (MeasurableSpace.comap (fun ω n => srcW d (stageCoord d st j n) ω)
        MeasurableSpace.pi) srcP :=
  (exists_countable_full_noise_coordinates (srcW_spec d) (stageRegion st j)).choose_spec

/-! ### Retained coordinates -/

/-- Index of the retained noise coordinates: stage-region coordinates and coarse encodings. -/
abbrev NIdx (d : ℕ) := (Σ st : RatStage d, Option (Fin st.1) × ℕ) ⊕ (ℕ × ℕ)

instance (d : ℕ) : Encodable (NIdx d) := Encodable.ofCountable _

/-- The value of a retained noise coordinate. -/
def srcNoiseVal : NIdx d → SrcΩ → ℝ
  | .inl ⟨st, j, k⟩ => srcW d (stageCoord d st j k)
  | .inr (s, m) => fun ω => coarseEnc (srcCoarse d s ω) m

theorem measurable_srcNoiseVal (i : NIdx d) : Measurable (srcNoiseVal d i) := by
  rcases i with ⟨st, j, k⟩ | ⟨s, m⟩
  · exact (srcW_spec d).measurable _
  · exact (measurable_pi_apply m).comp (measurable_coarseEnc.comp (srcCoarse_measurable d s))

/-- The retained noise coordinates, indexed by `ℕ` through an encoding. -/
def srcNoise (n : ℕ) (ω : SrcΩ) : ℝ :=
  (Encodable.decode (α := NIdx d) n).elim 0 fun i => srcNoiseVal d i ω

@[simp] theorem srcNoise_encode (i : NIdx d) (ω : SrcΩ) :
    srcNoise d (Encodable.encode i) ω = srcNoiseVal d i ω := by
  simp [srcNoise, Encodable.encodek]

theorem measurable_srcNoise (n : ℕ) : Measurable (srcNoise d n) := by
  unfold srcNoise
  cases Encodable.decode (α := NIdx d) n with
  | none => exact measurable_const
  | some i => exact measurable_srcNoiseVal d i

/-- The coarse-encoding block of scale `s` of a noise vector. -/
def encPart (s : ℕ) (y : ℕ → ℝ) : ℕ → ℝ := fun m => y (Encodable.encode (Sum.inr (s, m) : NIdx d))

theorem continuous_encPart (s : ℕ) : Continuous (encPart d s) :=
  continuous_pi fun _ => continuous_apply _

theorem srcCoarse_eq_dec (s : ℕ) (ω : SrcΩ) :
    srcCoarse d s ω = coarseDec d (encPart d s fun n => srcNoise d n ω) := by
  have : encPart d s (fun n => srcNoise d n ω) = coarseEnc (srcCoarse d s ω) := by
    funext m
    simp only [encPart, srcNoise_encode, srcNoiseVal]
  rw [this, coarseDec_enc]

/-- Index of the retained fine coordinates: scale, dense index, polycube, rational pair. -/
abbrev FIdx (d : ℕ) := ℕ × ℕ × RationalPolycube d × (Fin d → ℚ) × (Fin d → ℚ)

/-- The fine coordinate `a_ε⁻¹ D^ε_{F_b + 𝒢_j}(u, v; V)`. -/
def srcFineVal (p : Parameters) (ε : ℕ → Scale) (n : ℕ) (j : FIdx p.d) (ω : SrcΩ) : ℝ≥0∞ :=
  ENNReal.ofReal (a p (ε n))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ (ε n)
    (addFun (srcFine p.d j.1 ω) (coarseDense p.d j.2.1)) j.2.2.1.openSet
    (HigherDimLFPP.ratPt j.2.2.2.1) (HigherDimLFPP.ratPt j.2.2.2.2)

theorem measurable_srcFineVal (p : Parameters) (ε : ℕ → Scale) (n : ℕ) (j : FIdx p.d) :
    Measurable (srcFineVal p ε n j) :=
  (measurable_lfppDistanceIn_addFun (srcFine_isFineVersion p.d j.1).measurable measurable_const
    _ _ _ j.2.2.1.isOpen _ _).const_mul _

/-- **The source noise model.** -/
def srcModel (p : Parameters) (ε : ℕ → Scale) : S11NoiseModel p where
  ΩW := SrcΩ
  mΩW := inferInstance
  PW := srcP
  prob := inferInstance
  noise := srcNoise p.d
  measurable_noise := measurable_srcNoise p.d
  field := srcField p.d
  measurable_field := srcField_measurable p.d
  field_law := srcField_law p
  J := FIdx p.d
  countableJ := inferInstance
  fine := srcFineVal p ε
  measurable_fine := measurable_srcFineVal p ε

/-- The perturbed LFPP coordinate of a field and a coarse correction (coupling side). -/
def fineOf (p : Parameters) (ε : ℕ → Scale) (n : ℕ) (j : FIdx p.d) (h : Distribution p.d)
    (G : C(Space p.d, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (a p (ε n))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ (ε n)
    (addFun h (coarseDense p.d j.2.1 - G)) j.2.2.1.openSet
    (HigherDimLFPP.ratPt j.2.2.2.1) (HigherDimLFPP.ratPt j.2.2.2.2)

theorem measurable_fineOf (p : Parameters) (ε : ℕ → Scale) (n : ℕ) (j : FIdx p.d) :
    Measurable fun x : Distribution p.d × C(Space p.d, ℝ) => fineOf p ε n j x.1 x.2 :=
  (measurable_lfppDistanceIn_addFun measurable_fst
    (measurable_const.sub measurable_snd) _ _ _ j.2.2.1.isOpen _ _).const_mul _

/-- **Each fine coordinate is the perturbed coordinate of the field**, almost surely. -/
theorem srcFineVal_ae (p : Parameters) (ε : ℕ → Scale) (n : ℕ) (j : FIdx p.d) :
    ∀ᵐ ω ∂srcP, srcFineVal p ε n j ω =
      fineOf p ε n j (srcField p.d ω)
        (coarseDec p.d (encPart p.d j.1 fun m => srcNoise p.d m ω)) := by
  filter_upwards [srcField_decomposition p.d j.1] with ω hω
  rw [← srcCoarse_eq_dec, fineOf, lfppDistanceIn_addFun_sub _ _ _ hω]
  rfl

/-! ### Explicit-σ-field helpers (generic carrier, no instance clash) -/

theorem measurable_pi_explicit {Ω ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (m : MeasurableSpace Ω) {g : Ω → ∀ i, β i} (hg : ∀ i, Measurable[m] fun ω => g ω i) :
    Measurable[m] g := by
  let _ : MeasurableSpace Ω := m
  exact measurable_pi_iff.mpr hg

theorem measurable_prod_explicit {Ω β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (m : MeasurableSpace Ω) {f : Ω → β} {g : Ω → γ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω => (f ω, g ω) := by
  let _ : MeasurableSpace Ω := m
  exact hf.prodMk hg

theorem measurable_sub_explicit {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] fun ω => f ω - g ω := by
  let _ : MeasurableSpace Ω := m
  exact hf.sub hg

theorem measurable_const_mul_explicit {Ω : Type*} (m : MeasurableSpace Ω) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) (c : ℝ≥0∞) : Measurable[m] fun ω => c * f ω := by
  let _ : MeasurableSpace Ω := m
  exact hf.const_mul c

theorem measurable_coarseEnc_of_eval {Ω : Type*} (m : MeasurableSpace Ω) {G : Ω → C(Space d, ℝ)}
    (hG : ∀ x, Measurable[m] fun ω => G ω x) (n : ℕ) : Measurable[m] fun ω => coarseEnc (G ω) n := by
  let _ : MeasurableSpace Ω := m
  have : Measurable G := ContinuousMap.measurable_iff_eval.mpr hG
  exact (measurable_pi_apply n).comp (measurable_coarseEnc.comp this)

/-! ### Stage blocks -/

/-- The block-noise coordinates of buffer `i` of a stage. -/
def stageBx (st : RatStage d) (i : Fin st.1) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun k => y (Encodable.encode (Sum.inl ⟨st, some i, k⟩ : NIdx d))

/-- The complementary-noise coordinates of a stage. -/
def stageX0 (st : RatStage d) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun k => y (Encodable.encode (Sum.inl ⟨st, none, k⟩ : NIdx d))

/-- The fine coordinates of buffer `i`: polycubes inside its closure, at the stage's scale. -/
abbrev BlockIdx (st : RatStage d) (i : Fin st.1) :=
  {x : ℕ × RationalPolycube d × (Fin d → ℚ) × (Fin d → ℚ) // x.2.1.openSet ⊆ st.K i}

def stageBf (st : RatStage d) (i : Fin st.1) (y : FIdx d → ℝ≥0∞) : BlockIdx d st i → ℝ≥0∞ :=
  fun x => y (st.2.2, x.1)

theorem continuous_stageBx (st : RatStage d) (i : Fin st.1) : Continuous (stageBx d st i) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_stageX0 (st : RatStage d) : Continuous (stageX0 d st) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_stageBf (st : RatStage d) (i : Fin st.1) : Continuous (stageBf d st i) :=
  continuous_pi fun _ => continuous_apply _

variable {d}

/-- A mollifier support radius. -/
theorem exists_mollifier_radius (ρ : Mollifier d) :
    ∃ Rρ : ℝ, ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ := by
  obtain ⟨Rρ, hR⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_norm_le
  exact ⟨Rρ, hR⟩

/-- **Prelimit block independence** on the source model, for a valid stage and a cutoff below the
stage's margin. -/
theorem stage_prelimit_independence (p : Parameters) (ε : ℕ → Scale) (st : RatStage p.d)
    (hst : StageValid st) {Rρ : ℝ} (hRρ : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ)
    {n : ℕ} (hn : (ε n).1 * Rρ < st.b) :
    iIndepFun (fun i ω => (stageBx p.d st i (fun k => srcNoise p.d k ω),
        stageBf p.d st i (fun j => srcFineVal p ε n j ω))) srcP ∧
      IndepFun (fun ω i => (stageBx p.d st i (fun k => srcNoise p.d k ω),
        stageBf p.d st i (fun j => srcFineVal p ε n j ω)))
        (fun ω => stageX0 p.d st (fun k => srcNoise p.d k ω)) srcP := by
  obtain ⟨Δ, hclear, hsep⟩ := hst
  let σ : Option (Fin st.1) → MeasurableSpace SrcΩ := fun j =>
    noiseBlockSigma srcP (srcW p.d) (stageRegion st j)
  have hσle : ∀ j, σ j ≤ (inferInstance : MeasurableSpace SrcΩ) := fun j =>
    HigherDimLQGMetric.wnsComplete_le _ _
  have hσ : iIndep σ srcP := iIndep_fineBlockSigma (srcW_spec p.d) st.K hclear hsep
  -- noise coordinates of a region are measurable for its block σ-field
  have hnoise : ∀ (j : Option (Fin st.1)) (k : ℕ), Measurable[σ j] fun ω =>
      srcNoise p.d (Encodable.encode (Sum.inl ⟨st, j, k⟩ : NIdx p.d)) ω := by
    intro j k
    simp only [srcNoise_encode, srcNoiseVal]
    have h1 := measurable_comap_eval (fullNoiseRestriction (srcW p.d) (stageRegion st j))
      (stageCoord p.d st j k)
    exact h1.mono (HigherDimLQGMetric.le_wnsComplete
      (Measurable.of_eval fun (f : supportedNoiseVectors (stageRegion st j)) =>
        (srcW_spec p.d).measurable f.1).comap_le) le_rfl
  -- fine coordinates of a block
  have hfine : ∀ (i : Fin st.1) (x : BlockIdx p.d st i), Measurable[σ (some i)] fun ω =>
      srcFineVal p ε n (st.2.2, x.1) ω := by
    intro i x
    unfold srcFineVal
    apply measurable_const_mul_explicit
    exact IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer (srcFine_isFineVersion p.d st.2.2)
      (ε n) p.ρ (srcR_spec p.d) hRρ hn x.1.2.1.isOpen x.2 _ _ _ _
  refine prelimit_block_independence σ hσle hσ _ (fun i => ?_) _ ?_
  · refine measurable_prod_explicit _ ?_ ?_
    · exact measurable_pi_explicit _ fun k => hnoise (some i) k
    · exact measurable_pi_explicit _ fun x => hfine i x
  · exact measurable_pi_explicit _ fun k => hnoise none k

/-- **All retained noise coordinates are a.s. a measurable function of a valid stage's block and
complementary noise coordinates.** -/
theorem stage_noise_rel (st : RatStage d) (hst : StageValid st) :
    ∃ G : ((∀ i : Fin st.1, ℕ → ℝ) × (ℕ → ℝ)) → ℕ → ℝ, Measurable G ∧
      ∀ᵐ ω ∂srcP, (fun n => srcNoise d n ω) =
        G ((fun i => stageBx d st i (fun n => srcNoise d n ω)), stageX0 d st fun n => srcNoise d n ω) := by
  let X : SrcΩ → (∀ i : Fin st.1, ℕ → ℝ) × (ℕ → ℝ) := fun ω =>
    ((fun i => stageBx d st i (fun n => srcNoise d n ω)), stageX0 d st fun n => srcNoise d n ω)
  have hX : Measurable X :=
    (measurable_pi_iff.mpr fun i => (continuous_stageBx d st i).measurable.comp
      (measurable_pi_iff.mpr (measurable_srcNoise d))).prodMk
      ((continuous_stageX0 d st).measurable.comp (measurable_pi_iff.mpr (measurable_srcNoise d)))
  -- the region-indexed family is a measurable function of `X`
  let Φ : ((∀ i : Fin st.1, ℕ → ℝ) × (ℕ → ℝ)) → Option (Fin st.1) → ℕ → ℝ := fun x j =>
    j.elim x.2 x.1
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.mpr fun j => ?_
    rcases j with _ | i
    · exact measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst
  have hfam : (fun ω (j : Option (Fin st.1)) k => srcW d (stageCoord d st j k) ω) = Φ ∘ X := by
    funext ω j k
    rcases j with _ | i <;> simp [Φ, X, stageBx, stageX0, srcNoiseVal]
  have hle : MeasurableSpace.comap (fun ω (j : Option (Fin st.1)) k => srcW d (stageCoord d st j k) ω)
      MeasurableSpace.pi ≤ MeasurableSpace.comap X inferInstance := by
    rw [hfam]
    exact (hΦ.comp (comap_measurable X)).comap_le
  have hW : ∀ v : WhiteNoiseIndex d,
      Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP] (srcW d v) := fun v =>
    (measurable_noise_of_partition (srcW_spec d) (stageRegion st) (measurableSet_stageRegion st)
      (stageRegion_pairwise st hst) (stageRegion_cover st) (stageCoord d st)
      (stageCoord_spec d st) v).mono (noiseComplete_mono hle) le_rfl
  -- a real variable a.s. equal to a noise integral is measurable for the completed σ-field
  have hae : ∀ {Z : SrcΩ → ℝ} (v : WhiteNoiseIndex d), Measurable Z → Z =ᵐ[srcP] srcW d v →
      Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP] Z := fun v hZ hZv =>
    measurable_wnsComplete_idem
      (HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq hZ (hW v) hZv)
  have hH : Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP] (srcH d) :=
    measurable_distribution_of_pairings _ fun φ =>
      hae _ ((HigherDimLQGMetric.measurable_distOn_apply φ).comp (srcH_measurable d))
        (srcH_pairing d φ)
  have hpin : Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP]
      fun ω => S13.srcPin (srcH d) ω :=
    (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp hH
  have hcoarse : ∀ (s : ℕ) (x : Space d),
      Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP]
        fun ω => srcCoarse d s ω x := by
    intro s x
    have hY := hae _ (srcY_measurable d (dyScale s) x) (srcY_ae d (dyScale s) x)
    exact measurable_sub_explicit _ hY hpin
  have hZ : ∀ n, Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP]
      fun ω => srcNoise d n ω := by
    intro n
    unfold srcNoise
    cases Encodable.decode (α := NIdx d) n with
    | none => exact measurable_const
    | some i =>
      rcases i with ⟨st', j', k⟩ | ⟨s, m⟩
      · exact hW _
      · exact measurable_coarseEnc_of_eval d _ (hcoarse s) m
  exact exists_ae_eq_comp_of_wnsComplete hX hZ

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.srcCoarse_eq_dec
#print axioms PositiveQMetric.S11.srcFineVal_ae
#print axioms PositiveQMetric.S11.stage_prelimit_independence
#print axioms PositiveQMetric.S11.stage_noise_rel
