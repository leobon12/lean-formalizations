import PositiveQMetric.S14.BridgedSrcReplica
import PositiveQMetric.S14.BridgedStable
import PositiveQMetric.Bridges.IndepNoiseKeeping
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# INDEP-1's finding F9 discharged: complete multi-scale blocks on every source-model coupling

`SrcCompleteBlocksInput C` asks, for every finite family of rational annuli with disjoint
footprints, for Proposition 12.17's complete blocks in the limit: local noise of each annulus'
fine block region, the complementary noise, noise recovery and independence. The regions have
the annuli's own scales `2^{-(n_i+g)}` (multi-scale), while PR-SV-11's coupling retains noise
coordinates only for single-scale stages (INDEP-1 F9). No new coupling coordinates are needed:

* the retained coordinates determine the whole white noise (`exists_srcWhiteNoiseCoords`), so the
  local noise of any region is a measurable function `Z j` of them (real-encoded and bounded);
* on the source model the complete blocks of disjoint regions are independent
  (`model_blocks_indep`; Gaussian independence of disjoint restrictions) and the retained
  coordinates are recovered from the regions' noise (`src_noise_rel_of_white`);
* the coupling preserves the model's joint law at every index, its prelimit noise has one fixed
  law and converges almost surely, so `Z j` of it converges along a subsequence almost surely
  (`exists_subseq_tendsto_ae_comp_of_fixed_law`); independence passes to the limit
  (`iIndepFun_of_ae_tendsto`).

Main result: `srcCompleteBlocksInput_holds`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (wnsComplete)

/-! ### Recovery of the retained coordinates from any generating family -/

section Model

variable (d : ℕ) [NeZero d]

/-- If every white-noise value is measurable for the completion of `σ(X)`, the retained noise
coordinates are almost surely a measurable function of `X` (`stage_noise_rel`'s argument). -/
theorem src_noise_rel_of_white {β : Type*} [MeasurableSpace β] {X : SrcΩ → β} (hX : Measurable X)
    (hW : ∀ v : WhiteNoiseIndex d,
      Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP] (srcW d v)) :
    ∃ G : β → ℕ → ℝ, Measurable G ∧
      (fun ω n => srcNoise d n ω) =ᵐ[srcP] G ∘ X := by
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

end Model

/-! ### Regions of a family of rational annuli -/

section Regions

variable {p : Parameters}

/-- The fine scale of an annulus' block. -/
def blkScale (g : ℕ) (a : RatAnnulus p.d) : ℝ := (dyScale (a.2 + g)).1

/-- The spatial set of an annulus' block noise. -/
def blkSet (g : ℕ) (a : RatAnnulus p.d) : Set (Space p.d) :=
  thickening (srcR p.d * blkScale g a + (a.radius : ℝ) / 8) (annClosed a)

/-- The space-scale region of an annulus' block noise. -/
def blkRegion (g : ℕ) (a : RatAnnulus p.d) : Set (ℝ × Space p.d) :=
  Ioo 0 (blkScale g a) ×ˢ blkSet g a

/-- The regions of a family and (index `none`) the complementary region. -/
def famRegion (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) : Option (Fin n) → Set (ℝ × Space p.d)
  | some i => blkRegion g (κ i)
  | none => (⋃ i, blkRegion g (κ i))ᶜ

theorem blkSet_subset_footprint (g : ℕ) (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8)
    (a : RatAnnulus p.d) :
    blkSet g a ⊆ e24Footprint (e24WorkRegion p.d) (1 / 64) a.center a.radius := by
  apply thickening_subset_footprint
  unfold blkScale
  rw [dyScale_annulus]
  have hR := srcR_pos p.d
  have hr := a.radius.2
  have : srcR p.d * ((a.radius : ℝ) * (1 / 2 : ℝ) ^ g) ≤ (a.radius : ℝ) / 8 := by
    calc srcR p.d * ((a.radius : ℝ) * (1 / 2 : ℝ) ^ g)
        = (a.radius : ℝ) * (srcR p.d * (1 / 2 : ℝ) ^ g) := by ring
      _ ≤ (a.radius : ℝ) * (1 / 8) := mul_le_mul_of_nonneg_left hg hr.le
      _ = (a.radius : ℝ) / 8 := by ring
  linarith

theorem measurableSet_famRegion (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d)
    (j : Option (Fin n)) : MeasurableSet (famRegion g κ j) := by
  have h : ∀ i, MeasurableSet (blkRegion g (κ i)) := fun i =>
    measurableSet_Ioo.prod isOpen_thickening.measurableSet
  rcases j with _ | i
  · exact (MeasurableSet.iUnion h).compl
  · exact h i

theorem famRegion_pairwise (g : ℕ) (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {n : ℕ}
    (κ : Fin n → RatAnnulus p.d)
    (hdisj : Pairwise fun i j => Disjoint
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ i).center (κ i).radius)
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius)) :
    Pairwise fun i j => Disjoint (famRegion g κ i) (famRegion g κ j) := by
  have hb : Pairwise fun i j => Disjoint (blkRegion g (κ i)) (blkRegion g (κ j)) := by
    intro i j hij
    have hs := (hdisj hij).mono (blkSet_subset_footprint g hg (κ i))
      (blkSet_subset_footprint g hg (κ j))
    exact Set.disjoint_prod.mpr (Or.inr hs)
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact disjoint_compl_left.mono_right (subset_iUnion (fun i => blkRegion g (κ i)) j)
  · exact disjoint_compl_right.mono_left (subset_iUnion (fun i => blkRegion g (κ i)) i)
  · exact hb fun h => hij (congrArg some h)

theorem famRegion_cover (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) :
    ⋃ j, famRegion g κ j = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : x ∈ ⋃ i, blkRegion g (κ i)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

end Regions

/-! ### Local noise variables and the model's complete blocks -/

section Blocks

variable {p : Parameters} {ε : ℕ → Scale}

/-- A bounded real encoding of a coordinate sequence. -/
def realEnc (y : ℕ → ℝ) : ℝ := Real.arctan (embeddingReal (ℕ → ℝ) y)

theorem measurable_realEnc : Measurable realEnc :=
  Real.measurable_arctan.comp (measurable_embeddingReal _)

theorem abs_realEnc_le (y : ℕ → ℝ) : |realEnc y| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem exists_realDec : ∃ r : ℝ → (ℕ → ℝ), Measurable r ∧ ∀ y, r (realEnc y) = y := by
  obtain ⟨r0, hr0, hr0e⟩ := (measurableEmbedding_embeddingReal (ℕ → ℝ)).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  have htan : Measurable Real.tan := by
    have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact Real.measurable_sin.div Real.measurable_cos
  refine ⟨fun t => r0 (Real.tan t), hr0.comp htan, fun y => ?_⟩
  simp only [realEnc, Real.tan_arctan]
  exact congrFun hr0e y

/-- Dense coordinates of the noise restricted to a region of the family. -/
def famCoord (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    ℕ → supportedNoiseVectors (famRegion g κ j) :=
  (exists_countable_full_noise_coordinates (srcW_spec p.d) (famRegion g κ j)).choose

theorem famCoord_spec (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    wnsComplete (MeasurableSpace.comap (fullNoiseRestriction (srcW p.d) (famRegion g κ j))
        MeasurableSpace.pi) srcP =
      wnsComplete (MeasurableSpace.comap (fun ω n => srcW p.d (famCoord g κ j n) ω)
        MeasurableSpace.pi) srcP :=
  (exists_countable_full_noise_coordinates (srcW_spec p.d) (famRegion g κ j)).choose_spec

/-- The local noise of a region, read off the retained coordinates (real-encoded). -/
def famZ (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) (w : ℕ → ℝ) : ℝ :=
  realEnc fun k => srcWc p.d (famCoord g κ j k) w

theorem measurable_famZ (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    Measurable (famZ g κ j) :=
  measurable_realEnc.comp (measurable_pi_iff.mpr fun _ => measurable_srcWc p.d _)

/-- The fine block of an index of the family (`0` for the complementary index). -/
def famY (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n))
    (y : FIdx p.d → ℝ≥0∞) : FineBlockCode :=
  Option.elim j 0 fun i t => y (blkSel g (κ i) t)

theorem measurable_famY (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    Measurable (famY g κ j) := by
  rcases j with _ | i
  · exact measurable_const
  · exact measurable_pi_iff.mpr fun t => measurable_pi_apply _

theorem continuous_famY (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    Continuous (famY g κ j) := by
  rcases j with _ | i
  · exact continuous_const
  · exact continuous_pi fun t => continuous_apply _

theorem famZ_ae (g : ℕ) {n : ℕ} (κ : Fin n → RatAnnulus p.d) (j : Option (Fin n)) :
    (fun ω => famZ g κ j (fun n => srcNoise p.d n ω)) =ᵐ[srcP]
      fun ω => realEnc fun k => srcW p.d (famCoord g κ j k) ω := by
  filter_upwards [ae_all_iff.mpr fun k => srcWc_ae p.d (famCoord g κ j k : WhiteNoiseIndex p.d)]
    with ω hω
  simp only [famZ]
  congr 1
  funext k
  exact hω k

/-- **The model's complete blocks are independent** at every cutoff below the annuli's margins. -/
theorem model_blocks_indep (g : ℕ) (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {n : ℕ}
    (κ : Fin n → RatAnnulus p.d)
    (hdisj : Pairwise fun i j => Disjoint
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ i).center (κ i).radius)
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius))
    {Rρ : ℝ} (hRρ : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ) {m : ℕ}
    (hm : ∀ i, (ε m).1 * Rρ < ((κ i).radius : ℝ) / 8) :
    iIndepFun (fun j ω => (famZ g κ j (fun n => srcNoise p.d n ω),
      famY g κ j (fun jj => srcFineVal p ε m jj ω))) srcP := by
  let σ : Option (Fin n) → MeasurableSpace SrcΩ := fun j =>
    noiseBlockSigma srcP (srcW p.d) (famRegion g κ j)
  have hσ : iIndep σ srcP := HigherDimLQGMetric.iIndep_wnsComplete
    ((independent_full_noise_restrictions (srcW_spec p.d) (famRegion g κ)
      (famRegion_pairwise g hg κ hdisj)).iIndep)
  have hZ : ∀ j, Measurable[σ j] fun ω => famZ g κ j (fun n => srcNoise p.d n ω) := by
    intro j
    have hloc : Measurable[MeasurableSpace.comap (fullNoiseRestriction (srcW p.d) (famRegion g κ j))
        MeasurableSpace.pi] fun ω => realEnc fun k => srcW p.d (famCoord g κ j k) ω :=
      measurable_realEnc.comp (measurable_pi_explicit _ fun k =>
        measurable_comap_eval (fullNoiseRestriction (srcW p.d) (famRegion g κ j))
          (famCoord g κ j k))
    exact HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq
      ((measurable_famZ g κ j).comp (measurable_srcNoiseVec p.d)) hloc (famZ_ae g κ j)
  have hY : ∀ j, Measurable[σ j] fun ω => famY g κ j (fun jj => srcFineVal p ε m jj ω) := by
    rintro (_ | i)
    · exact @measurable_const _ _ _ (σ none) _
    · have h := measurable_pi_explicit
        (HigherDimLQGMetric.wnsSigma srcP (srcW p.d) (blkSet g (κ i)) (blkScale g (κ i)))
        (g := fun ω (t : ℕ) => srcFineVal p ε m (blkSel g (κ i) t) ω)
        fun t => blk_noise_local g (κ i) hRρ (hm i) t
      exact h
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hσ fun j => ?_
  exact (Measurable.prodMk (m := σ j) (hZ j) (hY j)).comap_le

/-- **The retained coordinates are recovered from the family's local noise**, on the model. -/
theorem model_noise_rel (g : ℕ) (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {n : ℕ}
    (κ : Fin n → RatAnnulus p.d)
    (hdisj : Pairwise fun i j => Disjoint
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ i).center (κ i).radius)
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius)) :
    ∃ G : (Option (Fin n) → ℝ) → ℕ → ℝ, Measurable G ∧
      ∀ᵐ ω ∂srcP, (fun n => srcNoise p.d n ω) =
        G fun j => famZ g κ j (fun n => srcNoise p.d n ω) := by
  obtain ⟨r, hr, hrz⟩ := exists_realDec
  let X : SrcΩ → Option (Fin n) → ℝ := fun ω j => realEnc fun k => srcW p.d (famCoord g κ j k) ω
  have hXm : Measurable X := measurable_pi_iff.mpr fun j => measurable_realEnc.comp
    (measurable_pi_iff.mpr fun _ => (srcW_spec p.d).measurable _)
  have hle : MeasurableSpace.comap (fun ω (j : Option (Fin n)) k => srcW p.d (famCoord g κ j k) ω)
      MeasurableSpace.pi ≤ MeasurableSpace.comap X inferInstance := by
    have hF : (fun ω (j : Option (Fin n)) k => srcW p.d (famCoord g κ j k) ω) =
        (fun x j => r (x j)) ∘ X := by
      funext ω j
      simp only [Function.comp_apply, X, hrz]
    rw [hF]
    exact ((measurable_pi_iff.mpr fun j => hr.comp (measurable_pi_apply j)).comp
      (comap_measurable X)).comap_le
  have hW : ∀ v : WhiteNoiseIndex p.d,
      Measurable[wnsComplete (MeasurableSpace.comap X inferInstance) srcP] (srcW p.d v) :=
    fun v => (measurable_noise_of_partition (srcW_spec p.d) (famRegion g κ)
      (measurableSet_famRegion g κ) (famRegion_pairwise g hg κ hdisj) (famRegion_cover g κ)
      (famCoord g κ) (famCoord_spec g κ) v).mono (noiseComplete_mono hle) le_rfl
  obtain ⟨G, hG, hrel⟩ := src_noise_rel_of_white p.d hXm hW
  refine ⟨G, hG, ?_⟩
  filter_upwards [hrel, ae_all_iff.mpr fun j => famZ_ae g κ j] with ω h1 h2
  exact h1.trans (congrArg G (funext fun j => (h2 j).symm))

end Blocks

/-! ### The limit on the coupling -/

section Coupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- **INDEP-1's finding F9 discharged**: Proposition 12.17's complete multi-scale blocks hold on
every noise-keeping coupling of the source model. -/
theorem srcCompleteBlocksInput_holds (C : SrcCoupling p ε I2 I8)
    (hε : Tendsto ε atTop smallScales) {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) :
    SrcCompleteBlocksInput C hε hg := by
  intro n κ hdisj
  classical
  -- cutoff margins
  obtain ⟨Rρ, hRρ⟩ := exists_mollifier_radius p.ρ
  set Rρ' := max Rρ 0 with hRρ'def
  have hRρ' : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ' :=
    fun z hz => (hRρ z hz).trans (le_max_left _ _)
  have hε0 : Tendsto (fun m => (ε m).1 * Rρ') atTop (𝓝 0) := by
    have := (tendsto_comap_iff.mp hε).mul_const Rρ'
    simpa using this
  have hsmall : ∀ᶠ m in atTop, ∀ i, (ε m).1 * Rρ' < ((κ i).radius : ℝ) / 8 :=
    eventually_all.mpr fun i => hε0.eventually (gt_mem_nhds (by
      have := (κ i).radius.2; positivity))
  -- laws of the prelimit noise
  have hlawk : ∀ k, C.P.map (C.noisek k) = C.P.map C.noiseLim := by
    intro k
    have h1 := congrArg (Measure.map Prod.fst) (C.joint_law k)
    rw [Measure.map_map measurable_fst ((C.measurable_noisek k).prodMk
        ((C.measurable_finek k).prodMk (C.toPairing.base.measurable_hk k))),
      Measure.map_map measurable_fst ((measurable_pi_iff.mpr (srcModel p ε).measurable_noise).prodMk
        ((measurable_pi_iff.mpr fun j => (srcModel p ε).measurable_fine _ j).prodMk
          (srcModel p ε).measurable_field))] at h1
    rw [C.noiseLim_law]
    exact h1
  have hlaw2 : ∀ k, C.P.map (fun x => (C.noisek k x, C.finek k x)) =
      srcP.map (fun ω => ((fun j => srcNoise p.d j ω), fun jj => srcFineVal p ε (C.φ k) jj ω)) := by
    intro k
    have hproj : Measurable fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d =>
        (t.1, t.2.1) := by fun_prop
    have hJ : Measurable fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x) :=
      (C.measurable_noisek k).prodMk ((C.measurable_finek k).prodMk (C.toPairing.base.measurable_hk k))
    have hM : Measurable fun ω => ((fun j => (srcModel p ε).noise j ω),
        (fun j => (srcModel p ε).fine (C.φ k) j ω), (srcModel p ε).field ω) :=
      (measurable_pi_iff.mpr (srcModel p ε).measurable_noise).prodMk
        ((measurable_pi_iff.mpr fun j => (srcModel p ε).measurable_fine _ j).prodMk
          (srcModel p ε).measurable_field)
    calc C.P.map (fun x => (C.noisek k x, C.finek k x))
        = (C.P.map fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x)).map
            (fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d => (t.1, t.2.1)) := by
          rw [Measure.map_map hproj hJ]; rfl
      _ = ((srcModel p ε).PW.map fun ω => ((fun j => (srcModel p ε).noise j ω),
            (fun j => (srcModel p ε).fine (C.φ k) j ω), (srcModel p ε).field ω)).map
            (fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d => (t.1, t.2.1)) := by
          rw [C.joint_law k]
      _ = _ := by rw [Measure.map_map hproj hM]; rfl
  -- independence at every index with a small cutoff
  have hindk : ∀ k, (∀ i, (ε (C.φ k)).1 * Rρ' < ((κ i).radius : ℝ) / 8) →
      iIndepFun (fun j x => (famZ g κ j (C.noisek k x), famY g κ j (C.finek k x))) C.P := by
    intro k hk
    exact Bridges.iIndepFun_of_map_eq (X := fun x => (C.noisek k x, C.finek k x))
      (X' := fun ω => ((fun j => srcNoise p.d j ω), fun jj => srcFineVal p ε (C.φ k) jj ω))
      ((C.measurable_noisek k).prodMk (C.measurable_finek k))
      ((measurable_srcNoiseVec p.d).prodMk
        (measurable_pi_iff.mpr fun jj => measurable_srcFineVal p ε _ jj)) (hlaw2 k)
      (fun j t => (famZ g κ j t.1, famY g κ j t.2))
      (fun j => ((measurable_famZ g κ j).comp measurable_fst).prodMk
        ((measurable_famY g κ j).comp measurable_snd))
      (model_blocks_indep g hg κ hdisj hRρ' hk)
  -- the local noise along a subsequence
  have hconvN : ∀ᵐ x ∂C.P, Tendsto (fun k => C.noisek k x) atTop (𝓝 (C.noiseLim x)) :=
    C.ae_tendsto_noise_fine.mono fun x h => h.1
  obtain ⟨ns, hns, hZconv⟩ := exists_subseq_tendsto_ae_comp_of_fixed_law
    (U := C.noisek) (Ulim := C.noiseLim) (fun k => C.measurable_noisek k) C.measurable_noiseLim
    hlawk hconvN (f := fun w (j : Option (Fin n)) => famZ g κ j w)
    (measurable_pi_iff.mpr fun j => measurable_famZ g κ j) (B := Real.pi / 2)
    (fun w => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      rw [Real.norm_eq_abs]; exact abs_realEnc_le _)
  have hB : iIndepFun (fun j x => (famZ g κ j (C.noiseLim x), famY g κ j (C.fineLim x))) C.P := by
    refine iIndepFun_of_ae_tendsto
      (Xn := fun t j x => (famZ g κ j (C.noisek (ns t) x), famY g κ j (C.finek (ns t) x)))
      (fun t j => ((measurable_famZ g κ j).comp (C.measurable_noisek _)).prodMk
        ((measurable_famY g κ j).comp (C.measurable_finek _)))
      (fun j => ((measurable_famZ g κ j).comp C.measurable_noiseLim).prodMk
        ((measurable_famY g κ j).comp C.measurable_fineLim)) ?_ ?_
    · have hφ : Tendsto (fun t => C.φ (ns t)) atTop atTop := (C.mono.comp hns).tendsto_atTop
      filter_upwards [hφ.eventually hsmall] with t ht
      exact hindk (ns t) ht
    · intro j
      filter_upwards [hZconv, C.ae_tendsto_noise_fine] with x hZ hNF
      exact (((continuous_apply j).tendsto _).comp hZ).prodMk_nhds
        (((continuous_famY g κ j).tendsto _).comp (hNF.2.comp hns.tendsto_atTop))
  -- the recovery map
  obtain ⟨G, hG, hrel⟩ := model_noise_rel g hg κ hdisj
  let Ψ : (Fin n → ℝ) × ℝ → (ℕ → ℝ) := fun x => G fun j => Option.elim j x.2 x.1
  have hΨ : Measurable Ψ := by
    refine hG.comp (measurable_pi_iff.mpr fun j => ?_)
    rcases j with _ | i
    · exact measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst
  have hΨZ : ∀ y : ℕ → ℝ, Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) =
      G fun j => famZ g κ j y := by
    intro y
    simp only [Ψ]
    congr 1
    funext j
    rcases j with _ | i <;> rfl
  refine ⟨fun i => famZ g κ (some i), famZ g κ none, Ψ, fun i => measurable_famZ g κ _,
    measurable_famZ g κ _, hΨ, ?_, ?_, ?_⟩
  · -- noise recovery in the limit
    have hm : Measurable fun y : ℕ → ℝ => Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) :=
      hΨ.comp ((measurable_pi_iff.mpr fun i => measurable_famZ g κ _).prodMk
        (measurable_famZ g κ _))
    have hR : MeasurableSet
        {y : ℕ → ℝ | Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) = y} :=
      measurableSet_eq_fun hm measurable_id
    refine C.ae_noiseLim hR ?_
    filter_upwards [hrel] with ω hω
    show Ψ _ = _
    rw [hΨZ]
    exact hω.symm
  · exact hB.precomp (Option.some_injective (Fin n))
  · let S : Finset (Option (Fin n)) := Finset.univ.map ⟨some, Option.some_injective _⟩
    let T : Finset (Option (Fin n)) := {none}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro j hj hjT
      simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.Embedding.coeFn_mk] at hj hjT
      obtain ⟨i, rfl⟩ := hj
      exact Option.some_ne_none i hjT
    have hmem : ∀ i : Fin n, some i ∈ S := fun i => by
      simp [S]
    have hmemT : none ∈ T := Finset.mem_singleton_self _
    have hIF := hB.indepFun_finset S T hST fun j =>
      ((measurable_famZ g κ j).comp C.measurable_noiseLim).prodMk
        ((measurable_famY g κ j).comp C.measurable_fineLim)
    let φS : ((i : S) → ℝ × FineBlockCode) → (Fin n → ℝ) × (Fin n → FineBlockCode) :=
      fun v => ((fun i => (v ⟨some i, hmem i⟩).1), fun i => (v ⟨some i, hmem i⟩).2)
    let φT : ((i : T) → ℝ × FineBlockCode) → ℝ := fun v => (v ⟨none, hmemT⟩).1
    have hφS : Measurable φS :=
      (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply _)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply _))
    have hφT : Measurable φT := measurable_fst.comp (measurable_pi_apply _)
    exact hIF.comp hφS hφT

end Coupling

/-! ### `I09SrcReplicaInput` with F9 discharged -/

section Final

variable {p : Parameters}

/-- The per-coupling inputs that remain after F9: SV-14.2 for the limit metric and SV-14.14 on
rational annuli of the replica space. -/
def I09SrcCouplingInputs' (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112 p ε)
    (I8 : S11Prop82 p ε) (C : SrcCoupling p ε I2 I8),
    S13.SV13_16Input C.P (i09CloseCode C) ∧
      FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1)

/-- **`I09SrcReplicaInput`** from XFER-1's bundle and the two remaining per-coupling inputs. -/
theorem i09SrcReplicaInput_of_bridged' (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : I09SrcCouplingInputs' p) : S15.I09SrcReplicaInput p := by
  obtain ⟨g, hg⟩ := exists_src_offset p.d
  intro ε hε I2 I8 C
  obtain ⟨hgerm, hfull⟩ := hin ε hε I2 I8 C
  exact i09ReplicaDenseInput_src p.dimension H hε C hg (srcCompleteBlocksInput_holds C hε hg)
    hgerm hfull

/-- **Interface I09** from XFER-1's bundle and the two remaining per-coupling inputs. -/
theorem i09_holds_src_bridged' (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (hin : I09SrcCouplingInputs' p) : FieldDeterminationStatement p :=
  S15.i09_holds_src p H (i09SrcReplicaInput_of_bridged' p H hin)

end Final

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.src_noise_rel_of_white
#print axioms PositiveQMetric.S14.famRegion_pairwise
#print axioms PositiveQMetric.S14.model_blocks_indep
#print axioms PositiveQMetric.S14.model_noise_rel
#print axioms PositiveQMetric.S14.srcCompleteBlocksInput_holds
#print axioms PositiveQMetric.S14.i09SrcReplicaInput_of_bridged'
#print axioms PositiveQMetric.S14.i09_holds_src_bridged'
