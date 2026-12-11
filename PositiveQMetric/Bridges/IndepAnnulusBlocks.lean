import PositiveQMetric.Bridges.IndepNoiseKeeping
import PositiveQMetric.Bridges.IndepFineIdentify
import PositiveQMetric.S11.NoiseKeepingStages
import PositiveQMetric.S14.BridgedDensity

/-!
# INDEP-1: per-annulus fine blocks on the noise-keeping coupling

Lemma 2.9's fine labels need **per-annulus** cutoffs `γ r_i`: the fine-noise regions
`(z_i + r_i U₀ + B) × (0, γ r_i]` are disjoint because their spatial parts are, "even though their
scale intervals overlap" (text line 612). PR-SV-11's stages carry one scale each, so they do not
cover these families. The noise-keeping coupling nevertheless retains the fine coordinates of the
source model at **every** dyadic scale (`FIdx = scale × dense index × polycube × rational pair`).

* `blkSel g a`: the block code of the rational annulus `a = (z, n)` (radius `r = 2^{-n}`) at scale
  `2^{-(n+g)}`. It holds all fine coordinates of polycubes whose closure lies in the working region
  `annRegion a = {r/2 < ‖x - z‖∞ < 3r}`, at every dense index and rational pair; other indices are
  replaced by the empty polycube.
* `blk_noise_local`: each block coordinate is measurable for the completed white noise on
  `thickening (R b + δ) (annClosed a) × (0, b]` (PR-SV-11's
  `IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer`, S12/F-0 locality).
* `thickening_subset_footprint`: for `R 2^{-g} ≤ 1/8` and `δ = r/8` that region lies in S14's
  footprint `e24Footprint (e24WorkRegion d) (1/64) z r`.
* `srcModel_blocks_indep`: for annuli with pairwise disjoint footprints, the model blocks are
  independent at all large cutoffs (`iIndepFun_of_noise_local`).
* `SrcCoupling.annulusBlocks`: the resulting `FineBlockLimit` on the coupling, via
  `fineBlockLimitOfNoiseCoupling`; its limit codes are the limiting fine coordinates
  (`annulusBlocks_Y`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal

namespace PositiveQMetric.Bridges

open Assembly S11 S14

variable {d : ℕ}

/-- Block coordinate indices: dense index, polycube, rational pair. -/
abbrev BlkIdx (d : ℕ) : Type := ℕ × RationalPolycube d × (Fin d → ℚ) × (Fin d → ℚ)

noncomputable instance : Encodable (BlkIdx d) := Encodable.ofCountable _

/-- The working region of a rational annulus (sup norm). -/
def annRegion (a : RatAnnulus d) : Set (Space d) :=
  {x | (a.radius : ℝ) / 2 < ‖WithLp.ofLp x - WithLp.ofLp a.center‖ ∧
    ‖WithLp.ofLp x - WithLp.ofLp a.center‖ < 3 * a.radius}

/-- Its closed version. -/
def annClosed (a : RatAnnulus d) : Set (Space d) :=
  {x | (a.radius : ℝ) / 2 ≤ ‖WithLp.ofLp x - WithLp.ofLp a.center‖ ∧
    ‖WithLp.ofLp x - WithLp.ofLp a.center‖ ≤ 3 * a.radius}

theorem annRegion_subset_annClosed (a : RatAnnulus d) : annRegion a ⊆ annClosed a :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem isClosed_annClosed (a : RatAnnulus d) : IsClosed (annClosed a) := by
  have hc : Continuous fun x : Space d => ‖WithLp.ofLp x - WithLp.ofLp a.center‖ :=
    continuous_norm.comp ((PiLp.continuous_ofLp 2 _).sub continuous_const)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

/-- The block code selection of a rational annulus at scale offset `g`. -/
def blkSel (g : ℕ) (a : RatAnnulus d) (m : ℕ) : FIdx d :=
  match (Encodable.decode m : Option (BlkIdx d)) with
  | some t => if closure t.2.1.openSet ⊆ annRegion a then (a.2 + g, t)
      else (a.2 + g, t.1, ∅, t.2.2)
  | none => (a.2 + g, 0, ∅, 0, 0)

theorem blkSel_encode (g : ℕ) (a : RatAnnulus d) (t : BlkIdx d)
    (ht : closure t.2.1.openSet ⊆ annRegion a) : blkSel g a (Encodable.encode t) = (a.2 + g, t) := by
  simp only [blkSel, Encodable.encodek, ht, ↓reduceIte]

/-- The polycube of every selected coordinate lies in the closed working region. -/
theorem blkSel_subset (g : ℕ) (a : RatAnnulus d) (m : ℕ) :
    (blkSel g a m).2.2.1.openSet ⊆ annClosed a ∧ (blkSel g a m).1 = a.2 + g := by
  unfold blkSel
  rcases (Encodable.decode m : Option (BlkIdx d)) with _ | t
  · simp [RationalPolycube.openSet]
  · simp only
    split_ifs with h
    · exact ⟨subset_closure.trans (h.trans (annRegion_subset_annClosed a)), rfl⟩
    · simp [RationalPolycube.openSet]

/-- The sup norm of the coordinates is at most the Euclidean norm. -/
theorem norm_ofLp_le (x : Space d) : ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => PiLp.norm_apply_le x i

/-- The cutoff region of a block lies in S14's footprint. -/
theorem thickening_subset_footprint (a : RatAnnulus d) {τ : ℝ} (hτ : τ ≤ (a.radius : ℝ) / 4) :
    thickening τ (annClosed a) ⊆
      e24Footprint (e24WorkRegion d) (1 / 64) a.center a.radius := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  set r : ℝ := (a.radius : ℝ) with hr
  have hr0 : 0 < r := a.radius.2
  have hxy' : ‖WithLp.ofLp x - WithLp.ofLp y‖ < r / 4 := by
    have h1 : ‖WithLp.ofLp x - WithLp.ofLp y‖ ≤ dist x y := by
      rw [dist_eq_norm, ← WithLp.ofLp_sub]
      exact norm_ofLp_le _
    linarith
  have h1 := norm_sub_le_norm_sub_add_norm_sub (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp a.center)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (WithLp.ofLp y) (WithLp.ofLp x) (WithLp.ofLp a.center)
  rw [norm_sub_rev (WithLp.ofLp y) (WithLp.ofLp x)] at h2
  have hlo : r / 4 < ‖WithLp.ofLp x - WithLp.ofLp a.center‖ := by linarith [hy.1]
  have hhi : ‖WithLp.ofLp x - WithLp.ofLp a.center‖ < 4 * r := by linarith [hy.2]
  refine ⟨r⁻¹ • (x - a.center), ⟨?_, ?_⟩, 0, by simp; positivity, ?_⟩
  · rw [WithLp.ofLp_smul, WithLp.ofLp_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0,
      ← div_eq_inv_mul, lt_div_iff₀ hr0]
    linarith
  · rw [WithLp.ofLp_smul, WithLp.ofLp_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0,
      ← div_eq_inv_mul, div_lt_iff₀ hr0]
    linarith
  · rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_zero, add_sub_cancel]

variable {p : Parameters} {ε : ℕ → Scale}

/-- **SV-12.16 locality of a block coordinate.** -/
theorem blk_noise_local (g : ℕ) (a : RatAnnulus p.d) {Rρ δ : ℝ}
    (hRρ : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ) {n : ℕ}
    (hcut : (ε n).1 * Rρ < δ) (m : ℕ) :
    Measurable[HigherDimLQGMetric.wnsSigma srcP (srcW p.d)
        (thickening (srcR p.d * (dyScale (a.2 + g)).1 + δ) (annClosed a)) (dyScale (a.2 + g)).1]
      (srcFineVal p ε n (blkSel g a m)) := by
  obtain ⟨hsub, hs⟩ := blkSel_subset g a m
  unfold srcFineVal
  apply measurable_const_mul_explicit
  rw [hs]
  exact IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer
    (srcFine_isFineVersion p.d (a.2 + g)) (ε n) p.ρ (srcR_spec p.d) hRρ hcut
    (blkSel g a m).2.2.1.isOpen hsub _ _ _ _

/-- The scale `2^{-(n+g)}` is `r 2^{-g}`. -/
theorem dyScale_annulus (g : ℕ) (a : RatAnnulus d) :
    (dyScale (a.2 + g)).1 = (a.radius : ℝ) * (1 / 2 : ℝ) ^ g := by
  change (1 / 2 : ℝ) ^ (a.2 + g) = (1 / 2 : ℝ) ^ a.2 * (1 / 2 : ℝ) ^ g
  rw [pow_add]

/-- **Model independence of per-annulus blocks.** -/
theorem srcModel_blocks_indep (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (M : ℕ) (κ : Fin M → RatAnnulus p.d)
    (hdisj : Pairwise fun j k =>
      Disjoint (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius)
        (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ k).center (κ k).radius)) :
    ∀ᶠ n in atTop, iIndepFun (fun j ω (m : ℕ) => srcFineVal p ε n (blkSel g (κ j) m) ω) srcP := by
  obtain ⟨Rρ, hRρ⟩ := exists_mollifier_radius p.ρ
  set Rρ' := max Rρ 0 with hRρ'def
  have hRρ' : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ' :=
    fun z hz => (hRρ z hz).trans (le_max_left _ _)
  have hε0 : Tendsto (fun n => (ε n).1 * Rρ') atTop (𝓝 0) := by
    have := (tendsto_comap_iff.mp hε).mul_const Rρ'
    simpa using this
  have hev : ∀ᶠ n in atTop, ∀ j, (ε n).1 * Rρ' < ((κ j).radius : ℝ) / 8 :=
    eventually_all.mpr fun j => hε0.eventually (gt_mem_nhds (by
      have := (κ j).radius.2; positivity))
  filter_upwards [hev] with n hn
  set S : Fin M → Set (HigherDimLFPP.Rd p.d) := fun j =>
    thickening (srcR p.d * (dyScale ((κ j).2 + g)).1 + ((κ j).radius : ℝ) / 8) (annClosed (κ j))
  have hSsub : ∀ j, S j ⊆ e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius := by
    intro j
    apply thickening_subset_footprint
    rw [dyScale_annulus]
    have hR := srcR_pos p.d
    have hr := (κ j).radius.2
    have : srcR p.d * (((κ j).radius : ℝ) * (1 / 2 : ℝ) ^ g) ≤ ((κ j).radius : ℝ) / 8 := by
      calc srcR p.d * (((κ j).radius : ℝ) * (1 / 2 : ℝ) ^ g)
          = ((κ j).radius : ℝ) * (srcR p.d * (1 / 2 : ℝ) ^ g) := by ring
        _ ≤ ((κ j).radius : ℝ) * (1 / 8) := mul_le_mul_of_nonneg_left hg hr.le
        _ = ((κ j).radius : ℝ) / 8 := by ring
    linarith
  have hS : Pairwise fun j k => Disjoint (S j) (S k) := fun j k hjk =>
    (hdisj hjk).mono (hSsub j) (hSsub k)
  refine iIndepFun_of_noise_local (srcW_spec p.d) S hS
    (fun j => (dyScale ((κ j).2 + g)).1)
    (fun j ω (m : ℕ) => srcFineVal p ε n (blkSel g (κ j) m) ω) fun j => ?_
  exact measurable_pi_explicit _ fun m => blk_noise_local g (κ j) hRρ' (hn j) m

/-- **Per-annulus fine blocks on the noise-keeping coupling.** -/
def SrcCoupling.annulusBlocks {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
    (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) :
    FineBlockLimit C.P
      (fun a : RatAnnulus p.d => e24Footprint (e24WorkRegion p.d) (1 / 64) a.center a.radius) :=
  fineBlockLimitOfNoiseCoupling C _ (blkSel g) fun M κ hdisj =>
    srcModel_blocks_indep hε hg M κ hdisj

theorem SrcCoupling.annulusBlocks_Y {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
    (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (a : RatAnnulus p.d) (x) (m : ℕ) :
    (SrcCoupling.annulusBlocks C hε hg).Y a x m = C.fineLim x (blkSel g a m) := rfl

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.thickening_subset_footprint
#print axioms PositiveQMetric.Bridges.blk_noise_local
#print axioms PositiveQMetric.Bridges.srcModel_blocks_indep
#print axioms PositiveQMetric.Bridges.SrcCoupling.annulusBlocks
