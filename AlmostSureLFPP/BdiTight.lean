import AlmostSureLFPP.SkelVocB
import AlmostSureLFPP.ShjMol
import NonposCharge.Defs.ABField

/-!
# B3b, part 1: tightness; the cutoff fields are bounded on bounded intervals of depths

* `Tight P E`: `P (E Λ)ᶜ` (outer measure) is small for `Λ` large.
* `tight_le`, `tight_ge`: an almost surely finite (positive) random variable is `≤ Λ` (`≥ 1/Λ`).
* `tight_sup`: an almost surely continuous random function on a compact space is bounded.
* `tight_cut`: `sup |W.cut o ε|` over a cube and over the depths `0 ≤ v ≤ V` is tight.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel

/-! ### Tightness -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- off an event of (outer) probability `≤ p` the event `E Λ` holds, for all large `Λ` -/
def Tight (P : Measure Ω) (E : ℝ → Set Ω) : Prop := ∀ p : ℝ, 0 < p → ∃ Λ₀ : ℝ, ∀ Λ, Λ₀ ≤ Λ → P (E Λ)ᶜ ≤ ENNReal.ofReal p

theorem Tight.mono_ae {E E' : ℝ → Set Ω} (h : Tight P E) (H : ∃ Λ₁ : ℝ, ∀ Λ, Λ₁ ≤ Λ → ∀ᵐ ω ∂P, ω ∈ E Λ → ω ∈ E' Λ) : Tight P E' := fun p hp => by
  obtain ⟨Λ₀, h0⟩ := h p hp
  obtain ⟨Λ₁, h1⟩ := H
  refine ⟨max Λ₀ Λ₁, fun Λ hΛ => (measure_mono_ae ?_).trans (h0 Λ ((le_max_left _ _).trans hΛ))⟩
  filter_upwards [h1 Λ ((le_max_right _ _).trans hΛ)] with ω hω h2 h3 using h2 (hω h3)

theorem Tight.inter {E E' : ℝ → Set Ω} (h : Tight P E) (h' : Tight P E') : Tight P fun Λ => E Λ ∩ E' Λ := fun p hp => by
  obtain ⟨Λ₀, h0⟩ := h (p / 2) (half_pos hp)
  obtain ⟨Λ₁, h1⟩ := h' (p / 2) (half_pos hp)
  refine ⟨max Λ₀ Λ₁, fun Λ hΛ => ?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add (h0 Λ ((le_max_left _ _).trans hΛ)) (h1 Λ ((le_max_right _ _).trans hΛ))).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le, add_halves]

theorem Tight.univ : Tight P fun _ => (Set.univ : Set Ω) := fun p _ => ⟨0, fun _ _ => by simp⟩

theorem Tight.ball {ι : Type*} {S : Set ι} (hS : S.Finite) {E : ι → ℝ → Set Ω} (h : ∀ i ∈ S, Tight P (E i)) : Tight P fun Λ => {ω | ∀ i ∈ S, ω ∈ E i Λ} := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using Tight.univ (P := P)
  | @insert a S _ _ ih =>
    have h1 := (h a (mem_insert _ _)).inter (ih fun i hi => h i (mem_insert_of_mem _ hi))
    refine h1.mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω i hi => ?_⟩
    rcases mem_insert_iff.1 hi with rfl | hi
    · exact hω.1
    · exact hω.2 i hi

variable [IsProbabilityMeasure P]

theorem tight_le {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (h : ∀ᵐ ω ∂P, X ω ≠ ∞) : Tight P fun Λ => {ω | X ω ≤ ENNReal.ofReal Λ} := fun p hp => by
  obtain ⟨Y, hY, hXY⟩ := hX
  have h1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ≥0∞) < Y ω}) atTop (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < Y ω}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hY).nullMeasurableSet) (fun m n hmn ω (hω : (n : ℝ≥0∞) < Y ω) => (Nat.cast_le.2 hmn).trans_lt hω) ⟨0, measure_ne_top _ _⟩
  have hY0 : P {ω | Y ω = ∞} = 0 := by
    have h3 : ∀ᵐ ω ∂P, Y ω ≠ ∞ := by filter_upwards [h, hXY] with ω h4 h5 h6 using h4 (h5.trans h6)
    simpa only [ne_eq, not_not] using ae_iff.1 h3
  have h2 : P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < Y ω}) = 0 := measure_mono_null (fun ω hω => by
    have h3 : Y ω = ∞ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact (mem_iInter.1 hω n).not_gt hn
    exact h3) hY0
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp))).exists
  refine ⟨n, fun Λ hΛ => (measure_mono_ae ?_).trans hn.le⟩
  filter_upwards [hXY] with ω h4 (h5 : ¬ X ω ≤ ENNReal.ofReal Λ)
  rw [← h4]
  refine lt_of_le_of_lt ?_ (not_le.1 h5)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hΛ

theorem tight_ge {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (h : ∀ᵐ ω ∂P, X ω ≠ 0) : Tight P fun Λ => {ω | ENNReal.ofReal Λ⁻¹ ≤ X ω} := by
  refine (tight_le hX.inv (h.mono fun ω hω => ENNReal.inv_ne_top.2 hω)).mono_ae ⟨1, fun Λ hΛ => ae_of_all _ fun ω (hω : (X ω)⁻¹ ≤ _) => ?_⟩
  change ENNReal.ofReal Λ⁻¹ ≤ X ω
  rw [ENNReal.ofReal_inv_of_pos (by linarith)]
  exact ENNReal.inv_le_iff_inv_le.1 hω

/-- an almost surely continuous random function on a compact separable space is bounded in probability -/
theorem tight_sup {K : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.SeparableSpace K] {f : K → Ω → ℝ} (hm : ∀ k, Measurable (f k)) (hc : ∀ᵐ ω ∂P, Continuous fun k => f k ω) :
    Tight P fun Λ => {ω | ∀ k, |f k ω| ≤ Λ} := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact Tight.univ.mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω _ k => (hK.false k).elim⟩
  have hX : Measurable fun ω => ⨆ n : ℕ, ENNReal.ofReal |f (TopologicalSpace.denseSeq K n) ω| := Measurable.iSup fun n => (_root_.continuous_abs.measurable.comp (hm _)).ennreal_ofReal
  refine (tight_le hX.aemeasurable ?_).mono_ae ⟨0, fun Λ hΛ => ?_⟩
  · filter_upwards [hc] with ω hω
    obtain ⟨M, hM⟩ := (isCompact_range (_root_.continuous_abs.comp hω)).bddAbove
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => ENNReal.ofReal_le_ofReal (hM (mem_range_self (TopologicalSpace.denseSeq K n))))
  · filter_upwards [hc] with ω hω (h1 : _ ≤ _) k
    have h2 : IsClosed {k | |f k ω| ≤ Λ} := isClosed_le (_root_.continuous_abs.comp hω) continuous_const
    exact h2.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact (ENNReal.ofReal_le_ofReal_iff hΛ).1 ((le_iSup (fun n : ℕ => ENNReal.ofReal |f (TopologicalSpace.denseSeq K n) ω|) n).trans h1)) (TopologicalSpace.denseRange_denseSeq K k)

end

/-! ### The cutoff fields -/

variable {d : ℕ}

theorem dep_le_one {v : ℝ} (hv : 0 ≤ v) : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

theorem continuous_dep : Continuous dep := by
  refine Continuous.subtype_mk ?_ _
  exact Real.continuous_const_rpow (by norm_num) |>.comp continuous_neg

theorem cutT_dep {v V : ℝ} (hV : v ≤ V) : cutT (dep v).1 ≤ Real.toNNReal V := by
  have e : Real.logb 2 (1 / (dep v).1) = v := by
    rw [one_div, Real.logb_inv]; exact dpt_dep v
  rw [cutT, e]; exact Real.toNNReal_le_toNNReal hV

theorem abs_mollify_le (κ : Mollifier d) (ε : Scale) (F : C(Space d, ℝ)) (x : Space d) {B : ℝ} (h : ∀ w ∈ tsupport κ.1, |F (x - ε.1 • w)| ≤ B) : |mollify κ ε (ofCont F) x| ≤ B := by
  have h1 := Shj.abs_mollify_sub_le κ ε ε F 0 x (η := B) fun w hw => by simpa using h w hw
  have h2 : mollify κ ε (ofCont (0 : C(Space d, ℝ))) x = 0 := by rw [Shj.mollify_ofCont_eq]; simp
  rwa [h2, sub_zero] at h1

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tight_sharp {K : NoiseKernel d} (S : Setup K P) (hS : HasJointSharpField S) (T : ℝ≥0) (R : ℝ) :
    Tight P fun Λ => {ω | ∀ t : ℝ≥0, t ≤ T → ∀ x ∈ cbox (0 : Space d) R, |S.sharp t ω x + S.Gp .sphere ω x| ≤ Λ} := by
  have : CompactSpace (Iic T) := isCompact_iff_compactSpace.1 (by rw [← Icc_bot]; exact isCompact_Icc)
  have : CompactSpace (cbox (0 : Space d) R) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  have h := tight_sup (P := P) (K := Iic T × cbox (0 : Space d) R) (f := fun k ω => S.sharp k.1 ω k.2 + S.Gp .sphere ω k.2)
    (fun k => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp k.1)) _).add ((ContinuousMap.measurable_iff_eval.1 (S.measurable_Gp .sphere)) _))
    (hS.mono fun ω hω => (hω.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).add ((S.Gp .sphere ω).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  exact h.mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω t ht x hx => hω (⟨t, ht⟩, ⟨x, hx⟩)⟩

omit [NeZero d] in
theorem tight_field (κ : Mollifier d) {h : Ω → Distribution d} (hh : Measurable h) (V R : ℝ) :
    Tight P fun Λ => {ω | ∀ v ∈ Icc 0 V, ∀ x ∈ cbox (0 : Space d) R, |mollifiedField κ (dep v) (h ω) x| ≤ Λ} := by
  have : CompactSpace (cbox (0 : Space d) R) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  have h := tight_sup (P := P) (K := Icc 0 V × cbox (0 : Space d) R) (f := fun k ω => mollifiedField κ (dep k.1) (h ω) k.2)
    (fun k => (HigherDimLQGMetric.measurable_distOn_apply (mollifierTest κ (dep k.1) k.2)).comp hh)
    (ae_of_all _ fun ω => (ST.continuous_mollify_joint κ (h ω)).comp (((continuous_dep.comp (continuous_subtype_val.comp continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd)))
  exact h.mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω v hv x hx => hω (⟨v, hv⟩, ⟨x, hx⟩)⟩

/-- **The cutoff fields are bounded in probability on `Q_R`, uniformly in the depths `0 ≤ v ≤ V`.** -/
theorem tight_cut (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (V R : ℝ) :
    Tight P fun Λ => {ω | ∀ v ∈ Icc 0 V, ∀ x ∈ cbox (0 : Space d) R, |W.cut o (dep v) ω x| ≤ Λ} := by
  match W, o, ho with
  | .field h hh, some κ, _ => exact tight_field κ hh.1.measurable V R
  | .noise _ K S hS, none, _ =>
    exact (tight_sharp S hS (Real.toNNReal V) R).mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω v hv x hx => hω _ (cutT_dep hv.2) x hx⟩
  | .noise _ K S hS, some κ, _ =>
    obtain ⟨r, hr, hκ⟩ := κ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
    refine (tight_sharp S hS (Real.toNNReal V) (R + r)).mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω v hv x hx => ?_⟩
    refine abs_mollify_le κ (dep v) _ x fun w hw => hω _ (cutT_dep hv.2) _ fun i => ?_
    have h1 := hx i
    have h2 : |((dep v).1 • w) i| ≤ r := (PiLp.norm_apply_le ((dep v).1 • w) i).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (dep v).2]
      exact (mul_le_of_le_one_left (norm_nonneg _) (dep_le_one hv.1)).trans (hκ w hw))
    simp only [PiLp.zero_apply, sub_zero, PiLp.sub_apply] at h1 ⊢
    exact (abs_sub _ _).trans (by linarith)

end AlmostSureLFPP.Bdi
