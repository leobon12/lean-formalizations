import AlmostSureLFPP.SkelC3
import AlmostSureLFPP.ShjMol
import AlmostSureLFPP.ExpMedian
import AlmostSureLFPP.NzrFinite

/-!
# C0: the medians of the shell crossing are positive and locally bounded

* `med_mem`: if `L ≤ X ≤ H` off an event of outer probability `≤ 1/4`, the lower median is in `[L,H]`. No measurability.
* `exists_bound`: `|W.cut o (2^{-v})|` is bounded on `Q_R`, uniformly for `V₀ ≤ v ≤ V`, off probability `1/4`. (Same argument as `Bdi.tight_cut`, which is about `V₀ = 0`; here `V₀` is any real number, so the positivity at one `ε > 1` is included.)
* `cross_bounds`: with `|φ| ≤ B` on `Q_{2s}` the crossing cost is between `e^{∓|ψ|B}` times that of `φ = 0`.
* `main_a : StC0 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge TopologicalSpace
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mdn
open AlmostSureLFPP.Skel

/-! ### Medians and bounds in probability -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem quarter_lt_half : (4⁻¹ : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_lt_inv.2 (by norm_num)

omit [IsProbabilityMeasure P] in
theorem out_le {p q : Ω → Prop} {c : ℝ≥0∞} (hp : P {ω | ¬ p ω} ≤ c) (h : ∀ ω, p ω → q ω) : P {ω | ¬ q ω} ≤ c :=
  (measure_mono fun ω (hω : ¬ q ω) => show ¬ p ω from fun h' => hω (h ω h')).trans hp

/-- if `L ≤ X ≤ H` off an event of outer probability `≤ 1/4`, the lower median is in `[L,H]` -/
theorem med_mem {X : Ω → ℝ≥0∞} {L H : ℝ≥0∞} (h : P {ω | ¬ (L ≤ X ω ∧ X ω ≤ H)} ≤ 4⁻¹) : L ≤ lowerMed P X ∧ lowerMed P X ≤ H := by
  refine ⟨Exp.le_lowerMed (lt_of_le_of_lt ?_ quarter_lt_half), Exp.lowerMed_le (lt_of_le_of_lt ?_ quarter_lt_half)⟩
  · simpa only [not_le] using out_le h fun ω h' => h'.1
  · simpa only [not_le] using out_le h fun ω h' => h'.2

/-- an almost surely continuous random function on a compact separable space is bounded, off probability `1/4` -/
theorem exists_sup {K : Type*} [TopologicalSpace K] [CompactSpace K] [SeparableSpace K] {f : K → Ω → ℝ} (hm : ∀ k, Measurable (f k)) (hc : ∀ᵐ ω ∂P, Continuous fun k => f k ω) :
    ∃ B : ℝ, P {ω | ¬ ∀ k, |f k ω| ≤ B} ≤ 4⁻¹ := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨0, by simp⟩
  set X : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ, ENNReal.ofReal |f (denseSeq K n) ω| with hXd
  have hX : Measurable X := Measurable.iSup fun n => (_root_.continuous_abs.measurable.comp (hm _)).ennreal_ofReal
  have h1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ≥0∞) < X ω}) atTop (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hX).nullMeasurableSet) (fun m n hmn ω (hω : (n : ℝ≥0∞) < X ω) => (Nat.cast_le.2 hmn).trans_lt hω) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω}) = 0 := by
    refine measure_mono_null (t := {ω | ¬ Continuous fun k => f k ω}) (fun ω hω hc' => ?_) (ae_iff.1 hc)
    obtain ⟨M, hM⟩ := (isCompact_range (_root_.continuous_abs.comp hc')).bddAbove
    have h3 : X ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => ENNReal.ofReal_le_ofReal (hM (mem_range_self (denseSeq K n))))
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h3
    exact (mem_iInter.1 hω n).not_gt hn
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 4⁻¹))).exists
  refine ⟨n, (measure_mono_ae ?_).trans hn.le⟩
  filter_upwards [hc] with ω hω h3
  by_contra h4
  refine h3 fun k => ?_
  have h5 : IsClosed {k | |f k ω| ≤ n} := isClosed_le (_root_.continuous_abs.comp hω) continuous_const
  refine h5.closure_subset_iff.2 ?_ (denseRange_denseSeq K k)
  rintro _ ⟨m, rfl⟩
  refine (ENNReal.ofReal_le_ofReal_iff n.cast_nonneg).1 ((le_iSup (fun n : ℕ => ENNReal.ofReal |f (denseSeq K n) ω|) m).trans ?_)
  rw [ENNReal.ofReal_natCast]; exact not_lt.1 h4

end

/-! ### The cutoff fields -/

variable {d : ℕ}

theorem continuous_dep : Continuous dep :=
  Continuous.subtype_mk ((Real.continuous_const_rpow (by norm_num)).comp continuous_neg) _

theorem dep_anti {v V : ℝ} (h : V ≤ v) : (dep v).1 ≤ (dep V).1 := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

theorem cutT_dep {v V : ℝ} (hV : v ≤ V) : cutT (dep v).1 ≤ Real.toNNReal V := by
  have e : Real.logb 2 (1 / (dep v).1) = v := by rw [one_div, Real.logb_inv]; exact dpt_dep v
  rw [cutT, e]; exact Real.toNNReal_le_toNNReal hV

theorem abs_mollify_le (κ : Mollifier d) (ε : Scale) (F : C(Space d, ℝ)) (x : Space d) {B : ℝ} (h : ∀ w ∈ tsupport κ.1, |F (x - ε.1 • w)| ≤ B) : |mollify κ ε (ofCont F) x| ≤ B := by
  have h1 := Shj.abs_mollify_sub_le κ ε ε F 0 x (η := B) fun w hw => by simpa using h w hw
  have h2 : mollify κ ε (ofCont (0 : C(Space d, ℝ))) x = 0 := by rw [Shj.mollify_ofCont_eq]; simp
  rwa [h2, sub_zero] at h1

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem exists_sharp {K : NoiseKernel d} (S : Setup K P) (hS : HasJointSharpField S) (T : ℝ≥0) (R : ℝ) :
    ∃ B : ℝ, P {ω | ¬ ∀ t : ℝ≥0, t ≤ T → ∀ x ∈ cbox (0 : Space d) R, |S.sharp t ω x + S.Gp .sphere ω x| ≤ B} ≤ 4⁻¹ := by
  have : CompactSpace (Iic T) := isCompact_iff_compactSpace.1 (by rw [← Icc_bot]; exact isCompact_Icc)
  have : CompactSpace (cbox (0 : Space d) R) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  obtain ⟨B, h⟩ := exists_sup (P := P) (K := Iic T × cbox (0 : Space d) R) (f := fun k ω => S.sharp k.1 ω k.2 + S.Gp .sphere ω k.2)
    (fun k => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp k.1)) _).add ((ContinuousMap.measurable_iff_eval.1 (S.measurable_Gp .sphere)) _))
    (hS.mono fun ω hω => (hω.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).add ((S.Gp .sphere ω).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  exact ⟨B, out_le h fun ω h' t ht x hx => h' (⟨t, ht⟩, ⟨x, hx⟩)⟩

/-- **The cutoff fields are bounded on `Q_R`, uniformly in the depths `V₀ ≤ v ≤ V`, off probability `1/4`.** -/
theorem exists_bound (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (V₀ V R : ℝ) :
    ∃ B : ℝ, P {ω | ¬ ∀ v ∈ Icc V₀ V, ∀ x ∈ cbox (0 : Space d) R, |W.cut o (dep v) ω x| ≤ B} ≤ 4⁻¹ := by
  match W, o, ho with
  | .field h hh, some κ, _ =>
    have : CompactSpace (cbox (0 : Space d) R) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
    obtain ⟨B, h1⟩ := exists_sup (P := P) (K := Icc V₀ V × cbox (0 : Space d) R) (f := fun k ω => mollifiedField κ (dep k.1) (h ω) k.2)
      (fun k => (HigherDimLQGMetric.measurable_distOn_apply (mollifierTest κ (dep k.1) k.2)).comp hh.1.measurable)
      (ae_of_all _ fun ω => (ST.continuous_mollify_joint κ (h ω)).comp (((continuous_dep.comp (continuous_subtype_val.comp continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd)))
    exact ⟨B, out_le h1 fun ω h' v hv x hx => h' (⟨v, hv⟩, ⟨x, hx⟩)⟩
  | .noise _ K S hS, none, _ =>
    obtain ⟨B, h⟩ := exists_sharp S hS (Real.toNNReal V) R
    exact ⟨B, out_le h fun ω h' v hv x hx => h' _ (cutT_dep hv.2) x hx⟩
  | .noise _ K S hS, some κ, _ =>
    obtain ⟨r, hr, hκ⟩ := κ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
    obtain ⟨B, h⟩ := exists_sharp S hS (Real.toNNReal V) (R + (dep V₀).1 * r)
    refine ⟨B, out_le h fun ω h' v hv x hx => ?_⟩
    refine abs_mollify_le κ (dep v) _ x fun w hw => h' _ (cutT_dep hv.2) _ fun i => ?_
    have h1 := hx i
    have h2 : |((dep v).1 • w) i| ≤ (dep V₀).1 * r := (PiLp.norm_apply_le ((dep v).1 • w) i).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (dep v).2]
      exact mul_le_mul (dep_anti hv.1) (hκ w hw) (norm_nonneg _) (dep V₀).2.le)
    simp only [PiLp.zero_apply, sub_zero, PiLp.sub_apply] at h1 ⊢
    exact (abs_sub _ _).trans (by linarith)

/-! ### The crossing cost -/

omit [NeZero d] in
theorem cross_le_mul {ψ η s : ℝ} (hs : 0 < s) {f g : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) (2 * s), ψ * f x ≤ ψ * g x + η) :
    crossT (lfppDist ψ f) s (2 * s) ≤ ENNReal.ofReal (Real.exp η) * crossT (lfppDist ψ g) s (2 * s) := by
  have e : ∀ f : C(Space d, ℝ), crossT (lfppDist ψ f) s (2 * s) = weightedSetDistanceIn ψ f (cbox 0 (2 * s) \ obox 0 s) (lsph 0 s) (lsph 0 (2 * s)) := fun f => by
    rw [← crossT_plDist_eq_shell ψ f.continuous (by linarith)]
    exact congrArg (fun D => crossT D s (2 * s)) (funext fun p => ST.lfppDist_eq_polygonal ψ f.continuous p.1 p.2)
  rw [e f, e g, weightedSetDistanceIn, weightedSetDistanceIn, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun p => Nzr.weightedDistanceIn_le_mul (fun z hz => h z hz.1) _ _

/-- With `|φ| ≤ B` on `Q_{2s}` the crossing cost is in `[1/C, C]`; `C` depends on `d, ψ, s, B`. -/
theorem cross_bounds (ψ B : ℝ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ φ : C(Space d, ℝ), (∀ x ∈ cbox (0 : Space d) (2 * s), |φ x| ≤ B) →
    ENNReal.ofReal C⁻¹ ≤ crossT (lfppDist ψ φ) s (2 * s) ∧ crossT (lfppDist ψ φ) s (2 * s) ≤ ENNReal.ofReal C := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set c := crossT (lfppDist ψ (0 : C(Space d, ℝ))) s (2 * s) with hc
  have h0 : 0 < c := ST.setDist_lfppDist_pos ψ (0 : C(Space d, ℝ)).continuous (isCompact_cbox _ _) (isCompact_lsph _ _) (cbox_nonempty hs.le) (lsph_nonempty hd (by linarith)) (disjoint_cbox_lsph (by linarith))
  have h1 : c ≠ ∞ := by
    obtain ⟨x, hx⟩ := cbox_nonempty (d := d) hs.le
    obtain ⟨y, hy⟩ := lsph_nonempty (d := d) hd (by linarith : (0 : ℝ) ≤ 2 * s)
    exact ((iInf₂_le_of_le x hx (iInf₂_le y hy)).trans_lt (ST.lfppDist_lt_top ψ (0 : C(Space d, ℝ)).continuous (x, y))).ne
  have h2 : 0 < c.toReal := ENNReal.toReal_pos h0.ne' h1
  have he := Real.exp_pos (|ψ| * B)
  have hψ : ∀ (φ : C(Space d, ℝ)) (x : Space d), |φ x| ≤ B → |ψ * φ x| ≤ |ψ| * B := fun φ x h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  refine ⟨Real.exp (|ψ| * B) * (c.toReal + c.toReal⁻¹), by positivity, fun φ hφ => ⟨?_, ?_⟩⟩
  · have h3 := cross_le_mul (ψ := ψ) (η := |ψ| * B) hs (f := 0) (g := φ) fun x hx => by
      have := (abs_le.1 (hψ φ x (hφ x hx))).1
      simp only [ContinuousMap.zero_apply, mul_zero]; linarith
    rw [← hc, ← ENNReal.ofReal_toReal h1] at h3
    have h4 : ENNReal.ofReal (Real.exp (|ψ| * B) * (c.toReal + c.toReal⁻¹))⁻¹ ≤ ENNReal.ofReal (Real.exp (|ψ| * B))⁻¹ * ENNReal.ofReal c.toReal := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact inv_le_of_inv_le₀ h2 (by linarith)
    refine h4.trans ((mul_le_mul_right h3 _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ he.ne', ENNReal.ofReal_one, one_mul]
  · have h3 := cross_le_mul (ψ := ψ) (η := |ψ| * B) hs (f := φ) (g := 0) fun x hx => by
      have := (abs_le.1 (hψ φ x (hφ x hx))).2
      simp only [ContinuousMap.zero_apply, mul_zero]; linarith
    rw [← hc, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_mul he.le] at h3
    exact h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [inv_pos.2 h2]) he.le))

/-- the medians are bounded above and below on every bounded interval of depths, also of negative depths -/
theorem exists_med (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ : ℝ) {s : ℝ} (hs : 0 < s) (V₀ V : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Icc V₀ V, C⁻¹ ≤ W.med o ψ s (dep v) ∧ W.med o ψ s (dep v) ≤ C := by
  obtain ⟨B, hB⟩ := exists_bound W ho V₀ V (2 * s)
  obtain ⟨C, hC, H⟩ := cross_bounds (d := d) ψ B hs
  refine ⟨C, hC, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := med_mem (P := P) (X := fun ω => crossT (lfppDist ψ (W.cut o (dep v) ω)) s (2 * s)) (L := ENNReal.ofReal C⁻¹) (H := ENNReal.ofReal C)
    (out_le hB fun ω h' => H _ (h' v hv))
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (h2.trans_lt ENNReal.ofReal_lt_top).ne).1 h1, ENNReal.toReal_le_of_le_ofReal hC.le h2⟩

/-- **C0.** (`2 ≤ d` is not needed.) -/
theorem main_a (d : ℕ) [NeZero d] : StC0 d := fun _ ψ s hs _ _ _ _ W o _ ho =>
  ⟨fun ε => by
    obtain ⟨C, hC, H⟩ := exists_med W ho ψ hs (dpt ε) (dpt ε)
    have h := (H _ ⟨le_rfl, le_rfl⟩).1
    rw [dep_dpt] at h
    exact (inv_pos.2 hC).trans_le h, exists_med W ho ψ hs 0⟩

end AlmostSureLFPP.Mdn
