import PositiveQMetric.S15.CoreExcessProps
import PositiveQMetric.S15.ArmPassage
import PositiveQMetric.S14.Endpoint
import PositiveQMetric.S19.B_Inputs
import HigherDimLQGMetric.DGZ.NiceBoxShell
import HigherDimLQGMetric.DGZ.Functionals

/-!
# S19-SV132, pathwise part: (13.1) on one patch template from the intrinsic core excess

The patch templates of the shell mesh (`S19/ShellMeshB2.lean`) are the cubical annuli
`r ≤ |x − C|_∞ ≤ 2r` around an anchor `C`; their arms are the coded crossings of
`s19PatchCodes` (from one face to the other, in either direction, staying in the closed
annulus), and their buffers contain the closed cube `|x − C|_∞ ≤ 2r`.

This file proves, for every outcome and every lower semicontinuous metric `D`, the pathwise
clause of `S19.SV13_2CoreConnectionInput` with the core variable equal to S15's intrinsic core
excess of the annulus `cbox C (2r) \ obox C r` (hole `cbox C r`, outer set `obox C (2r)`):

* `s19sv_shortcut`: `S15.shortcut_of_localCoreExcess` without its hypothesis `Continuous D.val`
  (the Euclidean continuity of the constant-speed codes comes from the boundedness of the
  working set, `S14.continuousOn_ambient_of_bounded`);
* `s19sv_shortcut_img`: the same with the infimum over the two image sets and arms crossing in
  either direction (reversal keeps the image and the length);
* `s19sv_patch_pathwise`: the clause for two coded patch arms, buffered connection in any
  buffer containing `cbox C (2r)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S15

variable {d : ℕ}

/-! ## Cubes and the sup-distance -/

theorem s19sv_mem_cbox_iff (C x : Space d) {t : ℝ} (ht : 0 ≤ t) :
    x ∈ HigherDimLFPP.DGZ.cbox C t ↔ linfDist C x ≤ t := by
  unfold linfDist HigherDimLFPP.DGZ.cbox
  rw [pi_norm_le_iff_of_nonneg ht]
  simp only [mem_ofPred_eq, Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]

theorem s19sv_mem_obox_iff (C x : Space d) {t : ℝ} (ht : 0 < t) :
    x ∈ HigherDimLFPP.DGZ.obox C t ↔ linfDist C x < t := by
  unfold linfDist HigherDimLFPP.DGZ.obox
  rw [pi_norm_lt_iff ht]
  simp only [mem_ofPred_eq, Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]

/-! ## (13.1) with the intrinsic excess, for an LSC metric on a bounded working set -/

/-- **`shortcut_of_localCoreExcess` without `Continuous D.val`.** For an LSC metric and a bounded
working set `K ⊆ U`, for every pair of actual finite crossing arms in `K`, the `U`-constrained
connector cost is at most `ε (len A₁ + len A₂) + s · localCoreExcess`. -/
theorem s19sv_shortcut (D : LSCMetric (Space d)) {K U hole outer : Set (Space d)}
    (hKb : Bornology.IsBounded K) (hKU : K ⊆ U) {ε s : ℝ} (hs : 0 < s)
    {A₁ A₂ : ℝ → Space d} {a b c e : ℝ}
    (h₁ : D.toExtMetric.IsCurve A₁ a b) (h₂ : D.toExtMetric.IsCurve A₂ c e)
    (hf₁ : D.toExtMetric.len A₁ a b < ∞) (hf₂ : D.toExtMetric.len A₂ c e < ∞)
    (hK₁ : MapsTo A₁ (Icc a b) K) (hK₂ : MapsTo A₂ (Icc c e) K)
    (hs₁ : A₁ a ∈ hole) (ho₁ : A₁ b ∉ outer) (hs₂ : A₂ c ∈ hole) (ho₂ : A₂ e ∉ outer) :
    (⨅ (t : Icc a b) (t' : Icc c e),
        internalEDist (D.toExtMetric.pt '' U) (D.toExtMetric.pt (A₁ t))
          (D.toExtMetric.pt (A₂ t'))) ≤
      ENNReal.ofReal ε * (D.toExtMetric.len A₁ a b + D.toExtMetric.len A₂ c e) +
        ENNReal.ofReal s * localCoreExcess (localRho D.toExtMetric U) K hole outer ε s := by
  set E := D.toExtMetric with hEdef
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hKb
  -- constant-speed codes of the two arms
  have hcode : ∀ {A : ℝ → Space d} {a b : ℝ}, E.IsCurve A a b → E.len A a b < ∞ →
      MapsTo A (Icc a b) K → ∃ P : CurveCode d, P code0 = A a ∧ P code1 = A b ∧
        (∀ t, ∃ u ∈ Icc a b, P t = A u) ∧
        (∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
          localRho E U (P s) (P t) ≤ E.len A a b * ENNReal.ofReal (t - s)) := by
    intro A a b hA hfA hKA
    obtain ⟨Γ, hΓc, hΓlip, hΓ0, hΓ1, hΓmaps, -⟩ := exists_lipschitz_unit_code E hA hfA
    have hΓe : ContinuousOn Γ (Icc 0 1) := by
      refine S14.continuousOn_ambient_of_bounded D hΓc.2 (x := 0) (R := R₀) fun t ht => ?_
      obtain ⟨u, hu, hue⟩ := hΓmaps ht
      have : Γ t ∈ Metric.closedBall (0 : Space d) R₀ := by
        rw [← hue]; exact hR₀ (hKA hu)
      exact this
    refine ⟨⟨fun t => Γ t, hΓe.domRestrict⟩, hΓ0, hΓ1, fun t => ?_, fun s t hst => ?_⟩
    · obtain ⟨u, hu, hue⟩ := hΓmaps t.2
      exact ⟨u, hu, hue.symm⟩
    · have hY : MapsTo (E.pt ∘ Γ) (Icc (s : ℝ) t) (E.pt '' U) := by
        intro v hv
        obtain ⟨u, hu, hue⟩ := hΓmaps (Icc_subset_Icc s.2.1 t.2.2 hv)
        exact ⟨Γ v, by rw [← hue]; exact hKU (hKA hu), rfl⟩
      have h := internalEDist_le_of_lipschitzOn hst
        (hΓlip.mono (Icc_subset_Icc s.2.1 t.2.2)) hY
      rw [ENNReal.coe_toNNReal hfA.ne] at h
      exact h
  obtain ⟨P, hP0, hP1, hPimg, hPlip⟩ := hcode h₁ hf₁ hK₁
  obtain ⟨Q, hQ0, hQ1, hQimg, hQlip⟩ := hcode h₂ hf₂ hK₂
  -- a common natural speed bound
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.add_ne_top.mpr ⟨hf₁.ne, hf₂.ne⟩)
  have hlipM : ∀ (R : CurveCode d) (L : ℝ≥0∞), L ≤ E.len A₁ a b + E.len A₂ c e →
      (∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
        localRho E U (R s) (R t) ≤ L * ENNReal.ofReal (t - s)) → IsLipCode (localRho E U) M R := by
    intro R L hL hR s t
    have key : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
        localRho E U (R s) (R t) ≤ (M : ℝ≥0∞) * edist s t := by
      intro s t hst
      refine (hR s t hst).trans ?_
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_left (hL.trans hM.le) _
    rcases le_total (s : ℝ) t with hst | hts
    · exact key s t hst
    · change internalEDist (E.pt '' U) (E.pt (R s)) (E.pt (R t)) ≤ _
      rw [internalEDist_comm, edist_comm]
      exact key t s hts
  have hKP : ∀ t, P t ∈ K := fun t => by
    obtain ⟨u, hu, hue⟩ := hPimg t; rw [hue]; exact hK₁ hu
  have hKQ : ∀ t, Q t ∈ K := fun t => by
    obtain ⟨u, hu, hue⟩ := hQimg t; rw [hue]; exact hK₂ hu
  have hadm : AdmissiblePair (localRho E U) K hole outer ((P, Q), M) :=
    ⟨⟨hKP, by rw [hP0]; exact hs₁, by rw [hP1]; exact ho₁⟩,
      ⟨hKQ, by rw [hQ0]; exact hs₂, by rw [hQ1]; exact ho₂⟩,
      hlipM P _ le_self_add hPlip, hlipM Q _ le_add_self hQlip⟩
  have hle : coreExcessValue (localRho E U) K ε s P Q ≤
      localCoreExcess (localRho E U) K hole outer ε s :=
    le_iSup₂_of_le (f := fun (x : (CurveCode d × CurveCode d) × ℕ)
      (_ : AdmissiblePair (localRho E U) K hole outer x) =>
        coreExcessValue (localRho E U) K ε s x.1.1 x.1.2) ((P, Q), M) hadm le_rfl
  -- comparison of the two set distances and of the lengths
  have hdist : (⨅ (t : Icc a b) (t' : Icc c e),
      internalEDist (E.pt '' U) (E.pt (A₁ t)) (E.pt (A₂ t'))) ≤
        codeSetDist (localRho E U) K P Q := by
    refine le_iInf fun uv => ?_
    obtain ⟨u, hu, hue⟩ := hPimg uv.1
    obtain ⟨v, hv, hve⟩ := hQimg uv.2
    refine (iInf₂_le (f := fun (t : Icc a b) (t' : Icc c e) =>
      internalEDist (E.pt '' U) (E.pt (A₁ t)) (E.pt (A₂ t'))) ⟨u, hu⟩ ⟨v, hv⟩).trans ?_
    rw [← hue, ← hve]
    exact internal_le_constrainedSpeedInf E hKU _ _
  have hlenP : codeLen (localRho E U) P ≤ E.len A₁ a b := codeLen_le_of_speed hPlip
  have hlenQ : codeLen (localRho E U) Q ≤ E.len A₂ c e := codeLen_le_of_speed hQlip
  have hsne : ENNReal.ofReal s ≠ 0 := by simpa using hs
  calc (⨅ (t : Icc a b) (t' : Icc c e),
        internalEDist (E.pt '' U) (E.pt (A₁ t)) (E.pt (A₂ t')))
      ≤ codeSetDist (localRho E U) K P Q := hdist
    _ ≤ ENNReal.ofReal ε * (codeLen (localRho E U) P + codeLen (localRho E U) Q) +
        (codeSetDist (localRho E U) K P Q -
          ENNReal.ofReal ε * (codeLen (localRho E U) P + codeLen (localRho E U) Q)) :=
        le_add_tsub
    _ = ENNReal.ofReal ε * (codeLen (localRho E U) P + codeLen (localRho E U) Q) +
        ENNReal.ofReal s * coreExcessValue (localRho E U) K ε s P Q := by
        rw [coreExcessValue, ENNReal.mul_div_cancel hsne ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ε * (E.len A₁ a b + E.len A₂ c e) +
        ENNReal.ofReal s * localCoreExcess (localRho E U) K hole outer ε s := by
        gcongr

/-! ## Arms in either direction, infimum over the images -/

/-- An arm crossing in either direction has a reparametrization (the reversal, if needed) crossing
from `hole` to the complement of `outer`, with the same image and the same length. -/
theorem s19sv_orient (E : ExtMetric (Space d)) {hole outer : Set (Space d)} {A : ℝ → Space d}
    {a b : ℝ} (hA : E.IsCurve A a b)
    (hdir : (A a ∈ hole ∧ A b ∉ outer) ∨ (A b ∈ hole ∧ A a ∉ outer)) :
    ∃ A' : ℝ → Space d, E.IsCurve A' a b ∧ E.len A' a b = E.len A a b ∧
      A' '' Icc a b = A '' Icc a b ∧ A' a ∈ hole ∧ A' b ∉ outer := by
  rcases hdir with h | h
  · exact ⟨A, hA, rfl, rfl, h.1, h.2⟩
  · refine ⟨fun t => A (a + b - t), ⟨hA.1, ?_⟩, E.len_reverse A hA.1, ?_, ?_, ?_⟩
    · have hmaps : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact hA.2.comp (by fun_prop : Continuous fun t : ℝ => a + b - t).continuousOn hmaps
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨a + b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨a + b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          simp only [sub_sub_cancel]⟩
    · simp only [add_sub_cancel_left]; exact h.1
    · simp only [add_sub_cancel_right]; exact h.2

/-- **(13.1) with the intrinsic excess, over images, arms in either direction.** -/
theorem s19sv_shortcut_img (D : LSCMetric (Space d)) {K U hole outer : Set (Space d)}
    (hKb : Bornology.IsBounded K) (hKU : K ⊆ U) {ε s : ℝ} (hs : 0 < s)
    {A₁ A₂ : ℝ → Space d} {a b c e : ℝ}
    (h₁ : D.toExtMetric.IsCurve A₁ a b) (h₂ : D.toExtMetric.IsCurve A₂ c e)
    (hf₁ : D.toExtMetric.len A₁ a b < ∞) (hf₂ : D.toExtMetric.len A₂ c e < ∞)
    (hK₁ : MapsTo A₁ (Icc a b) K) (hK₂ : MapsTo A₂ (Icc c e) K)
    (hd₁ : (A₁ a ∈ hole ∧ A₁ b ∉ outer) ∨ (A₁ b ∈ hole ∧ A₁ a ∉ outer))
    (hd₂ : (A₂ c ∈ hole ∧ A₂ e ∉ outer) ∨ (A₂ e ∈ hole ∧ A₂ c ∉ outer)) :
    (⨅ x ∈ A₁ '' Icc a b, ⨅ y ∈ A₂ '' Icc c e,
        internalEDist (D.toExtMetric.pt '' U) (D.toExtMetric.pt x) (D.toExtMetric.pt y)) ≤
      ENNReal.ofReal ε * (D.toExtMetric.len A₁ a b + D.toExtMetric.len A₂ c e) +
        ENNReal.ofReal s * localCoreExcess (localRho D.toExtMetric U) K hole outer ε s := by
  set E := D.toExtMetric with hEdef
  obtain ⟨B₁, hB₁, hlen₁, himg₁, hh₁, ho₁⟩ := s19sv_orient E h₁ hd₁
  obtain ⟨B₂, hB₂, hlen₂, himg₂, hh₂, ho₂⟩ := s19sv_orient E h₂ hd₂
  have hKB₁ : MapsTo B₁ (Icc a b) K := by
    intro t ht
    have : B₁ t ∈ A₁ '' Icc a b := himg₁ ▸ mem_image_of_mem B₁ ht
    obtain ⟨u, hu, hue⟩ := this
    rw [← hue]; exact hK₁ hu
  have hKB₂ : MapsTo B₂ (Icc c e) K := by
    intro t ht
    have : B₂ t ∈ A₂ '' Icc c e := himg₂ ▸ mem_image_of_mem B₂ ht
    obtain ⟨u, hu, hue⟩ := this
    rw [← hue]; exact hK₂ hu
  have hmain := s19sv_shortcut D hKb hKU (ε := ε) hs hB₁ hB₂ (hlen₁ ▸ hf₁) (hlen₂ ▸ hf₂)
    hKB₁ hKB₂ hh₁ ho₁ hh₂ ho₂
  rw [hlen₁, hlen₂] at hmain
  refine le_trans ?_ hmain
  refine le_iInf fun t => le_iInf fun t' => ?_
  have hx : B₁ t ∈ A₁ '' Icc a b := himg₁ ▸ mem_image_of_mem B₁ t.2
  have hy : B₂ t' ∈ A₂ '' Icc c e := himg₂ ▸ mem_image_of_mem B₂ t'.2
  exact (biInf_le _ hx).trans (biInf_le _ hy)

/-! ## The patch templates -/

/-- The codes of the crossings of the cubical annulus `r ≤ |x − C|_∞ ≤ 2r`, from one face to the
other, in either direction (`s19PatchCodes` at centre `C` and radius `r`). -/
def s19svCodes (C : Space d) (r : ℝ) : Set C(unitInterval, Space d) :=
  {γ | ((linfDist C (γ 0) = r ∧ linfDist C (γ 1) = 2 * r) ∨
      (linfDist C (γ 0) = 2 * r ∧ linfDist C (γ 1) = r)) ∧
    ∀ t, r ≤ linfDist C (γ t) ∧ linfDist C (γ t) ≤ 2 * r}

/-- The patch annulus `cbox C (2r) \ obox C r`. -/
def s19svAnn (C : Space d) (r : ℝ) : Set (Space d) :=
  HigherDimLFPP.DGZ.cbox C (2 * r) \ HigherDimLFPP.DGZ.obox C r

theorem s19sv_ann_bounded (C : Space d) (r : ℝ) : Bornology.IsBounded (s19svAnn C r) := by
  have hc : IsCompact (HigherDimLFPP.DGZ.cbox C (2 * r)) := by
    exact HigherDimLQGMetric.DGZ.isCompact_cbox C (2 * r)
  exact hc.isBounded.subset sdiff_subset

/-- A coded patch arm is Euclidean continuous, stays in the closed annulus and crosses it. -/
theorem s19sv_codeArm_props {C : Space d} {r : ℝ} (hr : 0 < r) {A : ℝ → Space d} {a b : ℝ}
    (hA : S19.codeArm (s19svCodes C r) A a b) :
    MapsTo A (Icc a b) (s19svAnn C r) ∧
      ((A a ∈ HigherDimLFPP.DGZ.cbox C r ∧ A b ∉ HigherDimLFPP.DGZ.obox C (2 * r)) ∨
        (A b ∈ HigherDimLFPP.DGZ.cbox C r ∧ A a ∉ HigherDimLFPP.DGZ.obox C (2 * r))) := by
  obtain ⟨hab, hc, hend, hbd⟩ := hA
  have hcode : ∀ t : unitInterval, S19.affCode A hab.le hc t = A (a + (t : ℝ) * (b - a)) :=
    fun _ => rfl
  have h0 : S19.affCode A hab.le hc 0 = A a := by rw [hcode]; simp
  have h1 : S19.affCode A hab.le hc 1 = A b := by rw [hcode]; simp
  have hr2 : 0 < 2 * r := by linarith
  refine ⟨fun s hs => ?_, ?_⟩
  · have hba : 0 < b - a := sub_pos.mpr hab
    set t : ℝ := (s - a) / (b - a) with htdef
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hs.1]) hba.le
    have ht1 : t ≤ 1 := by rw [div_le_one hba]; linarith [hs.2]
    have hst : a + t * (b - a) = s := by rw [htdef]; field_simp; ring
    obtain ⟨hl, hu⟩ := hbd ⟨t, ht0, ht1⟩
    rw [hcode] at hl hu
    simp only at hl hu
    rw [hst] at hl hu
    refine ⟨(s19sv_mem_cbox_iff C _ hr2.le).mpr hu, fun hmem => ?_⟩
    have := (s19sv_mem_obox_iff C _ hr).mp hmem
    linarith
  · rw [h0, h1] at hend
    rcases hend with h | h
    · left
      refine ⟨(s19sv_mem_cbox_iff C _ hr.le).mpr h.1.le, fun hmem => ?_⟩
      have := (s19sv_mem_obox_iff C _ hr2).mp hmem
      linarith [h.2]
    · right
      refine ⟨(s19sv_mem_cbox_iff C _ hr.le).mpr h.2.le, fun hmem => ?_⟩
      have := (s19sv_mem_obox_iff C _ hr2).mp hmem
      linarith [h.1]

/-- **The pathwise clause of (13.1) on one patch template.** For an LSC metric `D`, two coded
crossings of the patch annulus with finite `D`-length, every buffer `buf ⊇ cbox C (2r)` and every
unit `s > 0`: the buffered connection between the arms is at most
`θ (len A₁ + len A₂) + s · core`, where `core` is S15's intrinsic core excess of the annulus in the
unit `s`. -/
theorem s19sv_patch_pathwise (D : LSCMetric (Space d)) {C : Space d} {r : ℝ} (hr : 0 < r)
    {buf : Set (Space d)} (hbuf : HigherDimLFPP.DGZ.cbox C (2 * r) ⊆ buf) (θ : ℝ) {s : ℝ}
    (hs : 0 < s) {A₁ A₂ : ℝ → Space d} {a₁ b₁ a₂ b₂ : ℝ}
    (hA₁ : S19.codeArm (s19svCodes C r) A₁ a₁ b₁) (hA₂ : S19.codeArm (s19svCodes C r) A₂ a₂ b₂)
    (hc₁ : D.toExtMetric.IsCurve A₁ a₁ b₁) (hc₂ : D.toExtMetric.IsCurve A₂ a₂ b₂)
    (hf₁ : D.toExtMetric.len A₁ a₁ b₁ < ∞) (hf₂ : D.toExtMetric.len A₂ a₂ b₂ < ∞) :
    S19.curvesInternal D.toExtMetric buf A₁ a₁ b₁ A₂ a₂ b₂ ≤
      ENNReal.ofReal θ * (D.toExtMetric.len A₁ a₁ b₁ + D.toExtMetric.len A₂ a₂ b₂) +
        ENNReal.ofReal s * localCoreExcess (localRho D.toExtMetric (s19svAnn C r))
          (s19svAnn C r) (HigherDimLFPP.DGZ.cbox C r) (HigherDimLFPP.DGZ.obox C (2 * r)) θ s := by
  set E := D.toExtMetric with hEdef
  obtain ⟨hK₁, hd₁⟩ := s19sv_codeArm_props hr hA₁
  obtain ⟨hK₂, hd₂⟩ := s19sv_codeArm_props hr hA₂
  have hmain := s19sv_shortcut_img D (s19sv_ann_bounded C r) (subset_refl _) (ε := θ) hs hc₁ hc₂
    hf₁ hf₂ hK₁ hK₂ hd₁ hd₂
  refine le_trans ?_ hmain
  have hKbuf : s19svAnn C r ⊆ buf := sdiff_subset.trans hbuf
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, ht₂, rfl⟩ := hy
  unfold S19.curvesInternal
  refine (biInf_le _ ht₁).trans ((biInf_le _ ht₂).trans ?_)
  have hx' : A₁ t₁ ∈ buf := hKbuf (hK₁ ht₁)
  have hy' : A₂ t₂ ∈ buf := hKbuf (hK₂ ht₂)
  unfold S19.pairInternal
  simp only [hx', hy', and_self, dite_true]
  exact internalEDist_anti (image_mono hKbuf) _ _

end PositiveQMetric
