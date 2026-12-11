import PositiveQMetric.Interfaces.I11Close2
import PositiveQMetric.S18.AssemblySceneDataSw
import LQGMetric.Metric.InternalOps
import LQGMetric.Metric.WeylConcat
import PositiveQMetric.S14.BridgedReplica

/-!
# I11, round 4: SV-18's scene data and the radius-one occupation input

`i11_holds_close2` (`I11Close2.lean`) takes XFER-1's bundle and `I11Close2Inputs`. This
file changes two of the per-pair inputs.

* **SV-18.23's predecessors** (`I11SuppressionPredecessorsInput`). They now come from
  PR-SV-18's own *scene data*. These are `S18SceneDataSw` (SV-18.3 menus, SV-18.14–.21
  scenes, grids, output events, constants) and the SV-18.10–.12 trial-radius transport,
  through `i11_suppressionPredecessors_of_scenes_sw` (`S18/AssemblySceneDataSw.lean`).
  The positivity `0 < C(D,E)` it needs comes from Corollary 13.9 inside the proof.
  Producer of the scene data: PR-SV-18 (run c4).
* **Lemma 13.13's occupation quantile at every radius** (`I11ParentOccupationInput`). As
  for SV-13.3's crossing quantile (`I11Close2.lean`), the radius-`R` event of `E` in the
  unit `c_R e^{ξ h_R(0)}` is the radius-one event of the rescaled canonical rule
  `E^{(R)}` at `T_R h`, with time scaled by that unit. This is the deterministic
  transport `i11_parentOccupation_of_dilation` of S18's `ParentOccupation` under the
  dilation `x ↦ Rx` and the metric scaling. The input becomes the **profile-free,
  radius-one** statement `I11UniformOccupationInput`: Lemma 13.13 at a fixed scale,
  quantiled uniformly over the canonical `PreStrong` rules (owner PR-SV-15). No
  radius-one producer has landed: S15's `bridged_lemma_13_13_ae` is almost sure with a
  random constant, conditional on named §10/§12 inputs.

The equivalence lemmas `i11_edist_equiv_symm`, `i11_len_equiv`, `i11_continuousOn_equiv`
and `i11_internal_equiv` copy IF-15's `i15_*` lemmas (`I15Translation.lean`, uncommitted
at the time of writing) under local names.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

variable {d : ℕ}

/-! ## Transport of curves, lengths and internal metrics along a scaled equivalence -/

theorem i11_edist_equiv_symm (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y)) (x y : A.Space) :
    edist (A'.pt (e.symm (A.val x))) (A'.pt (e.symm (A.val y))) =
      ENNReal.ofReal l⁻¹ * edist x y := by
  change A' (e.symm (A.val x), e.symm (A.val y)) = ENNReal.ofReal l⁻¹ * A (A.val x, A.val y)
  have h := hA (e.symm (A.val x)) (e.symm (A.val y))
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

theorem i11_len_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hst : s ≤ t) :
    A'.len (fun τ => e.symm (f (l * τ))) s t = ENNReal.ofReal l⁻¹ * A.len f (l * s) (l * t) := by
  unfold ExtMetric.len
  have h1 : (A'.pt ∘ fun τ => e.symm (f (l * τ))) =
      (fun x : A.Space => A'.pt (e.symm (A.val x))) ∘ ((A.pt ∘ f) ∘ fun τ => l * τ) := rfl
  rw [h1, curveLength_comp_of_edist_eq (i11_edist_equiv_symm A A' e hl hA),
    curveLength_comp_of_continuousOn_monotoneOn (A.pt ∘ f) (φ := fun τ => l * τ) hst
      (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hl.le)]

theorem i11_continuousOn_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hf : ContinuousOn (A.pt ∘ f) (Icc (l * s) (l * t))) :
    ContinuousOn (A'.pt ∘ fun τ => e.symm (f (l * τ))) (Icc s t) := by
  have hlip : LipschitzWith (Real.toNNReal l⁻¹)
      (fun x : A.Space => A'.pt (e.symm (A.val x))) := fun x y =>
    (i11_edist_equiv_symm A A' e hl hA x y).le
  have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc s t) (Icc (l * s) (l * t)) :=
    fun τ hτ => ⟨mul_le_mul_of_nonneg_left hτ.1 hl.le, mul_le_mul_of_nonneg_left hτ.2 hl.le⟩
  exact hlip.continuous.comp_continuousOn
    (hf.comp (show Continuous fun τ : ℝ => l * τ from
      continuous_const.mul continuous_id).continuousOn hmaps)

theorem i11_internal_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (K : Set (Space d)) (x y : Space d) :
    internalEDist (A.pt '' (e '' K)) (A.pt (e x)) (A.pt (e y)) =
      ENNReal.ofReal l * internalEDist (A'.pt '' K) (A'.pt x) (A'.pt y) := by
  let e' : A'.Space ≃ A.Space := e
  have he : ∀ a b, edist (e' a) (e' b) = ENNReal.ofReal l * edist a b := fun a b => hA a b
  have key := internalEDist_image_of_edist_eq e' (ENNReal.ofReal_pos.mpr hl).ne'
    ENNReal.ofReal_ne_top he (A'.pt '' K) (A'.pt x) (A'.pt y)
  have himage : e' '' (A'.pt '' K) = A.pt '' (e '' K) := by
    rw [image_image, image_image]
    rfl
  rw [himage] at key
  exact key

/-! ## The dilation `x ↦ Rx` -/

/-- The dilation by `R ≠ 0` as an equivalence of `Space d`. -/
def i11Dil (R : ℝ) (hR : R ≠ 0) : Space d ≃ Space d where
  toFun x := R • x
  invFun x := R⁻¹ • x
  left_inv x := by simp only [smul_smul, inv_mul_cancel₀ hR, one_smul]
  right_inv x := by simp only [smul_smul, mul_inv_cancel₀ hR, one_smul]

theorem i11_dil_apply (R : ℝ) (hR : R ≠ 0) (x : Space d) : i11Dil R hR x = R • x := rfl

theorem i11_dil_symm_apply (R : ℝ) (hR : R ≠ 0) (x : Space d) :
    (i11Dil R hR).symm x = R⁻¹ • x := rfl

theorem i11_cubicalRadius_inv_smul {R : ℝ} (hR : 0 < R) (x : Space d) :
    cubicalRadius (R⁻¹ • x - 0) = R⁻¹ * cubicalRadius (x - 0) := by
  rw [sub_zero, sub_zero, i11_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR)]

theorem i11_mem_capped_one {R : ℝ} (hR : 0 < R) {x : Space d}
    (hx : x ∈ cappedConstraint (0 : Space d) R) :
    R⁻¹ • x ∈ cappedConstraint (0 : Space d) 1 := by
  obtain ⟨h1, h2⟩ := hx
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  refine ⟨?_, ?_⟩
  · rw [i11_cubicalRadius_inv_smul hR]
    calc (1 : ℝ) / 4 = R⁻¹ * (R / 4) := by field_simp
      _ ≤ R⁻¹ * cubicalRadius (x - 0) := mul_le_mul_of_nonneg_left h1 hRi.le
  · rw [i11_cubicalRadius_inv_smul hR]
    calc R⁻¹ * cubicalRadius (x - 0) ≤ R⁻¹ * (4 * R) := mul_le_mul_of_nonneg_left h2 hRi.le
      _ = 4 * 1 := by field_simp

theorem i11_dil_image_capped {R : ℝ} (hR : 0 < R) :
    (i11Dil R hR.ne') '' cappedConstraint (0 : Space d) 1 = cappedConstraint (0 : Space d) R := by
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    rw [i11_dil_apply]
    refine ⟨?_, ?_⟩
    · rw [sub_zero, i11_cubicalRadius_smul, abs_of_pos hR]
      rw [sub_zero] at h1
      nlinarith
    · rw [sub_zero, i11_cubicalRadius_smul, abs_of_pos hR]
      rw [sub_zero] at h2
      nlinarith
  · intro hy
    refine ⟨R⁻¹ • y, i11_mem_capped_one hR hy, ?_⟩
    rw [i11_dil_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-! ## Transport of Lemma 13.13's occupation event -/

/-- **Deterministic dilation of S18's `ParentOccupation`.** If `A(Rx, Ry) = l A'(x, y)` on
all pairs (`R, l > 0`), the radius-one occupation bound `κ` for `A'` gives the radius-`R`
occupation bound `κ l` for `A`. A radius-`R` parent `P` on `[a, b]` becomes the radius-one
parent `τ ↦ R⁻¹ P(lτ + a)` on `[0, (b−a)/l]`. -/
theorem i11_parentOccupation_of_dilation (A A' : ExtMetric (Space d)) {R l η κ : ℝ}
    (hR : 0 < R) (hl : 0 < l) (hA : ∀ x y, A (R • x, R • y) = ENNReal.ofReal l * A' (x, y))
    (hocc : ParentOccupation A' 1 η κ) : ParentOccupation A R η (κ * l) := by
  intro a b P hgeo hunit ha hb w hw hw1 hw2 t₁ ht₁ t₂ ht₂ hd₁ hd₂
  set e := i11Dil (d := d) R hR.ne' with he_def
  have hAe : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y) := hA
  have hab : a ≤ b := hgeo.1.1
  set L : ℝ := (b - a) / l with hL_def
  have hlL : l * L = b - a := by rw [hL_def]; field_simp
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hl.le
  -- the shifted curve and the rescaled parent
  set f : ℝ → Space d := fun t => (P (t + a) : Space d) with hf_def
  let P' : ℝ → cappedConstraint (0 : Space d) 1 := fun τ =>
    ⟨R⁻¹ • (P (l * τ + a) : Space d), i11_mem_capped_one hR (P (l * τ + a)).2⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => e.symm (f (l * τ)) := rfl
  have hP'at : ∀ τ, (P' τ : Space d) = R⁻¹ • (P (l * τ + a) : Space d) := fun _ => rfl
  have htime : ∀ t, l * ((t - a) / l) + a = t := fun t => by field_simp; ring
  -- continuity of the shifted curve on `[0, b − a]`
  have hfcont : ContinuousOn (A.pt ∘ f) (Icc (l * 0) (l * L)) := by
    rw [mul_zero, hlL]
    have hmaps : MapsTo (fun t : ℝ => t + a) (Icc 0 (b - a)) (Icc a b) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hgeo.1.2.comp (continuous_id.add continuous_const).continuousOn hmaps
  -- lengths
  have hlen : ∀ s t, s ≤ t →
      A'.len (fun τ => (P' τ : Space d)) s t =
        ENNReal.ofReal l⁻¹ * A.len (fun t => (P t : Space d)) (l * s + a) (l * t + a) := by
    intro s t hst
    rw [hP'val, i11_len_equiv A A' e hl hAe f hst]
    congr 1
    exact len_comp_add A (fun t => (P t : Space d)) a (l * s) (l * t)
  -- the rescaled parent is a constrained geodesic
  have hgeo' : ConstrainedGeodesic A' (cappedConstraint (0 : Space d) 1) P' 0 L := by
    refine ⟨⟨hL0, ?_⟩, ?_⟩
    · rw [hP'val]
      exact i11_continuousOn_equiv A A' e hl hAe f hfcont
    · rw [hlen 0 L hL0, mul_zero, zero_add, hlL, sub_add_cancel, hgeo.2]
      unfold ExtMetric.internal
      have h0 : (P a : Space d) = e (P' 0 : Space d) := by
        rw [hP'at, mul_zero, zero_add, i11_dil_apply, smul_smul, mul_inv_cancel₀ hR.ne',
          one_smul]
      have hLb : (P b : Space d) = e (P' L : Space d) := by
        rw [hP'at, hlL, sub_add_cancel, i11_dil_apply, smul_smul, mul_inv_cancel₀ hR.ne',
          one_smul]
      rw [h0, hLb, ← i11_dil_image_capped hR, i11_internal_equiv A A' e hl hAe, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one,
        one_mul]
  -- unit speed
  have hunit' : HasUnitSpeedOn (A'.pt ∘ fun t => (P' t : Space d)) (Icc 0 L) := by
    refine hasUnitSpeedOn_Icc_iff'.mpr fun s t hs hst ht => ?_
    have h1 := hlen s t hst
    unfold ExtMetric.len at h1
    rw [h1, curveLength_of_hasUnitSpeedOn_Icc hunit
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
    ring
  -- radii and distances
  have hrad : ∀ τ, cubicalRadius ((P' τ : Space d) - 0) =
      R⁻¹ * cubicalRadius ((P (l * τ + a) : Space d) - 0) := fun τ => by
    rw [hP'at, i11_cubicalRadius_inv_smul hR]
  have hdist : ∀ τ σ, dist (P' τ : Space d) (P' σ : Space d) =
      R⁻¹ * dist (P (l * τ + a) : Space d) (P (l * σ + a) : Space d) := fun τ σ => by
    rw [hP'at, hP'at, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hmem : ∀ t ∈ Icc a b, (t - a) / l ∈ Icc 0 L := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hl.le, div_le_div_of_nonneg_right (by linarith [ht.2]) hl.le⟩
  have h0 : cubicalRadius ((P' 0 : Space d) - 0) = 1 / 2 := by
    rw [hrad, mul_zero, zero_add, ha]; field_simp
  have hL : cubicalRadius ((P' L : Space d) - 0) = 3 * 1 := by
    rw [hrad, hlL, sub_add_cancel, hb]; field_simp
  have hw1' : 1 ≤ cubicalRadius ((P' ((w - a) / l) : Space d) - 0) := by
    rw [hrad, htime]
    calc (1 : ℝ) = R⁻¹ * R := by field_simp
      _ ≤ R⁻¹ * cubicalRadius ((P w : Space d) - 0) := mul_le_mul_of_nonneg_left hw1 hRi.le
  have hw2' : cubicalRadius ((P' ((w - a) / l) : Space d) - 0) ≤ 2 * 1 := by
    rw [hrad, htime]
    calc R⁻¹ * cubicalRadius ((P w : Space d) - 0) ≤ R⁻¹ * (2 * R) :=
          mul_le_mul_of_nonneg_left hw2 hRi.le
      _ = 2 * 1 := by field_simp
  have hηR : R⁻¹ * (η * R) = η * 1 := by field_simp
  have hd₁' : dist (P' ((t₁ - a) / l) : Space d) (P' ((w - a) / l)) < η * 1 := by
    rw [hdist, htime, htime, ← hηR]
    exact mul_lt_mul_of_pos_left hd₁ hRi
  have hd₂' : dist (P' ((t₂ - a) / l) : Space d) (P' ((w - a) / l)) < η * 1 := by
    rw [hdist, htime, htime, ← hηR]
    exact mul_lt_mul_of_pos_left hd₂ hRi
  have key := hocc 0 L P' hgeo' hunit' h0 hL ((w - a) / l) (hmem w hw) hw1' hw2'
    ((t₁ - a) / l) (hmem t₁ ht₁) ((t₂ - a) / l) (hmem t₂ ht₂) hd₁' hd₂'
  have : (t₂ - a) / l - (t₁ - a) / l = (t₂ - t₁) / l := by ring
  rw [this, div_lt_iff₀ hl] at key
  linarith

/-! ## Lemma 13.13 at every radius from its radius-one form -/

variable {p : Parameters}

/-- **Lemma 13.13 at a fixed scale, quantiled uniformly over the canonical family**
(the radius-one form of SV-18.6's occupation input). For every failure level `q` and
target span `κ` there is a ball ratio `η` such that every canonical `PreStrong` rule
satisfies S18's radius-one occupation bound outside probability `q/8`. SV-15.12–.13:
"first-to-last spans of balls of radius ηr centered at middle contacts are ≤ Hη^β s"; the
constants are "uniform over the canonical families" (§13 opening). Producer: PR-SV-15
(Lemma 13.13 with a tail of `H` uniform over the family; the landed
`S15.bridged_lemma_13_13_ae` is almost sure per realization). -/
def I11UniformOccupationInput (p : Parameters) : Prop :=
  ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ E' : Rule p, Canonical p E' →
    PreStrong p E' →
      i11Law p {h | ¬ ParentOccupation (i11Metric E' h) 1 η κ} ≤ ENNReal.ofReal (q / 8)

/-- **`I11ParentOccupationInput` from its radius-one form**, for a rescaling profile. -/
theorem i11_parentOccupation_of_profile (hU : I11UniformOccupationInput p) {E : Rule p}
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) : I11ParentOccupationInput p E c := by
  intro q κ hq hκ
  obtain ⟨η, hη, hunif⟩ := hU q κ hq hκ
  refine ⟨η, hη, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, hE'p, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ ParentOccupation (i11Metric E h) R η (κ * i11RawUnit p c R 0 h)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ ParentOccupation (i11Metric E' g) 1 η κ}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        have hl : 0 < c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) :=
          mul_pos hcR (Real.exp_pos _)
        refine i11_parentOccupation_of_dilation (i11Metric E h)
          (i11Metric E' (s19NormalizedDilation p R h)) hR hl (fun x y => ?_) hgood
        change E h (R • x, R • y) = _ * E' (s19NormalizedDilation p R h) (x, y)
        rw [hh x y, ← mul_assoc, ← ENNReal.ofReal_mul hcR.le]
        rfl
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ ParentOccupation (i11Metric E' g) 1 η κ} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ ParentOccupation (i11Metric E' g) 1 η κ} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (q / 8) := hunif E' hE'c hE'p

/-! ## SV-18.23's predecessors from SV-18's scene data -/

/-- **SV-18's scene data for a canonical pair**: PR-SV-18's `S18SceneDataSw` (SV-18.3
menus, SV-18.14 accuracy, the common failures with fixed budgets, SV-18.15 grids, the
SV-18.19 output events with `hA`/`hinv`, the SV-18.22 profiles, counting constants, and
the SV-18.15–.21 survivor and ledger scenes) together with the SV-18.10–.12 trial-radius
transport (XR-F04) at every inner reverse threshold. Producer: PR-SV-18 (run c4). -/
def I11SceneInputs (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (AUp pUp ARev pRev : ℝ) :
    Prop :=
  ∃ X : S18SceneDataSw (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp,
    ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof

/-- The optimal upper constant of a canonical pair is positive, given Corollary 13.9's
inputs (SV-14.18 in both orders) and XFER-1's bundle. -/
theorem i11_upper_pos (H : XferS11Inputs p) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) {cD cE : ℝ → ℝ} (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r) (hDE : I11ProfileDenseInput p D E cD cE)
    (hED : I11ProfileDenseInput p E D cE cD) : 0 < i11Upper p D E := by
  obtain ⟨C, hC, hlow, hup, hnd⟩ := i11_comparison hcD hcE hDE hED
    (i11_pointFiniteness_of_xfer H hD) (i11_pointFiniteness_of_xfer H hE)
  obtain ⟨hcpos, hcC, -, -, -⟩ :=
    exists_optimal_comparison_constants (inv_pos.mpr hC) hlow hup hnd
  exact hcpos.trans_le hcC

/-! ## SV-14.18 for a pair of canonical rules, split into its two producer-facing pieces -/

/-- **SV-14.18's two remaining pieces for a pair of canonical rules**, read in the
coordinates `Fin d → ℝ` (`S14.LSCMetric.toFin`):
* SV-14.2 for canonical rules: deterministic inverse-Hölder exponents of both metrics'
  arclength germs, almost surely (`GermInverseHolder`; S14's `canonical_inverse_holder`
  needs the canonical inverse crossing moments in raw-profile units, owner PR-SV-14 with
  §10/§12);
* Lemma 2.9's every-point density of mixed successes (`AnnularMixedDensityInput`). This
  is E-24's / INDEP-1's consumer conclusion, which INDEP-1 proved for the pair `(D, D)` on
  the noise-keeping coupling; finding F9 is the pair `(D, E)`.

The other geometric premises of `comparison_of_profile_small_on_dense_blocks` (lower
semicontinuity, finite geodesics) are discharged in `i11_profileDense_of_split`. -/
def I11DenseSplitInput (p : Parameters) (D E : Rule p) (cD cE : ℝ → ℝ) : Prop :=
  ∃ αD αE : ℝ, 0 < αD ∧ 0 < αE ∧
    (∀ᵐ h ∂i11Law p, S14.GermInverseHolder (S14.LSCMetric.toFin (D h)).toExtMetric αD ∧
      S14.GermInverseHolder (S14.LSCMetric.toFin (E h)).toExtMetric αE) ∧
    S14.AnnularMixedDensityInput (i11Law p) (fun h => (S14.LSCMetric.toFin (D h)).toExtMetric)
      (fun h => (S14.LSCMetric.toFin (E h)).toExtMetric) cD cE

/-- **`I11ProfileDenseInput` from its two pieces.** SV-14.18's composition
`S14.comparison_of_profile_small_on_dense_blocks` at the pinned law, transported back from
the coordinates `Fin d → ℝ`. Finite geodesics of both rules come from Proposition 12.7:
XFER-1's bounded balls, the length property of `PreStrong`, and `S14.finiteGeodesics_toFin`.
Lower semicontinuity is that of the rules. This is the canonical-pair analogue of
`S14.strongProfileDense_of_density`. -/
theorem i11_profileDense_of_split (H : XferS11Inputs p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {cD cE : ℝ → ℝ}
    (hsplit : I11DenseSplitInput p D E cD cE) : I11ProfileDenseInput p D E cD cE := by
  obtain ⟨αD, αE, hαD, hαE, hgerm, hdens⟩ := hsplit
  have hlenD := hDpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hlenE := hEpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  refine S14.profileDenseComparisonInput_of_comapEquiv (i11Law p) (i11Metric D) (i11Metric E)
    cD cE (S14.coordEquiv p.d) ?_
  refine S14.comparison_of_profile_small_on_dense_blocks p.dimension (i11Law p) _ _ cD cE
    hαD hαE ?_ hdens
  filter_upwards [hgerm, I13CanonicalBoundedBallsInput_holds H D hD,
    I13CanonicalBoundedBallsInput_holds H E hE, hlenD, hlenE] with h hg hBD hBE hLD hLE
  exact ⟨(S14.LSCMetric.toFin (E h)).2.2, S14.finiteGeodesics_toFin (D h) hLD hBD,
    S14.finiteGeodesics_toFin (E h) hLE hBE, hg.1, hg.2⟩

/-! ## The remaining inputs and the restated interface -/

/-- The inputs still open for a canonical pair after round 4: `I11Close2PairInputs` with
SV-18.23's predecessors replaced by SV-18's scene data (`I11SceneInputs`), and without the
occupation quantile (now `I11UniformOccupationInput`, one global input).
* SV-14.18 dense-profile comparison, both orders (PR-SV-14; for a pair of two canonical
  rules also INDEP-1's finding F9).
* SV-18.5's Lemma 2.9 labels, both orders (E-24 / PR-SV-18 label system; INDEP-1 F9).
* SV-18.5's Lemma 13.14 spans, both orders (PR-SV-15).
* SV-18's scene data (PR-SV-18, run c4). -/
def I11Close3PairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    -- SV-14.19 (Corollary 13.9): SV-14.18 in both orders
    I11ProfileDenseInput p D E cD cE ∧ I11ProfileDenseInput p E D cE cD ∧
    -- SV-18.5, both orders: Lemma 2.9 labels and Lemma 13.14 spans
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    -- SV-18.3–.21 scene data and the SV-18.10–.12 transport
    I11SceneInputs p D E c AUp pUp ARev pRev

/-- The remaining per-pair inputs, for every pair of canonical `PreStrong` rules. -/
def I11Close3Inputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11Close3PairInputs p D E

/-- `I11Close2PairInputs` from XFER-1's bundle, the radius-one occupation input and the
round-4 remaining inputs. -/
theorem i11_close2PairInputs_of_close3 (H : XferS11Inputs p) (hU : I11UniformOccupationInput p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) (hin : I11Close3PairInputs p D E) :
    I11Close2PairInputs p D E := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, ⟨X, htransport⟩⟩ := hin
  have hC := i11_upper_pos H hD hE hcD hcE hdenseDE hdenseED
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, i11_parentOccupation_of_profile hU hprof,
    i11_suppressionPredecessors_of_scenes_sw p D E c hc0 hC (haUp.trans_le haAUp) X htransport⟩

/-- `I11Close2Inputs` from XFER-1's bundle, the radius-one occupation input and the
round-4 remaining inputs. -/
theorem i11_close2Inputs_of_close3 (H : XferS11Inputs p) (hU : I11UniformOccupationInput p)
    (hrest : I11Close3Inputs p) : I11Close2Inputs p :=
  fun _ _ hD hDpre hE hEpre =>
    i11_close2PairInputs_of_close3 H hU hD hE (hrest _ _ hD hDpre hE hEpre)

/-- **Assembly row I11, round 4.** Compared with `i11_holds_close2`:
* SV-18.23's predecessors are replaced by SV-18's own scene data;
* the occupation quantile is replaced by its profile-free radius-one form
  `I11UniformOccupationInput`.

The interface statement is unchanged. -/
theorem i11_holds_close3 (p : Parameters) (H : XferS11Inputs p)
    (hU : I11UniformOccupationInput p) (hrest : I11Close3Inputs p) :
    CanonicalRigidityStatement p :=
  i11_holds_close2 p H (i11_close2Inputs_of_close3 H hU hrest)

/-! ## Variant: SV-14.18 supplied in its split form -/

/-- `I11Close3PairInputs` with SV-14.18 in both orders supplied as its two pieces
(`I11DenseSplitInput`: SV-14.2 for canonical rules and Lemma 2.9's density), the form
in which PR-SV-14 / INDEP-1 produce it. -/
def I11Close3SplitPairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    I11DenseSplitInput p D E cD cE ∧ I11DenseSplitInput p E D cE cD ∧
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    I11SceneInputs p D E c AUp pUp ARev pRev

/-- The split per-pair inputs, for every pair of canonical `PreStrong` rules. -/
def I11Close3SplitInputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11Close3SplitPairInputs p D E

theorem i11_close3Inputs_of_split (H : XferS11Inputs p) (hrest : I11Close3SplitInputs p) :
    I11Close3Inputs p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hsDE, hsED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hscene⟩ := hrest D E hD hDpre hE hEpre
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev,
    i11_profileDense_of_split H hD hDpre hE hEpre hsDE,
    i11_profileDense_of_split H hE hEpre hD hDpre hsED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hscene⟩

/-- **Assembly row I11, round 4, split form.** As `i11_holds_close3`, with SV-14.18 given
as SV-14.2's inverse-Hölder exponents and Lemma 2.9's mixed-success density. -/
theorem i11_holds_close3_split (p : Parameters) (H : XferS11Inputs p)
    (hU : I11UniformOccupationInput p) (hrest : I11Close3SplitInputs p) :
    CanonicalRigidityStatement p :=
  i11_holds_close3 p H hU (i11_close3Inputs_of_split H hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i11_parentOccupation_of_dilation
#print axioms PositiveQMetric.Interfaces.i11_parentOccupation_of_profile
#print axioms PositiveQMetric.Interfaces.i11_upper_pos
#print axioms PositiveQMetric.Interfaces.i11_profileDense_of_split
#print axioms PositiveQMetric.Interfaces.i11_holds_close3
#print axioms PositiveQMetric.Interfaces.i11_holds_close3_split
