import PositiveQMetric.S18.O1RealParts
import PositiveQMetric.S20.S20ChainAS
import PositiveQMetric.S18.T18ShellConn
import PositiveQMetric.S18.NormalizedExit

/-!
# O1-Geo, round 5, part 1: the regularity of the recentred metric, almost surely at every placement

Piece (i) of `S18/O1RealParts.lean` runs S16's frame (`s16_exists_signed_frame`) and Lemma 13.12's charts
(`o1geo_exists_charts`) for the recentred metric `E (t18wlRec r w h)` at every placement `(w, r)`. Their
realization inputs are:
* continuity of the coordinate map;
* S16's rational buffered boxes;
* S16's local rational density;
* S11's geodesics, annular density and actual connectors (`O1ChartInputs`).

This file proves that **one conull set of fields carries all of them for every centre and radius**
(`o1fs_reg_ae`). Each input holds a.s. for the canonical rule (S20's `s20ch_ae_*`, and S11's realization through
`xfer_canonical_of_realization'A`). By Weyl scaling (`t18wl_rec_eq_scale_ae`) the recentred metric is a positive
multiple of the original. Each input is invariant under positive scaling (`o1fs_*_scale`, by S01's `len_scale`,
`internal_scale`, `continuousOn_scale_iff` and `pathLength_map_of_edist_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Scale

variable {d : ℕ}

/-- A finite value stays finite after division by a positive scalar. -/
theorem o1fs_lt_top_of_ofReal_mul {c : ℝ} (hc : 0 < c) {x : ℝ≥0∞} (h : ENNReal.ofReal c * x < ∞) :
    x < ∞ := by
  refine lt_top_iff_ne_top.2 fun htop => ?_
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h
  exact lt_irrefl _ h

/-- **S16's rational buffered boxes survive positive scaling.** -/
theorem o1fs_box_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c)
    (h : S16RationalBufferedBoxInput E) : S16RationalBufferedBoxInput (E.scale c hc) := by
  intro q r hr p₁ p₂ hp hq
  obtain ⟨P, hP, hfin⟩ := h q r hr p₁ p₂ hp hq
  have hlip := (E.scaleEquiv_lipschitz c hc).continuous
  have hlen := pathLength_map_of_edist_eq (f := ⇑(E.scaleEquiv c hc)) (c := ENNReal.ofReal c)
    (fun _ _ => rfl) hlip P
  refine ⟨P.map hlip, fun t => hP t, ?_⟩
  convert ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin using 1
  exact hlen

/-- **S16's local rational density survives positive scaling.** -/
theorem o1fs_density_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c)
    (h : S16LocalRationalDensityInput E) : S16LocalRationalDensityInput (E.scale c hc) := by
  intro U hU x hx η hη
  obtain ⟨q, hq, hlt⟩ := h U hU x (t18pdc3b_nonsingular_of_scale E hc hx) (η / c) (div_pos hη hc)
  refine ⟨q, hq, ?_⟩
  rw [ExtMetric.internal_scale]
  calc ENNReal.ofReal c * E.internal U (x, ⟨ratPt q, hq⟩)
      < ENNReal.ofReal c * ENNReal.ofReal (η / c) :=
        by simpa only [mul_comm] using
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hlt
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul hc.le]
        congr 1
        field_simp

/-- **S11's geodesics survive positive scaling.** -/
theorem o1fs_geodesic_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c)
    (h : S11.B_GeodesicInput E) : S11.B_GeodesicInput (E.scale c hc) := by
  intro x y hxy
  have hxy' : E (x, y) < ∞ := o1fs_lt_top_of_ofReal_mul hc (by simpa using hxy)
  obtain ⟨P, hP, h0, h1, hlen, hd⟩ := h x y hxy'
  refine ⟨P, ⟨hP.1, (E.continuousOn_scale_iff c hc P _).2 hP.2⟩, h0, h1, ?_, fun s hs t ht => ?_⟩
  · rw [ExtMetric.len_scale, hlen]
    rfl
  · simp only [ExtMetric.scale_apply]
    rw [hd s hs t ht, mul_assoc]

/-- Arms of a positive multiple are arms of the metric. -/
theorem o1fs_arm_of_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c) {inner outer : RationalCube d}
    {P : ℝ → Space d} {a b : ℝ} (h : S11.B_IsArm (E.scale c hc) inner outer P a b) :
    S11.B_IsArm E inner outer P a b := by
  obtain ⟨hcv, hl, hm, he⟩ := h
  refine ⟨⟨hcv.1, (E.continuousOn_scale_iff c hc P _).1 hcv.2⟩, ?_, hm, he⟩
  rw [ExtMetric.len_scale] at hl
  exact o1fs_lt_top_of_ofReal_mul hc hl

/-- **S11's actual connectors survive positive scaling**, with the same constant. -/
theorem o1fs_connector_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c) {A : Type*}
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0}
    (h : S11.B_ActualConnectorInput E inner outer work success C0) :
    S11.B_ActualConnectorInput (E.scale c hc) inner outer work success C0 := by
  intro ann hs P R a b c' e hP hR
  obtain ⟨s, hs', t, ht, γ, hγ, hlen⟩ :=
    h ann hs P R a b c' e (o1fs_arm_of_scale E hc hP) (o1fs_arm_of_scale E hc hR)
  have hlip := (E.scaleEquiv_lipschitz c hc).continuous
  have hlenγ := pathLength_map_of_edist_eq (f := ⇑(E.scaleEquiv c hc)) (c := ENNReal.ofReal c)
    (fun _ _ => rfl) hlip γ
  refine ⟨s, hs', t, ht, γ.map hlip, fun u => hγ u, ?_⟩
  rw [ExtMetric.len_scale, ExtMetric.len_scale]
  refine le_of_eq_of_le hlenγ ?_
  calc ENNReal.ofReal c * pathLength γ ≤ ENNReal.ofReal c * ((C0 : ℝ≥0∞) * (E.len P a b + E.len R c' e)) :=
        by gcongr
    _ = (C0 : ℝ≥0∞) * (ENNReal.ofReal c * E.len P a b + ENNReal.ofReal c * E.len R c' e) := by
        rw [← mul_add]
        ring

/-- **The chart inputs of Lemma 13.12** (`o1geo_exists_charts`, `exists_strictChart_of_nonsingular`): geodesics,
and annular templates with density and actual connectors. -/
def O1ChartInputs (E : ExtMetric (Space d)) : Prop :=
  S11.B_GeodesicInput E ∧ ∃ (Ann : Type) (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0), (∀ a, closure (inner a).openSet ⊆ (outer a).openSet) ∧
    (∀ a, S11.B_band (inner a) (outer a) ⊆ work a) ∧ S11.B_AnnularDensityInput inner work success ∧
    S11.B_ActualConnectorInput E inner outer work success C0

theorem o1fs_chartInputs_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c) (h : O1ChartInputs E) :
    O1ChartInputs (E.scale c hc) := by
  obtain ⟨hG, Ann, inner, outer, work, success, C0, hIO, hband, hdens, hconn⟩ := h
  exact ⟨o1fs_geodesic_scale E hc hG, Ann, inner, outer, work, success, C0, hIO, hband, hdens,
    o1fs_connector_scale E hc hconn⟩

/-- **The realization regularity used by piece (i)**: continuity of the coordinate map, S16's rational buffered
boxes and local rational density, and Lemma 13.12's chart inputs. -/
def O1FrameReg (E : ExtMetric (Space d)) : Prop :=
  Continuous E.val ∧ S16RationalBufferedBoxInput E ∧ S16LocalRationalDensityInput E ∧ O1ChartInputs E

theorem o1fs_reg_scale (E : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c) (h : O1FrameReg E) :
    O1FrameReg (E.scale c hc) :=
  ⟨t18wl_continuous_val_scale h.1 c hc, o1fs_box_scale E hc h.2.1, o1fs_density_scale E hc h.2.2.1,
    o1fs_chartInputs_scale E hc h.2.2.2⟩

end Scale

/-- **The chart inputs hold almost surely for a canonical rule** (S11's realization: `geodesicInput`, the wider
band's `density` and `actualConnector`, transferred by `xfer_canonical_of_realization'A`). -/
theorem o1fs_chartInputs_ae {p : Parameters} (H : XferS11InputsA p) {E : Rule p} (hE : Canonical p E) :
    ∀ᵐ h ∂i11Law p, O1ChartInputs (E h).toExtMetric :=
  xfer_canonical_of_realization'A H hE (Q := fun _ M => O1ChartInputs M.toExtMetric)
    fun _ ρ => ⟨ρ.geodesicInput (xfer_dim_pos p), ρ.A, ρ.inner1, ρ.outer1, ρ.work, ρ.success, ρ.C0,
      ρ.hIO1, ρ.band, ρ.density, ρ.actualConnector (xfer_dim_pos p)⟩

/-- **Piece (i)'s realization regularity, almost surely at every placement**: on one conull set of fields, the
recentred metric `E (t18wlRec r w h)` satisfies `O1FrameReg` for every radius `r` and centre `w`. -/
theorem o1fs_reg_ae (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) :
    ∀ᵐ h ∂i11Law p, ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric := by
  have H := t18pdbc_xferA p hQ
  filter_upwards [t18wl_rec_eq_scale_ae p E hEpre, s20ch_ae_rationalBufferedBox H hE,
    s20ch_ae_density16 H hE, o1fs_chartInputs_ae H hE, I13CanonicalBoundedBallsInput_holdsA H E hE]
    with h hsc hbox hden hch hbb r w
  rw [hsc r w]
  exact o1fs_reg_scale _ _ ⟨t18wl_continuous_val_of_mbb (E h) hbb, hbox, hden, hch⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1fs_box_scale
#print axioms PositiveQMetric.o1fs_density_scale
#print axioms PositiveQMetric.o1fs_geodesic_scale
#print axioms PositiveQMetric.o1fs_connector_scale
#print axioms PositiveQMetric.o1fs_chartInputs_ae
#print axioms PositiveQMetric.o1fs_reg_ae
