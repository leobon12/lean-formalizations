import PositiveQMetric.S18.T18SpanDiscountedArm
import PositiveQMetric.S15.BridgedCoreSpan

/-!
# L3-Span (2/2): Lemma 13.14's core recurrence for the discounted geodesic on untouched shells

Helpers for `S18/T18SpanDiscounted.lean`. The paper's route to the span of a discounted output
(Prop. 13.31, text 4412–4414 and 4426–4428; Lemma 13.14, text 3424–3466) is the **core**
recurrence `T_j ≤ q T_{j+1} + (1 − q) H_j`, `q = ε/(1+ε)`, whose relative core coefficient `ε` is
chosen first (so the terminal term `q^m L` beats any fixed power of `ε`), with the core costs
`H_j = s_j Y_j` read off the field on untouched working sets. The project has that recurrence for
constrained geodesics (`S15.constrained_core_nested`, intrinsic local cores
`S15.localCoreExcess (S15.localRho A U)`); this file transports it to the geodesic of a weighted
metric `A^w` with `w = 1` on the working sets.

* `t18sd_internal_weighted_eq_of_one`: `A^w[U] = A[U]` when `w = 1` on `U`.
* `t18sd_localRho_weighted_eq`, `t18sd_localCoreExcess_weighted_eq`: the local metrics and the
  intrinsic local cores of `A^w` and `A` agree on untouched working sets.
* `t18sd_coreSpan_weighted`: the visit span of the innermost cube by a unit-speed constrained
  geodesic of `A^w` is at most `q^n L + Σ_{j<n} q^{n-1-j} s_j Y_j` with the cores `Y_j` of `A`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- **Internal distances in a set where the weight is `1` are unchanged.** -/
theorem t18sd_internal_weighted_eq_of_one {α : Type*} (A : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) (U : Set α)
    (hU1 : ∀ v ∈ U, w v = 1) (p : U × U) :
    (A.weighted w hw hpos).internal U p = A.internal U p := by
  apply le_antisymm
  · rw [A.internal_eq_iInf_len U p]
    refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
    by_cases hfin : A.len P a b = ⊤
    · rw [hfin]; exact le_top
    obtain ⟨hcW, -⟩ := (A.rectifiable_weighted_iff w hw hpos hP.1).mpr ⟨hP.2, hfin⟩
    have h1 := (A.weighted w hw hpos).internal_le_len U ⟨hP.1, hcW⟩ hU
    have hpe : ((⟨P a, hU (left_mem_Icc.mpr hP.1)⟩, ⟨P b, hU (right_mem_Icc.mpr hP.1)⟩) :
        U × U) = p := Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [hpe] at h1
    refine h1.trans ?_
    rw [A.len_weighted w hw hpos hP.2]
    have := HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (w := w ∘ A.val)
      (P := A.pt ∘ P) (M := 1) (fun t ht => (hU1 _ (hU ht)).le)
    rwa [ENNReal.ofReal_one, one_mul] at this
  · rw [(A.weighted w hw hpos).internal_eq_iInf_len U p]
    refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
    by_cases hfin : (A.weighted w hw hpos).len P a b = ⊤
    · rw [hfin]; exact le_top
    obtain ⟨hcA, -⟩ := (A.rectifiable_weighted_iff w hw hpos hP.1).mp ⟨hP.2, hfin⟩
    have h1 := A.internal_le_len U ⟨hP.1, hcA⟩ hU
    have hpe : ((⟨P a, hU (left_mem_Icc.mpr hP.1)⟩, ⟨P b, hU (right_mem_Icc.mpr hP.1)⟩) :
        U × U) = p := Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [hpe] at h1
    refine h1.trans ?_
    rw [A.len_weighted w hw hpos hcA]
    have := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength (w := w ∘ A.val)
      (P := A.pt ∘ P) hP.1 (fun t ht => (hU1 _ (hU ht)).ge)
    rwa [ENNReal.ofReal_one, one_mul] at this

/-- The local metric `localRho` of `A^w` and of `A` agree on an untouched set. -/
theorem t18sd_localRho_weighted_eq {d : ℕ} (A : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) (U : Set (Space d))
    (hU1 : ∀ v ∈ U, w v = 1) :
    ∀ x ∈ U, ∀ y ∈ U, S15.localRho (A.weighted w hw hpos) U x y = S15.localRho A U x y :=
  fun x hx y hy => t18sd_internal_weighted_eq_of_one A w hw hpos U hU1 (⟨x, hx⟩, ⟨y, hy⟩)

/-- **The intrinsic local cores of `A^w` and `A` agree** on a working box inside an untouched
working set. -/
theorem t18sd_localCoreExcess_weighted_eq {d : ℕ} (A : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ A.val)) (hpos : ∀ v, 0 < w v) (U : Set (Space d))
    (hU1 : ∀ v ∈ U, w v = 1) {K hole outer : Set (Space d)} (hKU : K ⊆ U) (ε s : ℝ) :
    S15.localCoreExcess (S15.localRho (A.weighted w hw hpos) U) K hole outer ε s =
      S15.localCoreExcess (S15.localRho A U) K hole outer ε s :=
  S15.localCoreExcess_congr (fun x hx y hy =>
    t18sd_localRho_weighted_eq A w hw hpos U hU1 x (hKU hx) y (hKU hy)) ε s

/-- **Lemma 13.14's recurrence for a geodesic of `A^w` on untouched working sets.** Let `Q` be a
unit-speed `Kg`-geodesic of `A^w` on `[0, L]` with endpoints outside every `obox x (ρ k)`. If the
working sets `cbox x (ρ k) ⊆ U k ⊆ Kg` are untouched (`w = 1` on `U k`) and the intrinsic cores of
`A` there are at most `Y k` (relative coefficient `ε`, units `s k`), then
`span(cbox x (ρ n)) ≤ q^n L + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`. -/
theorem t18sd_coreSpan_weighted {d : ℕ} (A : ExtMetric (Space d)) (hval : Continuous A.val)
    (wt : Space d → ℝ) (hw : Continuous (wt ∘ A.val)) (hpos : ∀ v, 0 < wt v)
    {Kg : Set (Space d)} (U : ℕ → Set (Space d)) (hUK : ∀ k, U k ⊆ Kg)
    (hU1 : ∀ k, ∀ v ∈ U k, wt v = 1) (x : Space d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hKU : ∀ k, HigherDimLFPP.DGZ.cbox x (ρ k) ⊆ U k)
    (hcore : ∀ k, S15.localCoreExcess (S15.localRho A (U k)) (HigherDimLFPP.DGZ.cbox x (ρ k))
      (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤
        ENNReal.ofReal (Y k))
    (Q : ℝ → Kg) {L : ℝ} (hgeo : ConstrainedGeodesic (A.weighted wt hw hpos) Kg Q 0 L)
    (hunit : HasUnitSpeedOn ((A.weighted wt hw hpos).pt ∘ fun t => (Q t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L))
    (hend : ∀ k, (Q 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x (ρ k) ∧
      (Q L : Space d) ∉ HigherDimLFPP.DGZ.obox x (ρ k)) (n : ℕ) :
    S15.visitSpan (fun t => (Q t : Space d)) L (HigherDimLFPP.DGZ.cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * L +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set A' := A.weighted wt hw hpos with hA'
  set P : ℝ → Space d := fun t => (Q t : Space d) with hPdef
  have hval' : Continuous A'.val := hval.comp (A.continuous_from_weighted wt hw hpos)
  have hL0 : 0 ≤ L := hgeo.1.1
  have hP : A'.IsCurve P 0 L := hgeo.1
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A'.len P u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv
  have hfin : A'.internal Kg (Q 0, Q L) ≠ ⊤ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have htime : S15.ConstrainedTimeGeodesic A' Kg P L := by
    intro u v hu huv hv γ e f hγ hγK hγe hγf
    have hsub := constrained_geodesic_subconstraint A' (le_refl _) Q hgeo hfin hu huv hv
    have hint := A'.internal_le_len Kg hγ hγK
    have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : Kg) = Q u := Subtype.ext hγe
    have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : Kg) = Q v := Subtype.ext hγf
    rw [he, hf, ← hsub.2] at hint
    rw [← hspd u v hu huv hv]
    exact hint
  have hcore' : ∀ k, S15.localCoreExcess (S15.localRho A' (U k))
      (HigherDimLFPP.DGZ.cbox x (ρ k)) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k) := by
    intro k
    rw [hA', t18sd_localCoreExcess_weighted_eq A wt hw hpos (U k) (hU1 k) (hKU k)]
    exact hcore k
  have hspan := S15.constrained_core_nested hval' U hUK x ρ hρ hε sU Y hsU hY hKU hcore' hP
    hcont hspd htime hend n
  have hq : 0 ≤ (ε / (1 + ε)) ^ n := pow_nonneg (div_nonneg hε (by linarith)) n
  have h0 := mul_le_mul_of_nonneg_left (S15.visitSpan_le P hL0 (HigherDimLFPP.DGZ.cbox x (ρ 0))) hq
  linarith

end PositiveQMetric
