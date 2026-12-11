import PositiveQMetric.S09.MarkedSurgery
import PositiveQMetric.S09.PenaltyIncrement
import PositiveQMetric.S09.NetworkIncrement

/-!
# One block refresh of the actual network objective (SV-09.8 + SV-09.10 → SV-09.19)

Blueprint steps SV-09.8, SV-09.10 and SV-09.19 assembled for one block; paper
Lemma 9.2 and (9.14), PDF pp. 34–36, text lines 1806–1872 and 1934–1949.

Deterministic. The old environment is a positive continuous density `w` and two
nonnegative continuous barriers `Z i`; the refreshed one `w', Z' i` agrees with it
outside the refreshed influence `U ⊆ obox v r₀` (SV-09.1 locality). For an old
`ε`-near-minimizing marked network `G`, the exterior-preserving surgery
`marked_exterior_surgery` (cores from Proposition 8.2, data `hglob`, `hmark`)
is a competitor for the refreshed objective. Its new mass is paid with the
**old** density (the new graph avoids `U`), and each new penalty is compared
with the old one by `sectionPenalty_replacement_posPart_le` along the old
common minimizing section `x i`, using the refreshed core crossing on the full
interval `J i`. SV-09.19 (`log_network_refresh_posPart_le_nearMin`) then gives

`(log F' − log F)₊ ≤ log(1 + Δ/F) + λ(d₀ + d₁) + log(1 + ε/(2C))`

with `Δ` = three core masses + `3 coef ℓ` and `d_i` in the entropy form of
SV-09.10, vanishing when the affected fraction `ℓ_i` vanishes.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {T : NetworkGeometry d}

/-- The penalty comparison for one mark after the marked surgery. -/
theorem mark_penalty_increment_le (G G' : MarkedPolygonalNetwork T) (i : Fin 2)
    (Z Z' : NetworkBarrier d) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    {U : Set (Space d)} (hU : U ⊆ obox v r₀) (hZloc : ∀ x ∉ U, Z'.val x = Z.val x)
    (K' : PolygonalTrace (Space d))
    (hret : (G.mark i).trace \ obox v r₁ ⊆ (G'.mark i).trace)
    (hor : ((G.mark i).trace ∩ obox v r₀ = ∅ ∧ (G'.mark i).trace = (G.mark i).trace) ∨
      K'.trace ⊆ (G'.mark i).trace)
    (x : ℝ → Space d) (Nset : Set ℝ) (hN : volume Nset = 0)
    (hx : ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset → x t ∈ (G.mark i).trace ∧
      T.coord i (x t) = t ∧ ∀ y ∈ (G.mark i).trace, T.coord i y = t → Z.val (x t) ≤ Z.val y)
    {Eset J : Set ℝ} (hEset : Eset = {t | t ∈ Icc (T.left i) (T.right i) ∧ x t ∈ obox v r₁})
    (hEm : MeasurableSet Eset) (hEJ : Eset ⊆ J) (hJ : MeasurableSet J) (hJfin : volume J < ⊤)
    (hJpos : 0 < volume.real J) {δ : ℝ}
    (hJδ : volume.real J ≤ δ * (T.right i - T.left i))
    (Zc : ℝ → ℝ) (hZcm : Measurable Zc) (hZc0 : ∀ t ∈ J, 0 ≤ Zc t)
    {Aamp c : ℝ} (hc : 0 < c) (hAamp : 1 ≤ Aamp)
    (htail : ∀ u ≥ 0, volume.real {t | t ∈ J ∧ u < Zc t} ≤
      volume.real J * min 1 (Aamp * Real.exp (-c * u)))
    (hcrossK : ∀ t ∈ J, ∃ y ∈ K'.trace, T.coord i y = t ∧ Z'.val y ≤ Zc t) :
    let ℓ := volume.real Eset / (T.right i - T.left i)
    let dpen := max (G'.penalty Z' i - G.penalty Z i) 0
    G'.penalty Z' i ≤ G.penalty Z i + dpen ∧ 0 ≤ dpen ∧ (ℓ = 0 → dpen = 0) ∧
      (0 < ℓ → dpen ≤ c⁻¹ * ℓ * ((1 + Real.log Aamp) + Real.log (δ / ℓ))) ∧ ℓ ≤ δ := by
  intro ℓ dpen
  have hab := T.interval_pos i
  have hba : 0 < T.right i - T.left i := sub_pos.mpr hab
  have hpen_le : G'.penalty Z' i ≤ G.penalty Z i + dpen := by
    have := le_max_left (G'.penalty Z' i - G.penalty Z i) 0
    linarith
  have hZeq : ∀ y ∈ (G.mark i).trace \ obox v r₁, Z'.val y = Z.val y :=
    fun y hy => hZloc y (fun hyU => hy.2 (obox_subset_obox_of_le v hr.le (hU hyU)))
  have hEJr : volume.real Eset ≤ volume.real J := measureReal_mono hEJ hJfin.ne
  have hℓδ : ℓ ≤ δ := by
    show volume.real Eset / (T.right i - T.left i) ≤ δ
    rw [div_le_iff₀ hba]
    exact hEJr.trans hJδ
  rcases hor with ⟨hno, heq⟩ | hK
  · -- untouched mark: the penalty does not increase
    have hZeq' : ∀ y ∈ (G.mark i).trace \ (∅ : Set (Space d)), Z'.val y = Z.val y := by
      intro y hy
      apply hZloc
      intro hyU
      have : y ∈ (G.mark i).trace ∩ obox v r₀ := ⟨hy.1, hU hyU⟩
      rw [hno] at this
      exact this
    have hle := sectionPenalty_replacement_sub_le hab (G.mark i).isCompact_trace
      (G'.mark i).isCompact_trace (T.continuous_coord i) (fun y _ => Z.property y)
      Z.val.continuous Z'.val.continuous (G.covers i) (G'.covers i)
      (by rw [heq]; exact fun y hy => hy.1) hZeq' x Nset hN hx (Eset := ∅)
      (by ext t; simp) MeasurableSet.empty (fun _ => 0) integrableOn_empty
      (fun t ht => absurd ht (notMem_empty t))
    simp only [Measure.restrict_empty, integral_zero_measure, mul_zero] at hle
    have hd0 : dpen = 0 := max_eq_right (by
      change sectionPenalty (G'.mark i).trace (T.coord i) Z'.val _ _ _ -
        sectionPenalty (G.mark i).trace (T.coord i) Z.val _ _ _ ≤ 0
      exact hle)
    refine ⟨hpen_le, le_max_right _ _, fun _ => hd0, fun hℓ => ?_, hℓδ⟩
    rw [hd0]
    have hδ : 0 < δ := lt_of_lt_of_le hℓ hℓδ
    have h1 : 0 ≤ Real.log Aamp := Real.log_nonneg hAamp
    have h2 : 0 ≤ Real.log (δ / ℓ) := Real.log_nonneg ((one_le_div hℓ).mpr hℓδ)
    have : 0 ≤ ℓ := hℓ.le
    positivity
  · have hcross : ∀ t ∈ Eset, ∃ y ∈ (G'.mark i).trace, T.coord i y = t ∧ Z'.val y ≤ Zc t := by
      intro t ht
      obtain ⟨y, hy, hyt, hyz⟩ := hcrossK t (hEJ ht)
      exact ⟨y, hK hy, hyt, hyz⟩
    obtain ⟨h0, hnull, hpos, _⟩ := sectionPenalty_replacement_posPart_le hab
      (G.mark i).isCompact_trace (G'.mark i).isCompact_trace (T.continuous_coord i)
      (fun y _ => Z.property y) Z.val.continuous Z'.val.continuous (G.covers i) (G'.covers i)
      hret hZeq x Nset hN hx hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm hZc0 hc hAamp htail hcross
    exact ⟨hpen_le, h0, hnull, hpos, hℓδ⟩

/-- **One block refresh of the actual objective.** The old network is an
`ε`-near-minimizer for `(w, Z)`; the refreshed `(w', Z')` agree with it outside
`U ⊆ obox v r₀`. With the Proposition 8.2 cores and the penalty data, the
positive part of the logarithmic increment of the literal infimum (6.2) is bounded
by the surgery mass `Δ`, the two entropy-form penalty increments and the error. -/
theorem network_refresh_log_increment_le (G : MarkedPolygonalNetwork T)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    (hwloc : ∀ x ∉ U, w'.val x = w.val x) (hZloc : ∀ i, ∀ x ∉ U, (Z' i).val x = (Z i).val x)
    {coef : ℝ≥0∞} (hcoef : coef ≠ ⊤) {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    (hglob : CoreAttaches (fun x => ENNReal.ofReal (w.val x)) v r₀ r₁ A K coef)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d))
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (CoreAttaches (fun x => ENNReal.ofReal (w.val x)) v r₀ r₁ (A' i) (K' i) coef ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ⊆ T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (x : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → x i t ∈ (G.mark i).trace ∧
      T.coord i (x i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t → (Z i).val (x i t) ≤ (Z i).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ x i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) (hEJ : ∀ i, Eset i ⊆ J i)
    (hJ : ∀ i, MeasurableSet (J i)) (hJfin : ∀ i, volume (J i) < ⊤)
    (hJpos : ∀ i, 0 < volume.real (J i)) {δ : ℝ}
    (hJδ : ∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i))
    (Zc : Fin 2 → ℝ → ℝ) (hZcm : ∀ i, Measurable (Zc i)) (hZc0 : ∀ i, ∀ t ∈ J i, 0 ≤ Zc i t)
    (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) (hAamp : ∀ i, 1 ≤ Aamp i)
    (htail : ∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
      volume.real (J i) * min 1 (Aamp i * Real.exp (-c * u)))
    (hcrossK : ∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧ (Z' i).val y ≤ Zc i t) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)) 0 ≤
        Real.log (1 + ((K.mass (fun x => ENNReal.ofReal (w.val x)) +
            (K' 0).mass (fun x => ENNReal.ofReal (w.val x)) +
            (K' 1).mass (fun x => ENNReal.ofReal (w.val x))) +
          3 * (coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀),
            ENNReal.ofReal (w.val y) ∂(Measure.hausdorffMeasure 1))).toReal /
              networkF T w Z C lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * C.val)) := by
  set W : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (w.val x) with hW
  obtain ⟨G', hG'U, _, hMret, _, hMor, hmass⟩ :=
    marked_exterior_surgery G v hr W hU hglob hA hAU A' K' hmark hlong
  -- penalties
  have hpen : ∀ i, ∃ dp : ℝ, G'.penalty (Z' i) i ≤ G.penalty (Z i) i + dp ∧ 0 ≤ dp ∧
      (volume.real (Eset i) / (T.right i - T.left i) = 0 → dp = 0) ∧
      (0 < volume.real (Eset i) / (T.right i - T.left i) →
        dp ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
          ((1 + Real.log (Aamp i)) +
            Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
      volume.real (Eset i) / (T.right i - T.left i) ≤ δ := by
    intro i
    have h := mark_penalty_increment_le G G' i (Z i) (Z' i) v hr hU (hZloc i) (K' i)
      (hMret i) (hMor i) (x i) (Nset i) (hN i) (hx i) (hEset i) (hEm i) (hEJ i) (hJ i)
      (hJfin i) (hJpos i)
      (hJδ i) (Zc i) (hZcm i) (hZc0 i) hc (hAamp i) (htail i) (hcrossK i)
    exact ⟨_, h⟩
  choose dpen hdpen using hpen
  refine ⟨dpen, fun i => ⟨(hdpen i).2.1, (hdpen i).2.2.1, (hdpen i).2.2.2.1,
    (hdpen i).2.2.2.2⟩, ?_⟩
  -- mass in the refreshed density equals mass in the old density on the new graph
  have hmass' : G'.graph.mass (fun x => ENNReal.ofReal (w'.val x)) = G'.graph.mass W := by
    unfold PolygonalTrace.mass
    apply setLIntegral_congr_fun G'.graph.measurableSet_trace
    intro y hy
    simp only [hW]
    rw [hwloc y (fun hyU => Set.disjoint_left.mp hG'U hy hyU)]
  set X : ℝ≥0∞ := (K.mass W + (K' 0).mass W + (K' 1).mass W) +
    3 * (coef * ∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), W y
      ∂(Measure.hausdorffMeasure 1)) with hX
  have hGfin : G.graph.mass W < ⊤ := G.density_mass_lt_top w
  have hKfin : ∀ L : PolygonalTrace (Space d), L.mass W < ⊤ :=
    fun L => L.mass_ofReal_lt_top w.val.continuous.continuousOn
  have hbandfin : (∫⁻ y in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), W y
      ∂(Measure.hausdorffMeasure 1)) < ⊤ :=
    (lintegral_mono_set inter_subset_left).trans_lt hGfin
  have hXfin : X ≠ ⊤ := by
    rw [hX]
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨(hKfin K).ne, (hKfin _).ne⟩,
        (hKfin _).ne⟩
    · exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hcoef hbandfin.ne)
  have hmassR : (G'.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + X.toReal := by
    rw [hmass', ← ENNReal.toReal_add hGfin.ne hXfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGfin.ne, hXfin⟩) (by
      rw [hX]; simpa [add_assoc] using hmass)
  exact log_network_refresh_posPart_le_nearMin G G' w w' Z Z' C lam ENNReal.toReal_nonneg
    (hdpen 0).2.1 (hdpen 1).2.1 hε hnear hmassR (hdpen 0).1 (hdpen 1).1

/-- The form consumed by SV-09.20: with `log(1+x) ≤ x`, the surgery-mass part of the
SV-09.19 bound splits into the core ratio `X/F` and the relative-arm ratio `Y/F`. -/
theorem log_one_add_div_le_split {X Y F : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 < F) :
    Real.log (1 + (X + Y) / F) ≤ X / F + Y / F := by
  have hpos : 0 < 1 + (X + Y) / F := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  rw [add_div] at h ⊢
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.mark_penalty_increment_le
#print axioms PositiveQMetric.network_refresh_log_increment_le
#print axioms PositiveQMetric.log_one_add_div_le_split
