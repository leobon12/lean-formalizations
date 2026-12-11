import PositiveQMetric.Metric.Length
import HigherDimLQGMetric.Metric.Reparam

/-! # Continuous positive weights on extended metrics

This is a type-synonym adapter to the generic arclength calculus in
`HigherDimLQGMetric.Metric.WeightedLength`, `Lemma21`, and `Reparam`.
Continuity here is explicitly for the topology of `D`, without identifying it
with an ambient topology. The metric constructor requires a positive weight.
The auxiliary length and distance formulas allow general real weights and
integrate their positive parts, as in the reused library.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric
namespace ExtMetric

open LQGMetric.MetricGeometry HigherDimLQGMetric

variable {α : Type*}

/-- Integral of the weight along a curve against `D`-arclength, expressed by
lower Darboux–Stieltjes sums. -/
def weightedLen (D : ExtMetric α) (w : α → ℝ) (P : ℝ → α) (a b : ℝ) : ℝ≥0∞ :=
  weightedLength (w ∘ D.val) (D.pt ∘ P) a b

/-- Weighted distance with paths confined to `U`; an empty family has infimum `∞`.
The paths are continuous for `D`. For positive continuous weights, infinite
`D`-length competitors contribute only `∞`. -/
def weightedDistOn (D : ExtMetric α) (w : α → ℝ) (U : Set α) (p : α × α) : ℝ≥0∞ :=
  weylDistOn (w ∘ D.val) (D.pt '' U) (D.pt p.1) (D.pt p.2)

/-- The weighted extended metric, with positivity and continuity imposed in the
original metric topology. -/
def weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) : ExtMetric α where
  dist := D.weightedDistOn w univ
  isExtMetric := by
    refine ⟨fun x => weylDistOn_self ⟨x, mem_univ x, rfl⟩, ?_,
      fun x y => weylDistOn_comm (D.pt x) (D.pt y),
      fun x y z => weylDistOn_triangle (D.pt x) (D.pt y) (D.pt z)⟩
    intro x y h
    have hxy := edist_eq_zero_of_weylDistOn_eq_zero
      (x := D.pt x) (y := D.pt y) hw.continuousAt (hpos x) h
    exact (D.eq_zero_iff x y).mp hxy

@[simp] theorem weighted_apply (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (p : α × α) :
    D.weighted w hw hpos p = D.weightedDistOn w univ p := rfl

theorem weightedLen_add (D : ExtMetric α) (w : α → ℝ) (P : ℝ → α)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    D.weightedLen w P a b + D.weightedLen w P b c = D.weightedLen w P a c :=
  weightedLength_add hab hbc

theorem weightedLen_congr_weight (D : ExtMetric α) {w v : α → ℝ} {P : ℝ → α}
    {a b : ℝ} (h : ∀ t ∈ Icc a b, w (P t) = v (P t)) :
    D.weightedLen w P a b = D.weightedLen v P a b :=
  weightedLength_congr_weight h

theorem weightedDistOn_anti (D : ExtMetric α) (w : α → ℝ) {U V : Set α}
    (hUV : U ⊆ V) (p : α × α) : D.weightedDistOn w V p ≤ D.weightedDistOn w U p :=
  weylDistOn_anti (image_mono hUV)

theorem weightedDistOn_mono_weight (D : ExtMetric α) {w v : α → ℝ} (U : Set α)
    (h : ∀ x ∈ U, w x ≤ v x) (p : α × α) :
    D.weightedDistOn w U p ≤ D.weightedDistOn v U p := by
  apply weylDistOn_mono_weight
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem weightedDistOn_congr_weight (D : ExtMetric α) {w v : α → ℝ} (U : Set α)
    (h : ∀ x ∈ U, w x = v x) (p : α × α) :
    D.weightedDistOn w U p = D.weightedDistOn v U p := by
  apply weylDistOn_congr_weight
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Every admissible curve bounds the weighted distance of its endpoints. -/
theorem weightedDistOn_le_weightedLen (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    {P : ℝ → α} {a b : ℝ} (hP : D.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) :
    D.weightedDistOn w U (P a, P b) ≤ D.weightedLen w P a b :=
  weylDistOn_le_of_curve hP.1 hP.2 fun t ht => ⟨P t, hU ht, rfl⟩

/-- Arclength partition sums for the weighted metric are exactly the weighted
arclength of the original curve, including infinite lengths. -/
theorem len_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b : ℝ} (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) :
    (D.weighted w hw hpos).len P a b = D.weightedLen w P a b := by
  rw [len, ← curveLengthWith_edist]
  change curveLengthWith (weylDistOn (w ∘ D.val) (D.pt '' univ)) (D.pt ∘ P) a b = _
  have hi : D.pt '' univ = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ => ⟨D.val z, mem_univ _, rfl⟩⟩
  rw [hi]
  exact curveLengthWith_weylDistOn isOpen_univ hw.continuousOn hP (fun _ _ => mem_univ _)

/-- A bounded weight takes Lipschitz curves to Lipschitz curves in the weighted
metric. This supplies genuine continuity for the weighted metric topology. -/
theorem lipschitzOnWith_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b : ℝ} {K M : ℝ≥0}
    (hP : LipschitzOnWith K (D.pt ∘ P) (Icc a b))
    (hM : ∀ t ∈ Icc a b, w (P t) ≤ (M : ℝ)) :
    LipschitzOnWith (M * K) ((D.weighted w hw hpos).pt ∘ P) (Icc a b) := by
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      D.weightedDistOn w univ (P s, P t) ≤ (M * K : ℝ≥0) * edist s t := by
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hlen : D.len P s t ≤ K * edist s t := by
      have h := (hP.mono hsub).comp_eVariationOn_le
        (g := id) (s := Icc s t) (fun u hu => hu)
      have hed : edist s t = ENNReal.ofReal (t - s) := by
        rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [hed]
      simpa only [Function.comp_id, len, curveLength, eVariationOn_id_Icc] using h
    calc D.weightedDistOn w univ (P s, P t)
        ≤ D.weightedLen w P s t :=
          D.weightedDistOn_le_weightedLen w univ ⟨hst, (hP.mono hsub).continuousOn⟩
            (fun _ _ => mem_univ _)
      _ ≤ ENNReal.ofReal (M : ℝ) * D.len P s t :=
          weightedLength_le_ofReal_mul_curveLength (fun u hu => hM u (hsub hu))
      _ ≤ ENNReal.ofReal (M : ℝ) * (K * edist s t) := mul_le_mul' le_rfl hlen
      _ = (M * K : ℝ≥0) * edist s t := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc]
  intro s hs t ht
  simp only [Function.comp_apply]
  rcases le_total s t with hst | hts
  · exact key s hs t ht hst
  · rw [edist_comm ((D.weighted w hw hpos).pt (P s)), edist_comm s t]
    exact key t ht s hs hts

/-- Constant weights scale the actual internal metric; positivity is essential
also for empty families, since `0 * ∞ = 0` in `ℝ≥0∞`. -/
theorem weightedDistOn_const (D : ExtMetric α) (U : Set α) {c : ℝ} (hc : 0 < c)
    (x y : U) : D.weightedDistOn (fun _ => c) U (x, y) =
      ENNReal.ofReal c * D.internal U (x, y) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold weightedDistOn weylDistOn internal
  rw [← internalWith_edist]
  unfold internalWith
  simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [curveLengthWith_edist]
  exact le_antisymm (weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl)
    (ofReal_mul_curveLength_le_weightedLength zero_le_one fun _ _ => le_rfl)

/-- Two-sided local bounds use the actual internal metric on `U`, including
infinite distances. -/
theorem weightedDistOn_bounds (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ x ∈ U, m ≤ w x) (hhi : ∀ x ∈ U, w x ≤ M) (x y : U) :
    ENNReal.ofReal m * D.internal U (x, y) ≤ D.weightedDistOn w U (x, y) ∧
      D.weightedDistOn w U (x, y) ≤ ENNReal.ofReal M * D.internal U (x, y) := by
  constructor
  · rw [← D.weightedDistOn_const U hm]
    exact D.weightedDistOn_mono_weight U hlo (x, y)
  · rw [← D.weightedDistOn_const U hM]
    exact D.weightedDistOn_mono_weight U hhi (x, y)

/-- Exponential-weight bounds, in the form used for Weyl perturbations. -/
theorem weightedDistOn_exp_bounds (D : ExtMetric α) (ξ : ℝ) (f : α → ℝ)
    (U : Set α) {a b : ℝ} (hlo : ∀ x ∈ U, a ≤ ξ * f x)
    (hhi : ∀ x ∈ U, ξ * f x ≤ b) (x y : U) :
    ENNReal.ofReal (Real.exp a) * D.internal U (x, y) ≤
        D.weightedDistOn (fun z => Real.exp (ξ * f z)) U (x, y) ∧
      D.weightedDistOn (fun z => Real.exp (ξ * f z)) U (x, y) ≤
        ENNReal.ofReal (Real.exp b) * D.internal U (x, y) :=
  D.weightedDistOn_bounds _ U (Real.exp_pos a) (Real.exp_pos b)
    (fun z hz => Real.exp_le_exp.mpr (hlo z hz))
    (fun z hz => Real.exp_le_exp.mpr (hhi z hz)) x y

/-- The formula agrees exactly with integration along finite, unit-speed paths;
this is the bridge from the Darboux definition to the paper's arclength integral. -/
theorem weightedDistOn_eq_iInf_unitSpeed (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    (hw : ContinuousOn (w ∘ D.val) (D.pt '' U)) (hpos : ∀ x ∈ U, 0 < w x)
    (x y : α) :
    D.weightedDistOn w U (x, y) =
      ⨅ (L : ℝ) (P : ℝ → D.Space) (_ : 0 ≤ L) (_ : ContinuousOn P (Icc 0 L))
        (_ : HasUnitSpeedOn P (Icc 0 L)) (_ : P 0 = D.pt x) (_ : P L = D.pt y)
        (_ : ∀ t ∈ Icc 0 L, P t ∈ D.pt '' U),
          ∫⁻ t in Icc 0 L, ENNReal.ofReal (w (D.val (P t))) := by
  apply weylDistOn_eq_iInf_unitSpeed hw
  rintro _ ⟨z, hz, rfl⟩
  exact hpos z hz

/-- The weighted length of a unit-speed curve is its integral in the arclength
parameter. -/
theorem weightedLen_eq_lintegral_of_unitSpeed (D : ExtMetric α) (w : α → ℝ)
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : HasUnitSpeedOn (D.pt ∘ P) (Icc a b))
    (hw : ContinuousOn (w ∘ P) (Icc a b)) :
    D.weightedLen w P a b = ∫⁻ t in Icc a b, ENNReal.ofReal (w (P t)) :=
  weightedLength_of_hasUnitSpeedOn hab hP hw

/-- The weighted metric topology controls the original metric topology.
Continuity uses the reused first-exit estimate at the starting point. -/
theorem continuous_from_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) :
    Continuous (D.pt ∘ (D.weighted w hw hpos).val) := by
  refine EMetric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨δ, hδ, hbound⟩ := exists_edist_lt_of_weylDistOn_lt
    (U := D.pt '' univ) (x := D.pt ((D.weighted w hw hpos).val x))
    hw.continuousAt (hpos _) hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [edist_comm] at hy ⊢
  exact hbound (D.pt ((D.weighted w hw hpos).val y)) hy

/-- The actual internal metric of the weighted metric is computed by weighted
arclength paths in `U`. Both sides use their genuine metric topologies. -/
theorem internal_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    (U : Set α) (x y : U) :
    (D.weighted w hw hpos).internal U (x, y) = D.weightedDistOn w U (x, y) := by
  let W := D.weighted w hw hpos
  apply le_antisymm
  · rw [D.weightedDistOn_eq_iInf_unitSpeed w U hw.continuousOn (fun z _ => hpos z)]
    refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc =>
      le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hS => ?_
    let Q : ℝ → α := D.val ∘ P
    have hQc : ContinuousOn (D.pt ∘ Q) (Icc 0 L) := hc
    have hwP : ContinuousOn (w ∘ Q) (Icc 0 L) := hw.comp_continuousOn hc
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hwP).bddAbove
    have hbound : ∀ t ∈ Icc 0 L, w (Q t) ≤ (Real.toNNReal M : ℝ) :=
      fun t ht => (hM ⟨t, ht, rfl⟩).trans (Real.le_coe_toNNReal M)
    have hQW : ContinuousOn (W.pt ∘ Q) (Icc 0 L) :=
      (D.lipschitzOnWith_weighted w hw hpos
        (K := 1) (lipschitzOnWith_of_hasUnitSpeedOn hu) hbound).continuousOn
    have hQWU : MapsTo (W.pt ∘ Q) (Icc 0 L) (W.pt '' U) := by
      intro t ht
      obtain ⟨z, hz, hzeq⟩ := hS t ht
      exact ⟨z, hz, hzeq⟩
    have hx : W.pt (Q 0) = W.pt x := h0
    have hy : W.pt (Q L) = W.pt y := h1
    change internalEDist (W.pt '' U) (W.pt x) (W.pt y) ≤ _
    rw [← hx, ← hy]
    calc internalEDist (W.pt '' U) (W.pt (Q 0)) (W.pt (Q L))
        ≤ W.len Q 0 L := internalEDist_le_curveLength hL hQW hQWU
      _ = D.weightedLen w Q 0 L := D.len_weighted w hw hpos hQc
      _ = ∫⁻ t in Icc 0 L, ENNReal.ofReal (w (D.val (P t))) :=
        D.weightedLen_eq_lintegral_of_unitSpeed w hL hu hwP
  · change D.weightedDistOn w U (x, y) ≤ internalEDist (W.pt '' U) (W.pt x) (W.pt y)
    refine le_iInf fun γ => ?_
    let Q : ℝ → α := W.val ∘ γ.1.extend
    have hQc : ContinuousOn (D.pt ∘ Q) (Icc 0 1) :=
      (D.continuous_from_weighted w hw hpos).comp_continuousOn
        γ.1.continuous_extend.continuousOn
    have hQU : MapsTo Q (Icc 0 1) U := by
      intro t ht
      obtain ⟨z, hz, hzeq⟩ := γ.2 ⟨t, ht⟩
      change W.val (γ.1.extend t) ∈ U
      rw [Path.extend_apply _ ht, ← hzeq]
      exact hz
    have h0 : Q 0 = (x : α) := Path.extend_zero γ.1
    have h1 : Q 1 = (y : α) := Path.extend_one γ.1
    calc D.weightedDistOn w U (x, y) = D.weightedDistOn w U (Q 0, Q 1) := by rw [h0, h1]
      _ ≤ D.weightedLen w Q 0 1 :=
        D.weightedDistOn_le_weightedLen w U ⟨zero_le_one, hQc⟩ hQU
      _ = W.len Q 0 1 := (D.len_weighted w hw hpos hQc).symm
      _ = pathLength γ.1 := rfl

/-- The weighted distance is a length metric for its own metric topology.
This includes disconnected pairs and requires no finite-distance assumption.
The arclength construction intrinsically lengthens the original distance. -/
theorem weighted_isLength (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) :
    (D.weighted w hw hpos).IsLength := by
  intro x y
  have hi : (D.weighted w hw hpos).pt '' univ = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ =>
      ⟨(D.weighted w hw hpos).val z, mem_univ _, rfl⟩⟩
  change internalEDist univ ((D.weighted w hw hpos).pt x)
    ((D.weighted w hw hpos).pt y) = D.weightedDistOn w univ (x, y)
  simpa only [internal, hi] using
    D.internal_weighted w hw hpos univ ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩

/-- Every finite weighted connection has finite original distance. -/
theorem finiteDist_of_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {x y : α}
    (h : (D.weighted w hw hpos).FiniteDist x y) : D.FiniteDist x y := by
  change D.weightedDistOn w univ (x, y) < ∞ at h
  rw [D.weightedDistOn_eq_iInf_unitSpeed w univ hw.continuousOn (fun z _ => hpos z)] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨L, P, hL, _, hu, h0, h1, _, _⟩ := h
  have hxy := edist_le_curveLength P hL
  rw [curveLength_of_hasUnitSpeedOn hu ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩, sub_zero,
    h0, h1] at hxy
  exact hxy.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)

/-- In a length metric, finite-distance components are preserved by a positive
continuous weight. The length assumption is necessary for this converse. -/
theorem finiteDist_weighted_iff (D : ExtMetric α) (hD : D.IsLength) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (x y : α) :
    (D.weighted w hw hpos).FiniteDist x y ↔ D.FiniteDist x y := by
  refine ⟨D.finiteDist_of_weighted w hw hpos, fun h => ?_⟩
  have hInt : internalEDist univ (D.pt x) (D.pt y) < ∞ := by
    rw [hD x y]
    exact h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hInt
  have hc : ContinuousOn γ.1.extend (Icc 0 1) := γ.1.continuous_extend.continuousOn
  have hS : MapsTo γ.1.extend (Icc 0 1) (D.pt '' univ) :=
    fun t _ => ⟨D.val (γ.1.extend t), mem_univ _, rfl⟩
  have hfin := weylDistOn_ne_top zero_le_one hc hS
    (hw.comp_continuousOn hc) (ne_top_of_lt hγ)
  rw [Path.extend_zero, Path.extend_one] at hfin
  exact lt_top_iff_ne_top.mpr hfin

/-- In particular, weighting a length metric leaves its nonsingular points
unchanged. -/
theorem nonsingular_weighted_iff (D : ExtMetric α) (hD : D.IsLength) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (x : α) :
    (D.weighted w hw hpos).Nonsingular x ↔ D.Nonsingular x := by
  simp only [Nonsingular, D.finiteDist_weighted_iff hD w hw hpos]

/-- Chain rule for arclength weighting. The proof reuses the generic integral
chain rule after natural parametrization by original arclength. -/
theorem weightedLen_weighted (D : ExtMetric α) (w v : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hv : Continuous (v ∘ D.val))
    (hposw : ∀ x, 0 < w x) (hposv : ∀ x, 0 < v x)
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) :
    (D.weighted w hw hposw).weightedLen v P a b =
      D.weightedLen (fun z => v z * w z) P a b := by
  let W := D.weighted w hw hposw
  let Q : ℝ → D.Space := D.pt ∘ P
  have hvw : Continuous ((fun z => v z * w z) ∘ D.val) := hv.mul hw
  by_cases hL : curveLength Q a b = ⊤
  · obtain ⟨m, M, hm, hbounds⟩ := exists_bounds_along hvw.continuousOn
      (fun z _ => mul_pos (hposv _) (hposw _)) hab hP (mapsTo_univ _ _)
    have hR : D.weightedLen (fun z => v z * w z) P a b = ⊤ :=
      weightedLength_eq_top hm hab (fun t ht => (hbounds t ht).1) hL
    have hWL : curveLength (W.pt ∘ P) a b = ⊤ := by
      rw [show curveLength (W.pt ∘ P) a b = W.len P a b from rfl,
        D.len_weighted w hw hposw hP]
      obtain ⟨m, M, hm, hbounds⟩ := exists_bounds_along hw.continuousOn
        (fun z _ => hposw _) hab hP (mapsTo_univ _ _)
      exact weightedLength_eq_top hm hab (fun t ht => (hbounds t ht).1) hL
    obtain ⟨m, M, hm, hbounds⟩ := exists_bounds_along hv.continuousOn
      (fun z _ => hposv _) hab hP (mapsTo_univ _ _)
    rw [hR]
    exact weightedLength_eq_top hm hab (fun t ht => (hbounds t ht).1) hWL
  let ℓ := (curveLength Q a b).toReal
  obtain ⟨hu, hcR, _, _, _⟩ := lengthParam_props hab hP hL (mapsTo_univ Q _)
  let R : ℝ → α := D.val ∘ lengthParam Q a b
  have hRc : ContinuousOn (D.pt ∘ R) (Icc 0 ℓ) := hcR
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hRHS : D.weightedLen (fun z => v z * w z) P a b =
      ∫⁻ t in Icc 0 ℓ, ENNReal.ofReal (v (R t) * w (R t)) := by
    change weightedLength ((fun z => v z * w z) ∘ D.val) Q a b = _
    rw [weightedLength_eq_lengthParam hab hP hL,
      weightedLength_of_hasUnitSpeedOn hℓ0 hu (hvw.comp_continuousOn hcR)]
    rfl
  let σ := variationOnFromTo Q (Icc a b) a
  have hbv : BoundedVariationOn Q (Icc a b) := hL
  have hσm : MonotoneOn σ (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ⟨le_rfl, hab⟩
  have hσc : ContinuousOn σ (Icc a b) := continuousOn_variationOnFromTo hab hP hL
  have hσa : σ a = 0 := variationOnFromTo.self _ _ _
  have hσb : σ b = ℓ := by
    rw [show σ b = variationOnFromTo Q (Icc a b) a b from rfl,
      variationOnFromTo.eq_of_le _ _ hab, inter_self]
    rfl
  have hLHS : W.weightedLen v P a b = W.weightedLen v R 0 ℓ := by
    have hcomp := weightedLength_comp_monotoneOn (w := v ∘ W.val) (P := W.pt ∘ R)
      hab hσc hσm
    rw [hσa, hσb] at hcomp
    rw [weightedLen, weightedLen, ← hcomp]
    refine weightedLength_congr fun t ht => ?_
    change W.pt (P t) = W.pt (D.val (lengthParam Q a b (σ t)))
    rw [lengthParam_variationOnFromTo hL ht]
    rfl
  have hlen : ∀ u t, 0 ≤ u → u ≤ t → t ≤ ℓ →
      curveLength (W.pt ∘ R) u t = ∫⁻ τ in Icc u t, ENNReal.ofReal (w (R τ)) := by
    intro u t hu0 hut htℓ
    rw [show curveLength (W.pt ∘ R) u t = W.len R u t from rfl,
      D.len_weighted w hw hposw (hRc.mono (Icc_subset_Icc hu0 htℓ))]
    exact D.weightedLen_eq_lintegral_of_unitSpeed w hut
      (hasUnitSpeedOn_mono_Icc hu hu0 htℓ)
      ((hw.comp_continuousOn hcR).mono (Icc_subset_Icc hu0 htℓ))
  have hfin : curveLength (W.pt ∘ R) 0 ℓ ≠ ⊤ := by
    rw [show curveLength (W.pt ∘ R) 0 ℓ = W.len R 0 ℓ from rfl,
      D.len_weighted w hw hposw hRc]
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hw.comp_continuousOn hcR)).bddAbove
    apply weightedLength_ne_top (w := w ∘ D.val) (P := D.pt ∘ R) (M := M)
      (fun t ht => hM ⟨t, ht, rfl⟩)
    change curveLength (lengthParam Q a b) 0 ℓ ≠ ⊤
    rwa [curveLength_lengthParam hab hP hL]
  rw [hLHS]
  change weightedLength (v ∘ W.val) (W.pt ∘ R) 0 ℓ = _
  rw [weightedLength_eq_lintegral_of_curveLength (Y := W.Space) (v := v ∘ W.val)
    hℓ0 hlen hfin (hv.comp_continuousOn hcR), hRHS]
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ =>
    (ENNReal.ofReal_mul (hposv (R t)).le).symm

/-- Finite original rectifiable curves are continuous for the weighted metric.
Natural parametrization reduces this to the bounded-weight Lipschitz estimate. -/
theorem continuousOn_weighted_of_len_ne_top (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hL : D.len P a b ≠ ⊤) :
    ContinuousOn ((D.weighted w hw hpos).pt ∘ P) (Icc a b) := by
  let Q := D.pt ∘ P
  let ℓ := (curveLength Q a b).toReal
  let R : ℝ → α := D.val ∘ lengthParam Q a b
  let σ := variationOnFromTo Q (Icc a b) a
  have hσc : ContinuousOn σ (Icc a b) := continuousOn_variationOnFromTo hab hP hL
  have hσmaps : MapsTo σ (Icc a b) (Icc 0 ℓ) := by
    intro t ht
    rw [← variationOnFromTo_image_Icc hab hP hL]
    exact ⟨t, ht, rfl⟩
  have hRc : ContinuousOn (D.pt ∘ R) (Icc 0 ℓ) :=
    (lipschitzOnWith_lengthParam hab hP hL).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hw.comp_continuousOn hRc)).bddAbove
  have hbound : ∀ t ∈ Icc 0 ℓ, w (R t) ≤ (Real.toNNReal M : ℝ) :=
    fun t ht => (hM ⟨t, ht, rfl⟩).trans (Real.le_coe_toNNReal M)
  have hRW := (D.lipschitzOnWith_weighted w hw hpos
    (lipschitzOnWith_lengthParam hab hP hL) hbound).continuousOn
  apply (hRW.comp hσc hσmaps).congr
  intro t ht
  change (D.weighted w hw hpos).pt (P t) =
    (D.weighted w hw hpos).pt (D.val (lengthParam Q a b (σ t)))
  rw [lengthParam_variationOnFromTo hL ht]
  rfl

/-- Finite rectifiability is preserved, with continuity in each metric's own
topology. -/
theorem rectifiable_weighted_iff (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b) :
    (ContinuousOn ((D.weighted w hw hpos).pt ∘ P) (Icc a b) ∧
        (D.weighted w hw hpos).len P a b ≠ ⊤) ↔
      (ContinuousOn (D.pt ∘ P) (Icc a b) ∧ D.len P a b ≠ ⊤) := by
  have hlen (hc : ContinuousOn (D.pt ∘ P) (Icc a b)) :
      (D.weighted w hw hpos).len P a b ≠ ⊤ ↔ D.len P a b ≠ ⊤ := by
    rw [D.len_weighted w hw hpos hc]
    change weightedLength (w ∘ D.val) (D.pt ∘ P) a b ≠ ⊤ ↔
      curveLength (D.pt ∘ P) a b ≠ ⊤
    rw [← curveLengthWith_weylDistOn isOpen_univ hw.continuousOn hc (mapsTo_univ _ _)]
    exact curveLengthWith_weylDistOn_ne_top_iff isOpen_univ hw.continuousOn
      (fun x _ => hpos _) hab hc (mapsTo_univ _ _)
  constructor
  · rintro ⟨hc, hfin⟩
    have hDc : ContinuousOn (D.pt ∘ P) (Icc a b) :=
      (D.continuous_from_weighted w hw hpos).comp_continuousOn hc
    exact ⟨hDc, (hlen hDc).mp hfin⟩
  · rintro ⟨hc, hfin⟩
    exact ⟨D.continuousOn_weighted_of_len_ne_top w hw hpos hab hc hfin,
      (hlen hc).mpr hfin⟩

/-- Successive continuous positive weightings multiply their weights.
The second weight is continuous for the weighted topology because the weighted
metric topology controls the original one. -/
theorem weighted_comp (D : ExtMetric α) (w v : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hv : Continuous (v ∘ D.val))
    (hposw : ∀ x, 0 < w x) (hposv : ∀ x, 0 < v x) :
    (D.weighted w hw hposw).weighted v
        (hv.comp (D.continuous_from_weighted w hw hposw)) hposv =
      D.weighted (fun z => v z * w z) (hv.mul hw)
        (fun z => mul_pos (hposv z) (hposw z)) := by
  let W := D.weighted w hw hposw
  apply ExtMetric.ext
  rintro ⟨x, y⟩
  change W.weightedDistOn v univ (x, y) = D.weightedDistOn (fun z => v z * w z) univ (x, y)
  apply le_antisymm
  · rw [D.weightedDistOn_eq_iInf_unitSpeed (fun z => v z * w z) univ (hv.mul hw).continuousOn
      (fun z _ => mul_pos (hposv z) (hposw z))]
    refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc =>
      le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    let Q : ℝ → α := D.val ∘ P
    have hQc : ContinuousOn (D.pt ∘ Q) (Icc 0 L) := hc
    have hwP : ContinuousOn (w ∘ Q) (Icc 0 L) := hw.comp_continuousOn hc
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hwP).bddAbove
    have hbound : ∀ t ∈ Icc 0 L, w (Q t) ≤ (Real.toNNReal M : ℝ) :=
      fun t ht => (hM ⟨t, ht, rfl⟩).trans (Real.le_coe_toNNReal M)
    have hQW : ContinuousOn (W.pt ∘ Q) (Icc 0 L) :=
      (D.lipschitzOnWith_weighted w hw hposw
        (K := 1) (lipschitzOnWith_of_hasUnitSpeedOn hu) hbound).continuousOn
    have h0Q : Q 0 = x := h0
    have h1Q : Q L = y := h1
    have hle := W.weightedDistOn_le_weightedLen v univ ⟨hL, hQW⟩ (mapsTo_univ Q _)
    rw [h0Q, h1Q] at hle
    calc W.weightedDistOn v univ (x, y) ≤ W.weightedLen v Q 0 L := hle
      _ = D.weightedLen (fun z => v z * w z) Q 0 L :=
        D.weightedLen_weighted w v hw hv hposw hposv hL hQc
      _ = ∫⁻ t in Icc 0 L, ENNReal.ofReal (v (D.val (P t)) * w (D.val (P t))) :=
        D.weightedLen_eq_lintegral_of_unitSpeed _ hL hu ((hv.mul hw).comp_continuousOn hc)
  · change D.weightedDistOn (fun z => v z * w z) univ (x, y) ≤
      weylDistOn (v ∘ W.val) (W.pt '' univ) (W.pt x) (W.pt y)
    refine le_weylDistOn fun P hc h0 h1 _ => ?_
    let Q : ℝ → α := W.val ∘ P
    have hQc : ContinuousOn (D.pt ∘ Q) (Icc 0 1) :=
      (D.continuous_from_weighted w hw hposw).comp_continuousOn hc
    have h0Q : Q 0 = x := h0
    have h1Q : Q 1 = y := h1
    have hle := D.weightedDistOn_le_weightedLen (fun z => v z * w z) univ
      ⟨zero_le_one, hQc⟩ (mapsTo_univ Q _)
    rw [h0Q, h1Q] at hle
    calc D.weightedDistOn (fun z => v z * w z) univ (x, y)
        ≤ D.weightedLen (fun z => v z * w z) Q 0 1 := hle
      _ = W.weightedLen v Q 0 1 :=
        (D.weightedLen_weighted w v hw hv hposw hposv zero_le_one hQc).symm
      _ = weightedLength (v ∘ W.val) P 0 1 := rfl

end ExtMetric
end PositiveQMetric
