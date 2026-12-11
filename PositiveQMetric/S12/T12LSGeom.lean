import PositiveQMetric.S12.T12LSCode
import PositiveQMetric.S11.B_23

/-!
# T12-LS (2/4): the code-level all-arm event sits between Lemma 12.9's output and the shell

Packet T12-LS. For an actual metric `D` (code `fun u v => D (u, v)`):

* `t12ls_codeGood_of_connector` (**Lemma 12.9's output ⇒ code event**): the actual-connector
  conclusion `S11.B_ActualConnectorInput` of one band `I ⊂ O` with working set `W` and constant `C`
  gives `CodeGood D Kp W I O C` for every `Kp` (a code arm extends to a literal arm on `[0,1]`).
* `t12ls_allArm_of_codeGood` (**code event ⇒ all-arm shell**): `CodeGood D W W I O C` gives the
  literal all-arm property `S15.AllArmAnnulus D hole outer univ K (2C)` whenever
  `hole ⊆ I`, `O ⊆ outer`, `closure I ⊆ O`, `band I O ⊆ W ⊆ K` (every crossing curve contains an arm,
  `S11.B_extract_arm`; its affine code is a code arm of no larger length).
* `t12ls_gIn_scale`, `t12ls_gIn_eq_of_sameInternal`: the codes scale with the metric and depend only
  on internal metrics on a set containing `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.T12LS

variable {d : ℕ}

/-! ## The internal code of an actual metric -/

theorem t12ls_gIn_eq (D : ExtMetric (Space d)) (K : Set (Space d)) (x y : Space d) :
    gIn (fun u v => D (u, v)) K x y = internalEDist (D.pt '' K) (D.pt x) (D.pt y) := by
  rw [gIn_def, ← t21r2_localRho_eq_csi]
  rfl

theorem t12ls_le_gIn (D : ExtMetric (Space d)) (K : Set (Space d)) (x y : Space d) :
    D (x, y) ≤ gIn (fun u v => D (u, v)) K x y := by
  rw [t12ls_gIn_eq]
  calc D (x, y) = edist (D.pt x) (D.pt y) := (D.edist_pt x y).symm
    _ ≤ _ := edist_le_internalEDist _ _ _

theorem t12ls_gIn_scale (D : ExtMetric (Space d)) (c : ℝ) (hc : 0 < c) (K : Set (Space d)) :
    gIn (fun u v => (D.scale c hc) (u, v)) K =
      fun x y => ENNReal.ofReal c * gIn (fun u v => D (u, v)) K x y := by
  funext x y
  rw [t12ls_gIn_eq, t12ls_gIn_eq]
  exact t21r2_localRho_scale D c hc K x y

theorem t12ls_gIn_eq_of_sameInternal {A A' : ExtMetric (Space d)} {V K : Set (Space d)}
    (hKV : K ⊆ V) (h : E24SameInternal A A' V) :
    gIn (fun u v => A (u, v)) K = gIn (fun u v => A' (u, v)) K := by
  funext x y
  rw [t12ls_gIn_eq, t12ls_gIn_eq]
  exact (e24_internal_eq_of_sameInternal hKV h x y).symm

/-- Scaling the metric does not change the code-level event. -/
theorem t12ls_codeGood_scale (D : ExtMetric (Space d)) (c : ℝ) (hc : 0 < c)
    (Kp W : Set (Space d)) (I O : RationalCube d) (C : ℝ≥0) :
    CodeGood (fun u v => (D.scale c hc) (u, v)) Kp W I O C ↔
      CodeGood (fun u v => D (u, v)) Kp W I O C := by
  unfold CodeGood
  rw [t12ls_gIn_scale, t12ls_gIn_scale]
  exact t12ls_codeGoodG_scale (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-! ## Code arms are literal arms -/

/-- A code uniformly continuous for a code dominating `D` is `D`-continuous. -/
theorem t12ls_continuous_of_uCode (D : ExtMetric (Space d)) {g : Space d → Space d → ℝ≥0∞}
    (hg : ∀ x y, D (x, y) ≤ g x y) {R : E24Curve d} (hR : UCode g R) :
    Continuous (fun τ : Icc (0 : ℝ) 1 => D.pt (R τ)) := by
  rw [EMetric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  obtain ⟨m, hm⟩ := hR k
  have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  refine ⟨ENNReal.ofReal ((m : ℝ) + 1)⁻¹, ENNReal.ofReal_pos.2 hpos, fun {τ} hτ => ?_⟩
  have hd : dist τ τ₀ ≤ ((m : ℝ) + 1)⁻¹ := by
    rw [edist_dist] at hτ
    exact ((ENNReal.ofReal_lt_ofReal_iff hpos).1 hτ).le
  calc edist (D.pt (R τ)) (D.pt (R τ₀)) = D (R τ, R τ₀) := rfl
    _ ≤ g (R τ) (R τ₀) := hg _ _
    _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := hm τ τ₀ hd
    _ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    _ < ε := hk

/-- **Lemma 12.9's output gives the code-level event.** -/
theorem t12ls_codeGood_of_connector (D : ExtMetric (Space d)) {Kp W : Set (Space d)}
    {I O : RationalCube d} {C : ℝ≥0}
    (h : S11.B_ActualConnectorInput D (fun _ : Unit => I) (fun _ => O) (fun _ => W)
      (fun _ => True) C) :
    CodeGood (fun u v => D (u, v)) Kp W I O C := by
  rintro P Q ⟨hPa, hQa, t₀, ht, htW⟩
  have harm : ∀ R : E24Curve d, CodeArm (gIn (fun u v => D (u, v)) Kp) I O R →
      S11.B_IsArm D I O (IccExtend zero_le_one R) 0 1 ∧
        D.len (IccExtend zero_le_one R) 0 1 ≤ lenC (gIn (fun u v => D (u, v)) Kp) R := by
    rintro R ⟨hb, he, hu, hl⟩
    have hlen : D.len (IccExtend zero_le_one R) 0 1 ≤ lenC (gIn (fun u v => D (u, v)) Kp) R := by
      rw [← e24_curveLengthWith_eq_len]
      exact HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ => t12ls_le_gIn D Kp _ _
    refine ⟨⟨⟨zero_le_one, ?_⟩, hlen.trans_lt hl, fun x _ => hb _, he⟩, hlen⟩
    exact ((t12ls_continuous_of_uCode D (t12ls_le_gIn D Kp) hu).comp
      continuous_projIcc).continuousOn
  obtain ⟨hParm, hPlen⟩ := harm P hPa
  obtain ⟨hQarm, hQlen⟩ := harm Q hQa
  obtain ⟨σ, -, σ', -, γ, hγW, hγlen⟩ := h () trivial _ _ 0 1 0 1 hParm hQarm
  have h1 : gIn (fun u v => D (u, v)) W (IccExtend zero_le_one P σ)
      (IccExtend zero_le_one Q σ') ≤ LQGMetric.MetricGeometry.pathLength γ := by
    rw [t12ls_gIn_eq]
    exact internalEDist_le_pathLength γ fun u => ⟨D.val (γ u), hγW u, rfl⟩
  have h2 : LQGMetric.MetricGeometry.pathLength γ ≤
      (C : ℝ≥0∞) * (lenC (gIn (fun u v => D (u, v)) Kp) P +
        lenC (gIn (fun u v => D (u, v)) Kp) Q) :=
    hγlen.trans (by gcongr)
  have h3 := htW (projIcc 0 1 zero_le_one σ) (projIcc 0 1 zero_le_one σ')
  exact absurd ((h3.trans_le (h1.trans h2)).trans ht) (lt_irrefl _)

/-! ## Literal arms give code arms -/

/-- Small parameter steps have small length (continuity of the length function). -/
theorem t12ls_curveLength_small_aux {X : Type*} [PseudoEMetricSpace X] {Q : ℝ → X} {s t : ℝ}
    (hbv : BoundedVariationOn Q (Icc s t)) (hL : curveLength Q s t ≠ ∞)
    (hs : s ∈ Icc s t) {σ σ' : ℝ} (hσ : σ ∈ Icc s t) (hσ' : σ' ∈ Icc s t) (hle : σ ≤ σ')
    {ε : ℝ} (hd : dist (variationOnFromTo Q (Icc s t) s σ)
      (variationOnFromTo Q (Icc s t) s σ') < ε) (hε : 0 < ε) :
    curveLength Q σ σ' < ENNReal.ofReal ε := by
  have hsub : Icc σ σ' ⊆ Icc s t := Icc_subset_Icc hσ.1 hσ'.2
  have hfin : eVariationOn Q (Icc σ σ') ≠ ∞ :=
    ne_top_of_le_ne_top hL (eVariationOn.mono Q hsub)
  have hadd := variationOnFromTo.add hbv.locallyBoundedVariationOn hs hσ hσ'
  have heq : variationOnFromTo Q (Icc s t) σ σ' = (eVariationOn Q (Icc σ σ')).toReal := by
    rw [variationOnFromTo.eq_of_le Q (Icc s t) hle, inter_eq_right.2 hsub]
  rw [Real.dist_eq] at hd
  have h1 : (eVariationOn Q (Icc σ σ')).toReal < ε := by
    rw [← heq]
    have h2 := le_abs_self (variationOnFromTo Q (Icc s t) s σ' - variationOnFromTo Q (Icc s t) s σ)
    rw [abs_sub_comm] at h2
    linarith
  unfold curveLength
  rw [← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 h1

theorem t12ls_curveLength_small {X : Type*} [EMetricSpace X] {Q : ℝ → X} {s t : ℝ}
    (hQ : ContinuousOn Q (Icc s t)) (hL : curveLength Q s t ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ ∈ Icc s t, ∀ σ' ∈ Icc s t, σ ≤ σ' → σ' - σ < δ →
      curveLength Q σ σ' < ENNReal.ofReal ε := by
  rcases lt_or_ge t s with hts | hst
  · exact ⟨1, one_pos, fun σ hσ => absurd (hσ.1.trans hσ.2) (not_le.2 hts)⟩
  have hbv : BoundedVariationOn Q (Icc s t) := boundedVariationOn_of_curveLength_ne_top hL
  have hV : ContinuousOn (variationOnFromTo Q (Icc s t) s) (Icc s t) :=
    HigherDimLQGMetric.continuousOn_variationOnFromTo hst hQ hL
  obtain ⟨δ, hδ, hδV⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hV) ε hε
  refine ⟨δ, hδ, fun σ hσ σ' hσ' hle hlt => ?_⟩
  exact t12ls_curveLength_small_aux hbv hL (left_mem_Icc.2 hst) hσ hσ' hle
    (hδV σ hσ σ' hσ' (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hlt)) hε

theorem t12ls_aff_mem {s t : ℝ} (hst : s ≤ t) (τ : Icc (0 : ℝ) 1) :
    s + (t - s) * (τ : ℝ) ∈ Icc s t := by
  have h1 := mul_nonneg (sub_nonneg.2 hst) τ.2.1
  have h2 := mul_le_of_le_one_right (sub_nonneg.2 hst) τ.2.2
  constructor <;> linarith

/-- The affine code of a curve on `[s, t]`. -/
def affCode (P : ℝ → Space d) (s t : ℝ) (hP : ContinuousOn P (Icc s t)) (hst : s ≤ t) :
    E24Curve d :=
  ⟨fun τ => P (s + (t - s) * (τ : ℝ)),
    hP.comp_continuous (f := fun τ : Icc (0 : ℝ) 1 => s + (t - s) * (τ : ℝ)) (by fun_prop)
      (t12ls_aff_mem hst)⟩

theorem affCode_apply (P : ℝ → Space d) (s t : ℝ) (hP : ContinuousOn P (Icc s t)) (hst : s ≤ t)
    (τ : Icc (0 : ℝ) 1) : affCode P s t hP hst τ = P (s + (t - s) * (τ : ℝ)) := rfl

/-- The code length of the affine code is at most the actual length. -/
theorem t12ls_lenC_affCode_le (D : ExtMetric (Space d)) {W : Set (Space d)} {P : ℝ → Space d}
    {s t : ℝ} (hP : ContinuousOn P (Icc s t)) (hst : s ≤ t)
    (hD : ContinuousOn (D.pt ∘ P) (Icc s t)) (hW : MapsTo P (Icc s t) W) :
    lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hP hst) ≤ D.len P s t := by
  unfold lenC HigherDimLQGMetric.curveLengthWith
  refine HigherDimLQGMetric.partitionSup_le fun p => ?_
  set w : ℕ → ℝ := fun i => s + (t - s) * p.t (min i p.n) with hw
  have hmono : Monotone w := fun i j hij => by
    have := p.le_t (min_le_min_right p.n hij) (min_le_right _ _)
    have hts : 0 ≤ t - s := sub_nonneg.2 hst
    simp only [hw]
    gcongr
  have hmem : ∀ i, w i ∈ Icc s t := fun i =>
    t12ls_aff_mem hst ⟨_, p.mem_Icc (min_le_right i p.n)⟩
  have hsum := sum_internalEDist_le_curveLength (Y := D.pt '' W) hD
    (fun x hx => ⟨P x, hW hx, rfl⟩) hmono hmem p.n
  refine le_trans (le_of_eq ?_) hsum
  unfold HigherDimLQGMetric.IccPartition.sum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : p.t i ∈ Icc (0 : ℝ) 1 := p.mem_Icc hi.le
  have h2 : p.t (i + 1) ∈ Icc (0 : ℝ) 1 := p.mem_Icc hi
  have e1 : min i p.n = i := min_eq_left hi.le
  have e2 : min (i + 1) p.n = i + 1 := min_eq_left hi
  simp only [hw, e1, e2]
  rw [IccExtend_of_mem _ _ h1, IccExtend_of_mem _ _ h2, t12ls_gIn_eq, internalEDist_comm]
  rfl

/-- The affine code of a finite `D`-curve in `W` is uniformly continuous for the internal code. -/
theorem t12ls_uCode_affCode (D : ExtMetric (Space d)) {W : Set (Space d)} {P : ℝ → Space d}
    {s t : ℝ} (hP : ContinuousOn P (Icc s t)) (hst : s ≤ t)
    (hD : ContinuousOn (D.pt ∘ P) (Icc s t)) (hW : MapsTo P (Icc s t) W)
    (hL : D.len P s t ≠ ∞) :
    UCode (gIn (fun u v => D (u, v)) W) (affCode P s t hP hst) := by
  intro k
  have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := t12ls_curveLength_small hD hL hk
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - s) / δ)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkey : ∀ a b : Icc (0 : ℝ) 1, (a : ℝ) ≤ b → dist a b ≤ ((m : ℝ) + 1)⁻¹ →
      gIn (fun u v => D (u, v)) W (P (s + (t - s) * (a : ℝ))) (P (s + (t - s) * (b : ℝ))) ≤
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro a b hab hd
    have hσa := t12ls_aff_mem hst a
    have hσb := t12ls_aff_mem hst b
    have hts : 0 ≤ t - s := sub_nonneg.2 hst
    have hle : s + (t - s) * (a : ℝ) ≤ s + (t - s) * (b : ℝ) := by gcongr
    have hba : (b : ℝ) - a ≤ ((m : ℝ) + 1)⁻¹ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at hd
      exact hd
    have hlt : s + (t - s) * (b : ℝ) - (s + (t - s) * (a : ℝ)) < δ := by
      have h1 : t - s < m * δ := by rwa [div_lt_iff₀ hδ] at hm
      have h2 : (t - s) * ((b : ℝ) - a) ≤ (t - s) * ((m : ℝ) + 1)⁻¹ := by gcongr
      have h3 : (t - s) * ((m : ℝ) + 1)⁻¹ < δ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hm1]
        nlinarith
      nlinarith
    rw [t12ls_gIn_eq]
    calc internalEDist (D.pt '' W) (D.pt (P (s + (t - s) * (a : ℝ))))
          (D.pt (P (s + (t - s) * (b : ℝ))))
        ≤ curveLength (D.pt ∘ P) (s + (t - s) * (a : ℝ)) (s + (t - s) * (b : ℝ)) :=
          internalEDist_le_curveLength hle (hD.mono (Icc_subset_Icc hσa.1 hσb.2))
            fun x hx => ⟨P x, hW ⟨hσa.1.trans hx.1, hx.2.trans hσb.2⟩, rfl⟩
      _ ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := (hsmall _ hσa _ hσb hle hlt).le
      _ = ((k : ℝ≥0∞) + 1)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
  refine ⟨m, fun τ τ' hττ => ?_⟩
  rcases le_total (τ : ℝ) τ' with h | h
  · exact hkey τ τ' h hττ
  · have := hkey τ' τ h (by rwa [dist_comm])
    rw [affCode_apply, affCode_apply, t12ls_gIn_eq, internalEDist_comm, ← t12ls_gIn_eq]
    exact this

/-- A literal arm gives a code arm of no larger length. -/
theorem t12ls_codeArm_affCode (D : ExtMetric (Space d)) {W : Set (Space d)}
    {I O : RationalCube d} (hband : S11.B_band I O ⊆ W) {R : ℝ → Space d} {x y : ℝ}
    (hRc : ContinuousOn R (Icc x y)) (hxy : x ≤ y) (harm : S11.B_IsArm D I O R x y) :
    CodeArm (gIn (fun u v => D (u, v)) W) I O (affCode R x y hRc hxy) ∧
      lenC (gIn (fun u v => D (u, v)) W) (affCode R x y hRc hxy) ≤ D.len R x y := by
  obtain ⟨hcurve, hfin, hmaps, hends⟩ := harm
  have hW : MapsTo R (Icc x y) W := fun u hu => hband (hmaps hu)
  have hlen := t12ls_lenC_affCode_le D hRc hxy hcurve.2 hW
  have h0 : affCode R x y hRc hxy (e24p01 0) = R x := by
    rw [affCode_apply, e24p01_val (left_mem_Icc.2 zero_le_one)]
    congr 1; ring
  have h1 : affCode R x y hRc hxy (e24p01 1) = R y := by
    rw [affCode_apply, e24p01_val (right_mem_Icc.2 zero_le_one)]
    congr 1; ring
  refine ⟨⟨fun τ => hmaps (t12ls_aff_mem hxy τ), ?_,
    t12ls_uCode_affCode D hRc hxy hcurve.2 hW hfin.ne, hlen.trans_lt hfin⟩, hlen⟩
  rw [h0, h1]
  exact hends

/-! ## The code event gives the all-arm shell -/

/-- **`CodeGood` gives the literal all-arm property with constant `2C`.** -/
theorem t12ls_allArm_of_codeGood (D : ExtMetric (Space d)) {W hole outer K : Set (Space d)}
    {I O : RationalCube d} {C : ℝ≥0} (hC : 0 < C)
    (hIO : closure I.openSet ⊆ O.openSet) (hband : S11.B_band I O ⊆ W) (hWK : W ⊆ K)
    (hhole : hole ⊆ I.openSet) (houter : O.openSet ⊆ outer)
    (hG : CodeGood (fun u v => D (u, v)) W W I O C) :
    S15.AllArmAnnulus D hole outer univ K (2 * (C : ℝ)) := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf _ _ hPa hPb hQa hQb
  obtain ⟨s, t, has, hst, htb, hParm⟩ := S11.B_extract_arm D hP hPc hPf I O hIO
    (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1) (hhole hPa) (fun h => hPb (houter h))
  obtain ⟨s', t', hcs, hst', hte, hQarm⟩ := S11.B_extract_arm D hQ hQc hQf I O hIO
    (left_mem_Icc.2 hQ.1) (right_mem_Icc.2 hQ.1) (hhole hQa) (fun h => hQb (houter h))
  have hPc' : ContinuousOn P (Icc s t) := hPc.mono (Icc_subset_Icc has htb)
  have hQc' : ContinuousOn Q (Icc s' t') := hQc.mono (Icc_subset_Icc hcs hte)
  obtain ⟨hPcode, hPlen⟩ := t12ls_codeArm_affCode D hband hPc' hst hParm
  obtain ⟨hQcode, hQlen⟩ := t12ls_codeArm_affCode D hband hQc' hst' hQarm
  -- positivity and finiteness of the total length
  have hpos : 0 < D.len P a b := by
    refine lt_of_lt_of_le ?_ (D.le_len P hP.1)
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [D.eq_zero_iff] at h0
    exact hPb (houter (h0 ▸ hIO (subset_closure (hhole hPa))))
  set S := D.len P a b + D.len Q c e with hS
  have hS0 : S ≠ 0 := (pos_iff_ne_zero.1 (lt_of_lt_of_le hpos le_self_add))
  have hStop : S ≠ ∞ := (ENNReal.add_lt_top.2 ⟨hPf, hQf⟩).ne
  have hcode_le : lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) +
      lenC (gIn (fun u v => D (u, v)) W) (affCode Q s' t' hQc' hst') ≤ S :=
    add_le_add (hPlen.trans (curveLength_mono _ has htb))
      (hQlen.trans (curveLength_mono _ hcs hte))
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCS : (C : ℝ≥0∞) * S < 2 * (C : ℝ≥0∞) * S := by
    rw [two_mul, add_mul]
    exact ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hStop)
      (mul_ne_zero hC0 hS0)
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between
    ((by gcongr : (C : ℝ≥0∞) * (lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) +
      lenC (gIn (fun u v => D (u, v)) W) (affCode Q s' t' hQc' hst')) ≤ (C : ℝ≥0∞) * S).trans_lt hCS)
  have hnot : ¬ ∀ u v : Icc (0 : ℝ) 1, t₀ < gIn (fun u v => D (u, v)) W
      (affCode P s t hPc' hst u) (affCode Q s' t' hQc' hst' v) := fun hall =>
    hG _ _ ⟨hPcode, hQcode, t₀, ht₀, hall⟩
  simp only [not_forall, not_lt] at hnot
  obtain ⟨u, v, huv⟩ := hnot
  have hσ := t12ls_aff_mem hst u
  have hσ' := t12ls_aff_mem hst' v
  have hPW : P (s + (t - s) * (u : ℝ)) ∈ W := hband (hParm.2.2.1 hσ)
  have hQW : Q (s' + (t' - s') * (v : ℝ)) ∈ W := hband (hQarm.2.2.1 hσ')
  have hB : D.internal W (⟨_, hPW⟩, ⟨_, hQW⟩) < ENNReal.ofReal (2 * (C : ℝ)) * S := by
    have e : ENNReal.ofReal (2 * (C : ℝ)) = 2 * (C : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [e]
    refine lt_of_le_of_lt ?_ ht₀'
    refine le_trans (le_of_eq ?_) huv
    rw [affCode_apply, affCode_apply, t12ls_gIn_eq]
    rfl
  obtain ⟨γ, e₁, f₁, hγ, hγW, hγ1, hγ2, hγlen⟩ := exists_constrained_curve_lt D W _ hB
  exact ⟨_, Icc_subset_Icc has htb hσ, _, Icc_subset_Icc hcs hte hσ', γ, e₁, f₁, hγ,
    fun x hx => ⟨mem_univ _, hWK (hγW hx)⟩, hγ1, hγ2, hγlen.le⟩

end PositiveQMetric.T12LS

#print axioms PositiveQMetric.T12LS.t12ls_codeGood_of_connector
#print axioms PositiveQMetric.T12LS.t12ls_allArm_of_codeGood
#print axioms PositiveQMetric.T12LS.t12ls_codeGood_scale
