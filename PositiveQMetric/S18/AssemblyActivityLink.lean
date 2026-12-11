import PositiveQMetric.S18.AssemblyCanonicalSurvivorFull

/-!
# From S17's activity of a label's visit code to the output event's rational activity

S17's path obligation (`localPathObligation`) is stated on the code of one label's visit: its
first disjunct is `ActiveInterval D E w U b c₁ (IccExtend code)` at the field of the sample with
S17's weight `w`. The output event (`s18ActEvent`, `s18EvActCount`) counts **rational** activity
with weight `1` at the base field along the whole base path. This file links the two:

* `activeInterval_of_code`: an active interval of the code `σ ↦ γ(u + σ(v − u))` is an active
  interval of `γ` (affine reparametrization of the weighted length);
* `activeInterval_mono_thr`: lowering the threshold keeps activity;
* `activeInterval_transfer`: activity transfers between metric/weight pairs whose weighted
  lengths (on `U`-contained pieces of `γ`) and weighted internal costs (in `U`) agree — at
  the base field `h − F` with weight 1 these are Definition 1.1(iii)'s Weyl identity and locality
  (the other profiles vanish on `U`), named as hypotheses;
* `rationalActive_of_active_one`: with weight 1, activity of a continuous finite-length path is
  rational activity (S17's `active_interval_iff_rational`, constant weight);
* `evact_of_s17act`: the composition — S17-activity of the code implies the event's activity of
  `γ`; with `hpath_of_activeImplies` this gives S17's path obligation in the event's form, the
  `hpath` input of `hrestore_of_pathObligations` with `active` = the event's activity.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- An active interval of the code `σ ↦ γ(u + σ(v − u))` is an active interval of `γ`. -/
theorem activeInterval_of_code {X : Type*} [TopologicalSpace X] (D E : ExtMetric X)
    (w : X → ℝ) (U : Set X) (b c1 : ℝ) (γ : ℝ → X) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (code : C(unitInterval, X))
    (hcode : ∀ σ : unitInterval, code σ = γ (u + (σ : ℝ) * (v - u)))
    (hact : S17.ActiveInterval D E w U b c1 (IccExtend zero_le_one code)) :
    S17.ActiveInterval D E w U b c1 γ := by
  obtain ⟨s, t, hs0, hst, ht1, hU, hlarge, hratio⟩ := hact
  have hvu : 0 < v - u := sub_pos.mpr huv
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hext : ∀ σ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one code σ = γ (φ σ) := by
    intro σ hσ
    rw [IccExtend_of_mem zero_le_one _ hσ, hcode]
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 ht1
  have hEq : EqOn (D.pt ∘ IccExtend zero_le_one code) (D.pt ∘ γ ∘ φ) (Icc s t) := by
    intro σ hσ
    simp only [Function.comp_apply]
    rw [hext σ (hsub hσ)]
  have hmono : MonotoneOn φ (Icc s t) := by
    intro a _ c _ hac
    simp only [hφ]
    nlinarith
  have hlen : D.weightedLen w (IccExtend zero_le_one code) s t =
      D.weightedLen w γ (φ s) (φ t) := by
    unfold ExtMetric.weightedLen
    rw [HigherDimLQGMetric.weightedLength_congr hEq]
    exact HigherDimLQGMetric.weightedLength_comp_monotoneOn (P := D.pt ∘ γ) hst.le
      (by fun_prop) hmono
  have hs' : 0 ≤ φ s := by simp only [hφ]; nlinarith
  have hst' : φ s < φ t := by simp only [hφ]; nlinarith
  have ht' : φ t ≤ 1 := by simp only [hφ]; nlinarith
  refine ⟨φ s, φ t, hs', hst', ht', ?_, ?_, ?_⟩
  · intro τ hτ
    have hσ : (τ - u) / (v - u) ∈ Icc s t := by
      refine ⟨(le_div_iff₀ hvu).mpr ?_, (div_le_iff₀ hvu).mpr ?_⟩
      · have := hτ.1; simp only [hφ] at this; linarith
      · have := hτ.2; simp only [hφ] at this; linarith
    have hτeq : φ ((τ - u) / (v - u)) = τ := by
      simp only [hφ]; field_simp; ring
    have := hU hσ
    rwa [hext _ (hsub hσ), hτeq] at this
  · rwa [← hlen]
  · rw [← hlen, ← hext s (hsub (left_mem_Icc.mpr hst.le)),
      ← hext t (hsub (right_mem_Icc.mpr hst.le))]
    exact hratio

/-- Lowering the threshold keeps activity. -/
theorem activeInterval_mono_thr {X : Type*} (D E : ExtMetric X) (w : X → ℝ) (U : Set X)
    {b b' : ℝ} (hb : b' ≤ b) (c1 : ℝ) (γ : ℝ → X)
    (hact : S17.ActiveInterval D E w U b c1 γ) : S17.ActiveInterval D E w U b' c1 γ := by
  obtain ⟨s, t, hs0, hst, ht1, hU, hlarge, hratio⟩ := hact
  exact ⟨s, t, hs0, hst, ht1, hU, (ENNReal.ofReal_le_ofReal hb).trans_lt hlarge, hratio⟩

/-- Activity transfers between metric/weight pairs with the same weighted lengths on
`U`-contained pieces of `γ` and the same weighted internal costs in `U`. -/
theorem activeInterval_transfer {X : Type*} (D E D' E' : ExtMetric X) (w w' : X → ℝ)
    (U : Set X) (b c1 : ℝ) (γ : ℝ → X)
    (hlen : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → MapsTo γ (Icc s t) U →
      D.weightedLen w γ s t = D'.weightedLen w' γ s t)
    (hcost : ∀ x ∈ U, ∀ y ∈ U, E.weightedDistOn w U (x, y) = E'.weightedDistOn w' U (x, y))
    (hact : S17.ActiveInterval D E w U b c1 γ) : S17.ActiveInterval D' E' w' U b c1 γ := by
  obtain ⟨s, t, hs0, hst, ht1, hU, hlarge, hratio⟩ := hact
  have hl := hlen s t hs0 hst ht1 hU
  refine ⟨s, t, hs0, hst, ht1, hU, hl ▸ hlarge, ?_⟩
  rw [← hl, ← hcost _ (hU (left_mem_Icc.mpr hst.le)) _ (hU (right_mem_Icc.mpr hst.le))]
  exact hratio

/-- With weight 1, activity of a continuous finite-length path is rational activity. -/
theorem rationalActive_of_active_one {X : Type*} (D E : ExtMetric X) (U : Set X) (b c1 : ℝ)
    (γ : ℝ → X) (hPD : ContinuousOn (D.pt ∘ γ) (Icc 0 1))
    (hPE : ContinuousOn (E.pt ∘ γ) (Icc 0 1)) (hDfin : D.len γ 0 1 ≠ ∞)
    (hEfin : E.len γ 0 1 ≠ ∞) (hact : S17.ActiveInterval D E (fun _ => 1) U b c1 γ) :
    S17.RationalActiveInterval D E (fun _ => 1) U b c1 γ :=
  (S17.active_interval_iff_rational D E (fun _ => 1) continuous_const continuous_const
    (fun _ => one_pos) U b c1 γ hPD hPE hDfin hEfin).mp hact

/-- **S17-activity of a label's visit code implies the event's activity of the path.** -/
theorem evact_of_s17act {X : Type*} [TopologicalSpace X] (D E D' E' : ExtMetric X)
    (w : X → ℝ) (U : Set X) {b b' : ℝ} (hb : b' ≤ b) (c1 : ℝ) (γ : ℝ → X) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (code : C(unitInterval, X))
    (hcode : ∀ σ : unitInterval, code σ = γ (u + (σ : ℝ) * (v - u)))
    (hlen : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → MapsTo γ (Icc s t) U →
      D.weightedLen w γ s t = D'.weightedLen (fun _ => 1) γ s t)
    (hcost : ∀ x ∈ U, ∀ y ∈ U,
      E.weightedDistOn w U (x, y) = E'.weightedDistOn (fun _ => 1) U (x, y))
    (hPD : ContinuousOn (D'.pt ∘ γ) (Icc 0 1)) (hPE : ContinuousOn (E'.pt ∘ γ) (Icc 0 1))
    (hDfin : D'.len γ 0 1 ≠ ∞) (hEfin : E'.len γ 0 1 ≠ ∞)
    (hact : S17.ActiveInterval D E w U b c1 (IccExtend zero_le_one code)) :
    S17.RationalActiveInterval D' E' (fun _ => 1) U b' c1 γ := by
  refine rationalActive_of_active_one D' E' U b' c1 γ hPD hPE hDfin hEfin ?_
  refine activeInterval_mono_thr D' E' (fun _ => 1) U hb c1 γ ?_
  exact activeInterval_transfer D E D' E' w (fun _ => 1) U b c1 γ hlen hcost
    (activeInterval_of_code D E w U b c1 γ hu huv hv code hcode hact)

/-- **Weyl transfer of weighted lengths**: for `D' = D^v` and `v = w` on `U`, the `w`-weighted
`D`-length of a `U`-contained piece of a `D`-continuous path is its `D'`-length. -/
theorem weyl_transfer_len {X : Type*} (D : ExtMetric X) (v w : X → ℝ)
    (hv : Continuous (v ∘ D.val)) (hpos : ∀ x, 0 < v x) (D' : ExtMetric X)
    (hD' : D' = D.weighted v hv hpos) (γ : ℝ → X) (U : Set X) (hvw : ∀ z ∈ U, v z = w z)
    (hγc : ContinuousOn (D.pt ∘ γ) (Icc 0 1)) :
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → MapsTo γ (Icc s t) U →
      D.weightedLen w γ s t = D'.weightedLen (fun _ => 1) γ s t := by
  intro s t hs hst ht hU
  subst hD'
  rw [D.weightedLen_weighted v (fun _ => 1) hv continuous_const hpos (fun _ => one_pos) hst.le
    (hγc.mono (Icc_subset_Icc hs ht))]
  refine D.weightedLen_congr_weight fun τ hτ => ?_
  rw [one_mul, hvw _ (hU hτ)]

/-- **Weyl transfer of weighted internal costs**: for `E' = E^v` and `v = w` on `U`, the
`w`-weighted internal `E`-cost in `U` is the internal `E'`-cost in `U`. -/
theorem weyl_transfer_cost {X : Type*} (E : ExtMetric X) (v w : X → ℝ)
    (hv : Continuous (v ∘ E.val)) (hpos : ∀ x, 0 < v x) (E' : ExtMetric X)
    (hE' : E' = E.weighted v hv hpos) (U : Set X) (hvw : ∀ z ∈ U, v z = w z) :
    ∀ x ∈ U, ∀ y ∈ U, E.weightedDistOn w U (x, y) = E'.weightedDistOn (fun _ => 1) U (x, y) := by
  intro x hx y hy
  subst hE'
  have h1 := (E.weighted v hv hpos).weightedDistOn_const U one_pos ⟨x, hx⟩ ⟨y, hy⟩
  simp only at h1
  rw [h1, ENNReal.ofReal_one, one_mul, E.internal_weighted v hv hpos U ⟨x, hx⟩ ⟨y, hy⟩]
  exact E.weightedDistOn_congr_weight U (fun z hz => (hvw z hz).symm) _

/-- **S17-activity implies the event's activity, Weyl form**: when the metrics at the base field
are the `v`-weighted metrics at the field (`D' = D^v`, `E' = E^v`, Definition 1.1(iii) with
`v = e^{−ξF}`) and S17's weight agrees with `v` on the activity region `U`. -/
theorem evact_of_s17act_weyl {X : Type*} [TopologicalSpace X] (D E : ExtMetric X)
    (v w : X → ℝ) (hvD : Continuous (v ∘ D.val)) (hvE : Continuous (v ∘ E.val))
    (hpos : ∀ x, 0 < v x) (D' E' : ExtMetric X) (hD' : D' = D.weighted v hvD hpos)
    (hE' : E' = E.weighted v hvE hpos) (U : Set X) (hvw : ∀ z ∈ U, v z = w z)
    {b b' : ℝ} (hb : b' ≤ b) (c1 : ℝ) (γ : ℝ → X) {u u' : ℝ}
    (hu : 0 ≤ u) (huv : u < u') (hv : u' ≤ 1) (code : C(unitInterval, X))
    (hcode : ∀ σ : unitInterval, code σ = γ (u + (σ : ℝ) * (u' - u)))
    (hγc : ContinuousOn (D.pt ∘ γ) (Icc 0 1))
    (hPD : ContinuousOn (D'.pt ∘ γ) (Icc 0 1)) (hPE : ContinuousOn (E'.pt ∘ γ) (Icc 0 1))
    (hDfin : D'.len γ 0 1 ≠ ∞) (hEfin : E'.len γ 0 1 ≠ ∞)
    (hact : S17.ActiveInterval D E w U b c1 (IccExtend zero_le_one code)) :
    S17.RationalActiveInterval D' E' (fun _ => 1) U b' c1 γ :=
  evact_of_s17act D E D' E' w U hb c1 γ hu huv hv code hcode
    (weyl_transfer_len D v w hvD hpos D' hD' γ U hvw hγc)
    (weyl_transfer_cost E v w hvE hpos E' hE' U hvw) hPD hPE hDfin hEfin hact

open Assembly Interfaces HigherDimLQGMetric in
/-- **The metric at the base field** `h − F` is the `e^{−ξF}`-weighted metric at `h`, almost
surely, for a `PreStrong` rule with metrically continuous identity (Definition 1.1(iii)). -/
theorem i11_baseField_metric_ae (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (F : C(Space p.d, ℝ)) :
    ∀ᵐ h ∂i11Law p, ∀ (hval : Continuous (D h).toExtMetric.val),
      (D (addFun h (-F))).toExtMetric =
        (D h).toExtMetric.weighted (fun z => Real.exp (-p.ξ.1 * F z))
          ((Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hval)
          (fun _ => Real.exp_pos _) := by
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [hDpre.weyl (i11Law p) id hh.1.isLGFPlusCont] with h hW hval
  ext ⟨x, y⟩
  rw [ExtMetric.weighted_apply]
  have := hW (-F) x y
  simp only [id] at this
  change (D (addFun h (-F))).toExtMetric (x, y) = _
  rw [show (D (addFun h (-F))).toExtMetric (x, y) = D (addFun h (-F)) (x, y) from rfl, this]
  congr 1
  funext z
  simp only [ContinuousMap.neg_apply, mul_neg, neg_mul]

end PositiveQMetric

#print axioms PositiveQMetric.activeInterval_of_code
#print axioms PositiveQMetric.activeInterval_mono_thr
#print axioms PositiveQMetric.activeInterval_transfer
#print axioms PositiveQMetric.rationalActive_of_active_one
#print axioms PositiveQMetric.evact_of_s17act
#print axioms PositiveQMetric.weyl_transfer_len
#print axioms PositiveQMetric.weyl_transfer_cost
#print axioms PositiveQMetric.evact_of_s17act_weyl
#print axioms PositiveQMetric.i11_baseField_metric_ae
