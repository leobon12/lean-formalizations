import PositiveQMetric.S18.T18PDc3cLinkC4
import PositiveQMetric.S18.UnitInvariance
import PositiveQMetric.S18.T18ArmEnvC4

/-!
# F4-CoreBuilder: the core builder behind the record's `hlabCR`

Field 4 (`pairPredecessors`), the named hypothesis `T18PDc3cCoreBuilderFieldC4` of F4-Link
(`S18/T18PDc3cLinkC4.lean`, 6222d476b).

Part 1: constant rescaling of S17's per-code relations (the recentred metric of the label is the
field's metric times `c₀ = e^{−ξ h_r(z)}`, `s18b2_addConst_eq_scale`).
Part 2: the certificate gives the survivor's `hpath` (`t18cb_pathObligation_of_cert`).
Part 3: sphere averages are unchanged by an addend vanishing on the sphere, at every field.
Part 4: the two named inputs `T18HarmsInputC4` (L4) and `T18CoreSpanAtC4` (L3, per realization).
Part 5: the builder at one realization (`t18cb_builder_at`).
Part 6: the field-level target `t18pdc3c_coreBuilderFieldC4_holds`, CONDITIONAL on
`T18HarmsInputC4` and `T18DiscountedSpanInputC4`.
Part 7: named input 1 from F4-Arms's L4 (`t18cb_harmsInput_of_armGeom`) and the origin-ball
obstruction of the C4 arm geometry (`t18cb_armPiece_contact_near_origin`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## Part 1: S17's relations under a constant rescaling of the metric -/

section Scale

variable {X : Type*}

/-- Restoration endpoint costs scale with the metric. -/
theorem t18cb_restorationEndpointCost_scale (E : ExtMetric X) (c : ℝ) (hc : 0 < c) (U : Set X)
    (x y : X) :
    S17.restorationEndpointCost (E.scale c hc) U x y =
      ENNReal.ofReal c * S17.restorationEndpointCost E U x y := by
  unfold S17.restorationEndpointCost
  have h := internalEDist_image_of_edist_eq (E.scaleEquiv c hc)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top (fun _ _ => rfl)
    (E.pt '' U) (E.pt x) (E.pt y)
  have himage : E.scaleEquiv c hc '' (E.pt '' U) = (E.scale c hc).pt '' U := by
    rw [← image_comp]
    rfl
  rw [himage] at h
  exact h

/-- **Strict restoration under rescaling**: a strict restoration for `c · E` with budget `r` is
one for `E` with any budget `r'` dominating `c⁻¹ r` strictly, and a coverage profile `fL` that
is nonpositive wherever `f` is. -/
theorem t18cb_strictRestoration_scale [MetricSpace X] (E : ExtMetric X) (c : ℝ) (hc : 0 < c)
    {f fL : X → ℝ} (hfL : ∀ x, f x ≤ 0 → fL x ≤ 0) {buffers : ℕ → Set X} {r r' : ℝ≥0∞}
    (hr' : ∀ a : ℝ≥0∞, a < r → ENNReal.ofReal c⁻¹ * a < r') {P : C(unitInterval, X)}
    (h : S17.StrictRestoration (E.scale c hc) f buffers r P) :
    S17.StrictRestoration E fL buffers r' P := by
  obtain ⟨n, s, t, labels, htimes, hcov, hsafe, hsum⟩ := h
  have hmono : ∀ U : Set X, S17.restorationSafe f U ⊆ S17.restorationSafe fL U :=
    fun U => interior_mono fun x hx => ⟨hx.1, hfL x hx.2⟩
  refine ⟨n, s, t, labels, htimes, fun u hu => hfL _ (hcov u hu),
    fun i => ⟨hmono _ (hsafe i).1, hmono _ (hsafe i).2⟩, ?_⟩
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hcinv : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  calc ∑ i, S17.restorationEndpointCost E (buffers (labels i))
        (IccExtend zero_le_one P (s i)) (IccExtend zero_le_one P (t i))
      = ENNReal.ofReal c⁻¹ * ∑ i, S17.restorationEndpointCost (E.scale c hc) (buffers (labels i))
          (IccExtend zero_le_one P (s i)) (IccExtend zero_le_one P (t i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [t18cb_restorationEndpointCost_scale, ← mul_assoc, hcinv, one_mul]
    _ < r' := hr' _ hsum

/-- Local rectifiability is unchanged by rescaling. -/
theorem t18cb_localRectifiableIn_scale (D : ExtMetric X) (c : ℝ) (hc : 0 < c) {B : Set X}
    {P : ℝ → X} (h : S17.LocalRectifiableIn D B P) : S17.LocalRectifiableIn (D.scale c hc) B P := by
  intro a b ha hab hb hmaps
  rw [D.len_scale c hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h a b ha hab hb hmaps)

/-- **The local budget under rescaling** (on locally rectifiable continuous codes, where the
budget is the supremum of actual weighted lengths, `S17.localBudget_eq_original`). -/
theorem t18cb_localBudget_scale [MetricSpace X] (M N : LSCMetric X) (c : ℝ) (hc : 0 < c)
    (hN : N.toExtMetric = M.toExtMetric.scale c hc) (w : X → ℝ) {B W : Set X} {P : ℝ → X}
    (hP : Continuous P) (hloc : S17.LocalRectifiableIn M.toExtMetric B P) :
    S17.LocalBudget N.toExtMetric w B W P = ENNReal.ofReal c * S17.LocalBudget M.toExtMetric w B W P := by
  have hlocN : S17.LocalRectifiableIn N.toExtMetric B P := by
    rw [hN]; exact t18cb_localRectifiableIn_scale _ c hc hloc
  rw [S17.localBudget_eq_original N w B W P hP hlocN, S17.localBudget_eq_original M w B W P hP hloc,
    ENNReal.mul_iSup]
  refine iSup_congr fun l => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [hN, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  exact M.toExtMetric.weightedLen_scale c hc w P q.1 q.2

/-- **Activity under rescaling**: an active interval for `(c D, c E)` with threshold `b`, region
`U` and shortcut `c1` is one for `(D, E)` with any threshold `≤ b / c`, any region `U' ⊇ U` and
any shortcut constant `c1' ≥ c1`. -/
theorem t18cb_activeInterval_scale (D E : ExtMetric X) (c : ℝ) (hc : 0 < c) (w : X → ℝ)
    {U U' : Set X} (hUU' : U ⊆ U') {b b' c1 c1' : ℝ} (hb' : b' ≤ b / c) (hc1 : c1 ≤ c1')
    {P : ℝ → X} (h : S17.ActiveInterval (D.scale c hc) (E.scale c hc) w U b c1 P) :
    S17.ActiveInterval D E w U' b' c1' P := by
  obtain ⟨s, t, hs, hst, ht, hmaps, hb, hshort⟩ := h
  rw [D.weightedLen_scale c hc] at hb hshort
  rw [E.weightedDistOn_scale c hc] at hshort
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  refine ⟨s, t, hs, hst, ht, hmaps.mono_right hUU', ?_, ?_⟩
  · -- `b' ≤ b / c` and `b < c · len`
    have hlt : ENNReal.ofReal (b / c) < D.weightedLen w P s t := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : ENNReal.ofReal c * D.weightedLen w P s t ≤ ENNReal.ofReal c * ENNReal.ofReal (b / c) :=
        mul_le_mul' le_rfl hge
      rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ b hc.ne'] at h1
      exact lt_irrefl _ (hb.trans_le h1)
    exact (ENNReal.ofReal_le_ofReal hb').trans_lt hlt
  · have h1 : E.weightedDistOn w U (P s, P t) < ENNReal.ofReal c1 * D.weightedLen w P s t := by
      have h2 : ENNReal.ofReal c * E.weightedDistOn w U (P s, P t) <
          ENNReal.ofReal c * (ENNReal.ofReal c1 * D.weightedLen w P s t) := by
        calc ENNReal.ofReal c * E.weightedDistOn w U (P s, P t)
            < ENNReal.ofReal c1 * (ENNReal.ofReal c * D.weightedLen w P s t) := hshort
          _ = ENNReal.ofReal c * (ENNReal.ofReal c1 * D.weightedLen w P s t) := by ring
      by_contra hge
      rw [not_lt] at hge
      exact lt_irrefl _ (h2.trans_le (mul_le_mul' le_rfl hge))
    calc E.weightedDistOn w U' (P s, P t) ≤ E.weightedDistOn w U (P s, P t) :=
          E.weightedDistOn_anti w hUU' _
      _ < ENNReal.ofReal c1 * D.weightedLen w P s t := h1
      _ ≤ ENNReal.ofReal c1' * D.weightedLen w P s t :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hc1) le_rfl

end Scale

/-! ## Part 2: the certificate gives S17's path obligation at the survivor field -/

/-- The recentred metric is the field's metric in the label's unit, at every good field
(the Weyl clause and the length property of `s18GoodField`; no almost-sure statement). -/
theorem t18cb_rec_eq_scale (p : Parameters) (D : Rule p) {ω : Distribution p.d}
    (hω : ω ∈ s18GoodField p D) (r : ℝ) (z : Space p.d) :
    (D (t18wlRec r z ω)).toExtMetric =
      (D ω).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg ω r z)) (Real.exp_pos _) :=
  s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) ω (fun f x y => hω.1 f x y) hω.2.1 _

/-- **The label's certificate gives the survivor core's path obligation** (Proposition 13.19(2)
at the survivor field, in the macro coordinates of `hpath`): with the core's weight, data buffer
and working region equal to the label's (`wS = θ.w`, `B = θ.B`, `W = θ.W`) and the budget
`A = θ.A / c₀` (`c₀ = e^{−ξ h_r(z)}`, i.e. `A = θ.A e^{ξ h_r(z)}`), every locally admissible code
of `D_ω` satisfies the path obligation with any activity region `U' ⊇ θ.U`, threshold
`thr ≤ θ.b / c₀`, shortcut `c1' ≥ θ.c1`, coverage profile `fL ≤ 0` where `θ.f ≤ 0`, and budgets
dominating `θ.rInactive / c₀`, `θ.rGeneral / c₀`. -/
theorem t18cb_pathObligation_of_cert (p : Parameters) (D E : Rule p) {ω : Distribution p.d}
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    {r : ℝ} {z : Space p.d} {θ : T18PDc3bArmData p.d}
    (hcert : ω ∈ t18pdc3bEvent D E r z θ)
    {U' : Set (Space p.d)} (hU : θ.base.U ⊆ U') {thr c1' : ℝ}
    (hthr : thr ≤ θ.base.b / Real.exp (p.ξ.1 * -sphereAvg ω r z)) (hc1 : θ.base.c1 ≤ c1')
    {fL : Space p.d → ℝ} (hfL : ∀ x, θ.base.f x ≤ 0 → fL x ≤ 0) {rI rG : ℝ≥0∞}
    (hrI : ∀ a : ℝ≥0∞, a < θ.base.rInactive →
      ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω r z))⁻¹ * a < rI)
    (hrG : ∀ a : ℝ≥0∞, a < θ.base.rGeneral →
      ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω r z))⁻¹ * a < rG) :
    ∀ P : C(unitInterval, Space p.d),
      (ω, P) ∈ S17.localAdmissibleCodes D E (⇑θ.base.w.toContinuousMap) θ.base.B θ.base.W
        (θ.base.A / Real.exp (p.ξ.1 * -sphereAvg ω r z)) →
      (ω, P) ∈ S17.localPathObligation D E (⇑θ.base.w.toContinuousMap) U' thr c1' fL
        θ.base.buffers rI rG := by
  intro P hP
  obtain ⟨⟨hrect, hbud, h0, h1⟩, hEloc⟩ := hP
  set c₀ := Real.exp (p.ξ.1 * -sphereAvg ω r z) with hc₀def
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hsD := t18cb_rec_eq_scale p D hωD r z
  have hsE := t18cb_rec_eq_scale p E hωE r z
  have hPc : Continuous (IccExtend (zero_le_one' ℝ) P) := P.continuous.Icc_extend'
  -- the code is admissible for the recentred metrics
  have hadm : (ω, P) ∈ S17.localAdmissibleCodes (fun g => D (t18wlRec r z g))
      (fun g => E (t18wlRec r z g)) (⇑θ.base.w.toContinuousMap) θ.base.B θ.base.W θ.base.A := by
    refine ⟨⟨?_, ?_, h0, h1⟩, ?_⟩
    · show S17.LocalRectifiableIn (D (t18wlRec r z ω)).toExtMetric θ.base.B _
      rw [hsD]
      exact t18cb_localRectifiableIn_scale _ c₀ hc₀ hrect
    · show S17.LocalBudget (D (t18wlRec r z ω)).toExtMetric _ θ.base.B θ.base.W _ ≤ _
      rw [t18cb_localBudget_scale (D ω) (D (t18wlRec r z ω)) c₀ hc₀ hsD _ hPc hrect]
      calc ENNReal.ofReal c₀ * S17.LocalBudget (D ω).toExtMetric (⇑θ.base.w.toContinuousMap)
            θ.base.B θ.base.W (IccExtend (zero_le_one' ℝ) P)
          ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (θ.base.A / c₀) := mul_le_mul' le_rfl hbud
        _ = ENNReal.ofReal θ.base.A := by
          rw [← ENNReal.ofReal_mul hc₀.le, mul_div_cancel₀ _ hc₀.ne']
    · show S17.LocalRectifiableIn (E (t18wlRec r z ω)).toExtMetric θ.base.B _
      rw [hsE]
      exact t18cb_localRectifiableIn_scale _ c₀ hc₀ hEloc
  obtain ⟨hact, hgen⟩ := hcert.1 P hadm
  have hgen' : S17.StrictRestoration ((E ω).toExtMetric.scale c₀ hc₀) θ.base.f θ.base.buffers
      θ.base.rGeneral P := by
    have h := hgen
    change S17.StrictRestoration (E (t18wlRec r z ω)).toExtMetric _ _ _ _ at h
    rwa [hsE] at h
  refine ⟨?_, t18cb_strictRestoration_scale _ c₀ hc₀ hfL hrG hgen'⟩
  rcases hact with hact | hinact
  · left
    have h := hact
    change S17.ActiveInterval (D (t18wlRec r z ω)).toExtMetric (E (t18wlRec r z ω)).toExtMetric
      _ _ _ _ _ at h
    rw [hsD, hsE] at h
    exact t18cb_activeInterval_scale _ _ c₀ hc₀ _ hU hthr hc1 h
  · right
    have h := hinact
    change S17.StrictRestoration (E (t18wlRec r z ω)).toExtMetric _ _ _ _ at h
    rw [hsE] at h
    exact t18cb_strictRestoration_scale _ c₀ hc₀ hfL hrI h

/-! ## Part 3: the macro unit is unchanged by every bump family off the macro sphere -/

/-- **A shift vanishing on the averaging sphere leaves the sphere average unchanged, at every
field** (no convergence hypothesis): if the defining limit exists, by
`sphereAvg_addFun_eq_of_vanish`; if it does not, it does not exist for the shifted field either
(the shift changes the sequence by a sequence tending to `∫ f = 0`), and both `limUnder`s are the
same default value. -/
theorem t18cb_sphereAvg_addFun_eq_of_vanish {d : ℕ} (h : Distribution d) (r : ℝ) (z : Space d)
    (f : C(Space d, ℝ)) (hf : ∀ u : Space d, ‖u‖ = 1 → f (z + r • u) = 0) :
    sphereAvg (addFun h f) r z = sphereAvg h r z := by
  by_cases hconv : ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)
  · obtain ⟨a, ha⟩ := hconv
    exact sphereAvg_addFun_eq_of_vanish ha f hf
  · have hint : ∫ u, f (z + r • u) ∂(unitSphereProb d) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
      exact hf u hu
    have hconv' : ¬ ∃ a, Tendsto (sphereAvgSeq (addFun h f) r z) atTop (𝓝 a) := by
      rintro ⟨a, ha⟩
      apply hconv
      refine ⟨a, ?_⟩
      have h1 := (tendsto_sphereAvgSeq_addFun_iff h f r z a).1
      rw [hint, add_zero] at h1
      exact h1 ha
    have hdef : ∀ u : ℕ → ℝ, ¬ (∃ a, Tendsto u atTop (𝓝 a)) →
        limUnder atTop u = Classical.choice (inferInstance : Nonempty ℝ) := by
      intro u hu
      unfold limUnder lim Classical.epsilon Classical.strongIndefiniteDescription
      split_ifs with hp
      · exact absurd hp hu
      · rfl
    show limUnder atTop (sphereAvgSeq (addFun h f) r z) = limUnder atTop (sphereAvgSeq h r z)
    rw [hdef _ hconv, hdef _ hconv']

/-! ## Part 4: the two named inputs -/

/-- **Named input 1: `harms` in `T18ArmEnv`'s form** (lemma L4 of QAUDIT-9 §H2.5; F4-Arms's target
`t18_harms_of_armEnv`, not landed when this file was written). At a good field, if the arm
environment holds at the label `i` (site `i.1`, scale `64^{j+1}`, R-W's third clause), then along
every unit-speed constrained geodesic `Q` of `D_ω` on `[0, L]` whose two ends lie outside the
label's contact ball `s18CBall i.1 (ρc · 64^{j+1})`, every entrance into that ball after a gap and
the last visit of the ball are joined by an eligible arm pair of the label's data `t18c4Θ Θ i`
(the hypothesis `harms` of `t18pdc3bR4_designated`). -/
def T18HarmsInputC4 (p : Parameters) (D : Rule p) (Ha αa βa ρc : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Prop :=
  ∀ ω ∈ s18GoodField p D, ∀ i : T18C4Lab p.d,
    T18ArmEnv p D Ha αa βa i.1 (t18c4radR i) ω →
    ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
    ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
    HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ρc * t18c4radR i < cubicalRadius ((Q 0 : Space p.d) - i.1) →
    ρc * t18c4radR i < cubicalRadius ((Q L : Space p.d) - i.1) →
    ∀ τ ∈ Ioo 0 L, (Q τ : Space p.d) ∈ s18CBall i.1 (ρc * t18c4radR i) →
    ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, (Q s : Space p.d) ∉ s18CBall i.1 (ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = (Q τ : Space p.d) ∧
        PQ.2.1 1 = (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (ρc * t18c4radR i)))

/-- **The discounted span at one realization** (the core's `hinter`, `hspanS`, `hAΛ` for the
labels `S0`): with working regions `W i = (t18c4Θ Θ i).base.W`, forbidden radius `Hsep`, profile
sums `Fof` and weight bound `W₀`, there are visit-span bounds `Λw` of the discounted geodesics
`Sel (pin (ω − F_Z))` for every allowed `Z` (non-interleaving of the visits of two labels, and the
`D_ω`-length between two visits of `closure (W i)` at most `Λw i`), with `W₀ Λw i` at most the
label's admissible budget `θ.A e^{ξ h_r(z)}` in the macro coordinates. -/
def T18CoreSpanAtC4 (p : Parameters) (D : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (Fof : Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (S0 : Finset (T18C4Lab p.d))
    (Hsep W₀ : ℝ) : Prop :=
  ∃ Λw : T18C4Lab p.d → ℝ,
    (∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
        0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) t)) →
      ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₁ ∈ closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₂ ∈ closure (t18c4Θ Θ i').base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₃ ∈ closure (t18c4Θ Θ i).base.W →
      False) ∧
    (∀ Z, S18AllowedSubset S0 (s18Forbidden S0 t18c4zR Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1,
        0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₁ ∈ closure (t18c4Θ Θ i).base.W →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω) τ₂ ∈ closure (t18c4Θ Θ i).base.W →
      (D ω).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) ω)) τ₁ τ₂ ≤
        ENNReal.ofReal (Λw i)) ∧
    (∀ i ∈ S0, W₀ * Λw i ≤
      (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))

/-- The builder's premises on a label set `S0` of the bin `b` (those of `T18PDc3cCoreBuilderC4`,
as one conjunction). -/
def T18CoreBuilderPremC4 (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH Ha αa βa : ℝ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ) {nc J : ℕ} (b : ℕ × Fin nc × Fin J × ℕ)
    (S0 gridb : Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  S0 ⊆ gridb ∧
  v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
  2 * k ≤ S0.card ∧
  2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
    S0.card ∧
  ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
  a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc ∧
  (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
    T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
      aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) ∧
  (∀ i ∈ S0, t18WorkR4 p D E c aH Ha αa βa Θ ω i.1 i.2.1) ∧
  (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) ∧
  (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
    i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω)

/-! ## Part 5: the core at one realization -/

/-- A label's bump vanishes outside the label's inner hole. -/
theorem t18cb_f_eq_zero {d : ℕ} {f : Space d → ℝ} {z w : Space d} {ρ : ℝ}
    (hsupp : tsupport f ⊆ {v | cubicalRadius (v - z) < ρ}) (hw : ρ ≤ cubicalRadius (w - z)) :
    f w = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => (not_lt.2 hw) (hsupp hmem)

/-- The cubical radius of a point of the Euclidean sphere of radius `R ≥ 0` is at most `R`. -/
theorem t18cb_rad_sphere_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : Space d} (hu : ‖u‖ = 1) :
    cubicalRadius ((0 : Space d) + R • u) ≤ R := by
  refine (t18pdc3a_cubicalRadius_le_norm _).trans ?_
  rw [zero_add, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]

open Classical in
/-- **The core builder at one realization.** At good fields `ω` for `D` and `E`, along the common
path `P = s18CommonUnitPath` on `[0, L]` from `x` to `y`, given `harms` at every working label
(named input 1 at this path) and the discounted span at the heavy bin's labels (named input 2 at
this realization), and the design constants of the label data, the builder
`T18PDc3cCoreBuilderC4` holds: the survivor core has sites `zR`, radii `64^{j+1}`, contact ball
radius `gm = ρc`, `wm` the colour constant, `radM = εR`, `Hsep = (2 + ρc) εR`, the label's insertion
charge `aI = θ.a e^{ξ h_r(z)}`, the label crossing `m = aH s_r(z)`, the macro window
`Λ = (Cw/(1+Cw))^n L`, the label's working data in macro coordinates (weight `θ.w = e^{−ξ f}`,
regions `θ.B`, `θ.W`, budget `θ.A e^{ξ h_r(z)}`, threshold `θ.b e^{ξ h_r(z)}`, buffers `θ.buffers`). -/
theorem t18cb_builder_at (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) {nc J : ℕ}
    (Fb : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH Ha αa βa : ℝ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₁ : ℝ) (N n : ℕ)
    (u v : ℝ) (Bins : Finset (ℕ × Fin nc × Fin J × ℕ))
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a : ℝ)
    -- design constants
    (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ)
    (hR : 0 < R) (hcR : 0 < c R) (hε0 : 0 < ε) (hεw : wm * ε ≤ 1 / 16) (hε48 : 48 * ε ≤ 1)
    (hwin : (2 + 2 * ρc) * ε ≤ r₁ / bw ^ N)
    (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (hC : 0 < C)
    (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b)
    (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm)
    (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀)
    (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16)
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)))
    (hfb : ∀ i z, |f i z| ≤ fb) (hFb : ∀ b Z z, Fb b Z z = ∑ i ∈ Z, f i z)
    (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i})
    (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i)
    (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁)
    (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0)
    (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i))
    (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b)
    (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b)
    (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i})
    (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W)
    (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀)
    (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i)))
    (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i)))
    -- the realization
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (hP0 : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω 0 = x)
    (hPL : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) = y)
    (hharms : ∀ i : T18C4Lab p.d, t18WorkR4 p D E c aH Ha αa βa Θ ω i.1 i.2.1 →
      ρc * t18c4radR i < cubicalRadius ((x : Space p.d) - i.1) →
      ρc * t18c4radR i < cubicalRadius ((y : Space p.d) - i.1) →
      ∀ τ ∈ Ioo 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ ∈
        s18CBall i.1 (ρc * t18c4radR i) →
      ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, s18CommonUnitPath D Sel
        (cappedConstraint (0 : Space p.d) R) x y ω s ∉ s18CBall i.1 (ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ ∧
        PQ.2.1 1 = s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω
          (s18pdLastVisit (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
            (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)
            (s18CBall i.1 (ρc * t18c4radR i))))
    (hspan : ∀ b ∈ Bins, ∀ S0 : Finset (T18C4Lab p.d),
      T18CoreBuilderPremC4 p D E ω R k c Θ aH Ha αa βa Work G AH ε Cw bw (r₁ * R) N n
        (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) u v b S0 (grid b) profL
        B₀ v₀ wm a C (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) →
      T18CoreSpanAtC4 p D ω f Sel (Fb b) Θ S0 ((2 + ρc) * (ε * R)) (Real.exp (p.ξ.1 * fb))) :
    T18PDc3cCoreBuilderC4 p D E ω R k r f Sel x y Fb c θb bA U c₁ κ C (ε ^ (B₀ + 1)) aD Θ
      aH Ha αa βa Work G AH ε Cw bw (r₁ * R) N n
      (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) u v Bins grid profL
      B₀ v₀ wm a C (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) := by
  intro hu0 huv hvL hband b hb S0 hS0 hcount hNk hN herr hθL hlab hWS hcertS hsame hsep hunit
  obtain ⟨Λw, hinterS, hspanSS, hAΛS⟩ := hspan b hb S0
    ⟨hS0, hcount, hNk, hN, herr, hθL, hlab, hWS, hcertS, hsame, hsep, hunit⟩
  set P := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω with hPdef
  set L := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω with hLdef
  set S := i11RawUnit p c R 0 ω with hSdef
  set q := assemblyQ b with hqdef
  have hS : 0 < S := mul_pos hcR (Real.exp_pos _)
  have hq : 0 < q := assemblyQ_pos b
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hc0 : ∀ w : Space p.d, cubicalRadius (w - 0) = cubicalRadius w := fun w => by rw [sub_zero]
  -- the label times
  have hlab' : ∀ i, ∃ t : ℝ, i ∈ S0 → t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4) ∧
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw (r₁ * R) N n P L u v t i.2.1 i.1 := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨t, ht, hl⟩ := hlab i hi
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τf hτf using hlab'
  -- the per-label geometry
  have hfacts : ∀ i ∈ S0, t18c4radR i ≤ ε * R ∧ R + t18c4radR i < cubicalRadius i.1 ∧
      R ≤ cubicalRadius i.1 ∧ cubicalRadius i.1 ≤ 2 * R ∧
      R / 16 < cubicalRadius ((x : Space p.d) - i.1) ∧
      R / 16 < cubicalRadius ((y : Space p.d) - i.1) := by
    intro i hi
    obtain ⟨ht, hl⟩ := hτf i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -, -, hf0, hfL, hlo, hhi, -⟩ := hl
    have hrad : t18c4radR i ≤ ε * R := hj1.2
    have htuv : τf i ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb1 := (hband (τf i) htuv).1
    have htri := cubicalRadius_sub_le (P (τf i)) i.1 0
    rw [hc0, hc0] at htri
    have hvis' : cubicalRadius (P (τf i) - i.1) < t18c4radR i / 2 := hvis
    have hradpos : 0 < t18c4radR i := t18c4radR_pos i
    refine ⟨hrad, ?_, hlo, hhi, ?_, ?_⟩
    · nlinarith
    · rw [← hP0]; exact hf0
    · rw [← hPL]; exact hfL
  have hradε : ∀ i ∈ S0, wm * t18c4radR i ≤ R / 16 := by
    intro i hi
    have h1 := (hfacts i hi).1
    have hw0 : 0 ≤ wm := by linarith
    calc wm * t18c4radR i ≤ wm * (ε * R) := mul_le_mul_of_nonneg_left h1 hw0
      _ = (wm * ε) * R := by ring
      _ ≤ 1 / 16 * R := mul_le_mul_of_nonneg_right hεw hR.le
      _ = R / 16 := by ring
  have hρrad : ∀ i ∈ S0, ρc * t18c4radR i ≤ wm * t18c4radR i := fun i _ =>
    mul_le_mul_of_nonneg_right hρcw (t18c4radR_pos i).le
  have hxfar : ∀ i ∈ S0, ρc * t18c4radR i < cubicalRadius ((x : Space p.d) - i.1) := fun i hi =>
    lt_of_le_of_lt ((hρrad i hi).trans (hradε i hi)) (hfacts i hi).2.2.2.2.1
  have hyfar : ∀ i ∈ S0, max (ρc * t18c4radR i) (3 * t18c4radR i) <
      cubicalRadius ((y : Space p.d) - i.1) := by
    intro i hi
    have h3 : 3 * t18c4radR i ≤ R / 16 := by
      have h1 := (hfacts i hi).1
      nlinarith
    exact lt_of_le_of_lt (max_le ((hρrad i hi).trans (hradε i hi)) h3) (hfacts i hi).2.2.2.2.2
  have hyfar' : ∀ i ∈ S0, ρc * t18c4radR i < cubicalRadius ((y : Space p.d) - i.1) :=
    fun i hi => lt_of_le_of_lt (le_max_left _ _) (hyfar i hi)
  -- the label unit and the recentring constant
  have hunitc : ∀ i, (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i) =
      i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro i
    unfold i11RawUnit
    rw [← Real.exp_neg, mul_neg, neg_neg, mul_comm]
  -- the macro unit is unchanged by the bumps of an allowed family
  have hinvZ : ∀ Z ⊆ S0, i11RawUnit p c R 0 (addFun ω (-Fb b Z)) = S := by
    intro Z hZ
    rw [hSdef]
    unfold i11RawUnit
    rw [t18cb_sphereAvg_addFun_eq_of_vanish ω R 0 (-Fb b Z) (fun w hw => ?_)]
    rw [ContinuousMap.neg_apply, hFb, neg_eq_zero]
    refine Finset.sum_eq_zero fun i' hi' => t18cb_f_eq_zero (hsupp i') ?_
    have hrs := t18cb_rad_sphere_le (d := p.d) hR.le hw
    have hfar := (hfacts i' (hZ hi')).2.1
    have htri := cubicalRadius_sub_le i'.1 ((0 : Space p.d) + R • w) 0
    rw [hc0, hc0, cubicalRadius_sub_comm] at htri
    show t18c4radR i' ≤ cubicalRadius ((0 : Space p.d) + R • w - i'.1)
    linarith
  have hwSb' : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w ≤ Real.exp (p.ξ.1 * fb) := by
    intro i w
    rw [hΘw]
    apply Real.exp_le_exp.2
    have h1 := neg_abs_le (f i w)
    have h2 := hfb i w
    have h3 : -f i w ≤ fb := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hξ.le
    linarith
  refine ⟨{
    S0 := S0
    ξ := p.ξ.1
    hξ := hξ.le
    hk := hk
    hNk := hNk
    z := t18c4zR
    rad := t18c4radR
    m := fun i => aH * i11RawUnit p c (t18c4radR i) i.1 ω
    hrad := fun i _ => t18c4radR_pos i
    gm := ρc
    wm := wm
    hgm := hρc2
    hgw := hρcw
    hsuppf := fun i _ => (hsupp i).trans fun w hw => lt_of_lt_of_le hw
      (le_mul_of_one_le_left (t18c4radR_pos i).le (by linarith))
    hcolor := hsep
    hxfar := hxfar
    hyfar := hyfar
    hlo := fun i hi => by
      show R / 4 + wm * t18c4radR i ≤ cubicalRadius (i.1 - 0)
      rw [hc0]
      linarith [(hfacts i hi).2.2.1, hradε i hi]
    hhi := fun i hi => by
      show cubicalRadius (i.1 - 0) + wm * t18c4radR i ≤ 4 * R
      rw [hc0]
      linarith [(hfacts i hi).2.2.2.1, hradε i hi]
    τ₀ := τf
    hτ₀ := fun i hi => ⟨by linarith [(hτf i hi).1.1], by linarith [(hτf i hi).1.2]⟩
    hvisit := fun i hi => (hτf i hi).2.2.1
    hlow := fun i hi => (hτf i hi).2.2.2.1
    aI := fun i => (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    haI := fun i _ => div_nonneg (hΘa i).1 (Real.exp_pos _).le
    elig := fun i => {uv | (D ω).toExtMetric.weightedDistOn (fun z' => Real.exp (-p.ξ.1 * f i z'))
      (s18CBall (t18c4zR i) (wm * t18c4radR i)) uv <
        ENNReal.ofReal ((t18c4Θ Θ i).base.a /
          Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) / 2)}
    hinsE := fun i _ u' v' huv => huv
    heligD := fun i hi τ hτ hΓ σ hσ0 hστ hgap =>
      t18pdc3bR4_designated D E (t18c4radR i) i.1 (t18c4Θ Θ i) (hcertS i hi) (Real.exp_pos _)
        (t18cb_rec_eq_scale p D hωD _ _) (hΘUi i) (fun x' _ => hΘw i x') P L
        (s18CBall i.1 (ρc * t18c4radR i))
        (hharms i (hWS i hi) (hxfar i hi) (hyfar' i hi)) τ hτ hΓ σ hσ0 hστ hgap
    a := a
    S := S
    hq := hq
    hS := hS
    ha := ha
    hmcharge := fun i hi => by
      show (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) ≤
        aH * i11RawUnit p c (t18c4radR i) i.1 ω
      rw [← hunitc, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      calc (t18c4Θ Θ i).base.a * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹
          ≤ aH * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘa i).2 he
        _ = aH * ((Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i)) := by
            ring
    hmLB := fun i hi => by
      show a * q * S ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω
      have h1 := (hunit i hi).1
      have hqS : 0 ≤ q * S := (mul_pos hq hS).le
      calc a * q * S = a * (q * S) := by ring
        _ ≤ aH * (q * S) := mul_le_mul_of_nonneg_right haH hqS
        _ ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω :=
            mul_le_mul_of_nonneg_left h1 (ha.le.trans haH)
    Hsep := (2 + ρc) * (ε * R)
    Λ := (Cw / (1 + Cw)) ^ n * L
    radM := ε * R
    hradM := fun i hi => (hfacts i hi).1
    hspanF := fun i hi => by
      obtain ⟨t₁, t₂, h12, hlen, hwin'⟩ := (hτf i hi).2.2.2.2.2.2.2.2.2
      refine ⟨t₁, t₂, h12, hlen, fun τ hτ hball => hwin' τ hτ ?_⟩
      refine hball.trans ?_
      have hbN : 0 < bw ^ N ∨ bw ^ N ≤ 0 := lt_or_ge 0 (bw ^ N)
      have hkey : (2 + ρc) * (ε * R) + ρc * (ε * R) = ((2 + 2 * ρc) * ε) * R := by ring
      rw [hkey]
      calc ((2 + 2 * ρc) * ε) * R ≤ (r₁ / bw ^ N) * R := mul_le_mul_of_nonneg_right hwin hR.le
        _ = r₁ * R / bw ^ N := by ring
    hN := hN
    hFof := fun Z z => hFb b Z z
    C := C
    Arest := Arest₀
    inactive := inact₀
    δ := ε ^ (B₀ + 1)
    H := H₀
    hC := hC
    hH := hH₀
    hArest0 := hArest0
    hrest := hArestH
    hinact0 := hinact0
    hinactH := hinactH
    hinactive := hinact
    herror := herr
    hr := hr
    hθL := by rw [hθb]; exact hθL
    hθu0 := by rw [hθb]; positivity
    hθ := hθb b
    hSu := rfl
    hκ := hκ
    hξeq := rfl
    fb := fb
    hfb := hfb
    hCeq := rfl
    hδeq := rfl
    hUsub := fun i _ => hUsub i
    buffers := fun i => (t18c4Θ Θ i).base.buffers
    hbufK := fun i hi m w hw => by
      have hw' : cubicalRadius (w - i.1) ≤ wm * t18c4radR i := hΘbuf i m hw
      have htri1 := cubicalRadius_sub_le w i.1 0
      have htri2 := cubicalRadius_sub_le i.1 w 0
      rw [hc0, hc0] at htri1 htri2
      rw [cubicalRadius_sub_comm] at htri2
      have hlo' := (hfacts i hi).2.2.1
      have hhi' := (hfacts i hi).2.2.2.1
      have hr16 := hradε i hi
      refine ⟨?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc0]; linarith
    wS := fun i => ⇑(t18c4Θ Θ i).base.w.toContinuousMap
    hwS := fun i _ w _ => hΘw i w
    thr := fun _ i => (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    hthr := fun Z hZ i hi => by
      show bA b * i11RawUnit p c R 0 (addFun ω (-Fb b Z)) ≤
        (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
      rw [hinvZ Z hZ.1, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      have h1 := (hunit i (hZ.1 hi)).1
      calc bA b * S ≤ bl * q * S := mul_le_mul_of_nonneg_right (hbA b) hS.le
        _ = bl * (q * S) := by ring
        _ ≤ bl * i11RawUnit p c (t18c4radR i) i.1 ω := mul_le_mul_of_nonneg_left h1 hbl
        _ = bl * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ := by
            rw [← hunitc]; ring
        _ ≤ (t18c4Θ Θ i).base.b * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘb i) he
    W := fun i => (t18c4Θ Θ i).base.W
    hWopen := fun i _ => (hΘW i).1
    hposW := fun i _ w hw => hposW i w hw
    hxW := fun i hi hxW' => by
      have h1 := (hΘW i).2 hxW'
      exact lt_irrefl _ (h1.trans (hxfar i hi))
    hyW := fun i hi hyW' => by
      have h1 := (hΘW i).2 hyW'
      exact lt_irrefl _ (h1.trans (hyfar' i hi))
    hinter := hinterS
    B := fun i => (t18c4Θ Θ i).base.B
    A := fun i => (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    W₀ := fun _ => Real.exp (p.ξ.1 * fb)
    hW₀ := fun _ _ => (Real.exp_pos _).le
    hwSb := fun i _ w => hwSb' i w
    Λw := Λw
    hspanS := hspanSS
    hAΛ := hAΛS
    hpath := fun Z hZ _ i hi P' hP' => by
      have hiS := hZ.1 hi
      have hc₀ : 0 < Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) := Real.exp_pos _
      have hinv0 : ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc₀)).ne'
      have hbud : ∀ (Lb Mb : ℝ), 0 ≤ Lb → Lb ≤ Mb → ∀ a' : ℝ≥0∞,
          a' < ENNReal.ofReal (Lb * c (t18c4radR i)) →
          ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * a' <
            ENNReal.ofReal (2 * Mb * q * S) := by
        intro Lb Mb hLb hLM a' ha'
        refine (ENNReal.mul_lt_mul_right hinv0 ENNReal.ofReal_ne_top ha').trans_le ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le)]
        apply ENNReal.ofReal_le_ofReal
        have h2 := (hunit i hiS).2
        have hqS : 0 ≤ 2 * q * S := by positivity
        calc (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * (Lb * c (t18c4radR i))
            = Lb * i11RawUnit p c (t18c4radR i) i.1 ω := by rw [← hunitc]; ring
          _ ≤ Lb * (2 * q * S) := mul_le_mul_of_nonneg_left h2 hLb
          _ ≤ Mb * (2 * q * S) := mul_le_mul_of_nonneg_right hLM hqS
          _ = 2 * Mb * q * S := by ring
      exact t18cb_pathObligation_of_cert p D E hωD hωE (hcertS i hiS) (hΘU i) le_rfl (hΘc1 i)
        (hΘf i) (fun a' ha' => hbud inactL inact₀ hinactL.1 hinactL.2 a' (ha'.trans_le (hΘrI i)))
        (fun a' ha' => hbud ArestL Arest₀ hArestL.1 hArestL.2 a' (ha'.trans_le (hΘrG i))) P' hP' },
    rfl, fun i _ => ⟨rfl, rfl⟩, haD, le_rfl⟩

/-! ## Part 6: the field-level builder -/

/-- **Named input 2: the discounted span of the heavy bin's labels** (lemma L3 of QAUDIT-9 §H,
`t18sd_hspanS` / `t18_discountedGeodesic_coreSpan_label` with `t18sa_hAΛ_of_budget`, and the
non-interleaving `hinter`; QAUDIT-9 §I's O8/O11/O12 for C5), at every antecedent of `hlabCR`, every
window `[u, v]` with the middle band and every label set `S0` of a bin satisfying the builder's
premises: `T18CoreSpanAtC4` along the discounted geodesics `Sel R e (pin (ω − F_Z))`, with working
regions `(t18c4Θ Θ i).base.W`, forbidden radius `(2 + ρc) ε R` and weight bound `e^{ξ fb}`. -/
def T18DiscountedSpanInputC4 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH Ha αa βa Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremC4 p D E ω R k c Θ aH Ha αa βa (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    T18CoreSpanAtC4 p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0 ((2 + ρc) * (ε * R))
      (Real.exp (p.ξ.1 * fb))

/-- **F4-CoreBuilder: the core builder behind `hlabCR`** (`T18PDc3cCoreBuilderFieldC4` of F4-Link),
CONDITIONAL on the two named inputs `T18HarmsInputC4` (lemma L4, `harms` in `T18ArmEnv`'s form) and
`T18DiscountedSpanInputC4` (lemma L3, the discounted span and non-interleaving), and on the design of
the label data (the contract clauses of `t18cb_builder_at`, cf. QAUDIT-9 §I2's `T18C5Ctr`). At every
antecedent: the common path is a unit-speed constrained geodesic from `x` to `y`
(`t18c4_commonPath_geodesic`), so `harms` along it comes from named input 1 and R-W's third clause;
then `t18cb_builder_at`. -/
theorem t18pdc3c_coreBuilderFieldC4_holds (p : Parameters) (D E : Rule p)
    [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4)
    (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH Ha αa βa Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ)
    -- design constants
    (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ)
    (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1)
    (hwin : ∀ ε ∈ Ioo 0 εMax₀, (2 + 2 * ρc) * ε ≤ r₁ / bw ^ N ε)
    (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (hC : 0 < C)
    (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b)
    (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm)
    (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀)
    (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16)
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)))
    (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z)
    (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i})
    (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i)
    (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁)
    (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0)
    (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i))
    (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b)
    (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b)
    (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i})
    (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W)
    (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i))
    (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀)
    (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i)))
    (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i)))
    -- the two named inputs
    (hharmsIn : T18HarmsInputC4 p D Ha αa βa ρc Θ)
    (hspanIn : T18DiscountedSpanInputC4 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH Ha αa βa Cw bw r₁ n N profL wm a ρc fb) :
    T18PDc3cCoreBuilderFieldC4 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f
      U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work G Lcap ρ Ex aH Ha αa βa Cw bw r₁ n N profL wm a := by
  intro Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm u v hu0 huv hvL hband
  set K := cappedConstraint (0 : Space p.d) R with hKdef
  set x : K := ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ with hxdef
  set y : K := ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ with hydef
  have hx0 : cubicalRadius (x : Space p.d) ≤ 5 * R / 4 := hband₁ R hR e.1
  have hyL : 7 * R / 4 ≤ cubicalRadius (y : Space p.d) := hband₂ R hR e.2
  have hxy : (x : Space p.d) ≠ y := by
    intro hxy'
    rw [hxy'] at hx0
    linarith
  have hfin : (D ω).toExtMetric.internal K (x, y) < ⊤ := lt_of_le_of_lt hcap ENNReal.ofReal_lt_top
  have hSelRel := fun g => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g
  obtain ⟨Q, hQP, hgeo, hunit, hcont, hQ0, hQL, -⟩ :=
    t18c4_commonPath_geodesic p D (Sel R e) x y hxy hSelRel hgood.1.1 hfin
  have hQfun : (fun s => (Q s : Space p.d)) = s18CommonUnitPath D (Sel R e) K x y ω :=
    funext hQP
  have hP0 : s18CommonUnitPath D (Sel R e) K x y ω 0 = x := by rw [← hQP, hQ0]
  have hPL : s18CommonUnitPath D (Sel R e) K x y ω (s18CommonLength D K x y ω) = y := by
    rw [← hQP, hQL]
  have hharms : ∀ i : T18C4Lab p.d, t18WorkR4 p D E c aH Ha αa βa Θ ω i.1 i.2.1 →
      ρc * t18c4radR i < cubicalRadius ((x : Space p.d) - i.1) →
      ρc * t18c4radR i < cubicalRadius ((y : Space p.d) - i.1) →
      ∀ τ ∈ Ioo 0 (s18CommonLength D K x y ω),
      s18CommonUnitPath D (Sel R e) K x y ω τ ∈ s18CBall i.1 (ρc * t18c4radR i) →
      ∀ σ', 0 ≤ σ' → σ' < τ → (∀ s ∈ Ico σ' τ,
        s18CommonUnitPath D (Sel R e) K x y ω s ∉ s18CBall i.1 (ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = s18CommonUnitPath D (Sel R e) K x y ω τ ∧
        PQ.2.1 1 = s18CommonUnitPath D (Sel R e) K x y ω
          (s18pdLastVisit (s18CommonUnitPath D (Sel R e) K x y ω) (s18CommonLength D K x y ω)
            (s18CBall i.1 (ρc * t18c4radR i))) := by
    intro i hW hx hy τ hτ hin σ' hσ0 hστ hgap
    have henv := ((t18WorkR4_iff p D E c aH Ha αa βa Θ ω i.1 i.2.1).1 hW).2.2
    have h := hharmsIn ω hgood.1.1 i henv R (s18CommonLength D K x y ω) Q hgeo hunit hcont
      (by rw [hQ0]; exact hx) (by rw [hQL]; exact hy) τ hτ (by rw [hQP]; exact hin) σ' hσ0 hστ
      (fun s hs => by rw [hQP]; exact hgap s hs)
    rw [hQfun, hQP τ] at h
    exact h
  have hε0 : 0 < ε := hε.1
  exact t18cb_builder_at p D E ω R k r f (Sel R e) x y (fun b Z => F ε R e b Z.card Z) c θb bA U
    c₁ κ C aD Θ aH Ha αa βa (Work ω) G AUp ε Cw bw r₁ (N ε) (n ε) u v
    (assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε) (grid ε R e) profL B₀ v₀ wm a
    ρc fb bl Arest₀ inact₀ H₀ ArestL inactL hR (hcpos R hR) hε0 (hεw ε hε) (hε48 ε hε) (hwin ε hε)
    hk ha haD haH hC hθb hρc2 hρcw hH₀ hArest0 hArestH hinact0 hinactH hinact hr hκ hfb
    (fun b Z z => hF ε R e b Z.card Z z) hsupp hUsub hΘw hΘUi hΘU hΘc1 hΘf hΘa hbl hbA hΘb hΘW
    hposW hΘbuf hinactL hArestL hΘrI hΘrG hgood.1.1 hgood.1.2 hP0 hPL hharms
    (fun b hb S0 hprem => hspanIn Sel hSel ε hε R hR hdens ω hω hbadEx hgood e he hcap hnm u v hu0
      huv hvL hband b hb S0 hprem) hu0 huv hvL hband

/-! ## Part 7: named input 1 through F4-Arms's L4, and the origin-ball obstruction -/

/-- **The arm geometry of the common path at a label** (the hypothesis `hgeom` of F4-Arms's L4
`t18_harms_of_armEnv`, at every geodesic of `T18HarmsInputC4`'s form): at every entrance into the
contact ball after a gap, and at the last visit, the path has an arm piece (`T18ArmPiece`, a
`κ`-isometric piece of the recentred metric inside `θ.K`) from `θ.A0` to `θ.A1`. -/
def T18ArmGeomInputC4 (p : Parameters) (D : Rule p) (Ha αa βa ρc : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Prop :=
  ∀ ω ∈ s18GoodField p D, ∀ i : T18C4Lab p.d,
    T18ArmEnv p D Ha αa βa i.1 (t18c4radR i) ω →
    ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
    ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
    HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ρc * t18c4radR i < cubicalRadius ((Q 0 : Space p.d) - i.1) →
    ρc * t18c4radR i < cubicalRadius ((Q L : Space p.d) - i.1) →
    ∃ κ : ℝ, 0 < κ ∧
      ∀ τ ∈ Ioo 0 L, (fun s => (Q s : Space p.d)) τ ∈ s18CBall i.1 (ρc * t18c4radR i) →
      ∀ σ, 0 ≤ σ → σ < τ →
      (∀ s ∈ Ico σ τ, (fun s => (Q s : Space p.d)) s ∉ s18CBall i.1 (ρc * t18c4radR i)) →
      (∃ τ₁, T18ArmPiece (D (t18wlRec (t18c4radR i) i.1 ω)).toExtMetric (t18c4Θ Θ i).K κ
          (fun s => (Q s : Space p.d)) τ₁ τ ∧
        (fun s => (Q s : Space p.d)) τ ∈ (t18c4Θ Θ i).A0 ∧
        (fun s => (Q s : Space p.d)) τ₁ ∈ (t18c4Θ Θ i).A1) ∧
      (∃ l₁, T18ArmPiece (D (t18wlRec (t18c4radR i) i.1 ω)).toExtMetric (t18c4Θ Θ i).K κ
          (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (ρc * t18c4radR i))) l₁ ∧
        (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (ρc * t18c4radR i))) ∈
          (t18c4Θ Θ i).A0 ∧
        (fun s => (Q s : Space p.d)) l₁ ∈ (t18c4Θ Θ i).A1)

/-- **Named input 1 from F4-Arms's L4**: with R-El's closed modulus set inside every label's `El`,
the arm geometry `T18ArmGeomInputC4` gives `T18HarmsInputC4` (`t18_harms_of_armEnv`). -/
theorem t18cb_harmsInput_of_armGeom (p : Parameters) (D : Rule p) (Ha αa βa ρc : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hEl : ∀ i : T18C4Lab p.d, t18ElR4 Ha αa βa ⊆ (t18c4Θ Θ i).base.El)
    (hgeom : T18ArmGeomInputC4 p D Ha αa βa ρc Θ) : T18HarmsInputC4 p D Ha αa βa ρc Θ := by
  intro ω hω i henv R L Q hgeo hunit hcont h0 hL τ hτ hin σ hσ0 hστ hgap
  obtain ⟨κ, hκ, hg⟩ := hgeom ω hω i henv R L Q hgeo hunit hcont h0 hL
  exact t18_harms_of_armEnv D (t18c4radR i) i.1 (t18c4Θ Θ i) hκ henv (hEl i)
    (fun s => (Q s : Space p.d)) L (s18CBall i.1 (ρc * t18c4radR i)) hg τ hτ hin σ hσ0 hστ hgap

/-- **The origin-ball obstruction to L4 in the C4 types**: an arm piece (`T18ArmPiece`, inherited
from `T18ArmEnv`'s region `cubicalRadius ≤ 2` about the origin) ending at a point of a label's
contact ball forces the label to lie within `2 + ρc · rad` of the origin. For D3a's labels
(`R ≤ cubicalRadius z`, `rad ≤ εR`) this fails as soon as `R > 2 + ρc ε R`, so the hypothesis
`hgeom` of L4 (and `T18ArmGeomInputC4`) can only hold at labels the path never contacts. -/
theorem t18cb_armPiece_contact_near_origin {d : ℕ} {A : ExtMetric (Space d)} {K : Set (Space d)}
    {κ : ℝ} {P : ℝ → Space d} {τ₁ τ : ℝ} (hpiece : T18ArmPiece A K κ P τ₁ τ) {z : Space d} {ρ : ℝ}
    (hin : P τ ∈ s18CBall z ρ) : cubicalRadius z ≤ 2 + ρ := by
  have h2 : cubicalRadius (P τ) ≤ 2 := hpiece.2.2.2.2 τ ⟨hpiece.1.le, le_rfl⟩
  have htri := cubicalRadius_sub_le z (P τ) 0
  rw [sub_zero, sub_zero, cubicalRadius_sub_comm] at htri
  have hin' : cubicalRadius (P τ - z) ≤ ρ := hin
  linarith

end PositiveQMetric

end

#print axioms PositiveQMetric.t18cb_localBudget_scale
#print axioms PositiveQMetric.t18cb_pathObligation_of_cert
#print axioms PositiveQMetric.t18cb_sphereAvg_addFun_eq_of_vanish
#print axioms PositiveQMetric.t18cb_builder_at
#print axioms PositiveQMetric.t18pdc3c_coreBuilderFieldC4_holds
#print axioms PositiveQMetric.t18cb_harmsInput_of_armGeom
#print axioms PositiveQMetric.t18cb_armPiece_contact_near_origin
