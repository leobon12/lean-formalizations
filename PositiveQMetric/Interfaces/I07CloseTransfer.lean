import PositiveQMetric.Interfaces.I07CloseResidual
import PositiveQMetric.S10.B_16

/-!
# IF-07-c: the stationary-to-pinned transfer of §10's capped menu (XR-F01 for I07)

§10 proves its capped menu (SV-10.14, `S10BCappedMenuInput`) for the stationary convolution
field `X_t = mollify ρ (2^{-t}) H_{0,∞}` in the units `b_t` of its stationary point quantile
(audit finding XR-F01). Interface I07 needs it for the sphere-pinned field `h` under
`normLGFLaw`, in the units `a_ε` of the pinned median. This file proves the transfer, given

* a coupling of the pinned field `h` with the fine field `F` on one probability space, with one
  measurable correction variable `Z_V` bounding `|h * ρ_ε − F * ρ_ε|` on each compact `V` for
  every outcome and every cutoff (SV-02.9; this is the form of IF-06-c's `i06_correction`);
* the bounded normalizer comparison `k b_t ≤ a_(2^{-t}) ≤ K b_t` (XR-F01; the form of
  IF-06-c's `i06_normalizer_comparable`).

The pinned event is PR-SV-10-B's countable test event (`S10BTestEvent`, `S10/B_16Event.lean`)
of the pinned field, a measurable subset of the distribution space. Its preimage under the
coupling contains the stationary event intersected with `{Z_V ≤ M}`, by the deterministic
perturbation bounds `e^{±ξM}` for lengths and constrained distances. On the test event,
PR-SV-10-B's reconstruction gives the pinned core.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## Deterministic perturbation bounds -/

/-- A field perturbation bounded by `M` on `V` changes the LFPP length of a path in `V` by at
most the factor `e^{ξM}`. -/
theorem i07c_weightedLength_le_of_abs_le {d : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {φ₁ φ₂ : Space d → ℝ}
    {V : Set (Space d)} {M : ℝ} (hφ : ∀ x ∈ V, |φ₁ x - φ₂ x| ≤ M) {γ : ℝ → Space d}
    (hγ : MapsTo γ (Icc 0 1) V) :
    weightedLength ξ φ₁ γ ≤ ENNReal.ofReal (Real.exp (ξ * M)) * weightedLength ξ φ₂ γ := by
  unfold weightedLength HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
    (Filter.Eventually.of_forall fun t ht => ?_))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : φ₁ (γ t) ≤ φ₂ (γ t) + M := by
    have := hφ _ (hγ ht)
    linarith [le_abs_self (φ₁ (γ t) - φ₂ (γ t))]
  have h2 : Real.exp (ξ * φ₁ (γ t)) ≤ Real.exp (ξ * M) * Real.exp (ξ * φ₂ (γ t)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (ξ * φ₁ (γ t)) * ‖deriv γ t‖
      ≤ (Real.exp (ξ * M) * Real.exp (ξ * φ₂ (γ t))) * ‖deriv γ t‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = Real.exp (ξ * M) * (Real.exp (ξ * φ₂ (γ t)) * ‖deriv γ t‖) := by ring

/-- The same factor for constrained distances in `V`. -/
theorem i07c_weightedDistanceIn_le_of_abs_le {d : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {φ₁ φ₂ : Space d → ℝ} {V : Set (Space d)} {M : ℝ} (hφ : ∀ x ∈ V, |φ₁ x - φ₂ x| ≤ M)
    (x y : Space d) :
    weightedDistanceIn ξ φ₁ V x y ≤
      ENNReal.ofReal (Real.exp (ξ * M)) * weightedDistanceIn ξ φ₂ V x y := by
  unfold weightedDistanceIn HigherDimLQGMetric.fieldDistIn
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact le_iInf fun P => (iInf_le _ P).trans (i07c_weightedLength_le_of_abs_le hξ hφ P.2.2)

/-- A field core for `φ₂` is a field core for `φ₁` with every edge budget multiplied by the
length-perturbation factor `c`. -/
def i07cCoreTransfer {d : ℕ} {ξ : ℝ} {φ₁ φ₂ : Space d → ℝ} {V : Set (Space d)}
    (G : S10BFieldCore ξ φ₂ V) (c : ℝ≥0∞)
    (hle : ∀ γ : ℝ → Space d, MapsTo γ (Icc 0 1) V →
      weightedLength ξ φ₁ γ ≤ c * weightedLength ξ φ₂ γ) : S10BFieldCore ξ φ₁ V where
  vertexCount := G.vertexCount
  graph := G.graph
  connected := G.connected
  vertex := G.vertex
  vertex_mem := G.vertex_mem
  edgePath := G.edgePath
  edge_path := G.edge_path
  edge_mem := G.edge_mem
  edgeCost := fun e => c * G.edgeCost e
  edge_cost_le := fun u v huv =>
    (hle _ (G.edge_mem u v huv)).trans (by gcongr; exact G.edge_cost_le u v huv)
  eligible := G.eligible
  eligible_nonempty := G.eligible_nonempty

theorem i07cCoreTransfer_mass {d : ℕ} {ξ : ℝ} {φ₁ φ₂ : Space d → ℝ} {V : Set (Space d)}
    (G : S10BFieldCore ξ φ₂ V) (c : ℝ≥0∞)
    (hle : ∀ γ : ℝ → Space d, MapsTo γ (Icc 0 1) V →
      weightedLength ξ φ₁ γ ≤ c * weightedLength ξ φ₂ γ) :
    (i07cCoreTransfer G c hle).mass = c * G.mass := by
  classical
  unfold S10BFieldCore.mass
  rw [Finset.mul_sum]
  rfl

/-! ## Probability helpers -/

/-- A real random variable is eventually below any level with high probability. -/
theorem i07c_exists_level {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 ≤ M ∧ P {ω | M < Z ω} ≤ ENNReal.ofReal q := by
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) < Z ω} := fun m n hmn ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hω
  have hempty : (⋂ n : ℕ, {ω | (n : ℝ) < Z ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge (Z ω)
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_lt measurable_const hZ).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (ht.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hq)))
  exact ⟨n, by positivity, hn n le_rfl⟩

/-! ## The transfer -/

/-- **XR-F01 transfer of §10's capped menu for one annulus.** From a coupling `(P, h, F)` of
the pinned field and the fine field with a measurable correction `Z` on the buffer, a bounded
normalizer comparison `k b ≤ a ≤ K b`, and §10's capped menu for the stationary field
`mollify ρ (2^{-t}) F` in `b` units, the capped menu for the pinned field under `normLGFLaw` in
pinned units. -/
theorem i07c_cappedMenu_transfer (p : Parameters) (A : Annulus p.d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h F : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (Z : Ω → ℝ) (hZm : Measurable Z)
    (hcorr : ∀ ω (t : ℝ≥0), ∀ x ∈ annularBuffer A,
      |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {k K : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hcomp : ∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t)
    (hMenu : S10BCappedMenuInput P p.ξ.1 (fun t ω => mollify p.ρ (i07cScale t) (F ω))
      (annularBuffer A) (i07cInner A) (i07cOuter A) (fun t => b (Real.toNNReal t))) :
    S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer A) (i07cInner A) (i07cOuter A) (i07cNormalizer p) := by
  classical
  have hlaw : P.map h = HigherDimLQGMetric.normLGFLaw p.d := by
    exact (wholeSpaceLaw_characterization ⟨p.d, p.dimension⟩).2.2 _ inferInstance hh.map_id
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hV : IsOpen (annularBuffer A) :=
    (HigherDimLFPP.DGZ.isOpen_obox A.center (2 * A.outer.1)).sdiff isClosed_closure
  have hdisj : Disjoint (i07cInner A) (i07cOuter A) :=
    Set.disjoint_left.mpr fun x hx hx' => i07c_arm_ends_ne A hx hx' rfl
  intro ε pStar hε hp0 hp1
  -- the correction level
  obtain ⟨M, hM0, hMP⟩ := i07c_exists_level (P := P) hZm (q := pStar / 4) (by positivity)
  set c : ℝ := Real.exp (p.ξ.1 * M) with hc
  have hcpos : 0 < c := Real.exp_pos _
  -- §10's stationary capped menu
  obtain ⟨S, t₀, T, a₀, hSV, hT, ha₀, hG⟩ :=
    hMenu (ε / (4 * c ^ 2)) (pStar / 2) (by positivity) (by positivity) (by linarith)
  obtain ⟨Din, hDinc, hDinB, hDin⟩ := s10b_exists_countable_dense (i07cInner A)
  obtain ⟨Dout, hDoutc, hDoutB, hDout⟩ := s10b_exists_countable_dense (i07cOuter A)
  set T₁ : ℝ := c * T / k with hT₁
  set a₁ : ℝ := a₀ / (c * K) with ha₁
  refine ⟨S, max t₀ 0, ((S.card : ℝ) ^ 2 + 1) * (2 * T₁), a₁, hSV, by positivity, by positivity,
    fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  set τ : ℝ≥0 := Real.toNNReal t with hτ
  set at' : ℝ := i07cNormalizer p t with hat'
  have hat'pos : 0 < at' := (i01_holds p).1 _
  have hbt := hb τ
  obtain ⟨hkb, hKb⟩ := hcomp τ
  have hkb' : k * b τ ≤ at' := hkb
  have hKb' : at' ≤ K * b τ := hKb
  -- the pinned test event
  set B : Set (Distribution p.d) :=
    {g | S10BTestEvent p.ξ.1 (i07cField p t g) (annularBuffer A) Din Dout S (T₁ * at')
      (a₁ * at') (ε / 2)} with hBdef
  have hBm : MeasurableSet B :=
    s10b_measurableSet_testEvent _ p.ξ.1 (fun g => i07cField p t g)
      (fun g => continuous_mollify p.ρ (i07cScale t) g) hV
      (fun z _ => (measurable_mollify p.ρ (i07cScale t)).comp
        (measurable_id.prodMk measurable_const)) hDinc hDoutc S _ _ _
  obtain ⟨Gt, hGtm, hGtP, hGt⟩ := hG t ((le_max_left _ _).trans ht)
  have hsub : Gt ∩ {ω | Z ω ≤ M} ⊆ h ⁻¹' B := by
    rintro ω ⟨hωG, hωZ⟩
    simp only [mem_ofPred_eq] at hωZ
    obtain ⟨Gc, hGS, hmass, hcross, hatt⟩ := hGt ω hωG
    have hφ : ∀ x ∈ annularBuffer A,
        |i07cField p t (h ω) x - mollify p.ρ (i07cScale t) (F ω) x| ≤ M :=
      fun x hx => (hcorr ω τ x hx).trans hωZ
    have hφ' : ∀ x ∈ annularBuffer A,
        |mollify p.ρ (i07cScale t) (F ω) x - i07cField p t (h ω) x| ≤ M :=
      fun x hx => by rw [abs_sub_comm]; exact hφ x hx
    have hle := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer A)) =>
      i07c_weightedLength_le_of_abs_le hξ hφ hγ
    have hle' := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer A)) =>
      i07c_weightedLength_le_of_abs_le hξ hφ' hγ
    show S10BTestEvent p.ξ.1 (i07cField p t (h ω)) (annularBuffer A) Din Dout S (T₁ * at')
      (a₁ * at') (ε / 2)
    refine s10b_testEvent_of_core (continuous_mollify p.ρ (i07cScale t) (h ω)) hV hDinB hDoutB
      hdisj (ε₁ := ε / 4) (by positivity) (by linarith) (i07cCoreTransfer Gc _ hle) hGS ?_ ?_ ?_
    · -- mass
      refine (le_of_eq (i07cCoreTransfer_mass _ _ _)).trans ?_
      refine (by gcongr : _ ≤ ENNReal.ofReal c * ENNReal.ofReal (T * b τ)).trans ?_
      rw [← ENNReal.ofReal_mul hcpos.le]
      apply ENNReal.ofReal_le_ofReal
      show c * (T * b τ) ≤ c * T / k * at'
      have : b τ ≤ at' / k := by rw [le_div_iff₀ hk]; linarith
      calc c * (T * b τ) ≤ c * (T * (at' / k)) := by gcongr
        _ = c * T / k * at' := by ring
    · -- crossing
      intro Q hQ
      have h1 := (hcross Q hQ).trans (hle' Q hQ.2.1)
      have h2 : ENNReal.ofReal (a₀ * b τ) / ENNReal.ofReal c ≤
          weightedLength p.ξ.1 (i07cField p t (h ω)) Q :=
        ENNReal.div_le_of_le_mul' h1
      refine le_trans ?_ h2
      rw [← ENNReal.ofReal_div_of_pos hcpos]
      apply ENNReal.ofReal_le_ofReal
      show a₀ / (c * K) * at' ≤ a₀ * b τ / c
      have : at' ≤ K * b τ := hKb'
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hcpos]
      calc a₀ * at' * c ≤ a₀ * (K * b τ) * c := by gcongr
        _ = a₀ * b τ * (c * K) := by ring
    · -- attachment
      intro Q hQ
      obtain ⟨v, hv, s, hs, hd⟩ := hatt Q hQ
      refine ⟨v, hv, s, hs, ?_⟩
      have hd1 := i07c_weightedDistanceIn_le_of_abs_le hξ hφ (Q s) (Gc.vertex v)
      have e : ∀ X : ℝ≥0∞, ENNReal.ofReal c * (ENNReal.ofReal (ε / (4 * c ^ 2)) *
          (ENNReal.ofReal c * X)) = ENNReal.ofReal (ε / 4) * X := by
        intro X
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcpos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
      calc weightedDistanceIn p.ξ.1 (i07cField p t (h ω)) (annularBuffer A) (Q s) (Gc.vertex v)
          ≤ ENNReal.ofReal c * weightedDistanceIn p.ξ.1 (mollify p.ρ (i07cScale t) (F ω))
              (annularBuffer A) (Q s) (Gc.vertex v) := hd1
        _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (ε / (4 * c ^ 2)) *
              (ENNReal.ofReal c * weightedLength p.ξ.1 (i07cField p t (h ω)) Q)) := by
            gcongr
            exact hd.trans (by gcongr; exact hle' Q hQ.2.1)
        _ = ENNReal.ofReal (ε / 4) * weightedLength p.ξ.1 (i07cField p t (h ω)) Q := e _
  refine ⟨B, hBm, ?_, fun g hg => ?_⟩
  · -- probability
    rw [← hlaw, Measure.map_apply hh.1.measurable hBm]
    have hsplit : P Gt ≤ P (Gt ∩ {ω | Z ω ≤ M}) + P {ω | M < Z ω} :=
      calc P Gt ≤ P ((Gt ∩ {ω | Z ω ≤ M}) ∪ {ω | M < Z ω}) := by
            refine measure_mono fun ω hω => ?_
            by_cases hz : Z ω ≤ M
            · exact Or.inl ⟨hω, hz⟩
            · exact Or.inr (not_le.mp hz)
        _ ≤ _ := measure_union_le _ _
    calc ENNReal.ofReal (1 - 3 * pStar / 4)
        ≤ ENNReal.ofReal (1 - 3 * (pStar / 2) / 4) - ENNReal.ofReal (pStar / 4) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ P Gt - P {ω | M < Z ω} := tsub_le_tsub hGtP hMP
      _ ≤ P (Gt ∩ {ω | Z ω ≤ M}) := tsub_le_iff_right.mpr hsplit
      _ ≤ P (h ⁻¹' B) := measure_mono hsub
  · -- reconstruction on the pinned test event
    have hψ := continuous_mollify p.ρ (i07cScale t) g
    obtain ⟨S', hS'mem, hne, hpair, hcrossA, hattA⟩ := s10b_arms_of_testEvent hψ hV hDin
      hDout hdisj (ε₂ := ε / 2) (ε := ε) (by positivity) (by linarith) hg
    have hS'S : S' ⊆ S := Finset.mem_powerset.mp hS'mem
    obtain ⟨Gc, hGcS', hall, hmassc⟩ := s10b_exists_core_of_pairwise hψ S'
      (fun x hx => hSV (hS'S hx)) hne (Tb := T₁ * at') (by positivity) hpair
    refine ⟨Gc, fun v hv => hS'S (hGcS' v hv), ?_, hcrossA, ?_⟩
    · refine hmassc.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcard : (S'.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hS'S
      have hcard2 : (S'.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 + 1 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        linarith
      have hTb : 0 ≤ 2 * (T₁ * at') := by positivity
      calc (S'.card : ℝ) ^ 2 * (2 * (T₁ * at')) ≤ ((S.card : ℝ) ^ 2 + 1) * (2 * (T₁ * at')) :=
            mul_le_mul_of_nonneg_right hcard2 hTb
        _ = ((S.card : ℝ) ^ 2 + 1) * (2 * T₁) * at' := by ring
    · intro Q hQ
      obtain ⟨v, hv, s, hs, hd⟩ := hattA Q hQ
      obtain ⟨u, hu, hu'⟩ := hall v hv
      exact ⟨u, hu, s, hs, hu' ▸ hd⟩

/-- **Remaining input of the XR-F01 route** (`I07cStationaryMenuInput`): one probability space
carrying the sphere-pinned field `h` (a normalized LGF, so its law is `normLGFLaw`) and a fine
field `F`, with

* for every compact `V`, one measurable correction `Z_V` with
  `|h * ρ_(2^{-t}) − F * ρ_(2^{-t})| ≤ Z_V` on `V` for every outcome and every `t ≥ 0`
  (SV-02.9; proved for F-0's construction by IF-06-c's `i06_correction`, in progress);
* a positive normalizer `b` with `k b_t ≤ a_(2^{-t}) ≤ K b_t` (XR-F01; IF-06-c's
  `i06_normalizer_comparable`, from SV-10.11/10.12 in `b_t` units);
* §10's capped menu (SV-10.14, `S10BCappedMenuInput`) for the stationary field
  `F * ρ_(2^{-t})` in `b_t` units, for every assembly annulus (producer: PR-SV-10's
  `s10_cappedMenuInput` applied to the stationary field).

The intended instance is F-0's fine field of a white noise. The statement does not force this
(`F = h`, `Z = 0`, `b = a` is allowed), so this input is never stronger than the pinned
`I07cCappedMenuInput`. -/
def I07cStationaryMenuInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h F : Ω → Distribution p.d)
      (b : ℝ≥0 → ℝ) (k K : ℝ),
      IsProbabilityMeasure P ∧ HigherDimLQGMetric.IsNormalizedLGF h P ∧
      0 < k ∧ 0 < K ∧ (∀ t, 0 < b t) ∧
      (∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t) ∧
      (∀ V : Set (Space p.d), IsCompact V → ∃ Z : Ω → ℝ, Measurable Z ∧
        ∀ ω (t : ℝ≥0), ∀ x ∈ V,
          |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω) ∧
      ∀ A : Annulus p.d, S10BCappedMenuInput P p.ξ.1
        (fun t ω => mollify p.ρ (i07cScale t) (F ω)) (annularBuffer A) (i07cInner A)
        (i07cOuter A) (fun t => b (Real.toNNReal t))

/-- The XR-F01 route gives the pinned capped menu of `I07Close.lean`. -/
theorem i07cCappedMenuInput_of_stationary (p : Parameters) (hStat : I07cStationaryMenuInput p) :
    I07cCappedMenuInput p := by
  intro hQ hU A
  obtain ⟨Ω, _, P, h, F, b, k, K, hP, hh, hk, hK, hb, hcomp, hcorr, hMenu⟩ := hStat hQ hU
  obtain ⟨Z, hZm, hZ⟩ := hcorr (HigherDimLFPP.DGZ.cbox A.center (2 * A.outer.1))
    (HigherDimLQGMetric.DGZ.isCompact_cbox A.center (2 * A.outer.1))
  exact i07c_cappedMenu_transfer p A P h F hh Z hZm
    (fun ω t x hx => hZ ω t x (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx.1)) b hb hk hK hcomp
    (hMenu A)

/-- **Interface I07 by the XR-F01 route**: from §10's stationary capped menu, the SV-02.9
coupling and the bounded normalizer comparison. -/
theorem i07_holds_of_stationaryMenu (p : Parameters) (hQ : 0 < Q p)
    (hStat : I07cStationaryMenuInput p) : ConnectorsStatement p :=
  i07_holds_of_cappedMenu p hQ (i07cCappedMenuInput_of_stationary p hStat)

/-- **Remaining input of the fully stationary route** (`I07cStationaryResidualInput`): the
coupling and normalizer comparison of `I07cStationaryMenuInput`, with §10's capped menu for the
stationary field replaced by the hypotheses of §10's own route (b) of SV-10.13 for that field,
in `b_t` units (`i07c_cappedMenu_of_residual`): §8's residual common core
`S08ResidualCommonCoreInput` for the LFPP metric of `F * ρ_(2^{-t})`, the envelope comparisons
of SV-10.8/10.10 and the real-cutoff ratio bound of SV-10.8, (8.3), the dyadic grid, and the
crossing lower tail of SV-10.11. -/
def I07cStationaryResidualInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h F : Ω → Distribution p.d)
      (b : ℝ≥0 → ℝ) (k K : ℝ),
      IsProbabilityMeasure P ∧ HigherDimLQGMetric.IsNormalizedLGF h P ∧ Measurable F ∧
      0 < k ∧ 0 < K ∧ (∀ t, 0 < b t) ∧
      (∀ t : ℝ≥0, k * b t ≤ a p (dyadicScale t) ∧ a p (dyadicScale t) ≤ K * b t) ∧
      (∀ V : Set (Space p.d), IsCompact V → ∃ Z : Ω → ℝ, Measurable Z ∧
        ∀ ω (t : ℝ≥0), ∀ x ∈ V,
          |mollify p.ρ (dyadicScale t) (h ω) x - mollify p.ρ (dyadicScale t) (F ω) x| ≤ Z ω) ∧
      ∀ A : Annulus p.d,
        ∃ (Aθ cθ : ℝ → ℕ → ℝ) (a₀ : ℝ) (L₀ : ℕ) (C c : ℝ) (Mdep : ℝ → ℕ → Ω → ℕ)
          (S : ℕ → ℕ → Set (Space p.d)) (K₁ k₁ J cη : ℝ),
          0 ≤ C ∧ 0 < c ∧
          S08ResidualCommonCoreInput P (fun t ω => i07cMetric p t (F ω)) (annularBuffer A)
            (i07cArmRange p A) (fun t ω => i07cArmLen p A t (F ω)) Aθ cθ a₀ L₀ C c Mdep S ∧
          0 ≤ K₁ ∧ 0 < k₁ ∧ 0 < cη ∧
          (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * b (Real.toNNReal (n + θ))) ∧
          (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * b (Real.toNNReal (n + θ)) ≤ cθ θ n) ∧
          (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * b (Real.toNNReal (n + θ))) ∧
          (∀ s t : ℝ, 0 ≤ s → s ≤ t →
            cη * pow2 (a₀ * (t - s)) ≤ b (Real.toNNReal s) / b (Real.toNNReal t)) ∧
          (∀ t L, Measurable (Mdep t L)) ∧
          (∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
            ∀ m : ℕ, L ≤ m → P.real {ω | m < Mdep t L ω} ≤
              Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2))) ∧
          (∀ L M, (S L M).Finite) ∧ (∀ L M, S L M ⊆ annularBuffer A) ∧
          (∀ η : ℝ, 0 < η → ∃ lower : ℝ, 0 < lower ∧ ∀ t : ℝ, 0 ≤ t →
            P {ω | crossing p (i07cScale t) A (F ω) <
              ENNReal.ofReal (lower * b (Real.toNNReal t))} ≤ ENNReal.ofReal η)

theorem i07cStationaryMenuInput_of_residual (p : Parameters)
    (hStat : I07cStationaryResidualInput p) : I07cStationaryMenuInput p := by
  intro hQ hU
  obtain ⟨Ω, _, P, h, F, b, k, K, hP, hh, hFm, hk, hK, hb, hcomp, hcorr, hres⟩ := hStat hQ hU
  refine ⟨Ω, inferInstance, P, h, F, b, k, K, hP, hh, hk, hK, hb, hcomp, hcorr, fun A => ?_⟩
  obtain ⟨Aθ, cθ, a₀, L₀, C, c, Mdep, S, K₁, k₁, J, cη, hC, hc, hr, hK₁, hk₁, hcη, hA, hc₁, hcJ,
    hratio, hMm, hMtail, hS, hSV, hlow⟩ := hres A
  exact i07c_cappedMenu_of_residual p A P F hFm (fun t => b (Real.toNNReal t))
    (fun t _ => hb _) hC hc hr hK₁ hk₁ hcη hA hc₁ hcJ hratio hMm hMtail hS hSV hlow

/-- **Interface I07 by the fully stationary route**: §10's route (b) of SV-10.13 and SV-10.14
for the stationary field in `b_t` units, then the XR-F01 transfer. -/
theorem i07_holds_of_stationaryResidual (p : Parameters) (hQ : 0 < Q p)
    (hStat : I07cStationaryResidualInput p) : ConnectorsStatement p :=
  i07_holds_of_stationaryMenu p hQ (i07cStationaryMenuInput_of_residual p hStat)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i07c_weightedLength_le_of_abs_le
#print axioms PositiveQMetric.Interfaces.i07c_weightedDistanceIn_le_of_abs_le
#print axioms PositiveQMetric.Interfaces.i07c_exists_level
#print axioms PositiveQMetric.Interfaces.i07c_cappedMenu_transfer
#print axioms PositiveQMetric.Interfaces.i07cCappedMenuInput_of_stationary
#print axioms PositiveQMetric.Interfaces.i07_holds_of_stationaryMenu
#print axioms PositiveQMetric.Interfaces.i07_holds_of_stationaryResidual
