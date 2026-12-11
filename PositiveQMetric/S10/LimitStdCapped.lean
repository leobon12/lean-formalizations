import PositiveQMetric.S10.LimitStdMenu
import PositiveQMetric.Interfaces.I07Close
import PositiveQMetric.Interfaces.I07CloseResidual

/-!
# PR-SV-10 round 7: `S11StdCappedInput` from the pinned capped menu

The capped-menu half of `S11StdCappedInput p` is SV-10.14 for the source model's fine field below
`1` on the standard annulus. The source model carries the pinned field `srcField` (law
`normLGFLaw`, `srcField_law`) and the fine field on one space, and their mollifications differ on
the standard buffer by at most one cutoff-free random variable `Z` (`s10m_fine_pinned_close`).
So SV-10.14 for the pinned field under `normLGFLaw` (I07's `I07cCappedMenuInput`, at the standard
annulus) transfers to the fine field on `srcP`:

* events: the preimage of the pinned event under `srcField`, intersected with `{Z ≤ M}`. This set
  is measurable in the sample, so no test-event reconstruction is needed (unlike the
  fine-to-pinned direction `i07c_cappedMenu_transfer`);
* cores: the pinned core with every edge budget multiplied by `e^{ξM}` (`i07cCoreTransfer`);
* crossing and attachment constants: divided by `e^{ξM}` and `e^{2ξM}`.

Together with the menu-point tightness `s10m_stdMenuTight` this gives `S11StdCappedInput p` with
`b_t = a_{2^{-t}}` from `UniformEstimates` and the pinned capped menu at the standard annulus
(`s10m_stdCappedInput_of_pinned`). The pinned capped menu is the remaining input of I07 itself
(`I07cCappedMenuInput`; its producers `i07cCappedMenuInput_of_residualCore` and
`i07cCappedMenuInput_of_stationary`), so field 2 then needs nothing beyond I07's input
(`s10m_stdCappedInput_of_i07c`, `s10m_stdCappedInput_of_residualCore`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly Interfaces

variable (p : Parameters)

/-- **SV-10.14 moves from the pinned field to the source fine field**, for the standard annulus
and any normalizer. -/
theorem s10m_cappedMenu_of_pinned (b : ℝ → ℝ)
    (hpin : S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      b) :
    S10BCappedMenuInput srcP p.ξ.1 (fun t ω => i07cField p t (srcFineAt p.d stdUnit ω))
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      b := by
  classical
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  obtain ⟨Rρ, hRρ0, hRρ⟩ := s10br_mollifier_support p.ρ
  intro ε pStar hε hp0 hp1
  obtain ⟨M, hM0, hMP⟩ := i07c_exists_level (P := srcP) (s10m_measurable_Z p Rρ)
    (q := pStar / 4) (by positivity)
  set c : ℝ := Real.exp (p.ξ.1 * M) with hc
  have hcpos : 0 < c := Real.exp_pos _
  obtain ⟨S, t₀, T, a₀, hSV, hT, ha₀, hG⟩ :=
    hpin (ε / c ^ 2) (pStar / 2) (by positivity) (by positivity) (by linarith)
  refine ⟨S, t₀, c * T, a₀ / c, hSV, by positivity, by positivity, fun t ht => ?_⟩
  obtain ⟨Gt, hGtm, hGtP, hGt⟩ := hG t ht
  set Z : SrcΩ → ℝ := s10mZ p Rρ with hZdef
  refine ⟨srcField p.d ⁻¹' Gt ∩ {ω | Z ω ≤ M},
    (srcField_measurable p.d hGtm).inter (measurableSet_le (s10m_measurable_Z p Rρ) measurable_const),
    ?_, fun ω hω => ?_⟩
  · -- probability
    have hpre : srcP (srcField p.d ⁻¹' Gt) = HigherDimLQGMetric.normLGFLaw p.d Gt := by
      rw [← hlaw, Measure.map_apply (srcField_measurable p.d) hGtm]
    have hsplit : srcP (srcField p.d ⁻¹' Gt) ≤
        srcP (srcField p.d ⁻¹' Gt ∩ {ω | Z ω ≤ M}) + srcP {ω | M < Z ω} :=
      calc srcP (srcField p.d ⁻¹' Gt)
          ≤ srcP ((srcField p.d ⁻¹' Gt ∩ {ω | Z ω ≤ M}) ∪ {ω | M < Z ω}) := by
            refine measure_mono fun ω hω => ?_
            by_cases hz : Z ω ≤ M
            · exact Or.inl ⟨hω, hz⟩
            · exact Or.inr (not_le.mp hz)
        _ ≤ _ := measure_union_le _ _
    calc ENNReal.ofReal (1 - 3 * pStar / 4)
        ≤ ENNReal.ofReal (1 - 3 * (pStar / 2) / 4) - ENNReal.ofReal (pStar / 4) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ srcP (srcField p.d ⁻¹' Gt) - srcP {ω | M < Z ω} := by
          rw [hpre]; exact tsub_le_tsub hGtP hMP
      _ ≤ srcP (srcField p.d ⁻¹' Gt ∩ {ω | Z ω ≤ M}) := tsub_le_iff_right.mpr hsplit
  · -- the transferred core
    obtain ⟨hωG, hωZ⟩ := hω
    simp only [mem_preimage] at hωG
    simp only [mem_ofPred_eq] at hωZ
    obtain ⟨Gc, hGS, hmass, hcross, hatt⟩ := hGt (srcField p.d ω) hωG
    have hφ : ∀ x ∈ annularBuffer (stdAnnulus p.d),
        |i07cField p t (srcFineAt p.d stdUnit ω) x - i07cField p t (srcField p.d ω) x| ≤ M :=
      fun x hx => (s10m_fine_pinned_close p hRρ0.le hRρ t ω x hx).trans hωZ
    have hφ' : ∀ x ∈ annularBuffer (stdAnnulus p.d),
        |i07cField p t (srcField p.d ω) x - i07cField p t (srcFineAt p.d stdUnit ω) x| ≤ M :=
      fun x hx => by rw [abs_sub_comm]; exact hφ x hx
    have hle := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer (stdAnnulus p.d))) =>
      i07c_weightedLength_le_of_abs_le hξ hφ hγ
    have hle' := fun γ (hγ : MapsTo γ (Icc 0 1) (annularBuffer (stdAnnulus p.d))) =>
      i07c_weightedLength_le_of_abs_le hξ hφ' hγ
    refine ⟨i07cCoreTransfer Gc _ hle, hGS, ?_, ?_, ?_⟩
    · -- mass
      refine (le_of_eq (i07cCoreTransfer_mass _ _ _)).trans ?_
      refine (by gcongr : _ ≤ ENNReal.ofReal c * ENNReal.ofReal (T * b t)).trans ?_
      rw [← ENNReal.ofReal_mul hcpos.le, mul_assoc]
    · -- crossing
      intro Q hQ
      have h1 := (hcross Q hQ).trans (hle' Q hQ.2.1)
      have h2 : ENNReal.ofReal (a₀ * b t) / ENNReal.ofReal c ≤
          weightedLength p.ξ.1 (i07cField p t (srcFineAt p.d stdUnit ω)) Q :=
        ENNReal.div_le_of_le_mul' h1
      refine le_trans (le_of_eq ?_) h2
      rw [← ENNReal.ofReal_div_of_pos hcpos]
      congr 1
      ring
    · -- attachment
      intro Q hQ
      obtain ⟨v, hv, s, hs, hd⟩ := hatt Q hQ
      refine ⟨v, hv, s, hs, ?_⟩
      have hd1 := i07c_weightedDistanceIn_le_of_abs_le hξ hφ (Q s) (Gc.vertex v)
      have e : ∀ X : ℝ≥0∞, ENNReal.ofReal c * (ENNReal.ofReal (ε / c ^ 2) *
          (ENNReal.ofReal c * X)) = ENNReal.ofReal ε * X := by
        intro X
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcpos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
      calc weightedDistanceIn p.ξ.1 (i07cField p t (srcFineAt p.d stdUnit ω))
            (annularBuffer (stdAnnulus p.d)) (Q s) (Gc.vertex v)
          ≤ ENNReal.ofReal c * weightedDistanceIn p.ξ.1 (i07cField p t (srcField p.d ω))
              (annularBuffer (stdAnnulus p.d)) (Q s) (Gc.vertex v) := hd1
        _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (ε / c ^ 2) *
              (ENNReal.ofReal c *
                weightedLength p.ξ.1 (i07cField p t (srcFineAt p.d stdUnit ω)) Q)) := by
            gcongr
            exact hd.trans (by gcongr; exact hle' Q hQ.2.1)
        _ = ENNReal.ofReal ε *
              weightedLength p.ξ.1 (i07cField p t (srcFineAt p.d stdUnit ω)) Q := e _

/-- **`S11StdCappedInput` from the pinned capped menu at the standard annulus**, with
`b_t = a_{2^{-t}}`; the menu-point tightness is `s10m_stdMenuTight` (from `UniformEstimates`). -/
theorem s10m_stdCappedInput_of_pinned (est : UniformEstimates p)
    (hpin : S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      (i07cNormalizer p)) :
    S11StdCappedInput p :=
  ⟨i07cNormalizer p, fun _ _ => (i01_holds p).1 _, s10m_cappedMenu_of_pinned p _ hpin,
    s10m_stdMenuTight p est⟩

/-- **Field 2's last input from I07's input**: `S11StdCappedInput p` from `I07cCappedMenuInput p`
(SV-10.14 for the pinned field, used at the standard annulus only). -/
theorem s10m_stdCappedInput_of_i07c (hQ : 0 < Q p) (est : UniformEstimates p)
    (hMenu : I07cCappedMenuInput p) : S11StdCappedInput p :=
  s10m_stdCappedInput_of_pinned p est (hMenu hQ est (stdAnnulus p.d))

/-- `S11StdCappedInput p` from §10's route (b) of SV-10.13 for the pinned field
(`I07cResidualCoreInput`, the remaining input of `i07_holds_of_residualCore`). -/
theorem s10m_stdCappedInput_of_residualCore (hQ : 0 < Q p) (est : UniformEstimates p)
    (hRes : I07cResidualCoreInput p) : S11StdCappedInput p :=
  s10m_stdCappedInput_of_i07c p hQ est (i07cCappedMenuInput_of_residualCore p hRes)

/-- `S11StdCappedInput p` from the XR-F01 route of I07 (`I07cStationaryMenuInput`). -/
theorem s10m_stdCappedInput_of_stationary (hQ : 0 < Q p) (est : UniformEstimates p)
    (hStat : I07cStationaryMenuInput p) : S11StdCappedInput p :=
  s10m_stdCappedInput_of_i07c p hQ est (i07cCappedMenuInput_of_stationary p hStat)

/-- **The standard-annulus instance of I07's route-(b) input** (`I07cResidualCoreInput` at
`A = stdAnnulus p.d` only): §8's residual common core (SV-10.13 route (b)) for the LFPP metric of
the pinned field under `normLGFLaw` at real cutoffs, on the standard buffer, with the comparisons
`A ≤ K₁ b`, `k₁ b ≤ c ≤ J b` of the shifted envelopes with `b_t = a_{2^{-t}}`, an envelope
exponent `a₀ < χ`, (8.3) for the first good depth, and finite grids inside the buffer. -/
def S10StdResidualCoreInput : Prop :=
  ∃ (Aθ cθ : ℝ → ℕ → ℝ) (a₀ : ℝ) (L₀ : ℕ) (C c : ℝ)
    (Mdep : ℝ → ℕ → Distribution p.d → ℕ) (S : ℕ → ℕ → Set (Space p.d)) (K₁ k₁ J : ℝ),
    0 ≤ C ∧ 0 < c ∧ a₀ < χ p ∧
    S08ResidualCommonCoreInput (HigherDimLQGMetric.normLGFLaw p.d) (i07cMetric p)
      (annularBuffer (stdAnnulus p.d)) (i07cArmRange p (stdAnnulus p.d))
      (i07cArmLen p (stdAnnulus p.d)) Aθ cθ a₀ L₀ C c Mdep S ∧
    0 ≤ K₁ ∧ 0 < k₁ ∧
    (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * i07cNormalizer p (n + θ)) ∧
    (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * i07cNormalizer p (n + θ) ≤ cθ θ n) ∧
    (∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * i07cNormalizer p (n + θ)) ∧
    (∀ t L, Measurable (Mdep t L)) ∧
    (∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → (HigherDimLQGMetric.normLGFLaw p.d).real {h | m < Mdep t L h} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2))) ∧
    (∀ L M, (S L M).Finite) ∧ (∀ L M, S L M ⊆ annularBuffer (stdAnnulus p.d))

/-- I07's route-(b) input gives its standard-annulus instance. -/
theorem s10m_stdResidualCore_of_i07c (hQ : 0 < Q p) (est : UniformEstimates p)
    (hRes : I07cResidualCoreInput p) : S10StdResidualCoreInput p :=
  hRes hQ est (stdAnnulus p.d)

/-- **SV-10.14 for the pinned field at the standard annulus** from the standard-annulus residual
core (route (b) of SV-10.13 and generic capping); `hratio` and the crossing lower tail come from
`UniformEstimates`. -/
theorem s10m_pinnedStdMenu_of_residual (est : UniformEstimates p)
    (hRes : S10StdResidualCoreInput p) :
    S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      (i07cNormalizer p) := by
  have := i07c_isProbability p
  obtain ⟨Aθ, cθ, a₀, L₀, C, c, Mdep, S, K₁, k₁, J, hC, hc, ha₀, hres, hK₁, hk₁, hA, hc₁, hcJ,
    hMm, hMtail, hS, hSV⟩ := hRes
  obtain ⟨cη, hcη, hratio⟩ := i07c_ratio_of_uniform p est ha₀
  have hscale : ∀ t : ℝ, (i07cScale t).1 ≤ 1 := fun t => by
    show (2 : ℝ) ^ (-((Real.toNNReal t : ℝ))) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  exact i07c_cappedMenu_of_residual p (stdAnnulus p.d) (HigherDimLQGMetric.normLGFLaw p.d) id
    measurable_id (i07cNormalizer p) (fun t _ => (i01_holds p).1 _) hC hc hres hK₁ hk₁ hcη hA
    hc₁ hcJ hratio hMm hMtail hS hSV (fun η hη => by
      obtain ⟨lower, hlower, htail⟩ := i07c_crossing_lower_tail p est (stdAnnulus p.d) hη
      exact ⟨lower, hlower, fun t _ => htail (i07cScale t) (hscale t)⟩)

/-- **`S11StdCappedInput p` from the standard-annulus residual core**: field 2's last input
reduced to §8's residual common core for the pinned field on the standard annulus alone. -/
theorem s10m_stdCappedInput_of_stdResidual (est : UniformEstimates p)
    (hRes : S10StdResidualCoreInput p) : S11StdCappedInput p :=
  s10m_stdCappedInput_of_pinned p est (s10m_pinnedStdMenu_of_residual p est hRes)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10m_cappedMenu_of_pinned
#print axioms PositiveQMetric.S11.s10m_stdCappedInput_of_pinned
#print axioms PositiveQMetric.S11.s10m_stdCappedInput_of_i07c
#print axioms PositiveQMetric.S11.s10m_stdCappedInput_of_residualCore
#print axioms PositiveQMetric.S11.s10m_stdCappedInput_of_stationary
#print axioms PositiveQMetric.S11.s10m_pinnedStdMenu_of_residual
#print axioms PositiveQMetric.S11.s10m_stdCappedInput_of_stdResidual
