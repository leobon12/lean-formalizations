import SmallParameterAllDim.R2.Win.Defs
import SmallParameterAllDim.F.Assembly.Normalize
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import HigherDimLQGContinuity.Param.Prop18
import HigherDimLQGContinuity.Final.Xi
import HigherDimLQGMetric.Limits.Median
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne

/-!
# The common-field family assembly (packet PF-CF of `planning/PLAN-F.md`)

F p. 3 (§1.2), p. 19–20 (§8): from a continuous mean-log version `X` on a small window (RB-WIN's
`R2.Win.PosVersionStmtSmall d ξ₀ X`, called `PosVersionOn` in PLAN-F) and a positively homogeneous continuous functional
`Φ` of the metric, the family `D γ = m(γ)⁻¹ • X (ξ(γ))`, `m(γ) = med Φ(X(ξ(γ)))`, `ξ(γ) = xiOfGamma d γ`, is a
common-field family in the sense of `IsCommonFieldFamilyS` for the normalization `med Φ(E) = 1` (PLAN-F D-6).

Main results:
* `measurable_lowerMedian_of_measurable`: for a jointly measurable `Y : S → Ω → ℝ` and a probability measure, the lower
  median `s ↦ med Y(s)` is measurable — by Tonelli's section measurability (`measurable_measure_prodMk_left`) and the
  threshold characterization of the lower median (`HigherDimLQGMetric.l6c_half_le_measure_iff_lowerMedian_le`). No
  continuity in `s` is used (this simplifies PLAN-F D-6's semicontinuity route);
* `exists_commonField_of_version` — the plan's statement;
* `continuous_faceDist`, `faceDist_smul` (the face distance is a continuous, positively homogeneous functional), and the
  two instances `exists_commonField_lowerMedianOne` (`Φ = eval (0, e₁)`, `N = IsLowerMedianOne d`) and
  `exists_commonField_faceMedianOne` (`Φ = faceDist d`, `N = IsFaceMedianOne d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

variable {d : ℕ}

/-- The lower median of a jointly measurable family of real random variables is measurable in the index. -/
theorem measurable_lowerMedian_of_measurable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : S → Ω → ℝ} (hY : Measurable (Function.uncurry Y)) :
    Measurable fun s => LQGMetric.lowerMedian P (Y s) := by
  refine measurable_of_Iic fun t => ?_
  have hset : (fun s => LQGMetric.lowerMedian P (Y s)) ⁻¹' Iic t =
      {s | (2 : ℝ≥0∞)⁻¹ ≤ P (Prod.mk s ⁻¹' {p : S × Ω | Function.uncurry Y p ≤ t})} := by
    ext s
    have hYs : AEMeasurable (Y s) P := (hY.comp measurable_prodMk_left).aemeasurable
    have h := l6c_half_le_measure_iff_lowerMedian_le (P := P) hYs (t := t)
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    exact h.symm
  rw [hset]
  exact measurableSet_le measurable_const
    (measurable_measure_prodMk_left (measurableSet_le hY measurable_const))

/-- The lower median only sees the law: a.s. equal random variables have the same lower median. -/
theorem lowerMedian_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    (h : Y =ᵐ[P] Z) : LQGMetric.lowerMedian P Y = LQGMetric.lowerMedian P Z := by
  unfold LQGMetric.lowerMedian
  congr 1
  ext m
  simp only [mem_ofPred_eq]
  have hs : {x | Y x ≤ m} =ᵐ[P] {x | Z x ≤ m} := by
    filter_upwards [h] with x hx
    simp only [eq_iff_iff]
    rw [hx]
  rw [measure_congr hs]

set_option linter.unusedVariables false in
/-- **PF-CF.** The median-normalized window version is a common-field family (`IsCommonFieldFamilyS`) for the
normalization `med Φ(E) = 1`, on `(0, γ₁)` with `ξ(γ₁) ≤ ξ₀`. The hypotheses `hc` and `hint` are not used. -/
theorem exists_commonField_of_version (hd : 2 ≤ d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : R2.Win.PosVersionStmtSmall d ξ₀ X)
    (hint : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d))
    (Φ : C(Rd d × Rd d, ℝ) → ℝ) (hΦc : Continuous Φ) (hΦ : ∀ c : ℝ, 0 < c → ∀ F, Φ (c • F) = c * Φ F)
    (hΦpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw d), 0 < Φ (X ξ g)) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧ ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (fun E => LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (E g).1) = 1) γ₁ D ∧
      ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ g, D γ g =
        (LQGMetric.lowerMedian (normLGFLaw d) (fun g' => Φ (X (xiOfGamma d γ) g')))⁻¹ • X (xiOfGamma d γ) g := by
  classical
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hs : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  -- the window `(0, γ₁)` on which `ξ(γ) < ξ₀`
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), xiOfGamma d γ < ξ₀ :=
    (tendsto_xiOfGamma_zero hd).eventually (gt_mem_nhds h0)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set γ₁ : ℝ := min u (Real.sqrt (2 * d)) with hγ₁
  have hγ₁pos : 0 < γ₁ := lt_min hu hs
  have hγ₁s : γ₁ ≤ Real.sqrt (2 * d) := min_le_right _ _
  have hIoo : ∀ γ ∈ Ioo (0 : ℝ) γ₁, γ ∈ Ioo (0 : ℝ) (Real.sqrt (2 * d)) :=
    fun γ hγ => ⟨hγ.1, hγ.2.trans_le hγ₁s⟩
  have hwin : ∀ γ ∈ Ioo (0 : ℝ) γ₁, xiOfGamma d γ ∈ R2.Win.winSet d ξ₀ := by
    intro γ hγ
    obtain ⟨hS, -⟩ := xiOfGamma_spec hd (hIoo γ hγ)
    exact ⟨hS.1, hsub ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩, hS.2⟩
  -- a measurable reparametrization with values in the window everywhere
  set γm : ℝ := γ₁ / 2 with hγm
  have hγm : γm ∈ Ioo (0 : ℝ) γ₁ := ⟨by positivity, by linarith⟩
  set ξt : ℝ → ℝ := (Ioo (0 : ℝ) γ₁).piecewise (xiOfGamma d) (fun _ => xiOfGamma d γm) with hξt
  have hξt_eq : ∀ γ ∈ Ioo (0 : ℝ) γ₁, ξt γ = xiOfGamma d γ := fun γ hγ => piecewise_eq_of_mem _ _ _ hγ
  have hξt_win : ∀ γ, ξt γ ∈ R2.Win.winSet d ξ₀ := by
    intro γ
    by_cases hγ : γ ∈ Ioo (0 : ℝ) γ₁
    · rw [hξt_eq γ hγ]; exact hwin γ hγ
    · rw [hξt, piecewise_eq_of_notMem _ _ _ hγ]; exact hwin γm hγm
  have hξt_meas : Measurable ξt :=
    ((xiOfGamma_continuousOn hd).mono fun γ hγ => ⟨(hIoo γ hγ).1.le, (hIoo γ hγ).2⟩).measurable_piecewise
      continuousOn_const measurableSet_Ioo
  -- the median normalizer
  set M : ℝ → ℝ := fun ξ => LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (X ξ g)) with hM
  have hYmeas : Measurable (Function.uncurry fun ξ g => Φ (X ξ g)) := hΦc.measurable.comp hX.1
  have hMmeas : Measurable M := measurable_lowerMedian_of_measurable (normLGFLaw d) hYmeas
  have hMpos : ∀ ξ ∈ R2.Win.winSet d ξ₀, 0 < M ξ := by
    intro ξ hξ
    exact l6c_lowerMedian_pos ((hYmeas.comp measurable_prodMk_left).aemeasurable)
      (hΦpos ξ ⟨hξ.1, hξ.2.1⟩)
  set c : ℝ → ℝ := fun γ => M (ξt γ) with hcdef
  have hcpos : ∀ γ, 0 < c γ := fun γ => hMpos _ (hξt_win γ)
  set D : ℝ → DistRd d → C(Rd d × Rd d, ℝ) := fun γ g => (c γ)⁻¹ • X (ξt γ) g with hD
  have hcD : ∀ γ g, c γ • D γ g = X (ξt γ) g := fun γ g => smul_inv_smul₀ (hcpos γ).ne' _
  have hDform : ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ g, D γ g = (M (xiOfGamma d γ))⁻¹ • X (xiOfGamma d γ) g := by
    intro γ hγ g
    simp only [hD, hcdef, hξt_eq γ hγ]
  refine ⟨γ₁, hγ₁pos, hγ₁s, D, ⟨?_, ?_, c, hcpos, ?_⟩, hDform⟩
  · -- joint measurability
    have h1 : Measurable fun p : ℝ × DistRd d => (c p.1)⁻¹ := ((hMmeas.comp hξt_meas).comp measurable_fst).inv
    have h2 : Measurable fun p : ℝ × DistRd d => X (ξt p.1) p.2 :=
      hX.1.comp ((hξt_meas.comp measurable_fst).prodMk measurable_snd)
    exact h1.smul h2
  · -- the version property
    intro γ hγ ξ hξ E hE hN Ω _ P _ h hh
    have hγs := hIoo γ hγ
    have hξeq : ξ = xiOfGamma d γ := (distExp_eq_gammaQ_iff hd hγs hξ.1).1 hξ.2
    have hEξ : IsStrongExpMetric d ξ (distExp d ξ) E := by rw [hξ.2]; exact hE
    have hwξ : ξ ∈ R2.Win.winSet d ξ₀ := hξeq ▸ hwin γ hγ
    have hver : ∀ᵐ g ∂(normLGFLaw d), X ξ g = (rho E g).1 := hX.2.1 ξ hwξ.1 hwξ.2.1 hwξ.2.2 E hEξ
    have hmed : M ξ = LQGMetric.lowerMedian (normLGFLaw d) (fun g' => Φ (rho E g').1) := by
      refine lowerMedian_congr_ae ?_
      filter_upwards [hver] with g hg
      rw [hg]
    have hcan : ∀ᵐ g ∂(normLGFLaw d), D γ g = (E g).1 := by
      filter_upwards [hver] with g hg
      rw [hDform γ hγ g, ← hξeq, rho_eq_smul_of_median (normLGFLaw d) Φ hΦ hN g, hmed, hg]
    exact ae_of_normLGFLaw hd (A := {g | D γ g = (E g).1}) hcan hh
  · -- continuity of `c γ • D γ = X (ξ(γ))`
    intro Ω _ P _ h hh
    have hcont : ∀ᵐ g ∂(normLGFLaw d), ∀ γ₀ ∈ Ioo (0 : ℝ) γ₁, ∀ R : ℝ, 0 < R →
        Tendsto (fun γ => supDistLU d R (c γ • D γ g) (c γ₀ • D γ₀ g)) (𝓝[Ioo (0 : ℝ) γ₁] γ₀) (𝓝 0) := by
      filter_upwards [hX.2.2] with g hg
      intro γ₀ hγ₀ R _
      have hξc : ContinuousOn (xiOfGamma d) (Ioo (0 : ℝ) γ₁) :=
        (xiOfGamma_continuousOn hd).mono fun γ hγ => ⟨(hIoo γ hγ).1.le, (hIoo γ hγ).2⟩
      have hcomp : ContinuousOn (fun γ => X (xiOfGamma d γ) g) (Ioo (0 : ℝ) γ₁) :=
        hg.comp hξc fun γ hγ => hwin γ hγ
      have ht := e4_tendsto_supDistLU (hcomp γ₀ hγ₀) R
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      rw [hcD, hcD, hξt_eq γ hγ, hξt_eq γ₀ hγ₀]
    exact ae_of_normLGFLaw hd hcont hh

/-! ### The face distance as a normalizing functional -/

private theorem zero_mem_cubeFace' (d : ℕ) : (0 : Rd d) ∈ cubeFace d 0 := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩ <;> simp

private theorem e₁_mem_cubeFace' (d : ℕ) : e₁ d ∈ cubeFace d 1 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : (i : ℕ) = 0 <;> simp [e₁, hi]
  · simp [e₁, hi]

/-- The face distance is positively homogeneous. -/
theorem faceDist_smul (d : ℕ) {c : ℝ} (hc : 0 < c) (F : C(Rd d × Rd d, ℝ)) :
    faceDist d (c • F) = c * faceDist d F := by
  unfold faceDist
  rw [Real.mul_iInf_of_nonneg hc.le]
  congr 1
  ext x
  rw [Real.mul_iInf_of_nonneg hc.le]
  rfl

/-- The face distance is continuous for the compact-open topology. -/
theorem continuous_faceDist (d : ℕ) : Continuous (faceDist d) := by
  set K : Set (Rd d × Rd d) := cubeFace d 0 ×ˢ cubeFace d 1 with hK
  have hKc : IsCompact K := (FaceMedian.isCompact_cubeFace (d := d) 0).prod (FaceMedian.isCompact_cubeFace (d := d) 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : Nonempty (cubeFace d 0) := ⟨⟨0, zero_mem_cubeFace' d⟩⟩
  have : Nonempty (cubeFace d 1) := ⟨⟨e₁ d, e₁_mem_cubeFace' d⟩⟩
  let ψ : C(K, ℝ) → ℝ := fun f =>
    ⨅ x : cubeFace d 0, ⨅ y : cubeFace d 1, f ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩
  have hbd : ∀ (f : C(K, ℝ)) (p : K), -‖f‖ ≤ f p := fun f p => by
    have := f.norm_coe_le_norm p
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (f p)]
  have hin : ∀ (f : C(K, ℝ)) (x : cubeFace d 0), BddBelow (Set.range fun y : cubeFace d 1 =>
      f ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩) := fun f x =>
    ⟨-‖f‖, by rintro _ ⟨y, rfl⟩; exact hbd f _⟩
  have hout : ∀ f : C(K, ℝ), BddBelow (Set.range fun x : cubeFace d 0 => ⨅ y : cubeFace d 1,
      f ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩) := fun f =>
    ⟨-‖f‖, by rintro _ ⟨x, rfl⟩; exact le_ciInf fun y => hbd f _⟩
  have hψ : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_le_add fun f g => ?_
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun x => le_ciInf fun y => ?_
    have h1 : ψ f ≤ f ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩ :=
      (ciInf_le (hout f) x).trans (ciInf_le (hin f x) y)
    have h2 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩
    rw [Real.dist_eq] at h2
    linarith [le_abs_self (f ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩ - g ⟨((x : Rd d), (y : Rd d)), ⟨x.2, y.2⟩⟩)]
  have heq : faceDist d = ψ ∘ fun F : C(Rd d × Rd d, ℝ) => F.restrict K := rfl
  rw [heq]
  exact hψ.continuous.comp (ContinuousMap.continuous_restrict K)


/-- **PF-CF, point-median instance** (`Φ = eval (0, e₁)`): the family is a common-field family for
`IsLowerMedianOne d`. -/
theorem exists_commonField_lowerMedianOne (hd : 2 ≤ d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : R2.Win.PosVersionStmtSmall d ξ₀ X)
    (hint : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d))
    (hpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw d), 0 < X ξ g (0, e₁ d)) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧ ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (IsLowerMedianOne d) γ₁ D ∧
      ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ g, D γ g =
        (LQGMetric.lowerMedian (normLGFLaw d) (fun g' => X (xiOfGamma d γ) g' (0, e₁ d)))⁻¹ •
          X (xiOfGamma d γ) g :=
  exists_commonField_of_version hd h0 hc hX hint (fun F => F (0, e₁ d))
    (continuous_eval_const _) (fun _ _ _ => rfl) hpos

/-- **PF-CF, face-median instance** (`Φ = faceDist d`): the family is a common-field family for
`IsFaceMedianOne d`. -/
theorem exists_commonField_faceMedianOne (hd : 2 ≤ d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : R2.Win.PosVersionStmtSmall d ξ₀ X)
    (hint : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d))
    (hpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw d), 0 < faceDist d (X ξ g)) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧ ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (IsFaceMedianOne d) γ₁ D ∧
      ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ g, D γ g =
        (LQGMetric.lowerMedian (normLGFLaw d) (fun g' => faceDist d (X (xiOfGamma d γ) g')))⁻¹ •
          X (xiOfGamma d γ) g :=
  exists_commonField_of_version hd h0 hc hX hint (faceDist d) (continuous_faceDist d)
    (fun _ hc F => faceDist_smul d hc F) hpos

end SmallParameterAllDim.F
