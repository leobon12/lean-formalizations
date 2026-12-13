import SmallParameterAllDim.F.Assembly.Thm11AS
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing

/-!
# PF-T12AS: F's Theorem 1.2 almost surely (PLAN-F, packet PF-T12AS)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 4, Theorem 1.2, (1.12), first sentence; §6 (with the spatial
supremum of PLAN-F's P-61′) and §8, (8.3)–(8.5).

`theorem12_as_of_inputs` has the statement of the frozen anchor `SmallParameterAllDim.theorem12_as`
(`SmallParameterAllDim/Frozen/F/Thm12AS.lean`) byte for byte after `:`, with the two inputs still open as hypotheses:
* `hlead : R2.Gen.LeadsInput 2` (R2, RB-LEAD2; consumed by DISP `F.exists_window_inputs`);
* `h61` — PF-61S's planned statement `prop61_pathwise_spatial` at `d = 2` (`F/Param/Prop61.lean`, not yet landed), in the
  form in which that module states it (RB-WIN's `Prop37ShapeSmall` / `PosVersionStmtSmall`), with its own named inputs
  (`FirstOrderSupLpInput 2`, `Prop51ExponentInput 2`, `PairSupMomentsInput 2`) already applied. No new predicate is
  introduced: the hypothesis is the plan's statement, written out. Discharge, once PF-61S lands:
  `fun h0 hc hP hX => F.prop61_pathwise_spatial le_rfl hFO hα hPS h0 hc hP hX`.
PG-L43's `RemainderLqStmt` is discharged by the landed `G.remainder_Lq` (as in PF-T11AS).

## Route (F §8, pathwise, with spatial suprema)
As PF-T11AS: DISP gives the window `(0, ξ₀)`, Prop 3.7 and the version `X`; PF-CF gives `D γ = m(γ)⁻¹ • X(ξ(γ))`,
`m(γ) = med X(ξ(γ))(0, e₁)`; PF-81 gives `|m − 1| ≤ C ξ^{1+1/16}`; PF-82 gives `ξ ≤ γ`, `|ξ/γ − 1/2| ≤ 3γ/2`.
Then for a compact `K ⊆ B̄_R` (`R ≥ 1`) and `x, y ∈ K`, with `Y = X_ξ(x, y)`, `ℓ = |x − y| ≤ 2R`, `H = L(x, y)`
(`|H| ≤ M` on `B̄_R × B̄_R`: `L` is a.s. continuous, F Lemma 2.1 = `segPairing_spec`), `e = Y − ℓ − ξH`
(`|e| ≤ c ξ^{1+β}` uniformly on `B̄_R`, PF-61S), `t = ξ/γ`:
`(m⁻¹ Y − ℓ)/γ − H/2 = (t/m)(e/ξ) + (t/m − 1/2) H + ℓ (1 − m)/(mγ)`, each term `O(γ^β)` uniformly in `x, y ∈ K`
(`as_bound_spatial`, reusing PF-T11Lp's `coeff_bound`). The eventual bound in `𝓝[>] 0` is turned into an explicit `γ₀`
by `mem_nhdsGT_iff_exists_Ioc_subset`. Everything is proved on `normLGFLaw 2` and transferred to every pinned LGF by
HDC `ae_of_normLGFLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.F

/-- **The pathwise bookkeeping of F (8.3)–(8.5) at a pair `(x, y)`.** For `0 < ξ ≤ γ ≤ 1`, `m ≥ 1/2`,
`|m − 1| ≤ A ξ ξ^{1/16}`, `|ξ/γ − 1/dd| ≤ 3γ/dd` (`dd ≥ 1`), `0 < β ≤ 1/16`, `0 ≤ ℓ ≤ Λ`, `|H| ≤ M` and
`|Y − ℓ − ξH| ≤ c ξ^{1+β}` (`c ≥ 0`):
`|(m⁻¹ Y − ℓ)/γ − H/dd| ≤ ((2A + 3) M + 2A + 2AΛ + 2c) γ^β`. -/
theorem as_bound_spatial {ξ γ m A c Y H ℓ Λ M dd β : ℝ} (hξ0 : 0 < ξ) (hξγ : ξ ≤ γ) (hγ1 : γ ≤ 1)
    (hm2 : 1 / 2 ≤ m) (hA : 0 ≤ A) (hm : |m - 1| ≤ A * ξ * ξ ^ (1 / 16 : ℝ)) (hdd : 1 ≤ dd)
    (ht : |ξ / γ - 1 / dd| ≤ 3 * γ / dd) (hβ0 : 0 < β) (hβ : β ≤ 1 / 16) (hc : 0 ≤ c) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ Λ) (hH : |H| ≤ M) (he : |Y - ℓ - ξ * H| ≤ c * ξ ^ (1 + β)) :
    |(m⁻¹ * Y - ℓ) / γ - H / dd| ≤ ((2 * A + 3) * M + 2 * A + 2 * A * Λ + 2 * c) * γ ^ β := by
  have hγ0 : 0 < γ := hξ0.trans_le hξγ
  have hm0 : 0 < m := by linarith
  have hdd0 : 0 < dd := by linarith
  have hmi0 : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi2 : m⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  have hM0 : 0 ≤ M := (abs_nonneg H).trans hH
  have hΛ0 : 0 ≤ Λ := hℓ0.trans hℓ
  set t := ξ / γ with htdef
  have ht0 : 0 < t := div_pos hξ0 hγ0
  have ht1 : t ≤ 1 := (div_le_one hγ0).2 hξγ
  have hcbM := coeff_bound (z := 0) (K := M) hξ0 hξγ hγ1 hm2 hA hm hdd ht (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num) le_rfl hM0
  have hcb0 := coeff_bound (z := 0) (K := 0) hξ0 hξγ hγ1 hm2 hA hm hdd ht (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num) le_rfl le_rfl
  rw [← htdef] at hcbM hcb0
  simp only [zero_mul, mul_zero, zero_add, add_zero] at hcbM hcb0
  have hγ16 : γ ^ (1 / 16 : ℝ) ≤ γ ^ β := rpow_le_rpow_of_le_one hγ0 hγ1 hβ
  have hγβ0 : 0 ≤ γ ^ β := Real.rpow_nonneg hγ0.le β
  have hγ160 : 0 ≤ γ ^ (1 / 16 : ℝ) := Real.rpow_nonneg hγ0.le _
  -- the error term
  set e := Y - ℓ - ξ * H with hedef
  have heξ : |e / ξ| ≤ c * γ ^ β := by
    rw [abs_div, abs_of_pos hξ0, div_le_iff₀ hξ0]
    have h1 : c * ξ ^ (1 + β) = c * ξ ^ β * ξ := by
      rw [Real.rpow_add hξ0, Real.rpow_one]; ring
    have h2 : ξ ^ β ≤ γ ^ β := Real.rpow_le_rpow hξ0.le hξγ hβ0.le
    calc |e| ≤ c * ξ ^ (1 + β) := he
      _ = c * ξ ^ β * ξ := h1
      _ ≤ c * γ ^ β * ξ := by gcongr
  have hT1 : |t * m⁻¹ * (e / ξ)| ≤ 2 * c * γ ^ β := by
    rw [abs_mul, abs_of_pos (mul_pos ht0 hmi0)]
    have htm : t * m⁻¹ ≤ 2 := by nlinarith
    have h0 : 0 ≤ |e / ξ| := abs_nonneg _
    calc t * m⁻¹ * |e / ξ| ≤ 2 * (c * γ ^ β) := mul_le_mul htm heξ h0 (by norm_num)
      _ = 2 * c * γ ^ β := by ring
  have hT2 : |(t * m⁻¹ - 1 / dd) * H| ≤ ((2 * A + 3) * M + 2 * A) * γ ^ β := by
    rw [abs_mul]
    have h3 : 0 ≤ |(1 - m) * m⁻¹ / γ| := abs_nonneg _
    have h4 : |t * m⁻¹ - 1 / dd| * |H| ≤ |t * m⁻¹ - 1 / dd| * M :=
      mul_le_mul_of_nonneg_left hH (abs_nonneg _)
    have hpos : 0 ≤ (2 * A + 3) * M + 2 * A := by positivity
    have h5 := mul_le_mul_of_nonneg_left hγ16 hpos
    linarith
  have hT3 : |ℓ * ((1 - m) * m⁻¹ / γ)| ≤ 2 * A * Λ * γ ^ β := by
    rw [abs_mul, abs_of_nonneg hℓ0]
    have hq : |(1 - m) * m⁻¹ / γ| ≤ 2 * A * γ ^ β := by
      have h6 := mul_le_mul_of_nonneg_left hγ16 (by positivity : (0 : ℝ) ≤ 2 * A)
      linarith
    have hq0 : 0 ≤ |(1 - m) * m⁻¹ / γ| := abs_nonneg _
    calc ℓ * |(1 - m) * m⁻¹ / γ| ≤ Λ * (2 * A * γ ^ β) := mul_le_mul hℓ hq hq0 hΛ0
      _ = 2 * A * Λ * γ ^ β := by ring
  have hid : (m⁻¹ * Y - ℓ) / γ - H / dd =
      t * m⁻¹ * (e / ξ) + ((t * m⁻¹ - 1 / dd) * H + ℓ * ((1 - m) * m⁻¹ / γ)) := by
    rw [htdef, hedef]
    field_simp
    ring
  rw [hid]
  calc |t * m⁻¹ * (e / ξ) + ((t * m⁻¹ - 1 / dd) * H + ℓ * ((1 - m) * m⁻¹ / γ))|
      ≤ |t * m⁻¹ * (e / ξ)| + (|(t * m⁻¹ - 1 / dd) * H| + |ℓ * ((1 - m) * m⁻¹ / γ)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ 2 * c * γ ^ β + (((2 * A + 3) * M + 2 * A) * γ ^ β + 2 * A * Λ * γ ^ β) :=
        add_le_add hT1 (add_le_add hT2 hT3)
    _ = ((2 * A + 3) * M + 2 * A + 2 * A * Λ + 2 * c) * γ ^ β := by ring

end SmallParameterAllDim.F

namespace SmallParameterAllDim

open HigherDimLQGContinuity

/-- **F Theorem 1.2, almost surely, given the open inputs** (PF-T12AS). The statement after `:` is that of the frozen
anchor `SmallParameterAllDim.theorem12_as` (`SmallParameterAllDim/Frozen/F/Thm12AS.lean`), byte for byte; the extra
inputs are R2's `LeadsInput 2` (through DISP) and PF-61S's planned `prop61_pathwise_spatial` at `d = 2`
(`F/Param/Prop61.lean`, written out; its own inputs already applied). -/
theorem theorem12_as_of_inputs (hlead : R2.Gen.LeadsInput 2)
    (h61 : ∀ {ξ₀ : ℝ}, 0 < ξ₀ → ξ₀ < xiCrit 2 → R2.Win.Prop37ShapeSmall 2 ξ₀ →
      ∀ {X : ℝ → DistRd 2 → C(Rd 2 × Rd 2, ℝ)}, R2.Win.PosVersionStmtSmall 2 ξ₀ X →
      ∀ᵐ g ∂(normLGFLaw 2), ∀ R : ℝ, 1 ≤ R → ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧
        ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ x ∈ closedBall (0 : Rd 2) R, ∀ y ∈ closedBall (0 : Rd 2) R,
          |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ C * ξ ^ (1 + β)) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 2 ∧
    ∃ D : ℝ → DistRd 2 → C(Rd 2 × Rd 2, ℝ),
      IsCommonFieldFamilyS 2 (IsLowerMedianOne 2) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd 2), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, ∀ K : Set (Rd 2), IsCompact K → ∀ β : ℝ, 0 < β → β < 1 / 512 →
          ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ x ∈ K, ∀ y ∈ K,
            |(D γ (h ω) (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2| ≤ C * γ ^ β := by
  have hd : 2 ≤ (2 : ℕ) := le_rfl
  have hs2 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs : (0 : ℝ) < Real.sqrt (2 * ((2 : ℕ) : ℝ)) := by rw [hs2]; norm_num
  have hGood := G.euclid_good_event hd
  have hMom := G.maxDev_moment_uniform hd
  have hRem : F.RemainderLqStmt 2 := G.remainder_Lq hd hGood hMom
  -- DISP
  obtain ⟨ξ₀, h0, hc, hP, ⟨X, hX⟩, hint⟩ := F.exists_window_inputs hd hlead
  have hne : (0 : Rd 2) ≠ e₁ 2 := by
    intro h
    have := HigherDimLFPP.norm_e₁ (d := 2) (by omega)
    rw [← h, norm_zero] at this
    exact zero_ne_one this
  have hsq : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, Real.sqrt (2 * ((2 : ℕ) : ℝ)) < distExp 2 ξ := by
    intro ξ hξ
    have hsub : ξ ∈ subcritSet 2 := by rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξ.2.trans hc⟩
    exact hsub.2
  -- the version agrees with `ρ_E` for a strong `E` at each window parameter
  have hver : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∃ E : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) E ∧
      ∀ᵐ g ∂(normLGFLaw 2), X ξ g = (rho E g).1 := by
    intro ξ hξ
    obtain ⟨E, hE⟩ := R2.Inputs.strongAt_window hd hc ξ ⟨hξ.1, hξ.2.le⟩
    exact ⟨E, hE, hX.2.1 ξ hξ.1 hξ.2 (hsq ξ hξ) E hE⟩
  have hpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw 2), 0 < X ξ g (0, e₁ 2) := by
    intro ξ hξ
    obtain ⟨E, -, hEq⟩ := hver ξ hξ
    filter_upwards [hEq] with g hg
    rw [hg]
    exact (rho E g).apply_pos hne
  -- PF-CF
  obtain ⟨γ₁, hγ₁, hγ₁s, D, hCF, hDf⟩ := F.exists_commonField_lowerMedianOne hd h0 hc hX hint hpos
  refine ⟨γ₁, hγ₁, hs2 ▸ hγ₁s, D, hCF, ?_⟩
  intro Ω _ P _ h hh
  -- PF-81 at `r = 1/16`
  obtain ⟨ξ₄, CM, hξ₄, hM⟩ := F.median_expansion hd hGood hMom hRem (1 / 16) (by norm_num) (by norm_num)
  set A : ℝ := |CM| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  set xi : ℝ → ℝ := fun γ => xiOfGamma 2 γ with hxidef
  set m : ℝ → ℝ := fun γ => LQGMetric.lowerMedian (normLGFLaw 2) (fun g' => X (xi γ) g' (0, e₁ 2)) with hmdef
  -- the deterministic eventual facts
  have hξsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), xi γ < min ξ₀ ξ₄ :=
    (tendsto_xiOfGamma_zero hd).eventually (gt_mem_nhds (lt_min h0 hξ₄))
  set γ₂ : ℝ := min γ₁ (min (1 / 2) (min (1 / (2 * (A + 1))) (Real.sqrt (2 * ((2 : ℕ) : ℝ))))) with hγ₂def
  have hγ₂ : 0 < γ₂ := lt_min hγ₁ (lt_min (by norm_num) (lt_min (by positivity) hs))
  have hdet : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ γ < γ₁ ∧ γ ≤ 1 / 2 ∧ γ ≤ 1 / (2 * (A + 1)) ∧
      IsParam 2 γ (xi γ) ∧ |m γ - 1| ≤ A * xi γ * xi γ ^ (1 / 16 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hγ₂, hξsmall] with γ hγ hξs
    have hγa : γ < γ₁ := hγ.2.trans_le (min_le_left _ _)
    have hγb : γ ≤ 1 / 2 := (hγ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hγc : γ ≤ 1 / (2 * (A + 1)) :=
      (hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hγd : γ < Real.sqrt (2 * ((2 : ℕ) : ℝ)) :=
      hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hsub, hQ⟩ := xiOfGamma_spec hd ⟨hγ.1, hγd⟩
    have hξ0 : 0 < xi γ := hsub.1
    have hPar : IsParam 2 γ (xi γ) := ⟨hξ0, hQ⟩
    have hξ0' : xi γ < ξ₀ := hξs.trans_le (min_le_left _ _)
    have hξ4 : xi γ ≤ ξ₄ := (hξs.trans_le (min_le_right _ _)).le
    obtain ⟨E, hE, hEq⟩ := hver (xi γ) ⟨hξ0, hξ0'⟩
    have hmed : m γ = LQGMetric.lowerMedian (normLGFLaw 2) (fun g => (rho E g).1 (0, e₁ 2)) := by
      refine F.lowerMedian_congr_ae ?_
      filter_upwards [hEq] with g hg
      rw [hg]
    have hmb := hM (xi γ) ⟨hξ0, hξ4⟩ E hE
    rw [← hmed] at hmb
    refine ⟨hγ.1, hγa, hγb, hγc, hPar, ?_⟩
    calc |m γ - 1| ≤ CM * xi γ ^ (1 + 1 / 16 : ℝ) := hmb
      _ ≤ A * xi γ ^ (1 + 1 / 16 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hξ0.le _)
      _ = A * xi γ * xi γ ^ (1 / 16 : ℝ) := by rw [Real.rpow_add hξ0, Real.rpow_one]; ring
  -- PF-61S and Lemma 2.1 (continuity of `L`), on `normLGFLaw 2`
  have hspec := normLGFLaw_spec_holds 2 hd
  have : IsProbabilityMeasure (normLGFLaw 2) := hspec.1
  have hae := h61 h0 hc hP hX
  have hcont := (F.segPairing_spec 2 hd (normLGFLaw 2) id hspec.2.1).1
  have key : ∀ᵐ g ∂(normLGFLaw 2), ∀ K : Set (Rd 2), IsCompact K → ∀ β : ℝ, 0 < β → β < 1 / 512 →
      ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ x ∈ K, ∀ y ∈ K,
        |(D γ g (x, y) - dist x y) / γ - segLenPairing g x y / 2| ≤ C * γ ^ β := by
    filter_upwards [hae, hcont] with g hg hgc K hK β hβ hβ512
    -- a radius `R ≥ 1` with `K ⊆ B̄_R`
    obtain ⟨R0, hR0⟩ := (isBounded_iff_subset_closedBall (0 : Rd 2)).1 hK.isBounded
    set R : ℝ := max R0 1 with hRdef
    have hR1 : 1 ≤ R := le_max_right _ _
    have hKR : K ⊆ closedBall (0 : Rd 2) R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
    -- PF-61S on `B̄_R`
    obtain ⟨c, ξ₁, hξ₁, hle⟩ := hg R hR1 β hβ hβ512
    set c' : ℝ := max c 0 with hc'def
    have hc'0 : 0 ≤ c' := le_max_right _ _
    -- `|L| ≤ M` on `B̄_R × B̄_R`
    have hLc : Continuous fun p : Rd 2 × Rd 2 => segLenPairing g p.1 p.2 := hgc.1
    obtain ⟨M, hMb⟩ := ((isCompact_closedBall (0 : Rd 2) R).prod (isCompact_closedBall (0 : Rd 2) R)).exists_bound_of_continuousOn
      hLc.continuousOn
    have hξ1ev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), xi γ < ξ₁ :=
      (tendsto_xiOfGamma_zero hd).eventually (gt_mem_nhds hξ₁)
    set Cf : ℝ := (2 * A + 3) * M + 2 * A + 2 * A * (2 * R) + 2 * c' with hCfdef
    have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K,
        |(D γ g (x, y) - dist x y) / γ - segLenPairing g x y / 2| ≤ Cf * γ ^ β := by
      filter_upwards [hdet, hξ1ev] with γ hγ hξγ1 x hx y hy
      obtain ⟨hγ0, hγa, hγb, hγc, hPar, hmA⟩ := hγ
      have hξ0 : 0 < xi γ := hPar.1
      have hξγ : xi γ ≤ γ := F.xi_le_gamma_of_isParam hd hγ0 hγb hPar
      have hγ1 : γ ≤ 1 := by linarith
      -- `m ≥ 1/2`
      have hhalf : |m γ - 1| ≤ 1 / 2 := by
        have hξr1 : xi γ ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hξ0.le (by linarith) (by norm_num)
        have hξr0 : 0 ≤ xi γ ^ (1 / 16 : ℝ) := Real.rpow_nonneg hξ0.le _
        have h1 : A * xi γ * xi γ ^ (1 / 16 : ℝ) ≤ A * γ := by
          have : xi γ * xi γ ^ (1 / 16 : ℝ) ≤ γ := by nlinarith
          nlinarith
        have h2 : A * γ ≤ 1 / 2 := by
          have hc' := hγc
          rw [le_div_iff₀ (by positivity)] at hc'
          nlinarith
        linarith
      have hm2 : 1 / 2 ≤ m γ := by linarith [(abs_le.1 hhalf).1]
      have hxR := hKR hx
      have hyR := hKR hy
      -- the family at `(x, y)`
      have hDv : D γ g (x, y) = (m γ)⁻¹ * X (xi γ) g (x, y) := by
        rw [hDf γ ⟨hγ0, hγa⟩ g]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, hmdef, hxidef]
      have he : |X (xi γ) g (x, y) - dist x y - xi γ * segLenPairing g x y| ≤ c' * xi γ ^ (1 + β) := by
        rw [dist_eq_norm]
        exact (hle (xi γ) ⟨hξ0, hξγ1⟩ x hxR y hyR).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _))
      have hℓ : dist x y ≤ 2 * R := by
        have h1 : dist x 0 ≤ R := mem_closedBall.1 hxR
        have h2 : dist y 0 ≤ R := mem_closedBall.1 hyR
        calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right _ _ _
          _ ≤ 2 * R := by linarith
      have hH : |segLenPairing g x y| ≤ M := by
        have := hMb (x, y) ⟨hxR, hyR⟩
        rwa [Real.norm_eq_abs] at this
      have ht : |xi γ / γ - 1 / (2 : ℝ)| ≤ 3 * γ / 2 := by
        have := F.xi_div_gamma_rate_explicit hd hγ0 hγb hPar
        simpa using this
      rw [hDv]
      exact F.as_bound_spatial hξ0 hξγ hγ1 hm2 hA0 hmA (by norm_num : (1 : ℝ) ≤ 2) ht hβ (by linarith) hc'0
        dist_nonneg hℓ hH he
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    exact ⟨Cf, u, hu, fun γ hγ => hsub hγ⟩
  exact ae_of_normLGFLaw hd (A := {g | _}) key hh

end SmallParameterAllDim
