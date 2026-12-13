import SmallParameterAllDim.F.Median.Expansion
import SmallParameterAllDim.F.ParamRate
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.SegPairing

/-!
# PF-T11Lp: the `Lp` half of F's Theorem 1.1 (PLAN-F, packet PF-T11Lp)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 3, Theorem 1.1, (1.8) in `Lp` and (1.10); §8, (8.3)–(8.5).

`theorem11_lp_of_remainderLq` has the statement of the frozen anchor `SmallParameterAllDim.theorem11_lp`
(`SmallParameterAllDim/Frozen/F/Thm11Lp.lean`) byte for byte after `:`, with the ONE open input, PG-L43's planned
`remainder_Lq` (`F.RemainderLqStmt d`, the named hypothesis of `F/Lp/Prop31.lean` and `F/Median/Expansion.lean`), as the
hypothesis `hRem : ∀ d : ℕ, 2 ≤ d → F.RemainderLqStmt d`. PG-L42's two inputs are discharged here by the landed
`G.euclid_good_event` and `G.maxDev_moment_uniform` (`G/Remainder/GoodEvent.lean`). Once PG-L43 lands the provider is
`theorem11_lp_of_remainderLq (fun d hd => G.remainder_Lq hd)` (up to delta-unfolding of `RemainderLqStmt`).

## Route (F §8)
Fix `γ`, `ξ` with `IsParam d γ ξ` (so `distExp d ξ = d/γ + γ/2`, and `ξ ≤ γ` for `γ ≤ 1/2`, PF-82), a strong `E` at
`(ξ, Q_d(ξ))` with `med E(0, e₁) = 1`. With `ρ = rho E` and `m = med ρ(0, e₁)`, PF-NORM gives `E = m⁻¹ ρ` everywhere
(`rho_eq_smul_of_median`). Writing `Z = (ρ(0,e₁) − 1)/ξ − H`, `H = segPairing · 0 e₁`, `t = ξ/γ`:
`X_γ − H/d = (t/m) Z + (t/m − 1/d) H + (1 − m)/(mγ)`.
* `‖Z‖_p ≤ C ξ^{1/8}` (PF-31 `prop31_unit`);
* `|m − 1| ≤ C ξ^{1+r}` for any `r < 1/8` (PF-81 `median_expansion`), hence `m ≥ 1/2` for small `ξ`;
* `|t − 1/d| ≤ 3γ/d` (PF-82 `xi_div_gamma_rate_explicit`), `0 < t ≤ 1`;
* `H` is a centred Gaussian, so `H ∈ Lp` for every finite `p` (PF-LAW `FLaw.hasGaussianLaw_segPairing`).
Hence `‖X_γ − H/d‖_p ≤ C γ^r` for every `r < 1/8` (`rate_core`), transferred to every pinned LGF by PF-NORM's
`eLpNorm_comp_of_isNormalizedLGF` (`rate_all`). The anchor's rate clause (`r < 1/24`) is a special case; the
`ε`-clause follows from the rate clause at `r = 1/48`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.F

open HigherDimLQGContinuity

variable {d : ℕ}

/-- **The real-number bookkeeping of F (8.3)–(8.5).** For `0 < ξ ≤ γ ≤ 1`, `m ≥ 1/2`, `|m − 1| ≤ A ξ ξ^r`,
`|ξ/γ − 1/d| ≤ 3γ/d` (`d ≥ 1`) and `0 < r ≤ 1/8`:
`|t/m| z ξ^{1/8} + |t/m − 1/d| K + |(1 − m)/(mγ)| ≤ (2 z + (2A + 3) K + 2A) γ^r` with `t = ξ/γ`. -/
theorem coeff_bound {ξ γ m A r z K dd : ℝ} (hξ0 : 0 < ξ) (hξγ : ξ ≤ γ) (hγ1 : γ ≤ 1) (hm2 : 1 / 2 ≤ m)
    (hA : 0 ≤ A) (hm : |m - 1| ≤ A * ξ * ξ ^ r) (hdd : 1 ≤ dd) (ht : |ξ / γ - 1 / dd| ≤ 3 * γ / dd)
    (hr0 : 0 < r) (hr : r ≤ 1 / 8) (hz : 0 ≤ z) (hK : 0 ≤ K) :
    |ξ / γ * m⁻¹| * (z * ξ ^ (1 / 8 : ℝ)) + |ξ / γ * m⁻¹ - 1 / dd| * K + |(1 - m) * m⁻¹ / γ| ≤
      (2 * z + (2 * A + 3) * K + 2 * A) * γ ^ r := by
  have hγ0 : 0 < γ := hξ0.trans_le hξγ
  have hm0 : 0 < m := by linarith
  have hξ1 : ξ ≤ 1 := hξγ.trans hγ1
  set t := ξ / γ with htdef
  have ht0 : 0 < t := div_pos hξ0 hγ0
  have ht1 : t ≤ 1 := (div_le_one hγ0).2 hξγ
  have hmi0 : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi2 : m⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  have hξr : ξ ^ r ≤ γ ^ r := Real.rpow_le_rpow hξ0.le hξγ hr0.le
  have hξr1 : ξ ^ r ≤ 1 := Real.rpow_le_one hξ0.le hξ1 hr0.le
  have hγr0 : 0 ≤ γ ^ r := Real.rpow_nonneg hγ0.le r
  have hξr0 : 0 ≤ ξ ^ r := Real.rpow_nonneg hξ0.le r
  -- `ξ^{1/8} ≤ γ^{1/8} ≤ γ^r`
  have h18 : ξ ^ (1 / 8 : ℝ) ≤ γ ^ r :=
    (Real.rpow_le_rpow hξ0.le hξγ (by norm_num)).trans (rpow_le_rpow_of_le_one hγ0 hγ1 hr)
  -- `γ ≤ γ^r`
  have hγγr : γ ≤ γ ^ r := by
    conv_lhs => rw [← Real.rpow_one γ]
    exact rpow_le_rpow_of_le_one hγ0 hγ1 (by linarith)
  -- `|m − 1| ≤ A ξ ξ^r ≤ A γ^r` and `≤ A t γ γ^r`
  have hmA : |m - 1| ≤ A * γ ^ r := by
    refine hm.trans ?_
    have : ξ * ξ ^ r ≤ γ ^ r := by nlinarith
    calc A * ξ * ξ ^ r = A * (ξ * ξ ^ r) := by ring
      _ ≤ A * γ ^ r := mul_le_mul_of_nonneg_left this hA
  -- first term
  have h1 : |t * m⁻¹| * (z * ξ ^ (1 / 8 : ℝ)) ≤ 2 * z * γ ^ r := by
    rw [abs_of_pos (mul_pos ht0 hmi0)]
    have htm : t * m⁻¹ ≤ 2 := by nlinarith
    have hz18 : z * ξ ^ (1 / 8 : ℝ) ≤ z * γ ^ r := mul_le_mul_of_nonneg_left h18 hz
    have : 0 ≤ z * ξ ^ (1 / 8 : ℝ) := mul_nonneg hz (Real.rpow_nonneg hξ0.le _)
    nlinarith
  -- second term
  have habs1 : |1 - m| = |m - 1| := abs_sub_comm _ _
  have h2 : |t * m⁻¹ - 1 / dd| ≤ (2 * A + 3) * γ ^ r := by
    have hdd0 : 0 < dd := by linarith
    have e : t * m⁻¹ - 1 / dd = t * ((1 - m) * m⁻¹) + (t - 1 / dd) := by
      field_simp; ring
    rw [e]
    have hA1 : |t * ((1 - m) * m⁻¹)| ≤ 2 * A * γ ^ r := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos hmi0, habs1]
      have : |m - 1| * m⁻¹ ≤ A * γ ^ r * 2 :=
        mul_le_mul hmA hmi2 hmi0.le (by positivity)
      have h0 : 0 ≤ |m - 1| * m⁻¹ := by positivity
      nlinarith
    have hA2 : |t - 1 / dd| ≤ 3 * γ ^ r := by
      refine ht.trans ?_
      rw [div_le_iff₀ hdd0]
      nlinarith
    calc |t * ((1 - m) * m⁻¹) + (t - 1 / dd)| ≤ |t * ((1 - m) * m⁻¹)| + |t - 1 / dd| := abs_add_le _ _
      _ ≤ 2 * A * γ ^ r + 3 * γ ^ r := add_le_add hA1 hA2
      _ = (2 * A + 3) * γ ^ r := by ring
  -- third term
  have h3 : |(1 - m) * m⁻¹ / γ| ≤ 2 * A * γ ^ r := by
    rw [abs_div, abs_mul, abs_of_pos hmi0, abs_of_pos hγ0, habs1, div_le_iff₀ hγ0]
    have hb : |m - 1| * m⁻¹ ≤ A * ξ * ξ ^ r * 2 := mul_le_mul hm hmi2 hmi0.le (by positivity)
    have : A * ξ * ξ ^ r ≤ A * γ * γ ^ r := by
      have : ξ * ξ ^ r ≤ γ * γ ^ r := mul_le_mul hξγ hξr hξr0 hγ0.le
      nlinarith
    nlinarith
  have hK2 := mul_le_mul_of_nonneg_right h2 hK
  nlinarith

/-- **PF-T11Lp core, under `normLGFLaw d`.** Given PG-L43's planned `remainder_Lq`: for every finite `p ≥ 1` and every
`0 < r < 1/8` there are `C`, `γ₀ > 0` such that for `0 < γ ≤ γ₀`, `IsParam d γ ξ` and every strong `E` at
`(ξ, d/γ + γ/2)` with `med E(0, e₁) = 1`, `X_γ − H/d ∈ Lp` with `‖X_γ − H/d‖_p ≤ C γ^r`. -/
theorem rate_core (hd : 2 ≤ d) (hRem : RemainderLqStmt d) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 8) : ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, SmallParameterAllDim.IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E →
      SmallParameterAllDim.IsLowerMedianOne d E →
      MemLp (fun g => ((E g).1 (0, e₁ d) - 1) / γ - segPairing g 0 (e₁ d) / d) p (normLGFLaw d) ∧
      eLpNorm (fun g => ((E g).1 (0, e₁ d) - 1) / γ - segPairing g 0 (e₁ d) / d) p (normLGFLaw d) ≤
        ENNReal.ofReal (C * γ ^ r) := by
  have hGood : EuclidGoodEventStmt d := G.euclid_good_event hd
  have hMom : MaxDevMomentUniformStmt d := G.maxDev_moment_uniform hd
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  obtain ⟨ξ₃, CZ, hξ₃, hZ⟩ := prop31_unit hd hGood hMom hRem p.toReal hq1
  obtain ⟨ξ₄, CM, hξ₄, hM⟩ := median_expansion hd hGood hMom hRem r hr0 hr
  have hHL : MemLp (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d) :=
    (FLaw.hasGaussianLaw_segPairing hd hid).1.memLp hp
  have hHm : Measurable fun g : DistRd d => segPairing g 0 (e₁ d) := FaceMedian.measurable_segPairing _ _
  set K : ℝ := (eLpNorm (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d)).toReal with hKdef
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hHeq : eLpNorm (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d) = ENNReal.ofReal K :=
    (ENNReal.ofReal_toReal hHL.2.ne).symm
  set A : ℝ := |CM| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  refine ⟨2 * max CZ 0 + (2 * A + 3) * K + 2 * A, min (min ξ₃ ξ₄) (min (1 / 2) (1 / (2 * (A + 1)))),
    lt_min (lt_min hξ₃ hξ₄) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro γ hγ ξ hPar E hE hN
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hγa : γ ≤ ξ₃ := hγ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb : γ ≤ ξ₄ := hγ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγh : γ ≤ 1 / 2 := hγ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc : γ ≤ 1 / (2 * (A + 1)) := hγ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hξ0 : 0 < ξ := hPar.1
  have hξγ : ξ ≤ γ := xi_le_gamma_of_isParam hd hγ0 hγh hPar
  have hγ1' : γ ≤ 1 := by linarith
  have hξ1 : ξ ≤ 1 := by linarith
  have hE' : IsStrongExpMetric d ξ (distExp d ξ) E := by rw [hPar.2]; exact hE
  have hEm : Measurable E := hE.measurable
  -- the median of `ρ(0, e₁)`
  set m : ℝ := LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho E g).1 (0, e₁ d)) with hmdef
  have hmb : |m - 1| ≤ CM * ξ ^ (1 + r) := hM ξ ⟨hξ0, hξγ.trans hγb⟩ E hE'
  have hmA : |m - 1| ≤ A * ξ * ξ ^ r := by
    calc |m - 1| ≤ CM * ξ ^ (1 + r) := hmb
      _ ≤ A * ξ ^ (1 + r) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hξ0.le _)
      _ = A * ξ * ξ ^ r := by rw [Real.rpow_add hξ0, Real.rpow_one]; ring
  have hhalf : |m - 1| ≤ 1 / 2 := by
    have hξr1 : ξ ^ r ≤ 1 := Real.rpow_le_one hξ0.le hξ1 hr0.le
    have hξr0 : 0 ≤ ξ ^ r := Real.rpow_nonneg hξ0.le r
    have h1 : A * ξ * ξ ^ r ≤ A * γ := by
      have : ξ * ξ ^ r ≤ γ := by nlinarith
      nlinarith
    have h2 : A * γ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hγc
      nlinarith
    linarith
  have hm2 : 1 / 2 ≤ m := by linarith [(abs_le.1 hhalf).1]
  have hm0 : 0 < m := by linarith
  -- `E = m⁻¹ ρ` (PF-NORM)
  have hEv : ∀ g, (E g).1 (0, e₁ d) = m⁻¹ * (rho E g).1 (0, e₁ d) := by
    intro g
    have h := rho_eq_smul_of_median (normLGFLaw d) (fun F : C(Rd d × Rd d, ℝ) => F (0, e₁ d))
      (fun c _ F => by simp only [ContinuousMap.smul_apply, smul_eq_mul]) hN g
    have h' := congrArg (fun F : C(Rd d × Rd d, ℝ) => F (0, e₁ d)) h
    simpa only [ContinuousMap.smul_apply, smul_eq_mul] using h'
  -- PF-31 at `ξ`
  obtain ⟨hZm, hZb⟩ := hZ ξ ⟨hξ0, hξγ.trans hγa⟩ E hE'
  rw [hpq] at hZm hZb
  set Z : DistRd d → ℝ := fun g => ((rho E g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d) with hZdef
  set H : DistRd d → ℝ := fun g => segPairing g 0 (e₁ d) with hHdef
  set a : ℝ := ξ / γ * m⁻¹ with hadef
  set b : ℝ := ξ / γ * m⁻¹ - 1 / (d : ℝ) with hbdef
  set c : ℝ := (1 - m) * m⁻¹ / γ with hcdef
  have hfun : (fun g => ((E g).1 (0, e₁ d) - 1) / γ - segPairing g 0 (e₁ d) / d) =
      (fun g => a * Z g + b * H g) + fun _ => c := by
    funext g
    simp only [Pi.add_apply, hEv, hZdef, hHdef, hadef, hbdef, hcdef]
    have hγ0' : γ ≠ 0 := hγ0.ne'
    have hξ0' : ξ ≠ 0 := hξ0.ne'
    have hm0' : m ≠ 0 := hm0.ne'
    field_simp
    ring
  have hZs : AEStronglyMeasurable Z (normLGFLaw d) := hZm.1
  have hHs : AEStronglyMeasurable H (normLGFLaw d) := hHm.aestronglyMeasurable
  have haZ : AEStronglyMeasurable (fun g => a * Z g) (normLGFLaw d) := hZs.const_mul a
  have hbH : AEStronglyMeasurable (fun g => b * H g) (normLGFLaw d) := hHs.const_mul b
  have hcs : AEStronglyMeasurable (fun _ : DistRd d => c) (normLGFLaw d) := aestronglyMeasurable_const
  rw [hfun]
  refine ⟨((hZm.const_mul a).add (hHL.const_mul b)).add (memLp_const c), ?_⟩
  have eA : eLpNorm (fun g => a * Z g) p (normLGFLaw d) = ENNReal.ofReal |a| * eLpNorm Z p (normLGFLaw d) := by
    rw [← Real.enorm_eq_ofReal_abs, ← eLpNorm_const_smul]; rfl
  have eB : eLpNorm (fun g => b * H g) p (normLGFLaw d) = ENNReal.ofReal |b| * ENNReal.ofReal K := by
    rw [← Real.enorm_eq_ofReal_abs, ← hHeq, ← eLpNorm_const_smul]; rfl
  have eC : eLpNorm (fun _ : DistRd d => c) p (normLGFLaw d) ≤ ENNReal.ofReal |c| := by
    refine (eLpNorm_le_of_ae_bound (C := |c|) (Eventually.of_forall fun _ => le_of_eq (Real.norm_eq_abs c))).trans ?_
    simp
  have hZb' : eLpNorm Z p (normLGFLaw d) ≤ ENNReal.ofReal (max CZ 0 * ξ ^ (1 / 8 : ℝ)) :=
    hZb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)))
  have hreal := coeff_bound hξ0 hξγ hγ1' hm2 hA0 hmA (by linarith : (1 : ℝ) ≤ d)
    (xi_div_gamma_rate_explicit hd hγ0 hγh hPar) hr0 hr.le (le_max_right CZ 0) hK0
  calc eLpNorm ((fun g => a * Z g + b * H g) + fun _ => c) p (normLGFLaw d)
      ≤ eLpNorm (fun g => a * Z g + b * H g) p (normLGFLaw d) + eLpNorm (fun _ : DistRd d => c) p (normLGFLaw d) :=
        eLpNorm_add_le (haZ.add hbH) hcs hp1
    _ ≤ (eLpNorm (fun g => a * Z g) p (normLGFLaw d) + eLpNorm (fun g => b * H g) p (normLGFLaw d)) +
          ENNReal.ofReal |c| := by
        gcongr
        exact eLpNorm_add_le haZ hbH hp1
    _ ≤ (ENNReal.ofReal |a| * ENNReal.ofReal (max CZ 0 * ξ ^ (1 / 8 : ℝ)) +
          ENNReal.ofReal |b| * ENNReal.ofReal K) + ENNReal.ofReal |c| := by
        rw [eA, eB]; gcongr
    _ = ENNReal.ofReal (|a| * (max CZ 0 * ξ ^ (1 / 8 : ℝ)) + |b| * K + |c|) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * max CZ 0 + (2 * A + 3) * K + 2 * A) * γ ^ r) := ENNReal.ofReal_le_ofReal hreal

/-- **PF-T11Lp rate, on every pinned LGF** (law transfer of `rate_core` by PF-NORM). -/
theorem rate_all (hd : 2 ≤ d) (hRem : RemainderLqStmt d) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 8) : ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, SmallParameterAllDim.IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E →
      SmallParameterAllDim.IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal (C * γ ^ r) := by
  obtain ⟨C, γ₀, hγ₀, hcore⟩ := rate_core hd hRem p hp1 hp r hr0 hr
  refine ⟨C, γ₀, hγ₀, fun γ hγ ξ hP E hE hN Ω _ P _ h hh => ?_⟩
  obtain ⟨hm, hb⟩ := hcore γ hγ ξ hP E hE hN
  obtain ⟨he, hiff⟩ := eLpNorm_comp_of_isNormalizedLGF hd hm.1 P h hh p
  exact ⟨hiff.2 hm, (le_of_eq he).trans hb⟩

end SmallParameterAllDim.F

namespace SmallParameterAllDim

/-- **F Theorem 1.1 in `Lp`, given PG-L43** (PF-T11Lp). The statement after `:` is that of the frozen anchor
`SmallParameterAllDim.theorem11_lp` (`SmallParameterAllDim/Frozen/F/Thm11Lp.lean`), byte for byte; the only extra
input is PG-L43's planned `remainder_Lq` (`F.RemainderLqStmt`, see `F/Lp/Prop31.lean`). In fact the rate holds for
every `r < 1/8` (`F.rate_all`). -/
theorem theorem11_lp_of_remainderLq (hRem : ∀ d : ℕ, 2 ≤ d → F.RemainderLqStmt d) :
    ∀ d : ℕ, 2 ≤ d →
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal ε) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ r : ℝ, 0 < r → r < 1 / 24 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal (C * γ ^ r)) := by
  intro d hd
  refine ⟨fun p hp1 hp ε hε => ?_, fun p hp1 hp r hr0 hr =>
    F.rate_all hd (hRem d hd) p hp1 hp r hr0 (by linarith)⟩
  obtain ⟨C, γ₀, hγ₀, hrate⟩ := F.rate_all hd (hRem d hd) p hp1 hp (48 : ℝ)⁻¹ (by norm_num) (by norm_num)
  set C' : ℝ := max C 1 with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hεC : 0 < ε / C' := div_pos hε hC'0
  refine ⟨min γ₀ ((ε / C') ^ (48 : ℝ)), lt_min hγ₀ (Real.rpow_pos_of_pos hεC _), ?_⟩
  intro γ hγ ξ hP E hE hN Ω _ P _ h hh
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hm, hb⟩ := hrate γ ⟨hγ0, hγ1.trans (min_le_left _ _)⟩ ξ hP E hE hN P h hh
  refine ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hγr : γ ^ (48 : ℝ)⁻¹ ≤ ε / C' := by
    calc γ ^ (48 : ℝ)⁻¹ ≤ ((ε / C') ^ (48 : ℝ)) ^ (48 : ℝ)⁻¹ :=
          Real.rpow_le_rpow hγ0.le (hγ1.trans (min_le_right _ _)) (by norm_num)
      _ = ε / C' := Real.rpow_rpow_inv hεC.le (by norm_num)
  have hγr0 : 0 ≤ γ ^ (48 : ℝ)⁻¹ := Real.rpow_nonneg hγ0.le _
  calc C * γ ^ (48 : ℝ)⁻¹ ≤ C' * γ ^ (48 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) hγr0
    _ ≤ C' * (ε / C') := mul_le_mul_of_nonneg_left hγr hC'0.le
    _ = ε := by field_simp

end SmallParameterAllDim
