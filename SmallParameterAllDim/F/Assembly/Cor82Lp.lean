import SmallParameterAllDim.F.Face.Median
import SmallParameterAllDim.F.Face.Expansion
import SmallParameterAllDim.F.Assembly.Thm11Lp
import SmallParameterAllDim.F.Assembly.Normalize
import SmallParameterAllDim.F.Assembly.CommonField
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegPairing

/-!
# PF-C82Lp: F's Corollary 8.2 in `Lp` (PLAN-F, packet PF-C82Lp)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 20, Corollary 8.2 (opposite-face normalization), in every
finite `Lp`; PLAN-F's repair D-5 of GAP FL1.

`corollary82_lp_of_inputs` has the statement of the frozen anchor `SmallParameterAllDim.corollary82_lp`
(`SmallParameterAllDim/Frozen/F/Cor82Lp.lean`) byte for byte after `:`, with the two inputs still open as hypotheses —
exactly the named predicates of the landed PF-FACE module `F/Face/Expansion.lean`:
* `h510 : ∀ d, 2 ≤ d → F.Face.FirstOrderSupLpInput d` (PF-510's `firstOrder_sup_Lp`);
* `hHol : ∀ d, 2 ≤ d → F.Face.PairHolderMomentsInput d` (the Hölder-moment conjunct of PF-SP3's `lemma21`).
They feed PF-FACE's landed `F.faceDist_firstOrder_Lp`, which discharges PF-FMED's input `F.FMed.FaceFirstOrderLpInput`.
The intermediate form `corollary82_lp_of_faceInput` takes PF-FMED's input directly. PG-L43's `RemainderLqStmt` is
discharged inside the proof by the landed `G.remainder_Lq` (with `G.euclid_good_event`, `G.maxDev_moment_uniform`),
exactly as the provider of `theorem11_lp` does.

## Route (F §8 with the face normalization)
Fix `γ`, `ξ` with `IsParam d γ ξ` (`ξ ≤ γ` for `γ ≤ 1/2`, PF-82) and a strong `E` at `(ξ, d/γ + γ/2)` with
`med faceDist(E) = 1`. With `ρ = rho E` and `m = med faceDist(ρ)`, PF-NORM (`Φ = faceDist`, homogeneous by PF-CF's
`faceDist_smul`) gives `E = m⁻¹ ρ` everywhere. Writing `Z = (ρ(0,e₁) − 1)/ξ − H`, `H = segPairing · 0 e₁`, `t = ξ/γ`,
`q = q_d`:
`X_γ − (H − q)/d = (t/m) Z + (t/m − 1/d) H + ((1 − m)/(mγ) + q/d)`.
* `‖Z‖_p ≤ C ξ^{1/8}` (PF-31 `prop31_unit`);
* `|(m − 1)/ξ − q| ≤ η` for small `ξ`, uniformly in `E` (PF-FMED `faceMedian_expansion`); so `|m − 1| ≤ (|q| + 1) ξ`;
* `|t − 1/d| ≤ 3γ/d` (PF-82 `xi_div_gamma_rate_explicit`), `0 < t ≤ 1`;
* `H ∈ Lp` (PF-LAW `FLaw.hasGaussianLaw_segPairing`).
The constant term is `q(1/d − t) + t(q − u) + t u (m − 1)/m` with `u = (m − 1)/ξ`, hence `≤ C γ + η`. Altogether
`‖X_γ − (H − q)/d‖_p ≤ M γ^{1/8} + η` (`c82_coeff_bound`, `c82_core`); law transfer to every pinned LGF by PF-NORM's
`eLpNorm_comp_of_isNormalizedLGF`. No rate is claimed (PF-FMED gives none), matching the anchor.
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

/-- **The real-number bookkeeping of Corollary 8.2.** For `0 < ξ ≤ γ ≤ 1`, `dd ≥ 1`, `|ξ/γ − 1/dd| ≤ 3γ/dd`,
`|(m − 1)/ξ − q| ≤ η ≤ 1` and `|m − 1| ≤ 1/2`: with `t = ξ/γ`,
`|t/m| z ξ^{1/8} + |t/m − 1/dd| K + |(1 − m)/(mγ) + q/dd|
  ≤ (2z + (2(|q| + 1) + 3) K + 3|q| + 2(|q| + 1)²) γ^{1/8} + η`. -/
theorem c82_coeff_bound {ξ γ m q η z K dd : ℝ} (hξ0 : 0 < ξ) (hξγ : ξ ≤ γ) (hγ1 : γ ≤ 1) (hdd : 1 ≤ dd)
    (ht : |ξ / γ - 1 / dd| ≤ 3 * γ / dd) (hu : |(m - 1) / ξ - q| ≤ η) (hη1 : η ≤ 1) (hm2 : |m - 1| ≤ 1 / 2)
    (hz : 0 ≤ z) (hK : 0 ≤ K) :
    |ξ / γ * m⁻¹| * (z * ξ ^ (1 / 8 : ℝ)) + |ξ / γ * m⁻¹ - 1 / dd| * K + |(1 - m) * m⁻¹ / γ + q / dd| ≤
      (2 * z + (2 * (|q| + 1) + 3) * K + 3 * |q| + 2 * (|q| + 1) ^ 2) * γ ^ (1 / 8 : ℝ) + η := by
  have hγ0 : 0 < γ := hξ0.trans_le hξγ
  have hdd0 : 0 < dd := by linarith
  have hm2' : 1 / 2 ≤ m := by linarith [(abs_le.1 hm2).1]
  have hm0 : 0 < m := by linarith
  have hmi0 : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi2 : m⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  set t := ξ / γ with htdef
  have ht0 : 0 < t := div_pos hξ0 hγ0
  have ht1 : t ≤ 1 := (div_le_one hγ0).2 hξγ
  set g8 : ℝ := γ ^ (1 / 8 : ℝ) with hg8
  have hg80 : 0 ≤ g8 := Real.rpow_nonneg hγ0.le _
  have h18 : ξ ^ (1 / 8 : ℝ) ≤ g8 := Real.rpow_le_rpow hξ0.le hξγ (by norm_num)
  have hγg : γ ≤ g8 := by
    have : γ ^ (1 : ℝ) ≤ g8 := rpow_le_rpow_of_le_one hγ0 hγ1 (by norm_num)
    rwa [Real.rpow_one] at this
  have hξg : ξ ≤ g8 := hξγ.trans hγg
  set Q : ℝ := |q| + 1 with hQ
  have hQ1 : 1 ≤ Q := by have := abs_nonneg q; linarith
  set u : ℝ := (m - 1) / ξ with hudef
  have huQ : |u| ≤ Q := by
    have := abs_sub_abs_le_abs_sub u q
    linarith
  have hmu : m - 1 = u * ξ := by rw [hudef]; field_simp
  have hmQ : |m - 1| ≤ Q * ξ := by
    rw [hmu, abs_mul, abs_of_pos hξ0]; exact mul_le_mul_of_nonneg_right huQ hξ0.le
  have htd : |t - 1 / dd| ≤ 3 * γ := by
    refine ht.trans ?_
    exact div_le_self (by linarith) hdd
  -- first term
  have h1 : |t * m⁻¹| * (z * ξ ^ (1 / 8 : ℝ)) ≤ 2 * z * g8 := by
    rw [abs_of_pos (mul_pos ht0 hmi0)]
    have htm : t * m⁻¹ ≤ 1 * 2 := mul_le_mul ht1 hmi2 hmi0.le zero_le_one
    have hz18 : z * ξ ^ (1 / 8 : ℝ) ≤ z * g8 := mul_le_mul_of_nonneg_left h18 hz
    have : 0 ≤ z * ξ ^ (1 / 8 : ℝ) := mul_nonneg hz (Real.rpow_nonneg hξ0.le _)
    calc t * m⁻¹ * (z * ξ ^ (1 / 8 : ℝ)) ≤ (1 * 2) * (z * g8) := mul_le_mul htm hz18 this (by norm_num)
      _ = 2 * z * g8 := by ring
  -- `|t (1 − m)/m| ≤ 2 Q g8`
  have htm1 : |t * ((1 - m) * m⁻¹)| ≤ 2 * Q * g8 := by
    rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos hmi0, abs_sub_comm]
    have hb : |m - 1| * m⁻¹ ≤ Q * g8 * 2 :=
      mul_le_mul (hmQ.trans (mul_le_mul_of_nonneg_left hξg (by linarith))) hmi2 hmi0.le (by positivity)
    have h0 : 0 ≤ |m - 1| * m⁻¹ := by positivity
    calc t * (|m - 1| * m⁻¹) ≤ 1 * (Q * g8 * 2) := mul_le_mul ht1 hb h0 zero_le_one
      _ = 2 * Q * g8 := by ring
  -- second term
  have h2 : |t * m⁻¹ - 1 / dd| ≤ (2 * Q + 3) * g8 := by
    have e : t * m⁻¹ - 1 / dd = t * ((1 - m) * m⁻¹) + (t - 1 / dd) := by
      field_simp; ring
    rw [e]
    calc |t * ((1 - m) * m⁻¹) + (t - 1 / dd)| ≤ |t * ((1 - m) * m⁻¹)| + |t - 1 / dd| := abs_add_le _ _
      _ ≤ 2 * Q * g8 + 3 * g8 := add_le_add htm1 (htd.trans (by linarith))
      _ = (2 * Q + 3) * g8 := by ring
  -- third term
  have h3 : |(1 - m) * m⁻¹ / γ + q / dd| ≤ 3 * |q| * g8 + 2 * Q ^ 2 * g8 + η := by
    have e : (1 - m) * m⁻¹ / γ + q / dd =
        q * (1 / dd - t) + t * (q - u) + t * u * ((m - 1) * m⁻¹) := by
      rw [htdef, hudef]
      field_simp
      ring
    rw [e]
    have hA : |q * (1 / dd - t)| ≤ 3 * |q| * g8 := by
      rw [abs_mul, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left (htd.trans (by linarith : 3 * γ ≤ 3 * g8)) (abs_nonneg q)
      linarith
    have hB : |t * (q - u)| ≤ η := by
      rw [abs_mul, abs_of_pos ht0, abs_sub_comm]
      have := mul_le_mul ht1 hu (abs_nonneg _) zero_le_one
      linarith
    have hC : |t * u * ((m - 1) * m⁻¹)| ≤ 2 * Q ^ 2 * g8 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos hmi0]
      have hb : |m - 1| * m⁻¹ ≤ Q * g8 * 2 :=
        mul_le_mul (hmQ.trans (mul_le_mul_of_nonneg_left hξg (by linarith))) hmi2 hmi0.le (by positivity)
      have h0 : 0 ≤ |m - 1| * m⁻¹ := by positivity
      have hu0 : 0 ≤ |u| := abs_nonneg _
      have htu : t * |u| ≤ Q := by
        have := mul_le_mul ht1 huQ (abs_nonneg _) zero_le_one
        linarith
      calc t * |u| * (|m - 1| * m⁻¹) ≤ Q * (Q * g8 * 2) := mul_le_mul htu hb h0 (by linarith)
        _ = 2 * Q ^ 2 * g8 := by ring
    calc |q * (1 / dd - t) + t * (q - u) + t * u * ((m - 1) * m⁻¹)|
        ≤ |q * (1 / dd - t)| + |t * (q - u)| + |t * u * ((m - 1) * m⁻¹)| := abs_add_three _ _ _
      _ ≤ 3 * |q| * g8 + η + 2 * Q ^ 2 * g8 := add_le_add (add_le_add hA hB) hC
      _ = 3 * |q| * g8 + 2 * Q ^ 2 * g8 + η := by ring
  have hK2 := mul_le_mul_of_nonneg_right h2 hK
  calc |t * m⁻¹| * (z * ξ ^ (1 / 8 : ℝ)) + |t * m⁻¹ - 1 / dd| * K + |(1 - m) * m⁻¹ / γ + q / dd|
      ≤ 2 * z * g8 + (2 * Q + 3) * g8 * K + (3 * |q| * g8 + 2 * Q ^ 2 * g8 + η) :=
        add_le_add (add_le_add h1 hK2) h3
    _ = (2 * z + (2 * Q + 3) * K + 3 * |q| + 2 * Q ^ 2) * g8 + η := by ring

/-- **PF-C82Lp core, under `normLGFLaw d`.** Given PG-L43's `remainder_Lq` and PF-FMED's input: for every finite
`p ≥ 1` and `ε > 0` there is `γ₀ > 0` such that for `0 < γ ≤ γ₀`, `IsParam d γ ξ` and every strong `E` at
`(ξ, d/γ + γ/2)` with `med faceDist(E) = 1`, `X_γ − (H − q_d)/d ∈ Lp` with `‖X_γ − (H − q_d)/d‖_p ≤ ε`. -/
theorem c82_core (hd : 2 ≤ d) (hRem : RemainderLqStmt d) (hface : FMed.FaceFirstOrderLpInput d)
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞) (ε : ℝ) (hε : 0 < ε) : ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, SmallParameterAllDim.IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E →
      SmallParameterAllDim.IsFaceMedianOne d E →
      MemLp (fun g => ((E g).1 (0, e₁ d) - 1) / γ - (segPairing g 0 (e₁ d) - qFace d) / d) p (normLGFLaw d) ∧
      eLpNorm (fun g => ((E g).1 (0, e₁ d) - 1) / γ - (segPairing g 0 (e₁ d) - qFace d) / d) p (normLGFLaw d) ≤
        ENNReal.ofReal ε := by
  have hGood : EuclidGoodEventStmt d := G.euclid_good_event hd
  have hMom : MaxDevMomentUniformStmt d := G.maxDev_moment_uniform hd
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  obtain ⟨ξ₃, CZ, hξ₃, hZ⟩ := prop31_unit hd hGood hMom hRem p.toReal hq1
  set η : ℝ := min (ε / 2) 1 with hηdef
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  obtain ⟨ξ₅, hξ₅, hmed⟩ := faceMedian_expansion hd hface η hη0
  have hHL : MemLp (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d) :=
    (FLaw.hasGaussianLaw_segPairing hd hid).1.memLp hp
  have hHm : Measurable fun g : DistRd d => segPairing g 0 (e₁ d) := FaceMedian.measurable_segPairing _ _
  set K : ℝ := (eLpNorm (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d)).toReal with hKdef
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hHeq : eLpNorm (fun g : DistRd d => segPairing g 0 (e₁ d)) p (normLGFLaw d) = ENNReal.ofReal K :=
    (ENNReal.ofReal_toReal hHL.2.ne).symm
  set q : ℝ := qFace d with hqdef
  set Q : ℝ := |q| + 1 with hQdef
  have hQ1 : 1 ≤ Q := by have := abs_nonneg q; linarith
  set M : ℝ := 2 * max CZ 0 + (2 * Q + 3) * K + 3 * |q| + 2 * Q ^ 2 with hMdef
  have hM0 : 0 ≤ M := by have := le_max_right CZ 0; have := abs_nonneg q; positivity
  have hεM : 0 < ε / (2 * (M + 1)) := by positivity
  refine ⟨min (min ξ₃ ξ₅) (min (1 / 2) (min (1 / (2 * Q)) ((ε / (2 * (M + 1))) ^ (8 : ℝ)))),
    lt_min (lt_min hξ₃ hξ₅) (lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos hεM _))), ?_⟩
  intro γ hγ ξ hPar E hE hN
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hγa : γ ≤ ξ₃ := hγ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb : γ ≤ ξ₅ := hγ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγh : γ ≤ 1 / 2 := hγ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγQ : γ ≤ 1 / (2 * Q) :=
    hγ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγε : γ ≤ (ε / (2 * (M + 1))) ^ (8 : ℝ) :=
    hγ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξ0 : 0 < ξ := hPar.1
  have hξγ : ξ ≤ γ := xi_le_gamma_of_isParam hd hγ0 hγh hPar
  have hγ1' : γ ≤ 1 := by linarith
  have hE' : IsStrongExpMetric d ξ (distExp d ξ) E := by rw [hPar.2]; exact hE
  -- the face median of `ρ`
  set m : ℝ := LQGMetric.lowerMedian (normLGFLaw d) (fun g => faceDist d (rho E g).1) with hmdef
  have hu : |(m - 1) / ξ - q| ≤ η := hmed ξ ⟨hξ0, hξγ.trans hγb⟩ E hE'
  have hm2 : |m - 1| ≤ 1 / 2 := by
    have hu1 : |(m - 1) / ξ| ≤ Q := by
      have := abs_sub_abs_le_abs_sub ((m - 1) / ξ) q
      have : η ≤ 1 := min_le_right _ _
      linarith
    have hmQ : |m - 1| ≤ Q * ξ := by
      have e : m - 1 = (m - 1) / ξ * ξ := by field_simp
      rw [e, abs_mul, abs_of_pos hξ0]; exact mul_le_mul_of_nonneg_right hu1 hξ0.le
    have : Q * ξ ≤ 1 / 2 := by
      have h1 : γ * (2 * Q) ≤ 1 := (le_div_iff₀ (by positivity)).1 hγQ
      have h2 : Q * ξ ≤ Q * γ := mul_le_mul_of_nonneg_left hξγ (by linarith)
      linarith
    linarith
  have hm0 : 0 < m := by linarith [(abs_le.1 hm2).1]
  -- `E = m⁻¹ ρ` (PF-NORM with `Φ = faceDist`, PF-CF's `faceDist_smul`)
  have hEv : ∀ g, (E g).1 (0, e₁ d) = m⁻¹ * (rho E g).1 (0, e₁ d) := by
    intro g
    have h := rho_eq_smul_of_median (normLGFLaw d) (faceDist d) (fun c hc F => faceDist_smul d hc F) hN g
    have h' := congrArg (fun F : C(Rd d × Rd d, ℝ) => F (0, e₁ d)) h
    simpa only [ContinuousMap.smul_apply, smul_eq_mul] using h'
  -- PF-31 at `ξ`
  obtain ⟨hZm, hZb⟩ := hZ ξ ⟨hξ0, hξγ.trans hγa⟩ E hE'
  rw [hpq] at hZm hZb
  set Z : DistRd d → ℝ := fun g => ((rho E g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d) with hZdef
  set H : DistRd d → ℝ := fun g => segPairing g 0 (e₁ d) with hHdef
  set a : ℝ := ξ / γ * m⁻¹ with hadef
  set b : ℝ := ξ / γ * m⁻¹ - 1 / (d : ℝ) with hbdef
  set c : ℝ := (1 - m) * m⁻¹ / γ + q / (d : ℝ) with hcdef
  have hfun : (fun g => ((E g).1 (0, e₁ d) - 1) / γ - (segPairing g 0 (e₁ d) - qFace d) / d) =
      (fun g => a * Z g + b * H g) + fun _ => c := by
    funext g
    simp only [Pi.add_apply, hEv, hZdef, hHdef, hadef, hbdef, hcdef, hqdef]
    have hγ0' : γ ≠ 0 := hγ0.ne'
    have hξ0' : ξ ≠ 0 := hξ0.ne'
    have hm0' : m ≠ 0 := hm0.ne'
    have hd0 : (d : ℝ) ≠ 0 := by positivity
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
  have hreal := c82_coeff_bound (z := max CZ 0) (K := K) hξ0 hξγ hγ1' (by linarith : (1 : ℝ) ≤ d)
    (xi_div_gamma_rate_explicit hd hγ0 hγh hPar) hu (min_le_right _ _) hm2 (le_max_right CZ 0) hK0
  -- the final number is `≤ ε`
  have hfin : M * γ ^ (1 / 8 : ℝ) + η ≤ ε := by
    have hg8 : γ ^ (1 / 8 : ℝ) ≤ ε / (2 * (M + 1)) := by
      calc γ ^ (1 / 8 : ℝ) ≤ ((ε / (2 * (M + 1))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hγ0.le hγε (by norm_num)
        _ = ε / (2 * (M + 1)) := by
            rw [← Real.rpow_mul hεM.le]; norm_num
    have h1 : M * γ ^ (1 / 8 : ℝ) ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hg8 hM0
    have h2 : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : η ≤ ε / 2 := min_le_left _ _
    linarith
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
    _ ≤ ENNReal.ofReal (M * γ ^ (1 / 8 : ℝ) + η) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hfin

end SmallParameterAllDim.F

namespace SmallParameterAllDim

/-- **F Corollary 8.2 in `Lp`, given PF-FMED's input** (PF-C82Lp, intermediate form). The statement after `:` is that
of the frozen anchor `SmallParameterAllDim.corollary82_lp`; the only extra input is PF-FMED's
`F.FMed.FaceFirstOrderLpInput` (= PF-FACE's `faceDist_firstOrder_Lp` conclusion). -/
theorem corollary82_lp_of_faceInput (hface : ∀ d : ℕ, 2 ≤ d → F.FMed.FaceFirstOrderLpInput d) :
    ∀ d : ℕ, 2 ≤ d →
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsFaceMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d)
          p P ≤ ENNReal.ofReal ε := by
  intro d hd p hp1 hp ε hε
  obtain ⟨γ₀, hγ₀, hcore⟩ := F.c82_core hd
    (G.remainder_Lq hd (G.euclid_good_event hd) (G.maxDev_moment_uniform hd)) (hface d hd) p hp1 hp ε hε
  refine ⟨γ₀, hγ₀, fun γ hγ ξ hP E hE hN Ω _ P _ h hh => ?_⟩
  obtain ⟨hm, hb⟩ := hcore γ hγ ξ hP E hE hN
  obtain ⟨he, hiff⟩ := F.eLpNorm_comp_of_isNormalizedLGF hd hm.1 P h hh p
  exact ⟨hiff.2 hm, (le_of_eq he).trans hb⟩

/-- **F Corollary 8.2 in `Lp`** (PF-C82Lp). The statement after `:` is that of the frozen anchor
`SmallParameterAllDim.corollary82_lp` (`SmallParameterAllDim/Frozen/F/Cor82Lp.lean`), byte for byte; the extra inputs are
PF-FACE's two named inputs (`F/Face/Expansion.lean`): PF-510's `firstOrder_sup_Lp` (`F.Face.FirstOrderSupLpInput`)
and the Hölder moments of PF-SP3's `lemma21` (`F.Face.PairHolderMomentsInput`). -/
theorem corollary82_lp_of_inputs (h510 : ∀ d : ℕ, 2 ≤ d → F.Face.FirstOrderSupLpInput d)
    (hHol : ∀ d : ℕ, 2 ≤ d → F.Face.PairHolderMomentsInput d) :
    ∀ d : ℕ, 2 ≤ d →
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsFaceMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d)
          p P ≤ ENNReal.ofReal ε :=
  corollary82_lp_of_faceInput fun d hd => F.faceDist_firstOrder_Lp hd (h510 d hd) (hHol d hd)

end SmallParameterAllDim
