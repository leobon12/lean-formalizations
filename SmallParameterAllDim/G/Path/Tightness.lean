import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.G.Path.FirstHit
import SmallParameterAllDim.G.Path.Modulus
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Frozen.G.Defs.LongDev
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# G §8.1: path tightness and (1.13) (packet G2-P8e of PLAN-G)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §8 (pp. 23–26): Lemma 8.1 (statement p. 23), the proof
of the tightness assertions of Theorem C (§8.1, pp. 25–26: (8.2), the dyadic shells, (8.3)) and (1.13) (p. 4).

Inputs:
* landed: PG-L42 `euclid_good_event` (G (4.2)), PG-AG `ApproxGeodRd` (G (4.3), (8.2)), G2-P8c (first-hit times and the
  dyadic interpolation `dyInterp`), G2-P8d (Arzelà–Ascoli; here a variant with a family of moduli), G2-P7f `theoremB_moment`
  ((1.6), conditional on `Prop72Stmt d` and `Lemma74Stmt d`, carried as hypotheses);
* still being proved: G2-P8b Lemma 8.1, taken as the named hypothesis `Lemma81Stmt d` below (G2.md §8.1(a) with PLAN-G's
  conventions: constants before `ξ`, "small ξ" = `ξ ∈ (0, ξ₃]`, `ρ = rho D g` under `normLGFLaw d`, `U`, `V` measurable
  `DistRd d → ℝ≥0∞`).

Main results:
* `longitudinal_vanishing_holds`: the exact statement of the frozen anchor `STG.longitudinal_vanishing` ((1.13)), with no
  hypothesis (it needs only Lemma 4.2 and (8.2)).
* `path_tightness_of`: the exact statement of the frozen anchor `STG.path_tightness`, from `∀ d ≥ 2, Prop72Stmt d`,
  `∀ d ≥ 2, Lemma74Stmt d` and `∀ d ≥ 2, Lemma81Stmt d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-! ## Lemma 8.1 (still being proved: the named hypothesis) -/

/-- **G2-P8b `lemma81_threePoint`** (G Lemma 8.1, p. 23), the planned statement (G2.md §8.1(a), PLAN-G conventions). Fix
`K ≥ 1`, `q ≥ 64(d+1)` and `η > 0` (`ηc`). For small `ξ` (depending on `K, q, η` only) and every strong `D` at `ξ`: for every
`0 < τ ≤ 1`, `s ∈ [0, 1-τ]` and `δ√τ ≤ R ≤ τ/100` (`δ = ξ^{2/3}`) there are measurable `U, V ≥ 0` with
`‖U‖_q ≤ C δ² τ^{3/4-4d/q}`, `‖V‖_q ≤ C τ^{-4d/q}(√(τR) + R√log(e/τ))` (written as bounds on `∫ U^q`, `∫ V^q`), such that a.s.,
simultaneously over the triples `a = s e₁ + u`, `z = (s+τ/2) e₁ + w`, `b = (s+τ) e₁ + v` with transverse `u, w, v` of norm
`≤ Kδ`, `|v-u| ≤ τ` and `|w - (u+v)/2| ≤ 2R`:
`ρ(a,z) + ρ(z,b) - ρ(a,b) ≥ |a-z| + |z-b| - |a-b| - ηR²/τ - U - ξV`
(stated in `ℝ≥0∞`: the positive part of the deficit is at most `U + ξ V`). -/
def Lemma81Stmt (d : ℕ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ q : ℝ, 64 * ((d : ℝ) + 1) ≤ q → ∀ ηc : ℝ, 0 < ηc →
  ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ τ s R : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ s → s ≤ 1 - τ → ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ ≤ R → R ≤ τ / 100 →
    ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
      ∫⁻ g, U g ^ q ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 * τ ^ ((3 : ℝ) / 4 - 4 * d / q)) ^ q ∧
      ∫⁻ g, V g ^ q ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * τ ^ (-(4 * d / q)) *
          (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) ^ q ∧
      ∀ᵐ g ∂(normLGFLaw d), ∀ u w v : Rd d, ⟪u, e₁ d⟫ = 0 → ⟪w, e₁ d⟫ = 0 → ⟪v, e₁ d⟫ = 0 →
        ‖u‖ ≤ K * ξ ^ ((2 : ℝ) / 3) → ‖w‖ ≤ K * ξ ^ ((2 : ℝ) / 3) → ‖v‖ ≤ K * ξ ^ ((2 : ℝ) / 3) →
        ‖v - u‖ ≤ τ → ‖w - (1 / 2 : ℝ) • (u + v)‖ ≤ 2 * R →
        ENNReal.ofReal
            ((‖(s • e₁ d + u) - ((s + τ / 2) • e₁ d + w)‖ + ‖((s + τ / 2) • e₁ d + w) - ((s + τ) • e₁ d + v)‖ -
                ‖(s • e₁ d + u) - ((s + τ) • e₁ d + v)‖ - ηc * R ^ 2 / τ) -
              ((rho D g).1 (s • e₁ d + u, (s + τ / 2) • e₁ d + w) +
                (rho D g).1 ((s + τ / 2) • e₁ d + w, (s + τ) • e₁ d + v) -
                (rho D g).1 (s • e₁ d + u, (s + τ) • e₁ d + v))) ≤
          U g + ENNReal.ofReal ξ * V g

/-! ## Small analytic facts -/

/-- `ξ L ≤ 7 ξ^{1/6} ξ^{2/3}` for `0 < ξ ≤ 1` (`L = log(e/ξ)`); copy of G2-P7c's `mul_logE_le_sixth`
(`G/Height/Prop72.lean`, not yet landed). -/
theorem pt_mul_logE_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ≤ 7 * ξ ^ ((1 : ℝ) / 6) * ξ ^ ((2 : ℝ) / 3) := by
  set a : ℝ := ξ ^ ((1 : ℝ) / 6) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 6) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  have hξa : ξ = a ^ 6 := by rw [hpow]; norm_num
  have hδ : ξ ^ ((2 : ℝ) / 3) = a ^ 4 := by rw [hpow]; norm_num
  have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hinv : a * (ξ⁻¹) ^ ((1 : ℝ) / 6) = 1 := by
    rw [ha, Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
  have hLeq : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  have hal : a * Real.log ξ⁻¹ ≤ 6 := by
    calc a * Real.log ξ⁻¹ ≤ a * ((ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6)) := mul_le_mul_of_nonneg_left hlog ha0.le
      _ = 6 := by rw [div_eq_mul_inv, ← mul_assoc, hinv]; norm_num
  rw [hLeq, hδ]
  have e : ξ * (1 + Real.log ξ⁻¹) = a ^ 6 + a ^ 5 * (a * Real.log ξ⁻¹) := by rw [hξa]; ring
  rw [e]
  have h5 : a ^ 5 * (a * Real.log ξ⁻¹) ≤ a ^ 5 * 6 := mul_le_mul_of_nonneg_left hal (by positivity)
  have h6 : a ^ 6 ≤ a ^ 5 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  nlinarith

/-- `ξ^a → 0` as `ξ → 0⁺` (`a > 0`), as an eventual strict bound. -/
theorem pt_eventually_rpow_lt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ^ a < c := by
  have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at h
  exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)

theorem pt_eventually_mem_Ioo {a : ℝ} (ha : 0 < a) : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ∈ Ioo 0 a :=
  Ioo_mem_nhdsGT ha

/-! ## The longitudinal deviation -/

theorem inner_e₁_self (hd : 1 ≤ d) : ⟪e₁ d, e₁ d⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₁_eq hd]; norm_num

theorem inner_rescaledPath_e₁ (hd : 1 ≤ d) (s : ℝ) (η : C(unitInterval, Rd d)) (t : unitInterval) :
    ⟪STG.rescaledPath d s η t, e₁ d⟫ = s⁻¹ * (⟪η t, e₁ d⟫ - t) := by
  change ⟪s⁻¹ • (η t - (t : ℝ) • e₁ d), e₁ d⟫ = _
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_e₁_self hd, mul_one]

theorem longDev_nonneg (s : ℝ) (η : C(unitInterval, Rd d)) : 0 ≤ STG.longDev d s η :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- `sup_t |X₁(t)| ≤ s⁻¹ B` if `|η₁(t) - t| ≤ B` for every `t`. -/
theorem longDev_le (hd : 1 ≤ d) {s B : ℝ} (hs : 0 < s) {η : C(unitInterval, Rd d)}
    (hB : ∀ t : unitInterval, |⟪η t, e₁ d⟫ - t| ≤ B) : STG.longDev d s η ≤ s⁻¹ * B := by
  unfold STG.longDev
  refine ciSup_le fun t => ?_
  rw [inner_rescaledPath_e₁ hd, abs_mul, abs_of_pos (inv_pos.2 hs)]
  exact mul_le_mul_of_nonneg_left (hB t) (inv_nonneg.2 hs.le)

/-! ## The good event `G` (Lemma 4.2) and (8.2) -/

/-- On `{Δ ≤ Δ' ≤ 1/100}`, every constant-speed geodesic of `D_h` from `0` to `e₁` is a `Δ'`-Euclidean geodesic of
`ρ = rho D h` (PG-AG's `ApproxGeodRd`). -/
theorem approxGeod_of_good {D : DistRd d → ContMetric d} {g : DistRd d} {η : C(unitInterval, Rd d)} {Δ' : ℝ}
    (hη : IsConstSpeedGeod (D g) 0 (e₁ d) η) (h0 : 0 ≤ Δ') (h1 : Δ' ≤ 1 / 100)
    (hΔ : supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal Δ') : ApproxGeodRd d (rho D g).1 η Δ' :=
  GoodEvent.approxGeodRd_of_supDistLU ((isConstSpeedGeod_rho_iff D g 0 (e₁ d) η).2 hη) h0 h1 hΔ

/-- **(1.13)** for one family: `sup_t |X_{ξ,1}(t)| → 0` in probability. On the good event of Lemma 4.2 (`Δ ≤ CξL`,
probability `≥ 1 - Cξ`), (8.2) gives `sup_t |X₁| ≤ 2Δ/δ ≤ 14 C ξ^{1/6}`. -/
theorem longitudinal_vanishing_family (hd : 2 ≤ d) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (D : ℝ → DistRd d → ContMetric d)
    (hD : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : ℝ → Ω → C(unitInterval, Rd d))
    (hη : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) :
    TendstoInMeasure P (fun ξ ω => STG.longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) (𝓝[>] (0 : ℝ)) (fun _ => 0) := by
  have hd1 : 1 ≤ d := by omega
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨ξ₃, C, hξ₃, hC, hgood⟩ := euclid_good_event hd 1 one_pos
  have hup : Tendsto (fun ξ : ℝ => ENNReal.ofReal (C * ξ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun ξ : ℝ => C * ξ) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
      simpa using this
    simpa using (ENNReal.tendsto_ofReal this).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup (Eventually.of_forall fun _ => zero_le) ?_
  have hm : 0 < min (min ξ₀ ξ₃) 1 := lt_min (lt_min hξ₀ hξ₃) one_pos
  filter_upwards [pt_eventually_mem_Ioo hm,
    pt_eventually_rpow_lt (a := 1 / 6) (by norm_num) (by positivity : (0 : ℝ) < min (1 / (700 * C)) (ε / (14 * C)))]
    with ξ hξ hξs
  have hξ0 : 0 < ξ := hξ.1
  have hξξ₀ : ξ < ξ₀ := hξ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hξξ₃ : ξ ≤ ξ₃ := (hξ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hξ1 : ξ ≤ 1 := (hξ.2.trans_le (min_le_right _ _)).le
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by norm_num)
  set Δ' : ℝ := C * ξ * Real.log (Real.exp 1 / ξ) with hΔ'
  have hL1 : 1 ≤ Real.log (Real.exp 1 / ξ) := GoodEvent.one_le_logE hξ0 hξ1
  have hΔ'0 : 0 ≤ Δ' := by positivity
  have hkey : Δ' ≤ 7 * C * ξ ^ ((1 : ℝ) / 6) * δ := by
    have := mul_le_mul_of_nonneg_left (pt_mul_logE_le hξ0 hξ1) hC.le
    rw [hΔ']; nlinarith
  have hs1 : ξ ^ ((1 : ℝ) / 6) < 1 / (700 * C) := hξs.trans_le (min_le_left _ _)
  have hs2 : ξ ^ ((1 : ℝ) / 6) < ε / (14 * C) := hξs.trans_le (min_le_right _ _)
  have hΔ'1 : Δ' ≤ 1 / 100 := by
    have : 7 * C * ξ ^ ((1 : ℝ) / 6) ≤ 1 / 100 := by
      rw [lt_div_iff₀ (by positivity)] at hs1; nlinarith
    nlinarith
  have hΔ'ε : 2 * Δ' < ε * δ := by
    have : 14 * C * ξ ^ ((1 : ℝ) / 6) < ε := by
      rw [lt_div_iff₀ (by positivity)] at hs2; linarith
    nlinarith
  set B : Set (DistRd d) :=
    {g | ENNReal.ofReal Δ' < supDistLU d 3 (rho (D ξ) g).1 (euclidDistC d)} with hB
  have hsub : {ω | ε ≤ ‖STG.longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) - 0‖} ⊆
      h ⁻¹' B ∪ {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_preimage, not_or] at hc
    obtain ⟨hgB, hgeo⟩ := hc
    have hgB : ¬ ENNReal.ofReal Δ' < supDistLU d 3 (rho (D ξ) (h ω)).1 (euclidDistC d) := hgB
    have hgeo : IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω) := not_not.1 hgeo
    have hA := approxGeod_of_good hgeo hΔ'0 hΔ'1 (not_lt.1 hgB)
    have hle := longDev_le hd1 hδ0 fun t => hA.abs_inner_sub_le hd1 t
    have hlt : δ⁻¹ * (2 * Δ') < ε := by
      rw [inv_mul_lt_iff₀ hδ0]; linarith
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
    rw [abs_of_nonneg (longDev_nonneg _ _)] at hω
    have : (2 / 3 : ℝ) = (2 : ℝ) / 3 := by norm_num
    rw [this] at hω
    linarith
  have hnull : P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} = 0 :=
    ae_iff.1 (hη ξ ⟨hξ0, hξξ₀⟩)
  calc P {ω | ε ≤ ‖STG.longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) - 0‖}
      ≤ P (h ⁻¹' B) + P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ normLGFLaw d B + 0 := by
        rw [hnull]; exact add_le_add (l9b_preimage_le_normLGFLaw hd hh B) le_rfl
    _ ≤ ENNReal.ofReal (C * ξ) := by
        rw [add_zero]
        have := hgood ξ ⟨hξ0, hξξ₃⟩ (D ξ) (hD ξ ⟨hξ0, hξξ₀⟩)
        simpa [hB, hΔ'] using this

/-- **The frozen anchor `STG.longitudinal_vanishing` ((1.13))**, exact statement, no hypothesis. -/
theorem longitudinal_vanishing_holds :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    TendstoInMeasure P (fun ξ ω => STG.longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) (𝓝[>] (0 : ℝ)) (fun _ => 0) :=
  fun _ hd _ hξ₀ D hD _ _ P _ h hh η hη => longitudinal_vanishing_family hd hξ₀ D hD P h hh η hη

/-! ## A tightness criterion in `C([0,1], E)` (sup-norm bound + oscillation, along a sequence) -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E]

/-- Paths with oscillation `> θ` at scale `h`: `∃ s t, |s - t| ≤ h ∧ θ < ‖f s - f t‖` (an open set). -/
def oscSet (h θ : ℝ) : Set C(unitInterval, E) :=
  {f | ∃ s t : unitInterval, |(s : ℝ) - t| ≤ h ∧ θ < ‖f s - f t‖}

/-- Paths leaving the closed ball of radius `B`. -/
def bigSet (B : ℝ) : Set C(unitInterval, E) := {f | ∃ t : unitInterval, B < ‖f t‖}

theorem isOpen_oscSet (h θ : ℝ) : IsOpen (oscSet (E := E) h θ) := by
  have : oscSet (E := E) h θ = ⋃ s : unitInterval, ⋃ t : unitInterval, ⋃ (_ : |(s : ℝ) - t| ≤ h),
      {f : C(unitInterval, E) | θ < ‖f s - f t‖} := by
    ext f; simp only [oscSet, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [this]
  refine isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ => ?_
  exact isOpen_lt continuous_const
    ((continuous_eval_const s).sub (continuous_eval_const t)).norm

theorem isOpen_bigSet (B : ℝ) : IsOpen (bigSet (E := E) B) := by
  have : bigSet (E := E) B = ⋃ t : unitInterval, {f : C(unitInterval, E) | B < ‖f t‖} := by
    ext f; simp only [bigSet, mem_iUnion, mem_ofPred_eq]
  rw [this]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t).norm

theorem oscSet_mono {h h' θ : ℝ} (hh : h ≤ h') : oscSet (E := E) h θ ⊆ oscSet h' θ :=
  fun _ ⟨s, t, hst, hθ⟩ => ⟨s, t, hst.trans hh, hθ⟩

theorem bigSet_anti {B B' : ℝ} (hB : B ≤ B') : bigSet (E := E) B' ⊆ bigSet B :=
  fun _ ⟨t, ht⟩ => ⟨t, hB.trans_lt ht⟩

theorem iInter_oscSet_eq_empty {θ : ℝ} (hθ : 0 < θ) :
    (⋂ k : ℕ, oscSet (E := E) (1 / ((k : ℝ) + 1)) θ) = ∅ := by
  ext f
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  have huc := CompactSpace.uniformContinuous_of_continuous f.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hf⟩ := huc θ hθ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun ⟨s, t, hst, hlt⟩ => ?_⟩
  have h1 : dist s t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]; exact hst.trans_lt hk
  have := hf h1
  rw [dist_eq_norm] at this
  exact absurd hlt (not_lt.2 this.le)

theorem iInter_bigSet_eq_empty : (⋂ k : ℕ, bigSet (E := E) (k : ℝ)) = ∅ := by
  ext f
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨k, hk⟩ := exists_nat_gt ‖f‖
  exact ⟨k, fun ⟨t, ht⟩ => absurd (ht.trans_le (f.norm_coe_le_norm t)) (not_lt.2 hk.le)⟩


/-- For one finite measure, the oscillation sets at scale `h` have small mass for small `h`. -/
theorem eventually_measure_oscSet_le (μ : Measure C(unitInterval, E)) [IsFiniteMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ h in 𝓝[>] (0 : ℝ), μ (oscSet h θ) ≤ ε := by
  have hanti : Antitone fun k : ℕ => oscSet (E := E) (1 / ((k : ℝ) + 1)) θ := by
    intro k k' hkk'
    refine oscSet_mono ?_
    gcongr
  have ht := tendsto_measure_iInter_atTop (μ := μ) (ι := ℕ)
    (s := fun k : ℕ => oscSet (E := E) (1 / ((k : ℝ) + 1)) θ)
    (fun k => (isOpen_oscSet (E := E) (1 / ((k : ℝ) + 1)) θ).measurableSet.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_oscSet_eq_empty hθ, measure_empty] at ht
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 ht) ε hε).exists
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hk0] with h hh
  exact (measure_mono (oscSet_mono hh.2.le)).trans hk

/-- For one finite measure, the paths leaving a large ball have small mass. -/
theorem eventually_measure_bigSet_le (μ : Measure C(unitInterval, E)) [IsFiniteMeasure μ]
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ B in atTop, μ (bigSet B) ≤ ε := by
  have hanti : Antitone fun k : ℕ => bigSet (E := E) (k : ℝ) := fun k k' hkk' =>
    bigSet_anti (by exact_mod_cast hkk')
  have ht := tendsto_measure_iInter_atTop (μ := μ) (ι := ℕ) (s := fun k : ℕ => bigSet (E := E) (k : ℝ))
    (fun k => (isOpen_bigSet (E := E) (k : ℝ)).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_bigSet_eq_empty, measure_empty] at ht
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 ht) ε hε).exists
  filter_upwards [eventually_ge_atTop (k : ℝ)] with B hB
  exact (measure_mono (bigSet_anti hB)).trans hk

/-- From "eventually in `x`, for all `n ≥ N`" and "for each `n`, eventually in `x`" to one `x` good for every `n`. -/
theorem exists_forall_of_eventually {α : Type*} {F : Filter α} [F.NeBot] {P : ℕ → α → Prop}
    (h1 : ∀ n, ∀ᶠ x in F, P n x) (h2 : ∃ N : ℕ, ∀ᶠ x in F, ∀ n, N ≤ n → P n x) : ∃ x, ∀ n, P n x := by
  obtain ⟨N, hN⟩ := h2
  have h3 : ∀ᶠ x in F, ∀ n ∈ Finset.range N, P n x := (Finset.range N).eventually_all.2 fun n _ => h1 n
  obtain ⟨x, hx1, hx2⟩ := (hN.and h3).exists
  refine ⟨x, fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact hx2 n (Finset.mem_range.2 h)
  · exact hx1 n h

theorem isCompact_tightSet [ProperSpace E] (B : ℝ) (hgt : ℕ → ℝ) (hpos : ∀ j, 0 < hgt j) :
    IsCompact ((bigSet (E := E) B)ᶜ ∩ ⋂ j : ℕ, (oscSet (hgt j) (1 / ((j : ℝ) + 1)))ᶜ) := by
  set S : Set C(unitInterval, E) := (bigSet (E := E) B)ᶜ ∩ ⋂ j : ℕ, (oscSet (hgt j) (1 / ((j : ℝ) + 1)))ᶜ
    with hS
  have memS : ∀ f : C(unitInterval, E), f ∈ S ↔ (∀ t, ‖f t‖ ≤ B) ∧
      ∀ j : ℕ, ∀ s t : unitInterval, |(s : ℝ) - t| ≤ hgt j → ‖f s - f t‖ ≤ 1 / ((j : ℝ) + 1) := by
    intro f
    simp only [hS, mem_inter_iff, mem_compl_iff, mem_iInter, bigSet, oscSet, mem_ofPred_eq, not_exists, not_and,
      not_lt]
  set T : Set (unitInterval → E) := {f | (∀ t, ‖f t‖ ≤ B) ∧
      ∀ j : ℕ, ∀ s t : unitInterval, |(s : ℝ) - t| ≤ hgt j → ‖f s - f t‖ ≤ 1 / ((j : ℝ) + 1)} with hT
  have hcont : ∀ f ∈ T, Continuous f := by
    intro f hf
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨hgt j, hpos j, fun a ha => ?_⟩
    rw [dist_eq_norm]
    refine (hf.2 j a b ?_).trans_lt hj
    rw [Subtype.dist_eq, Real.dist_eq] at ha
    exact ha.le
  have himg : ContinuousMap.toFun '' S = T := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (memS g).1 hg
    · intro hf
      exact ⟨⟨f, hcont f hf⟩, (memS ⟨f, hcont f hf⟩).2 hf, rfl⟩
  have hTc : IsClosed T := by
    have e : T = (⋂ t : unitInterval, {f : unitInterval → E | ‖f t‖ ≤ B}) ∩
        ⋂ j : ℕ, ⋂ s : unitInterval, ⋂ t : unitInterval, ⋂ (_ : |(s : ℝ) - t| ≤ hgt j),
          {f : unitInterval → E | ‖f s - f t‖ ≤ 1 / ((j : ℝ) + 1)} := by
      ext f; simp only [hT, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine (isClosed_iInter fun t => isClosed_le (continuous_apply t).norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_)
    exact isClosed_le ((continuous_apply s).sub (continuous_apply t)).norm continuous_const
  have hsub : T ⊆ Set.pi univ fun _ : unitInterval => Metric.closedBall (0 : E) B := by
    intro f hf t _
    simpa [Metric.mem_closedBall, dist_zero_right] using hf.1 t
  have hTk : IsCompact T :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : E) B).of_isClosed_subset hTc hsub
  refine ArzelaAscoli.isCompact_of_equicontinuous S (himg ▸ hTk) ?_
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [Metric.ball_mem_nhds p (hpos j)] with q hq
  intro f
  rw [dist_eq_norm]
  refine (((memS f).1 f.2).2 j p q ?_).trans_lt hj
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hq
  rw [abs_sub_comm]; exact hq.le

/-- **Tightness criterion in `C([0,1], E)`** (the "tightness criterion along every sequence" of G p. 26): a sequence of
finite measures is tight if the sup norms are bounded in probability and the oscillations are small, uniformly for large
`n`. -/
theorem isTightMeasureSet_of_osc [MeasurableSpace E] [ProperSpace E] (μ : ℕ → Measure C(unitInterval, E)) [∀ n, IsFiniteMeasure (μ n)]
    (hB : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → μ n (bigSet B) ≤ ε)
    (hosc : ∀ ε : ℝ≥0∞, 0 < ε → ∀ θ : ℝ, 0 < θ → ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ, ∀ n, N ≤ n → μ n (oscSet h θ) ≤ ε) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- one radius for every `n`
  obtain ⟨B, hBall⟩ : ∃ B : ℝ, ∀ n, μ n (bigSet B) ≤ ε / 2 := by
    obtain ⟨B₀, N, hN⟩ := hB (ε / 2) hε2
    refine exists_forall_of_eventually (F := atTop) (fun n => eventually_measure_bigSet_le (μ n) hε2) ⟨N, ?_⟩
    filter_upwards [eventually_ge_atTop B₀] with B hB n hn
    exact (measure_mono (bigSet_anti hB)).trans (hN n hn)
  -- one scale for every `n`, for each level `j`
  have hlev : ∀ j : ℕ, ∃ h : ℝ, 0 < h ∧ ∀ n, μ n (oscSet h (1 / ((j : ℝ) + 1))) ≤ ε * 2⁻¹ ^ (j + 2) := by
    intro j
    have hεj : 0 < ε * 2⁻¹ ^ (j + 2) := ENNReal.mul_pos hε.ne' (pow_ne_zero _ (by norm_num))
    have hθ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨h₀, hh₀, N, hN⟩ := hosc _ hεj _ hθ
    have h2 : ∃ N : ℕ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n, N ≤ n →
        0 < h ∧ μ n (oscSet h (1 / ((j : ℝ) + 1))) ≤ ε * 2⁻¹ ^ (j + 2) := by
      refine ⟨N, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh n hn
      exact ⟨hh.1, (measure_mono (oscSet_mono hh.2.le)).trans (hN n hn)⟩
    obtain ⟨h, hh⟩ := exists_forall_of_eventually (F := 𝓝[>] (0 : ℝ))
      (P := fun n h => 0 < h ∧ μ n (oscSet h (1 / ((j : ℝ) + 1))) ≤ ε * 2⁻¹ ^ (j + 2))
      (fun n => (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (eventually_measure_oscSet_le (μ n) hθ hεj)) h2
    exact ⟨h, (hh 0).1, fun n => (hh n).2⟩
  choose hgt hpos hgood using hlev
  refine ⟨_, isCompact_tightSet B hgt hpos, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [compl_inter, compl_compl, compl_iInter]
  simp only [compl_compl]
  calc μ n (bigSet B ∪ ⋃ j, oscSet (hgt j) (1 / ((j : ℝ) + 1)))
      ≤ μ n (bigSet B) + ∑' j, μ n (oscSet (hgt j) (1 / ((j : ℝ) + 1))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ ε / 2 + ∑' j : ℕ, ε * 2⁻¹ ^ (j + 2) := add_le_add (hBall n) (ENNReal.tsum_le_tsum fun j => hgood j n)
    _ = ε := by
        have h1 : ∑' j : ℕ, ε * 2⁻¹ ^ (j + 2) = ε / 2 := by
          rw [ENNReal.tsum_mul_left]
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          rw [div_eq_mul_inv]
          ring_nf
          rw [mul_assoc, show (2 : ℝ≥0∞)⁻¹ ^ 2 * 2 = 2⁻¹ by
            rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]]
        rw [h1, ENNReal.add_halves]

end Criterion

/-! ## Deterministic geometry on the good event (G p. 25–26) -/

section Det

/-- `|z⊥| ≤ dist(z, [0, e₁])`. -/
theorem norm_transv_le_infDist_tight (hd : 1 ≤ d) (z : Rd d) :
    ‖transv z‖ ≤ Metric.infDist z (segment ℝ (0 : Rd d) (e₁ d)) := by
  have hd0 : 0 < d := by omega
  rw [Metric.infDist_eq_iInf]
  have : Nonempty (segment ℝ (0 : Rd d) (e₁ d)) := ⟨⟨0, left_mem_segment ℝ _ _⟩⟩
  refine le_ciInf fun ⟨y, hy⟩ => ?_
  rw [segment_eq_image] at hy
  obtain ⟨a, -, rfl⟩ := hy
  simp only [smul_zero, zero_add]
  rw [dist_eq_norm]
  calc ‖transv z‖ = ‖transv (z - a • e₁ d)‖ := by
        rw [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd0, sub_zero]
    _ ≤ ‖z - a • e₁ d‖ := HigherDimLFPP.Lower.norm_transv_le hd0 _

theorem bddAbove_infDist_seg_tight (η : C(unitInterval, Rd d)) :
    BddAbove (range fun t : unitInterval => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) :=
  (isCompact_range ((Metric.continuous_infDist_pt _).comp η.continuous)).bddAbove

/-- `|η⊥(t)| ≤ M(η)`. -/
theorem norm_transv_le_maxDev (hd : 1 ≤ d) (η : C(unitInterval, Rd d)) (t : unitInterval) :
    ‖transv (η t)‖ ≤ STG.maxDev d η :=
  (norm_transv_le_infDist_tight hd _).trans (le_ciSup (bddAbove_infDist_seg_tight η) t)

theorem norm_hitVal_le_maxDev (hd : 1 ≤ d) (η : C(unitInterval, Rd d)) (s : ℝ) :
    ‖hitVal η s‖ ≤ STG.maxDev d η :=
  norm_transv_le_maxDev hd η _

theorem inner_transv_e₁ (hd : 1 ≤ d) (z : Rd d) : ⟪transv z, e₁ d⟫ = 0 := by
  rw [← horiz_eq_inner]; exact HigherDimLFPP.Lower.horiz_transv (by omega) z

theorem inner_hitVal_e₁ (hd : 1 ≤ d) (η : C(unitInterval, Rd d)) (s : ℝ) : ⟪hitVal η s, e₁ d⟫ = 0 :=
  inner_transv_e₁ hd _

variable {ρ : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {Δ' : ℝ}

theorem ApproxGeodRd.inner_zero (h : ApproxGeodRd d ρ η Δ') : ⟪η 0, e₁ d⟫ = 0 := by
  rw [h.zero, inner_zero_left]

theorem ApproxGeodRd.inner_one (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') : ⟪η 1, e₁ d⟫ = 1 := by
  rw [h.one, inner_e₁_self hd]

theorem ApproxGeodRd.chord (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') (s t : unitInterval) :
    ‖η s - η t‖ ≤ (1 + Δ') * |(s : ℝ) - t| + Δ' := by
  have := h.norm_sub_le hd t s
  linarith [mul_comm |(s : ℝ) - t| (1 + Δ')]

/-- The first-hit point: `η(t_s) = s e₁ + v_s` for `s ∈ [0,1]`. -/
theorem ApproxGeodRd.pathR_firstHit (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : pathR η (firstHit η s) = s • e₁ d + hitVal η s := by
  have hx := inner_firstHit_of_mem_Icc η h.inner_zero (h.inner_one hd) hs
  have e := HigherDimLFPP.Lower.horiz_add_transv (pathR η (firstHit η s))
  rw [horiz_eq_inner, hx] at e
  rw [hitVal]; exact e.symm

/-- **The oscillation bound on the good event** (G p. 26): for a `Δ'`-Euclidean geodesic with `M ≤ Kδ` whose dyadic
midpoint defects at the levels `n₀ ≤ n < N` are at most `δ 2^{-n/2}`,
`|X(t) - X(u)| ≤ δ⁻¹ (4Δ' + 2((1+Δ')(2^{-N} + 2Δ') + Δ')) + 2(2+√2) 2^{-n₀/2} + 2^{n₀} 2K |t - u|`, `X = (η - t e₁)/δ`. -/
theorem ApproxGeodRd.rescaled_osc_le (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') {δ K : ℝ} (hδ : 0 < δ)
    (hM : STG.maxDev d η ≤ K * δ) {n₀ N : ℕ} (hN : n₀ ≤ N)
    (hw : ∀ n, n₀ ≤ n → n < N → ∀ k < 2 ^ n, midDefect (hitVal η) n k ≤ δ * (Real.sqrt 2)⁻¹ ^ n)
    (t u : unitInterval) :
    ‖STG.rescaledPath d δ η t - STG.rescaledPath d δ η u‖ ≤
      δ⁻¹ * (4 * Δ' + 2 * ((1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') + Δ')) +
        2 * ((2 + Real.sqrt 2) * (Real.sqrt 2)⁻¹ ^ n₀) + 2 ^ n₀ * (2 * K) * |(t : ℝ) - u| := by
  have hd0 : 0 < d := by omega
  have hΔ0 := h.nonneg
  set v := hitVal η with hv
  set E : ℝ := (1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') + Δ' with hE
  -- the transverse parts
  have hT : ∀ t' : unitInterval, ‖transv (η t') - dyInterp v N t'‖ ≤ E :=
    norm_transv_sub_dyInterp_le hd0 η h.inner_zero.le (h.inner_one hd).ge (by linarith)
      (fun t => h.abs_inner_sub_le hd t) (h.chord hd) N
  have hG : ∀ t' : unitInterval, ‖dyInterp v N t' - dyInterp v n₀ t'‖ ≤
      (2 + Real.sqrt 2) * δ * (Real.sqrt 2)⁻¹ ^ n₀ := fun t' =>
    norm_dyInterp_sub_le_geom v hN hδ.le hw t'.2
  have hKδ : 0 ≤ K * δ := (GoodEvent.maxDev_nonneg η).trans hM
  have hLip : ‖dyInterp v n₀ t - dyInterp v n₀ u‖ ≤ 2 ^ n₀ * (2 * (K * δ)) * |(t : ℝ) - u| := by
    refine norm_dyInterp_sub_dyInterp_le v n₀ (fun k _ => ?_) t.2 u.2
    refine (_root_.norm_sub_le _ _).trans ?_
    have h1 := (norm_hitVal_le_maxDev hd η (((k + 1 : ℕ) : ℝ) / 2 ^ n₀)).trans hM
    have h2 := (norm_hitVal_le_maxDev hd η ((k : ℝ) / 2 ^ n₀)).trans hM
    linarith
  have htr : ‖transv (η t) - transv (η u)‖ ≤ 2 * E + 2 * ((2 + Real.sqrt 2) * δ * (Real.sqrt 2)⁻¹ ^ n₀) +
      2 ^ n₀ * (2 * (K * δ)) * |(t : ℝ) - u| := by
    have e : transv (η t) - transv (η u) = (transv (η t) - dyInterp v N t) + (dyInterp v N t - dyInterp v n₀ t) +
        (dyInterp v n₀ t - dyInterp v n₀ u) - (dyInterp v N u - dyInterp v n₀ u) -
        (transv (η u) - dyInterp v N u) := by abel
    rw [e]
    have := _root_.norm_sub_le ((transv (η t) - dyInterp v N t) + (dyInterp v N t - dyInterp v n₀ t) +
        (dyInterp v n₀ t - dyInterp v n₀ u) - (dyInterp v N u - dyInterp v n₀ u)) (transv (η u) - dyInterp v N u)
    have := _root_.norm_sub_le ((transv (η t) - dyInterp v N t) + (dyInterp v N t - dyInterp v n₀ t) +
        (dyInterp v n₀ t - dyInterp v n₀ u)) (dyInterp v N u - dyInterp v n₀ u)
    have := norm_add₃_le (a := transv (η t) - dyInterp v N t) (b := dyInterp v N t - dyInterp v n₀ t)
      (c := dyInterp v n₀ t - dyInterp v n₀ u)
    have := hT t; have := hT u; have := hG t; have := hG u
    linarith
  -- the longitudinal parts
  have hdec : ∀ t' : unitInterval, η t' - (t' : ℝ) • e₁ d = (horiz (η t') - t') • e₁ d + transv (η t') := by
    intro t'
    have := HigherDimLFPP.Lower.horiz_add_transv (η t')
    rw [sub_smul]
    nth_rewrite 1 [← this]
    abel
  have hlong : ∀ t' : unitInterval, ‖(horiz (η t') - t') • e₁ d‖ ≤ 2 * Δ' := by
    intro t'
    rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_eq_abs]
    exact h.abs_horiz_sub_le hd t'
  have hdiff : ‖(η t - (t : ℝ) • e₁ d) - (η u - (u : ℝ) • e₁ d)‖ ≤
      4 * Δ' + (2 * E + 2 * ((2 + Real.sqrt 2) * δ * (Real.sqrt 2)⁻¹ ^ n₀) +
        2 ^ n₀ * (2 * (K * δ)) * |(t : ℝ) - u|) := by
    rw [hdec t, hdec u]
    have e : (horiz (η t) - t) • e₁ d + transv (η t) - ((horiz (η u) - u) • e₁ d + transv (η u)) =
        (horiz (η t) - t) • e₁ d - (horiz (η u) - u) • e₁ d + (transv (η t) - transv (η u)) := by abel
    rw [e]
    have := norm_add_le ((horiz (η t) - t) • e₁ d - (horiz (η u) - u) • e₁ d) (transv (η t) - transv (η u))
    have := _root_.norm_sub_le ((horiz (η t) - t) • e₁ d) ((horiz (η u) - u) • e₁ d)
    have := hlong t; have := hlong u
    linarith
  have hres : STG.rescaledPath d δ η t - STG.rescaledPath d δ η u =
      δ⁻¹ • ((η t - (t : ℝ) • e₁ d) - (η u - (u : ℝ) • e₁ d)) := by
    change δ⁻¹ • (η t - (t : ℝ) • e₁ d) - δ⁻¹ • (η u - (u : ℝ) • e₁ d) = _
    rw [← smul_sub]
  rw [hres, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
  have hδi : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  calc δ⁻¹ * ‖(η t - (t : ℝ) • e₁ d) - (η u - (u : ℝ) • e₁ d)‖
      ≤ δ⁻¹ * (4 * Δ' + (2 * E + 2 * ((2 + Real.sqrt 2) * δ * (Real.sqrt 2)⁻¹ ^ n₀) +
        2 ^ n₀ * (2 * (K * δ)) * |(t : ℝ) - u|)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 hδ.le)
    _ = δ⁻¹ * (4 * Δ' + 2 * E) + 2 * ((2 + Real.sqrt 2) * (Real.sqrt 2)⁻¹ ^ n₀) * (δ⁻¹ * δ) +
        2 ^ n₀ * (2 * K) * |(t : ℝ) - u| * (δ⁻¹ * δ) := by ring
    _ = _ := by rw [hδi, mul_one, mul_one]

/-- **Transverse increments** (G p. 25, `|v_{s'} - v_s| ≤ C√(τΔ + Δ²)`): if `|s' - s| ≤ τ ≤ 1` and `Δ' ≤ τ/10⁶`, then
`|v_{s'} - v_s| ≤ τ/100`. -/
theorem ApproxGeodRd.norm_hitVal_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') {s s' τ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hss : |s' - s| ≤ τ) (hτ1 : τ ≤ 1)
    (hΔτ : Δ' ≤ τ / 10 ^ 6) : ‖hitVal η s' - hitVal η s‖ ≤ τ / 100 := by
  have hΔ0 := h.nonneg
  have hΔ1 := h.le
  have hsq := norm_hitVal_sub_sq_le (by omega) η h.inner_zero (h.inner_one hd) (by linarith : (0 : ℝ) ≤ 1 + Δ')
    (fun t => h.abs_inner_sub_le hd t) (h.chord hd) hs hs'
  set σ := |s' - s| with hσ
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have hσsq : (s' - s) ^ 2 = σ ^ 2 := (sq_abs _).symm
  rw [hσsq] at hsq
  have hτ0 : 0 ≤ τ := hσ0.trans hss
  have h1 : (1 + Δ') * (σ + 2 * (2 * Δ')) + Δ' ≤ σ + 7 * Δ' := by nlinarith
  have h0 : 0 ≤ (1 + Δ') * (σ + 2 * (2 * Δ')) + Δ' := by positivity
  have h2 : ((1 + Δ') * (σ + 2 * (2 * Δ')) + Δ') ^ 2 ≤ (σ + 7 * Δ') ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : ‖hitVal η s' - hitVal η s‖ ^ 2 ≤ (τ / 100) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- **One dyadic cell** (G p. 25–26): with `u = v_s`, `w = v_{s+τ/2}`, `v = v_{s+τ}` and `W = |w - (u+v)/2|`: if
`0 ≤ s`, `s + τ ≤ 1`, `0 < τ` and `Δ' ≤ τ/10⁶`, then `W ≤ τ/100`, `|v - u| ≤ τ`, the Euclidean triangle excess of
`a = s e₁ + u`, `z = (s+τ/2) e₁ + w`, `b = (s+τ) e₁ + v` is at least `W²/(4τ)`, and the `ρ`-triangle excess is `0`
(geodesicity and the constant-speed identity). -/
theorem ApproxGeodRd.cell (hd : 1 ≤ d) (h : ApproxGeodRd d ρ η Δ') {s τ : ℝ} (hs : 0 ≤ s) (hsτ : s + τ ≤ 1)
    (hτ : 0 < τ) (hΔτ : Δ' ≤ τ / 10 ^ 6) :
    ‖hitVal η (s + τ / 2) - (1 / 2 : ℝ) • (hitVal η s + hitVal η (s + τ))‖ ≤ τ / 100 ∧
    ‖hitVal η (s + τ) - hitVal η s‖ ≤ τ ∧
    ‖hitVal η (s + τ / 2) - (1 / 2 : ℝ) • (hitVal η s + hitVal η (s + τ))‖ ^ 2 / (4 * τ) ≤
      ‖(s • e₁ d + hitVal η s) - ((s + τ / 2) • e₁ d + hitVal η (s + τ / 2))‖ +
        ‖((s + τ / 2) • e₁ d + hitVal η (s + τ / 2)) - ((s + τ) • e₁ d + hitVal η (s + τ))‖ -
        ‖(s • e₁ d + hitVal η s) - ((s + τ) • e₁ d + hitVal η (s + τ))‖ ∧
    ρ (s • e₁ d + hitVal η s, (s + τ / 2) • e₁ d + hitVal η (s + τ / 2)) +
        ρ ((s + τ / 2) • e₁ d + hitVal η (s + τ / 2), (s + τ) • e₁ d + hitVal η (s + τ)) -
        ρ (s • e₁ d + hitVal η s, (s + τ) • e₁ d + hitVal η (s + τ)) = 0 := by
  have hτ1 : τ ≤ 1 := by linarith
  have m1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have m2 : s + τ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : s + τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hsτ⟩
  set u := hitVal η s with hu
  set w := hitVal η (s + τ / 2) with hw
  set v := hitVal η (s + τ) with hv
  have i12 : ‖w - u‖ ≤ τ / 100 :=
    h.norm_hitVal_sub_le hd m1 m2 (by rw [show s + τ / 2 - s = τ / 2 by ring, abs_of_pos (by linarith)]; linarith)
      hτ1 hΔτ
  have i23 : ‖v - w‖ ≤ τ / 100 := by
    refine h.norm_hitVal_sub_le hd m2 m3 ?_ hτ1 hΔτ
    rw [show s + τ - (s + τ / 2) = τ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have i13 : ‖v - u‖ ≤ τ / 100 :=
    h.norm_hitVal_sub_le hd m1 m3 (by rw [show s + τ - s = τ by ring, abs_of_pos hτ]) hτ1 hΔτ
  have hW : ‖w - (1 / 2 : ℝ) • (u + v)‖ ≤ τ / 100 := by
    have e : w - (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • (w - u) - (1 / 2 : ℝ) • (v - w) := by module
    rw [e]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨hW, i13.trans (by linarith), ?_, ?_⟩
  · -- Euclidean excess
    set A : Rd d := (τ / 2) • e₁ d + (w - u) with hA
    set B : Rd d := (τ / 2) • e₁ d + (v - w) with hB
    have hiu := inner_hitVal_e₁ hd η s
    have hiw := inner_hitVal_e₁ hd η (s + τ / 2)
    have hiv := inner_hitVal_e₁ hd η (s + τ)
    have he1 := inner_e₁_self hd
    have hD : ⟪A - B, e₁ d⟫ = 0 := by
      rw [hA, hB]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      rw [he1, ← hu, ← hw, ← hv] at *
      linarith
    have hS : ⟪A + B, e₁ d⟫ = τ := by
      rw [hA, hB]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      rw [he1, ← hu, ← hw, ← hv] at *
      linarith
    have hAn : ‖A‖ ≤ τ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hBn : ‖B‖ ≤ τ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have key := triangleExcess_lower_of_le (norm_e₁_eq hd) hD hS hτ hAn hBn
    have hAB : A - B = (2 : ℝ) • (w - (1 / 2 : ℝ) • (u + v)) := by rw [hA, hB]; module
    have h1 : ‖(s • e₁ d + u) - ((s + τ / 2) • e₁ d + w)‖ = ‖A‖ := by
      rw [← norm_neg]; congr 1; rw [hA]; module
    have h2 : ‖((s + τ / 2) • e₁ d + w) - ((s + τ) • e₁ d + v)‖ = ‖B‖ := by
      rw [← norm_neg]; congr 1; rw [hB]; module
    have h3 : ‖(s • e₁ d + u) - ((s + τ) • e₁ d + v)‖ = ‖A + B‖ := by
      rw [← norm_neg]; congr 1; rw [hA, hB]; module
    rw [h1, h2, h3]
    refine le_trans (le_of_eq ?_) key
    rw [hAB, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  · -- metric excess
    rw [← h.pathR_firstHit hd m1, ← h.pathR_firstHit hd m2, ← h.pathR_firstHit hd m3]
    have hm := firstHit_mono η h.inner_zero.le (h.inner_one hd).ge
    have t1 := firstHit_mem_Icc η h.inner_zero.le (h.inner_one hd).ge s
    have t2 := firstHit_mem_Icc η h.inner_zero.le (h.inner_one hd).ge (s + τ / 2)
    have t3 := firstHit_mem_Icc η h.inner_zero.le (h.inner_one hd).ge (s + τ)
    have o12 : firstHit η s ≤ firstHit η (s + τ / 2) := hm (by linarith)
    have o23 : firstHit η (s + τ / 2) ≤ firstHit η (s + τ) := hm (by linarith)
    rw [pathR_of_mem η t1, pathR_of_mem η t2, pathR_of_mem η t3, h.geod, h.geod, h.geod]
    simp only
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

end Det

/-! ## Markov's inequality and the shell arithmetic (G p. 26) -/

section Shell

/-- Markov in `L^q`: `μ{f ≥ a} ≤ (X/a)^q` if `∫ f^q ≤ X^q`. -/
theorem markov_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {q X a : ℝ} (hq : 0 < q) (hX : 0 ≤ X) (ha : 0 < a) (hint : ∫⁻ x, f x ^ q ∂μ ≤ ENNReal.ofReal X ^ q) :
    μ {x | ENNReal.ofReal a ≤ f x} ≤ ENNReal.ofReal ((X / a) ^ q) := by
  have hsub : {x | ENNReal.ofReal a ≤ f x} ⊆ {x | ENNReal.ofReal a ^ q ≤ f x ^ q} :=
    fun x hx => ENNReal.rpow_le_rpow hx hq.le
  have ha0 : ENNReal.ofReal a ^ q ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ha) ENNReal.ofReal_ne_top).ne'
  have hat : ENNReal.ofReal a ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  calc μ {x | ENNReal.ofReal a ≤ f x} ≤ μ {x | ENNReal.ofReal a ^ q ≤ f x ^ q} := measure_mono hsub
    _ ≤ (∫⁻ x, f x ^ q ∂μ) / ENNReal.ofReal a ^ q := meas_ge_le_lintegral_div (hf.pow_const q) ha0 hat
    _ ≤ ENNReal.ofReal X ^ q / ENNReal.ofReal a ^ q := by gcongr
    _ = ENNReal.ofReal ((X / a) ^ q) := by
        rw [← ENNReal.div_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_div_of_pos ha,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hX ha.le) hq.le]

/-- The substitution `τ = T¹⁶`, `ξ = e³` (so `δ = e²`, `√τ = T⁸`, `τ^{3/16} = T³`). -/
theorem shell_subst {ξ τ : ℝ} (hξ0 : 0 < ξ) (hτ0 : 0 < τ) :
    ∃ e T : ℝ, 0 < e ∧ 0 < T ∧ ξ = e ^ 3 ∧ ξ ^ ((2 : ℝ) / 3) = e ^ 2 ∧ τ = T ^ 16 ∧ Real.sqrt τ = T ^ 8 ∧
      τ ^ ((3 : ℝ) / 16) = T ^ 3 ∧ τ ^ ((3 : ℝ) / 4) = T ^ 12 ∧ τ ^ (-((1 : ℝ) / 16)) = T⁻¹ := by
  refine ⟨ξ ^ ((1 : ℝ) / 3), τ ^ ((1 : ℝ) / 16), Real.rpow_pos_of_pos hξ0 _, Real.rpow_pos_of_pos hτ0 _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  · rw [Real.rpow_neg hτ0.le]

/-- **The `U` shell** (G p. 26): with `R = m δ√τ`, `m ≥ 1`, `0 ≤ r ≤ 1/16`:
`C δ² τ^{3/4-r} / (R²/(16τ)) ≤ 48 C τ^{3/16} / m`. -/
theorem shell_U_le {ξ τ r C m : ℝ} (hξ0 : 0 < ξ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (_hr : 0 ≤ r) (hr' : r ≤ 1 / 16)
    (hC : 0 ≤ C) (hm : 1 ≤ m) :
    C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 * τ ^ ((3 : ℝ) / 4 - r) /
        ((m * (ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ)) ^ 2 / (16 * τ)) ≤ 48 * C * τ ^ ((3 : ℝ) / 16) / m := by
  obtain ⟨e, T, he, hT, -, hδ, hτ, hsq, h316, -, -⟩ := shell_subst hξ0 hτ0
  have hexp : τ ^ ((3 : ℝ) / 4 - r) ≤ τ ^ ((3 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
  have hm0 : 0 < m := by linarith
  rw [hδ, hsq, h316] at *
  rw [h316] at hexp
  have hT0 : 0 < T ^ 16 := by positivity
  set Y := τ ^ ((3 : ℝ) / 4 - r) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hτ0.le _
  rw [hτ]
  have e1 : C * (e ^ 2) ^ 2 * Y / ((m * (e ^ 2 * T ^ 8)) ^ 2 / (16 * T ^ 16)) = 16 * C * Y / m ^ 2 := by
    field_simp
  rw [e1, div_le_div_iff₀ (by positivity) hm0]
  have : 16 * C * Y * m ≤ 48 * C * T ^ 3 * m ^ 2 := by
    have h1 : C * Y ≤ C * T ^ 3 := mul_le_mul_of_nonneg_left hexp hC
    have h2 : m ≤ m ^ 2 := by nlinarith
    have h3 : 0 ≤ C * T ^ 3 := by positivity
    nlinarith
  linarith

/-- **The `V` shell** (G p. 26, using `ξ δ^{-3/2} = 1`): with `R = m δ√τ`, `m ≥ 1`, `0 ≤ r ≤ 1/16`, `ξ ≤ 1`:
`ξ C τ^{-r} (√(τR) + R √log(e/τ)) / (R²/(16τ)) ≤ 48 C τ^{3/16} / m`. -/
theorem shell_V_le {ξ τ r C m : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (_hr : 0 ≤ r)
    (hr' : r ≤ 1 / 16) (hC : 0 ≤ C) (hm : 1 ≤ m) :
    ξ * (C * τ ^ (-r) * (Real.sqrt (τ * (m * (ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ))) +
        m * (ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ) * Real.sqrt (Real.log (Real.exp 1 / τ)))) /
        ((m * (ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ)) ^ 2 / (16 * τ)) ≤ 48 * C * τ ^ ((3 : ℝ) / 16) / m := by
  obtain ⟨e, T, he, hT, hξe, hδ, hτ, hsq, h316, -, hneg⟩ := shell_subst hξ0 hτ0
  have hm0 : 0 < m := by linarith
  -- `X = τ^{-r} ≤ 1/T`
  have hX : τ ^ (-r) ≤ T⁻¹ := by
    rw [← hneg]; exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by linarith)
  have hX0 : 0 ≤ τ ^ (-r) := Real.rpow_nonneg hτ0.le _
  -- `√L ≤ √3 / T⁴`
  have hL := GoodEvent.mul_logE_le hτ0 hτ1
  have hL1 := GoodEvent.one_le_logE hτ0 hτ1
  set L := Real.log (Real.exp 1 / τ) with hLdef
  have hsL : Real.sqrt L * T ^ 4 ≤ 2 := by
    have h1 : L * T ^ 8 ≤ 3 := by
      rw [hsq, hτ] at hL
      have hT8 : 0 < T ^ 8 := by positivity
      nlinarith
    have h2 : (Real.sqrt L * T ^ 4) ^ 2 = L * T ^ 8 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L * T ^ 4 - 2)]
  have he1 : e ≤ 1 := by
    by_contra hc
    have : 1 < e ^ 3 := one_lt_pow₀ (lt_of_not_ge hc) (by norm_num)
    linarith
  have hT1 : T ≤ 1 := by
    by_contra hc
    have : 1 < T ^ 16 := one_lt_pow₀ (lt_of_not_ge hc) (by norm_num)
    linarith
  -- `√(τR) = √m e T¹²`
  have hsqR : Real.sqrt (τ * (m * (ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ))) = Real.sqrt m * (e * T ^ 12) := by
    rw [hδ, hsq, hτ, show T ^ 16 * (m * (e ^ 2 * T ^ 8)) = m * (e * T ^ 12) ^ 2 by ring,
      Real.sqrt_mul hm0.le, Real.sqrt_sq (by positivity)]
  have hsm : Real.sqrt m ≤ m := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [hsqR, hδ, hsq, h316, hξe]
  set X := τ ^ (-r) with hXdef
  rw [hτ]
  set S := Real.sqrt L with hS
  set sm := Real.sqrt m with hsmdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsm0 : 0 ≤ sm := Real.sqrt_nonneg _
  have e1 : e ^ 3 * (C * X * (sm * (e * T ^ 12) + m * (e ^ 2 * T ^ 8) * S)) /
      ((m * (e ^ 2 * T ^ 8)) ^ 2 / (16 * T ^ 16)) = 16 * C * X * (sm * T ^ 12 + m * e * T ^ 8 * S) / m ^ 2 := by
    field_simp
  rw [e1, div_le_div_iff₀ (by positivity) hm0]
  -- `X (sm T¹² + m e T⁸ S) ≤ 3 m T³`
  have hXT : X * T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hX hT.le
    rwa [inv_mul_cancel₀ hT.ne'] at this
  have k1 : sm * T ^ 12 ≤ m * T ^ 4 := by
    have : T ^ 12 ≤ T ^ 4 := pow_le_pow_of_le_one hT.le hT1 (by norm_num)
    nlinarith [pow_pos hT 12]
  have k2 : m * e * T ^ 8 * S ≤ 2 * m * T ^ 4 := by
    have h0 : 0 ≤ m * e * T ^ 4 := by positivity
    have e2 : m * e * T ^ 8 * S = (m * e * T ^ 4) * (S * T ^ 4) := by ring
    rw [e2]
    calc (m * e * T ^ 4) * (S * T ^ 4) ≤ (m * e * T ^ 4) * 2 := mul_le_mul_of_nonneg_left hsL h0
      _ = 2 * (m * T ^ 4) * e := by ring
      _ ≤ 2 * (m * T ^ 4) * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 2 * m * T ^ 4 := by ring
  have k3 : X * (sm * T ^ 12 + m * e * T ^ 8 * S) ≤ 3 * m * T ^ 3 := by
    have h1 : X * (sm * T ^ 12 + m * e * T ^ 8 * S) ≤ X * (3 * m * T ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0
    have h2 : X * (3 * m * T ^ 4) = 3 * m * T ^ 3 * (X * T) := by ring
    have h3 : 3 * m * T ^ 3 * (X * T) ≤ 3 * m * T ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left hXT (by positivity)
    linarith
  have k4 : 16 * C * X * (sm * T ^ 12 + m * e * T ^ 8 * S) * m ≤ 48 * C * T ^ 3 * m ^ 2 := by
    have e3 : 16 * C * X * (sm * T ^ 12 + m * e * T ^ 8 * S) * m =
        (16 * C * m) * (X * (sm * T ^ 12 + m * e * T ^ 8 * S)) := by ring
    rw [e3]
    calc (16 * C * m) * (X * (sm * T ^ 12 + m * e * T ^ 8 * S)) ≤ (16 * C * m) * (3 * m * T ^ 3) :=
          mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = 48 * C * T ^ 3 * m ^ 2 := by ring
  exact k4

/-- `(48 C τ^{3/16} / 2^j)^q ≤ (48C)^q τ^{12(d+1)} 2^{-j}` for `q = 64(d+1)`. -/
theorem shell_pow_le {τ C : ℝ} (hτ0 : 0 < τ) (hC : 0 ≤ C) (j : ℕ) :
    (48 * C * τ ^ ((3 : ℝ) / 16) / 2 ^ j) ^ (64 * ((d : ℝ) + 1)) ≤
      (48 * C) ^ (64 * ((d : ℝ) + 1)) * τ ^ (12 * (d + 1)) * (2 : ℝ)⁻¹ ^ j := by
  have hq : (0 : ℝ) ≤ 64 * ((d : ℝ) + 1) := by positivity
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hτ0.le, ← inv_pow]
  have e1 : τ ^ ((3 : ℝ) / 16 * (64 * ((d : ℝ) + 1))) = τ ^ (12 * (d + 1)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [e1]
  have h2 : ((2 : ℝ)⁻¹ ^ j) ^ (64 * ((d : ℝ) + 1)) ≤ (2 : ℝ)⁻¹ ^ j := by
    have h0 : 0 < (2 : ℝ)⁻¹ ^ j := by positivity
    have h1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ((2 : ℝ)⁻¹ ^ j) ^ (64 * ((d : ℝ) + 1)) ≤ ((2 : ℝ)⁻¹ ^ j) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1 (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
      _ = _ := Real.rpow_one _
  have h3 : 0 ≤ (48 * C) ^ (64 * ((d : ℝ) + 1)) * τ ^ (12 * (d + 1)) := by positivity
  exact mul_le_mul_of_nonneg_left h2 h3

end Shell

/-! ## Lemma 8.1's output at one `ξ` (with `q = 64(d+1)`, `η = 1/8`) -/

section L81

/-- The triple inequality of Lemma 8.1 at `(τ, s, R)` for the field value `g`, with `η = 1/8`. -/
def TripleIneq (d : ℕ) (K ξ : ℝ) (D : DistRd d → ContMetric d) (U V : DistRd d → ℝ≥0∞) (τ s R : ℝ)
    (g : DistRd d) : Prop :=
  ∀ u w v : Rd d, ⟪u, e₁ d⟫ = 0 → ⟪w, e₁ d⟫ = 0 → ⟪v, e₁ d⟫ = 0 →
    ‖u‖ ≤ K * ξ ^ ((2 : ℝ) / 3) → ‖w‖ ≤ K * ξ ^ ((2 : ℝ) / 3) → ‖v‖ ≤ K * ξ ^ ((2 : ℝ) / 3) →
    ‖v - u‖ ≤ τ → ‖w - (1 / 2 : ℝ) • (u + v)‖ ≤ 2 * R →
    ENNReal.ofReal
        ((‖(s • e₁ d + u) - ((s + τ / 2) • e₁ d + w)‖ + ‖((s + τ / 2) • e₁ d + w) - ((s + τ) • e₁ d + v)‖ -
            ‖(s • e₁ d + u) - ((s + τ) • e₁ d + v)‖ - 1 / 8 * R ^ 2 / τ) -
          ((rho D g).1 (s • e₁ d + u, (s + τ / 2) • e₁ d + w) +
            (rho D g).1 ((s + τ / 2) • e₁ d + w, (s + τ) • e₁ d + v) -
            (rho D g).1 (s • e₁ d + u, (s + τ) • e₁ d + v))) ≤
      U g + ENNReal.ofReal ξ * V g

/-- Lemma 8.1's conclusion at one `ξ` and one `D`, for the chosen families `U τ s R`, `V τ s R`. -/
def L81Out (d : ℕ) (K C ξ : ℝ) (D : DistRd d → ContMetric d) (U V : ℝ → ℝ → ℝ → DistRd d → ℝ≥0∞) : Prop :=
  ∀ τ s R : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ s → s ≤ 1 - τ → ξ ^ ((2 : ℝ) / 3) * Real.sqrt τ ≤ R → R ≤ τ / 100 →
    Measurable (U τ s R) ∧ Measurable (V τ s R) ∧
    ∫⁻ g, U τ s R g ^ (64 * ((d : ℝ) + 1)) ∂(normLGFLaw d) ≤
      ENNReal.ofReal (C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 * τ ^ ((3 : ℝ) / 4 - 4 * d / (64 * ((d : ℝ) + 1)))) ^
        (64 * ((d : ℝ) + 1)) ∧
    ∫⁻ g, V τ s R g ^ (64 * ((d : ℝ) + 1)) ∂(normLGFLaw d) ≤
      ENNReal.ofReal (C * τ ^ (-(4 * d / (64 * ((d : ℝ) + 1)))) *
        (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ)))) ^ (64 * ((d : ℝ) + 1)) ∧
    ∀ᵐ g ∂(normLGFLaw d), TripleIneq d K ξ D (U τ s R) (V τ s R) τ s R g

theorem ofReal_rpow_mono_const {C C' x q : ℝ} (hCC : C ≤ C') (hx : 0 ≤ x) (hq : 0 ≤ q) :
    ENNReal.ofReal (C * x) ^ q ≤ ENNReal.ofReal (C' * x) ^ q :=
  ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC hx)) hq

/-- From the named hypothesis `Lemma81Stmt d` (with `q = 64(d+1)`, `η = 1/8`): a window and a constant `C ≥ 0`. -/
theorem exists_L81Out (h81 : Lemma81Stmt d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∃ U V : ℝ → ℝ → ℝ → DistRd d → ℝ≥0∞, L81Out d K C ξ D U V := by
  obtain ⟨ξ₃, C, hξ₃, H⟩ := h81 K hK (64 * ((d : ℝ) + 1)) le_rfl (1 / 8) (by norm_num)
  refine ⟨ξ₃, max C 0, hξ₃, le_max_right _ _, fun ξ hξ D hD => ?_⟩
  have H' := H ξ hξ D hD
  choose! U V hUm hVm hU hV hae using H'
  have hq : (0 : ℝ) ≤ 64 * ((d : ℝ) + 1) := by positivity
  refine ⟨U, V, fun τ s R h1 h2 h3 h4 h5 h6 => ⟨hUm τ s R h1 h2 h3 h4 h5 h6, hVm τ s R h1 h2 h3 h4 h5 h6, ?_, ?_,
    hae τ s R h1 h2 h3 h4 h5 h6⟩⟩
  · refine (hU τ s R h1 h2 h3 h4 h5 h6).trans ?_
    rw [mul_assoc, mul_assoc (max C 0)]
    exact ofReal_rpow_mono_const (le_max_left _ _) (by positivity) hq
  · refine (hV τ s R h1 h2 h3 h4 h5 h6).trans ?_
    have hR : 0 ≤ R := le_trans (mul_nonneg (Real.rpow_nonneg hξ.1.le _) (Real.sqrt_nonneg _)) h5
    rw [mul_assoc, mul_assoc (max C 0)]
    exact ofReal_rpow_mono_const (le_max_left _ _) (by positivity) hq

end L81

/-! ## One dyadic cell: `P[W_{s,τ} > δ√τ, G, M ≤ Kδ] ≤ C τ^{12(d+1)}` (G p. 26) -/

section CellProb

theorem sqrt_inv_two_pow (n : ℕ) : (Real.sqrt 2)⁻¹ ^ n = Real.sqrt ((2 : ℝ)⁻¹ ^ n) := by
  have h : ((2 : ℝ)⁻¹ ^ n) = ((Real.sqrt 2)⁻¹ ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num)]
  rw [h, Real.sqrt_sq (by positivity)]

theorem ennreal_ofReal_mul_inv_two_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ENNReal.ofReal (x * (2 : ℝ)⁻¹ ^ j) = ENNReal.ofReal x * 2⁻¹ ^ j := by
  rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **One cell** (G p. 26, shells `R_j = 2^j δ√τ`, Markov on Lemma 8.1's `U`, `V`): for `τ = 2^{-n}`, `s = k 2^{-n}`
and `Δ' ≤ τ/10⁶`, the event that `η` is a geodesic, `Δ ≤ Δ'`, `M ≤ Kδ` and the midpoint defect `W_{s,τ}` exceeds
`δ√τ` has probability at most `4 (48C)^q τ^{12(d+1)}` (`q = 64(d+1)`). -/
theorem cell_prob (hd : 2 ≤ d) {ξ K C Δ' : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hC : 0 ≤ C)
    {D : DistRd d → ContMetric d} {U V : ℝ → ℝ → ℝ → DistRd d → ℝ≥0∞} (hL : L81Out d K C ξ D U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : Ω → C(unitInterval, Rd d)) {n k : ℕ} (hk : k < 2 ^ n)
    (hΔ0 : 0 ≤ Δ') (hΔ1 : Δ' ≤ 1 / 100) (hΔτ : Δ' ≤ (2 : ℝ)⁻¹ ^ n / 10 ^ 6) :
    P {ω | IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
        supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
        STG.maxDev d (η ω) ≤ K * ξ ^ ((2 : ℝ) / 3) ∧
        ξ ^ ((2 : ℝ) / 3) * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ω)) n k} ≤
      ENNReal.ofReal (4 * ((48 * C) ^ (64 * ((d : ℝ) + 1)) * ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1)))) := by
  have hd1 : 1 ≤ d := by omega
  set q : ℝ := 64 * ((d : ℝ) + 1) with hqdef
  have hq : 0 < q := by positivity
  set τ : ℝ := (2 : ℝ)⁻¹ ^ n with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hτinv : τ = 1 / 2 ^ n := by rw [hτdef, inv_pow, one_div]
  set s : ℝ := (k : ℝ) / 2 ^ n with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsτ : s + τ ≤ 1 := by
    rw [hsdef, hτinv, ← add_div, div_le_one hp]
    have : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
    linarith
  have hp1 : ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (n + 1) = s + τ / 2 := by
    rw [hsdef, hτinv]; push_cast; rw [pow_succ]; field_simp
  have hp2 : ((k + 1 : ℕ) : ℝ) / 2 ^ n = s + τ := by
    rw [hsdef, hτinv]; push_cast; field_simp
  have hmid : ∀ η' : C(unitInterval, Rd d), midDefect (hitVal η') n k =
      ‖hitVal η' (s + τ / 2) - (1 / 2 : ℝ) • (hitVal η' s + hitVal η' (s + τ))‖ := by
    intro η'; unfold midDefect; rw [hp1, hp2]
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  have hR₀ : 0 < δ * Real.sqrt τ := mul_pos hδ0 (Real.sqrt_pos.2 hτ0)
  set R : ℕ → ℝ := fun j => 2 ^ j * (δ * Real.sqrt τ) with hRdef
  have hRpos : ∀ j, 0 < R j := fun j => by positivity
  set a : ℕ → ℝ := fun j => R j ^ 2 / (16 * τ) with hadef
  have hapos : ∀ j, 0 < a j := fun j => by have := hRpos j; positivity
  set S : ℕ → Set (DistRd d) := fun j => {g | R j ≤ τ / 100 ∧
      (ENNReal.ofReal (a j) ≤ U τ s (R j) g ∨ ENNReal.ofReal (a j) ≤ ENNReal.ofReal ξ * V τ s (R j) g ∨
        ¬ TripleIneq d K ξ D (U τ s (R j)) (V τ s (R j)) τ s (R j) g)} with hSdef
  -- the event is covered by the shells
  have hsub : {ω | IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
      supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
      STG.maxDev d (η ω) ≤ K * δ ∧ δ * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ω)) n k} ⊆
      ⋃ j, h ⁻¹' S j := by
    rintro ω ⟨hgeo, hΔ, hM, hW⟩
    have A := approxGeod_of_good hgeo hΔ0 hΔ1 hΔ
    obtain ⟨cW, cvu, cex, cρ⟩ := A.cell hd1 hs0 hsτ hτ0 hΔτ
    rw [hmid, sqrt_inv_two_pow, ← hτdef] at hW
    set W := ‖hitVal (η ω) (s + τ / 2) - (1 / 2 : ℝ) • (hitVal (η ω) s + hitVal (η ω) (s + τ))‖ with hWdef
    have hx : 1 ≤ W / (δ * Real.sqrt τ) := by rw [le_div_iff₀ hR₀]; linarith
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hx one_lt_two
    have hRjW : R j ≤ W := by
      have := (le_div_iff₀ hR₀).1 hj1; simpa [hRdef] using this
    have hWRj : W < 2 * R j := by
      have := (div_lt_iff₀ hR₀).1 hj2
      simp only [hRdef]; rw [pow_succ] at this; linarith
    refine mem_iUnion.2 ⟨j, hRjW.trans cW, ?_⟩
    by_contra hcon
    simp only [not_or, not_le, not_not] at hcon
    obtain ⟨hU', hV', hG⟩ := hcon
    have key := hG (hitVal (η ω) s) (hitVal (η ω) (s + τ / 2)) (hitVal (η ω) (s + τ))
      (inner_hitVal_e₁ hd1 _ _) (inner_hitVal_e₁ hd1 _ _) (inner_hitVal_e₁ hd1 _ _)
      ((norm_hitVal_le_maxDev hd1 _ _).trans hM) ((norm_hitVal_le_maxDev hd1 _ _).trans hM)
      ((norm_hitVal_le_maxDev hd1 _ _).trans hM) cvu hWRj.le
    rw [cρ] at key
    have hex : a j + a j ≤ ‖(s • e₁ d + hitVal (η ω) s) - ((s + τ / 2) • e₁ d + hitVal (η ω) (s + τ / 2))‖ +
        ‖((s + τ / 2) • e₁ d + hitVal (η ω) (s + τ / 2)) - ((s + τ) • e₁ d + hitVal (η ω) (s + τ))‖ -
        ‖(s • e₁ d + hitVal (η ω) s) - ((s + τ) • e₁ d + hitVal (η ω) (s + τ))‖ - 1 / 8 * R j ^ 2 / τ - 0 := by
      have h1 : R j ^ 2 / (4 * τ) ≤ W ^ 2 / (4 * τ) := by
        gcongr
      have h2 : a j + a j + 1 / 8 * R j ^ 2 / τ = R j ^ 2 / (4 * τ) := by
        simp only [hadef]; field_simp; ring
      linarith
    have hlt : U τ s (R j) (h ω) + ENNReal.ofReal ξ * V τ s (R j) (h ω) <
        ENNReal.ofReal (a j) + ENNReal.ofReal (a j) := ENNReal.add_lt_add hU' hV'
    have hle : ENNReal.ofReal (a j) + ENNReal.ofReal (a j) ≤
        U τ s (R j) (h ω) + ENNReal.ofReal ξ * V τ s (R j) (h ω) := by
      refine le_trans ?_ key
      rw [← ENNReal.ofReal_add (hapos j).le (hapos j).le]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    exact absurd hle (not_le.2 hlt)
  -- each shell
  set x : ℝ := (48 * C) ^ q * τ ^ (12 * (d + 1)) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hshell : ∀ j, normLGFLaw d (S j) ≤ 2 * ENNReal.ofReal x * 2⁻¹ ^ j := by
    intro j
    by_cases hRj : R j ≤ τ / 100
    · have hR0j : δ * Real.sqrt τ ≤ R j := le_mul_of_one_le_left hR₀.le (one_le_pow₀ one_le_two)
      obtain ⟨hUm, hVm, hUq, hVq, hae⟩ := hL τ s (R j) hτ0 hτ1 hs0 (by linarith) hR0j hRj
      have hS : S j ⊆ {g | ENNReal.ofReal (a j) ≤ U τ s (R j) g} ∪
          {g | ENNReal.ofReal (a j) ≤ ENNReal.ofReal ξ * V τ s (R j) g} ∪
          {g | ¬ TripleIneq d K ξ D (U τ s (R j)) (V τ s (R j)) τ s (R j) g} := by
        rintro g ⟨-, hg | hg | hg⟩
        · exact Or.inl (Or.inl hg)
        · exact Or.inl (Or.inr hg)
        · exact Or.inr hg
      have hnull : normLGFLaw d {g | ¬ TripleIneq d K ξ D (U τ s (R j)) (V τ s (R j)) τ s (R j) g} = 0 :=
        ae_iff.1 hae
      have hr0 : (0 : ℝ) ≤ 4 * d / q := by positivity
      have hr1 : 4 * (d : ℝ) / q ≤ 1 / 16 := by
        rw [hqdef, div_le_iff₀ hq]; nlinarith
      have hm : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      have hbase : 0 ≤ 48 * C * τ ^ ((3 : ℝ) / 16) / 2 ^ j := by positivity
      -- the `U` part
      have hUpart : normLGFLaw d {g | ENNReal.ofReal (a j) ≤ U τ s (R j) g} ≤ ENNReal.ofReal x * 2⁻¹ ^ j := by
        refine (markov_rpow hUm.aemeasurable hq (by positivity) (hapos j) hUq).trans ?_
        rw [← ennreal_ofReal_mul_inv_two_pow hx0]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by have := hapos j; positivity)
          (shell_U_le hξ0 hτ0 hτ1 hr0 hr1 hC hm) hq.le).trans ?_)
        exact shell_pow_le hτ0 hC j
      -- the `V` part
      have hVpart : normLGFLaw d {g | ENNReal.ofReal (a j) ≤ ENNReal.ofReal ξ * V τ s (R j) g} ≤
          ENNReal.ofReal x * 2⁻¹ ^ j := by
        have hY0 : 0 ≤ C * τ ^ (-(4 * d / q)) *
            (Real.sqrt (τ * R j) + R j * Real.sqrt (Real.log (Real.exp 1 / τ))) := by
          have := hRpos j; positivity
        have hint : ∫⁻ g, (ENNReal.ofReal ξ * V τ s (R j) g) ^ q ∂(normLGFLaw d) ≤
            ENNReal.ofReal (ξ * (C * τ ^ (-(4 * d / q)) *
              (Real.sqrt (τ * R j) + R j * Real.sqrt (Real.log (Real.exp 1 / τ))))) ^ q := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          rw [lintegral_const_mul _ (hVm.pow_const q), ENNReal.ofReal_mul hξ0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          gcongr
        refine (markov_rpow ((hVm.const_mul _).aemeasurable) hq (by positivity) (hapos j) hint).trans ?_
        rw [← ennreal_ofReal_mul_inv_two_pow hx0]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by have := hapos j; positivity)
          (shell_V_le hξ0 hξ1 hτ0 hτ1 hr0 hr1 hC hm) hq.le).trans ?_)
        exact shell_pow_le hτ0 hC j
      calc normLGFLaw d (S j) ≤ normLGFLaw d ({g | ENNReal.ofReal (a j) ≤ U τ s (R j) g} ∪
            {g | ENNReal.ofReal (a j) ≤ ENNReal.ofReal ξ * V τ s (R j) g} ∪
            {g | ¬ TripleIneq d K ξ D (U τ s (R j)) (V τ s (R j)) τ s (R j) g}) := measure_mono hS
        _ ≤ normLGFLaw d {g | ENNReal.ofReal (a j) ≤ U τ s (R j) g} +
            normLGFLaw d {g | ENNReal.ofReal (a j) ≤ ENNReal.ofReal ξ * V τ s (R j) g} +
            normLGFLaw d {g | ¬ TripleIneq d K ξ D (U τ s (R j)) (V τ s (R j)) τ s (R j) g} :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ ENNReal.ofReal x * 2⁻¹ ^ j + ENNReal.ofReal x * 2⁻¹ ^ j + 0 := by
          rw [hnull]; exact add_le_add (add_le_add hUpart hVpart) le_rfl
        _ = 2 * ENNReal.ofReal x * 2⁻¹ ^ j := by ring
    · have : S j = ∅ := by
        ext g; simp only [hSdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h' => absurd h' hRj
      rw [this, measure_empty]; exact zero_le
  clear_value x
  calc _ ≤ P (⋃ j, h ⁻¹' S j) := measure_mono hsub
    _ ≤ ∑' j, P (h ⁻¹' S j) := measure_iUnion_le _
    _ ≤ ∑' j, normLGFLaw d (S j) := ENNReal.tsum_le_tsum fun j => l9b_preimage_le_normLGFLaw hd hh _
    _ ≤ ∑' j : ℕ, 2 * ENNReal.ofReal x * 2⁻¹ ^ j := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (4 * x) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          show (4 : ℝ) * x = 2 * (2 * x) by ring, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

end CellProb

/-! ## All cells at the levels `n₀ ≤ n < N` (G p. 26: `≤ C 2^{-κ n₀}`) -/

section Levels

theorem two_pow_mul_inv_two_pow_le (n : ℕ) :
    (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1)) ≤ (2 : ℝ)⁻¹ ^ n := by
  have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have h1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1)) ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 :=
    pow_le_pow_of_le_one h0 h1 (by omega)
  have h3 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ 2 = (2 : ℝ)⁻¹ ^ n := by
    rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  calc (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1)) ≤ (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := h3

/-- **The dyadic union bound** (G p. 26): the event that `η` is a geodesic, `Δ ≤ Δ'`, `M ≤ Kδ` and some midpoint
defect at a level `n₀ ≤ n < N` exceeds `δ 2^{-n/2}` has probability at most `8 (48C)^q 2^{-n₀}`, provided
`Δ' ≤ 2^{-N}/10⁶`. -/
theorem levels_prob (hd : 2 ≤ d) {ξ K C Δ' : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hC : 0 ≤ C)
    {D : DistRd d → ContMetric d} {U V : ℝ → ℝ → ℝ → DistRd d → ℝ≥0∞} (hL : L81Out d K C ξ D U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : Ω → C(unitInterval, Rd d)) (n₀ N : ℕ)
    (hΔ0 : 0 ≤ Δ') (hΔ1 : Δ' ≤ 1 / 100) (hΔN : Δ' ≤ (2 : ℝ)⁻¹ ^ N / 10 ^ 6) :
    P {ω | IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
        supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
        STG.maxDev d (η ω) ≤ K * ξ ^ ((2 : ℝ) / 3) ∧
        ∃ n, n₀ ≤ n ∧ n < N ∧ ∃ k < 2 ^ n,
          ξ ^ ((2 : ℝ) / 3) * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ω)) n k} ≤
      ENNReal.ofReal (8 * (48 * C) ^ (64 * ((d : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ n₀) := by
  set c : ℝ := (48 * C) ^ (64 * ((d : ℝ) + 1)) with hc
  have hc0 : 0 ≤ c := by positivity
  set B : ℕ → ℕ → Set Ω := fun n k => {ω | IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
      supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
      STG.maxDev d (η ω) ≤ K * ξ ^ ((2 : ℝ) / 3) ∧
      ξ ^ ((2 : ℝ) / 3) * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ω)) n k} with hB
  have hsub : {ω | IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
        supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
        STG.maxDev d (η ω) ≤ K * ξ ^ ((2 : ℝ) / 3) ∧
        ∃ n, n₀ ≤ n ∧ n < N ∧ ∃ k < 2 ^ n,
          ξ ^ ((2 : ℝ) / 3) * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ω)) n k} ⊆
      ⋃ n ∈ Finset.Ico n₀ N, ⋃ k ∈ Finset.range (2 ^ n), B n k := by
    rintro ω ⟨h1, h2, h3, n, hn₀, hnN, k, hk, h4⟩
    simp only [mem_iUnion, Finset.mem_Ico, Finset.mem_range, exists_prop]
    exact ⟨n, ⟨hn₀, hnN⟩, k, hk, h1, h2, h3, h4⟩
  have hcell : ∀ n ∈ Finset.Ico n₀ N, ∀ k ∈ Finset.range (2 ^ n),
      P (B n k) ≤ ENNReal.ofReal (4 * c * ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1))) := by
    intro n hn k hk
    have hnN : n ≤ N := (Finset.mem_Ico.1 hn).2.le
    have hΔτ : Δ' ≤ (2 : ℝ)⁻¹ ^ n / 10 ^ 6 := hΔN.trans
      (div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN) (by norm_num))
    have := cell_prob hd hξ0 hξ1 hC hL P h hh η (Finset.mem_range.1 hk) hΔ0 hΔ1 hΔτ
    simpa [hB, mul_assoc] using this
  calc _ ≤ P (⋃ n ∈ Finset.Ico n₀ N, ⋃ k ∈ Finset.range (2 ^ n), B n k) := measure_mono hsub
    _ ≤ ∑ n ∈ Finset.Ico n₀ N, P (⋃ k ∈ Finset.range (2 ^ n), B n k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.Ico n₀ N, ∑ k ∈ Finset.range (2 ^ n), P (B n k) :=
        Finset.sum_le_sum fun n _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.Ico n₀ N, ∑ k ∈ Finset.range (2 ^ n),
          ENNReal.ofReal (4 * c * ((2 : ℝ)⁻¹ ^ n) ^ (12 * (d + 1))) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun k hk => hcell n hn k hk
    _ ≤ ∑ n ∈ Finset.Ico n₀ N, ENNReal.ofReal (4 * c * (2 : ℝ)⁻¹ ^ n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have := two_pow_mul_inv_two_pow_le (d := d) n
        have h4c : 0 ≤ 4 * c := by positivity
        nlinarith
    _ = ENNReal.ofReal (∑ n ∈ Finset.Ico n₀ N, 4 * c * (2 : ℝ)⁻¹ ^ n) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity).symm
    _ ≤ ENNReal.ofReal (8 * c * (2 : ℝ)⁻¹ ^ n₀) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hg := geom_sum_Ico_le_of_lt_one (m := n₀) (n := N) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
        have e : (2 : ℝ)⁻¹ ^ n₀ / (1 - 2⁻¹) = 2 * (2 : ℝ)⁻¹ ^ n₀ := by field_simp; norm_num
        rw [e] at hg
        have h4c : 0 ≤ 4 * c := by positivity
        nlinarith

end Levels

/-! ## Helpers: the substitution `ξ = z¹⁸`, the level `N(ξ)`, measurable versions -/

section Helpers

/-- `ξ log(e/ξ) ≤ 19 ξ^{17/18}`, written with `ξ = z¹⁸`. -/
theorem z_log_le {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : z ^ 18 * Real.log (Real.exp 1 / z ^ 18) ≤ 19 * z ^ 17 := by
  have hL : Real.log (Real.exp 1 / z ^ 18) = 1 + 18 * Real.log z⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_inv]; push_cast; ring
  have hlog : Real.log z⁻¹ ≤ z⁻¹ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [hL]
  have h1 : z ^ 18 * (18 * Real.log z⁻¹) ≤ z ^ 18 * (18 * z⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : z ^ 18 * (18 * z⁻¹) = 18 * z ^ 17 := by field_simp
  have h3 : z ^ 18 ≤ z ^ 17 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
  nlinarith

/-- The level `N`: `z¹⁶ ≤ 2^{-N} < 2 z¹⁶`, and every `n₀` with `z¹⁶ ≤ 2^{-n₀}` is `≤ N` (G: `τ_N ∈ [τ_*, 2τ_*)`,
`τ_* = δ^{4/3} = z¹⁶`). -/
theorem exists_level {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ N : ℕ, z ^ 16 ≤ (2 : ℝ)⁻¹ ^ N ∧ (2 : ℝ)⁻¹ ^ N < 2 * z ^ 16 ∧
      ∀ n₀ : ℕ, z ^ 16 ≤ (2 : ℝ)⁻¹ ^ n₀ → n₀ ≤ N := by
  have hz16 : 0 < z ^ 16 := by positivity
  have hx : 1 ≤ (z ^ 16)⁻¹ := one_le_inv₀ hz16 |>.2 (pow_le_one₀ hz.le hz1)
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hx one_lt_two
  refine ⟨N, ?_, ?_, fun n₀ hn₀ => ?_⟩
  · rw [inv_pow, le_inv_comm₀ hz16 (by positivity)]; exact hN1
  · have h3 := (inv_lt_iff_one_lt_mul₀ hz16).1 hN2
    rw [inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have e : (2 : ℝ) ^ (N + 1) * z ^ 16 = 2 * z ^ 16 * 2 ^ N := by ring
    linarith
  · rw [inv_pow, le_inv_comm₀ hz16 (by positivity)] at hn₀
    have : (2 : ℝ) ^ n₀ < 2 ^ (N + 1) := hn₀.trans_lt hN2
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega

theorem rescaledPath_eq (s : ℝ) (η : C(unitInterval, Rd d)) :
    STG.rescaledPath d s η =
      s⁻¹ • (η - (⟨fun t : unitInterval => (t : ℝ) • e₁ d, by fun_prop⟩ : C(unitInterval, Rd d))) := by
  ext t; simp [STG.rescaledPath, smul_sub]

theorem continuous_rescaledPath (s : ℝ) : Continuous (STG.rescaledPath d s) := by
  have : STG.rescaledPath d s = fun η =>
      s⁻¹ • (η - (⟨fun t : unitInterval => (t : ℝ) • e₁ d, by fun_prop⟩ : C(unitInterval, Rd d))) :=
    funext (rescaledPath_eq s)
  rw [this]
  exact ((continuous_id (X := C(unitInterval, Rd d))).sub continuous_const).const_smul s⁻¹

/-- A.s. geodesic families agree a.s. with a measurable one (`exists_measurable_geodFamily`, G2-P7f). -/
theorem exists_measurable_ae_eq (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) (η : Ω → C(unitInterval, Rd d))
    (hη : ∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) :
    ∃ η' : Ω → C(unitInterval, Rd d), Measurable η' ∧ η =ᵐ[P] η' := by
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodFamily hd
  refine ⟨fun ω => sel (D (h ω)).1, hselm.comp (measurable_subtype_coe.comp (hD.measurable.comp hh.1.measurable)),
    ?_⟩
  filter_upwards [hsel ξ hξ D hD P h hh, hη] with ω hω hω'
  exact hω.2 _ hω'

/-- `μ.map f S ≤ μ (f⁻¹ S)` for measurable `S` and a.e.-measurable `f`. -/
theorem map_apply_le_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {f : α → β}
    (hf : AEMeasurable f μ) {S : Set β} (hS : MeasurableSet S) : μ.map f S ≤ μ (f ⁻¹' S) :=
  (Measure.map_apply_of_aemeasurable hf hS).le

/-- `0 < ε` in `ℝ≥0∞` has a positive real below it. -/
theorem exists_real_le_of_pos {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
  obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact ⟨r, ENNReal.ofReal_pos.1 h1, h2.le⟩

/-- **Scalar height tightness** (G p. 26, "choose K from scalar height tightness"; Markov on (1.6) with `p = 1`):
`P[M > Kδ] ≤ C_B/K`. -/
theorem maxDev_markov (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ξ < xiCrit d →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) → ∀ K : ℝ, 0 < K →
        P {ω | K * ξ ^ ((2 : ℝ) / 3) < STG.maxDev d (η ω)} ≤ ENNReal.ofReal (max C 0 / K) := by
  obtain ⟨C, ξ₁, hξ₁, H⟩ := theoremB_moment hd h72 h74 1 one_pos
  refine ⟨C, ξ₁, hξ₁, fun ξ hξ hξc D hD Ω _ P _ h hh η hη K hK => ?_⟩
  have hsub : ξ ∈ subcritSet d := by rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξc⟩
  obtain ⟨η', hη'm, hηη'⟩ := exists_measurable_ae_eq hd hsub hD P h hh η hη
  have hδ : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ.1 _
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (STG.maxDev d (η ω))) P := by
    refine ⟨fun ω => ENNReal.ofReal (STG.maxDev d (η' ω)),
      ENNReal.measurable_ofReal.comp (continuous_maxDevTB.measurable.comp hη'm), ?_⟩
    filter_upwards [hηη'] with ω hω; rw [hω]
  have hint := H ξ hξ D hD P h hh η hη
  simp only [ENNReal.rpow_one, mul_one] at hint
  have hpos : (0 : ℝ) < K * ξ ^ ((2 : ℝ) / 3) := mul_pos hK hδ
  calc P {ω | K * ξ ^ ((2 : ℝ) / 3) < STG.maxDev d (η ω)}
      ≤ P {ω | ENNReal.ofReal (K * ξ ^ ((2 : ℝ) / 3)) ≤ ENNReal.ofReal (STG.maxDev d (η ω))} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ∂P) / ENNReal.ofReal (K * ξ ^ ((2 : ℝ) / 3)) :=
        meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (max C 0 * ξ ^ ((2 : ℝ) / 3)) / ENNReal.ofReal (K * ξ ^ ((2 : ℝ) / 3)) := by
        gcongr
        refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
    _ = ENNReal.ofReal (max C 0 / K) := by
        rw [← ENNReal.ofReal_div_of_pos hpos]
        congr 1
        field_simp

end Helpers

/-! ## The two probability estimates: bounded sup norms and (8.3) -/

section Estimates

theorem z_of_xi {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 < ξ ^ ((1 : ℝ) / 18) ∧ ξ ^ ((1 : ℝ) / 18) ≤ 1 ∧ ξ = (ξ ^ ((1 : ℝ) / 18)) ^ 18 ∧
      ξ ^ ((2 : ℝ) / 3) = (ξ ^ ((1 : ℝ) / 18)) ^ 12 := by
  refine ⟨Real.rpow_pos_of_pos hξ0 _, Real.rpow_le_one hξ0.le hξ1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num

theorem one_lt_sqrt_two' : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Bounded sup norms** (G p. 26: "the sup norms are bounded in probability"): `|X(t)| ≤ 2(M + Δ)/δ`. -/
theorem big_prob (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (D : ℝ → DistRd d → ContMetric d)
    (hD : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : ℝ → Ω → C(unitInterval, Rd d))
    (hη : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      P {ω | STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) ∈ bigSet B} ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have e23 : (2 / 3 : ℝ) = (2 : ℝ) / 3 := by norm_num
  obtain ⟨r, hr0, hrε⟩ := exists_real_le_of_pos hε
  obtain ⟨C_B, ξ_B, hξ_B, HB⟩ := maxDev_markov hd h72 h74
  set K : ℝ := max 1 (4 * max C_B 0 / r) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKB : max C_B 0 / K ≤ r / 4 := by
    have h1 : 4 * max C_B 0 / r ≤ K := le_max_right _ _
    rw [div_le_iff₀ hr0] at h1
    rw [div_le_iff₀ hK0]; linarith
  obtain ⟨ξg, Cg, hξg, hCg, Hg⟩ := euclid_good_event hd 1 one_pos
  set G : ℝ := 19 * Cg with hGdef
  have hG0 : 0 ≤ G := by positivity
  set z₀ : ℝ := min (min 1 (1 / (100 * (G + 1)))) (r / (4 * (Cg + 1))) with hz₀def
  have hz₀ : 0 < z₀ := by positivity
  have hξc := xiCrit_pos hd
  set ξ₁ : ℝ := min (min ξ₀ ξ_B) (min ξg (min (xiCrit d / 2) 1)) with hξ₁def
  have hξ₁ : 0 < ξ₁ := by positivity
  refine ⟨2 * (K + 1), ?_⟩
  filter_upwards [pt_eventually_mem_Ioo hξ₁, pt_eventually_rpow_lt (a := 1 / 18) (by norm_num) hz₀]
    with ξ hξ hzξ
  have hξ0 : 0 < ξ := hξ.1
  have hξξ₀ : ξ < ξ₀ := hξ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hξB : ξ ≤ ξ_B := (hξ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hξg' : ξ ≤ ξg := (hξ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hξc' : ξ < xiCrit d := hξ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (by linarith))))
  have hξ1 : ξ ≤ 1 := (hξ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨hz0, hz1, hξz, hδz⟩ := z_of_xi hξ0 hξ1
  set z := ξ ^ ((1 : ℝ) / 18) with hzdef
  have hzA : z < 1 / (100 * (G + 1)) := hzξ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hzB : z < r / (4 * (Cg + 1)) := hzξ.trans_le (min_le_right _ _)
  have hGz : G * z ≤ 1 / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hzA; nlinarith
  have hCgz : Cg * z ≤ r / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hzB; nlinarith
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  set Δ' : ℝ := Cg * ξ * Real.log (Real.exp 1 / ξ) with hΔ'def
  have hL1 := GoodEvent.one_le_logE hξ0 hξ1
  have hΔ'0 : 0 ≤ Δ' := by positivity
  have hΔ'le : Δ' ≤ G * z ^ 17 := by
    have := mul_le_mul_of_nonneg_left (z_log_le hz0 hz1) hCg.le
    rw [hΔ'def, hξz]; rw [hGdef]; linarith [mul_assoc Cg (z ^ 18) (Real.log (Real.exp 1 / z ^ 18))]
  have hz17 : z ^ 17 ≤ z := by
    calc z ^ 17 ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
      _ = z := pow_one z
  have hz12 : z ^ 17 ≤ z ^ 12 * z := by
    rw [show z ^ 12 * z = z ^ 13 by ring]; exact pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
  have hΔ'1 : Δ' ≤ 1 / 100 := by nlinarith
  have hΔ'δ : Δ' ≤ δ := by
    rw [hδz]
    have : G * z ^ 17 ≤ G * (z ^ 12 * z) := mul_le_mul_of_nonneg_left hz12 hG0
    have h2 : G * (z ^ 12 * z) = z ^ 12 * (G * z) := by ring
    have h3 : z ^ 12 * (G * z) ≤ z ^ 12 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hDξ := hD ξ ⟨hξ0, hξξ₀⟩
  have hηξ := hη ξ ⟨hξ0, hξξ₀⟩
  set Bset : Set (DistRd d) := {g | ENNReal.ofReal (Cg * ξ * Real.log (Real.exp 1 / ξ)) <
    supDistLU d 3 (rho (D ξ) g).1 (euclidDistC d)} with hBset
  have hsub : {ω | STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) ∈ bigSet (2 * (K + 1))} ⊆
      ({ω | K * δ < STG.maxDev d (η ξ ω)} ∪ h ⁻¹' Bset) ∪
        {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    simp only [mem_union, mem_preimage, not_or, mem_ofPred_eq, not_lt, not_not] at hcon
    obtain ⟨⟨hM, hgB⟩, hgeo⟩ := hcon
    have hgB' : supDistLU d 3 (rho (D ξ) (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' := not_lt.1 hgB
    have A := approxGeod_of_good hgeo hΔ'0 hΔ'1 hgB'
    have h2 := A.norm_sub_smul_le_two_mul hd1 t
    change ‖η ξ ω t - (t : ℝ) • e₁ d‖ ≤ 2 * (STG.maxDev d (η ξ ω) + Δ') at h2
    rw [e23] at ht
    change 2 * (K + 1) < ‖δ⁻¹ • (η ξ ω t - (t : ℝ) • e₁ d)‖ at ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ0.le)] at ht
    have h3 : δ⁻¹ * ‖η ξ ω t - (t : ℝ) • e₁ d‖ ≤ δ⁻¹ * (2 * (K * δ + δ)) :=
      mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (inv_nonneg.2 hδ0.le)
    have h4 : δ⁻¹ * (2 * (K * δ + δ)) = 2 * (K + 1) := by field_simp
    linarith
  have hP1 := HB ξ ⟨hξ0, hξB⟩ hξc' (D ξ) hDξ P h hh (η ξ) hηξ K hK0
  have hP2 : P (h ⁻¹' Bset) ≤ ENNReal.ofReal (r / 4) := by
    refine (l9b_preimage_le_normLGFLaw hd hh Bset).trans ((Hg ξ ⟨hξ0, hξg'⟩ (D ξ) hDξ).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one, hξz]
    have : z ^ 18 ≤ z := by
      calc z ^ 18 ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
        _ = z := pow_one z
    nlinarith
  have hP3 : P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} = 0 := ae_iff.1 hηξ
  calc P _ ≤ P (({ω | K * δ < STG.maxDev d (η ξ ω)} ∪ h ⁻¹' Bset) ∪
        {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)}) := measure_mono hsub
    _ ≤ P {ω | K * δ < STG.maxDev d (η ξ ω)} + P (h ⁻¹' Bset) +
        P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) + 0 := by
      rw [hP3]
      exact add_le_add (add_le_add (hP1.trans (ENNReal.ofReal_le_ofReal hKB)) hP2) le_rfl
    _ ≤ ε := by
      rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrε

theorem inv_two_pow_le_inv_sqrt_two_pow (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ (Real.sqrt 2)⁻¹ ^ n := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact pow_le_pow_left₀ (by norm_num) (inv_anti₀ (Real.sqrt_pos.2 (by norm_num)) h2) n

/-- **(8.3)**, the oscillation estimate (G p. 26): for every `ε, θ > 0` there is a window `h > 0` such that for
small `ξ` the rescaled path oscillates by more than `θ` over some window of length `≤ h` with probability `≤ ε`. -/
theorem osc_prob (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) (h81 : Lemma81Stmt d)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (D : ℝ → DistRd d → ContMetric d)
    (hD : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : ℝ → Ω → C(unitInterval, Rd d))
    (hη : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω))
    (ε : ℝ≥0∞) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ) :
    ∃ hg : ℝ, 0 < hg ∧ ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      P {ω | STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) ∈ oscSet hg θ} ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have e23 : (2 / 3 : ℝ) = (2 : ℝ) / 3 := by norm_num
  obtain ⟨r, hr0, hrε⟩ := exists_real_le_of_pos hε
  obtain ⟨C_B, ξ_B, hξ_B, HB⟩ := maxDev_markov hd h72 h74
  set K : ℝ := max 1 (4 * max C_B 0 / r) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKB : max C_B 0 / K ≤ r / 4 := by
    have h1 : 4 * max C_B 0 / r ≤ K := le_max_right _ _
    rw [div_le_iff₀ hr0] at h1
    rw [div_le_iff₀ hK0]; linarith
  obtain ⟨ξ₈, C₈, hξ₈, hC₈, H81⟩ := exists_L81Out h81 hK1
  obtain ⟨ξg, Cg, hξg, hCg, Hg⟩ := euclid_good_event hd 1 one_pos
  set c : ℝ := (48 * C₈) ^ (64 * ((d : ℝ) + 1)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  set m : ℝ := min (r / (32 * (c + 1))) (θ / (6 * (2 + Real.sqrt 2))) with hmdef
  have hm0 : 0 < m := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hm0 (inv_lt_one_of_one_lt₀ one_lt_sqrt_two')
  have hy0 : 0 ≤ (Real.sqrt 2)⁻¹ ^ n₀ := by positivity
  have hx0 : 0 < (2 : ℝ)⁻¹ ^ n₀ := by positivity
  have hxy := inv_two_pow_le_inv_sqrt_two_pow n₀
  have hlev : 8 * c * (2 : ℝ)⁻¹ ^ n₀ ≤ r / 4 := by
    have h1 : (Real.sqrt 2)⁻¹ ^ n₀ < r / (32 * (c + 1)) := hn₀.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : 8 * c * (2 : ℝ)⁻¹ ^ n₀ ≤ 8 * (c + 1) * (Real.sqrt 2)⁻¹ ^ n₀ :=
      mul_le_mul (by linarith) hxy hx0.le (by positivity)
    linarith
  have hT2 : 2 * ((2 + Real.sqrt 2) * (Real.sqrt 2)⁻¹ ^ n₀) ≤ θ / 3 := by
    have h1 : (Real.sqrt 2)⁻¹ ^ n₀ < θ / (6 * (2 + Real.sqrt 2)) := hn₀.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  set hg : ℝ := θ / (3 * (2 ^ n₀ * (2 * K))) with hgdef
  have hg0 : 0 < hg := by positivity
  refine ⟨hg, hg0, ?_⟩
  set G : ℝ := 19 * Cg with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hξc := xiCrit_pos hd
  set ξ₁ : ℝ := min (min ξ₀ ξ_B) (min (min ξg ξ₈) (min (xiCrit d / 2) 1)) with hξ₁def
  have hξ₁ : 0 < ξ₁ := by positivity
  have pa : (0 : ℝ) < 1 / 18 := by norm_num
  filter_upwards [pt_eventually_mem_Ioo hξ₁,
    pt_eventually_rpow_lt pa (show (0 : ℝ) < 1 / (10 ^ 6 * (G + 1)) by positivity),
    pt_eventually_rpow_lt pa (show (0 : ℝ) < r / (4 * (Cg + 1)) by positivity),
    pt_eventually_rpow_lt pa (show (0 : ℝ) < θ / (3 * (8 + 14 * G)) by positivity),
    pt_eventually_rpow_lt pa hx0] with ξ hξ hzA hzB hzC hzD
  have hξ0 : 0 < ξ := hξ.1
  have hξξ₀ : ξ < ξ₀ := hξ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hξB : ξ ≤ ξ_B := (hξ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hξg' : ξ ≤ ξg := (hξ.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))).le
  have hξ8 : ξ ≤ ξ₈ := (hξ.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))).le
  have hξc' : ξ < xiCrit d := hξ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (by linarith))))
  have hξ1 : ξ ≤ 1 := (hξ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))).le
  obtain ⟨hz0, hz1, hξz, hδz⟩ := z_of_xi hξ0 hξ1
  set z := ξ ^ ((1 : ℝ) / 18) with hzdef
  rw [lt_div_iff₀ (by positivity)] at hzA hzB hzC
  have hGz6 : G * z ≤ 1 / 10 ^ 6 := by linarith
  have hGz : G * z ≤ 1 / 100 := by linarith
  have hCgz : Cg * z ≤ r / 4 := by linarith
  have hTz : (8 + 14 * G) * z ≤ θ / 3 := by linarith
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  set Δ' : ℝ := Cg * ξ * Real.log (Real.exp 1 / ξ) with hΔ'def
  have hL1 := GoodEvent.one_le_logE hξ0 hξ1
  have hΔ'0 : 0 ≤ Δ' := by positivity
  have hΔ'le : Δ' ≤ G * z ^ 17 := by
    have := mul_le_mul_of_nonneg_left (z_log_le hz0 hz1) hCg.le
    rw [hΔ'def, hξz]; rw [hGdef]; linarith [mul_assoc Cg (z ^ 18) (Real.log (Real.exp 1 / z ^ 18))]
  have hz17 : z ^ 17 ≤ z ^ 12 * z := by
    rw [show z ^ 12 * z = z ^ 13 by ring]; exact pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
  have hz17' : z ^ 17 ≤ z := by
    calc z ^ 17 ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
      _ = z := pow_one z
  have hz16 : z ^ 16 ≤ z ^ 12 * z := by
    rw [show z ^ 12 * z = z ^ 13 by ring]; exact pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
  have hz16' : z ^ 16 ≤ 1 := pow_le_one₀ hz0.le hz1
  have hΔ'1 : Δ' ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_left hz17' hG0
    linarith
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_level hz0 hz1
  have hn₀N : n₀ ≤ N := by
    refine hN3 n₀ ?_
    have : z ^ 16 ≤ z := by
      calc z ^ 16 ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
        _ = z := pow_one z
    linarith
  have hΔN : Δ' ≤ (2 : ℝ)⁻¹ ^ N / 10 ^ 6 := by
    have h1 : G * z ^ 17 ≤ z ^ 16 / 10 ^ 6 := by
      have : G * z ^ 17 = z ^ 16 * (G * z) := by ring
      rw [this, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hGz6 (by positivity)
    have h2 : z ^ 16 / 10 ^ 6 ≤ (2 : ℝ)⁻¹ ^ N / 10 ^ 6 := div_le_div_of_nonneg_right hN1 (by norm_num)
    linarith
  -- the deterministic first term
  have hT1 : δ⁻¹ * (4 * Δ' + 2 * ((1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') + Δ')) ≤ θ / 3 := by
    have ha0 : 0 ≤ (2 : ℝ)⁻¹ ^ N := by positivity
    have h1 : (1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') ≤ 2 * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 4 * Δ' + 2 * ((1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') + Δ') ≤ z ^ 12 * ((8 + 14 * G) * z) := by
      have h3 : 8 * z ^ 16 + 14 * (G * z ^ 17) ≤ z ^ 12 * ((8 + 14 * G) * z) := by
        have h4 : G * z ^ 17 ≤ G * (z ^ 12 * z) := mul_le_mul_of_nonneg_left hz17 hG0
        have e : z ^ 12 * ((8 + 14 * G) * z) = 8 * (z ^ 12 * z) + 14 * (G * (z ^ 12 * z)) := by ring
        linarith
      linarith [h1, hN2, hΔ'le, h3]
    rw [hδz]
    calc (z ^ 12)⁻¹ * (4 * Δ' + 2 * ((1 + Δ') * ((2 : ℝ)⁻¹ ^ N + 2 * Δ') + Δ'))
        ≤ (z ^ 12)⁻¹ * (z ^ 12 * ((8 + 14 * G) * z)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 + 14 * G) * z := by field_simp
      _ ≤ θ / 3 := hTz
  have hDξ := hD ξ ⟨hξ0, hξξ₀⟩
  have hηξ := hη ξ ⟨hξ0, hξξ₀⟩
  obtain ⟨U, V, hUV⟩ := H81 ξ ⟨hξ0, hξ8⟩ (D ξ) hDξ
  set Bset : Set (DistRd d) := {g | ENNReal.ofReal (Cg * ξ * Real.log (Real.exp 1 / ξ)) <
    supDistLU d 3 (rho (D ξ) g).1 (euclidDistC d)} with hBset
  set E4 : Set Ω := {ω | IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω) ∧
        supDistLU d 3 (rho (D ξ) (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' ∧
        STG.maxDev d (η ξ ω) ≤ K * ξ ^ ((2 : ℝ) / 3) ∧
        ∃ n, n₀ ≤ n ∧ n < N ∧ ∃ k < 2 ^ n,
          ξ ^ ((2 : ℝ) / 3) * (Real.sqrt 2)⁻¹ ^ n < midDefect (hitVal (η ξ ω)) n k} with hE4
  have hsub : {ω | STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) ∈ oscSet hg θ} ⊆
      (({ω | K * δ < STG.maxDev d (η ξ ω)} ∪ h ⁻¹' Bset) ∪
        {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)}) ∪ E4 := by
    rintro ω ⟨t, u, htu, ht⟩
    by_contra hcon
    simp only [mem_union, mem_preimage, not_or, mem_ofPred_eq, not_lt, not_not] at hcon
    obtain ⟨⟨⟨hM, hgB⟩, hgeo⟩, h4⟩ := hcon
    have hgB' : supDistLU d 3 (rho (D ξ) (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal Δ' := not_lt.1 hgB
    have hw : ∀ n, n₀ ≤ n → n < N → ∀ k < 2 ^ n,
        midDefect (hitVal (η ξ ω)) n k ≤ δ * (Real.sqrt 2)⁻¹ ^ n := by
      intro n hn1 hn2 k hk
      by_contra hlt
      exact h4 ⟨hgeo, hgB', hM, n, hn1, hn2, k, hk, not_le.1 hlt⟩
    have A := approxGeod_of_good hgeo hΔ'0 hΔ'1 hgB'
    have hb := A.rescaled_osc_le hd1 hδ0 hM hn₀N hw t u
    rw [e23] at ht
    have hT3 : 2 ^ n₀ * (2 * K) * |(t : ℝ) - u| ≤ θ / 3 := by
      calc 2 ^ n₀ * (2 * K) * |(t : ℝ) - u| ≤ 2 ^ n₀ * (2 * K) * hg :=
            mul_le_mul_of_nonneg_left htu (by positivity)
        _ = θ / 3 := by rw [hgdef]; field_simp
    linarith
  have hP1 := HB ξ ⟨hξ0, hξB⟩ hξc' (D ξ) hDξ P h hh (η ξ) hηξ K hK0
  have hP2 : P (h ⁻¹' Bset) ≤ ENNReal.ofReal (r / 4) := by
    refine (l9b_preimage_le_normLGFLaw hd hh Bset).trans ((Hg ξ ⟨hξ0, hξg'⟩ (D ξ) hDξ).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one, hξz]
    have : z ^ 18 ≤ z := by
      calc z ^ 18 ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hz1 (by norm_num)
        _ = z := pow_one z
    have := mul_le_mul_of_nonneg_left this hCg.le
    linarith
  have hP3 : P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} = 0 := ae_iff.1 hηξ
  have hP4 : P E4 ≤ ENNReal.ofReal (r / 4) :=
    (levels_prob hd hξ0 hξ1 hC₈ hUV P h hh (η ξ) n₀ N hΔ'0 hΔ'1 hΔN).trans
      (ENNReal.ofReal_le_ofReal hlev)
  calc P _ ≤ P ((({ω | K * δ < STG.maxDev d (η ξ ω)} ∪ h ⁻¹' Bset) ∪
        {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)}) ∪ E4) := measure_mono hsub
    _ ≤ P {ω | K * δ < STG.maxDev d (η ξ ω)} + P (h ⁻¹' Bset) +
        P {ω | ¬ IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)} + P E4 :=
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) + 0 + ENNReal.ofReal (r / 4) := by
      rw [hP3]
      exact add_le_add (add_le_add (add_le_add (hP1.trans (ENNReal.ofReal_le_ofReal hKB)) hP2) le_rfl) hP4
    _ ≤ ε := by
      rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrε

end Estimates

/-! ## Bridge from G2-P8b's draft statement of Lemma 8.1 to `Lemma81Stmt`

G2-P8b's draft `lemma81_threePoint (hd : 2 ≤ d) (hE : Expansion81Stmt d)` (`G/Path/Lemma81.lean`, not landed) states
Lemma 8.1 with points `a z b` (via `horiz`/`transv`), the constants in the order `C ξ₃`, and `eLpNorm` bounds. The
following copy of its conclusion implies `Lemma81Stmt d`, so the discharge is
`fun d hd => lemma81Stmt_of_threePoint (by omega) (lemma81_threePoint hd hE)`. -/

section Bridge

/-- Verbatim copy of the conclusion of G2-P8b's draft `lemma81_threePoint` (2026-12-12). -/
def Lemma81ThreePointStmt (d : ℕ) : Prop :=
    ∀ K : ℝ, 1 ≤ K → ∀ q : ℝ, 64 * ((d : ℝ) + 1) ≤ q → ∀ η : ℝ, 0 < η →
    ∃ C ξ₃ : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ τ s R : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ s → s ≤ 1 - τ → ξ ^ (2 / 3 : ℝ) * Real.sqrt τ ≤ R → R ≤ τ / 100 →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ a z b : Rd d,
          horiz a = s → horiz z = s + τ / 2 → horiz b = s + τ →
          ‖transv a‖ ≤ K * ξ ^ (2 / 3 : ℝ) → ‖transv z‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b‖ ≤ K * ξ ^ (2 / 3 : ℝ) →
          ‖transv b - transv a‖ ≤ τ → ‖transv z - (1 / 2 : ℝ) • (transv a + transv b)‖ ≤ 2 * R →
          ENNReal.ofReal (‖a - z‖ + ‖z - b‖ - ‖a - b‖ - η * R ^ 2 / τ -
            ((rho D g).1 (a, z) + (rho D g).1 (z, b) - (rho D g).1 (a, b))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ ^ (2 / 3 : ℝ)) ^ 2 * τ ^ ((3 / 4 : ℝ) - 4 * d / q)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * τ ^ (-(4 * (d : ℝ) / q)) *
            (Real.sqrt (τ * R) + R * Real.sqrt (Real.log (Real.exp 1 / τ))))

theorem lintegral_rpow_le_of_eLpNorm_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) {B : ℝ≥0∞} (h : eLpNorm f (ENNReal.ofReal q) μ ≤ B) : ∫⁻ x, f x ^ q ∂μ ≤ B ^ q := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le] at h
  have := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at this
  simpa only [enorm_eq_self] using this

theorem horiz_transv_add_smul (hd : 1 ≤ d) (t : ℝ) {x : Rd d} (hx : ⟪x, e₁ d⟫ = 0) :
    horiz (t • e₁ d + x) = t ∧ transv (t • e₁ d + x) = x := by
  have hd0 : 0 < d := by omega
  have hx' : horiz x = 0 := by rw [horiz_eq_inner]; exact hx
  refine ⟨?_, ?_⟩
  · rw [HigherDimLFPP.Lower.horiz_add, HigherDimLFPP.Lower.horiz_smul_e₁ hd0, hx', add_zero]
  · rw [HigherDimLFPP.Lower.transv_add, HigherDimLFPP.Lower.transv_smul_e₁ hd0, zero_add]
    simp [transv, hx']

/-- G2-P8b's form of Lemma 8.1 implies the named hypothesis `Lemma81Stmt d` used here. -/
theorem lemma81Stmt_of_threePoint (hd : 1 ≤ d) (h : Lemma81ThreePointStmt d) : Lemma81Stmt d := by
  intro K hK q hq ηc hηc
  obtain ⟨C, ξ₃, hξ₃, H⟩ := h K hK q hq ηc hηc
  refine ⟨ξ₃, C, hξ₃, fun ξ hξ D hD τ s R h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨U, V, hU, hV, hae, hUq, hVq⟩ := H ξ hξ D hD τ s R h1 h2 h3 h4 h5 h6
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  refine ⟨U, V, hU, hV, lintegral_rpow_le_of_eLpNorm_le' hq0 hUq,
    lintegral_rpow_le_of_eLpNorm_le' hq0 hVq, ?_⟩
  filter_upwards [hae] with g hg
  intro u w v hu hw hv hu' hw' hv' hvu hwm
  obtain ⟨ha1, ha2⟩ := horiz_transv_add_smul hd s hu
  obtain ⟨hz1, hz2⟩ := horiz_transv_add_smul hd (s + τ / 2) hw
  obtain ⟨hb1, hb2⟩ := horiz_transv_add_smul hd (s + τ) hv
  exact hg _ _ _ ha1 hz1 hb1 (by rw [ha2]; exact hu') (by rw [hz2]; exact hw') (by rw [hb2]; exact hv')
    (by rw [ha2, hb2]; exact hvu) (by rw [ha2, hb2, hz2]; exact hwm)

end Bridge

/-! ## Theorem C: path tightness (G's frozen `path_tightness`), conditional on the named inputs -/

section Main

/-- **Theorem C, path tightness** — the exact statement of G's frozen anchor `SmallParameterAllDim.STG.path_tightness`,
proved from the named inputs `Prop72Stmt` (Proposition 7.2), `Lemma74Stmt` (Lemma 7.4) — carried by Theorem B — and
`Lemma81Stmt` (Lemma 8.1, packet G2-P8b). -/
theorem path_tightness_of (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d)
    (h81 : ∀ d : ℕ, 2 ≤ d → Lemma81Stmt d) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P) ∧
      ∀ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) → Tendsto ξs atTop (𝓝 0) →
        IsTightMeasureSet (range fun n =>
          P.map (fun ω => STG.rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω))) := by
  intro d hd ξ₀ hξ₀ D hD
  have hξc := xiCrit_pos hd
  set ξ₁ : ℝ := min ξ₀ (xiCrit d / 2) with hξ₁def
  have hξ₁ : 0 < ξ₁ := by positivity
  refine ⟨ξ₁, hξ₁, ?_⟩
  intro Ω _ P _ h hh η hη
  have hAE : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      AEMeasurable (fun ω => STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P := by
    intro ξ hξ
    have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have hξs : ξ ∈ subcritSet d := by
      rw [subcritSet_eq_Ioo hd]
      exact ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (by linarith))⟩
    obtain ⟨η', hm, hae⟩ := exists_measurable_ae_eq hd hξs (hD ξ hξ0) P h hh (η ξ) (hη ξ hξ0)
    exact ⟨fun ω => STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η' ω),
      (continuous_rescaledPath _).measurable.comp hm, hae.fun_comp (STG.rescaledPath d (ξ ^ (2 / 3 : ℝ)))⟩
  refine ⟨hAE, fun ξs hpos hlim => ?_⟩
  have hlim' : Tendsto ξs atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩
  refine isTightMeasureSet_of_osc (E := Rd d)
    (fun n => P.map (fun ω => STG.rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω))) ?_ ?_
  · intro ε hε
    obtain ⟨B, hev⟩ := big_prob hd (h72 d hd) (h74 d hd) hξ₀ D hD P h hh η hη ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim'.eventually (hev.and (pt_eventually_mem_Ioo hξ₁)))
    refine ⟨B, N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    exact (map_apply_le_preimage P (hAE _ h2) (isOpen_bigSet B).measurableSet).trans h1
  · intro ε hε θ hθ
    obtain ⟨hg, hg0, hev⟩ :=
      osc_prob hd (h72 d hd) (h74 d hd) (h81 d hd) hξ₀ D hD P h hh η hη ε hε θ hθ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim'.eventually (hev.and (pt_eventually_mem_Ioo hξ₁)))
    refine ⟨hg, hg0, N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    exact (map_apply_le_preimage P (hAE _ h2) (isOpen_oscSet hg θ).measurableSet).trans h1

end Main

end SmallParameterAllDim.G
