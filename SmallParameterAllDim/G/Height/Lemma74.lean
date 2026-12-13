import SmallParameterAllDim.G.Chain.Card
import SmallParameterAllDim.G.Height.Young
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Line.PairingFacts
import SmallParameterAllDim.G.Line.GaussMax
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.F.Lp.Prop31
import SmallParameterAllDim.F.SegPairing.Kolm
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.G.Remainder.PairExpansion
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Line.Triangle
import LQGMetric.Field.CircleAvgIndep

/-!
# G Lemma 7.4: the midpoint comparison (packet G2-P7e of PLAN-G)

Source: G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Lemma 7.4 and its proof (p. 20), (7.7)–(7.9).
Notation: `a = ξ Q_ξ` (`Q_ξ = distExp d ξ`), `λ = 1 − a`, `δ = ξ^{2/3}`, `M = STG.maxDev d η`,
`m_p = ‖M‖_{L^p(normLGFLaw d)}` (`PairExp.mpNorm p η`, the body of PG-L43's `mpNorm` and of TheoremB's `mpNormTB`),
`ω = PairExp.omegaG d ξ = ξ log²(e/ξ) + λ log(e/λ)`, `ρ = rho D g`, `L_xy = segLenPairing g x y`.

## Main results (every `d ≥ 2`, unconditional)
* `lemma74_midpoint` — **(7.7)**: for `p ≥ 4(d+1)` and `ε > 0` there are `ξ₃ > 0`, `C` with
  `λ ≤ ε m_p² + C ξ √m_p + C δ²` whenever `ξ ∈ (0, ξ₃]`, `D` is a strong assignment, `η` is an a.s. constant-speed
  `D`-geodesic family from `0` to `e₁` and `λ ≥ 0`. Its statement is, binder for binder, the body of
  `SmallParameterAllDim.G.Lemma74Stmt d` (`G/Height/TheoremB.lean`, G2-P7f's named hypothesis), with
  `PairExp.mpNorm` in place of the definitionally equal `mpNormTB d`: `lemma74_midpoint hd : G.Lemma74Stmt d`.
* `midpoint_remainder` — **(7.9)**: for fixed `p` and `κ ∈ (0, 1/24]` there are `ξ₃, C > 0` such that for every
  `R ∈ (0, 1]` there is a measurable `W_R` with `‖W_R‖_{2p} ≤ C (ξ√R + ξ√m_p + ξ√ω + ξλ + ξ²)` and, a.s.,
  simultaneously for every `z = (1/2, v)` with `|v| ≤ R` (`midCyl d R`),
  `ρ(0,z) + ρ(z,e₁) − ρ(0,e₁) ≥ |z|^a + |e₁ − z|^a − 1 − 2A(κ)R² − 2B(κ)λ − W_R`,
  `A(κ) = chainLossConst d (3/4) κ^{1/2}`, `B(κ) = powerConst d (3/4) κ^{9/16}` (both `→ 0` as `κ → 0`).

## Route (G's proof, with the chains of Lemma 6.1 re-run, τ = 1, β = 3/4)
* **Step 1 (deterministic, (7.8))**: G2-P6a's `chainPlus_power`, `chainMinus_power` (`G/Chain/Euclid.lean`).
* **Step 2 ((7.9))**: telescoping along the plus chain `x_n → z` from the coarse point `x_0` and the minus chain
  `y_n → z` from `y_0` (`chain_lower_det`): `ρ(0,z) + ρ(z,e₁) − ρ(0,e₁)` is bounded below by the Euclidean
  `a`-power sums minus the metric errors `ρ(u,v) − |u−v|^a − ξ L_uv` at the coarse pairs, at every chain edge and at
  `(0, e₁)`, and minus `ξ` times the triangle defects `L_ab + L_bc − L_ac` of the triangles `(0, x_0, e₁)`,
  `(x_{n+1}, x_n, e₁)`, `(y_n, y_{n+1}, e₁)` (the `0`-anchored defects of G's write-up cancel; continuity of `L`
  and of `ρ` passes to the limit). Each family is dominated by an `ℓ^{2p}` level maximum (`lev`) over the finite
  sets of chain points/edges of G p. 17 (G2-P6b's `chainPlus_edges_card` etc., `≤ K 2^{2dn}` per level). Moments:
  the metric errors by **Lemma 4.4 (4.10)** with `α = 1/2` at order `2p` (PG-L44 `pair_expansion`), the defects by
  **Lemma 5.2** (PG-L52 `lemma52_triangle`, an `L²` bound) upgraded to `L^{2p}` by Gaussianity
  (`hasGaussianLaw_triDef`: the defect is an a.s. limit of centred Gaussian pairings). The level sums converge since
  `2d/(2p) ≤ 1/4 < 3/8` (`qn_tsum_lev`).
* **Step 3**: Markov on `M` (`p`-th moment `m_p^p`, finite by PG-L42's `maxDev_moment_uniform`) and on `W_R`
  (`exists_good`, which needs no measurability of `M`), with `R = 4(m_p + δ)`; on a good sample the geodesic crosses
  `{t = 1/2}` (intermediate value theorem) at `z` with `|v| ≤ dist(z, [0,e₁]) ≤ M ≤ R`; the geodesic equality
  `ρ(0,z) + ρ(z,e₁) = ρ(0,e₁)`; `|z|^a + |e₁ − z|^a ≥ 2^λ ≥ 1 + λ log 2`; Young's (7.1) (`omega_absorb`, from G2-P7a's
  `young71_general`) absorbs `ξ √(λ log(e/λ))`, and `ξλ` is absorbed for small `ξ` (`step3_real`). If `m_p > 1/8`
  (so `R` could exceed `1`) the bound is trivial: `λ ≤ √(2d) ξ ≤ ε/64 < ε m_p²`.

## Inputs (all landed; no named hypotheses)
PG-L44 `G.pair_expansion` (`G/Remainder/PairExpansion.lean`) applied to PG-L43 `G.remainder_Lq`
(`G/Remainder/Energy.lean`) with PG-L42 `G.euclid_good_event`, `G.maxDev_moment_uniform` (`G/Remainder/GoodEvent.lean`)
(`pairExp`); PG-L52 `G.lemma52_triangle` (`G/Line/Triangle.lean`); PG-SP `F.segPairing_spec` (`F/SegPairing.lean`,
as PairingFacts' `SegPairingSpecStmt`: `segPairingSpec`); G2-P6a/b (`G/Chain/`); G2-P7a (`G/Height/Young.lean`);
PF-82 `F.abs_xi_mul_distExp_sub_one_le`. Lemma 6.1 (G2-P6c) itself is not used (its `ℓ`-term carries a constant
that is not small; (7.7) needs (4.10)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Midpoint

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)
open HigherDimLFPP.Lower (horiz transv)
open SmallParameterAllDim.G.Chain

variable {d : ℕ}




/-! ## Symmetry of the segment pairing, and Gaussianity of the triangle defects -/

theorem segMeasure_comm (a b : Rd d) : segMeasure a b = segMeasure b a := by
  unfold segMeasure
  have hpre : (fun s : ℝ => 1 - s) ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmp : MeasurePreserving (fun s : ℝ => 1 - s) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    rwa [hpre] at this
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext s
  simp only [Function.comp_apply]
  module

theorem segPairing_comm (g : DistRd d) (a b : Rd d) : segPairing g a b = segPairing g b a := by
  unfold segPairing; rw [segMeasure_comm]

theorem segLenPairing_comm (g : DistRd d) (a b : Rd d) : segLenPairing g a b = segLenPairing g b a := by
  unfold segLenPairing; rw [segPairing_comm, dist_comm]


/-- The pairing of a combination of tests. -/
theorem integral_test_comb (c₁ c₂ c₃ : ℝ) (φ₁ φ₂ φ₃ σ : TestRd d) :
    ∫ x, (c₁ • (φ₁ - σ) + c₂ • (φ₂ - σ) - c₃ • (φ₃ - σ)) x =
      c₁ * ((∫ x, φ₁ x) - ∫ x, σ x) + c₂ * ((∫ x, φ₂ x) - ∫ x, σ x) - c₃ * ((∫ x, φ₃ x) - ∫ x, σ x) := by
  have i1 := integrable_testOn φ₁
  have i2 := integrable_testOn φ₂
  have i3 := integrable_testOn φ₃
  have iσ := integrable_testOn σ
  have e : (fun x => (c₁ • (φ₁ - σ) + c₂ • (φ₂ - σ) - c₃ • (φ₃ - σ)) x) =
      fun x => c₁ * (φ₁ x - σ x) + c₂ * (φ₂ x - σ x) - c₃ * (φ₃ x - σ x) := by
    funext x; simp
  have h1 : Integrable (fun x => c₁ * (φ₁ x - σ x)) := (i1.sub iσ).const_mul c₁
  have h2 : Integrable (fun x => c₂ * (φ₂ x - σ x)) := (i2.sub iσ).const_mul c₂
  have h3 : Integrable (fun x => c₃ * (φ₃ x - σ x)) := (i3.sub iσ).const_mul c₃
  have h12 : Integrable (fun x => c₁ * (φ₁ x - σ x) + c₂ * (φ₂ x - σ x)) := h1.add h2
  rw [e, integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub i1 iσ, integral_sub i2 iσ, integral_sub i3 iσ]

/-- The triangle defect `L_ab + L_bc − L_ac` of the length pairings. -/
def triDef (g : DistRd d) (a b c : Rd d) : ℝ := segLenPairing g a b + segLenPairing g b c - segLenPairing g a c

theorem measurable_triDef (a b c : Rd d) : Measurable fun g : DistRd d => triDef g a b c := by
  unfold triDef segLenPairing
  exact ((measurable_const.mul (FaceMedian.measurable_segPairing a b)).add
    (measurable_const.mul (FaceMedian.measurable_segPairing b c))).sub
    (measurable_const.mul (FaceMedian.measurable_segPairing a c))

/-- **The triangle defect is a centred Gaussian** under the pinned law (every `d ≥ 2`). -/
theorem hasGaussianLaw_triDef (hd : 2 ≤ d) (hS : SegPairingSpecStmt) (a b c : Rd d) :
    HasGaussianLaw (fun g : DistRd d => triDef g a b c) (normLGFLaw d) ∧
      ∫ g, triDef g a b c ∂(normLGFLaw d) = 0 := by
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hn : IsNormalizedLGF id (normLGFLaw d) := hspec.2.1
  have hW := hn.1
  have hd1 : 1 ≤ d := by omega
  set ε : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹ with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  set σ : ℕ → TestRd d := fun n => sphMol (ε n) 0 1 with hσ
  set m : ℕ → Rd d → Rd d → TestRd d := fun n x y => F.SegPair.segMol (ε n) x y with hm
  set ψ : ℕ → TestRd d := fun n =>
    dist a b • (m n a b - σ n) + dist b c • (m n b c - σ n) - dist a c • (m n a c - σ n) with hψ
  have hψ0 : ∀ n, ∫ x, ψ n x = 0 := fun n => by
    simp only [hψ]
    rw [integral_test_comb]
    simp only [hm, hσ, F.SegPair.integral_segMol (hεpos n), integral_sphMol hd1 (hεpos n)]
    ring
  set Y : ℕ → DistRd d → ℝ := fun n g => g (ψ n) with hY
  have hG : ∀ n, HasGaussianLaw (Y n) (normLGFLaw d) := fun n =>
    hW.gaussian.hasGaussianLaw_eval (⟨ψ n, hψ0 n⟩ : TestRd0 d)
  have hc : ∀ n, (normLGFLaw d)[Y n] = 0 := fun n => hW.centered (⟨ψ n, hψ0 n⟩ : TestRd0 d)
  -- the pin
  have hpin : ∀ᵐ g ∂(normLGFLaw d), Tendsto (fun n => g (σ n)) atTop (𝓝 0) := by
    filter_upwards [hW.ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), hn.2] with g hg h0
    rw [sphProc_zero] at hg
    simp only [id] at h0 hg
    rw [h0] at hg
    refine hg.congr fun n => ?_
    rw [approxScale_zero]
  -- the segment pairings
  have hseg := (hS d hd (normLGFLaw d) id hn).1
  have hpair : ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Rd d,
      Tendsto (fun n => dist x y * (g (m n x y) - g (σ n))) atTop (𝓝 (segLenPairing g x y)) := by
    filter_upwards [hseg, hpin] with g hg hp x y
    by_cases hxy : x = y
    · subst hxy
      simp [segLenPairing]
    · have h1 := hg.2 x y hxy
      simp only [id, F.SegPair.integral_segMeasure_eq_apply_segMol] at h1
      have := (h1.sub hp).const_mul (dist x y)
      simpa [segLenPairing, hm, hε] using this
  have hlim : ∀ᵐ g ∂(normLGFLaw d), Tendsto (fun n => Y n g) atTop (𝓝 (triDef g a b c)) := by
    filter_upwards [hpair] with g hg
    have := ((hg a b).add (hg b c)).sub (hg a c)
    refine this.congr fun n => ?_
    simp only [hY, hψ, map_add, map_sub, map_smul, smul_eq_mul]
  obtain ⟨h1, h2, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG hc
    (measurable_triDef a b c).aemeasurable hlim
  exact ⟨h1, h2⟩


/-- **Gaussian moments of the triangle defect from its `L²` norm**: if `‖T‖_{L²} ≤ σ` then
`E|T|^q ≤ (2 √q σ)^q` for every `q ≥ 1`. -/
theorem lintegral_triDef_rpow_le (hd : 2 ≤ d) (hS : SegPairingSpecStmt) (a b c : Rd d) {σ q : ℝ} (hσ : 0 < σ)
    (hq : 1 ≤ q)
    (h2 : eLpNorm (fun g : DistRd d => triDef g a b c) 2 (normLGFLaw d) ≤ ENNReal.ofReal σ) :
    ∫⁻ g, ENNReal.ofReal |triDef g a b c| ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal (2 * Real.sqrt q * σ) ^ q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hG, h0⟩ := hasGaussianLaw_triDef hd hS a b c
  set X : DistRd d → ℝ := fun g => triDef g a b c with hX
  have hLaw := GaussianLQG.hasLaw_of_hasGaussianLaw hG h0
  have hm2 : MemLp X 2 (normLGFLaw d) := hG.memLp_two
  have hvar : Var[X; normLGFLaw d] = ∫ g, X g ^ 2 ∂(normLGFLaw d) :=
    variance_of_integral_eq_zero hG.aemeasurable h0
  have heq := hm2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [heq, ENNReal.ofReal_le_ofReal_iff hσ.le] at h2
  have hI : ∫ g, X g ^ 2 ∂(normLGFLaw d) ≤ σ ^ 2 := by
    have e : ∫ g, ‖X g‖ ^ (2 : ℝ≥0∞).toReal ∂(normLGFLaw d) = ∫ g, X g ^ 2 ∂(normLGFLaw d) := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      show ‖X g‖ ^ (2 : ℝ≥0∞).toReal = X g ^ 2
      rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    rw [e] at h2
    have hI0 : 0 ≤ ∫ g, X g ^ 2 ∂(normLGFLaw d) := integral_nonneg fun g => sq_nonneg _
    have : ((∫ g, X g ^ 2 ∂(normLGFLaw d)) ^ ((2 : ℝ≥0∞).toReal)⁻¹) ^ (2 : ℕ) = ∫ g, X g ^ 2 ∂(normLGFLaw d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI0]; norm_num
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) h2 2
  have hv : ((Var[X; normLGFLaw d]).toNNReal : ℝ) ≤ σ ^ 2 := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvar]; exact hI
  have hmom := G.lintegral_abs_rpow_le_of_hasLaw_gaussianReal hLaw hσ hv hq0
  have e2 : ∀ g, ENNReal.ofReal |X g| ^ q = ENNReal.ofReal (|X g| ^ q) := fun g =>
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
  change ∫⁻ g, ENNReal.ofReal |X g| ^ q ∂(normLGFLaw d) ≤ _
  simp_rw [e2]
  refine hmom.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2q : (2 : ℝ) ≤ 2 ^ q := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ q := Real.rpow_le_rpow_of_exponent_le one_le_two hq
  have hexp : Real.exp (-(q / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hA : 0 ≤ (σ * Real.sqrt q) ^ q := by positivity
  calc 2 * (σ * Real.sqrt q) ^ q * Real.exp (-(q / 2)) ≤ 2 * (σ * Real.sqrt q) ^ q * 1 := by gcongr
    _ ≤ 2 ^ q * (σ * Real.sqrt q) ^ q := by nlinarith
    _ = (2 * Real.sqrt q * σ) ^ q := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf




section Gen

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The `L^q` size `(∫⁻ f^q)^{1/q}` of an `ℝ≥0∞`-valued function. -/
def qn (μ : Measure α) (q : ℝ) (f : α → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, f x ^ q ∂μ) ^ (1 / q)

theorem qn_mono {q : ℝ} (hq : 0 < q) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : qn μ q f ≤ qn μ q g := by
  unfold qn
  gcongr with x
  exact h x

theorem qn_add {q : ℝ} (hq : 1 ≤ q) {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    qn μ q (fun x => f x + g x) ≤ qn μ q f + qn μ q g :=
  ENNReal.lintegral_Lp_add_le hf hg hq

theorem qn_finset_sum {q : ℝ} (hq : 1 ≤ q) {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) (N : ℕ) :
    qn μ q (fun x => ∑ n ∈ Finset.range N, f n x) ≤ ∑ n ∈ Finset.range N, qn μ q (f n) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, qn]
    rw [ENNReal.zero_rpow_of_pos (by linarith), lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    refine (qn_add hq (Finset.aemeasurable_fun_sum _ fun n _ => hf n) (hf N)).trans ?_
    gcongr

theorem qn_tsum {q : ℝ} (hq : 1 ≤ q) {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    qn μ q (fun x => ∑' n, f n x) ≤ ∑' n, qn μ q (f n) := by
  have hq0 : 0 < q := by linarith
  set S : ℕ → α → ℝ≥0∞ := fun N x => ∑ n ∈ Finset.range N, f n x with hS
  have hSm : ∀ N, AEMeasurable (fun x => S N x ^ q) μ := fun N =>
    (Finset.aemeasurable_fun_sum _ fun n _ => hf n).pow_const q
  have hmono : Monotone fun N x => S N x ^ q := fun N M hNM x => by
    simp only [hS]
    gcongr
  have e1 : ∀ x, (∑' n, f n x) ^ q = ⨆ N, S N x ^ q := fun x => by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow q hq0).map_iSup _
  unfold qn
  simp_rw [e1]
  rw [lintegral_iSup' hSm (ae_of_all _ fun x N M hNM => hmono hNM x)]
  rw [show (⨆ N, ∫⁻ x, S N x ^ q ∂μ) ^ (1 / q) = ⨆ N, (∫⁻ x, S N x ^ q ∂μ) ^ (1 / q) from
    (ENNReal.orderIsoRpow (1 / q) (by positivity)).map_iSup _]
  refine iSup_le fun N => ?_
  exact (qn_finset_sum hq hf N).trans (ENNReal.sum_le_tsum _)

theorem qn_const_mul {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : α → ℝ≥0∞) :
    qn μ q (fun x => c * f x) = c * qn μ q f := by
  unfold qn
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one]

/-- The `ℓ^q`-maximum of finitely many reals, `(∑_{e ∈ P} |F e|^q)^{1/q}` (an upper bound for each `|F e|`). -/
def lev {ι : Type*} (P : Finset ι) (F : ι → ℝ) (q : ℝ) : ℝ≥0∞ :=
  (∑ e ∈ P, ENNReal.ofReal |F e| ^ q) ^ (1 / q)

theorem le_lev {ι : Type*} {P : Finset ι} (F : ι → ℝ) {q : ℝ} (hq : 0 < q) {e : ι} (he : e ∈ P) :
    ENNReal.ofReal |F e| ≤ lev P F q := by
  unfold lev
  calc ENNReal.ofReal |F e| = (ENNReal.ofReal |F e| ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun e => ENNReal.ofReal |F e| ^ q) (fun _ _ => bot_le) he

theorem measurable_lev {ι : Type*} (P : Finset ι) {F : α → ι → ℝ} (hF : ∀ e ∈ P, Measurable fun x => F x e)
    (q : ℝ) : Measurable fun x => lev P (F x) q := by
  unfold lev
  refine Measurable.pow_const ?_ _
  exact Finset.measurable_sum _ fun e he => ((hF e he).abs.ennreal_ofReal).pow_const _

theorem qn_lev_le {ι : Type*} (P : Finset ι) {F : α → ι → ℝ} (hF : ∀ e ∈ P, Measurable fun x => F x e)
    {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞} (hc : ∀ e ∈ P, ∫⁻ x, ENNReal.ofReal |F x e| ^ q ∂μ ≤ c) :
    qn μ q (fun x => lev P (F x) q) ≤ ((P.card : ℝ≥0∞) * c) ^ (1 / q) := by
  unfold qn lev
  gcongr
  simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  rw [lintegral_finsetSum _ fun e he => ((hF e he).abs.ennreal_ofReal).pow_const _]
  calc ∑ e ∈ P, ∫⁻ x, ENNReal.ofReal |F x e| ^ q ∂μ ≤ ∑ e ∈ P, c := Finset.sum_le_sum hc
    _ = (P.card : ℝ≥0∞) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Selection on an event of positive probability** (G p. 20, Step 3): if `∫⁻ M^p ≤ A`, `∫⁻ W^q ≤ B` with `W`
measurable (`M` need not be), and `A/R^p + B/t^q < 1`, then some point of any almost-sure event has `M ≤ R` and
`W ≤ t`. -/
theorem exists_good [IsProbabilityMeasure μ] {M W : α → ℝ≥0∞} (hW : Measurable W) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {R t A B : ℝ≥0∞} (hR0 : R ≠ 0) (hRt : R ≠ ⊤) (ht0 : t ≠ 0) (htt : t ≠ ⊤)
    (hA : ∫⁻ x, M x ^ p ∂μ ≤ A) (hB : ∫⁻ x, W x ^ q ∂μ ≤ B) (hAB : A / R ^ p + B / t ^ q < 1)
    {G : α → Prop} (hG : ∀ᵐ x ∂μ, G x) : ∃ x, G x ∧ M x ≤ R ∧ W x ≤ t := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hRp0 : R ^ p ≠ 0 := by positivity
  have hRpt : R ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hRt
  have htq0 : t ^ q ≠ 0 := by positivity
  have htqt : t ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le htt
  have hpt : ∀ᵐ x ∂μ, (1 : ℝ≥0∞) ≤ M x ^ p * (R ^ p)⁻¹ + W x ^ q * (t ^ q)⁻¹ := by
    filter_upwards [hG] with x hx
    by_cases hM : M x ≤ R
    · have hWt : t < W x := hcon x hx hM
      have : 1 ≤ W x ^ q * (t ^ q)⁻¹ := by
        rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl htq0) (Or.inl htqt), one_mul]
        exact ENNReal.rpow_le_rpow hWt.le hq.le
      exact this.trans le_add_self
    · rw [not_le] at hM
      have : 1 ≤ M x ^ p * (R ^ p)⁻¹ := by
        rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hRp0) (Or.inl hRpt), one_mul]
        exact ENNReal.rpow_le_rpow hM.le hp.le
      exact this.trans le_self_add
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ x, (M x ^ p * (R ^ p)⁻¹ + W x ^ q * (t ^ q)⁻¹) ∂μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae hpt
  rw [lintegral_add_right _ ((hW.pow_const q).mul_const _), lintegral_mul_const' _ _ (by simpa using hRp0),
    lintegral_mul_const' _ _ (by simpa using htq0)] at h1
  have : (∫⁻ x, M x ^ p ∂μ) * (R ^ p)⁻¹ + (∫⁻ x, W x ^ q ∂μ) * (t ^ q)⁻¹ ≤ A / R ^ p + B / t ^ q := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    gcongr
  exact absurd (h1.trans this) (not_le.2 hAB)


/-- `(card · c^q)^{1/q}` for a level with `card ≤ K 2^{2dn}` and per-element size `c₀ (κ 2^{-n})^{3/8}`, when
`8 d ≤ q`: at most `K^{1/q} c₀ κ^{3/8} (2^{-1/8})^n`. -/
theorem level_real_le {d : ℕ} {q K c₀ κ : ℝ} (hq : 8 * (d : ℝ) ≤ q) (hq0 : 0 < q) (hK : 0 ≤ K) (hc₀ : 0 ≤ c₀)
    (hκ : 0 ≤ κ) (n : ℕ) {card : ℝ} (hcard0 : 0 ≤ card) (hcard : card ≤ K * 2 ^ (2 * d * n)) :
    (card * (c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ)) ^ q) ^ (1 / q) ≤
      K ^ (1 / q) * c₀ * κ ^ (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hc : 0 ≤ c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by positivity
  rw [Real.mul_rpow hcard0 (by positivity), ← Real.rpow_mul hc, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hc1 : card ^ (1 / q) ≤ K ^ (1 / q) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
    calc card ^ (1 / q) ≤ (K * 2 ^ (2 * d * n)) ^ (1 / q) := Real.rpow_le_rpow hcard0 hcard (by positivity)
      _ = K ^ (1 / q) * ((2 : ℝ) ^ ((2 * d * n : ℕ) : ℝ)) ^ (1 / q) := by
          rw [Real.mul_rpow hK (by positivity), Real.rpow_natCast]
      _ = K ^ (1 / q) * (2 : ℝ) ^ ((2 * d * n : ℝ) / q) := by
          rw [← Real.rpow_mul h2.le]; push_cast; ring_nf
      _ ≤ K ^ (1 / q) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
          rw [div_le_div_iff₀ hq0 (by norm_num)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
  have e1 : (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) = κ ^ (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ n := by
    rw [Real.mul_rpow hκ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)), ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
  have e2 : (2 : ℝ) ^ ((n : ℝ) / 4) * ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ n = ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow h2.le, Real.inv_rpow h2.le, ← Real.rpow_neg h2.le,
      ← Real.rpow_neg h2.le, ← Real.rpow_add h2]
    ring_nf
  calc card ^ (1 / q) * (c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ))
      ≤ K ^ (1 / q) * (2 : ℝ) ^ ((n : ℝ) / 4) * (c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ)) := by gcongr
    _ = K ^ (1 / q) * c₀ * κ ^ (3 / 8 : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 4) * ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ n) := by
        rw [e1]; ring
    _ = _ := by rw [e2]

/-- One level in `ℝ≥0∞`. -/
theorem qn_lev_level {ι : Type*} {d : ℕ} (P : Finset ι) {F : α → ι → ℝ}
    (hF : ∀ e ∈ P, Measurable fun x => F x e) {q K c₀ κ : ℝ} (hq : 8 * (d : ℝ) ≤ q) (hq0 : 0 < q) (hK : 0 ≤ K)
    (hc₀ : 0 ≤ c₀) (hκ : 0 ≤ κ) (n : ℕ) (hcard : (P.card : ℝ) ≤ K * 2 ^ (2 * d * n))
    (hm : ∀ e ∈ P, ∫⁻ x, ENNReal.ofReal |F x e| ^ q ∂μ ≤
      ENNReal.ofReal (c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ)) ^ q) :
    qn μ q (fun x => lev P (F x) q) ≤
      ENNReal.ofReal (K ^ (1 / q) * c₀ * κ ^ (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n) := by
  refine (qn_lev_le P hF hq0 hm).trans ?_
  have hc : 0 ≤ c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hc hq0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (level_real_le hq hq0 hK hc₀ hκ n (by positivity) hcard)

theorem tsum_ofReal_geom {a : ℝ} (ha : 0 ≤ a) :
    ∑' n : ℕ, ENNReal.ofReal (a * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n) =
      ENNReal.ofReal (a / (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ))) := by
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hr1 : (1 / 2 : ℝ) ^ (1 / 8 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hs : Summable fun n : ℕ => a * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
    ← div_eq_mul_inv]

/-- All levels: `qn(∑' n, lev_n) ≤ K^{1/q} c₀ κ^{3/8} / (1 − 2^{-1/8})`. -/
theorem qn_tsum_lev {ι : Type*} {d : ℕ} (P : ℕ → Finset ι) {F : α → ι → ℝ}
    (hF : ∀ n, ∀ e ∈ P n, Measurable fun x => F x e) {q K c₀ κ : ℝ} (hq : 8 * (d : ℝ) ≤ q) (hq1 : 1 ≤ q)
    (hK : 0 ≤ K) (hc₀ : 0 ≤ c₀) (hκ : 0 ≤ κ) (hcard : ∀ n, ((P n).card : ℝ) ≤ K * 2 ^ (2 * d * n))
    (hm : ∀ n, ∀ e ∈ P n, ∫⁻ x, ENNReal.ofReal |F x e| ^ q ∂μ ≤
      ENNReal.ofReal (c₀ * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ)) ^ q) :
    qn μ q (fun x => ∑' n, lev (P n) (F x) q) ≤
      ENNReal.ofReal (K ^ (1 / q) * c₀ * κ ^ (3 / 8 : ℝ) / (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ))) := by
  have hq0 : 0 < q := by linarith
  refine (qn_tsum hq1 fun n => (measurable_lev (P n) (hF n) q).aemeasurable).trans ?_
  calc ∑' n, qn μ q (fun x => lev (P n) (F x) q)
      ≤ ∑' n : ℕ, ENNReal.ofReal (K ^ (1 / q) * c₀ * κ ^ (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ n) :=
        ENNReal.tsum_le_tsum fun n => qn_lev_level (P n) (hF n) hq hq0 hK hc₀ hκ n (hcard n) (hm n)
    _ = _ := tsum_ofReal_geom (by positivity)

end Gen






/-- The metric error of a pair against the deterministic power and the Gaussian pairing. -/
def errF (ρ : ContMetric d) (L : Rd d → Rd d → ℝ) (a ξ : ℝ) (u v : Rd d) : ℝ :=
  ρ.1 (u, v) - ‖u - v‖ ^ a - ξ * L u v

theorem rho_chain_lower (ρ : ContMetric d) (x : ℕ → Rd d) (N : ℕ) :
    ρ.1 (0, x 0) - ∑ n ∈ Finset.range N, ρ.1 (x n, x (n + 1)) ≤ ρ.1 (0, x N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := ρ.2.triangle 0 (x (N + 1)) (x N)
    have h2 := ρ.2.symm (x (N + 1)) (x N)
    linarith

theorem rho_chain_lower' (ρ : ContMetric d) (y : ℕ → Rd d) (o : Rd d) (N : ℕ) :
    ρ.1 (y 0, o) - ∑ n ∈ Finset.range N, ρ.1 (y n, y (n + 1)) ≤ ρ.1 (y N, o) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := ρ.2.triangle (y N) (y (N + 1)) o
    linarith

/-- **The deterministic chain inequality** (G p. 17, Step 2–3, in the form used for Lemma 7.4): for a continuous metric
`ρ`, a continuous symmetric pairing `L`, chains `x n → z` (anchored at `0`) and `y n → z` (anchored at `o`), with
`Er(u,v) = ρ(u,v) − |u−v|^a − ξ L(u,v)`, the triangle defects `D'_n` (triangle `x_{n+1}, x_n, o`), `D⁻_n` (triangle
`y_n, y_{n+1}, o`) and `T₀` (triangle `0, x_0, o`):
`ρ(0,z) + ρ(z,o) − ρ(0,o) ≥ P_x + P_y − |o|^a − S_e − ξ S_g`. -/
theorem chain_lower_det (ρ : ContMetric d) {L : Rd d → Rd d → ℝ}
    (hLc : Continuous fun p : Rd d × Rd d => L p.1 p.2) (hLs : ∀ u v, L u v = L v u)
    {a ξ : ℝ} (hξ : 0 ≤ ξ) {x y : ℕ → Rd d} {z o : Rd d} (hx : Tendsto x atTop (𝓝 z))
    (hy : Tendsto y atTop (𝓝 z)) {Px Py Se Sg : ℝ}
    (hPx : ∀ N, Px ≤ ‖x 0‖ ^ a - ∑ n ∈ Finset.range N, ‖x n - x (n + 1)‖ ^ a)
    (hPy : ∀ N, Py ≤ ‖y 0 - o‖ ^ a - ∑ n ∈ Finset.range N, ‖y n - y (n + 1)‖ ^ a)
    (hSe : ∀ N, |errF ρ L a ξ 0 (x 0)| + ∑ n ∈ Finset.range N, |errF ρ L a ξ (x n) (x (n + 1))| +
      |errF ρ L a ξ (y 0) o| + ∑ n ∈ Finset.range N, |errF ρ L a ξ (y n) (y (n + 1))| +
      |errF ρ L a ξ 0 o| ≤ Se)
    (hSg : ∀ N, |L 0 (x 0) + L (x 0) o - L 0 o| +
      ∑ n ∈ Finset.range N, |L (x (n + 1)) (x n) + L (x n) o - L (x (n + 1)) o| +
      ∑ n ∈ Finset.range N, |L (y n) (y (n + 1)) + L (y (n + 1)) o - L (y n) o| ≤ Sg) :
    Px + Py - ‖(0 : Rd d) - o‖ ^ a - Se - ξ * Sg ≤ ρ.1 (0, z) + ρ.1 (z, o) - ρ.1 (0, o) := by
  set c := Px + Py - ‖(0 : Rd d) - o‖ ^ a - Se - ξ * Sg
  set f : ℕ → ℝ := fun N => ξ * |L (y N) o - L (x N) o| + ρ.1 (x N, z) + ρ.1 (y N, z) with hf
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => L (y N) o - L (x N) o) atTop (𝓝 (L z o - L z o)) :=
      ((hLc.tendsto (z, o)).comp (hy.prodMk_nhds tendsto_const_nhds)).sub
        ((hLc.tendsto (z, o)).comp (hx.prodMk_nhds tendsto_const_nhds))
    have h2 : Tendsto (fun N => ρ.1 (x N, z)) atTop (𝓝 (ρ.1 (z, z))) :=
      (ρ.1.continuous.tendsto (z, z)).comp (hx.prodMk_nhds tendsto_const_nhds)
    have h3 : Tendsto (fun N => ρ.1 (y N, z)) atTop (𝓝 (ρ.1 (z, z))) :=
      (ρ.1.continuous.tendsto (z, z)).comp (hy.prodMk_nhds tendsto_const_nhds)
    have := ((h1.abs.const_mul ξ).add h2).add h3
    rw [sub_self, abs_zero, mul_zero, zero_add, ρ.2.self_eq_zero, add_zero] at this
    exact this
  have key : ∀ N, c - f N ≤ ρ.1 (0, z) + ρ.1 (z, o) - ρ.1 (0, o) := by
    intro N
    have k1 := rho_chain_lower ρ x N
    have k2 := rho_chain_lower' ρ y o N
    have k3 := ρ.2.triangle 0 z (x N)
    have k3' := ρ.2.symm z (x N)
    have k4 := ρ.2.triangle (y N) z o
    have k4' := ρ.2.symm (y N) z
    -- expansions
    have e0 : ρ.1 (0, x 0) = ‖x 0‖ ^ a + ξ * L 0 (x 0) + errF ρ L a ξ 0 (x 0) := by
      simp only [errF, zero_sub, norm_neg]; ring
    have eo : ρ.1 (0, o) = ‖(0 : Rd d) - o‖ ^ a + ξ * L 0 o + errF ρ L a ξ 0 o := by
      simp only [errF]; ring
    have ey : ρ.1 (y 0, o) = ‖y 0 - o‖ ^ a + ξ * L (y 0) o + errF ρ L a ξ (y 0) o := by
      simp only [errF]; ring
    have ex : ∑ n ∈ Finset.range N, ρ.1 (x n, x (n + 1)) =
        ∑ n ∈ Finset.range N, ‖x n - x (n + 1)‖ ^ a + ξ * ∑ n ∈ Finset.range N, L (x n) (x (n + 1)) +
          ∑ n ∈ Finset.range N, errF ρ L a ξ (x n) (x (n + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [errF]; ring
    have eyy : ∑ n ∈ Finset.range N, ρ.1 (y n, y (n + 1)) =
        ∑ n ∈ Finset.range N, ‖y n - y (n + 1)‖ ^ a + ξ * ∑ n ∈ Finset.range N, L (y n) (y (n + 1)) +
          ∑ n ∈ Finset.range N, errF ρ L a ξ (y n) (y (n + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [errF]; ring
    -- the Gaussian telescoping
    have tx : ∑ n ∈ Finset.range N, (L (x (n + 1)) (x n) + L (x n) o - L (x (n + 1)) o) =
        ∑ n ∈ Finset.range N, L (x n) (x (n + 1)) + (L (x 0) o - L (x N) o) := by
      rw [← Finset.sum_range_sub' (fun n => L (x n) o) N, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hLs (x (n + 1)) (x n)]; ring
    have ty : ∑ n ∈ Finset.range N, (L (y n) (y (n + 1)) + L (y (n + 1)) o - L (y n) o) =
        ∑ n ∈ Finset.range N, L (y n) (y (n + 1)) - (L (y 0) o - L (y N) o) := by
      rw [← Finset.sum_range_sub' (fun n => L (y n) o) N, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    -- error and Gaussian bounds
    have hE := hSe N
    have hG := hSg N
    have a1 := neg_abs_le (errF ρ L a ξ 0 (x 0))
    have a2 := neg_abs_le (errF ρ L a ξ (y 0) o)
    have a3 := le_abs_self (errF ρ L a ξ 0 o)
    have a4 : ∑ n ∈ Finset.range N, errF ρ L a ξ (x n) (x (n + 1)) ≤
        ∑ n ∈ Finset.range N, |errF ρ L a ξ (x n) (x (n + 1))| :=
      Finset.sum_le_sum fun n _ => le_abs_self _
    have a5 : ∑ n ∈ Finset.range N, errF ρ L a ξ (y n) (y (n + 1)) ≤
        ∑ n ∈ Finset.range N, |errF ρ L a ξ (y n) (y (n + 1))| :=
      Finset.sum_le_sum fun n _ => le_abs_self _
    have g1 := neg_abs_le (L 0 (x 0) + L (x 0) o - L 0 o)
    have g2 : ∑ n ∈ Finset.range N, (L (x (n + 1)) (x n) + L (x n) o - L (x (n + 1)) o) ≤
        ∑ n ∈ Finset.range N, |L (x (n + 1)) (x n) + L (x n) o - L (x (n + 1)) o| :=
      Finset.sum_le_sum fun n _ => le_abs_self _
    have g3 : ∑ n ∈ Finset.range N, (L (y n) (y (n + 1)) + L (y (n + 1)) o - L (y n) o) ≤
        ∑ n ∈ Finset.range N, |L (y n) (y (n + 1)) + L (y (n + 1)) o - L (y n) o| :=
      Finset.sum_le_sum fun n _ => le_abs_self _
    have gsum : -Sg ≤ (L 0 (x 0) + L (x 0) o - L 0 o) -
        ∑ n ∈ Finset.range N, (L (x (n + 1)) (x n) + L (x n) o - L (x (n + 1)) o) -
        ∑ n ∈ Finset.range N, (L (y n) (y (n + 1)) + L (y (n + 1)) o - L (y n) o) := by linarith
    have gξ := mul_le_mul_of_nonneg_left gsum hξ
    have hab := neg_abs_le (L (y N) o - L (x N) o)
    have hab' := mul_le_mul_of_nonneg_left hab hξ
    have hPx' := hPx N
    have hPy' := hPy N
    simp only [hf, c]
    rw [tx, ty] at gξ
    rw [e0, ex] at k1
    rw [ey, eyy] at k2
    nlinarith
  exact le_of_tendsto' (by simpa using (tendsto_const_nhds (x := c)).sub hlim) key






/-- The plus chain of Lemma 7.4 (`τ = 1`, `β = 3/4`). -/
abbrev xP (κ R : ℝ) (z : Rd d) (n : ℕ) : Rd d := chainPlus (3 / 4) κ 1 R z n

/-- The minus chain of Lemma 7.4 (`τ = 1`, `β = 3/4`): `y_n = e₁ − x_n(e₁ − z)`. -/
abbrev yM (κ R : ℝ) (z : Rd d) (n : ℕ) : Rd d := chainMinus (3 / 4) κ 1 R z n

/-- The midpoint cylinder `{z : t = 1/2, |v| ≤ R}`. -/
def midCyl (d : ℕ) (R : ℝ) : Set (Rd d) := {z | horiz z = 1 / 2 ∧ ‖transv z‖ ≤ R}

section Facts

variable {κ R : ℝ} {z : Rd d}

theorem midCyl_reflect (hd : 0 < d) (hz : z ∈ midCyl d R) : e₁ d - z ∈ midCyl d R := by
  refine ⟨?_, ?_⟩
  · rw [horiz_e₁_sub hd, hz.1]; norm_num
  · rw [norm_transv_e₁_sub hd]; exact hz.2

theorem yM_eq (z : Rd d) (n : ℕ) : yM κ R z n = e₁ d - xP κ R (e₁ d - z) n := rfl

theorem horiz_xP_bounds (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    1 / 4 ≤ horiz (xP κ R z n) ∧ 1 / 8 ≤ 1 - horiz (xP κ R z n) := by
  have := horiz_chainPlus_bounds (β := 3 / 4) (R := R) (z := z) hd hκ hκ' one_pos (by rw [hz.1]; norm_num)
    (by rw [hz.1]; norm_num) n
  simpa using this

theorem norm_transv_xP_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hz : z ∈ midCyl d R)
    (n : ℕ) : ‖transv (xP κ R z n)‖ ≤ (2 + √d) * R :=
  norm_transv_chainPlus_le' hd hκ (by linarith) hR (by norm_num) (by linarith [hz.2]) n

theorem norm_xP_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hR1 : R ≤ 1)
    (hz : z ∈ midCyl d R) (n : ℕ) : ‖xP κ R z n‖ ≤ 3 + √d := by
  have h1 := horiz_xP_bounds hd hκ hκ' hz n
  have h2 := norm_transv_xP_le hd hκ hκ' hR hz n
  have h3 := norm_le_abs_horiz_add hd (xP κ R z n)
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  rw [abs_of_nonneg (by linarith)] at h3
  nlinarith

theorem norm_yM_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hR1 : R ≤ 1)
    (hz : z ∈ midCyl d R) (n : ℕ) : ‖yM κ R z n‖ ≤ 4 + √d := by
  rw [yM_eq]
  have h := norm_xP_le hd hκ hκ' hR hR1 (midCyl_reflect hd hz) n
  calc ‖e₁ d - xP κ R (e₁ d - z) n‖ ≤ ‖e₁ d‖ + ‖xP κ R (e₁ d - z) n‖ := norm_sub_le _ _
    _ ≤ 1 + (3 + √d) := by rw [HigherDimLFPP.Lower.norm_e₁ hd]; linarith
    _ = 4 + √d := by ring

theorem xP_ne_succ (hd : 0 < d) (hκ : 0 < κ) (n : ℕ) : xP κ R z n ≠ xP κ R z (n + 1) := by
  intro h
  simp only [xP] at h
  have := (horiz_chainPlus_sub_succ_mem (β := 3 / 4) (R := R) hd hκ one_pos z n).1
  rw [h, sub_self] at this
  have := chainLen_pos hκ n
  linarith

theorem xP_ne_zero (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    xP κ R z n ≠ 0 := by
  intro h
  have := (horiz_xP_bounds hd hκ hκ' hz n).1
  rw [h, show horiz (0 : Rd d) = 0 from inner_zero_right _] at this
  linarith

theorem xP_ne_e₁ (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    xP κ R z n ≠ e₁ d := by
  intro h
  have := (horiz_xP_bounds hd hκ hκ' hz n).2
  rw [h, HigherDimLFPP.Lower.horiz_e₁ hd] at this
  linarith

theorem yM_ne_succ (hd : 0 < d) (hκ : 0 < κ) (n : ℕ) : yM κ R z n ≠ yM κ R z (n + 1) := by
  rw [yM_eq, yM_eq]
  intro h
  exact xP_ne_succ hd hκ n (sub_right_injective h)

theorem yM_ne_e₁ (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    yM κ R z n ≠ e₁ d := by
  rw [yM_eq]
  intro h
  exact xP_ne_zero hd hκ hκ' (midCyl_reflect hd hz) n (by
    have := congrArg (fun x => e₁ d - x) h
    simpa using this)

theorem norm_xP_succ_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hR1 : R ≤ 1) (n : ℕ) :
    ‖xP κ R z n - xP κ R z (n + 1)‖ ≤ (3 / 2 + √d) * chainLen κ n ^ (3 / 4 : ℝ) := by
  have := norm_chainPlus_succ_le' (β := 3 / 4) (z := z) hd hκ (by linarith) one_pos hR hR1 (by norm_num)
    (by norm_num) n
  simpa using this

theorem norm_yM_succ_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hR1 : R ≤ 1) (n : ℕ) :
    ‖yM κ R z n - yM κ R z (n + 1)‖ ≤ (3 / 2 + √d) * chainLen κ n ^ (3 / 4 : ℝ) := by
  rw [norm_chainMinus_succ]
  exact norm_xP_succ_le hd hκ hκ' hR hR1 n

/-- `‖e‖^{1/2} ≤ (3/2 + √d)^{1/2} (κ 2^{-n})^{3/8}` for the chain edges. -/
theorem sqrt_edge_le {e κ : ℝ} {n : ℕ} (hκ : 0 < κ) (he0 : 0 ≤ e) (he : e ≤ (3 / 2 + √d) * chainLen κ n ^ (3 / 4 : ℝ)) :
    e ^ (1 / 2 : ℝ) ≤ (3 / 2 + √d) ^ (1 / 2 : ℝ) * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by
  have hl : 0 ≤ chainLen κ n := (chainLen_pos hκ n).le
  calc e ^ (1 / 2 : ℝ) ≤ ((3 / 2 + √d) * chainLen κ n ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow he0 he (by norm_num)
    _ = (3 / 2 + √d) ^ (1 / 2 : ℝ) * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl]
        unfold chainLen; norm_num

theorem segment_sub_left (o a b : Rd d) :
    segment ℝ (o - a) (o - b) = (fun x => o - x) '' segment ℝ a b := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
    have : o = s • o + t • o := by rw [← add_smul, hst, one_smul]
    simp only
    conv_lhs => rw [this]
    simp only [smul_sub]; abel
  · rintro ⟨w, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have : o = s • o + t • o := by rw [← add_smul, hst, one_smul]
    conv_rhs => rw [this]
    simp only [smul_sub]; abel

theorem infDist_sub_left (o u a b : Rd d) :
    Metric.infDist (o - u) (segment ℝ (o - a) (o - b)) = Metric.infDist u (segment ℝ a b) := by
  rw [segment_sub_left]
  exact Metric.infDist_image (Φ := fun x => o - x) (IsometryEquiv.subLeft o).isometry

/-- Altitude of the triangle `(x_{n+1}, x_n, e₁)` (middle vertex `x_n`). -/
theorem infDist_xP_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hz : z ∈ midCyl d R) (n : ℕ) :
    Metric.infDist (xP κ R z n) (segment ℝ (xP κ R z (n + 1)) (e₁ d)) ≤
      altConst d * (R * chainLen κ n ^ (3 / 4 : ℝ)) := by
  rw [segment_symm]
  have := infDist_chainPlus_e₁_le (β := 3 / 4) (z := z) hd hκ hκ' one_pos hR (by norm_num) (by norm_num)
    (by rw [hz.1]; norm_num) (by rw [hz.1]; norm_num) (by linarith [hz.2]) n
  simpa using this

/-- Altitude of the triangle `(y_n, y_{n+1}, e₁)` (middle vertex `y_{n+1}`). -/
theorem infDist_yM_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hz : z ∈ midCyl d R) (n : ℕ) :
    Metric.infDist (yM κ R z (n + 1)) (segment ℝ (yM κ R z n) (e₁ d)) ≤
      altConst d * (R * chainLen κ n ^ (3 / 4 : ℝ)) := by
  have hz' := midCyl_reflect hd hz
  have key := infDist_sub_left (e₁ d) (xP κ R (e₁ d - z) (n + 1)) (xP κ R (e₁ d - z) n) 0
  rw [sub_zero] at key
  rw [yM_eq, yM_eq, key, segment_symm]
  have := infDist_chainPlus_succ_le (β := 3 / 4) (z := e₁ d - z) hd hκ (by linarith) one_pos hR (by norm_num)
    (by norm_num) (by rw [hz'.1]; norm_num) (by linarith [hz'.2]) n
  simpa using this

/-- The coarse point is within `(2 + √d) R` of `[0, e₁]`. -/
theorem infDist_xP_zero_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hz : z ∈ midCyl d R) :
    Metric.infDist (xP κ R z 0) (segment ℝ 0 (e₁ d)) ≤ (2 + √d) * R :=
  infDist_chainPlus_segment_le hd hκ hκ' one_pos hR (by norm_num) (by rw [hz.1]; norm_num)
    (by rw [hz.1]; norm_num) (by linarith [hz.2]) 0

theorem norm_xP_sub_e₁_ge (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    1 / 8 ≤ ‖xP κ R z n - e₁ d‖ := by
  have h1 := (horiz_xP_bounds hd hκ hκ' hz n).2
  have h2 := HigherDimLFPP.Lower.abs_horiz_le (xP κ R z n - e₁ d) hd
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ hd] at h2
  have := neg_abs_le (horiz (xP κ R z n) - 1)
  linarith

theorem norm_yM_sub_e₁_ge (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hz : z ∈ midCyl d R) (n : ℕ) :
    1 / 4 ≤ ‖yM κ R z n - e₁ d‖ := by
  rw [yM_eq, sub_sub_cancel_left, norm_neg]
  have h1 := (horiz_xP_bounds hd hκ hκ' (midCyl_reflect hd hz) n).1
  have h2 := HigherDimLFPP.Lower.abs_horiz_le (xP κ R (e₁ d - z) n) hd
  linarith [le_abs_self (horiz (xP κ R (e₁ d - z) n))]

end Facts


/-! ## The pointwise chain bound on a fixed sample -/

/-- The metric-error part of `W` (finite sets of coarse points and of level-`n` edges of both chains). -/
def Werr (ρ : ContMetric d) (L : Rd d → Rd d → ℝ) (a ξ q : ℝ) (SP SM : Finset (Rd d))
    (EP EM : ℕ → Finset (Rd d × Rd d)) : ℝ≥0∞ :=
  lev SP (fun s => errF ρ L a ξ 0 s) q + ∑' n, lev (EP n) (fun e => errF ρ L a ξ e.1 e.2) q +
    lev SM (fun s => errF ρ L a ξ s (e₁ d)) q + ∑' n, lev (EM n) (fun e => errF ρ L a ξ e.1 e.2) q +
    ENNReal.ofReal |errF ρ L a ξ 0 (e₁ d)|

/-- The Gaussian part of `W` (triangle defects). -/
def Wgau (L : Rd d → Rd d → ℝ) (q : ℝ) (SP : Finset (Rd d)) (EP EM : ℕ → Finset (Rd d × Rd d)) : ℝ≥0∞ :=
  lev SP (fun s => L 0 s + L s (e₁ d) - L 0 (e₁ d)) q +
    ∑' n, lev (EP n) (fun e => L e.2 e.1 + L e.1 (e₁ d) - L e.2 (e₁ d)) q +
    ∑' n, lev (EM n) (fun e => L e.1 e.2 + L e.2 (e₁ d) - L e.1 (e₁ d)) q

theorem le_toReal_of_ofReal_le {x : ℝ} {E : ℝ≥0∞} (hE : E ≠ ⊤) (h : ENNReal.ofReal x ≤ E) : x ≤ E.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hE).1 h

theorem ofReal_add5_le (a b c e f : ℝ) :
    ENNReal.ofReal (a + b + c + e + f) ≤
      ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal e + ENNReal.ofReal f := by
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  exact ENNReal.ofReal_add_le

theorem ofReal_add3_le (a b c : ℝ) :
    ENNReal.ofReal (a + b + c) ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c := by
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  exact ENNReal.ofReal_add_le

theorem ofReal_sum_abs_le_tsum {f : ℕ → ℝ} {g : ℕ → ℝ≥0∞} (h : ∀ n, ENNReal.ofReal |f n| ≤ g n) (N : ℕ) :
    ENNReal.ofReal (∑ n ∈ Finset.range N, |f n|) ≤ ∑' n, g n := by
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _]
  exact (Finset.sum_le_sum fun n _ => h n).trans (ENNReal.sum_le_tsum _)

/-- **The pointwise form of (7.9)** (G p. 20, Steps 1–2) on one sample: with `W_err`, `W_gau` built from finite sets
containing all coarse points and all chain edges of the midpoint cylinder, for every `z = (1/2, v)`, `|v| ≤ R`:
`ρ(0,z) + ρ(z,e₁) − ρ(0,e₁) ≥ |z|^a + |e₁ − z|^a − 1 − 2A κ^{1/2} R² − 2B κ^{9/16} (1 − a) − W_err − ξ W_gau`. -/
theorem chain_pointwise (hd : 0 < d) (ρ : ContMetric d) {L : Rd d → Rd d → ℝ}
    (hLc : Continuous fun p : Rd d × Rd d => L p.1 p.2) (hLs : ∀ u v, L u v = L v u)
    {a ξ q κ R : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) (hξ : 0 ≤ ξ) (hq : 0 < q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24)
    (hR : 0 < R) (hR1 : R ≤ 1) {SP SM : Finset (Rd d)} {EP EM : ℕ → Finset (Rd d × Rd d)}
    (hSP : ∀ z ∈ midCyl d R, xP κ R z 0 ∈ SP) (hSM : ∀ z ∈ midCyl d R, yM κ R z 0 ∈ SM)
    (hEP : ∀ z ∈ midCyl d R, ∀ n, (xP κ R z n, xP κ R z (n + 1)) ∈ EP n)
    (hEM : ∀ z ∈ midCyl d R, ∀ n, (yM κ R z n, yM κ R z (n + 1)) ∈ EM n)
    (hWe : Werr ρ L a ξ q SP SM EP EM ≠ ⊤) (hWg : Wgau L q SP EP EM ≠ ⊤) {z : Rd d} (hz : z ∈ midCyl d R) :
    ‖z‖ ^ a + ‖e₁ d - z‖ ^ a - 1 -
        2 * (chainLossConst d (3 / 4) * κ ^ (2 * (3 / 4 : ℝ) - 1) * R ^ 2) -
        2 * (powerConst d (3 / 4) * κ ^ (3 * (3 / 4 : ℝ) / 4) * (1 - a)) -
        (Werr ρ L a ξ q SP SM EP EM).toReal - ξ * (Wgau L q SP EP EM).toReal ≤
      ρ.1 (0, z) + ρ.1 (z, e₁ d) - ρ.1 (0, e₁ d) := by
  have hz1 : (1 / 4 : ℝ) ≤ horiz z := by rw [hz.1]; norm_num
  have hz2 : horiz z ≤ 1 := by rw [hz.1]; norm_num
  have hz3 : (0 : ℝ) ≤ horiz z := by rw [hz.1]; norm_num
  have hz4 : horiz z ≤ 3 / 4 := by rw [hz.1]; norm_num
  have hv : ‖transv z‖ ≤ 2 * R := by linarith [hz.2]
  obtain ⟨hsx, hpx⟩ := chainPlus_power (β := 3 / 4) hd hκ (by linarith) hR hR1 (by norm_num) (by norm_num)
    hz1 hz2 hv ha
  obtain ⟨hsy, hpy⟩ := chainMinus_power (β := 3 / 4) hd hκ (by linarith) hR hR1 (by norm_num) (by norm_num)
    hz3 hz4 hv ha
  set A := chainLossConst d (3 / 4) * κ ^ (2 * (3 / 4 : ℝ) - 1) * R ^ 2
  set B := powerConst d (3 / 4) * κ ^ (3 * (3 / 4 : ℝ) / 4) * (1 - a)
  have c1 : ENNReal.ofReal |errF ρ L a ξ 0 (xP κ R z 0)| ≤ lev SP (fun s => errF ρ L a ξ 0 s) q :=
    le_lev (fun s => errF ρ L a ξ 0 s) hq (hSP z hz)
  have c2 : ∀ N, ENNReal.ofReal (∑ n ∈ Finset.range N, |errF ρ L a ξ (xP κ R z n) (xP κ R z (n + 1))|) ≤
      ∑' n, lev (EP n) (fun e => errF ρ L a ξ e.1 e.2) q := fun N =>
    ofReal_sum_abs_le_tsum (f := fun n => errF ρ L a ξ (xP κ R z n) (xP κ R z (n + 1)))
      (fun n => by
        have h := le_lev (fun e : Rd d × Rd d => errF ρ L a ξ e.1 e.2) hq (hEP z hz n)
        dsimp only at h
        exact h) N
  have c3 : ENNReal.ofReal |errF ρ L a ξ (yM κ R z 0) (e₁ d)| ≤ lev SM (fun s => errF ρ L a ξ s (e₁ d)) q :=
    le_lev (fun s => errF ρ L a ξ s (e₁ d)) hq (hSM z hz)
  have c4 : ∀ N, ENNReal.ofReal (∑ n ∈ Finset.range N, |errF ρ L a ξ (yM κ R z n) (yM κ R z (n + 1))|) ≤
      ∑' n, lev (EM n) (fun e => errF ρ L a ξ e.1 e.2) q := fun N =>
    ofReal_sum_abs_le_tsum (f := fun n => errF ρ L a ξ (yM κ R z n) (yM κ R z (n + 1)))
      (fun n => by
        have h := le_lev (fun e : Rd d × Rd d => errF ρ L a ξ e.1 e.2) hq (hEM z hz n)
        dsimp only at h
        exact h) N
  have d1 : ENNReal.ofReal |L 0 (xP κ R z 0) + L (xP κ R z 0) (e₁ d) - L 0 (e₁ d)| ≤
      lev SP (fun s => L 0 s + L s (e₁ d) - L 0 (e₁ d)) q :=
    le_lev (fun s => L 0 s + L s (e₁ d) - L 0 (e₁ d)) hq (hSP z hz)
  have d2 : ∀ N, ENNReal.ofReal (∑ n ∈ Finset.range N, |L (xP κ R z (n + 1)) (xP κ R z n) + L (xP κ R z n) (e₁ d) - L (xP κ R z (n + 1)) (e₁ d)|) ≤
      ∑' n, lev (EP n) (fun e => L e.2 e.1 + L e.1 (e₁ d) - L e.2 (e₁ d)) q := fun N =>
    ofReal_sum_abs_le_tsum (f := fun n => L (xP κ R z (n + 1)) (xP κ R z n) + L (xP κ R z n) (e₁ d) - L (xP κ R z (n + 1)) (e₁ d))
      (fun n => by
        have h := le_lev (fun e : Rd d × Rd d => L e.2 e.1 + L e.1 (e₁ d) - L e.2 (e₁ d)) hq (hEP z hz n)
        dsimp only at h
        exact h) N
  have d3 : ∀ N, ENNReal.ofReal (∑ n ∈ Finset.range N, |L (yM κ R z n) (yM κ R z (n + 1)) + L (yM κ R z (n + 1)) (e₁ d) - L (yM κ R z n) (e₁ d)|) ≤
      ∑' n, lev (EM n) (fun e => L e.1 e.2 + L e.2 (e₁ d) - L e.1 (e₁ d)) q := fun N =>
    ofReal_sum_abs_le_tsum (f := fun n => L (yM κ R z n) (yM κ R z (n + 1)) + L (yM κ R z (n + 1)) (e₁ d) - L (yM κ R z n) (e₁ d))
      (fun n => by
        have h := le_lev (fun e : Rd d × Rd d => L e.1 e.2 + L e.2 (e₁ d) - L e.1 (e₁ d)) hq (hEM z hz n)
        dsimp only at h
        exact h) N
  have key := chain_lower_det ρ hLc hLs hξ (x := xP κ R z) (y := yM κ R z) (o := e₁ d)
    (tendsto_chainPlus hd hκ one_pos hR (by norm_num) z) (tendsto_chainMinus hd hκ one_pos hR (by norm_num) z)
    (Px := ‖z‖ ^ a - A - B) (Py := ‖e₁ d - z‖ ^ a - A - B)
    (Se := (Werr ρ L a ξ q SP SM EP EM).toReal) (Sg := (Wgau L q SP EP EM).toReal)
    (fun N => by
      refine hpx.trans (sub_le_sub_left ?_ _)
      exact hsx.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (norm_nonneg _) _))
    (fun N => by
      rw [norm_sub_rev (yM κ R z 0)]
      refine hpy.trans (sub_le_sub_left ?_ _)
      exact hsy.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (norm_nonneg _) _))
    (fun N => le_toReal_of_ofReal_le hWe ((ofReal_add5_le _ _ _ _ _).trans
      (add_le_add (add_le_add (add_le_add (add_le_add c1 (c2 N)) c3) (c4 N)) le_rfl)))
    (fun N => le_toReal_of_ofReal_le hWg ((ofReal_add3_le _ _ _).trans
      (add_le_add (add_le_add d1 (d2 N)) (d3 N))))
  have h01 : ‖(0 : Rd d) - e₁ d‖ ^ a = 1 := by
    rw [zero_sub, norm_neg, HigherDimLFPP.Lower.norm_e₁ hd, Real.one_rpow]
  rw [h01] at key
  linarith

/-! ## The landed inputs -/

/-- F's `segPairing_spec` (PG-SP, `F/SegPairing.lean`) is a term of PairingFacts' `SegPairingSpecStmt`. -/
theorem segPairingSpec : SegPairingSpecStmt := F.segPairing_spec

/-- G Lemma 4.4 (4.9)–(4.10), unconditional: PG-L44's `pair_expansion` with PG-L43's `remainder_Lq` and PG-L42's
`euclid_good_event`, `maxDev_moment_uniform`. -/
theorem pairExp (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) (hR : 0 < R) :
    ∃ C₀ : ℝ, ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ x y : Rd d, x ∈ Metric.closedBall 0 R → y ∈ Metric.closedBall 0 R → x ≠ y →
        eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
            (normLGFLaw d) ≤
          ENNReal.ofReal (‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ * Real.sqrt (PairExp.mpNorm (q / 2) η) +
            Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2))) ∧
        eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y)
            (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ * Real.sqrt (PairExp.mpNorm (q / 2) η) +
            Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + ξ * |1 - ξ * distExp d ξ| + ξ ^ 2))) :=
  pair_expansion (remainder_Lq hd (euclid_good_event hd) (maxDev_moment_uniform hd)) hd hα hα1 R hR

/-! ## Per-edge moment bounds -/

theorem lintegral_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {q c : ℝ}
    (hq : 0 < q) (h : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal c) :
    ∫⁻ x, ENNReal.ofReal |X x| ^ q ∂μ ≤ ENNReal.ofReal c ^ q := by
  have hq' : ENNReal.ofReal q ≠ 0 := by simpa using hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le] at h
  have e : ∀ x, ‖X x‖ₑ = ENNReal.ofReal |X x| := fun x => (Real.enorm_eq_ofReal_abs (X x))
  simp_rw [e] at h
  have := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at this

theorem measurable_errF {D : DistRd d → ContMetric d} (hD : Measurable D) (a ξ : ℝ) (u v : Rd d) :
    Measurable fun g : DistRd d => errF (rho D g) (segLenPairing g) a ξ u v := by
  unfold errF segLenPairing
  exact ((p2_measurable_contMetric_apply (measurable_rho hD) (u, v)).sub measurable_const).sub
    (measurable_const.mul (measurable_const.mul (FaceMedian.measurable_segPairing u v)))

/-- The real form of the bound of Lemma 5.2 used for the chain triangles: `s ∈ [1/8, S]`, `H ≤ A u`, `u ∈ [0, 1]`. -/
theorem l52_real {C s H S A u : ℝ} (hs : 1 / 8 ≤ s) (hsS : s ≤ S) (hH0 : 0 ≤ H) (hH : H ≤ A * u) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hA : 0 ≤ A) :
    C * Real.sqrt (s * H) + C * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s)) ≤
      (max C 0 * (Real.sqrt (S * A) + 4 * A) + 1) * Real.sqrt u := by
  have hs0 : 0 < s := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hlog : Real.log (Real.exp 1 + 1 / s) ≤ 16 := by
    have h1 : 1 / s ≤ 8 := by rw [div_le_iff₀ hs0]; linarith
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 < Real.exp 1 + 1 / s := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsq : Real.sqrt (Real.log (Real.exp 1 + 1 / s)) ≤ 4 := by
    calc Real.sqrt (Real.log (Real.exp 1 + 1 / s)) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hlog
      _ = 4 := by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsql0 : 0 ≤ Real.sqrt (Real.log (Real.exp 1 + 1 / s)) := Real.sqrt_nonneg _
  set Cp := max C 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hCC : C ≤ Cp := le_max_left _ _
  have hsu : Real.sqrt u ≤ 1 := by rw [Real.sqrt_le_one]; exact hu1
  have hu_le : u ≤ Real.sqrt u := by
    have := Real.sq_sqrt hu0
    nlinarith [Real.sqrt_nonneg u]
  have t1 : C * Real.sqrt (s * H) ≤ Cp * (Real.sqrt (S * A) * Real.sqrt u) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.sqrt (s * H) ≤ Real.sqrt (S * A * u) := Real.sqrt_le_sqrt (by
      calc s * H ≤ S * H := mul_le_mul_of_nonneg_right hsS hH0
        _ ≤ S * (A * u) := mul_le_mul_of_nonneg_left hH hS0
        _ = S * A * u := by ring)
    calc C * Real.sqrt (s * H) ≤ Cp * Real.sqrt (s * H) := mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _)
      _ ≤ Cp * Real.sqrt (S * A * u) := mul_le_mul_of_nonneg_left this hCp
  have t2 : C * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s)) ≤ Cp * (4 * A * Real.sqrt u) := by
    calc C * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s)) ≤ Cp * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s)) := by
          gcongr
      _ ≤ Cp * (A * u) * 4 := by gcongr
      _ ≤ Cp * (A * Real.sqrt u) * 4 := by gcongr
      _ = Cp * (4 * A * Real.sqrt u) := by ring
  have : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  nlinarith

/-- `√(R ℓ_n^{3/4}) = √R (κ 2^{-n})^{3/8}`. -/
theorem sqrt_R_chainLen {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (n : ℕ) :
    Real.sqrt (R * chainLen κ n ^ (3 / 4 : ℝ)) = Real.sqrt R * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by
  rw [Real.sqrt_mul hR, Real.sqrt_eq_rpow (chainLen κ n ^ _), ← Real.rpow_mul (chainLen_nonneg hκ n)]
  unfold chainLen; norm_num

/-- A coarse level: `card ≤ K` and per-element `q`-th moments `≤ ofReal c ^ q` give `qn ≤ ofReal (K^{1/q} c)`. -/
theorem qn_lev_coarse {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (P : Finset ι) {F : α → ι → ℝ}
    (hF : ∀ e ∈ P, Measurable fun x => F x e) {q K c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hcard : (P.card : ℝ) ≤ K) (hm : ∀ e ∈ P, ∫⁻ x, ENNReal.ofReal |F x e| ^ q ∂μ ≤ ENNReal.ofReal c ^ q) :
    qn μ q (fun x => lev P (F x) q) ≤ ENNReal.ofReal (K ^ (1 / q) * c) := by
  refine (qn_lev_le P hF hq hm).trans ?_
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans hcard
  rw [ENNReal.ofReal_rpow_of_nonneg hc hq.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]
  gcongr

theorem qn_single {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {q c : ℝ} (hq : 0 < q)
    (hm : ∫⁻ x, ENNReal.ofReal |X x| ^ q ∂μ ≤ ENNReal.ofReal c ^ q) :
    qn μ q (fun x => ENNReal.ofReal |X x|) ≤ ENNReal.ofReal c := by
  unfold qn
  calc (∫⁻ x, ENNReal.ofReal |X x| ^ q ∂μ) ^ (1 / q) ≤ (ENNReal.ofReal c ^ q) ^ (1 / q) := by gcongr
    _ = ENNReal.ofReal c := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-! ## Elementary facts for Step 3 -/

theorem sixth_root {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ξ = a ^ 6 ∧ √ξ = a ^ 3 ∧ ξ ^ ((2 : ℝ) / 3) = a ^ 4 ∧
      a * Real.log (Real.exp 1 / ξ) ≤ 7 := by
  set a : ℝ := ξ ^ ((1 : ℝ) / 6) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 6) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  refine ⟨a, ha0, ha1, by rw [hpow]; norm_num, by rw [hpow, Real.sqrt_eq_rpow]; norm_num,
    by rw [hpow]; norm_num, ?_⟩
  have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hinv : a * (ξ⁻¹) ^ ((1 : ℝ) / 6) = 1 := by
    rw [ha, Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
  have hLeq : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  rw [hLeq, mul_add, mul_one]
  have : a * Real.log ξ⁻¹ ≤ 6 := by
    calc a * Real.log ξ⁻¹ ≤ a * ((ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6)) := mul_le_mul_of_nonneg_left hlog ha0.le
      _ = 6 := by rw [div_eq_mul_inv, ← mul_assoc, hinv]; norm_num
  linarith

/-- `ξ √ω ≤ ε ℓ + 7 (2 + 1/(2ε)) δ²` (`ω = ξ log²(e/ξ) + ℓ log(e/ℓ)`, `δ = ξ^{2/3}`; G (7.1)). -/
theorem omega_absorb {ξ l ε : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hl : 0 ≤ l) (hε : 0 < ε) :
    ξ * √(ξ * Real.log (Real.exp 1 / ξ) ^ 2 + l * Real.log (Real.exp 1 / l)) ≤
      ε * l + 7 * (2 + 1 / (2 * ε)) * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
  obtain ⟨a, ha0, ha1, hξa, hsq, hδ, haL⟩ := sixth_root hξ hξ1
  set L := Real.log (Real.exp 1 / ξ) with hL
  have hL1 : 1 ≤ L := one_le_log_exp_div hξ hξ1
  have hω1 : √(ξ * L ^ 2) = a ^ 3 * L := by
    rw [Real.sqrt_mul hξ.le, Real.sqrt_sq (by linarith), hsq]
  have hy := young71_general hξ hξ1 hl hε
  have hs : √(ξ * L ^ 2 + l * Real.log (Real.exp 1 / l)) ≤ a ^ 3 * L + √(l * Real.log (Real.exp 1 / l)) := by
    rw [← hω1]; exact sqrt_add_le_of_nonneg (by positivity)
  have h9 : a ^ 9 * L ≤ 7 * a ^ 8 := by
    have : a ^ 9 * L = a ^ 8 * (a * L) := by ring
    rw [this]; nlinarith [pow_pos ha0 8]
  have h12 : a ^ 12 * L ≤ 7 * a ^ 8 := by
    have e : a ^ 12 * L = a ^ 8 * (a ^ 3 * (a * L)) := by ring
    have h3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
    have : a ^ 3 * (a * L) ≤ 7 := by
      calc a ^ 3 * (a * L) ≤ 1 * (a * L) := mul_le_mul_of_nonneg_right h3 (by nlinarith)
        _ ≤ 7 := by linarith
    rw [e]; nlinarith [pow_pos ha0 8]
  have hξ2 : ξ ^ 2 = a ^ 12 := by rw [hξa]; ring
  rw [hξ2] at hy
  rw [hδ]
  have hc : 0 ≤ 1 + 1 / (2 * ε) := by positivity
  have hy2 : (1 + 1 / (2 * ε)) * a ^ 12 * L ≤ (1 + 1 / (2 * ε)) * (7 * a ^ 8) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h12 hc
  calc ξ * √(ξ * L ^ 2 + l * Real.log (Real.exp 1 / l))
      ≤ ξ * (a ^ 3 * L + √(l * Real.log (Real.exp 1 / l))) := mul_le_mul_of_nonneg_left hs hξ.le
    _ = a ^ 9 * L + ξ * √(l * Real.log (Real.exp 1 / l)) := by rw [hξa]; ring
    _ ≤ 7 * a ^ 8 + (ε * l + (1 + 1 / (2 * ε)) * (7 * a ^ 8)) := by linarith
    _ = ε * l + 7 * (2 + 1 / (2 * ε)) * (a ^ 4) ^ 2 := by ring

theorem xi_sqrt_delta {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : ξ * √(ξ ^ ((2 : ℝ) / 3)) = (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
  obtain ⟨a, ha0, -, hξa, -, hδ, -⟩ := sixth_root hξ hξ1
  rw [hδ, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), hξa]; ring

theorem xi_sq_le_delta_sq {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : ξ ^ 2 ≤ (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
  obtain ⟨a, ha0, ha1, hξa, -, hδ, -⟩ := sixth_root hξ hξ1
  rw [hδ, hξa, ← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one ha0.le ha1 (by norm_num)

theorem delta_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1 / 64) : ξ ^ ((2 : ℝ) / 3) ≤ 1 / 8 := by
  obtain ⟨a, ha0, ha1, hξa, hsq, hδ, -⟩ := sixth_root hξ (by linarith)
  have h3 : a ^ 3 ≤ 1 / 8 := by
    rw [← hsq]
    calc √ξ ≤ √(1 / 64) := Real.sqrt_le_sqrt hξ1
      _ = 1 / 8 := by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hδ]
  calc a ^ 4 = a * a ^ 3 := by ring
    _ ≤ 1 * (1 / 8) := by gcongr
    _ = 1 / 8 := by ring

theorem delta_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ _

theorem one_add_mul_log_two_le (l : ℝ) : 1 + l * Real.log 2 ≤ (2 : ℝ) ^ l := by
  rw [Real.rpow_def_of_pos two_pos]
  have := Real.add_one_le_exp (Real.log 2 * l)
  linarith [mul_comm l (Real.log 2)]

theorem two_rpow_le_midpoint (hd : 0 < d) {z : Rd d} (hz : horiz z = 1 / 2) {a : ℝ} (ha0 : 0 ≤ a) :
    (2 : ℝ) ^ (1 - a) ≤ ‖z‖ ^ a + ‖e₁ d - z‖ ^ a := by
  have h1 : 1 / 2 ≤ ‖z‖ := by
    have := HigherDimLFPP.Lower.abs_horiz_le z hd
    rw [hz, abs_of_pos (by norm_num)] at this; exact this
  have h2 : 1 / 2 ≤ ‖e₁ d - z‖ := by
    have := HigherDimLFPP.Lower.abs_horiz_le (e₁ d - z) hd
    rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ hd, hz] at this
    norm_num at this; linarith
  have e : (2 : ℝ) ^ (1 - a) = 2 * (1 / 2 : ℝ) ^ a := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]; ring
  rw [e]
  have := Real.rpow_le_rpow (by norm_num) h1 ha0
  have := Real.rpow_le_rpow (by norm_num) h2 ha0
  linarith

theorem norm_transv_le_infDist (hd : 0 < d) (z : Rd d) :
    ‖transv z‖ ≤ Metric.infDist z (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine (Metric.le_infDist ⟨0, left_mem_segment ℝ _ _⟩).2 fun w hw => ?_
  rw [segment_eq_image] at hw
  obtain ⟨θ, -, rfl⟩ := hw
  dsimp only
  rw [smul_zero, zero_add, dist_eq_norm]
  calc ‖transv z‖ = ‖transv (z - θ • e₁ d)‖ := by
        rw [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd, sub_zero]
    _ ≤ ‖z - θ • e₁ d‖ := HigherDimLFPP.Lower.norm_transv_le hd _

theorem infDist_le_maxDev (η : C(unitInterval, Rd d)) (t : unitInterval) :
    Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ STG.maxDev d η :=
  le_ciSup (f := fun t => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)))
    (isCompact_range ((Metric.continuous_infDist_pt _).comp η.continuous)).bddAbove t

theorem exists_cross (hd : 0 < d) (η : C(unitInterval, Rd d)) (h0 : η 0 = 0) (h1 : η 1 = e₁ d) :
    ∃ t : unitInterval, horiz (η t) = 1 / 2 := by
  have hc : Continuous fun t => horiz (η t) := by
    unfold horiz; exact continuous_const.inner η.continuous
  have hm : (1 / 2 : ℝ) ∈ Icc (horiz (η 0)) (horiz (η 1)) := by
    rw [h0, h1, HigherDimLFPP.Lower.horiz_zero, HigherDimLFPP.Lower.horiz_e₁ hd]; norm_num
  exact intermediate_value_univ (0 : unitInterval) 1 hc hm

theorem geod_eq (D : DistRd d → ContMetric d) (g : DistRd d) {η : C(unitInterval, Rd d)}
    (hη : IsConstSpeedGeod (D g) 0 (e₁ d) η) (t : unitInterval) :
    (rho D g).1 (0, η t) + (rho D g).1 (η t, e₁ d) - (rho D g).1 (0, e₁ d) = 0 := by
  obtain ⟨h0, h1, hs⟩ := hη
  have a1 := hs 0 t
  have a2 := hs t 1
  rw [h0] at a1
  rw [h1] at a2
  simp only [rho, ContMetric.smul_apply]
  rw [a1, a2]
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

theorem ratio_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : 4 * x ≤ y) (hp : 1 ≤ p) :
    ENNReal.ofReal x ^ p / ENNReal.ofReal y ^ p ≤ 1 / 4 := by
  have hp0 : 0 < p := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg hx hp0.le, ENNReal.ofReal_rpow_of_nonneg hy.le hp0.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.div_rpow hx hy.le]
  have h1 : x / y ≤ 1 / 4 := by rw [div_le_iff₀ hy]; linarith
  have h0 : 0 ≤ x / y := by positivity
  calc (x / y) ^ p ≤ (x / y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 (h1.trans (by norm_num)) zero_le_one hp
    _ ≤ 1 / 4 := by rw [Real.rpow_one]; exact h1

theorem exists_kappa (A B : ℝ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 24 ∧ A * κ ^ (2 * (3 / 4 : ℝ) - 1) ≤ X ∧ B * κ ^ (3 * (3 / 4 : ℝ) / 4) ≤ Y := by
  set t := min (X / (|A| + 1)) (Y / (|B| + 1)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  set κ := min (1 / 24 : ℝ) (t ^ 2) with hκ
  have hk0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hk1 : κ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hhalf : κ ^ (1 / 2 : ℝ) ≤ t := by
    calc κ ^ (1 / 2 : ℝ) ≤ (t ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hk0.le (min_le_right _ _) (by norm_num)
      _ = t := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
  have h916 : κ ^ (9 / 16 : ℝ) ≤ κ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hk0 hk1 (by norm_num)
  have hA : A * κ ^ (1 / 2 : ℝ) ≤ X := by
    calc A * κ ^ (1 / 2 : ℝ) ≤ (|A| + 1) * κ ^ (1 / 2 : ℝ) := by
          gcongr; linarith [le_abs_self A]
      _ ≤ (|A| + 1) * (X / (|A| + 1)) := by gcongr; exact hhalf.trans (min_le_left _ _)
      _ = X := by field_simp
  have hB : B * κ ^ (9 / 16 : ℝ) ≤ Y := by
    calc B * κ ^ (9 / 16 : ℝ) ≤ (|B| + 1) * κ ^ (9 / 16 : ℝ) := by
          gcongr; linarith [le_abs_self B]
      _ ≤ (|B| + 1) * (Y / (|B| + 1)) := by gcongr; exact h916.trans (hhalf.trans (min_le_right _ _))
      _ = Y := by field_simp
  refine ⟨κ, hk0, min_le_left _ _, ?_, ?_⟩
  · norm_num; exact hA
  · norm_num; exact hB

/-! ## Step 2: the estimate (7.9) -/

section Gen2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem qn_add3 {q : ℝ} (hq : 1 ≤ q) {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hh : AEMeasurable h μ) : qn μ q (fun x => f x + g x + h x) ≤ qn μ q f + qn μ q g + qn μ q h :=
  (qn_add hq (hf.add hg) hh).trans (add_le_add (qn_add hq hf hg) le_rfl)

theorem qn_add5 {q : ℝ} (hq : 1 ≤ q) {f₁ f₂ f₃ f₄ f₅ : α → ℝ≥0∞} (h₁ : AEMeasurable f₁ μ)
    (h₂ : AEMeasurable f₂ μ) (h₃ : AEMeasurable f₃ μ) (h₄ : AEMeasurable f₄ μ) (h₅ : AEMeasurable f₅ μ) :
    qn μ q (fun x => f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ≤
      qn μ q f₁ + qn μ q f₂ + qn μ q f₃ + qn μ q f₄ + qn μ q f₅ := by
  refine (qn_add hq (((h₁.add h₂).add h₃).add h₄) h₅).trans (add_le_add ?_ le_rfl)
  refine (qn_add hq ((h₁.add h₂).add h₃) h₄).trans (add_le_add ?_ le_rfl)
  exact qn_add3 hq h₁ h₂ h₃

end Gen2

/-- Per-pair moment of the metric error from (4.10). -/
theorem errF_mom {D : DistRd d → ContMetric d} {a ξ q Bq B s : ℝ} {u v : Rd d} (hq : 0 < q)
    (hP : eLpNorm (fun g => (rho D g).1 (u, v) - ‖u - v‖ ^ a - ξ * segLenPairing g u v) (ENNReal.ofReal q)
      (normLGFLaw d) ≤ ENNReal.ofReal (‖u - v‖ ^ (1 / 2 : ℝ) * Bq))
    (hB : Bq ≤ B) (hB0 : 0 ≤ B) (hs : ‖u - v‖ ^ (1 / 2 : ℝ) ≤ s) :
    ∫⁻ g, ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ u v| ^ q ∂(normLGFLaw d) ≤
      ENNReal.ofReal (s * B) ^ q := by
  refine lintegral_rpow_le_of_eLpNorm_le hq (hP.trans (ENNReal.ofReal_le_ofReal ?_))
  have h0 : 0 ≤ ‖u - v‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖u - v‖ ^ (1 / 2 : ℝ) * Bq ≤ ‖u - v‖ ^ (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hB h0
    _ ≤ s * B := mul_le_mul_of_nonneg_right hs hB0

/-- Per-triangle moment from Lemma 5.2 and Gaussianity. -/
theorem tri_mom (hd : 2 ≤ d) {CL Rb A u q : ℝ} {a b c : Rd d} (hq : 1 ≤ q)
    (hL : eLpNorm (fun g : DistRd d => segLenPairing g a b + segLenPairing g b c - segLenPairing g a c) 2
          (normLGFLaw d) ≤
        ENNReal.ofReal (CL * Real.sqrt (‖a - c‖ * Metric.infDist b (segment ℝ a c)) +
          CL * Metric.infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    (hs : 1 / 8 ≤ ‖a - c‖) (hsS : ‖a - c‖ ≤ Rb) (hH : Metric.infDist b (segment ℝ a c) ≤ A * u)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hA : 0 ≤ A) :
    ∫⁻ g, ENNReal.ofReal |triDef g a b c| ^ q ∂(normLGFLaw d) ≤
      ENNReal.ofReal (2 * Real.sqrt q * ((max CL 0 * (Real.sqrt (Rb * A) + 4 * A) + 1) * Real.sqrt u)) ^ q := by
  have hσ : 0 < (max CL 0 * (Real.sqrt (Rb * A) + 4 * A) + 1) * Real.sqrt u := by
    have : 0 ≤ max CL 0 * (Real.sqrt (Rb * A) + 4 * A) := mul_nonneg (le_max_right _ _) (by positivity)
    exact mul_pos (by linarith) (Real.sqrt_pos.2 hu0)
  refine lintegral_triDef_rpow_le hd segPairingSpec a b c hσ hq (hL.trans (ENNReal.ofReal_le_ofReal ?_))
  exact l52_real hs hsS Metric.infDist_nonneg hH hu0.le hu1 hA

theorem ofReal_add_le_of {a b : ℝ≥0∞} {x y : ℝ} (ha : a ≤ ENNReal.ofReal x) (hb : b ≤ ENNReal.ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a + b ≤ ENNReal.ofReal (x + y) :=
  (add_le_add ha hb).trans (ENNReal.ofReal_add hx hy).ge


/-- The `L^{2p}` bound of (7.9) on abstract finite sets of chain points and edges. -/
theorem qn_W_le (hd : 2 ≤ d) {p κ R ξ a B cT K1 K2 : ℝ} {D : DistRd d → ContMetric d} (hDm : Measurable D)
    (hq8 : 8 * (d : ℝ) ≤ 2 * p) (hq1 : 1 ≤ 2 * p) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hR : 0 < R) (hR1 : R ≤ 1)
    (hξ0 : 0 < ξ) (hB0 : 0 ≤ B) (hcT0 : 0 ≤ cT) (hK10 : 0 ≤ K1) (hK20 : 0 ≤ K2)
    {SP SM : Finset (Rd d)} {EP EM : ℕ → Finset (Rd d × Rd d)}
    (hSPm : ∀ s ∈ SP, ∃ z ∈ midCyl d R, s = xP κ R z 0) (hSMm : ∀ s ∈ SM, ∃ z ∈ midCyl d R, s = yM κ R z 0)
    (hEPm : ∀ n, ∀ e ∈ EP n, ∃ z ∈ midCyl d R, e = (xP κ R z n, xP κ R z (n + 1)))
    (hEMm : ∀ n, ∀ e ∈ EM n, ∃ z ∈ midCyl d R, e = (yM κ R z n, yM κ R z (n + 1)))
    (hSPc : (SP.card : ℝ) ≤ K1) (hSMc : (SM.card : ℝ) ≤ K1)
    (hEPc : ∀ n, ((EP n).card : ℝ) ≤ K2 * 2 ^ (2 * d * n)) (hEMc : ∀ n, ((EM n).card : ℝ) ≤ K2 * 2 ^ (2 * d * n))
    (hmomE : ∀ u v : Rd d, ‖u‖ ≤ 5 + √(d : ℝ) → ‖v‖ ≤ 5 + √(d : ℝ) → u ≠ v → ∀ s : ℝ, ‖u - v‖ ^ (1 / 2 : ℝ) ≤ s →
      ∫⁻ g, ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ u v| ^ (2 * p) ∂(normLGFLaw d) ≤
        ENNReal.ofReal (s * B) ^ (2 * p))
    (hmomT : ∀ x b c : Rd d, ‖x‖ ≤ 5 + √(d : ℝ) → ‖b‖ ≤ 5 + √(d : ℝ) → ‖c‖ ≤ 5 + √(d : ℝ) → x ≠ c →
      1 / 8 ≤ ‖x - c‖ → ‖x - c‖ ≤ 5 + √(d : ℝ) →
      ∀ u : ℝ, Metric.infDist b (segment ℝ x c) ≤ max (altConst d) (2 + √(d : ℝ)) * u → 0 < u → u ≤ 1 →
      ∫⁻ g, ENNReal.ofReal |triDef g x b c| ^ (2 * p) ∂(normLGFLaw d) ≤
        ENNReal.ofReal (2 * √(2 * p) * (cT * √u)) ^ (2 * p)) :
    qn (normLGFLaw d) (2 * p) (fun g => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM +
      ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM) ≤
    ENNReal.ofReal (K1 ^ (1 / (2 * p)) * ((5 + √(d : ℝ)) ^ (1 / 2 : ℝ) * B) +
        K2 ^ (1 / (2 * p)) * ((3 / 2 + √(d : ℝ)) ^ (1 / 2 : ℝ) * B) * κ ^ (3 / 8 : ℝ) /
          (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ)) +
        K1 ^ (1 / (2 * p)) * ((5 + √(d : ℝ)) ^ (1 / 2 : ℝ) * B) +
        K2 ^ (1 / (2 * p)) * ((3 / 2 + √(d : ℝ)) ^ (1 / 2 : ℝ) * B) * κ ^ (3 / 8 : ℝ) /
          (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ)) +
        (5 + √(d : ℝ)) ^ (1 / 2 : ℝ) * B +
      ξ * (K1 ^ (1 / (2 * p)) * (2 * √(2 * p) * (cT * √R)) +
        K2 ^ (1 / (2 * p)) * (2 * √(2 * p) * (cT * √R)) * κ ^ (3 / 8 : ℝ) / (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ)) +
        K2 ^ (1 / (2 * p)) * (2 * √(2 * p) * (cT * √R)) * κ ^ (3 / 8 : ℝ) / (1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ)))) := by
  have hd0 : 0 < d := by omega
  have hq0 : (0 : ℝ) < 2 * p := by linarith
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set Rb : ℝ := 5 + √(d : ℝ) with hRb
  set A : ℝ := max (altConst d) (2 + √(d : ℝ)) with hA
  have hA0 : 0 ≤ A := le_max_of_le_right (by positivity)
  set G8 : ℝ := 1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ) with hG8
  have hG80 : 0 < G8 := by have := half_rpow_lt_one (γ := 1 / 8) (by norm_num); linarith
  set k1 : ℝ := K1 ^ (1 / (2 * p)) with hk1
  set k2 : ℝ := K2 ^ (1 / (2 * p)) with hk2
  set κ38 : ℝ := κ ^ (3 / 8 : ℝ) with hκ38
  set e2 : ℝ := (3 / 2 + √(d : ℝ)) ^ (1 / 2 : ℝ) with he2
  set rb : ℝ := Rb ^ (1 / 2 : ℝ) with hrb
  have hk10 : 0 ≤ k1 := by positivity
  have hk20 : 0 ≤ k2 := by positivity
  have hκ380 : 0 ≤ κ38 := by positivity
  have he20 : 0 ≤ e2 := by positivity
  have hrb1 : 1 ≤ rb := Real.one_le_rpow (by linarith) (by norm_num)
  have mE : ∀ u v : Rd d, Measurable fun g : DistRd d => errF (rho D g) (segLenPairing g) a ξ u v :=
    fun u v => measurable_errF hDm a ξ u v
  have mE : ∀ u v : Rd d, Measurable fun g : DistRd d => errF (rho D g) (segLenPairing g) a ξ u v :=
    fun u v => measurable_errF hDm a ξ u v
  have m1 : Measurable fun g : DistRd d => lev SP (fun s => errF (rho D g) (segLenPairing g) a ξ 0 s) (2 * p) :=
    measurable_lev SP (F := fun g s => errF (rho D g) (segLenPairing g) a ξ 0 s) (fun s _ => mE 0 s) _
  have m2 : Measurable fun g : DistRd d =>
      ∑' n, lev (EP n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EP n)
      (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun e _ => mE e.1 e.2) _
  have m3 : Measurable fun g : DistRd d => lev SM (fun s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (2 * p) :=
    measurable_lev SM (F := fun g s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (fun s _ => mE s (e₁ d)) _
  have m4 : Measurable fun g : DistRd d =>
      ∑' n, lev (EM n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EM n)
      (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun e _ => mE e.1 e.2) _
  have m5 : Measurable fun g : DistRd d => ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ 0 (e₁ d)| :=
    (mE 0 (e₁ d)).abs.ennreal_ofReal
  have n1 : Measurable fun g : DistRd d =>
      lev SP (fun s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d)) (2 * p) :=
    measurable_lev SP (F := fun g s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d))
      (fun s _ => measurable_triDef 0 s (e₁ d)) _
  have n2 : Measurable fun g : DistRd d => ∑' n, lev (EP n)
      (fun e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d)) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EP n)
      (F := fun g e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d))
      (fun e _ => measurable_triDef e.2 e.1 (e₁ d)) _
  have n3 : Measurable fun g : DistRd d => ∑' n, lev (EM n)
      (fun e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d)) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EM n)
      (F := fun g e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d))
      (fun e _ => measurable_triDef e.1 e.2 (e₁ d)) _
  have mWe : Measurable fun g : DistRd d => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM := by
    unfold Werr; exact (((m1.add m2).add m3).add m4).add m5
  have mWg : Measurable fun g : DistRd d => Wgau (segLenPairing g) (2 * p) SP EP EM := by
    unfold Wgau; exact (n1.add n2).add n3
  have hxn : ∀ z ∈ midCyl d R, ∀ n, ‖xP κ R z n‖ ≤ Rb := fun z hz n =>
    (norm_xP_le hd0 hκ hκ' hR hR1 hz n).trans (by linarith)
  have hyn : ∀ z ∈ midCyl d R, ∀ n, ‖yM κ R z n‖ ≤ Rb := fun z hz n =>
    (norm_yM_le hd0 hκ hκ' hR hR1 hz n).trans (by linarith)
  have he1 : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd0
  have he1R : ‖e₁ d‖ ≤ Rb := by rw [he1]; linarith
  have h0R : ‖(0 : Rd d)‖ ≤ Rb := by rw [norm_zero]; linarith
  have hrbR : ∀ u v : Rd d, ‖u - v‖ ≤ Rb → ‖u - v‖ ^ (1 / 2 : ℝ) ≤ rb := fun u v h =>
    Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)
  have hsubR : ∀ u : Rd d, ‖u‖ ≤ 4 + √(d : ℝ) → ‖u - e₁ d‖ ≤ Rb := fun u hu =>
    (norm_sub_le _ _).trans (by rw [he1]; linarith)
  have h0e : (0 : Rd d) ≠ e₁ d := Triangle.e₁_ne_zero' hd
  have hn0e : ‖(0 : Rd d) - e₁ d‖ = 1 := by rw [zero_sub, norm_neg, he1]
  -- the five metric-error pieces
  have q1 : qn (normLGFLaw d) (2 * p) (fun g => lev SP (fun s => errF (rho D g) (segLenPairing g) a ξ 0 s) (2 * p))
      ≤ ENNReal.ofReal (k1 * (rb * B)) :=
    qn_lev_coarse (q := 2 * p) (K := K1) (c := rb * B) SP (F := fun g s => errF (rho D g) (segLenPairing g) a ξ 0 s) (fun s _ => mE 0 s) hq0
      (mul_nonneg (by linarith) hB0) hSPc (fun s hs => by
        obtain ⟨z, hz, rfl⟩ := hSPm s hs
        exact hmomE 0 _ h0R (hxn z hz 0) (xP_ne_zero hd0 hκ hκ' hz 0).symm rb
          (hrbR _ _ (by rw [zero_sub, norm_neg]; exact hxn z hz 0)))
  have q2 : qn (normLGFLaw d) (2 * p)
      (fun g => ∑' n, lev (EP n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p)) ≤
      ENNReal.ofReal (k2 * (e2 * B) * κ38 / G8) :=
    qn_tsum_lev (q := 2 * p) (K := K2) (c₀ := e2 * B) (κ := κ) EP (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun n e _ => mE e.1 e.2)
      hq8 hq1 hK20 (mul_nonneg he20 hB0) hκ.le hEPc (fun n e he => by
        obtain ⟨z, hz, rfl⟩ := hEPm n e he
        dsimp only
        have hs := sqrt_edge_le hκ (norm_nonneg _) (norm_xP_succ_le (z := z) hd0 hκ hκ' hR hR1 n)
        have h := hmomE (xP κ R z n) (xP κ R z (n + 1)) (hxn z hz n) (hxn z hz (n + 1)) (xP_ne_succ hd0 hκ n) _ hs
        have e : e2 * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) * B = e2 * B * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by
          ring
        rw [e] at h
        exact h)
  have q3 : qn (normLGFLaw d) (2 * p)
      (fun g => lev SM (fun s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (2 * p)) ≤
      ENNReal.ofReal (k1 * (rb * B)) :=
    qn_lev_coarse (q := 2 * p) (K := K1) (c := rb * B) SM (F := fun g s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (fun s _ => mE s (e₁ d)) hq0
      (mul_nonneg (by linarith) hB0) hSMc (fun s hs => by
        obtain ⟨z, hz, rfl⟩ := hSMm s hs
        exact hmomE _ (e₁ d) (hyn z hz 0) he1R (yM_ne_e₁ hd0 hκ hκ' hz 0) rb
          (hrbR _ _ (hsubR _ (norm_yM_le hd0 hκ hκ' hR hR1 hz 0))))
  have q4 : qn (normLGFLaw d) (2 * p)
      (fun g => ∑' n, lev (EM n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p)) ≤
      ENNReal.ofReal (k2 * (e2 * B) * κ38 / G8) :=
    qn_tsum_lev (q := 2 * p) (K := K2) (c₀ := e2 * B) (κ := κ) EM (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun n e _ => mE e.1 e.2)
      hq8 hq1 hK20 (mul_nonneg he20 hB0) hκ.le hEMc (fun n e he => by
        obtain ⟨z, hz, rfl⟩ := hEMm n e he
        dsimp only
        have hs := sqrt_edge_le hκ (norm_nonneg _) (norm_yM_succ_le (z := z) hd0 hκ hκ' hR hR1 n)
        have h := hmomE (yM κ R z n) (yM κ R z (n + 1)) (hyn z hz n) (hyn z hz (n + 1)) (yM_ne_succ hd0 hκ n) _ hs
        have e : e2 * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) * B = e2 * B * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by
          ring
        rw [e] at h
        exact h)
  have q5 : qn (normLGFLaw d) (2 * p)
      (fun g => ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ 0 (e₁ d)|) ≤ ENNReal.ofReal (rb * B) :=
    qn_single hq0 (hmomE 0 (e₁ d) h0R he1R h0e rb (hrbR _ _ (by rw [hn0e]; linarith)))
  -- the three Gaussian pieces
  have hu1 : ∀ n, R * chainLen κ n ^ (3 / 4 : ℝ) ≤ 1 := fun n => by
    have h1 := chainLen_rpow_le_one hκ.le (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 4) n
    have h2 := Real.rpow_nonneg (chainLen_nonneg hκ.le n) (3 / 4 : ℝ)
    nlinarith
  have hu0 : ∀ n, 0 < R * chainLen κ n ^ (3 / 4 : ℝ) := fun n =>
    mul_pos hR (Real.rpow_pos_of_pos (chainLen_pos hκ n) _)
  set cG : ℝ := 2 * √(2 * p) * (cT * √R) with hcG
  have hcG0 : 0 ≤ cG := by positivity
  have g1 : qn (normLGFLaw d) (2 * p) (fun g =>
      lev SP (fun s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d)) (2 * p)) ≤
      ENNReal.ofReal (k1 * cG) :=
    qn_lev_coarse (q := 2 * p) (K := K1) (c := cG) SP
      (F := fun g s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d))
      (fun s _ => measurable_triDef 0 s (e₁ d)) hq0 hcG0 hSPc (fun s hs => by
        obtain ⟨z, hz, rfl⟩ := hSPm s hs
        exact hmomT 0 (xP κ R z 0) (e₁ d) h0R (hxn z hz 0) he1R h0e (by rw [hn0e]; norm_num)
          (by rw [hn0e]; linarith) R
          ((infDist_xP_zero_le hd0 hκ hκ' hR hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le))
          hR hR1)
  have g2 : qn (normLGFLaw d) (2 * p) (fun g => ∑' n, lev (EP n)
      (fun e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d)) (2 * p)) ≤
      ENNReal.ofReal (k2 * cG * κ38 / G8) :=
    qn_tsum_lev (q := 2 * p) (K := K2) (c₀ := cG) (κ := κ) EP
      (F := fun g e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d))
      (fun n e _ => measurable_triDef e.2 e.1 (e₁ d)) hq8 hq1 hK20 hcG0 hκ.le hEPc (fun n e he => by
        obtain ⟨z, hz, rfl⟩ := hEPm n e he
        dsimp only
        have hH := (infDist_xP_le hd0 hκ hκ' hR hz n).trans
          (mul_le_mul_of_nonneg_right (le_max_left (altConst d) (2 + √(d : ℝ))) (hu0 n).le)
        have h := hmomT (xP κ R z (n + 1)) (xP κ R z n) (e₁ d) (hxn z hz (n + 1)) (hxn z hz n) he1R
          (xP_ne_e₁ hd0 hκ hκ' hz (n + 1)) (norm_xP_sub_e₁_ge hd0 hκ hκ' hz (n + 1))
          (hsubR _ ((norm_xP_le hd0 hκ hκ' hR hR1 hz (n + 1)).trans (by linarith))) _ hH (hu0 n) (hu1 n)
        rw [sqrt_R_chainLen hR.le hκ.le n] at h
        have e : 2 * √(2 * p) * (cT * (√R * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ))) =
            cG * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by rw [hcG]; ring
        rw [e] at h
        exact h)
  have g3 : qn (normLGFLaw d) (2 * p) (fun g => ∑' n, lev (EM n)
      (fun e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d)) (2 * p)) ≤
      ENNReal.ofReal (k2 * cG * κ38 / G8) :=
    qn_tsum_lev (q := 2 * p) (K := K2) (c₀ := cG) (κ := κ) EM
      (F := fun g e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d))
      (fun n e _ => measurable_triDef e.1 e.2 (e₁ d)) hq8 hq1 hK20 hcG0 hκ.le hEMc (fun n e he => by
        obtain ⟨z, hz, rfl⟩ := hEMm n e he
        dsimp only
        have hH := (infDist_yM_le hd0 hκ hκ' hR hz n).trans
          (mul_le_mul_of_nonneg_right (le_max_left (altConst d) (2 + √(d : ℝ))) (hu0 n).le)
        have h := hmomT (yM κ R z n) (yM κ R z (n + 1)) (e₁ d) (hyn z hz n) (hyn z hz (n + 1)) he1R
          (yM_ne_e₁ hd0 hκ hκ' hz n) (by linarith [norm_yM_sub_e₁_ge hd0 hκ hκ' hz n])
          (hsubR _ (norm_yM_le hd0 hκ hκ' hR hR1 hz n)) _ hH (hu0 n) (hu1 n)
        rw [sqrt_R_chainLen hR.le hκ.le n] at h
        have e : 2 * √(2 * p) * (cT * (√R * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ))) =
            cG * (κ * (1 / 2 : ℝ) ^ n) ^ (3 / 8 : ℝ) := by rw [hcG]; ring
        rw [e] at h
        exact h)
  -- assembly
  have hWe_qn : qn (normLGFLaw d) (2 * p) (fun g => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM) ≤
      ENNReal.ofReal (k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 + k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 +
        rb * B) := by
    unfold Werr
    refine (qn_add5 hq1 m1.aemeasurable m2.aemeasurable m3.aemeasurable m4.aemeasurable m5.aemeasurable).trans ?_
    refine ofReal_add_le_of (ofReal_add_le_of (ofReal_add_le_of (ofReal_add_le_of q1 q2 (by positivity)
      (by positivity)) q3 (by positivity) (by positivity)) q4 (by positivity) (by positivity)) q5
      (by positivity) (by positivity)
  have hWg_qn : qn (normLGFLaw d) (2 * p) (fun g => Wgau (segLenPairing g) (2 * p) SP EP EM) ≤
      ENNReal.ofReal (k1 * cG + k2 * cG * κ38 / G8 + k2 * cG * κ38 / G8) := by
    unfold Wgau
    refine (qn_add3 hq1 n1.aemeasurable n2.aemeasurable n3.aemeasurable).trans ?_
    exact ofReal_add_le_of (ofReal_add_le_of g1 g2 (by positivity) (by positivity)) g3 (by positivity)
      (by positivity)
  have hc : qn (normLGFLaw d) (2 * p) (fun g => ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM) =
      ENNReal.ofReal ξ * qn (normLGFLaw d) (2 * p) (fun g => Wgau (segLenPairing g) (2 * p) SP EP EM) :=
    qn_const_mul hq0 _ ENNReal.ofReal_ne_top _
  refine (qn_add hq1 (f := fun g => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM)
    (g := fun g => ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM) mWe.aemeasurable
    (measurable_const.mul mWg).aemeasurable).trans ?_
  rw [hc]
  refine (add_le_add hWe_qn (mul_le_mul_right hWg_qn _)).trans ?_
  rw [← ENNReal.ofReal_mul hξ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The constants of (7.9). -/
theorem rem_real {k1 k2 rb e2 κ38 G8 B cT q ξ R s1 s2 c1 c2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hrb : 0 ≤ rb)
    (he2 : 0 ≤ e2) (hκ38 : 0 ≤ κ38) (hG8 : 0 < G8) (hcT : 0 ≤ cT) (hξ : 0 ≤ ξ)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hc2 : 0 ≤ c2) (hc1 : 0 ≤ c1) (hB : B = c1 * s1 + c2 * s2) :
    k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 + k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 + rb * B +
        ξ * (k1 * (2 * √q * (cT * √R)) + k2 * (2 * √q * (cT * √R)) * κ38 / G8 +
          k2 * (2 * √q * (cT * √R)) * κ38 / G8) ≤
      (2 * √q * cT * (k1 + 2 * (k2 * κ38 / G8)) + (2 * (k1 * rb) + 2 * (k2 * e2 * κ38 / G8) + rb) * (c1 + c2) + 1) *
        (ξ * √R + s1 + s2) := by
  set Ce : ℝ := 2 * (k1 * rb) + 2 * (k2 * e2 * κ38 / G8) + rb with hCe
  set Cg : ℝ := 2 * √q * cT * (k1 + 2 * (k2 * κ38 / G8)) with hCg
  have hCe0 : 0 ≤ Ce := by positivity
  have hCg0 : 0 ≤ Cg := by positivity
  set T : ℝ := ξ * √R with hT
  have hT0 : 0 ≤ T := by positivity
  have hBS : B ≤ (c1 + c2) * (s1 + s2) := by rw [hB]; nlinarith [mul_nonneg hc1 hs2, mul_nonneg hc2 hs1]
  have eL : k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 + k1 * (rb * B) + k2 * (e2 * B) * κ38 / G8 + rb * B +
      ξ * (k1 * (2 * √q * (cT * √R)) + k2 * (2 * √q * (cT * √R)) * κ38 / G8 +
        k2 * (2 * √q * (cT * √R)) * κ38 / G8) = Ce * B + Cg * T := by
    rw [hCe, hCg, hT]; ring
  rw [eL]
  have hCeB : Ce * B ≤ Ce * ((c1 + c2) * (s1 + s2)) := mul_le_mul_of_nonneg_left hBS hCe0
  have hS : 0 ≤ s1 + s2 := by positivity
  have hc : 0 ≤ c1 + c2 := by positivity
  nlinarith [mul_nonneg hCg0 hS, mul_nonneg (mul_nonneg hCe0 hc) hT0]

/-- **G (7.9)** (G p. 20, Steps 1–2): for fixed `p ≥ 4(d+1)` and `κ ∈ (0, 1/24]`, for small `ξ`, every strong `D`,
every a.s. geodesic family `η`, `λ ≥ 0` and `R ∈ (0, 1]` there is a measurable `W_R` with
`‖W_R‖_{2p} ≤ C (ξ √R + ξ √m_p + ξ √ω + ξ λ + ξ²)` such that a.s., simultaneously for all `z = (1/2, v)`, `|v| ≤ R`,
`ρ(0,z) + ρ(z,e₁) − ρ(0,e₁) ≥ |z|^a + |e₁ − z|^a − 1 − 2 A(κ) R² − 2 B(κ) λ − W_R`. -/
theorem midpoint_remainder (hd : 2 ≤ d) {p : ℝ} (hp : 4 * ((d : ℝ) + 1) ≤ p) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 24) :
    ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      0 ≤ 1 - ξ * distExp d ξ → ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∃ W : DistRd d → ℝ≥0∞, Measurable W ∧
        qn (normLGFLaw d) (2 * p) W ≤ ENNReal.ofReal (C * (ξ * √R + ξ * √(PairExp.mpNorm p η) +
          ξ * √(PairExp.omegaG d ξ) + ξ * (1 - ξ * distExp d ξ) + ξ ^ 2)) ∧
        ∀ᵐ g ∂(normLGFLaw d), W g ≠ ⊤ → ∀ z ∈ midCyl d R,
          ‖z‖ ^ (ξ * distExp d ξ) + ‖e₁ d - z‖ ^ (ξ * distExp d ξ) - 1 -
            2 * (chainLossConst d (3 / 4) * κ ^ (2 * (3 / 4 : ℝ) - 1) * R ^ 2) -
            2 * (powerConst d (3 / 4) * κ ^ (3 * (3 / 4 : ℝ) / 4) * (1 - ξ * distExp d ξ)) - (W g).toReal ≤
          (rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d) := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq8 : 8 * (d : ℝ) ≤ 2 * p := by linarith
  have hq1 : (1 : ℝ) ≤ 2 * p := by linarith
  have hq2 : (2 : ℝ) ≤ 2 * p := by linarith
  have hq0 : (0 : ℝ) < 2 * p := by linarith
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set Rb : ℝ := 5 + √(d : ℝ) with hRb
  have hRb0 : 0 < Rb := by positivity
  obtain ⟨C₀, hC₀⟩ := pairExp hd (α := 1 / 2) (by norm_num) (by norm_num) Rb hRb0
  obtain ⟨ξ₁, Cq, hξ₁, hPE⟩ := hC₀ (2 * p) hq2
  obtain ⟨CL, hCL⟩ := lemma52_triangle hd Rb
  set K1 : ℝ := nodeConst d κ (3 / 4) with hK1
  set K2 : ℝ := nodeConst d κ (3 / 4) ^ 2 * 2 ^ d with hK2
  have hK10 : 0 ≤ K1 := (nodeConst_pos d hκ).le
  have hK20 : 0 ≤ K2 := by positivity
  set A : ℝ := max (altConst d) (2 + √(d : ℝ)) with hA
  have hA0 : 0 ≤ A := le_max_of_le_right (by positivity)
  set cT : ℝ := max CL 0 * (Real.sqrt (Rb * A) + 4 * A) + 1 with hcT
  have hcT0 : 0 ≤ cT := by have := le_max_right CL 0; positivity
  set G8 : ℝ := 1 - (1 / 2 : ℝ) ^ (1 / 8 : ℝ) with hG8
  have hG80 : 0 < G8 := by have := half_rpow_lt_one (γ := 1 / 8) (by norm_num); linarith
  set k1 : ℝ := K1 ^ (1 / (2 * p)) with hk1
  set k2 : ℝ := K2 ^ (1 / (2 * p)) with hk2
  set κ38 : ℝ := κ ^ (3 / 8 : ℝ) with hκ38
  set e2 : ℝ := (3 / 2 + √(d : ℝ)) ^ (1 / 2 : ℝ) with he2
  set rb : ℝ := Rb ^ (1 / 2 : ℝ) with hrb
  have hk10 : 0 ≤ k1 := by positivity
  have hk20 : 0 ≤ k2 := by positivity
  have hκ380 : 0 ≤ κ38 := by positivity
  have he20 : 0 ≤ e2 := by positivity
  have hrb1 : 1 ≤ rb := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨min ξ₁ (1 / (8 * √(2 * d))), 2 * √(2 * p) * cT * (k1 + 2 * (k2 * κ38 / G8)) +
    (2 * (k1 * rb) + 2 * (k2 * e2 * κ38 / G8) + rb) * (|C₀| * √(2 * p) + |Cq|) + 1, lt_min hξ₁ (by positivity),
    by positivity, ?_⟩
  rintro ξ ⟨hξ0, hξ3⟩ D hD η hη hlam R hR hR1
  have hξ1' : ξ ≤ ξ₁ := hξ3.trans (min_le_left _ _)
  have hξs : ξ ≤ 1 / (8 * √(2 * d)) := hξ3.trans (min_le_right _ _)
  set a : ℝ := ξ * distExp d ξ with ha_def
  have hlam8 : 1 - a ≤ 1 / 8 := by
    have h := F.abs_xi_mul_distExp_sub_one_le hd hξ0
    have h2 : √(2 * d) * ξ ≤ 1 / 8 := by
      have hs0 : 0 < √(2 * (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
      rw [le_div_iff₀ (by positivity)] at hξs
      nlinarith
    have := neg_abs_le (a - 1)
    linarith
  have ha : a ∈ Icc (7 / 8 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set m : ℝ := PairExp.mpNorm p η with hm
  set ω : ℝ := PairExp.omegaG d ξ with hω
  set B : ℝ := |C₀| * √(2 * p) * ξ * √m + |Cq| * (ξ * √ω + ξ * (1 - a) + ξ ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hBq : C₀ * √(2 * p) * ξ * √(PairExp.mpNorm (2 * p / 2) η) +
      Cq * (ξ * √(PairExp.omegaG d ξ) + ξ * |1 - ξ * distExp d ξ| + ξ ^ 2) ≤ B := by
    rw [show 2 * p / 2 = p by ring, ← ha_def, abs_of_nonneg hlam]
    have hX : 0 ≤ √(2 * p) * ξ * √m := by positivity
    have hY : 0 ≤ ξ * √ω + ξ * (1 - a) + ξ ^ 2 := by positivity
    have t1 : C₀ * √(2 * p) * ξ * √m ≤ |C₀| * √(2 * p) * ξ * √m := by
      have := le_abs_self C₀
      have e1 : C₀ * √(2 * p) * ξ * √m = C₀ * (√(2 * p) * ξ * √m) := by ring
      have e2 : |C₀| * √(2 * p) * ξ * √m = |C₀| * (√(2 * p) * ξ * √m) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right this hX
    have t2 : Cq * (ξ * √ω + ξ * (1 - a) + ξ ^ 2) ≤ |Cq| * (ξ * √ω + ξ * (1 - a) + ξ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cq) hY
    linarith
  -- per-pair and per-triangle moments
  have hmomE : ∀ u v : Rd d, ‖u‖ ≤ Rb → ‖v‖ ≤ Rb → u ≠ v → ∀ s : ℝ, ‖u - v‖ ^ (1 / 2 : ℝ) ≤ s →
      ∫⁻ g, ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ u v| ^ (2 * p) ∂(normLGFLaw d) ≤
        ENNReal.ofReal (s * B) ^ (2 * p) := by
    intro u v hu hv huv s hs
    have h := (hPE ξ ⟨hξ0, hξ1'⟩ D hD η hη u v (mem_closedBall_zero_iff.2 hu) (mem_closedBall_zero_iff.2 hv)
      huv).2
    exact errF_mom hq0 h hBq hB0 hs
  have hmomT : ∀ x b c : Rd d, ‖x‖ ≤ Rb → ‖b‖ ≤ Rb → ‖c‖ ≤ Rb → x ≠ c → 1 / 8 ≤ ‖x - c‖ → ‖x - c‖ ≤ Rb →
      ∀ u : ℝ, Metric.infDist b (segment ℝ x c) ≤ A * u → 0 < u → u ≤ 1 →
      ∫⁻ g, ENNReal.ofReal |triDef g x b c| ^ (2 * p) ∂(normLGFLaw d) ≤
        ENNReal.ofReal (2 * √(2 * p) * (cT * √u)) ^ (2 * p) :=
    fun x b c hx hb hc hxc hs hsS u hH hu0 hu1 =>
      tri_mom hd hq1 (hCL x b c (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hb)
        (mem_closedBall_zero_iff.2 hc) hxc) hs hsS hH hu0 hu1 hA0
  -- the finite sets of chain points and chain edges (G p. 17 counts)
  have hzI : ∀ z ∈ midCyl d R, horiz z ∈ Icc (0 : ℝ) (0 + 1) := fun z hz => by rw [hz.1]; norm_num
  have hzv : ∀ z ∈ midCyl d R, ‖transv z‖ ≤ 2 * R := fun z hz => by linarith [hz.2]
  obtain ⟨SP0, hSP0c, hSP0m⟩ := chainPlus_nodes_card (β := 3 / 4) hd0 hκ (by norm_num) one_pos hR 0 0
  obtain ⟨SM0, hSM0c, hSM0m⟩ := chainMinus_nodes_card (β := 3 / 4) hd0 hκ (by norm_num) one_pos hR 0 0
  choose EP0 hEP0c hEP0m using fun n => chainPlus_edges_card (β := 3 / 4) hd0 hκ (by norm_num) one_pos hR 0 n
  choose EM0 hEM0c hEM0m using fun n => chainMinus_edges_card (β := 3 / 4) hd0 hκ (by norm_num) one_pos hR 0 n
  set SP : Finset (Rd d) := SP0.filter (fun s => ∃ z ∈ midCyl d R, s = xP κ R z 0) with hSPdef
  set SM : Finset (Rd d) := SM0.filter (fun s => ∃ z ∈ midCyl d R, s = yM κ R z 0) with hSMdef
  set EP : ℕ → Finset (Rd d × Rd d) := fun n =>
    (EP0 n).filter (fun e => ∃ z ∈ midCyl d R, e = (xP κ R z n, xP κ R z (n + 1))) with hEPdef
  set EM : ℕ → Finset (Rd d × Rd d) := fun n =>
    (EM0 n).filter (fun e => ∃ z ∈ midCyl d R, e = (yM κ R z n, yM κ R z (n + 1))) with hEMdef
  have hSP : ∀ z ∈ midCyl d R, xP κ R z 0 ∈ SP := fun z hz =>
    Finset.mem_filter.2 ⟨hSP0m z (hzI z hz) (hzv z hz), z, hz, rfl⟩
  have hSM : ∀ z ∈ midCyl d R, yM κ R z 0 ∈ SM := fun z hz =>
    Finset.mem_filter.2 ⟨hSM0m z (hzI z hz) (hzv z hz), z, hz, rfl⟩
  have hEP : ∀ z ∈ midCyl d R, ∀ n, (xP κ R z n, xP κ R z (n + 1)) ∈ EP n := fun z hz n =>
    Finset.mem_filter.2 ⟨hEP0m n z (hzI z hz) (hzv z hz), z, hz, rfl⟩
  have hEM : ∀ z ∈ midCyl d R, ∀ n, (yM κ R z n, yM κ R z (n + 1)) ∈ EM n := fun z hz n =>
    Finset.mem_filter.2 ⟨hEM0m n z (hzI z hz) (hzv z hz), z, hz, rfl⟩
  have hSPc : (SP.card : ℝ) ≤ K1 := by
    have h1 : (SP.card : ℝ) ≤ SP0.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 := hSP0c
    simp only [mul_zero, pow_zero, mul_one] at h2
    linarith
  have hSMc : (SM.card : ℝ) ≤ K1 := by
    have h1 : (SM.card : ℝ) ≤ SM0.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 := hSM0c
    simp only [mul_zero, pow_zero, mul_one] at h2
    linarith
  have hEPc : ∀ n, ((EP n).card : ℝ) ≤ K2 * 2 ^ (2 * d * n) := fun n =>
    (show (((EP n).card : ℕ) : ℝ) ≤ (EP0 n).card by exact_mod_cast Finset.card_filter_le _ _).trans (hEP0c n)
  have hEMc : ∀ n, ((EM n).card : ℝ) ≤ K2 * 2 ^ (2 * d * n) := fun n =>
    (show (((EM n).card : ℕ) : ℝ) ≤ (EM0 n).card by exact_mod_cast Finset.card_filter_le _ _).trans (hEM0c n)
  -- measurability
  have hDm : Measurable D := hD.measurable
  have mE : ∀ u v : Rd d, Measurable fun g : DistRd d => errF (rho D g) (segLenPairing g) a ξ u v :=
    fun u v => measurable_errF hDm a ξ u v
  have m1 : Measurable fun g : DistRd d => lev SP (fun s => errF (rho D g) (segLenPairing g) a ξ 0 s) (2 * p) :=
    measurable_lev SP (F := fun g s => errF (rho D g) (segLenPairing g) a ξ 0 s) (fun s _ => mE 0 s) _
  have m2 : Measurable fun g : DistRd d =>
      ∑' n, lev (EP n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EP n)
      (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun e _ => mE e.1 e.2) _
  have m3 : Measurable fun g : DistRd d => lev SM (fun s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (2 * p) :=
    measurable_lev SM (F := fun g s => errF (rho D g) (segLenPairing g) a ξ s (e₁ d)) (fun s _ => mE s (e₁ d)) _
  have m4 : Measurable fun g : DistRd d =>
      ∑' n, lev (EM n) (fun e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EM n)
      (F := fun g e => errF (rho D g) (segLenPairing g) a ξ e.1 e.2) (fun e _ => mE e.1 e.2) _
  have m5 : Measurable fun g : DistRd d => ENNReal.ofReal |errF (rho D g) (segLenPairing g) a ξ 0 (e₁ d)| :=
    (mE 0 (e₁ d)).abs.ennreal_ofReal
  have n1 : Measurable fun g : DistRd d =>
      lev SP (fun s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d)) (2 * p) :=
    measurable_lev SP (F := fun g s => segLenPairing g 0 s + segLenPairing g s (e₁ d) - segLenPairing g 0 (e₁ d))
      (fun s _ => measurable_triDef 0 s (e₁ d)) _
  have n2 : Measurable fun g : DistRd d => ∑' n, lev (EP n)
      (fun e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d)) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EP n)
      (F := fun g e => segLenPairing g e.2 e.1 + segLenPairing g e.1 (e₁ d) - segLenPairing g e.2 (e₁ d))
      (fun e _ => measurable_triDef e.2 e.1 (e₁ d)) _
  have n3 : Measurable fun g : DistRd d => ∑' n, lev (EM n)
      (fun e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d)) (2 * p) :=
    Measurable.tsum fun n => measurable_lev (EM n)
      (F := fun g e => segLenPairing g e.1 e.2 + segLenPairing g e.2 (e₁ d) - segLenPairing g e.1 (e₁ d))
      (fun e _ => measurable_triDef e.1 e.2 (e₁ d)) _
  have mWe : Measurable fun g : DistRd d => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM := by
    unfold Werr; exact (((m1.add m2).add m3).add m4).add m5
  have mWg : Measurable fun g : DistRd d => Wgau (segLenPairing g) (2 * p) SP EP EM := by
    unfold Wgau; exact (n1.add n2).add n3
  have mW : Measurable fun g : DistRd d => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM +
      ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM := mWe.add (measurable_const.mul mWg)
  refine ⟨fun g => Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM +
      ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM, mW, ?_, ?_⟩
  · have hqn := qn_W_le hd hDm hq8 hq1 hκ hκ' hR hR1 hξ0 hB0 hcT0 hK10 hK20
      (fun s hs => (Finset.mem_filter.1 hs).2) (fun s hs => (Finset.mem_filter.1 hs).2)
      (fun n e he => (Finset.mem_filter.1 he).2) (fun n e he => (Finset.mem_filter.1 he).2) hSPc hSMc hEPc hEMc
      hmomE hmomT
    refine hqn.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (rem_real hk10 hk20 (by positivity) he20 hκ380 hG80 hcT0 hξ0.le
      (s1 := ξ * √m) (s2 := ξ * √ω + ξ * (1 - a) + ξ ^ 2) (c1 := |C₀| * √(2 * p)) (c2 := |Cq|) (by positivity) (by positivity) (abs_nonneg Cq)
      (by positivity) (by rw [hB]; ring)).trans (le_of_eq (by ring))
  · have hspec := normLGFLaw_spec_holds d hd
    have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
    have hcont := (segPairingSpec d hd (normLGFLaw d) id hspec.2.1).1
    filter_upwards [hcont] with g hg hW z hz
    have hLc : Continuous fun q : Rd d × Rd d => segLenPairing g q.1 q.2 := hg.1
    have hWe : Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM ≠ ⊤ := (ENNReal.add_ne_top.1 hW).1
    have hWg' : ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM ≠ ⊤ := (ENNReal.add_ne_top.1 hW).2
    have hWg : Wgau (segLenPairing g) (2 * p) SP EP EM ≠ ⊤ := fun h =>
      hWg' (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hξ0).ne'])
    have key := chain_pointwise hd0 (rho D g) hLc (fun u v => segLenPairing_comm g u v) ha hξ0.le hq0 hκ hκ'
      hR hR1 hSP hSM hEP hEM hWe hWg hz
    have htr : (Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM +
        ENNReal.ofReal ξ * Wgau (segLenPairing g) (2 * p) SP EP EM).toReal =
        (Werr (rho D g) (segLenPairing g) a ξ (2 * p) SP SM EP EM).toReal +
          ξ * (Wgau (segLenPairing g) (2 * p) SP EP EM).toReal := by
      rw [ENNReal.toReal_add hWe hWg', ENNReal.toReal_mul, ENNReal.toReal_ofReal hξ0.le]
    rw [htr]
    linarith


/-! ## Step 3 and the proof of (7.7) -/

/-- The deterministic inequality of Step 3 (G p. 20), after the absorptions (7.1). -/
theorem step3_real {lam m ξ c2 ε C K Aκ Bκ Wt Rr ω : ℝ} (hc2 : 0 < c2) (hε : 0 < ε) (hK : 0 < K)
    (hCK : 16 * C = 3 * c2 * K) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hξK : 4 * K * ξ ≤ 1)
    (hlam : 0 ≤ lam) (hm : 0 ≤ m)
    (hmain : lam * c2 ≤ 2 * (Aκ * Rr ^ 2) + 2 * (Bκ * lam) + Wt)
    (hAκ : Aκ ≤ c2 * ε / 256) (hBκ : Bκ ≤ c2 / 8) (hRr : Rr = 4 * (m + ξ ^ ((2 : ℝ) / 3)))
    (hWt : Wt ≤ 4 * (C * (ξ * √Rr + ξ * √m + ξ * √ω + ξ * lam + ξ ^ 2)))
    (hω : ω = ξ * Real.log (Real.exp 1 / ξ) ^ 2 + lam * Real.log (Real.exp 1 / lam)) :
    lam ≤ ε * m ^ 2 + (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * ξ * √m +
      (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
  have hδ0 : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ0 _
  have hP0 : 0 ≤ 3 + 7 * (2 + 2 * K) := by positivity
  have hR2 : Rr ^ 2 ≤ 32 * (m ^ 2 + (ξ ^ ((2 : ℝ) / 3)) ^ 2) := by
    rw [hRr]; nlinarith [sq_nonneg (m - ξ ^ ((2 : ℝ) / 3))]
  have h1 : 2 * (Aκ * Rr ^ 2) ≤ c2 * ε / 4 * (m ^ 2 + (ξ ^ ((2 : ℝ) / 3)) ^ 2) := by
    have a1 : Aκ * Rr ^ 2 ≤ c2 * ε / 256 * Rr ^ 2 := mul_le_mul_of_nonneg_right hAκ (sq_nonneg _)
    have a2 : c2 * ε / 256 * Rr ^ 2 ≤ c2 * ε / 256 * (32 * (m ^ 2 + (ξ ^ ((2 : ℝ) / 3)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    linarith
  have h2 : 2 * (Bκ * lam) ≤ c2 / 4 * lam := by nlinarith
  have hsR : √Rr ≤ 2 * √m + 2 * √(ξ ^ ((2 : ℝ) / 3)) := by
    rw [hRr, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have := sqrt_add_le_of_nonneg hm (y := ξ ^ ((2 : ℝ) / 3))
    linarith
  have h3 : ξ * √Rr ≤ 2 * (ξ * √m) + 2 * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
    have e := xi_sqrt_delta hξ0 hξ1
    have := mul_le_mul_of_nonneg_left hsR hξ0.le
    have e2 : ξ * (2 * √m + 2 * √(ξ ^ ((2 : ℝ) / 3))) = 2 * (ξ * √m) + 2 * (ξ * √(ξ ^ ((2 : ℝ) / 3))) := by ring
    linarith
  have h4 : ξ * √ω ≤ 1 / (4 * K) * lam + 7 * (2 + 2 * K) * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
    have h := omega_absorb hξ0 hξ1 hlam (ε := 1 / (4 * K)) (by positivity)
    have e : 1 / (2 * (1 / (4 * K))) = 2 * K := by field_simp; norm_num
    rw [e] at h
    rw [hω]; exact h
  have h6 : ξ ^ 2 ≤ (ξ ^ ((2 : ℝ) / 3)) ^ 2 := xi_sq_le_delta_sq hξ0 hξ1
  have hX : ξ * √Rr + ξ * √m + ξ * √ω + ξ * lam + ξ ^ 2 ≤
      (3 * (ξ * √m) + (3 + 7 * (2 + 2 * K)) * (ξ ^ ((2 : ℝ) / 3)) ^ 2) + 1 / (4 * K) * lam + ξ * lam := by
    linarith
  have hKX : K * (ξ * √Rr + ξ * √m + ξ * √ω + ξ * lam + ξ ^ 2) ≤
      K * (3 * (ξ * √m) + (3 + 7 * (2 + 2 * K)) * (ξ ^ ((2 : ℝ) / 3)) ^ 2) + lam / 2 := by
    have a := mul_le_mul_of_nonneg_left hX hK.le
    have e1 : K * (1 / (4 * K) * lam) = lam / 4 := by field_simp
    have e2 : K * (ξ * lam) ≤ lam / 4 := by nlinarith
    rw [mul_add, mul_add] at a
    linarith only [a, e1, e2]
  have hW2 : Wt ≤ 3 / 4 * c2 * (K * (3 * (ξ * √m) + (3 + 7 * (2 + 2 * K)) * (ξ ^ ((2 : ℝ) / 3)) ^ 2)) +
      3 / 8 * c2 * lam := by
    have e : 4 * (C * (ξ * √Rr + ξ * √m + ξ * √ω + ξ * lam + ξ ^ 2)) =
        3 / 4 * c2 * (K * (ξ * √Rr + ξ * √m + ξ * √ω + ξ * lam + ξ ^ 2)) := by
      have : C = 3 * c2 * K / 16 := by linarith
      rw [this]; ring
    have a := mul_le_mul_of_nonneg_left hKX (by positivity : (0 : ℝ) ≤ 3 / 4 * c2)
    rw [e] at hWt
    linarith only [a, hWt]
  have hb : 3 / 8 * lam - ε / 4 * (m ^ 2 + (ξ ^ ((2 : ℝ) / 3)) ^ 2) -
      3 / 4 * (K * (3 * (ξ * √m) + (3 + 7 * (2 + 2 * K)) * (ξ ^ ((2 : ℝ) / 3)) ^ 2)) ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos hc2 hcon
    linarith only [this, hmain, h1, h2, hW2]
  have hxm : 0 ≤ ξ * √m := by positivity
  have hd2 : 0 ≤ (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by positivity
  have hm2 : 0 ≤ m ^ 2 := by positivity
  have e3 : (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * ξ * √m =
      (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * (ξ * √m) := by ring
  rw [e3]
  linarith only [hb, hxm, hd2, hm2, mul_nonneg (by positivity : (0 : ℝ) ≤ ε + 2 * K * (3 + 7 * (2 + 2 * K))) hxm,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * K + ε / 3) hd2, mul_nonneg hε.le hm2]


theorem quarter_add_quarter_lt_one : (1 / 4 : ℝ≥0∞) + 1 / 4 < 1 := by
  rw [ENNReal.div_add_div_same, ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
  norm_num

/-- **G Lemma 7.4, the midpoint comparison (7.7)** (G p. 20; packet G2-P7e), for every `d ≥ 2`: fix `p ≥ 4(d+1)`;
for every `ε > 0` (G's `η`) there are `ξ₃ > 0` and `C` such that for `ξ ∈ (0, ξ₃]`, every strong assignment `D`,
every a.s. constant-speed geodesic family `η` and `λ = 1 − ξ Q_ξ ≥ 0`: `λ ≤ ε m_p² + C ξ √m_p + C δ²`
(`m_p = ‖maxDev‖_{L^p}`, `δ = ξ^{2/3}`). This is `G.Lemma74Stmt d` of `G/Height/TheoremB.lean` (with
`PairExp.mpNorm`, definitionally equal to `mpNormTB d`). -/
theorem lemma74_midpoint (hd : 2 ≤ d) :
    ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∀ ε : ℝ, 0 < ε → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        0 ≤ 1 - ξ * distExp d ξ →
        1 - ξ * distExp d ξ ≤
          ε * PairExp.mpNorm p η ^ 2 + C * ξ * Real.sqrt (PairExp.mpNorm p η) + C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by
  intro p hp ε hε
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hc2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨κ, hκ, hκ', hAκ, hBκ⟩ := exists_kappa (chainLossConst d (3 / 4)) (powerConst d (3 / 4))
    (X := Real.log 2 * ε / 256) (Y := Real.log 2 / 8) (by positivity) (by positivity)
  obtain ⟨ξ₂, C, hξ₂, hC, hrem⟩ := midpoint_remainder hd hp hκ hκ'
  obtain ⟨ξM, CM, hξM, hmom⟩ := maxDev_moment_uniform hd p hp1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * C / (3 * Real.log 2) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hs2d : 0 < √(2 * (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
  refine ⟨min (min ξ₂ ξM) (min (1 / 64) (min (ε / (64 * √(2 * d))) (min (1 / (4 * K)) (1 / (8 * √(2 * d)))))),
    6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K))),
    lt_min (lt_min hξ₂ hξM) (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))),
    ?_⟩
  rintro ξ ⟨hξ0, hξ3⟩ D hD η hη hlam
  have hξ2 : ξ ≤ ξ₂ := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξM' : ξ ≤ ξM := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ64 : ξ ≤ 1 / 64 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξe : ξ ≤ ε / (64 * √(2 * d)) :=
    hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξK : ξ ≤ 1 / (4 * K) :=
    hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hξs : ξ ≤ 1 / (8 * √(2 * d)) :=
    hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hξ1 : ξ ≤ 1 := by linarith
  have hm0 : 0 ≤ PairExp.mpNorm p η := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hCp : 0 ≤ 6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K))) := by positivity
  have hlamxi : 1 - ξ * distExp d ξ ≤ √(2 * d) * ξ := by
    have h := F.abs_xi_mul_distExp_sub_one_le hd hξ0
    have := neg_abs_le (ξ * distExp d ξ - 1)
    linarith
  by_cases hmbig : 1 / 8 < PairExp.mpNorm p η
  · -- a large deviation: `λ ≤ √(2d) ξ ≤ ε/64 < ε m_p²`
    have h2 : √(2 * d) * ξ ≤ ε / 64 := by
      rw [le_div_iff₀ (by positivity)] at hξe
      nlinarith
    have h3 : ε / 64 ≤ ε * PairExp.mpNorm p η ^ 2 := by
      have hsq : (1 / 8 : ℝ) ^ 2 ≤ PairExp.mpNorm p η ^ 2 := pow_le_pow_left₀ (by norm_num) hmbig.le 2
      have := mul_le_mul_of_nonneg_left hsq hε.le
      linarith
    have h4 : 0 ≤ (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * ξ * √(PairExp.mpNorm p η) := by positivity
    have h5 : 0 ≤ (6 * K + (ε + 2 * K * (3 + 7 * (2 + 2 * K)))) * (ξ ^ ((2 : ℝ) / 3)) ^ 2 := by positivity
    linarith
  rw [not_lt] at hmbig
  have hδ8 : ξ ^ ((2 : ℝ) / 3) ≤ 1 / 8 := delta_le hξ0 hξ64
  have hδ0 : 0 < ξ ^ ((2 : ℝ) / 3) := delta_pos hξ0
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = 4 * (PairExp.mpNorm p η + ξ ^ ((2 : ℝ) / 3)) := ⟨_, rfl⟩
  have hRr0 : 0 < Rr := by rw [hRr]; positivity
  have hRr1 : Rr ≤ 1 := by rw [hRr]; linarith
  obtain ⟨W, hWm, hWqn, hWas⟩ := hrem ξ ⟨hξ0, hξ2⟩ D hD η hη hlam Rr hRr0 hRr1
  obtain ⟨Bw, hBw⟩ : ∃ Bw : ℝ, Bw = C * (ξ * √Rr + ξ * √(PairExp.mpNorm p η) +
      ξ * √(PairExp.omegaG d ξ) + ξ * (1 - ξ * distExp d ξ) + ξ ^ 2) := ⟨_, rfl⟩
  rw [← hBw] at hWqn
  have hBw0 : 0 < Bw := by
    have a1 : 0 ≤ ξ * √Rr := by positivity
    have a2 : 0 ≤ ξ * √(PairExp.mpNorm p η) := by positivity
    have a3 : 0 ≤ ξ * √(PairExp.omegaG d ξ) := by positivity
    have a4 : 0 ≤ ξ * (1 - ξ * distExp d ξ) := mul_nonneg hξ0.le hlam
    have a5 : 0 < ξ ^ 2 := by positivity
    rw [hBw]; exact mul_pos hC (by linarith)
  -- the `p`-th moment of `M` is finite and equals `m_p^p`
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hI := hmom ξ ⟨hξ0, hξM'⟩ D hD (normLGFLaw d) id hspec.2.1 η hη
  have hIne : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI
  have hIeq : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) =
      ENNReal.ofReal (PairExp.mpNorm p η) ^ p := by
    rw [ENNReal.ofReal_rpow_of_nonneg hm0 hp0.le]
    have e : PairExp.mpNorm p η ^ p = (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d)).toReal := by
      unfold PairExp.mpNorm
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [e, ENNReal.ofReal_toReal hIne]
  -- the `2p`-th moment of `W`
  have hWq : ∫⁻ g, W g ^ (2 * p) ∂(normLGFLaw d) ≤ ENNReal.ofReal Bw ^ (2 * p) := by
    unfold qn at hWqn
    have h2 := ENNReal.rpow_le_rpow hWqn (by linarith : (0 : ℝ) ≤ 2 * p)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at h2
  -- a good sample (Markov, Step 3)
  obtain ⟨g, ⟨hgeo, hgW⟩, hgM, hgWt⟩ := exists_good (μ := normLGFLaw d)
    (M := fun g => ENNReal.ofReal (STG.maxDev d (η g))) hWm hp0 (by linarith : (0 : ℝ) < 2 * p)
    (R := ENNReal.ofReal Rr) (t := ENNReal.ofReal (4 * Bw)) (ENNReal.ofReal_pos.2 hRr0).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top hIeq.le hWq
    (lt_of_le_of_lt (add_le_add (ratio_le hm0 hRr0 (by rw [hRr]; linarith) hp1)
      (ratio_le hBw0.le (by positivity) le_rfl (by linarith))) quarter_add_quarter_lt_one) (hη.and hWas)
  have hWne : W g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgWt
  have hWt : (W g).toReal ≤ 4 * Bw := ENNReal.toReal_le_of_le_ofReal (by positivity) hgWt
  have hMd : STG.maxDev d (η g) ≤ Rr := (ENNReal.ofReal_le_ofReal_iff hRr0.le).1 hgM
  obtain ⟨t, ht⟩ := exists_cross hd0 (η g) hgeo.1 hgeo.2.1
  have hz : η g t ∈ midCyl d Rr :=
    ⟨ht, (norm_transv_le_infDist hd0 _).trans ((infDist_le_maxDev _ t).trans hMd)⟩
  have hineq := hgW hWne (η g t) hz
  rw [geod_eq D g hgeo t] at hineq
  have ha0 : 0 ≤ ξ * distExp d ξ := by
    have : √(2 * d) * ξ ≤ 1 / 8 := by rw [le_div_iff₀ (by positivity)] at hξs; nlinarith
    linarith
  have hdet := two_rpow_le_midpoint hd0 ht ha0
  have h2l := one_add_mul_log_two_le (1 - ξ * distExp d ξ)
  have hmain : (1 - ξ * distExp d ξ) * Real.log 2 ≤
      2 * (chainLossConst d (3 / 4) * κ ^ (2 * (3 / 4 : ℝ) - 1) * Rr ^ 2) +
        2 * (powerConst d (3 / 4) * κ ^ (3 * (3 / 4 : ℝ) / 4) * (1 - ξ * distExp d ξ)) + (W g).toReal := by
    linarith
  rw [hBw] at hWt
  exact step3_real hc2 hε hK0 (by rw [hK]; field_simp) hξ0 hξ1
    (by rw [le_div_iff₀ (by positivity)] at hξK; linarith) hlam hm0 hmain hAκ hBκ hRr hWt
    (by unfold PairExp.omegaG; rw [abs_of_nonneg hlam])

end SmallParameterAllDim.G.Midpoint
