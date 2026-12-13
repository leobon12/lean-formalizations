import SmallParameterAllDim.G.Dispatch
import SmallParameterAllDim.G.Line.PairingFacts
import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.G.Height.Lemma73
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.F.ParamRate
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGMetric.Select.GeodRel

/-!
# G Lemma 4.4: the expansion at deterministic endpoints (packet PG-L44 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §4, Lemma 4.4 (p. 14), (4.9)–(4.11), with the
`q`-tracked form used in (7.13): for `x ≠ y` in `B̄_R`, `r = |x − y|`, `a = ξ Q_ξ`, `ℓ = |1 − a|`, `I_xy = L_xy`
(`segLenPairing`, `= r H_xy`),

  `‖ρ(x,y) − r − ξ I_xy‖_q   ≤ r^α (C₀ √q ξ √m_{q/2} + C_q (ξ √ω + ℓ + ξ²))`       (4.9)
  `‖ρ(x,y) − r^a − ξ I_xy‖_q ≤ r^α (C₀ √q ξ √m_{q/2} + C_q (ξ √ω + ξ ℓ + ξ²))`     (4.10)

with `C₀` independent of `q` (it depends on `α`, `R` and on Lemma 4.3's `C₀`), every `d ≥ 2` (`pair_expansion`).

## Route (G's proof, every `d ≥ 2`)
* **Exact pair identity (4.11)** (`ae_pair_identity`): choose an orthogonal `O` with `O e₁ = (y − x)/r`; with
  `h' = h^{x,r,O}` (`simField`), the similarity rule for `ρ` (PG-SIM `ae_similarity_eq_rho_all`) and for the pairing
  (PG-SPX `segPairing_simField`, applied with F's landed `segPairing_spec`) give a.s.
  `ρ(x,y) = r^a e^X`, `X = ξ h_r(x) + F(h')`, and `L_xy(h) = r (h_r(x) + H_{0e₁}(h'))`. Hence, with
  `Z = F − ξ H_{0e₁}`, exactly
  `ρ − r − ξ L = r^a (e^X − 1 − X) + (r^a − r)(1 + X) + r Z(h')` and
  `ρ − r^a − ξ L = r^a (e^X − 1 − X) + (r^a − r) X + r Z(h')`.
* `Z(h')` has the law of `Z` (`map_simField`), so `‖r Z(h')‖_q = r ‖Z‖_q`, bounded by G Lemma 4.3 (named hypothesis
  below). Its constant `C₀` is kept, so the `m_{q/2}` term keeps exactly the order `q/2` (no Hölder).
* Moments of `X`: `h_r(x)` is a centred Gaussian with `Var ≤ |log r| + 2R + |K|` (HDC
  `exists_variance_sphereAvg_pinLaw_le`, `integral_exp_mul_sphereAvg_pinLaw`), and `E e^{c|F|/ξ} ≤ 2` (G (3.21),
  PG-U `expMoment_all`). With `S = √(|log r| + V₀) + 2/c`: `‖X‖_q ≤ 9 q ξ S` (`lintegral_abs_rpow_le`) and
  `‖X² e^{|X|}‖_q ≤ 6 (4 q ξ S)² e^{8 q ξ² (|log r| + V₀)}` (`lintegral_rem_le`, `4qξ ≤ c`).
* Deterministic `r`-factors (`abs_rpow_sub_le`, `rpow_le_mul_exp`, `rfac`): `|r^a − r| ≤ ℓ |log r| r e^{ℓ|log r|}`,
  `r^a ≤ r e^{ℓ |log r|}` and `(1 + |log r|)² r e^{u|log r|} ≤ K_{α,R} r^α` for `u ≤ (1 − α)/2` (powers of
  `|log r|` and the loss `r^{−Cqξ²}` absorbed into `r^{1−α}`); `ℓ ≤ √(2d) ξ` (PF-82
  `F.abs_xi_mul_distExp_sub_one_le`).

## Input taken as a named hypothesis (PG-L43, not landed)
`PairExp.RemainderLqStmt d` is PLAN-G §3 PG-L43's `remainder_Lq` verbatim after `(hd : 2 ≤ d)`, with the planned
definitions `omegaG`, `mpNorm` copied here as `PairExp.omegaG`, `PairExp.mpNorm` (same bodies, so they are
definitionally equal to PG-L43's `G.omegaG`, `G.mpNorm`). Once PG-L43 lands it is discharged by `G.remainder_Lq hd`
(the in-progress PG-L43 file states `remainder_Lq (hd) (hGood : F.EuclidGoodEventStmt d) (hMom : F.MaxDevMomentUniformStmt d)`
with exactly this conclusion; then `G.remainder_Lq hd hGood hMom : PairExp.RemainderLqStmt d`).
All other inputs are landed: PG-SIM (`G/Dispatch.lean`), PG-SPX (`G/Line/PairingFacts.lean`), PG-U
(`G/Unif/Main.lean`), F's `segPairing_spec` (`F/SegPairing.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

namespace PairExp

/-! ## PG-L43's planned definitions and statement (named hypothesis) -/

/-- PG-L43's planned `omegaG d ξ = ξ log²(e/ξ) + ℓ log(e/ℓ)`, `ℓ = |1 − ξ Q_ξ|` (G (4.1); the `ℓ`-term is `0` at
`ℓ = 0` since `Real.log 0 = 0`). Same body as `G.omegaG` of `G/Remainder/Energy.lean`. -/
def omegaG (d : ℕ) (ξ : ℝ) : ℝ :=
  ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)

/-- PG-L43's planned `mpNorm p η = ‖M‖_{L^p}` (`M = STG.maxDev`). Same body as `G.mpNorm`. -/
def mpNorm (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : ℝ :=
  (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)

/-- **PG-L43 `remainder_Lq`** (PLAN-G §3), verbatim after `(hd : 2 ≤ d)`: G Lemma 4.3 (4.5) with the explicit
`q`-dependence of (7.12). Discharged by `G.remainder_Lq hd` once PG-L43 lands. -/
def RemainderLqStmt (d : ℕ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
          (normLGFLaw d) ≤
        ENNReal.ofReal (C₀ * Real.sqrt q * ξ * Real.sqrt (mpNorm (q / 2) η) + Cq * ξ * Real.sqrt (omegaG d ξ))

/-! ## Deterministic estimates -/

/-- `|e^t - 1| ≤ |t| e^{|t|}`. -/
theorem abs_exp_sub_one_le_mul (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg h1, abs_of_nonneg ht]
    have h := Real.add_one_le_exp (-t)
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  · have h1 : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.2 ht]
    rw [abs_of_nonpos h1, abs_of_nonpos ht]
    have := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- `r^a = r e^{(a-1) log r}` for `r > 0`. -/
theorem rpow_eq_mul_exp {r : ℝ} (hr : 0 < r) (a : ℝ) : r ^ a = r * Real.exp ((a - 1) * Real.log r) := by
  calc r ^ a = Real.exp (Real.log r * a) := Real.rpow_def_of_pos hr a
    _ = Real.exp (Real.log r) * Real.exp ((a - 1) * Real.log r) := by rw [← Real.exp_add]; ring_nf
    _ = _ := by rw [Real.exp_log hr]

/-- `r^a ≤ r e^{|a-1| |log r|}`. -/
theorem rpow_le_mul_exp {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ a ≤ r * Real.exp (|a - 1| * |Real.log r|) := by
  rw [rpow_eq_mul_exp hr]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hr.le
  rw [← abs_mul]; exact le_abs_self _

/-- `|r^a - r| ≤ |a-1| |log r| r e^{|a-1| |log r|}`. -/
theorem abs_rpow_sub_le {r : ℝ} (hr : 0 < r) (a : ℝ) :
    |r ^ a - r| ≤ |a - 1| * |Real.log r| * (r * Real.exp (|a - 1| * |Real.log r|)) := by
  rw [rpow_eq_mul_exp hr, show r * Real.exp ((a - 1) * Real.log r) - r =
    r * (Real.exp ((a - 1) * Real.log r) - 1) by ring, abs_mul, abs_of_pos hr]
  have h := abs_exp_sub_one_le_mul ((a - 1) * Real.log r)
  rw [abs_mul] at h
  calc r * |Real.exp ((a - 1) * Real.log r) - 1| ≤ r * (|a - 1| * |Real.log r| *
      Real.exp (|a - 1| * |Real.log r|)) := by gcongr
    _ = _ := by ring

/-- The constant of `rfac`. -/
def rK (α B : ℝ) : ℝ := 2 + 16 / (1 - α) ^ 2 + (1 + B) ^ 2 * B ^ 2

/-- **The `r`-factor bound**: for `0 < r ≤ B`, `B ≥ 1`, `0 ≤ u ≤ (1 - α)/2`,
`(1 + |log r|)² r e^{u |log r|} ≤ rK α B · r^α`. -/
theorem rfac {α B r u : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hB : 1 ≤ B) (hr : 0 < r) (hrB : r ≤ B)
    (hu0 : 0 ≤ u) (hu : u ≤ (1 - α) / 2) :
    (1 + |Real.log r|) ^ 2 * (r * Real.exp (u * |Real.log r|)) ≤ rK α B * r ^ α := by
  set L := Real.log r with hL
  have hrexp : r = Real.exp L := (Real.exp_log hr).symm
  have hra : r ^ α = Real.exp (α * L) := by rw [Real.rpow_def_of_pos hr, hL, mul_comm]
  have hK0 : 0 ≤ 16 / (1 - α) ^ 2 := by positivity
  rcases le_total L 0 with hL0 | hL0
  · -- `r ≤ 1`
    set s := (1 - α) / 2 with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    set t := -L with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith
    rw [abs_of_nonpos hL0, ← ht]
    have e1 : r * Real.exp (u * t) = Real.exp ((1 - u) * L) := by
      rw [hrexp, ← Real.exp_add, ht]; congr 1; ring
    rw [e1]
    have e2 : Real.exp ((1 - u) * L) ≤ Real.exp (α * L) * Real.exp (-(s * t)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      rw [ht]; nlinarith
    have hy := Real.quadratic_le_exp_of_nonneg (x := s * t) (by positivity)
    have hey : 0 < Real.exp (s * t) := Real.exp_pos _
    have hinv : Real.exp (-(s * t)) * Real.exp (s * t) = 1 := by rw [← Real.exp_add]; simp
    have h16 : 16 / (1 - α) ^ 2 = 4 / s ^ 2 := by rw [hs]; field_simp; ring
    have hq : (1 + t) ^ 2 ≤ (2 + 4 / s ^ 2) * Real.exp (s * t) := by
      have h4 : 4 / s ^ 2 * ((s * t) ^ 2 / 2) = 2 * t ^ 2 := by field_simp; ring
      have h5 : 0 ≤ 4 / s ^ 2 := by positivity
      nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left (show (s * t) ^ 2 / 2 ≤ Real.exp (s * t) by
        nlinarith [sq_nonneg (s * t)]) h5]
    have hq' : (1 + t) ^ 2 * Real.exp (-(s * t)) ≤ 2 + 4 / s ^ 2 := by
      have hpos : 0 < Real.exp (-(s * t)) := Real.exp_pos _
      calc (1 + t) ^ 2 * Real.exp (-(s * t)) ≤ (2 + 4 / s ^ 2) * Real.exp (s * t) * Real.exp (-(s * t)) :=
            mul_le_mul_of_nonneg_right hq hpos.le
        _ = 2 + 4 / s ^ 2 := by rw [mul_assoc, mul_comm (Real.exp _), hinv, mul_one]
    have hea : 0 < Real.exp (α * L) := Real.exp_pos _
    calc (1 + t) ^ 2 * Real.exp ((1 - u) * L) ≤ (1 + t) ^ 2 * (Real.exp (α * L) * Real.exp (-(s * t))) := by
          gcongr
      _ = ((1 + t) ^ 2 * Real.exp (-(s * t))) * Real.exp (α * L) := by ring
      _ ≤ (2 + 4 / s ^ 2) * Real.exp (α * L) := by gcongr
      _ ≤ rK α B * r ^ α := by
          rw [hra, rK, h16]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hea.le
  · -- `r ≥ 1`
    have hr1 : 1 ≤ r := by rw [hrexp]; exact Real.one_le_exp hL0
    rw [abs_of_nonneg hL0]
    have hLr : L ≤ B := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have hu1 : u ≤ 1 := by linarith
    have e1 : r * Real.exp (u * L) ≤ B ^ 2 := by
      have : Real.exp (u * L) ≤ r := by rw [hrexp]; exact Real.exp_le_exp.2 (by nlinarith)
      nlinarith
    have hra1 : 1 ≤ r ^ α := Real.one_le_rpow hr1 hα0
    have h1L : (1 + L) ^ 2 ≤ (1 + B) ^ 2 := by
      have : 0 ≤ 1 + L := by linarith
      nlinarith
    have hP : 0 ≤ r * Real.exp (u * L) := by positivity
    calc (1 + L) ^ 2 * (r * Real.exp (u * L)) ≤ (1 + B) ^ 2 * B ^ 2 := by
          apply mul_le_mul h1L e1 hP (by positivity)
      _ ≤ rK α B := by rw [rK]; linarith
      _ ≤ rK α B * r ^ α := by
          have : 0 ≤ rK α B := by rw [rK]; positivity
          nlinarith

/-! ## Moments of `ξ Y + W` from exponential moments -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `|x|^p ≤ (p/λ)^p e^{λ|x|}` for `p, λ > 0`. -/
theorem abs_rpow_le_exp (x : ℝ) {p lam : ℝ} (hp : 0 < p) (hl : 0 < lam) :
    |x| ^ p ≤ (p / lam) ^ p * Real.exp (lam * |x|) := by
  set y := lam * |x| / p with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : y ^ p ≤ Real.exp (lam * |x|) := by
    calc y ^ p ≤ (Real.exp y) ^ p := Real.rpow_le_rpow hy0 h1 hp.le
      _ = Real.exp (y * p) := by rw [← Real.exp_mul]
      _ = Real.exp (lam * |x|) := by congr 1; rw [hy]; field_simp
  have h3 : |x| = (p / lam) * y := by rw [hy]; field_simp
  calc |x| ^ p = ((p / lam) * y) ^ p := by rw [← h3]
    _ = (p / lam) ^ p * y ^ p := Real.mul_rpow (by positivity) hy0
    _ ≤ (p / lam) ^ p * Real.exp (lam * |x|) := by gcongr

/-- Linear combinations of lower integrals of real functions. -/
theorem lintegral_ofReal_add_le {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hfA : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal A)
    (hgB : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (a * f ω + b * g ω) ∂μ ≤ ENNReal.ofReal (a * A + b * B) := by
  have e : ∀ ω, ENNReal.ofReal (a * f ω + b * g ω) =
      ENNReal.ofReal a * ENNReal.ofReal (f ω) + ENNReal.ofReal b * ENNReal.ofReal (g ω) := by
    intro ω
    rw [ENNReal.ofReal_add (mul_nonneg ha (hf0 ω)) (mul_nonneg hb (hg0 ω)), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]
  simp_rw [e]
  rw [lintegral_add_left (hf.ennreal_ofReal.const_mul _), lintegral_const_mul _ hf.ennreal_ofReal,
    lintegral_const_mul _ hg.ennreal_ofReal, ENNReal.ofReal_add (mul_nonneg ha hA) (mul_nonneg hb hB),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  gcongr

/-- Exponential moment of `|ξ Y + W|` from those of `|Y|` and `|W|` (`2 e^{u+v} ≤ e^{2u} + e^{2v}`). -/
theorem lintegral_exp_abs_add_le {Y W : Ω → ℝ} (hYm : Measurable Y) (hWm : Measurable W) {ξ t A B : ℝ}
    (hξ : 0 ≤ ξ) (ht : 0 ≤ t) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * t * ξ * |Y ω|)) ∂μ ≤ ENNReal.ofReal A)
    (hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * t * |W ω|)) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |ξ * Y ω + W ω|)) ∂μ ≤ ENNReal.ofReal ((A + B) / 2) := by
  have hpt : ∀ ω, Real.exp (t * |ξ * Y ω + W ω|) ≤
      1 / 2 * Real.exp (2 * t * ξ * |Y ω|) + 1 / 2 * Real.exp (2 * t * |W ω|) := by
    intro ω
    have habs : |ξ * Y ω + W ω| ≤ ξ * |Y ω| + |W ω| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hξ])
    have h1 : Real.exp (t * |ξ * Y ω + W ω|) ≤ Real.exp (t * ξ * |Y ω|) * Real.exp (t * |W ω|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (2 * t * ξ * |Y ω|) = Real.exp (t * ξ * |Y ω|) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h3 : Real.exp (2 * t * |W ω|) = Real.exp (t * |W ω|) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h2, h3]
    nlinarith [sq_nonneg (Real.exp (t * ξ * |Y ω|) - Real.exp (t * |W ω|))]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |ξ * Y ω + W ω|)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / 2 * Real.exp (2 * t * ξ * |Y ω|) + 1 / 2 * Real.exp (2 * t * |W ω|)) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal (1 / 2 * A + 1 / 2 * B) :=
        lintegral_ofReal_add_le (measurable_const.mul hYm.abs).exp (measurable_const.mul hWm.abs).exp
          (by norm_num) (by norm_num) hA0 hB0 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) hA hB
    _ = ENNReal.ofReal ((A + B) / 2) := by ring_nf

/-- **Moments of `X = ξ Y + W`** from a Gaussian-type exponential moment of `Y` (variance proxy `V ≤ S²`) and the
exponential moment `E e^{t|W|} ≤ 2` for `t ≤ c/ξ` (`S ≥ 2/c`): `E |X|^p ≤ 9 (p ξ S)^p`. -/
theorem lintegral_abs_rpow_le {Y W : Ω → ℝ} (hYm : Measurable Y) (hWm : Measurable W) {ξ c V S : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) (hS : 0 < S) (hSV : V ≤ S ^ 2) (hSc : 2 / c ≤ S)
    (hY : ∀ t : ℝ, 0 ≤ t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |Y ω|)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2)))
    (hW : ∀ t : ℝ, 0 ≤ t → t ≤ c / ξ → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |W ω|)) ∂μ ≤ 2)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|ξ * Y ω + W ω| ^ p) ∂μ ≤ ENNReal.ofReal (9 * (p * ξ * S) ^ p) := by
  set lam := 1 / (ξ * S) with hlam
  have hl : 0 < lam := by positivity
  have hcS : 2 / S ≤ c := by
    rw [div_le_iff₀ hS]; rw [div_le_iff₀ hc] at hSc; linarith
  have hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * lam * ξ * |Y ω|)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp 2) := by
    refine (hY _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    have e : V * (2 * lam * ξ) ^ 2 / 2 = 2 * V / S ^ 2 := by rw [hlam]; field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith
  have hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * lam * |W ω|)) ∂μ ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]
    refine hW _ (by positivity) ?_
    have e : 2 * lam = (2 / S) / ξ := by rw [hlam]; field_simp
    rw [e]; gcongr
  have hE := lintegral_exp_abs_add_le hYm hWm hξ.le hl.le (by positivity) (by norm_num) hA hB
  have h9 : (2 * Real.exp 2 + 2) / 2 ≤ 9 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  have hpl : p / lam = p * ξ * S := by rw [hlam]; field_simp
  calc ∫⁻ ω, ENNReal.ofReal (|ξ * Y ω + W ω| ^ p) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal ((p * ξ * S) ^ p) * ENNReal.ofReal (Real.exp (lam * |ξ * Y ω + W ω|)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← hpl]
        exact ENNReal.ofReal_le_ofReal (abs_rpow_le_exp _ hp hl)
    _ = ENNReal.ofReal ((p * ξ * S) ^ p) * ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |ξ * Y ω + W ω|)) ∂μ :=
        lintegral_const_mul _ ((measurable_const.mul ((hYm.const_mul ξ).add hWm).abs).exp.ennreal_ofReal)
    _ ≤ ENNReal.ofReal ((p * ξ * S) ^ p) * ENNReal.ofReal 9 := by
        gcongr; exact hE.trans (ENNReal.ofReal_le_ofReal h9)
    _ = ENNReal.ofReal (9 * (p * ξ * S) ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- **The quadratic remainder**: `E (X² e^{|X|})^q ≤ 6 ((4 q ξ S)² e^{8 q ξ² V})^q` for `X = ξ Y + W`, `q ≥ 1`,
`4 q ξ ≤ c` (Young's inequality `ab ≤ (a²/θ + θ b²)/2` with `θ = (4qξS)^{2q}`). -/
theorem lintegral_rem_le {Y W : Ω → ℝ} (hYm : Measurable Y) (hWm : Measurable W) {ξ c V S : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) (hV : 0 ≤ V) (hS : 0 < S) (hSV : V ≤ S ^ 2) (hSc : 2 / c ≤ S)
    (hY : ∀ t : ℝ, 0 ≤ t → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |Y ω|)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2)))
    (hW : ∀ t : ℝ, 0 ≤ t → t ≤ c / ξ → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |W ω|)) ∂μ ≤ 2)
    {q : ℝ} (hq : 1 ≤ q) (hqc : 4 * q * ξ ≤ c) :
    ∫⁻ ω, ENNReal.ofReal ((|ξ * Y ω + W ω| ^ 2 * Real.exp |ξ * Y ω + W ω|) ^ q) ∂μ ≤
      ENNReal.ofReal (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V)) ^ q) := by
  have hq0 : 0 < q := by linarith
  set X : Ω → ℝ := fun ω => ξ * Y ω + W ω with hX
  have hXm : Measurable X := (hYm.const_mul ξ).add hWm
  set θ : ℝ := (4 * q * ξ * S) ^ (2 * q) with hθ
  have hθ0 : 0 < θ := by positivity
  set E : ℝ := Real.exp (8 * q ^ 2 * ξ ^ 2 * V) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  -- pointwise Young
  have hpt : ∀ ω, (|X ω| ^ 2 * Real.exp |X ω|) ^ q ≤
      1 / (2 * θ) * |X ω| ^ (4 * q) + θ / 2 * Real.exp (2 * q * |X ω|) := by
    intro ω
    set a := |X ω| ^ (2 * q)
    set b := Real.exp (q * |X ω|)
    have hab : (|X ω| ^ 2 * Real.exp |X ω|) ^ q = a * b := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm |X ω| q]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num; rfl
    have ha2 : |X ω| ^ (4 * q) = a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; ring_nf
    have hb2 : Real.exp (2 * q * |X ω|) = b ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hab, ha2, hb2]
    have : 0 ≤ (a - θ * b) ^ 2 / θ := by positivity
    have e : (a - θ * b) ^ 2 / θ = a ^ 2 / θ - 2 * (a * b) + θ * b ^ 2 := by field_simp; ring
    have e2 : 1 / (2 * θ) * a ^ 2 + θ / 2 * b ^ 2 = (a ^ 2 / θ + θ * b ^ 2) / 2 := by field_simp
    rw [e2]; linarith
  have h4 := lintegral_abs_rpow_le (μ := μ) hYm hWm hξ hc hS hSV hSc hY hW (p := 4 * q) (by positivity)
  have hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (2 * q) * ξ * |Y ω|)) ∂μ ≤
      ENNReal.ofReal (2 * E) := by
    refine (hY _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hE]; congr 2; ring
  have hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (2 * q) * |W ω|)) ∂μ ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]
    refine hW _ (by positivity) ?_
    rw [le_div_iff₀ hξ]; linarith
  have h2 := lintegral_exp_abs_add_le hYm hWm hξ.le (by positivity : (0 : ℝ) ≤ 2 * q) (by positivity)
    (by norm_num) hA hB
  have hθ2 : (4 * q * ξ * S) ^ (4 * q) = θ ^ 2 := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; ring_nf
  calc ∫⁻ ω, ENNReal.ofReal ((|X ω| ^ 2 * Real.exp |X ω|) ^ q) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / (2 * θ) * |X ω| ^ (4 * q) + θ / 2 * Real.exp (2 * q * |X ω|)) ∂μ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal (1 / (2 * θ) * (9 * θ ^ 2) + θ / 2 * ((2 * E + 2) / 2)) := by
        refine lintegral_ofReal_add_le (hXm.abs.pow_const _) (measurable_const.mul hXm.abs).exp
          (by positivity) (by positivity) (by positivity) (by positivity) (fun _ => by positivity)
          (fun _ => (Real.exp_pos _).le) ?_ ?_
        · rw [← hθ2]; exact h4
        · exact h2
    _ ≤ ENNReal.ofReal (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V)) ^ q) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V)) ^ q = θ * E := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, hθ, hE,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring_nf
        rw [e1]
        have e2 : 1 / (2 * θ) * (9 * θ ^ 2) + θ / 2 * ((2 * E + 2) / 2) = θ * (5 + E / 2) := by
          field_simp; ring
        rw [e2]
        nlinarith

/-- From a moment bound to an `L^p` bound: `∫ |f|^p ≤ M K^p`, `M ≥ 1`, `K ≥ 0` give `‖f‖_p ≤ M K`. -/
theorem eLpNorm_le_of_lintegral {f : Ω → ℝ} {p M K : ℝ} (hp : 1 ≤ p) (hM : 1 ≤ M) (hK : 0 ≤ K)
    (h : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ ≤ ENNReal.ofReal (M * K ^ p)) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M * K) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have e : ∀ ω, ‖f ω‖ₑ ^ p = ENNReal.ofReal (|f ω| ^ p) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  simp_rw [e]
  calc (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ) ^ (1 / p) ≤ (ENNReal.ofReal (M * K ^ p)) ^ (1 / p) := by
        gcongr
    _ = ENNReal.ofReal (M ^ (1 / p) * K) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK, mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ ENNReal.ofReal (M * K) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
        calc M ^ (1 / p) ≤ M ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM (by rw [div_le_one hp0]; exact hp)
          _ = M := Real.rpow_one M

end Generic

/-! ## The field: sphere averages and the similarity map -/

/-- `E e^{t |h_r(z)|} ≤ 2 e^{Var h_r(z) t² / 2}` under the normalized law (every `d ≥ 2`). -/
theorem lintegral_exp_abs_sphereAvg_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Rd d) (t : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (t * |sphereAvg g r z|)) ∂(normLGFLaw d) ≤
      ENNReal.ofReal (2 * Real.exp (Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] * t ^ 2 / 2)) := by
  have := (normLGFLaw_spec_holds d hd).1
  set V := Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] with hV
  obtain ⟨hG, h0⟩ := hasGaussianLaw_sphereAvg_pinLaw hd one_pos hr z
  rw [pinLaw_one hd] at hG h0
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have hlaw : ProbabilityTheory.HasLaw (fun g : DistRd d => sphereAvg g r z)
      (ProbabilityTheory.gaussianReal 0 V.toNNReal) (normLGFLaw d) := ⟨hG.aemeasurable, hmap⟩
  have hmeas : Measurable fun g : DistRd d => sphereAvg g r z := measurable_sphereAvg_left r z
  have hexp : ∀ s : ℝ, ∫⁻ g, ENNReal.ofReal (Real.exp (s * sphereAvg g r z)) ∂(normLGFLaw d) =
      ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) ∨ s ^ 2 ≠ t ^ 2 := by
    intro s
    by_cases hs : s ^ 2 = t ^ 2
    · left
      have hi := GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hlaw s
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => (Real.exp_pos _).le)]
      have h := integral_exp_mul_sphereAvg_pinLaw hd (s₀ := 1) one_pos hr z s
      rw [pinLaw_one hd] at h
      rw [h, hs]
    · exact Or.inr hs
  have e1 := (hexp t).resolve_right (by simp)
  have e2 := (hexp (-t)).resolve_right (by simp)
  calc ∫⁻ g, ENNReal.ofReal (Real.exp (t * |sphereAvg g r z|)) ∂(normLGFLaw d)
      ≤ ∫⁻ g, (ENNReal.ofReal (Real.exp (t * sphereAvg g r z)) +
          ENNReal.ofReal (Real.exp ((-t) * sphereAvg g r z))) ∂(normLGFLaw d) := by
        refine lintegral_mono fun g => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases abs_cases (sphereAvg g r z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.exp_pos ((-t) * sphereAvg g r z)]
        · rw [show t * -sphereAvg g r z = (-t) * sphereAvg g r z by ring]
          linarith [Real.exp_pos (t * sphereAvg g r z)]
    _ = ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) + ENNReal.ofReal (Real.exp (V * t ^ 2 / 2)) := by
        rw [lintegral_add_left ((hmeas.const_mul t).exp.ennreal_ofReal), e1, e2]
    _ = ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Variance of a sphere average centred in `B̄_R`: `Var h_r(z) ≤ |log r| + 2R + |K|`. -/
theorem variance_sphereAvg_le (hd : 2 ≤ d) {K : ℝ}
    (hK : ∀ {s₀ ρ : ℝ}, 0 < s₀ → 0 < ρ → ∀ z : Rd d,
      (ρ ≤ s₀ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (s₀ / ρ) + 2 * max 0 (Real.log (‖z‖ / s₀)) + K) ∧
      (s₀ ≤ ρ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (ρ / s₀) + 2 * max 0 (Real.log (‖z‖ / ρ)) + K))
    {R r : ℝ} {z : Rd d} (hz : ‖z‖ ≤ R) (hr : 0 < r) :
    Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] ≤ |Real.log r| + 2 * R + |K| := by
  rw [← pinLaw_one hd]
  have hK' : K ≤ |K| := le_abs_self K
  have hmax : ∀ x : ℝ, 0 ≤ x → x ≤ R → max 0 (Real.log x) ≤ R := fun x hx0 hxR =>
    max_le ((norm_nonneg z).trans hz) ((Real.log_le_self hx0).trans hxR)
  rcases le_total r 1 with h1 | h1
  · have hv := (hK one_pos hr z).1 h1
    have hlr : Real.log (1 / r) = |Real.log r| := by
      rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hr.le h1)]
    have hz' : max 0 (Real.log (‖z‖ / 1)) ≤ R := hmax _ (by positivity) (by rw [div_one]; exact hz)
    rw [hlr] at hv; linarith
  · have hv := (hK one_pos hr z).2 h1
    have hlr : Real.log (r / 1) = |Real.log r| := by
      rw [div_one, abs_of_nonneg (Real.log_nonneg h1)]
    have hz' : max 0 (Real.log (‖z‖ / r)) ≤ R :=
      hmax _ (by positivity) ((div_le_self (norm_nonneg z) h1).trans hz)
    rw [hlr] at hv; linarith

/-- The similarity map `h ↦ h^{z,r,O}` preserves the normalized law: lower integrals. -/
theorem lintegral_comp_simField (hd : 2 ≤ d) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) (z : Rd d) {r : ℝ}
    (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∫⁻ g, G (simField z r O g) ∂(normLGFLaw d) = ∫⁻ g, G g ∂(normLGFLaw d) := by
  have hspec := normLGFLaw_spec d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hmap : (normLGFLaw d).map (simField z r O) = normLGFLaw d := map_simField hd (h := id) hspec.2.1 z hr O
  rw [← lintegral_map hG (measurable_simField z O)]
  congr 1

/-- The similarity map preserves the normalized law: `L^p` norms. -/
theorem eLpNorm_comp_simField (hd : 2 ≤ d) {f : DistRd d → ℝ} (hf : Measurable f) (p : ℝ≥0∞) (z : Rd d) {r : ℝ}
    (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    eLpNorm (fun g => f (simField z r O g)) p (normLGFLaw d) = eLpNorm f p (normLGFLaw d) := by
  have hspec := normLGFLaw_spec d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hmap : (normLGFLaw d).map (simField z r O) = normLGFLaw d := map_simField hd (h := id) hspec.2.1 z hr O
  have e := eLpNorm_map_measure (μ := normLGFLaw d) (p := p) (f := simField z r O) (g := f)
    (by rw [hmap]; exact hf.aestronglyMeasurable) (measurable_simField z O).aemeasurable
  rw [hmap] at e
  exact e.symm

/-- A reflection mapping `e₁` to a given unit vector. -/
theorem exists_iso_e₁ (hd : 1 ≤ d) {w : Rd d} (hw : ‖w‖ = 1) : ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, O (e₁ d) = w := by
  refine ⟨(ℝ ∙ (e₁ d - w))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  rw [hw, HigherDimLFPP.Lower.norm_e₁ hd]

end PairExp

open PairExp

/-! ## The exact pair identity (4.11) -/

/-- **The exact pair identity behind (4.11)** (every `d ≥ 2`): for `x ≠ y`, `r = |x − y|` and an orthogonal `O`
with `O e₁ = (y − x)/r`, almost surely, with `h' = h^{x,r,O}`,
`ρ_h(x, y) = r^{ξQ} e^{ξ h_r(x) + log ρ_{h'}(0, e₁)}` and `L_xy(h) = r (h_r(x) + H_{0e₁}(h'))`. -/
theorem ae_pair_identity (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) {x y : Rd d} (hxy : x ≠ y) {O : Rd d ≃ₗᵢ[ℝ] Rd d}
    (hO : O (e₁ d) = ‖x - y‖⁻¹ • (y - x)) :
    ∀ᵐ g ∂(normLGFLaw d),
      (rho D g).1 (x, y) = ‖x - y‖ ^ (ξ * distExp d ξ) *
        Real.exp (ξ * sphereAvg g ‖x - y‖ x + Real.log ((rho D (simField x ‖x - y‖ O g)).1 (0, e₁ d))) ∧
      segLenPairing g x y =
        ‖x - y‖ * (sphereAvg g ‖x - y‖ x + segPairing (simField x ‖x - y‖ O g) 0 (e₁ d)) := by
  set r := ‖x - y‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hspec := normLGFLaw_spec d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hx' : x + r • O 0 = x := by simp
  have hy' : x + r • O (e₁ d) = y := by
    rw [hO, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  have h0e : (0 : Rd d) ≠ e₁ d := p2_zero_ne_e₁ (by omega)
  have hdist : dist (0 : Rd d) (e₁ d) = 1 := by
    rw [dist_comm, dist_zero_right, HigherDimLFPP.Lower.norm_e₁ (by omega)]
  filter_upwards [ae_similarity_eq_rho_all hd hξ hD (normLGFLaw d) hspec.2.1.1 x hr O,
    segPairing_simField F.segPairing_spec hd (normLGFLaw d) id hspec.2.1 x hr O] with g h1 h2
  simp only [id_eq] at h1 h2
  refine ⟨?_, ?_⟩
  · have e := h1 0 (e₁ d)
    rw [hx', hy'] at e
    have hpos : 0 < (rho D (simField x r O g)).1 (0, e₁ d) := (rho D _).apply_pos h0e
    rw [e, Real.exp_add, Real.exp_log hpos]; ring
  · have e := h2.2 0 (e₁ d)
    rw [hx', hy'] at e
    rw [e, hdist]
    simp only [segLenPairing, hdist]
    ring

/-! ## The core estimate at one pair -/

/-- Three-term triangle inequality in `L^p`. -/
theorem eLpNorm_add3_le {f g k : DistRd d → ℝ} {p : ℝ≥0∞} {μ : Measure (DistRd d)}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hk : AEStronglyMeasurable k μ) (hp : 1 ≤ p) :
    eLpNorm (fun ω => f ω + g ω + k ω) p μ ≤ eLpNorm f p μ + eLpNorm g p μ + eLpNorm k p μ := by
  calc eLpNorm (fun ω => f ω + g ω + k ω) p μ = eLpNorm ((f + g) + k) p μ := rfl
    _ ≤ eLpNorm (f + g) p μ + eLpNorm k p μ := eLpNorm_add_le (hf.add hg) hk hp
    _ ≤ eLpNorm f p μ + eLpNorm g p μ + eLpNorm k p μ := by gcongr; exact eLpNorm_add_le hf hg hp

theorem eLpNorm_const_mul_eq {f : DistRd d → ℝ} {p : ℝ≥0∞} {μ : Measure (DistRd d)} {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun ω => c * f ω) p μ = ENNReal.ofReal c * eLpNorm f p μ := by
  have e : (fun ω => c * f ω) = c • f := rfl
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]

/-- **The core estimate at one pair** (all constants explicit): for `x ≠ y`, `‖x‖ ≤ R`, `r = |x − y|`,
`a = ξ Q_ξ`, `V₁ = |log r| + 2R + |K| + 1`, `S = √V₁ + 2/c`, if `‖Z‖_q ≤ Zb` then
`‖ρ − r − ξ L‖_q ≤ r^a · 6 (4qξS)² e^{8qξ²V₁} + |r^a − r| (1 + 9 q ξ S) + r Zb` and
`‖ρ − r^a − ξ L‖_q ≤ r^a · 6 (4qξS)² e^{8qξ²V₁} + |r^a − r| · 9 q ξ S + r Zb`. -/
theorem pair_core (hd : 2 ≤ d) {ξ c q R K : ℝ} (hξ : 0 < ξ) (hsub : ξ ∈ subcritSet d) (hc : 0 < c)
    (hq : 1 ≤ q) (hqc : 4 * q * ξ ≤ c)
    (hK : ∀ {s₀ ρ : ℝ}, 0 < s₀ → 0 < ρ → ∀ z : Rd d,
      (ρ ≤ s₀ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (s₀ / ρ) + 2 * max 0 (Real.log (‖z‖ / s₀)) + K) ∧
      (s₀ ≤ ρ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (ρ / s₀) + 2 * max 0 (Real.log (‖z‖ / ρ)) + K))
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hW0 : ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2)
    {x y : Rd d} (hx : ‖x‖ ≤ R) (hxy : x ≠ y) {Zb : ℝ} (hZb : 0 ≤ Zb)
    (hZ : eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
      (normLGFLaw d) ≤ ENNReal.ofReal Zb)
    {r a V₁ S : ℝ} (hrd : r = ‖x - y‖) (had : a = ξ * distExp d ξ)
    (hV₁ : V₁ = |Real.log r| + (2 * R + |K| + 1)) (hSd : S = Real.sqrt V₁ + 2 / c) :
    eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
        (normLGFLaw d) ≤
      ENNReal.ofReal (r ^ a * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V₁))) +
        |r ^ a - r| * (1 + 9 * (q * ξ * S)) + r * Zb) ∧
    eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y)
        (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (r ^ a * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V₁))) +
        |r ^ a - r| * (9 * (q * ξ * S)) + r * Zb) := by
  have hspec := normLGFLaw_spec d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  set μ := normLGFLaw d with hμ
  have hr : 0 < r := by rw [hrd]; exact norm_pos_iff.2 (sub_ne_zero.2 hxy)
  -- the orthogonal map
  have hw : ‖‖x - y‖⁻¹ • (y - x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, norm_sub_rev, inv_mul_cancel₀ (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)).ne']
  obtain ⟨O, hO⟩ := exists_iso_e₁ (d := d) (by omega) hw
  -- the variables
  set Y : DistRd d → ℝ := fun g => sphereAvg g r x with hY
  set F : DistRd d → ℝ := fun g => Real.log ((rho D g).1 (0, e₁ d)) with hF
  set Z : DistRd d → ℝ := fun g => F g - ξ * segPairing g 0 (e₁ d) with hZd
  set W : DistRd d → ℝ := fun g => F (simField x r O g) with hW
  set X : DistRd d → ℝ := fun g => ξ * Y g + W g with hX
  have hYm : Measurable Y := measurable_sphereAvg_left r x
  have hFm : Measurable F := measurable_log_rho_apply hD.measurable _
  have hsm : Measurable (simField (d := d) x r O) := measurable_simField x O
  have hWm : Measurable W := hFm.comp hsm
  have hXm : Measurable X := (hYm.const_mul ξ).add hWm
  have hZm : Measurable Z := hFm.sub (measurable_const.mul (FaceMedian.measurable_segPairing 0 (e₁ d)))
  -- variance and the scale `S`
  set V := Var[Y; μ] with hVd
  have hV0 : 0 ≤ V := variance_nonneg _ _
  have hVle : V ≤ V₁ := by
    have := variance_sphereAvg_le hd hK hx hr
    rw [hV₁]; linarith
  have hV₁0 : 0 ≤ V₁ := hV0.trans hVle
  have hS0 : 0 < S := by rw [hSd]; positivity
  have hSV : V ≤ S ^ 2 := by
    have h1 : Real.sqrt V₁ ≤ S := by rw [hSd]; linarith [show 0 < 2 / c by positivity]
    have h2 : V₁ = Real.sqrt V₁ ^ 2 := (Real.sq_sqrt hV₁0).symm
    nlinarith [Real.sqrt_nonneg V₁]
  have hSc : 2 / c ≤ S := by rw [hSd]; linarith [Real.sqrt_nonneg V₁]
  -- exponential moments
  have hYe : ∀ t : ℝ, 0 ≤ t → ∫⁻ g, ENNReal.ofReal (Real.exp (t * |Y g|)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (V * t ^ 2 / 2)) := fun t _ => lintegral_exp_abs_sphereAvg_le hd hr x t
  have hWe : ∀ t : ℝ, 0 ≤ t → t ≤ c / ξ → ∫⁻ g, ENNReal.ofReal (Real.exp (t * |W g|)) ∂μ ≤ 2 := by
    intro t ht0 ht
    have e := lintegral_comp_simField hd (G := fun g => ENNReal.ofReal (Real.exp (t * |F g|)))
      ((measurable_const.mul hFm.abs).exp.ennreal_ofReal) x hr O
    simp only [hW]
    rw [e]
    refine le_trans (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hW0
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by rwa [le_div_iff₀ hξ] at ht ⊢) (abs_nonneg _)
  -- `L^q` bounds
  have hq0 : 0 < q := by linarith
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hXn : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (9 * (q * ξ * S)) :=
    eLpNorm_le_of_lintegral hq (by norm_num) (by positivity)
      (lintegral_abs_rpow_le hYm hWm hξ hc hS0 hSV hSc hYe hWe hq0)
  set Rem : DistRd d → ℝ := fun g => Real.exp (X g) - 1 - X g with hRem
  have hRemm : Measurable Rem := (hXm.exp.sub measurable_const).sub hXm
  have hRn : eLpNorm Rem (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V₁))) := by
    have hl := lintegral_rem_le hYm hWm hξ hc hV0 hS0 hSV hSc hYe hWe hq hqc
    have hpt : ∀ g, |Rem g| ^ q ≤ (|X g| ^ 2 * Real.exp |X g|) ^ q := by
      intro g
      have h0 : 0 ≤ Rem g := by simp only [hRem]; linarith [Real.add_one_le_exp (X g)]
      have h1 : Rem g ≤ |X g| ^ 2 * Real.exp |X g| := by
        simp only [hRem]; rw [sq_abs]; linarith [exp_le_one_add_add_sq_mul_exp_abs (X g)]
      rw [abs_of_nonneg h0]
      exact Real.rpow_le_rpow h0 h1 hq0.le
    have hl' : ∫⁻ g, ENNReal.ofReal (|Rem g| ^ q) ∂μ ≤
        ENNReal.ofReal (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V)) ^ q) :=
      (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)).trans hl
    refine (eLpNorm_le_of_lintegral hq (by norm_num) (by positivity) hl').trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have hZn : eLpNorm (fun g => Z (simField x r O g)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Zb := by
    rw [eLpNorm_comp_simField hd hZm _ x hr O]; exact hZ
  have h1n : eLpNorm (fun _ : DistRd d => (1 : ℝ)) (ENNReal.ofReal q) μ ≤ 1 := by
    refine (eLpNorm_le_of_ae_bound (C := 1) (ae_of_all _ fun _ => by simp)).trans (le_of_eq ?_)
    simp
  -- the a.s. identity
  have hrr : ‖x - y‖ = r := hrd.symm
  have hid := ae_pair_identity hd hsub hD hxy hO
  rw [hrr] at hid
  have hρ : ∀ᵐ g ∂μ, (rho D g).1 (x, y) = r ^ a * Real.exp (X g) ∧
      segLenPairing g x y = r * (Y g + segPairing (simField x r O g) 0 (e₁ d)) := by
    filter_upwards [hid] with g hg
    rw [had]; exact hg
  have hra0 : 0 ≤ r ^ a := Real.rpow_nonneg hr.le a
  have hA : AEStronglyMeasurable (fun g => r ^ a * Rem g) μ :=
    (measurable_const.mul hRemm).aestronglyMeasurable
  have hC : AEStronglyMeasurable (fun g => r * Z (simField x r O g)) μ :=
    (measurable_const.mul (hZm.comp hsm)).aestronglyMeasurable
  have hAn : eLpNorm (fun g => r ^ a * Rem g) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (r ^ a * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V₁)))) := by
    rw [eLpNorm_const_mul_eq hra0, ENNReal.ofReal_mul hra0]; gcongr
  have hCn : eLpNorm (fun g => r * Z (simField x r O g)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (r * Zb) := by
    rw [eLpNorm_const_mul_eq hr.le, ENNReal.ofReal_mul hr.le]; gcongr
  have hT0 : 0 ≤ r ^ a * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * V₁))) := by positivity
  have hX0 : 0 ≤ 9 * (q * ξ * S) := by positivity
  refine ⟨?_, ?_⟩
  · -- (4.9)
    have hae : (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) =ᵐ[μ]
        fun g => r ^ a * Rem g + (r ^ a - r) * (1 + X g) + r * Z (simField x r O g) := by
      filter_upwards [hρ] with g ⟨h1, h2⟩
      rw [h1, h2, hrr]; simp only [hRem, hX, hW, hZd, hF]; ring
    have hB : AEStronglyMeasurable (fun g => (r ^ a - r) * (1 + X g)) μ :=
      (measurable_const.mul (measurable_const.add hXm)).aestronglyMeasurable
    have hBn : eLpNorm (fun g => (r ^ a - r) * (1 + X g)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (|r ^ a - r| * (1 + 9 * (q * ξ * S))) := by
      have e : (fun g => (r ^ a - r) * (1 + X g)) = (r ^ a - r) • ((fun _ => (1 : ℝ)) + X) := rfl
      rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_add zero_le_one hX0, ENNReal.ofReal_one]
      gcongr
      exact (eLpNorm_add_le aestronglyMeasurable_const hXm.aestronglyMeasurable h1q).trans (add_le_add h1n hXn)
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add3_le hA hB hC h1q).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg hT0 (by positivity)) (by positivity),
      ENNReal.ofReal_add hT0 (by positivity)]
    gcongr
  · -- (4.10)
    have hae : (fun g => (rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y) =ᵐ[μ]
        fun g => r ^ a * Rem g + (r ^ a - r) * X g + r * Z (simField x r O g) := by
      filter_upwards [hρ] with g ⟨h1, h2⟩
      rw [h1, h2, hrr, ← had]; simp only [hRem, hX, hW, hZd, hF]; ring
    have hB : AEStronglyMeasurable (fun g => (r ^ a - r) * X g) μ :=
      (measurable_const.mul hXm).aestronglyMeasurable
    have hBn : eLpNorm (fun g => (r ^ a - r) * X g) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (|r ^ a - r| * (9 * (q * ξ * S))) := by
      have e : (fun g => (r ^ a - r) * X g) = (r ^ a - r) • X := rfl
      rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
      gcongr
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add3_le hA hB hC h1q).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg hT0 (by positivity)) (by positivity),
      ENNReal.ofReal_add hT0 (by positivity)]
    gcongr

namespace PairExp

/-! ## Real bookkeeping for the main theorem -/

/-- `√(L + V₀) + 2/c ≤ (√V₀ + 2/c)(1 + L)` for `L ≥ 0`, `V₀ ≥ 1`, `c > 0`. -/
theorem sqrt_add_le {L V₀ c : ℝ} (hL : 0 ≤ L) (hV₀ : 1 ≤ V₀) (hc : 0 < c) :
    Real.sqrt (L + V₀) + 2 / c ≤ (Real.sqrt V₀ + 2 / c) * (1 + L) := by
  have hle : L + V₀ ≤ V₀ * (1 + L) ^ 2 := by
    have : L ≤ V₀ * (2 * L + L ^ 2) := by nlinarith
    nlinarith
  have h1 : Real.sqrt (L + V₀) ≤ Real.sqrt V₀ * (1 + L) := by
    calc Real.sqrt (L + V₀) ≤ Real.sqrt (V₀ * (1 + L) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt V₀ * (1 + L) := by rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
  have h2 : 2 / c ≤ 2 / c * (1 + L) := le_mul_of_one_le_right (by positivity) (by linarith)
  calc Real.sqrt (L + V₀) + 2 / c ≤ Real.sqrt V₀ * (1 + L) + 2 / c * (1 + L) := add_le_add h1 h2
    _ = (Real.sqrt V₀ + 2 / c) * (1 + L) := by ring

/-- The quadratic-remainder term. -/
theorem term_R_le {q ξ S A₀ L V₀ ℓ r ra KR rα : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ A₀ * (1 + L))
    (hL : 0 ≤ L) (hV₀ : 0 ≤ V₀) (hκ1 : 8 * q * ξ ^ 2 ≤ 1) (hra0 : 0 ≤ ra) (hra : ra ≤ r * Real.exp (ℓ * L))
    (hrf : (1 + L) ^ 2 * (r * Real.exp ((ℓ + 8 * q * ξ ^ 2) * L)) ≤ KR * rα) :
    ra * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * (L + V₀)))) ≤
      (96 * q ^ 2 * A₀ ^ 2 * Real.exp V₀ * KR) * (ξ ^ 2 * rα) := by
  have hexpV : Real.exp (8 * q * ξ ^ 2 * (L + V₀)) ≤ Real.exp V₀ * Real.exp (8 * q * ξ ^ 2 * L) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : 8 * q * ξ ^ 2 * V₀ ≤ 1 * V₀ := mul_le_mul_of_nonneg_right hκ1 hV₀
    linarith
  have hS2 : S ^ 2 ≤ A₀ ^ 2 * (1 + L) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hS0 hS 2
  have hcomb : ra * Real.exp (8 * q * ξ ^ 2 * L) ≤ r * Real.exp ((ℓ + 8 * q * ξ ^ 2) * L) := by
    calc ra * Real.exp (8 * q * ξ ^ 2 * L) ≤ r * Real.exp (ℓ * L) * Real.exp (8 * q * ξ ^ 2 * L) := by
          gcongr
      _ = r * Real.exp ((ℓ + 8 * q * ξ ^ 2) * L) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  calc ra * (6 * ((4 * q * ξ * S) ^ 2 * Real.exp (8 * q * ξ ^ 2 * (L + V₀))))
      = 96 * q ^ 2 * ξ ^ 2 * S ^ 2 * (ra * Real.exp (8 * q * ξ ^ 2 * (L + V₀))) := by ring
    _ ≤ 96 * q ^ 2 * ξ ^ 2 * (A₀ ^ 2 * (1 + L) ^ 2) *
        (ra * (Real.exp V₀ * Real.exp (8 * q * ξ ^ 2 * L))) := by gcongr
    _ = 96 * q ^ 2 * ξ ^ 2 * A₀ ^ 2 * Real.exp V₀ * ((1 + L) ^ 2 * (ra * Real.exp (8 * q * ξ ^ 2 * L))) := by
        ring
    _ ≤ 96 * q ^ 2 * ξ ^ 2 * A₀ ^ 2 * Real.exp V₀ *
        ((1 + L) ^ 2 * (r * Real.exp ((ℓ + 8 * q * ξ ^ 2) * L))) := by gcongr
    _ ≤ 96 * q ^ 2 * ξ ^ 2 * A₀ ^ 2 * Real.exp V₀ * (KR * rα) := by gcongr
    _ = (96 * q ^ 2 * A₀ ^ 2 * Real.exp V₀ * KR) * (ξ ^ 2 * rα) := by ring

/-- The two `r^a − r` terms. -/
theorem term_B_le {q ξ S A₀ L ℓ r dif KR rα : ℝ} (hq : 0 ≤ q) (hA₀ : 0 ≤ A₀) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hS0 : 0 ≤ S) (hS : S ≤ A₀ * (1 + L)) (hL : 0 ≤ L) (hℓ0 : 0 ≤ ℓ) (hr0 : 0 ≤ r)
    (hdiff : dif ≤ ℓ * L * (r * Real.exp (ℓ * L))) (hrf : (1 + L) ^ 2 * (r * Real.exp (ℓ * L)) ≤ KR * rα) :
    dif * (1 + 9 * (q * ξ * S)) ≤ ((1 + 9 * q * A₀) * KR) * (ℓ * rα) ∧
      dif * (9 * (q * ξ * S)) ≤ ((1 + 9 * q * A₀) * KR) * (ξ * ℓ * rα) := by
  set E := r * Real.exp (ℓ * L) with hE
  have hE0 : 0 ≤ E := by positivity
  have hξS : ξ * S ≤ ξ * (A₀ * (1 + L)) := mul_le_mul_of_nonneg_left hS hξ0
  have hξS1 : ξ * S ≤ A₀ * (1 + L) := hξS.trans (by
    have : 0 ≤ A₀ * (1 + L) := by positivity
    nlinarith)
  have h2' : dif ≤ ℓ * (1 + L) * E := hdiff.trans (by gcongr; linarith)
  have hKR : 0 ≤ KR * rα := ((by positivity : (0 : ℝ) ≤ (1 + L) ^ 2 * E)).trans hrf
  constructor
  · have h1' : 1 + 9 * (q * ξ * S) ≤ (1 + 9 * q * A₀) * (1 + L) := by
      have : q * (ξ * S) ≤ q * (A₀ * (1 + L)) := mul_le_mul_of_nonneg_left hξS1 hq
      nlinarith
    have hd0 : 0 ≤ 1 + 9 * (q * ξ * S) := by positivity
    calc dif * (1 + 9 * (q * ξ * S)) ≤ ℓ * (1 + L) * E * ((1 + 9 * q * A₀) * (1 + L)) := by
          rcases le_total 0 dif with h | h
          · exact mul_le_mul h2' h1' hd0 (by positivity)
          · have : dif * (1 + 9 * (q * ξ * S)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hd0
            exact this.trans (by positivity)
      _ = ℓ * (1 + 9 * q * A₀) * ((1 + L) ^ 2 * E) := by ring
      _ ≤ ℓ * (1 + 9 * q * A₀) * (KR * rα) := by gcongr
      _ = ((1 + 9 * q * A₀) * KR) * (ℓ * rα) := by ring
  · have h1' : 9 * (q * ξ * S) ≤ ξ * (9 * q * A₀ * (1 + L)) := by
      have : q * (ξ * S) ≤ q * (ξ * (A₀ * (1 + L))) := mul_le_mul_of_nonneg_left hξS hq
      nlinarith
    have hd0 : 0 ≤ 9 * (q * ξ * S) := by positivity
    calc dif * (9 * (q * ξ * S)) ≤ ℓ * (1 + L) * E * (ξ * (9 * q * A₀ * (1 + L))) := by
          rcases le_total 0 dif with h | h
          · exact mul_le_mul h2' h1' hd0 (by positivity)
          · have : dif * (9 * (q * ξ * S)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hd0
            exact this.trans (by positivity)
      _ = ξ * ℓ * (9 * q * A₀) * ((1 + L) ^ 2 * E) := by ring
      _ ≤ ξ * ℓ * (9 * q * A₀) * (KR * rα) := by gcongr
      _ ≤ ξ * ℓ * (1 + 9 * q * A₀) * (KR * rα) := by gcongr; linarith
      _ = ((1 + 9 * q * A₀) * KR) * (ξ * ℓ * rα) := by ring

/-- `r ≤ B r^α` for `0 < r ≤ B`, `B ≥ 1`, `0 ≤ α ≤ 1`. -/
theorem le_mul_rpow {r B α : ℝ} (hr0 : 0 < r) (hrB : r ≤ B) (hB : 1 ≤ B) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    r ≤ B * r ^ α := by
  rcases le_total r 1 with h | h
  · have h1 : r ≤ r ^ α := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr0 h hα1
    have h2 : 0 ≤ r ^ α := Real.rpow_nonneg hr0.le α
    nlinarith
  · have : 1 ≤ r ^ α := Real.one_le_rpow h hα0
    nlinarith

end PairExp

/-! ## G Lemma 4.4 -/

/-- **G Lemma 4.4, (4.9)–(4.10), `q`-tracked (7.13)** (every `d ≥ 2`; PLAN-G §3 PG-L44): for `0 < α < 1` and
`R > 0` there is `C₀` (independent of `q`) such that for every `q ≥ 2` there are a window `ξ₃ > 0` and `C_q` with:
for every `ξ ∈ (0, ξ₃]`, every strong `D` at `ξ`, every family `η` of constant-speed `D`-geodesics `0 → e₁` (a.s.)
and all `x ≠ y` in `B̄_R`, with `r = |x − y|`, `ℓ = |1 − ξ Q_ξ|`,
`‖ρ(x,y) − r − ξ L_xy‖_q ≤ r^α (C₀ √q ξ √m_{q/2} + C_q (ξ √ω + ℓ + ξ²))` and
`‖ρ(x,y) − r^{ξQ_ξ} − ξ L_xy‖_q ≤ r^α (C₀ √q ξ √m_{q/2} + C_q (ξ √ω + ξ ℓ + ξ²))`.
Named hypothesis: `hL : PairExp.RemainderLqStmt d` (PG-L43 `remainder_Lq`, not landed). -/
theorem pair_expansion (hL : PairExp.RemainderLqStmt d) (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (R : ℝ) (hR : 0 < R) :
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
            Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + ξ * |1 - ξ * distExp d ξ| + ξ ^ 2))) := by
  obtain ⟨C₀L, hC₀L, hLq⟩ := hL
  obtain ⟨ξe, c, hξe, hc, hexp⟩ := expMoment_all hd
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_pinLaw_le (d := d) hd
  set B : ℝ := 2 * R + 1 with hB
  set V₀ : ℝ := 2 * R + |K| + 1 with hV₀
  set s : ℝ := (1 - α) / 2 with hs
  set A₀ : ℝ := Real.sqrt V₀ + 2 / c with hA₀
  set KR : ℝ := rK α B with hKR
  have hB1 : 1 ≤ B := by linarith
  have hV₀1 : 1 ≤ V₀ := by linarith [abs_nonneg K]
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 / 2 := by linarith
  have hA₀0 : 0 < A₀ := by positivity
  have hKR0 : 0 ≤ KR := by rw [hKR, rK]; positivity
  refine ⟨C₀L * B, fun q hq => ?_⟩
  obtain ⟨ξL, CL, hξL, hLq'⟩ := hLq q hq
  have hq0 : 0 < q := by linarith
  set sd : ℝ := Real.sqrt (2 * d) with hsd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd0 : 0 < sd := Real.sqrt_pos.2 (by linarith)
  set ξ₃ : ℝ := min (min (unifXi d) ξL)
    (min ξe (min (c / (4 * q)) (min 1 (min (s / (2 * sd)) (s / (16 * q)))))) with hξ₃
  set Cq : ℝ := B * |CL| + (1 + 9 * q * A₀) * KR + 96 * q ^ 2 * A₀ ^ 2 * Real.exp V₀ * KR with hCq
  have hu0 := unifXi_pos hd
  refine ⟨ξ₃, Cq, ?_, ?_⟩
  · exact lt_min (lt_min hu0 hξL) (lt_min hξe (lt_min (by positivity)
      (lt_min one_pos (lt_min (by positivity) (by positivity)))))
  intro ξ hξ D hD η hη x y hx hy hxy
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξu : ξ ≤ unifXi d := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξL' : ξ ≤ ξL := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ' := hξ3.trans (min_le_right _ _)
  have hξe' : ξ ≤ ξe := hξ'.trans (min_le_left _ _)
  have hξ'' := hξ'.trans (min_le_right _ _)
  have hξc : ξ ≤ c / (4 * q) := hξ''.trans (min_le_left _ _)
  have hξ''' := hξ''.trans (min_le_right _ _)
  have hξ1 : ξ ≤ 1 := hξ'''.trans (min_le_left _ _)
  have hξsd : ξ ≤ s / (2 * sd) := hξ'''.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξsq : ξ ≤ s / (16 * q) := hξ'''.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : ξ ∈ subcritSet d := (unitScaleInput_unif hd).sub ξ ⟨hξ0, hξu⟩
  have hW0 := hexp ξ ⟨hξ0, hξe'⟩ D hD
  have hqc : 4 * q * ξ ≤ c := by rw [le_div_iff₀ (by positivity)] at hξc; linarith
  have hZ := hLq' ξ ⟨hξ0, hξL'⟩ D hD η hη
  set m := PairExp.mpNorm (q / 2) η with hm
  set ω := PairExp.omegaG d ξ with hω
  set Zb : ℝ := C₀L * Real.sqrt q * ξ * Real.sqrt m + |CL| * ξ * Real.sqrt ω with hZbd
  have hZb0 : 0 ≤ Zb := by positivity
  have hZ' : eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d))
      (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal Zb := by
    refine hZ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hZbd]; gcongr; exact le_abs_self _
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
  set r := ‖x - y‖ with hr
  set a := ξ * distExp d ξ with ha
  set ℓ := |1 - ξ * distExp d ξ| with hℓd
  set L := |Real.log r| with hLd
  set V₁ : ℝ := |Real.log r| + (2 * R + |K| + 1) with hV₁
  set S : ℝ := Real.sqrt V₁ + 2 / c with hSd
  obtain ⟨h1, h2⟩ := pair_core hd hξ0 hsub hc (by linarith : (1 : ℝ) ≤ q) hqc hK hD hW0 hxR hxy hZb0 hZ'
    hr ha hV₁ hSd
  -- elementary bounds
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hrB : r ≤ B := (norm_sub_le x y).trans (by linarith)
  have hL0 : 0 ≤ L := abs_nonneg _
  have hℓa : |a - 1| = ℓ := by rw [abs_sub_comm]
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hℓ : ℓ ≤ s / 2 := by
    have h := F.abs_xi_mul_distExp_sub_one_le hd hξ0
    rw [← hℓa]
    calc |a - 1| ≤ sd * ξ := h
      _ ≤ sd * (s / (2 * sd)) := by gcongr
      _ = s / 2 := by field_simp
  have hκ : 8 * q * ξ ^ 2 ≤ s / 2 := by
    have h16 : 16 * q * ξ ≤ s := by rw [le_div_iff₀ (by positivity)] at hξsq; linarith
    calc 8 * q * ξ ^ 2 = (8 * q * ξ) * ξ := by ring
      _ ≤ (8 * q * ξ) * 1 := by gcongr
      _ ≤ s / 2 := by linarith
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr0 α
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hSle : S ≤ A₀ * (1 + L) := by
    rw [hSd, hA₀, hV₁]; exact sqrt_add_le hL0 hV₀1 hc
  have hra : r ^ a ≤ r * Real.exp (ℓ * L) := by have := rpow_le_mul_exp hr0 a; rwa [hℓa] at this
  have hdiff : |r ^ a - r| ≤ ℓ * L * (r * Real.exp (ℓ * L)) := by
    have := abs_rpow_sub_le hr0 a; rwa [hℓa] at this
  have hrf1 : (1 + L) ^ 2 * (r * Real.exp (ℓ * L)) ≤ KR * r ^ α :=
    rfac hα.le hα1 hB1 hr0 hrB hℓ0 (by linarith)
  have hrf2 : (1 + L) ^ 2 * (r * Real.exp ((ℓ + 8 * q * ξ ^ 2) * L)) ≤ KR * r ^ α :=
    rfac hα.le hα1 hB1 hr0 hrB (by positivity) (by linarith)
  have hrα : r ≤ B * r ^ α := le_mul_rpow hr0 hrB hB1 hα.le hα1.le
  -- the three terms
  have hTR := term_R_le (V₀ := V₀) hS0 hSle hL0 (by linarith) (by linarith)
    (Real.rpow_nonneg hr0.le a) hra hrf2
  obtain ⟨hTB, hTB2⟩ := term_B_le hq0.le hA₀0.le hξ0.le hξ1 hS0 hSle hL0 hℓ0 hr0.le hdiff hrf1
  have hV₁' : V₁ = L + V₀ := hV₁
  rw [hV₁'] at h1 h2
  have hTC : r * Zb ≤ r ^ α * (C₀L * B * Real.sqrt q * ξ * Real.sqrt m) +
      (B * |CL|) * (ξ * Real.sqrt ω * r ^ α) := by
    calc r * Zb ≤ (B * r ^ α) * Zb := by gcongr
      _ = _ := by rw [hZbd]; ring
  -- coefficients are dominated by `Cq`
  have hp1 : 0 ≤ (1 + 9 * q * A₀) * KR := by positivity
  have hp2 : 0 ≤ 96 * q ^ 2 * A₀ ^ 2 * Real.exp V₀ * KR := by positivity
  have hp3 : 0 ≤ B * |CL| := by positivity
  have hc1 : B * |CL| ≤ Cq := by rw [hCq]; linarith
  have hc2 : (1 + 9 * q * A₀) * KR ≤ Cq := by rw [hCq]; linarith
  have hc3 : 96 * q ^ 2 * A₀ ^ 2 * Real.exp V₀ * KR ≤ Cq := by rw [hCq]; linarith
  have k1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ ξ * Real.sqrt ω * r ^ α)
  have k2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ ℓ * r ^ α)
  have k3 := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ ξ ^ 2 * r ^ α)
  have k4 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ ξ * ℓ * r ^ α)
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have e : r ^ α * (C₀L * B * Real.sqrt q * ξ * Real.sqrt m + Cq * (ξ * Real.sqrt ω + ℓ + ξ ^ 2)) =
        r ^ α * (C₀L * B * Real.sqrt q * ξ * Real.sqrt m) + Cq * (ξ * Real.sqrt ω * r ^ α) +
          Cq * (ℓ * r ^ α) + Cq * (ξ ^ 2 * r ^ α) := by ring
    rw [e]; linarith
  · have e : r ^ α * (C₀L * B * Real.sqrt q * ξ * Real.sqrt m + Cq * (ξ * Real.sqrt ω + ξ * ℓ + ξ ^ 2)) =
        r ^ α * (C₀L * B * Real.sqrt q * ξ * Real.sqrt m) + Cq * (ξ * Real.sqrt ω * r ^ α) +
          Cq * (ξ * ℓ * r ^ α) + Cq * (ξ ^ 2 * r ^ α) := by ring
    rw [e]; linarith

end SmallParameterAllDim.G
