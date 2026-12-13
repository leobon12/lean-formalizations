import SmallParameterAllDim.G.Chain.Card
import SmallParameterAllDim.G.Line.GaussMax
import SmallParameterAllDim.G.Line.PairingFacts
import SmallParameterAllDim.F.Law
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Norm.Rho
import HigherDimLQGMetric.Select.GeodRel
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.ParamRate
import SmallParameterAllDim.G.Line.Triangle
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.PairExpansion

/-!
# G Lemma 6.1 (endpoint chains), packet G2-P6c of PLAN-G

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Lemma 6.1 (statement p. 16, proof pp. 17–18).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-! ## The inputs as planned statements (named hypotheses; all discharged by landed modules at the end of the file) -/

/-- PG-L43's planned `mpNorm p η = ‖M‖_{L^p}` (`M = maxDev d (η g)`), written out. -/
def mpNormL61 (d : ℕ) (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : ℝ :=
  (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)

/-- PG-L43's planned `omegaG d ξ = ξ log²(e/ξ) + ℓ log(e/ℓ)`, `ℓ = |1 − ξ Q_ξ|`, written out. -/
def omegaL61 (d : ℕ) (ξ : ℝ) : ℝ :=
  ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)

/-- **PG-L44 `pair_expansion`, its (4.9) conjunct** (PLAN-G §3, Layer C; G Lemma 4.4 (4.9) with the `q`-tracked
form (7.13)), verbatim after `(hd : 2 ≤ d)`, with PG-L43's `mpNorm`/`omegaG` written out. -/
def PairExpansionStmt (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ R : ℝ, 0 < R →
    ∃ C₀ : ℝ, ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ x y : Rd d, x ∈ closedBall (0 : Rd d) R → y ∈ closedBall (0 : Rd d) R → x ≠ y →
        eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
            (normLGFLaw d) ≤
          ENNReal.ofReal (‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ * Real.sqrt (mpNormL61 d (q / 2) η) +
            Cq * (ξ * Real.sqrt (omegaL61 d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)))

/-- **PG-L52 `lemma52_triangle`** (PLAN-G §3, Layer D; G Lemma 5.2, (5.2)), verbatim after `(hd : 2 ≤ d)`:
`‖L_ab + L_bc − L_ac‖₂ ≤ C √(s H) + C H √(log (e + 1/s))`, `s = |a − c|`, `H = dist(b, [a, c])`. -/
def TriangleStmt (d : ℕ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ a b c : Rd d,
    a ∈ closedBall (0 : Rd d) R → b ∈ closedBall (0 : Rd d) R → c ∈ closedBall (0 : Rd d) R → a ≠ c →
      eLpNorm (fun g => segLenPairing g a b + segLenPairing g b c - segLenPairing g a c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖)))


/-! ## Step 1: the deterministic chain inequalities -/

namespace L61

/-- **Reverse triangle inequality along a chain, anchored on the left** (G p. 17, Step 2, "first for finite chains
and then by metric continuity"). `ρ` is any continuous metric function, `L` any continuous kernel, `E = ρ − |·| − ξL`.
For a chain `c n → z` whose Euclidean loss is at most `K` (G (6.6), finite form), the lower bound
`ρ(A, z) ≥ |A − z| + ξ L(A, z) − K − |E(A, c₀)| − Σ |E(c_{n+1}, c_n)| − ξ Σ |L_{A c_{n+1}} + L_{c_{n+1} c_n} − L_{A c_n}|`
holds, in `ℝ≥0∞` form (no summability needed). -/
theorem chain_lower {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ)
    {L : Rd d → Rd d → ℝ} (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ K : ℝ} (hξ : 0 ≤ ξ)
    {A z : Rd d} {c : ℕ → Rd d} (hc : Tendsto c atTop (𝓝 z))
    (hK : ∀ N, ‖A - c N‖ - K ≤ ‖A - c 0‖ - ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖)
    {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞}
    (ha : ENNReal.ofReal |ρ (A, c 0) - ‖A - c 0‖ - ξ * L A (c 0)| ≤ a)
    (han : ∀ n, ENNReal.ofReal |ρ (c (n + 1), c n) - ‖c (n + 1) - c n‖ - ξ * L (c (n + 1)) (c n)| ≤ an n)
    (hbn : ∀ n, ENNReal.ofReal |L A (c (n + 1)) + L (c (n + 1)) (c n) - L A (c n)| ≤ bn n) :
    ENNReal.ofReal (‖A - z‖ + ξ * L A z - K - ρ (A, z)) ≤
      a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
  set E : ℕ → ℝ := fun n => ρ (c (n + 1), c n) - ‖c (n + 1) - c n‖ - ξ * L (c (n + 1)) (c n) with hE
  set Df : ℕ → ℝ := fun n => L A (c (n + 1)) + L (c (n + 1)) (c n) - L A (c n) with hDf
  have hchain : ∀ N, ρ (A, c 0) ≤ ρ (A, c N) + ∑ n ∈ Finset.range N, ρ (c (n + 1), c n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := hρ.triangle A (c (N + 1)) (c N)
      linarith
  have hfin : ∀ N, ‖A - c N‖ + ξ * L A (c N) - K - ρ (A, z) - ρ (z, c N) ≤
      |ρ (A, c 0) - ‖A - c 0‖ - ξ * L A (c 0)| + ∑ n ∈ Finset.range N, |E n| +
        ξ * ∑ n ∈ Finset.range N, |Df n| := by
    intro N
    have h1 := hchain N
    have h2 := hρ.triangle A z (c N)
    have htel : ∑ n ∈ Finset.range N, Df n =
        L A (c N) - L A (c 0) + ∑ n ∈ Finset.range N, L (c (n + 1)) (c n) := by
      rw [← Finset.sum_range_sub (fun n => L A (c n)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hDf]; ring
    have hsplit : ∑ n ∈ Finset.range N, ρ (c (n + 1), c n) =
        ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖ + ξ * ∑ n ∈ Finset.range N, L (c (n + 1)) (c n) +
          ∑ n ∈ Finset.range N, E n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hE]; rw [norm_sub_rev]; ring
    have hE' : ∑ n ∈ Finset.range N, E n ≤ ∑ n ∈ Finset.range N, |E n| :=
      Finset.sum_le_sum fun n _ => le_abs_self _
    have hD' : ξ * ∑ n ∈ Finset.range N, Df n ≤ ξ * ∑ n ∈ Finset.range N, |Df n| :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => le_abs_self _) hξ
    have hx : ξ * ∑ n ∈ Finset.range N, L (c (n + 1)) (c n) =
        ξ * ∑ n ∈ Finset.range N, Df n - ξ * L A (c N) + ξ * L A (c 0) := by rw [htel]; ring
    have hE0 := neg_abs_le (ρ (A, c 0) - ‖A - c 0‖ - ξ * L A (c 0))
    have hKN := hK N
    linarith
  have hlim : Tendsto (fun N => ‖A - c N‖ + ξ * L A (c N) - K - ρ (A, z) - ρ (z, c N)) atTop
      (𝓝 (‖A - z‖ + ξ * L A z - K - ρ (A, z) - ρ (z, z))) := by
    have h1 : Tendsto (fun N => ‖A - c N‖) atTop (𝓝 ‖A - z‖) := (tendsto_const_nhds.sub hc).norm
    have h2 : Tendsto (fun N => L A (c N)) atTop (𝓝 (L A z)) :=
      (hL.tendsto (A, z)).comp (tendsto_const_nhds.prodMk_nhds hc)
    have h3 : Tendsto (fun N => ρ (z, c N)) atTop (𝓝 (ρ (z, z))) :=
      (hρc.tendsto (z, z)).comp (tendsto_const_nhds.prodMk_nhds hc)
    exact (((h1.add (h2.const_mul ξ)).sub_const K).sub_const _).sub h3
  rw [hρ.self_eq_zero, sub_zero] at hlim
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun N => ?_
  simp only [Function.comp_apply]
  calc ENNReal.ofReal (‖A - c N‖ + ξ * L A (c N) - K - ρ (A, z) - ρ (z, c N))
      ≤ ENNReal.ofReal (|ρ (A, c 0) - ‖A - c 0‖ - ξ * L A (c 0)| + ∑ n ∈ Finset.range N, |E n| +
          ξ * ∑ n ∈ Finset.range N, |Df n|) := ENNReal.ofReal_le_ofReal (hfin N)
    _ = ENNReal.ofReal |ρ (A, c 0) - ‖A - c 0‖ - ξ * L A (c 0)| +
          ∑ n ∈ Finset.range N, ENNReal.ofReal |E n| +
          ENNReal.ofReal ξ * ∑ n ∈ Finset.range N, ENNReal.ofReal |Df n| := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun n _ => abs_nonneg _),
          ENNReal.ofReal_mul hξ, ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _,
          ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _]
    _ ≤ a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
        gcongr
        · exact (Finset.sum_le_sum fun n _ => han n).trans (ENNReal.sum_le_tsum _)
        · exact (Finset.sum_le_sum fun n _ => hbn n).trans (ENNReal.sum_le_tsum _)

/-- **The chain inequality anchored on the right** (the minus chain of G p. 17, anchored at `e₁`): the transposed
kernel in `chain_lower`. -/
theorem chain_lower_right {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ)
    {L : Rd d → Rd d → ℝ} (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ K : ℝ} (hξ : 0 ≤ ξ)
    {B z : Rd d} {c : ℕ → Rd d} (hc : Tendsto c atTop (𝓝 z))
    (hK : ∀ N, ‖B - c N‖ - K ≤ ‖B - c 0‖ - ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖)
    {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞}
    (ha : ENNReal.ofReal |ρ (c 0, B) - ‖c 0 - B‖ - ξ * L (c 0) B| ≤ a)
    (han : ∀ n, ENNReal.ofReal |ρ (c n, c (n + 1)) - ‖c n - c (n + 1)‖ - ξ * L (c n) (c (n + 1))| ≤ an n)
    (hbn : ∀ n, ENNReal.ofReal |L (c n) (c (n + 1)) + L (c (n + 1)) B - L (c n) B| ≤ bn n) :
    ENNReal.ofReal (‖z - B‖ + ξ * L z B - K - ρ (z, B)) ≤
      a + ∑' n, an n + ENNReal.ofReal ξ * ∑' n, bn n := by
  have hL' : Continuous fun p : Rd d × Rd d => (fun x y => L y x) p.1 p.2 := hL.comp continuous_swap
  have key := chain_lower (L := fun x y => L y x) (a := a) (an := an) (bn := bn) hρ hρc hL' hξ (A := B) hc hK
    (by rw [hρ.symm, norm_sub_rev]; exact ha)
    (fun n => by rw [hρ.symm, norm_sub_rev]; exact han n)
    (fun n => by
      have e : L (c (n + 1)) B + L (c n) (c (n + 1)) - L (c n) B =
          L (c n) (c (n + 1)) + L (c (n + 1)) B - L (c n) B := by ring
      rw [e]; exact hbn n)
  rwa [hρ.symm, norm_sub_rev] at key

/-- **The triangle field along the plus chain** (G p. 18): with `T x = L_{Ax} + L_{xB} − L_{AB}` and a chain `c n → z`,
`|T z| ≤ |T c₀| + Σ |L_{A c_{n+1}} + L_{c_{n+1} c_n} − L_{A c_n}| + Σ |L_{c_{n+1} c_n} + L_{c_n B} − L_{c_{n+1} B}|`
(the increment `T(c_{n+1}) − T(c_n)` is the difference of the two triangle defects). -/
theorem chain_T_bound {L : Rd d → Rd d → ℝ} (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2)
    {A B z : Rd d} {c : ℕ → Rd d} (hc : Tendsto c atTop (𝓝 z)) {t₀ : ℝ≥0∞} {bn wn : ℕ → ℝ≥0∞}
    (ht : ENNReal.ofReal |L A (c 0) + L (c 0) B - L A B| ≤ t₀)
    (hbn : ∀ n, ENNReal.ofReal |L A (c (n + 1)) + L (c (n + 1)) (c n) - L A (c n)| ≤ bn n)
    (hwn : ∀ n, ENNReal.ofReal |L (c (n + 1)) (c n) + L (c n) B - L (c (n + 1)) B| ≤ wn n) :
    ENNReal.ofReal |L A z + L z B - L A B| ≤ t₀ + ∑' n, bn n + ∑' n, wn n := by
  set T : Rd d → ℝ := fun x => L A x + L x B - L A B with hT
  set Df : ℕ → ℝ := fun n => L A (c (n + 1)) + L (c (n + 1)) (c n) - L A (c n) with hDf
  set W : ℕ → ℝ := fun n => L (c (n + 1)) (c n) + L (c n) B - L (c (n + 1)) B with hW
  have hfin : ∀ N, |T (c N)| ≤ |T (c 0)| + ∑ n ∈ Finset.range N, |Df n| + ∑ n ∈ Finset.range N, |W n| := by
    intro N
    have htel : T (c N) - T (c 0) = ∑ n ∈ Finset.range N, (Df n - W n) := by
      rw [← Finset.sum_range_sub (fun n => T (c n))]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hT, hDf, hW]; ring
    have h1 : |∑ n ∈ Finset.range N, (Df n - W n)| ≤
        ∑ n ∈ Finset.range N, |Df n| + ∑ n ∈ Finset.range N, |W n| := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => abs_sub _ _)
    have h2 : |T (c N)| ≤ |T (c 0)| + |T (c N) - T (c 0)| := by
      have := abs_add_le (T (c 0)) (T (c N) - T (c 0)); rwa [add_sub_cancel] at this
    rw [htel] at h2; linarith
  have hTc : Continuous T := by
    simp only [hT]
    have h1 : Continuous fun x => L A x := hL.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun x => L x B := hL.comp (continuous_id.prodMk continuous_const)
    exact (h1.add h2).sub continuous_const
  have hlim : Tendsto (fun N => |T (c N)|) atTop (𝓝 |T z|) := ((hTc.tendsto z).comp hc).abs
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun N => ?_
  simp only [Function.comp_apply]
  calc ENNReal.ofReal |T (c N)|
      ≤ ENNReal.ofReal (|T (c 0)| + ∑ n ∈ Finset.range N, |Df n| + ∑ n ∈ Finset.range N, |W n|) :=
        ENNReal.ofReal_le_ofReal (hfin N)
    _ = ENNReal.ofReal |T (c 0)| + ∑ n ∈ Finset.range N, ENNReal.ofReal |Df n| +
          ∑ n ∈ Finset.range N, ENNReal.ofReal |W n| := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun n _ => abs_nonneg _),
          ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun n _ => abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _,
          ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _]
    _ ≤ t₀ + ∑' n, bn n + ∑' n, wn n := by
        gcongr
        · exact (Finset.sum_le_sum fun n _ => hbn n).trans (ENNReal.sum_le_tsum _)
        · exact (Finset.sum_le_sum fun n _ => hwn n).trans (ENNReal.sum_le_tsum _)

end L61


/-! ## Step 2: `Lq` tools (finite maxima, countable sums) and Gaussian triangle defects -/

namespace L61

section Lq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem eLpNorm_ofReal_eq {ε : Type*} [ENorm ε] (f : Ω → ε) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) P = (∫⁻ ω, ‖f ω‖ₑ ^ q ∂P) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]

theorem eLpNorm_le_of_lintegral_le {ε : Type*} [ENorm ε] {f : Ω → ε} {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ B ^ q) : eLpNorm f (ENNReal.ofReal q) P ≤ B := by
  rw [eLpNorm_ofReal_eq f hq]
  calc _ ≤ (B ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem lintegral_le_of_eLpNorm_le {ε : Type*} [ENorm ε] {f : Ω → ε} {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal q) P ≤ B) : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ B ^ q := by
  rw [eLpNorm_ofReal_eq f hq] at h
  have := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at this

/-- **`Lq` norm of a finite maximum** (G p. 22, "`‖max_{i ≤ N} X_i‖_q ≤ N^{1/q} max_i ‖X_i‖_q`"). -/
theorem eLpNorm_finset_sup_le {ι : Type*} (F : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (hX : ∀ i ∈ F, AEMeasurable (X i) P) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (hB : ∀ i ∈ F, eLpNorm (X i) (ENNReal.ofReal q) P ≤ B) :
    eLpNorm (fun ω => F.sup fun i => X i ω) (ENNReal.ofReal q) P ≤ (F.card : ℝ≥0∞) ^ (1 / q) * B := by
  apply eLpNorm_le_of_lintegral_le hq
  have hpt : ∀ ω, ‖F.sup (fun i => X i ω)‖ₑ ^ q ≤ ∑ i ∈ F, X i ω ^ q := by
    intro ω
    rw [enorm_eq_self]
    rcases F.eq_empty_or_nonempty with hF | hF
    · simp [hF, ENNReal.zero_rpow_of_pos hq]
    · obtain ⟨i, hi, he⟩ := F.exists_mem_eq_sup hF (fun i => X i ω)
      rw [he]
      exact Finset.single_le_sum (f := fun i => X i ω ^ q) (fun _ _ => bot_le) hi
  calc ∫⁻ ω, ‖F.sup (fun i => X i ω)‖ₑ ^ q ∂P ≤ ∫⁻ ω, ∑ i ∈ F, X i ω ^ q ∂P := lintegral_mono hpt
    _ = ∑ i ∈ F, ∫⁻ ω, X i ω ^ q ∂P := lintegral_finsetSum' _ fun i hi => (hX i hi).pow_const q
    _ ≤ ∑ i ∈ F, B ^ q := Finset.sum_le_sum fun i hi => by
        have := lintegral_le_of_eLpNorm_le hq (hB i hi)
        simpa [enorm_eq_self] using this
    _ = ((F.card : ℝ≥0∞) ^ (1 / q) * B) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- **Countable Minkowski inequality** for `ℝ≥0∞`-valued functions. -/
theorem eLpNorm_tsum_le {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => ∑' n, f n ω) (ENNReal.ofReal q) P ≤ ∑' n, eLpNorm (f n) (ENNReal.ofReal q) P := by
  have hq0 : 0 < q := by linarith
  set B := ∑' n, eLpNorm (f n) (ENNReal.ofReal q) P
  apply eLpNorm_le_of_lintegral_le hq0
  have hN : ∀ N, ∫⁻ ω, (∑ n ∈ Finset.range N, f n ω) ^ q ∂P ≤ B ^ q := by
    intro N
    have h1 : eLpNorm (∑ n ∈ Finset.range N, f n) (ENNReal.ofReal q) P ≤ B :=
      (eLpNorm_sum_le (fun n _ => (hf n).aestronglyMeasurable) (by simpa using hq)).trans
        (ENNReal.sum_le_tsum _)
    have := lintegral_le_of_eLpNorm_le hq0 h1
    simpa [enorm_eq_self, Finset.sum_apply] using this
  have hlim : ∀ ω, Tendsto (fun N => (∑ n ∈ Finset.range N, f n ω) ^ q) atTop
      (𝓝 ((∑' n, f n ω) ^ q)) :=
    fun ω => (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_nat_tsum _)
  calc ∫⁻ ω, ‖∑' n, f n ω‖ₑ ^ q ∂P
      = ∫⁻ ω, liminf (fun N => (∑ n ∈ Finset.range N, f n ω) ^ q) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [enorm_eq_self, (hlim ω).liminf_eq]
    _ ≤ liminf (fun N => ∫⁻ ω, (∑ n ∈ Finset.range N, f n ω) ^ q ∂P) atTop :=
        lintegral_liminf_le' fun N => by
          simpa [Finset.sum_apply] using
            (Finset.aemeasurable_sum (Finset.range N) fun n _ => hf n).pow_const q
    _ ≤ B ^ q := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hN)

end Lq

section Gauss

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Triangle defects are centred Gaussians** (used for the Gaussian maximum estimate (5.4) in G Step 3): on any
probability space carrying a pinned LGF, `L_ab + L_bc − L_ac` (`L = segLenPairing`, `a, b, c` pairwise distinct) is a
centred Gaussian. The mollified version is `h(φ_n) − h(ψ_n)` with `φ_n = |a−b| μ^n_{ab} + |b−c| μ^n_{bc}`,
`ψ_n = |a−c| μ^n_{ac} + m σ^n` (`m = |a−b| + |b−c| − |a−c|`, `σ^n` the mollified unit sphere), so `∫φ_n = ∫ψ_n`; it
converges a.s. by `segPairing_spec` and the pin `h_1(0) = 0`. -/
theorem defect_gaussian (hd : 2 ≤ d) (hS : SegPairingSpecStmt) {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {a b c : Rd d} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    HasGaussianLaw (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c - segLenPairing (h ω) a c) P ∧
      ∫ ω, (segLenPairing (h ω) a b + segLenPairing (h ω) b c - segLenPairing (h ω) a c) ∂P = 0 := by
  have hW := hh.1
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hae, -⟩ := hS d hd P h hh
  set m : ℝ := dist a b + dist b c - dist a c with hm_def
  set φ : ℕ → TestRd d := fun n => dist a b • FLaw.segBump n a b + dist b c • FLaw.segBump n b c with hφ
  set ψ : ℕ → TestRd d := fun n => dist a c • FLaw.segBump n a c + m • sphMol (FLaw.epsN n) 0 1 with hψ
  have hm : ∀ n, ∫ x, φ n x = ∫ x, ψ n x := by
    intro n
    simp only [hφ, hψ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((integrable_testOn _).const_mul _) ((integrable_testOn _).const_mul _),
      integral_add ((integrable_testOn _).const_mul _) ((integrable_testOn _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      FLaw.integral_segBump, FLaw.integral_segBump, FLaw.integral_segBump,
      integral_sphMol hd1 (FLaw.epsN_pos n)]
    ring
  set Z : ℕ → Ω → ℝ := fun n ω => h ω (φ n) - h ω (ψ n) with hZdef
  have hG : ∀ n, HasGaussianLaw (Z n) P := fun n => hW.hasGaussianLaw_sub (hm n)
  have hc : ∀ n, P[Z n] = 0 := fun n => hW.integral_sub_eq_zero (hm n)
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (sphMol (FLaw.epsN n) 0 1)) atTop (𝓝 0) := by
    filter_upwards [hW.ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), hh.2] with ω hω h0
    rw [sphProc_zero, h0] at hω
    refine hω.congr fun n => ?_
    rw [approxScale_zero]
    rfl
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop
      (𝓝 (segLenPairing (h ω) a b + segLenPairing (h ω) b c - segLenPairing (h ω) a c)) := by
    filter_upwards [hae, hY] with ω hω hy
    have e : ∀ n, Z n ω = dist a b * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure a b)) +
        dist b c * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure b c)) -
        dist a c * (∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure a c)) -
        m * h ω (sphMol (FLaw.epsN n) 0 1) := by
      intro n
      simp only [hZdef, hφ, hψ, map_add, map_smul, smul_eq_mul, FLaw.apply_segBump]
      ring
    simp_rw [e]
    have := ((((hω.2 a b hab).const_mul (dist a b)).add ((hω.2 b c hbc).const_mul (dist b c))).sub
      ((hω.2 a c hac).const_mul (dist a c))).sub (hy.const_mul m)
    simpa [segLenPairing] using this
  have hZm : AEMeasurable (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c -
      segLenPairing (h ω) a c) P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hG n).aemeasurable) hZ
  obtain ⟨hGZ, hcZ, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG hc hZm hZ
  exact ⟨hGZ, hcZ⟩

end Gauss

end L61


/-! ## Step 3: level bounds -/

namespace L61

/-- The triangle defect `L_ab + L_bc − L_ac` of the line-integral process (`L = segLenPairing`). -/
def defect (g : DistRd d) (a b c : Rd d) : ℝ := segLenPairing g a b + segLenPairing g b c - segLenPairing g a c

/-- The metric error `E_xy = ρ(x, y) − |x − y| − ξ L_xy` (G p. 17, Step 2). -/
def err (D : DistRd d → ContMetric d) (ξ : ℝ) (x y : Rd d) (g : DistRd d) : ℝ :=
  (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y

theorem measurable_finset_sup {α ι : Type*} [MeasurableSpace α] (F : Finset ι) {X : ι → α → ℝ≥0∞}
    (hX : ∀ i ∈ F, Measurable (X i)) : Measurable fun a => F.sup fun i => X i a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (hX i (Finset.mem_insert_self _ _)).sup
      (ih fun j hj => hX j (Finset.mem_insert_of_mem hj))

theorem measurable_segLenPairing (x y : Rd d) : Measurable fun g : DistRd d => segLenPairing g x y :=
  measurable_const.mul (FaceMedian.measurable_segPairing x y)

theorem measurable_defect (a b c : Rd d) : Measurable fun g : DistRd d => defect g a b c :=
  ((measurable_segLenPairing a b).add (measurable_segLenPairing b c)).sub (measurable_segLenPairing a c)

theorem measurable_err {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ : ℝ) (x y : Rd d) :
    Measurable (err D ξ x y) :=
  (((continuous_eval_const (x, y)).measurable.comp (measurable_subtype_coe.comp (measurable_rho hD))).sub
    measurable_const).sub (measurable_const.mul (measurable_segLenPairing x y))

/-- **Gaussian `Lp` bound of a triangle defect from its `L²` bound** (centred Gaussian, (5.4) with one variable). -/
theorem defect_eLpNorm_le (hd : 2 ≤ d) (hS : SegPairingSpecStmt) {a b c : Rd d} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {σ : ℝ} (hσ : 0 ≤ σ)
    (h2 : eLpNorm (fun g => defect g a b c) 2 (normLGFLaw d) ≤ ENNReal.ofReal σ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => defect g a b c) (ENNReal.ofReal p) (normLGFLaw d) ≤
      ENNReal.ofReal (2 * σ * Real.sqrt (p + 1)) := by
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec d hd
  set X : DistRd d → ℝ := fun g => defect g a b c with hX
  have hGX : HasGaussianLaw X (normLGFLaw d) ∧ ∫ g, X g ∂(normLGFLaw d) = 0 := by
    simpa [hX, defect] using defect_gaussian hd hS hh hab hbc hac
  obtain ⟨hG, h0⟩ := hGX
  have hLaw := GaussianLQG.hasLaw_of_hasGaussianLaw hG h0
  have hmem : MemLp X 2 (normLGFLaw d) := hG.memLp_two
  have hVar : Var[X; normLGFLaw d] ≤ σ ^ 2 := by
    refine (variance_le_expectation_sq hmem.aestronglyMeasurable).trans ?_
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff hσ).1 h2
    simp only [ENNReal.toReal_ofNat] at h3
    rw [Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ => by positivity) hσ two_pos] at h3
    have e : ∫ g, ‖X g‖ ^ (2 : ℝ) ∂(normLGFLaw d) = ∫ g, (X ^ 2) g ∂(normLGFLaw d) := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    rw [e, Real.rpow_two] at h3
    exact h3
  have key := eLpNorm_iSup_abs_gaussian_le_card (ι := Unit) (Z := fun _ => X)
    (v := fun _ => (Var[X; normLGFLaw d]).toNNReal) (fun _ => hLaw) hσ
    (fun _ => by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hVar) hp
  have e1 : (fun g => ⨆ _ : Unit, |X g|) = fun g => ‖X g‖ := by
    funext g; rw [ciSup_const, Real.norm_eq_abs]
  rw [e1, eLpNorm_norm] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl : Real.log (2 * (Fintype.card Unit : ℝ)) ≤ 1 := by
    simp only [Fintype.card_unit, Nat.cast_one, mul_one]
    exact (Real.log_two_lt_d9).le.trans (by norm_num)
  gcongr

/-- **Level bound for metric errors** (G p. 17, Step 2): the maximum of `|E|` over a finite family of pairs of length
at most `r` in `B̄_{R₀}`. -/
theorem error_level {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Rd d → Rd d → Ω → ℝ}
    (hEm : ∀ x y, AEMeasurable (E x y) P) {R₀ α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q) {𝔅 : ℝ≥0∞}
    (hE : ∀ x y : Rd d, ‖x‖ ≤ R₀ → ‖y‖ ≤ R₀ → x ≠ y →
      eLpNorm (E x y) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (‖x - y‖ ^ α) * 𝔅)
    {ι : Type*} (F : Finset ι) (x y : ι → Rd d) {r : ℝ}
    (hF : ∀ i ∈ F, x i ≠ y i ∧ ‖x i‖ ≤ R₀ ∧ ‖y i‖ ≤ R₀ ∧ ‖x i - y i‖ ≤ r) :
    eLpNorm (fun ω => F.sup fun i => ‖E (x i) (y i) ω‖ₑ) (ENNReal.ofReal q) P ≤
      (F.card : ℝ≥0∞) ^ (1 / q) * (ENNReal.ofReal (r ^ α) * 𝔅) := by
  refine eLpNorm_finset_sup_le F _ (fun i _ => (hEm _ _).enorm) hq fun i hi => ?_
  obtain ⟨hne, hx, hy, hr⟩ := hF i hi
  rw [eLpNorm_enorm]
  refine (hE _ _ hx hy hne).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact Real.rpow_le_rpow (norm_nonneg _) hr hα

/-- **Level bound for triangle defects** (G p. 17–18, Step 3): the maximum of `|L_ab + L_bc − L_ac|` over a finite
family of triangles in `B̄_{R₀}` with chord `≥ s₀` and altitude `≤ H`, via Lemma 5.2 and Gaussianity. -/
theorem defect_level (hd : 2 ≤ d) (hS : SegPairingSpecStmt) {R₀ C5 : ℝ} (hC5 : 0 ≤ C5)
    (hT : ∀ a b c : Rd d, ‖a‖ ≤ R₀ → ‖b‖ ≤ R₀ → ‖c‖ ≤ R₀ → a ≠ c →
      eLpNorm (fun g => defect g a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C5 * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C5 * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    {ι : Type*} (F : Finset ι) (a b c : ι → Rd d) {s₀ H : ℝ} (hs₀ : 0 < s₀) (hH : 0 ≤ H)
    (hF : ∀ i ∈ F, a i ≠ b i ∧ b i ≠ c i ∧ a i ≠ c i ∧ ‖a i‖ ≤ R₀ ∧ ‖b i‖ ≤ R₀ ∧ ‖c i‖ ≤ R₀ ∧
      s₀ ≤ ‖a i - c i‖ ∧ infDist (b i) (segment ℝ (a i) (c i)) ≤ H)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => F.sup fun i => ‖defect g (a i) (b i) (c i)‖ₑ) (ENNReal.ofReal p) (normLGFLaw d) ≤
      (F.card : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (2 * (C5 * Real.sqrt (2 * R₀ * H) +
        C5 * H * Real.sqrt (Real.log (Real.exp 1 + 1 / s₀))) * Real.sqrt (p + 1)) := by
  refine eLpNorm_finset_sup_le F _ (fun i _ => (measurable_defect _ _ _).enorm.aemeasurable)
    (by linarith) fun i hi => ?_
  obtain ⟨hab, hbc, hac, ha, hb, hc, hs, hHi⟩ := hF i hi
  rw [eLpNorm_enorm]
  have hs0 : 0 < ‖a i - c i‖ := hs₀.trans_le hs
  have hI0 : 0 ≤ infDist (b i) (segment ℝ (a i) (c i)) := infDist_nonneg
  have hac2 : ‖a i - c i‖ ≤ 2 * R₀ := (norm_sub_le _ _).trans (by linarith)
  refine defect_eLpNorm_le hd hS hab hbc hac (by positivity) ((hT _ _ _ ha hb hc hac).trans
    (ENNReal.ofReal_le_ofReal ?_)) hp
  have hlog : Real.log (Real.exp 1 + 1 / ‖a i - c i‖) ≤ Real.log (Real.exp 1 + 1 / s₀) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hR0 : 0 ≤ 2 * R₀ := by linarith [norm_nonneg (a i)]
  gcongr

end L61


/-! ## Step 4: the chain geometry (G p. 17, Step 1 and the altitude facts of Step 3) -/

namespace L61

open Chain

/-- A pair for the metric-error maxima: distinct, in `B̄_{R₀}`, length `≤ r`. -/
def UPred (R₀ r : ℝ) (x y : Rd d) : Prop := x ≠ y ∧ ‖x‖ ≤ R₀ ∧ ‖y‖ ≤ R₀ ∧ ‖x - y‖ ≤ r

/-- A triangle `(a, b, c)` for the defect maxima: pairwise distinct, in `B̄_{R₀}`, chord `|a − c| ≥ s₀`, altitude
`dist(b, [a, c]) ≤ H`. -/
def VPred (R₀ s₀ H : ℝ) (a b c : Rd d) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ‖a‖ ≤ R₀ ∧ ‖b‖ ≤ R₀ ∧ ‖c‖ ≤ R₀ ∧ s₀ ≤ ‖a - c‖ ∧ infDist b (segment ℝ a c) ≤ H

/-- The radius of a ball containing every chain point. -/
def bigR (d : ℕ) : ℝ := 7 + √d

/-- The maximal level-`n` edge length `(3/2 + √d) τ ℓ_n^β` (G (6.5)). -/
def edgeLen (d : ℕ) (κ τ : ℝ) (n : ℕ) : ℝ := (3 / 2 + √d) * (τ * chainLen κ n ^ (3 / 4 : ℝ))

/-- The level-`n` altitude bound `C_d R ℓ_n^β` (G p. 17, Step 3). -/
def altLen (d : ℕ) (κ R : ℝ) (n : ℕ) : ℝ := altConst d * (R * chainLen κ n ^ (3 / 4 : ℝ))

/-- The standing hypotheses on the chain parameters and the point `z ∈ C(J, R)`. -/
structure ChainHyp (κ τ R : ℝ) (z : Rd d) : Prop where
  hd : 0 < d
  κpos : 0 < κ
  κle : κ ≤ 1 / 24
  τpos : 0 < τ
  τle : τ ≤ 1
  Rpos : 0 < R
  Rle : R ≤ τ
  t1 : τ / 4 ≤ horiz z
  t2 : τ / 4 ≤ 1 - horiz z
  v : ‖transv z‖ ≤ 2 * R

namespace ChainHyp

variable {κ τ R : ℝ} {z : Rd d}

theorem refl (H : ChainHyp κ τ R z) : ChainHyp κ τ R (e₁ d - z) where
  hd := H.hd
  κpos := H.κpos
  κle := H.κle
  τpos := H.τpos
  τle := H.τle
  Rpos := H.Rpos
  Rle := H.Rle
  t1 := by rw [horiz_e₁_sub H.hd]; exact H.t2
  t2 := by rw [horiz_e₁_sub H.hd]; linarith [H.t1]
  v := by rw [norm_transv_e₁_sub H.hd]; exact H.v

theorem κ1 (H : ChainHyp κ τ R z) : κ ≤ 1 := H.κle.trans (by norm_num)

theorem norm_z (H : ChainHyp κ τ R z) : ‖z‖ ≤ 3 := by
  have h1 : |horiz z| ≤ 1 := abs_le.2 ⟨by linarith [H.t1, H.τpos], by linarith [H.t2, H.τpos]⟩
  calc ‖z‖ = ‖horiz z • e₁ d + transv z‖ := by rw [HigherDimLFPP.Lower.horiz_add_transv]
    _ ≤ ‖horiz z • e₁ d‖ + ‖transv z‖ := norm_add_le _ _
    _ = |horiz z| + ‖transv z‖ := by
        rw [norm_smul, HigherDimLFPP.Lower.norm_e₁ H.hd, mul_one, Real.norm_eq_abs]
    _ ≤ 3 := by linarith [H.v, H.Rle, H.τle]

theorem norm_plus (H : ChainHyp κ τ R z) (n : ℕ) : ‖chainPlus (3 / 4 : ℝ) κ τ R z n‖ ≤ 6 + √d := by
  have h1 := norm_chainPlus_sub_le (β := (3 / 4 : ℝ)) H.hd H.κpos H.τpos H.Rpos z n
  have h2 : τ * chainLen κ n ≤ 1 := by
    have := chainLen_le_one H.κpos.le H.κ1 n
    nlinarith [H.τle, H.τpos, chainLen_nonneg H.κpos.le n]
  have h3 : chainMesh (3 / 4 : ℝ) κ R n ≤ 1 :=
    (chainMesh_le H.κpos.le H.κ1 H.Rpos.le (by norm_num) n).trans (H.Rle.trans H.τle)
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc ‖chainPlus (3 / 4 : ℝ) κ τ R z n‖ = ‖(chainPlus (3 / 4 : ℝ) κ τ R z n - z) + z‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖chainPlus (3 / 4 : ℝ) κ τ R z n - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ 6 + √d := by nlinarith [H.norm_z]

theorem horiz_plus (H : ChainHyp κ τ R z) (n : ℕ) :
    τ / 4 ≤ horiz (chainPlus (3 / 4 : ℝ) κ τ R z n) ∧ τ / 8 ≤ 1 - horiz (chainPlus (3 / 4 : ℝ) κ τ R z n) :=
  horiz_chainPlus_bounds H.hd H.κpos H.κle H.τpos H.t1 H.t2 n

theorem norm_plus_ge (H : ChainHyp κ τ R z) (n : ℕ) : τ / 4 ≤ ‖chainPlus (3 / 4 : ℝ) κ τ R z n‖ :=
  (H.horiz_plus n).1.trans ((le_abs_self _).trans (HigherDimLFPP.Lower.abs_horiz_le _ H.hd))

theorem norm_plus_sub_e₁_ge (H : ChainHyp κ τ R z) (n : ℕ) :
    τ / 8 ≤ ‖chainPlus (3 / 4 : ℝ) κ τ R z n - e₁ d‖ := by
  have h := HigherDimLFPP.Lower.abs_horiz_le (chainPlus (3 / 4 : ℝ) κ τ R z n - e₁ d) H.hd
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ H.hd] at h
  have := (H.horiz_plus n).2
  rw [abs_sub_comm] at h
  exact this.trans ((le_abs_self _).trans h)

theorem plus_ne_zero (H : ChainHyp κ τ R z) (n : ℕ) : chainPlus (3 / 4 : ℝ) κ τ R z n ≠ 0 := by
  intro h
  have := H.norm_plus_ge n
  rw [h, norm_zero] at this
  linarith [H.τpos]

theorem plus_ne_e₁ (H : ChainHyp κ τ R z) (n : ℕ) : chainPlus (3 / 4 : ℝ) κ τ R z n ≠ e₁ d := by
  intro h
  have := H.norm_plus_sub_e₁_ge n
  rw [h, sub_self, norm_zero] at this
  linarith [H.τpos]

theorem plus_succ_ne (H : ChainHyp κ τ R z) (n : ℕ) :
    chainPlus (3 / 4 : ℝ) κ τ R z (n + 1) ≠ chainPlus (3 / 4 : ℝ) κ τ R z n := by
  intro h
  have := (horiz_chainPlus_sub_succ_mem (β := (3 / 4 : ℝ)) (R := R) H.hd H.κpos H.τpos z n).1
  rw [h, sub_self] at this
  have := mul_pos H.τpos (chainLen_pos H.κpos n)
  linarith

theorem norm_plus_le_bigR (H : ChainHyp κ τ R z) (n : ℕ) : ‖chainPlus (3 / 4 : ℝ) κ τ R z n‖ ≤ bigR d := by
  unfold bigR; linarith [H.norm_plus n]

theorem norm_e₁_le_bigR (H : ChainHyp κ τ R z) : ‖e₁ d‖ ≤ bigR d := by
  rw [HigherDimLFPP.Lower.norm_e₁ H.hd]; unfold bigR; linarith [Real.sqrt_nonneg (d : ℝ)]

theorem plus_level (H : ChainHyp κ τ R z) (n : ℕ) :
    UPred (bigR d) (edgeLen d κ τ n) (chainPlus (3 / 4 : ℝ) κ τ R z (n + 1)) (chainPlus (3 / 4 : ℝ) κ τ R z n) ∧
    VPred (bigR d) (τ / 8) (altLen d κ R n) 0 (chainPlus (3 / 4 : ℝ) κ τ R z (n + 1))
      (chainPlus (3 / 4 : ℝ) κ τ R z n) ∧
    VPred (bigR d) (τ / 8) (altLen d κ R n) (chainPlus (3 / 4 : ℝ) κ τ R z (n + 1))
      (chainPlus (3 / 4 : ℝ) κ τ R z n) (e₁ d) := by
  have h0 : ‖(0 : Rd d)‖ ≤ bigR d := by rw [norm_zero]; unfold bigR; positivity
  refine ⟨⟨H.plus_succ_ne n, H.norm_plus_le_bigR _, H.norm_plus_le_bigR _, ?_⟩,
    ⟨(H.plus_ne_zero _).symm, H.plus_succ_ne n, (H.plus_ne_zero _).symm, h0, H.norm_plus_le_bigR _,
      H.norm_plus_le_bigR _, ?_, ?_⟩,
    ⟨H.plus_succ_ne n, H.plus_ne_e₁ _, H.plus_ne_e₁ _, H.norm_plus_le_bigR _, H.norm_plus_le_bigR _,
      H.norm_e₁_le_bigR, H.norm_plus_sub_e₁_ge _, ?_⟩⟩
  · rw [norm_sub_rev]
    exact norm_chainPlus_succ_le' H.hd H.κpos H.κ1 H.τpos H.Rpos H.Rle (by norm_num) (by norm_num) z n
  · rw [zero_sub, norm_neg]; linarith [H.norm_plus_ge n, H.τpos]
  · exact infDist_chainPlus_succ_le H.hd H.κpos H.κ1 H.τpos H.Rpos (by norm_num) (by norm_num) H.t1 H.v n
  · rw [segment_symm]
    exact infDist_chainPlus_e₁_le H.hd H.κpos H.κle H.τpos H.Rpos (by norm_num) (by norm_num) H.t1 H.t2 H.v n

theorem plus_node (H : ChainHyp κ τ R z) :
    UPred (bigR d) (2 * bigR d) 0 (chainPlus (3 / 4 : ℝ) κ τ R z 0) ∧
    VPred (bigR d) 1 ((2 + √d) * R) 0 (chainPlus (3 / 4 : ℝ) κ τ R z 0) (e₁ d) := by
  have h0 : ‖(0 : Rd d)‖ ≤ bigR d := by rw [norm_zero]; unfold bigR; positivity
  refine ⟨⟨(H.plus_ne_zero _).symm, h0, H.norm_plus_le_bigR _, ?_⟩,
    ⟨(H.plus_ne_zero _).symm, H.plus_ne_e₁ _, ?_, h0, H.norm_plus_le_bigR _, H.norm_e₁_le_bigR, ?_, ?_⟩⟩
  · rw [zero_sub, norm_neg]; linarith [H.norm_plus_le_bigR 0, h0, norm_nonneg (0 : Rd d)]
  · intro h; have := congrArg norm h; rw [norm_zero, HigherDimLFPP.Lower.norm_e₁ H.hd] at this; norm_num at this
  · rw [zero_sub, norm_neg, HigherDimLFPP.Lower.norm_e₁ H.hd]
  · exact infDist_chainPlus_segment_le H.hd H.κpos H.κle H.τpos H.Rpos (by norm_num) H.t1 H.t2 H.v 0

theorem infDist_e₁_sub (x a b : Rd d) :
    infDist (e₁ d - x) (segment ℝ (e₁ d - a) (e₁ d - b)) = infDist x (segment ℝ a b) := by
  have hseg : segment ℝ (e₁ d - a) (e₁ d - b) = (fun y => e₁ d - y) '' segment ℝ a b := by
    let f : Rd d →ᵃ[ℝ] Rd d := AffineMap.const ℝ (Rd d) (e₁ d) - AffineMap.id ℝ (Rd d)
    have hf : ∀ y, f y = e₁ d - y := fun y => rfl
    have := image_segment ℝ f a b
    rw [hf, hf] at this
    rw [← this]
    rfl
  rw [hseg]
  exact infDist_image (IsometryEquiv.subLeft (e₁ d)).isometry

theorem minus_level (H : ChainHyp κ τ R z) (n : ℕ) :
    UPred (bigR d) (edgeLen d κ τ n) (chainMinus (3 / 4 : ℝ) κ τ R z n) (chainMinus (3 / 4 : ℝ) κ τ R z (n + 1)) ∧
    VPred (bigR d) (τ / 8) (altLen d κ R n) (chainMinus (3 / 4 : ℝ) κ τ R z n)
      (chainMinus (3 / 4 : ℝ) κ τ R z (n + 1)) (e₁ d) := by
  have H' := H.refl
  set c := chainPlus (3 / 4 : ℝ) κ τ R (e₁ d - z) with hc
  have hm : ∀ k, chainMinus (3 / 4 : ℝ) κ τ R z k = e₁ d - c k := fun k => rfl
  have hnorm : ∀ k, ‖e₁ d - c k‖ ≤ bigR d := fun k => by
    calc ‖e₁ d - c k‖ ≤ ‖e₁ d‖ + ‖c k‖ := norm_sub_le _ _
      _ ≤ bigR d := by rw [HigherDimLFPP.Lower.norm_e₁ H.hd]; unfold bigR; linarith [H'.norm_plus k]
  have hne : e₁ d - c n ≠ e₁ d - c (n + 1) := fun h => H'.plus_succ_ne n (sub_right_injective h).symm
  have hne1 : ∀ k, e₁ d - c k ≠ e₁ d := fun k h => H'.plus_ne_zero k (by
    have := congrArg (fun y => e₁ d - y) h; simpa using this)
  simp only [hm]
  refine ⟨⟨hne, hnorm n, hnorm (n + 1), ?_⟩,
    ⟨hne, hne1 _, hne1 _, hnorm n, hnorm (n + 1), H.norm_e₁_le_bigR, ?_, ?_⟩⟩
  · rw [show e₁ d - c n - (e₁ d - c (n + 1)) = c (n + 1) - c n by abel, norm_sub_rev]
    exact norm_chainPlus_succ_le' H.hd H.κpos H.κ1 H.τpos H.Rpos H.Rle (by norm_num) (by norm_num) _ n
  · rw [show e₁ d - c n - e₁ d = -c n by abel, norm_neg]; linarith [H'.norm_plus_ge n, H.τpos]
  · have e : segment ℝ (e₁ d - c n) (e₁ d) = segment ℝ (e₁ d - c n) (e₁ d - 0) := by rw [sub_zero]
    rw [e, infDist_e₁_sub, segment_symm]
    exact infDist_chainPlus_succ_le H.hd H.κpos H.κ1 H.τpos H.Rpos (by norm_num) (by norm_num) H'.t1 H'.v n

theorem minus_node (H : ChainHyp κ τ R z) :
    UPred (bigR d) (2 * bigR d) (chainMinus (3 / 4 : ℝ) κ τ R z 0) (e₁ d) := by
  obtain ⟨⟨-, h1, -, -⟩, ⟨-, -, h3, -, -, -, -, -⟩⟩ := H.minus_level 0
  refine ⟨h3, h1, H.norm_e₁_le_bigR, ?_⟩
  calc _ ≤ ‖chainMinus (3 / 4 : ℝ) κ τ R z 0‖ + ‖e₁ d‖ := norm_sub_le _ _
    _ ≤ 2 * bigR d := by linarith [H.norm_e₁_le_bigR]

end ChainHyp

end L61


/-! ## Step 5: the series bounds -/

namespace L61

open Chain

/-- `|F|^{1/q} ≤ N (2^{2d/q₀})^n` when `|F| ≤ N 2^{2dn}`, `N ≥ 1`, `0 < q₀ ≤ q` (the counting factor of Step 2). -/
theorem card_rpow_le {k : ℕ} {N q₀ q : ℝ} (hN : 1 ≤ N) (hq₀1 : 1 ≤ q₀) (hq : q₀ ≤ q) (n : ℕ)
    (hk : (k : ℝ) ≤ N * 2 ^ (2 * d * n)) :
    (k : ℝ≥0∞) ^ (1 / q) ≤ ENNReal.ofReal (N * ((2 : ℝ) ^ (2 * d / q₀)) ^ n) := by
  have hq₀ : 0 < q₀ := by linarith
  have hq0 : 0 < q := hq₀.trans_le hq
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (0 : ℝ) ≤ 2 ^ (2 * d * n) := by positivity
  calc (k : ℝ) ^ (1 / q) ≤ (N * 2 ^ (2 * d * n)) ^ (1 / q) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by positivity)
    _ = N ^ (1 / q) * ((2 : ℝ) ^ (2 * d * n)) ^ (1 / q) := Real.mul_rpow (by linarith) h2
    _ ≤ N * ((2 : ℝ) ^ (2 * d / q₀)) ^ n := by
        gcongr
        · calc N ^ (1 / q) ≤ N ^ (1 : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le hN ?_
                rw [div_le_one hq0]; linarith
            _ = N := Real.rpow_one N
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          have : (0 : ℝ) ≤ 2 * d * n := by positivity
          rw [mul_one_div, show 2 * (d : ℝ) / q₀ * n = 2 * d * n / q₀ by ring]
          exact div_le_div_of_nonneg_left this hq₀ hq

/-- `(edge length)^{3/4} ≤ (3/2 + √d) (2^{-9/16})^n` (G p. 17: `(τ ℓ_n^β)^α`, `αβ = 9/16`). -/
theorem edgeLen_rpow_le {κ τ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (n : ℕ) :
    edgeLen d κ τ n ^ (3 / 4 : ℝ) ≤ (3 / 2 + √d) * (((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n := by
  unfold edgeLen
  have hA : 1 ≤ 3 / 2 + √(d : ℝ) := by linarith [Real.sqrt_nonneg (d : ℝ)]
  have hl := chainLen_nonneg hκ.le n
  rw [Real.mul_rpow (by linarith) (by positivity), Real.mul_rpow hτ.le (by positivity),
    ← Real.rpow_mul hl]
  have h1 : (3 / 2 + √(d : ℝ)) ^ (3 / 4 : ℝ) ≤ 3 / 2 + √d := by
    calc (3 / 2 + √(d : ℝ)) ^ (3 / 4 : ℝ) ≤ (3 / 2 + √(d : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = _ := Real.rpow_one _
  have h2 : τ ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hτ.le hτ1 (by norm_num)
  have h3 : chainLen κ n ^ ((3 / 4 : ℝ) * (3 / 4)) ≤ (((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n := by
    rw [chainLen_rpow hκ.le, show (3 / 4 : ℝ) * (3 / 4) = 9 / 16 by norm_num]
    have : κ ^ (9 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hκ.le hκ1 (by norm_num)
    have : (0 : ℝ) ≤ (((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n := by positivity
    nlinarith
  have h0 : (0 : ℝ) ≤ τ ^ (3 / 4 : ℝ) := by positivity
  have h0' : (0 : ℝ) ≤ chainLen κ n ^ ((3 / 4 : ℝ) * (3 / 4)) := by positivity
  calc (3 / 2 + √(d : ℝ)) ^ (3 / 4 : ℝ) * (τ ^ (3 / 4 : ℝ) * chainLen κ n ^ ((3 / 4 : ℝ) * (3 / 4)))
      ≤ (3 / 2 + √d) * (1 * (((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n) := by gcongr
    _ = _ := by ring

theorem tau_log_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) : τ * Real.log (Real.exp 1 + 8 / τ) ≤ 10 := by
  have h1 : Real.log (Real.exp 1 + 8 / τ) ≤ Real.exp 1 + 8 / τ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have : τ * (Real.exp 1 + 8 / τ - 1) = τ * (Real.exp 1 - 1) + 8 := by field_simp; ring
  have h3 : τ * (Real.exp 1 - 1) ≤ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  calc τ * Real.log (Real.exp 1 + 8 / τ) ≤ τ * (Real.exp 1 + 8 / τ - 1) :=
        mul_le_mul_of_nonneg_left h1 hτ.le
    _ ≤ 10 := by linarith

/-- The level-`n` standard deviation of the triangle defects: `σ_n ≤ K √R (2^{-3/8})^n` (G p. 17–18). -/
theorem sigma_level_le {κ τ R R₀ C5 : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 < R)
    (hRτ : R ≤ τ) (hR₀ : 0 ≤ R₀) (hC5 : 0 ≤ C5) (n : ℕ) :
    C5 * Real.sqrt (2 * R₀ * altLen d κ R n) +
        C5 * altLen d κ R n * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤
      C5 * (Real.sqrt (2 * R₀ * altConst d) + altConst d * Real.sqrt 10) * Real.sqrt R *
        (((1 : ℝ) / 2) ^ (3 / 8 : ℝ)) ^ n := by
  have hl := chainLen_nonneg hκ.le n
  set m : ℝ := chainLen κ n ^ (3 / 8 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := Real.rpow_le_one hl (chainLen_le_one hκ.le hκ1 n) (by norm_num)
  have hmsq : chainLen κ n ^ (3 / 4 : ℝ) = m * m := by
    rw [hm, ← Real.rpow_add' hl (by norm_num)]; norm_num
  have hmn : m ≤ (((1 : ℝ) / 2) ^ (3 / 8 : ℝ)) ^ n := by
    rw [hm, chainLen_rpow hκ.le]
    have : κ ^ (3 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hκ.le hκ1 (by norm_num)
    have : (0 : ℝ) ≤ (((1 : ℝ) / 2) ^ (3 / 8 : ℝ)) ^ n := by positivity
    nlinarith
  have hA : 0 ≤ altConst d := by unfold altConst; positivity
  have hL0 : 0 ≤ Real.log (Real.exp 1 + 1 / (τ / 8)) :=
    Real.log_nonneg (by have := Real.add_one_le_exp (1 : ℝ); have : 0 < 1 / (τ / 8) := by positivity
                        linarith)
  have e8 : 1 / (τ / 8) = 8 / τ := by field_simp
  -- √(2 R₀ altLen) = √(2 R₀ altConst) √R m
  have h1 : Real.sqrt (2 * R₀ * altLen d κ R n) = Real.sqrt (2 * R₀ * altConst d) * Real.sqrt R * m := by
    unfold altLen
    rw [hmsq, show 2 * R₀ * (altConst d * (R * (m * m))) = (2 * R₀ * altConst d) * R * (m * m) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul_self hm0]
  -- R √L ≤ √10 √R
  have h2 : R * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤ Real.sqrt 10 * Real.sqrt R := by
    rw [e8] at hL0 ⊢
    have hRL : R * Real.log (Real.exp 1 + 8 / τ) ≤ 10 :=
      (mul_le_mul_of_nonneg_right hRτ hL0).trans (tau_log_le hτ hτ1)
    rw [← Real.sqrt_mul (by norm_num)]
    calc R * Real.sqrt (Real.log (Real.exp 1 + 8 / τ))
        = Real.sqrt (R * R * Real.log (Real.exp 1 + 8 / τ)) := by
          rw [Real.sqrt_mul (mul_self_nonneg R), Real.sqrt_mul_self hR.le]
      _ ≤ Real.sqrt (10 * R) := Real.sqrt_le_sqrt (by nlinarith)
  have h3 : altLen d κ R n * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) ≤
      altConst d * Real.sqrt 10 * Real.sqrt R * m := by
    unfold altLen
    rw [hmsq]
    have hsq : 0 ≤ Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8))) := Real.sqrt_nonneg _
    calc altConst d * (R * (m * m)) * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))
        = altConst d * (m * m) * (R * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))) := by ring
      _ ≤ altConst d * (m * 1) * (Real.sqrt 10 * Real.sqrt R) := by gcongr
      _ = altConst d * Real.sqrt 10 * Real.sqrt R * m := by ring
  rw [h1]
  have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  calc C5 * (Real.sqrt (2 * R₀ * altConst d) * Real.sqrt R * m) +
        C5 * altLen d κ R n * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))
      = C5 * (Real.sqrt (2 * R₀ * altConst d) * Real.sqrt R * m) +
        C5 * (altLen d κ R n * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))) := by ring
    _ ≤ C5 * (Real.sqrt (2 * R₀ * altConst d) * Real.sqrt R * m) +
        C5 * (altConst d * Real.sqrt 10 * Real.sqrt R * m) := by gcongr
    _ = C5 * (Real.sqrt (2 * R₀ * altConst d) + altConst d * Real.sqrt 10) * Real.sqrt R * m := by ring
    _ ≤ _ := by gcongr

/-- Geometric series in `ℝ≥0∞`: `X n ≤ A ρ^n 𝔅` for all `n` gives `Σ X n ≤ A/(1 − ρ) 𝔅`. -/
theorem tsum_le_geom {X : ℕ → ℝ≥0∞} {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {𝔅 : ℝ≥0∞}
    (h : ∀ n, X n ≤ ENNReal.ofReal (A * ρ ^ n) * 𝔅) :
    ∑' n, X n ≤ ENNReal.ofReal (A / (1 - ρ)) * 𝔅 := by
  have hs : Summable fun n : ℕ => A * ρ ^ n := (summable_geometric_of_lt_one hρ0 hρ1).mul_left A
  calc ∑' n, X n ≤ ∑' n, ENNReal.ofReal (A * ρ ^ n) * 𝔅 := ENNReal.tsum_le_tsum h
    _ = ENNReal.ofReal (∑' n, A * ρ ^ n) * 𝔅 := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    _ = ENNReal.ofReal (A / (1 - ρ)) * 𝔅 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

theorem rhoU_lt_one {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀d : 32 * d / 9 < q₀) :
    (2 : ℝ) ^ (2 * d / q₀) * ((1 : ℝ) / 2) ^ (9 / 16 : ℝ) < 1 := by
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, mul_one_div,
    div_lt_one (by positivity)]
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  rw [div_lt_iff₀ hq₀]
  linarith

theorem rhoV_eq : (2 : ℝ) ^ (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ (3 / 8 : ℝ) = ((1 : ℝ) / 2) ^ (1 / 8 : ℝ) := by
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow, Real.one_rpow]
  rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.rpow_add (by norm_num)]
  norm_num

theorem rhoV_lt_one : ((1 : ℝ) / 2) ^ (1 / 8 : ℝ) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

end L61


/-! ## Step 6: the level sums -/

namespace L61

open Chain

/-- **The metric-error series** (G p. 17, Step 2): `Σ_n max_{level n} |E|` has `Lq` norm `≤ C B_q`, uniformly in
`q ≥ q₀ > 32d/9` (the factor `2^{2dn/q} (τ ℓ_n^β)^α` is summable because `2d/q₀ < αβ = 9/16`). -/
theorem Useries_le {D : DistRd d → ContMetric d} (hD : Measurable D) {ξ R₀ q₀ q N₂ κ τ : ℝ}
    (hq₀ : 2 ≤ q₀) (hq₀d : 32 * d / 9 < q₀) (hq : q₀ ≤ q) (hN₂ : 1 ≤ N₂) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) {𝔅 : ℝ≥0∞}
    (hE : ∀ x y : Rd d, ‖x‖ ≤ R₀ → ‖y‖ ≤ R₀ → x ≠ y →
      eLpNorm (err D ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (‖x - y‖ ^ (3 / 4 : ℝ)) * 𝔅)
    (F : ℕ → Finset (Rd d × Rd d)) (x y : Rd d × Rd d → Rd d)
    (hF : ∀ n, ∀ p ∈ F n, UPred R₀ (edgeLen d κ τ n) (x p) (y p))
    (hc : ∀ n, ((F n).card : ℝ) ≤ N₂ * 2 ^ (2 * d * n)) :
    eLpNorm (fun g => ∑' n, (F n).sup fun p => ‖err D ξ (x p) (y p) g‖ₑ) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (N₂ * (3 / 2 + √d) /
        (1 - (2 : ℝ) ^ (2 * d / q₀) * ((1 : ℝ) / 2) ^ (9 / 16 : ℝ))) * 𝔅 := by
  have hq1 : 1 ≤ q := by linarith
  refine (eLpNorm_tsum_le (fun n => (measurable_finset_sup _ fun p _ =>
    (measurable_err hD ξ _ _).enorm).aemeasurable) hq1).trans ?_
  refine tsum_le_geom (by positivity) (by positivity) (rhoU_lt_one (by linarith) hq₀d) fun n => ?_
  calc eLpNorm (fun g => (F n).sup fun p => ‖err D ξ (x p) (y p) g‖ₑ) (ENNReal.ofReal q) (normLGFLaw d)
      ≤ ((F n).card : ℝ≥0∞) ^ (1 / q) * (ENNReal.ofReal (edgeLen d κ τ n ^ (3 / 4 : ℝ)) * 𝔅) :=
        error_level (fun x y => (measurable_err hD ξ x y).aemeasurable) (by norm_num) (by linarith) hE
          (F n) x y (hF n)
    _ ≤ ENNReal.ofReal (N₂ * ((2 : ℝ) ^ (2 * d / q₀)) ^ n) *
          (ENNReal.ofReal ((3 / 2 + √d) * (((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n) * 𝔅) := by
        gcongr
        · exact card_rpow_le hN₂ (by linarith) hq n (hc n)
        · exact edgeLen_rpow_le hκ hκ1 hτ hτ1 n
    _ = ENNReal.ofReal (N₂ * (3 / 2 + √d) *
          ((2 : ℝ) ^ (2 * d / q₀) * ((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) ^ n) * 𝔅 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow]
        congr 2
        ring

/-- The constant of the defect series. -/
def KV1 (d : ℕ) (R₀ C5 : ℝ) : ℝ := C5 * (Real.sqrt (2 * R₀ * altConst d) + altConst d * Real.sqrt 10)

theorem sqrt_add_le {q : ℝ} (hq : 2 ≤ q) : Real.sqrt (q + 8 * d + 1) ≤ Real.sqrt q * Real.sqrt (4 * d + 2) := by
  rw [← Real.sqrt_mul (by linarith)]
  refine Real.sqrt_le_sqrt ?_
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- **The triangle-defect series** (G p. 17–18, Step 3): `Σ_n max_{level n} |defect|` has `Lq` norm `≤ C √q √R`
(Gaussianity at the order `q + 8d`, where `2^{2dn/(q+8d)} 2^{-3n/8} ≤ 2^{-n/8}`). -/
theorem Vseries_le (hd : 2 ≤ d) (hS : SegPairingSpecStmt) {R₀ C5 κ τ R N₂ q : ℝ} (hR₀ : 0 ≤ R₀) (hC5 : 0 ≤ C5)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 < R) (hRτ : R ≤ τ) (hN₂ : 1 ≤ N₂)
    (hq : 2 ≤ q)
    (hT : ∀ a b c : Rd d, ‖a‖ ≤ R₀ → ‖b‖ ≤ R₀ → ‖c‖ ≤ R₀ → a ≠ c →
      eLpNorm (fun g => defect g a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C5 * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C5 * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    (F : ℕ → Finset (Rd d × Rd d)) (a b c : Rd d × Rd d → Rd d)
    (hF : ∀ n, ∀ p ∈ F n, VPred R₀ (τ / 8) (altLen d κ R n) (a p) (b p) (c p))
    (hc : ∀ n, ((F n).card : ℝ) ≤ N₂ * 2 ^ (2 * d * n)) :
    eLpNorm (fun g => ∑' n, (F n).sup fun p => ‖defect g (a p) (b p) (c p)‖ₑ) (ENNReal.ofReal q)
        (normLGFLaw d) ≤
      ENNReal.ofReal (N₂ * (2 * KV1 d R₀ C5 * Real.sqrt (4 * d + 2)) / (1 - ((1 : ℝ) / 2) ^ (1 / 8 : ℝ))) *
        ENNReal.ofReal (Real.sqrt q * Real.sqrt R) := by
  obtain ⟨hP, -, -⟩ := normLGFLaw_spec d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq1 : 1 ≤ q := by linarith
  set q' : ℝ := q + 8 * d with hq'
  have hq'1 : 1 ≤ 8 * (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq'q : 8 * (d : ℝ) ≤ q' := by linarith
  have hKV : 0 ≤ KV1 d R₀ C5 := by unfold KV1 altConst; positivity
  refine (eLpNorm_tsum_le (fun n => (measurable_finset_sup _ fun p _ =>
    (measurable_defect _ _ _).enorm).aemeasurable) hq1).trans ?_
  refine tsum_le_geom (by positivity) (by positivity) rhoV_lt_one fun n => ?_
  have hmeas : AEStronglyMeasurable (fun g => (F n).sup fun p => ‖defect g (a p) (b p) (c p)‖ₑ)
      (normLGFLaw d) :=
    (measurable_finset_sup _ fun p _ => (measurable_defect _ _ _).enorm).aestronglyMeasurable
  calc eLpNorm (fun g => (F n).sup fun p => ‖defect g (a p) (b p) (c p)‖ₑ) (ENNReal.ofReal q) (normLGFLaw d)
      ≤ eLpNorm (fun g => (F n).sup fun p => ‖defect g (a p) (b p) (c p)‖ₑ) (ENNReal.ofReal q')
          (normLGFLaw d) :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith)) hmeas
    _ ≤ ((F n).card : ℝ≥0∞) ^ (1 / q') * ENNReal.ofReal (2 * (C5 * Real.sqrt (2 * R₀ * altLen d κ R n) +
          C5 * altLen d κ R n * Real.sqrt (Real.log (Real.exp 1 + 1 / (τ / 8)))) * Real.sqrt (q' + 1)) :=
        defect_level hd hS hC5 hT (F n) a b c (by positivity)
          (by unfold altLen altConst; have := chainLen_nonneg hκ.le n; positivity) (hF n) (by linarith)
    _ ≤ ENNReal.ofReal (N₂ * ((2 : ℝ) ^ ((2 : ℝ) * d / (8 * d))) ^ n) *
          ENNReal.ofReal (2 * (KV1 d R₀ C5 * Real.sqrt R * (((1 : ℝ) / 2) ^ (3 / 8 : ℝ)) ^ n) *
            (Real.sqrt q * Real.sqrt (4 * d + 2))) := by
        gcongr
        · exact card_rpow_le hN₂ hq'1 hq'q n (hc n)
        · exact sigma_level_le hκ hκ1 hτ hτ1 hR hRτ hR₀ hC5 n
        · have := sqrt_add_le (d := d) hq
          rw [hq']; exact this
    _ = ENNReal.ofReal (N₂ * (2 * KV1 d R₀ C5 * Real.sqrt (4 * d + 2)) * (((1 : ℝ) / 2) ^ (1 / 8 : ℝ)) ^ n) *
          ENNReal.ofReal (Real.sqrt q * Real.sqrt R) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e4 : 2 * (d : ℝ) / (8 * d) = 1 / 4 := by field_simp; ring
        rw [e4, ← rhoV_eq, mul_pow]
        ring

end L61


namespace L61

theorem eLpNorm_add_le'' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => f ω + g ω) (ENNReal.ofReal q) P ≤
      eLpNorm f (ENNReal.ofReal q) P + eLpNorm g (ENNReal.ofReal q) P :=
  eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by simpa using hq)

theorem two_add_sqrt_log_le : Real.sqrt (Real.log (Real.exp 1 + 1 / 1)) ≤ Real.sqrt 2 := by
  refine Real.sqrt_le_sqrt ?_
  rw [div_one]
  have h : Real.exp 1 + 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  calc Real.log (Real.exp 1 + 1) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) h
    _ = 2 := Real.log_exp 2

end L61

namespace L61

/-- **The pointwise combination** (G p. 18, end of the proof): the plus chain from `0`, the minus chain to `e₁`, the
triangle field `T` along the plus chain, and the single error at `(0, e₁)` give (6.2) in `ℝ≥0∞` form. -/
theorem combine (hd0 : 0 < d) {ρ : Rd d × Rd d → ℝ} (hρ : IsMetricFn ρ) (hρc : Continuous ρ)
    {L : Rd d → Rd d → ℝ} (hL : Continuous fun p : Rd d × Rd d => L p.1 p.2) {ξ ε K τ R : ℝ} (hξ : 0 ≤ ξ)
    (hK2 : 2 * K ≤ ε * R ^ 2 / τ) {z : Rd d} {c m : ℕ → Rd d}
    (hcP : Tendsto c atTop (𝓝 z)) (hcM : Tendsto m atTop (𝓝 z))
    (hKP : ∀ N, ‖0 - c N‖ - K ≤ ‖0 - c 0‖ - ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖)
    (hKM : ∀ N, ‖e₁ d - m N‖ - K ≤ ‖e₁ d - m 0‖ - ∑ n ∈ Finset.range N, ‖m n - m (n + 1)‖)
    {aP aM a0 t0 : ℝ≥0∞} {aPn aMn bPn bMn wn : ℕ → ℝ≥0∞}
    (iaP : ENNReal.ofReal |ρ (0, c 0) - ‖0 - c 0‖ - ξ * L 0 (c 0)| ≤ aP)
    (iaPn : ∀ n, ENNReal.ofReal |ρ (c (n + 1), c n) - ‖c (n + 1) - c n‖ - ξ * L (c (n + 1)) (c n)| ≤ aPn n)
    (ibPn : ∀ n, ENNReal.ofReal |L 0 (c (n + 1)) + L (c (n + 1)) (c n) - L 0 (c n)| ≤ bPn n)
    (iaM : ENNReal.ofReal |ρ (m 0, e₁ d) - ‖m 0 - e₁ d‖ - ξ * L (m 0) (e₁ d)| ≤ aM)
    (iaMn : ∀ n, ENNReal.ofReal |ρ (m n, m (n + 1)) - ‖m n - m (n + 1)‖ - ξ * L (m n) (m (n + 1))| ≤ aMn n)
    (ibMn : ∀ n, ENNReal.ofReal |L (m n) (m (n + 1)) + L (m (n + 1)) (e₁ d) - L (m n) (e₁ d)| ≤ bMn n)
    (it0 : ENNReal.ofReal |L 0 (c 0) + L (c 0) (e₁ d) - L 0 (e₁ d)| ≤ t0)
    (iwn : ∀ n, ENNReal.ofReal |L (c (n + 1)) (c n) + L (c n) (e₁ d) - L (c (n + 1)) (e₁ d)| ≤ wn n)
    (h0 : ENNReal.ofReal |ρ (0, e₁ d) - ‖0 - e₁ d‖ - ξ * L 0 (e₁ d)| ≤ a0) :
    ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ - (ρ (0, z) + ρ (z, e₁ d) - ρ (0, e₁ d))) ≤
      aP + ∑' n, aPn n + (aM + ∑' n, aMn n) + a0 +
        ENNReal.ofReal ξ * (∑' n, bPn n + ∑' n, bMn n + (t0 + ∑' n, bPn n + ∑' n, wn n)) := by
  have h1 := chain_lower (A := 0) (z := z) (c := c) (K := K) hρ hρc hL hξ hcP hKP iaP iaPn ibPn
  have h2 := chain_lower_right (B := e₁ d) (z := z) (c := m) (K := K) hρ hρc hL hξ hcM hKM iaM iaMn ibMn
  have h3 := chain_T_bound (A := 0) (B := e₁ d) (z := z) (c := c) hL hcP it0 ibPn iwn
  have hn1 : ‖(0 : Rd d) - e₁ d‖ = 1 := by rw [zero_sub, norm_neg, HigherDimLFPP.Lower.norm_e₁ hd0]
  have hreal : ‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ - (ρ (0, z) + ρ (z, e₁ d) - ρ (0, e₁ d)) ≤
      (‖0 - z‖ + ξ * L 0 z - K - ρ (0, z)) + (‖z - e₁ d‖ + ξ * L z (e₁ d) - K - ρ (z, e₁ d)) +
        ξ * |L 0 z + L z (e₁ d) - L 0 (e₁ d)| +
        |ρ (0, e₁ d) - ‖0 - e₁ d‖ - ξ * L 0 (e₁ d)| := by
    rw [hn1, zero_sub, norm_neg]
    have a1 := le_abs_self (ρ (0, e₁ d) - 1 - ξ * L 0 (e₁ d))
    have a2 := mul_le_mul_of_nonneg_left (neg_le_abs (L 0 z + L z (e₁ d) - L 0 (e₁ d))) hξ
    rw [mul_neg, mul_sub, mul_add] at a2
    linarith
  calc _ ≤ ENNReal.ofReal ((‖0 - z‖ + ξ * L 0 z - K - ρ (0, z)) +
        (‖z - e₁ d‖ + ξ * L z (e₁ d) - K - ρ (z, e₁ d)) + ξ * |L 0 z + L z (e₁ d) - L 0 (e₁ d)| +
        |ρ (0, e₁ d) - ‖0 - e₁ d‖ - ξ * L 0 (e₁ d)|) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (‖0 - z‖ + ξ * L 0 z - K - ρ (0, z)) +
        ENNReal.ofReal (‖z - e₁ d‖ + ξ * L z (e₁ d) - K - ρ (z, e₁ d)) +
        ENNReal.ofReal ξ * ENNReal.ofReal |L 0 z + L z (e₁ d) - L 0 (e₁ d)| +
        ENNReal.ofReal |ρ (0, e₁ d) - ‖0 - e₁ d‖ - ξ * L 0 (e₁ d)| := by
      rw [← ENNReal.ofReal_mul hξ]
      exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
    _ ≤ (aP + ∑' n, aPn n + ENNReal.ofReal ξ * ∑' n, bPn n) +
        (aM + ∑' n, aMn n + ENNReal.ofReal ξ * ∑' n, bMn n) +
        ENNReal.ofReal ξ * (t0 + ∑' n, bPn n + ∑' n, wn n) + a0 :=
      add_le_add (add_le_add (add_le_add h1 h2) (by gcongr)) h0
    _ = _ := by ring

end L61

namespace L61

/-- The `Lq` norm of `U = (a⁺ + Σ a⁺_n) + (a⁻ + Σ a⁻_n) + a₀` by Minkowski. -/
theorem U_combine {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {aP aM a0 : Ω → ℝ≥0∞}
    {aPn aMn : ℕ → Ω → ℝ≥0∞} (maP : Measurable aP) (maM : Measurable aM) (ma0 : Measurable a0)
    (maPn : ∀ n, Measurable (aPn n)) (maMn : ∀ n, Measurable (aMn n)) {q : ℝ} (hq1 : 1 ≤ q) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) {𝔅 : ℝ≥0∞}
    (bP : eLpNorm aP (ENNReal.ofReal q) P ≤ ENNReal.ofReal X * 𝔅)
    (bM : eLpNorm aM (ENNReal.ofReal q) P ≤ ENNReal.ofReal X * 𝔅)
    (b0 : eLpNorm a0 (ENNReal.ofReal q) P ≤ ENNReal.ofReal 1 * 𝔅)
    (bPn : eLpNorm (fun g => ∑' n, aPn n g) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Y * 𝔅)
    (bMn : eLpNorm (fun g => ∑' n, aMn n g) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Y * 𝔅) :
    eLpNorm (fun g => aP g + ∑' n, aPn n g + (aM g + ∑' n, aMn n g) + a0 g) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (2 * X + 1 + 2 * Y) * 𝔅 := by
  have msaPn : Measurable fun g => ∑' n, aPn n g := Measurable.tsum maPn
  have msaMn : Measurable fun g => ∑' n, aMn n g := Measurable.tsum maMn
  have e : ENNReal.ofReal (2 * X + 1 + 2 * Y) = 2 * ENNReal.ofReal X + ENNReal.ofReal 1 +
      2 * ENNReal.ofReal Y := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc eLpNorm (fun g => aP g + ∑' n, aPn n g + (aM g + ∑' n, aMn n g) + a0 g) (ENNReal.ofReal q) P
      ≤ eLpNorm (fun g => aP g + ∑' n, aPn n g + (aM g + ∑' n, aMn n g)) (ENNReal.ofReal q) P +
          eLpNorm a0 (ENNReal.ofReal q) P :=
        eLpNorm_add_le'' ((maP.add msaPn).add (maM.add msaMn)).aemeasurable ma0.aemeasurable hq1
    _ ≤ (eLpNorm (fun g => aP g + ∑' n, aPn n g) (ENNReal.ofReal q) P +
          eLpNorm (fun g => aM g + ∑' n, aMn n g) (ENNReal.ofReal q) P) + eLpNorm a0 (ENNReal.ofReal q) P := by
        gcongr
        exact eLpNorm_add_le'' (maP.add msaPn).aemeasurable (maM.add msaMn).aemeasurable hq1
    _ ≤ ((eLpNorm aP (ENNReal.ofReal q) P + eLpNorm (fun g => ∑' n, aPn n g) (ENNReal.ofReal q) P) +
          (eLpNorm aM (ENNReal.ofReal q) P + eLpNorm (fun g => ∑' n, aMn n g) (ENNReal.ofReal q) P)) +
          eLpNorm a0 (ENNReal.ofReal q) P := by
        gcongr
        · exact eLpNorm_add_le'' maP.aemeasurable msaPn.aemeasurable hq1
        · exact eLpNorm_add_le'' maM.aemeasurable msaMn.aemeasurable hq1
    _ ≤ ((ENNReal.ofReal X * 𝔅 + ENNReal.ofReal Y * 𝔅) + (ENNReal.ofReal X * 𝔅 + ENNReal.ofReal Y * 𝔅)) +
          ENNReal.ofReal 1 * 𝔅 := by gcongr
    _ = ENNReal.ofReal (2 * X + 1 + 2 * Y) * 𝔅 := by rw [e]; ring

/-- The `Lq` norm of `V = (Σ b⁺_n + Σ b⁻_n) + (t₀ + Σ b⁺_n + Σ w_n)` by Minkowski. -/
theorem V_combine {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {t0 : Ω → ℝ≥0∞}
    {bPn bMn wn : ℕ → Ω → ℝ≥0∞} (mt0 : Measurable t0) (mbPn : ∀ n, Measurable (bPn n))
    (mbMn : ∀ n, Measurable (bMn n)) (mwn : ∀ n, Measurable (wn n)) {q : ℝ} (hq1 : 1 ≤ q) {Y T s : ℝ}
    (hY : 0 ≤ Y) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (bP : eLpNorm (fun g => ∑' n, bPn n g) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Y * ENNReal.ofReal s)
    (bM : eLpNorm (fun g => ∑' n, bMn n g) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Y * ENNReal.ofReal s)
    (bW : eLpNorm (fun g => ∑' n, wn n g) (ENNReal.ofReal q) P ≤ ENNReal.ofReal Y * ENNReal.ofReal s)
    (bT : eLpNorm t0 (ENNReal.ofReal q) P ≤ ENNReal.ofReal (T * s)) :
    eLpNorm (fun g => ∑' n, bPn n g + ∑' n, bMn n g + (t0 g + ∑' n, bPn n g + ∑' n, wn n g))
      (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((T + 4 * Y) * s) := by
  have msbPn : Measurable fun g => ∑' n, bPn n g := Measurable.tsum mbPn
  have msbMn : Measurable fun g => ∑' n, bMn n g := Measurable.tsum mbMn
  have mswn : Measurable fun g => ∑' n, wn n g := Measurable.tsum mwn
  have e : ENNReal.ofReal ((T + 4 * Y) * s) = ENNReal.ofReal (T * s) +
      4 * (ENNReal.ofReal Y * ENNReal.ofReal s) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      show 4 * Y * s = 4 * (Y * s) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hY]
  calc eLpNorm (fun g => ∑' n, bPn n g + ∑' n, bMn n g + (t0 g + ∑' n, bPn n g + ∑' n, wn n g))
        (ENNReal.ofReal q) P
      ≤ eLpNorm (fun g => ∑' n, bPn n g + ∑' n, bMn n g) (ENNReal.ofReal q) P +
          eLpNorm (fun g => t0 g + ∑' n, bPn n g + ∑' n, wn n g) (ENNReal.ofReal q) P :=
        eLpNorm_add_le'' (msbPn.add msbMn).aemeasurable ((mt0.add msbPn).add mswn).aemeasurable hq1
    _ ≤ (eLpNorm (fun g => ∑' n, bPn n g) (ENNReal.ofReal q) P +
          eLpNorm (fun g => ∑' n, bMn n g) (ENNReal.ofReal q) P) +
        ((eLpNorm t0 (ENNReal.ofReal q) P + eLpNorm (fun g => ∑' n, bPn n g) (ENNReal.ofReal q) P) +
          eLpNorm (fun g => ∑' n, wn n g) (ENNReal.ofReal q) P) := by
        gcongr
        · exact eLpNorm_add_le'' msbPn.aemeasurable msbMn.aemeasurable hq1
        · exact (eLpNorm_add_le'' (mt0.add msbPn).aemeasurable mswn.aemeasurable hq1).trans
            (by gcongr; exact eLpNorm_add_le'' mt0.aemeasurable msbPn.aemeasurable hq1)
    _ ≤ (ENNReal.ofReal Y * ENNReal.ofReal s + ENNReal.ofReal Y * ENNReal.ofReal s) +
        ((ENNReal.ofReal (T * s) + ENNReal.ofReal Y * ENNReal.ofReal s) +
          ENNReal.ofReal Y * ENNReal.ofReal s) := by gcongr
    _ = ENNReal.ofReal ((T + 4 * Y) * s) := by rw [e]; ring

/-- The coarse metric errors at the chain endpoints: pairs in `B̄_{R₀}` at distance `≤ 2R₀`, `≤ N₁` of them. -/
theorem node_error {D : DistRd d → ContMetric d} (hD : Measurable D) {ξ R₀ N₁ q₀ q : ℝ} (hR₀ : 1 / 2 ≤ R₀)
    (hN₁ : 1 ≤ N₁) (hq₀1 : 1 ≤ q₀) (hq : q₀ ≤ q) {𝔅 : ℝ≥0∞}
    (hE : ∀ x y : Rd d, ‖x‖ ≤ R₀ → ‖y‖ ≤ R₀ → x ≠ y →
      eLpNorm (err D ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (‖x - y‖ ^ (3 / 4 : ℝ)) * 𝔅)
    (G : Finset (Rd d)) (x y : Rd d → Rd d) (hG : (G.card : ℝ) ≤ N₁ * 2 ^ (2 * d * 0))
    (hF : ∀ i ∈ G, UPred R₀ (2 * R₀) (x i) (y i)) :
    eLpNorm (fun g => G.sup fun i => ‖err D ξ (x i) (y i) g‖ₑ) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (N₁ * (2 * R₀)) * 𝔅 := by
  refine (error_level (fun x y => (measurable_err hD ξ x y).aemeasurable) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by linarith) hE G x y hF).trans ?_
  have h1 := card_rpow_le hN₁ hq₀1 hq 0 hG
  rw [pow_zero, mul_one] at h1
  have h2 : (2 * R₀) ^ (3 / 4 : ℝ) ≤ 2 * R₀ := by
    calc (2 * R₀) ^ (3 / 4 : ℝ) ≤ (2 * R₀) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * R₀ := Real.rpow_one _
  calc (G.card : ℝ≥0∞) ^ (1 / q) * (ENNReal.ofReal ((2 * R₀) ^ (3 / 4 : ℝ)) * 𝔅)
      ≤ ENNReal.ofReal N₁ * (ENNReal.ofReal (2 * R₀) * 𝔅) := by gcongr
    _ = ENNReal.ofReal (N₁ * (2 * R₀)) * 𝔅 := by
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ N₁ by linarith), mul_assoc]

/-- The coarse triangle defect `T(z₀⁺) = L_{0 z₀⁺} + L_{z₀⁺ e₁} − L_{0 e₁}` (G p. 18): altitude `≤ (2 + √d) R`, chord
`1`, Gaussianity at the order `q + 8d`. -/
theorem node_defect (hd : 2 ≤ d) (hS : SegPairingSpecStmt) {R₀ C5 N₁ R q : ℝ} (hR₀ : 0 ≤ R₀) (hC5 : 0 ≤ C5)
    (hN₁ : 1 ≤ N₁) (hR : 0 < R) (hR1 : R ≤ 1) (hq2 : 2 ≤ q)
    (hT : ∀ a b c : Rd d, ‖a‖ ≤ R₀ → ‖b‖ ≤ R₀ → ‖c‖ ≤ R₀ → a ≠ c →
      eLpNorm (fun g => defect g a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C5 * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C5 * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))))
    (G : Finset (Rd d)) (hG : (G.card : ℝ) ≤ N₁ * 2 ^ (2 * d * 0))
    (hF : ∀ x ∈ G, VPred R₀ 1 ((2 + √d) * R) 0 x (e₁ d)) :
    eLpNorm (fun g => G.sup fun x => ‖defect g 0 x (e₁ d)‖ₑ) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (N₁ * (2 * (C5 * (√(2 * R₀ * (2 + √d)) + (2 + √d) * √2)) * √(4 * d + 2)) *
        (√q * √R)) := by
  have := (normLGFLaw_spec d hd).1
  have hRs : R ≤ √R := by
    rw [Real.le_sqrt hR.le hR.le, sq]
    exact (mul_le_mul_of_nonneg_left hR1 hR.le).trans_eq (mul_one R)
  set q' : ℝ := q + 8 * d with hq'
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq'1 : 1 ≤ q' := by linarith
  have hqq' : q ≤ q' := by linarith
  set H : ℝ := (2 + √d) * R with hH
  have hH0 : 0 ≤ H := by positivity
  have h1 := card_rpow_le hN₁ hq'1 le_rfl 0 hG
  rw [pow_zero, mul_one] at h1
  have hX : C5 * √(2 * R₀ * H) + C5 * H * √(Real.log (Real.exp 1 + 1 / 1)) ≤
      C5 * (√(2 * R₀ * (2 + √d)) + (2 + √d) * √2) * √R := by
    have e1 : √(2 * R₀ * H) = √(2 * R₀ * (2 + √d)) * √R := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [hH]; ring
    have e2 : H * √(Real.log (Real.exp 1 + 1 / 1)) ≤ (2 + √d) * √2 * √R := by
      have k : R * √(Real.log (Real.exp 1 + 1 / 1)) ≤ √2 * √R :=
        (mul_le_mul hRs two_add_sqrt_log_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
      calc H * √(Real.log (Real.exp 1 + 1 / 1)) = (2 + √d) * (R * √(Real.log (Real.exp 1 + 1 / 1))) := by
            rw [hH]; ring
        _ ≤ (2 + √d) * (√2 * √R) := mul_le_mul_of_nonneg_left k (by positivity)
        _ = (2 + √d) * √2 * √R := by ring
    rw [e1]
    have := mul_le_mul_of_nonneg_left e2 hC5
    nlinarith
  have hmeas : Measurable fun g => G.sup fun x => ‖defect g 0 x (e₁ d)‖ₑ :=
    measurable_finset_sup _ fun x _ => (measurable_defect _ _ _).enorm
  calc eLpNorm (fun g => G.sup fun x => ‖defect g 0 x (e₁ d)‖ₑ) (ENNReal.ofReal q) (normLGFLaw d)
      ≤ eLpNorm (fun g => G.sup fun x => ‖defect g 0 x (e₁ d)‖ₑ) (ENNReal.ofReal q') (normLGFLaw d) :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqq') hmeas.aestronglyMeasurable
    _ ≤ (G.card : ℝ≥0∞) ^ (1 / q') * ENNReal.ofReal (2 * (C5 * √(2 * R₀ * H) +
          C5 * H * √(Real.log (Real.exp 1 + 1 / 1))) * √(q' + 1)) :=
        defect_level hd hS hC5 hT G (fun _ => 0) id (fun _ => e₁ d) one_pos hH0 hF hq'1
    _ ≤ ENNReal.ofReal N₁ * ENNReal.ofReal (2 * (C5 * (√(2 * R₀ * (2 + √d)) + (2 + √d) * √2) * √R) *
          (√q * √(4 * d + 2))) := by
        gcongr
        exact sqrt_add_le (d := d) hq2
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

end L61

/-! ## Lemma 6.1 -/


/-- **The pair-error input of the chain argument**, generic in the two error functionals: `F q ξ η` carries the
`q`-independent constant `C₀`, `G ξ` the `q`-dependent `C_q` (G Lemma 4.4 (4.9), with `α = 3/4` on `B̄_{R₀}`,
`R₀ = 7 + √d`). Instances: `PairExpansionStmt` (the plan's form) and `pairBound_corr` (the `ℓ`-term `q`-free). -/
def PairBound (d : ℕ) (F : ℝ → ℝ → (DistRd d → C(unitInterval, Rd d)) → ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
    ∀ x y : Rd d, ‖x‖ ≤ L61.bigR d → ‖y‖ ≤ L61.bigR d → x ≠ y →
      eLpNorm (L61.err D ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (‖x - y‖ ^ (3 / 4 : ℝ) * (C₀ * F q ξ η + Cq * G ξ))

/-- **G Lemma 6.1, core** (G pp. 16–18), with tracked constants and a generic pair-error input `PairBound d F G`:
`C` (in front of `F` and of the `V`-bound) is independent of `q ≥ q₀`; only `C_q` (in front of `G`) depends on `q`. -/
theorem lemma61_core (hd : 2 ≤ d) (hS : SegPairingSpecStmt) (hT : TriangleStmt d)
    {F : ℝ → ℝ → (DistRd d → C(unitInterval, Rd d)) → ℝ} {G : ℝ → ℝ}
    (hF : ∀ q ξ η, 0 < ξ → 0 ≤ F q ξ η) (hG : ∀ ξ, 0 < ξ → 0 ≤ G ξ) (hPB : PairBound d F G)
    {ε : ℝ} (hε : 0 < ε) {q₀ : ℝ} (hq₀ : 2 ≤ q₀) (hq₀d : 32 * d / 9 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, q₀ ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ (J : Set ℝ) (τ lo R : ℝ), 0 < τ → τ ≤ 1 → J ⊆ Icc lo (lo + τ) →
        (∀ t ∈ J, τ / 4 ≤ t ∧ τ / 4 ≤ 1 - t) → 0 < R → R ≤ τ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * F q ξ η + Cq * G ξ) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * Real.sqrt q * Real.sqrt R) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨hP, hh, -⟩ := normLGFLaw_spec d hd
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set R₀ : ℝ := L61.bigR d with hR₀def
  have hR₀1 : 1 ≤ R₀ := by simp only [hR₀def, L61.bigR]; linarith
  obtain ⟨C₀, hC₀⟩ := hPB
  obtain ⟨C5', hC5'⟩ := hT R₀
  set C5 : ℝ := max C5' 0 with hC5def
  have hC5 : 0 ≤ C5 := le_max_right _ _
  set CL : ℝ := Chain.chainLossConst d (3 / 4) with hCLdef
  have hCL : 0 < CL := Chain.chainLossConst_pos d (by norm_num)
  set κ : ℝ := min (1 / 24) ((ε / (2 * CL)) ^ 2) with hκdef
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκle : κ ≤ 1 / 24 := min_le_left _ _
  have hκ1 : κ ≤ 1 := hκle.trans (by norm_num)
  have hKκ : 2 * (CL * κ ^ (2 * (3 / 4 : ℝ) - 1)) ≤ ε := by
    have e : (2 * (3 / 4 : ℝ) - 1) = 1 / 2 := by norm_num
    rw [e, ← Real.sqrt_eq_rpow]
    have h1 : √κ ≤ ε / (2 * CL) := by
      calc √κ ≤ √((ε / (2 * CL)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (2 * CL) := Real.sqrt_sq (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * CL)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  set N₁ : ℝ := Chain.nodeConst d κ (3 / 4) with hN₁def
  have hN₁ : 1 ≤ N₁ := by
    simp only [hN₁def, Chain.nodeConst]
    have h1 : 1 ≤ 1 / κ + 2 := by have : 0 < 1 / κ := by positivity
                                  linarith
    have h2 : 1 ≤ (4 / κ ^ (3 / 4 : ℝ) + 5) ^ (d - 1) :=
      one_le_pow₀ (by have : 0 < 4 / κ ^ (3 / 4 : ℝ) := by positivity
                      linarith)
    nlinarith
  set N₂ : ℝ := N₁ ^ 2 * 2 ^ d with hN₂def
  have hN₂ : 1 ≤ N₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN₁) (one_le_pow₀ (by norm_num))
  set AUs : ℝ := N₂ * (3 / 2 + √d) / (1 - (2 : ℝ) ^ (2 * d / q₀) * ((1 : ℝ) / 2) ^ (9 / 16 : ℝ)) with hAUsdef
  have hAUs : 0 ≤ AUs := div_nonneg (by positivity) (by linarith [L61.rhoU_lt_one (by linarith) hq₀d])
  set KU : ℝ := 2 * (N₁ * (2 * R₀)) + 1 + 2 * AUs with hKUdef
  have hKU : 0 ≤ KU := by positivity
  set AVs : ℝ := N₂ * (2 * L61.KV1 d R₀ C5 * √(4 * d + 2)) / (1 - ((1 : ℝ) / 2) ^ (1 / 8 : ℝ)) with hAVsdef
  have hAVs : 0 ≤ AVs :=
    div_nonneg (by unfold L61.KV1 Chain.altConst; positivity) (by linarith [L61.rhoV_lt_one])
  set KT : ℝ := N₁ * (2 * (C5 * (√(2 * R₀ * (2 + √d)) + (2 + √d) * √2)) * √(4 * d + 2)) with hKTdef
  have hKT : 0 ≤ KT := by positivity
  set KV : ℝ := KT + 4 * AVs with hKVdef
  have hKV : 0 ≤ KV := by positivity
  refine ⟨max (KU * max C₀ 0) KV, le_max_of_le_right hKV, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := hq₀.trans hq
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨ξ₃, Cq, hξ₃, hPEq⟩ := hC₀ q hq2
  refine ⟨ξ₃, KU * max Cq 0, hξ₃, fun ξ hξ D hD η hη J τ lo R hτ hτ1 hJ hJb hR hRτ => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  set B : ℝ := G ξ with hBdef
  have hB : 0 ≤ B := hG ξ hξ0
  set A : ℝ := F q ξ η with hAdef
  have hA : 0 ≤ A := hF q ξ η hξ0
  set 𝔅 : ℝ≥0∞ := ENNReal.ofReal (max C₀ 0 * A + max Cq 0 * B) with h𝔅
  -- the two inputs in the form used below
  have hE : ∀ x y : Rd d, ‖x‖ ≤ R₀ → ‖y‖ ≤ R₀ → x ≠ y →
      eLpNorm (L61.err D ξ x y) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (‖x - y‖ ^ (3 / 4 : ℝ)) * 𝔅 := by
    intro x y hx hy hxy
    refine (hPEq ξ hξ D hD η hη x y hx hy hxy).trans ?_
    rw [h𝔅, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hA
    have h2 := mul_le_mul_of_nonneg_right (le_max_left Cq 0) hB
    linarith
  have hT' : ∀ a b c : Rd d, ‖a‖ ≤ R₀ → ‖b‖ ≤ R₀ → ‖c‖ ≤ R₀ → a ≠ c →
      eLpNorm (fun g => L61.defect g a b c) 2 (normLGFLaw d) ≤
        ENNReal.ofReal (C5 * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C5 * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))) := by
    intro a b c ha hb hc hac
    refine (hC5' a b c (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb)
      (mem_closedBall_zero_iff.2 hc) hac).trans (ENNReal.ofReal_le_ofReal ?_)
    have hI : 0 ≤ infDist b (segment ℝ a c) := infDist_nonneg
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hI) (Real.sqrt_nonneg _))
  -- the finite sets of P6b, filtered by the geometric predicates
  have hEP := fun n => Chain.chainPlus_edges_card (β := (3 / 4 : ℝ)) hd0 hκ (by norm_num) hτ hR lo n
  choose EP hEPc hEPm using hEP
  have hEM := fun n => Chain.chainMinus_edges_card (β := (3 / 4 : ℝ)) hd0 hκ (by norm_num) hτ hR lo n
  choose EM hEMc hEMm using hEM
  obtain ⟨SP, hSPc, hSPm⟩ := Chain.chainPlus_nodes_card (β := (3 / 4 : ℝ)) hd0 hκ (by norm_num) hτ hR lo 0
  obtain ⟨SM, hSMc, hSMm⟩ := Chain.chainMinus_nodes_card (β := (3 / 4 : ℝ)) hd0 hκ (by norm_num) hτ hR lo 0
  set FP : ℕ → Finset (Rd d × Rd d) := fun n => (EP n).filter (fun p =>
    L61.UPred R₀ (L61.edgeLen d κ τ n) p.2 p.1 ∧ L61.VPred R₀ (τ / 8) (L61.altLen d κ R n) 0 p.2 p.1 ∧
      L61.VPred R₀ (τ / 8) (L61.altLen d κ R n) p.2 p.1 (e₁ d)) with hFP
  set FM : ℕ → Finset (Rd d × Rd d) := fun n => (EM n).filter (fun p =>
    L61.UPred R₀ (L61.edgeLen d κ τ n) p.1 p.2 ∧ L61.VPred R₀ (τ / 8) (L61.altLen d κ R n) p.1 p.2 (e₁ d))
    with hFM
  set GP : Finset (Rd d) := SP.filter (fun x =>
    L61.UPred R₀ (2 * R₀) 0 x ∧ L61.VPred R₀ 1 ((2 + √d) * R) 0 x (e₁ d)) with hGP
  set GM : Finset (Rd d) := SM.filter (fun x => L61.UPred R₀ (2 * R₀) x (e₁ d)) with hGM
  have cFP : ∀ n, ((FP n).card : ℝ) ≤ N₂ * 2 ^ (2 * d * n) := fun n =>
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hEPc n)
  have cFM : ∀ n, ((FM n).card : ℝ) ≤ N₂ * 2 ^ (2 * d * n) := fun n =>
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hEMc n)
  have cGP : (GP.card : ℝ) ≤ N₁ * 2 ^ (2 * d * 0) := by
    rw [mul_zero, pow_zero, mul_one]
    exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (by simpa using hSPc)
  have cGM : (GM.card : ℝ) ≤ N₁ * 2 ^ (2 * d * 0) := by
    rw [mul_zero, pow_zero, mul_one]
    exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (by simpa using hSMc)
  -- the random variables
  set aP : DistRd d → ℝ≥0∞ := fun g => GP.sup fun x => ‖L61.err D ξ 0 x g‖ₑ with haP
  set aM : DistRd d → ℝ≥0∞ := fun g => GM.sup fun x => ‖L61.err D ξ x (e₁ d) g‖ₑ with haM
  set a0 : DistRd d → ℝ≥0∞ := fun g => ‖L61.err D ξ 0 (e₁ d) g‖ₑ with ha0
  set aPn : ℕ → DistRd d → ℝ≥0∞ := fun n g => (FP n).sup fun p => ‖L61.err D ξ p.2 p.1 g‖ₑ with haPn
  set aMn : ℕ → DistRd d → ℝ≥0∞ := fun n g => (FM n).sup fun p => ‖L61.err D ξ p.1 p.2 g‖ₑ with haMn
  set bPn : ℕ → DistRd d → ℝ≥0∞ := fun n g => (FP n).sup fun p => ‖L61.defect g 0 p.2 p.1‖ₑ with hbPn
  set wn : ℕ → DistRd d → ℝ≥0∞ := fun n g => (FP n).sup fun p => ‖L61.defect g p.2 p.1 (e₁ d)‖ₑ with hwn
  set bMn : ℕ → DistRd d → ℝ≥0∞ := fun n g => (FM n).sup fun p => ‖L61.defect g p.1 p.2 (e₁ d)‖ₑ with hbMn
  set t0 : DistRd d → ℝ≥0∞ := fun g => GP.sup fun x => ‖L61.defect g 0 x (e₁ d)‖ₑ with ht0
  have mE : ∀ x y, Measurable (L61.err D ξ x y) := L61.measurable_err hD.measurable ξ
  have mDf : ∀ a b c : Rd d, Measurable fun g => L61.defect g a b c := L61.measurable_defect
  have maP : Measurable aP := L61.measurable_finset_sup _ fun x _ => (mE _ _).enorm
  have maM : Measurable aM := L61.measurable_finset_sup _ fun x _ => (mE _ _).enorm
  have ma0 : Measurable a0 := (mE _ _).enorm
  have maPn : ∀ n, Measurable (aPn n) := fun n => L61.measurable_finset_sup _ fun x _ => (mE _ _).enorm
  have maMn : ∀ n, Measurable (aMn n) := fun n => L61.measurable_finset_sup _ fun x _ => (mE _ _).enorm
  have mbPn : ∀ n, Measurable (bPn n) := fun n => L61.measurable_finset_sup _ fun x _ => (mDf _ _ _).enorm
  have mwn : ∀ n, Measurable (wn n) := fun n => L61.measurable_finset_sup _ fun x _ => (mDf _ _ _).enorm
  have mbMn : ∀ n, Measurable (bMn n) := fun n => L61.measurable_finset_sup _ fun x _ => (mDf _ _ _).enorm
  have mt0 : Measurable t0 := L61.measurable_finset_sup _ fun x _ => (mDf _ _ _).enorm
  have msaPn : Measurable fun g => ∑' n, aPn n g := Measurable.tsum maPn
  have msaMn : Measurable fun g => ∑' n, aMn n g := Measurable.tsum maMn
  have msbPn : Measurable fun g => ∑' n, bPn n g := Measurable.tsum mbPn
  have msbMn : Measurable fun g => ∑' n, bMn n g := Measurable.tsum mbMn
  have mswn : Measurable fun g => ∑' n, wn n g := Measurable.tsum mwn
  refine ⟨fun g => aP g + ∑' n, aPn n g + (aM g + ∑' n, aMn n g) + a0 g,
    fun g => ∑' n, bPn n g + ∑' n, bMn n g + (t0 g + ∑' n, bPn n g + ∑' n, wn n g),
    ((maP.add msaPn).add (maM.add msaMn)).add ma0,
    (msbPn.add msbMn).add ((mt0.add msbPn).add mswn), ?_, ?_, ?_⟩
  · have := hP
    filter_upwards [(hS d hd (normLGFLaw d) id hh).1] with g hg z hz
    beta_reduce
    have hL : Continuous fun p : Rd d × Rd d => segLenPairing g p.1 p.2 := hg.1
    have hρ : IsMetricFn ⇑(rho D g).1 := (rho D g).2.toIsMetricFn
    have hρc : Continuous ⇑(rho D g).1 := (rho D g).1.continuous
    have hsl : horiz z ∈ Icc lo (lo + τ) := hJ hz.1
    have Hz : L61.ChainHyp κ τ R z :=
      ⟨hd0, hκ, hκle, hτ, hτ1, hR, hRτ, (hJb _ hz.1).1, (hJb _ hz.1).2, hz.2⟩
    have hcP := Chain.tendsto_chainPlus (β := (3 / 4 : ℝ)) hd0 hκ hτ hR (by norm_num) z
    have hcM := Chain.tendsto_chainMinus (β := (3 / 4 : ℝ)) hd0 hκ hτ hR (by norm_num) z
    have hEn : ∀ x y, ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| =
        ‖L61.err D ξ x y g‖ₑ := fun x y => (Real.enorm_eq_ofReal_abs _).symm
    have hDn : ∀ a b c, ENNReal.ofReal |segLenPairing g a b + segLenPairing g b c - segLenPairing g a c| =
        ‖L61.defect g a b c‖ₑ := fun a b c => (Real.enorm_eq_ofReal_abs _).symm
    have memFP : ∀ n, (Chain.chainPlus (3 / 4 : ℝ) κ τ R z n, Chain.chainPlus (3 / 4 : ℝ) κ τ R z (n + 1)) ∈ FP n :=
      fun n => Finset.mem_filter.2 ⟨hEPm n z hsl hz.2, Hz.plus_level n⟩
    have memFM : ∀ n, (Chain.chainMinus (3 / 4 : ℝ) κ τ R z n, Chain.chainMinus (3 / 4 : ℝ) κ τ R z (n + 1)) ∈
        FM n := fun n => Finset.mem_filter.2 ⟨hEMm n z hsl hz.2, Hz.minus_level n⟩
    have memGP : Chain.chainPlus (3 / 4 : ℝ) κ τ R z 0 ∈ GP := Finset.mem_filter.2 ⟨hSPm z hsl hz.2, Hz.plus_node⟩
    have memGM : Chain.chainMinus (3 / 4 : ℝ) κ τ R z 0 ∈ GM :=
      Finset.mem_filter.2 ⟨hSMm z hsl hz.2, Hz.minus_node⟩
    set K : ℝ := CL * (R ^ 2 / τ) * κ ^ (2 * (3 / 4 : ℝ) - 1) with hKdef
    set ρg := ⇑(rho D g).1 with hρg
    set Lg := segLenPairing g with hLg
    set c := Chain.chainPlus (3 / 4 : ℝ) κ τ R z with hcdef
    set m := Chain.chainMinus (3 / 4 : ℝ) κ τ R z with hmdef
    have iaP : ENNReal.ofReal |ρg (0, c 0) - ‖0 - c 0‖ - ξ * Lg 0 (c 0)| ≤ aP g :=
      (by
        rw [hEn]; have := Finset.le_sup (f := fun x : Rd d => ‖L61.err D ξ 0 x g‖ₑ) memGP
        exact this)
    have iaPn : ∀ n, ENNReal.ofReal |ρg (c (n + 1), c n) - ‖c (n + 1) - c n‖ - ξ * Lg (c (n + 1)) (c n)| ≤
        aPn n g := fun n =>
      (by
        rw [hEn]; have := Finset.le_sup (f := fun p : Rd d × Rd d => ‖L61.err D ξ p.2 p.1 g‖ₑ) (memFP n)
        dsimp only at this; exact this)
    have ibPn : ∀ n, ENNReal.ofReal |Lg 0 (c (n + 1)) + Lg (c (n + 1)) (c n) - Lg 0 (c n)| ≤ bPn n g := fun n =>
      (by
        rw [hDn]; have := Finset.le_sup (f := fun p : Rd d × Rd d => ‖L61.defect g 0 p.2 p.1‖ₑ) (memFP n)
        dsimp only at this; exact this)
    have iaM : ENNReal.ofReal |ρg (m 0, e₁ d) - ‖m 0 - e₁ d‖ - ξ * Lg (m 0) (e₁ d)| ≤ aM g :=
      (by
        rw [hEn]; have := Finset.le_sup (f := fun x : Rd d => ‖L61.err D ξ x (e₁ d) g‖ₑ) memGM
        exact this)
    have iaMn : ∀ n, ENNReal.ofReal |ρg (m n, m (n + 1)) - ‖m n - m (n + 1)‖ - ξ * Lg (m n) (m (n + 1))| ≤
        aMn n g := fun n =>
      (by
        rw [hEn]; have := Finset.le_sup (f := fun p : Rd d × Rd d => ‖L61.err D ξ p.1 p.2 g‖ₑ) (memFM n)
        dsimp only at this; exact this)
    have ibMn : ∀ n, ENNReal.ofReal |Lg (m n) (m (n + 1)) + Lg (m (n + 1)) (e₁ d) - Lg (m n) (e₁ d)| ≤
        bMn n g := fun n =>
      (by
        rw [hDn]; have := Finset.le_sup (f := fun p : Rd d × Rd d => ‖L61.defect g p.1 p.2 (e₁ d)‖ₑ) (memFM n)
        dsimp only at this; exact this)
    have it0 : ENNReal.ofReal |Lg 0 (c 0) + Lg (c 0) (e₁ d) - Lg 0 (e₁ d)| ≤ t0 g :=
      (by
        rw [hDn]; have := Finset.le_sup (f := fun x : Rd d => ‖L61.defect g 0 x (e₁ d)‖ₑ) memGP
        exact this)
    have iwn : ∀ n, ENNReal.ofReal |Lg (c (n + 1)) (c n) + Lg (c n) (e₁ d) - Lg (c (n + 1)) (e₁ d)| ≤
        wn n g := fun n =>
      (by
        rw [hDn]; have := Finset.le_sup (f := fun p : Rd d × Rd d => ‖L61.defect g p.2 p.1 (e₁ d)‖ₑ) (memFP n)
        dsimp only at this; exact this)
    have hKP : ∀ N, ‖0 - c N‖ - K ≤ ‖0 - c 0‖ - ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖ := fun N => by
      rw [zero_sub, norm_neg, zero_sub, norm_neg]
      exact Chain.chainPlus_euclid_finite hd0 hκ hκ1 hτ hR (by norm_num) (by norm_num) Hz.t1 Hz.v N
    have hKM : ∀ N, ‖e₁ d - m N‖ - K ≤ ‖e₁ d - m 0‖ - ∑ n ∈ Finset.range N, ‖m n - m (n + 1)‖ := fun N =>
      Chain.chainMinus_euclid_finite hd0 hκ hκ1 hτ hR (by norm_num) (by norm_num) Hz.t2 Hz.v N
    have hK2 : 2 * K ≤ ε * R ^ 2 / τ := by
      have := mul_le_mul_of_nonneg_right hKκ (by positivity : (0 : ℝ) ≤ R ^ 2 / τ)
      have e : ε * R ^ 2 / τ = ε * (R ^ 2 / τ) := by ring
      rw [e]; linarith
    exact L61.combine hd0 hρ hρc hL hξ0.le hK2 hcP hcM hKP hKM iaP iaPn ibPn iaM iaMn ibMn it0 iwn (hEn _ _).le
  · -- the `Lq` norm of `U`
    have hR₀0 : ‖(0 : Rd d)‖ ≤ R₀ := by rw [norm_zero]; linarith
    have hR₀e : ‖e₁ d‖ ≤ R₀ := by
      rw [HigherDimLFPP.Lower.norm_e₁ hd0]; exact hR₀1
    have h0e : (0 : Rd d) ≠ e₁ d := by
      intro h; have := congrArg norm h
      rw [norm_zero, HigherDimLFPP.Lower.norm_e₁ hd0] at this; norm_num at this
    have bP : eLpNorm aP (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (N₁ * (2 * R₀)) * 𝔅 :=
      L61.node_error hD.measurable (by linarith) hN₁ (by linarith) hq hE GP (fun _ => 0) id cGP
        fun i hi => (Finset.mem_filter.1 hi).2.1
    have bM : eLpNorm aM (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (N₁ * (2 * R₀)) * 𝔅 :=
      L61.node_error hD.measurable (by linarith) hN₁ (by linarith) hq hE GM id (fun _ => e₁ d) cGM
        fun i hi => (Finset.mem_filter.1 hi).2
    have b0 : eLpNorm a0 (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal 1 * 𝔅 := by
      have := hE 0 (e₁ d) hR₀0 hR₀e h0e
      rw [zero_sub, norm_neg, HigherDimLFPP.Lower.norm_e₁ hd0, Real.one_rpow] at this
      rw [ha0, eLpNorm_enorm]; exact this
    have bPn : eLpNorm (fun g => ∑' n, aPn n g) (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal AUs * 𝔅 :=
      L61.Useries_le hD.measurable hq₀ hq₀d hq hN₂ hκ hκ1 hτ hτ1 hE FP (fun p => p.2) (fun p => p.1)
        (fun n p hp => (Finset.mem_filter.1 hp).2.1) cFP
    have bMn : eLpNorm (fun g => ∑' n, aMn n g) (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal AUs * 𝔅 :=
      L61.Useries_le hD.measurable hq₀ hq₀d hq hN₂ hκ hκ1 hτ hτ1 hE FM (fun p => p.1) (fun p => p.2)
        (fun n p hp => (Finset.mem_filter.1 hp).2.1) cFM
    refine (L61.U_combine maP maM ma0 maPn maMn hq1 (by positivity) hAUs bP bM b0 bPn bMn).trans ?_
    rw [← hKUdef, h𝔅, ← ENNReal.ofReal_mul hKU]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : KU * max C₀ 0 ≤ max (KU * max C₀ 0) KV := le_max_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hA
    have e2 : KU * (max C₀ 0 * A + max Cq 0 * B) = KU * max C₀ 0 * A + KU * max Cq 0 * B := by ring
    rw [e2]
    exact add_le_add h2 le_rfl
  · -- the `Lq` norm of `V`
    have hR₀0 : 0 ≤ R₀ := by linarith
    have sV : ∀ (F : ℕ → Finset (Rd d × Rd d)) (a b c : Rd d × Rd d → Rd d),
        (∀ n, ∀ p ∈ F n, L61.VPred R₀ (τ / 8) (L61.altLen d κ R n) (a p) (b p) (c p)) →
        (∀ n, ((F n).card : ℝ) ≤ N₂ * 2 ^ (2 * d * n)) →
        eLpNorm (fun g => ∑' n, (F n).sup fun p => ‖L61.defect g (a p) (b p) (c p)‖ₑ) (ENNReal.ofReal q)
          (normLGFLaw d) ≤ ENNReal.ofReal AVs * ENNReal.ofReal (√q * √R) := fun F a b c hF hc =>
      L61.Vseries_le hd hS hR₀0 hC5 hκ hκ1 hτ hτ1 hR hRτ hN₂ hq2 hT' F a b c hF hc
    have bP : eLpNorm (fun g => ∑' n, bPn n g) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal AVs * ENNReal.ofReal (√q * √R) :=
      sV FP (fun _ => 0) (fun p => p.2) (fun p => p.1) (fun n p hp => (Finset.mem_filter.1 hp).2.2.1) cFP
    have bM : eLpNorm (fun g => ∑' n, bMn n g) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal AVs * ENNReal.ofReal (√q * √R) :=
      sV FM (fun p => p.1) (fun p => p.2) (fun _ => e₁ d) (fun n p hp => (Finset.mem_filter.1 hp).2.2) cFM
    have bW : eLpNorm (fun g => ∑' n, wn n g) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal AVs * ENNReal.ofReal (√q * √R) :=
      sV FP (fun p => p.2) (fun p => p.1) (fun _ => e₁ d) (fun n p hp => (Finset.mem_filter.1 hp).2.2.2) cFP
    have bT : eLpNorm t0 (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (KT * (√q * √R)) :=
      L61.node_defect hd hS hR₀0 hC5 hN₁ hR (hRτ.trans hτ1) hq2 hT' GP cGP
        fun x hx => (Finset.mem_filter.1 hx).2.2
    refine (L61.V_combine mt0 mbPn mbMn mwn hq1 hAVs hKT (by positivity) bP bM bW bT).trans ?_
    rw [← hKVdef]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc _ √q]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


/-! ## The inputs, discharged by the landed modules -/

/-- PG-SPX's `SegPairingSpecStmt` is F's landed `segPairing_spec`. -/
theorem segPairingSpecStmt_holds : SegPairingSpecStmt := F.segPairing_spec

/-- PG-L52's planned statement is the landed `lemma52_triangle` (`G/Line/Triangle.lean`). -/
theorem triangleStmt_holds (hd : 2 ≤ d) : TriangleStmt d := fun R => lemma52_triangle hd R

/-- PG-L44's planned (4.9) is the first conjunct of the landed `pair_expansion` (`G/Remainder/PairExpansion.lean`),
whose input `RemainderLqStmt` is the landed `remainder_Lq` (`G/Remainder/Energy.lean`) with the landed PG-L42 inputs
`euclid_good_event`, `maxDev_moment_uniform` (`G/Remainder/GoodEvent.lean`). -/
theorem pairExpansionStmt_holds (hd : 2 ≤ d) : PairExpansionStmt d := by
  intro α hα hα1 R hR
  obtain ⟨C₀, h⟩ := pair_expansion (remainder_Lq hd (euclid_good_event hd) (maxDev_moment_uniform hd)) hd hα hα1 R hR
  refine ⟨C₀, fun q hq => ?_⟩
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q hq
  exact ⟨ξ₃, Cq, hξ₃, fun ξ hξ D hD η hη x y hx hy hxy => (h' ξ hξ D hD η hη x y hx hy hxy).1⟩

/-- The plan's pair-error input as a `PairBound`. -/
theorem pairBound_of_pairExpansion (hPE : PairExpansionStmt d) :
    PairBound d (fun q ξ η => √q * ξ * √(mpNormL61 d (q / 2) η))
      (fun ξ => ξ * √(omegaL61 d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2) := by
  obtain ⟨C₀, h⟩ := hPE (3 / 4) (by norm_num) (by norm_num) (L61.bigR d) (by unfold L61.bigR; positivity)
  refine ⟨C₀, fun q hq => ?_⟩
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q hq
  refine ⟨ξ₃, Cq, hξ₃, fun ξ hξ D hD η hη x y hx hy hxy => ?_⟩
  refine (h' ξ hξ D hD η hη x y (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) hxy).trans
    (le_of_eq ?_)
  congr 2; ring

namespace L61

/-- The deterministic power error (G p. 22, Step 1: "the deterministic power error costs `C_d ℓ r^{3/4}`"):
`|r^a − r| ≤ rK · |a − 1| · r^{3/4}` for `0 < r ≤ B`, `B ≥ 1`, `|a − 1| ≤ 1/8`. -/
theorem abs_rpow_sub_self_le {r a B : ℝ} (hr : 0 < r) (hrB : r ≤ B) (hB : 1 ≤ B) (ha : |a - 1| ≤ 1 / 8) :
    |r ^ a - r| ≤ PairExp.rK (3 / 4) B * |a - 1| * r ^ (3 / 4 : ℝ) := by
  have h1 := PairExp.abs_rpow_sub_le hr a
  have h2 := PairExp.rfac (α := 3 / 4) (by norm_num) (by norm_num) hB hr hrB (abs_nonneg (a - 1))
    (by linarith)
  have hL : |Real.log r| ≤ (1 + |Real.log r|) ^ 2 := by nlinarith [abs_nonneg (Real.log r)]
  have hE : 0 ≤ r * Real.exp (|a - 1| * |Real.log r|) := by positivity
  calc |r ^ a - r| ≤ |a - 1| * |Real.log r| * (r * Real.exp (|a - 1| * |Real.log r|)) := h1
    _ ≤ |a - 1| * ((1 + |Real.log r|) ^ 2 * (r * Real.exp (|a - 1| * |Real.log r|))) := by
        rw [mul_assoc]; gcongr
    _ ≤ |a - 1| * (PairExp.rK (3 / 4) B * r ^ (3 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end L61

/-- **The pair-error input with the `ℓ`-term `q`-free** (G p. 22, Step 1). From the landed (4.10) (the second conjunct
of `pair_expansion`, whose `ℓ`-term carries a factor `ξ`) and the deterministic bound `|r^{ξQ} − r| ≤ C ℓ r^{3/4}`
(`ℓ ≤ √(2d) ξ ≤ 1/8` by F's `abs_xi_mul_distExp_sub_one_le`); the window is shrunk so that `C_q ξ ≤ 1`. -/
theorem pairBound_corr (hd : 2 ≤ d) :
    PairBound d (fun q ξ η => √q * ξ * √(mpNormL61 d (q / 2) η) + |1 - ξ * distExp d ξ|)
      (fun ξ => ξ * √(omegaL61 d ξ) + ξ ^ 2) := by
  have hd0 : 0 < d := by omega
  obtain ⟨hP, -, -⟩ := normLGFLaw_spec d hd
  set B : ℝ := 2 * L61.bigR d with hBdef
  have hB1 : 1 ≤ B := by simp only [hBdef, L61.bigR]; linarith [Real.sqrt_nonneg (d : ℝ)]
  set K : ℝ := PairExp.rK (3 / 4) B with hKdef
  have hK : 0 ≤ K := by rw [hKdef, PairExp.rK]; positivity
  obtain ⟨C₀, h⟩ := pair_expansion (remainder_Lq hd (euclid_good_event hd) (maxDev_moment_uniform hd)) hd
    (α := 3 / 4) (by norm_num) (by norm_num) (L61.bigR d) (by unfold L61.bigR; positivity)
  refine ⟨max C₀ 0 + K + 1, fun q hq => ?_⟩
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q hq
  have hs2 : 0 < √(2 * (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
  refine ⟨min ξ₃ (min (1 / (8 * √(2 * (d : ℝ)))) (1 / (max Cq 0 + 1))), max Cq 0,
    lt_min hξ₃ (lt_min (by positivity) (by positivity)), fun ξ hξ D hD η hη x y hx hy hxy => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξ₃' : ξ ≤ ξ₃ := hξ.2.trans (min_le_left _ _)
  have hξa : ξ ≤ 1 / (8 * √(2 * (d : ℝ))) := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξb : ξ ≤ 1 / (max Cq 0 + 1) := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓ
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hℓ8 : |ξ * distExp d ξ - 1| ≤ 1 / 8 := by
    refine (F.abs_xi_mul_distExp_sub_one_le hd hξ0).trans ?_
    rw [le_div_iff₀ (by positivity)] at hξa
    linarith
  have hℓ' : |ξ * distExp d ξ - 1| = ℓ := abs_sub_comm _ _
  have hCqξ : max Cq 0 * ξ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hξb
    nlinarith [le_max_right Cq 0]
  set r : ℝ := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hrB : r ≤ B := (norm_sub_le x y).trans (by rw [hBdef]; linarith)
  set a : ℝ := ξ * distExp d ξ with ha
  set c : ℝ := r ^ a - r with hc
  have hcle : |c| ≤ K * ℓ * r ^ (3 / 4 : ℝ) := by
    have := L61.abs_rpow_sub_self_le hr0 hrB hB1 hℓ8
    rwa [hℓ'] at this
  set X : ℝ := √q * ξ * √(mpNormL61 d (q / 2) η) with hX
  have hX0 : 0 ≤ X := by positivity
  set Y : ℝ := ξ * √(omegaL61 d ξ) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hra : 0 ≤ r ^ (3 / 4 : ℝ) := by positivity
  have h1 := (h' ξ ⟨hξ0, hξ₃'⟩ D hD η hη x y (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) hxy).2
  have hf : (L61.err D ξ x y) = fun g => ((rho D g).1 (x, y) - r ^ a - ξ * segLenPairing g x y) + c := by
    funext g; simp only [L61.err, hc]; ring
  have hm : AEStronglyMeasurable (fun g => (rho D g).1 (x, y) - r ^ a - ξ * segLenPairing g x y)
      (normLGFLaw d) := by
    have := (L61.measurable_err hD.measurable ξ x y).sub_const c
    refine this.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun g => ?_)
    simp only [L61.err, hc]; ring
  have hcn : eLpNorm (fun _ : DistRd d => c) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (K * ℓ * r ^ (3 / 4 : ℝ)) := by
    refine (eLpNorm_le_of_ae_bound (C := K * ℓ * r ^ (3 / 4 : ℝ))
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hcle)).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  rw [hf]
  refine (eLpNorm_add_le hm aestronglyMeasurable_const (by simpa using (by linarith : (1 : ℝ) ≤ q))).trans ?_
  refine (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal (q := r ^ (3 / 4 : ℝ) * (max C₀ 0 * X +
    max Cq 0 * (Y + ξ * ℓ + ξ ^ 2))) ?_)) hcn).trans ?_
  · refine mul_le_mul_of_nonneg_left ?_ hra
    have eX : C₀ * √q * ξ * √(PairExp.mpNorm (q / 2) η) = C₀ * X := by
      rw [hX, show PairExp.mpNorm (q / 2) η = mpNormL61 d (q / 2) η from rfl]; ring
    have eY : ξ * √(PairExp.omegaG d ξ) = Y := by rw [hY]; rfl
    rw [eX, eY]
    have := mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hX0
    have := mul_le_mul_of_nonneg_right (le_max_left Cq 0) (by positivity : (0 : ℝ) ≤ Y + ξ * ℓ + ξ ^ 2)
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm0 : 0 ≤ max C₀ 0 := le_max_right _ _
    have hq0 : 0 ≤ max Cq 0 := le_max_right _ _
    have key : max C₀ 0 * X + max Cq 0 * (Y + ξ * ℓ + ξ ^ 2) + K * ℓ ≤
        (max C₀ 0 + K + 1) * (X + ℓ) + max Cq 0 * (Y + ξ ^ 2) := by
      have e1 : max Cq 0 * (ξ * ℓ) ≤ ℓ := by nlinarith
      nlinarith [mul_nonneg hm0 hℓ0, mul_nonneg hK hX0]
    have := mul_le_mul_of_nonneg_left key hra
    nlinarith

/-! ## Lemma 6.1: the three public forms -/

theorem mpNormL61_eq (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : mpNormL61 d p η = mpNorm p η := rfl

theorem omegaL61_eq (ξ : ℝ) : omegaL61 d ξ = omegaG d ξ := rfl

/-- **G Lemma 6.1 with tracked constants, the plan's form** (PLAN-G, G2-P6c; G p. 16 with (7.13)), from named inputs:
the `ℓ`-term carries `C_q`, as in PG-L44's planned (4.9). -/
theorem lemma61_endpointChains_tracked_of (hd : 2 ≤ d) (hS : SegPairingSpecStmt) (hPE : PairExpansionStmt d)
    (hT : TriangleStmt d) {ε : ℝ} (hε : 0 < ε) {q₀ : ℝ} (hq₀ : 2 ≤ q₀) (hq₀d : 32 * d / 9 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, q₀ ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ (J : Set ℝ) (τ lo R : ℝ), 0 < τ → τ ≤ 1 → J ⊆ Icc lo (lo + τ) →
        (∀ t ∈ J, τ / 4 ≤ t ∧ τ / 4 ≤ 1 - t) → 0 < R → R ≤ τ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * Real.sqrt q * ξ * Real.sqrt (mpNormL61 d (q / 2) η) +
            Cq * (ξ * Real.sqrt (omegaL61 d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * Real.sqrt q * Real.sqrt R) := by
  obtain ⟨C, hC, h⟩ := lemma61_core hd hS hT (fun q ξ η hξ => by positivity) (fun ξ hξ => by positivity)
    (pairBound_of_pairExpansion hPE) hε hq₀ hq₀d
  refine ⟨C, hC, fun q hq => ?_⟩
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q hq
  refine ⟨ξ₃, Cq, hξ₃, fun ξ hξ D hD η hη J τ lo R h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨U, V, hU, hV, hae, hUq, hVq⟩ := h' ξ hξ D hD η hη J τ lo R h1 h2 h3 h4 h5 h6
  exact ⟨U, V, hU, hV, hae, hUq.trans_eq (by congr 1; ring), hVq⟩

/-- **G Lemma 6.1 with tracked constants, the plan's form, unconditional** (all inputs landed). -/
theorem lemma61_endpointChains_tracked (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {q₀ : ℝ} (hq₀ : 2 ≤ q₀)
    (hq₀d : 32 * d / 9 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, q₀ ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ (J : Set ℝ) (τ lo R : ℝ), 0 < τ → τ ≤ 1 → J ⊆ Icc lo (lo + τ) →
        (∀ t ∈ J, τ / 4 ≤ t ∧ τ / 4 ≤ 1 - t) → 0 < R → R ≤ τ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * Real.sqrt q * ξ * Real.sqrt (mpNorm (q / 2) η) +
            Cq * (ξ * Real.sqrt (omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * Real.sqrt q * Real.sqrt R) :=
  lemma61_endpointChains_tracked_of hd segPairingSpecStmt_holds (pairExpansionStmt_holds hd)
    (triangleStmt_holds hd) hε hq₀ hq₀d

/-- **G Lemma 6.1 with tracked constants, corrected** (the form Proposition 7.5 needs, G p. 22, Steps 1–2; this is
G2-P7g's `P75.Lemma61TrackedStmt`): the `ℓ`-term carries the `q`-independent constant `C`,
`‖U‖_q ≤ C √q ξ √(m_{q/2}) + C ℓ + C_q (ξ √ω + ξ²)`, `‖V‖_q ≤ C √q √R`. Unconditional. -/
theorem lemma61_endpointChains_tracked_corr (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {q₀ : ℝ} (hq₀ : 2 ≤ q₀)
    (hq₀d : 32 * d / 9 < q₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, q₀ ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ (J : Set ℝ) (τ lo R : ℝ), 0 < τ → τ ≤ 1 → J ⊆ Icc lo (lo + τ) →
        (∀ t ∈ J, τ / 4 ≤ t ∧ τ / 4 ≤ 1 - t) → 0 < R → R ≤ τ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl (d := d) J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * Real.sqrt q * ξ * Real.sqrt (mpNorm (q / 2) η) + C * |1 - ξ * distExp d ξ| +
            Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * Real.sqrt q * Real.sqrt R) := by
  obtain ⟨C, hC, h⟩ := lemma61_core hd segPairingSpecStmt_holds (triangleStmt_holds hd)
    (fun q ξ η hξ => by positivity) (fun ξ hξ => by positivity) (pairBound_corr hd) hε hq₀ hq₀d
  refine ⟨C, hC, fun q hq => ?_⟩
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q hq
  refine ⟨ξ₃, Cq, hξ₃, fun ξ hξ D hD η hη J τ lo R h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨U, V, hU, hV, hae, hUq, hVq⟩ := h' ξ hξ D hD η hη J τ lo R h1 h2 h3 h4 h5 h6
  exact ⟨U, V, hU, hV, hae, hUq.trans_eq (by rw [mpNormL61_eq, omegaL61_eq]; congr 1; ring), hVq⟩


namespace L61

/-- `ω ≥ −ℓ²` (the `ℓ log(e/ℓ)` term of `ω` is negative only for `ℓ > e`). -/
theorem neg_sq_le_omegaG {ξ : ℝ} (hξ : 0 < ξ) : -(|1 - ξ * distExp d ξ|) ^ 2 ≤ omegaG d ξ := by
  unfold omegaG
  set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓ
  have t1 : 0 ≤ ξ * Real.log (Real.exp 1 / ξ) ^ 2 := by positivity
  have t2 : -ℓ ^ 2 ≤ ℓ * Real.log (Real.exp 1 / ℓ) := by
    rcases (abs_nonneg (1 - ξ * distExp d ξ)).eq_or_lt with h0 | h0
    · rw [hℓ, ← h0]; simp
    · rw [← hℓ] at h0
      rw [Real.log_div (Real.exp_pos 1).ne' h0.ne', Real.log_exp]
      have := Real.log_le_sub_one_of_pos h0
      nlinarith
  linarith

/-- `ξ √m ≤ ξ √(m + ω) + ℓ` for `ω ≥ −ℓ²`, `0 ≤ ξ ≤ 1`. -/
theorem xi_sqrt_le {m ω ℓ ξ : ℝ} (hℓ : 0 ≤ ℓ) (hω : -ℓ ^ 2 ≤ ω) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ξ * √m ≤ ξ * √(m + ω) + ℓ := by
  have h1 : √m ≤ √(m + ω) + ℓ := by
    have hs : 0 ≤ √(m + ω) + ℓ := by positivity
    calc √m ≤ √((√(m + ω) + ℓ) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rcases le_or_gt 0 (m + ω) with h | h
          · nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (m + ω), mul_nonneg hℓ (Real.sqrt_nonneg (m + ω))]
          · rw [Real.sqrt_eq_zero'.2 h.le]; nlinarith
      _ = √(m + ω) + ℓ := Real.sqrt_sq hs
  calc ξ * √m ≤ ξ * (√(m + ω) + ℓ) := mul_le_mul_of_nonneg_left h1 hξ0
    _ = ξ * √(m + ω) + ξ * ℓ := by ring
    _ ≤ ξ * √(m + ω) + ℓ := by nlinarith

end L61

/-- **G Lemma 6.1 (endpoint chains), (6.2)–(6.4)** (G pp. 16–18), unconditional, in the form consumed by G2-P7c
(`Prop72.Lemma61Input d`, verbatim body): for every accuracy `ε > 0` and every `q ≥ 2` with `q > 32d/9` there are
`ξ₃ > 0`, `C` and a radius cap `R₀ > 0` such that for `0 < ξ ≤ ξ₃`, every strong `D`, every a.s. constant-speed
geodesic family `η`, every interval `J = J_k` or `1 − J_k` (`k ≠ 1`) of (6.1) and every `0 < R ≤ min(τ_k, R₀)` there
are measurable `U, V ≥ 0` with, a.s. and simultaneously for `z ∈ C(J, R)`, (6.2)
`ρ(0,z) + ρ(z,e₁) − ρ(0,e₁) ≥ |z| + |z−e₁| − 1 − εR²/τ − U − ξV`, (6.3) `‖U‖_q ≤ C (ξ √(m_{q/2} + ω) + ℓ + ξ²)`,
(6.4) `‖V‖_q ≤ C √R`. -/
theorem lemma61_endpointChains (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 2 ≤ q → 32 * (d : ℝ) / 9 < q →
      ∃ ξ₃ C R₀ : ℝ, 0 < ξ₃ ∧ 0 < R₀ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ k : ℕ, k ≠ 1 → ∀ J : Set ℝ, (J = Chain.Jint k ∨ J = (fun t => 1 - t) ⁻¹' Chain.Jint k) →
      ∀ R : ℝ, 0 < R → R ≤ Chain.tauK k → R ≤ R₀ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / Chain.tauK k -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
              U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ * √(mpNorm (q / 2) η + omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * √R) := by
  intro ε hε q hq hqd
  obtain ⟨C, hC, h⟩ := lemma61_endpointChains_tracked hd hε hq hqd
  obtain ⟨ξ₃, Cq, hξ₃, h'⟩ := h q le_rfl
  refine ⟨min ξ₃ 1, C * √q + |Cq|, 1, lt_min hξ₃ one_pos, one_pos,
    fun ξ hξ D hD η hη k hk J hJ R hR hRτ hR1 => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξ' : ξ ∈ Ioc (0 : ℝ) ξ₃ := ⟨hξ0, hξ.2.trans (min_le_left _ _)⟩
  have hξ1 : ξ ≤ 1 := hξ.2.trans (min_le_right _ _)
  obtain ⟨lo, hJlo, hJb⟩ : ∃ lo : ℝ, J ⊆ Icc lo (lo + Chain.tauK k) ∧
      ∀ t ∈ J, Chain.tauK k / 4 ≤ t ∧ Chain.tauK k / 4 ≤ 1 - t := by
    obtain ⟨lo, hlo⟩ := Chain.Jint_subset k
    rcases hJ with rfl | rfl
    · exact ⟨lo, hlo, fun t ht => Chain.Jint_bounds ht⟩
    · refine ⟨1 - (lo + Chain.tauK k), fun t ht => ?_, fun t ht => Chain.Jint_bounds_refl ht⟩
      have h2 := hlo ht
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  obtain ⟨U, V, hU, hV, hae, hUq, hVq⟩ := h' ξ hξ' D hD η hη J (Chain.tauK k) lo R (Chain.tauK_pos k)
    (Chain.tauK_le_one k) hJlo hJb hR hRτ
  refine ⟨U, V, hU, hV, hae, hUq.trans (ENNReal.ofReal_le_ofReal ?_), hVq.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · set m : ℝ := mpNorm (q / 2) η with hmdef
    set ω : ℝ := omegaG d ξ with hωdef
    set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓdef
    have hm : 0 ≤ m := by rw [hmdef, mpNorm]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hℓ : 0 ≤ ℓ := abs_nonneg _
    have hω : -ℓ ^ 2 ≤ ω := L61.neg_sq_le_omegaG hξ0
    have hsm := L61.xi_sqrt_le (m := m) hℓ hω hξ0.le hξ1
    have hsw : ξ * √ω ≤ ξ * √(m + ω) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hξ0.le
    have hS : 0 ≤ ξ * √(m + ω) + ℓ + ξ ^ 2 := by positivity
    have a1 : C * √q * (ξ * √m) ≤ C * √q * (ξ * √(m + ω) + ℓ + ξ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ξ]) (by positivity)
    have a2 : Cq * (ξ * √ω + ℓ + ξ ^ 2) ≤ |Cq| * (ξ * √(m + ω) + ℓ + ξ ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cq) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have e : C * √q * ξ * √m = C * √q * (ξ * √m) := by ring
    rw [e, add_mul]
    linarith
  · have := mul_nonneg (abs_nonneg Cq) (Real.sqrt_nonneg R)
    nlinarith

end SmallParameterAllDim.G

#print axioms SmallParameterAllDim.G.lemma61_endpointChains
#print axioms SmallParameterAllDim.G.lemma61_endpointChains_tracked
#print axioms SmallParameterAllDim.G.lemma61_endpointChains_tracked_corr
#print axioms SmallParameterAllDim.G.lemma61_endpointChains_tracked_of
#print axioms SmallParameterAllDim.G.lemma61_core
