import ConformalDimension.Radial.DecayShortPath

/-!
# Lemma B3.8 (corrected (4.2)): simultaneous short durations

Blueprint B, §B3, Lemma B3.8: for `D ≥ 1`, `c₁ > 0` there are `A₀, C, c > 0` such that for deterministic disjoint
intervals `J_i = [α_i, α_i + c₁ A_i]` (`i ∈ S`), `A_i ≥ A₀`, inside a deterministic `u`-range `[u₀, u₀ + U]`, and every
`T ≥ 1`,
`P_*(every J_i has physical duration < D, and t(u₀+U) − t(u₀) ≤ T) ≤ (C(1 + T/|S|))^{|S|} e^{−c Σ_i A_i²}`
(`short_durations`; the hypothesis `A_i ≥ A₀` is not needed: `measure_short_durations_le` holds for all `A_i > 0`).

Proof. Shift by `Ψ_{u₀}` (Lemma B2.3). On the event, the pathwise part (`pow_mul_exp_le_prod_cells`) gives
`λ^{|S|} e^{θ Σ (c₁A_i/N)²} ≤ Π := ∏_{k<K} (1 + λ e^{θ Z_k²})` (`K = ⌈T⌉₊`, `N = ⌊D⌋₊ + 2`). By Lemma B3.7,
`Z_k ≤ ξ⁻¹ log 2 + õ_k + õ_{k+1}` with `õ_k = osc_{[k−1,k]} w`, so (`one_add_exp_cell_le`, `cellProd_le`)
`Π ≤ (1 + λC₀ e^{6θ õ_0²}) ∏_{j<K} (1 + λC₀ e^{6θ o_j²})²`, `o_j = osc_{[j,j+1]}` of the forward path. The past
factor and the forward factor are independent under `P_*` (B2.3), the forward windows are i.i.d. (`lintegral_prod_winOsc`)
with Gaussian tails (`lintegral_exp_sq_winOsc_le`), and the past window has a Gaussian moment under `P_*`
(`lintegral_past_oscR_le`). Hence `E_* Π ≤ (1 + λM₋)(1 + λM)^K`; Chernoff with `λ = |S|/(|S| + K)` gives the claim.
**[CHANGED: the blueprint's union over the ≤ binom(⌊T⌋+|S|+2, |S|) nondecreasing cell assignments and the 2^{|S|}
splittings is replaced by the product Π, whose expectation counts the same configurations; the constant `A₀` is not
needed.]**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

variable {d : ℕ} {a ξ : ℝ}

/-- `C₀ = e^{3θ (ξ⁻¹ log 2)²}`. -/
noncomputable def shortC0 (ξ θ : ℝ) : ℝ := Real.exp (3 * θ * (ξ⁻¹ * Real.log 2) ^ 2)

theorem shortC0_pos (ξ θ : ℝ) : 0 < shortC0 ξ θ := Real.exp_pos _

/-- **One cell** (Lemma B3.7 + Gaussian splitting): on `Ω_good`, with `Z_k = u(k+1) − u(k)` and
`õ_k = osc_{[k−1,k]} w`: `1 + λ e^{θ Z_k²} ≤ (1 + λC₀ e^{6θ õ_k²})(1 + λC₀ e^{6θ õ_{k+1}²})`. -/
theorem one_add_exp_cell_le (hξ : 0 < ξ) (ha : 0 < a) {η : envSpace d} (hη : η ∈ goodSet d a) (k : ℝ)
    {lam θ : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) :
    1 + lam * Real.exp (θ * (uClock ξ a η (k + 1) - uClock ξ a η k) ^ 2) ≤
      (1 + lam * shortC0 ξ θ * Real.exp (6 * θ * oscR η.1 (k - 1) k ^ 2)) *
        (1 + lam * shortC0 ξ θ * Real.exp (6 * θ * oscR η.1 k (k + 1) ^ 2)) := by
  set c₀ := ξ⁻¹ * Real.log 2
  have hc₀ : 0 ≤ c₀ := mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg (by norm_num))
  set x := oscR η.1 k (k + 1)
  set y := oscR η.1 (k - 1) k
  have hx := oscR_nonneg η.1 k (k + 1)
  have hy := oscR_nonneg η.1 (k - 1) k
  set Z := uClock ξ a η (k + 1) - uClock ξ a η k
  have hZ : Z ≤ c₀ + x + y := uClock_add_one_sub_le hξ ha hη k
    (fun s hs => (le_abs_self _).trans (abs_sub_le_oscR η.1 hs ⟨le_rfl, by linarith⟩))
    (fun s hs => (le_abs_self _).trans (abs_sub_le_oscR η.1 ⟨by linarith, le_rfl⟩ hs))
  have hZ0 : 0 ≤ Z := sub_nonneg.2 ((strictMono_uClock hξ ha η).monotone (by linarith))
  have hZ2 : θ * Z ^ 2 ≤ 3 * θ * c₀ ^ 2 + 3 * θ * y ^ 2 + 3 * θ * x ^ 2 := by
    have h1 : Z ^ 2 ≤ (c₀ + x + y) ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
    have h2 : (c₀ + x + y) ^ 2 ≤ 3 * c₀ ^ 2 + 3 * y ^ 2 + 3 * x ^ 2 := by
      nlinarith [sq_nonneg (c₀ - x), sq_nonneg (c₀ - y), sq_nonneg (x - y)]
    nlinarith
  set A := lam * shortC0 ξ θ
  have hA : 0 ≤ A := mul_nonneg hlam (shortC0_pos ξ θ).le
  set X := Real.exp (3 * θ * y ^ 2)
  set Y := Real.exp (3 * θ * x ^ 2)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have eX : Real.exp (6 * θ * y ^ 2) = X ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have eY : Real.exp (6 * θ * x ^ 2) = Y ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [eX, eY]
  have hexp : lam * Real.exp (θ * Z ^ 2) ≤ A * (X * Y) := by
    have : Real.exp (θ * Z ^ 2) ≤ shortC0 ξ θ * (X * Y) := by
      rw [shortC0, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc lam * Real.exp (θ * Z ^ 2) ≤ lam * (shortC0 ξ θ * (X * Y)) := mul_le_mul_of_nonneg_left this hlam
      _ = A * (X * Y) := by ring
  have hXY : X * Y ≤ X ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  have : A * (X * Y) ≤ A * X ^ 2 + A * Y ^ 2 + A * X ^ 2 * (A * Y ^ 2) := by
    have h1 : A * (X * Y) ≤ A * (X ^ 2 + Y ^ 2) := mul_le_mul_of_nonneg_left hXY hA
    have h2 : 0 ≤ A * X ^ 2 * (A * Y ^ 2) := by positivity
    nlinarith
  nlinarith

/-- `õ_{k}` read off the past for `k = 0` and off the forward path for `k ≥ 1`. -/
theorem oscR_cell_succ (η : envSpace d) (j : ℕ) :
    oscR η.1 (((j + 1 : ℕ) : ℝ) - 1) ((j + 1 : ℕ) : ℝ) = winOsc (fwdPath η.1) j := by
  rw [winOsc, oscR_extF_fwdPath _ (Nat.cast_nonneg j)]
  congr 1 <;> push_cast <;> ring

theorem oscR_pastMap_past (η : envSpace d) : oscR (pastMap η).1 (-1) 0 = oscR η.1 (-1) 0 :=
  oscR_congr fun _ hs => pastStop_apply_of_nonpos η.1 hs.2

/-- The cell product `Π_K(η) = ∏_{k<K} (1 + λ e^{θ Z_k²})`, `Z_k = u(k+1) − u(k)`. -/
noncomputable def cellProd (ξ a lam θ : ℝ) (K : ℕ) (η : envSpace d) : ℝ :=
  ∏ k ∈ Finset.range K, (1 + lam * Real.exp (θ * (uClock ξ a η ((k : ℝ) + 1) - uClock ξ a η k) ^ 2))

theorem measurable_cellProd (ξ a lam θ : ℝ) (K : ℕ) : Measurable (cellProd (d := d) ξ a lam θ K) :=
  Finset.measurable_prod _ fun _ _ => measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (((measurable_uClock ξ a _).sub (measurable_uClock ξ a _)).pow_const 2))))

/-- **Splitting of the cell product into a past factor and forward windows**: on `Ω_good`,
`Π_K ≤ (1 + λC₀ e^{6θ osc_{[−1,0]}²}) · (∏_{j<K} (1 + λC₀ e^{6θ o_j²}))²`. -/
theorem cellProd_le (hξ : 0 < ξ) (ha : 0 < a) {η : envSpace d} (hη : η ∈ goodSet d a) (K : ℕ) {lam θ : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) :
    cellProd ξ a lam θ K η ≤
      (1 + lam * shortC0 ξ θ * Real.exp (6 * θ * oscR η.1 (-1) 0 ^ 2)) *
        (∏ j ∈ Finset.range K, (1 + lam * shortC0 ξ θ * Real.exp (6 * θ * winOsc (fwdPath η.1) j ^ 2))) ^ 2 := by
  set f : ℕ → ℝ := fun k => 1 + lam * shortC0 ξ θ * Real.exp (6 * θ * oscR η.1 ((k : ℝ) - 1) k ^ 2) with hfdef
  have hf1 : ∀ k, 1 ≤ f k := fun k => le_add_of_nonneg_right (by
    have := (shortC0_pos ξ θ).le; positivity)
  have hf0 : ∀ k, 0 ≤ f k := fun k => zero_le_one.trans (hf1 k)
  have hfs : ∀ j : ℕ, f (j + 1) = 1 + lam * shortC0 ξ θ * Real.exp (6 * θ * winOsc (fwdPath η.1) j ^ 2) :=
    fun j => by simp only [hfdef]; rw [oscR_cell_succ]
  have hf00 : f 0 = 1 + lam * shortC0 ξ θ * Real.exp (6 * θ * oscR η.1 (-1) 0 ^ 2) := by
    simp only [hfdef]; norm_num
  have h1 : cellProd ξ a lam θ K η ≤ ∏ k ∈ Finset.range K, (f k * f (k + 1)) := by
    refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
    have h := one_add_exp_cell_le hξ ha hη (k : ℝ) hlam hθ
    have e : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    simp only [hfdef, e]
    push_cast
    exact h
  have h2 : ∏ k ∈ Finset.range K, f k ≤ f 0 * ∏ k ∈ Finset.range K, f (k + 1) := by
    rcases K with _ | K
    · simp [hf1 0]
    · rw [Finset.prod_range_succ', mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hf0 0)
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun k _ => hf0 _) (hf1 _)
  rw [Finset.prod_mul_distrib] at h1
  calc cellProd ξ a lam θ K η ≤ (∏ k ∈ Finset.range K, f k) * ∏ k ∈ Finset.range K, f (k + 1) := h1
    _ ≤ (f 0 * ∏ k ∈ Finset.range K, f (k + 1)) * ∏ k ∈ Finset.range K, f (k + 1) :=
        mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun k _ => hf0 _)
    _ = _ := by rw [hf00, Finset.prod_congr rfl fun j _ => hfs j]; ring

/-! ### Expectations -/

section Expectation

variable {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

/-- `E e^{o_0²/64}` for the unit window under `driftBMLaw a 0` (finite by `lintegral_exp_sq_winOsc_lt_top`). -/
noncomputable def sqMom (a : ℝ) : ℝ :=
  (∫⁻ V, ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0)).toReal

theorem sqMom_nonneg (a : ℝ) : 0 ≤ sqMom a := ENNReal.toReal_nonneg

theorem ofReal_sqMom (ha : 0 ≤ a) :
    ENNReal.ofReal (sqMom a) = ∫⁻ V, ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0) :=
  ENNReal.ofReal_toReal (lintegral_exp_sq_winOsc_lt_top ha (by norm_num) le_rfl).ne

/-- **Forward factor**: `E[(1 + λC₀ e^{o²/128})²] ≤ 1 + λ(2C₀ + C₀²) E e^{o²/64}` (`0 ≤ λ ≤ 1`). -/
theorem lintegral_sq_one_add_le (ha : 0 ≤ a) {lam C₀ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hC₀ : 0 ≤ C₀) :
    ∫⁻ V, ENNReal.ofReal ((1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V 0 ^ 2)) ^ 2) ∂(driftBMLaw a 0) ≤
      ENNReal.ofReal (1 + lam * ((2 * C₀ + C₀ ^ 2) * sqMom a)) := by
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal ((1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V 0 ^ 2)) ^ 2) ≤
      1 + ENNReal.ofReal (lam * (2 * C₀ + C₀ ^ 2)) * ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) := by
    intro V
    set X := Real.exp (6 * (1 / 768) * winOsc V 0 ^ 2)
    have hX1 : 1 ≤ X := Real.one_le_exp (by have := sq_nonneg (winOsc V 0); positivity)
    have hX2 : Real.exp (1 / 64 * winOsc V 0 ^ 2) = X ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hX2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : lam ^ 2 ≤ lam := by nlinarith
    have h2 : X ≤ X ^ 2 := by nlinarith
    have h3 : 0 ≤ C₀ * X := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (C₀ * X)), mul_le_mul_of_nonneg_left h2
      (mul_nonneg hlam0 hC₀)]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have hm : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_winOsc 0).pow_const 2)))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_const_mul _ hm, ← ofReal_sqMom ha, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by have := sqMom_nonneg a; positivity)]
  congr 1
  ring

/-- **Past factor**: `E_*[1 + λC₀ e^{osc_{[−1,0]}²/128}] ≤ 1 + λ C₀ (E₀ q(0))⁻¹ e^{32ξ²} E e^{o²/64}`. -/
theorem lintegral_past_factor_le (hξ : 0 < ξ) (ha : 0 < a) {lam C₀ : ℝ} (hlam0 : 0 ≤ lam) (hC₀ : 0 ≤ C₀) :
    ∫⁻ ω, ENNReal.ofReal (1 + lam * C₀ * Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2)) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (1 + lam * (C₀ * (∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG))⁻¹ * Real.exp (32 * ξ ^ 2) *
        sqMom a)) := by
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  set qc := ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)
  have hqc : 0 < qc := integral_qProc_zero_pos (μG := μG) hξ ha
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (6 * (1 / 768) * x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))
  have hpast := lintegral_past_oscR_le (μG := μG) hξ ha hg
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (ξ * winOsc V 0)) *
      ENNReal.ofReal (Real.exp (6 * (1 / 768) * winOsc V 0 ^ 2)) ≤
      ENNReal.ofReal (Real.exp (32 * ξ ^ 2)) * ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) := fun V => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith [sq_nonneg (winOsc V 0 - 64 * ξ)]
  have hm : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (1 / 64 * winOsc V 0 ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_winOsc 0).pow_const 2)))
  have hI : ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2)) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (qc⁻¹ * Real.exp (32 * ξ ^ 2) * sqMom a) := by
    refine hpast.trans ?_
    refine (mul_le_mul' le_rfl (lintegral_mono hpt)).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ hm, ← ofReal_sqMom ha.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hqc.le), mul_assoc]
  have hpt2 : ∀ ω : envSpace d, ENNReal.ofReal (1 + lam * C₀ * Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2)) =
      1 + ENNReal.ofReal (lam * C₀) * ENNReal.ofReal (Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2)) := fun ω => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
  simp_rw [hpt2]
  have hm2 : Measurable fun ω : envSpace d => ENNReal.ofReal (Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2)) :=
    hg.comp ((measurable_oscR_const _ _).comp measurable_fst)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul, lintegral_const_mul _ hm2]
  calc 1 + ENNReal.ofReal (lam * C₀) * ∫⁻ ω, ENNReal.ofReal (Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2))
        ∂(palmLaw d a ξ μG)
      ≤ 1 + ENNReal.ofReal (lam * C₀) * ENNReal.ofReal (qc⁻¹ * Real.exp (32 * ξ ^ 2) * sqMom a) := by gcongr
    _ = _ := by
        have : 0 ≤ qc⁻¹ * Real.exp (32 * ξ ^ 2) * sqMom a := by
          have := sqMom_nonneg a; have := inv_nonneg.2 hqc.le; positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        ring

/-- **The expectation of the cell product** at the shifted environment:
`E_* Π_K(Ψ_{u₀} ·) ≤ (1 + λ M₋)(1 + λ M)^K`, with `θ = 1/768`, `C₀ = shortC0 ξ θ`,
`M₋ = C₀ (E₀ q(0))⁻¹ e^{32ξ²} E e^{o²/64}`, `M = (2C₀ + C₀²) E e^{o²/64}`. -/
theorem lintegral_cellProd_uShift_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ) (K : ℕ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (cellProd ξ a lam (1 / 768) K (uShift ξ a u₀ ω)) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (1 + lam * (shortC0 ξ (1 / 768) * (∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG))⁻¹ *
        Real.exp (32 * ξ ^ 2) * sqMom a)) *
      ENNReal.ofReal (1 + lam * ((2 * shortC0 ξ (1 / 768) + shortC0 ξ (1 / 768) ^ 2) * sqMom a)) ^ K := by
  set C₀ := shortC0 ξ (1 / 768)
  have hC₀ : 0 ≤ C₀ := (shortC0_pos _ _).le
  set P : envSpace d → ℝ := fun η => 1 + lam * C₀ * Real.exp (6 * (1 / 768) * oscR η.1 (-1) 0 ^ 2)
  set H : C(ℝ≥0, ℝ) → ℝ := fun V =>
    (∏ j ∈ Finset.range K, (1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V j ^ 2))) ^ 2
  have hP : Measurable fun η : envSpace d => ENNReal.ofReal (P η) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (((measurable_oscR_const _ _).comp measurable_fst).pow_const 2)))))
  have hH : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (H V) := by
    have h1 : Measurable fun V : C(ℝ≥0, ℝ) =>
        ∏ j ∈ Finset.range K, (1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V j ^ 2)) :=
      Finset.measurable_prod (f := fun (j : ℕ) (V : C(ℝ≥0, ℝ)) =>
          1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V (j : ℝ) ^ 2)) _
        fun j _ => measurable_const.add (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
          ((measurable_winOsc j).pow_const 2))))
    exact ENNReal.measurable_ofReal.comp (h1.pow_const 2)
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal (H q.2) := hH.comp measurable_snd
  -- pointwise splitting
  have hpt : ∀ᵐ ω ∂(palmLaw d a ξ μG), ENNReal.ofReal (cellProd ξ a lam (1 / 768) K (uShift ξ a u₀ ω)) ≤
      ENNReal.ofReal (P (pastMap (uShift ξ a u₀ ω))) * ENNReal.ofReal (H (fwdPath (uShift ξ a u₀ ω).1)) := by
    filter_upwards [ae_goodSet_palmLaw] with ω hω
    have hη := uShift_mem_goodSet (ξ := ξ) hω u₀
    have h := cellProd_le hξ ha hη K hlam0 (by norm_num : (0 : ℝ) ≤ 1 / 768)
    rw [← ENNReal.ofReal_mul (by simp only [P]; positivity)]
    refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
    simp only [P, H, oscR_pastMap_past]
    rfl
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_uShift_fresh hξ ha hG u₀ hP hF (G := fun ω => ENNReal.ofReal (H (fwdPath (uShift ξ a u₀ ω).1)))
    (fun _ _ => rfl)]
  simp only []
  rw [lintegral_mul_const (f := fun ω => ENNReal.ofReal (P (pastMap ω))) _ (hP.comp measurable_pastMap)]
  refine mul_le_mul' ?_ ?_
  · have e : ∀ ω : envSpace d, P (pastMap ω) = 1 + lam * C₀ * Real.exp (6 * (1 / 768) * oscR ω.1 (-1) 0 ^ 2) :=
      fun ω => by simp only [P, oscR_pastMap_past]
    simp_rw [e]
    exact lintegral_past_factor_le hξ ha hlam0 hC₀
  · have e : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (H V) =
        ∏ j ∈ Finset.range K, ENNReal.ofReal ((1 + lam * C₀ * Real.exp (6 * (1 / 768) * winOsc V j ^ 2)) ^ 2) :=
      fun V => by
        simp only [H]
        rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
    simp_rw [e]
    have hf : Measurable fun x : ℝ => ENNReal.ofReal ((1 + lam * C₀ * Real.exp (6 * (1 / 768) * x ^ 2)) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.pow_const 2))))).pow_const 2)
    rw [lintegral_prod_winOsc a hf K]
    exact pow_le_pow_left' (lintegral_sq_one_add_le ha.le hlam0 hlam1 hC₀) K

end Expectation

/-! ### Lemma B3.8 -/

/-- The real Chernoff bound of Lemma B3.8 (choice `λ = n/(n + K)`). -/
theorem short_chernoff_le {n K : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 1 ≤ T) (hK : (K : ℝ) ≤ T + 1) {Mp Mf σ : ℝ}
    (hMp : 0 ≤ Mp) (hMf : 0 ≤ Mf) :
    ((n : ℝ) / (n + K))⁻¹ ^ n * Real.exp (-σ) *
        ((1 + (n : ℝ) / (n + K) * Mp) * (1 + (n : ℝ) / (n + K) * Mf) ^ K) ≤
      (2 * Real.exp Mf * (1 + Mp) * (1 + T / n)) ^ n * Real.exp (-σ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set lam : ℝ := n / (n + K)
  have hlam0 : 0 < lam := div_pos hn0 (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hinv : lam⁻¹ = 1 + K / n := by
    simp only [lam]; rw [inv_div]; field_simp
  have h1 : (1 + lam * Mf) ^ K ≤ Real.exp Mf ^ n := by
    calc (1 + lam * Mf) ^ K ≤ Real.exp (lam * Mf) ^ K :=
          pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp (lam * Mf); linarith) K
      _ = Real.exp (lam * K * Mf) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (n * Mf) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hMf)
          simp only [lam]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
      _ = Real.exp Mf ^ n := by rw [← Real.exp_nat_mul]
  have h2 : 1 + lam * Mp ≤ (1 + Mp) ^ n := by
    calc 1 + lam * Mp ≤ 1 + Mp := by nlinarith
      _ ≤ (1 + Mp) ^ n := le_self_pow₀ (by linarith) (by omega)
  have h3 : lam⁻¹ ≤ 2 * (1 + T / n) := by
    rw [hinv]
    have : (K : ℝ) / n ≤ T / n + 1 := by
      rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : 0 ≤ T / n := div_nonneg (by linarith) hn0.le
    linarith
  have he : 0 < Real.exp (-σ) := Real.exp_pos _
  calc lam⁻¹ ^ n * Real.exp (-σ) * ((1 + lam * Mp) * (1 + lam * Mf) ^ K)
      ≤ lam⁻¹ ^ n * Real.exp (-σ) * ((1 + Mp) ^ n * Real.exp Mf ^ n) := by
        gcongr
      _ ≤ (2 * (1 + T / n)) ^ n * Real.exp (-σ) * ((1 + Mp) ^ n * Real.exp Mf ^ n) := by
        gcongr
      _ = (2 * Real.exp Mf * (1 + Mp) * (1 + T / n)) ^ n * Real.exp (-σ) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring

/-- **Lemma B3.8 (simultaneous short durations; corrected (4.2))**, strong form: for `c₁ > 0` and every `D` there are
`C, c > 0` such that for deterministic intervals `[α_i, α_i + c₁ A_i]` (`i ∈ S`, `A_i > 0`), pairwise disjoint (up to
endpoints), inside `[u₀, u₀ + U]`, and every `T ≥ 1`,
`P_*(t(α_i + c₁A_i) − t(α_i) < D ∀ i ∈ S, and t(u₀+U) − t(u₀) ≤ T) ≤ (C(1 + T/|S|))^{|S|} e^{−c Σ_i A_i²}`. -/
theorem measure_short_durations_le {μG : Measure (DistRd d)} [IsProbabilityMeasure μG] (hξ : 0 < ξ) (ha : 0 < a)
    (hG : IsDilationInvariant μG) (D : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {ι : Type*} (S : Finset ι) (α A : ι → ℝ) (u₀ U T : ℝ),
      (∀ i ∈ S, 0 < A i) → (∀ i ∈ S, u₀ ≤ α i ∧ α i + c₁ * A i ≤ u₀ + U) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i + c₁ * A i ≤ α j ∨ α j + c₁ * A j ≤ α i) → 1 ≤ T →
      palmLaw d a ξ μG {ω | (∀ i ∈ S, tClock ξ a ω (α i + c₁ * A i) - tClock ξ a ω (α i) < D) ∧
          tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀ ≤ T} ≤
        ENNReal.ofReal ((C * (1 + T / S.card)) ^ S.card * Real.exp (-(c * ∑ i ∈ S, A i ^ 2))) := by
  set θ : ℝ := 1 / 768 with hθdef
  set C₀ := shortC0 ξ θ
  have hC₀ : 0 < C₀ := shortC0_pos ξ θ
  set qc := ∫ ω, qProc ξ ω 0 ∂(envLaw₀ d a μG)
  have hqc : 0 < qc := integral_qProc_zero_pos (μG := μG) hξ ha
  set Mp := C₀ * qc⁻¹ * Real.exp (32 * ξ ^ 2) * sqMom a
  set Mf := (2 * C₀ + C₀ ^ 2) * sqMom a
  have hMp : 0 ≤ Mp := by have := sqMom_nonneg a; have := inv_pos.2 hqc; positivity
  have hMf : 0 ≤ Mf := by have := sqMom_nonneg a; positivity
  set N : ℝ := (⌊D⌋₊ : ℝ) + 2
  have hN : 0 < N := by positivity
  refine ⟨2 * Real.exp Mf * (1 + Mp), θ * c₁ ^ 2 / N ^ 2, by positivity, by positivity, ?_⟩
  intro ι S α A u₀ U T hA hαU hdisj hT
  classical
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp only [Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_one]
    exact prob_le_one
  set n := S.card with hndef
  have hn : 1 ≤ n := Finset.card_pos.2 hS
  set K : ℕ := ⌈T⌉₊
  have hK : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lam : ℝ := n / (n + K)
  have hlam0 : 0 < lam := div_pos hn0 (by positivity)
  have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  set σ : ℝ := θ * ∑ i ∈ S, (c₁ * A i / N) ^ 2
  have hσ : σ = θ * c₁ ^ 2 / N ^ 2 * ∑ i ∈ S, A i ^ 2 := by
    simp only [σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  set B₀ : ℝ := lam⁻¹ ^ n * Real.exp (-σ)
  have hB₀ : 0 ≤ B₀ := by positivity
  set E := {ω : envSpace d | (∀ i ∈ S, tClock ξ a ω (α i + c₁ * A i) - tClock ξ a ω (α i) < D) ∧
    tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀ ≤ T}
  have htm : ∀ v : ℝ, Measurable fun ω : envSpace d => tClock ξ a ω v := fun v =>
    (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := by
    have : E = (⋂ i ∈ S, {ω | tClock ξ a ω (α i + c₁ * A i) - tClock ξ a ω (α i) < D}) ∩
        {ω | tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀ ≤ T} := by ext; simp [E]
    rw [this]
    exact (Finset.measurableSet_biInter S fun i _ => measurableSet_lt ((htm _).sub (htm _)) measurable_const).inter
      (measurableSet_le ((htm _).sub (htm _)) measurable_const)
  -- Chernoff via the pathwise part
  have step1 : palmLaw d a ξ μG E ≤
      ∫⁻ ω, ENNReal.ofReal (B₀ * cellProd ξ a lam θ K (uShift ξ a u₀ ω)) ∂(palmLaw d a ξ μG) := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_goodSet_palmLaw] with ω hω
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE, Pi.one_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      set η := uShift ξ a u₀ ω
      have hη : η ∈ goodSet d a := uShift_mem_goodSet hω u₀
      have htη : ∀ v, tClock ξ a η v = tClock ξ a ω (u₀ + v) - tClock ξ a ω u₀ := tClock_uShift hξ ha hω u₀
      have hpath := pow_mul_exp_le_prod_cells (u := uClock ξ a η) (t := tClock ξ a η)
        (strictMono_uClock hξ ha η) (uClock_tClock hξ ha η) (uClock_zero ξ a η) S
        (fun i => α i - u₀) (fun i => c₁ * A i) (D := D) (U := U) (K := K)
        (fun i hi => mul_pos hc₁ (hA i hi)) (fun i hi => sub_nonneg.2 (hαU i hi).1)
        (fun i hi => by have := (hαU i hi).2; linarith)
        (fun i hi j hj hij => by
          rcases hdisj i hi j hj hij with h | h
          · left; linarith
          · right; linarith)
        (fun i hi => by
          rw [htη, htη]
          have e1 : u₀ + (α i - u₀ + c₁ * A i) = α i + c₁ * A i := by ring
          have e2 : u₀ + (α i - u₀) = α i := by ring
          rw [e1, e2]
          have := hωE.1 i hi
          linarith)
        (by rw [htη]; exact hωE.2.trans (Nat.le_ceil T)) hlam0 hlam1 (by norm_num : (0 : ℝ) ≤ θ)
      have hpath' : lam ^ n * Real.exp σ ≤ cellProd ξ a lam θ K η := hpath
      have hpos : 0 < lam ^ n * Real.exp σ := by positivity
      calc (1 : ℝ) = B₀ * (lam ^ n * Real.exp σ) := by
            simp only [B₀]
            rw [inv_pow, Real.exp_neg]
            field_simp
        _ ≤ B₀ * cellProd ξ a lam θ K η := mul_le_mul_of_nonneg_left hpath' hB₀
    · rw [indicator_of_notMem hωE]
      exact bot_le
  have hcm : Measurable fun ω : envSpace d => ENNReal.ofReal (cellProd ξ a lam θ K (uShift ξ a u₀ ω)) :=
    ENNReal.measurable_ofReal.comp ((measurable_cellProd ξ a lam θ K).comp (measurable_uShift hξ ha u₀))
  have step2 : ∫⁻ ω, ENNReal.ofReal (B₀ * cellProd ξ a lam θ K (uShift ξ a u₀ ω)) ∂(palmLaw d a ξ μG) =
      ENNReal.ofReal B₀ * ∫⁻ ω, ENNReal.ofReal (cellProd ξ a lam θ K (uShift ξ a u₀ ω)) ∂(palmLaw d a ξ μG) := by
    simp_rw [ENNReal.ofReal_mul hB₀]
    exact lintegral_const_mul _ hcm
  have step3 := lintegral_cellProd_uShift_le hξ ha hG u₀ K hlam0.le hlam1 (μG := μG)
  refine step1.trans (step2.le.trans ((mul_le_mul' le_rfl step3).trans ?_))
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hB₀]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := short_chernoff_le (n := n) (K := K) hn hT hK (σ := σ) hMp hMf
  rw [← hσ]
  exact h

/-- **Lemma B3.8 (simultaneous short durations; corrected (4.2))**, in the form of the blueprint: for `D ≥ 1` and
`c₁ > 0` there are `A₀, C, c > 0` such that for deterministic pairwise disjoint intervals `[α_i, α_i + c₁ A_i]`
(`i ∈ S`) with `A_i ≥ A₀`, all inside `[u₀, u₀ + U]`, and every `T ≥ 1`,
`P_*(every interval has physical duration < D, and t(u₀+U) − t(u₀) ≤ T) ≤ (C(1 + T/|S|))^{|S|} e^{−c Σ_i A_i²}`. -/
theorem short_durations {μG : Measure (DistRd d)} [IsProbabilityMeasure μG] (hξ : 0 < ξ) (ha : 0 < a)
    (hG : IsDilationInvariant μG) {D c₁ : ℝ} (_hD : 1 ≤ D) (hc₁ : 0 < c₁) :
    ∃ A₀ C c : ℝ, 0 < A₀ ∧ 0 < C ∧ 0 < c ∧ ∀ {ι : Type*} (S : Finset ι) (α A : ι → ℝ) (u₀ U T : ℝ),
      (∀ i ∈ S, A₀ ≤ A i) → (∀ i ∈ S, u₀ ≤ α i ∧ α i + c₁ * A i ≤ u₀ + U) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i + c₁ * A i ≤ α j ∨ α j + c₁ * A j ≤ α i) → 1 ≤ T →
      palmLaw d a ξ μG {ω | (∀ i ∈ S, tClock ξ a ω (α i + c₁ * A i) - tClock ξ a ω (α i) < D) ∧
          tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀ ≤ T} ≤
        ENNReal.ofReal ((C * (1 + T / S.card)) ^ S.card * Real.exp (-(c * ∑ i ∈ S, A i ^ 2))) := by
  obtain ⟨C, c, hC, hc, h⟩ := measure_short_durations_le hξ ha hG (μG := μG) D hc₁
  exact ⟨1, C, c, one_pos, hC, hc, fun S α A u₀ U T hA => h S α A u₀ U T fun i hi => one_pos.trans_le (hA i hi)⟩

end ConformalDimension.Radial
