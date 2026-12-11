import LBMHigherDim.GMC.Moments.NegKahane
import LBMHigherDim.GMC.Ident.Bridge
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.GMC.Moments.Remaining

/-!
# Negative moments of GMC (blueprint L1B, Theorem L1B.5 (a)–(c); GMC-13)

* `tendstoInMeasure_pi`, `TendstoInMeasure.comp_measurePreserving`: convergence in measure of finitely many coordinates,
  and transport along a measure-preserving map;
* `IsGMCLimitOf.integral_exp_neg_pieces_le`: Lemma L1B.2 (Laplace form, `m` pieces) passed to the GMC limit `ε → 0`;
* `IsGMCLimitOf.smoothingIneq`: the smoothing inequality `L(s) ≤ E[L(sV)²]` for `Y = ∫ ψ₀ dµ`
  (two pieces, Theorem L1B.5 (a));
* `IsGMCLimitOf.lintegral_rpow_neg_lt_top`: `E µ(B(z,ρ))^{−q} < ∞` for every ball and every `q > 0`
  (one piece + Gamma identity, Theorem L1B.5 (b));
* `negMomentGMC`: MOM's named statement `NegMomentGMC d α` for the canonical GMC.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

/-! ### Convergence in measure: finitely many coordinates, measure-preserving transport -/

section InMeasure

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Coordinatewise convergence in measure of finitely many real coordinates gives convergence in measure of the
vector (sup distance). -/
theorem tendstoInMeasure_pi {κ : Type*} [Fintype κ] {l : Filter ι} {f : ι → α → κ → ℝ} {g : α → κ → ℝ}
    (h : ∀ k, TendstoInMeasure μ (fun n ω => f n ω k) l fun ω => g ω k) : TendstoInMeasure μ f l g := by
  intro δ hδ
  have hsub : ∀ n, {ω | δ ≤ edist (f n ω) (g ω)} ⊆ ⋃ k, {ω | δ ≤ edist (f n ω k) (g ω k)} := by
    intro n ω hω
    simp only [mem_setOf_eq] at hω
    by_contra hc
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_le] at hc
    have : edist (f n ω) (g ω) < δ := by
      rw [edist_pi_def, Finset.sup_lt_iff (by simpa using hδ)]
      exact fun k _ => hc k
    exact absurd hω (not_le.2 this)
  have hsum : Tendsto (fun n => ∑ k, μ {ω | δ ≤ edist (f n ω k) (g ω k)}) l (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset κ) fun k _ => h k δ hδ
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le) fun n => ?_
  exact (measure_mono (hsub n)).trans (measure_iUnion_fintype_le μ _)

/-- Convergence in measure is transported along a measure-preserving map. -/
theorem _root_.MeasureTheory.TendstoInMeasure.comp_measurePreserving {E : Type*} [EDist E] {l : Filter ι} {f : ι → α → E}
    {g : α → E} (h : TendstoInMeasure μ f l g) {T : β → α} (hT : MeasurePreserving T ν μ) :
    TendstoInMeasure ν (fun n ω => f n (T ω)) l fun ω => g (T ω) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun n => zero_le) fun n => ?_
  have := Measure.le_map_apply (μ := ν) hT.measurable.aemeasurable {ω | δ ≤ edist (f n ω) (g ω)}
  rwa [hT.map_eq] at this

end InMeasure

/-! ### Lemma L1B.2 (Laplace form) for the GMC limit -/

section Limit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

theorem continuous_pieceFun {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ₀) (z : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : Continuous (pieceFun ψ₀ z r) :=
  hψ.comp ((continuous_id.sub continuous_const).const_smul r⁻¹)

theorem hasCompactSupport_pieceFun {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : HasCompactSupport ψ₀)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) : HasCompactSupport (pieceFun ψ₀ z r) := by
  have e : pieceFun ψ₀ z r = ψ₀ ∘ ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero r⁻¹ (by positivity))) := by
    funext x; rfl
  rw [e]
  exact hψc.comp_homeomorph _

/-- **Lemma L1B.2 (Laplace form, `m` pieces) for the GMC limit** (blueprint L1B, proof of Theorem L1B.5 (a), (b)):
`E exp(−s Σ_i ∫ ψ₀((·−z_i)/r) dµ) ≤ E exp(−s κ r^d e^{G − v/2} Σ_i ∫ ψ₀ dµ^{(i)})` with `m` independent copies
`µ^{(i)}` of `µ` and `G ~ N(0, v)`, `v = β log(1/r) + c₀`. -/
theorem IsGMCLimitOf.integral_exp_neg_pieces_le (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β)
    (R : ℝ) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (m : ℕ) [NeZero m] (z : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖z i‖ ≤ R) → ∀ r, 0 < r → r ≤ 1 → (∀ i j, i ≠ j → 3 * r ≤ ‖z i - z j‖) →
      ∀ ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous ψ₀ → HasCompactSupport ψ₀ → (∀ u, 0 ≤ ψ₀ u) →
      (∀ u, ψ₀ u ≠ 0 → ‖u‖ ≤ 1) → ∀ s, 0 ≤ s → ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / r) + c₀ →
        ∫ ω, Real.exp (-(s * ∑ i, ∫ x, pieceFun ψ₀ (z i) r x ∂(μ ω))) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ x ∂(μ (p.1 i)))))
            ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
  obtain ⟨c₀, κ, hc₀, hκ, hmain⟩ := hX.integral_exp_neg_regMass_pieces_le R
  refine ⟨c₀, κ, hc₀, hκ, fun m _ z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs s hs v hv => ?_⟩
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  -- the sequence `u n = r/(n+1)`
  set u : ℕ → ℝ := fun n => r * (1 / ((n : ℝ) + 1)) with hudef
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hur : ∀ n, u n ≤ r := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    calc u n ≤ r * 1 := mul_le_mul_of_nonneg_left this hr.le
      _ = r := mul_one r
  have hu1 : ∀ n, u n ≤ 1 := fun n => (hur n).trans hr1
  have hur0 : ∀ n, 0 < u n / r := fun n => div_pos (hu0 n) hr
  have hur1 : ∀ n, u n / r ≤ 1 := fun n => (div_le_one hr).2 (hur n)
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hu0⟩
    show Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa using hlim0.const_mul r
  have hu' : Tendsto (fun n => u n / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hur0⟩
    have e : (fun n => u n / r) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n; simp only [hudef]; field_simp
    rw [e]; exact hlim0
  have hXm : ∀ ε', 0 < ε' → ε' ≤ 1 → ∀ ω, Measurable (X ε' ω) := fun ε' h0 h1 ω =>
    (hX.field ε' h0 h1).measurable.comp (measurable_const.prodMk measurable_id)
  -- coordinatewise convergence in measure
  have hLk : ∀ k : Fin m, TendstoInMeasure P (fun n ω => (regMass X β (u n) (pieceFun ψ₀ (z k) r) ω).toReal)
      atTop fun ω => ∫ x, pieceFun ψ₀ (z k) r x ∂(μ ω) := by
    intro k
    have h := (hμ _ (continuous_pieceFun hψ (z k) r) (hasCompactSupport_pieceFun hψc (z k) hr)).comp hu
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact integral_eq_toReal_regMass (hu0 n).le (continuous_pieceFun hψ (z k) r).measurable (fun x => hψ0 _)
      (hXm _ (hu0 n) (hu1 n) ω)
  have hP0 : TendstoInMeasure P (fun n ω => (regMass X β (u n / r) ψ₀ ω).toReal) atTop
      fun ω => ∫ x, ψ₀ x ∂(μ ω) := by
    have h := (hμ _ hψ hψc).comp hu'
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact integral_eq_toReal_regMass (hur0 n).le hψ.measurable hψ0 (hXm _ (hur0 n) (hur1 n) ω)
  have hT : ∀ k : Fin m, MeasurePreserving (fun p : (Fin m → Ω) × ℝ => p.1 k)
      ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) P := fun k =>
    (measurePreserving_eval (fun _ : Fin m => P) k).comp measurePreserving_fst
  have hRk : ∀ k : Fin m, TendstoInMeasure ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v))
      (fun n p => (regMass X β (u n / r) ψ₀ (p.1 k)).toReal) atTop fun p => ∫ x, ψ₀ x ∂(μ (p.1 k)) :=
    fun k => hP0.comp_measurePreserving (hT k)
  obtain ⟨ns, hns, haeL⟩ := (tendstoInMeasure_pi hLk).exists_seq_tendsto_ae
  obtain ⟨ms, hms, haeR⟩ := ((tendstoInMeasure_pi hRk).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hwL : ∀ᵐ ω ∂P, Tendsto (fun k => fun i => (regMass X β (u (ns (ms k))) (pieceFun ψ₀ (z i) r) ω).toReal)
      atTop (𝓝 fun i => ∫ x, pieceFun ψ₀ (z i) r x ∂(μ ω)) :=
    haeL.mono fun ω h => h.comp hms.tendsto_atTop
  have hexp : ∀ (a : ℕ → ℝ) (A : ℝ), Tendsto a atTop (𝓝 A) →
      Tendsto (fun k => Real.exp (-(s * a k))) atTop (𝓝 (Real.exp (-(s * A)))) := fun a A h =>
    (Real.continuous_exp.tendsto _).comp ((h.const_mul s).neg)
  have hbd : ∀ x : ℝ, 0 ≤ x → ‖Real.exp (-(s * x))‖ ≤ 1 := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg hs hx)
  have hlimL : Tendsto (fun k => ∫ ω, Real.exp (-(s * ∑ i,
      (regMass X β (u (ns (ms k))) (pieceFun ψ₀ (z i) r) ω).toReal)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(s * ∑ i, ∫ x, pieceFun ψ₀ (z i) r x ∂(μ ω))) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const 1)
      (fun k => Eventually.of_forall fun ω => hbd _ (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)) ?_
    · exact (Real.measurable_exp.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_regMass (continuous_pieceFun hψ (z i) r).measurable
          (hX.field _ (hu0 _) (hu1 _)).measurable).ennreal_toReal)).neg)).aestronglyMeasurable
    · filter_upwards [hwL] with ω hω
      exact hexp _ _ (tendsto_finset_sum _ fun i _ => ((continuous_apply i).tendsto _).comp hω)
  have hlimR : Tendsto (fun k => ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) *
      ∑ i, (regMass X β (u (ns (ms k)) / r) ψ₀ (p.1 i)).toReal)))
      ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v))) atTop
      (𝓝 (∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ x ∂(μ (p.1 i)))))
        ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const 1)
      (fun k => Eventually.of_forall fun p => hbd _ (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg))) ?_
    · exact (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
        (Real.measurable_exp.comp (measurable_snd.sub_const _))).mul (Finset.measurable_sum _ fun i _ =>
        ((measurable_regMass hψ.measurable (hX.field _ (hur0 _) (hur1 _)).measurable).comp
          ((measurable_pi_apply i).comp measurable_fst)).ennreal_toReal))).neg)).aestronglyMeasurable
    · filter_upwards [haeR] with p hp
      exact hexp _ _ ((tendsto_finset_sum _ fun i _ => ((continuous_apply i).tendsto _).comp hp).const_mul _)
  exact le_of_tendsto_of_tendsto' hlimL hlimR fun k =>
    hmain m z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs (u (ns (ms k))) (hu0 _) (hur _) s hs v hv

end Limit

/-! ### The tent and the two-piece inequality -/

section Tent

variable {d : ℕ}

theorem bumpBall_zero_one_zero (x : EuclideanSpace ℝ (Fin d)) :
    bumpBall 0 1 0 x = min 1 (max 0 (1 - ‖x‖)) := by
  simp [bumpBall, dist_zero_right]

theorem pieceFun_bump_eq (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    pieceFun (bumpBall 0 1 0) z r x = min 1 (max 0 (1 - r⁻¹ * ‖x - z‖)) := by
  rw [pieceFun, bumpBall_zero_one_zero, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le]

theorem pieceFun_bump_ne_zero {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : pieceFun (bumpBall 0 1 0) z r x ≠ 0) : ‖x - z‖ < r := by
  rw [pieceFun_bump_eq z hr] at hx
  by_contra h
  have h1 : 1 ≤ r⁻¹ * ‖x - z‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hr]; linarith [not_lt.1 h]
  have : max 0 (1 - r⁻¹ * ‖x - z‖) = 0 := max_eq_left (by linarith)
  rw [this, min_eq_right zero_le_one] at hx
  exact hx rfl

theorem bumpBall_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : bumpBall 0 1 0 x ≠ 0) : ‖x‖ ≤ 1 := by
  have h := pieceFun_bump_ne_zero (z := 0) one_pos (x := x) (by
    rwa [pieceFun_bump_eq 0 one_pos, inv_one, one_mul, sub_zero, ← bumpBall_zero_one_zero])
  rw [sub_zero] at h; exact h.le

/-- **The two-piece inequality** (proof of Theorem L1B.5 (a)): with `r = 1/5`, `z₀ = 0`, `z₁ = (3/5) e`, `‖e‖ = 1`,
the two pieces of the tent `ψ₀ = (1 − |·|)₊` are dominated by `5 ψ₀`. -/
theorem pieceFun_bump_add_le {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    pieceFun (bumpBall 0 1 0) 0 (1 / 5) x + pieceFun (bumpBall 0 1 0) ((3 / 5 : ℝ) • e) (1 / 5) x ≤
      5 * bumpBall 0 1 0 x := by
  have h5 : (0 : ℝ) < 1 / 5 := by norm_num
  have hz : ‖(3 / 5 : ℝ) • e‖ = 3 / 5 := by rw [norm_smul, he]; norm_num
  have hle1 : ∀ a : ℝ, min 1 (max 0 a) ≤ 1 := fun a => min_le_left _ _
  have hnn : ∀ a : ℝ, 0 ≤ min 1 (max 0 a) := fun a => le_min zero_le_one (le_max_left _ _)
  have hge : ∀ a : ℝ, a ≤ 1 → a ≤ min 1 (max 0 a) := fun a ha => le_min ha (le_max_right _ _)
  rw [bumpBall_zero_one_zero]
  by_cases h0 : pieceFun (bumpBall 0 1 0) 0 (1 / 5) x = 0
  · by_cases h1 : pieceFun (bumpBall 0 1 0) ((3 / 5 : ℝ) • e) (1 / 5) x = 0
    · rw [h0, h1]; have := hnn (1 - ‖x‖); linarith
    · have hx1 := pieceFun_bump_ne_zero h5 h1
      have hx : ‖x‖ < 4 / 5 := by
        have := norm_sub_norm_le x ((3 / 5 : ℝ) • e)
        linarith
      rw [h0, zero_add]
      have := hge (1 - ‖x‖) (by linarith [norm_nonneg x])
      have := hle1 (1 - (1 / 5)⁻¹ * ‖x - (3 / 5 : ℝ) • e‖)
      rw [pieceFun_bump_eq _ h5]
      linarith
  · have hx0 := pieceFun_bump_ne_zero h5 h0
    rw [sub_zero] at hx0
    have h1 : pieceFun (bumpBall 0 1 0) ((3 / 5 : ℝ) • e) (1 / 5) x = 0 := by
      by_contra h1
      have hx1 := pieceFun_bump_ne_zero h5 h1
      have := norm_sub_le_norm_sub_add_norm_sub (0 : EuclideanSpace ℝ (Fin d)) x ((3 / 5 : ℝ) • e)
      rw [zero_sub, norm_neg, zero_sub, norm_neg] at this
      linarith
    rw [h1, add_zero]
    have := hge (1 - ‖x‖) (by linarith [norm_nonneg x])
    have := hle1 (1 - (1 / 5)⁻¹ * ‖x - 0‖)
    rw [pieceFun_bump_eq _ h5]
    linarith

end Tent

/-! ### Independence: the right-hand side as an integral of powers of the Laplace transform -/

section Indep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E_{P^m ⊗ N} exp(−a(w) Σ_i Y(ω_i)) = ∫ L(a(w))^m dN(w)`, `L` the Laplace transform of `Y`. -/
theorem integral_exp_neg_sum_pi_prod {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (m : ℕ)
    {N : Measure ℝ} [IsProbabilityMeasure N] {a : ℝ → ℝ} (ha : Measurable a) (ha0 : ∀ w, 0 ≤ a w) :
    ∫ p, Real.exp (-(a p.2 * ∑ i, Y (p.1 i))) ∂((Measure.pi fun _ : Fin m => P).prod N) =
      ∫ w, laplace P Y (a w) ^ m ∂N := by
  have hint : Integrable (fun p : (Fin m → Ω) × ℝ => Real.exp (-(a p.2 * ∑ i, Y (p.1 i))))
      ((Measure.pi fun _ : Fin m => P).prod N) := by
    refine Integrable.mono' (integrable_const 1) ?_ (Eventually.of_forall fun p => ?_)
    · exact (Real.measurable_exp.comp ((ha.comp measurable_snd).mul (Finset.measurable_sum _ fun i _ =>
        hY.comp ((measurable_pi_apply i).comp measurable_fst))).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg (ha0 _) (Finset.sum_nonneg fun i _ => hY0 _))
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : ∀ ω' : Fin m → Ω, Real.exp (-(a w * ∑ i, Y (ω' i))) = ∏ i, Real.exp (-(a w * Y (ω' i))) :=
    fun ω' => by rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun _ ω => Real.exp (-(a w * Y ω)))]
  simp [laplace]

end Indep

/-! ### The smoothing inequality (Theorem L1B.5 (a)) -/

section Smooth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

theorem integrable_exp_neg_of_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ a, 0 ≤ F a) : Integrable (fun a => Real.exp (-F a)) ν := by
  refine Integrable.mono' (integrable_const 1) (Real.measurable_exp.comp hF.neg).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.2 (hF0 a)

/-- **The smoothing inequality** (blueprint L1B, proof of Theorem L1B.5 (a), eq. (L1B-smoothing)) for
`Y = ∫ ψ₀ dµ`, `ψ₀ = (1 − |·|)₊`: `L(s) ≤ E[L(sV)²]`, `V = κ e^{G − v/2}`, `G ~ N(0, v)`. -/
theorem IsGMCLimitOf.smoothingIneq (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hβ : 0 < β)
    (hd : 1 ≤ d) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ v : ℝ≥0, 0 < v ∧ SmoothingIneq P (fun ω => ∫ x, bumpBall 0 1 0 x ∂(μ ω)) κ v := by
  obtain ⟨c₀, κ, hc₀, hκ, hlim⟩ := hμ.integral_exp_neg_pieces_le hX 1
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hz3 : ‖(3 / 5 : ℝ) • e‖ = 3 / 5 := by rw [norm_smul, he]; norm_num
  set z : Fin 2 → EuclideanSpace ℝ (Fin d) := ![0, (3 / 5 : ℝ) • e] with hz_def
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = (3 / 5 : ℝ) • e := rfl
  have hz : ∀ i, ‖z i‖ ≤ 1 := by
    intro i; fin_cases i
    · simp [hz0]
    · show ‖z 1‖ ≤ 1
      rw [hz1, hz3]; norm_num
  have hsep : ∀ i j, i ≠ j → 3 * (1 / 5 : ℝ) ≤ ‖z i - z j‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show 3 * (1 / 5 : ℝ) ≤ ‖z 0 - z 1‖
      rw [hz0, hz1, zero_sub, norm_neg, hz3]; norm_num
    · show 3 * (1 / 5 : ℝ) ≤ ‖z 1 - z 0‖
      rw [hz0, hz1, sub_zero, hz3]; norm_num
    · exact absurd rfl hij
  have hlog : 0 < β * Real.log (1 / (1 / 5 : ℝ)) + c₀ := by
    have : 0 < Real.log (1 / (1 / 5 : ℝ)) := Real.log_pos (by norm_num)
    positivity
  set v : ℝ≥0 := ⟨β * Real.log (1 / (1 / 5 : ℝ)) + c₀, hlog.le⟩ with hv_def
  have hψ := continuous_bumpBall (0 : EuclideanSpace ℝ (Fin d)) 1 0
  have hψc := hasCompactSupport_bumpBall (0 : EuclideanSpace ℝ (Fin d)) 1 0
  have hYm : Measurable fun ω => ∫ x, bumpBall 0 1 0 x ∂(μ ω) := measurable_integral_of_measurable hμm hlf hψ hψc
  have hY0 : ∀ ω, 0 ≤ ∫ x, bumpBall 0 1 0 x ∂(μ ω) := fun ω => integral_nonneg fun x => bumpBall_nonneg 0 1 0 x
  refine ⟨κ * (1 / 5) ^ d / 5, by positivity, v, by exact_mod_cast hlog, fun s hs => ?_⟩
  have h := hlim 2 z hz (1 / 5) (by norm_num) (by norm_num) hsep _ hψ hψc (bumpBall_nonneg 0 1 0)
    (fun u hu => bumpBall_ne_zero hu) (s / 5) (by positivity) v rfl
  have hpm : ∀ i, Measurable fun ω => ∫ x, pieceFun (bumpBall 0 1 0) (z i) (1 / 5) x ∂(μ ω) := fun i =>
    measurable_integral_of_measurable hμm hlf (continuous_pieceFun hψ _ _)
      (hasCompactSupport_pieceFun hψc _ (by norm_num))
  have hL : laplace P (fun ω => ∫ x, bumpBall 0 1 0 x ∂(μ ω)) s ≤
      ∫ ω, Real.exp (-(s / 5 * ∑ i, ∫ x, pieceFun (bumpBall 0 1 0) (z i) (1 / 5) x ∂(μ ω))) ∂P := by
    refine integral_mono (integrable_exp_neg_of_nonneg (measurable_const.mul hYm) fun ω => mul_nonneg hs (hY0 ω))
      (integrable_exp_neg_of_nonneg (measurable_const.mul (Finset.measurable_sum _ fun i _ => hpm i))
        fun ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          integral_nonneg fun x => bumpBall_nonneg 0 1 0 _)) fun ω => ?_
    have := hlf ω
    have hi : ∀ i, Integrable (pieceFun (bumpBall 0 1 0) (z i) (1 / 5)) (μ ω) := fun i =>
      integrable_of_cc (continuous_pieceFun hψ _ _) (hasCompactSupport_pieceFun hψc _ (by norm_num))
    have hS : ∑ i, ∫ x, pieceFun (bumpBall 0 1 0) (z i) (1 / 5) x ∂(μ ω) ≤ 5 * ∫ x, bumpBall 0 1 0 x ∂(μ ω) := by
      rw [Fin.sum_univ_two, ← integral_add (hi 0) (hi 1), ← integral_const_mul]
      refine integral_mono ((hi 0).add (hi 1)) ((integrable_of_cc hψ hψc).const_mul 5) fun x => ?_
      simp only [hz0, hz1]
      exact pieceFun_bump_add_le he x
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc s / 5 * ∑ i, ∫ x, pieceFun (bumpBall 0 1 0) (z i) (1 / 5) x ∂(μ ω)
        ≤ s / 5 * (5 * ∫ x, bumpBall 0 1 0 x ∂(μ ω)) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = s * ∫ x, bumpBall 0 1 0 x ∂(μ ω) := by ring
  have hR := integral_exp_neg_sum_pi_prod (P := P) hYm hY0 2 (N := gaussianReal 0 v)
    (a := fun w => s * (κ * (1 / 5) ^ d / 5 * Real.exp (w - v / 2)))
    (measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_id.sub_const _))))
    (fun w => mul_nonneg hs (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine hL.trans (h.trans (le_of_eq ?_))
  rw [← hR]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  congr 2
  ring

end Smooth

/-! ### Negative moments: the unit tent and every ball (Theorem L1B.5 (a), (b)) -/

section Balls

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

theorem ennreal_rpow_neg_anti {x y : ℝ≥0∞} (hxy : x ≤ y) {q : ℝ} (hq : 0 ≤ q) : y ^ (-q) ≤ x ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy hq)

/-- **Theorem L1B.5 (a)** for the unit tent: `E (∫ ψ₀ dµ)^{−q} < ∞` for every `q > 0`, given `P(∫ ψ₀ dµ > 0) > 0`. -/
theorem IsGMCLimitOf.lintegral_bump_rpow_neg_lt_top (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β)
    (hβ : 0 < β) (hd : 1 ≤ d) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ)
    (hpos : 0 < P {ω | 0 < ∫ x, bumpBall 0 1 0 x ∂(μ ω)}) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ ω)) ^ (-q) ∂P < ⊤ := by
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  obtain ⟨κ, hκ, v, hv, hsm⟩ := hμ.smoothingIneq hX hβ hd hlf hμm
  exact lintegral_rpow_neg_lt_top_of_smoothing
    (measurable_integral_of_measurable hμm hlf (continuous_bumpBall 0 1 0) (hasCompactSupport_bumpBall 0 1 0))
    (fun ω => integral_nonneg fun x => bumpBall_nonneg 0 1 0 x) hpos hκ hv hsm hq

/-- `E e^{−q(G − v/2)} < ∞` for `G ~ N(0, v)`, in `[0, ∞]`. -/
theorem lintegral_ofReal_exp_rpow_neg_gaussian_lt_top (v : ℝ≥0) (q : ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q) ∂(gaussianReal 0 v) < ⊤ := by
  have e : ∀ w : ℝ, ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q) =
      ENNReal.ofReal (Real.exp (q * v / 2) * Real.exp (-q * w)) := fun w => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  exact ((integrable_exp_mul_gaussianReal (-q)).const_mul _).lintegral_lt_top

/-- **Theorem L1B.5 (b) (finiteness)**: `E µ(B(z,ρ))^{−q} < ∞` for every ball and every `q > 0`, given
`P(∫ ψ₀ dµ > 0) > 0` (one piece of Lemma L1B.2 in Laplace form, then the Gamma identity). -/
theorem IsGMCLimitOf.lintegral_ball_rpow_neg_lt_top (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β)
    (hβ : 0 < β) (hd : 1 ≤ d) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ)
    (hpos : 0 < P {ω | 0 < ∫ x, bumpBall 0 1 0 x ∂(μ ω)}) {q : ℝ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) : ∫⁻ ω, μ ω (ball z ρ) ^ (-q) ∂P < ⊤ := by
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  set ρ' := min ρ 1 with hρ'_def
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  obtain ⟨c₀, κ, hc₀, hκ, hlim⟩ := hμ.integral_exp_neg_pieces_le hX ‖z‖
  have hlog : 0 ≤ β * Real.log (1 / ρ') + c₀ :=
    add_nonneg (mul_nonneg hβ.le (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hρ').2 hρ'1))) hc₀
  set v : ℝ≥0 := ⟨β * Real.log (1 / ρ') + c₀, hlog⟩ with hv_def
  have hψ := continuous_bumpBall (0 : EuclideanSpace ℝ (Fin d)) 1 0
  have hψc := hasCompactSupport_bumpBall (0 : EuclideanSpace ℝ (Fin d)) 1 0
  have hYm : Measurable fun ω => ∫ x, bumpBall 0 1 0 x ∂(μ ω) := measurable_integral_of_measurable hμm hlf hψ hψc
  have hY0 : ∀ ω, 0 ≤ ∫ x, bumpBall 0 1 0 x ∂(μ ω) := fun ω => integral_nonneg fun x => bumpBall_nonneg 0 1 0 x
  have hUm : Measurable fun ω => ∫ x, pieceFun (bumpBall 0 1 0) z ρ' x ∂(μ ω) :=
    measurable_integral_of_measurable hμm hlf (continuous_pieceFun hψ _ _) (hasCompactSupport_pieceFun hψc _ hρ')
  have hU0 : ∀ ω, 0 ≤ ∫ x, pieceFun (bumpBall 0 1 0) z ρ' x ∂(μ ω) := fun ω =>
    integral_nonneg fun x => bumpBall_nonneg 0 1 0 _
  -- the comparison variable on `P^{Fin 1} ⊗ N(0, v)`
  set U' : (Fin 1 → Ω) × ℝ → ℝ := fun p => κ * ρ' ^ d * Real.exp (p.2 - v / 2) * ∫ x, bumpBall 0 1 0 x ∂(μ (p.1 0))
    with hU'_def
  have hU'm : Measurable U' := ((measurable_const.mul (Real.measurable_exp.comp (measurable_snd.sub_const _))).mul
    (hYm.comp ((measurable_pi_apply 0).comp measurable_fst)))
  have hU'0 : ∀ p, 0 ≤ U' p := fun p => mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hY0 _)
  have hlap : ∀ s : ℝ, 0 < s → ∫ ω, Real.exp (-(s * ∫ x, pieceFun (bumpBall 0 1 0) z ρ' x ∂(μ ω))) ∂P ≤
      ∫ p, Real.exp (-(s * U' p)) ∂((Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v)) := by
    intro s hs
    have h := hlim 1 (fun _ => z) (fun _ => le_rfl) ρ' hρ' hρ'1 (fun i j hij => absurd (Subsingleton.elim i j) hij)
      _ hψ hψc (bumpBall_nonneg 0 1 0) (fun u hu => bumpBall_ne_zero hu) s hs.le v rfl
    simpa [Fin.sum_univ_one, hU'_def] using h
  have hG := lintegral_rpow_neg_le_of_laplace hUm.aemeasurable hU'm.aemeasurable (Eventually.of_forall hU0)
    (Eventually.of_forall hU'0) hlap hq
  -- the right side is finite
  have hfin : ∫⁻ p, ENNReal.ofReal (U' p) ^ (-q) ∂((Measure.pi fun _ : Fin 1 => P).prod (gaussianReal 0 v)) < ⊤ := by
    have e : ∀ p : (Fin 1 → Ω) × ℝ, ENNReal.ofReal (U' p) ^ (-q) = ENNReal.ofReal (κ * ρ' ^ d) ^ (-q) *
        (ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ (p.1 0))) ^ (-q) *
          ENNReal.ofReal (Real.exp (p.2 - v / 2)) ^ (-q)) := fun p => by
      simp only [hU'_def]
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.exp_pos _).le),
        ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      ring
    simp_rw [e]
    have hm1 : Measurable fun ω' : Fin 1 → Ω => ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ (ω' 0))) ^ (-q) :=
      (hYm.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const _
    have hm2 : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q) :=
      (Real.measurable_exp.comp (measurable_id.sub_const _)).ennreal_ofReal.pow_const _
    have hm12 : Measurable fun p : (Fin 1 → Ω) × ℝ =>
        ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ (p.1 0))) ^ (-q) * ENNReal.ofReal (Real.exp (p.2 - v / 2)) ^ (-q) :=
      (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
    rw [lintegral_const_mul _ hm12, lintegral_prod_mul (f := fun ω' : Fin 1 → Ω =>
      ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ (ω' 0))) ^ (-q))
      (g := fun w : ℝ => ENNReal.ofReal (Real.exp (w - v / 2)) ^ (-q)) hm1.aemeasurable hm2.aemeasurable]
    have hK : ENNReal.ofReal (κ * ρ' ^ d) ^ (-q) < ⊤ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_lt_top.2 (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top)
    refine ENNReal.mul_lt_top hK (ENNReal.mul_lt_top ?_ (lintegral_ofReal_exp_rpow_neg_gaussian_lt_top v q))
    have hpres := measurePreserving_eval (fun _ : Fin 1 => P) 0
    rw [hpres.lintegral_comp (f := fun ω => ENNReal.ofReal (∫ x, bumpBall 0 1 0 x ∂(μ ω)) ^ (-q))
      (hYm.ennreal_ofReal.pow_const _)]
    exact hμ.lintegral_bump_rpow_neg_lt_top hX hβ hd hlf hμm hpos hq
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hG.trans_lt hfin)
  -- `µ(B(z,ρ)) ≥ ∫ ψ₀((·−z)/ρ') dµ`
  refine ennreal_rpow_neg_anti ?_ hq.le
  refine (ofReal_integral_le_lintegral (Eventually.of_forall fun x => bumpBall_nonneg 0 1 0 _)).trans ?_
  calc ∫⁻ x, ENNReal.ofReal (pieceFun (bumpBall 0 1 0) z ρ' x) ∂(μ ω)
      ≤ ∫⁻ x, (ball z ρ).indicator 1 x ∂(μ ω) := lintegral_mono fun x => by
        by_cases hx : pieceFun (bumpBall 0 1 0) z ρ' x = 0
        · rw [hx, ENNReal.ofReal_zero]; exact zero_le
        · have hb : x ∈ ball z ρ := by
            have := pieceFun_bump_ne_zero hρ' hx
            rw [mem_ball, dist_eq_norm]; exact this.trans_le (min_le_left _ _)
          rw [indicator_of_mem hb, Pi.one_apply, ENNReal.ofReal_le_one, pieceFun, bumpBall_zero_one_zero]
          exact min_le_left _ _
    _ = μ ω (ball z ρ) := lintegral_indicator_one measurableSet_ball

end Balls

/-! ### The canonical GMC: `NegMomentGMC d α` -/

section Canon

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem pos_measure_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hae : ∀ᵐ ω ∂P, 0 < Y ω) : 0 < P {ω | 0 < Y ω} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ᵐ ω ∂P, ω ∉ {ω | 0 < Y ω} := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ ω ∂P, False := (hae.and h1).mono fun ω h => h.2 h.1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact IsProbabilityMeasure.ne_zero P h2

theorem integral_bumpBall_pos {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hμ : 0 < μ (ball 0 1)) : 0 < ∫ x, bumpBall 0 1 0 x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (bumpBall_nonneg 0 1 0)
    (integrable_of_cc (continuous_bumpBall 0 1 0) (hasCompactSupport_bumpBall 0 1 0))]
  refine hμ.trans_le (measure_mono fun x hx => ?_)
  rw [mem_ball, dist_zero_right] at hx
  rw [Function.mem_support, bumpBall_zero_one_zero]
  exact (lt_min one_pos (lt_max_of_lt_right (by linarith))).ne'

/-- **Theorem L1B.5 (a)–(b) for the canonical GMC** (MOM's named statement `NegMomentGMC d α`, GMC-13):
for every normalized LGF, every ball and every `q > 0`, `E Ψ_α(h)(B(z,r))^{−q} < ∞`. For `d ≥ 2`, `α ≠ 0`, given
GMC2B's `L¹`-phase input when `α² ≥ d`. -/
theorem negMomentGMC (hd : 2 ≤ d) {α : ℝ} (hα : α ≠ 0) (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) :
    NegMomentGMC d α := by
  intro Ω _ P _ h hh q hq z r hr
  obtain ⟨hgmc, hlf⟩ := (momGMCFacts hd hL1).2 P h hh
  have hX := isLogCorrFamily_sphereAvg (momFieldFacts hd) hh α
  have hμ := isGMCLimitOf_canonGMC hgmc
  have hμm : Measurable fun ω => canonGMC α (h ω) := (measurable_canonGMC' α).comp hh.1.measurable
  have hβ : 0 < α ^ 2 := by positivity
  have hfs := canonFullSupportInput_of_subcritical hd hL1 hh
  have hpos : 0 < P {ω | 0 < ∫ x, bumpBall 0 1 0 x ∂(canonGMC α (h ω))} := by
    refine pos_measure_of_ae_pos (hfs.mono fun ω hω => ?_)
    have := hlf ω
    exact integral_bumpBall_pos (hω _ isOpen_ball ⟨0, mem_ball_self one_pos⟩)
  exact hμ.lintegral_ball_rpow_neg_lt_top hX hβ (by omega) hlf hμm hpos hq z hr

/-- `NegMomentGMC d α` in the `L²` phase `α² < d`, with no input. -/
theorem negMomentGMC_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ≠ 0) (hαd : α ^ 2 < d) : NegMomentGMC d α :=
  negMomentGMC hd hα fun h => absurd h (not_le.2 hαd)

end Canon

end LBMHigherDim
