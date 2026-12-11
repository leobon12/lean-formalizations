import LBMHigherDim.Brownian.StrongMarkov
import LBMHigherDim.PCAF.Killed
import LBMHigherDim.Coupling.Time
import LBMHigherDim.GMC.Moments.Smoothing

/-!
# Block SPEC, part 2: a Gaussian tail for the exit time of a small ball (blueprint L3, Lemma 5.20, Step 2)

`P_0(τ_R ≤ u) ≤ 4d e^{−R²/(8du)}` (`SpecEst.bm_zero_exitBall_le`), by the strong Markov property at `τ_R` (landed,
`lintegral_bm_strongMarkov`) — if `|B_u| < R/2` the path moves by more than `R/2` after `τ_R` — and the Gaussian tail of
each coordinate (`gaussianReal_Iic_neg_le`, block MOM). Lemma 5.20 needs only `∫_0^1 P_0(A^c_{t/2}) t^{−d/2} dt < ∞`
with `A_u = {[B]_u ⊂ B(0,u^{1/2−δ})}`; this is a DEVIATION from the blueprint's reflection-principle bound (same use).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.SpecEst

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `τ_R` is an `𝓕⁺`-stopping time. -/
theorem isStoppingTime_exitBall' (R : ℝ) : IsStoppingTime (pathFiltPlus d) (exitBall R) := by
  rw [isStoppingTime_pathFiltPlus_iff]
  intro t
  have h := (PCAF.measurableSet_lt_exitBall (d := d) R t).compl
  have heq : {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω}ᶜ = {ω | exitBall R ω ≤ t} := by ext; simp
  rw [heq] at h
  exact pathSigma_le_pathSigmaPlus d t _ h

/-- Gaussian tail of a coordinate: `P_0(a ≤ |B^i_s|) ≤ 2 e^{−a²/(2s)}`. -/
theorem bm_zero_coord_tail (i : Fin d) {s : ℝ≥0} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a) :
    bm (0 : Euc d) {ω | a ≤ |(ω s) i|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * s)))) := by
  have hB := (isBrownian_euclideanWienerLaw d).1 i
  have hlaw := hB.toIsPreBrownianReal.hasLaw_eval s
  have hmeasX : Measurable fun ω : BrownianPath d => (ω s) i :=
    (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_eval_path s))
  rw [bm_zero_eq]
  have hset : {ω : BrownianPath d | a ≤ |(ω s) i|} =
      (fun ω : BrownianPath d => (ω s) i) ⁻¹' (Iic (-a) ∪ Ici a) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici]
    constructor
    · intro h
      rcases le_abs'.mp h with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact le_abs'.mpr (Or.inl (by linarith))
      · exact le_abs'.mpr (Or.inr h1)
  rw [hset, ← Measure.map_apply hmeasX (measurableSet_Iic.union measurableSet_Ici), hlaw.map_eq]
  have hsym : gaussianReal 0 s (Ici a) = gaussianReal 0 s (Iic (-a)) := by
    have := congrArg (fun μ : Measure ℝ => μ (Ici a)) (gaussianReal_map_neg (μ := 0) (v := s))
    simp only [neg_zero] at this
    rw [← this, Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1
    ext y; simp
  have hv : (0 : ℝ≥0) < s := hs
  have hle : gaussianReal 0 s (Iic (-a)) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * s)))) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (gaussianReal_Iic_neg_le hv ha)
  calc gaussianReal 0 s (Iic (-a) ∪ Ici a) ≤ gaussianReal 0 s (Iic (-a)) + gaussianReal 0 s (Ici a) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * s)))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * s)))) := by
        rw [hsym]; exact add_le_add hle hle
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * s)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- If every coordinate of `x` is `< c/√d` in absolute value (`d ≥ 1`), then `‖x‖ < c`. -/
theorem norm_lt_of_forall_abs_lt (hd : 1 ≤ d) (x : Euc d) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, |x i| < c / Real.sqrt d) : ‖x‖ < c := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖x i‖ ^ 2 < ∑ _i : Fin d, (c / Real.sqrt d) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
    rw [Real.norm_eq_abs]
    exact pow_lt_pow_left₀ (h i) (abs_nonneg _) two_ne_zero
  have hval : ∑ _i : Fin d, (c / Real.sqrt d) ^ 2 = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hd'.le]
    field_simp
  rw [hval] at hsum
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) < Real.sqrt (c ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
    _ = c := Real.sqrt_sq hc.le

/-- Gaussian tail of the norm: `P_0(b ≤ ‖B_s‖) ≤ 2d e^{−b²/(2ds)}` (`d ≥ 1`, `b > 0`). -/
theorem bm_zero_norm_tail (hd : 1 ≤ d) {s : ℝ≥0} (hs : 0 < s) {b : ℝ} (hb : 0 < b) :
    bm (0 : Euc d) {ω | b ≤ ‖ω s‖} ≤ ENNReal.ofReal (2 * d * Real.exp (-(b ^ 2 / (2 * d * s)))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : {ω : BrownianPath d | b ≤ ‖ω s‖} ⊆ ⋃ i : Fin d, {ω | b / Real.sqrt d ≤ |(ω s) i|} := by
    intro ω hω
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hn
    exact absurd hω (not_le.mpr (norm_lt_of_forall_abs_lt hd (ω s) hb hn))
  have hterm : ∀ i : Fin d, bm (0 : Euc d) {ω | b / Real.sqrt d ≤ |(ω s) i|} ≤
      ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * d * s)))) := fun i => by
    refine (bm_zero_coord_tail i hs (by positivity)).trans (le_of_eq ?_)
    congr 3
    rw [div_pow, Real.sq_sqrt hd'.le]
    field_simp
  calc bm (0 : Euc d) {ω | b ≤ ‖ω s‖} ≤ ∑ i : Fin d, bm (0 : Euc d) {ω | b / Real.sqrt d ≤ |(ω s) i|} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * d * s)))) := Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal (2 * d * Real.exp (-(b ^ 2 / (2 * d * s)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-- `P_z(b ≤ ‖B_s − B_0‖) = P_0(b ≤ ‖B_s‖)` (translation invariance). -/
theorem bm_norm_sub_eq (z : Euc d) (s : ℝ≥0) (b : ℝ) :
    bm z {ω | b ≤ ‖ω s - ω 0‖} = bm (0 : Euc d) {ω | b ≤ ‖ω s‖} := by
  have hm1 : MeasurableSet {ω : BrownianPath d | b ≤ ‖ω s - ω 0‖} :=
    measurableSet_le measurable_const ((measurable_eval_path s).sub (measurable_eval_path 0)).norm
  have hm2 : MeasurableSet {ω : BrownianPath d | b ≤ ‖ω s‖} :=
    measurableSet_le measurable_const (measurable_eval_path s).norm
  rw [bm, Measure.map_apply (measurable_startShift z) hm1, bm_zero_eq]
  refine measure_congr ?_
  filter_upwards [ae_wiener_eval_zero] with w hw
  change (b ≤ ‖(z + w s) - (z + w 0)‖) = (b ≤ ‖w s‖)
  rw [hw, add_sub_add_left_eq_sub, sub_zero]

/-- **Exit tail** (blueprint L3, Lemma 5.20, Step 2): `P_0(τ_R ≤ u) ≤ 4d e^{−R²/(8du)}` for `R, u > 0`, `d ≥ 1`. -/
theorem bm_zero_exitBall_le (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) {u : ℝ≥0} (hu : 0 < u) :
    bm (0 : Euc d) {ω | exitBall R ω ≤ u} ≤ ENNReal.ofReal (4 * d * Real.exp (-(R ^ 2 / (8 * d * u)))) := by
  set τ : BrownianPath d → ℝ≥0∞ := exitBall R with hτdef
  have hτ : IsStoppingTime (pathFiltPlus d) τ := isStoppingTime_exitBall' R
  set b : ℝ := R / 2 with hb
  have hb0 : 0 < b := by positivity
  set K : ℝ := 2 * d * Real.exp (-(b ^ 2 / (2 * d * u))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKR : 4 * d * Real.exp (-(R ^ 2 / (8 * d * u))) = 2 * K := by
    rw [hK, hb]; ring_nf
  -- the future functional
  set S : ℝ≥0 → Set (BrownianPath d) := fun s => {ω' | b ≤ ‖ω' s - ω' 0‖} with hS
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    measurableSet_le measurable_const ((measurable_eval_path s).sub (measurable_eval_path 0)).norm
  set G : ℝ≥0∞ × BrownianPath d → ℝ≥0∞ := fun p =>
    {p : ℝ≥0∞ × BrownianPath d | p.1 ≤ u ∧ b ≤ ‖p.2 (u - p.1.toNNReal) - p.2 0‖}.indicator (fun _ => 1) p with hG
  have hGm : Measurable G := by
    refine measurable_const.indicator (measurableSet_le measurable_fst measurable_const |>.inter ?_)
    have hev : Measurable fun p : ℝ≥0∞ × BrownianPath d => p.2 (u - p.1.toNNReal) := by
      have heval : Measurable (fun q : BrownianPath d × ℝ≥0 => q.1 q.2) := by fun_prop
      exact heval.comp (measurable_snd.prodMk (measurable_const.sub (ENNReal.measurable_toNNReal.comp measurable_fst)))
    exact measurableSet_le measurable_const (hev.sub ((measurable_eval_path 0).comp measurable_snd)).norm
  -- the inner expectation
  have hinner : ∀ (a : ℝ≥0∞) (z : Euc d), ∫⁻ ω', G (a, ω') ∂(bm z) ≤ ENNReal.ofReal K := by
    intro a z
    by_cases ha : a ≤ u
    · have hset : ∀ ω' : BrownianPath d, G (a, ω') = (S (u - a.toNNReal)).indicator (fun _ => 1) ω' := by
        intro ω'; simp only [hG, hS, indicator, mem_ofPred_eq, ha, true_and]
      simp_rw [hset]
      rw [lintegral_indicator_const (hSm _), one_mul, hS]
      simp only
      rw [bm_norm_sub_eq]
      set s := u - a.toNNReal
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs | hs
      · rw [← hs]
        have : bm (0 : Euc d) {ω | b ≤ ‖ω 0‖} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [ae_bm_eval_zero (0 : Euc d)] with ω hω
          simp [hω, hb0]
        rw [this]; exact bot_le
      · refine (bm_zero_norm_tail hd hs hb0).trans (ENNReal.ofReal_le_ofReal ?_)
        have hsu : (s : ℝ) ≤ u := by exact_mod_cast (tsub_le_self : u - a.toNNReal ≤ u)
        have hs' : (0 : ℝ) < s := by exact_mod_cast hs
        have hd' : (0 : ℝ) < d := by exact_mod_cast hd
        rw [hK]
        gcongr
    · have : ∀ ω' : BrownianPath d, G (a, ω') = 0 := fun ω' => by simp [hG, indicator, ha]
      simp [this]
  -- the pathwise covering of `{τ ≤ u}`
  have hcover : ∀ ω : BrownianPath d, {ω | τ ω ≤ u}.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      {ω | b ≤ ‖ω u‖}.indicator (fun _ => 1) ω +
        {ω | τ ω < ⊤}.indicator (fun ω => G (τ ω, shiftPath (τ ω).toNNReal ω)) ω := by
    intro ω
    by_cases hτu : τ ω ≤ u
    · rw [indicator_of_mem (show ω ∈ {ω | τ ω ≤ u} from hτu)]
      by_cases h1 : b ≤ ‖ω u‖
      · rw [indicator_of_mem (show ω ∈ {ω : BrownianPath d | b ≤ ‖ω u‖} from h1)]
        exact le_self_add
      · have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτu
        have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr hfin
        set a := (τ ω).toNNReal with ha
        have hau : a ≤ u := by
          rw [ha]; simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hτu
        have hR' : R ≤ ‖ω a‖ := by
          have := PCAF.exitBall_not_mem hfin
          simpa [mem_ball_zero_iff] using this
        have hsh1 : (shiftPath a ω) (u - a) = ω u := by rw [shiftPath_apply, add_tsub_cancel_of_le hau]
        have hsh0 : (shiftPath a ω) 0 = ω a := by rw [shiftPath_apply, add_zero]
        have hGval : G (τ ω, shiftPath a ω) = 1 := by
          simp only [hG]
          rw [indicator_of_mem]
          refine ⟨hτu, ?_⟩
          rw [← ha, hsh1, hsh0, norm_sub_rev]
          have := norm_sub_norm_le (ω a) (ω u)
          push Not at h1
          linarith
        rw [indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt), hGval]
        exact le_add_self
    · rw [indicator_of_notMem (show ω ∉ {ω | τ ω ≤ u} from hτu)]; exact bot_le
  have hτm : Measurable τ := hτ.measurable'
  have hm1 : MeasurableSet {ω : BrownianPath d | τ ω ≤ u} := measurableSet_le hτm measurable_const
  have hm2 : MeasurableSet {ω : BrownianPath d | b ≤ ‖ω u‖} :=
    measurableSet_le measurable_const (measurable_eval_path u).norm
  have hm3 : MeasurableSet {ω : BrownianPath d | τ ω < ⊤} := measurableSet_lt hτm measurable_const
  have hSM := lintegral_bm_strongMarkov (0 : Euc d) hτ (hist := τ) hτ.measurable hGm
  calc bm (0 : Euc d) {ω | exitBall R ω ≤ u}
      = ∫⁻ ω, {ω | τ ω ≤ u}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(bm 0) := by
        rw [lintegral_indicator_const hm1, one_mul]
    _ ≤ ∫⁻ ω, ({ω | b ≤ ‖ω u‖}.indicator (fun _ => 1) ω +
          {ω | τ ω < ⊤}.indicator (fun ω => G (τ ω, shiftPath (τ ω).toNNReal ω)) ω) ∂(bm 0) :=
        lintegral_mono hcover
    _ = bm (0 : Euc d) {ω | b ≤ ‖ω u‖} +
          ∫⁻ ω in {ω | τ ω < ⊤}, G (τ ω, shiftPath (τ ω).toNNReal ω) ∂(bm 0) := by
        rw [lintegral_add_left (measurable_const.indicator hm2), lintegral_indicator_const hm2, one_mul,
          lintegral_indicator hm3]
    _ = bm (0 : Euc d) {ω | b ≤ ‖ω u‖} +
          ∫⁻ ω in {ω | τ ω < ⊤}, ∫⁻ ω', G (τ ω, ω') ∂(bm (ω (τ ω).toNNReal)) ∂(bm 0) := by rw [hSM]
    _ ≤ ENNReal.ofReal K + ∫⁻ _ in {ω | τ ω < ⊤}, ENNReal.ofReal K ∂(bm 0) := by
        refine add_le_add (bm_zero_norm_tail hd hu hb0) (setLIntegral_mono measurable_const fun ω _ => hinner _ _)
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal K := by
        refine add_le_add le_rfl ?_
        rw [setLIntegral_const]
        exact (mul_le_of_le_one_right' prob_le_one).trans (le_of_eq rfl)
    _ = ENNReal.ofReal (4 * d * Real.exp (-(R ^ 2 / (8 * d * u)))) := by
        rw [hKR, ← ENNReal.ofReal_add hK0 hK0, two_mul]

end LBMHigherDim.SpecEst
