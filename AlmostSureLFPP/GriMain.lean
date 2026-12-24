import AlmostSureLFPP.GriRatio
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.LczReg
import AlmostSureLFPP.SkelB5

/-!
# Step B10: local comparison of all curves, all real cutoffs

`onGrid`: the rate (`StRatec`) for the worlds `W'_i` of J20g, Borel-Cantelli along `n^{-A}` and `P ≪ P'_i` give, almost surely, the comparison of geodesics on the grids for all weights `f_i` at once; `ratio` and J13/J14 bound the oscillation between the grid points. `det` does the rest.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Gri
open Skel
variable {d : ℕ}

/-- a rate in the depth is summable along a grid `n^{-A}`, `γA = 2` -/
theorem ae_grid {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Set Ω} {γ v₁ : ℝ} (hγ : 0 < γ) (h : ∀ v ≥ v₁, P (B v) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v)))) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ B (2 / γ * Real.logb 2 n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_depth (div_pos two_pos hγ)).eventually (eventually_ge_atTop v₁)).and (eventually_ge_atTop 1))
  have h1 : ∀ n : ℕ, P (if N ≤ n then B (2 / γ * Real.logb 2 n) else ∅) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := fun n => by
    split_ifs with hn
    · refine (h _ (hN n hn).1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have h2 : (0 : ℝ) < n := by exact_mod_cast (hN n hn).2
      rw [show -(γ * (2 / γ * Real.logb 2 n)) = Real.logb 2 n * -2 by field_simp, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h2, Real.rpow_neg h2.le, one_div]
      norm_cast
    · simp
  have h2 : ∑' n : ℕ, P (if N ≤ n then B (2 / γ * Real.logb 2 n) else ∅) ≠ ∞ := by
    refine ((ENNReal.tsum_le_tsum h1).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_one_div_nat_pow.2 one_lt_two)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem h2] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n h3 h4
  rwa [ite_eq_left h4] at h3

variable [NeZero d]

/-- the conclusion of `StRatec` for one limit metric `D` -/
def RateAt (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ∀ u : ℝ, 0 < u → ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ v₁ : ℝ, ∀ v ≥ v₁, P (W.badGeo o ψ a D v R M u ((2 : ℝ) ^ (-(α * v)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v)))

/-- **the grids**, almost surely for all weights at once -/
theorem onGrid (hd : 2 ≤ d) {k : Option (NoiseKernel d)} {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d k f) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hR : RateAt ψ D) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : World (d := d) P) (hk : W.ker = k) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω)) :
    ∃ (c : ℕ → ℝ) (g : ℕ → Scale → C(Space d, ℝ)), (∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |g i ε x - f i x| ≤ η) ∧ ∀ᵐ ω ∂P, OnGrid ψ (W.M D ω) (fun ε => nfld ψ (a ε) (W.cut o ε ω)) f c g := by
  have hψ := Dir.pos_of_isLQGMetric hD
  choose c fc hr hw using hf.girs
  have h0 : 0 < 1 + max ρ₀ 0 := by positivity
  refine ⟨c, fun i => fc i o, fun i η hη => ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hr i η hη
    filter_upwards [Dir.eventually_small (div_pos hδ h0)] with ε hε
    exact h o (max ρ₀ 0) (le_max_right _ _) (Dir.adm_supp ho) ε ((le_div_iff₀ h0).1 hε)
  simp only [OnGrid]
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun k' => ae_all_iff.2 fun m => ae_all_iff.2 fun M => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Eventually.of_forall fun ω h => absurd h (by omega)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Eventually.of_forall fun ω _ h => absurd h (by omega)
  obtain ⟨P', _, W', -, hPP, hk', he⟩ := hw i P W hk
  -- the second world has the same convergence and the same admissible cutoffs
  have ho' : W'.Adm o ρ₀ := by
    have hkk : W'.ker = W.ker := hk'.trans hk.symm
    cases W <;> cases W' <;> cases o <;> first | exact ho | exact absurd hkk (by simp [World.ker])
  have H' : ConvP P' ψ a (W'.cut o) fun ω => D (W'.h ω) := fun ε hε => by
    obtain ⟨s, hs, h1⟩ := H ε hε
    refine ⟨s, hs, ?_⟩
    have h2 := Dir.world_epi hd hD W W' (hk'.trans hk.symm) o (Dir.adm_ne ho) (a := fun n => ENNReal.ofReal (a (ε (s n)))) (fun n => (ENNReal.ofReal_pos.2 (ha _)).ne') (fun _ => ENNReal.ofReal_ne_top) (fun n => ε (s n))
      (by simpa only [ENNReal.ofReal_inv_of_pos (ha _)] using h1)
    simpa only [ENNReal.ofReal_inv_of_pos (ha _)] using h2
  obtain ⟨α, γ, hα, hγ, h1⟩ := hR P' W' o ρ₀ ho' a ha H' (1 / ((k' : ℝ) + 1)) (by positivity)
  obtain ⟨v₁, h2⟩ := h1 m M (by exact_mod_cast hm) (by exact_mod_cast hM)
  have hA : 0 < 2 / γ := div_pos two_pos hγ
  filter_upwards [he, Dir.ae_weyl hD W.isNormalizedLGF, Nog.ae_regular P hD W.isNormalizedLGF, hPP.ae_le (ae_grid hγ h2), gridOsc (Osc.main_a d) (Shj.main d) hd W o ho hA] with ω h3 h4 h5 h6 h7 _ _
  have eM : W'.M D ω = Wt ψ (W.M D ω) (f i - kst (c i)) := by
    have : ∀ p, W'.M D ω p = Wt ψ (W.M D ω) (f i - kst (c i)) p := fun p => by
      change D (W'.h ω) p = _
      rw [h3.1, h4]
      exact (Lcz.W_apply (D (W.h ω)) h5 _ p).symm
    exact ExtMetric.ext this
  refine ⟨2 / γ, fun n => (2 : ℝ) ^ (-(α * (2 / γ * Real.logb 2 n))), hA, fun n => (Real.rpow_pos_of_pos two_pos _).le, ?_, ?_, fun R η hη => ?_⟩
  · exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp ((tendsto_depth hA).const_mul_atTop hα))
  · filter_upwards [h6, (tendsto_gr hA).eventually (Dir.eventually_small one_pos)] with n h8 h9
    have eT : W'.T o ψ a (2 / γ * Real.logb 2 n) ω = pathMet ψ (nfld ψ (a (gr (2 / γ) n)) (W.cut o (gr (2 / γ) n) ω) + (fc i o (gr (2 / γ) n) - kst (c i))) := by
      change pathMet ψ (nfld ψ (a (gr (2 / γ) n)) (W'.cut o (gr (2 / γ) n) ω)) = _
      rw [h3.2 o ρ₀ ho _ h9]
      congr 1
      unfold nfld; abel
    have h10 := not_not.1 h8
    rw [eM, eT] at h10
    exact h10
  · filter_upwards [h7 R (η / 2) (by positivity), ratio hd hψ hD P W ho ha H hA (η := ψ * (η / 2)) (by positivity)] with n h8 h9 ε ε' hε hε' x hx
    have h10 := h8 ε ε' hε hε' x hx
    have h11 := h9 ε ε' hε hε'
    have h12 : |Real.log (a ε) / ψ - Real.log (a ε') / ψ| ≤ η / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hψ, div_le_iff₀ hψ]; linarith
    change |(W.cut o ε ω x - Real.log (a ε) / ψ) - (W.cut o ε' ω x - Real.log (a ε') / ψ)| ≤ η
    rw [abs_le] at h10 h12 ⊢
    constructor <;> linarith [h10.1, h10.2, h12.1, h12.2]

/-- the conclusion of `StB10c` for one limit metric, from the rate for this metric (used by the forms with and without the charge) -/
theorem of_rate (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hR : RateAt ψ D) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ) (ho : W.Adm o ρ₀)
    (a : Scale → ℝ) (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω)) :
    ∀ᵐ ω ∂P, ∀ R M ρ : ℝ, 0 < ρ → ∀ᶠ ε in Assembly.smallScales, LCon (pathMet ψ (nfld ψ (a ε) (W.cut o ε ω))) (W.M D ω) R M ρ ∧ LCon (W.M D ω) (pathMet ψ (nfld ψ (a ε) (W.cut o ε ω))) R M ρ := by
  obtain ⟨f, hf⟩ := Dir.main_g d hd W.ker
  obtain ⟨c, g, hg, h1⟩ := onGrid hd hf hR hD P W rfl ho ha H
  filter_upwards [h1, Nog.ae_regular P hD W.isNormalizedLGF] with ω h2 h3 R M ρ hρ
  exact det (by omega) (Dir.pos_of_isLQGMetric hD) h3 hf.dir hg h2 R M ρ hρ

end AlmostSureLFPP.Gri
