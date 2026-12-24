import AlmostSureLFPP.PfaUniv
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.SkelD5

/-!
# C3 (`d ≥ 3`), part 4: from convergence to `Near`, with varying cutoffs

`near_univ`: in the universal world `U`, convergence in probability of `T_n` (depth `v_n → ∞`, cutoff `o n` with supports in ONE ball) to `D_h` gives `Near` with the constant `1` for the directions of J20. (J20 itself is stated for one fixed cutoff.)
For each direction `f_i` the change of measure gives a world `U'` with the same kernel; it is a pull-back of `U`, so the same subsequence converges almost surely for `U'`, and `U'` is `U` shifted by `f_i - c`.
`base_conv`: the sharp cutoff converges (Theorem A of `NonposCharge`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ} [NeZero d]

theorem near_univ (hd : 2 ≤ d) {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {U : World (d := d) μ} (hU : Univ U) {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d U.ker f) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D)
    {o : ℕ → Option (Mollifier d)} {ρ₀ : ℝ} (ho : ∀ n, U.Adm (o n) ρ₀) {a : ℕ → Scale → ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (H : ConvSeq μ ψ (fun n => U.φ (o n) ψ (a n) (v n)) fun e => D (U.h e)) : Skel.Near μ ψ 1 f (fun e => D (U.h e)) fun n => U.φ (o n) ψ (a n) (v n) := by
  have hψ := Dir.pos_of_isLQGMetric hD
  have hm : ∀ᶠ n in atTop, AEMeasurable (U.φ (o n) ψ (a n) (v n)) μ := (hv.eventually_ge_atTop 0).mono fun n hn =>
    ((continuous_id.sub continuous_const).measurable (f := fun φ : C(Space d, ℝ) => φ - ContinuousMap.const _ (Real.log (a n (dep (v n))) / ψ))).comp_aemeasurable
      (Slf.main_law d hd μ μ U U rfl (o n) ρ₀ (ho n) (dep (v n)) (.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))).1.snd
  refine Ner.main_a d ψ f hψ μ _ _ hm fun s hs => ?_
  obtain ⟨t, ht, H⟩ := H s hs
  refine ⟨t, ht, ae_all_iff.2 fun i => ?_⟩
  obtain ⟨c, fc, hr, hw⟩ := hf.girs i
  obtain ⟨μ', hμ', U', -, h2, h3, h4⟩ := hw μ U rfl
  have hr' : Tendsto (fun n => v (s (t n))) atTop atTop := hv.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)
  have h5 := h2.ae_le (hU.ae U' h3 (fun g c => Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (a (s (t n)) (dep (v (s (t n))))) (c (o (s (t n))) (dep (v (s (t n)))))) p) (D g)) H)
  filter_upwards [h4, Dir.ae_weyl hD U.isNormalizedLGF, h5] with ω h6 h7 h8
  have e : (fun p => ENNReal.ofReal (Real.exp (ψ * c)) * D (U'.h ω) p) = expWeight ψ (f i) (D (U.h ω)) := funext fun p => by rw [h6.1, h7, ← Dir.expWeight_shift]
  rw [← e]
  refine Dir.epi_perturb ENNReal.ofReal_ne_top (T' := fun n p => lfppDist ψ (nfld ψ (a (s (t n)) (dep (v (s (t n))))) (U'.cut (o (s (t n))) (dep (v (s (t n)))) ω)) p) ?_ h8
  have hsm := tendsto_dep hr'
  have hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |fc (o (s (t n))) (dep (v (s (t n)))) x - f i x| ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := hr η hη
    have h0 : 0 < 1 + max ρ₀ 0 := by positivity
    filter_upwards [hsm.eventually (Dir.eventually_small (div_pos hδ h0))] with n hn
    exact h _ (max ρ₀ 0) (le_max_right _ _) (Dir.adm_supp (ho _)) _ ((le_div_iff₀ h0).1 hn)
  intro η hη
  filter_upwards [Dir.near_shift (c := c) hψ (fun n => U.φ (o (s (t n))) ψ (a (s (t n))) (v (s (t n))) ω) (f i) (fun n => fc (o (s (t n))) (dep (v (s (t n))))) hg η hη, hsm.eventually (Dir.eventually_small one_pos)] with n h9 h10 p
  have e : nfld ψ (a (s (t n)) (dep (v (s (t n))))) (U'.cut (o (s (t n))) (dep (v (s (t n)))) ω) = U.φ (o (s (t n))) ψ (a (s (t n))) (v (s (t n))) ω + (fc (o (s (t n))) (dep (v (s (t n)))) - ContinuousMap.const _ c) := by
    rw [h6.2 _ ρ₀ (ho _) _ h10]; unfold World.φ nfld; abel
  rw [e]; exact h9 p

end AlmostSureLFPP.Pfa
