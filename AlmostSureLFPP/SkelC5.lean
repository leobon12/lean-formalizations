import AlmostSureLFPP.SkelC3
import AlmostSureLFPP.SkelCOut
import AlmostSureLFPP.SkelB4
import AlmostSureLFPP.SkelD5
import PositiveQMetric.S09.BridgedSplit

/-!
# Tools for C5': C1, C2, C3, CU, C4, C5, J12(b), J20g, B2/B3, D5, C0 ⇒ convergence in probability for the convolution

The derivation is `c5p_of_ch` in `SkelChSeamC.lean`. Order: `K, L` from C5 (`d ≥ 3`) or the two sequences of kernels from J12(b) (`d = 2`); then `k` from C3 and CU; `b` = the unit of the family `Z` of C5 at the SAME depth. Its ratio limits (D5) give `b ≤ B·a^Z_{v+L}`; with CU at the depth `v-k` they give `a^M_{v-k} ≤ B b`. So C4 and C5 hold in the one unit `b`: `Near`. Then B3 gives the package of the
convolution at all depths, and RIGID for the constant sequence `o n = some ϱ` the convergence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

theorem ratio_bdd {ψ q : ℝ} {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : HasScalingRatio ψ q m) (j : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ v : ℕ → ℝ, Tendsto v atTop atTop → ∀ᶠ n in atTop, m (dep (v n + j)) ≤ B * m (dep (v n)) := by
  refine ⟨(dep j).1 ^ (1 - ψ * q) + 1, by have := Real.rpow_pos_of_pos (dep j).2 (1 - ψ * q); linarith, fun v hv => ?_⟩
  filter_upwards [((H (dep j)).comp (tendsto_dep hv)).eventually (eventually_le_nhds (lt_add_one _))] with n hn
  have e : dep (v n + j) = ⟨(dep j).1 * (dep (v n)).1, mul_pos (dep j).2 (dep (v n)).2⟩ := Subtype.ext (by simp only [dep]; rw [neg_add, Real.rpow_add two_pos, mul_comm])
  rw [e]
  exact (div_le_iff₀ (hm _)).1 hn

theorem vk_nonneg (ρ₀ : ℝ) : 0 ≤ vk ρ₀ := by linarith [four_le_vk ρ₀]

theorem NrmOn.anti {a : Scale → ℝ} {V V' : ℝ} (h : NrmOn a V) (hV : V ≤ V') : NrmOn a V' := fun U => by
  obtain ⟨C, hC, h⟩ := h U
  exact ⟨C, hC, fun v hv => h v ⟨hV.trans hv.1, hv.2⟩⟩

/-- **C4, C5 and the comparison of the units ⇒ `Near` in the unit `b = ` unit of `(W',o')`** -/
theorem near_of_rows [NeZero d] {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} {ϱ : Mollifier d} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W' : World (d := d) P'} {o₁ o₂ : Option (Mollifier d)} {k L : ℕ}
    (hU : UpRow ψ s D ϱ W' o₁ k) (hL : LowRow ψ s D ϱ W' o₂ L) (hpos : ∀ ε, 0 < W'.med o₂ ψ s ε) (hr : HasScalingRatio ψ q (W'.med o₂ ψ s)) (hu : UnitsComp ψ s W'.ker o₁ o₂) :
    ∃ CE : ℝ, 1 ≤ CE ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ f : ℕ → C(Space d, ℝ), BddAll f → ∀ v : ℕ → ℝ, Tendsto v atTop atTop →
      Near P ψ CE f (fun ω => D (h ω)) fun n ω => nfld ψ (W'.med o₂ ψ s (dep (v n))) (mollifiedField ϱ (dep (v n)) (h ω)) := by
  obtain ⟨C₁, hC₁, hu⟩ := hu
  obtain ⟨B₁, hB₁, h1⟩ := ratio_bdd hpos hr (-k)
  obtain ⟨B₂, hB₂, h2⟩ := ratio_bdd hpos hr (-L)
  obtain ⟨C, hC, hU⟩ := hU (C₁ * B₁) (mul_pos hC₁ hB₁)
  obtain ⟨C', hC', hL⟩ := hL B₂ hB₂
  refine ⟨max (max C C') 1, le_max_right _ _, fun P _ h hh f hf v hv => Near.mono (near_of_halves hC' (hU P h hh v _ hv (fun _ => hpos _) ?_ f hf) (hL P h hh v _ hv (fun _ => hpos _) ?_ f hf)) (lt_max_of_lt_right hC') (le_max_left _ _)⟩
  · filter_upwards [h1 v hv, hv.eventually (eventually_ge_atTop (k : ℝ))] with n hn hk
    have e := (hu P' W' rfl (v n - k) (by linarith)).1
    rw [← sub_eq_add_neg] at hn
    calc _ ≤ C₁ * W'.med o₂ ψ s (dep (v n - k)) := e
      _ ≤ C₁ * (B₁ * W'.med o₂ ψ s (dep (v n))) := by gcongr
      _ = _ := by ring
  · have hv' : Tendsto (fun n => v n + L) atTop atTop := tendsto_atTop_add_const_right _ _ hv
    filter_upwards [h2 _ hv'] with n hn
    rwa [add_neg_cancel_right] at hn

/-- a noise world with a given kernel exists -/
theorem exists_noise [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (S : Setup K P) (hS : HasJointSharpField S), (World.noise hd K S hS).ker = some K := by
  obtain ⟨S, -, hS⟩ := Jsh.exists_hasJointSharpField K (isWhiteNoise_canonical (d := d))
  exact ⟨_, _, _, S.isProbabilityMeasure, S, hS, rfl⟩

end AlmostSureLFPP.Skel
