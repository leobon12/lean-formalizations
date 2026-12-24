import AlmostSureLFPP.LmtProb
import AlmostSureLFPP.LmtNet

/-!
# Step B7 (local match): `Skel.StB7` from J19a and J19b
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace AlmostSureLFPP.Lmt
open Skel

/-- **B7**: the finite net of weights reduces all weights in `Wgt d B` to finitely many `f_i`. -/
theorem main {d : ℕ} (hJa : StJ19a d) (hJb : StJ19b d) : StB7 d := by
  intro hd ψ q D hD f hf Ω _ P _ h hh φ hN B cap η ζ hB hcap hη hζ
  have hψ := psi_pos hD
  have hgood := ae_good hD f P h hh
  obtain ⟨t, ht, ht1, ht2⟩ := exists_small ψ hζ
  obtain ⟨F, hF⟩ := exists_net hf hB ht
  set X : ℕ → ℕ → Set Ω := fun i n => {ω | ¬ (LocalMatch (wt ψ (D (h ω)).toExtMetric (f i)) (pathMet ψ (φ n ω + f i)) 1 1 0 1 (2 * cap) η (ζ / 2) ∧
    LocalMatch (pathMet ψ (φ n ω + f i)) (wt ψ (D (h ω)).toExtMetric (f i)) 1 1 0 1 (2 * cap) η (ζ / 2))} with hX
  have h1 : Tendsto (fun n => ∑ i ∈ F, P (X i n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := F) (M := ℝ≥0∞)]
    exact tendsto_finsetSum F fun i _ => tendsto_one hd hJa hJb hψ hf hgood hN i (cap := 2 * cap) hη (half_pos hζ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun n => ?_
  refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le F fun i => X i n)
  filter_upwards [hgood] with ω hω hbad
  by_contra hno
  refine hbad fun g hg => ?_
  obtain ⟨i, hi, hig⟩ := hF g hg
  have h2 : ω ∉ X i n := fun h3 => hno (mem_iUnion₂.2 ⟨i, hi, h3⟩)
  obtain ⟨h3, h4⟩ := not_not.1 h2
  have hE := regular_of_curves _ hω.length hω.cont
  have hT := pathMet_isLocallyRegular ψ (φ n ω)
  rw [pathMet_wt] at h3 h4
  change LocalMatch (wt ψ _ g) (pathMet ψ (φ n ω + g)) 1 1 0 1 cap η ζ ∧ LocalMatch (pathMet ψ (φ n ω + g)) (wt ψ _ g) 1 1 0 1 cap η ζ
  rw [pathMet_wt]
  exact ⟨match_change hψ hE hT hcap hζ hig ht1 ht2 h3, match_change hψ hT hE hcap hζ hig ht1 ht2 h4⟩

end AlmostSureLFPP.Lmt
