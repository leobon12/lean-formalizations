import AlmostSureLFPP.AvgCore

/-!
# Step C9 (AVERAGE): averages of the failure of the local match tend to zero

* `main_rws`: `Skel.StC9` from `Rws.StC6`, `Rws.StC7`, `Rws.StC8` (limits of rows at depths far above the first depth of locality).
* `main_b6`: the same from `Rws.StC6`, `Rws.StC7` and B6 (`Cpt.main_c` proves C8 from C6 and B6).
C6 is needed because C7 and C8 do not say that a sequence of rows has a convergent subsequence, nor that `E` and `D` are comparable.
The other steps which are used (B7, D1, D2, C0, NEAR, B11, J19) are proved and imported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Avg
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem charge_le (hd : 3 ≤ d) {ψ q : ℝ} (hc : IsCh d ψ q) (hq : q ≤ 0) (K : NoiseKernel d) : charge K ψ ≤ 0 := by
  rcases hc with h | h
  · exact (h.2 K).trans_le hq
  · omega

/-- **Step C9** from C6, C7, C8 -/
theorem main_rws (h6 : Rws.StC6 d) (h7 : Rws.StC7 d) (h8 : Rws.StC8 d) : Skel.StC9 d := by
  intro hd K
  obtain ⟨p₆, hp₆, h6⟩ := h6 hd K
  obtain ⟨p₇, hp₇, h7⟩ := h7 hd K
  obtain ⟨p₈, hp₈, h8⟩ := h8 hd K
  refine ⟨min p₆ (min p₇ p₈), by positivity, fun ψ q D s hψ hc hq hD hs hs' hN Λ hΛ => ?_⟩
  obtain ⟨C, hC, h6⟩ := h6 ψ q D s hψ hc hq hD hs hs' hN Λ hΛ
  obtain ⟨_, -, h7⟩ := h7 ψ q D s hψ hc hq hD hs hs' hN Λ hΛ
  obtain ⟨_, -, h8⟩ := h8 ψ q D s hψ hc hq hD hs hs' hN Λ hΛ
  refine ⟨C, hC, fun {Ω} _ P _ S hS θ o ρ v hSeq => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨h6a, h6b⟩ := h6 P S hS θ o ρ v (hSeq.mono hΛ0 (min_le_left _ _))
  obtain ⟨i1, i2, i3, h71, h72, h73, h74⟩ := h7 P S hS θ o ρ v (hSeq.mono hΛ0 ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨h81, h82⟩ := h8 P S hS θ o ρ v (hSeq.mono hΛ0 ((min_le_right _ _).trans (min_le_right _ _)))
  exact core S hd hS hψ (charge_le hd hc hq K) hc hD hs hs' hN (fun n => (hSeq.fam n).adm) hSeq.top hSeq.rad (Rws.rowSys S θ ψ D o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ v) (fun _ => rfl) (fun _ => rfl) h71 h72 h73 h74 h81 h82
    (fun e ⟨m, t, _, _, _, _, h⟩ => ⟨m, t, h⟩) hC (fun e he => (h6b e he 0).mono fun q h => ⟨⟨h.1, h.2.2.1, h.2.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2⟩) h6a

/-- **Step C9** from C6, C7 and B6 -/
theorem main_b6 (h6 : Rws.StC6 d) (h7 : Rws.StC7 d) (hB6 : StB6c d) : Skel.StC9 d := main_rws h6 h7 (Cpt.main_c d h6 hB6)

end AlmostSureLFPP.Avg
