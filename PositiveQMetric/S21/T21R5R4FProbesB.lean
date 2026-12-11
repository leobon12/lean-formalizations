import PositiveQMetric.S21.T21R5R4FProbes
import PositiveQMetric.S21.LabelCertLocal

/-!
# R7-F3Final (probe B): the tail's working block from T3c + T3d

With T3d-CertLocal's locality of the certificate's crossing and thin-shell clauses
(`t21r5_labelCert_local_ab`, 1ab4a9ca5, landed during this packet) and T3c's certified-label density
(`t21r5w2g_certDensityB_bundle`, through `t21r5r4f_workBlock_of_local`), the whole working block of
`T21R5R4TailF` holds for every construction event `Wc` local on `t21r5w2VB 5` with small marginal
(`t21r5r4f_workBlock`). Checked with `planning/tools/lean_check.sh` (added after the packet's single
`lake_build.sh` run).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-- **Probe (the tail's working block, with T3d-CertLocal)**: clauses (a″) and (b) of
`T21R5LabelCertF` are local on `t21r5w2VB 5` with arbitrarily small marginals
(`t21r5_labelCert_local_ab`, gap annulus `(ρS, ρX)` with `1/2 < ρS < ρX < 5`, shells `3 < Rsh < 15/4`,
`qR = εA/(cR+εA)`), so with T3c's bundle the whole working block of `T21R5R4TailF` (density,
certificate, window, grid, guarded environment, any `εS' > 0`) holds for every construction event
`Wc` local on `t21r5w2VB 5` with marginal `qc ≤ q₀/2`. The one remaining datum of the working block
is that locality and marginal of `Wc` (S20's export, report §5). -/
theorem t21r5r4f_workBlock (p : Parameters) {Ecan Dcomp : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ} (hC : 0 < C)
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ ρS ρX : ℝ, 1 / 2 < ρS → ρS < ρX → ρX < 5 → ∀ cR : ℝ, 0 < cR →
      ∃ (aX εA Hr : ℝ) (Rsh : ℕ → ℝ), 0 < aX ∧ 0 < εA ∧ StrictMono Rsh ∧
        (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
      ∀ (Wc : Distribution p.d → Space p.d → ℤ → Prop) (qc : ℝ),
      T21R5W2LocalClause p 5 Wc qc → qc ≤ q₀ / 2 →
      ∀ ρm : ℝ, 0 < ρm → ∀ εS' : ℝ, 0 < εS' →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ),
        0 < εS' ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
          (Ecan g).toExtMetric g aX εA (εA / (cR + εA)) Hr Rsh z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ :=
    t21r5r4f_workBlock_of_local p (Dcomp := Dcomp) hcan hE hC
  obtain ⟨hA, hB⟩ := t21r5_labelCert_local_ab p hcan hE hD hEC
  refine ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, fun ρS ρX hρS hSX hX5 cR hcR => ?_⟩
  obtain ⟨aX, haX, hloca⟩ := hA (q₀ / 4) (by positivity) ρS ρX hρS hSX hX5
  obtain ⟨εA, Rsh, hεA, hmono, hRsh, hprob⟩ := hB 3 (by norm_num) (by norm_num) cR hcR
  obtain ⟨Hr, hlocb⟩ := hprob (q₀ / 4) (by positivity)
  refine ⟨aX, εA, Hr, Rsh, haX, hεA, hmono, hRsh, fun Wc qc hc hqc ρm hρm εS' hεS' => ?_⟩
  exact hmain ρS ρX aX εA (εA / (cR + εA)) Hr Rsh Wc (q₀ / 4 + (q₀ / 4 + 0)) qc
    (hloca.and (hlocb.and T21R5W2LocalClause.true)) hc (by linarith) ρm hρm εS' hεS'

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4f_workBlock
