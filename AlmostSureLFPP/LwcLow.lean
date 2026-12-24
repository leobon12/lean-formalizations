import AlmostSureLFPP.LwcCut
import AlmostSureLFPP.LwcChain
import AlmostSureLFPP.LwcJoint

/-!
# Step C5 (`Lwc`), part 10: the lower bound for a fixed field

`low_of`: if `e^{ψ(φ_k + N(r_k·))} → e^{ψf}·M` for almost every value of the micro-noise `N`, then every limit of the metrics of `e^{ψφ_k}` is `≥ C_σ⁻¹ e^{ψf}·M`, `C_σ = 2e^{ψ²σ²/2}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem epi_iff' {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 (⟨E, Skel.lsc_of_epi h⟩ : LSC d)) := epi_iff.1 h

/-- a point of a set of full measure which lies in infinitely many of the events -/
theorem exists_freq {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {G : ℕ → Set Ω} (hG : ∀ k, MeasurableSet (G k)) (h : ∃ᶠ k in atTop, 2⁻¹ ≤ Q (G k)) {p : Ω → Prop} (hp : ∀ᵐ ω ∂Q, p ω) : ∃ ω, p ω ∧ ∃ᶠ k in atTop, ω ∈ G k := by
  by_contra! hcon
  have h1 := Ner.tendsto_measure_zero (P := Q) (fun k => (hG k).nullMeasurableSet) (hp.mono hcon)
  obtain ⟨k, h2, h3⟩ := (h.and_eventually (h1.eventually (gt_mem_nhds (ENNReal.inv_pos.2 (by simp : (2 : ℝ≥0∞) ≠ ∞))))).exists
  exact h2.not_gt h3

/-- a bounded weight keeps `S_∞` -/
theorem sInf_W {ψ : ℝ} (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {B : ℝ} (hg : ∀ x, |g x| ≤ B) (h : SInf E) : SInf (Lcz.W ψ E g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, hC.mono fun j hj => Lcz.contact_W hψ hE hg (le_max_right C 0) (hj.mono (le_max_left _ _))⟩

/-- **the lower bound for a fixed field** -/
theorem low_of {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {N : Ω → C(Space d, ℝ)} {σ ψ : ℝ} (hN : Micro Q N σ) (hψ : 0 < ψ) {M : LSCMetric (Space d)} (hl : M.toExtMetric.IsLength) (hc : EucCont M.toExtMetric) (hS : SInf M.toExtMetric)
    {f : C(Space d, ℝ)} {B : ℝ} (hf : ∀ x, |f x| ≤ B) {φ : ℕ → C(Space d, ℝ)} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hconv : ∀ᵐ ω ∂Q, Assembly.EpiConverges (fun k p => lfppDist ψ (φ k + dil (r k) (N ω) : C(Space d, ℝ)) p) (expWeight ψ f M))
    {z : ℕ → Space d × Space d} {z₀ : Space d × Space d} (hz : Tendsto z atTop (𝓝 z₀)) {t : ℝ} (ht : 0 < t) (h : ∃ᶠ k in atTop, lfppDist ψ (φ k) (z k) < ENNReal.ofReal t) :
    expWeight ψ f M z₀ ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * t) := by
  have hM := Lcz.regular_of_curves M hl hc
  have hW := Lcz.W_reg (ψ := ψ) hM f
  obtain ⟨A, J, hA, H⟩ := micro_cut hN ψ
  have H' : ∀ k, ∃ (x y : ℕ → Space d) (G : Set Ω), MeasurableSet G ∧ (0 < r k → lfppDist ψ (φ k) (z k) < ENNReal.ofReal t → 2⁻¹ ≤ Q G) ∧ (∀ ω ∈ G, x 0 = (z k).1 ∧ y J = (z k).2 ∧ (∀ j, Ort.sup (y j) (x (j + 1)) ≤ 2 * (A / r k)) ∧
      ∑ j ∈ Finset.range (J + 1), pathMet ψ (φ k + dil (r k) (N ω)) (x j, y j) ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * t)) := fun k => by
    by_cases hk : 0 < r k ∧ lfppDist ψ (φ k) (z k) < ENNReal.ofReal t
    · obtain ⟨x, y, G, h1, h2, h3, h4, h5, h6⟩ := H (r k) hk.1 (φ k) t ht (z k).1 (z k).2 hk.2
      exact ⟨x, y, G, h1, fun _ _ => h2, fun ω hω => ⟨h3, h4, h5, h6 ω hω⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, ∅, MeasurableSet.empty, fun h1 h2 => absurd ⟨h1, h2⟩ hk, fun ω hω => absurd hω (notMem_empty _)⟩
  choose x y G h1 h2 h3 using H'
  obtain ⟨ω, hω, hfr⟩ := exists_freq h1 ((h.and_eventually (hr.eventually_gt_atTop 0)).mono fun k hk => h2 k hk.2 hk.1) hconv
  have hne : (atTop ⊓ 𝓟 {k | ω ∈ G k}).NeBot := frequently_mem_iff_neBot.1 hfr
  set U := Ultrafilter.of (atTop ⊓ 𝓟 {k | ω ∈ G k}) with hU
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {k | ω ∈ G k} := Ultrafilter.of_le _
  have hU1 : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hU2 : ∀ᶠ k in (U : Filter ℕ), ω ∈ G k := le_principal_iff.1 (hUle.trans inf_le_right)
  set ℓ : ℕ → ℕ → ℝ≥0∞ := fun j k => pathMet ψ (φ k + dil (r k) (N ω)) (x k j, y k j) with hℓ
  have hlim : ∀ j, ∃ L, Tendsto (ℓ j) U (𝓝 L) := fun j => by
    obtain ⟨L, -, hL⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (ℓ j)) (by simp)
    exact ⟨L, hL⟩
  choose L hL using hlim
  have hT := (epi_iff' hω).mono_left hU1
  have h5 := chain (J := J) hU1 hW.isLength (fun P a b hP _ => isCurve_continuousOn hW hP) (sInf_W hψ hM hf hS) hT (fun p => (Lcz.W_apply M hM f p).symm) (x := fun j k => x k j) (y := fun j k => y k j) (z := z₀.1) (w := z₀.2)
    ((hz.fst_nhds.mono_left hU1).congr' (hU2.mono fun k hk => (h3 k ω hk).1.symm)) ((hz.snd_nhds.mono_left hU1).congr' (hU2.mono fun k hk => (h3 k ω hk).2.1.symm)) hL (fun j => Eventually.of_forall fun k => le_rfl) fun j => by
      have t1 : Tendsto (fun k => 2 * (A / r k)) (U : Filter ℕ) (𝓝 0) := by simpa using ((hr.const_div_atTop A).const_mul 2).mono_left hU1
      exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) (hU2.mono fun k hk => (h3 k ω hk).2.2.1 j) t1
  rw [← Lcz.W_apply M hM]
  exact h5.trans (le_of_tendsto (tendsto_finsetSum _ fun j _ => hL j) (hU2.mono fun k hk => (h3 k ω hk).2.2.2))

end AlmostSureLFPP.Lwc
