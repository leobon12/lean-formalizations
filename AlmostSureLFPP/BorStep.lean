import AlmostSureLFPP.BorLusin
import AlmostSureLFPP.BorPlane
import AlmostSureLFPP.BorComp
import AlmostSureLFPP.BctMain
import AlmostSureLFPP.PrtMain

/-!
# Step C11: passage to the limit on the coupling

* `Coup.near_limit`: an event `(A, Y_n) ∈ V` of probability `→ 1`, for every neighbourhood `V` of a closed set `K`, gives `(A, lim Y_n) ∈ K`.
* `shells_limit`: bad events of level `m` with probability `≤ c 2^{-m}` for `n ≥ n(m)`, whose indicators converge: almost surely for large `m` no bad event for large `n`.
* `lift`: a random lsc function which is almost surely a metric, as a random metric.
* `continuous_toPl`, `tendsto_plM`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open LQGMetric (DistC)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

section Prob
variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure DistC} [IsProbabilityMeasure μ] {hN : ℕ → Ω' → DistC} {h' : Ω' → DistC}

theorem Coup.near_limit {T₁ T₂ : Type} [TopologicalSpace T₁] [CompactSpace T₁] [TopologicalSpace.MetrizableSpace T₁] [MeasurableSpace T₁] [BorelSpace T₁] [TopologicalSpace T₂] [CompactSpace T₂] [TopologicalSpace.MetrizableSpace T₂] [MeasurableSpace T₂] [BorelSpace T₂]
    (h : Coup P' μ hN h') {A : DistC → T₁} (hA : Measurable A) {Y : ℕ → DistC → T₂} (hY : ∀ n, Measurable (Y n)) {K : Set (T₁ × T₂)} (hK : IsClosed K)
    (hV : ∀ V : Set (T₁ × T₂), IsOpen V → K ⊆ V → Tendsto (fun n => μ {g | (A g, Y n g) ∉ V}) atTop (𝓝 0)) {Z : Ω' → T₂} (hZ : ∀ᵐ ω ∂P', Tendsto (fun n => Y n (hN n ω)) atTop (𝓝 (Z ω))) : ∀ᵐ ω ∂P', (A (h' ω), Z ω) ∈ K := by
  obtain ⟨V, hVo, hVK, -, H⟩ := Bct.exists_nbhds hK
  obtain ⟨s, hs, h1⟩ := h.sub_comp hA
  have h2 : ∀ e, Tendsto (fun n => P' {ω | (A (hN n ω), Y n (hN n ω)) ∉ V e}) atTop (𝓝 0) := fun e => by
    refine (hV (V e) (hVo e) (hVK e)).congr fun n => ?_
    have hm : MeasurableSet {g | (A g, Y n g) ∉ V e} := (hA.prodMk (hY n)) (hVo e).measurableSet.compl
    rw [← h.lN n, Measure.map_apply (h.mN _) hm]; rfl
  obtain ⟨t, ht, h3⟩ := Lim.exists_diag h2 hs.tendsto_atTop
  filter_upwards [h1, h3, hZ] with ω e1 e2 e3
  obtain ⟨r, hr, e4⟩ := extraction_forall_of_eventually' (P := fun k n => (A (hN (s (t n)) ω), Y (s (t n)) (hN (s (t n)) ω)) ∈ V k) fun k => by
    obtain ⟨N, hN'⟩ := eventually_atTop.1 (e2 k)
    exact ⟨N, fun n hn => not_not.1 (hN' n hn)⟩
  obtain ⟨u, y, hu, hy, e5⟩ := H _ e4
  have e6 : Tendsto (fun n => (A (hN (s (t (r (u n)))) ω), Y (s (t (r (u n)))) (hN (s (t (r (u n)))) ω))) atTop (𝓝 (A (h' ω), Z ω)) :=
    ((e1.comp ((ht.comp hr).comp hu).tendsto_atTop).prodMk_nhds (e3.comp (((hs.comp ht).comp hr).comp hu).tendsto_atTop))
  rwa [tendsto_nhds_unique e6 e5]

omit [IsProbabilityMeasure P'] in
theorem measure_eventually_le {S : ℕ → Set Ω'} {c : ℝ≥0∞} (h : ∀ᶠ n in atTop, P' (S n) ≤ c) : P' {ω | ∀ᶠ n in atTop, ω ∈ S n} ≤ c := by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 h
  have e : {ω | ∀ᶠ n in atTop, ω ∈ S n} = ⋃ N, ⋂ n ≥ N, S n := by ext ω; simp [eventually_atTop]
  have hmono : Monotone fun N => ⋂ n ≥ N, S n := fun N M hNM => biInter_mono (fun _ hx => le_trans hNM hx) fun _ _ => subset_rfl
  rw [e, hmono.measure_iUnion]
  exact iSup_le fun N => (measure_mono (biInter_subset_of_mem (show max N N₀ ≥ N from le_max_left _ _))).trans (h _ (le_max_right _ _))

omit [IsProbabilityMeasure P'] [IsProbabilityMeasure μ] in
theorem shells_limit (h : Coup P' μ hN h') {bad : ℕ → ℕ × ℕ → Set DistC} (hb : ∀ n p, MeasurableSet (bad n p)) {c : ℕ → ℝ} (hc : ∀ R m : ℕ, 2 ≤ m → ∀ᶠ n in atTop, μ (bad n (m, R)) ≤ ENNReal.ofReal (c R * rad m)) {b : Ω' → ℕ × ℕ → Prop}
    (hZ : ∀ᵐ ω ∂P', ∀ p, ∀ᶠ n in atTop, (hN n ω ∈ bad n p ↔ b ω p)) : ∀ᵐ ω ∂P', ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, hN n ω ∉ bad n (m, R) := by
  refine ae_all_iff.2 fun R => ?_
  have h1 := Prt.ae_eventually_of (P := P') (B := fun m => {ω | ∀ᶠ n in atTop, ω ∈ hN n ⁻¹' bad n (m, R)}) (c := c R) (N := 2) fun m hm => measure_eventually_le <| (hc R m hm).mono fun n hn => by
    rwa [← Measure.map_apply (h.mN n) (hb _ _), h.lN n]
  filter_upwards [h1, hZ] with ω h2 h3
  refine h2.mono fun m hm => ?_
  have h4 : ¬ b ω (m, R) := fun h5 => hm ((h3 (m, R)).mono fun n hn => hn.2 h5)
  exact (h3 (m, R)).mono fun n hn h5 => h4 (hn.1 h5)

end Prob

local instance borMeasurableSpaceLSC : MeasurableSpace (LSC 2) := borel _
local instance borBorelSpaceLSC : BorelSpace (LSC 2) := ⟨rfl⟩

/-- **a random metric** -/
theorem lift {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → LSC 2} (hZ : AEMeasurable Z P') (h : ∀ᵐ ω ∂P', ∃ M : LSCMetric (Space 2), M.toEpigraph = Z ω) :
    ∃ E : Ω' → LSCMetric (Space 2), Measurable E ∧ ∀ᵐ ω ∂P', (E ω).toEpigraph = Z ω := by
  classical
  obtain ⟨Z', hZ', he⟩ := hZ
  have h1 : ∀ᵐ ω ∂P', ω ∈ {ω | ∃ M : LSCMetric (Space 2), M.toEpigraph = Z' ω} := by filter_upwards [h, he] with ω h2 h3; rwa [h3] at h2
  set A : Set Ω' := (toMeasurable P' {ω | ∃ M : LSCMetric (Space 2), M.toEpigraph = Z' ω}ᶜ)ᶜ with hA
  have hAm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hA1 : ∀ ω ∈ A, ∃ M : LSCMetric (Space 2), M.toEpigraph = Z' ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have hA2 : ∀ᵐ ω ∂P', ω ∈ A := by
    rw [ae_iff]
    change P' Aᶜ = 0
    rw [hA, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h1
  have hne : Nonempty (LSCMetric (Space 2)) := by
    obtain ⟨ω, hω⟩ := h1.exists
    exact ⟨hω.choose⟩
  let M₀ : LSCMetric (Space 2) := Classical.arbitrary _
  let E : Ω' → LSCMetric (Space 2) := fun ω => if hω : ω ∈ A then (hA1 ω hω).choose else M₀
  have hE : ∀ ω, (E ω).toEpigraph = A.piecewise Z' (fun _ => M₀.toEpigraph) ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [E, dite_eq_left hω, Set.piecewise_eq_of_mem _ _ _ hω]
      exact (hA1 ω hω).choose_spec
    · simp only [E, dite_eq_right hω, Set.piecewise_eq_of_notMem _ _ _ hω]
  refine ⟨E, Lim.measurable_of_toEpi ?_, ?_⟩
  · rw [show (fun ω => (E ω).toEpigraph) = A.piecewise Z' (fun _ => M₀.toEpigraph) from funext hE]
    exact hZ'.piecewise hAm measurable_const
  · filter_upwards [hA2, he] with ω h2 h3
    rw [hE, Set.piecewise_eq_of_mem _ _ _ h2, h3]

theorem continuous_toPl : Continuous toPl := by
  refine continuous_iff_seqContinuous.2 fun F D hF => ?_
  obtain ⟨h2, h3⟩ := (PositiveQMetric.LSCMetric.tendsto_iff_epigraphCriterion _ _).1 hF
  refine SupercriticalLQGUniqueness.LSCMetric.tendsto_iff.2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · exact h2 (fun n => (planeIso (p n).1, planeIso (p n).2)) (planeIso q.1, planeIso q.2) (((planeIso.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.continuous.tendsto _).comp hp.snd_nhds))
  · obtain ⟨p, hp, h4⟩ := h3 (planeIso q.1, planeIso q.2)
    refine ⟨fun n => (planeIso.symm (p n).1, planeIso.symm (p n).2), ?_, ?_⟩
    · have := ((planeIso.symm.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.symm.continuous.tendsto _).comp hp.snd_nhds)
      simpa using this
    · refine h4.congr fun n => ?_
      change _ = F n (planeIso (planeIso.symm (p n).1), planeIso (planeIso.symm (p n).2))
      rw [planeIso.apply_symm_apply, planeIso.apply_symm_apply]

theorem tendsto_plM {ψ : ℝ} {φ : ℕ → C(Space 2, ℝ)} {M : LSCMetric (Space 2)} {L : LSC 2} (hL : ∀ p, L p = M p) (h : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 L)) : Tendsto (fun n => toPl (Lim.plM ψ (φ n))) atTop (𝓝 (toPl M)) := by
  refine (continuous_toPl.tendsto M).comp (LSCMetric.isEmbedding_toEpigraph.tendsto_nhds_iff.2 ?_)
  have e : L = M.toEpigraph := Subtype.ext (funext hL)
  rw [← e]; exact h

end AlmostSureLFPP.Bor
