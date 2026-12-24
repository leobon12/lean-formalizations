import AlmostSureLFPP.RwlCmp
import NonposCharge.Proofs.S10LocF
import NonposCharge.Proofs.S12LocC
import NonposCharge.Proofs.S13HmeB

/-!
# Step C6, events

* `events`: countably many families of events with large probability give one sequence of events of large probability which is eventually in a member of every family.
* `escSet`, `esc_prob`, `esc_of_sets`: the escape bound of one random locally regular metric.
* `tight`: one random continuous function is in a compact set with large probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Loc AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- sequences of events which are eventually in a member of each family -/
def evs {ι : Type*} (ℋ : ι → Set (ℕ → Set Ω)) : Set (ℕ → Set Ω) := {G | ∀ i, ∃ H ∈ ℋ i, ∀ᶠ n in atTop, G n ⊆ H n}

theorem events {ι : Type*} [Countable ι] (ℋ : ι → Set (ℕ → Set Ω)) (h : ∀ i, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ H ∈ ℋ i, ∀ᶠ n in atTop, P (H n)ᶜ ≤ ε) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ G ∈ evs ℋ, ∀ n, P (G n)ᶜ ≤ ε := by
  obtain ⟨ε', h1, h2⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose H hH hP using fun i => h i (ε' i) (h1 i).ne'
  choose N hN using fun i => eventually_atTop.1 (hP i)
  refine ⟨fun n => ⋂ (i : ι) (_ : N i ≤ n), H i n, fun i => ⟨H i, hH i, ?_⟩, fun n => ?_⟩
  · filter_upwards [eventually_ge_atTop (N i)] with n hn
    exact iInter₂_subset i hn
  · rw [compl_iInter]
    refine ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)).trans h2.le
    by_cases hi : N i ≤ n
    · simpa [hi] using hN i n hi
    · simp [hi]

theorem tight [IsProbabilityMeasure P] {X : Ω → C(Space d, ℝ)} (hX : Measurable X) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ K : Set C(Space d, ℝ), IsCompact K ∧ P {ω | X ω ∈ K}ᶜ ≤ ε := by
  have : PolishSpace C(Space d, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have hm : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable C(Space d, ℝ)
  have h := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_singleton (μ := P.map X)) ε (pos_iff_ne_zero.2 hε)
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, (h _ rfl).trans' ?_⟩
  rw [Measure.map_apply hX hK.isClosed.measurableSet.compl]; rfl
end

/-! ### The escape bound -/

/-- pairs in `F` whose first point is in `Q_N` and whose distance is at least `1/(i+1)` -/
def far (N i : ℕ) (F : Polycube d) : Set (F.1 × F.1) := {p | (p.1 : Space d) ∈ cbox 0 (N : ℝ) ∧ (p.2 : Space d) ∉ obox (p.1 : Space d) (1 / ((i : ℝ) + 1))}

theorem isCompact_far (N i : ℕ) (F : Polycube d) : IsCompact (far N i F) := by
  have : CompactSpace F.1 := isCompact_iff_compactSpace.1 F.isCompact
  refine IsClosed.isCompact (IsClosed.inter ?_ ?_)
  · exact (isCompact_cbox (0 : Space d) N).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
  · have h : {p : F.1 × F.1 | (p.2 : Space d) ∉ obox (p.1 : Space d) (1 / ((i : ℝ) + 1))} = ⋃ k : Fin d, {p | 1 / ((i : ℝ) + 1) ≤ |(p.2 : Space d) k - (p.1 : Space d) k|} := by
      ext p; simp [obox]
    change IsClosed {p : F.1 × F.1 | (p.2 : Space d) ∉ obox (p.1 : Space d) (1 / ((i : ℝ) + 1))}
    rw [h]
    refine isClosed_iUnion_of_finite fun k => isClosed_le continuous_const ?_
    have hk : Continuous fun x : Space d => x k := PiLp.continuous_apply 2 _ k
    exact ((hk.comp (continuous_subtype_val.comp continuous_snd)).sub (hk.comp (continuous_subtype_val.comp continuous_fst))).abs

/-- the internal distances of far points are larger than `1/(k+1)` -/
def escSet (N i k : ℕ) : Set (FamLSC d) := {M | ∀ F : Polycube d, ∀ p ∈ far N i F, ((k : ℝ≥0∞) + 1)⁻¹ < M F p}

theorem measurableSet_escSet (N i k : ℕ) : MeasurableSet (escSet N i k : Set (FamLSC d)) := by
  have := S10Lim.borelSpace_famLSC (d := d)
  rw [show (escSet N i k : Set (FamLSC d)) = ⋂ F : Polycube d, {M | ∀ p ∈ far N i F, ((k : ℝ≥0∞) + 1)⁻¹ < M F p} by ext M; simp [escSet]]
  refine MeasurableSet.iInter fun F => IsOpen.measurableSet ?_
  have h : IsOpen {f : LSCOn F.1 | ∀ p ∈ far N i F, ((k : ℝ≥0∞) + 1)⁻¹ < f p} := isOpen_iff_eventually.2 fun f hf =>
    (isCompact_far N i F).eventually_forall_of_forall_eventually (P := fun (g : LSCOn F.1) p => ((k : ℝ≥0∞) + 1)⁻¹ < g p) fun p hp => (Appendix.epigraph_topology (F.1 × F.1)).2.2.1 (f, p) _ (hf p hp)
  exact h.preimage (show Continuous fun M : FamLSC d => M F from continuous_apply F)

theorem escSet_mono {N i k k' : ℕ} (h : k ≤ k') : (escSet N i k : Set (FamLSC d)) ⊆ escSet N i k' := fun _ hM F p hp =>
  (ENNReal.inv_le_inv.2 (by gcongr)).trans_lt (hM F p hp)

theorem exists_escSet {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (N i : ℕ) : ∃ k, E.fam ∈ escSet N i k := by
  obtain ⟨δ, hδ, h⟩ := esc_one hE (isCompact_cbox (0 : Space d) N) (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  refine ⟨k, fun F p hp => ?_⟩
  rw [hE.fam_apply]
  exact ((ENNReal.inv_le_inv.2 le_self_add).trans_lt hk).trans_le ((h _ hp.1 _ hp.2).trans (dist_le_intDist _ _ _ _))

theorem le_of_escSet {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {N i k : ℕ} (h : E.fam ∈ escSet N i k) {x y : Space d} (hx : x ∈ cbox 0 (N : ℝ)) (hy : y ∉ obox x (1 / ((i : ℝ) + 1))) :
    ((k : ℝ≥0∞) + 1)⁻¹ ≤ E (x, y) := by
  rw [← famInf_fam hE, famInf_eq]
  exact le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 => (h F (⟨x, h1⟩, ⟨y, h2⟩) ⟨hx, hy⟩).le

theorem esc_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → ExtMetric (Space d)} (hm : Measurable fun ω => (E ω).fam) (hE : ∀ᵐ ω ∂P, IsLocallyRegular (E ω)) (N i : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k, P {ω | (E ω).fam ∈ escSet N i k}ᶜ ≤ ε := by
  have h1 : Tendsto (fun k => P {ω | (E ω).fam ∈ escSet N i k}ᶜ) atTop (𝓝 (P (⋂ k, {ω | (E ω).fam ∈ escSet N i k}ᶜ))) :=
    tendsto_measure_iInter_atTop (fun k => (hm (measurableSet_escSet N i k)).compl.nullMeasurableSet) (fun k k' h => compl_subset_compl.2 fun ω hω => escSet_mono h hω) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ k, {ω | (E ω).fam ∈ escSet N i k}ᶜ) = 0 := by
    refine measure_mono_null (show _ ⊆ {ω | ¬ IsLocallyRegular (E ω)} from fun ω hω hr => ?_) (ae_iff.1 hE)
    obtain ⟨k, hk⟩ := exists_escSet hr N i
    exact mem_iInter.1 hω k hk
  rw [h2] at h1
  exact (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists

theorem esc_of_sets {D : ℕ → ExtMetric (Space d)} (hD : ∀ n, IsLocallyRegular (D n)) (h : ∀ N i : ℕ, ∃ k, ∀ᶠ n in atTop, (D n).fam ∈ escSet N i k) : Esc D := by
  intro V hV ϱ hϱ
  refine unif (p := fun n c => ∀ x ∈ V, ∀ y, y ∉ obox x ϱ → c ≤ D n (x, y)) (fun n c c' hc h x hx y hy => hc.trans (h x hx y hy)) (fun n => esc_one (hD n) hV hϱ) ?_
  obtain ⟨m, hm⟩ := exists_bigPoly hV
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hϱ
  obtain ⟨k, hk⟩ := h (2 ^ m) i
  refine ⟨((k : ℝ≥0∞) + 1)⁻¹, ENNReal.inv_pos.2 (by finiteness), hk.mono fun n hn x hx y hy => le_of_escSet (hD n) hn ?_ fun h => hy fun j => (h j).trans hi⟩
  have := hm hx
  rw [coe_bigPoly] at this
  push_cast; exact this

end AlmostSureLFPP.Rwl
