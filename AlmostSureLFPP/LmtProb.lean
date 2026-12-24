import AlmostSureLFPP.LmtReg
import AlmostSureLFPP.LmtCore
import NonposCharge.Proofs.S15Pin

/-!
# Step B7, fourth part: the probability of a bad event for one weight

`Near` with `C = 1` says that `Φ_n = (e^{ψ f_i}T_n)_i` converges in probability to `Ψ = (e^{ψ f_i}·D(h))_i` in the compact metrizable space `(LSC d)^ℕ`.
**The bad events need not be measurable.** Let `A_J` be bad events for `n_J` on which `dist(Ψ,Φ_{n_J}) < 1/(J+1)`, with outer measure `≥ e/2`. The preimages under `Ψ` of the closures of `⋃_{J ≥ N} Ψ(A_J)` are (null) measurable and decrease, so their intersection has probability `≥ e/2`:
it contains a good point `ω'`, and `Ψ(ω') = lim Ψ(ω_k)` with `ω_k ∈ A_{J_k}`. So J16 is not needed. The limit metrics `D(h(ω_k))` vary with `k`; this is the reason for the diagonal argument of `LmtCore`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Lmt
open Skel

/-! ### Limit points of images of arbitrary sets -/

/-- Sets `A_J` of outer measure `≥ e > 0` and a random element `Ψ` of a metric space: a full set `G` contains `ω'` such that `Ψ(ω')` is a limit point of points of `Ψ(A_J)`, `J → ∞`. The sets `A_J` are arbitrary. -/
theorem exists_limit_point {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {P : Measure Ω} [IsFiniteMeasure P] {Ψ : Ω → X} (hΨ : AEMeasurable Ψ P) {A : ℕ → Set Ω} {e : ℝ≥0∞} (he : e ≠ 0)
    (hA : ∀ J, e ≤ P (A J)) {G : Set Ω} (hG : P Gᶜ = 0) : ∃ ω' ∈ G, ∀ k : ℕ, ∃ J ≥ k, ∃ ω ∈ A J, dist (Ψ ω) (Ψ ω') < 1 / ((k : ℝ) + 1) := by
  let V : ℕ → Set Ω := fun N => Ψ ⁻¹' closure (⋃ J ≥ N, Ψ '' A J)
  have hV : ∀ N, NullMeasurableSet (V N) P := fun N => hΨ.nullMeasurableSet_preimage isClosed_closure.measurableSet
  have hanti : Antitone V := fun N N' h => preimage_mono (closure_mono (iUnion₂_mono' fun J hJ => ⟨J, h.trans hJ, le_rfl⟩))
  have h1 : ∀ N, e ≤ P (V N) := fun N => (hA N).trans (measure_mono fun ω hω => subset_closure (mem_iUnion₂.2 ⟨N, le_rfl, mem_image_of_mem _ hω⟩))
  have h2 : e ≤ P (⋂ N, V N) := ge_of_tendsto' (tendsto_measure_iInter_atTop hV hanti ⟨0, measure_ne_top _ _⟩) h1
  obtain ⟨ω', h3, h4⟩ : ((⋂ N, V N) ∩ G).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h3 : ⋂ N, V N ⊆ Gᶜ := fun ω h1 h2 => (h ▸ (⟨h1, h2⟩ : ω ∈ (⋂ N, V N) ∩ G) : ω ∈ (∅ : Set Ω))
    exact he (le_zero_iff.1 (h2.trans ((measure_mono h3).trans hG.le)))
  refine ⟨ω', h4, fun k => ?_⟩
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 h3 k) (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨J, hJ, ω, hω, rfl⟩ := mem_iUnion₂.1 hy
  exact ⟨J, hJ, ω, hω, by rwa [dist_comm]⟩

/-! ### The event for one weight -/

variable {d : ℕ}

local instance lmtMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance lmtBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

theorem measurable_pLSC (ψ : ℝ) : Measurable (pLSC (d := d) ψ) := by
  have h : pLSC (d := d) ψ = NonposCharge.Proofs.plE ψ := funext fun φ => Subtype.ext <| funext fun p => by
    refine (pLSC_apply ψ φ p).trans ?_
    exact ST.lfppDist_eq_polygonal ψ φ.continuous p.1 p.2
  rw [h]; exact NonposCharge.Proofs.measurable_plE ψ

theorem kcomp_one {p : ℕ → LSC d × LSC d} (h : p ∈ KComp d 1) (i : ℕ) : (p i).1 = (p i).2 := Subtype.ext <| funext fun x => by
  have h1 := h i x
  simp only [inv_one, ENNReal.ofReal_one, one_mul] at h1
  exact le_antisymm h1.1 h1.2

/-- **One weight `e^{ψ f_i}`**: the probability that the local match fails in one of the two directions tends to `0`. -/
theorem tendsto_one (hd : 2 ≤ d) (hJa : StJ19a d) (hJb : StJ19b d) {ψ : ℝ} (hψ : 0 < ψ) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → LSCMetric (Space d)}
    (hgood : ∀ᵐ ω ∂P, Good ψ f (D ω)) {φ : ℕ → Ω → C(Space d, ℝ)} (hN : Near P ψ 1 f D φ) (i : ℕ) {cap η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    Tendsto (fun n => P {ω | ¬ (LocalMatch (wt ψ (D ω).toExtMetric (f i)) (pathMet ψ (φ n ω + f i)) 1 1 0 1 cap η ζ ∧ LocalMatch (pathMet ψ (φ n ω + f i)) (wt ψ (D ω).toExtMetric (f i)) 1 1 0 1 cap η ζ)}) atTop (𝓝 0) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := inferInstance
  let _ : MetricSpace (ℕ → LSC d) := metrizableSpaceMetric (ℕ → LSC d)
  set Ψ : Ω → ℕ → LSC d := fun ω j => ewLSC ψ (f j) (D ω) with hΨd
  set Φ : ℕ → Ω → ℕ → LSC d := fun n ω j => pLSC ψ (φ n ω + f j) with hΦd
  set X : ℕ → Set Ω := fun n => {ω | ¬ (LocalMatch (wt ψ (D ω).toExtMetric (f i)) (pathMet ψ (φ n ω + f i)) 1 1 0 1 cap η ζ ∧ LocalMatch (pathMet ψ (φ n ω + f i)) (wt ψ (D ω).toExtMetric (f i)) 1 1 0 1 cap η ζ)} with hX
  -- convergence in probability
  have hprob : ∀ e : ℝ, 0 < e → Tendsto (fun n => P {ω | e ≤ dist (Φ n ω) (Ψ ω)}) atTop (𝓝 0) := fun e he => by
    have hc1 : Continuous fun p : ℕ → LSC d × LSC d => fun j => (p j).1 := continuous_pi fun j => continuous_fst.comp (continuous_apply j)
    have hc2 : Continuous fun p : ℕ → LSC d × LSC d => fun j => (p j).2 := continuous_pi fun j => continuous_snd.comp (continuous_apply j)
    have h1 := hN.near {p | dist (fun j => (p j).2) (fun j => (p j).1) < e} (isOpen_lt (hc2.dist hc1) continuous_const) fun p hp => by
      have h2 : (fun j => (p j).2) = fun j => (p j).1 := funext fun j => (kcomp_one hp j).symm
      change dist _ _ < e
      rw [h2, dist_self]; exact he
    refine h1.congr fun n => congrArg P (Set.ext fun ω => ?_)
    exact not_lt (a := dist (Φ n ω) (Ψ ω)) (b := e)
  obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_iff_dist.2 hprob).exists_seq_tendsto_ae
  have hmeas : AEMeasurable Ψ P := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN.meas
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k => Φ (s (k + n₀))) (fun k => ?_) (hsae.mono fun ω h => h.comp (tendsto_add_atTop_nat n₀))
    exact AEMeasurable.of_eval fun j => (measurable_pLSC ψ).comp_aemeasurable ((hn₀ _ ((Nat.le_add_left n₀ k).trans hs.le_apply)).add_const _)
  set G : Set Ω := {ω | Good ψ f (D ω) ∧ Tendsto (fun k => Φ (s k) ω) atTop (𝓝 (Ψ ω))} with hG
  have hG0 : P Gᶜ = 0 := hgood.and hsae
  rw [ENNReal.tendsto_nhds_zero]
  by_contra hcon
  obtain ⟨e, hcon⟩ := not_forall.1 hcon
  obtain ⟨he, hfr⟩ := Classical.not_imp.1 hcon
  have hfr : ∃ᶠ n in atTop, ¬ P (X n) ≤ e := not_eventually.1 hfr
  have he2 : e / 2 ≠ 0 := (ENNReal.half_pos he.ne').ne'
  -- the sets `A_J`
  have hch : ∀ J : ℕ, ∃ n ≥ J, e / 2 ≤ P (X n ∩ {ω | dist (Φ n ω) (Ψ ω) < 1 / ((J : ℝ) + 1)} ∩ G) := fun J => by
    have h1 := (ENNReal.tendsto_nhds_zero.1 (hprob (1 / ((J : ℝ) + 1)) (by positivity))) (e / 2) (ENNReal.half_pos he.ne')
    obtain ⟨n, hn, h2, h3⟩ := (hfr.and_eventually (h1.and (eventually_ge_atTop J))).exists
    refine ⟨n, h3, not_lt.1 fun h4 => ?_⟩
    have h5 : X n ⊆ (X n ∩ {ω | dist (Φ n ω) (Ψ ω) < 1 / ((J : ℝ) + 1)} ∩ G) ∪ ({ω | 1 / ((J : ℝ) + 1) ≤ dist (Φ n ω) (Ψ ω)} ∪ Gᶜ) := fun ω hω => by
      by_cases h6 : ω ∈ G
      · by_cases h7 : dist (Φ n ω) (Ψ ω) < 1 / ((J : ℝ) + 1)
        · exact Or.inl ⟨⟨hω, h7⟩, h6⟩
        · exact Or.inr (Or.inl (not_lt.1 h7))
      · exact Or.inr (Or.inr h6)
    have h6 : P (X n) < e := by
      refine ((measure_mono h5).trans ((measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans_eq (by rw [hG0, add_zero])) _))).trans_lt ?_
      calc _ < e / 2 + e / 2 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (measure_ne_top P univ) (measure_mono (subset_univ _))) h4 h2
        _ = e := ENNReal.add_halves e
    exact hn h6.le
  choose n hn hAn using hch
  obtain ⟨ω', hω', hlim⟩ := exists_limit_point hmeas he2 hAn hG0
  choose J hJ ω hω hdist using hlim
  have h1k : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hJt : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  have hΨlim : Tendsto (fun k => Ψ (ω k)) atTop (𝓝 (Ψ ω')) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (hdist k).le) h1k)
  have hclose : ∀ {t : ℕ → ℕ} {x : ℕ → ℕ → LSC d}, Tendsto t atTop atTop → (∀ k, dist (x k) (Ψ (ω (t k))) ≤ 1 / ((t k : ℝ) + 1)) → Tendsto x atTop (𝓝 (Ψ ω')) := fun {t x} ht hx => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (Ψ (ω (t k))) _).trans (add_le_add_left (hx k) _)) ?_)
    simpa using (h1k.comp ht).add ((tendsto_iff_dist_tendsto_zero.1 hΨlim).comp ht)
  -- the setting of the deterministic part, with the weight `e^{ψ f_i}` in the metrics
  have hgk : ∀ k, Good ψ f (D (ω k)) := fun k => (hω k).2.1
  obtain ⟨M', hM', hLim⟩ := exists_shift hψ hf hω'.1 i
  choose D' hD' hLim' using fun k => exists_shift hψ hf (hgk k) i
  have hN' : ∀ k : ℕ, ∃ N, ∀ m ≥ N, dist (Φ (s m) (ω k)) (Ψ (ω k)) ≤ 1 / ((k : ℝ) + 1) := fun k =>
    eventually_atTop.1 (((tendsto_iff_dist_tendsto_zero.1 (hω k).2.2).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))))
  choose N hN' using hN'
  have hdiag : Diag ψ (fun j => f j - f i) M' D' (fun k m => φ (s m) (ω k) + f i) N :=
    { row := fun k => hLim' k _ fun j => tendsto_pi_nhds.1 (hω k).2.2 j
      diag := fun t m ht hm => hLim _ fun j => tendsto_pi_nhds.1 (hclose (x := fun k => Φ (s (m k)) (ω (t k))) ht.tendsto_atTop fun k => hN' _ _ (hm k)) j }
  have hφ : Lim ψ 1 (fun j => f j - f i) M' fun k => φ (n (J k)) (ω k) + f i := hLim _ fun j => tendsto_pi_nhds.1 (hclose (t := id) (x := fun k => Φ (n (J k)) (ω k)) tendsto_id fun k =>
    ((hω k).1.2.le.trans (one_div_le_one_div_of_le (by positivity) (by have : (k : ℝ) ≤ J k := by exact_mod_cast hJ k
                                                                       simpa using this)))) j
  obtain ⟨k, h1, h2⟩ := ((match_to hd hJa hJb hφ hdiag (cap := cap) hη hζ).and (match_from hd hJa hJb hφ hdiag (cap := cap) hη hζ)).exists
  rw [hD'] at h1 h2
  exact (hω k).1.1 ⟨h1, h2⟩

end AlmostSureLFPP.Lmt
