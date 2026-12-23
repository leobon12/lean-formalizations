import NonposCharge.Proofs.S10CanF
import NonposCharge.Proofs.S10Sys
import NonposCharge.Proofs.S16EscFld

/-!
# Proposition 10.5 (`prop:canonsystem`), part (b): the variable of the shell

`shellDist_dMet`: for the approximations it is `T_t/a_t`. `shellDist_le_limit`: `𝖳_D ≤ c` if `𝖳_{D_k} ≤ c` for all `k`. `aemeasurable_shellDist`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

theorem isCompact_shellB : IsCompact (cbox (0 : Space d) 2 \ obox 0 1) :=
  (HigherDimLFPP.Osc.isCompact_box _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem isCompact_sph (z : Space d) (r : ℝ) : IsCompact (lsph z r) := (HigherDimLFPP.Osc.isCompact_box z r).diff (HigherDimLFPP.DGZ.isOpen_obox z r)

theorem isConnected_shellB (hd : 2 ≤ d) : IsConnected (cbox (0 : Space d) 2 \ obox 0 1) := isConnected_shell_S11Fin hd one_pos one_le_two

theorem EpiLim.comp {D : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)} (h : EpiLim D E) {φ : ℕ → ℕ} (hφ : StrictMono φ) : EpiLim (D ∘ φ) E where
  up V hV hVc x y x₀ y₀ c c₀ hx hy hc hle := by
    have hinj := hφ.injective
    have key : ∀ {β : Type} [TopologicalSpace β] (u : ℕ → β) (u₀ : β), Tendsto u atTop (𝓝 u₀) →
        Tendsto (Function.extend φ u fun _ => u₀) atTop (𝓝 u₀) := fun u u₀ hu => by
      refine tendsto_nhds.2 fun O hO h0 => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hO.mem_nhds h0))
      refine eventually_atTop.2 ⟨φ N, fun n hn => ?_⟩
      by_cases hr : ∃ k, φ k = n
      · obtain ⟨k, rfl⟩ := hr
        change Function.extend φ u (fun _ => u₀) (φ k) ∈ O
        rw [hinj.extend_apply]
        exact hN k (hφ.le_iff_le.1 hn)
      · change Function.extend φ u (fun _ => u₀) n ∈ O
        rw [Function.extend_apply' _ _ _ hr]; exact h0
    refine h.up V hV hVc _ _ x₀ y₀ _ c₀ (key x x₀ hx) (key y y₀ hy) (key c c₀ hc) (hφ.tendsto_atTop.frequently (hle.mono fun k hk => ?_))
    rw [hinj.extend_apply, hinj.extend_apply, hinj.extend_apply]
    exact hk
  lo x₀ y₀ c hlt := by
    obtain ⟨x, y, hx, hy, h1⟩ := h.lo x₀ y₀ c hlt
    exact ⟨x ∘ φ, y ∘ φ, hx.comp hφ.tendsto_atTop, hy.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually h1⟩

/-- `T^∞ ≥ 𝖳_D` for the limit. -/
theorem shellDist_le_limit (hd : 2 ≤ d) {D : ℕ → ExtMetric (Space d)} {D₀ : ExtMetric (Space d)} (h : EpiLim D D₀) {c : ℝ≥0∞} (hc : ∀ k, shellDist (D k) ≤ c) :
    shellDist D₀ ≤ c := by
  rcases eq_top_or_lt_top c with rfl | hc'
  · exact le_top
  have h1 : ∀ k : ℕ, ∃ p : Space d × Space d, p.1 ∈ lsph (0 : Space d) 1 ∧ p.2 ∈ lsph (0 : Space d) 2 ∧
      intDist (D k) (cbox 0 2 \ obox 0 1) p.1 p.2 ≤ c + ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
    have h2 : shellDist (D k) < c + ((k : ℝ≥0∞) + 1)⁻¹ :=
      (hc k).trans_lt (ENNReal.lt_add_right hc'.ne (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)))
    obtain ⟨x, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨hx, h4⟩ := iInf_lt_iff.1 h3
    obtain ⟨y, h5⟩ := iInf_lt_iff.1 h4
    obtain ⟨hy, h6⟩ := iInf_lt_iff.1 h5
    exact ⟨(x, y), hx, hy, h6.le⟩
  choose p hp1 hp2 hp3 using h1
  obtain ⟨q, hq, φ, hφ, hlim⟩ := ((isCompact_sph (0 : Space d) 1).prod (isCompact_sph (0 : Space d) 2)).tendsto_subseq (x := p) fun k => ⟨hp1 k, hp2 k⟩
  have h7 : Tendsto (fun k : ℕ => c + ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 c) := by
    have h8 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
    simpa only [add_zero] using tendsto_const_nhds.add h8
  have h9 := (h.comp hφ).up _ isCompact_shellB (isConnected_shellB hd) _ _ q.1 q.2 _ c ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)
    (h7.comp hφ.tendsto_atTop) (Eventually.of_forall fun k => hp3 (φ k)).frequently
  exact ((iInf₂_le q.1 hq.1).trans (iInf₂_le q.2 hq.2)).trans h9

/-- For the approximations `𝖳 = T_t/a_t`. -/
theorem shellDist_dMet [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) (o : Ω) :
    shellDist (S.dMet ξ t o) = ENNReal.ofReal (S.a ξ t)⁻¹ * S.T ξ t o := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc0 : ENNReal.ofReal (S.a ξ t)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (S.a_pos hξ t))).ne'
  apply le_antisymm
  · rw [Setup.T, crossing_eq_shell hd0 ξ (S.sharp t o).continuous, weightedSetDistanceIn, ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
    exact le_iInf fun p => ((iInf₂_le p.1.1 p.1.2).trans (iInf₂_le p.2.1 p.2.2)).trans (Apx.intDist_dMet_le S hξ t o _ _ _)
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_trans ?_ (le_intDist _ _ x y)
    rw [S.dMet_apply hξ]
    exact mul_le_mul' le_rfl (iInf_le (fun p : lsph (0 : Space d) 1 × lsph (0 : Space d) 2 => weightedDistanceIn ξ (S.sharp t o) univ p.1 p.2) (⟨x, hx⟩, ⟨y, hy⟩))

/-- `𝖳_X` is a lower semicontinuous function of the family of internal metrics, so it is measurable for a random locally regular metric. -/
theorem aemeasurable_shellDist (hd : 2 ≤ d) {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {X : Y → ExtMetric (Space d)} (hX : Measurable X)
    (hr : ∀ᵐ y ∂μ, IsLocallyRegular (X y)) : AEMeasurable (fun y => shellDist (X y)) μ := by
  have : CompactSpace (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)) :=
    isCompact_iff_compactSpace.1 ((isCompact_sph _ _).prod (isCompact_sph _ _))
  let F : Sys.Fam (univ : Set (Space d)) → ℝ≥0∞ := fun m => ⨅ q : (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)),
    Sys.outD m (cbox 0 2 \ obox 0 1) q.1.1 q.1.2
  have hF : LowerSemicontinuous F := Appendix.lowerSemicontinuous_iInf_compact_parameter
    (f := fun p : Sys.Fam (univ : Set (Space d)) × (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)) => Sys.outD p.1 (cbox 0 2 \ obox 0 1) p.2.1.1 p.2.1.2)
    (Sys.lsc_outD continuous_fst (fun O _ => Sys.isOpen_const_sub _ O) (by fun_prop) (by fun_prop))
  have : ∀ i : Sys.Idx (univ : Set (Space d)), SecondCountableTopology (LSCOn i.1.1) := fun i => by
    have := (lscOn_compact_metrizable i.1.1).1
    have := (lscOn_compact_metrizable i.1.1).2
    exact secondCountable_of_compact _
  refine ⟨fun y => F (Sys.famO univ (X y)), hF.measurable.comp ((Sys.measurable_famO univ).comp hX), ?_⟩
  filter_upwards [hr] with y hy
  have e : ∀ x z : Space d, Sys.outD (Sys.famO univ (X y)) (cbox 0 2 \ obox 0 1) x z = intDist (X y) (cbox 0 2 \ obox 0 1) x z :=
    fun x z => Sys.outD_famO isOpen_univ hy isCompact_shellB (isConnected_shellB hd) (subset_univ _) x z
  change _ = ⨅ q : (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)), Sys.outD _ _ q.1.1 q.1.2
  simp only [e]
  rw [shellDist, intSetDist, iInf_subtype, iInf_prod]
  simp only [mem_prod, iInf_and]
  refine iInf_congr fun x => ?_
  rw [iInf_comm]

end NonposCharge.Proofs.S10Can
