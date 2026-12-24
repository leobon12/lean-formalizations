import AllChargeCovariance.CloSw
import NonposCharge.Proofs.S12CloD

/-!
# A label is rarely far, abstract form

* `exists_diagonal`: countably many families of events with probabilities tending to `0` are absorbed by one family.
* `tendsto_zero_of_no_limit`: let `E_k` be random metrics with one law of `(E_k(·,·;F))_F`. If no sequence of outcomes in the events `G_{n_i}`, `n_i → ∞`, has `E_{n_i} → Z` with `Z` locally regular, then
  `P_k(G_k) → 0`. The probability spaces may depend on `k` and the events need not be measurable.
* `far_rare`: with `T_k` (the metric of the pushed field) close to `E_k`, and `M_k` close to `T_k` in charts `ψ_k → id`, the events "`(M_k, E_k)` is certified and far" have probabilities tending to `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Clo
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.Clo12

variable {d : ℕ}

theorem exists_diagonal {I : Type*} [Countable I] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {B : I → ∀ k, Set (Ω k)}
    (h : ∀ i, Tendsto (fun k => P k (B i k)) atTop (𝓝 0)) :
    ∃ N : ∀ k, Set (Ω k), Tendsto (fun k => P k (N k)) atTop (𝓝 0) ∧ ∀ i, ∀ᶠ k in atTop, B i k ⊆ N k := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨fun _ => ∅, by simp, fun i => (hI.false i).elim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let s : ℕ → ℕ → ℝ≥0∞ := fun j k => ∑ i ∈ Finset.range (j + 1), P k (B (e i) k)
  have hs : ∀ j, Tendsto (s j) atTop (𝓝 0) := fun j => by simpa using tendsto_finsetSum (Finset.range (j + 1)) fun i _ => h (e i)
  let δ : ℕ → ℝ≥0∞ := fun j => ((j : ℝ≥0∞) + 1)⁻¹
  have hδ0 : ∀ j, 0 < δ j := fun j => ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j, ENNReal.one_ne_top⟩)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, δ] using h1
  let J : ℕ → ℕ := fun k => Nat.findGreatest (fun j => s j k ≤ δ j) k
  have hev : ∀ j, ∀ᶠ k in atTop, s j k ≤ δ j ∧ j ≤ k := fun j =>
    (ENNReal.tendsto_nhds_zero.1 (hs j) (δ j) (hδ0 j)).and (eventually_ge_atTop j)
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun j => (hev j).mono fun k hk => Nat.le_findGreatest hk.2 hk.1
  refine ⟨fun k => ⋃ i ∈ Finset.range (J k + 1), B (e i) k, ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hδ.comp hJ) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev 0] with k hk
    exact (measure_biUnion_finset_le _ _).trans (Nat.findGreatest_spec (P := fun j => s j k ≤ δ j) hk.2 hk.1)
  · obtain ⟨j, rfl⟩ := he i
    filter_upwards [hJ.eventually_ge_atTop j] with k hk
    exact subset_biUnion_of_mem (u := fun i => B (e i) k) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))

section
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {D₀ : Ω₀ → ExtMetric (Space d)}

theorem tendsto_zero_of_no_limit (hm₀ : Measurable fun ω => (D₀ ω).fam) (hr₀ : ∀ᵐ ω ∂ρ, IsLocallyRegular (D₀ ω))
    {E : ∀ k, Ω k → ExtMetric (Space d)} (hm : ∀ k, AEMeasurable (fun ω => (E k ω).fam) (P k))
    (hlaw : ∀ k, (P k).map (fun ω => (E k ω).fam) = ρ.map fun ω => (D₀ ω).fam) (G : ∀ k, Set (Ω k))
    (hG : ∀ Z : ExtMetric (Space d), IsLocallyRegular Z → ∀ (n : ℕ → ℕ) (ω : ∀ i, Ω (n i)), Tendsto n atTop atTop → (∀ i, ω i ∈ G (n i)) →
      Tendsto (fun i => (E (n i) (ω i)).fam) atTop (𝓝 Z.fam) → False) : Tendsto (fun k => P k (G k)) atTop (𝓝 0) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  let m : ProbabilityMeasure (FamLSC d) := ⟨ρ.map fun ω => (D₀ ω).fam, (Measure.isProbabilityMeasure_map_iff hm₀.aemeasurable).2 inferInstance⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨A, hA, hFA, hle⟩ := exists_closed (μ := fun _ => m) (m := m) tendsto_const_nhds hm₀ rfl (isClosed_diagonal (X := FamLSC d))
    (fun k => (fun ω => (E k ω).fam) '' G k) (by
      filter_upwards [hr₀] with x hx
      rintro ⟨n, z, y', hn, hz, hlim, hxy⟩
      choose ω hω hωz using hz
      have hy : (D₀ x).fam = y' := hxy
      refine hG (D₀ x) hx n ω hn hω ?_
      simp only [hωz, hy]; exact hlim) hε
  filter_upwards [hFA, hle] with k h1 h2
  calc P k (G k) ≤ P k ((fun ω => (E k ω).fam) ⁻¹' A) := measure_mono fun ω hω => h1 ⟨ω, hω, rfl⟩
    _ = (ρ.map fun ω => (D₀ ω).fam) A := by rw [← hlaw k, Measure.map_apply_of_aemeasurable (hm k) hA.measurableSet]
    _ ≤ ε := by
      refine le_trans (measure_mono fun y hy => ?_) h2
      exact ⟨y, hy, rfl⟩

/-- Units in compact sets: a subsequence converges. -/
theorem exists_subseq_units {κ : ℕ → ℕ → PosReal} (hκ : ∀ j, ∃ a b : ℝ, 0 < a ∧ ∀ k, a ≤ κ k j ∧ (κ k j : ℝ) ≤ b) :
    ∃ (φ : ℕ → ℕ) (κ₀ : ℕ → PosReal), StrictMono φ ∧ ∀ j, Tendsto (fun k => κ (φ k) j) atTop (𝓝 (κ₀ j)) := by
  choose a b ha hab using hκ
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_univ_pi fun j => isCompact_Icc (a := a j) (b := b j)).tendsto_subseq (x := fun k j => (κ k j : ℝ))
    fun k j _ => hab j k
  exact ⟨φ, fun j => ⟨x j, (ha j).trans_le (hx j (mem_univ j)).1⟩, hφ, fun j => tendsto_subtype_rng.2 (tendsto_pi_nhds.1 hlim j)⟩

/-- **A label is rarely far**, abstract form. `E_k = D_{η_k}`, `T_k = D` of the pushed field, `M_k` the pulled-back metric, all in the coordinates of the label. -/
theorem far_rare (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ b : ℕ) {m A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hm₀ : Measurable fun ω => (D₀ ω).fam) (hr₀ : ∀ᵐ ω ∂ρ, IsLocallyRegular (D₀ ω)) {E T M : ∀ k, Ω k → ExtMetric (Space d)}
    (hE : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (E k ω)) (hT : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (T k ω)) (hM : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (M k ω))
    (hm : ∀ k, AEMeasurable (fun ω => (E k ω).fam) (P k)) (hlaw : ∀ k, (P k).map (fun ω => (E k ω).fam) = ρ.map fun ω => (D₀ ω).fam)
    (hTE : ∀ U ∈ 𝓝ˢ (diagonal (FamLSC d)), Tendsto (fun k => P k {ω | ((T k ω).fam, (E k ω).fam) ∉ U}) atTop (𝓝 0))
    {ψ : ℕ → Space d → Space d} (hψ : ChartTo ψ)
    (hMT : ∀ (G : Polycube d) (θ : ℝ≥0∞), 1 < θ → Tendsto (fun k => P k {ω | ¬ ∀ x ∈ (G : Set (Space d)), ∀ y ∈ (G : Set (Space d)),
      intDist (T k ω) (ψ k '' G) (ψ k x) (ψ k y) ≤ θ * intDist (M k ω) G x y ∧
        intDist (M k ω) G x y ≤ θ * intDist (T k ω) (ψ k '' G) (ψ k x) (ψ k y)}) atTop (𝓝 0))
    {κ : ℕ → ℕ → PosReal} (hκ : ∀ j, ∃ a b : ℝ, 0 < a ∧ ∀ k, a ≤ κ k j ∧ (κ k j : ℝ) ≤ b) {f : ∀ k, Ω k → ℕ → Space d → ℝ} (hf : ∀ k ω l, Continuous (f k ω l)) :
    Tendsto (fun k => P k {ω | |f k ω b 0| ≤ m ∧ (∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q (κ k) (κ k) (f k ω) (M k ω) (E k ω) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J) ∧
      IsFar ε A (labelMet ξ (κ k) (f k ω) (M k ω) 0 b) (labelMet ξ (κ k) (f k ω) (E k ω) 0 b)}) atTop (𝓝 0) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  let _ := metrizableSpaceMetric (FamLSC d)
  let θ : ℕ → ℝ≥0∞ := fun n => 1 + ((n : ℝ≥0∞) + 1)⁻¹
  have hθ1 : ∀ n, 1 < θ n := fun n => ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
  have hθ : Tendsto θ atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).const_add 1
    simpa [Function.comp_def, θ] using h1
  let U : ℕ → Set (FamLSC d × FamLSC d) := fun n => {p | dist p.1 p.2 < 1 / ((n : ℝ) + 1)}
  have hU : ∀ n, U n ∈ 𝓝ˢ (diagonal (FamLSC d)) := fun n => (isOpen_lt continuous_dist continuous_const).mem_nhdsSet.2 fun p hp => by
    rw [mem_diagonal_iff] at hp
    change dist p.1 p.2 < 1 / ((n : ℝ) + 1)
    rw [hp, dist_self]; exact Nat.one_div_pos_of_nat
  obtain ⟨N₁, hN₁, hB₁⟩ := exists_diagonal fun n => hTE (U n) (hU n)
  obtain ⟨N₂, hN₂, hB₂⟩ := exists_diagonal (I := Polycube d × ℕ) fun i => hMT i.1 (θ i.2) (hθ1 i.2)
  let R : ∀ k, Set (Ω k) := fun k => {ω | ¬ (IsLocallyRegular (E k ω) ∧ IsLocallyRegular (T k ω) ∧ IsLocallyRegular (M k ω))}
  have hR : ∀ k, P k (R k) = 0 := fun k => ae_iff.1 ((hE k).and ((hT k).and (hM k)))
  set G : ∀ k, Set (Ω k) := fun k => {ω | |f k ω b 0| ≤ m ∧ (∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q (κ k) (κ k) (f k ω) (M k ω) (E k ω) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J) ∧
      IsFar ε A (labelMet ξ (κ k) (f k ω) (M k ω) 0 b) (labelMet ξ (κ k) (f k ω) (E k ω) 0 b)} with hGdef
  have key : Tendsto (fun k => P k (G k \ (N₁ k ∪ N₂ k ∪ R k))) atTop (𝓝 0) := by
    refine tendsto_zero_of_no_limit hm₀ hr₀ hm hlaw _ fun Z hZ n ω hn hω hlim => ?_
    have r1 : ∀ i, IsLocallyRegular (E (n i) (ω i)) ∧ IsLocallyRegular (T (n i) (ω i)) ∧ IsLocallyRegular (M (n i) (ω i)) := fun i =>
      not_not.1 fun h => (hω i).2 (Or.inr h)
    have hTlim : Tendsto (fun i => (T (n i) (ω i)).fam) atTop (𝓝 Z.fam) := by
      refine (tendsto_iff_of_dist (f₁ := fun i => (E (n i) (ω i)).fam) ?_).1 hlim
      refine Metric.tendsto_atTop'.2 fun e he => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hn.eventually (hB₁ j))
      refine ⟨i₀, fun i hi => ?_⟩
      have h1 : ((T (n i) (ω i)).fam, (E (n i) (ω i)).fam) ∈ U j := not_not.1 fun h => (hω i).2 (Or.inl (Or.inl (hi₀ i hi.le h)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact lt_trans h1 hj
    have hcl : ChartClose (fun i => M (n i) (ω i)) (fun i => T (n i) (ω i)) fun i => ψ (n i) := fun F t ht => by
      obtain ⟨j, hj⟩ := (hθ.eventually (gt_mem_nhds ht)).exists
      filter_upwards [hn.eventually (hB₂ (F, j))] with i hi x hx y hy
      have h1 := not_not.1 fun h => (hω i).2 (Or.inl (Or.inr (hi h)))
      exact ⟨(h1 x hx y hy).1.trans (mul_le_mul' hj.le le_rfl), (h1 x hx y hy).2.trans (mul_le_mul' hj.le le_rfl)⟩
    obtain ⟨φ, hφ, hsw⟩ := exists_swLim_of_chart (hψ.comp hn) hcl (fun i => (r1 i).2.2) (fun i => (r1 i).2.1) hZ (swLim_of_fam hZ hTlim)
    obtain ⟨χ, κ₀, hχ, hκ₀⟩ := exists_subseq_units (κ := fun i => κ (n (φ i))) fun j => by
      obtain ⟨a, b, ha, h⟩ := hκ j
      exact ⟨a, b, ha, fun i => h _⟩
    exact not_far hd hξ q L J₀ (hsw.comp hχ.tendsto_atTop) (((swLim_of_fam hZ hlim).comp hφ.tendsto_atTop).comp hχ.tendsto_atTop)
      (fun i => (r1 _).2.2) (fun i => (r1 _).1) hZ (κ := fun i => κ (n (φ (χ i)))) (κ' := fun i => κ (n (φ (χ i)))) (κ₀ := κ₀)
      (f := fun i => f (n (φ (χ i))) (ω (φ (χ i)))) (fun i l => hf _ _ l) hκ₀ hκ₀ (fun i => (hω (φ (χ i))).1.2.1) (b := b) (m := m)
      (fun i => (hω (φ (χ i))).1.1) hA hε fun i => (hω (φ (χ i))).1.2.2
  have hsum : Tendsto (fun k => P k (G k \ (N₁ k ∪ N₂ k ∪ R k)) + (P k (N₁ k) + P k (N₂ k))) atTop (𝓝 0) := by simpa using key.add (hN₁.add hN₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun k => ?_
  calc P k (G k) ≤ P k ((G k \ (N₁ k ∪ N₂ k ∪ R k)) ∪ (N₁ k ∪ N₂ k ∪ R k)) := measure_mono fun ω hω => by
        by_cases h : ω ∈ N₁ k ∪ N₂ k ∪ R k
        · exact Or.inr h
        · exact Or.inl ⟨hω, h⟩
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (by
        rw [hR k, add_zero]; exact measure_union_le _ _)))

end

end AllChargeCovariance.Clo
