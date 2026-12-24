import AllChargeCovariance.DenSide
import AllChargeCovariance.CloRare

/-!
# A label is rarely far, abstract one-sided form

`up_of_chart`: a one-sided comparison of `M_k` with `T_k` in charts `ψ_k → id` gives `Up M X` if `T_k → X`. `far_rare'`: as `Clo.far_rare`, but `M_k` is compared with `T_k` in one direction only, and the
second metric of the label is `E_k`, which is close to a metric `E'_k` of fixed law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Den
open NonposCharge.Proofs.S10Loc AllChargeCovariance.Clo
open NonposCharge.Proofs.Clo12 hiding path_close not_far continuous_affE

variable {d : ℕ}

theorem le_of_factor {a c : ℝ≥0∞} (h : ∀ θ : ℝ≥0∞, 1 < θ → a ≤ θ * c) : a ≤ c := by
  by_contra hlt
  obtain ⟨m, h1, h2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨θ, hθ, h3⟩ := exists_factor h1
  exact absurd ((h θ hθ).trans h3) (not_le.2 h2)

theorem up_of_chart {M T : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)} {ψ : ℕ → Space d → Space d} (hψ : ChartTo ψ)
    (hlow : ∀ (G : Polycube d) (θ : ℝ≥0∞), 1 < θ → ∀ᶠ k in atTop, ∀ x ∈ (G : Set (Space d)), ∀ y ∈ (G : Set (Space d)), intDist (T k) (ψ k '' G) (ψ k x) (ψ k y) ≤ θ * intDist (M k) G x y)
    (hT : ∀ k, IsLocallyRegular (T k)) (hX : IsLocallyRegular X) (hTX : SwLim T X) : Up M X := by
  intro φ hφ V hV hVc u v x y hu hv c hc hle
  have huV : ∀ k, u k ∈ V ∧ v k ∈ V := fun k => Sys.mem_of_intDist_lt ((hle k).trans_lt hc)
  have hxV : x ∈ V := hV.isClosed.mem_of_tendsto hu (Eventually.of_forall fun k => (huV k).1)
  have hyV : y ∈ V := hV.isClosed.mem_of_tendsto hv (Eventually.of_forall fun k => (huV k).2)
  rw [← Sys.outD_famO isOpen_univ hX hV hVc (subset_univ V)]
  refine iSup₂_le fun F hF => le_of_factor fun θ hθ => ?_
  have hVF : V ⊆ (F.1 : Set (Space d)) := hF.trans interior_subset
  rw [Sys.evF, dite_eq_left ⟨hVF hxV, hVF hyV⟩]
  refine (hX.fam_apply F.1 _).le.trans ?_
  obtain ⟨F₀, h1, h2, h3⟩ := exists_polycube hV hVc isOpen_interior hF
  obtain ⟨F₁, h4, h5, h6⟩ := exists_polycube F₀.isCompact h3 isOpen_interior h2
  refine (Bind.intDist_anti X (h5.trans interior_subset) x y).trans ?_
  rcases eq_or_ne θ ∞ with rfl | hθt
  · rcases eq_or_ne c 0 with rfl | h0
    · have h7 := hlow F₀ 2 ENNReal.one_lt_two
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hφ.eventually (h7.and (hψ.image_sub F₀.isCompact isOpen_interior h4)))
      have ht : Tendsto (fun i : ℕ => i + i₀) atTop atTop := tendsto_add_atTop_nat i₀
      rw [mul_zero]
      refine (hTX.comp (hφ.comp ht)).up (fun k => hT _) hX F₁.isCompact h6 ((hψ.comp (hφ.comp ht)).tendsto hV (hu.comp ht) (Eventually.of_forall fun k => (huV _).1))
        ((hψ.comp (hφ.comp ht)).tendsto hV (hv.comp ht) (Eventually.of_forall fun k => (huV _).2)) ENNReal.zero_lt_top fun k => ?_
      obtain ⟨g1, g2⟩ := hi₀ (k + i₀) (Nat.le_add_left _ _)
      refine (Bind.intDist_anti _ (g2.trans interior_subset) _ _).trans ((g1 _ (interior_subset (h1 (huV _).1)) _ (interior_subset (h1 (huV _).2))).trans ?_)
      exact (mul_le_mul' le_rfl ((Bind.intDist_anti _ (h1.trans interior_subset) _ _).trans (hle _))).trans (by simp)
    · rw [ENNReal.top_mul h0]; exact le_top
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hφ.eventually ((hlow F₀ θ hθ).and (hψ.image_sub F₀.isCompact isOpen_interior h4)))
  have ht : Tendsto (fun i : ℕ => i + i₀) atTop atTop := tendsto_add_atTop_nat i₀
  refine (hTX.comp (hφ.comp ht)).up (fun k => hT _) hX F₁.isCompact h6 ((hψ.comp (hφ.comp ht)).tendsto hV (hu.comp ht) (Eventually.of_forall fun k => (huV _).1))
    ((hψ.comp (hφ.comp ht)).tendsto hV (hv.comp ht) (Eventually.of_forall fun k => (huV _).2)) (ENNReal.mul_lt_top hθt.lt_top hc) fun k => ?_
  obtain ⟨g1, g2⟩ := hi₀ (k + i₀) (Nat.le_add_left _ _)
  refine (Bind.intDist_anti _ (g2.trans interior_subset) _ _).trans ((g1 _ (interior_subset (h1 (huV _).1)) _ (interior_subset (h1 (huV _).2))).trans ?_)
  exact mul_le_mul' le_rfl ((Bind.intDist_anti _ (h1.trans interior_subset) _ _).trans (hle _))

section
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {ρ : Measure Ω₀} [IsProbabilityMeasure ρ] {D₀ : Ω₀ → ExtMetric (Space d)}

/-- **A label is rarely far**, abstract form, one-sided. `E'_k = D_{η_k}`, `T_k = D` of the pushed field, `M_k` the pulled-back metric, `E_k ≈ E'_k`, all in the coordinates of the label. -/
theorem far_rare' (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ b : ℕ) {m A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hm₀ : Measurable fun ω => (D₀ ω).fam) (hr₀ : ∀ᵐ ω ∂ρ, IsLocallyRegular (D₀ ω)) {E E' T M : ∀ k, Ω k → ExtMetric (Space d)}
    (hE : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (E k ω)) (hE' : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (E' k ω)) (hT : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (T k ω)) (hM : ∀ k, ∀ᵐ ω ∂P k, IsLocallyRegular (M k ω))
    (hm : ∀ k, AEMeasurable (fun ω => (E' k ω).fam) (P k)) (hlaw : ∀ k, (P k).map (fun ω => (E' k ω).fam) = ρ.map fun ω => (D₀ ω).fam)
    (hTE : ∀ U ∈ 𝓝ˢ (diagonal (FamLSC d)), Tendsto (fun k => P k {ω | ((T k ω).fam, (E' k ω).fam) ∉ U}) atTop (𝓝 0))
    {ψ : ℕ → Space d → Space d} (hψ : ChartTo ψ)
    (hMT : ∀ (G : Polycube d) (θ : ℝ≥0∞), 1 < θ → Tendsto (fun k => P k {ω | ¬ ∀ x ∈ (G : Set (Space d)), ∀ y ∈ (G : Set (Space d)),
      intDist (T k ω) (ψ k '' G) (ψ k x) (ψ k y) ≤ θ * intDist (M k ω) G x y}) atTop (𝓝 0))
    (hEE : ∀ (G : Polycube d) (θ : ℝ≥0∞), 1 < θ → Tendsto (fun k => P k {ω | ¬ ∀ x ∈ (G : Set (Space d)), ∀ y ∈ (G : Set (Space d)),
      intDist (E' k ω) G x y ≤ θ * intDist (E k ω) G x y ∧ intDist (E k ω) G x y ≤ θ * intDist (E' k ω) G x y}) atTop (𝓝 0))
    {κ : ℕ → PosReal} {f : ∀ k, Ω k → ℕ → Space d → ℝ} (hf : ∀ k ω l, Continuous (f k ω l)) :
    Tendsto (fun k => P k {ω | |f k ω b 0| ≤ m ∧ (∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ (f k ω) (M k ω) (E k ω) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J) ∧
      IsFar ε A (labelMet ξ κ (f k ω) (M k ω) 0 b) (labelMet ξ κ (f k ω) (E k ω) 0 b)}) atTop (𝓝 0) := by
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
  obtain ⟨N₃, hN₃, hB₃⟩ := exists_diagonal (I := Polycube d × ℕ) fun i => hEE i.1 (θ i.2) (hθ1 i.2)
  let R : ∀ k, Set (Ω k) := fun k => {ω | ¬ (IsLocallyRegular (E k ω) ∧ IsLocallyRegular (T k ω) ∧ IsLocallyRegular (M k ω) ∧ IsLocallyRegular (E' k ω))}
  have hR : ∀ k, P k (R k) = 0 := fun k => ae_iff.1 ((hE k).and ((hT k).and ((hM k).and (hE' k))))
  set G : ∀ k, Set (Ω k) := fun k => {ω | |f k ω b 0| ≤ m ∧ (∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ (f k ω) (M k ω) (E k ω) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J) ∧
      IsFar ε A (labelMet ξ κ (f k ω) (M k ω) 0 b) (labelMet ξ κ (f k ω) (E k ω) 0 b)} with hGdef
  have key : Tendsto (fun k => P k (G k \ (N₁ k ∪ N₂ k ∪ N₃ k ∪ R k))) atTop (𝓝 0) := by
    refine tendsto_zero_of_no_limit hm₀ hr₀ hm hlaw _ fun Z hZ n ω hn hω hlim => ?_
    have r1 : ∀ i, IsLocallyRegular (E (n i) (ω i)) ∧ IsLocallyRegular (T (n i) (ω i)) ∧ IsLocallyRegular (M (n i) (ω i)) ∧ IsLocallyRegular (E' (n i) (ω i)) := fun i =>
      not_not.1 fun h => (hω i).2 (Or.inr h)
    have hTlim : Tendsto (fun i => (T (n i) (ω i)).fam) atTop (𝓝 Z.fam) := by
      refine (tendsto_iff_of_dist (f₁ := fun i => (E' (n i) (ω i)).fam) ?_).1 hlim
      refine Metric.tendsto_atTop'.2 fun e he => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hn.eventually (hB₁ j))
      refine ⟨i₀, fun i hi => ?_⟩
      have h1 : ((T (n i) (ω i)).fam, (E' (n i) (ω i)).fam) ∈ U j := not_not.1 fun h => (hω i).2 (Or.inl (Or.inl (Or.inl (hi₀ i hi.le h))))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact lt_trans h1 hj
    have hup : Up (fun i => M (n i) (ω i)) Z := up_of_chart (hψ.comp hn) (fun F t ht => by
      obtain ⟨j, hj⟩ := (hθ.eventually (gt_mem_nhds ht)).exists
      filter_upwards [hn.eventually (hB₂ (F, j))] with i hi x hx y hy
      have h1 := not_not.1 fun h => (hω i).2 (Or.inl (Or.inl (Or.inr (hi h))))
      exact (h1 x hx y hy).trans (mul_le_mul' hj.le le_rfl)) (fun i => (r1 i).2.1) hZ (swLim_of_fam hZ hTlim)
    have hcl : ChartClose (fun i => E (n i) (ω i)) (fun i => E' (n i) (ω i)) fun _ x => x := fun F t ht => by
      obtain ⟨j, hj⟩ := (hθ.eventually (gt_mem_nhds ht)).exists
      filter_upwards [hn.eventually (hB₃ (F, j))] with i hi x hx y hy
      have h1 := not_not.1 fun h => (hω i).2 (Or.inl (Or.inr (hi h)))
      rw [image_id']
      exact ⟨(h1 x hx y hy).1.trans (mul_le_mul' hj.le le_rfl), (h1 x hx y hy).2.trans (mul_le_mul' hj.le le_rfl)⟩
    obtain ⟨φ, hφ, hsw⟩ := exists_swLim_of_chart chartTo_id hcl (fun i => (r1 i).1) (fun i => (r1 i).2.2.2) hZ (swLim_of_fam hZ hlim)
    exact not_far hd hξ q L J₀ (hup.comp hφ.tendsto_atTop) hsw (fun i => (r1 _).2.2.1) (fun i => (r1 _).1) (κ := fun _ => κ) (κ' := fun _ => κ) (κ₀ := κ)
      (f := fun i => f (n (φ i)) (ω (φ i))) (fun i l => hf _ _ l) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (fun i => (hω (φ i)).1.2.1) (b := b) (m := m)
      (fun i => (hω (φ i)).1.1) hA hε fun i => (hω (φ i)).1.2.2
  have hsum : Tendsto (fun k => P k (G k \ (N₁ k ∪ N₂ k ∪ N₃ k ∪ R k)) + (P k (N₁ k) + P k (N₂ k) + P k (N₃ k))) atTop (𝓝 0) := by simpa using key.add ((hN₁.add hN₂).add hN₃)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun k => ?_
  calc P k (G k) ≤ P k ((G k \ (N₁ k ∪ N₂ k ∪ N₃ k ∪ R k)) ∪ (N₁ k ∪ N₂ k ∪ N₃ k ∪ R k)) := measure_mono fun ω hω => by
        by_cases h : ω ∈ N₁ k ∪ N₂ k ∪ N₃ k ∪ R k
        · exact Or.inr h
        · exact Or.inl ⟨hω, h⟩
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (by
        rw [hR k, add_zero]; exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))))

end

end AllChargeCovariance.Den
