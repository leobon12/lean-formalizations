import NonposCharge.Proofs.S12CloC
import NonposCharge.Proofs.S10LimD
import NonposCharge.Proofs.S10LocC

/-!
# Convergence of internal metrics under moving charts

`SwLim D X` of NonposCharge: `D_k(·,·;F)` converges in `LSC(F)` for every polycube `F`, and the limit lies between `X(·,·;F)` and its outer regularization.

* `ChartTo ψ`: the maps `ψ_k` converge to the identity uniformly on compact sets, and `ψ_k(U)` contains a given compact subset of the open set `U` for large `k`.
* `ChartClose M X ψ`: for every polycube `G`, the internal metric `M_k(·,·;G)` is `X_k(ψ_k ·, ψ_k ·; ψ_k G)` up to factors which tend to `1`. The relation is needed only for large `k` (depending on `G`),
  so `M_k` may be `∞` outside a growing window, and a weight which tends to `1` uniformly on compact sets is allowed.
* `exists_swLim_of_chart`: if `X_k → X` and `M_k` is close to `X_k` in the chart `ψ_k`, then `M_k → X` along a subsequence.

The whole sequence need not converge: for a polycube `F` such that `X(·,·;F)` is not the outer regularization, the limit points may be different. Every use passes to subsequences.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Clo
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.Clo12

variable {d : ℕ}

/-- The charts `ψ_k` tend to the identity. -/
structure ChartTo (ψ : ℕ → Space d → Space d) : Prop where
  unif : ∀ V : Set (Space d), IsCompact V → TendstoUniformlyOn ψ id atTop V
  cover : ∀ V U : Set (Space d), IsCompact V → IsOpen U → V ⊆ U → ∀ᶠ k in atTop, V ⊆ ψ k '' U

/-- `M_k(x,y;G) ≈ X_k(ψ_k x, ψ_k y; ψ_k G)` on every polycube `G`, for large `k`. -/
def ChartClose (M X : ℕ → ExtMetric (Space d)) (ψ : ℕ → Space d → Space d) : Prop :=
  ∀ (G : Polycube d) (θ : ℝ≥0∞), 1 < θ → ∀ᶠ k in atTop, ∀ x ∈ (G : Set (Space d)), ∀ y ∈ (G : Set (Space d)),
    intDist (X k) (ψ k '' G) (ψ k x) (ψ k y) ≤ θ * intDist (M k) G x y ∧
      intDist (M k) G x y ≤ θ * intDist (X k) (ψ k '' G) (ψ k x) (ψ k y)

variable {M D : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)} {ψ : ℕ → Space d → Space d}

/-- The form for charts with inverses: `ψ_k(χ_k y) = y` on compact sets for large `k`, and `χ_k → id`. -/
theorem ChartTo.of_inverse {χ : ℕ → Space d → Space d} (h : ∀ V : Set (Space d), IsCompact V → TendstoUniformlyOn ψ id atTop V)
    (h' : ∀ V : Set (Space d), IsCompact V → TendstoUniformlyOn χ id atTop V)
    (hinv : ∀ V : Set (Space d), IsCompact V → ∀ᶠ k in atTop, ∀ y ∈ V, ψ k (χ k y) = y) : ChartTo ψ where
  unif := h
  cover V U hV hU hVU := by
    obtain ⟨δ, hδ, hsub⟩ := hV.exists_thickening_subset_open hU hVU
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h' V hV) δ hδ, hinv V hV] with k h1 h2 y hy
    refine ⟨χ k y, hsub (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩), h2 y hy⟩
    rw [dist_comm]; exact h1 y hy

theorem ChartTo.comp (h : ChartTo ψ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ChartTo fun k => ψ (φ k) where
  unif V hV := fun u hu => hφ.eventually (h.unif V hV u hu)
  cover V U hV hU hVU := hφ.eventually (h.cover V U hV hU hVU)

theorem chartTo_id : ChartTo fun (_ : ℕ) (x : Space d) => x where
  unif _ _ := fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  cover _ _ _ _ h := Eventually.of_forall fun _ x hx => ⟨x, h hx, rfl⟩

theorem ChartClose.comp (h : ChartClose M D ψ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ChartClose (fun k => M (φ k)) (fun k => D (φ k)) fun k => ψ (φ k) := fun G θ hθ => hφ.eventually (h G θ hθ)

/-- Images of convergent sequences in a compact set. -/
theorem ChartTo.tendsto (h : ChartTo ψ) {V : Set (Space d)} (hV : IsCompact V) {u : ℕ → Space d} {x : Space d} (hu : Tendsto u atTop (𝓝 x))
    (huV : ∀ᶠ k in atTop, u k ∈ V) : Tendsto (fun k => ψ k (u k)) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun k => dist_triangle (ψ k (u k)) (u k) x) ?_)
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add (Metric.tendsto_atTop'.2 fun ε hε => ?_) (tendsto_iff_dist_tendsto_zero.1 hu)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 (h.unif V hV) ε hε).and huV)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  exact (hN k hk.le).1 _ (hN k hk.le).2

/-- Preimages of convergent sequences, taken in a compact set. -/
theorem ChartTo.tendsto_pre (h : ChartTo ψ) {V : Set (Space d)} (hV : IsCompact V) {u : ℕ → Space d} {x : Space d} (huV : ∀ᶠ k in atTop, u k ∈ V)
    (hu : Tendsto (fun k => ψ k (u k)) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun k => dist_triangle (u k) (ψ k (u k)) x) ?_)
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add (Metric.tendsto_atTop'.2 fun ε hε => ?_) (tendsto_iff_dist_tendsto_zero.1 hu)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 (h.unif V hV) ε hε).and huV)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (hN k hk.le).1 _ (hN k hk.le).2

theorem exists_factor {a c : ℝ≥0∞} (h : a < c) : ∃ θ : ℝ≥0∞, 1 < θ ∧ θ * a ≤ c := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨2, ENNReal.one_lt_two, by simp⟩
  have ht : a ≠ ∞ := (h.trans_le le_top).ne
  refine ⟨c / a, ?_, ?_⟩
  · rwa [ENNReal.lt_div_iff_mul_lt (Or.inl ha) (Or.inl ht), one_mul]
  · rw [ENNReal.div_mul_cancel ha ht]

/-- The images of `G` are in a given neighbourhood of `G`. -/
theorem ChartTo.image_sub (h : ChartTo ψ) {V U : Set (Space d)} (hV : IsCompact V) (hU : IsOpen U) (hVU : V ⊆ U) : ∀ᶠ k in atTop, ψ k '' V ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hV.exists_thickening_subset_open hU hVU
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h.unif V hV) δ hδ] with k h1
  rintro _ ⟨x, hx, rfl⟩
  refine hsub (Metric.mem_thickening_iff.2 ⟨x, hx, ?_⟩)
  rw [dist_comm]; exact h1 x hx

/-- Every limit of the internal metrics of `M_k` is in `𝒦(X)`. -/
theorem mem_sandwich_of_chart (hψ : ChartTo ψ) (hc : ChartClose M D ψ) (hM : ∀ k, IsLocallyRegular (M k)) (hD : ∀ k, IsLocallyRegular (D k))
    (hX : IsLocallyRegular X) (hDX : SwLim D X) {N : FamLSC d} (hN : ∀ F, Tendsto (fun k => (M k).fam F) atTop (𝓝 (N F))) : N ∈ sandwichSet X := by
  refine ⟨fun F p => ?_, fun F F₀ hF p => ?_⟩
  · refine le_of_forall_gt fun c hlt => ?_
    rw [← ev_eq] at hlt
    obtain ⟨c₁, h1, h2⟩ := exists_between hlt
    obtain ⟨c₂, h2, h3⟩ := exists_between h2
    refine lt_of_le_of_lt ?_ h3
    obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hM hN (h1.trans_le le_top)
    have huv := huv c₁ h1
    have hmem : ∀ᶠ k in atTop, u k ∈ (F : Set (Space d)) ∧ v k ∈ (F : Set (Space d)) := huv.mono fun k hk => intDist_mem (hk.trans_le le_top)
    obtain ⟨θ, hθ, hθc⟩ := exists_factor h2
    rw [← Sys.outD_famO isOpen_univ hX F.isCompact (isConnected_polycube F) (subset_univ _)]
    refine iSup₂_le fun G hG => ?_
    have hbd : ∀ᶠ k in atTop, intDist (D k) (G.1 : Set (Space d)) (ψ k (u k)) (ψ k (v k)) ≤ c₂ := by
      filter_upwards [huv, hmem, hc F θ hθ, hψ.image_sub F.isCompact isOpen_interior hG] with k g1 g2 g3 g4
      refine (Bind.intDist_anti _ (g4.trans interior_subset) _ _).trans ((g3 _ g2.1 _ g2.2).1.trans ?_)
      exact (mul_le_mul' le_rfl g1.le).trans hθc
    obtain ⟨K, hK⟩ := eventually_atTop.1 hbd
    have hu' := hψ.tendsto F.isCompact hu (hmem.mono fun k hk => hk.1)
    have hv' := hψ.tendsto F.isCompact hv (hmem.mono fun k hk => hk.2)
    have h5 := (hDX.comp (tendsto_add_atTop_nat K)).up (fun k => hD _) hX G.1.isCompact (isConnected_polycube G.1) (hu'.comp (tendsto_add_atTop_nat K))
      (hv'.comp (tendsto_add_atTop_nat K)) (h3.trans_le le_top) fun k => hK _ (Nat.le_add_left K k)
    have hm := intDist_mem (h5.trans_lt (h3.trans_le le_top))
    exact (dite_eq_left hm).trans_le ((hX.fam_apply G.1 (⟨p.1, hm.1⟩, ⟨p.2, hm.2⟩)).trans_le h5)
  · refine le_of_forall_gt fun c hlt => ?_
    obtain ⟨c₁, h1, h2⟩ := exists_between hlt
    obtain ⟨c₂, h2, h3⟩ := exists_between h2
    refine lt_of_le_of_lt ?_ h3
    obtain ⟨θ, hθ, hθc⟩ := exists_factor h2
    obtain ⟨G, hG, hGF, -⟩ := exists_polycube F₀.isCompact (isConnected_polycube F₀) isOpen_interior hF
    obtain ⟨u, v, hu, hv, huv⟩ := hDX.recover hD F₀.isCompact (isConnected_polycube F₀) isOpen_interior hG h1
    have hcov := hψ.cover (G : Set (Space d)) (interior (F : Set (Space d))) G.isCompact isOpen_interior hGF
    have hpre : ∀ᶠ k in atTop, ∃ q : Space d × Space d, q.1 ∈ (F : Set (Space d)) ∧ q.2 ∈ (F : Set (Space d)) ∧ ψ k q.1 = u k ∧ ψ k q.2 = v k ∧
        intDist (M k) F q.1 q.2 ≤ c₂ := by
      filter_upwards [huv, hcov, hc F θ hθ] with k g1 g2 g3
      obtain ⟨m1, m2⟩ := intDist_mem (g1.trans_le le_top)
      obtain ⟨a, ha, ha'⟩ := g2 (interior_subset m1)
      obtain ⟨b, hb, hb'⟩ := g2 (interior_subset m2)
      refine ⟨(a, b), interior_subset ha, interior_subset hb, ha', hb', ((g3 a (interior_subset ha) b (interior_subset hb)).2).trans ?_⟩
      rw [ha', hb']
      refine (mul_le_mul' le_rfl ((Bind.intDist_anti _ ?_ _ _).trans g1.le)).trans hθc
      exact interior_subset.trans (g2.trans (image_mono interior_subset))
    obtain ⟨K, hK⟩ := eventually_atTop.1 hpre
    choose! q hq using hK
    have hqK := eventually_ge_atTop K
    have t1 : Tendsto (fun k => (q k).1) atTop (𝓝 (p.1 : Space d)) := hψ.tendsto_pre F.isCompact (hqK.mono fun k hk => (hq k hk).1)
      (hu.congr' (hqK.mono fun k hk => (hq k hk).2.2.1.symm))
    have t2 : Tendsto (fun k => (q k).2) atTop (𝓝 (p.2 : Space d)) := hψ.tendsto_pre F.isCompact (hqK.mono fun k hk => (hq k hk).2.1)
      (hv.congr' (hqK.mono fun k hk => (hq k hk).2.2.2.1.symm))
    refine (ev_eq N (F := F) (⟨p.1, interior_subset (hF p.1.2)⟩, ⟨p.2, interior_subset (hF p.2.2)⟩)).symm.trans_le ?_
    exact ev_le_of_filter hM hN le_rfl t1 t2 (h3.trans_le le_top) fun c' hc' => hqK.mono fun k hk => (hq k hk).2.2.2.2.trans hc'.le

/-- The convergence `SwLim` under moving charts, along a subsequence. -/
theorem exists_swLim_of_chart (hψ : ChartTo ψ) (hc : ChartClose M D ψ) (hM : ∀ k, IsLocallyRegular (M k)) (hD : ∀ k, IsLocallyRegular (D k))
    (hX : IsLocallyRegular X) (hDX : SwLim D X) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ SwLim (fun k => M (φ k)) X := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  obtain ⟨N, -, φ, hφ, hN⟩ := isCompact_univ.tendsto_subseq (x := fun k => (M k).fam) fun _ => mem_univ _
  have hN' := tendsto_pi_nhds.1 hN
  exact ⟨φ, hφ, N, mem_sandwich_of_chart (hψ.comp hφ.tendsto_atTop) (hc.comp hφ.tendsto_atTop) (fun _ => hM _) (fun _ => hD _) hX
    (hDX.comp hφ.tendsto_atTop) hN', hN'⟩

/-- Convergence of the families to the family of `X`. -/
theorem swLim_of_fam (hX : IsLocallyRegular X) (h : Tendsto (fun k => (D k).fam) atTop (𝓝 X.fam)) : SwLim D X :=
  ⟨X.fam, fam_mem_sandwichSet hX, tendsto_pi_nhds.1 h⟩

theorem swLim_const (hX : IsLocallyRegular X) : SwLim (fun _ => X) X := swLim_of_fam hX tendsto_const_nhds

end AllChargeCovariance.Clo
