import SubcriticalLimit.SkelDef
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S02IndLocal

/-!
# Measurability of the good events, monotonicity of `pE`

The edge costs are measurable functions (the internal distance in a compact set is lower semicontinuous in the metric), so for a countable family `Gd`, `Gp` are measurable sets, not only up to null sets.
`pE` decreases in `A`, increases in `Λ`, and `pE (⋃ Λ_k) = sup_k pE Λ_k` for increasing `Λ_k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open scoped NNReal ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

theorem isCompact_cbox (z : Space d) (r : ℝ) : IsCompact (cbox z r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := z) (r := √(d : ℝ) * max r 0)).subset fun x hx => ?_)
  · simp only [cbox, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact HigherDimLFPP.Osc.norm_sub_le_of_mem_box (le_max_right _ _) fun i => (hx i).trans (le_max_left _ _)

theorem measurable_intDist {F : Set (Space d)} (hF : IsCompact F) (x y : Space d) : Measurable fun M : LSCMetric (Space d) => intDist M.toExtMetric F x y :=
  ((Proofs.lsc_internal_joint hF).comp (g := fun M : LSCMetric (Space d) => (M, (x, y))) (by fun_prop)).measurable

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ Λ' : Set ℝ} {A A' : ℝ}

theorem measurable_Xf (S : Setup K P) (l : ℕ) : Measurable (Xf S l) := Proofs.measurable_fineBelow S _

theorem measurable_ec (S : Setup K P) {ζ : ℝ} (hD : Measurable (D ζ)) (l : ℕ) (v v' : Zd d) : Measurable (ec S D ζ l v v') :=
  (measurable_intDist (isCompact_cbox _ _) _ _).comp (hD.comp (measurable_Xf S l))

omit [NeZero d] in
theorem IsFam.measurable (hD : IsFam Λ D) {ζ : ℝ} (hζ : ζ ∈ Λ) : Measurable (D ζ) := (hD.strong ζ hζ).strong.measurable

theorem measurableSet_Gd (S : Setup K P) (hD : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) : MeasurableSet (Gd S D Λ A l v) := by
  simp only [Gd, ofPred_forall]
  exact MeasurableSet.biInter hD.countable fun ζ hζ => MeasurableSet.iInter fun v' => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_ec S (hD.measurable hζ) l v v') measurable_const

theorem measurableSet_Gp (S : Setup K P) (hD : IsFam Λ D) (A : ℝ) (l : ℕ) (v : Zd d) : MeasurableSet (Gp S D Λ A l v) := by
  simp only [Gp, ofPred_and, ofPred_forall]
  exact (measurableSet_Gd S hD A l v).inter (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => measurableSet_Gd S hD A (l + 1) u)

/-! ### Monotonicity -/

omit [NeZero d] in
theorem IsFam.mono (hD : IsFam Λ' D) (h : Λ ⊆ Λ') : IsFam Λ D := ⟨hD.countable.mono h, h.trans hD.subset, fun ζ hζ => hD.strong ζ (h hζ)⟩

theorem Gd_mono_set (h : Λ ⊆ Λ') (l : ℕ) (v : Zd d) : Gd S D Λ' A l v ⊆ Gd S D Λ A l v := fun _ hω ζ hζ => hω ζ (h hζ)

theorem Gd_mono_level (h : A ≤ A') (l : ℕ) (v : Zd d) : Gd S D Λ A l v ⊆ Gd S D Λ A' l v := fun _ hω ζ hζ v' hv =>
  (hω ζ hζ v' hv).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (msh_pos l).le _)))

/-- `Λ ⊆ Λ' ⇒ pE Λ A ≤ pE Λ' A` -/
theorem pE_mono (h : Λ ⊆ Λ') : pE S D Λ A ≤ pE S D Λ' A := measure_mono (compl_subset_compl.2 (Gd_mono_set h 0 0))

/-- `A ≤ A' ⇒ pE Λ A' ≤ pE Λ A` -/
theorem pE_anti (h : A ≤ A') : pE S D Λ A' ≤ pE S D Λ A := measure_mono (compl_subset_compl.2 (Gd_mono_level h 0 0))

/-- `Λ_k ↑ Λ ⇒ pE Λ_k A ↑ pE Λ A` -/
theorem pE_iUnion {Λs : ℕ → Set ℝ} (h : Monotone Λs) : pE S D (⋃ k, Λs k) A = ⨆ k, pE S D (Λs k) A := by
  have h1 : (Gd S D (⋃ k, Λs k) A 0 0)ᶜ = ⋃ k, (Gd S D (Λs k) A 0 0)ᶜ := by
    rw [← compl_iInter]
    congr 1
    ext ω
    simp only [Gd, mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact ⟨fun hω k ζ hζ => hω ζ ⟨k, hζ⟩, fun hω ζ ⟨k, hζ⟩ => hω k ζ hζ⟩
  rw [pE, h1]
  exact Monotone.measure_iUnion fun j k hjk => compl_subset_compl.2 (Gd_mono_set (h hjk) 0 0)

/-- a bound for all finite subsets is a bound for a countable set -/
theorem pE_le_of_finite (hΛ : Λ.Countable) {p : ℝ≥0∞} (h : ∀ Λ₀ : Set ℝ, Λ₀.Finite → Λ₀ ⊆ Λ → pE S D Λ₀ A ≤ p) : pE S D Λ A ≤ p := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact h ∅ finite_empty subset_rfl
  obtain ⟨f, rfl⟩ := hΛ.exists_eq_range hne
  have e : range f = ⋃ k : ℕ, f '' Iic k := by
    ext ζ
    simp only [mem_range, mem_iUnion, mem_image, mem_Iic]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [e, pE_iUnion fun j k hjk => image_mono (Iic_subset_Iic.2 hjk)]
  exact iSup_le fun k => h _ ((finite_Iic k).image f) (image_subset_range _ _)

/-- **Small `pE`**: if almost surely all edges at `0` of `X` have finite cost for all `ζ` of a finite set, then `pE Λ A ≤ p` for large `A`. -/
theorem exists_pE_le (S : Setup K P) (hD : IsFam Λ D) (hΛ : Λ.Finite) (hfin : ∀ ζ ∈ Λ, ∀ v' : Zd d, LAdj 0 v' → ∀ᵐ ω ∂P, ec S D ζ 0 0 v' ω < ∞) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A → pE S D Λ A ≤ p := by
  have := S.isProbabilityMeasure
  have hE : {v' : Zd d | LAdj 0 v'}.Finite := by
    refine (Set.Finite.pi' fun _ : Fin d => finite_Icc (-1 : ℤ) 1).subset fun v hv i => ?_
    have h1 : |(0 : Zd d) i - v i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hv.le
    rw [Pi.zero_apply, zero_sub, abs_neg, abs_le] at h1
    exact h1
  have hanti : Antitone fun k : ℕ => (Gd S D Λ k 0 0)ᶜ := fun j k hjk => compl_subset_compl.2 (Gd_mono_level (Nat.cast_le.2 hjk) 0 0)
  have h0 : P (⋂ k : ℕ, (Gd S D Λ k 0 0)ᶜ) = 0 := by
    have h1 : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ v' ∈ {v' : Zd d | LAdj 0 v'}, ec S D ζ 0 0 v' ω < ∞ :=
      (ae_ball_iff hΛ.countable).2 fun ζ hζ => (ae_ball_iff hE.countable).2 fun v' hv => hfin ζ hζ v' hv
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro ω hω hc
    have h2 : ∃ k : ℕ, ∀ q ∈ Λ ×ˢ {v' : Zd d | LAdj 0 v'}, ec S D q.1 0 0 q.2 ω ≤ k := by
      have h3 : ∀ᶠ k : ℕ in atTop, ∀ q ∈ Λ ×ˢ {v' : Zd d | LAdj 0 v'}, ec S D q.1 0 0 q.2 ω ≤ k :=
        (eventually_all_finite (hΛ.prod hE)).2 fun q hq => by
          filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds (hc q.1 hq.1 q.2 hq.2))] with k hk using hk.le
      exact h3.exists
    obtain ⟨k, hk⟩ := h2
    refine mem_iInter.1 hω k fun ζ hζ v' hv => ?_
    rw [msh_zero, Real.one_rpow, mul_one, ENNReal.ofReal_natCast]
    exact hk (ζ, v') ⟨hζ, hv⟩
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun k : ℕ => (measurableSet_Gd S hD (k : ℝ) 0 0).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨k, hk, hk1⟩ := ((h1.eventually (gt_mem_nhds hp)).and (eventually_ge_atTop 1)).exists
  exact ⟨k, Nat.cast_pos.2 (by omega), fun A hA => (pE_anti hA).trans hk.le⟩

end SubcriticalLimit.Skel
