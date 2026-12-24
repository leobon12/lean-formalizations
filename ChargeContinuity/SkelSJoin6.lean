import ChargeContinuity.SkelSJoin4
import ChargeContinuity.SkelSJoin5
import ChargeContinuity.SkelSJoin2

/-!
# Derivations between the steps of Section 9, part 2: the Main theorem and Corollary 8.3

* `exists_units`: on `I_j = [1/(j+2), j+2]` there are continuous factors `c_j > 0` with `Incr` and a continuous modification for `c_j D`. By (N) the median of `T(c_j(t) D_t)` is `c_j(t)`, so `StU3` gives the continuity: this is the only use of (N).
* `glue`: continuous modifications on all `I_j` give one on `(0,∞)`; at `ψ` the first index `idx ψ ≥ ψ, 1/ψ` is taken.
* `stU4`, `stU5`: conclusions with the exact types of `continuous_modification`, `continuousAt_values`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

/-! ### The intervals `I_j` -/

def lo (j : ℕ) : ℝ := 1 / (j + 2)
def hi (j : ℕ) : ℝ := j + 2
theorem lo_pos (j : ℕ) : 0 < lo j := by unfold lo; positivity
theorem lo_lt_hi (j : ℕ) : lo j < hi j := by
  have h : (0 : ℝ) ≤ j := j.cast_nonneg
  unfold lo hi
  rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem mem_I {j : ℕ} {t : ℝ} (ht : 0 < t) (h1 : t ≤ j) (h2 : t⁻¹ ≤ j) : t ∈ Icc (lo j) (hi j) := by
  refine ⟨?_, by unfold hi; linarith⟩
  unfold lo
  rw [one_div]
  exact inv_le_of_inv_le₀ ht (by linarith)

theorem I_mono {j k : ℕ} (h : j ≤ k) : Icc (lo j) (hi j) ⊆ Icc (lo k) (hi k) := by
  have h1 : (j : ℝ) ≤ k := by exact_mod_cast h
  exact Icc_subset_Icc (one_div_le_one_div_of_le (by positivity) (by linarith)) (by unfold hi; linarith)

def idx (t : ℝ) : ℕ := ⌈max t t⁻¹⌉₊
theorem mem_idx {t : ℝ} (ht : 0 < t) : t ∈ Icc (lo (idx t)) (hi (idx t)) := mem_I ht ((le_max_left _ _).trans (Nat.le_ceil _)) ((le_max_right _ _).trans (Nat.le_ceil _))
theorem measurable_idx : Measurable idx := Nat.measurable_ceil.comp (measurable_id.max measurable_inv)

/-- `t` is an interior point of `I_{idx t}` -/
theorem I_nhds {t : ℝ} (ht : 0 < t) : Icc (lo (idx t)) (hi (idx t)) ∈ 𝓝 t := by
  have h1 : t ≤ idx t := (le_max_left _ _).trans (Nat.le_ceil _)
  have h2 : t⁻¹ ≤ idx t := (le_max_right _ _).trans (Nat.le_ceil _)
  refine Icc_mem_nhds ?_ (by unfold hi; linarith)
  unfold lo
  rw [one_div]
  exact inv_lt_of_inv_lt₀ ht (by linarith)

/-- two modifications which agree at the rational points of `[a,b]` agree on `[a,b]` -/
theorem eqOn_of_rat {a b : ℝ} (hab : a < b) {M N : ℝ → LSCMetric (Space d)} (hM : LscContOn (Icc a b) M) (hN : LscContOn (Icc a b) N) (h : ∀ s ∈ ratI a b, M s = N s) : ∀ t ∈ Icc a b, M t = N t := fun t ht => by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (ratI_dense hab ht)
  have a1 := (ST.lscConverges_iff _ _).1 (hM u t (fun n => ratI_subset a b (hu n)) ht hl)
  have a2 := (ST.lscConverges_iff _ _).1 (hN u t (fun n => ratI_subset a b (hu n)) ht hl)
  exact tendsto_nhds_unique (a1.congr fun n => h _ (hu n)) a2

theorem lscContOn_mono {I J : Set ℝ} {M : ℝ → LSCMetric (Space d)} (h : LscContOn J M) (hI : I ⊆ J) : LscContOn I M := fun ψn ψ h1 h2 h3 => h ψn ψ (fun n => hI (h1 n)) (hI h2) h3

/-- the field unchanged, the parameter mapped by a measurable function -/
theorem measurable_pair {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : β → γ} (hf : Measurable f) :
    Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance, (AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × β => (p.1, f p.2) :=
  (@measurable_fst _ _ (AllChargeCovariance.cylinder ⊤) _).prodMk (hf.comp (@measurable_snd _ _ (AllChargeCovariance.cylinder ⊤) _))

theorem scalF_inv {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) (D : ℝ → Distr d → LSCMetric (Space d)) : scalF (fun t => (c t)⁻¹) (scalF c D) = D := by
  rw [scalF_scalF (fun t => inv_pos.2 (hc t)) hc]
  exact funext fun t => funext fun g => by rw [scalF, inv_mul_cancel₀ (hc t).ne', scal_one]

variable [NeZero d]

/-! ### Gluing -/

theorem glue {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {M : ℕ → Distr d → ℝ → LSCMetric (Space d)} (hM : ∀ j, IsModOn (Icc (lo j) (hi j)) D (M j)) :
    IsContinuousModification D fun g ψ => M (idx ψ) g ψ := by
  -- one event on which all pieces agree
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
      ∀ᵐ ω ∂P, ∀ k, LscContOn (Icc (lo k) (hi k)) (M k (h ω)) ∧ ∀ t ∈ Icc (lo k) (hi k), M (idx t) (h ω) t = M k (h ω) t := fun P _ h hh => by
    have h1 : ∀ᵐ ω ∂P, ∀ j, LscContOn (Icc (lo j) (hi j)) (M j (h ω)) := ae_all_iff.2 fun j => (hM j).continuous P h hh
    have h2 : ∀ᵐ ω ∂P, ∀ j, ∀ s ∈ ratI (lo j) (hi j), M j (h ω) s = D s (h ω) := ae_all_iff.2 fun j => (ae_ball_iff (ratI_countable _ _)).2 fun s hs => (hM j).modification P h hh s hs.2
    filter_upwards [h1, h2] with ω a1 a2
    have a3 : ∀ j k, j ≤ k → ∀ t ∈ Icc (lo j) (hi j), M j (h ω) t = M k (h ω) t := fun j k hjk => eqOn_of_rat (lo_lt_hi j) (a1 j) (lscContOn_mono (a1 k) (I_mono hjk)) fun s hs => by
      rw [a2 j s hs, a2 k s ⟨hs.1, I_mono hjk hs.2⟩]
    refine fun k => ⟨a1 k, fun t ht => ?_⟩
    rcases le_total (idx t) k with h3 | h3
    · exact a3 _ _ h3 t (mem_idx ((lo_pos k).trans_le ht.1))
    · exact (a3 _ _ h3 t ht).symm
  refine ⟨?_, fun {Ω _} P _ h hh ψ hψ => ?_, fun {Ω _} P _ h hh => ?_, fun {Ω _} P _ h hh => ?_, fun {Ω _} P _ h hh => ?_⟩
  · let G : ℕ → Distr d × Ioi (0 : ℝ) → LSCMetric (Space d) := fun j p => M j p.1 (projIcc (lo j) (hi j) (lo_lt_hi j).le p.2)
    have hG : ∀ j, Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] (G j) := fun j =>
      (hM j).measurable.comp (measurable_pair (f := fun p : Ioi (0 : ℝ) => projIcc (lo j) (hi j) (lo_lt_hi j).le (p : ℝ)) (continuous_projIcc.measurable.comp measurable_subtype_coe))
    have hi' : Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × Ioi (0 : ℝ) => idx p.2 :=
      (measurable_idx.comp measurable_subtype_coe).comp (@measurable_snd _ _ (AllChargeCovariance.cylinder ⊤) _)
    have he : (fun p : Distr d × Ioi (0 : ℝ) => M (idx p.2) p.1 p.2) = fun p => G (idx p.2) p := funext fun p => by
      simp only [G]; rw [projIcc_of_mem _ (mem_idx p.2.2)]
    rw [he]
    intro s hs
    have h2 : (fun p : Distr d × Ioi (0 : ℝ) => G (idx p.2) p) ⁻¹' s = ⋃ j, (fun p : Distr d × Ioi (0 : ℝ) => idx p.2) ⁻¹' {j} ∩ G j ⁻¹' s := by
      ext p; simp
    rw [h2]
    exact MeasurableSet.iUnion fun j => (hi' (measurableSet_singleton j)).inter (hG j hs)
  · filter_upwards [(hM (idx ψ)).modification P h hh ψ (mem_idx hψ)] with ω hω x y
    rw [hω]
  · filter_upwards [ae_all_iff.2 fun j => (hM j).length P h hh] with ω hω ψ hψ using hω _ ψ (mem_idx hψ)
  · filter_upwards [ae_all_iff.2 fun j => (hM j).curves hD (ratI_countable (lo j) (hi j)) (ratI_subset _ _) (ratI_dense (lo_lt_hi j)) (fun t ht => (lo_pos j).trans_le ht.1) P h hh] with ω hω ψ hψ using hω _ ψ (mem_idx hψ)
  · filter_upwards [key P h hh] with ω hω ψn ψ hψn hψ hl
    obtain ⟨B, hB⟩ := hl.bddAbove_range
    obtain ⟨B', hB'⟩ := (hl.inv₀ hψ.ne').bddAbove_range
    obtain ⟨k, hk⟩ := exists_nat_ge (max (max B B') (max ψ ψ⁻¹))
    have h1 : ∀ n, ψn n ∈ Icc (lo k) (hi k) := fun n => mem_I (hψn n) ((hB ⟨n, rfl⟩).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hk)) ((hB' ⟨n, rfl⟩).trans (((le_max_right _ _).trans (le_max_left _ _)).trans hk))
    have h2 : ψ ∈ Icc (lo k) (hi k) := mem_I hψ (((le_max_left _ _).trans (le_max_right _ _)).trans hk) (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
    simp only [(hω k).2 _ (h1 _), (hω k).2 ψ h2]
    exact (hω k).1 ψn ψ h1 h2 hl

/-! ### The continuous units -/

theorem exists_units (hd : 2 ≤ d) (hA : NdA4 d) (hCal : StCal d) (h9 : StS9 d) (h3 : StU3 d) {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧ ContinuousOn c (Icc a b) ∧ IsFam K χ (scalF c D) ∧ Incr K χ (scalF c D) (Icc a b) ∧ ∃ M, IsModOn (Icc a b) (scalF c D) M := by
  obtain ⟨c, hc, hI⟩ := hCal K χ D hD a b ha hab
  have hF := isFam_scalF hA hD hc
  obtain ⟨M, hM⟩ := h9 K χ _ hF a b ha hab hI
  obtain ⟨m, hm0, hm1, hm2⟩ := h3 K χ _ hF a b ha hab M hM
  obtain ⟨Ω, _, P, _, h, hh⟩ := ST.exists_isSpherePinnedField hd
  refine ⟨c, hc, hm1.congr fun t ht => ?_, hF, hI, M, hM⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have h1 := hm2 t ht0 P h hh
  have h2 : (fun ω => shellCrossing (scalF c D t (h ω))) = fun ω => ENNReal.ofReal (c t) * shellCrossing (D t (h ω)) := funext fun ω => by rw [scalF, scal_eq (hc t), ST.shellCrossing_smul]
  rw [h2, ST.lowerMedian_mul P _ (ENNReal.ofReal_pos.2 (hc t)).ne' ENNReal.ofReal_ne_top, hN t ht0 P h hh, mul_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (hc t).le (hm0 t).le).1 h1

/-- **The Main theorem from the calibrated units, `StS9`, `StU3`** -/
theorem stU4 (hd : 2 ≤ d) (hA : NdA4 d) (hCal : StCal d) (h9 : StS9 d) (h3 : StU3 d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) : ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat := by
  have h : ∀ j : ℕ, ∃ M, IsModOn (Icc (lo j) (hi j)) D M := fun j => by
    obtain ⟨c, hc, hcont, -, -, M, hM⟩ := exists_units hd hA hCal h9 h3 hD hN (lo_pos j) (lo_lt_hi j)
    have h1 := hM.scal (c := fun t => (c t)⁻¹) (fun t => inv_pos.2 (hc t)) (hcont.inv₀ fun t _ => (hc t).ne')
    rw [scalF_inv hc] at h1
    exact ⟨_, h1⟩
  choose M hM using h
  exact ⟨_, glue hD hM⟩

/-- the restriction of a continuous modification to `J ⊆ (0,∞)` -/
theorem isModOn_of {D : ℝ → Distr d → LSCMetric (Space d)} {Dhat : Distr d → ℝ → LSCMetric (Space d)} (h : IsContinuousModification D Dhat) {J : Set ℝ} (hJ : ∀ t ∈ J, 0 < t) : IsModOn J D Dhat where
  measurable := h.measurable.comp (measurable_pair (f := fun t : J => (⟨t, hJ _ t.2⟩ : Ioi (0 : ℝ))) measurable_subtype_coe.subtype_mk)
  modification P _ g hg t ht := (h.modification P g hg t (hJ t ht)).mono fun _ hω => lsc_ext hω
  length P _ g hg := (h.length P g hg).mono fun _ hω t ht => hω t (hJ t ht)
  continuous P _ g hg := (h.continuous P g hg).mono fun _ hω ψn ψ h1 h2 h3 => hω ψn ψ (fun n => hJ _ (h1 n)) (hJ _ h2) h3

/-- **Corollary 8.3: Corollary 8.3 from the calibrated units, `StS9`, `StU3`, `StS10`** -/
theorem stU5 (hd : 2 ≤ d) (hA : NdA4 d) (hCal : StCal d) (h9 : StS9 d) (h3 : StU3 d) (h10 : StS10 d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) → Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t := by
  have key : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ t ∈ Icc (lo j) (hi j), ∀ x y : Space d, max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousWithinAt (fun s => Dhat (h ω) s (x, y)) (Icc (lo j) (hi j)) t := fun j => by
    obtain ⟨c, hc, hcont, hF, hI, -⟩ := exists_units hd hA hCal h9 h3 hD hN (lo_pos j) (lo_lt_hi j)
    have h1 := (isModOn_of hDhat fun t (ht : t ∈ Icc (lo j) (hi j)) => (lo_pos j).trans_le ht.1).scal hc hcont
    filter_upwards [h10 K χ _ hF _ _ (lo_pos j) (lo_lt_hi j) hI _ h1 φ hφ P h hh] with ω hω t ht x y hxy
    obtain ⟨a1, a2⟩ := hω t ht x y hxy
    have e : ∀ s, Dhat (h ω) s (x, y) = ENNReal.ofReal (c s)⁻¹ * scal (c s) (Dhat (h ω) s) (x, y) := fun s => by
      rw [scal_apply (hc s), ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (hc s)).le, inv_mul_cancel₀ (hc s).ne', ENNReal.ofReal_one, one_mul]
    have a3 : ContinuousWithinAt (fun s => ENNReal.ofReal (c s)⁻¹) (Icc (lo j) (hi j)) t := ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ((hcont t ht).inv₀ (hc t).ne')
    refine ⟨by rw [e t]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top a1, ?_⟩
    have a4 : ContinuousWithinAt (fun s => ENNReal.ofReal (c s)⁻¹ * scal (c s) (Dhat (h ω) s) (x, y)) (Icc (lo j) (hi j)) t :=
      ENNReal.Tendsto.mul a3 (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 (hc t))).ne') a2 (Or.inr ENNReal.ofReal_ne_top)
    exact a4.congr (fun s _ => e s) (e t)
  filter_upwards [ae_all_iff.2 key] with ω hω t x y ht hxy
  obtain ⟨a1, a2⟩ := hω (idx t) t (mem_idx ht) x y hxy
  exact ⟨a1, a2.continuousAt (I_nhds ht)⟩

end ChargeContinuity.SkelS
