import PositiveQMetric.S12.RationalPolycube
import PositiveQMetric.S12.EnvelopePair
import PositiveQMetric.Field.LFPP
import HigherDimLQGMetric.Thm13.LocalFactor

/-!
# The literal local formula on distributional inputs

SV-12.21, Proposition 12.18, paper p. 50, text lines 2682–2698.
The formula uses connected rational polycube buffers containing the endpoints,
and the actual compact-mollifier LFPP distance. Its locality discards only
finitely many terms for each fixed buffer. No decomposition g = h + f is chosen.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace PositiveQMetric.S12.Backward

/-- The literal formula A_U(g;p,q) in SV-12.21. Both `ε` and `a` are
positive sequences; `a n` is the deterministic normalizer at `ε n`. -/
def bufferedLFPP {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε a : ℕ → Scale)
    (U : Set (Space d)) (g : Distribution d) (p q : Space d) : ℝ≥0∞ :=
  ⨅ V : BufferPolycube U p q, limsup (fun n =>
    ENNReal.ofReal (a n).1⁻¹ * lfppDistanceIn ξ ρ (ε n) g V.1.openSet p q) atTop

theorem measurable_bufferedLFPP {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (U : Set (Space d)) (p q : Space d) :
    Measurable (fun g : Distribution d => bufferedLFPP ξ ρ ε a U g p q) := by
  apply Measurable.iInf fun V => ?_
  apply Measurable.limsup
  intro n
  exact measurable_const.mul (measurable_lfppDistanceIn ξ ρ (ε n) V.1.isOpen p q)

/-- Compact support of the fixed source mollifier supplies a deterministic
support radius, with no normalization of that radius to one. -/
theorem exists_mollifier_support_radius {d : ℕ} (ρ : Mollifier d) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : Scale, ∀ x : Space d,
      tsupport (mollifierTest ρ ε x) ⊆ closedBall x (R * ε.1) := by
  obtain ⟨R, hR, hbound⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun ε x => ?_⟩
  apply closure_minimal ?_ isClosed_closedBall
  intro y hy
  have hnonzero : ρ.1 (ε.1⁻¹ • (x - y)) ≠ 0 := by
    intro h
    exact hy (by simp only [mollifierTest_apply, mollifierAt, h, mul_zero])
  have hn := hbound _ (subset_closure hnonzero)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ε.2)] at hn
  have hn' : ‖x - y‖ ≤ R * ε.1 := by
    have h := (mul_le_mul_of_nonneg_left hn ε.2.le)
    simpa only [← mul_assoc, mul_inv_cancel₀ ε.2.ne', one_mul, mul_comm ε.1 R] using h
  simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hn'

/-- On a fixed compactly contained buffer all late mollifications are
functions of the input's restriction to U. -/
theorem eventually_mollify_eq_on_buffer {d : ℕ} (ρ : Mollifier d)
    (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) (V : RationalPolycube d)
    (hVU : closure V.openSet ⊆ U) {g g' : Distribution d}
    (heq : HigherDimLQGMetric.restrictTo U g = HigherDimLQGMetric.restrictTo U g') :
    ∀ᶠ n in atTop, ∀ x ∈ V.openSet, mollify ρ (ε n) g x = mollify ρ (ε n) g' x := by
  obtain ⟨R, _, hR⟩ := exists_mollifier_support_radius ρ
  obtain ⟨δ, hδ, hδU⟩ := V.isCompact_closure.exists_cthickening_subset_open U.isOpen hVU
  have ht : Tendsto (fun n => R * (ε n).1) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hε
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn x hx
  apply (HigherDimLQGMetric.restrictTo_eq_restrictTo_iff U).mp heq
  exact (hR (ε n) x).trans ((closedBall_subset_cthickening (subset_closure hx) _).trans
    ((cthickening_mono hn.le _).trans hδU))

/-- A compact-mollifier LFPP distance uses only its field on the constraint. -/
theorem lfppDistanceIn_eq_of_mollify_eq {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε : Scale) {g g' : Distribution d} {V : Set (Space d)}
    (heq : ∀ x ∈ V, mollify ρ ε g x = mollify ρ ε g' x) (p q : Space d) :
    lfppDistanceIn ξ ρ ε g V p q = lfppDistanceIn ξ ρ ε g' V p q := by
  by_cases hj : HigherDimLFPP.PcwJoined V p q
  · rw [lfppDistanceIn, lfppDistanceIn,
      weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε g) hj,
      weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε g') hj]
    congr 1
    exact HigherDimLFPP.DGZ.lfppDistOn_congr heq p q
  · rw [lfppDistanceIn, lfppDistanceIn,
      weightedDistanceIn_eq_top ξ _ hj, weightedDistanceIn_eq_top ξ _ hj]

/-- The source local formula agrees for any two distributional inputs with
the same restriction, on every input, including inputs which fail metric tests. -/
theorem bufferedLFPP_eq_of_restrictTo_eq {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) {g g' : Distribution d}
    (heq : HigherDimLQGMetric.restrictTo U g = HigherDimLQGMetric.restrictTo U g')
    (p q : Space d) : bufferedLFPP ξ ρ ε a U g p q = bufferedLFPP ξ ρ ε a U g' p q := by
  apply iInf_congr
  intro V
  apply Filter.limsup_congr
  filter_upwards [eventually_mollify_eq_on_buffer ρ ε hε U V.1 V.2.2.2.2 heq] with n hn
  rw [lfppDistanceIn_eq_of_mollify_eq ξ ρ (ε n) hn]

/-- Locality is measurable factorization through the actual distribution
restriction, rather than equality on only a selected good orbit. -/
theorem exists_bufferedLFPP_restriction_factor {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (U : TopologicalSpace.Opens (Space d)) (p q : Space d) :
    ∃ F : HigherDimLQGMetric.DistOn U → ℝ≥0∞, Measurable F ∧
      ∀ g : Distribution d, bufferedLFPP ξ ρ ε a U g p q =
        F (HigherDimLQGMetric.restrictTo U g) := by
  have hc := HigherDimLQGMetric.l8_comap_le_fieldSigma_of_local
    (measurable_bufferedLFPP ξ ρ ε a U p q) U
    (fun g g' heq => bufferedLFPP_eq_of_restrictTo_eq ξ ρ ε a hε U heq p q)
    (id : Distribution d → Distribution d)
  obtain ⟨F, hF, hFeq⟩ := (measurable_iff_comap_le.mpr hc).exists_eq_measurable_comp
  exact ⟨F, hF, fun g => congrFun hFeq g⟩

/-- Rational pair code of the local formula, with no decomposition of g. -/
def bufferedLFPPArray {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε a : ℕ → Scale)
    (U : Set (Space d)) (g : Distribution d) : RationalPairArray d :=
  fun p => bufferedLFPP ξ ρ ε a U g (HigherDimLFPP.ratPt p.1) (HigherDimLFPP.ratPt p.2)

theorem measurable_bufferedLFPPArray {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε a : ℕ → Scale) (U : Set (Space d)) :
    Measurable (bufferedLFPPArray ξ ρ ε a U) :=
  measurable_pi_lambda fun p => measurable_bufferedLFPP ξ ρ ε a U _ _

/-- Rational pairs retained for an open-domain envelope. -/
def RationalPairsIn {d : ℕ} (U : Set (Space d)) :=
  {p : (Fin d → ℚ) × (Fin d → ℚ) //
    HigherDimLFPP.ratPt p.1 ∈ U ∧ HigherDimLFPP.ratPt p.2 ∈ U}

instance {d : ℕ} (U : Set (Space d)) : Countable (RationalPairsIn U) := by
  unfold RationalPairsIn; infer_instance

/-- The relative rational lower envelope; only rational pairs in U enter it. -/
def localRationalEnvelope {d : ℕ} (U : Set (Space d)) (a : RationalPairArray d)
    (p : Space d × Space d) : ℝ≥0∞ :=
  arrayLowerEnvelope (fun q : RationalPairsIn U => rationalPairPoint q.1)
    (fun q => a q.1) (WithLp.toLp 2 p)

end PositiveQMetric.S12.Backward

#print axioms PositiveQMetric.S12.Backward.bufferedLFPP_eq_of_restrictTo_eq
#print axioms PositiveQMetric.S12.Backward.exists_bufferedLFPP_restriction_factor
