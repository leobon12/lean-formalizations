import PositiveQMetric.Bridges.IndepArrayBlocks
import PositiveQMetric.S14.BridgedInverse
import PositiveQMetric.S12.RationalReconstruction

/-!
# INDEP-1: carrier transport and envelope comparison

Deterministic adapters between PR-SV-11/12's carrier `Space d` (Euclidean) and S14's carrier
`Fin d → ℝ` (sup norm).

* `weightedLength_comp_edist`, `weylDistOn_equiv`: Weyl distances are invariant under an
  `edist`-preserving bijection.
* `weightedDistOn_toFin`: the weighted distance of `LSCMetric.toFin M` on `coordEquiv ⁻¹' U` with
  weight `w ∘ coordEquiv` equals that of `M` on `U`.
* `envArr_eq_rationalEnvelope`: my ambient sup-metric envelope `envArr` of an array that agrees
  with `f` on rational pairs in an open `U` (whatever its values off `U`) equals S12's relative Euclidean
  `rationalEnvelope U f` at every pair of points of `U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

/-! ### Transport of Weyl distances -/

theorem curveLength_comp_edist {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : ∀ a b, edist (f a) (f b) = edist a b) (P : ℝ → X) (a b : ℝ) :
    curveLength (f ∘ P) a b = curveLength P a b := by
  unfold curveLength eVariationOn
  simp only [Function.comp_apply, hf]

theorem weightedLength_comp_edist {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : ∀ a b, edist (f a) (f b) = edist a b) (w : Y → ℝ) (P : ℝ → X) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength w (f ∘ P) a b =
      HigherDimLQGMetric.weightedLength (w ∘ f) P a b := by
  unfold HigherDimLQGMetric.weightedLength
  congr 1
  funext u v
  rw [curveLength_comp_edist f hf]
  rfl

theorem weylDistOn_equiv {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ Y) (he : ∀ a b, edist (e a) (e b) = edist a b) (w : Y → ℝ) (S : Set Y) (x y : X) :
    HigherDimLQGMetric.weylDistOn (w ∘ e) (e ⁻¹' S) x y =
      HigherDimLQGMetric.weylDistOn w S (e x) (e y) := by
  have he' : ∀ a b, edist (e.symm a) (e.symm b) = edist a b := fun a b => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have hiso : Isometry e := fun a b => he a b
  have hiso' : Isometry e.symm := fun a b => he' a b
  apply le_antisymm
  · refine le_iInf fun Q => le_iInf fun hQc => le_iInf fun hQ0 => le_iInf fun hQ1 =>
      le_iInf fun hQS => ?_
    have hc : ContinuousOn (e.symm ∘ Q) (Icc 0 1) := hiso'.continuous.comp_continuousOn hQc
    refine (HigherDimLQGMetric.weylDistOn_le hc (by simp [hQ0]) (by simp [hQ1])
      (fun t ht => by simpa using hQS ht)).trans_eq ?_
    rw [← weightedLength_comp_edist e he]
    congr 1
    funext t
    simp
  · refine le_iInf fun P => le_iInf fun hPc => le_iInf fun hP0 => le_iInf fun hP1 =>
      le_iInf fun hPS => ?_
    have hc : ContinuousOn (e ∘ P) (Icc 0 1) := hiso.continuous.comp_continuousOn hPc
    refine (HigherDimLQGMetric.weylDistOn_le hc (by simp [hP0]) (by simp [hP1])
      (fun t ht => hPS ht)).trans_eq ?_
    rw [weightedLength_comp_edist e he]

/-- **Weighted distances of `toFin M`.** -/
theorem weightedDistOn_toFin {d : ℕ} (M : LSCMetric (Space d)) (w : Space d → ℝ)
    (U : Set (Space d)) (x y : Fin d → ℝ) :
    (S14.LSCMetric.toFin M).toExtMetric.weightedDistOn (fun z => w (S14.coordEquiv d z))
        (S14.coordEquiv d ⁻¹' U) (x, y) =
      M.toExtMetric.weightedDistOn w U (S14.coordEquiv d x, S14.coordEquiv d y) := by
  unfold ExtMetric.weightedDistOn
  let e : (S14.LSCMetric.toFin M).toExtMetric.Space ≃ M.toExtMetric.Space := S14.coordEquiv d
  have he : ∀ a b, edist (e a) (e b) = edist a b := fun _ _ => rfl
  have h := weylDistOn_equiv e he (w ∘ M.toExtMetric.val) (M.toExtMetric.pt '' U) x y
  have hset : (S14.LSCMetric.toFin M).toExtMetric.pt '' (S14.coordEquiv d ⁻¹' U) =
      e ⁻¹' (M.toExtMetric.pt '' U) := by
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨S14.coordEquiv d b, hb, rfl⟩
    · rintro ⟨b, hb, hbz⟩
      refine ⟨z, ?_, rfl⟩
      have : b = S14.coordEquiv d z := hbz
      show S14.coordEquiv d z ∈ U
      rw [← this]
      exact hb
  rw [hset]
  exact h

/-! ### Envelope comparison -/

/-- **Ambient sup-metric envelope versus S12's relative Euclidean envelope.** -/
theorem envArr_eq_rationalEnvelope {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (f : U × U → ℝ≥0∞) (a : RatArr d)
    (ha : ∀ (pq : RatPair d) (hp : HigherDimLFPP.ratPt pq.1 ∈ U) (hq : HigherDimLFPP.ratPt pq.2 ∈ U),
      a pq = f (⟨HigherDimLFPP.ratPt pq.1, hp⟩, ⟨HigherDimLFPP.ratPt pq.2, hq⟩))
    (x y : Fin d → ℝ) (hx : S14.coordEquiv d x ∈ U) (hy : S14.coordEquiv d y ∈ U) :
    envArr a x y = rationalEnvelope U f (⟨S14.coordEquiv d x, hx⟩, ⟨S14.coordEquiv d y, hy⟩) := by
  set K : ℝ≥0 := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal) with hK
  have hlip : ∀ u v : Fin d → ℝ, dist (S14.coordEquiv d u) (S14.coordEquiv d v) ≤ K * dist u v :=
    fun u v => (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul u v
  have hlip' : ∀ u v : Fin d → ℝ, dist u v ≤ dist (S14.coordEquiv d u) (S14.coordEquiv d v) :=
    fun u v => by
      have := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul
        (S14.coordEquiv d u) (S14.coordEquiv d v)
      simp only [NNReal.coe_one, one_mul] at this
      exact this
  have hrat : ∀ q : Fin d → ℚ, S14.coordEquiv d (fun i => (q i : ℝ)) = HigherDimLFPP.ratPt q :=
    fun q => rfl
  unfold envArr S12.arrayLowerEnvelope rationalEnvelope
  apply le_antisymm
  · -- each sup-ball infimum is below a Euclidean-ball infimum
    refine iSup₂_le fun r hr => ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (show (2⁻¹ : ℝ) < 1 by norm_num)
    refine le_iSup_of_le m (le_iInf fun p => le_iInf fun q => le_iInf fun hp => le_iInf fun hq => ?_)
    refine iInf₂_le (p.1, q.1) ?_ |>.trans_eq (ha (p.1, q.1) p.2 q.2)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨((hlip' _ _).trans_lt hp).trans hm, ((hlip' _ _).trans_lt hq).trans hm⟩
  · refine iSup_le fun m => ?_
    -- a sup-ball small enough to sit in `U` and inside the Euclidean ball
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU _ hx
    obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.mp hU _ hy
    set r : ℝ := min ((2⁻¹ : ℝ) ^ m) (min ρ ρ') / (K + 1) with hrdef
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have hr : 0 < r := div_pos (lt_min (by positivity) (lt_min hρ hρ')) hK1
    have hsmall : ∀ u v : Fin d → ℝ, dist u v < r →
        dist (S14.coordEquiv d u) (S14.coordEquiv d v) < min ((2⁻¹ : ℝ) ^ m) (min ρ ρ') := by
      intro u v huv
      calc dist (S14.coordEquiv d u) (S14.coordEquiv d v) ≤ K * dist u v := hlip u v
        _ ≤ (K + 1) * dist u v := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (K + 1) * r := mul_lt_mul_of_pos_left huv hK1
        _ = min ((2⁻¹ : ℝ) ^ m) (min ρ ρ') := by rw [hrdef]; field_simp
    refine le_iSup₂_of_le r hr (le_iInf fun pq => le_iInf fun hpq => ?_)
    rw [Prod.dist_eq, max_lt_iff] at hpq
    have h1 := hsmall _ _ hpq.1
    have h2 := hsmall _ _ hpq.2
    have hp : HigherDimLFPP.ratPt pq.1 ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_comm, ← hrat]
      exact h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hq : HigherDimLFPP.ratPt pq.2 ∈ U := by
      apply hball'
      rw [Metric.mem_ball, dist_comm, ← hrat]
      exact h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [ha pq hp hq]
    refine iInf_le_of_le ⟨pq.1, hp⟩ (iInf_le_of_le ⟨pq.2, hq⟩ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
    · rw [← hrat]; exact h1.trans_le (min_le_left _ _)
    · rw [← hrat]; exact h2.trans_le (min_le_left _ _)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.weylDistOn_equiv
#print axioms PositiveQMetric.Bridges.weightedDistOn_toFin
#print axioms PositiveQMetric.Bridges.envArr_eq_rationalEnvelope
