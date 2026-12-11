import PositiveQMetric.Appendix.A9Weighted
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.Metric.ContinuousWeights

/-!
# SV-17.22 (backward prover B2): weighted internal costs are jointly Borel

Lemma 13.26, paper p. 76, text lines 4008–4012: "The actual intrinsic distances are Borel
functions of the local metric data and their endpoints". Blueprint SV-17.20 and SV-17.22 use
this for the two *weighted* costs (the activity shortcut cost `(w_f · E)(P s, P t; U)` and the
insertion cost in `w_f · D` on `U_i`); imported obligation 1 of the blueprint lists it under
A.2/A.9 ("compact constrained distance is jointly lsc …; open constrained distance is jointly
Borel by compact exhaustion; weighted lengths are jointly Borel and lsc").

Appendix A.2 (`Appendix.lemmaA2_compact_internal_lsc`) proves the *unweighted* compact statement
through a speed formula over all maps `[0,1] → K`, which form a compact space in the product
topology. Weighted lengths are not lower semicontinuous in that topology: the minimum of the weight
on a time piece reads uncountably many values of the map. We replace that minimum, on a piece
`[s, t]`, by the minimum of the weight over the closed `D`-ball of radius `c (t - s)` about `P s`
inside `K` (`ballWeightMin`). The modified lower sums (`speedWeightSum`) read only finitely many
values of the map, hence are lower semicontinuous jointly in the metric and the map. For a
`c`-Lipschitz path they have the same supremum as the weighted length:
`speedWeightSum_le_weightedLen` (a `c`-Lipschitz piece stays in that ball) and
`weightedLen_le_speedWeightSum` (small `D`-balls in the compact `K` are uniformly small in the
ambient metric, because `D` is lower semicontinuous and separating; then the weight is uniformly
continuous on `K`). A constant-speed reparametrization (`exists_speedFeasible_of_weightedDistOn_lt`)
bounds the speed of near-optimal paths by `b / λ`, where `λ > 0` is the minimum of the weight on `K`.

Main results:
* `lowerSemicontinuous_weightedDistOn_of_isCompact` — the compactly constrained weighted
  distance is jointly lower semicontinuous in (metric, endpoints);
* `weightedDistOn_eq_iInf_compact` — compact exhaustion of an open set with compact closure;
* `measurable_weightedDistOn_of_compactClosure` — the open-region weighted distance is jointly Borel.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S17

open HigherDimLQGMetric LQGMetric.MetricGeometry

/-! ### A generic lower semicontinuity lemma -/

/-- Setting a lower semicontinuous function to `∞` off a closed set keeps it lower
semicontinuous. -/
theorem lowerSemicontinuous_iInf_mem_of_isClosed {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) {A : Set Z} (hA : IsClosed A) :
    LowerSemicontinuous (fun z => ⨅ (_ : z ∈ A), f z) := by
  intro z y hy
  dsimp only at hy ⊢
  by_cases hz : z ∈ A
  · rw [iInf_pos hz] at hy
    filter_upwards [hf z y hy] with z' hz'
    exact hz'.trans_le (le_iInf fun _ => le_rfl)
  · rw [iInf_neg hz] at hy
    filter_upwards [hA.isOpen_compl.mem_nhds hz] with z' hz'
    rw [iInf_neg hz']
    exact hy

section Ball

variable {S X : Type*} [TopologicalSpace S] [MetricSpace X]

/-- The minimum of `w` over the points of `K` within `D`-distance `r` of `x` (`∞` if none). -/
def ballWeightMin (D : X → X → ℝ≥0∞) (w : X → ℝ) (K : Set X) (x : X) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (z : K) (_ : D x z ≤ r), ENNReal.ofReal (w z)

/-- The ball minimum is jointly lower semicontinuous in the metric and the center. -/
theorem lowerSemicontinuous_ballWeightMin (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    {w : X → ℝ} (hw : Continuous w) {K : Set X} (hK : IsCompact K) (r : ℝ≥0∞) :
    LowerSemicontinuous (fun q : S × X => ballWeightMin (D q.1) w K q.2 r) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hA : IsClosed {qz : (S × X) × K | D qz.1.1 qz.1.2 qz.2 ≤ r} :=
    (hD.comp (show Continuous (fun qz : (S × X) × K => (qz.1.1, (qz.1.2, (qz.2 : X)))) by
      fun_prop)).isClosed_preimage r
  have hf : LowerSemicontinuous (fun qz : (S × X) × K => ENNReal.ofReal (w qz.2)) :=
    (ENNReal.continuous_ofReal.comp
      (hw.comp (continuous_subtype_val.comp continuous_snd))).lowerSemicontinuous
  exact Appendix.lowerSemicontinuous_iInf_compact_parameter
    (lowerSemicontinuous_iInf_mem_of_isClosed hf hA)

/-- A map from the unit interval into `K`, read as a curve on `ℝ` (constant outside `[0,1]`). -/
def unitPath {K : Set X} (P : unitInterval → K) : ℝ → X :=
  fun t => (P (projIcc 0 1 zero_le_one t) : X)

theorem unitPath_mem {K : Set X} (P : unitInterval → K) (t : ℝ) : unitPath P t ∈ K :=
  (P _).2

theorem continuous_unitPath_eval {K : Set X} (t : ℝ) :
    Continuous (fun P : unitInterval → K => unitPath P t) :=
  continuous_subtype_val.comp (continuous_apply _)

theorem unitPath_zero {K : Set X} (P : unitInterval → K) : unitPath P 0 = P 0 := by
  simp only [unitPath, projIcc_left]
  rfl

theorem unitPath_one {K : Set X} (P : unitInterval → K) : unitPath P 1 = P 1 := by
  simp only [unitPath, projIcc_right]
  rfl

theorem edist_projIcc_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    edist (projIcc (0 : ℝ) 1 zero_le_one s) (projIcc (0 : ℝ) 1 zero_le_one t) = edist s t := by
  rw [Subtype.edist_eq, projIcc_of_mem _ hs, projIcc_of_mem _ ht]

theorem edist_projIcc_le {u s v : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hsv : s ≤ v) (hv : v ≤ 1) :
    edist (projIcc (0 : ℝ) 1 zero_le_one u) (projIcc (0 : ℝ) 1 zero_le_one s) ≤
      ENNReal.ofReal (v - u) := by
  rw [edist_projIcc_eq ⟨hu, hus.trans (hsv.trans hv)⟩ ⟨hu.trans hus, hsv.trans hv⟩, edist_dist,
    Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hus)]
  linarith

/-- Lower sums with the ball minimum (radius `c (t - s)`) in place of the minimum along the
curve. Only the two endpoint values of each piece are read. -/
def speedWeightSum (D : X → X → ℝ≥0∞) (w : X → ℝ) (K : Set X) (c : ℝ≥0) (P : ℝ → X)
    (a b : ℝ) : ℝ≥0∞ :=
  partitionSup (fun s t => ballWeightMin D w K (P s) (c * ENNReal.ofReal (t - s)) *
    D (P s) (P t)) a b

theorem lowerSemicontinuous_speedWeightSum (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    {w : X → ℝ} (hw : Continuous w) {K : Set X} (hK : IsCompact K) (c : ℝ≥0) (a b : ℝ) :
    LowerSemicontinuous (fun q : S × (unitInterval → K) =>
      speedWeightSum (D q.1) w K c (unitPath q.2) a b) := by
  have key : ∀ s t : ℝ, LowerSemicontinuous (fun q : S × (unitInterval → K) =>
      ballWeightMin (D q.1) w K (unitPath q.2 s) (c * ENNReal.ofReal (t - s)) *
        D q.1 (unitPath q.2 s) (unitPath q.2 t)) := fun s t => by
    have hs : Continuous (fun q : S × (unitInterval → K) => unitPath q.2 s) :=
      (continuous_unitPath_eval s).comp continuous_snd
    have ht : Continuous (fun q : S × (unitInterval → K) => unitPath q.2 t) :=
      (continuous_unitPath_eval t).comp continuous_snd
    exact Appendix.lowerSemicontinuous_ennreal_mul
      ((lowerSemicontinuous_ballWeightMin D hD hw hK _).comp (continuous_fst.prodMk hs))
      (hD.comp (continuous_fst.prodMk (hs.prodMk ht)))
  exact Appendix.lowerSemicontinuous_partitionSup _ a b key

/-- A `c`-Lipschitz map of the unit interval into `K` with prescribed endpoints. -/
def SpeedFeasible (D : X → X → ℝ≥0∞) {K : Set X} (c : ℝ≥0) (x y : X)
    (P : unitInterval → K) : Prop :=
  (P 0 : X) = x ∧ (P 1 : X) = y ∧ ∀ s t, D (P s) (P t) ≤ c * edist s t

theorem isClosed_speedFeasible (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2)) (K : Set X)
    (c : ℝ≥0) :
    IsClosed {q : (S × (X × X)) × (unitInterval → K) |
      SpeedFeasible (D q.1.1) c q.1.2.1 q.1.2.2 q.2} := by
  show IsClosed ({q : (S × (X × X)) × (unitInterval → K) | (q.2 0 : X) = q.1.2.1} ∩
    ({q : (S × (X × X)) × (unitInterval → K) | (q.2 1 : X) = q.1.2.2} ∩
      {q : (S × (X × X)) × (unitInterval → K) |
        ∀ s t, D q.1.1 (q.2 s) (q.2 t) ≤ c * edist s t}))
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_)
  have hst (s t : unitInterval) :=
    (hD.comp (show Continuous (fun q : (S × (X × X)) × (unitInterval → K) =>
      (q.1.1, ((q.2 s : X), (q.2 t : X)))) by fun_prop)).isClosed_preimage
        ((c : ℝ≥0∞) * edist s t)
  have heq : {q : (S × (X × X)) × (unitInterval → K) |
      ∀ s t, D q.1.1 (q.2 s) (q.2 t) ≤ c * edist s t} =
      ⋂ s, ⋂ t, ((fun p : S × (X × X) => D p.1 p.2.1 p.2.2) ∘
        fun q : (S × (X × X)) × (unitInterval → K) =>
          (q.1.1, ((q.2 s : X), (q.2 t : X)))) ⁻¹' Iic (c * edist s t) := by
    ext q
    simp only [mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq, Function.comp_apply]
  rw [heq]
  exact isClosed_iInter (fun s => isClosed_iInter (fun t => hst s t))

/-- The infimum of the modified lower sums over `c`-Lipschitz maps into `K`. -/
def speedWeightInf (D : X → X → ℝ≥0∞) (w : X → ℝ) (K : Set X) (c : ℝ≥0) (x y : X) :
    ℝ≥0∞ :=
  ⨅ (P : unitInterval → K) (_ : SpeedFeasible D c x y P),
    speedWeightSum D w K c (unitPath P) 0 1

/-- For each fixed speed bound, the modified infimum is jointly lower semicontinuous. -/
theorem lowerSemicontinuous_speedWeightInf (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    {w : X → ℝ} (hw : Continuous w) {K : Set X} (hK : IsCompact K) (c : ℝ≥0) :
    LowerSemicontinuous (fun p : S × (X × X) => speedWeightInf (D p.1) w K c p.2.1 p.2.2) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsum := (lowerSemicontinuous_speedWeightSum D hD hw hK c 0 1).comp
    (show Continuous (fun q : (S × (X × X)) × (unitInterval → K) => (q.1.1, q.2)) by fun_prop)
  exact Appendix.lowerSemicontinuous_iInf_compact_parameter
    (lowerSemicontinuous_iInf_mem_of_isClosed hsum (isClosed_speedFeasible D hD K c))

end Ball

/-! ### One fixed metric: the modified sums equal the weighted length -/

section PerMetric

variable {X : Type*} [MetricSpace X]

theorem lipschitzOnWith_unitPath (D : ExtMetric X) {K : Set X} {c : ℝ≥0}
    {P : unitInterval → K} (hP : ∀ s t, D ((P s : X), (P t : X)) ≤ c * edist s t) :
    LipschitzOnWith c (D.pt ∘ unitPath P) (Icc 0 1) := by
  intro s hs t ht
  show D (unitPath P s, unitPath P t) ≤ c * edist s t
  calc D (unitPath P s, unitPath P t)
      ≤ c * edist (projIcc (0 : ℝ) 1 zero_le_one s) (projIcc (0 : ℝ) 1 zero_le_one t) :=
        hP _ _
    _ = c * edist s t := by rw [edist_projIcc_eq hs ht]

theorem curveLength_unitPath_le (D : ExtMetric X) {K : Set X} {c : ℝ≥0}
    {P : unitInterval → K} (hP : ∀ s t, D ((P s : X), (P t : X)) ≤ c * edist s t) :
    curveLength (D.pt ∘ unitPath P) 0 1 ≤ c := by
  have h := (lipschitzOnWith_unitPath D hP).comp_eVariationOn_le (g := id)
    (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [curveLength, Function.comp_id, eVariationOn_id_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] using h

/-- Easy direction: a `c`-Lipschitz piece stays in the ball of radius `c (t - s)`. -/
theorem speedWeightSum_le_weightedLen (D : ExtMetric X) (w : X → ℝ) {K : Set X} {c : ℝ≥0}
    {P : unitInterval → K} (hP : ∀ s t, D ((P s : X), (P t : X)) ≤ c * edist s t) :
    speedWeightSum (fun x y => D (x, y)) w K c (unitPath P) 0 1 ≤
      D.weightedLen w (unitPath P) 0 1 := by
  rw [ExtMetric.weightedLen, ← weightedLengthWith_edist, Appendix.weightedLength_eq_partitionSup]
  refine partitionSup_mono fun u v hu huv hv => ?_
  refine mul_le_mul' ?_ le_rfl
  refine le_infAlong fun s hs => ?_
  refine iInf_le_of_le ⟨unitPath P s, unitPath_mem P s⟩ (iInf_le_of_le ?_ le_rfl)
  calc D (unitPath P u, unitPath P s)
      ≤ c * edist (projIcc (0 : ℝ) 1 zero_le_one u) (projIcc (0 : ℝ) 1 zero_le_one s) :=
        hP _ _
    _ ≤ c * ENNReal.ofReal (v - u) := mul_le_mul' le_rfl (edist_projIcc_le hu hs.1 hs.2 hv)

/-- Small `D`-balls in a compact set are uniformly small in the ambient metric (the metric is
lower semicontinuous and separating), so the weight varies little on them. -/
theorem exists_ballRadius (D : ExtMetric X) (hD : LowerSemicontinuous (fun p : X × X => D p))
    {w : X → ℝ} (hw : Continuous w) {K : Set X} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ z ∈ K, D (x, z) ≤ ENNReal.ofReal ρ → w x ≤ w z + η := by
  obtain ⟨δ, hδ, hwδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hw.continuousOn) η hη
  set C : Set (X × X) := (K ×ˢ K) ∩ {p | δ ≤ dist p.1 p.2} with hC
  have hCc : IsCompact C :=
    (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  have hfar : ∀ x ∈ K, ∀ z ∈ K, (x, z) ∉ C → w x ≤ w z + η := by
    intro x hx z hz hxz
    have hd : dist x z < δ := by
      by_contra h
      exact hxz ⟨⟨hx, hz⟩, not_lt.mp h⟩
    have h := hwδ x hx z hz hd
    rw [Real.dist_eq] at h
    linarith [le_abs_self (w x - w z)]
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · exact ⟨1, one_pos, fun x hx z hz _ => hfar x hx z hz (by rw [hCe]; exact notMem_empty _)⟩
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      LowerSemicontinuousOn.exists_isMinOn hCne hCc (hD.lowerSemicontinuousOn C)
    have hpos : 0 < D p₀ := by
      rw [pos_iff_ne_zero]
      intro h0
      have hxy : p₀.1 = p₀.2 := (D.eq_zero_iff p₀.1 p₀.2).mp h0
      have hdist := hp₀.2
      simp only [mem_ofPred_eq, hxy, dist_self] at hdist
      linarith
    obtain ⟨ρ, _, hρpos, hρlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
    refine ⟨ρ, ENNReal.ofReal_pos.mp hρpos, fun x hx z hz hxz => hfar x hx z hz fun hmem => ?_⟩
    exact absurd ((isMinOn_iff.mp hmin _ hmem).trans hxz) (not_le.mpr hρlt)

/-- Hard direction: for a `c`-Lipschitz map into the compact `K`, the weighted length is at
most the supremum of the modified lower sums. -/
theorem weightedLen_le_speedWeightSum (D : ExtMetric X)
    (hD : LowerSemicontinuous (fun p : X × X => D p)) {w : X → ℝ} (hw : Continuous w)
    {K : Set X} (hK : IsCompact K) {c : ℝ≥0} {P : unitInterval → K}
    (hP : ∀ s t, D ((P s : X), (P t : X)) ≤ c * edist s t) :
    D.weightedLen w (unitPath P) 0 1 ≤
      speedWeightSum (fun x y => D (x, y)) w K c (unitPath P) 0 1 := by
  set Q : ℝ → D.Space := D.pt ∘ unitPath P with hQ
  set g : ℝ → ℝ → ℝ≥0∞ := fun s t => ballWeightMin (fun x y => D (x, y)) w K (unitPath P s)
    (c * ENNReal.ofReal (t - s)) * D (unitPath P s, unitPath P t) with hg
  have hlen : curveLength Q 0 1 ≤ c := curveLength_unitPath_le D hP
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set η : ℝ := (ε : ℝ) / ((c : ℝ) + 1) with hηdef
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos hε' hc1
  have hηc : ENNReal.ofReal η * (c : ℝ≥0∞) ≤ ε := by
    rw [← ENNReal.ofReal_coe_nnreal (p := c), ← ENNReal.ofReal_mul hη.le,
      ← ENNReal.ofReal_coe_nnreal (p := ε)]
    apply ENNReal.ofReal_le_ofReal
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ hc1]
    nlinarith [c.coe_nonneg]
  obtain ⟨ρ, hρ, hball⟩ := exists_ballRadius D hD hw hK hη
  obtain ⟨N, hN⟩ := exists_nat_ge ((c : ℝ) / ρ)
  set M : ℕ := N + 1 with hMdef
  have hM : (0 : ℝ) < M := by positivity
  have hcM : (c : ℝ) ≤ ρ * M := by
    rw [div_le_iff₀ hρ] at hN
    have : (N : ℝ) ≤ M := by simp [hMdef]
    nlinarith
  -- pointwise comparison on short pieces
  have hpt : ∀ u v : ℝ, u ≤ v → v - u ≤ 1 / (M : ℝ) →
      infAlong (w ∘ D.val) Q u v * edist (Q u) (Q v) ≤
        g u v + ENNReal.ofReal η * edist (Q u) (Q v) := by
    intro u v huv hvu
    have hwt : infAlong (w ∘ D.val) Q u v ≤ ballWeightMin (fun x y => D (x, y)) w K
        (unitPath P u) (c * ENNReal.ofReal (v - u)) + ENNReal.ofReal η := by
      calc infAlong (w ∘ D.val) Q u v ≤ ENNReal.ofReal ((w ∘ D.val) (Q u)) :=
           infAlong_le ⟨le_rfl, huv⟩
       _ ≤ ballWeightMin (fun x y => D (x, y)) w K (unitPath P u)
             (c * ENNReal.ofReal (v - u)) + ENNReal.ofReal η := by
         unfold ballWeightMin
         rw [ENNReal.iInf_add]
         refine le_iInf fun z => ?_
         rw [ENNReal.iInf_add]
         refine le_iInf fun hz => ?_
         have hr : (c : ℝ≥0∞) * ENNReal.ofReal (v - u) ≤ ENNReal.ofReal ρ := by
           rw [← ENNReal.ofReal_coe_nnreal (p := c), ← ENNReal.ofReal_mul c.coe_nonneg]
           apply ENNReal.ofReal_le_ofReal
           calc (c : ℝ) * (v - u) ≤ c * (1 / M) := by gcongr
             _ = c / M := by ring
             _ ≤ ρ := by rw [div_le_iff₀ hM]; exact hcM
         have h := hball _ (unitPath_mem P u) z z.2 (hz.trans hr)
         exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
    calc infAlong (w ∘ D.val) Q u v * edist (Q u) (Q v)
        ≤ (ballWeightMin (fun x y => D (x, y)) w K (unitPath P u) (c * ENNReal.ofReal (v - u)) +
            ENNReal.ofReal η) * edist (Q u) (Q v) := mul_le_mul' hwt le_rfl
      _ = g u v + ENNReal.ofReal η * edist (Q u) (Q v) := by rw [add_mul]; rfl
  -- one grid piece
  have hpiece : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / (M : ℝ) →
      weightedLength (w ∘ D.val) Q a b ≤
        partitionSup g a b + ENNReal.ofReal η * curveLength Q a b := by
    intro a b hab hba
    rw [← weightedLengthWith_edist, Appendix.weightedLength_eq_partitionSup]
    refine partitionSup_le fun q => ?_
    calc q.sum (fun s t => infAlong (w ∘ D.val) Q s t * edist (Q s) (Q t))
        ≤ q.sum (fun s t => g s t + ENNReal.ofReal η * edist (Q s) (Q t)) := by
          unfold IccPartition.sum
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨h1, h2, h3⟩ := q.step (Finset.mem_range.mp hi)
          exact hpt _ _ h2 (by linarith)
      _ = q.sum g + ENNReal.ofReal η * q.sum (fun s t => edist (Q s) (Q t)) := by
          unfold IccPartition.sum
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ partitionSup g a b + ENNReal.ofReal η * curveLength Q a b := by
          gcongr
          · exact le_partitionSup q
          · rw [← curveLengthWith_edist]
            exact le_partitionSup q
  -- the grid
  let a : ℕ → ℝ := fun k => (k : ℝ) / M
  have ha0 : a 0 = 0 := by simp [a]
  have haM : a M = 1 := div_self hM.ne'
  have hstep : ∀ k, a (k + 1) - a k = 1 / (M : ℝ) := by
    intro k
    simp only [a]
    push_cast
    ring
  have hmono : ∀ k, a k ≤ a (k + 1) := fun k => by linarith [hstep k, one_div_pos.mpr hM]
  have hnonneg : ∀ k, 0 ≤ a k := fun k => by positivity
  have hgrid : ∀ k : ℕ, weightedLength (w ∘ D.val) Q 0 (a k) ≤
      partitionSup g 0 (a k) + ENNReal.ofReal η * curveLength Q 0 (a k) := by
    intro k
    induction k with
    | zero => rw [ha0, weightedLength_self]; exact zero_le
    | succ k ih =>
      rw [← weightedLength_add (hnonneg k) (hmono k), ← curveLength_add Q (hnonneg k) (hmono k)]
      calc weightedLength (w ∘ D.val) Q 0 (a k) + weightedLength (w ∘ D.val) Q (a k) (a (k + 1))
          ≤ (partitionSup g 0 (a k) + ENNReal.ofReal η * curveLength Q 0 (a k)) +
              (partitionSup g (a k) (a (k + 1)) +
                ENNReal.ofReal η * curveLength Q (a k) (a (k + 1))) :=
            add_le_add ih (hpiece _ _ (hmono k) (hstep k).le)
        _ = (partitionSup g 0 (a k) + partitionSup g (a k) (a (k + 1))) +
              ENNReal.ofReal η * (curveLength Q 0 (a k) + curveLength Q (a k) (a (k + 1))) := by
            ring
        _ ≤ partitionSup g 0 (a (k + 1)) +
              ENNReal.ofReal η * (curveLength Q 0 (a k) + curveLength Q (a k) (a (k + 1))) := by
            gcongr
            exact partitionSup_add_le (hnonneg k) (hmono k)
  have hfinal := hgrid M
  rw [haM] at hfinal
  calc D.weightedLen w (unitPath P) 0 1 = weightedLength (w ∘ D.val) Q 0 1 := rfl
    _ ≤ partitionSup g 0 1 + ENNReal.ofReal η * curveLength Q 0 1 := hfinal
    _ ≤ speedWeightSum (fun x y => D (x, y)) w K c (unitPath P) 0 1 + ε := by
        gcongr
        · exact le_rfl
        · exact (mul_le_mul' le_rfl hlen).trans hηc

/-- Constant-speed reparametrization: a path in `K` of weighted length `< b` gives a feasible
map of speed at most `b / λ` with the same weighted length. -/
theorem exists_speedFeasible_of_weightedDistOn_lt (D : ExtMetric X) {w : X → ℝ}
    {K : Set X} {lam : ℝ} (hlam : 0 < lam) (hwK : ∀ z ∈ K, lam ≤ w z) {x y : X}
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (h : D.weightedDistOn w K (x, y) < b) :
    ∃ P : unitInterval → K,
      SpeedFeasible (fun u v => D (u, v)) (b / ENNReal.ofReal lam).toNNReal x y P ∧
        D.weightedLen w (unitPath P) 0 1 < b := by
  unfold ExtMetric.weightedDistOn weylDistOn at h
  simp only [iInf_lt_iff] at h
  obtain ⟨Q, hQc, hQ0, hQ1, hQK, hQb⟩ := h
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, lam ≤ (w ∘ D.val) (Q s) := by
    intro s hs
    obtain ⟨k, hk, hkQ⟩ := hQK hs
    rw [← hkQ]
    exact hwK k hk
  have hcl : ENNReal.ofReal lam * curveLength Q 0 1 ≤ weightedLength (w ∘ D.val) Q 0 1 :=
    ofReal_mul_curveLength_le_weightedLength zero_le_one hbound
  have hlam' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hcllt : curveLength Q 0 1 < b / ENNReal.ofReal lam := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hlam') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hcl.trans_lt hQb
  have hfin : curveLength Q 0 1 ≠ ⊤ := ne_top_of_lt hcllt
  have hdivtop : b / ENNReal.ofReal lam ≠ ⊤ := ENNReal.div_ne_top hb hlam'
  set L : ℝ := (curveLength Q 0 1).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨-, -, hR0, hRL, hRK⟩ := lengthParam_props zero_le_one hQc hfin hQK
  have hRlip := lipschitzOnWith_lengthParam zero_le_one hQc hfin
  set R := lengthParam Q 0 1 with hRdef
  have hmem : ∀ t : unitInterval, L * (t : ℝ) ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg hL0 t.2.1, by nlinarith [t.2.1, t.2.2]⟩
  let P : unitInterval → K := fun t => ⟨D.val (R (L * t)), by
    obtain ⟨k, hk, hkR⟩ := hRK (hmem t)
    rw [← hkR]
    exact hk⟩
  have hLc : ENNReal.ofReal L ≤ ((b / ENNReal.ofReal lam).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hdivtop, hL, ENNReal.ofReal_toReal hfin]
    exact hcllt.le
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · show D.val (R (L * ((0 : unitInterval) : ℝ))) = x
    rw [Set.Icc.coe_zero, mul_zero, hR0, hQ0]
    rfl
  · show D.val (R (L * ((1 : unitInterval) : ℝ))) = y
    rw [Set.Icc.coe_one, mul_one, hRL, hQ1]
    rfl
  · intro s t
    show edist (R (L * (s : ℝ))) (R (L * (t : ℝ))) ≤ _
    calc edist (R (L * (s : ℝ))) (R (L * (t : ℝ))) ≤ (1 : ℝ≥0) * edist (L * (s : ℝ)) (L * t) :=
          hRlip (hmem s) (hmem t)
      _ = ENNReal.ofReal L * edist s t := by
          rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, ← mul_sub,
            abs_mul, abs_of_nonneg hL0, ENNReal.ofReal_mul hL0]
          rfl
      _ ≤ _ := mul_le_mul' hLc le_rfl
  · have heq : EqOn (D.pt ∘ unitPath P) (fun s => R (0 + s * (L - 0))) (Icc 0 1) := by
      intro s hs
      show D.pt (D.val (R (L * ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ)))) =
        R (0 + s * (L - 0))
      rw [projIcc_of_mem _ hs]
      show R (L * s) = R (0 + s * (L - 0))
      congr 1
      ring
    calc D.weightedLen w (unitPath P) 0 1 = weightedLength (w ∘ D.val) (D.pt ∘ unitPath P) 0 1 :=
          rfl
      _ = weightedLength (w ∘ D.val) (fun s => R (0 + s * (L - 0))) 0 1 :=
          weightedLength_congr heq
      _ = weightedLength (w ∘ D.val) R 0 L := weightedLength_affine hL0
      _ = weightedLength (w ∘ D.val) Q 0 1 :=
          (weightedLength_eq_lengthParam zero_le_one hQc hfin).symm
      _ < b := hQb

/-- A feasible map is a competitor for the compactly constrained weighted distance. -/
theorem weightedDistOn_le_weightedLen_unitPath (D : ExtMetric X) (w : X → ℝ) {K : Set X}
    {c : ℝ≥0} {x y : X} {P : unitInterval → K}
    (hP : SpeedFeasible (fun u v => D (u, v)) c x y P) :
    D.weightedDistOn w K (x, y) ≤ D.weightedLen w (unitPath P) 0 1 := by
  obtain ⟨h0, h1, hP⟩ := hP
  unfold ExtMetric.weightedDistOn ExtMetric.weightedLen
  refine weylDistOn_le (lipschitzOnWith_unitPath D hP).continuousOn ?_ ?_ ?_
  · show D.pt (unitPath P 0) = D.pt x
    rw [unitPath_zero, h0]
  · show D.pt (unitPath P 1) = D.pt y
    rw [unitPath_one, h1]
  · intro t _
    exact ⟨unitPath P t, unitPath_mem P t, rfl⟩

theorem exists_pos_le_on_compact {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {K : Set X} (hK : IsCompact K) : ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, lam ≤ w z := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, by simp [hKe]⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hw.continuousOn
    exact ⟨w z₀, hpos z₀, fun z hz => isMinOn_iff.mp hmin z hz⟩

end PerMetric

/-! ### Joint lower semicontinuity and Borel measurability -/

section Joint

variable {S X : Type*} [TopologicalSpace S] [MetricSpace X]

/-- Weighted analogue of Appendix A.2's compact statement: the compactly constrained weighted
distance is jointly lower semicontinuous in the metric data and both endpoints, for a positive
continuous weight. -/
theorem lowerSemicontinuous_weightedDistOn_of_isCompact (D : S → ExtMetric X)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2))
    {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {K : Set X} (hK : IsCompact K) :
    LowerSemicontinuous (fun p : S × (X × X) => (D p.1).weightedDistOn w K p.2) := by
  obtain ⟨lam, hlam, hwK⟩ := exists_pos_le_on_compact hw hpos hK
  intro p₀ a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hbtop : b ≠ ⊤ := ne_top_of_lt hb
  set c₀ : ℝ≥0 := (b / ENNReal.ofReal lam).toNNReal with hc₀
  have hf := lowerSemicontinuous_speedWeightInf (fun s x y => D s (x, y)) hD hw hK c₀
  have hfix : LowerSemicontinuous (fun q : X × X => D p₀.1 q) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hgt : b < speedWeightInf (fun x y => D p₀.1 (x, y)) w K c₀ p₀.2.1 p₀.2.2 := by
    refine hb.trans_le (le_iInf₂ fun P hP => ?_)
    calc (D p₀.1).weightedDistOn w K p₀.2 ≤ (D p₀.1).weightedLen w (unitPath P) 0 1 :=
          weightedDistOn_le_weightedLen_unitPath _ w hP
      _ ≤ _ := weightedLen_le_speedWeightSum (D p₀.1) hfix hw hK hP.2.2
  filter_upwards [hf p₀ b hgt] with p hp
  by_contra hle
  push Not at hle
  obtain ⟨P, hP, hPb⟩ :=
    exists_speedFeasible_of_weightedDistOn_lt (D p.1) hlam hwK hbtop (hle.trans_lt hab)
  have hlt : speedWeightInf (fun x y => D p.1 (x, y)) w K c₀ p.2.1 p.2.2 < b :=
    (iInf₂_le P hP).trans_lt ((speedWeightSum_le_weightedLen (D p.1) w hP.2.2).trans_lt hPb)
  exact absurd hp (not_lt.mpr hlt.le)

/-- Compact exhaustion for an open region with compact closure: a metric-continuous path in
the region is ambient continuous (lsc separating metric on the compact closure), so its compact
image lies in one member of the exhaustion. -/
theorem weightedDistOn_eq_iInf_compact (D : ExtMetric X)
    (hD : LowerSemicontinuous (fun p : X × X => D p)) (w : X → ℝ) {U : Set X}
    (hU : IsCompact (closure U)) (H : CompactExhaustion U) (x y : X) :
    D.weightedDistOn w U (x, y) = ⨅ n, D.weightedDistOn w ((H n).image Subtype.val) (x, y) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun n => D.weightedDistOn_anti w (by
      rintro _ ⟨z, _, rfl⟩
      exact z.2) (x, y)
  · unfold ExtMetric.weightedDistOn weylDistOn
    refine le_iInf fun Q => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hS => ?_
    let m : EMetricSpace X := (inferInstance : EMetricSpace D.Space)
    let f : unitInterval → Appendix.TestedMetricSpace m := fun t => Q t
    have hf : Continuous f := hc.comp_continuous continuous_subtype_val (fun t => t.2)
    have hfU : ∀ t, Appendix.ambientPoint (f t) ∈ U := fun t => by
      obtain ⟨u, hu, hQu⟩ := hS t.2
      have hu' : Appendix.ambientPoint (f t) = u := hQu.symm
      rw [hu']
      exact hu
    have hamb := Appendix.continuous_ambient_of_compact_range m hD hU
      (fun t => subset_closure (hfU t)) hf
    let g : unitInterval → U := fun t => ⟨Appendix.ambientPoint (f t), hfU t⟩
    have hg : Continuous g := hamb.subtype_mk _
    obtain ⟨n, hn⟩ := H.exists_superset_of_isCompact (isCompact_univ.image hg)
    refine (iInf_le _ n).trans ?_
    refine iInf_le_of_le Q (iInf_le_of_le hc (iInf_le_of_le h0 (iInf_le_of_le h1
      (iInf_le_of_le ?_ le_rfl))))
    intro t ht
    exact ⟨D.val (Q t), ⟨g ⟨t, ht⟩, hn (mem_image_of_mem g (mem_univ _)), rfl⟩, rfl⟩

/-- The weighted internal distance in an open region with compact closure is jointly Borel in
the metric data and both endpoints, for any positive continuous weight. -/
theorem measurable_weightedDistOn_of_compactClosure
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace (S × (X × X))] [OpensMeasurableSpace (S × (X × X))]
    (D : S → ExtMetric X) (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2))
    {w : X → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {U : Set X} (hU : IsOpen U)
    (hcl : IsCompact (closure U)) :
    Measurable (fun p : S × (X × X) => (D p.1).weightedDistOn w U p.2) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let H := CompactExhaustion.choice U
  have hfix (s : S) : LowerSemicontinuous (fun q : X × X => D s q) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have heq : (fun p : S × (X × X) => (D p.1).weightedDistOn w U p.2) =
      fun p => ⨅ n, (D p.1).weightedDistOn w ((H n).image Subtype.val) p.2 := by
    funext p
    exact weightedDistOn_eq_iInf_compact (D p.1) (hfix p.1) w hcl H p.2.1 p.2.2
  rw [heq]
  exact Measurable.iInf fun n => (lowerSemicontinuous_weightedDistOn_of_isCompact D hD hw hpos
    ((H.isCompact n).image continuous_subtype_val)).measurable

end Joint

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.lowerSemicontinuous_weightedDistOn_of_isCompact
#print axioms PositiveQMetric.S17.weightedDistOn_eq_iInf_compact
#print axioms PositiveQMetric.S17.measurable_weightedDistOn_of_compactClosure
