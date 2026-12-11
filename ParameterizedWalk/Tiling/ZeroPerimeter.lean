import ParameterizedWalk.Tiling.SingularSet
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Consequences of the zero perimeter condition

Paper §1.2, Remark 1.2; blueprint W1 Lemma 1.2.A and W2 Lemma 3.A(b)–(d):

* `omega_mul_tsum_pow_le`: a family as in (1.10) has `ω_d ∑_j r_j^{d-1} ≤ ε` (Lemma 3.A(b));
* `hausdorffMeasure_singularSet_eq_zero`: `H^{d-1}(X) = 0` (Lemma 1.2.A, Lemma 3.A(c));
* `isTotallyDisconnected_singularSet`: for `d = 2`, `X` is totally disconnected (Lemma 1.2.A);
* `ridgeSet`: a set `R` containing all faces of dimension `≤ d-2` of all cells, with `H^{d-1}(X ∪ R) = 0`
  (Lemma 3.A(c)); `volume_singularSet_eq_zero`: `Vol_d(X) = 0`;
* `exists_generic_line`: a parallel line through a generic nearby point misses an `H^{d-1}`-null set;
* `cellsMeeting_nonempty`: every non-empty open subset of the covered set meets a cell (Lemma 3.A(d)).

The set `R` of the blueprint is the union of the faces of dimension `≤ d-2`. The Lean `ridgeSet` is the set of
points of a cell at which two supporting constraints with linearly independent normals are active. It contains
the blueprint's `R` and may be larger when the halfspace representation is redundant; all the blueprint uses
are about points off `R`, and off `ridgeSet` the local description of a cell is a half-ball
(`ParameterizedWalk/Tiling/Contact.lean`).
-/

open Set MeasureTheory Filter Module
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} (T : OrthogonalTiling d)

/-! ### Hausdorff measure from coverings by balls -/

/-- A set covered, for every `ε > 0`, by balls `B_{r_j/2}(x_j)` with `∑_j r_j^m ≤ c ε` has `H^m = 0`
(Paper Remark 1.2; blueprint W2 Lemma 3.A(c), first argument). -/
theorem hausdorffMeasure_eq_zero_of_ball_covers {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {s : Set E} {m : ℕ} (hm : 0 < m) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (x : ℕ → E) (r : ℕ → ℝ≥0),
      s ⊆ ⋃ j, Metric.ball (x j) ((r j : ℝ) / 2) ∧ ∑' j, (r j : ℝ≥0∞) ^ m ≤ c * ENNReal.ofReal ε) :
    μH[(m : ℝ)] s = 0 := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose x r hcover hsum using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (hpos n)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hbound : Tendsto (fun n : ℕ => c * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hc)
  have hrad : Tendsto (fun n : ℕ => (c * ENNReal.ofReal (1 / ((n : ℝ) + 1))) ^ ((m : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (m : ℝ)⁻¹)).tendsto (0 : ℝ≥0∞) |>.comp hbound
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hm')] using this
  have hdiam : ∀ n j, Metric.ediam (Metric.ball (x n j) ((r n j : ℝ) / 2)) ≤ (r n j : ℝ≥0∞) := by
    intro n j
    refine Metric.ediam_le fun a ha b hb => ?_
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    have h1 := Metric.mem_ball.mp ha
    have h2 := Metric.mem_ball.mp hb
    have h3 := dist_triangle_right a b (x n j)
    simp only [ENNReal.coe_toReal]
    linarith
  have hle : μH[(m : ℝ)] s ≤ liminf (fun n => ∑' j, Metric.ediam (Metric.ball (x n j) ((r n j : ℝ) / 2)) ^ (m : ℝ))
      atTop := by
    refine Measure.hausdorffMeasure_le_liminf_tsum (m : ℝ) s _ hrad
      (fun n j => Metric.ball (x n j) ((r n j : ℝ) / 2)) (Eventually.of_forall fun n j => ?_)
      (Eventually.of_forall hcover)
    refine (hdiam n j).trans ?_
    rw [ENNReal.le_rpow_inv_iff hm', ENNReal.rpow_natCast]
    exact (ENNReal.le_tsum j).trans (hsum n)
  have hle2 : liminf (fun n => ∑' j, Metric.ediam (Metric.ball (x n j) ((r n j : ℝ) / 2)) ^ (m : ℝ))
      atTop ≤ liminf (fun n : ℕ => c * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (hsum n)
    rw [ENNReal.rpow_natCast]
    exact pow_le_pow_left₀ bot_le (hdiam n j) m
  rw [hbound.liminf_eq] at hle2
  exact le_antisymm (hle.trans hle2) bot_le

/-! ### The zero perimeter condition -/

/-- The volume of the unit ball. -/
noncomputable def omega (d : ℕ) : ℝ≥0∞ := volume (Metric.ball (0 : Euc d) 1)

theorem omega_pos : 0 < omega d := Metric.measure_ball_pos _ _ one_pos

theorem omega_ne_top : omega d ≠ ⊤ := measure_ball_lt_top.ne

/-- `Vol_d(B_r(x)) / r = ω_d r^{d-1}`, also for `r = 0` (`0 / 0 = 0`), since `d ≥ 2`. -/
theorem volume_ball_div (hd : 2 ≤ d) (x : Euc d) (r : ℝ≥0) :
    volume (Metric.ball x (r : ℝ)) / (r : ℝ≥0∞) = omega d * (r : ℝ≥0∞) ^ (d - 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have : d - 1 ≠ 0 := by omega
    simp [this]
  · have hr' : (0 : ℝ) < r := by positivity
    rw [Measure.addHaar_ball_of_pos _ _ hr', finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr'.le,
      ENNReal.ofReal_coe_nnreal]
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by simpa using hr
    have hpow : (r : ℝ≥0∞) ^ d = (r : ℝ≥0∞) ^ (d - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow, mul_comm ((r : ℝ≥0∞) ^ (d - 1)) _, mul_assoc, omega, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hr0 ENNReal.coe_ne_top, one_mul, mul_comm]

/-- Blueprint W2 Lemma 3.A(b): a family as in (1.10) has `ω_d ∑_j r_j^{d-1} ≤ ε`. -/
theorem omega_mul_tsum_pow_le (hd : 2 ≤ d) {x : ℕ → Euc d} {r : ℕ → ℝ≥0} {ε : ℝ≥0∞}
    (h : ∑' j, volume (tildeRegion T (Metric.ball (x j) (r j)) ∪ Metric.ball (x j) (r j)) / (r j : ℝ≥0∞)
      ≤ ε) : omega d * ∑' j, (r j : ℝ≥0∞) ^ (d - 1) ≤ ε := by
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) h
  rw [← volume_ball_div hd]
  exact ENNReal.div_le_div_right (measure_mono subset_union_right) _

/-- Blueprint W2 Lemma 3.A(b), second part: in a family as in (1.10), `ω_d r_j^{d-1} ≤ ε` for each `j`. -/
theorem omega_mul_pow_le (hd : 2 ≤ d) {x : ℕ → Euc d} {r : ℕ → ℝ≥0} {ε : ℝ≥0∞}
    (h : ∑' j, volume (tildeRegion T (Metric.ball (x j) (r j)) ∪ Metric.ball (x j) (r j)) / (r j : ℝ≥0∞)
      ≤ ε) (j : ℕ) : omega d * (r j : ℝ≥0∞) ^ (d - 1) ≤ ε :=
  (mul_le_mul_right (ENNReal.le_tsum j) _).trans (omega_mul_tsum_pow_le T hd h)

/-- Paper Remark 1.2; blueprint W1 Lemma 1.2.A, W2 Lemma 3.A(c): condition 2 of Definition 1.1 implies
`H^{d-1}(X) = 0`. -/
theorem hausdorffMeasure_singularSet_eq_zero (hd : 2 ≤ d) (h : ZeroPerimeterAtInfinity T) :
    μH[((d - 1 : ℕ) : ℝ)] (singularSet T) = 0 := by
  refine hausdorffMeasure_eq_zero_of_ball_covers (by omega) (c := (omega d)⁻¹)
    (ENNReal.inv_ne_top.mpr omega_pos.ne') fun ε hε => ?_
  obtain ⟨x, r, hcover, hsum⟩ := h ε hε
  refine ⟨x, r, hcover, ?_⟩
  exact (ENNReal.mul_le_iff_le_inv omega_pos.ne' omega_ne_top).mp (omega_mul_tsum_pow_le T hd hsum)

/-- A set with `H^1 = 0` in a metric space is totally disconnected: the `1`-Lipschitz map `dist p` sends a
connected set containing `p ≠ q` onto a set containing `[0, dist p q]` (blueprint W1 Lemma 1.2.A, where the
orthogonal projection to a line is used instead). -/
theorem isTotallyDisconnected_of_hausdorffMeasure_one_eq_zero {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : μH[(1 : ℝ)] s = 0) :
    IsTotallyDisconnected s := by
  intro t hts ht p hp q hq
  by_contra hpq
  have hLip : LipschitzWith 1 (dist p) := LipschitzWith.dist_right p
  have himg : IsPreconnected (dist p '' t) := ht.image _ hLip.continuous.continuousOn
  have hIcc : Icc 0 (dist p q) ⊆ dist p '' t :=
    himg.Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  have hle : μH[(1 : ℝ)] (dist p '' t) ≤ 0 := by
    refine (hLip.hausdorffMeasure_image_le zero_le_one t).trans ?_
    have : μH[(1 : ℝ)] t = 0 := measure_mono_null hts hs
    simp [this]
  rw [hausdorffMeasure_real] at hle
  have hpos : 0 < volume (Icc 0 (dist p q)) := by
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr (dist_pos.mpr hpq)
  exact absurd ((measure_mono hIcc).trans hle) (not_le.mpr hpos)

/-- Blueprint W1 Lemma 1.2.A, second part: for `d = 2`, condition 2 of Definition 1.1 implies that the singular
set is totally disconnected. -/
theorem isTotallyDisconnected_singularSet (T : OrthogonalTiling 2) (h : ZeroPerimeterAtInfinity T) :
    IsTotallyDisconnected (singularSet T) := by
  have := hausdorffMeasure_singularSet_eq_zero T le_rfl h
  exact isTotallyDisconnected_of_hausdorffMeasure_one_eq_zero (by simpa using this)

/-- An `H^{d-1}`-null subset of `ℝ^d` (`d ≥ 2`) is Lebesgue null. -/
theorem volume_eq_zero_of_hausdorffMeasure_eq_zero (hd : 2 ≤ d) {S : Set (Euc d)}
    (hS : μH[((d - 1 : ℕ) : ℝ)] S = 0) : volume S = 0 := by
  have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by
    have : d - 1 < d := by omega
    exact_mod_cast this
  have h0 : μH[(d : ℝ)] S = 0 := by
    have := Measure.hausdorffMeasure_mono hlt.le S
    simpa [hS] using this
  exact Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure (Euc d)) μH[(d : ℝ)] h0

/-- Blueprint W2 Lemma 3.A(c): `Vol_d(X) = 0`. -/
theorem volume_singularSet_eq_zero (hd : 2 ≤ d) (h : ZeroPerimeterAtInfinity T) :
    volume (singularSet T) = 0 :=
  volume_eq_zero_of_hausdorffMeasure_eq_zero hd (hausdorffMeasure_singularSet_eq_zero T hd h)

/-- Blueprint W1 Setup 1.4(a): the singular set has empty interior. -/
theorem interior_singularSet_eq_empty (hd : 2 ≤ d) (h : ZeroPerimeterAtInfinity T) :
    interior (singularSet T) = ∅ := by
  by_contra hne
  have hpos := isOpen_interior.measure_pos (volume : Measure (Euc d))
    (Set.nonempty_iff_ne_empty.mpr hne)
  exact absurd (measure_mono_null interior_subset (volume_singularSet_eq_zero T hd h)) hpos.ne'

/-- Blueprint W2 Lemma 3.A(d): if `O \ X` is covered by the cells, a non-empty open `O` meets a cell. -/
theorem cellsMeeting_nonempty (hd : 2 ≤ d) (h : ZeroPerimeterAtInfinity T) {O : Set (Euc d)}
    (hO : IsOpen O) (hne : O.Nonempty) (hcov : O \ singularSet T ⊆ ⋃ v, (T.cell v).carrier) :
    (cellsMeeting T O).Nonempty := by
  have hdiff : (O \ singularSet T).Nonempty := by
    by_contra hemp
    have hsub : O ⊆ singularSet T := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)
    have := interior_maximal hsub hO
    rw [interior_singularSet_eq_empty T hd h] at this
    obtain ⟨x, hx⟩ := hne
    exact this hx
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcov hx)
  exact ⟨v, x, hv, hx.1⟩

/-! ### Hausdorff measure of subsets of affine subspaces -/

/-- A set whose differences lie in the submodule `K` has `H^s = 0` for `s > dim K`. -/
theorem hausdorffMeasure_eq_zero_of_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Submodule ℝ E} {A : Set E}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ K) {s : ℝ} (hs : (finrank ℝ K : ℝ) < s) : μH[s] A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  have hsub : A ⊆ (fun k : K => x₀ + (k : E)) '' univ := by
    intro y hy
    refine ⟨⟨y - x₀, hA y hy x₀ hx₀⟩, mem_univ _, ?_⟩
    simp
  have hLip : LipschitzWith 1 (fun k : K => x₀ + (k : E)) :=
    LipschitzWith.of_dist_le_mul fun a b => by simp [dist_eq_norm]
  have hdim : dimH A ≤ finrank ℝ K :=
    (dimH_mono hsub).trans ((hLip.dimH_image_le univ).trans (Real.dimH_univ_eq_finrank K).le)
  have hlt : dimH A < (s.toNNReal : ℝ≥0∞) := by
    refine lt_of_le_of_lt hdim ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal, ENNReal.coe_lt_coe]
    exact Real.toNNReal_lt_toNNReal_iff_of_nonneg (Nat.cast_nonneg _) |>.mpr hs
  simpa [Real.coe_toNNReal s hs0] using hausdorffMeasure_of_dimH_lt hlt

/-- A subset of a hyperplane `{⟪n, x⟫ = c}`, `n ≠ 0`, of `ℝ^d` has `H^s = 0` for `s > d - 1`. -/
theorem hausdorffMeasure_hyperplane_eq_zero (hd : 1 ≤ d) {n : Euc d} (hn : n ≠ 0) (c : ℝ) {s : ℝ}
    (hs : ((d - 1 : ℕ) : ℝ) < s) : μH[s] {x : Euc d | ⟪n, x⟫_ℝ = c} = 0 := by
  have hfact : Fact (finrank ℝ (Euc d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]; omega⟩
  refine hausdorffMeasure_eq_zero_of_sub_mem (K := (ℝ ∙ n)ᗮ) (fun x hx y hy => ?_) ?_
  · have hx' : ⟪n, x⟫_ℝ = c := hx
    have hy' : ⟪n, y⟫_ℝ = c := hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx', hy', sub_self]
  · rwa [Submodule.finrank_orthogonal_span_singleton (n := d - 1) hn]

/-- A subset of `{⟪a, x⟫ = c} ∩ {⟪b, x⟫ = c'}`, `a, b` independent, has `H^{d-1} = 0`. -/
theorem hausdorffMeasure_codimTwo_eq_zero (hd : 2 ≤ d) {a b : Euc d}
    (hab : LinearIndependent ℝ ![a, b]) (c c' : ℝ) :
    μH[((d - 1 : ℕ) : ℝ)] {x : Euc d | ⟪a, x⟫_ℝ = c ∧ ⟪b, x⟫_ℝ = c'} = 0 := by
  let N : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range ![a, b])
  have hN : finrank ℝ N = 2 := by
    simpa using finrank_span_eq_card hab
  have hfr : finrank ℝ N + finrank ℝ Nᗮ = d := by
    simpa using N.finrank_add_finrank_orthogonal
  refine hausdorffMeasure_eq_zero_of_sub_mem (K := Nᗮ) (fun x hx y hy => ?_) ?_
  · rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · simp [inner_sub_right, hx.1, hy.1]
      · simp [inner_sub_right, hx.2, hy.2]
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul t u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  · have : finrank ℝ Nᗮ < d - 1 := by omega
    exact_mod_cast this

/-! ### The set `R` of low-dimensional faces -/

/-- The part of `R` (blueprint W2 Lemma 3.A(c)) in one polytope: the points at which two supporting constraints
with independent normals are active. -/
def polytopeRidge (P : ConvexPolytope d) : Set (Euc d) :=
  {x | x ∈ P.carrier ∧ ∃ p ∈ P.halfspaces, ∃ q ∈ P.halfspaces,
    LinearIndependent ℝ ![p.1, q.1] ∧ ⟪p.1, x⟫_ℝ = p.2 ∧ ⟪q.1, x⟫_ℝ = q.2}

/-- The set `R` of blueprint W2 Lemma 3.A(c), in the form explained in the module docstring. -/
def ridgeSet : Set (Euc d) := ⋃ v, polytopeRidge (T.cell v)

theorem hausdorffMeasure_polytopeRidge_eq_zero (hd : 2 ≤ d) (P : ConvexPolytope d) :
    μH[((d - 1 : ℕ) : ℝ)] (polytopeRidge P) = 0 := by
  have hsub : polytopeRidge P ⊆ ⋃ p ∈ P.halfspaces, ⋃ q ∈ P.halfspaces,
      ⋃ _ : LinearIndependent ℝ ![p.1, q.1], {x : Euc d | ⟪p.1, x⟫_ℝ = p.2 ∧ ⟪q.1, x⟫_ℝ = q.2} := by
    rintro x ⟨-, p, hp, q, hq, hpq, h1, h2⟩
    simp only [mem_iUnion]
    exact ⟨p, hp, q, hq, hpq, h1, h2⟩
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff P.halfspaces.countable_toSet).mpr fun p _ => ?_
  refine (measure_biUnion_null_iff P.halfspaces.countable_toSet).mpr fun q _ => ?_
  refine measure_iUnion_null fun hpq => ?_
  exact hausdorffMeasure_codimTwo_eq_zero hd hpq _ _

/-- Blueprint W2 Lemma 3.A(c): `H^{d-1}(R) = 0`. -/
theorem hausdorffMeasure_ridgeSet_eq_zero (hd : 2 ≤ d) :
    μH[((d - 1 : ℕ) : ℝ)] (ridgeSet T) = 0 := by
  have := countable_vertices T
  exact measure_iUnion_null fun v => hausdorffMeasure_polytopeRidge_eq_zero hd (T.cell v)

/-- Blueprint W2 Lemma 3.A(c): `H^{d-1}(X ∪ R) = 0`. -/
theorem hausdorffMeasure_singularSet_union_ridgeSet_eq_zero (hd : 2 ≤ d)
    (h : ZeroPerimeterAtInfinity T) :
    μH[((d - 1 : ℕ) : ℝ)] (singularSet T ∪ ridgeSet T) = 0 :=
  measure_union_null (hausdorffMeasure_singularSet_eq_zero T hd h)
    (hausdorffMeasure_ridgeSet_eq_zero T hd)

/-! ### Generic lines -/

/-- Orthogonal projections do not increase Hausdorff measure. -/
theorem hausdorffMeasure_image_orthogonalProjection_eq_zero (W : Submodule ℝ (Euc d)) {s : ℝ} (hs : 0 ≤ s)
    {S : Set (Euc d)} (hS : μH[s] S = 0) : μH[s] (W.orthogonalProjectionOnto '' S) = 0 := by
  have hLip : LipschitzWith 1 W.orthogonalProjectionOnto := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa using W.orthogonalProjectionOnto.le_of_opNorm_le W.orthogonalProjectionOnto_norm_le (x - y)
  refine le_antisymm ((hLip.hausdorffMeasure_image_le hs S).trans ?_) bot_le
  simp [hS]

/-- Blueprint W2 Lemma 3.A(c), last sentence: the image of an `H^{d-1}`-null set under the orthogonal projection
onto the hyperplane `e^⊥` is Lebesgue null in this hyperplane. -/
theorem volume_image_orthogonalProjection_eq_zero (hd : 2 ≤ d) {S : Set (Euc d)}
    (hS : μH[((d - 1 : ℕ) : ℝ)] S = 0) {e : Euc d} (he : e ≠ 0) :
    volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' S) = 0 := by
  have hfact : Fact (finrank ℝ (Euc d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]; omega⟩
  have hW : finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := Submodule.finrank_orthogonal_span_singleton he
  have hnull : μH[(finrank ℝ (ℝ ∙ e)ᗮ : ℝ)] ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' S) = 0 := by
    rw [hW]
    exact hausdorffMeasure_image_orthogonalProjection_eq_zero _ (Nat.cast_nonneg _) hS
  exact Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure (ℝ ∙ e)ᗮ)
    μH[(finrank ℝ (ℝ ∙ e)ᗮ : ℝ)] hnull

/-- Blueprint W2 Lemma 3.A(c), last sentence, as used in Prop 3.1 and Lemma 3.E: if `H^{d-1}(S) = 0` then
arbitrarily close to any line of direction `e` there is a parallel line missing `S` (the projection of `S` to
`e^⊥` is null in this `(d-1)`-dimensional space). -/
theorem exists_generic_line (hd : 2 ≤ d) {S : Set (Euc d)} (hS : μH[((d - 1 : ℕ) : ℝ)] S = 0)
    (y₀ : Euc d) {e : Euc d} (he : e ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : Euc d, ⟪e, h⟫_ℝ = 0 ∧ ‖h‖ < ρ ∧ ∀ t : ℝ, y₀ + h + t • e ∉ S := by
  have hfact : Fact (finrank ℝ (Euc d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]; omega⟩
  let W : Submodule ℝ (Euc d) := (ℝ ∙ e)ᗮ
  have hW : finrank ℝ W = d - 1 := Submodule.finrank_orthogonal_span_singleton he
  let P : Euc d →L[ℝ] W := W.orthogonalProjectionOnto
  have hnull : μH[(finrank ℝ W : ℝ)] (P '' S) = 0 := by
    rw [hW]
    exact hausdorffMeasure_image_orthogonalProjection_eq_zero W (Nat.cast_nonneg _) hS
  have hball : 0 < μH[(finrank ℝ W : ℝ)] (Metric.ball (P y₀) ρ) :=
    Metric.isOpen_ball.measure_pos _ ⟨P y₀, Metric.mem_ball_self hρ⟩
  have hex : ∃ z ∈ Metric.ball (P y₀) ρ, z ∉ P '' S := by
    by_contra hcon
    have hsub : Metric.ball (P y₀) ρ ⊆ P '' S := fun z hz => by_contra fun hn => hcon ⟨z, hz, hn⟩
    exact absurd (measure_mono_null hsub hnull) hball.ne'
  obtain ⟨z, hzball, hzS⟩ := hex
  refine ⟨((z - P y₀ : W) : Euc d), ?_, ?_, ?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (z - P y₀).2
  · rw [Submodule.norm_coe, ← dist_eq_norm]
    exact Metric.mem_ball.mp hzball
  · intro t ht
    apply hzS
    refine ⟨_, ht, ?_⟩
    have he' : t • e ∈ Wᗮ := by
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self e)
    rw [map_add, map_add, W.orthogonalProjectionOnto_apply_of_mem_orthogonal he', add_zero]
    change P y₀ + W.orthogonalProjectionOnto ((z - P y₀ : W) : Euc d) = z
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
    abel

end ParameterizedWalk
