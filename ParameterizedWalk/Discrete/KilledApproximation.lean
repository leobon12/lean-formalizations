import ParameterizedWalk.Discrete.KilledPDE
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Approximation of energy minimisers (Paper Prop 2.5)

The core is `tendsto_of_approximate_minimizers`: a bounded sequence of functions which attain the
boundary values eventually, and whose energies are bounded by the energy of the minimiser `u` for a
sequence of weights increasing to the full weights, converges pointwise to `u`. The paper's diagonal
argument (which needs `V` countable) is replaced by compactness of `∏ᵥ [-M, M]` along ultrafilters.

* `IsKilledMinimizer.tendsto_of_exhaustion`: the case used by Paper Prop 2.9, Lemmas 2.10 and 2.18:
  the graph is fixed, the boundary sets `Aₙ` and killing sets `Wₙ` vary;
* `IsKilledMinimizer.tendsto_of_subgraphs`: Paper Prop 2.5 in full, for connected subgraphs
  `(Vₙ, Eₙ)` of `G` represented by conductance graphs on the subtypes `Vₙ`.

The monotonicity assumptions of the paper are weakened to the "eventually" statements they imply.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ : V → ℝ}

/-- Splitting off the killing on the boundary. If `Bᶜ ⊆ W`, killing on all of `W` is killing off `B`
plus a term depending only on the values on `B`. -/
lemma killedEnergy_compl_eq_add (G : ConductanceGraph V) (b : V → ℝ≥0) {W : Set V} (hW : Bᶜ ⊆ W)
    (f : V → ℝ) :
    killedEnergy G b Wᶜ f = killedEnergy G b B f +
      ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v := by
  rw [killedEnergy, killedEnergy, add_assoc]
  congr 1
  rw [killingEnergy, killingEnergy, ← ENNReal.tsum_add]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ B
  · by_cases hw : v ∈ W <;> simp [hv, hw]
  · have hw : v ∈ W := hW hv
    simp [hv, hw]

/-- The paper's energies (2.9), (2.40), (3.A4) also kill on the boundary; this is immaterial when the
boundary term `∑_B b φ²` is finite: they have the same minimisers as `killedEnergy G b B`. -/
theorem isKilledMinimizer_iff_empty_boundary
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤) {u : V → ℝ} :
    IsKilledMinimizer G b B φ u ↔ EqOn u φ B ∧ killedEnergy G b ∅ u < ⊤ ∧
      ∀ f : V → ℝ, EqOn f φ B → killedEnergy G b ∅ u ≤ killedEnergy G b ∅ f := by
  have hsplit : ∀ f : V → ℝ, EqOn f φ B → killedEnergy G b ∅ f = killedEnergy G b B f +
      ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v := by
    intro f hf
    have h := killedEnergy_compl_eq_add (B := B) G b (subset_univ _) f
    rw [compl_univ] at h
    rw [h, univ_inter]
    congr 1
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ B
    · simp [hv, hf hv]
    · simp [hv]
  constructor
  · intro h
    refine ⟨h.eqOn, ?_, fun f hf => ?_⟩
    · rw [hsplit u h.eqOn]
      exact ENNReal.add_lt_top.2 ⟨h.lt_top, hφ⟩
    · rw [hsplit u h.eqOn, hsplit f hf]
      gcongr
      exact h.le f hf
  · rintro ⟨h1, h2, h3⟩
    rw [hsplit u h1] at h2
    refine ⟨h1, (ENNReal.add_lt_top.1 h2).1, fun f hf => ?_⟩
    have := h3 f hf
    rw [hsplit u h1, hsplit f hf] at this
    exact (ENNReal.add_le_add_iff_right hφ.ne).1 this

/-- The core of Paper Prop 2.5. Here `w n` are weights on the index set of `killedFunctional`, below
the weights of the energy with killing on `W`, and eventually equal to them at each index. -/
theorem IsKilledMinimizer.tendsto_of_approximate_minimizers (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {W : Set V} (hW : Bᶜ ⊆ W)
    (hφ : ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {U : ℕ → V → ℝ} {M : ℝ} (hM : ∀ n x, |U n x| ≤ M) (hA : ∀ x ∈ B, ∀ᶠ n in atTop, U n x = φ x)
    (w : ℕ → (V × V) ⊕ V → ℝ≥0) (hw_le : ∀ n i, w n i ≤ killedWeight G b Wᶜ i)
    (hw_ev : ∀ i, ∀ᶠ n in atTop, killedWeight G b Wᶜ i ≤ w n i)
    (hmin : ∀ n, sqSum (w n) killedFunctional (U n) ≤ sqSum (w n) killedFunctional u) (x : V) :
    Tendsto (fun n => U n x) atTop (𝓝 (u x)) := by
  set E := killedEnergy G b Wᶜ with hE
  have hterm : ∀ f : V → ℝ, EqOn f φ B →
      ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v =
        ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v := by
    intro f hf
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ W ∩ B
    · simp [hv, hf hv.2]
    · simp [hv]
  have hEu : E u = killedEnergy G b B u +
      ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v := by
    rw [hE, killedEnergy_compl_eq_add G b hW, hterm u hu.eqOn]
  have hlim : Tendsto U atTop (𝓝 u) := by
    rw [tendsto_iff_ultrafilter]
    intro g hg
    have hK : IsCompact (Set.pi univ fun _ : V => Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hmem : (g.map U : Filter (V → ℝ)) ≤ 𝓟 (Set.pi univ fun _ : V => Icc (-M) M) := by
      rw [le_principal_iff]
      refine Filter.mem_map.2 (Filter.univ_mem' fun n y _ => ?_)
      exact _root_.abs_le.1 (hM n y)
    obtain ⟨t, -, ht⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK _ hmem
    have htU : Tendsto U g (𝓝 t) := ht
    have htpt : ∀ y, Tendsto (fun n => U n y) g (𝓝 (t y)) := tendsto_pi_nhds.1 htU
    have htB : EqOn t φ B := by
      intro y hy
      have h1 : Tendsto (fun n => U n y) g (𝓝 (φ y)) :=
        tendsto_const_nhds.congr' (((hA y hy).filter_mono hg).mono fun n hn => hn.symm)
      exact tendsto_nhds_unique (htpt y) h1
    have hEt : E t ≤ E u := by
      rw [hE, killedEnergy_eq_sqSum, sqSum, ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hconv : Tendsto (fun n => ∑ i ∈ s,
          ENNReal.ofReal ((killedWeight G b Wᶜ i : ℝ) * killedFunctional i (U n) ^ 2)) g
          (𝓝 (∑ i ∈ s,
            ENNReal.ofReal ((killedWeight G b Wᶜ i : ℝ) * killedFunctional i t ^ 2))) := by
        refine tendsto_finsetSum s fun i _ => ENNReal.tendsto_ofReal ?_
        exact ((((killedFunctional i).continuous.tendsto t).comp htU).pow 2).const_mul _
      refine le_of_tendsto hconv ?_
      have hev : ∀ᶠ n in atTop, ∀ i ∈ s, killedWeight G b Wᶜ i ≤ w n i :=
        (s.eventually_all).2 fun i _ => hw_ev i
      refine (hev.filter_mono hg).mono fun n hn => ?_
      calc ∑ i ∈ s, ENNReal.ofReal ((killedWeight G b Wᶜ i : ℝ) * killedFunctional i (U n) ^ 2)
          ≤ ∑ i ∈ s, ENNReal.ofReal ((w n i : ℝ) * killedFunctional i (U n) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hn i hi)) (sq_nonneg _)
        _ ≤ sqSum (w n) killedFunctional (U n) := ENNReal.sum_le_tsum s
        _ ≤ sqSum (w n) killedFunctional u := hmin n
        _ ≤ killedEnergy G b Wᶜ u := by
            rw [killedEnergy_eq_sqSum]
            refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hw_le n i)) (sq_nonneg _)
    have htle : killedEnergy G b B t ≤ killedEnergy G b B u := by
      have h := hEt
      rw [hEu, hE, killedEnergy_compl_eq_add G b hW, hterm t htB] at h
      exact (ENNReal.add_le_add_iff_right hφ.ne).1 h
    have htm : IsKilledMinimizer G b B φ t :=
      ⟨htB, htle.trans_lt hu.lt_top, fun f hf => htle.trans (hu.le f hf)⟩
    rw [← htm.unique hG hB hu]
    exact htU
  exact tendsto_pi_nhds.1 hlim x

/-- Weights of the energy with empty boundary and killing `Wₙ`, on a fixed graph. -/
private lemma killedWeight_empty_le (W : Set V) (n : Set V) (hn : n ⊆ W) (i : (V × V) ⊕ V) :
    killedWeight G (n.indicator b) ∅ i ≤ killedWeight G b Wᶜ i := by
  rcases i with p | v
  · exact le_rfl
  · simp only [killedWeight_inr, compl_empty, indicator_univ, compl_compl]
    by_cases hv : v ∈ n
    · simp [hv, hn hv]
    · simp [hv]

/-- Paper Prop 2.5 for a fixed graph (the form used by Paper Prop 2.9 and Lemmas 2.10, 2.18). Let `φ`
be bounded on `B` with `∑_B b φ² < ∞`, let `Aₙ ⊆ B` be non-empty sets eventually containing each
point of `B`, and `Wₙ ⊆ W` sets eventually containing each point of `W ⊇ Bᶜ`. The minimiser `uₙ` for
boundary `Aₙ` and killing `b 𝟏_{Wₙ}` converges pointwise to the minimiser `u`. -/
theorem IsKilledMinimizer.tendsto_of_exhaustion (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {W : Set V} (hW : Bᶜ ⊆ W)
    {M : ℝ} (hφM : ∀ x ∈ B, |φ x| ≤ M)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {A Wn : ℕ → Set V} (hAB : ∀ n, A n ⊆ B) (hAne : ∀ n, (A n).Nonempty)
    (hA : ∀ x ∈ B, ∀ᶠ n in atTop, x ∈ A n) (hWW : ∀ n, Wn n ⊆ W)
    (hWn : ∀ x ∈ W, ∀ᶠ n in atTop, x ∈ Wn n) {U : ℕ → V → ℝ}
    (hU : ∀ n, IsKilledMinimizer G ((Wn n).indicator b) (A n) φ (U n)) (x : V) :
    Tendsto (fun n => U n x) atTop (𝓝 (u x)) := by
  have hφ' : ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun v => ?_).trans_lt hφ
    exact indicator_le_indicator_of_subset inter_subset_right (fun _ => bot_le) v
  have hsplit : ∀ n (f : V → ℝ), killedEnergy G ((Wn n).indicator b) ∅ f =
      killedEnergy G ((Wn n).indicator b) (A n) f + ∑' v, (univ ∩ A n).indicator
        (fun v => ENNReal.ofReal ((((Wn n).indicator b v : ℝ≥0) : ℝ) * f v ^ 2)) v := by
    intro n f
    have := killedEnergy_compl_eq_add (B := A n) G ((Wn n).indicator b) (subset_univ _) f
    rwa [compl_univ] at this
  refine hu.tendsto_of_approximate_minimizers hG hB hW hφ' (M := M)
    (fun n y => (hU n).abs_le hG (hAne n) (fun z hz => hφM z (hAB n hz)) y)
    (fun y hy => (hA y hy).mono fun n hn => (hU n).eqOn hn)
    (fun n => killedWeight G ((Wn n).indicator b) ∅)
    (fun n i => killedWeight_empty_le W (Wn n) (hWW n) i)
    (fun i => ?_) (fun n => ?_) x
  · rcases i with p | v
    · exact Eventually.of_forall fun n => le_rfl
    · by_cases hv : v ∈ W
      · refine (hWn v hv).mono fun n hn => ?_
        simp [killedWeight_inr, hv, hn]
      · refine Eventually.of_forall fun n => ?_
        simp [killedWeight_inr, hv]
  · rw [← killedEnergy_eq_sqSum, ← killedEnergy_eq_sqSum, hsplit n, hsplit n]
    have hsame : ∑' v, (univ ∩ A n).indicator
        (fun v => ENNReal.ofReal ((((Wn n).indicator b v : ℝ≥0) : ℝ) * U n v ^ 2)) v =
        ∑' v, (univ ∩ A n).indicator
          (fun v => ENNReal.ofReal ((((Wn n).indicator b v : ℝ≥0) : ℝ) * u v ^ 2)) v := by
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ A n
      · simp [hv, (hU n).eqOn hv, hu.eqOn (hAB n hv)]
      · simp [hv]
    rw [hsame]
    gcongr
    exact (hU n).le u fun y hy => hu.eqOn (hAB n hy)

/-- The admissibility half of Paper Prop 2.5 for a fixed graph: with the data of
`IsKilledMinimizer.tendsto_of_exhaustion`, the minimisers `uₙ` exist and are unique. -/
theorem IsKilledMinimizer.existsUnique_of_exhaustion (hG : G.toSimpleGraph.Connected)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {W : Set V} (hW : Bᶜ ⊆ W)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {A Wn : Set V} (hAB : A ⊆ B) (hAne : A.Nonempty) (hWW : Wn ⊆ W) :
    ∃! w, IsKilledMinimizer G (Wn.indicator b) A φ w := by
  refine existsUnique_isKilledMinimizer hG hAne ⟨u, fun y hy => hu.eqOn (hAB hy), ?_⟩
  have hsum : killedEnergy G b Wᶜ u < ⊤ := by
    rw [killedEnergy_compl_eq_add G b hW]
    refine ENNReal.add_lt_top.2 ⟨hu.lt_top, ?_⟩
    refine (ENNReal.tsum_le_tsum fun v => ?_).trans_lt hφ
    by_cases hv : v ∈ W ∩ B
    · simp [hv, hv.2, hu.eqOn hv.2]
    · simp [hv]
  refine lt_of_le_of_lt ?_ hsum
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun v => ?_)
  by_cases hv : v ∈ Wn
  · by_cases hvA : v ∈ A <;> simp [hv, hWW hv, hvA]
  · by_cases hvA : v ∈ A <;> simp [hv, hvA]

/-! ### Subgraphs -/

section Subgraphs

open Classical in
/-- Extension by `0` of a function on a set of vertices. -/
noncomputable def zeroExtend {S : Set V} (f : S → ℝ) : V → ℝ :=
  fun x => if h : x ∈ S then f ⟨x, h⟩ else 0

lemma zeroExtend_coe {S : Set V} (f : S → ℝ) (x : S) : zeroExtend f x = f x := by
  simp [zeroExtend, x.2]

lemma zeroExtend_comp_coe {S : Set V} (f : S → ℝ) :
    (fun x : S => zeroExtend f x) = f := funext (zeroExtend_coe f)

variable (Vn : Set V) (H : ConductanceGraph Vn) (Wn : Set V)

open Classical in
/-- The weights of a subgraph `(Vn, H)` with killing `b 𝟏_{Wn}`, on the index set of `G`. -/
private noncomputable def subgraphWeight (b : V → ℝ≥0) : (V × V) ⊕ V → ℝ≥0
  | .inl p => if h : p.1 ∈ Vn ∧ p.2 ∈ Vn then Real.toNNReal (H.c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ / 2) else 0
  | .inr v => Wn.indicator b v

variable {Vn H Wn}

private lemma coe_subgraphWeight_inl {b : V → ℝ≥0} {p : V × V} (h : p.1 ∈ Vn ∧ p.2 ∈ Vn) :
    (subgraphWeight Vn H Wn b (.inl p) : ℝ) = H.c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ / 2 := by
  simp only [subgraphWeight]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Real.coe_toNNReal _ (div_nonneg (H.c_nonneg _ _) (by norm_num))

private lemma subgraphWeight_inl_of_not {b : V → ℝ≥0} {p : V × V} (h : ¬(p.1 ∈ Vn ∧ p.2 ∈ Vn)) :
    subgraphWeight Vn H Wn b (.inl p) = 0 := by
  simp only [subgraphWeight]
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- The energy (2.9) of a subgraph, `killedEnergy H (b 𝟏_{Wn}) ∅`, written on the index set of `G`. -/
private lemma killedEnergy_subgraph_eq (hWV : Wn ⊆ Vn) (b : V → ℝ≥0) (f : V → ℝ) :
    killedEnergy H (fun v : Vn => Wn.indicator b v) ∅ (fun v : Vn => f v) =
      sqSum (subgraphWeight Vn H Wn b) killedFunctional f := by
  classical
  rw [killedEnergy_eq_sqSum, sqSum, sqSum]
  let e : (Vn × Vn) ⊕ Vn → (V × V) ⊕ V := Sum.map (fun p => ((p.1 : V), (p.2 : V))) (↑)
  have he : Function.Injective e := by
    refine Function.Injective.sumMap ?_ Subtype.val_injective
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hsupp : Function.support (fun i => ENNReal.ofReal
      ((subgraphWeight Vn H Wn b i : ℝ) * killedFunctional i f ^ 2)) ⊆ Set.range e := by
    intro i hi
    rcases i with p | v
    · by_cases h : p.1 ∈ Vn ∧ p.2 ∈ Vn
      · exact ⟨.inl (⟨p.1, h.1⟩, ⟨p.2, h.2⟩), rfl⟩
      · exfalso
        apply hi
        simp [subgraphWeight_inl_of_not h]
    · by_cases h : v ∈ Vn
      · exact ⟨.inr ⟨v, h⟩, rfl⟩
      · exfalso
        apply hi
        have hv : v ∉ Wn := fun hv => h (hWV hv)
        simp [subgraphWeight, hv]
  rw [← he.tsum_eq hsupp]
  refine tsum_congr fun j => ?_
  congr 1
  rcases j with ⟨x, y⟩ | v
  · have hxy : (x : V) ∈ Vn ∧ (y : V) ∈ Vn := ⟨x.2, y.2⟩
    simp only [e, Sum.map_inl, killedFunctional_inl, coe_killedWeight_inl]
    rw [coe_subgraphWeight_inl (p := ((x : V), (y : V))) hxy]
  · simp [e, killedWeight_inr, subgraphWeight]

private lemma subgraphWeight_le (hsub : ∀ x y : Vn, H.c x y = 0 ∨ H.c x y = G.c x y)
    {W : Set V} (hWW : Wn ⊆ W) (i : (V × V) ⊕ V) :
    subgraphWeight Vn H Wn b i ≤ killedWeight G b Wᶜ i := by
  classical
  rcases i with p | v
  · by_cases h : p.1 ∈ Vn ∧ p.2 ∈ Vn
    · rw [← NNReal.coe_le_coe, coe_killedWeight_inl, coe_subgraphWeight_inl h]
      rcases hsub ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ with h0 | h0 <;> rw [h0]
      · simpa using div_nonneg (G.c_nonneg p.1 p.2) (by norm_num : (0 : ℝ) ≤ 2)
    · simp [subgraphWeight_inl_of_not h]
  · simp only [subgraphWeight, killedWeight_inr, compl_compl]
    by_cases hv : v ∈ Wn
    · simp [hv, hWW hv]
    · simp [hv]

/-- Paper Prop 2.5, existence and uniqueness of the subgraph minimisers. Here `H` on the subtype `Vn`
is a connected subgraph of `G` with the same conductances, `A ⊆ B ∩ Vn` is non-empty and `Wn ⊆ W ∩ Vn`.
By `killedEnergy_compl_eq_add`, `killedEnergy H (b 𝟏_{Wn}) ∅` is the functional `Fₙ` of (2.9), and it
differs from the energy with boundary `A` by a finite constant on the admissible class. -/
theorem IsKilledMinimizer.existsUnique_subgraph {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u)
    {W : Set V} (hW : Bᶜ ⊆ W)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    (hH : H.toSimpleGraph.Connected) (hsub : ∀ x y : Vn, H.c x y = 0 ∨ H.c x y = G.c x y)
    {A : Set V} (hAV : A ⊆ Vn) (hAB : A ⊆ B) (hAne : A.Nonempty) (hWV : Wn ⊆ Vn) (hWW : Wn ⊆ W) :
    ∃! w : Vn → ℝ, IsKilledMinimizer H (fun v : Vn => Wn.indicator b v) (Subtype.val ⁻¹' A)
      (fun v : Vn => φ v) w := by
  obtain ⟨a, ha⟩ := hAne
  refine existsUnique_isKilledMinimizer hH ⟨⟨a, hAV ha⟩, ha⟩
    ⟨fun v : Vn => u v, fun y hy => hu.eqOn (hAB hy), ?_⟩
  have htop : killedEnergy G b Wᶜ u < ⊤ := by
    rw [killedEnergy_compl_eq_add G b hW]
    refine ENNReal.add_lt_top.2 ⟨hu.lt_top, (ENNReal.tsum_le_tsum fun v => ?_).trans_lt hφ⟩
    by_cases hv : v ∈ W ∩ B
    · simp [hv, hv.2, hu.eqOn hv.2]
    · simp [hv]
  have hle : killedEnergy H (fun v : Vn => Wn.indicator b v) ∅ (fun v : Vn => u v) < ⊤ := by
    rw [killedEnergy_subgraph_eq hWV]
    refine lt_of_le_of_lt ?_ (by rwa [killedEnergy_eq_sqSum] at htop)
    refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (subgraphWeight_le hsub hWW i))
      (sq_nonneg _)
  have hsplit := killedEnergy_compl_eq_add (B := Subtype.val ⁻¹' A) H
    (fun v : Vn => Wn.indicator b v) (subset_univ _) (fun v : Vn => u v)
  rw [compl_univ] at hsplit
  rw [hsplit] at hle
  exact (ENNReal.add_lt_top.1 hle).1

/-- Paper Prop 2.5, in full: the minimisers on connected subgraphs `(Vₙ, Hₙ)`, for boundary sets
`Aₙ ⊆ B ∩ Vₙ` and killing `b 𝟏_{Wₙ}`, `Wₙ ⊆ W ∩ Vₙ`, extended by `0`, converge pointwise to the
minimiser `u`. Every edge of `G` must lie in `Hₙ` for large `n`, each point of `B` in `Aₙ`, and each
point of `W ⊇ Bᶜ` in `Wₙ`. -/
theorem IsKilledMinimizer.tendsto_of_subgraphs (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {W : Set V} (hW : Bᶜ ⊆ W)
    {M : ℝ} (hφM : ∀ x ∈ B, |φ x| ≤ M)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {Vs : ℕ → Set V} (Hs : ∀ n, ConductanceGraph (Vs n)) (hHs : ∀ n, (Hs n).toSimpleGraph.Connected)
    (hsub : ∀ n, ∀ x y : Vs n, (Hs n).c x y = 0 ∨ (Hs n).c x y = G.c x y)
    (hedge : ∀ x y, G.Adj x y → ∀ᶠ n in atTop, ∃ (hx : x ∈ Vs n) (hy : y ∈ Vs n),
      (Hs n).c ⟨x, hx⟩ ⟨y, hy⟩ = G.c x y)
    {A Ws : ℕ → Set V} (hAV : ∀ n, A n ⊆ Vs n) (hAB : ∀ n, A n ⊆ B) (hAne : ∀ n, (A n).Nonempty)
    (hA : ∀ x ∈ B, ∀ᶠ n in atTop, x ∈ A n) (hWV : ∀ n, Ws n ⊆ Vs n) (hWW : ∀ n, Ws n ⊆ W)
    (hWs : ∀ x ∈ W, ∀ᶠ n in atTop, x ∈ Ws n) {U : ∀ n, Vs n → ℝ}
    (hU : ∀ n, IsKilledMinimizer (Hs n) (fun v : Vs n => (Ws n).indicator b v)
      (Subtype.val ⁻¹' A n) (fun v : Vs n => φ v) (U n)) (x : V) :
    Tendsto (fun n => zeroExtend (U n) x) atTop (𝓝 (u x)) := by
  classical
  have hφ' : ∑' v, (W ∩ B).indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun v => ?_).trans_lt hφ
    exact indicator_le_indicator_of_subset inter_subset_right (fun _ => bot_le) v
  obtain ⟨x₀, hx₀⟩ := id hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφM x₀ hx₀)
  have hbd : ∀ n y, |zeroExtend (U n) y| ≤ M := by
    intro n y
    by_cases hy : y ∈ Vs n
    · obtain ⟨a, ha⟩ := hAne n
      rw [zeroExtend_coe (U n) ⟨y, hy⟩]
      exact (hU n).abs_le (hHs n) ⟨⟨a, hAV n ha⟩, ha⟩ (fun z hz => hφM z (hAB n hz)) _
    · simpa [zeroExtend, hy] using hM0
  refine hu.tendsto_of_approximate_minimizers hG hB hW hφ' hbd ?_
    (fun n => subgraphWeight (Vs n) (Hs n) (Ws n) b)
    (fun n i => subgraphWeight_le (hsub n) (hWW n) i) (fun i => ?_) (fun n => ?_) x
  · intro y hy
    refine (hA y hy).mono fun n hn => ?_
    rw [zeroExtend_coe (U n) ⟨y, hAV n hn⟩]
    exact (hU n).eqOn hn
  · rcases i with p | v
    · by_cases hp : 0 < G.c p.1 p.2
      · refine (hedge p.1 p.2 hp).mono ?_
        rintro n ⟨hx, hy, hc⟩
        rw [← NNReal.coe_le_coe, coe_killedWeight_inl, coe_subgraphWeight_inl ⟨hx, hy⟩, hc]
      · have h0 : G.c p.1 p.2 = 0 := le_antisymm (not_lt.1 hp) (G.c_nonneg _ _)
        refine Eventually.of_forall fun n => ?_
        rw [← NNReal.coe_le_coe, coe_killedWeight_inl, h0]
        simp
    · by_cases hv : v ∈ W
      · refine (hWs v hv).mono fun n hn => ?_
        simp [subgraphWeight, killedWeight_inr, hv, hn]
      · refine Eventually.of_forall fun n => ?_
        simp [killedWeight_inr, hv]
  · rw [← killedEnergy_subgraph_eq (H := Hs n) (hWV n), ← killedEnergy_subgraph_eq (H := Hs n) (hWV n),
      zeroExtend_comp_coe]
    have hsplit := fun f => killedEnergy_compl_eq_add (B := Subtype.val ⁻¹' A n) (Hs n)
      (fun v : Vs n => (Ws n).indicator b v) (subset_univ _) f
    rw [compl_univ] at hsplit
    rw [hsplit, hsplit]
    have hsame : ∑' v, (univ ∩ Subtype.val ⁻¹' A n).indicator
        (fun v : Vs n => ENNReal.ofReal
          ((((Ws n).indicator b v : ℝ≥0) : ℝ) * U n v ^ 2)) v =
        ∑' v, (univ ∩ Subtype.val ⁻¹' A n).indicator
          (fun v : Vs n => ENNReal.ofReal
            ((((Ws n).indicator b v : ℝ≥0) : ℝ) * u v ^ 2)) v := by
      refine tsum_congr fun v => ?_
      by_cases hv : (v : V) ∈ A n
      · have h1 : U n v = φ v := (hU n).eqOn hv
        have h2 : u v = φ v := hu.eqOn (hAB n hv)
        simp [hv, h1, h2]
      · simp [hv]
    rw [hsame]
    gcongr
    exact (hU n).le _ fun y hy => hu.eqOn (hAB n hy)

end Subgraphs

end ParameterizedWalk
