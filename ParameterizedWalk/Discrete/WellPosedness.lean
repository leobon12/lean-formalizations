import ParameterizedWalk.Discrete.FinitePoisson

/-!
# Well-posedness and bridges to the walk layer (Paper Lemma 1.5.A)

* `killedEnergy_lt_top_of_lipschitz`: the energy estimate of the proof of Paper Lemma 1.5.A, abstractly:
  the geometric input `∑_e a(e) ‖e‖² < ∞` and `∑ b < ∞` is a hypothesis;
* `killed_wellPosed`: Paper Lemma 1.5.A, abstract form;
* `IsKilledMinimizer.add`, `sub`, `smul`: linearity in the boundary data;
* `exists_isKilledMinimizer_of_finite_boundary`, `killedEnergy_const_lt_top`: the two cases in which the
  admissible class is non-empty in Paper Lemmas 2.10 and 2.18;
* `isKilledMinimizer_energyMin`, `IsKilledMinimizer.eq_energyMin`: the bridge to the `ReflectedWalk`
  harmonic extension `ConductanceGraph.energyMin`, used in the proof of Paper Lemma 2.10.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ : V → ℝ}

/-- The energy estimate in the proof of Paper Lemma 1.5.A. If `φ` is `M`-Lipschitz along the edges for
a position map `pos`, `∑_{(x,y)} c(x,y) ‖pos y - pos x‖² < ∞` (over ordered pairs; for a tiling this
is `d ∑_e vol(Q_e)`), and `φ` is bounded with `∑_{v ∉ B} b(v) < ∞`, then `φ` has finite energy. -/
theorem killedEnergy_lt_top_of_lipschitz {E : Type*} [SeminormedAddCommGroup E] (pos : V → E)
    {M : ℝ} (hlip : ∀ x y, G.Adj x y → |φ y - φ x| ≤ M * ‖pos y - pos x‖)
    (hgeom : Summable fun p : V × V => G.c p.1 p.2 * ‖pos p.2 - pos p.1‖ ^ 2)
    (hval : ∀ v, v ∉ B → |φ v| ≤ M)
    (hb : Summable (Bᶜ.indicator fun v => (b v : ℝ))) : killedEnergy G b B φ < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (G.gradSq_nonneg φ) (fun p => ?_) (hgeom.mul_left (M ^ 2))
    simp only [ConductanceGraph.gradSq]
    by_cases hc : G.Adj p.1 p.2
    · have hle := hlip _ _ hc
      have hsq : (φ p.2 - φ p.1) ^ 2 ≤ (M * ‖pos p.2 - pos p.1‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [mul_pow] at hsq
      calc G.c p.1 p.2 * (φ p.2 - φ p.1) ^ 2
          ≤ G.c p.1 p.2 * (M ^ 2 * ‖pos p.2 - pos p.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (G.c_nonneg _ _)
        _ = _ := by ring
    · have h0 : G.c p.1 p.2 = 0 := le_antisymm (not_lt.1 hc) (G.c_nonneg _ _)
      simp [h0]
  · refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) (hb.mul_right (M ^ 2))
    · exact indicator_nonneg (fun v _ => mul_nonneg (b v).coe_nonneg (sq_nonneg _)) v
    · by_cases hv : v ∈ B
      · simp [hv]
      · simp only [mem_compl_iff, hv, not_false_eq_true, indicator_of_mem]
        refine mul_le_mul_of_nonneg_left ?_ (b v).coe_nonneg
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hval v hv) 2

/-- Paper Lemma 1.5.A, abstract form: if the data `φ` has finite energy (for a tiling: by
`killedEnergy_lt_top_of_lipschitz`), the minimiser of Paper (1.21) exists and is unique; on a finite
graph, (1.19) has a unique solution for every right side, and with right side `0` it is the
minimiser. Connectedness and `B ≠ ∅` are Remark 1.4.A for tilings. -/
theorem killed_wellPosed (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    (hφ : killedEnergy G b B φ < ⊤) :
    (∃! u, IsKilledMinimizer G b B φ u) ∧
      (Finite V → ∀ f : V → ℝ, ∃! u, SolvesKilledPoisson G b B f φ u) :=
  ⟨existsUnique_isKilledMinimizer hG hB ⟨φ, fun _ _ => rfl, hφ⟩,
    fun _ f => existsUnique_solvesKilledPoisson hG hB f φ⟩

/-! ### Linearity in the boundary data -/

lemma killedEnergy_add_lt_top {f g : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hg : killedEnergy G b B g < ⊤) : killedEnergy G b B (f + g) < ⊤ := by
  rw [killedEnergy_eq_sqSum] at *
  exact sqSum_add_lt_top _ _ hf hg

lemma killedEnergy_sub_lt_top {f g : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hg : killedEnergy G b B g < ⊤) : killedEnergy G b B (f - g) < ⊤ := by
  rw [killedEnergy_eq_sqSum] at *
  exact sqSum_sub_lt_top _ _ hf hg

lemma killedEnergy_smul_lt_top (t : ℝ) {f : V → ℝ} (hf : killedEnergy G b B f < ⊤) :
    killedEnergy G b B (t • f) < ⊤ := by
  rw [killedEnergy_eq_sqSum] at *
  exact sqSum_smul_lt_top _ _ t hf

lemma killedForm_add_left {f g h : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hg : killedEnergy G b B g < ⊤) (hh : killedEnergy G b B h < ⊤) :
    killedForm G b B (f + g) h = killedForm G b B f h + killedForm G b B g h := by
  rw [← sqForm_eq_killedForm (killedEnergy_add_lt_top hf hg) hh, ← sqForm_eq_killedForm hf hh,
    ← sqForm_eq_killedForm hg hh]
  rw [killedEnergy_eq_sqSum] at hf hg hh
  exact sqForm_add_left _ _ hf hg hh

lemma killedForm_smul_left (t : ℝ) {f h : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hh : killedEnergy G b B h < ⊤) :
    killedForm G b B (t • f) h = t * killedForm G b B f h := by
  rw [← sqForm_eq_killedForm (killedEnergy_smul_lt_top t hf) hh, ← sqForm_eq_killedForm hf hh,
    sqForm_smul_left]

lemma killedForm_comm (f g : V → ℝ) : killedForm G b B f g = killedForm G b B g f := by
  rw [killedForm, killedForm, G.dirichletForm_comm]
  simp only [mul_comm (f _)]

/-- Linearity in the boundary data (cf. [GS25, Proposition 1.3]): the sum of minimisers is the
minimiser for the sum of the data. -/
theorem IsKilledMinimizer.add {φ₁ φ₂ u₁ u₂ : V → ℝ} (h₁ : IsKilledMinimizer G b B φ₁ u₁)
    (h₂ : IsKilledMinimizer G b B φ₂ u₂) : IsKilledMinimizer G b B (φ₁ + φ₂) (u₁ + u₂) := by
  refine isKilledMinimizer_of_killedForm_eq_zero (fun x hx => by simp [h₁.eqOn hx, h₂.eqOn hx])
    (killedEnergy_add_lt_top h₁.lt_top h₂.lt_top) fun g hg hg0 => ?_
  rw [killedForm_add_left h₁.lt_top h₂.lt_top hg, h₁.killedForm_eq_zero hg hg0,
    h₂.killedForm_eq_zero hg hg0, add_zero]

/-- The minimiser is homogeneous in the data. -/
theorem IsKilledMinimizer.smul {u : V → ℝ} (h : IsKilledMinimizer G b B φ u) (t : ℝ) :
    IsKilledMinimizer G b B (t • φ) (t • u) := by
  refine isKilledMinimizer_of_killedForm_eq_zero (fun x hx => by simp [h.eqOn hx])
    (killedEnergy_smul_lt_top t h.lt_top) fun g hg hg0 => ?_
  rw [killedForm_smul_left t h.lt_top hg, h.killedForm_eq_zero hg hg0, mul_zero]

/-- The difference of minimisers is the minimiser for the difference of the data. -/
theorem IsKilledMinimizer.sub {φ₁ φ₂ u₁ u₂ : V → ℝ} (h₁ : IsKilledMinimizer G b B φ₁ u₁)
    (h₂ : IsKilledMinimizer G b B φ₂ u₂) : IsKilledMinimizer G b B (φ₁ - φ₂) (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-! ### The admissible class in Paper Lemmas 2.10, 2.18 -/

lemma killingEnergy_congr_of_eq_zero_off {f : V → ℝ} (hf : ∀ v, v ∉ B → f v = 0) :
    killingEnergy b B f = 0 := by
  simp only [killingEnergy, ENNReal.tsum_eq_zero]
  intro v
  by_cases hv : v ∈ B
  · simp [hv]
  · simp [hv, hf v hv]

/-- Paper Lemma 2.10 (first line): for a finite boundary the admissible class contains a function of
finite energy, so the minimiser exists. -/
theorem exists_isKilledMinimizer_of_finite_boundary (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) (hfin : B.Finite) (b : V → ℝ≥0) (φ : V → ℝ) :
    ∃ u, IsKilledMinimizer G b B φ u := by
  classical
  refine exists_isKilledMinimizer hG hB ⟨∑ x ∈ hfin.toFinset, φ x • vertexBump x, fun y hy => ?_, ?_⟩
  · rw [Finset.sum_apply, Finset.sum_eq_single y]
    · simp [vertexBump_same]
    · intro x _ hx
      simp [vertexBump_of_ne hx.symm]
    · intro h
      exact (h (by simpa using hy)).elim
  · have hE : ∀ s : Finset V, killedEnergy G b ∅ (∑ x ∈ s, φ x • vertexBump x) < ⊤ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : killedEnergy G b ∅ (0 : V → ℝ) = 0 := by
          rw [killedEnergy_eq_sqSum, sqSum_zero]
        simp [this]
      | insert a t _ ih =>
        rw [Finset.sum_insert ‹_›]
        exact killedEnergy_add_lt_top (killedEnergy_smul_lt_top _ (killedEnergy_vertexBump_lt_top a))
          ih
    refine lt_of_le_of_lt ?_ (hE hfin.toFinset)
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun v => ?_)
    by_cases hv : v ∈ B <;> simp [hv]

/-- Paper Lemma 2.18 (first line): a constant has finite energy when the killing is summable. -/
theorem killedEnergy_const_lt_top (hb : Summable (Bᶜ.indicator fun v => (b v : ℝ))) (a : ℝ) :
    killedEnergy G b B (fun _ => a) < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨G.hasFiniteEnergy_const a, ?_⟩
  refine (hb.mul_right (a ^ 2)).congr fun v => ?_
  by_cases hv : v ∈ B <;> simp [hv]

/-! ### The bridge to `ReflectedWalk.ConductanceGraph.energyMin` -/

lemma killedEnergy_zero_eq (B : Set V) (f : V → ℝ) :
    killedEnergy G (fun _ => 0) B f = dirichletEnergy G f := by
  have h : killingEnergy (fun _ => (0 : ℝ≥0)) B f = 0 := by
    simp only [killingEnergy, ENNReal.tsum_eq_zero]
    intro v
    by_cases hv : v ∈ B <;> simp [hv]
  rw [killedEnergy, h, add_zero]

/-- The `ReflectedWalk` harmonic extension (no killing, finite boundary) is the minimiser of the
energy with `b = 0`. -/
theorem isKilledMinimizer_energyMin (hG : G.toSimpleGraph.Connected) {A : Finset V}
    (hA : A.Nonempty) (φ : V → ℝ) :
    IsKilledMinimizer G (fun _ => 0) (A : Set V) φ (G.energyMin hG A φ) := by
  have hfin := G.energyMin_hasFiniteEnergy hG hA φ
  refine ⟨fun x hx => G.energyMin_eqOn hG hA φ hx, ?_, fun f hf => ?_⟩
  · rw [killedEnergy_zero_eq]
    exact dirichletEnergy_lt_top_iff.2 hfin
  · rw [killedEnergy_zero_eq, killedEnergy_zero_eq]
    by_cases htop : dirichletEnergy G f < ⊤
    · have hff := dirichletEnergy_lt_top_iff.1 htop
      rw [dirichletEnergy_eq_ofReal hfin, dirichletEnergy_eq_ofReal hff]
      exact ENNReal.ofReal_le_ofReal (G.energyMin_le_energy hG hA φ hff fun x hx => hf hx)
    · rw [not_lt, top_le_iff] at htop
      rw [htop]
      exact le_top

/-- The step in the proof of Paper Lemma 2.10: if `b` vanishes off a finite set `S ⊇ B`, the minimiser
`u` has minimal Dirichlet energy given its values on `S`, so it is the harmonic extension of `u|_S`
(off `S`, it is the `ReflectedWalk` `energyMin`). -/
theorem IsKilledMinimizer.eq_energyMin (hG : G.toSimpleGraph.Connected) {u : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) {S : Finset V} (hS : S.Nonempty) (hBS : B ⊆ S)
    (hb : ∀ v, v ∉ S → b v = 0) : u = G.energyMin hG S u := by
  have huE := hasFiniteEnergy_of_killedEnergy_lt_top hu.lt_top
  have hmin : IsKilledMinimizer G (fun _ => 0) (S : Set V) u u := by
    refine ⟨fun _ _ => rfl, ?_, fun f hf => ?_⟩
    · rw [killedEnergy_zero_eq]
      exact dirichletEnergy_lt_top_iff.2 huE
    · rw [killedEnergy_zero_eq, killedEnergy_zero_eq]
      have hle := hu.le f fun x hx => (hf (hBS hx)).trans (hu.eqOn hx)
      have hsame : killingEnergy b B f = killingEnergy b B u := by
        classical
        refine tsum_congr fun v => ?_
        by_cases hv : v ∈ S
        · have : f v = u v := hf hv
          rw [indicator_apply, indicator_apply, this]
        · have hbv : ((b v : ℝ≥0) : ℝ) = 0 := by simp [hb v hv]
          rw [indicator_apply, indicator_apply, hbv]
          simp
      simp only [killedEnergy] at hle
      rw [hsame] at hle
      exact (ENNReal.add_le_add_iff_right (ENNReal.add_lt_top.1 hu.lt_top).2.ne).1 hle
  exact hmin.unique hG (by simpa using hS) (isKilledMinimizer_energyMin hG hS u)

end ParameterizedWalk
