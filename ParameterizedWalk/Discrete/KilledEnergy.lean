import ReflectedWalk.DirichletSpace
import ReflectedWalk.LaplacianSummable
import ReflectedWalk.Proposition13
import ParameterizedWalk.Discrete.WeightedSquares

/-!
# The energy with killing and a possibly infinite boundary (Paper §2.1)

For a conductance graph `G` (`ReflectedWalk.ConductanceGraph`), a killing function `b : V → ℝ≥0` and
a boundary set `B ⊆ V`, Paper (2.1) is
`E(u) = ∑_{e} a(e) |∇u(e)|² + ∑_{v ∉ B} b(v) u(v)²`, here `killedEnergy G b B u : ℝ≥0∞`.
As in `ReflectedWalk`, the edge sum is half the sum over ordered pairs.

Main results:
* `existsUnique_isKilledMinimizer`: Paper Prop 2.1 (`B` non-empty, possibly infinite; no boundedness);
* `IsKilledMinimizer.killedEnergy_lt`: the strict form of Paper Prop 2.1;
* `IsKilledMinimizer.killedForm_eq_zero`, `isKilledMinimizer_iff`: the weak Euler–Lagrange equation
  and its converse;
* `IsKilledMinimizer.neg_laplacian_add_eq_zero`: Paper Prop 2.3, (2.7).
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V)

/-- The Dirichlet energy `∑_e a(e) |∇f(e)|²`, valued in `ℝ≥0∞`: half the sum over ordered pairs. -/
noncomputable def dirichletEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (∑' p : V × V, ENNReal.ofReal (G.gradSq f p)) / 2

/-- The killing part `∑_{v ∉ B} b(v) f(v)²` of Paper (2.1), valued in `ℝ≥0∞`. -/
noncomputable def killingEnergy (f : V → ℝ) : ℝ≥0∞ :=
  ∑' v, Bᶜ.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v

/-- The energy with killing, Paper (2.1). -/
noncomputable def killedEnergy (f : V → ℝ) : ℝ≥0∞ :=
  dirichletEnergy G f + killingEnergy b B f

/-- The bilinear form of Paper (2.2). It is meaningful for functions of finite energy; the first
summand is `ReflectedWalk.ConductanceGraph.dirichletForm`. -/
noncomputable def killedForm (f g : V → ℝ) : ℝ :=
  G.dirichletForm f g + ∑' v, Bᶜ.indicator (fun v => (b v : ℝ) * (f v * g v)) v

/-- The weights presenting `killedEnergy` as a weighted sum of squares. -/
noncomputable def killedWeight : (V × V) ⊕ V → ℝ≥0
  | .inl p => ⟨G.c p.1 p.2 / 2, div_nonneg (G.c_nonneg _ _) (by norm_num)⟩
  | .inr v => Bᶜ.indicator b v

/-- The functionals presenting `killedEnergy` as a weighted sum of squares. -/
noncomputable def killedFunctional : (V × V) ⊕ V → (V → ℝ) →L[ℝ] ℝ
  | .inl p => (ContinuousLinearMap.proj p.2 : (V → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj p.1
  | .inr v => ContinuousLinearMap.proj v

@[simp] lemma killedFunctional_inl (p : V × V) (f : V → ℝ) :
    killedFunctional (.inl p) f = f p.2 - f p.1 := rfl

@[simp] lemma killedFunctional_inr (v : V) (f : V → ℝ) :
    killedFunctional (.inr v) f = f v := rfl

@[simp] lemma coe_killedWeight_inl (p : V × V) :
    (killedWeight G b B (.inl p) : ℝ) = G.c p.1 p.2 / 2 := rfl

lemma killedWeight_inr (v : V) : killedWeight G b B (.inr v) = Bᶜ.indicator b v := rfl

/-- `killedEnergy` is the weighted sum of squares of `killedWeight`, `killedFunctional`. -/
lemma killedEnergy_eq_sqSum (f : V → ℝ) :
    killedEnergy G b B f = sqSum (killedWeight G b B) killedFunctional f := by
  rw [killedEnergy, sqSum, ENNReal.summable.tsum_sum ENNReal.summable, dirichletEnergy,
    killingEnergy, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  congr 1
  · refine tsum_congr fun p => ?_
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h2, ← ENNReal.ofReal_mul (G.gradSq_nonneg f p)]
    congr 1
    simp only [ConductanceGraph.gradSq, coe_killedWeight_inl, killedFunctional_inl]
    ring
  · refine tsum_congr fun v => ?_
    by_cases hv : v ∈ B <;> simp [killedWeight_inr, hv]

variable {G b B}

lemma dirichletEnergy_lt_top_iff {f : V → ℝ} : dirichletEnergy G f < ⊤ ↔ G.HasFiniteEnergy f := by
  have hdiv : ∀ x : ℝ≥0∞, x / 2 < ⊤ ↔ x < ⊤ := by
    intro x
    by_cases hx : x = ⊤
    · simp [hx, ENNReal.top_div]
    · simp [hx, lt_top_iff_ne_top, ENNReal.div_eq_top]
  rw [dirichletEnergy, hdiv]
  constructor
  · intro h
    have := ENNReal.summable_toReal h.ne
    refine this.congr fun p => ?_
    exact ENNReal.toReal_ofReal (G.gradSq_nonneg f p)
  · exact fun h => h.tsum_ofReal_lt_top

lemma dirichletEnergy_eq_ofReal {f : V → ℝ} (hf : G.HasFiniteEnergy f) :
    dirichletEnergy G f = ENNReal.ofReal (G.Energy f) := by
  rw [dirichletEnergy, ConductanceGraph.Energy,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_tsum_of_nonneg (G.gradSq_nonneg f) hf]
  simp

lemma killingEnergy_lt_top_iff {f : V → ℝ} : killingEnergy b B f < ⊤ ↔
    Summable (Bᶜ.indicator fun v => (b v : ℝ) * f v ^ 2) := by
  have hterm : ∀ v, Bᶜ.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v =
      ENNReal.ofReal (Bᶜ.indicator (fun v => (b v : ℝ) * f v ^ 2) v) := by
    intro v
    by_cases hv : v ∈ Bᶜ <;> simp [hv]
  have hnn : ∀ v, 0 ≤ Bᶜ.indicator (fun v => (b v : ℝ) * f v ^ 2) v := fun v =>
    indicator_nonneg (fun v _ => mul_nonneg (b v).coe_nonneg (sq_nonneg _)) v
  rw [killingEnergy]
  simp_rw [hterm]
  constructor
  · intro h
    refine (ENNReal.summable_toReal h.ne).congr fun v => ?_
    exact ENNReal.toReal_ofReal (hnn v)
  · exact fun h => h.tsum_ofReal_lt_top

lemma killedEnergy_lt_top_iff {f : V → ℝ} : killedEnergy G b B f < ⊤ ↔
    G.HasFiniteEnergy f ∧ Summable (Bᶜ.indicator fun v => (b v : ℝ) * f v ^ 2) := by
  rw [killedEnergy, ENNReal.add_lt_top, dirichletEnergy_lt_top_iff, killingEnergy_lt_top_iff]

lemma hasFiniteEnergy_of_killedEnergy_lt_top {f : V → ℝ} (hf : killedEnergy G b B f < ⊤) :
    G.HasFiniteEnergy f :=
  (killedEnergy_lt_top_iff.1 hf).1

lemma dirichletEnergy_le_killedEnergy (f : V → ℝ) : dirichletEnergy G f ≤ killedEnergy G b B f :=
  le_self_add

lemma killingEnergy_le_killedEnergy (f : V → ℝ) : killingEnergy b B f ≤ killedEnergy G b B f :=
  le_add_self

/-- The polarised killing terms are summable for functions of finite killing energy. -/
lemma summable_killing_mul {f g : V → ℝ} (hf : killingEnergy b B f < ⊤)
    (hg : killingEnergy b B g < ⊤) :
    Summable (Bᶜ.indicator fun v => (b v : ℝ) * (f v * g v)) := by
  have h := (killingEnergy_lt_top_iff.1 hf).add (killingEnergy_lt_top_iff.1 hg)
  refine Summable.of_norm_bounded h fun v => ?_
  by_cases hv : v ∈ Bᶜ
  · have hbv : (0 : ℝ) ≤ b v := (b v).coe_nonneg
    simp only [indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hbv, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hbv
    nlinarith [sq_nonneg (|f v| - |g v|), sq_abs (f v), sq_abs (g v)]
  · simp only [indicator_of_notMem hv, norm_zero, add_zero]
    exact le_rfl

/-- On functions of finite energy, `killedForm` is the polarisation of `killedEnergy`. -/
lemma sqForm_eq_killedForm {f g : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hg : killedEnergy G b B g < ⊤) :
    sqForm (killedWeight G b B) killedFunctional f g = killedForm G b B f g := by
  have hf' := killedEnergy_eq_sqSum G b B f ▸ hf
  have hg' := killedEnergy_eq_sqSum G b B g ▸ hg
  have hs := summable_sqForm (killedWeight G b B) killedFunctional hf' hg'
  rw [sqForm, Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective), killedForm, ConductanceGraph.dirichletForm,
    ← tsum_div_const]
  congr 1
  · refine tsum_congr fun p => ?_
    simp only [ConductanceGraph.gradProd, coe_killedWeight_inl, killedFunctional_inl]
    ring
  · refine tsum_congr fun v => ?_
    by_cases hv : v ∈ B <;> simp [killedWeight_inr, hv]

/-- On functions of finite energy, `killedForm f f` is the real value of the energy. -/
lemma killedForm_self (f : V → ℝ) (hf : killedEnergy G b B f < ⊤) :
    killedForm G b B f f = (killedEnergy G b B f).toReal := by
  rw [← sqForm_eq_killedForm hf hf, sqForm_self, killedEnergy_eq_sqSum]

/-- Paper Lemma 2.0.A (point evaluations): on a connected graph, for `g` vanishing on the non-empty
set `B`, `g(x)²` is at most a constant (depending on `x`, not on `g`) times the energy. -/
theorem exists_ofReal_sq_le_killedEnergy (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    (x : V) : ∃ C : ℝ≥0, ∀ g : V → ℝ, EqOn g 0 B →
      ENNReal.ofReal (g x ^ 2) ≤ C * killedEnergy G b B g := by
  obtain ⟨y, hy⟩ := hB
  obtain ⟨W⟩ := hG.preconnected y x
  have hK := G.walkConst_nonneg W
  refine ⟨Real.toNNReal (G.walkConst W ^ 2 * 2 + 1), fun g hg => ?_⟩
  have hC : (0 : ℝ) < G.walkConst W ^ 2 * 2 + 1 := by positivity
  by_cases htop : killedEnergy G b B g < ⊤
  · have hfin := hasFiniteEnergy_of_killedEnergy_lt_top htop
    have hbd := G.abs_sub_le_walkConst_mul hfin W
    have hgy : g y = 0 := hg hy
    rw [hgy, sub_zero] at hbd
    have hE := G.Energy_nonneg g
    have hsq : g x ^ 2 ≤ (G.walkConst W ^ 2 * 2 + 1) * G.Energy g := by
      have h1 : g x ^ 2 ≤ (G.walkConst W * Real.sqrt (2 * G.Energy g)) ^ 2 := by
        rw [← sq_abs (g x)]
        gcongr
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      nlinarith
    calc ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal ((G.walkConst W ^ 2 * 2 + 1) * G.Energy g) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = Real.toNNReal (G.walkConst W ^ 2 * 2 + 1) * dirichletEnergy G g := by
          rw [ENNReal.ofReal_mul hC.le, dirichletEnergy_eq_ofReal hfin]
          rfl
      _ ≤ _ := by
          gcongr
          exact dirichletEnergy_le_killedEnergy g
  · rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simpa using hC)]
    exact le_top

/-- `u` minimises the energy (Paper (2.1)) among all `f` with `f = φ` on `B`, and has finite energy.
Only the values of `φ` on `B` matter. -/
structure IsKilledMinimizer (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) (φ u : V → ℝ) :
    Prop where
  eqOn : EqOn u φ B
  lt_top : killedEnergy G b B u < ⊤
  le : ∀ f : V → ℝ, EqOn f φ B → killedEnergy G b B u ≤ killedEnergy G b B f

lemma isKilledMinimizer_iff_isSqMinimizer {φ u : V → ℝ} : IsKilledMinimizer G b B φ u ↔
    IsSqMinimizer (killedWeight G b B) killedFunctional B φ u := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa only [killedEnergy_eq_sqSum] using h2,
      fun f hf => by simpa only [killedEnergy_eq_sqSum] using h3 f hf⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa only [killedEnergy_eq_sqSum] using h2,
      fun f hf => by simpa only [killedEnergy_eq_sqSum] using h3 f hf⟩

variable {φ : V → ℝ}

/-- Paper Prop 2.1 (existence). -/
theorem exists_isKilledMinimizer (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    (hI : ∃ f : V → ℝ, EqOn f φ B ∧ killedEnergy G b B f < ⊤) :
    ∃ u, IsKilledMinimizer G b B φ u := by
  simp only [isKilledMinimizer_iff_isSqMinimizer]
  refine exists_isSqMinimizer _ _ (fun x => ?_) (by simpa only [killedEnergy_eq_sqSum] using hI)
  simpa only [killedEnergy_eq_sqSum] using exists_ofReal_sq_le_killedEnergy (b := b) hG hB x

/-- Paper Prop 2.1 (uniqueness). -/
theorem IsKilledMinimizer.unique (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty) {u u' : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) (hu' : IsKilledMinimizer G b B φ u') : u = u' := by
  rw [isKilledMinimizer_iff_isSqMinimizer] at hu hu'
  refine hu.unique _ _ (fun x => ?_) hu'
  simpa only [killedEnergy_eq_sqSum] using exists_ofReal_sq_le_killedEnergy (b := b) hG hB x

/-- Paper Prop 2.1: existence and uniqueness of the energy minimiser, on a connected graph with
non-empty, possibly infinite boundary `B`, when some admissible function has finite energy. -/
theorem existsUnique_isKilledMinimizer (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    (hI : ∃ f : V → ℝ, EqOn f φ B ∧ killedEnergy G b B f < ⊤) :
    ∃! u, IsKilledMinimizer G b B φ u := by
  obtain ⟨u, hu⟩ := exists_isKilledMinimizer hG hB hI
  exact ⟨u, hu, fun u' hu' => hu'.unique hG hB hu⟩

/-- Paper Prop 2.1, (2.6): an admissible `f ≠ u` has strictly larger energy. -/
theorem IsKilledMinimizer.killedEnergy_lt (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u f : V → ℝ} (hu : IsKilledMinimizer G b B φ u) (hf : EqOn f φ B) (hne : f ≠ u) :
    killedEnergy G b B u < killedEnergy G b B f := by
  refine lt_of_le_of_ne (hu.le f hf) fun heq => hne ?_
  exact IsKilledMinimizer.unique hG hB
    ⟨hf, heq ▸ hu.lt_top, fun g hg => heq ▸ hu.le g hg⟩ hu

/-- The weak form of the Euler–Lagrange equation: the minimiser is orthogonal for the form (2.2) to
every function of finite energy vanishing on `B`. -/
theorem IsKilledMinimizer.killedForm_eq_zero {u g : V → ℝ} (hu : IsKilledMinimizer G b B φ u)
    (hg : killedEnergy G b B g < ⊤) (hg0 : EqOn g 0 B) : killedForm G b B u g = 0 := by
  rw [← sqForm_eq_killedForm hu.lt_top hg]
  exact (isKilledMinimizer_iff_isSqMinimizer.1 hu).sqForm_eq_zero _ _
    (by rwa [← killedEnergy_eq_sqSum]) hg0

/-- Converse of `IsKilledMinimizer.killedForm_eq_zero`. -/
theorem isKilledMinimizer_of_killedForm_eq_zero {u : V → ℝ} (h1 : EqOn u φ B)
    (h2 : killedEnergy G b B u < ⊤)
    (h3 : ∀ g : V → ℝ, killedEnergy G b B g < ⊤ → EqOn g 0 B → killedForm G b B u g = 0) :
    IsKilledMinimizer G b B φ u := by
  rw [isKilledMinimizer_iff_isSqMinimizer]
  refine isSqMinimizer_of_sqForm_eq_zero _ _ h1 (by rwa [← killedEnergy_eq_sqSum]) fun g hg hg0 => ?_
  rw [← killedEnergy_eq_sqSum] at hg
  rw [sqForm_eq_killedForm h2 hg]
  exact h3 g hg hg0

/-- Weak characterisation of minimisers (Paper Lemma 4.D(b) in the form used by `§§4–5`). -/
theorem isKilledMinimizer_iff {u : V → ℝ} : IsKilledMinimizer G b B φ u ↔
    EqOn u φ B ∧ killedEnergy G b B u < ⊤ ∧
      ∀ g : V → ℝ, killedEnergy G b B g < ⊤ → EqOn g 0 B → killedForm G b B u g = 0 :=
  ⟨fun h => ⟨h.eqOn, h.lt_top, fun _ hg hg0 => h.killedForm_eq_zero hg hg0⟩,
    fun h => isKilledMinimizer_of_killedForm_eq_zero h.1 h.2.1 h.2.2⟩

end ParameterizedWalk
