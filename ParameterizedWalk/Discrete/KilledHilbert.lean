import ParameterizedWalk.Discrete.WellPosedness
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Hilbert space `H₀` and the weak Poisson problem (Paper Lemma 2.0.A)

* `KilledSpace`, with `InnerProductSpace` and `CompleteSpace` instances: Paper Lemma 2.0.A;
* `abs_killedForm_le`: Cauchy–Schwarz for the form (2.2), for functions not vanishing on `B` too;
* `existsUnique_weakPoisson`: on a possibly infinite graph, for a right side `f` pairing boundedly with
  `H₀`, there is exactly one `u` of finite energy with `u = φ` on `B` and `𝓔(u, g) = ∑ f g` for all
  `g ∈ H₀`; it solves `-Δ u + b u = f` off `B` (`WeakPoissonSolution.neg_laplacian_add_eq`).

For `f = 0` this is the minimiser (`weakPoissonSolution_zero_iff_isKilledMinimizer`).
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ : V → ℝ}

/-- `H₀` of Paper Setup 2.0 as a submodule of `V → ℝ`. -/
def killedSubmodule (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {f | killedEnergy G b B f < ⊤ ∧ EqOn f 0 B}
  add_mem' := fun hf hg => ⟨killedEnergy_add_lt_top hf.1 hg.1,
    fun x hx => by simp [hf.2 hx, hg.2 hx]⟩
  zero_mem' := ⟨by rw [killedEnergy_eq_sqSum, sqSum_zero]; simp, fun _ _ => rfl⟩
  smul_mem' := fun t _ hf => ⟨killedEnergy_smul_lt_top t hf.1,
    fun x hx => by simp [hf.2 hx]⟩

lemma mem_killedSubmodule {f : V → ℝ} :
    f ∈ killedSubmodule G b B ↔ killedEnergy G b B f < ⊤ ∧ EqOn f 0 B := Iff.rfl

/-- `H₀` of Paper Setup 2.0, on a connected graph with non-empty boundary: a Hilbert space for the
inner product (2.2) (Paper Lemma 2.0.A). -/
def KilledSpace (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V)
    (_hG : G.toSimpleGraph.Connected) (_hB : B.Nonempty) : Type _ :=
  ↥(killedSubmodule G b B)

variable {hG : G.toSimpleGraph.Connected} {hB : B.Nonempty}

instance : AddCommGroup (KilledSpace G b B hG hB) :=
  inferInstanceAs (AddCommGroup ↥(killedSubmodule G b B))

instance : Module ℝ (KilledSpace G b B hG hB) :=
  inferInstanceAs (Module ℝ ↥(killedSubmodule G b B))

/-- The underlying function. -/
def KilledSpace.toFun (f : KilledSpace G b B hG hB) : V → ℝ := f.1

lemma KilledSpace.lt_top (f : KilledSpace G b B hG hB) : killedEnergy G b B f.toFun < ⊤ := f.2.1

lemma KilledSpace.eqOn (f : KilledSpace G b B hG hB) : EqOn f.toFun 0 B := f.2.2

@[simp] lemma KilledSpace.add_toFun (f g : KilledSpace G b B hG hB) :
    (f + g).toFun = f.toFun + g.toFun := rfl

@[simp] lemma KilledSpace.sub_toFun (f g : KilledSpace G b B hG hB) :
    (f - g).toFun = f.toFun - g.toFun := rfl

@[simp] lemma KilledSpace.smul_toFun (t : ℝ) (f : KilledSpace G b B hG hB) :
    (t • f).toFun = t • f.toFun := rfl

@[ext] lemma KilledSpace.ext {f g : KilledSpace G b B hG hB} (h : f.toFun = g.toFun) : f = g :=
  Subtype.ext h

noncomputable instance : InnerProductSpace.Core ℝ (KilledSpace G b B hG hB) where
  inner f g := killedForm G b B f.toFun g.toFun
  conj_inner_symm f g := by
    simpa using killedForm_comm g.toFun f.toFun
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [killedForm_self _ f.lt_top]
    exact ENNReal.toReal_nonneg
  add_left f g k := killedForm_add_left f.lt_top g.lt_top k.lt_top
  smul_left f g r := by
    simpa using killedForm_smul_left r f.lt_top g.lt_top
  definite f h := by
    have hz := eq_zero_of_killedForm_self_nonpos hG hB f.lt_top f.eqOn (le_of_eq h)
    exact KilledSpace.ext hz

noncomputable instance : NormedAddCommGroup (KilledSpace G b B hG hB) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (KilledSpace G b B hG hB) :=
  InnerProductSpace.ofCore _

lemma KilledSpace.inner_def (f g : KilledSpace G b B hG hB) :
    inner ℝ f g = killedForm G b B f.toFun g.toFun := rfl

lemma KilledSpace.norm_sq_eq (f : KilledSpace G b B hG hB) :
    ‖f‖ ^ 2 = (killedEnergy G b B f.toFun).toReal := by
  rw [← real_inner_self_eq_norm_sq, KilledSpace.inner_def, killedForm_self _ f.lt_top]

lemma KilledSpace.killedEnergy_eq (f : KilledSpace G b B hG hB) :
    killedEnergy G b B f.toFun = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [KilledSpace.norm_sq_eq, ENNReal.ofReal_toReal f.lt_top.ne]

/-- Paper Lemma 2.0.A: `H₀` is complete. -/
instance : CompleteSpace (KilledSpace G b B hG hB) := by
  have hhalf : ∀ N : ℕ, (0 : ℝ) < (1 / 2) ^ N := fun N => by positivity
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N) hhalf
    fun U hU => ?_
  have hsq : ∀ N n k, N ≤ n → N ≤ k →
      sqSum (killedWeight G b B) killedFunctional ((U n).toFun - (U k).toFun) ≤
        ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ 2) := by
    intro N n k hn hk
    have h := (U n - U k).killedEnergy_eq
    rw [KilledSpace.sub_toFun, killedEnergy_eq_sqSum] at h
    rw [h]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [← dist_eq_norm]
    exact (hU N n k hn hk).le
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).pow 2
      simpa using this
    simpa using ENNReal.tendsto_ofReal h0
  obtain ⟨u, hu0, -, hulim⟩ := exists_limit_of_sqSum_cauchy (killedWeight G b B) killedFunctional
    (B := B) (fun x => by
      simpa only [killedEnergy_eq_sqSum] using exists_ofReal_sq_le_killedEnergy (b := b) hG hB x)
    (U := fun n => (U n).toFun) (fun n => (U n).eqOn) _ he hsq
  have hsum : killedEnergy G b B u < ⊤ := by
    have h1 := hulim 0 0 le_rfl
    have h2 : killedEnergy G b B (u - (U 0).toFun) < ⊤ := by
      rw [killedEnergy_eq_sqSum]
      exact h1.trans_lt ENNReal.ofReal_lt_top
    have := killedEnergy_add_lt_top h2 (U 0).lt_top
    simpa using this
  let x : KilledSpace G b B hG hB := ⟨u, hsum, hu0⟩
  refine ⟨x, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hulim N n hn
  have h2 := (x - U n).killedEnergy_eq
  rw [KilledSpace.sub_toFun, killedEnergy_eq_sqSum] at h2
  have h3 : ‖x - U n‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 := by
    have h4 : ENNReal.ofReal (‖x - U n‖ ^ 2) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ N) ^ 2) := by
      rw [← h2]
      exact h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (abs_le_of_sq_le_sq' h3 (by positivity)).2 hN

/-- Cauchy–Schwarz for the form (2.2). -/
theorem abs_killedForm_le {f g : V → ℝ} (hf : killedEnergy G b B f < ⊤)
    (hg : killedEnergy G b B g < ⊤) :
    |killedForm G b B f g| ≤
      Real.sqrt (killedEnergy G b B f).toReal * Real.sqrt (killedEnergy G b B g).toReal := by
  rw [← sqForm_eq_killedForm hf hg, ← Real.sqrt_mul ENNReal.toReal_nonneg]
  refine Real.abs_le_sqrt ?_
  have h := sq_sqForm_le (killedWeight G b B) killedFunctional (f := f) (g := g)
    (by rwa [← killedEnergy_eq_sqSum]) (by rwa [← killedEnergy_eq_sqSum])
  rwa [← killedEnergy_eq_sqSum, ← killedEnergy_eq_sqSum] at h

/-! ### The weak Poisson problem -/

/-- `f` pairs boundedly with `H₀` (it is an element of the dual of `H₀`). -/
def PairsBoundedly (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) (f : V → ℝ) (C : ℝ) : Prop :=
  ∀ g : V → ℝ, killedEnergy G b B g < ⊤ → EqOn g 0 B →
    Summable (fun v => f v * g v) ∧
      |∑' v, f v * g v| ≤ C * Real.sqrt (killedEnergy G b B g).toReal

/-- `u` is the weak solution of `-Δ u + b u = f` off `B`, `u = φ` on `B`, of finite energy (for `f`
pairing with `H₀`). -/
structure WeakPoissonSolution (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) (f φ u : V → ℝ) :
    Prop where
  eqOn : EqOn u φ B
  lt_top : killedEnergy G b B u < ⊤
  form_eq : ∀ g : V → ℝ, killedEnergy G b B g < ⊤ → EqOn g 0 B →
    killedForm G b B u g = ∑' v, f v * g v

/-- The weak solution solves the equation pointwise off `B` (Paper Prop 2.3 with a right side). -/
theorem WeakPoissonSolution.neg_laplacian_add_eq {f u : V → ℝ}
    (h : WeakPoissonSolution G b B f φ u) {v : V} (hv : v ∉ B) :
    -graphLaplacian G u v + b v * u v = f v := by
  rw [← killedForm_vertexBump (hasFiniteEnergy_of_killedEnergy_lt_top h.lt_top) hv,
    h.form_eq _ (killedEnergy_vertexBump_lt_top v) (vertexBump_eqOn_zero hv), tsum_eq_single v]
  · simp [vertexBump_same]
  · intro x hx
    simp [vertexBump_of_ne hx]

/-- For `f = 0` the weak solution is the energy minimiser. -/
theorem weakPoissonSolution_zero_iff_isKilledMinimizer {u : V → ℝ} :
    WeakPoissonSolution G b B 0 φ u ↔ IsKilledMinimizer G b B φ u := by
  constructor
  · intro h
    refine isKilledMinimizer_of_killedForm_eq_zero h.eqOn h.lt_top fun g hg hg0 => ?_
    rw [h.form_eq g hg hg0]
    simp
  · intro h
    exact ⟨h.eqOn, h.lt_top, fun g hg hg0 => by
      rw [h.killedForm_eq_zero hg hg0]
      simp⟩

/-- Uniqueness of the weak solution. -/
theorem WeakPoissonSolution.unique (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {f u u' : V → ℝ} (h : WeakPoissonSolution G b B f φ u)
    (h' : WeakPoissonSolution G b B f φ u') : u = u' := by
  have hr := killedEnergy_sub_lt_top h.lt_top h'.lt_top
  have hr0 : EqOn (u - u') 0 B := fun x hx => by simp [h.eqOn hx, h'.eqOn hx]
  have hform : killedForm G b B (u - u') (u - u') = 0 := by
    have e : u - u' = u + (-1 : ℝ) • u' := by
      funext x
      simp [sub_eq_add_neg]
    have hu' := killedEnergy_smul_lt_top (-1 : ℝ) h'.lt_top
    conv_lhs => rw [e]
    rw [killedForm_add_left h.lt_top hu' (by rw [← e]; exact hr),
      killedForm_smul_left (-1) h'.lt_top (by rw [← e]; exact hr), ← e,
      h.form_eq _ hr hr0, h'.form_eq _ hr hr0]
    ring
  have hz := eq_zero_of_killedForm_self_nonpos hG hB hr hr0 hform.le
  exact sub_eq_zero.1 hz

/-- Existence and uniqueness of the weak solution of `-Δ u + b u = f`, on a connected, possibly
infinite graph, with non-empty, possibly infinite boundary (the Riesz representation on `H₀`). -/
theorem existsUnique_weakPoisson (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {φ₀ : V → ℝ} (hφ₀ : EqOn φ₀ φ B) (hφ₀E : killedEnergy G b B φ₀ < ⊤) {f : V → ℝ} {C : ℝ}
    (hf : PairsBoundedly G b B f C) : ∃! u, WeakPoissonSolution G b B f φ u := by
  set E := KilledSpace G b B hG hB
  let ℓ₀ : E →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑' v, f v * g.toFun v - killedForm G b B φ₀ g.toFun
      map_add' := fun g h => by
        have h1 := (hf _ g.lt_top g.eqOn).1
        have h2 := (hf _ h.lt_top h.eqOn).1
        have h3 : ∑' v, f v * (g + h).toFun v =
            ∑' v, f v * g.toFun v + ∑' v, f v * h.toFun v := by
          rw [← h1.tsum_add h2]
          refine tsum_congr fun v => ?_
          change f v * (g.toFun v + h.toFun v) = _
          ring
        have h4 : killedForm G b B φ₀ (g + h).toFun =
            killedForm G b B φ₀ g.toFun + killedForm G b B φ₀ h.toFun := by
          rw [killedForm_comm, KilledSpace.add_toFun, killedForm_add_left g.lt_top h.lt_top hφ₀E,
            killedForm_comm, killedForm_comm h.toFun]
        rw [h3, h4]
        ring
      map_smul' := fun t g => by
        have h3 : ∑' v, f v * (t • g).toFun v = t * ∑' v, f v * g.toFun v := by
          rw [← tsum_mul_left]
          refine tsum_congr fun v => ?_
          change f v * (t * g.toFun v) = t * (f v * g.toFun v)
          ring
        have h4 : killedForm G b B φ₀ (t • g).toFun = t * killedForm G b B φ₀ g.toFun := by
          rw [killedForm_comm, KilledSpace.smul_toFun, killedForm_smul_left t g.lt_top hφ₀E,
            killedForm_comm]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [h3, h4]
        ring }
  have hbound : ∀ g : E, ‖ℓ₀ g‖ ≤
      (C + Real.sqrt (killedEnergy G b B φ₀).toReal) * ‖g‖ := by
    intro g
    have hn : Real.sqrt (killedEnergy G b B g.toFun).toReal = ‖g‖ := by
      rw [← KilledSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
    have h1 := (hf _ g.lt_top g.eqOn).2
    have h2 := abs_killedForm_le hφ₀E g.lt_top
    rw [hn] at h1 h2
    calc ‖ℓ₀ g‖ = |∑' v, f v * g.toFun v - killedForm G b B φ₀ g.toFun| := rfl
      _ ≤ |∑' v, f v * g.toFun v| + |killedForm G b B φ₀ g.toFun| := abs_sub _ _
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add h1 h2
  let ℓ : StrongDual ℝ E := ℓ₀.mkContinuous _ hbound
  let w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hw : ∀ g : E, killedForm G b B w.toFun g.toFun =
      ∑' v, f v * g.toFun v - killedForm G b B φ₀ g.toFun := fun g =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := g) (y := ℓ)
  have hsol : WeakPoissonSolution G b B f φ (φ₀ + w.toFun) := by
    refine ⟨fun x hx => ?_, killedEnergy_add_lt_top hφ₀E w.lt_top, fun g hg hg0 => ?_⟩
    · have := w.eqOn hx
      simp only [Pi.add_apply, hφ₀ hx, this, Pi.zero_apply, add_zero]
    · let g' : E := ⟨g, hg, hg0⟩
      have h := hw g'
      change killedForm G b B w.toFun g = ∑' v, f v * g v - killedForm G b B φ₀ g at h
      rw [killedForm_add_left hφ₀E w.lt_top hg, h]
      ring
  exact ⟨_, hsol, fun u' hu' => hu'.unique hG hB hsol⟩

/-- A finitely supported right side pairs boundedly with `H₀`. -/
theorem pairsBoundedly_of_finite_support (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {f : V → ℝ} (s : Finset V) (hs : ∀ x ∉ s, f x = 0) :
    ∃ C, PairsBoundedly G b B f C := by
  choose K hK using exists_ofReal_sq_le_killedEnergy (b := b) hG hB
  refine ⟨∑ x ∈ s, |f x| * Real.sqrt (K x), fun g hg hg0 => ⟨?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := s) fun x hx => ?_
    simp [hs x hx]
  · rw [tsum_eq_sum (s := s) (fun x hx => by simp [hs x hx]), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := hK x g hg0
    rw [← Real.sqrt_mul (NNReal.coe_nonneg _)]
    refine Real.abs_le_sqrt ?_
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.ne) h
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at h1

end ParameterizedWalk
