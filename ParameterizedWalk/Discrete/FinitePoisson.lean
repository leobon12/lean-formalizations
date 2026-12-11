import ParameterizedWalk.Discrete.KilledPDE
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Integration by parts and the finite Poisson problem with killing (Paper §2.3)

* `neg_sum_vectorFieldDiv_mul`: Paper Lemma 2.14, (2.30);
* `neg_sum_graphLaplacian_mul`: Paper Lemma 2.14, (2.31);
* `existsUnique_solvesKilledPoisson`: Paper Prop 2.15, analytic part: on a finite connected graph with
  non-empty boundary, `-Δ u + b u = f` off `B`, `u = φ` on `B` has exactly one solution;
* `nonneg_of_killed_supersolution`, `abs_le_add_of_barrier`, `SolvesKilledPoisson.abs_sub_le`: the
  comparison principle and stability;
* `solvesKilledPoisson_zero_iff_isKilledMinimizer`: for `f = 0` the solution is the energy minimiser.

The probabilistic formula (2.33) of Prop 2.15 belongs to the walk layer.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ f : V → ℝ}

/-! ### Linearity of the Laplacian -/

lemma summable_lapTerm {u : V → ℝ} (hu : G.HasFiniteEnergy u) (v : V) :
    Summable (G.lapTerm u v) :=
  Summable.of_abs ((G.absSummableAt_iff u v).1 (G.absSummableAt_of_hasFiniteEnergy hu v))

lemma graphLaplacian_add {u w : V → ℝ} (hu : G.HasFiniteEnergy u) (hw : G.HasFiniteEnergy w)
    (v : V) : graphLaplacian G (u + w) v = graphLaplacian G u v + graphLaplacian G w v := by
  simp only [graphLaplacian]
  rw [← (summable_lapTerm hu v).tsum_add (summable_lapTerm hw v)]
  refine tsum_congr fun y => ?_
  simp only [ConductanceGraph.lapTerm, Pi.add_apply]
  ring

lemma graphLaplacian_smul (t : ℝ) (u : V → ℝ) (v : V) :
    graphLaplacian G (t • u) v = t * graphLaplacian G u v := by
  simp only [graphLaplacian]
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [ConductanceGraph.lapTerm, Pi.smul_apply, smul_eq_mul]
  ring

lemma graphLaplacian_neg (u : V → ℝ) (v : V) :
    graphLaplacian G (-u) v = -graphLaplacian G u v := by
  have := graphLaplacian_smul (G := G) (-1) u v
  simpa using this

lemma graphLaplacian_sub {u w : V → ℝ} (hu : G.HasFiniteEnergy u) (hw : G.HasFiniteEnergy w)
    (v : V) : graphLaplacian G (u - w) v = graphLaplacian G u v - graphLaplacian G w v := by
  rw [sub_eq_add_neg, graphLaplacian_add hu hw.neg, graphLaplacian_neg]
  ring

lemma graphLaplacian_const (a : ℝ) (v : V) : graphLaplacian G (fun _ => a) v = 0 := by
  simp [graphLaplacian, ConductanceGraph.lapTerm]

/-! ### Functions on a finite graph have finite energy -/

lemma hasFiniteEnergy_of_finite [Finite V] (u : V → ℝ) : G.HasFiniteEnergy u :=
  Summable.of_finite

lemma killedEnergy_lt_top_of_finite [Finite V] (u : V → ℝ) : killedEnergy G b B u < ⊤ :=
  killedEnergy_lt_top_iff.2 ⟨hasFiniteEnergy_of_finite u, Summable.of_finite⟩

/-! ### Paper Lemma 2.14 -/

/-- The divergence of a vector field, Paper (2.25): `div θ(v) = ∑_w θ(w, v)`. -/
noncomputable def vectorFieldDiv (θ : V → V → ℝ) (v : V) : ℝ := ∑' w, θ w v

/-- Paper Lemma 2.14, (2.30). The sum over undirected edges of `θ(e) ∇ũ(e)` is half the sum over
ordered pairs; `θ` may be any antisymmetric function, vanishing off the edges or not. -/
theorem neg_sum_vectorFieldDiv_mul [Fintype V] {θ : V → V → ℝ} (hθ : ∀ v w, θ v w = -θ w v)
    {g : V → ℝ} (hg : EqOn g 0 B) :
    -∑ v, Bᶜ.indicator (fun v => vectorFieldDiv θ v * g v) v =
      (∑ p : V × V, θ p.1 p.2 * (g p.1 - g p.2)) / 2 := by
  have hind : ∀ v, Bᶜ.indicator (fun v => vectorFieldDiv θ v * g v) v =
      vectorFieldDiv θ v * g v := by
    intro v
    by_cases hv : v ∈ B
    · simp [hv, hg hv]
    · simp [hv]
  simp_rw [hind]
  simp only [vectorFieldDiv, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ x, ∑ y, θ x y * g x = -∑ v, ∑ w, θ w v * g v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hθ x y]
    ring
  have hswap' : ∑ x, ∑ y, θ x y * g y = ∑ v, ∑ w, θ w v * g v := Finset.sum_comm
  rw [hswap, hswap']
  ring

/-- Paper Lemma 2.14, (2.31): for `g` vanishing on `B`,
`- ∑_{v ∉ B} Δ u(v) g(v) = ∑_e a(e) ∇u(e) ∇g(e)`. -/
theorem neg_sum_graphLaplacian_mul [Fintype V] (u : V → ℝ) {g : V → ℝ} (hg : EqOn g 0 B) :
    -∑ v, Bᶜ.indicator (fun v => graphLaplacian G u v * g v) v = G.dirichletForm u g := by
  rw [dirichletForm_eq_neg_sum_of_finite_support (hasFiniteEnergy_of_finite u) Finset.univ
    (fun x hx => (hx (Finset.mem_univ x)).elim)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ B
  · simp [hv, hg hv]
  · simp [hv]

/-- `killedForm` tested with a finitely supported function vanishing on `B`. -/
theorem killedForm_eq_sum_of_finite_support {u g : V → ℝ} (hu : G.HasFiniteEnergy u) (s : Finset V)
    (hgs : ∀ x ∉ s, g x = 0) (hg : EqOn g 0 B) :
    killedForm G b B u g = ∑ v ∈ s, (-graphLaplacian G u v + b v * u v) * g v := by
  rw [killedForm, dirichletForm_eq_neg_sum_of_finite_support hu s hgs, tsum_eq_sum (s := s)]
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ B
    · simp [hv, hg hv]
    · simp only [mem_compl_iff, hv, not_false_eq_true, indicator_of_mem]
      ring
  · intro x hx
    by_cases hB : x ∈ Bᶜ <;> simp [hB, hgs x hx]

/-! ### Positive parts -/

private lemma max_zero_sub_sq_le (a c : ℝ) :
    (max c 0 - max a 0) ^ 2 ≤ (c - a) * (max c 0 - max a 0) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total c 0 with hc | hc <;>
    simp only [max_eq_left, max_eq_right, ha, hc] <;> nlinarith

private lemma abs_max_zero_sub_le (a c : ℝ) : |max c 0 - max a 0| ≤ |c - a| := by
  have := abs_max_sub_max_le_max c 0 a 0
  simpa using this

/-- The positive part has smaller Dirichlet energy. -/
lemma hasFiniteEnergy_posPart {h : V → ℝ} (hh : G.HasFiniteEnergy h) :
    G.HasFiniteEnergy fun x => max (h x) 0 := by
  refine Summable.of_nonneg_of_le (G.gradSq_nonneg _) (fun p => ?_) hh
  refine mul_le_mul_of_nonneg_left ?_ (G.c_nonneg _ _)
  exact sq_le_sq.2 (abs_max_zero_sub_le _ _)

/-- `∇h ∇h₊ ≥ |∇h₊|²` summed: the form inequality behind every comparison argument
(Paper Lemma 3.H, Lemma 4.D(d)). -/
lemma dirichletForm_posPart_le {h : V → ℝ} (hh : G.HasFiniteEnergy h) :
    G.dirichletForm (fun x => max (h x) 0) (fun x => max (h x) 0) ≤
      G.dirichletForm h fun x => max (h x) 0 := by
  have hp := hasFiniteEnergy_posPart hh
  simp only [ConductanceGraph.dirichletForm]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (G.summable_gradProd hp hp).tsum_le_tsum (fun p => ?_) (G.summable_gradProd hh hp)
  simp only [ConductanceGraph.gradProd]
  refine mul_le_mul_of_nonneg_left ?_ (G.c_nonneg _ _)
  have := max_zero_sub_sq_le (h p.1) (h p.2)
  nlinarith

/-- A function of finite Dirichlet energy vanishing on a non-empty `B`, with `𝓓(g, g) ≤ 0`, is
zero, on a connected graph. -/
theorem eq_zero_of_dirichletForm_self_nonpos (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {g : V → ℝ} (hg : G.HasFiniteEnergy g) (hg0 : EqOn g 0 B) (hle : G.dirichletForm g g ≤ 0) :
    g = 0 := by
  rw [G.dirichletForm_self] at hle
  have hE : G.Energy g = 0 := le_antisymm hle (G.Energy_nonneg g)
  obtain ⟨y, hy⟩ := hB
  funext x
  obtain ⟨W⟩ := hG.preconnected y x
  have hbd := G.abs_sub_le_walkConst_mul hg W
  have hgy : g y = 0 := hg0 hy
  simpa [hE, hgy] using hbd

/-! ### Paper Prop 2.15, analytic part -/

/-- `u` solves the Poisson problem with killing Paper (2.32): `-Δ u + b u = f` off `B`, `u = φ` on
`B`. -/
structure SolvesKilledPoisson (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) (f φ u : V → ℝ) :
    Prop where
  eq : ∀ v, v ∉ B → -graphLaplacian G u v + b v * u v = f v
  eqOn : EqOn u φ B

/-- The comparison principle on a finite graph (the maximum principle for `-Δ + b`): a supersolution
which is non-negative on `B` is non-negative. -/
theorem nonneg_of_killed_supersolution [Finite V] (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) {r : V → ℝ} (hsup : ∀ v, v ∉ B → 0 ≤ -graphLaplacian G r v + b v * r v)
    (hbd : ∀ x ∈ B, 0 ≤ r x) (v : V) : 0 ≤ r v := by
  cases nonempty_fintype V
  set ψ : V → ℝ := fun x => max (-r x) 0 with hψ
  have hψ0 : EqOn ψ 0 B := fun x hx => by
    simp only [hψ, Pi.zero_apply]
    exact max_eq_right (by linarith [hbd x hx])
  have hψnn : ∀ x, 0 ≤ ψ x := fun x => le_max_right _ _
  have hr : G.HasFiniteEnergy r := hasFiniteEnergy_of_finite r
  have h1 : G.dirichletForm ψ ψ ≤ G.dirichletForm (-r) ψ := dirichletForm_posPart_le hr.neg
  have h2 : G.dirichletForm (-r) ψ = -G.dirichletForm r ψ := by
    have := G.dirichletForm_smul_left (-1) r ψ
    simpa using this
  have h3 : G.dirichletForm r ψ = -∑ v, graphLaplacian G r v * ψ v :=
    dirichletForm_eq_neg_sum_of_finite_support hr Finset.univ
      (fun x hx => (hx (Finset.mem_univ x)).elim)
  have h4 : ∑ v, graphLaplacian G r v * ψ v ≤ 0 := by
    refine Finset.sum_nonpos fun x _ => ?_
    by_cases hx : x ∈ B
    · simp [hψ0 hx]
    · have hs := hsup x hx
      have hbx : (0 : ℝ) ≤ b x := (b x).coe_nonneg
      rcases le_total (-r x) 0 with h | h
      · have : ψ x = 0 := max_eq_right h
        simp [this]
      · have hψx : ψ x = -r x := max_eq_left h
        rw [hψx]
        have hrx : r x ≤ 0 := by linarith
        have : b x * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbx hrx
        have hlap : graphLaplacian G r x ≤ 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg hlap h
  have h5 : G.dirichletForm ψ ψ ≤ 0 := by
    rw [h2, h3, neg_neg] at h1
    exact h1.trans h4
  have hz := eq_zero_of_dirichletForm_self_nonpos hG hB (hasFiniteEnergy_of_finite ψ) hψ0 h5
  have hv : max (-r v) 0 = 0 := congrFun hz v
  have := (max_eq_right_iff.1 hv)
  linarith

/-- Uniqueness in Paper Prop 2.15 (the argument (2.36)). -/
theorem SolvesKilledPoisson.unique [Finite V] (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u u' : V → ℝ} (hu : SolvesKilledPoisson G b B f φ u) (hu' : SolvesKilledPoisson G b B f φ u') :
    u = u' := by
  have hsub : ∀ v, v ∉ B → -graphLaplacian G (u - u') v + b v * (u - u') v = 0 := fun v hv => by
    rw [graphLaplacian_sub (hasFiniteEnergy_of_finite u) (hasFiniteEnergy_of_finite u')]
    have h1 := hu.eq v hv
    have h2 := hu'.eq v hv
    simp only [Pi.sub_apply]
    linarith
  have hz : EqOn (u - u') 0 B := fun x hx => by simp [hu.eqOn hx, hu'.eqOn hx]
  funext v
  have h1 := nonneg_of_killed_supersolution (b := b) hG hB (r := u - u')
    (fun x hx => (hsub x hx).ge) (fun x hx => by simp [hz hx]) v
  have h2 := nonneg_of_killed_supersolution (b := b) hG hB (r := u' - u)
    (fun x hx => by
      have := hsub x hx
      rw [← neg_sub u u']
      simp only [graphLaplacian_neg, Pi.neg_apply]
      linarith)
    (fun x hx => by
      have := hz hx
      simp only [Pi.sub_apply, Pi.zero_apply] at this ⊢
      linarith) v
  simp only [Pi.sub_apply] at h1 h2
  linarith

open Classical in
/-- The linear operator `u ↦ (u on B, -Δ u + b u off B)` of a finite graph. -/
noncomputable def killedOperator (G : ConductanceGraph V) (b : V → ℝ≥0) (B : Set V) [Finite V] :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u v := if v ∈ B then u v else -graphLaplacian G u v + b v * u v
  map_add' u w := by
    funext v
    by_cases hv : v ∈ B
    · simp [hv]
    · simp only [hv, ite_false, Pi.add_apply,
        graphLaplacian_add (hasFiniteEnergy_of_finite u) (hasFiniteEnergy_of_finite w)]
      ring
  map_smul' t u := by
    funext v
    by_cases hv : v ∈ B
    · simp [hv]
    · simp only [hv, ite_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, graphLaplacian_smul]
      ring

/-- Paper Prop 2.15, analytic part: the finite Poisson problem with killing Paper (2.32) has exactly
one solution, on a finite connected graph with non-empty boundary. -/
theorem existsUnique_solvesKilledPoisson [Finite V] (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) (f φ : V → ℝ) : ∃! u, SolvesKilledPoisson G b B f φ u := by
  classical
  have hinj : Function.Injective (killedOperator G b B) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hsol : SolvesKilledPoisson G b B 0 0 r := by
      refine ⟨fun v hv => ?_, fun x hx => ?_⟩
      · have := congrFun hr v
        simpa [killedOperator, hv] using this
      · have := congrFun hr x
        simpa [killedOperator, hx] using this
    have hzero : SolvesKilledPoisson G b B 0 0 (0 : V → ℝ) := by
      refine ⟨fun v _ => ?_, fun x _ => rfl⟩
      have := graphLaplacian_const (G := G) (0 : ℝ) v
      have h0 : graphLaplacian G (0 : V → ℝ) v = 0 := this
      simp [h0]
    exact hsol.unique hG hB hzero
  have hsurj : Function.Surjective (killedOperator G b B) :=
    LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨u, hu⟩ := hsurj fun v => if v ∈ B then φ v else f v
  have hsol : SolvesKilledPoisson G b B f φ u := by
    refine ⟨fun v hv => ?_, fun x hx => ?_⟩
    · have := congrFun hu v
      simpa [killedOperator, hv] using this
    · have := congrFun hu x
      simpa [killedOperator, hx] using this
  exact ⟨u, hsol, fun u' hu' => hu'.unique hG hB hsol⟩

/-- For `f = 0` on a finite graph, solving the PDE is the same as minimising the energy
(Paper Lemma 1.5.A's "(1.19) with `ν = 0` is (1.21)"). -/
theorem solvesKilledPoisson_zero_iff_isKilledMinimizer [Finite V] {u : V → ℝ} :
    SolvesKilledPoisson G b B 0 φ u ↔ IsKilledMinimizer G b B φ u := by
  cases nonempty_fintype V
  have hu : G.HasFiniteEnergy u := hasFiniteEnergy_of_finite u
  constructor
  · intro h
    refine isKilledMinimizer_of_killedForm_eq_zero h.eqOn (killedEnergy_lt_top_of_finite u)
      fun g _ hg0 => ?_
    rw [killedForm_eq_sum_of_finite_support hu Finset.univ
      (fun x hx => (hx (Finset.mem_univ x)).elim) hg0]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ B
    · simp [hg0 hv]
    · rw [h.eq v hv]
      simp
  · intro h
    exact ⟨fun v hv => h.neg_laplacian_add_eq_zero hv, h.eqOn⟩

/-- Sup bound by a barrier: if `|φ| ≤ M` on `B`, and `w ≥ 0` on `B` has `-Δ w + b w ≥ |f|` off `B`,
then `|u| ≤ M + w`. The stability estimate behind Paper Prop 2.15. -/
theorem SolvesKilledPoisson.abs_le_add_of_barrier [Finite V] (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) {u w : V → ℝ} (hu : SolvesKilledPoisson G b B f φ u) {M : ℝ}
    (hM : ∀ x ∈ B, |φ x| ≤ M) (hw : ∀ v, v ∉ B → |f v| ≤ -graphLaplacian G w v + b v * w v)
    (hwB : ∀ x ∈ B, 0 ≤ w x) (v : V) : |u v| ≤ M + w v := by
  obtain ⟨x₀, hx₀⟩ := id hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  have hfin : ∀ g : V → ℝ, G.HasFiniteEnergy g := hasFiniteEnergy_of_finite
  have hL : ∀ (s : ℝ) (g : V → ℝ) (x : V),
      graphLaplacian G ((fun _ => M : V → ℝ) + w + s • g) x =
        graphLaplacian G w x + s * graphLaplacian G g x := by
    intro s g x
    rw [graphLaplacian_add (hfin _) (hfin _), graphLaplacian_add (hfin _) (hfin _),
      graphLaplacian_const, graphLaplacian_smul, zero_add]
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ ((fun _ => M : V → ℝ) + w + s • u) v := by
    intro s hs
    refine nonneg_of_killed_supersolution (b := b) hG hB (fun x hx => ?_) (fun x hx => ?_) v
    · rw [hL]
      have h1 := hu.eq x hx
      have h2 := hw x hx
      have hbx : (0 : ℝ) ≤ b x := (b x).coe_nonneg
      have hbM : 0 ≤ (b x : ℝ) * M := mul_nonneg hbx hM0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have habs := abs_le.1 h2
      rcases hs with rfl | rfl <;> nlinarith [abs_nonneg (f x)]
    · have h1 := abs_le.1 (hM x hx)
      have h2 := hwB x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.eqOn hx]
      rcases hs with rfl | rfl <;> linarith
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Stability of the finite Poisson problem, Paper Prop 2.15: the difference of two solutions is
bounded by the boundary difference plus any barrier for the difference of the right sides. -/
theorem SolvesKilledPoisson.abs_sub_le [Finite V] (hG : G.toSimpleGraph.Connected)
    (hB : B.Nonempty) {f₁ f₂ φ₁ φ₂ u₁ u₂ w : V → ℝ} (h₁ : SolvesKilledPoisson G b B f₁ φ₁ u₁)
    (h₂ : SolvesKilledPoisson G b B f₂ φ₂ u₂) {M : ℝ} (hM : ∀ x ∈ B, |φ₁ x - φ₂ x| ≤ M)
    (hw : ∀ v, v ∉ B → |f₁ v - f₂ v| ≤ -graphLaplacian G w v + b v * w v)
    (hwB : ∀ x ∈ B, 0 ≤ w x) (v : V) : |u₁ v - u₂ v| ≤ M + w v := by
  have hsub : SolvesKilledPoisson G b B (f₁ - f₂) (φ₁ - φ₂) (u₁ - u₂) := by
    refine ⟨fun x hx => ?_, fun x hx => by simp [h₁.eqOn hx, h₂.eqOn hx]⟩
    rw [graphLaplacian_sub (hasFiniteEnergy_of_finite u₁) (hasFiniteEnergy_of_finite u₂)]
    simp only [Pi.sub_apply, ← h₁.eq x hx, ← h₂.eq x hx]
    ring
  exact hsub.abs_le_add_of_barrier hG hB hM hw hwB v

end ParameterizedWalk
