import ParameterizedWalk.Discrete.KilledEnergy

/-!
# Energy minimisers solve a discrete PDE; maximum and comparison principles (Paper §2.1)

* `graphLaplacian`: Paper Notation 2.2;
* `dirichletForm_vertexBump`, `dirichletForm_eq_neg_sum_of_finite_support`: testing with finitely
  supported functions;
* `IsKilledMinimizer.neg_laplacian_add_eq_zero`: Paper Prop 2.3, (2.7);
* `IsKilledMinimizer.le_of_forall_le`, `IsKilledMinimizer.abs_le`, ...: Paper Prop 2.4 as repaired
  (W1#14; the printed "attains its maximum on the boundary" is false when `b ≢ 0`);
* `IsKilledMinimizer.le_of_boundary_le`: the comparison principle.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ : V → ℝ}

/-- The discrete Laplacian of Paper Notation 2.2, `Δ f(v) = ∑_{w ∼ v} a(w,v) (f(w) - f(v))`. For
functions of finite energy the sum converges absolutely
(`ConductanceGraph.absSummableAt_of_hasFiniteEnergy`). -/
noncomputable def graphLaplacian (G : ConductanceGraph V) (f : V → ℝ) (v : V) : ℝ :=
  ∑' y, G.lapTerm f v y

open Classical in
/-- The indicator function `𝟏_{v}` of a vertex, the test function of Paper (2.8). -/
noncomputable def vertexBump (v : V) : V → ℝ := Function.update 0 v 1

lemma vertexBump_same (v : V) : vertexBump v v = 1 := by
  classical simp [vertexBump]

lemma vertexBump_of_ne {v x : V} (h : x ≠ v) : vertexBump v x = 0 := by
  classical simp [vertexBump, h]

lemma vertexBump_eqOn_zero {v : V} (hv : v ∉ B) : EqOn (vertexBump v) 0 B := fun _ hx =>
  vertexBump_of_ne (ne_of_mem_of_not_mem hx hv)

lemma update_eq_add_smul_vertexBump (u : V → ℝ) (v : V) (t : ℝ) [DecidableEq V] :
    Function.update u v (u v + t) = u + t • vertexBump v := by
  funext x
  by_cases hx : x = v
  · subst hx
    simp [vertexBump_same]
  · simp [hx, vertexBump_of_ne hx]

lemma hasFiniteEnergy_vertexBump (v : V) : G.HasFiniteEnergy (vertexBump v) := by
  classical
  have h := (G.energy_update G.hasFiniteEnergy_zero
    (G.absSummableAt_of_hasFiniteEnergy G.hasFiniteEnergy_zero v) 1).1
  rw [update_eq_add_smul_vertexBump] at h
  simpa using h

/-- Expansion of the Dirichlet energy along a line. -/
lemma energy_add_smul {u s : V → ℝ} (hu : G.HasFiniteEnergy u) (hs : G.HasFiniteEnergy s) (t : ℝ) :
    G.Energy (u + t • s) = G.Energy u + 2 * t * G.dirichletForm u s + t ^ 2 * G.Energy s := by
  have hts : G.HasFiniteEnergy (t • s) := hs.smul t
  have hut := hu.add hts
  have h1 : G.dirichletForm u (u + t • s) = G.Energy u + t * G.dirichletForm u s := by
    rw [G.dirichletForm_comm, G.dirichletForm_add_left hu hts hu, G.dirichletForm_self,
      G.dirichletForm_smul_left, G.dirichletForm_comm s u]
  have h2 : G.dirichletForm s (u + t • s) = G.dirichletForm u s + t * G.Energy s := by
    rw [G.dirichletForm_comm, G.dirichletForm_add_left hu hts hs, G.dirichletForm_smul_left,
      G.dirichletForm_self]
  rw [← G.dirichletForm_self (u + t • s), G.dirichletForm_add_left hu hts hut,
    G.dirichletForm_smul_left, h1, h2]
  ring

/-- Testing with `𝟏_v`: `𝓓(u, 𝟏_v) = -Δ u(v)` (Paper (2.8)). -/
lemma dirichletForm_vertexBump {u : V → ℝ} (hu : G.HasFiniteEnergy u) (v : V) :
    G.dirichletForm u (vertexBump v) = -graphLaplacian G u v := by
  classical
  have hs := hasFiniteEnergy_vertexBump (G := G) v
  have hA := G.absSummableAt_of_hasFiniteEnergy hu v
  have h1 := (G.energy_update hu hA 1).2
  have h2 := (G.energy_update hu hA (-1)).2
  rw [update_eq_add_smul_vertexBump, energy_add_smul hu hs] at h1 h2
  simp only [graphLaplacian]
  linarith

/-- Summation by parts for finitely supported test functions, on a possibly infinite graph. -/
theorem dirichletForm_eq_neg_sum_of_finite_support {f g : V → ℝ} (hf : G.HasFiniteEnergy f)
    (s : Finset V) (hg : ∀ x ∉ s, g x = 0) :
    G.dirichletForm f g = -∑ v ∈ s, graphLaplacian G f v * g v := by
  classical
  have hdecomp : g = ∑ v ∈ s, g v • vertexBump v := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single x]
      · simp [vertexBump_same]
      · intro y _ hy
        simp [vertexBump_of_ne hy.symm]
      · exact fun h => (h hx).elim
    · rw [hg x hx]
      refine (Finset.sum_eq_zero fun y hy => ?_).symm
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      simp [vertexBump_of_ne hxy]
  have hgen : ∀ t : Finset V, G.HasFiniteEnergy (∑ v ∈ t, g v • vertexBump v) ∧
      G.dirichletForm f (∑ v ∈ t, g v • vertexBump v) =
        -∑ v ∈ t, graphLaplacian G f v * g v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using G.hasFiniteEnergy_zero, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty, G.dirichletForm_comm]
      have := G.dirichletForm_smul_left 0 f f
      simpa using this
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hb := (hasFiniteEnergy_vertexBump (G := G) a).smul (g a)
      refine ⟨hb.add ih.1, ?_⟩
      rw [G.dirichletForm_comm, G.dirichletForm_add_left hb ih.1 hf,
        G.dirichletForm_comm (∑ v ∈ t, g v • vertexBump v) f, ih.2, G.dirichletForm_smul_left,
        G.dirichletForm_comm, dirichletForm_vertexBump hf]
      ring
  conv_lhs => rw [hdecomp]
  exact (hgen s).2

lemma killedEnergy_vertexBump_lt_top (v : V) : killedEnergy G b B (vertexBump v) < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨hasFiniteEnergy_vertexBump v, ?_⟩
  refine summable_of_ne_finset_zero (s := {v}) fun x hx => ?_
  have hx' : x ≠ v := by simpa using hx
  by_cases hB : x ∈ Bᶜ <;> simp [hB, vertexBump_of_ne hx']

/-- `killedForm` tested with `𝟏_v`, `v ∉ B`, is the left side of Paper (2.7). -/
lemma killedForm_vertexBump {u : V → ℝ} (hu : G.HasFiniteEnergy u) {v : V} (hv : v ∉ B) :
    killedForm G b B u (vertexBump v) = -graphLaplacian G u v + b v * u v := by
  rw [killedForm, dirichletForm_vertexBump hu, tsum_eq_single v]
  · simp [hv, vertexBump_same]
  · intro x hx
    by_cases hB : x ∈ Bᶜ <;> simp [hB, vertexBump_of_ne hx]

/-- Paper Prop 2.3, (2.7): the minimiser satisfies `-Δ u + b u = 0` off the boundary. -/
theorem IsKilledMinimizer.neg_laplacian_add_eq_zero {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u)
    {v : V} (hv : v ∉ B) : -graphLaplacian G u v + b v * u v = 0 := by
  rw [← killedForm_vertexBump (hasFiniteEnergy_of_killedEnergy_lt_top hu.lt_top) hv]
  exact hu.killedForm_eq_zero (killedEnergy_vertexBump_lt_top v) (vertexBump_eqOn_zero hv)

/-- A function of finite energy vanishing on `B` and with `killedForm g g ≤ 0` vanishes. -/
theorem eq_zero_of_killedForm_self_nonpos (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {g : V → ℝ} (hg : killedEnergy G b B g < ⊤) (hg0 : EqOn g 0 B)
    (hle : killedForm G b B g g ≤ 0) : g = 0 := by
  rw [killedForm_self g hg] at hle
  have hz : killedEnergy G b B g = 0 := by
    have := (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle ENNReal.toReal_nonneg)
    exact this.resolve_right hg.ne
  funext x
  obtain ⟨C, hC⟩ := exists_ofReal_sq_le_killedEnergy (b := b) hG hB x
  have := hC g hg0
  rw [hz, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  have hsq : g x ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  simpa using hsq

/-! ### Termwise comparison of energies -/

/-- Monotonicity of the energy under a pointwise contraction of the gradients and of the values
off `B`. -/
lemma killedEnergy_le_of_contraction {f h : V → ℝ}
    (hgrad : ∀ x y, |h y - h x| ≤ |f y - f x|) (hval : ∀ v, v ∉ B → |h v| ≤ |f v|) :
    killedEnergy G b B h ≤ killedEnergy G b B f := by
  refine add_le_add ?_ ?_
  · refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ?_) _
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (G.c_nonneg _ _))
    exact sq_le_sq.2 (hgrad _ _)
  · refine ENNReal.tsum_le_tsum fun v => ?_
    by_cases hv : v ∈ B
    · simp [hv]
    · simp only [indicator_of_mem (mem_compl hv)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (b v).coe_nonneg)
      exact sq_le_sq.2 (hval v hv)

private lemma abs_min_sub_min_le (S a c : ℝ) : |min c S - min a S| ≤ |c - a| := by
  have := abs_min_sub_min_le_max c S a S
  simpa using this

/-- Paper Prop 2.4, the truncation step: if `S` is an upper bound of the boundary values and either
`S ≥ 0` or there is no killing off `B`, the minimiser is at most `S`. -/
theorem IsKilledMinimizer.le_of_forall_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {S : ℝ} (hS : ∀ x ∈ B, φ x ≤ S)
    (hS0 : 0 ≤ S ∨ ∀ v, v ∉ B → b v = 0) (v : V) : u v ≤ S := by
  set t : V → ℝ := fun x => min (u x) S with ht
  have htB : EqOn t φ B := fun x hx => by
    simp only [ht, hu.eqOn hx]
    exact min_eq_left (hS x hx)
  have hle : killedEnergy G b B t ≤ killedEnergy G b B u := by
    rcases hS0 with hS0 | hb
    · refine killedEnergy_le_of_contraction (fun x y => abs_min_sub_min_le S _ _) fun x _ => ?_
      rcases le_total (u x) S with h | h
      · simp [ht, h]
      · simp only [ht, min_eq_right h, abs_of_nonneg hS0]
        exact h.trans (le_abs_self _)
    · refine add_le_add ?_ ?_
      · refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ?_) _
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sq_le_sq.2 (abs_min_sub_min_le S _ _)) (G.c_nonneg _ _))
      · refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ B
        · simp [hx]
        · simp [hx, hb x hx]
  have htm : IsKilledMinimizer G b B φ t :=
    ⟨htB, hle.trans_lt hu.lt_top, fun f hf => hle.trans (hu.le f hf)⟩
  have heq := hu.unique hG hB htm
  have : u v = min (u v) S := congrFun heq v
  rw [this]
  exact min_le_right _ _

/-- The minimiser with data `-φ` is minus the minimiser with data `φ`. -/
theorem IsKilledMinimizer.neg {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) :
    IsKilledMinimizer G b B (-φ) (-u) := by
  have hneg : ∀ f : V → ℝ, killedEnergy G b B (-f) = killedEnergy G b B f := fun f => by
    rw [killedEnergy_eq_sqSum, killedEnergy_eq_sqSum, sqSum_neg]
  refine ⟨fun x hx => by simp [hu.eqOn hx], by rw [hneg]; exact hu.lt_top, fun f hf => ?_⟩
  rw [hneg, ← hneg f]
  exact hu.le _ fun x hx => by simp [hf hx]

/-- Lower bound of Paper Prop 2.4. -/
theorem IsKilledMinimizer.le_of_forall_ge (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {S : ℝ} (hS : ∀ x ∈ B, S ≤ φ x)
    (hS0 : S ≤ 0 ∨ ∀ v, v ∉ B → b v = 0) (v : V) : S ≤ u v := by
  have := hu.neg.le_of_forall_le hG hB (S := -S) (fun x hx => by simpa using hS x hx)
    (hS0.imp (fun h => by simpa using h) id) v
  simpa using this

/-- Paper Prop 2.4(a): `|u| ≤ M` for every bound `M` of `|φ|` on `B`. -/
theorem IsKilledMinimizer.abs_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty) {u : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) {M : ℝ} (hM : ∀ x ∈ B, |φ x| ≤ M) (v : V) : |u v| ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  refine _root_.abs_le.2 ⟨?_, ?_⟩
  · exact hu.le_of_forall_ge hG ⟨x₀, hx₀⟩ (fun x hx => (_root_.abs_le.1 (hM x hx)).1)
      (Or.inl (by linarith)) v
  · exact hu.le_of_forall_le hG ⟨x₀, hx₀⟩ (fun x hx => (_root_.abs_le.1 (hM x hx)).2) (Or.inl hM0) v

/-- Paper Prop 2.4(b), upper bound: `u ≤ max(0, S)` for every upper bound `S` of `φ` on `B`. -/
theorem IsKilledMinimizer.le_max_zero (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {S : ℝ} (hS : ∀ x ∈ B, φ x ≤ S) (v : V) :
    u v ≤ max 0 S :=
  hu.le_of_forall_le hG hB (fun x hx => (hS x hx).trans (le_max_right _ _))
    (Or.inl (le_max_left _ _)) v

/-- Paper Prop 2.4(b), lower bound: `min(0, S) ≤ u` for every lower bound `S` of `φ` on `B`. -/
theorem IsKilledMinimizer.min_zero_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) {S : ℝ} (hS : ∀ x ∈ B, S ≤ φ x) (v : V) :
    min 0 S ≤ u v :=
  hu.le_of_forall_ge hG hB (fun x hx => (min_le_right _ _).trans (hS x hx))
    (Or.inl (min_le_left _ _)) v

/-- Paper Prop 2.4(c): without killing off `B`, the minimiser lies between any bounds of `φ` on
`B`. -/
theorem IsKilledMinimizer.mem_Icc_of_no_killing (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {u : V → ℝ} (hu : IsKilledMinimizer G b B φ u) (hb : ∀ v, v ∉ B → b v = 0) {S T : ℝ}
    (hS : ∀ x ∈ B, S ≤ φ x) (hT : ∀ x ∈ B, φ x ≤ T) (v : V) : u v ∈ Icc S T :=
  ⟨hu.le_of_forall_ge hG hB hS (Or.inr hb) v, hu.le_of_forall_le hG hB hT (Or.inr hb) v⟩

/-! ### The comparison principle -/

private lemma min_max_sq_add_le (a a' c c' : ℝ) :
    (min c c' - min a a') ^ 2 + (max c c' - max a a') ^ 2 ≤ (c - a) ^ 2 + (c' - a') ^ 2 := by
  rcases le_total a a' with h | h <;> rcases le_total c c' with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] <;>
    nlinarith

/-- Submodularity of the energy: `E(f ∧ g) + E(f ∨ g) ≤ E(f) + E(g)`. -/
lemma killedEnergy_min_add_max_le (f g : V → ℝ) :
    killedEnergy G b B (fun x => min (f x) (g x)) + killedEnergy G b B (fun x => max (f x) (g x)) ≤
      killedEnergy G b B f + killedEnergy G b B g := by
  simp only [killedEnergy_eq_sqSum, sqSum]
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_add (sqSum_term_nonneg _ _ _ _) (sqSum_term_nonneg _ _ _ _),
    ← ENNReal.ofReal_add (sqSum_term_nonneg _ _ _ _) (sqSum_term_nonneg _ _ _ _), ← mul_add, ← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  rcases i with p | v
  · simpa only [killedFunctional_inl] using min_max_sq_add_le _ _ _ _
  · simp only [killedFunctional_inr]
    rcases le_total (f v) (g v) with h | h <;> simp [h, add_comm]

/-- The comparison principle: boundary values ordered on `B` give ordered minimisers. -/
theorem IsKilledMinimizer.le_of_boundary_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {φ₁ φ₂ u₁ u₂ : V → ℝ} (h₁ : IsKilledMinimizer G b B φ₁ u₁) (h₂ : IsKilledMinimizer G b B φ₂ u₂)
    (hle : ∀ x ∈ B, φ₁ x ≤ φ₂ x) (v : V) : u₁ v ≤ u₂ v := by
  set m : V → ℝ := fun x => min (u₁ x) (u₂ x)
  set M : V → ℝ := fun x => max (u₁ x) (u₂ x)
  have hm : EqOn m φ₁ B := fun x hx => by
    simp only [m, h₁.eqOn hx, h₂.eqOn hx]
    exact min_eq_left (hle x hx)
  have hM : EqOn M φ₂ B := fun x hx => by
    simp only [M, h₁.eqOn hx, h₂.eqOn hx]
    exact max_eq_right (hle x hx)
  have hsub : killedEnergy G b B m + killedEnergy G b B M ≤
      killedEnergy G b B u₁ + killedEnergy G b B u₂ := killedEnergy_min_add_max_le u₁ u₂
  have hMge := h₂.le M hM
  have hmle : killedEnergy G b B m ≤ killedEnergy G b B u₁ := by
    have h : killedEnergy G b B m + killedEnergy G b B u₂ ≤
        killedEnergy G b B u₁ + killedEnergy G b B u₂ := by
      refine le_trans ?_ hsub
      gcongr
    exact (ENNReal.add_le_add_iff_right h₂.lt_top.ne).1 h
  have hmm : IsKilledMinimizer G b B φ₁ m :=
    ⟨hm, hmle.trans_lt h₁.lt_top, fun f hf => hmle.trans (h₁.le f hf)⟩
  have heq := h₁.unique hG hB hmm
  have : u₁ v = min (u₁ v) (u₂ v) := congrFun heq v
  rw [this]
  exact min_le_right _ _

/-- Stability in the boundary data: minimisers differ at most as much as the boundary data. -/
theorem IsKilledMinimizer.abs_sub_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty)
    {φ₁ φ₂ u₁ u₂ : V → ℝ} (h₁ : IsKilledMinimizer G b B φ₁ u₁) (h₂ : IsKilledMinimizer G b B φ₂ u₂)
    {M : ℝ} (hM : ∀ x ∈ B, |φ₁ x - φ₂ x| ≤ M) (v : V) : |u₁ v - u₂ v| ≤ M := by
  have hsub : IsKilledMinimizer G b B (φ₁ - φ₂) (u₁ - u₂) := by
    refine isKilledMinimizer_of_killedForm_eq_zero (fun x hx => by simp [h₁.eqOn hx, h₂.eqOn hx]) ?_
      fun g hg hg0 => ?_
    · rw [killedEnergy_eq_sqSum] at *
      have h1 := h₁.lt_top
      have h2 := h₂.lt_top
      rw [killedEnergy_eq_sqSum] at h1 h2
      exact sqSum_sub_lt_top _ _ h1 h2
    · have h1 := h₁.lt_top
      have h2 := h₂.lt_top
      have h1' := h1
      have h2' := h2
      have hg' := hg
      rw [killedEnergy_eq_sqSum] at h1' h2' hg'
      have h12 := sqSum_sub_lt_top _ _ h1' h2'
      rw [← sqForm_eq_killedForm (by rwa [killedEnergy_eq_sqSum]) hg, sqForm_sub_left _ _ h1' h2' hg',
        sqForm_eq_killedForm h1 hg, sqForm_eq_killedForm h2 hg, h₁.killedForm_eq_zero hg hg0,
        h₂.killedForm_eq_zero hg hg0, sub_zero]
  simpa using hsub.abs_le hG hB hM v

end ParameterizedWalk
