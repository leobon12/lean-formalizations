import ParameterizedWalk.Discrete.FinitePoisson

/-!
# Weak comparison and the barrier bound (Paper Lemma 3.H; blueprint Lemma 5.B)

* `touchingGraph G A`: the edges of `G` with an endpoint in `A` (the edge set `Ē[A]`);
* `le_of_killedForm_le`: the weak comparison principle, the common core of blueprint Lemmas 3.H, 5.B and
  4.D(d);
* `IsKilledMinimizer.one_sub_div_le_barrier`: Paper Lemma 3.H, (3.A4), analytically: the barrier is an
  arbitrary non-negative weak supersolution `Θ` of `-Δ Θ ≥ b` on `A`. The geometry of the tiling enters
  only through this hypothesis, discharged for `Θ(v) = (R² - ‖v - x‖²)/d` by Paper Lemma 3.G;
* `IsKilledMinimizer.one_sub_div_le_barrier_of_finite`: the supersolution hypothesis in strong form,
  for finite `A`.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ : V → ℝ}

/-! ### Weak comparison -/

/-- The positive part has smaller energy. -/
lemma killedEnergy_posPart_lt_top {h : V → ℝ} (hh : killedEnergy G b B h < ⊤) :
    killedEnergy G b B (fun x => max (h x) 0) < ⊤ :=
  (killedEnergy_le_of_contraction (fun x y => by
    have := abs_max_sub_max_le_max (h y) 0 (h x) 0
    simpa using this) (fun v _ => by
      rcases le_total (h v) 0 with hv | hv
      · simp [hv]
      · simp [hv, abs_of_nonneg hv])).trans_lt hh

/-- `∇h ∇h₊ ≥ |∇h₊|²` and `h h₊ = h₊²`: the positive part in the killed form. -/
lemma killedForm_posPart_le {h : V → ℝ} (hh : killedEnergy G b B h < ⊤) :
    killedForm G b B (fun x => max (h x) 0) (fun x => max (h x) 0) ≤
      killedForm G b B h fun x => max (h x) 0 := by
  have hψ := killedEnergy_posPart_lt_top hh
  have hd := dirichletForm_posPart_le (hasFiniteEnergy_of_killedEnergy_lt_top hh)
  have hk : ∑' v, Bᶜ.indicator (fun v => (b v : ℝ) * (max (h v) 0 * max (h v) 0)) v ≤
      ∑' v, Bᶜ.indicator (fun v => (b v : ℝ) * (h v * max (h v) 0)) v := by
    have hψk := (ENNReal.add_lt_top.1 hψ).2
    have hhk := (ENNReal.add_lt_top.1 hh).2
    refine (summable_killing_mul hψk hψk).tsum_le_tsum (fun v => ?_) (summable_killing_mul hhk hψk)
    by_cases hv : v ∈ Bᶜ
    · simp only [indicator_of_mem hv]
      refine le_of_eq ?_
      rcases le_total (h v) 0 with h0 | h0 <;> simp [h0]
    · simp [hv]
  exact add_le_add hd hk

/-- The weak comparison principle on a connected graph with non-empty boundary `B`: if `z ≤ Θ` on
`B`, `z - Θ` is bounded above and `𝓔(z, ψ) ≤ 𝓔(Θ, ψ)` for every bounded `ψ ≥ 0` of finite energy
vanishing on `B`, then `z ≤ Θ` (blueprint Lemma 5.B, Lemma 4.D(d)). -/
theorem le_of_killedForm_le (hG : G.toSimpleGraph.Connected) (hB : B.Nonempty) {z Θ : V → ℝ}
    (hz : killedEnergy G b B z < ⊤) (hΘ : killedEnergy G b B Θ < ⊤) (hbd : ∃ C, ∀ x, z x - Θ x ≤ C)
    (hle : ∀ x ∈ B, z x ≤ Θ x)
    (hform : ∀ ψ : V → ℝ, (∀ x, 0 ≤ ψ x) → (∃ C, ∀ x, ψ x ≤ C) → EqOn ψ 0 B →
      killedEnergy G b B ψ < ⊤ → killedForm G b B z ψ ≤ killedForm G b B Θ ψ) (v : V) :
    z v ≤ Θ v := by
  have hz' := killedEnergy_eq_sqSum G b B z ▸ hz
  have hΘ' := killedEnergy_eq_sqSum G b B Θ ▸ hΘ
  have hh : killedEnergy G b B (z - Θ) < ⊤ := by
    rw [killedEnergy_eq_sqSum]
    exact sqSum_sub_lt_top _ _ hz' hΘ'
  set ψ : V → ℝ := fun x => max ((z - Θ) x) 0 with hψdef
  have hψ : killedEnergy G b B ψ < ⊤ := killedEnergy_posPart_lt_top hh
  have hψ' := killedEnergy_eq_sqSum G b B ψ ▸ hψ
  have hψ0 : EqOn ψ 0 B := fun x hx => by
    simp only [hψdef, Pi.sub_apply, Pi.zero_apply]
    exact max_eq_right (by linarith [hle x hx])
  obtain ⟨C, hC⟩ := hbd
  have hψC : ∀ x, ψ x ≤ max C 0 := fun x => max_le_max_right 0 (hC x)
  have h1 := killedForm_posPart_le hh
  have h2 : killedForm G b B (z - Θ) ψ = killedForm G b B z ψ - killedForm G b B Θ ψ := by
    rw [← sqForm_eq_killedForm hh hψ, ← sqForm_eq_killedForm hz hψ, ← sqForm_eq_killedForm hΘ hψ]
    exact sqForm_sub_left _ _ hz' hΘ' hψ'
  have h3 := hform ψ (fun x => le_max_right _ _) ⟨_, hψC⟩ hψ0 hψ
  have hnp : killedForm G b B ψ ψ ≤ 0 := by
    have h1' : killedForm G b B ψ ψ ≤ killedForm G b B (z - Θ) ψ := h1
    rw [h2] at h1'
    linarith
  have hzero := eq_zero_of_killedForm_self_nonpos hG hB hψ hψ0 hnp
  have hv : max ((z - Θ) v) 0 = 0 := congrFun hzero v
  have := max_eq_right_iff.1 hv
  simp only [Pi.sub_apply] at this
  linarith

/-! ### The edges touching a set -/

open Classical in
/-- The conductance graph with the edges of `G` having an endpoint in `A` (the edge set `Ē[A]` of
Paper (1.3)); vertices off the closure `B₁A` become isolated. -/
noncomputable def touchingGraph (G : ConductanceGraph V) (A : Set V) : ConductanceGraph V where
  c x y := if x ∈ A ∨ y ∈ A then G.c x y else 0
  c_symm x y := by
    simp only [or_comm (a := x ∈ A), G.c_symm x y]
  c_nonneg x y := by
    split_ifs
    · exact G.c_nonneg x y
    · exact le_rfl
  c_self x := by
    split_ifs
    · exact G.c_self x
    · rfl
  summable_c x := by
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) (G.summable_c x)
    · split_ifs
      · exact G.c_nonneg x y
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact G.c_nonneg x y

lemma touchingGraph_c_of_mem {A : Set V} {x y : V} (h : x ∈ A ∨ y ∈ A) :
    (touchingGraph G A).c x y = G.c x y := by
  simp [touchingGraph, h]

lemma touchingGraph_c_of_not_mem {A : Set V} {x y : V} (h : ¬(x ∈ A ∨ y ∈ A)) :
    (touchingGraph G A).c x y = 0 := by
  simp [touchingGraph, h]

lemma touchingGraph_c_le (A : Set V) (x y : V) : (touchingGraph G A).c x y ≤ G.c x y := by
  by_cases h : x ∈ A ∨ y ∈ A
  · exact (touchingGraph_c_of_mem h).le
  · rw [touchingGraph_c_of_not_mem h]
    exact G.c_nonneg x y

lemma hasFiniteEnergy_touchingGraph {A : Set V} {f : V → ℝ} (hf : G.HasFiniteEnergy f) :
    (touchingGraph G A).HasFiniteEnergy f := by
  refine Summable.of_nonneg_of_le (ConductanceGraph.gradSq_nonneg _ f) (fun p => ?_) hf
  exact mul_le_mul_of_nonneg_right (touchingGraph_c_le A _ _) (sq_nonneg _)

/-- For `ψ` vanishing off `A`, the gradient of `ψ` lives on the edges touching `A`. -/
lemma gradSq_touchingGraph_of_eqOn {A : Set V} {ψ : V → ℝ} (hψ : EqOn ψ 0 Aᶜ) (p : V × V) :
    (touchingGraph G A).gradSq ψ p = G.gradSq ψ p := by
  simp only [ConductanceGraph.gradSq]
  by_cases h : p.1 ∈ A ∨ p.2 ∈ A
  · rw [touchingGraph_c_of_mem h]
  · rw [not_or] at h
    have h1 : ψ p.1 = 0 := hψ h.1
    have h2 : ψ p.2 = 0 := hψ h.2
    simp [h1, h2]

/-- For `ψ` vanishing off `A`, the Dirichlet forms of `G` and `touchingGraph G A` coincide. -/
lemma dirichletForm_touchingGraph {A : Set V} {ψ : V → ℝ} (hψ : EqOn ψ 0 Aᶜ) (f : V → ℝ) :
    (touchingGraph G A).dirichletForm f ψ = G.dirichletForm f ψ := by
  simp only [ConductanceGraph.dirichletForm, ConductanceGraph.gradProd]
  congr 1
  refine tsum_congr fun p => ?_
  by_cases h : p.1 ∈ A ∨ p.2 ∈ A
  · rw [touchingGraph_c_of_mem h]
  · rw [not_or] at h
    have h1 : ψ p.1 = 0 := hψ h.1
    have h2 : ψ p.2 = 0 := hψ h.2
    simp [h1, h2]

/-- The Laplacian at a vertex of `A` only sees the edges touching `A`. -/
lemma graphLaplacian_touchingGraph {A : Set V} {v : V} (hv : v ∈ A) (f : V → ℝ) :
    graphLaplacian (touchingGraph G A) f v = graphLaplacian G f v := by
  simp only [graphLaplacian, ConductanceGraph.lapTerm]
  exact tsum_congr fun y => by rw [touchingGraph_c_of_mem (Or.inl hv)]

/-! ### Paper Lemma 3.H -/

/-- Paper Lemma 3.H, analytic form. Let `G` be connected, `A` a set with `Aᶜ ≠ ∅`, `b ≥ 0` summable on
`A`, `lam > 0`, and `u` the minimiser of `∑_e a(e) |∇f(e)|² + lam ∑_{v ∈ A} b(v) f(v)²` among `f = 1`
off `A` (the paper's killing term on `Aᶜ` is a constant). Let `Θ` be non-negative on `B₁A`, of finite
energy on the edges touching `A`, and a weak supersolution of `-Δ Θ ≥ b` on `A` tested with the bounded
non-negative `ψ` of finite energy vanishing off `A` (for the tiling barrier this is Paper (3.A6), from
Lemma 3.G). Then `(1 - u)/lam ≤ Θ` on `B₁A`, which is (3.A4). -/
theorem IsKilledMinimizer.one_sub_div_le_barrier (hG : G.toSimpleGraph.Connected) {A : Set V}
    (hA : Aᶜ.Nonempty) {κ : V → ℝ≥0} (hκ : Summable (A.indicator fun v => (κ v : ℝ)))
    {lam : ℝ≥0} (hlam : 0 < lam) {u : V → ℝ}
    (hu : IsKilledMinimizer G (fun v => lam * κ v) Aᶜ 1 u) {Θ : V → ℝ}
    (hΘ0 : ∀ v, (v ∈ A ∨ ∃ w ∈ A, G.Adj v w) → 0 ≤ Θ v)
    (hΘE : (touchingGraph G A).HasFiniteEnergy Θ)
    (hΘsup : ∀ ψ : V → ℝ, (∀ x, 0 ≤ ψ x) → (∃ C, ∀ x, ψ x ≤ C) → EqOn ψ 0 Aᶜ →
      G.HasFiniteEnergy ψ →
        ∑' v, (κ v : ℝ) * ψ v ≤ (touchingGraph G A).dirichletForm Θ ψ)
    {v : V} (hv : v ∈ A ∨ ∃ w ∈ A, G.Adj v w) : (1 - u v) / lam ≤ Θ v := by
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x => by
    have hle : u x ≤ 1 := hu.le_of_forall_le hG hA (S := 1) (fun _ _ => le_rfl)
      (Or.inl zero_le_one) x
    have hge : 0 ≤ u x := hu.le_of_forall_ge hG hA (S := 0) (fun _ _ => zero_le_one)
      (Or.inl le_rfl) x
    exact ⟨hge, hle⟩
  set T := touchingGraph G A with hT
  have huE : G.HasFiniteEnergy u := hasFiniteEnergy_of_killedEnergy_lt_top hu.lt_top
  -- the positive-part barrier, modified off `B₁A` so that it is non-negative everywhere
  set Θ' : V → ℝ := fun x => max (Θ x) 0 with hΘ'
  have hΘ'nn : ∀ x, 0 ≤ Θ' x := fun x => le_max_right _ _
  have hΘ'eq : ∀ x, (x ∈ A ∨ ∃ w ∈ A, G.Adj x w) → Θ' x = Θ x := fun x hx =>
    max_eq_left (hΘ0 x hx)
  have hedge : ∀ p : V × V, T.c p.1 p.2 ≠ 0 → Θ' p.1 = Θ p.1 ∧ Θ' p.2 = Θ p.2 := by
    intro p hp
    have htouch : p.1 ∈ A ∨ p.2 ∈ A := by
      by_contra h
      exact hp (touchingGraph_c_of_not_mem h)
    have hc : 0 < G.c p.1 p.2 := by
      rw [touchingGraph_c_of_mem htouch] at hp
      exact lt_of_le_of_ne (G.c_nonneg _ _) hp.symm
    constructor
    · refine hΘ'eq _ ?_
      rcases htouch with h | h
      · exact Or.inl h
      · exact Or.inr ⟨p.2, h, hc⟩
    · refine hΘ'eq _ ?_
      rcases htouch with h | h
      · exact Or.inr ⟨p.1, h, by simpa [ConductanceGraph.Adj, G.c_symm] using hc⟩
      · exact Or.inl h
  have hΘ'E : T.HasFiniteEnergy Θ' := by
    refine hΘE.congr fun p => ?_
    simp only [ConductanceGraph.gradSq]
    by_cases hc : T.c p.1 p.2 = 0
    · simp [hc]
    · rw [(hedge p hc).1, (hedge p hc).2]
  have hform' : ∀ ψ : V → ℝ, T.dirichletForm Θ' ψ = T.dirichletForm Θ ψ := by
    intro ψ
    simp only [ConductanceGraph.dirichletForm, ConductanceGraph.gradProd]
    congr 1
    refine tsum_congr fun p => ?_
    by_cases hc : T.c p.1 p.2 = 0
    · simp [hc]
    · rw [(hedge p hc).1, (hedge p hc).2]
  -- `z = (1 - u) / lam`
  set z : V → ℝ := (1 / (lam : ℝ)) • ((fun _ => (1 : ℝ)) - u) with hz
  have hzval : ∀ x, z x = (1 - u x) / lam := fun x => by
    simp only [hz, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hzE : G.HasFiniteEnergy z := ((G.hasFiniteEnergy_const 1).sub huE).smul _
  have hzT : T.HasFiniteEnergy z := hasFiniteEnergy_touchingGraph hzE
  have hzoff : ∀ x, x ∉ A → z x = 0 := fun x hx => by
    have : u x = 1 := hu.eqOn hx
    rw [hzval, this]
    simp
  -- the test function
  set ψ : V → ℝ := fun x => max ((z - Θ') x) 0 with hψdef
  have hψnn : ∀ x, 0 ≤ ψ x := fun x => le_max_right _ _
  have hψ0 : EqOn ψ 0 Aᶜ := fun x hx => by
    simp only [hψdef, Pi.sub_apply, Pi.zero_apply, hzoff x hx]
    exact max_eq_right (by linarith [hΘ'nn x])
  have hψC : ∀ x, ψ x ≤ 1 / lam := fun x => by
    refine max_le ?_ (by positivity)
    simp only [Pi.sub_apply, hzval]
    have h1 := (hu01 x).1
    have h2 := hΘ'nn x
    have : (1 - u x) / lam ≤ 1 / lam := by
      gcongr
      linarith
    linarith
  have hhT : T.HasFiniteEnergy (z - Θ') := hzT.sub hΘ'E
  have hψT : T.HasFiniteEnergy ψ := hasFiniteEnergy_posPart hhT
  have hψG : G.HasFiniteEnergy ψ :=
    hψT.congr fun p => gradSq_touchingGraph_of_eqOn hψ0 p
  -- the sum `∑ κ ψ`
  have hsκψ : Summable fun x => (κ x : ℝ) * ψ x := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (κ x).coe_nonneg (hψnn x)) (fun x => ?_)
      (hκ.mul_right (1 / (lam : ℝ)))
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (hψC x) (κ x).coe_nonneg
    · have : ψ x = 0 := hψ0 hx
      simp [this, hx]
  have hsκuψ : Summable fun x => (κ x : ℝ) * (u x * ψ x) := by
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) hsκψ
    · exact mul_nonneg (κ x).coe_nonneg (mul_nonneg (hu01 x).1 (hψnn x))
    · refine mul_le_mul_of_nonneg_left ?_ (κ x).coe_nonneg
      nlinarith [hψnn x, (hu01 x).2]
  -- the Euler–Lagrange equation tested with `ψ`
  have hψkill : killedEnergy G (fun v => lam * κ v) Aᶜ ψ < ⊤ := by
    refine killedEnergy_lt_top_iff.2 ⟨hψG, ?_⟩
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_)
      ((hκ.mul_left (lam : ℝ)).mul_right ((1 / (lam : ℝ)) ^ 2))
    · exact indicator_nonneg (fun y _ => by positivity) x
    · by_cases hx : x ∈ A
      · simp only [compl_compl, indicator_of_mem hx]
        have h1 : ψ x ^ 2 ≤ (1 / (lam : ℝ)) ^ 2 := pow_le_pow_left₀ (hψnn x) (hψC x) 2
        simpa using mul_le_mul_of_nonneg_left h1
          (mul_nonneg hlamR.le (κ x).coe_nonneg)
      · have : ψ x = 0 := hψ0 hx
        simp [hx]
  have hEL := hu.killedForm_eq_zero hψkill hψ0
  have hkillsum : ∑' x, (Aᶜ)ᶜ.indicator
      (fun x => (((lam * κ x : ℝ≥0) : ℝ)) * (u x * ψ x)) x =
        lam * ∑' x, (κ x : ℝ) * (u x * ψ x) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [compl_compl, indicator_of_mem hx, NNReal.coe_mul]
      ring
    · have : ψ x = 0 := hψ0 hx
      simp [this]
  have hformu : G.dirichletForm u ψ = -(lam * ∑' x, (κ x : ℝ) * (u x * ψ x)) := by
    rw [killedForm, hkillsum] at hEL
    linarith
  have hformz : G.dirichletForm z ψ = ∑' x, (κ x : ℝ) * (u x * ψ x) := by
    have hc : G.dirichletForm (fun _ => (1 : ℝ)) ψ = 0 := by
      simp [ConductanceGraph.dirichletForm, ConductanceGraph.gradProd]
    rw [hz, G.dirichletForm_smul_left, sub_eq_add_neg,
      G.dirichletForm_add_left (G.hasFiniteEnergy_const 1) huE.neg hψG]
    have hn : G.dirichletForm (-u) ψ = -G.dirichletForm u ψ := by
      have := G.dirichletForm_smul_left (-1) u ψ
      simpa using this
    rw [hn, hc, hformu]
    field_simp
    ring
  -- comparison
  have hsup := hΘsup ψ hψnn ⟨_, hψC⟩ hψ0 hψG
  have hle : G.dirichletForm z ψ ≤ T.dirichletForm Θ' ψ := by
    rw [hform' ψ, hformz]
    refine le_trans ?_ hsup
    refine hsκuψ.tsum_le_tsum (fun x => ?_) hsκψ
    refine mul_le_mul_of_nonneg_left ?_ (κ x).coe_nonneg
    nlinarith [hψnn x, (hu01 x).2]
  have hdiff : T.dirichletForm (z - Θ') ψ = G.dirichletForm z ψ - T.dirichletForm Θ' ψ := by
    rw [sub_eq_add_neg, T.dirichletForm_add_left hzT hΘ'E.neg hψT,
      dirichletForm_touchingGraph hψ0]
    have := T.dirichletForm_smul_left (-1) Θ' ψ
    have hn : T.dirichletForm (-Θ') ψ = -T.dirichletForm Θ' ψ := by simpa using this
    rw [hn]
    ring
  have hpos := dirichletForm_posPart_le hhT
  have hnp : G.dirichletForm ψ ψ ≤ 0 := by
    have h1 : T.dirichletForm ψ ψ ≤ 0 := by
      refine le_trans hpos ?_
      rw [hdiff]
      linarith
    rwa [dirichletForm_touchingGraph hψ0] at h1
  have hzero := eq_zero_of_dirichletForm_self_nonpos hG hA hψG hψ0 hnp
  have hvψ : max ((z - Θ') v) 0 = 0 := congrFun hzero v
  have hfin := max_eq_right_iff.1 hvψ
  simp only [Pi.sub_apply, hzval] at hfin
  rw [hΘ'eq v hv] at hfin
  linarith

/-- Paper Lemma 3.H with the supersolution hypothesis in strong form, for finite `A`. -/
theorem IsKilledMinimizer.one_sub_div_le_barrier_of_finite (hG : G.toSimpleGraph.Connected)
    {A : Set V} (hAfin : A.Finite) (hA : Aᶜ.Nonempty) {κ : V → ℝ≥0} {lam : ℝ≥0} (hlam : 0 < lam)
    {u : V → ℝ} (hu : IsKilledMinimizer G (fun v => lam * κ v) Aᶜ 1 u) {Θ : V → ℝ}
    (hΘ0 : ∀ v, (v ∈ A ∨ ∃ w ∈ A, G.Adj v w) → 0 ≤ Θ v)
    (hΘE : (touchingGraph G A).HasFiniteEnergy Θ)
    (hΘsup : ∀ v ∈ A, (κ v : ℝ) ≤ -graphLaplacian G Θ v)
    {v : V} (hv : v ∈ A ∨ ∃ w ∈ A, G.Adj v w) : (1 - u v) / lam ≤ Θ v := by
  have hκ : Summable (A.indicator fun v => (κ v : ℝ)) :=
    summable_of_ne_finset_zero (s := hAfin.toFinset) fun x hx => by
      have hxA : x ∉ A := by simpa using hx
      simp [hxA]
  refine hu.one_sub_div_le_barrier hG hA hκ hlam hΘ0 hΘE (fun ψ hψ _ hψ0 _ => ?_) hv
  classical
  have hs : ∀ x ∉ hAfin.toFinset, ψ x = 0 := fun x hx => hψ0 (by simpa using hx)
  rw [dirichletForm_eq_neg_sum_of_finite_support hΘE hAfin.toFinset hs,
    tsum_eq_sum (s := hAfin.toFinset) (fun x hx => by simp [hs x hx]), ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hxA : x ∈ A := by simpa using hx
  rw [graphLaplacian_touchingGraph hxA, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (hΘsup x hxA) (hψ x)

end ParameterizedWalk
