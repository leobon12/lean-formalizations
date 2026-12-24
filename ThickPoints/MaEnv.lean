import ThickPoints.MaGauss
import ThickPoints.MaPath

/-!
# Step H7, part 3: the bands as independent stationary environments, and the law of the values seen from the walk

`env h i ω = (Z_i(·, ω), g_i(·, ω)) ∈ C(ℝ^d, ℝ × ℝ^m)`. They are independent and stationary (`indep_env`, `stat_env`). By H5 (`Hd.walk_nat`)
the sum of the bands at the last position of the walk has the law of `∑_{i<n} Z_i(j w_i)`, with `w_i` the displacement made of the
gradients at `0` (`walk_law`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Ma
open RT7 (lin ell phi walk BandSystem)

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ σ M : ℝ}
  {Z : ℕ → Space d → Ω → ℝ} {g : ℕ → Space d → Ω → Space m}

/-- The band and its gradient as a random continuous function. -/
def env (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (ω : Ω) : C(Space d, ℝ × Space m) :=
  ⟨fun x => (Z i x ω, g i x ω), (h.contZ i ω).prodMk (h.contG i ω)⟩

@[simp] lemma env_apply (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (ω : Ω) (x : Space d) : env h i ω x = (Z i x ω, g i x ω) := rfl

lemma measurable_env (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) : Measurable (env h i) :=
  ContinuousMap.measurable_iff_eval.2 fun x => (h.measZ i x).prodMk (h.measG i x)

/-- The function `x ↦ (Z(x), g(x))` read off from the values `s Z(x) + ⟨t, g(x)⟩`. -/
def dec (u : Space d × ℝ × Space m → ℝ) (x : Space d) : ℝ × Space m :=
  (u (x, 1, 0), WithLp.toLp 2 fun k => u (x, 0, EuclideanSpace.single k 1))

lemma measurable_dec : Measurable (dec : (Space d × ℝ × Space m → ℝ) → Space d → ℝ × Space m) := by
  refine measurable_pi_iff.2 fun x => (measurable_pi_apply _).prodMk ?_
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)

omit [MeasurableSpace Ω] in
lemma dec_lin (i : ℕ) (f : Space d → Space d) (ω : Ω) :
    dec (fun q : Space d × ℝ × Space m => lin Z g (i, f q.1, q.2) ω) = fun x => (Z i (f x) ω, g i (f x) ω) := by
  funext x
  refine Prod.ext (by simp [dec, lin]) ?_
  ext k
  simp [dec, lin, EuclideanSpace.inner_single_left]

lemma measurable_lin (h : BandSystem P j J ℓ₀ σ M Z g) (p : ℕ × Space d × ℝ × Space m) : Measurable (lin Z g p) := by
  unfold lin
  exact ((h.measZ _ _).const_mul _).add ((h.measG _ _).const_inner)

theorem indep_env (h : BandSystem P j J ℓ₀ σ M Z g) : iIndepFun (env h) P := by
  have h1 : iIndepFun (fun i ω (q : Space d × ℝ × Space m) => lin Z g (i, q) ω) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ => Space d × ℝ × Space m)
      (X := fun i q => lin Z g (i, q)) ?_ (fun i q => (measurable_lin h _).aemeasurable) ?_
    · exact h.gauss.comp_right fun p : (_ : ℕ) × (Space d × ℝ × Space m) => (p.1, p.2)
    · rintro i i' hi ⟨x, s, t⟩ ⟨x', s', t'⟩
      exact h.uncorr i i' hi x x' s s' t t'
  have h2 := h1.comp (fun _ => dec) fun _ => measurable_dec
  rw [iIndepFun_iff_iIndep] at h2 ⊢
  convert h2 using 2 with i
  rw [show ContinuousMap.measurableSpace = _ from Hd.borel_eq_comap, MeasurableSpace.comap_comp]
  congr 1
  funext ω
  exact (dec_lin (Z := Z) (g := g) i id ω).symm

theorem stat_env (h : BandSystem P j J ℓ₀ σ M Z g) (i : ℕ) (z : Space d) :
    (P.map (env h i)).map (Hd.shift z) = P.map (env h i) := by
  have h1 : P.map (fun ω (q : Space d × ℝ × Space m) => lin Z g (i, z + q.1, q.2) ω) =
      P.map (fun ω (q : Space d × ℝ × Space m) => lin Z g (i, id q.1, q.2) ω) := by
    refine map_eq_of_gaussian (X := fun q : Space d × ℝ × Space m => lin Z g (i, z + q.1, q.2))
      (Y := fun q : Space d × ℝ × Space m => lin Z g (i, id q.1, q.2))
      (h.gauss.comp_right fun q : Space d × ℝ × Space m => (i, z + q.1, q.2))
      (h.gauss.comp_right fun q : Space d × ℝ × Space m => (i, id q.1, q.2)) (fun q => measurable_lin h _)
      (fun q => measurable_lin h _) (fun q => ?_) ?_
    · rw [h.mean, h.mean]
    · rintro ⟨x, s, t⟩ ⟨x', s', t'⟩
      simp only [add_comm z]
      exact h.stat i x x' z s s' t t'
  have h2 := congrArg (Measure.map dec) h1
  rw [Measure.map_map measurable_dec (measurable_pi_iff.2 fun q => measurable_lin h _),
    Measure.map_map measurable_dec (measurable_pi_iff.2 fun q => measurable_lin h _)] at h2
  have hz : Measurable (Hd.shift z : C(Space d, ℝ × Space m) → _) := Hd.measurable_shift.comp measurable_prodMk_left
  refine Hd.measure_ext ?_
  rw [Measure.map_map hz (measurable_env h i), Measure.map_map Hd.measurable_coe (hz.comp (measurable_env h i)),
    Measure.map_map Hd.measurable_coe (measurable_env h i)]
  convert h2 using 2
  · funext ω; exact (dec_lin (Z := Z) (g := g) i (fun x => z + x) ω).symm
  · funext ω; exact (dec_lin (Z := Z) (g := g) i id ω).symm

variable [IsProbabilityMeasure P]

/-- **The law of the bands at the last position of the walk.** -/
theorem walk_law (h : BandSystem P j J ℓ₀ σ M Z g) (θ : ℝ) (x₀ : Space d) {n N : ℕ} (hn : n ≤ N) (c : ℝ) :
    P {ω | ∑ i ∈ Finset.range n, Z i (walk j J ℓ₀ θ g x₀ ω N) ω ≤ c} =
      P {ω | ∑ i ∈ Finset.range n, Z i (j (later J ℓ₀ θ N i fun l => g l 0 ω)) ω ≤ c} := by
  let s : ℕ → ℝ × Space m → Space d := fun i p => (θ * ell J ℓ₀ i) • j (phi ((√m)⁻¹ • p.2))
  have hs : ∀ i, Measurable (s i) := fun i =>
    ((j.continuous.comp (continuous_phi.comp (continuous_snd.fun_const_smul (√m)⁻¹))).fun_const_smul (θ * ell J ℓ₀ i)).measurable
  let x : ℕ → Ω → Space d := fun i ω => walk j J ℓ₀ θ g x₀ ω i
  have hstep : ∀ i ω, x (i + 1) ω = x i ω + s i (env h i ω (x i ω)) := fun i ω => rfl
  obtain ⟨hm, -, -, hlaw⟩ := Hd.walk_nat (measurable_env h) (indep_env h) (stat_env h) x₀ hs (x := x) (fun ω => rfl) hstep
  let Φ : (ℕ → C(Space d, ℝ × Space m)) → ℝ := fun e => ∑ i ∈ Finset.range n, (e i (∑ l ∈ Finset.Ico i N, s l (e l 0))).1
  have hΦ : Measurable Φ := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun e : ℕ → C(Space d, ℝ × Space m) => ∑ l ∈ Finset.Ico i N, s l (e l 0) :=
      Finset.measurable_sum _ fun l _ => (hs l).comp ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply l))
    have h2 : Measurable fun e : ℕ → C(Space d, ℝ × Space m) => e i (∑ l ∈ Finset.Ico i N, s l (e l 0)) :=
      Hd.measurable_evalAt.comp (h1.prodMk (measurable_pi_apply i))
    exact h2.fst
  have hS : MeasurableSet {e | Φ e ≤ c} := measurableSet_le hΦ measurable_const
  have h1 := congrArg (fun μ => μ {e | Φ e ≤ c}) hlaw
  rw [Measure.map_apply (measurable_pi_iff.2 hm) hS, Measure.map_apply (measurable_pi_iff.2 (measurable_env h)) hS] at h1
  have hsum : ∀ ω i k, x (i + k) ω = x i ω + ∑ l ∈ Finset.Ico i (i + k), s l (Hd.shift (x l ω) (env h l ω) 0) := by
    intro ω i k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc i k 1, Finset.sum_Ico_succ_top (by omega), ← add_assoc, ← ih, hstep]; simp
  convert h1 using 2
  · ext ω
    simp only [mem_ofPred_eq, mem_preimage, Φ]
    refine Eq.to_iff (congrArg (· ≤ c) (Finset.sum_congr rfl fun i hi => ?_))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Finset.mem_range.1 hi).le.trans hn)
    rw [Hd.shift_apply, ← hsum]; rfl
  · ext ω
    simp only [mem_ofPred_eq, mem_preimage, Φ]
    refine Eq.to_iff (congrArg (· ≤ c) (Finset.sum_congr rfl fun i _ => ?_))
    simp only [later, map_sum, map_smul, env_apply, s]

end ThickPoints.Ma
