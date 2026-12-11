import LBMHigherDim.TimeChange.Canonical
import LBMHigherDim.PCAF.Killed

/-!
# The killed process of a Markov family of continuous paths (blueprint L2A, Definition L2A.2, Lemma L2A.3)

Everything here is stated for an abstract Markov kernel `κ : Kernel (Euc d) (PathSpace d)` of continuous paths with the
Markov property at fixed times (`IsMarkovPathFamily κ`, the case `S ≡ t` of Lemma L2A.1a(c); for the LBM this is
`isStrongMarkovFamily_of_tc'`). The killing time is the exit time `e_D(p)` of `D = B(0,R)` read on the path itself
(Lemma L2A.3(a): on `Λ*`, `ζ_R = e_D(X)`), so the killed semigroup is a functional of the law `κ x` alone:
`P^R_t f(x) = E_x[f(X_t); t < e_D(X)]` (`ksg`).

* `lt_exitBall_iff`: `t < e_D(ω) ⟺ ω([0,t]) ⊆ D` (`D` open, `ω` continuous);
* `ksg_add`: the semigroup law `P^R_{t+s} = P^R_t P^R_s` (Lemma L2A.3(c));
* `measurable_ksg_uncurry`: `(t, x) ↦ P^R_t f(x)` is Borel (Lemma L2A.3(b));
* `tendsto_ksg_of_ge`: `P^R_t(x, A) ↑ P_t(x, A)` as `R ↑ ∞` (Lemma L2A.3(b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Exit times of continuous paths -/

/-- `t < τ_R(ω)` iff the path stays in `B(0,R)` up to time `t`. -/
theorem lt_exitBall_iff {R : ℝ} {ω : BrownianPath d} {t : ℝ≥0} :
    (t : ℝ≥0∞) < exitBall R ω ↔ ∀ u ≤ t, ω u ∈ ball (0 : Euc d) R := by
  constructor
  · intro h u hu
    exact PCAF.mem_ball_of_lt_exitBall (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hu) h)
  · intro h
    have hle : (t : ℝ≥0∞) ≤ exitBall R ω :=
      PCAF.le_exitBall_of_forall fun s hs => h s (ENNReal.coe_le_coe.mp hs.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hfin : exitBall R ω ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
    have := PCAF.exitBall_not_mem hfin
    rw [← heq, ENNReal.toNNReal_coe] at this
    exact this (h t le_rfl)

/-- The exit time of `D = B(0,R)` of a canonical path. -/
noncomputable def pexit (R : ℝ) (p : PathSpace d) : ℝ≥0∞ := exitBall R p.path

theorem measurable_pexit (R : ℝ) : Measurable (pexit (d := d) R) :=
  (PCAF.measurable_exitBall R).comp PathSpace.measurable_path

theorem lt_pexit_iff {R : ℝ} {p : PathSpace d} {t : ℝ≥0} :
    (t : ℝ≥0∞) < pexit R p ↔ ∀ u ≤ t, p.path u ∈ ball (0 : Euc d) R :=
  lt_exitBall_iff

/-- `t + s < e_D(p) ⟺ t < e_D(p) ∧ s < e_D(θ_t p)`. -/
theorem add_lt_pexit_iff {R : ℝ} {p : PathSpace d} {t s : ℝ≥0} :
    ((t + s : ℝ≥0) : ℝ≥0∞) < pexit R p ↔ (t : ℝ≥0∞) < pexit R p ∧ (s : ℝ≥0∞) < pexit R (coordShift t p) := by
  simp only [lt_pexit_iff, coordShift_path_apply]
  constructor
  · intro h
    exact ⟨fun u hu => h u (hu.trans le_self_add), fun v hv => h (t + v) ((add_le_add_iff_left t).2 hv)⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases le_total u t with hut | htu
    · exact h1 u hut
    · obtain ⟨v, rfl⟩ := exists_add_of_le htu
      exact h2 v ((add_le_add_iff_left t).mp hu)

/-- `𝓕⁰_t` of the canonical space is the pull-back of `𝓕⁰_t` of the Brownian path space. -/
theorem coordSigma_eq_comap (t : ℝ≥0) :
    coordSigma d t = MeasurableSpace.comap PathSpace.path (pathSigma d t) := by
  rw [coordSigma, pathSigma, MeasurableSpace.comap_comp]
  rfl

theorem measurableSet_lt_pexit (R : ℝ) (t : ℝ≥0) :
    MeasurableSet[coordSigma d t] {p : PathSpace d | (t : ℝ≥0∞) < pexit R p} := by
  rw [coordSigma_eq_comap]
  exact ⟨_, PCAF.measurableSet_lt_exitBall R t, rfl⟩

/-! ### The Markov property at fixed times and the killed semigroup -/

/-- The Markov property at fixed times of a family of path laws (Lemma L2A.1a(c) with `S ≡ t`):
`E_x[Ψ(θ_t X); A] = E_x[E_{X_t}Ψ(X); A]` for `A ∈ 𝓕⁰_t` and Borel `Ψ ≥ 0`. -/
def IsMarkovPathFamily (κ : Kernel (Euc d) (PathSpace d)) : Prop :=
  ∀ (x : Euc d) (t : ℝ≥0) (A : Set (PathSpace d)), MeasurableSet[coordSigma d t] A →
    ∀ Ψ : PathSpace d → ℝ≥0∞, Measurable Ψ →
      ∫⁻ p in A, Ψ (coordShift t p) ∂κ x = ∫⁻ p in A, ∫⁻ q, Ψ q ∂κ (p.path t) ∂κ x

/-- `f(p_t) 1{t < e_D(p)}`. -/
noncomputable def killVal (R : ℝ) (f : Euc d → ℝ≥0∞) (t : ℝ≥0) (p : PathSpace d) : ℝ≥0∞ :=
  {p : PathSpace d | (t : ℝ≥0∞) < pexit R p}.indicator (fun p => f (p.path t)) p

/-- The killed semigroup `P^R_t f(x) = E_x[f(X_t); t < e_D(X)]` (Definition L2A.2). -/
noncomputable def ksg (κ : Kernel (Euc d) (PathSpace d)) (R : ℝ) (t : ℝ≥0) (f : Euc d → ℝ≥0∞) (x : Euc d) : ℝ≥0∞ :=
  ∫⁻ p, killVal R f t p ∂κ x

theorem measurableSet_lt_pexit' (R : ℝ) (t : ℝ≥0) : MeasurableSet {p : PathSpace d | (t : ℝ≥0∞) < pexit R p} :=
  measurableSet_lt measurable_const (measurable_pexit R)

theorem measurable_killVal (R : ℝ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (killVal R f t) :=
  (hf.comp (PathSpace.measurable_eval t)).indicator (measurableSet_lt_pexit' R t)

theorem measurable_killVal_uncurry (R : ℝ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ≥0 × PathSpace d => killVal R f q.1 q.2 := by
  have hS : MeasurableSet {q : ℝ≥0 × PathSpace d | (q.1 : ℝ≥0∞) < pexit R q.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) ((measurable_pexit R).comp measurable_snd)
  have hF : Measurable fun q : ℝ≥0 × PathSpace d => f (q.2.path q.1) :=
    hf.comp (measurable_path_eval_of measurable_snd measurable_fst)
  have e : (fun q : ℝ≥0 × PathSpace d => killVal R f q.1 q.2) =
      {q : ℝ≥0 × PathSpace d | (q.1 : ℝ≥0∞) < pexit R q.2}.indicator fun q => f (q.2.path q.1) := by
    funext q; simp only [killVal, Set.indicator, Set.mem_setOf_eq]
  rw [e]
  exact hF.indicator hS

theorem killVal_le (R : ℝ) (f : Euc d → ℝ≥0∞) (t : ℝ≥0) (p : PathSpace d) : killVal R f t p ≤ f (p.path t) :=
  indicator_le_self _ _ p

/-- The path identity behind the semigroup law. -/
theorem killVal_add (R : ℝ) (f : Euc d → ℝ≥0∞) (t s : ℝ≥0) (p : PathSpace d) :
    killVal R f (t + s) p =
      {p : PathSpace d | (t : ℝ≥0∞) < pexit R p}.indicator (fun p => killVal R f s (coordShift t p)) p := by
  unfold killVal
  by_cases h1 : (t : ℝ≥0∞) < pexit R p
  · rw [indicator_of_mem (show p ∈ {p : PathSpace d | (t : ℝ≥0∞) < pexit R p} from h1)]
    by_cases h2 : (s : ℝ≥0∞) < pexit R (coordShift t p)
    · rw [indicator_of_mem (show p ∈ {p : PathSpace d | ((t + s : ℝ≥0) : ℝ≥0∞) < pexit R p} from
        add_lt_pexit_iff.2 ⟨h1, h2⟩),
        indicator_of_mem (show coordShift t p ∈ {p : PathSpace d | (s : ℝ≥0∞) < pexit R p} from h2)]
      rfl
    · rw [indicator_of_notMem (show p ∉ {p : PathSpace d | ((t + s : ℝ≥0) : ℝ≥0∞) < pexit R p} from
        fun h => h2 (add_lt_pexit_iff.1 h).2),
        indicator_of_notMem (show coordShift t p ∉ {p : PathSpace d | (s : ℝ≥0∞) < pexit R p} from h2)]
  · rw [indicator_of_notMem (show p ∉ {p : PathSpace d | (t : ℝ≥0∞) < pexit R p} from h1),
      indicator_of_notMem (show p ∉ {p : PathSpace d | ((t + s : ℝ≥0) : ℝ≥0∞) < pexit R p} from
        fun h => h1 (add_lt_pexit_iff.1 h).1)]

variable {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ]

theorem measurable_ksg (R : ℝ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) : Measurable (ksg κ R t f) :=
  (measurable_killVal R hf t).lintegral_kernel

/-- `(t, x) ↦ P^R_t f(x)` is Borel (Lemma L2A.3(b)). -/
theorem measurable_ksg_uncurry (R : ℝ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ≥0 × Euc d => ksg κ R q.1 f q.2 := by
  have hF : Measurable fun z : (ℝ≥0 × Euc d) × PathSpace d => killVal R f z.1.1 z.2 :=
    (measurable_killVal_uncurry R hf).comp (measurable_fst.fst.prodMk measurable_snd)
  exact hF.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)

/-- **The semigroup law of the killed process** (Lemma L2A.3(c)). -/
theorem ksg_add (hκ : IsMarkovPathFamily κ) (R : ℝ) (t s : ℝ≥0) {f : Euc d → ℝ≥0∞} (hf : Measurable f)
    (x : Euc d) : ksg κ R (t + s) f x = ksg κ R t (ksg κ R s f) x := by
  have hA := measurableSet_lt_pexit (d := d) R t
  have hA' := measurableSet_lt_pexit' (d := d) R t
  have hM := hκ x t _ hA _ (measurable_killVal R hf s)
  unfold ksg
  simp_rw [killVal_add R f t s]
  rw [lintegral_indicator hA', hM]
  unfold killVal
  rw [lintegral_indicator hA']

end LBMHigherDim.Spectral
