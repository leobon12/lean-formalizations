import ParameterizedWalk.Walk.Skeleton
import ParameterizedWalk.Discrete.KilledApproximation

/-!
# The discrete Feynman–Kac formula for the walk reflected off of `∞`

Paper Lemma 2.10 and Prop 2.9, on the coupling `E.coupling hG n₀ x` of the chains `Yⁿ` ([GS25, Lemma 3.4]).

* `IsKilledMinimizer.eq_integral_xiProd`: Paper (2.17), `u(x) = E_x[φ(X_τ) ∏_{ξ < τ} π/(π+b)(X_ξ)]` for finite boundary;
* `IsKilledMinimizer.tendsto_integral_xiProd`: Paper (2.16), for an infinite boundary exhausted by finite sets `Aₙ`.

The killed walk `Y` of Paper Def 2.7 enters through its survival weight: `E_x[φ(Y_τ)]` is the right side of (2.17), by the
conditional independence of the marks (Paper (2.18)). See `Walk/KilledMarks.lean` for the marks.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion)

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- A finite set is contained in some level of the exhaustion. -/
lemma Exhaustion.exists_finset_subset_levelSets (E : G.Exhaustion) (n₀ : ℕ) (A : Finset V) :
    ∃ N, (↑A : Set V) ⊆ E.levelSets n₀ N := by
  classical
  have : ∀ x : V, ∃ i, x ∈ E.levelSets n₀ i := E.exists_mem_levelSets n₀
  choose g hg using this
  refine ⟨A.sup g, fun x hx => ?_⟩
  exact E.levelSets_mono n₀ (Finset.le_sup (Finset.mem_coe.mp hx)) (hg x)

/-- Under the coupling, a non-empty finite `A ⊆ G_N` is a.s. hit at every level `n ≥ N`. -/
lemma Exhaustion.coupling_ae_hitTime_ne_top (n₀ : ℕ) (x : V) {A : Finset V} (hA : A.Nonempty) {N : ℕ}
    (hAN : (↑A : Set V) ⊆ E.levelSets n₀ N) :
    ∀ᵐ ω ∂E.coupling hG n₀ x, ∀ n, N ≤ n → hitTime (↑A : Set V) (ω n) ≠ ⊤ := by
  rw [ae_all_iff]
  intro n
  by_cases hn : N ≤ n
  · have hsub : A ⊆ E.Gsub (n₀ + n) := fun y hy =>
      E.levelSets_mono n₀ hn (hAN (Finset.mem_coe.mpr hy))
    filter_upwards [E.coupling_ae_of_ae hG n₀ x n (E.hitTime_ae_ne_top hG (n₀ + n) hA hsub x)]
      with ω hω _
    exact hω
  · exact ae_of_all _ fun ω hn' => absurd hn' hn

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- The weight `π/(π+b 𝟏_S)` is `π/(π+b)` on `S` and `1` off `S`. -/
lemma killFactor_indicator (hG : G.toSimpleGraph.Connected) (S : Set V) (b : V → ℝ≥0) :
    killFactor G (S.indicator b) = restrictWeight S (killFactor G b) := by
  classical
  funext v
  rw [restrictWeight]
  by_cases hv : v ∈ S
  · rw [killFactor, killFactor, indicator_of_mem hv, if_pos hv]
  · rw [killFactor, indicator_of_notMem hv, if_neg hv]
    have : G.pi v ≠ 0 := (G.pi_pos_of_connected hG v).ne'
    simp [this]

/-- The level form of Paper (2.17): the minimiser for `b 𝟏_{Gₙ}`, `A ⊆ Gₙ`, as an integral under the coupling. -/
lemma IsKilledMinimizer.eq_integral_level {b : V → ℝ≥0} {A : Finset V} {φ U : V → ℝ}
    (hAne : A.Nonempty) (n₀ n : ℕ) (hAn : (↑A : Set V) ⊆ E.levelSets n₀ n)
    (hU : IsKilledMinimizer G ((E.levelSets n₀ n).indicator b) (↑A : Set V) φ U) (x : V) :
    U x = ∫ ω, φ (hitVertex (↑A : Set V) (ω n)) *
      killProd (↑A : Set V) (restrictWeight (E.levelSets n₀ n) (killFactor G b)) (ω n)
        ∂E.coupling hG n₀ x := by
  have hsub : A ⊆ E.Gsub (n₀ + n) := fun y hy => hAn (Finset.mem_coe.mpr hy)
  have h := hU.eq_integral_killProd hG (E.nonempty (n₀ + n)) (E.connected _) hAne hsub
    (fun v hv => indicator_of_notMem (fun hv' => hv (Finset.mem_coe.mp hv')) _) x
  rw [killFactor_indicator hG] at h
  rw [h]
  have hmeas : Measurable fun p : ℕ → V => φ (hitVertex (↑A : Set V) p) *
      killProd (↑A : Set V) (restrictWeight (E.levelSets n₀ n) (killFactor G b)) p :=
    ((measurable_of_countable φ).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
  have hmap := E.coupling_map_apply hG n₀ x n
  have hm : Measurable fun ω : ℕ → ℕ → V => ω n := measurable_pi_apply n
  rw [show MarkovChain.chainLaw (G.stepKernel hG (E.nonempty (n₀ + n))) x =
    E.chainLaw hG (n₀ + n) x from rfl, ← hmap]
  exact integral_map hm.aemeasurable hmeas.aestronglyMeasurable

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma tsum_indicator_finset_lt_top (B : Finset V) (f : V → ℝ≥0∞) (hf : ∀ v, f v ≠ ⊤) :
    ∑' v, (↑B : Set V).indicator f v < ⊤ := by
  classical
  rw [tsum_eq_sum (s := B) fun v hv => indicator_of_notMem (fun h => hv (Finset.mem_coe.mp h)) _]
  exact ENNReal.sum_lt_top.2 fun v _ => (indicator_le_self (↑B) f v).trans_lt (hf v).lt_top

/-- **Paper Lemma 2.10, (2.17)**, second expression. For a non-empty finite boundary `B`, the minimiser `u` of the energy
with killing `b` satisfies `u(x) = E_x[φ(X_τ) ∏_{ξ < τ} π/(π+b)(X_ξ)]`, `τ = τ_B`. The minimiser exists by
`exists_isKilledMinimizer_of_finite_boundary`. -/
theorem IsKilledMinimizer.eq_integral_xiProd {b : V → ℝ≥0} {B : Finset V} {φ u : V → ℝ}
    (hBne : B.Nonempty) (hu : IsKilledMinimizer G b (↑B : Set V) φ u) (n₀ : ℕ) (x : V) :
    u x = ∫ ω, φ (xiHit (E.levelSets n₀) ω (↑B : Set V)) *
      xiProd (E.levelSets n₀) ω (↑B : Set V) (killFactor G b) ∂E.coupling hG n₀ x := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ B
  have hNn : ∀ n, (↑B : Set V) ⊆ E.levelSets n₀ (n + N) := fun n =>
    hN.trans (E.levelSets_mono n₀ (Nat.le_add_left N n))
  have hBne' : (↑B : Set V).Nonempty := hBne
  have hex : ∀ n, ∃ U, IsKilledMinimizer G ((E.levelSets n₀ (n + N)).indicator b) (↑B : Set V) φ U :=
    fun n => exists_isKilledMinimizer_of_finite_boundary hG hBne' B.finite_toSet _ φ
  choose U hU using hex
  set M : ℝ := ∑ a ∈ B, |φ a| with hM
  have hφM : ∀ v ∈ (↑B : Set V), |φ v| ≤ M := fun v hv =>
    Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _) (Finset.mem_coe.mp hv)
  have hlim : Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
    hu.tendsto_of_exhaustion hG hBne' (W := univ) (subset_univ _) hφM
      (tsum_indicator_finset_lt_top B _ fun _ => ENNReal.ofReal_ne_top) (A := fun _ => ↑B)
      (Wn := fun n => E.levelSets n₀ (n + N)) (fun _ => subset_rfl) (fun _ => hBne')
      (fun _ hx => Eventually.of_forall fun _ => hx) (fun _ => subset_univ _)
      (fun v _ => by
        obtain ⟨m, hm⟩ := E.exists_mem_levelSets n₀ v
        filter_upwards [eventually_ge_atTop m] with n hn
        exact E.levelSets_mono n₀ (hn.trans (Nat.le_add_right n N)) hm)
      hU x
  have hrep : ∀ n, U n x = ∫ ω, φ (hitVertex (↑B : Set V) (ω (n + N))) *
      killProd (↑B : Set V) (restrictWeight (E.levelSets n₀ (n + N)) (killFactor G b)) (ω (n + N))
        ∂E.coupling hG n₀ x := fun n =>
    IsKilledMinimizer.eq_integral_level hG E hBne n₀ (n + N) (hNn n) (hU n) x
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ x hBne hN
  have hd0 := killFactor_nonneg G b
  have hd1 := killFactor_le_one G b
  have hlim2 : Tendsto (fun n => ∫ ω, φ (hitVertex (↑B : Set V) (ω (n + N))) *
      killProd (↑B : Set V) (restrictWeight (E.levelSets n₀ (n + N)) (killFactor G b)) (ω (n + N))
        ∂E.coupling hG n₀ x) atTop
      (𝓝 (∫ ω, φ (xiHit (E.levelSets n₀) ω (↑B : Set V)) *
        xiProd (E.levelSets n₀) ω (↑B : Set V) (killFactor G b) ∂E.coupling hG n₀ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_)
      (integrable_const M) (fun n => ?_) ?_
    · have hmeas : Measurable fun p : ℕ → V => φ (hitVertex (↑B : Set V) p) *
          killProd (↑B : Set V) (restrictWeight (E.levelSets n₀ (n + N)) (killFactor G b)) p :=
        ((measurable_of_countable φ).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
      exact (hmeas.comp (measurable_pi_apply (n + N))).aestronglyMeasurable
    · filter_upwards [hhit] with ω hω
      have hne := hω (n + N) (Nat.le_add_left N n)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (killProd_nonneg (restrictWeight_nonneg hd0) _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (killProd_le_one (restrictWeight_nonneg hd0) (restrictWeight_le_one hd1) _)).trans
        (hφM _ (hitVertex_mem hne))
    · filter_upwards [hhit, E.coupling_ae_consistent hG n₀ x] with ω hω hc
      have hmono := E.levelSets_mono n₀
      have hprod := tendsto_killProd_restrictWeight hc hmono (E.exists_mem_levelSets n₀) hN hω hd0 hd1
      rw [← tendsto_add_atTop_iff_nat N] at hprod
      have heq : ∀ n, φ (hitVertex (↑B : Set V) (ω (n + N))) =
          φ (xiHit (E.levelSets n₀) ω (↑B : Set V)) := fun n => by
        rw [xiHit_eq_hitVertex hc hmono (hNn n) (hω _ (Nat.le_add_left N n))]
      simp_rw [heq]
      exact hprod.const_mul _
  simp_rw [← hrep] at hlim2
  exact tendsto_nhds_unique hlim hlim2

/-- **Paper Prop 2.9, (2.16).** For a boundary `B`, with `φ` bounded on `B` and `∑_B b φ² < ∞`, and non-empty finite
`Aₙ ⊆ B` eventually containing each point of `B`: `u(x) = lim_n E_x[φ(X_{τ_{Aₙ}}) ∏_{ξ < τ_{Aₙ}} π/(π+b)(X_ξ)]`. -/
theorem IsKilledMinimizer.tendsto_integral_xiProd {b : V → ℝ≥0} {B : Set V} {φ u : V → ℝ}
    (hu : IsKilledMinimizer G b B φ u) {M : ℝ} (hφM : ∀ v ∈ B, |φ v| ≤ M)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {A : ℕ → Finset V} (hAB : ∀ n, (↑(A n) : Set V) ⊆ B) (hAne : ∀ n, (A n).Nonempty)
    (hA : ∀ v ∈ B, ∀ᶠ n in atTop, v ∈ A n) (n₀ : ℕ) (x : V) :
    Tendsto (fun n => ∫ ω, φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
      xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b) ∂E.coupling hG n₀ x) atTop
      (𝓝 (u x)) := by
  have hex : ∀ n, ∃ U, IsKilledMinimizer G ((univ : Set V).indicator b) (↑(A n) : Set V) φ U :=
    fun n => exists_isKilledMinimizer_of_finite_boundary hG (hAne n) (A n).finite_toSet _ φ
  choose U hU using hex
  have hBne : B.Nonempty := Set.Nonempty.mono (hAB 0) (Finset.coe_nonempty.2 (hAne 0))
  have hlim : Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
    hu.tendsto_of_exhaustion hG hBne (W := univ) (subset_univ _) hφM hφ
      (A := fun n => ↑(A n)) (Wn := fun _ => univ) hAB hAne
      (fun v hv => (hA v hv).mono fun _ h => Finset.mem_coe.mpr h) (fun _ => subset_rfl)
      (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hU x
  refine hlim.congr fun n => ?_
  have hU' := hU n
  rw [indicator_univ] at hU'
  exact hU'.eq_integral_xiProd hG E (hAne n) n₀ x

end ParameterizedWalk
