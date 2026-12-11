import ParameterizedWalk.Walk.NoSkip
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The hitting time as the sum of the holding times

* `tendsto_tsum_subtype_of_antitone`: sums over decreasing index sets converge, if the first is finite;
* `ae_hitT_eq_tsum_holding`: Paper (2.40'), `T = ∑_{ξ ∈ Ξ_B} T_ξ`, for the construction of [GS25] and a non-empty boundary `B`,
  possibly infinite;
* `ae_hitT_attained`: property (W5) of blueprint §6: the hitting time of a non-empty finite set is a.s. finite and attained;
* `lintegral_xiSum_lt_top'`: Paper (2.38), also for a starting point in `A`.

The proof of (2.40') differs from the blueprint's: for finite `Aₙ ↑ B` the identity is `hittingAfter_eq_of_hitTime`, and both sides
pass to the limit (`tendsto_laplaceTop_hitT` on the left, `tendsto_tsum_subtype_of_antitone` on the right).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

/-- Sums over decreasing index sets converge to the sum over the intersection, if the first sum is finite. -/
theorem tendsto_tsum_subtype_of_antitone {ι : Type*} {g : ι → ℝ≥0∞} {S : ℕ → Set ι} {T : Set ι}
    (hanti : Antitone S) (hT : ∀ a, a ∈ T ↔ ∀ n, a ∈ S n) (h0 : ∑' a : S 0, g a ≠ ⊤) :
    Tendsto (fun n => ∑' a : S n, g a) atTop (𝓝 (∑' a : T, g a)) := by
  classical
  have hind : ∀ U : Set ι, ∑' a : U, g a = ∑' a, U.indicator g a := fun U => tsum_subtype U g
  simp_rw [hind] at h0 ⊢
  have hfin : ∀ n, ∑' a, (S n).indicator g a ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top h0 (ENNReal.tsum_le_tsum fun a =>
      indicator_le_indicator_of_subset (hanti (Nat.zero_le n)) (fun _ => zero_le) a)
  have hfinT : ∑' a, T.indicator g a ≠ ⊤ :=
    ne_top_of_le_ne_top h0 (ENNReal.tsum_le_tsum fun a =>
      indicator_le_indicator_of_subset (fun a ha => (hT a).1 ha 0) (fun _ => zero_le) a)
  have hsum0 : Summable fun a => ((S 0).indicator g a).toReal := ENNReal.summable_toReal h0
  have hreal : Tendsto (fun n => ∑' a, ((S n).indicator g a).toReal) atTop
      (𝓝 (∑' a, (T.indicator g a).toReal)) := by
    refine tendsto_tsum_of_dominated_convergence hsum0 (fun a => ?_) (Eventually.of_forall fun n a => ?_)
    · by_cases ha : a ∈ T
      · have hall := (hT a).1 ha
        simp [indicator_of_mem ha, indicator_of_mem (hall _)]
      · obtain ⟨m, hm⟩ : ∃ m, a ∉ S m := by
          by_contra hcon
          push Not at hcon
          exact ha ((hT a).2 hcon)
        rw [indicator_of_notMem ha, ENNReal.toReal_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        rw [indicator_of_notMem fun h => hm (hanti hn h), ENNReal.toReal_zero]
    · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hne : (S 0).indicator g a ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top h0 a
      exact ENNReal.toReal_mono hne
        (indicator_le_indicator_of_subset (hanti (Nat.zero_le n)) (fun _ => zero_le) a)
  simp_rw [← ENNReal.tsum_toReal_eq fun a => ENNReal.ne_top_of_tsum_ne_top (hfin _) a] at hreal
  rw [← ENNReal.tsum_toReal_eq fun a => ENNReal.ne_top_of_tsum_ne_top hfinT a] at hreal
  have hofReal := ENNReal.tendsto_ofReal hreal
  simp_rw [ENNReal.ofReal_toReal (hfin _)] at hofReal
  rwa [ENNReal.ofReal_toReal hfinT] at hofReal

section Construction

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

/-- **Paper (2.40').** For the construction of [GS25], rate `w > 0` with `∑ π/w < ∞`, and any non-empty `B`: a.s. the hitting time
of `B` is `∑_{ξ ∈ Ξ_B} T_ξ`. -/
theorem ae_hitT_eq_tsum_holding (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x) {B : Set V} (hB : B.Nonempty)
    (z : V) :
    ∀ᵐ p ∂Existence.sampleLaw E hG z, hitT B ((Existence.processFamily E hG w).trajectory p) =
      (((∑' a : xiBefore (E.levelSets (E.nz z)) p.1 B, holding (E.levelSets (E.nz z)) p.1 w p.2 a).toNNReal : ℝ≥0) :
        WithTop ℝ≥0) := by
  set n₀ := E.nz z with hn₀
  have hmono := E.levelSets_mono n₀
  have hcovE := E.exists_mem_levelSets n₀
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion B
  obtain ⟨a₀, ha₀⟩ := hB
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set F : ℕ → Finset V := fun n => F₀ (n + m₀) with hF
  have hFmono : Monotone F := fun m n hmn => hF₀mono (by omega)
  have hFB : ∀ n, (↑(F n) : Set V) ⊆ B := fun n => hF₀B _
  have hFne : ∀ n, (F n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hFcov : ∀ x ∈ B, ∃ n, x ∈ F n := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (Nat.le_add_right m m₀) hm⟩
  choose N hN using fun n => Exhaustion.exists_finset_subset_levelSets E n₀ (F n)
  have hhit : ∀ᵐ p ∂Existence.sampleLaw E hG z, ∀ n, hitTime (↑(F n) : Set V) (p.1 (N n)) ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    exact Existence.sampleLaw_ae_level E hG (N n)
      (E.hitTime_ae_ne_top hG (n₀ + N n) (hFne n) (fun y hy => hN n (Finset.mem_coe.mpr hy)) z)
  filter_upwards [Existence.sampleLaw_ae_consistent E hG z, Existence.sampleLaw_ae_start E hG z,
    Existence.sampleLaw_ae_pos E hG z, sampleLaw_ae_holdingTimesSummable E hG hw hsum z, hhit] with p hc h0 hpos hs hh
  set γ := (Existence.processFamily E hG w).trajectory p with hγ
  have hu' : ∀ t, (fun t (γ : Trajectory V) => γ t) t γ = X (E.levelSets n₀) p.1 w p.2 t := fun t =>
    Existence.process_eq E w (h0 0) hc t
  -- the finite sets
  have hfin : ∀ n, hitT (↑(F n) : Set V) γ =
      (((∑' a : xiBefore (E.levelSets n₀) p.1 (↑(F n) : Set V), holding (E.levelSets n₀) p.1 w p.2 a).toNNReal : ℝ≥0) :
        WithTop ℝ≥0) ∧
      ∑' a : xiBefore (E.levelSets n₀) p.1 (↑(F n) : Set V), holding (E.levelSets n₀) p.1 w p.2 a ≠ ⊤ := by
    intro n
    obtain ⟨h1, -⟩ := Existence.hittingAfter_eq_of_hitTime (E.levelSets n₀) p.1 w p.2 hu' hc hmono hcovE hs hpos hw
      (hN n) (hh n)
    have hF0 := isFirstHit_addr_hitIndex hc hmono (hN n) (hh n)
    have hS : below (E.levelSets n₀) p.1 (addr (E.levelSets n₀) p.1 (N n) (hitIndex (↑(F n) : Set V) (p.1 (N n)))) =
        xiBefore (E.levelSets n₀) p.1 (↑(F n) : Set V) := by
      ext a
      exact hF0.mem_xiBefore_iff.symm
    have htau : tau (E.levelSets n₀) p.1 w p.2 (addr (E.levelSets n₀) p.1 (N n) (hitIndex (↑(F n) : Set V) (p.1 (N n)))) =
        ∑' a : xiBefore (E.levelSets n₀) p.1 (↑(F n) : Set V), holding (E.levelSets n₀) p.1 w p.2 a := by
      rw [tau, hS, tsum_subtype]
    refine ⟨?_, ?_⟩
    · rw [← htau]
      exact h1
    · rw [← htau]
      exact (hs.2 _ (realized_addr _ _ _ _)).ne
  have hBeq : B = ⋃ n, (↑(F n) : Set V) := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => (hFcov x hx).imp fun m hm => Finset.mem_coe.mpr hm, fun ⟨m, hm⟩ => hFB m hm⟩
  -- the sums converge
  have hlimS : Tendsto (fun n => ∑' a : xiBefore (E.levelSets n₀) p.1 (↑(F n) : Set V),
      holding (E.levelSets n₀) p.1 w p.2 a) atTop
      (𝓝 (∑' a : xiBefore (E.levelSets n₀) p.1 B, holding (E.levelSets n₀) p.1 w p.2 a)) := by
    refine tendsto_tsum_subtype_of_antitone (fun m n hmn => xiBefore_mono (Finset.coe_subset.2 (hFmono hmn))) ?_
      (hfin 0).2
    intro a
    constructor
    · intro ha n
      exact xiBefore_mono (hFB n) ha
    · intro ha
      have hr : Realized (E.levelSets n₀) p.1 a := (ha 0).1
      rw [hBeq]
      exact (mem_xiBefore_iUnion hr).2 ha
  have hσfin : ∑' a : xiBefore (E.levelSets n₀) p.1 B, holding (E.levelSets n₀) p.1 w p.2 a ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin 0).2 (by
      simp_rw [tsum_subtype]
      exact ENNReal.tsum_le_tsum fun a =>
        indicator_le_indicator_of_subset (xiBefore_mono (hFB 0)) (fun _ => zero_le) a)
  set σ := ∑' a : xiBefore (E.levelSets n₀) p.1 B, holding (E.levelSets n₀) p.1 w p.2 a with hσ
  have hreal := (ENNReal.tendsto_toReal hσfin).comp hlimS
  have hexp1 : Tendsto (fun n => laplaceTop 1 (hitT (↑(F n) : Set V) γ)) atTop (𝓝 (Real.exp (-1 * σ.toReal))) := by
    have := (Real.continuous_exp.tendsto _).comp (hreal.const_mul (-1))
    refine this.congr fun n => ?_
    rw [(hfin n).1, laplaceTop_coe]
    rfl
  have hexp2 := tendsto_laplaceTop_hitT hFmono hFB hFcov 1 γ
  have hval := tendsto_nhds_unique hexp2 hexp1
  induction hT : hitT B γ using WithTop.recTopCoe with
  | top =>
    rw [hT, laplaceTop_top] at hval
    exact absurd hval.symm (Real.exp_pos _).ne'
  | coe T =>
    rw [hT, laplaceTop_coe, Real.exp_eq_exp] at hval
    have hTσ : (T : ℝ) = σ.toReal := by linarith
    congr 1
    exact NNReal.coe_injective hTσ

end Construction

section Family

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

omit [Countable V] [Nontrivial V] in
/-- **Property (W5) of blueprint §6.** The hitting time of a non-empty finite set is a.s. finite and attained. This is the first
clause of property (vi) of [GS25, Theorem 1.6]. -/
theorem ae_hitT_attained (h : IsReflectedWalk G w hmin 𝓧) (z : V) {F : Finset V} (hF : F.Nonempty) :
    ∀ᵐ ω ∂𝓧.P z, ∃ t : ℝ≥0, hitT (↑F : Set V) (𝓧.trajectory ω) = t ∧ ∃ y ∈ F, 𝓧.trajectory ω t = some y := by
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := h z
  filter_upwards [(hh F hF).1] with ω hω
  obtain ⟨hne, y, hy, hyv⟩ := hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  refine ⟨t, ht.symm, y, Finset.mem_coe.mp hy, ?_⟩
  have : stoppedValue 𝓧.X (Theorem16.hittingTime 𝓧.X F) ω = 𝓧.X t ω := by
    rw [stoppedValue, ← ht]
    rfl
  exact this.symm.trans hyv.symm

end Family

section Green

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion)

/-- **Paper Prop 2.17(1), (2.38), finiteness**, for every starting point: if `∑ π f < ∞` and `A` is finite and non-empty, then
`E_v[∑_{ξ ∈ Ξ_A} f(X_ξ)] < ∞`. For `f = 1/m` this is the statement of the paper. -/
theorem lintegral_xiSum_lt_top' (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (f : V → ℝ≥0)
    (hf : ∑' y, ENNReal.ofReal (G.pi y) * (f y : ℝ≥0∞) < ⊤) :
    ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y) ∂E.coupling hG n₀ v < ⊤ := by
  by_cases hv : v ∈ A
  · have hzero : (fun ω => xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y)) =ᵐ[E.coupling hG n₀ v] 0 := by
      filter_upwards [coupling_ae_xiBefore_eq_empty hG E n₀ (A := (↑A : Set V)) (Finset.mem_coe.mpr hv)] with ω hω
      simp [xiSum, hω]
    rw [lintegral_congr_ae hzero]
    simp
  · exact lintegral_xiSum_lt_top hG E n₀ v hA hv f hf

end Green

end ParameterizedWalk
