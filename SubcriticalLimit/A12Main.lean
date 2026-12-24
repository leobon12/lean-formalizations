import SubcriticalLimit.A11Skel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The field event (Corollary 4.3, (3.6) and (3.7) with deterministic constants)

`field_event`: on a measurable event of probability at least `1 - ε`, with deterministic `C₀`, `m₀`: the sum over the scales `≥ m`, the oscillation against the height, and the lower bound for the height, for all `m ≥ m₀`.

The almost sure statements are `A11Main` (`A11.field_event_near`, `A11.tail_sum`). The events `good S r η θ a N` (both constants equal to `N + 1`) increase with `N` and their union has full measure.
Measurability: for one `ω` each condition on `x` is closed in `x` (for the sum: Fatou, i.e. lower semicontinuity), so it is enough to ask it on a countable dense set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Mx
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace SubcriticalLimit.A12

universe u

/-- A closed condition for all points of a set is a measurable condition on `ω`. -/
theorem measurable_forall_mem {X Ω : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace Ω] (J : Set X) {A : X → Ω → Prop}
    (hc : ∀ ω, IsClosed {x | A x ω}) (hm : ∀ x, Measurable (A x)) : Measurable fun ω => ∀ x ∈ J, A x ω := by
  obtain ⟨T, hT, hd⟩ := TopologicalSpace.exists_countable_dense J
  have := hT.to_subtype
  have h : (fun ω => ∀ x ∈ J, A x ω) = fun ω => ∀ t : T, A (t : J) ω := by
    ext ω
    refine ⟨fun h t => h _ (t : J).2, fun h x hx => ?_⟩
    have h1 : closure T ⊆ {y : J | A y ω} := closure_minimal (fun t ht => h ⟨t, ht⟩) ((hc ω).preimage continuous_subtype_val)
    exact h1 (hd ⟨x, hx⟩)
  rw [h]
  exact Measurable.forall fun t => hm _

variable {d : ℕ}

theorem countable_mesh (κ : ℝ) (n : ℕ) (J : Set (Space d)) : (mesh κ n J).Countable := by
  refine (countable_range fun m : Fin d → ℤ => (WithLp.toLp 2 fun i => κ * Real.exp (-n) * m i : Space d)).mono ?_
  rintro z ⟨-, m, hm⟩
  exact ⟨m, by ext i; exact (hm i).symm⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- the sum over the scales `≥ m` at the point `x` -/
def tail (S : Setup K P) (η : ℝ) (m : ℕ) (x : Space d) (ω : Ω) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(η * V S (n + m : ℕ) x ω)))

/-- the three bounds at the scale `m`, with the constant `C` -/
def Bd (S : Setup K P) (r η θ a C : ℝ) (m : ℕ) (ω : Ω) : Prop :=
  (∀ x ∈ cbox (0 : Space d) r, tail S η m x ω ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ))) ∧
  ∀ z ∈ mesh 1 m (cbox (0 : Space d) (r + 1)),
    (∀ k ≤ m, ∀ w ∈ cbox z (6 * Real.exp (-m)), |Ht S k w ω - Ht S k z ω| ≤ V S m z ω ^ (3 / 4 : ℝ)) ∧ a * Real.log m ≤ V S m z ω

theorem continuous_V (S : Setup K P) (n : ℕ) (ω : Ω) : Continuous fun x => V S n x ω := continuous_const.sub (continuous_Ht S n.cast_nonneg ω)

theorem measurable_V (S : Setup K P) (n : ℕ) (x : Space d) : Measurable (V S n x) := measurable_const.sub (measurable_Ht S n.cast_nonneg x)

theorem lsc_tail (S : Setup K P) (η : ℝ) (m : ℕ) (ω : Ω) : LowerSemicontinuous fun x => tail S η m x ω :=
  lowerSemicontinuous_tsum fun n => (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_V S (n + m) ω).const_mul η).neg)).lowerSemicontinuous

theorem measurable_tail (S : Setup K P) (η : ℝ) (m : ℕ) (x : Space d) : Measurable (tail S η m x) :=
  Measurable.tsum fun n => (Real.measurable_exp.comp ((measurable_V S (n + m) x).const_mul η).neg).ennreal_ofReal

theorem measurable_bd (S : Setup K P) (r η θ a C : ℝ) (m : ℕ) : Measurable (Bd S r η θ a C m) := by
  refine Measurable.and ?_ ?_
  · exact measurable_forall_mem _ (fun ω => (lsc_tail S η m ω).isClosed_preimage _) fun x => measurableSet_setOfPred.1 (measurableSet_le (measurable_tail S η m x) measurable_const)
  · have := (countable_mesh 1 m (cbox (0 : Space d) (r + 1))).to_subtype
    have h : Measurable fun ω => ∀ z : mesh 1 m (cbox (0 : Space d) (r + 1)),
        (∀ k : ℕ, k ≤ m → ∀ w ∈ cbox (z : Space d) (6 * Real.exp (-m)), |Ht S k w ω - Ht S k z ω| ≤ V S m z ω ^ (3 / 4 : ℝ)) ∧ a * Real.log m ≤ V S m z ω := by
      refine Measurable.forall fun z => Measurable.and (Measurable.forall fun k => measurable_const.imp (measurable_forall_mem _ (fun ω => ?_) fun w => ?_)) ?_
      · exact isClosed_le ((continuous_Ht S k.cast_nonneg ω).sub continuous_const).abs continuous_const
      · exact measurableSet_setOfPred.1 (measurableSet_le ((measurable_Ht S k.cast_nonneg w).sub (measurable_Ht S k.cast_nonneg z)).abs ((measurable_V S m z).pow_const _))
      · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_V S m z))
    simpa only [Subtype.forall] using h

theorem Bd.mono {S : Setup K P} {r η θ a C C' : ℝ} {m : ℕ} {ω : Ω} (h : Bd S r η θ a C m ω) (hC : C ≤ C') : Bd S r η θ a C' m ω :=
  ⟨fun x hx => (h.1 x hx).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg m.cast_nonneg _))), h.2⟩

/-- the event with both constants equal to `N + 1` -/
def good (S : Setup K P) (r η θ a : ℝ) (N : ℕ) : Set Ω := {ω | ∀ m : ℕ, N + 1 ≤ m → Bd S r η θ a (N + 1) m ω}

theorem measurableSet_good (S : Setup K P) (r η θ a : ℝ) (N : ℕ) : MeasurableSet (good S r η θ a N) :=
  measurableSet_setOfPred.2 (Measurable.forall fun m => measurable_const.imp (measurable_bd S r η θ a _ m))

theorem good_mono (S : Setup K P) (r η θ a : ℝ) : Monotone (good S r η θ a) := fun N N' h ω hω m hm =>
  (hω m (by omega)).mono (by have : (N : ℝ) ≤ N' := Nat.cast_le.2 h
                             linarith)

/-- almost every `ω` lies in one of the events -/
theorem ae_exists_good (S : Setup K P) (r : ℝ) {η θ a : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * qd d)) (ha : a < 1 / (2 * qd d)) :
    ∀ᵐ ω ∂P, ∃ N, ω ∈ good S r η θ a N := by
  filter_upwards [A11.field_event_near S r, A11.tail_sum S (A11.isBounded_cbox (d := d) r)] with ω h1 h2
  obtain ⟨C, m₀, hC, h3⟩ := h2 η θ hη hθ (by rwa [mul_one_div])
  obtain ⟨m₁, h4⟩ := eventually_atTop.1 (h1.1.and (h1.2.1 a ha))
  obtain ⟨M, hM⟩ := exists_nat_ge C
  refine ⟨max M (max m₀ m₁), fun m hm => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨h5, h6⟩ := h3 m (by omega) x hx
    have h7 : tail S η m x ω = ENNReal.ofReal (∑' n : ℕ, Real.exp (-(η * V S (m + n : ℕ) x ω))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) h5]
      exact tsum_congr fun n => by rw [add_comm n m]
    rw [h7]
    refine ENNReal.ofReal_le_ofReal (h6.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg m.cast_nonneg _)))
    have : (M : ℝ) ≤ (max M (max m₀ m₁) : ℕ) := Nat.cast_le.2 (le_max_left _ _)
    linarith
  · have h5 := h4 m (by omega)
    exact ⟨h5.1 z hz, h5.2 z hz⟩

/-- **`StA12`**, for every `a < 1/(2q)` and all integer times `k ≤ m` in the oscillation. -/
theorem field_event (S : Setup K P) (r : ℝ) {η θ a ε : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * qd d)) (ha : a < 1 / (2 * qd d)) (hε : 0 < ε) :
    ∃ (C₀ : ℝ) (m₀ : ℕ) (F : Set Ω), 0 < C₀ ∧ 1 ≤ m₀ ∧ MeasurableSet F ∧ P Fᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ F, ∀ m : ℕ, m₀ ≤ m →
      (∀ x ∈ cbox (0 : Space d) r, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(η * V S (n + m : ℕ) x ω))) ≤ ENNReal.ofReal (C₀ * (m : ℝ) ^ (-θ))) ∧
      ∀ z ∈ mesh 1 m (cbox (0 : Space d) (r + 1)),
        (∀ k ≤ m, ∀ w ∈ cbox z (6 * Real.exp (-m)), |Ht S k w ω - Ht S k z ω| ≤ V S m z ω ^ (3 / 4 : ℝ)) ∧ a * Real.log m ≤ V S m z ω := by
  have := S.isProbabilityMeasure
  have h0 : P (⋂ N, (good S r η θ a N)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_exists_good S r hη hθ hθη ha))
    simpa using hω
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun N => (measurableSet_good S r η θ a N).compl.nullMeasurableSet)
    (fun N N' h => compl_subset_compl.2 (good_mono S r η θ a h)) ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨N, hN⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨N + 1, N + 1, good S r η θ a N, by positivity, by omega, measurableSet_good S r η θ a N, hN, fun ω hω m hm => hω m hm⟩

end SubcriticalLimit.A12
