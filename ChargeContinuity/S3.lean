import ChargeContinuity.S3Det
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Chaining (paper, page 40)

`Tail P Ψ S ρ` is the bound `P{ρ(s,t) > u} ≤ Ψ(1/u) exp(-1/(Ψ(1/u)|s-t|))` for `0 < u < 1/4`,
`|s-t| ≤ 1/Ψ(1/u)`. `S` is ANY countable bounded set of reals: dyadic points, `I ∩ ℚ`, or `S ∪ {t}`; no rescaling.
Nothing is asked about measurability (outer measure), and the pseudometric rules are asked almost surely only.

* `chaining`: almost surely `ρ` is uniformly continuous on `S`; `chaining_sup`: the supremum form;
* `chaining_bounded`: `sup_{S×S} ρ < ∞` almost surely, if `ρ(s,t) < ∞` almost surely for each pair;
* `chaining_process`: a process with values in a metric space is uniformly continuous on `S`;
* `chaining_extend`: its continuous extension from `S` to `I`, equal to the process almost surely at each fixed `t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace ChargeContinuity.S3
open ChargeContinuity.A1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ψ : ℝ → ℝ} {S I : Set ℝ} {a b : ℝ}

/-- The tail bound of `StS1`, `StS2`, `S3` for the increments of `ρ` along `S`. Asked for `s ≠ t` only. -/
def Tail (P : Measure Ω) (Ψ : ℝ → ℝ) (S : Set ℝ) (ρ : Ω → ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 / 4 → ∀ s ∈ S, ∀ t ∈ S, s ≠ t → |s - t| ≤ 1 / Ψ (1 / u) →
    P {ω | ENNReal.ofReal u < ρ ω s t} ≤ ENNReal.ofReal (Ψ (1 / u) * Real.exp (-(1 / (Ψ (1 / u) * |s - t|))))

theorem Tail.mono {ρ : Ω → ℝ → ℝ → ℝ≥0∞} {T : Set ℝ} (h : Tail P Ψ T ρ) (hST : S ⊆ T) : Tail P Ψ S ρ :=
  fun u hu hu4 s hs t ht => h u hu hu4 s (hST hs) t (hST ht)

/-- **Chaining (`S3`).** Almost surely `ρ` is uniformly continuous on `S`. -/
theorem chaining (hΨ : InT Ψ) (hSc : S.Countable) (hS : S ⊆ Icc a b) {ρ : Ω → ℝ → ℝ → ℝ≥0∞}
    (hρ : ∀ᵐ ω ∂P, IsPseudo S (ρ ω)) (hT : Tail P Ψ S ρ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ r → ρ ω s t ≤ ε := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun ω ε _ => ⟨1, one_pos, fun s hs => hs.elim⟩
  obtain ⟨e, he⟩ := hSc.exists_eq_range hne
  have hab : a ≤ b := by obtain ⟨s, hs⟩ := hne; exact (hS hs).1.trans (hS hs).2
  obtain ⟨m, hm, hmΨ⟩ := scales hΨ
  have hu : ∀ i : ℕ, ENNReal.ofReal (1 / 2 ^ i) = (2⁻¹ : ℝ≥0∞) ^ i := fun i => by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.inv_pow]
    norm_num
  -- the bad event of level `i`
  let B : ℕ → Set Ω := fun i => ⋃ p ∈ edges S m e a b i, {ω | (2⁻¹ : ℝ≥0∞) ^ i < ρ ω p.1 p.2}
  have hB : ∀ i, 3 ≤ i → P (B i) ≤
      ENNReal.ofReal ((4 * (b - a + 2) + 1) * 2 ^ m (i + 1) * Real.exp (-((m (i + 1) : ℝ) + i))) := by
    intro i hi
    have h1 : ∀ p ∈ edges S m e a b i, P {ω | (2⁻¹ : ℝ≥0∞) ^ i < ρ ω p.1 p.2} ≤
        ENNReal.ofReal (Real.exp (-((m (i + 1) : ℝ) + i))) := by
      intro p hp
      obtain ⟨hp1, hp2, hp3⟩ := edges_prop hp
      by_cases hpp : p.1 = p.2
      · have : P {ω | (2⁻¹ : ℝ≥0∞) ^ i < ρ ω p.1 p.2} = 0 := by
          refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hρ)
          intro hd
          rw [mem_ofPred_eq, hpp, hd.self _ hp2] at hω
          exact not_lt_zero hω
        rw [this]; exact zero_le
      · have h2 := scales_edge hΨ (hmΨ i).1 (hmΨ i).2 (abs_pos.2 (sub_ne_zero.2 hpp)) hp3
        have h3 : (1 : ℝ) / 2 ^ i < 1 / 4 := by
          have : (2 : ℝ) ^ 3 ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
          exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        have h4 := hT (1 / 2 ^ i) (by positivity) h3 p.1 hp1 p.2 hp2 hpp (by rw [one_div_one_div]; exact h2.1)
        rw [one_div_one_div, hu] at h4
        exact h4.trans (ENNReal.ofReal_le_ofReal h2.2)
    calc P (B i) ≤ ∑ p ∈ edges S m e a b i, P {ω | (2⁻¹ : ℝ≥0∞) ^ i < ρ ω p.1 p.2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ edges S m e a b i, ENNReal.ofReal (Real.exp (-((m (i + 1) : ℝ) + i))) := Finset.sum_le_sum h1
      _ = ENNReal.ofReal ((edges S m e a b i).card * Real.exp (-((m (i + 1) : ℝ) + i))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; exact card_edges hm e hab i)
  have hsum : ∑' i, P (B (i + 3)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => hB (i + 3) (by omega))
    exact ((summable_nat_add_iff 3).2 (scales_summable m (4 * (b - a + 2) + 1))).tsum_ofReal_ne_top
  filter_upwards [hρ, ae_eventually_notMem hsum] with ω hd hω ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  have hgood : ∀ i, J + 3 ≤ i → ∀ p ∈ edges S m e a b i, ρ ω p.1 p.2 ≤ (2⁻¹ : ℝ≥0∞) ^ i := by
    intro i hi p hp
    have h1 := hJ (i - 3) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    exact not_lt.1 fun h2 => h1 (mem_iUnion₂.2 ⟨p, hp, h2⟩)
  have hlim : Tendsto (fun i : ℕ => 5 * (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 5)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)) (Or.inr (by norm_num))
  obtain ⟨i, hi, hiJ⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (J + 3))).exists
  exact ⟨(2 ^ (m i + 1))⁻¹, by positivity, fun s hs t ht hst =>
    (chain hm hS he.le hd hgood hiJ hs ht hst).trans hi.le⟩

/-- **`S3` in the words of the paper**: `sup{ρ(s,t) : s, t ∈ S, |s-t| ≤ r} → 0` as `r → 0`, almost surely. -/
theorem chaining_sup (hΨ : InT Ψ) (hSc : S.Countable) (hS : S ⊆ Icc a b) {ρ : Ω → ℝ → ℝ → ℝ≥0∞}
    (hρ : ∀ᵐ ω ∂P, IsPseudo S (ρ ω)) (hT : Tail P Ψ S ρ) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℝ => ⨆ (s ∈ S) (t ∈ S) (_ : |s - t| ≤ r), ρ ω s t) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [chaining hΨ hSc hS hρ hT] with ω hω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr, h⟩ := hω ε hε
  filter_upwards [Ioc_mem_nhdsGT hr] with r' hr'
  exact iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst => h s hs t ht (hst.trans hr'.2)

/-- **Uniform bound.** If each `ρ(s,t)` is finite almost surely, then `ρ` is bounded on `S × S` almost surely.
(Without this hypothesis it is false: `S = {0,1}`, `ρ(0,1) = ∞`.) -/
theorem chaining_bounded (hΨ : InT Ψ) (hSc : S.Countable) (hS : S ⊆ Icc a b) {ρ : Ω → ℝ → ℝ → ℝ≥0∞}
    (hρ : ∀ᵐ ω ∂P, IsPseudo S (ρ ω)) (hT : Tail P Ψ S ρ) (hfin : ∀ s ∈ S, ∀ t ∈ S, ∀ᵐ ω ∂P, ρ ω s t < ∞) :
    ∀ᵐ ω ∂P, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ s ∈ S, ∀ t ∈ S, ρ ω s t ≤ C := by
  have hfin' : ∀ᵐ ω ∂P, ∀ s ∈ S, ∀ t ∈ S, ρ ω s t < ∞ :=
    (ae_ball_iff hSc).2 fun s hs => (ae_ball_iff hSc).2 fun t ht => hfin s hs t ht
  filter_upwards [hρ, hfin', chaining hΨ hSc hS hρ hT] with ω hd hf hω
  obtain ⟨r, hr, h⟩ := hω 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hn2 : ((2 : ℝ) ^ n)⁻¹ ≤ r := by
    rw [inv_le_comm₀ (by positivity) hr, ← one_div]
    exact hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  -- finitely many representatives
  let F : Set ℝ := q S n '' S
  have hF : F.Finite := by
    refine ((cells a b n).finite_toSet.image (rep S n)).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, mem_cells (hS hs) n, rfl⟩
  have hFS : F ⊆ S := by rintro _ ⟨s, hs, rfl⟩; exact q_mem hs n
  let C : ℝ≥0∞ := ∑ p ∈ (hF.prod hF).toFinset, ρ ω p.1 p.2
  have hC : C < ∞ := ENNReal.sum_lt_top.2 fun p hp => by
    have := (Set.Finite.mem_toFinset _).1 hp
    exact hf _ (hFS this.1) _ (hFS this.2)
  refine ⟨1 + (C + 1), by simp [hC], fun s hs t ht => ?_⟩
  have h1 : ρ ω s (q S n s) ≤ 1 := h _ hs _ (q_mem hs n) ((cell_dist rfl (cell_q hs n)).trans hn2)
  have h2 : ρ ω (q S n t) t ≤ 1 := h _ (q_mem ht n) _ ht ((cell_dist (cell_q ht n) rfl).trans hn2)
  have h3 : ρ ω (q S n s) (q S n t) ≤ C :=
    Finset.single_le_sum (f := fun p : ℝ × ℝ => ρ ω p.1 p.2) (fun _ _ => zero_le)
      ((Set.Finite.mem_toFinset _).2 (show (q S n s, q S n t) ∈ F ×ˢ F from ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩))
  calc _ ≤ _ := hd.tri _ hs _ (q_mem hs n) _ ht
    _ ≤ _ := add_le_add h1 ((hd.tri _ (q_mem hs n) _ (q_mem ht n) _ ht).trans (add_le_add h3 h2))

/-! ### Processes -/

section Process
variable {E : Type*}

/-- A process with values in a (pseudo-)metric space, increments bounded as in `Tail`: uniformly continuous on `S`. -/
theorem chaining_process [PseudoEMetricSpace E] (hΨ : InT Ψ) (hSc : S.Countable) (hS : S ⊆ Icc a b) {Y : ℝ → Ω → E}
    (hT : Tail P Ψ S fun ω s t => edist (Y s ω) (Y t ω)) :
    ∀ᵐ ω ∂P, UniformContinuousOn (fun t => Y t ω) S := by
  have hd : ∀ᵐ ω ∂P, IsPseudo S fun s t => edist (Y s ω) (Y t ω) := .of_forall fun ω =>
    ⟨fun _ _ => edist_self _, fun _ _ _ _ => edist_comm _ _, fun _ _ _ _ _ _ => edist_triangle _ _ _⟩
  filter_upwards [chaining hΨ hSc hS hd hT] with ω hω
  refine EMetric.uniformContinuousOn_iff.2 fun ε hε => ?_
  obtain ⟨ε', h0, hε'⟩ := exists_between hε
  obtain ⟨r, hr, h⟩ := hω ε' h0
  refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.2 hr, fun {s} hs {t} ht hst => (h s hs t ht ?_).trans_lt hε'⟩
  rw [edist_dist, Real.dist_eq] at hst
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).1 hst).le

/-- **Continuous extension.** `I` bounded, the tail bound on all of `I`, `S ⊆ I` countable and dense in `I`. The
extension from `S` (which uses only the values on `S`) is almost surely continuous on `I` and equal to `Y` on `S`,
and at every fixed `t ∈ I` it is `Y_t` almost surely. -/
theorem chaining_extend [MetricSpace E] [CompleteSpace E] (hΨ : InT Ψ) (hSc : S.Countable) (hSI : S ⊆ I)
    (hIS : I ⊆ closure S) (hI : I ⊆ Icc a b) {Y : ℝ → Ω → E} (hT : Tail P Ψ I fun ω s t => edist (Y s ω) (Y t ω)) :
    (∀ᵐ ω ∂P, ContinuousOn (extendFrom S fun t => Y t ω) I ∧ ∀ s ∈ S, extendFrom S (fun t => Y t ω) s = Y s ω) ∧
      ∀ t ∈ I, ∀ᵐ ω ∂P, extendFrom S (fun t => Y t ω) t = Y t ω := by
  constructor
  · filter_upwards [chaining_process hΨ hSc (hSI.trans hI) (hT.mono hSI)] with ω hω
    refine ⟨continuousOn_extendFrom hIS fun x hx => ?_, fun s hs =>
      extendFrom_eq (subset_closure hs) (hω.continuousOn s hs)⟩
    have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hIS hx)
    refine CompleteSpace.complete ((cauchy_map_iff.2 ⟨this, ?_⟩))
    refine Tendsto.mono_left hω ?_
    refine le_inf ?_ ?_
    · exact (Filter.prod_mono inf_le_left inf_le_left).trans (by
        rw [← nhds_prod_eq]; exact nhds_le_uniformity x)
    · exact (Filter.prod_mono inf_le_right inf_le_right).trans (by rw [prod_principal_principal])
  · intro t ht
    have hsub : insert t S ⊆ I := insert_subset ht hSI
    filter_upwards [chaining_process hΨ (hSc.insert t) (hsub.trans hI) (hT.mono hsub)] with ω hω
    exact extendFrom_eq (hIS ht) ((hω.continuousOn t (mem_insert _ _)).mono (subset_insert _ _))

end Process

/-! ### Tests of the statement -/

/-- The hypotheses are satisfied by the deterministic `ρ(s,t) = |s-t|` with `Ψ(x) = x`, on every `S`. -/
theorem test_dist : Tail P (fun x => x) S fun _ s t => ENNReal.ofReal |s - t| := by
  intro u hu _ s _ t _ _ hst
  rw [one_div_one_div] at hst
  have : {ω : Ω | ENNReal.ofReal u < ENNReal.ofReal |s - t|} = ∅ :=
    eq_empty_of_forall_notMem fun ω hω => absurd (ENNReal.ofReal_le_ofReal hst) (not_le.2 hω)
  rw [this, measure_empty]; exact zero_le

/-- The tail bound cannot hold for a `ρ` which jumps: `ρ(s,t) = 1` for `s ≠ t`, `S = [0,1] ∩ ℚ` or any `S` with a
sequence of pairs closer and closer, on a probability space. (So the conclusion is not obtained from a void hypothesis.) -/
theorem test_jump [IsProbabilityMeasure P] (hΨ : InT Ψ) (hSc : S.Countable) (hS : S ⊆ Icc a b)
    (hcl : ∀ r : ℝ, 0 < r → ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ |s - t| ≤ r) :
    ¬ Tail P Ψ S fun _ s t => if s = t then 0 else 1 := by
  intro hT
  have hd : ∀ᵐ _ω ∂P, IsPseudo S fun s t => if s = t then 0 else 1 := .of_forall fun ω =>
    ⟨fun _ _ => ite_eq_left rfl, fun s _ t _ => by simp only [eq_comm], fun s _ t _ r _ => by
      by_cases h1 : s = t <;> by_cases h2 : t = r <;> by_cases h3 : s = r <;> simp_all⟩
  obtain ⟨ω, hω⟩ := (chaining hΨ hSc hS hd hT).exists
  obtain ⟨r, hr, h⟩ := hω 2⁻¹ (by simp)
  obtain ⟨s, hs, t, ht, hne, hst⟩ := hcl r hr
  have := h s hs t ht hst
  rw [ite_eq_right hne] at this
  exact absurd this (by simp)

end ChargeContinuity.S3
