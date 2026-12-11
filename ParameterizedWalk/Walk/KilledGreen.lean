import ParameterizedWalk.Walk.InducedReversibility

/-!
# A Green-function bound for the chain killed on a finite set

The probabilistic core of blueprint Proposition 2.17 (with Lemma 2.17.A). Kill the chain `Yⁿ` with probability
`1/2` at each visit to a set `A ⊆ S = VGₙ`. For `z ∈ A` and `f ≥ 0` supported on `S`,

  `E_z [∑_j f(Y_j) ∏_{i ≤ j} d(Y_i)] ≤ (∑_{x ∈ S} π(x) f(x)) / π(z)`, with `d = 1/2` on `A` and `1` off `A`,

whatever the size of `S`. This is the reversibility bound `G^A(z,x)/π(x) = G^A(x,z)/π(z) ≤ …` of the blueprint
(2.39) in a form that needs neither path reversal nor the strong Markov property:

* `exists_killedSupersolution` (finite algebra): the reversed resolvent `H = d (π f + Hq)` has total mass on `A`
  at most `∑ π f`, by conservation of mass; `Φ = H/π` is a supersolution of the forward equation by reversibility
  of `q`;
* `lintegral_tsum_killed_le` (path side): a supersolution dominates the expected killed sum (first step analysis);
* `chainLaw_killed_le`: both, for the kernel of `Yⁿ` (excursions out of `S` are collapsed by the harmonic measure).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.MarkovChain ReflectedWalk.ConductanceGraph

section Algebra

variable {V : Type*}

/-- The killing weight: `1/2` on `A`, `1` off `A`. -/
noncomputable def killWeight (A : Set V) (y : V) : ℝ≥0∞ := if y ∈ A then 2⁻¹ else 1

lemma killWeight_of_notMem {A : Set V} {y : V} (h : y ∉ A) : killWeight A y = 1 := ite_eq_right h

variable (S : Finset V) (A : Set V) (q : V → V → ℝ≥0∞) (s : V → ℝ≥0∞)

/-- The iterates of the reversed resolvent equation `H = d (s + H q)` on `S`. -/
noncomputable def resolventIter : ℕ → V → ℝ≥0∞
  | 0, _ => 0
  | J + 1, y => killWeight A y * (s y + ∑ v ∈ S, resolventIter J v * q v y)

lemma resolventIter_succ (J : ℕ) (y : V) :
    resolventIter S A q s (J + 1) y =
      killWeight A y * (s y + ∑ v ∈ S, resolventIter S A q s J v * q v y) := rfl

lemma resolventIter_le_succ (J : ℕ) (y : V) :
    resolventIter S A q s J y ≤ resolventIter S A q s (J + 1) y := by
  induction J generalizing y with
  | zero => exact zero_le
  | succ J ih =>
    rw [resolventIter_succ S A q s (J + 1), resolventIter_succ S A q s J]
    gcongr with v _
    exact ih v

lemma monotone_resolventIter (y : V) : Monotone fun J => resolventIter S A q s J y :=
  monotone_nat_of_le_succ fun J => resolventIter_le_succ S A q s J y

variable {S A q s}

lemma resolventIter_ne_top (hq : ∀ v ∈ S, ∀ y ∈ S, q v y ≠ ⊤) (hs : ∀ y ∈ S, s y ≠ ⊤) (J : ℕ) :
    ∀ y ∈ S, resolventIter S A q s J y ≠ ⊤ := by
  induction J with
  | zero => exact fun _ _ => ENNReal.zero_ne_top
  | succ J ih =>
    intro y hy
    rw [resolventIter_succ]
    refine ENNReal.mul_ne_top ?_ (ENNReal.add_ne_top.mpr ⟨hs y hy, ?_⟩)
    · unfold killWeight
      split_ifs <;> simp
    · exact (ENNReal.sum_lt_top.mpr fun v hv =>
        ENNReal.mul_lt_top (ih v hv).lt_top (hq v hv y hy).lt_top).ne

/-- Conservation of mass: the mass that the iterates put on `A` (where half of it is killed) is at most
the total source. -/
lemma sum_resolventIter_inter_le (hq : ∀ v ∈ S, ∑ y ∈ S, q v y = 1) (hs : ∀ y ∈ S, s y ≠ ⊤) (J : ℕ) :
    ∑ y ∈ S, (if y ∈ A then resolventIter S A q s (J + 1) y else 0) ≤ ∑ y ∈ S, s y := by
  have hqtop : ∀ v ∈ S, ∀ y ∈ S, q v y ≠ ⊤ := fun v hv y hy => by
    have h : q v y ≤ 1 := by
      rw [← hq v hv]
      exact Finset.single_le_sum (f := q v) (fun _ _ => zero_le) hy
    exact (h.trans_lt ENNReal.one_lt_top).ne
  have hpt : ∀ y, resolventIter S A q s (J + 1) y +
      (if y ∈ A then resolventIter S A q s (J + 1) y else 0) =
        s y + ∑ v ∈ S, resolventIter S A q s J v * q v y := by
    intro y
    rw [resolventIter_succ]
    by_cases hy : y ∈ A
    · simp only [killWeight, hy, ite_true]
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    · simp [killWeight, hy]
  have hsum : ∑ y ∈ S, resolventIter S A q s (J + 1) y +
      ∑ y ∈ S, (if y ∈ A then resolventIter S A q s (J + 1) y else 0) =
        ∑ y ∈ S, s y + ∑ v ∈ S, resolventIter S A q s J v := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_add_distrib,
      Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, hq v hv, mul_one]
  have hfin : ∑ y ∈ S, resolventIter S A q s (J + 1) y ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun y hy => (resolventIter_ne_top hqtop hs (J + 1) y hy).lt_top).ne
  have hle : ∑ v ∈ S, resolventIter S A q s J v ≤ ∑ y ∈ S, resolventIter S A q s (J + 1) y :=
    Finset.sum_le_sum fun y _ => resolventIter_le_succ S A q s J y
  refine (ENNReal.add_le_add_iff_left hfin).mp ?_
  rw [hsum, add_comm]
  gcongr

/-- **The supersolution.** Let `q` be a stochastic matrix on the finite set `S`, reversible for `w`, and
`f ≥ 0` finite on `S`. There is `Φ` with `d (f + qΦ) ≤ Φ` on `S` and `w(z) Φ(z) ≤ ∑_S w f` for `z ∈ A ∩ S`. -/
theorem exists_killedSupersolution {w f : V → ℝ≥0∞} (hq : ∀ v ∈ S, ∑ y ∈ S, q v y = 1)
    (hrev : ∀ y ∈ S, ∀ v ∈ S, w y * q y v = w v * q v y) (hw0 : ∀ y ∈ S, w y ≠ 0)
    (hwtop : ∀ y ∈ S, w y ≠ ⊤) (hf : ∀ y ∈ S, f y ≠ ⊤) :
    ∃ Φ : V → ℝ≥0∞,
      (∀ y ∈ S, killWeight A y * (f y + ∑ v ∈ S, q y v * Φ v) ≤ Φ y) ∧
        ∀ z ∈ S, z ∈ A → w z * Φ z ≤ ∑ x ∈ S, w x * f x := by
  set s₀ : V → ℝ≥0∞ := fun y => w y * f y with hs₀
  have hs₀top : ∀ y ∈ S, s₀ y ≠ ⊤ := fun y hy => ENNReal.mul_ne_top (hwtop y hy) (hf y hy)
  set H : ℕ → V → ℝ≥0∞ := resolventIter S A q s₀ with hH
  set Hs : V → ℝ≥0∞ := fun y => ⨆ J, H J y with hHs
  have hmono : ∀ y, Monotone fun J => H J y := monotone_resolventIter S A q s₀
  -- the fixed point inequality for the supremum
  have hfix : ∀ y, killWeight A y * (s₀ y + ∑ v ∈ S, Hs v * q v y) ≤ Hs y := by
    intro y
    have e : ∑ v ∈ S, Hs v * q v y = ⨆ J, ∑ v ∈ S, H J v * q v y := by
      simp only [hHs, ENNReal.iSup_mul]
      exact ENNReal.finsetSum_iSup_of_monotone fun v =>
        fun _ _ hJ => mul_le_mul_left (hmono v hJ) _
    rw [e, ENNReal.add_iSup, ENNReal.mul_iSup]
    exact iSup_le fun J => le_iSup (fun J => H J y) (J + 1)
  refine ⟨fun y => (w y)⁻¹ * Hs y, fun y hy => ?_, fun z hz hzA => ?_⟩
  · have hinv : (w y)⁻¹ * w y = 1 := ENNReal.inv_mul_cancel (hw0 y hy) (hwtop y hy)
    have hterm : ∀ v ∈ S, q y v * ((w v)⁻¹ * Hs v) = (w y)⁻¹ * (Hs v * q v y) := by
      intro v hv
      have hinv' : w v * (w v)⁻¹ = 1 := ENNReal.mul_inv_cancel (hw0 v hv) (hwtop v hv)
      calc q y v * ((w v)⁻¹ * Hs v)
          = (w y)⁻¹ * w y * q y v * ((w v)⁻¹ * Hs v) := by rw [hinv, one_mul]
        _ = (w y)⁻¹ * (w y * q y v) * ((w v)⁻¹ * Hs v) := by ring
        _ = (w y)⁻¹ * (w v * q v y) * ((w v)⁻¹ * Hs v) := by rw [hrev y hy v hv]
        _ = (w y)⁻¹ * (w v * (w v)⁻¹) * (Hs v * q v y) := by ring
        _ = (w y)⁻¹ * (Hs v * q v y) := by rw [hinv', mul_one]
    have hf' : f y = (w y)⁻¹ * s₀ y := by
      rw [hs₀, ← mul_assoc, hinv, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hf', ← mul_add, mul_left_comm]
    show (w y)⁻¹ * (killWeight A y * (s₀ y + ∑ i ∈ S, Hs i * q i y)) ≤ (w y)⁻¹ * Hs y
    gcongr
    exact hfix y
  · have hHle : Hs z ≤ ∑ x ∈ S, s₀ x := by
      refine iSup_le fun J => ?_
      cases J with
      | zero => exact zero_le
      | succ J =>
        have h1 := sum_resolventIter_inter_le (A := A) hq hs₀top J
        refine le_trans ?_ h1
        have h2 := Finset.single_le_sum
          (f := fun y => if y ∈ A then resolventIter S A q s₀ (J + 1) y else 0)
          (fun _ _ => zero_le) hz
        simpa only [hzA, ite_true] using h2
    calc w z * ((w z)⁻¹ * Hs z) = Hs z := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (hw0 z hz) (hwtop z hz), one_mul]
      _ ≤ ∑ x ∈ S, w x * f x := hHle

end Algebra

section Path

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

/-- The survival weight `∏_{i ≤ j} d(ω_i)` of a path. -/
noncomputable def killedProduct (d : V → ℝ≥0∞) (ω : ℕ → V) (j : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range (j + 1), d (ω i)

lemma measurable_killedProduct (d : V → ℝ≥0∞) (j : ℕ) :
    Measurable fun ω : ℕ → V => killedProduct d ω j :=
  Finset.measurable_prod _ fun i _ => (measurable_of_countable d).comp (measurable_pi_apply i)

/-- Truncated killed sum. -/
private noncomputable def killedPartial (d f : V → ℝ≥0∞) (J : ℕ) (ω : ℕ → V) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range J, f (ω j) * killedProduct d ω j

private lemma measurable_killedPartial (d f : V → ℝ≥0∞) (J : ℕ) :
    Measurable (killedPartial d f J) :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_of_countable f).comp (measurable_pi_apply j)).mul (measurable_killedProduct d j)

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
private lemma killedPartial_succ_cons (d f : V → ℝ≥0∞) (J : ℕ) (y : V) (q : ℕ → V) :
    killedPartial d f (J + 1) (consPath y q) = d y * (f y + killedPartial d f J q) := by
  have hprod : ∀ j, killedProduct d (consPath y q) (j + 1) = d y * killedProduct d q j := by
    intro j
    simp only [killedProduct]
    rw [Finset.prod_range_succ' _ (j + 1)]
    simp only [consPath_succ, consPath_zero]
    rw [mul_comm]
  have h0 : killedProduct d (consPath y q) 0 = d y := by simp [killedProduct]
  simp only [killedPartial]
  rw [Finset.sum_range_succ', mul_add, add_comm, Finset.mul_sum]
  simp only [consPath_succ, consPath_zero, hprod, h0]
  congr 1
  · rw [mul_comm]
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- **A supersolution dominates the expected killed sum** (first step analysis). -/
theorem lintegral_tsum_killed_le (κ : Kernel V V) [IsMarkovKernel κ] {d f Φ : V → ℝ≥0∞}
    (h : ∀ y, d y * (f y + ∫⁻ u, Φ u ∂κ y) ≤ Φ y) (z : V) :
    ∫⁻ ω, ∑' j, f (ω j) * killedProduct d ω j ∂chainLaw κ z ≤ Φ z := by
  have htrunc : ∀ J y, ∫⁻ ω, killedPartial d f J ω ∂chainLaw κ y ≤ Φ y := by
    intro J
    induction J with
    | zero => exact fun y => by simp [killedPartial]
    | succ J ih =>
      intro y
      have hK := measurable_killedPartial d f J
      rw [chainLaw_eq_map_consPath, lintegral_map (measurable_killedPartial d f (J + 1))
        (measurable_consPath y)]
      simp_rw [killedPartial_succ_cons]
      calc ∫⁻ a, d y * (f y + killedPartial d f J a) ∂(pathKernel κ ∘ₘ κ y)
          = d y * ∫⁻ a, (f y + killedPartial d f J a) ∂(pathKernel κ ∘ₘ κ y) :=
            lintegral_const_mul _ (hK.const_add _)
        _ = d y * (f y + ∫⁻ a, killedPartial d f J a ∂(pathKernel κ ∘ₘ κ y)) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ d y * (f y + ∫⁻ u, Φ u ∂κ y) := by
            gcongr
            rw [Measure.lintegral_bind (pathKernel κ).aemeasurable hK.aemeasurable]
            refine lintegral_mono fun u => ?_
            rw [pathKernel_apply]
            exact ih u
        _ ≤ Φ y := h y
  have e : ∀ ω : ℕ → V, ∑' j, f (ω j) * killedProduct d ω j = ⨆ J, killedPartial d f J ω :=
    fun ω => ENNReal.tsum_eq_iSup_nat
  simp_rw [e]
  rw [lintegral_iSup (fun J => measurable_killedPartial d f J) ?_]
  · exact iSup_le fun J => htrunc J z
  · intro J J' hJ ω
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hJ)

end Path

section Chain

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  (G : ConductanceGraph V) (hG : G.toSimpleGraph.Connected)

/-- **The Green-function bound for `Yⁿ` killed at `A`.** For `z ∈ A ⊆ S` and `f ≥ 0` supported on `S` and
finite: `π(z) E_z [∑_j f(Y_j) ∏_{i ≤ j} d(Y_i)] ≤ ∑_{x ∈ S} π(x) f(x)`. -/
theorem chainLaw_killed_le {S : Finset V} (hS : S.Nonempty) {A : Set V} (hAS : A ⊆ ↑S)
    {f : V → ℝ≥0∞} (hf0 : ∀ y, y ∉ S → f y = 0) (hf : ∀ y ∈ S, f y ≠ ⊤) {z : V} (hz : z ∈ S)
    (hzA : z ∈ A) :
    ENNReal.ofReal (G.pi z) *
        ∫⁻ ω, ∑' j, f (ω j) * killedProduct (killWeight A) ω j ∂chainLaw (G.stepKernel hG hS) z ≤
      ∑ x ∈ S, ENNReal.ofReal (G.pi x) * f x := by
  set q : V → V → ℝ≥0∞ := fun v y => ENNReal.ofReal (G.inducedTransProb hG S v y) with hqdef
  set w : V → ℝ≥0∞ := fun v => ENNReal.ofReal (G.pi v) with hwdef
  have hq : ∀ v ∈ S, ∑ y ∈ S, q v y = 1 := by
    intro v _
    have e : ∑' y, G.inducedTransProb hG S v y = ∑ y ∈ S, G.inducedTransProb hG S v y :=
      tsum_eq_sum fun y hy => G.inducedTransProb_of_not_mem_right hG hy
    rw [hqdef, ← ENNReal.ofReal_sum_of_nonneg fun y _ => G.inducedTransProb_nonneg hG hS v y, ← e,
      G.tsum_inducedTransProb hG hS v, ENNReal.ofReal_one]
  have hrev : ∀ y ∈ S, ∀ v ∈ S, w y * q y v = w v * q v y := by
    intro y hy v hv
    simp only [hwdef, hqdef]
    rw [← ENNReal.ofReal_mul (G.pi_nonneg y), ← ENNReal.ofReal_mul (G.pi_nonneg v),
      pi_mul_inducedTransProb_symm G hG hS hy hv]
  have hw0 : ∀ y ∈ S, w y ≠ 0 := fun y _ =>
    (ENNReal.ofReal_pos.mpr (G.pi_pos_of_connected hG y)).ne'
  have hwtop : ∀ y ∈ S, w y ≠ ⊤ := fun y _ => ENNReal.ofReal_ne_top
  obtain ⟨Φ, hΦ, hΦz⟩ := exists_killedSupersolution (A := A) hq hrev hw0 hwtop hf
  set Φ' : V → ℝ≥0∞ := fun y =>
    if y ∈ S then Φ y else ∑ v ∈ S, ENNReal.ofReal (G.harmonicMeasure hG S y v) * Φ v with hΦ'
  have hΦ'S : ∀ y ∈ S, Φ' y = Φ y := fun y hy => ite_eq_left hy
  have hint : ∀ y, ∫⁻ u, Φ' u ∂(G.stepKernel hG hS y) =
      ∑' u, Φ' u * ENNReal.ofReal (G.transProb hG S y u) := by
    intro y
    rw [lintegral_countable']
    simp_rw [G.stepKernel_singleton hG hS]
  have hsuper : ∀ y, killWeight A y * (f y + ∫⁻ u, Φ' u ∂(G.stepKernel hG hS y)) ≤ Φ' y := by
    intro y
    rw [hint]
    by_cases hy : y ∈ S
    · have hsplit : ∀ u, Φ' u * ENNReal.ofReal (G.transProb hG S y u) =
          (if u ∈ S then ENNReal.ofReal (G.c y u / G.pi y) * Φ u else 0) +
            ∑ v ∈ S, ENNReal.ofReal (G.jumpTerm hG S y v u) * Φ v := by
        intro u
        rw [G.transProb_of_mem hG hy]
        by_cases hu : u ∈ S
        · simp only [hΦ'S u hu, hu, ite_true, jumpTerm, ENNReal.ofReal_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [mul_comm]
        · simp only [hΦ', hu, ite_false, zero_add, jumpTerm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [ENNReal.ofReal_mul (div_nonneg (G.c_nonneg y u) (G.pi_nonneg y))]
          ring
      have hkey : ∑' u, Φ' u * ENNReal.ofReal (G.transProb hG S y u) = ∑ v ∈ S, q y v * Φ v := by
        simp_rw [hsplit]
        rw [ENNReal.tsum_add, tsum_eq_sum (s := S) fun u hu => ite_eq_right hu,
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [ite_eq_left hv, ENNReal.tsum_mul_right, ← add_mul]
        congr 1
        simp only [hqdef]
        rw [G.inducedTransProb_of_mem_of_mem hG hy hv,
          ENNReal.ofReal_add (div_nonneg (G.c_nonneg y v) (G.pi_nonneg y))
            (tsum_nonneg (G.jumpTerm_nonneg hG hS y v)),
          ENNReal.ofReal_tsum_of_nonneg (G.jumpTerm_nonneg hG hS y v)
            (G.summable_jumpTerm hG hS y v)]
      rw [hkey, hΦ'S y hy]
      exact hΦ y hy
    · have hyA : y ∉ A := fun h => hy (hAS h)
      rw [killWeight_of_notMem hyA, one_mul, hf0 y hy, zero_add,
        tsum_eq_sum (s := S) fun u hu => by
          rw [G.transProb_of_not_mem_of_not_mem hG hy hu, ENNReal.ofReal_zero, mul_zero]]
      simp only [hΦ', hy, ite_false]
      refine (Finset.sum_congr rfl fun u hu => ?_).le
      rw [ite_eq_left hu, G.transProb_of_not_mem_of_mem hG hy hu, mul_comm]
  calc ENNReal.ofReal (G.pi z) *
        ∫⁻ ω, ∑' j, f (ω j) * killedProduct (killWeight A) ω j ∂chainLaw (G.stepKernel hG hS) z
      ≤ w z * Φ' z := by
        gcongr
        exact lintegral_tsum_killed_le _ hsuper z
    _ = w z * Φ z := by rw [hΦ'S z hz]
    _ ≤ ∑ x ∈ S, ENNReal.ofReal (G.pi x) * f x := hΦz z hz hzA

end Chain

end ParameterizedWalk
