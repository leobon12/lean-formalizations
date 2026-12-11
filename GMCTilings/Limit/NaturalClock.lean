import GMCTilings.Interfaces.Inputs
import GMCTilings.Limit.Levy
import ParameterizedWalk.Path.PathSpaceTopology

/-!
# The natural-clock path `Y^ε` of (7.2), T6 §7.1

For jump times `A_0 = 0 < A_1 < ⋯ → ∞`, `timeLine A` is the increasing piecewise linear homeomorphism of `[0,∞)` with `n ↦ A_n`, and
`natPath A x` traverses edge `j` linearly on `[A_j, A_{j+1}]`, so `natPath A x (timeLine A u) = polyLine x u`. With the deterministic clock
`C_n = n t₀` this is T6's `X^ε = Y^ε ∘ λ_ε`, where `λ_ε(t) = timeLine A (t/t₀)`: `interpPath_apply_eq`, and `abs_timeLine_sub_le` is the bound
`sup_{t ≤ T} |λ_ε(t) - t| ≤ max_{n ≤ N} |A_n - C_n|` of Proposition 7.4. A trajectory with bad times gets the constant path; by nonexplosion this is a
null event (T7 (In7)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- Jump times: `A_0 = 0`, strictly increasing, unbounded. -/
structure GoodTimes (A : ℕ → ℝ≥0) : Prop where
  zero : A 0 = 0
  strictMono : StrictMono A
  tendsto : Tendsto A atTop atTop

/-- The linear interpolation of `n ↦ A n`. -/
noncomputable def timeLine (A : ℕ → ℝ≥0) (u : ℝ≥0) : ℝ≥0 :=
  A ⌊u⌋₊ + (u - ⌊u⌋₊) * (A (⌊u⌋₊ + 1) - A ⌊u⌋₊)

lemma timeLine_eq_on {A : ℕ → ℝ≥0} (hA : Monotone A) {n : ℕ} {u : ℝ≥0} (hu : u ∈ Icc (n : ℝ≥0) (n + 1)) :
    timeLine A u = A n + (u - n) * (A (n + 1) - A n) := by
  rcases eq_or_lt_of_le hu.2 with h | h
  · subst h
    have hf : ⌊(n : ℝ≥0) + 1⌋₊ = n + 1 := by
      have := Nat.floor_natCast (R := ℝ≥0) (n + 1)
      push_cast at this
      exact this
    have hle : A n ≤ A (n + 1) := hA (Nat.le_succ n)
    simp only [timeLine, hf]
    push_cast
    simp [add_tsub_cancel_of_le hle]
  · have hf : ⌊u⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨hu.1, h⟩
    simp only [timeLine, hf]

lemma coe_timeLine_eq_on {A : ℕ → ℝ≥0} (hA : Monotone A) {n : ℕ} {u : ℝ≥0} (hu : u ∈ Icc (n : ℝ≥0) (n + 1)) :
    (timeLine A u : ℝ) = A n + ((u : ℝ) - n) * ((A (n + 1) : ℝ) - A n) := by
  rw [timeLine_eq_on hA hu]
  have h1 : ((u - n : ℝ≥0) : ℝ) = (u : ℝ) - n := by
    rw [NNReal.coe_sub hu.1]; simp
  have h2 : ((A (n + 1) - A n : ℝ≥0) : ℝ) = (A (n + 1) : ℝ) - A n := NNReal.coe_sub (hA (Nat.le_succ n))
  rw [NNReal.coe_add, NNReal.coe_mul, h1, h2]

theorem continuous_timeLine {A : ℕ → ℝ≥0} (hA : Monotone A) : Continuous (timeLine A) := by
  refine LocallyFinite.continuous (f := fun n : ℕ => Icc (n : ℝ≥0) (n + 1)) ?_ ?_
    (fun _ => isClosed_Icc) fun n => ?_
  · intro a
    refine ⟨Iio ((⌊a⌋₊ : ℝ≥0) + 1), Iio_mem_nhds (Nat.lt_floor_add_one a),
      (Set.finite_Iic ⌊a⌋₊).subset ?_⟩
    rintro n ⟨b, hb1, hb2⟩
    have h1 : (n : ℝ≥0) < (⌊a⌋₊ : ℝ≥0) + 1 := lt_of_le_of_lt hb1.1 hb2
    have h2 : n < ⌊a⌋₊ + 1 := by exact_mod_cast h1
    exact Nat.lt_succ_iff.1 h2
  · ext t
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊t⌋₊, Nat.floor_le zero_le, (Nat.lt_floor_add_one t).le⟩
  · have : ContinuousOn (fun u : ℝ≥0 => A n + (u - n) * (A (n + 1) - A n)) (Icc (n : ℝ≥0) (n + 1)) := by
      fun_prop
    exact this.congr fun u hu => timeLine_eq_on hA hu

lemma timeLine_natCast {A : ℕ → ℝ≥0} (hA : Monotone A) (n : ℕ) : timeLine A n = A n := by
  rw [timeLine_eq_on hA (u := n) (n := n) ⟨le_rfl, by simp⟩]
  simp

lemma GoodTimes.monotone {A : ℕ → ℝ≥0} (hA : GoodTimes A) : Monotone A := hA.strictMono.monotone

/-- The piece `[A_n, A_{n+1})` containing a time. -/
lemma GoodTimes.exists_piece {A : ℕ → ℝ≥0} (hA : GoodTimes A) (t : ℝ≥0) : ∃ n, A n ≤ t ∧ t < A (n + 1) := by
  classical
  have hex : ∃ n, t < A n := (hA.tendsto.eventually (eventually_gt_atTop t)).exists
  set m := Nat.find hex with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hm, h0, hA.zero] at this
    exact not_lt_of_ge zero_le this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨n, ?_, ?_⟩
  · have := Nat.find_min hex (m := n) (by omega)
    exact not_lt.1 this
  · have := Nat.find_spec hex
    rw [← hm, hn] at this
    exact this

lemma GoodTimes.timeLine_piece {A : ℕ → ℝ≥0} (hA : GoodTimes A) {n : ℕ} {t : ℝ≥0} (h1 : A n ≤ t) (h2 : t < A (n + 1)) :
    let u : ℝ≥0 := n + (t - A n) / (A (n + 1) - A n)
    u ∈ Ico (n : ℝ≥0) (n + 1) ∧ timeLine A u = t := by
  intro u
  have hpos : 0 < A (n + 1) - A n := tsub_pos_of_lt (lt_of_le_of_lt h1 h2)
  have hfrac : (t - A n) / (A (n + 1) - A n) < 1 := by
    rw [div_lt_one hpos]
    exact tsub_lt_tsub_right_of_le h1 h2
  have hu : u ∈ Ico (n : ℝ≥0) (n + 1) := ⟨le_self_add, by simpa [u] using hfrac⟩
  refine ⟨hu, ?_⟩
  rw [timeLine_eq_on hA.monotone ⟨hu.1, hu.2.le⟩]
  simp only [u, add_tsub_cancel_left]
  rw [div_mul_cancel₀ _ hpos.ne', add_tsub_cancel_of_le h1]

theorem GoodTimes.strictMono_timeLine {A : ℕ → ℝ≥0} (hA : GoodTimes A) : StrictMono (timeLine A) := by
  intro u v huv
  have hun : u ∈ Icc (⌊u⌋₊ : ℝ≥0) (⌊u⌋₊ + 1) := ⟨Nat.floor_le zero_le, (Nat.lt_floor_add_one u).le⟩
  have hvn : v ∈ Icc (⌊v⌋₊ : ℝ≥0) (⌊v⌋₊ + 1) := ⟨Nat.floor_le zero_le, (Nat.lt_floor_add_one v).le⟩
  have hreal : (timeLine A u : ℝ) < timeLine A v := by
    rw [coe_timeLine_eq_on hA.monotone hun, coe_timeLine_eq_on hA.monotone hvn]
    have hle : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv.le
    have hu1 : ((⌊u⌋₊ : ℝ≥0) : ℝ) ≤ u := by exact_mod_cast hun.1
    have hu2 : (u : ℝ) < (⌊u⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one u
    have hv1 : ((⌊v⌋₊ : ℝ≥0) : ℝ) ≤ v := by exact_mod_cast hvn.1
    have hv2 : (v : ℝ) ≤ (⌊v⌋₊ : ℝ) + 1 := by exact_mod_cast hvn.2
    have huvr : (u : ℝ) < v := by exact_mod_cast huv
    have hs : ∀ n, (A n : ℝ) < A (n + 1) := fun n => by exact_mod_cast hA.strictMono (Nat.lt_succ_self n)
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq]
      push_cast at hu1 hv1 ⊢
      nlinarith [hs ⌊u⌋₊]
    · have h1 : (A (⌊u⌋₊ + 1) : ℝ) ≤ A ⌊v⌋₊ := by exact_mod_cast hA.monotone hlt
      push_cast at hu1 hv1 ⊢
      have h3 : ((u : ℝ) - ⌊u⌋₊) * ((A (⌊u⌋₊ + 1) : ℝ) - A ⌊u⌋₊) < 1 * ((A (⌊u⌋₊ + 1) : ℝ) - A ⌊u⌋₊) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith [hs ⌊u⌋₊])
      have h4 : 0 ≤ ((v : ℝ) - ⌊v⌋₊) * ((A (⌊v⌋₊ + 1) : ℝ) - A ⌊v⌋₊) :=
        mul_nonneg (by linarith) (by linarith [hs ⌊v⌋₊])
      linarith
  exact_mod_cast hreal

theorem GoodTimes.surjective_timeLine {A : ℕ → ℝ≥0} (hA : GoodTimes A) : Function.Surjective (timeLine A) := by
  intro t
  obtain ⟨n, h1, h2⟩ := hA.exists_piece t
  exact ⟨_, (hA.timeLine_piece h1 h2).2⟩

/-- `timeLine A` as an order isomorphism. -/
noncomputable def GoodTimes.timeIso {A : ℕ → ℝ≥0} (hA : GoodTimes A) : ℝ≥0 ≃o ℝ≥0 :=
  hA.strictMono_timeLine.orderIsoOfSurjective _ hA.surjective_timeLine

@[simp] lemma GoodTimes.timeIso_apply {A : ℕ → ℝ≥0} (hA : GoodTimes A) (u : ℝ≥0) : hA.timeIso u = timeLine A u := rfl

open Classical in
/-- The path traversing edge `j` linearly on `[A_j, A_{j+1}]`; the constant path if the times are bad. -/
noncomputable def natPath (A : ℕ → ℝ≥0) (x : ℕ → Euc d) : PathSpace d :=
  if hA : GoodTimes A then
    ⟨⟨fun t => polyLine x (hA.timeIso.symm t), (continuous_polyLine x).comp hA.timeIso.symm.continuous⟩⟩
  else ⟨ContinuousMap.const _ (x 0)⟩

lemma natPath_timeLine {A : ℕ → ℝ≥0} (hA : GoodTimes A) (x : ℕ → Euc d) (u : ℝ≥0) :
    (natPath A x).path (timeLine A u) = polyLine x u := by
  have : (natPath A x).path (timeLine A u) = polyLine x (hA.timeIso.symm (hA.timeIso u)) := by
    simp only [natPath, hA, dite_true]
    rfl
  rw [this, OrderIso.symm_apply_apply]

/-- The path `Y` on the piece `[A_n, A_{n+1})`. -/
lemma natPath_apply_of_mem {A : ℕ → ℝ≥0} (hA : GoodTimes A) (x : ℕ → Euc d) {n : ℕ} {t : ℝ≥0} (h1 : A n ≤ t) (h2 : t < A (n + 1)) :
    (natPath A x).path t = x n + (((t : ℝ) - A n) / ((A (n + 1) : ℝ) - A n)) • (x (n + 1) - x n) := by
  obtain ⟨hu, hT⟩ := hA.timeLine_piece h1 h2
  set u : ℝ≥0 := n + (t - A n) / (A (n + 1) - A n) with huD
  rw [← hT, natPath_timeLine hA, polyLine_eq_on x ⟨hu.1, hu.2.le⟩, hT]
  congr 2
  have hle : A n ≤ A (n + 1) := hA.monotone (Nat.le_succ n)
  simp only [huD]
  push_cast [NNReal.coe_sub hle, NNReal.coe_sub h1]
  ring

/-- `X = Y ∘ λ`, Proposition 7.4. -/
lemma interpPath_apply_eq {A : ℕ → ℝ≥0} (hA : GoodTimes A) (x : ℕ → Euc d) (t₀ t : ℝ≥0) :
    (interpPath t₀ x).path t = (natPath A x).path (timeLine A (t / t₀)) := by
  rw [natPath_timeLine hA]
  rfl

/-- `sup_{t ≤ T} |λ(t) - t| ≤ max_{n ≤ N} |A_n - C_n|`, Proposition 7.4. -/
lemma abs_timeLine_sub_le {A : ℕ → ℝ≥0} (hA : Monotone A) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {t : ℝ≥0} {N : ℕ} {r : ℝ}
    (ht : t / t₀ < N) (hr : ∀ n ≤ N, |(A n : ℝ) - n * t₀| ≤ r) :
    |(timeLine A (t / t₀) : ℝ) - t| ≤ r := by
  set u := t / t₀ with hu
  set n := ⌊u⌋₊ with hn
  have hun : u ∈ Icc (n : ℝ≥0) (n + 1) := ⟨Nat.floor_le zero_le, (Nat.lt_floor_add_one u).le⟩
  have hnN : n + 1 ≤ N := by
    have : n < N := (Nat.floor_lt zero_le).2 ht
    omega
  have h0 := abs_le.1 (hr n (by omega))
  have h1 := abs_le.1 (hr (n + 1) hnN)
  have ht' : (t : ℝ) = (u : ℝ) * t₀ := by
    have : t = u * t₀ := by rw [hu, div_mul_cancel₀ _ ht₀.ne']
    exact_mod_cast this
  have hs0 : ((n : ℝ≥0) : ℝ) ≤ u := by exact_mod_cast hun.1
  have hs1 : (u : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hun.2
  push_cast at hs0 h1
  rw [coe_timeLine_eq_on hA hun, ht']
  set s : ℝ := (u : ℝ) - n with hs
  have hs0' : 0 ≤ s := by rw [hs]; linarith
  have hs1' : 0 ≤ 1 - s := by rw [hs]; linarith
  have hid : (A n : ℝ) + ((u : ℝ) - n) * ((A (n + 1) : ℝ) - A n) - (u : ℝ) * t₀ =
      (1 - s) * ((A n : ℝ) - n * t₀) + s * ((A (n + 1) : ℝ) - ((n : ℝ) + 1) * t₀) := by
    rw [hs]; ring
  rw [hid, abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

lemma goodTimes_iff {A : ℕ → ℝ≥0} :
    GoodTimes A ↔ A 0 = 0 ∧ (∀ n, A n < A (n + 1)) ∧ ∀ C : ℕ, ∃ n, (C : ℝ≥0) ≤ A n := by
  constructor
  · intro h
    exact ⟨h.zero, fun n => h.strictMono (Nat.lt_succ_self n), fun C =>
      (h.tendsto.eventually (eventually_ge_atTop (C : ℝ≥0))).exists⟩
  · rintro ⟨h0, h1, h2⟩
    have hmono := strictMono_nat_of_lt_succ h1
    refine ⟨h0, hmono, tendsto_atTop_atTop_of_monotone hmono.monotone fun b => ?_⟩
    obtain ⟨n, hn⟩ := h2 ⌈b⌉₊
    exact ⟨n, (Nat.le_ceil b).trans hn⟩

lemma measurableSet_goodTimes : MeasurableSet {A : ℕ → ℝ≥0 | GoodTimes A} := by
  have : {A : ℕ → ℝ≥0 | GoodTimes A} = {A | A 0 = 0} ∩ (⋂ n, {A | A n < A (n + 1)}) ∩ ⋂ C : ℕ, ⋃ n, {A | (C : ℝ≥0) ≤ A n} := by
    ext A
    simp only [mem_ofPred_eq, goodTimes_iff, mem_inter_iff, mem_iInter, mem_iUnion, and_assoc]
  rw [this]
  refine ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (MeasurableSet.iInter fun n => measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply (n + 1)))).inter
    (MeasurableSet.iInter fun C => MeasurableSet.iUnion fun n => measurableSet_le measurable_const (measurable_pi_apply n))

/-- The path `Y` is a measurable function of the times and of the sequence. -/
theorem measurable_natPath : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => natPath p.1 p.2 := by
  classical
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  intro s hs
  have hG : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → Euc d) | GoodTimes p.1} := measurable_fst measurableSet_goodTimes
  let F : ℕ → (ℕ → ℝ≥0) × (ℕ → Euc d) → Euc d := fun n p =>
    p.2 n + (((t : ℝ) - p.1 n) / ((p.1 (n + 1) : ℝ) - p.1 n)) • (p.2 (n + 1) - p.2 n)
  have hF : ∀ n, Measurable (F n) := by
    intro n
    have h1 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => p.2 n := (measurable_pi_apply n).comp measurable_snd
    have h2 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => p.2 (n + 1) := (measurable_pi_apply (n + 1)).comp measurable_snd
    have h3 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => ((p.1 n : ℝ≥0) : ℝ) :=
      measurable_coe_nnreal_real.comp ((measurable_pi_apply n).comp measurable_fst)
    have h4 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => ((p.1 (n + 1) : ℝ≥0) : ℝ) :=
      measurable_coe_nnreal_real.comp ((measurable_pi_apply (n + 1)).comp measurable_fst)
    exact h1.add (((measurable_const.sub h3).div (h4.sub h3)).smul (h2.sub h1))
  have hset : (fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => (natPath p.1 p.2).path t) ⁻¹' s =
      ({p : (ℕ → ℝ≥0) × (ℕ → Euc d) | GoodTimes p.1}ᶜ ∩ (fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => p.2 0) ⁻¹' s) ∪
        ⋃ n, ({p : (ℕ → ℝ≥0) × (ℕ → Euc d) | GoodTimes p.1} ∩
          {p : (ℕ → ℝ≥0) × (ℕ → Euc d) | p.1 n ≤ t ∧ t < p.1 (n + 1)}) ∩ F n ⁻¹' s := by
    ext p
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
    by_cases hp : GoodTimes p.1
    · obtain ⟨m, hm1, hm2⟩ := hp.exists_piece t
      constructor
      · intro hmem
        refine Or.inr ⟨m, ⟨hp, hm1, hm2⟩, ?_⟩
        rwa [natPath_apply_of_mem hp p.2 hm1 hm2] at hmem
      · rintro (⟨h, -⟩ | ⟨n, ⟨-, hn1, hn2⟩, hmem⟩)
        · exact absurd hp h
        · rwa [natPath_apply_of_mem hp p.2 hn1 hn2]
    · have hval : (natPath p.1 p.2).path t = p.2 0 := by
        simp only [natPath, hp, dite_false]
        rfl
      rw [hval]
      constructor
      · intro hmem
        exact Or.inl ⟨hp, hmem⟩
      · rintro (⟨-, hmem⟩ | ⟨n, ⟨h, -⟩, -⟩)
        · exact hmem
        · exact absurd h hp
  rw [hset]
  refine (hG.compl.inter (((measurable_pi_apply 0).comp measurable_snd) hs)).union (MeasurableSet.iUnion fun n => ?_)
  refine (hG.inter ?_).inter (hF n hs)
  have h1 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => p.1 n := (measurable_pi_apply n).comp measurable_fst
  have h2 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → Euc d) => p.1 (n + 1) := (measurable_pi_apply (n + 1)).comp measurable_fst
  have e1 : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → Euc d) | p.1 n ≤ t} := measurableSet_le h1 measurable_const
  have e2 : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → Euc d) | t < p.1 (n + 1)} := measurableSet_lt measurable_const h2
  exact e1.inter e2

end GMCTilings
