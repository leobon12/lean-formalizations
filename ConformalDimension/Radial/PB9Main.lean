import ConformalDimension.Radial.PB9Cause
import ConformalDimension.Radial.DecayShort

/-!
# Lemma B8.1 (marks on buffered intervals) — packet PB9

**Main theorem** `ConformalDimension.Radial.marksBuffered (hS : RadialSetting d ξ Q a γ D L) :
MarksBufferedStatement d ξ a γ L` (the binding signature of `planning/reports/PB-IF.md`).

Proof (blueprint B §B8, with the route changes recorded in the report `planning/reports/PB9.md`):

* **Stationarity** (`u₀ = 0`): `Ψ_{u₀} = θ_{t(u₀)}` preserves `P_*` (PB12) and maps the event for `(b, c, u₀)` into
  the event for `(b − u₀, c − u₀, 0)` (`tClock_uShift`, `envMark_add`); `marksBuffered_zero` treats `u₀ = 0`.
* **Step 1 (range)**: `Ω_R = {t(U) ≤ L₁sA}`; B3.6 (`exists_lintegral_exp_tClock_sub_palmLaw_le`, PB3) and Chernoff give
  `P_*(Ω_R^c) ≤ K₃ e^{−BsA}` for `L₁ = (B + 2c C₂/a)/c`, `c = a²/16`.
* **Step 3 (two causes)**: on `E ∩ Ω_R`, with `S_a` the set of cores whose buffer `[c_i, c_i + c₁A_i]` is short
  (physical duration `< H₀ + 2`), `ω ∈ A_{S_a} ∩ B_{S∖S_a}` where `A` is the short-buffer event and `B` the mark event
  with long buffers. `P(A ∩ B) ≤ min(P(A), P(B))` and `max(Σ_{S_a}A, Σ_{S∖S_a}A) ≥ sA/2`.
* **Step 4 (short buffers)**: B3.8 (`measure_short_durations_le`, PB48) with `T = L₁sA + 1`:
  `P(A_{S_a}) ≤ (C_s(2 + L₁))^{|S_a|} e^{sA} e^{−c_sA₀Σ_{S_a}A}`.
* **Steps 2, 5, 6 (marks with long buffers)**: `measure_cause_le` (PB9Cause):
  `P(B_{S_b}) ≤ K^{|S_b|} e^{sA} e^{−qvΣ_{S_b}A}`.
* **Step 7**: `c_sA₀ = 2B + 2 ≤ qv` (`A₀ = (2B + 2)/c_s`, `q = (2B + 2)/v + 1`, `ε = 1/L₁`), sum over the `2^{|S|}`
  subsets; `C = K₃ + 2 max(1, C_s(2 + L₁), K)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ConformalDimension.Radial.PB9

open HigherDimLQGMetric

variable {d : ℕ}

/-- `(1 + (L₁s + 1)/k)^k ≤ (2 + L₁)^k e^s` (`L₁, s ≥ 0`). -/
theorem one_add_div_pow_le {L₁ s : ℝ} (hL : 0 ≤ L₁) (hs : 0 ≤ s) (k : ℕ) :
    (1 + (L₁ * s + 1) / k) ^ k ≤ (2 + L₁) ^ k * Real.exp s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]; exact Real.one_le_exp hs
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : 1 + (L₁ * s + 1) / k ≤ (2 + L₁) * Real.exp (s / k) := by
    have he := Real.add_one_le_exp (s / k)
    have hsk : 0 ≤ s / k := div_nonneg hs hk0.le
    have e1 : (L₁ * s + 1) / k = L₁ * (s / k) + 1 / k := by field_simp
    have e2 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hk'
    rw [e1]
    nlinarith
  calc (1 + (L₁ * s + 1) / k) ^ k ≤ ((2 + L₁) * Real.exp (s / k)) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ = (2 + L₁) ^ k * Real.exp s := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne']

/-- `x + y^n ≤ (x + y)^n` for `x ≥ 0`, `y ≥ 1`, `n ≥ 1`. -/
theorem add_pow_le_pow_add {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    x + y ^ n ≤ (x + y) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ y ^ m := one_le_pow₀ hy
  have h2 : y ^ m ≤ (x + y) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
  rw [pow_succ, pow_succ]
  nlinarith

variable [NeZero d]

/-- **Lemma B8.1 at `u₀ = 0`.** -/
theorem marksBuffered_zero {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d} (hS : RadialSetting d ξ Q a γ D L)
    {c₁ v C₂ B : ℝ} (hc₁ : 0 < c₁) (hv : 0 < v) (hC₂ : 1 ≤ C₂) (hB : 0 < B) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
      ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
        (∀ i ∈ S, 0 ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ U) →
        U ≤ C₂ * ∑ i ∈ S, A i →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) := by
  classical
  have hξ := hS.xi_pos
  have ha := hS.a_pos
  have hG := Field.isDilationInvariant_residualLaw (d := d)
  have := isProbabilityMeasure_palmLaw (d := d) (μG := Field.residualLaw d) hξ ha
  -- Step 1: the range constant
  set cr : ℝ := a ^ 2 / 16 with hcr
  have hcr0 : 0 < cr := by positivity
  obtain ⟨Kr, hKr0, hKr⟩ := exists_lintegral_exp_tClock_sub_palmLaw_le (d := d) (μG := Field.residualLaw d)
    hξ ha hG hcr0 le_rfl
  set L₁ : ℝ := (B + 2 * cr * C₂ / a) / cr with hL₁
  have hL₁0 : 0 < L₁ := by
    have : 0 < 2 * cr * C₂ / a := by positivity
    positivity
  have hcrL₁ : cr * L₁ = B + 2 * cr * C₂ / a := by rw [hL₁]; field_simp
  -- Step 4: short buffers
  obtain ⟨Cs, cs, hCs, hcs, hshort⟩ := measure_short_durations_le (d := d) (μG := Field.residualLaw d)
    hξ ha hG (resSep + 2) hc₁
  set A₀ : ℝ := (2 * B + 2) / cs with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  have hcsA₀ : cs * A₀ = 2 * B + 2 := by rw [hA₀]; field_simp
  -- Steps 2, 5, 6: marks with long buffers
  set q : ℝ := (2 * B + 2) / v + 1 with hq
  have hq1 : 1 ≤ q := by have : 0 ≤ (2 * B + 2) / v := by positivity
                         linarith
  have hqv : 2 * B + 2 ≤ q * v := by
    rw [hq, add_mul, div_mul_cancel₀ _ hv.ne']; linarith
  obtain ⟨Km, hKm0, hcause⟩ := measure_cause_le hS hq1 (ε := 1 / L₁) (by positivity)
  set γ₁ : ℝ := max 1 (max (Cs * (2 + L₁)) Km) with hγ₁
  have hγ₁1 : 1 ≤ γ₁ := le_max_left _ _
  have hγ₁a : Cs * (2 + L₁) ≤ γ₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hγ₁b : Km ≤ γ₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A₀, Kr + 2 * γ₁, hA₀0, by linarith, fun S b c A U hbc hA hdisj hrange hU => ?_⟩
  rcases S.eq_empty_or_nonempty with hS0 | ⟨i₀, hi₀⟩
  · subst hS0
    simp only [Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_one]
    exact prob_le_one
  have hApos : ∀ i ∈ S, 0 < A i := fun i hi => hA₀0.trans_le (hA i hi)
  set sA : ℝ := ∑ i ∈ S, A i with hsA
  have hsA0 : 0 ≤ sA := Finset.sum_nonneg fun i hi => (hApos i hi).le
  have hU0 : 0 ≤ U := by
    have := hrange i₀ hi₀; have := hbc i₀ hi₀; have := mul_pos hc₁ (hApos i₀ hi₀); linarith
  set X : ℝ := L₁ * sA with hX
  have hX0 : 0 ≤ X := mul_nonneg hL₁0.le hsA0
  set P := palmLaw d a ξ (Field.residualLaw d) with hP
  set t : envSpace d → ℝ → ℝ := fun ω => tClock ξ a ω with ht
  -- the events
  set E : Set (envSpace d) := {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
    ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} with hE
  set Ωc : Set (envSpace d) := {ω | X < tClock ξ a ω U} with hΩc
  set Aset : Finset ℕ → Set (envSpace d) := fun Sa => {ω | (∀ i ∈ Sa,
    tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i) < resSep + 2) ∧ tClock ξ a ω (0 + U) - tClock ξ a ω 0 ≤
      X + 1} with hAset
  set Bset : Finset ℕ → Set (envSpace d) := fun Sb => {ω | tClock ξ a ω U ≤ X ∧
    (∀ i ∈ Sb, resSep + 2 ≤ tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i)) ∧
    ∀ i ∈ Sb, ∃ u ∈ Icc (b i) (c i),
      ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} with hBset
  have hcover : E ⊆ Ωc ∪ ⋃ Sa ∈ S.powerset, (Aset Sa ∩ Bset (S \ Sa)) := by
    intro ω hω
    by_cases hR : X < tClock ξ a ω U
    · exact Or.inl hR
    · push Not at hR
      refine Or.inr (mem_iUnion₂.2 ⟨S.filter fun i =>
        tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i) < resSep + 2, Finset.mem_powerset.2
          (Finset.filter_subset _ _), ⟨?_, ?_⟩⟩)
      · refine ⟨fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
        rw [zero_add, tClock_zero hξ ha, sub_zero]; linarith
      · refine ⟨hR, fun i hi => ?_, fun i hi => hω i (Finset.mem_sdiff.1 hi).1⟩
        have h := Finset.mem_sdiff.1 hi
        have : ¬ (tClock ξ a ω (c i + c₁ * A i) - tClock ξ a ω (c i) < resSep + 2) := fun h' =>
          h.2 (Finset.mem_filter.2 ⟨h.1, h'⟩)
        exact not_lt.1 this
  -- Step 1: the range bound
  have hΩcP : P Ωc ≤ ENNReal.ofReal (Kr * Real.exp (-(B * sA))) := by
    set F : envSpace d → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(cr * X))) *
      ENNReal.ofReal (Real.exp (cr * (tClock ξ a ω (0 + U) - tClock ξ a ω 0))) with hF
    have hFm : Measurable F := by
      refine measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ?_)))
      exact (measurable_tClock_at hξ ha _).sub (measurable_tClock_at hξ ha _)
    have hae : ∀ᵐ ω ∂P, ω ∈ Ωc → 1 ≤ F ω := Filter.Eventually.of_forall fun ω hω => by
      simp only [hF, zero_add, tClock_zero hξ ha, sub_zero]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : X < tClock ξ a ω U := hω
      nlinarith
    refine (measure_le_lintegral_of_ae_one_le hFm.aemeasurable hae).trans ?_
    have hm2 : Measurable fun ω : envSpace d =>
        ENNReal.ofReal (Real.exp (cr * (tClock ξ a ω (0 + U) - tClock ξ a ω 0))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_tClock_at hξ ha _).sub (measurable_tClock_at hξ ha _))))
    rw [lintegral_const_mul _ hm2]
    refine (mul_le_mul' le_rfl (hKr 0 U hU0)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hKr0
    have h1 : 2 * cr * U / a ≤ 2 * cr * C₂ * sA / a := by
      have : 2 * cr * U ≤ 2 * cr * (C₂ * sA) := mul_le_mul_of_nonneg_left hU (by positivity)
      rw [div_le_div_iff_of_pos_right ha]; linarith
    have h2 : cr * X = (B + 2 * cr * C₂ / a) * sA := by rw [hX, ← mul_assoc, hcrL₁]
    have h3 : 2 * cr * C₂ / a * sA = 2 * cr * C₂ * sA / a := by ring
    nlinarith
  -- Step 4: the short-buffer bound
  have hAP : ∀ Sa ⊆ S, P (Aset Sa) ≤
      ENNReal.ofReal ((Cs * (2 + L₁)) ^ Sa.card * Real.exp (sA - (2 * B + 2) * ∑ i ∈ Sa, A i)) := by
    intro Sa hSa
    have hran : ∀ i ∈ Sa, 0 ≤ c i ∧ c i + c₁ * A i ≤ 0 + U := fun i hi => by
      have h1 := hrange i (hSa hi)
      have h2 := hbc i (hSa hi)
      have h3 := mul_pos hc₁ (hApos i (hSa hi))
      constructor <;> linarith [h1.1, h1.2]
    have h := hshort Sa c A 0 U (X + 1) (fun i hi => hApos i (hSa hi)) hran
      (fun i hi j hj hij => by
        rcases hdisj i (hSa hi) j (hSa hj) hij with h | h
        · left; have := hbc j (hSa hj); have := mul_pos hc₁ (hApos j (hSa hj)); linarith
        · right; have := hbc i (hSa hi); have := mul_pos hc₁ (hApos i (hSa hi)); linarith)
      (by linarith)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk := one_add_div_pow_le hL₁0.le hsA0 Sa.card
    have hsq : (2 * B + 2) * ∑ i ∈ Sa, A i ≤ cs * ∑ i ∈ Sa, A i ^ 2 := by
      rw [← hcsA₀, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcs.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h1 := hA i (hSa hi)
      have h2 := hApos i (hSa hi)
      nlinarith
    rw [mul_pow, show sA - (2 * B + 2) * ∑ i ∈ Sa, A i = sA + -((2 * B + 2) * ∑ i ∈ Sa, A i) by ring,
      Real.exp_add, mul_pow]
    have hX1 : 1 + (X + 1) / Sa.card = 1 + (L₁ * sA + 1) / Sa.card := rfl
    rw [hX1]
    have e1 : Real.exp (-(cs * ∑ i ∈ Sa, A i ^ 2)) ≤ Real.exp (-((2 * B + 2) * ∑ i ∈ Sa, A i)) :=
      Real.exp_le_exp.2 (by linarith)
    calc Cs ^ Sa.card * (1 + (L₁ * sA + 1) / Sa.card) ^ Sa.card * Real.exp (-(cs * ∑ i ∈ Sa, A i ^ 2))
        ≤ Cs ^ Sa.card * ((2 + L₁) ^ Sa.card * Real.exp sA) *
            Real.exp (-((2 * B + 2) * ∑ i ∈ Sa, A i)) := by
          gcongr
      _ = Cs ^ Sa.card * (2 + L₁) ^ Sa.card * (Real.exp sA * Real.exp (-((2 * B + 2) * ∑ i ∈ Sa, A i))) := by
          ring
  -- Steps 2, 5, 6: the mark bound with long buffers
  have hBP : ∀ Sb ⊆ S, P (Bset Sb) ≤
      ENNReal.ofReal (Km ^ Sb.card * Real.exp (sA - (2 * B + 2) * ∑ i ∈ Sb, A i)) := by
    intro Sb hSb
    have h := hcause Sb b c A c₁ U X v hc₁ hX0 (fun i hi => hbc i (hSb hi)) (fun i hi => hApos i (hSb hi))
      (fun i hi j hj hij => by
        rcases hdisj i (hSb hi) j (hSb hj) hij with h | h
        · left; have := mul_pos hc₁ (hApos j (hSb hj)); linarith
        · right; have := mul_pos hc₁ (hApos i (hSb hi)); linarith)
      (fun i hi => ⟨by have := hrange i (hSb hi); have := mul_pos hc₁ (hApos i (hSb hi)); linarith,
        by have := hrange i (hSb hi); have := mul_pos hc₁ (hApos i (hSb hi)); linarith⟩)
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hεX : 1 / L₁ * X = sA := by rw [hX]; field_simp
    rw [hεX, ← Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h0 : 0 ≤ ∑ i ∈ Sb, A i := Finset.sum_nonneg fun i hi => (hApos i (hSb hi)).le
    nlinarith
  -- Step 7: assembly
  have hmin : ∀ Sa ∈ S.powerset, P (Aset Sa ∩ Bset (S \ Sa)) ≤
      ENNReal.ofReal (γ₁ ^ S.card * Real.exp (-(B * sA))) := by
    intro Sa hSa
    have hSa' := Finset.mem_powerset.1 hSa
    have hsplit : ∑ i ∈ Sa, A i + ∑ i ∈ S \ Sa, A i = sA := by
      rw [add_comm]; exact Finset.sum_sdiff hSa'
    by_cases hcase : ∑ i ∈ S \ Sa, A i ≤ ∑ i ∈ Sa, A i
    · refine (measure_mono inter_subset_left).trans ((hAP Sa hSa').trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
      calc (Cs * (2 + L₁)) ^ Sa.card ≤ γ₁ ^ Sa.card := pow_le_pow_left₀ (by positivity) hγ₁a _
        _ ≤ γ₁ ^ S.card := pow_le_pow_right₀ hγ₁1 (Finset.card_le_card hSa')
    · push Not at hcase
      refine (measure_mono inter_subset_right).trans ((hBP (S \ Sa) Finset.sdiff_subset).trans
        (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
      calc Km ^ (S \ Sa).card ≤ γ₁ ^ (S \ Sa).card := pow_le_pow_left₀ hKm0 hγ₁b _
        _ ≤ γ₁ ^ S.card := pow_le_pow_right₀ hγ₁1 (Finset.card_le_card Finset.sdiff_subset)
  have hcard : 1 ≤ S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  calc P E ≤ P Ωc + P (⋃ Sa ∈ S.powerset, (Aset Sa ∩ Bset (S \ Sa))) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Kr * Real.exp (-(B * sA))) +
          ∑ Sa ∈ S.powerset, ENNReal.ofReal (γ₁ ^ S.card * Real.exp (-(B * sA))) :=
        add_le_add hΩcP ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hmin))
    _ = ENNReal.ofReal ((Kr + (2 * γ₁) ^ S.card) * Real.exp (-(B * sA))) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal ((Kr + 2 * γ₁) ^ S.card * Real.exp (-(B * sA))) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact add_pow_le_pow_add hKr0 (by linarith) hcard

end ConformalDimension.Radial.PB9

namespace ConformalDimension.Radial

open HigherDimLQGMetric

variable {d : ℕ} [NeZero d]

/-- **Lemma B8.1 (marks on buffered intervals, corrected: range hypothesis)** — packet PB9, binding signature of
`planning/reports/PB-IF.md`: under the standing hypotheses `RadialSetting d ξ Q a γ D L`,
`MarksBufferedStatement d ξ a γ L` holds. -/
theorem marksBuffered {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d} (hS : RadialSetting d ξ Q a γ D L) :
    MarksBufferedStatement d ξ a γ L := by
  intro c₀ c₁ v C₂ B _hc₀ hc₁ hv hC₂ hB
  have hξ := hS.xi_pos
  have ha := hS.a_pos
  obtain ⟨A₀, C, hA₀, hC, hmain⟩ := PB9.marksBuffered_zero hS hc₁ hv hC₂ hB
  refine ⟨A₀, C, hA₀, hC, fun S b c A u₀ U hbc _hlen hA hdisj hrange hU => ?_⟩
  set E' : Set (envSpace d) := {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i - u₀) (c i - u₀),
    ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} with hE'
  have hsub : ∀ᵐ ω ∂(palmLaw d a ξ (Field.residualLaw d)),
      ω ∈ {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
        ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} →
      ω ∈ uShift ξ a u₀ ⁻¹' E' := by
    filter_upwards [ae_goodSet_palmLaw] with ω hg hω
    intro i hi
    obtain ⟨u, hu, hlt⟩ := hω i hi
    refine ⟨u - u₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    have e1 : tClock ξ a (uShift ξ a u₀ ω) (u - u₀) = tClock ξ a ω u - tClock ξ a ω u₀ := by
      rw [tClock_uShift hξ ha hg, add_sub_cancel]
    rw [e1, uShift, ← Marks.envMark_add, add_sub_cancel]
    exact hlt
  calc palmLaw d a ξ (Field.residualLaw d) {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
        ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω}
      ≤ palmLaw d a ξ (Field.residualLaw d) (uShift ξ a u₀ ⁻¹' E') := measure_mono_ae hsub
    _ ≤ (palmLaw d a ξ (Field.residualLaw d)).map (uShift ξ a u₀) E' :=
        Measure.le_map_apply (measurable_uShift hξ ha u₀).aemeasurable E'
    _ = palmLaw d a ξ (Field.residualLaw d) E' := by
        rw [map_uShift_palmLaw hξ ha Field.isDilationInvariant_residualLaw u₀]
    _ ≤ _ := hmain S (fun i => b i - u₀) (fun i => c i - u₀) A U (fun i hi => by linarith [hbc i hi]) hA
          (fun i hi j hj hij => by
            rcases hdisj i hi j hj hij with h | h
            · left; linarith
            · right; linarith)
          (fun i hi => ⟨by linarith [(hrange i hi).1], by linarith [(hrange i hi).2]⟩) hU

end ConformalDimension.Radial
