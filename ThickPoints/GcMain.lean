import ThickPoints.GcGauss
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Small balls of adapted sums: the proof (step G3)

This module also gives `main_G4` (imported from `GcGauss`).

`prod_bound`: a product of adapted factors with conditional means at most `a` has mean at most `a ^ n`.
`one_step`: a sum `Σ_j v(t_j) w_j` with one weight `1` has small balls as small as those of `v`.
`small_ball`: the statement for every measurable space `S` (with measurable `v`, `w`); `main_G3` is the finite case.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ThickPoints.Gc

/-- A product of `n` adapted factors, each with conditional mean at most `a`, has mean at most `a ^ n`. -/
theorem prod_bound {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (a : ℝ≥0∞) :
    ∀ (n : ℕ) (G : Fin n → (Fin n → T) → ℝ≥0∞), (∀ k, Measurable (G k)) →
      (∀ k s s', (∀ i ≤ k, s i = s' i) → G k s = G k s') →
      (∀ k s, ∫⁻ t, G k (Function.update s k t) ∂μ ≤ a) →
      ∫⁻ s, ∏ k, G k s ∂(Measure.pi fun _ : Fin n => μ) ≤ a ^ n := by
  intro n
  induction n with
  | zero => intro G _ _ _; simp
  | succ n ih =>
    intro G hm hG ha
    obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure μ
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
    have hsn : ∀ (t : T) (s : Fin n → T),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) (Fin.last n)).symm (t, s) = Fin.snoc (α := fun _ => T) s t := by
      intro t s
      exact Fin.insertNth_last' t s
    have hsm : Measurable fun q : T × (Fin n → T) => (Fin.snoc (α := fun _ => T) q.2 q.1 : Fin (n + 1) → T) := by
      have := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) (Fin.last n)).symm.measurable
      convert this using 1
      ext1 q; exact (hsn q.1 q.2).symm
    have hP : Measurable fun s => ∏ k, G k s := Finset.measurable_prod _ fun k _ => hm k
    rw [← hmp.lintegral_comp hP]
    simp only [Fin.prod_univ_castSucc]
    have key : ∀ (t : T) (s : Fin n → T) (k : Fin n),
        G k.castSucc (Fin.snoc (α := fun _ => T) s t) = G k.castSucc (Fin.snoc (α := fun _ => T) s t₀) := by
      intro t s k
      apply hG
      intro i hi
      have hlt : i.1 < n := lt_of_le_of_lt hi k.2
      obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.castSucc := ⟨⟨i.1, hlt⟩, rfl⟩
      simp
    have e1 : ∀ q : T × (Fin n → T),
        (∏ k : Fin n, G k.castSucc ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) (Fin.last n)).symm q)) *
          G (Fin.last n) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) (Fin.last n)).symm q) =
        (∏ k : Fin n, G k.castSucc (Fin.snoc (α := fun _ => T) q.2 t₀)) * G (Fin.last n) (Fin.snoc (α := fun _ => T) q.2 q.1) := by
      rintro ⟨t, s⟩
      rw [hsn]
      simp only [key t s]
    rw [lintegral_congr e1]
    have hs0 : Measurable fun s : Fin n → T => (Fin.snoc (α := fun _ => T) s t₀ : Fin (n + 1) → T) :=
      hsm.comp (measurable_const.prodMk measurable_id)
    have hm1 : Measurable fun s : Fin n → T => ∏ k : Fin n, G k.castSucc (Fin.snoc (α := fun _ => T) s t₀) :=
      Finset.measurable_prod _ fun k _ => (hm _).comp hs0
    have hm2 : Measurable fun q : T × (Fin n → T) =>
        (∏ k : Fin n, G k.castSucc (Fin.snoc (α := fun _ => T) q.2 t₀)) * G (Fin.last n) (Fin.snoc (α := fun _ => T) q.2 q.1) :=
      (hm1.comp measurable_snd).mul ((hm _).comp hsm)
    rw [lintegral_prod_symm _ hm2.aemeasurable]
    calc _ ≤ ∫⁻ s, (∏ k : Fin n, G k.castSucc (Fin.snoc (α := fun _ => T) s t₀)) * a ∂(Measure.pi fun _ : Fin n => μ) := by
          apply lintegral_mono
          intro s
          dsimp only
          have hm3 : Measurable fun t : T => G (Fin.last n) (Fin.snoc (α := fun _ => T) s t) :=
            (hm _).comp (hsm.comp (measurable_id.prodMk measurable_const))
          rw [lintegral_const_mul _ hm3]
          gcongr
          refine le_trans (le_of_eq ?_) (ha (Fin.last n) (Fin.snoc (α := fun _ => T) s t₀))
          refine lintegral_congr fun t => congrArg _ ?_
          exact (Fin.update_snoc_last (α := fun _ => T) t₀ s t).symm
      _ = (∫⁻ s, ∏ k : Fin n, G k.castSucc (Fin.snoc (α := fun _ => T) s t₀) ∂(Measure.pi fun _ : Fin n => μ)) * a :=
          lintegral_mul_const _ hm1
      _ ≤ a ^ n * a := by
          gcongr
          apply ih _ (fun k => (hm _).comp hs0)
          · intro k s s' h
            apply hG
            intro i hi
            have hlt : i.1 < n := lt_of_le_of_lt hi k.2
            obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.castSucc := ⟨⟨i.1, hlt⟩, rfl⟩
            simpa using h i' hi
          · intro k s
            refine le_trans (le_of_eq ?_) (ha k.castSucc (Fin.snoc (α := fun _ => T) s t₀))
            exact lintegral_congr fun t => congrArg (G k.castSucc) (Fin.snoc_update (α := fun _ => T) t₀ s k t)
      _ = a ^ (n + 1) := (pow_succ _ _).symm

/-- One step: if one of the weights is `1`, then a ball of the sum is at most as probable as a ball of `v`. -/
theorem one_step {J S : Type*} [Fintype J] [MeasurableSpace S] {v : S → ℝ} (hv : Measurable v) (ν : Measure S) [IsProbabilityMeasure ν]
    {δ : ℝ} {p : ℝ≥0∞} (hp : ∀ c : ℝ, ν {s | |v s - c| ≤ δ} ≤ p) (w : J → ℝ) (hw : ∃ j, w j = 1) :
    (Measure.pi fun _ : J => ν) {t | |∑ j, v (t j) * w j| ≤ δ} ≤ p := by
  classical
  obtain ⟨j, hj⟩ := hw
  have hb : Measurable fun t : J → S => ∑ j, v (t j) * w j :=
    Finset.measurable_sum _ fun i _ => (hv.comp (measurable_pi_apply i)).mul_const _
  have hE : MeasurableSet {t : J → S | |∑ j, v (t j) * w j| ≤ δ} := measurableSet_le hb.abs measurable_const
  obtain ⟨t₀⟩ : Nonempty (J → S) := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : J => ν)
  rw [← lintegral_indicator_one hE, lintegral_eq_lmarginal_univ t₀,
    lmarginal_erase' _ (measurable_one.indicator hE) (Finset.mem_univ j)]
  calc _ ≤ (∫⋯∫⁻_Finset.univ.erase j, (fun _ => p) ∂fun _ => ν) t₀ := by
        apply lmarginal_mono
        intro x
        dsimp only
        refine le_trans (le_of_eq ?_) (hp (-∑ i ∈ Finset.univ.erase j, v (x i) * w i))
        have hm : MeasurableSet {s | |v s - -∑ i ∈ Finset.univ.erase j, v (x i) * w i| ≤ δ} :=
          measurableSet_le (hv.sub_const _).abs measurable_const
        rw [← lintegral_indicator_one hm]
        apply lintegral_congr
        intro s
        have : ∑ i, v (Function.update x j s i) * w i = v s - -∑ i ∈ Finset.univ.erase j, v (x i) * w i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_neg_eq_add]
          congr 1
          · simp [hj]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        simp only [indicator, mem_ofPred_eq, this, Pi.one_apply]
    _ = p := by simp [lmarginal]

/-- **Small balls of adapted sums**, for a general space `S` of the coordinates. -/
theorem small_ball {n : ℕ} {J S : Type} [Fintype J] [MeasurableSpace S] {v : S → ℝ} (hv : Measurable v) (ν : Measure S) [IsProbabilityMeasure ν]
    {δ p : ℝ} {w : Fin n → J → (Fin n → J → S) → ℝ} (hwm : ∀ k j, Measurable (w k j)) (hp : 0 < p) (hp1 : p ≤ 1)
    (hν : ∀ c : ℝ, ν.real {s | |v s - c| ≤ δ} ≤ p) (hw : ∀ k j s s', AgreeBefore k.1 s s' → w k j s = w k j s')
    (hw1 : ∀ k s, ∃ j, w k j s = 1) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => ν).real {s | ∑ k, (∑ j, v (s k j) * w k j s) ^ 2 < δ ^ 2 * n / 2} ≤ (2 * √p) ^ n := by
  classical
  set b : Fin n → (Fin n → J → S) → ℝ := fun k s => ∑ j, v (s k j) * w k j s with hb
  have hbm : ∀ k, Measurable (b k) := fun k => Finset.measurable_sum _ fun j _ =>
    (hv.comp ((measurable_pi_apply j).comp (measurable_pi_apply k))).mul (hwm k j)
  set G : Fin n → (Fin n → J → S) → ℝ≥0∞ := fun k s => if |b k s| ≤ δ then 1 else ENNReal.ofReal p with hG
  have hGm : ∀ k, Measurable (G k) := fun k =>
    Measurable.ite (measurableSet_le (hbm k).abs measurable_const) measurable_const measurable_const
  have hν' : ∀ c : ℝ, ν {s | |v s - c| ≤ δ} ≤ ENNReal.ofReal p := fun c => by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hν c)
  have hint : ∫⁻ s, ∏ k, G k s ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : J => ν) ≤ (ENNReal.ofReal (2 * p)) ^ n := by
    apply prod_bound _ _ n G hGm
    · intro k s s' h
      have h1 : ∀ j, w k j s = w k j s' := fun j => hw k j s s' fun i hi => h i (le_of_lt hi)
      simp only [hG, hb, h k le_rfl, h1]
    · intro k s
      have h1 : ∀ t j, w k j (Function.update s k t) = w k j s := fun t j =>
        hw k j _ _ fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _
      have hm1 : MeasurableSet {t : J → S | |∑ j, v (t j) * w k j s| ≤ δ} :=
        measurableSet_le (Finset.measurable_sum _ fun i _ => (hv.comp (measurable_pi_apply i)).mul_const _).abs measurable_const
      calc _ ≤ ∫⁻ t, ({t : J → S | |∑ j, v (t j) * w k j s| ≤ δ}.indicator 1 t + ENNReal.ofReal p) ∂(Measure.pi fun _ : J => ν) := by
            apply lintegral_mono
            intro t
            simp only [hG, hb, h1, Function.update_self, indicator, mem_ofPred_eq, Pi.one_apply]
            split_ifs <;> simp
        _ = (Measure.pi fun _ : J => ν) {t : J → S | |∑ j, v (t j) * w k j s| ≤ δ} + ENNReal.ofReal p := by
            rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hm1]; simp
        _ ≤ ENNReal.ofReal p + ENNReal.ofReal p := by gcongr; exact one_step hv ν hν' _ (hw1 k s)
        _ = _ := by rw [← ENNReal.ofReal_add hp.le hp.le, two_mul]
  have hsq : 0 < √p := Real.sqrt_pos.2 hp
  have hsub : {s | ∑ k, (b k s) ^ 2 < δ ^ 2 * n / 2} ⊆ {s | ENNReal.ofReal (√p ^ n) ≤ ∏ k, G k s} := by
    intro s hs
    simp only [mem_ofPred_eq] at hs ⊢
    set N := (Finset.univ.filter fun k => ¬ |b k s| ≤ δ).card with hN
    have h1 : ∏ k, G k s = ENNReal.ofReal (p ^ N) := by
      simp only [hG]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ENNReal.ofReal_pow hp.le]
    have h2 : (N : ℝ) * δ ^ 2 ≤ ∑ k, (b k s) ^ 2 := by
      calc (N : ℝ) * δ ^ 2 = ∑ k ∈ Finset.univ.filter fun k => ¬ |b k s| ≤ δ, δ ^ 2 := by simp [hN]
        _ ≤ ∑ k ∈ Finset.univ.filter fun k => ¬ |b k s| ≤ δ, (b k s) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [← sq_abs (b k s)]
            exact pow_le_pow_left₀ hδ (not_le.1 (Finset.mem_filter.1 hk).2).le 2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h3 : (2 * N : ℝ) < n := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (not_lt.1 h) (sq_nonneg δ)
      nlinarith
    have h4 : 2 * N ≤ n := by exact_mod_cast h3.le
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    calc √p ^ n ≤ √p ^ (2 * N) := pow_le_pow_of_le_one hsq.le (Real.sqrt_le_one.2 hp1) h4
      _ = p ^ N := by rw [pow_mul, Real.sq_sqrt hp.le]
  have hmk := (mul_meas_ge_le_lintegral (μ := Measure.pi fun _ : Fin n => Measure.pi fun _ : J => ν)
    (Finset.measurable_prod Finset.univ fun k _ => hGm k) (ENNReal.ofReal (√p ^ n))).trans hint
  have hmk2 := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (√p ^ n))).trans hmk
  have hR := ENNReal.toReal_mono (by finiteness) hmk2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at hR
  have e : (2 * p) ^ n = √p ^ n * (2 * √p) ^ n := by
    rw [← mul_pow]; congr 1; nlinarith [Real.mul_self_sqrt hp.le]
  rw [e] at hR
  exact le_of_mul_le_mul_left hR (by positivity)

/-- **Step G3.** -/
theorem main_G3 : StG3 := by
  intro n J S _ _ _ _ v ν _ δ p w hδ hp hp1 hν hw hw1
  exact small_ball (Measurable.of_discrete) ν (fun _ _ => Measurable.of_discrete) hp hp1 hν hw hw1 hδ

end ThickPoints.Gc
