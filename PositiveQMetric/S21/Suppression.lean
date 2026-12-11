import PositiveQMetric.S21.Counting

/-!
# SV-21.18: suppression of near-maximal capped witnesses

Theorem 13.46, paper p. 97, text lines 5126–5138. The constant order is that
of the blueprint: profile/restoration/occupation/endpoint/bin constants first,
then `α` and `k` (so that `γ⌈κ₁k⌉ > 2K₀(B₀+1)+1`, i.e. `Ecost < γ r`), then for
each small deterministic `ε` the endpoint accuracy `δ = ε^(B₀+1)` and the
near-maximal threshold `u_ε ∈ [C/2, C)`. Lemma 13.44 (SV-21.5) bounds the
capped-witness probability below by `p_*` *uniformly* in that moving
threshold; Markov's inequality, the finite endpoint-menu/bin union bound and
the Gaussian moments bound it above by `ρ + o(1)` with `ρ ≤ p_*/4`.
The common environment failure is added once, not once per menu pair.

The finite-count shapes `S21WeightedOutputCount` (pointwise weighted output
count, produced by SV-21.13 on the near-maximal event) and `S21OutputMoment`
(produced by SV-21.17) are definitions of the displayed inequalities, with
the same bodies as SV-18's `S18WeightedOutputCountInput` /
`S18OutputMomentInput` (`S18/B_Inputs.lean`); they are not assumptions of this file.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-21.13's pointwise conclusion on the near-maximal event: some
endpoint-menu pair `e` and bin `b` have weighted output count `≥ c v^k`. -/
def S21WeightedOutputCount {Ω ι β : Type*}
    (event : Set Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) (c v : ℝ) : Prop :=
  ∀ ω ∈ event, ∃ e ∈ menu, ∃ b ∈ bins,
    c * v ^ k ≤ ∑ m ∈ Finset.Icc r k, q b ^ m * A e b m ω

/-- SV-21.17's conclusion for all deterministic pairs/bins and sizes
`r ≤ m ≤ k`: integrable counts with `q^m E[A_m] ≤ C ε^{γ m}`. -/
def S21OutputMoment {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) (C ε γ : ℝ) : Prop :=
  ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k,
    Integrable (A e b m) P ∧
      q b ^ m * (∫ ω, A e b m ω ∂P) ≤ C * ε ^ (γ * (m : ℝ))

/-- Markov plus the finite endpoint/bin union bound (same statement and proof
as `s18_finite_menu_probability_bound` of SV-18.23, restated because
`S18/B_23.lean` does not currently compile). -/
theorem s21_finite_menu_probability_bound {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (event : Set Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) {c v ε γ C : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hq : ∀ b ∈ bins, 0 ≤ q b)
    (hA : ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A e b m ω)
    (hpoint : S21WeightedOutputCount event menu bins A q r k c v)
    (hmoment : S21OutputMoment P menu bins A q r k C ε γ) :
    P.real event ≤ (menu.card : ℝ) * bins.card *
      (((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / (c * v ^ k)) := by
  classical
  let F (e : ι) (b : β) (ω : Ω) :=
    ∑ m ∈ Finset.Icc r k, q b ^ m * A e b m ω
  let T := c * v ^ k
  have hT : 0 < T := mul_pos hc (pow_pos hv _)
  have hint (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) : Integrable (F e b) P :=
    integrable_finsetSum _ (fun m hm => (hmoment e he b hb m hm).1.const_mul _)
  have hnonneg (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) (ω : Ω) :
      0 ≤ F e b ω := Finset.sum_nonneg fun m hm =>
    mul_nonneg (pow_nonneg (hq b hb) _) (hA e he b hb m hm ω)
  have hcard : ((Finset.Icc r k).card : ℝ) ≤ (k : ℝ) + 1 := by
    have hsub : Finset.Icc r k ⊆ Finset.range (k + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hbound (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) :
      ∫ ω, F e b ω ∂P ≤ ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) := by
    calc
      _ = ∑ m ∈ Finset.Icc r k, q b ^ m * (∫ ω, A e b m ω ∂P) := by
        rw [integral_finsetSum _ (fun m hm => (hmoment e he b hb m hm).1.const_mul _)]
        exact Finset.sum_congr rfl fun m hm => integral_const_mul _ _
      _ ≤ ∑ _m ∈ Finset.Icc r k, C * ε ^ (γ * (r : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        apply (hmoment e he b hb m hm).2.trans
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.rpow_le_rpow_of_exponent_ge hε hε1
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hm).1) hγ
      _ = ((Finset.Icc r k).card : ℝ) * (C * ε ^ (γ * (r : ℝ))) := by simp
      _ ≤ ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard
          (mul_nonneg hC (Real.rpow_nonneg hε.le _))
  have hmarkov (e : ι) (he : e ∈ menu) (b : β) (hb : b ∈ bins) :
      P.real {ω | T ≤ F e b ω} ≤
        ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / T := by
    apply (le_div_iff₀ hT).mpr
    simpa only [mul_comm] using
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hnonneg e he b hb))
        (hint e he b hb) T).trans (hbound e he b hb)
  have hsub : event ⊆ ⋃ e ∈ menu, ⋃ b ∈ bins, {ω | T ≤ F e b ω} := by
    intro ω hω
    obtain ⟨e, he, b, hb, hcount⟩ := hpoint ω hω
    exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he,
      mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, hcount⟩⟩⟩⟩
  calc
    _ ≤ P.real (⋃ e ∈ menu, ⋃ b ∈ bins, {ω | T ≤ F e b ω}) :=
      measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ e ∈ menu, P.real (⋃ b ∈ bins, {ω | T ≤ F e b ω}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ menu, ∑ b ∈ bins, P.real {ω | T ≤ F e b ω} :=
      Finset.sum_le_sum fun e he => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ menu, ∑ _b ∈ bins,
        ((k : ℝ) + 1) * C * ε ^ (γ * (r : ℝ)) / T :=
      Finset.sum_le_sum fun e he => Finset.sum_le_sum fun b hb => hmarkov e he b hb
    _ = _ := by simp [T, mul_assoc]

/-- Endpoint polynomial cost, logarithmic bin cost and `v_ε^{-k}` combine into
one logarithmic power and the remaining positive `ε`-power (restated
SV-18.23 helper `s18_absorb_menu_and_bin_costs`). -/
theorem s21_absorb_menu_and_bin_costs {M B CM CB C c v₀ ε γ r E : ℝ}
    {k a : ℕ} (hB : 0 ≤ B)
    (hCM : 0 ≤ CM) (hC : 0 ≤ C)
    (hc : 0 < c) (hv₀ : 0 < v₀) (hε : 0 < ε) (hε1 : ε < 1)
    (hmenu : M ≤ CM * ε ^ (-E))
    (hbins : B ≤ CB * (Real.log ε⁻¹) ^ a) :
    M * B * (((k : ℝ) + 1) * C * ε ^ (γ * r) /
      (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k)) ≤
    (((k : ℝ) + 1) * C * CM * CB / (c * v₀ ^ k)) *
      (Real.log ε⁻¹) ^ (a + 2 * k) * ε ^ (γ * r - E) := by
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hcost : 0 ≤ ((k : ℝ) + 1) * C * ε ^ (γ * r) /
      (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k) := by positivity
  calc
    _ ≤ (CM * ε ^ (-E)) * (CB * (Real.log ε⁻¹) ^ a) *
        (((k : ℝ) + 1) * C * ε ^ (γ * r) /
          (c * (v₀ / (Real.log ε⁻¹) ^ 2) ^ k)) := by
      apply mul_le_mul_of_nonneg_right _ hcost
      exact mul_le_mul hmenu hbins hB (mul_nonneg hCM (Real.rpow_nonneg hε.le _))
    _ = _ := by
      rw [Real.rpow_sub hε, Real.rpow_neg hε.le, pow_add, pow_mul, div_pow]
      field_simp

/-- **SV-21.18 (suppression contradicts uniform witness probability).**
`W c` is the literal capped-witness event at the fixed macro location and radius
with ratio threshold `c`. Hypotheses, in the blueprint's order:

* `huniform` — Lemma 13.44 / SV-21.5: probability at least `p_* > 0` for every
  threshold `c ∈ [C/2, C)`, uniformly;
* `htransfer` — SV-21.6/SV-21.9: for each small `ε`, a near-maximal threshold
  `u_ε ∈ [C/2,C)` whose witness event lies in the common failure `bad ε`
  union the near-maximal endpoint-problem event `event ε`;
* `hbad` — the common environment failure `ρ ≤ p_*/4`, paid once;
* `hmenu`, `hbins` — at most `C_M ε^{-2K₀(B₀+1)}` endpoint-menu pairs and
  `C_B (log ε⁻¹)^a` deterministic bins;
* `hpoint` — SV-21.13: on `event ε` some pair/bin has weighted output count
  `≥ c_k v_ε^k`, `v_ε = v₀ (log ε⁻¹)^{-2}`;
* `hmoment` — SV-21.17: `q^m E[A_m] ≤ C ε^{γ m}` for `r ≤ m ≤ k`, `r = ⌈κ₁ k⌉`;
* `hdecay` — the exponent choice `2K₀(B₀+1) < γ r`.

Conclusion: `False`. -/
theorem s21_suppression_contradiction {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ → Set Ω) {C pStar : ℝ} (hpStar : 0 < pStar)
    (huniform : ∀ c : ℝ, C / 2 ≤ c → c < C → ENNReal.ofReal pStar ≤ P (W c))
    (menu : ℝ → Finset ι) (bins : ℝ → Finset β)
    (event bad : ℝ → Set Ω)
    (A : ℝ → ι → β → ℕ → Ω → ℝ) (q : ℝ → β → ℝ)
    (r k a : ℕ) {εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ}
    (hεMax : 0 < εMax) (hγ : 0 ≤ γ) (hv₀ : 0 < v₀) (hcCount : 0 < cCount)
    (hCM : 0 ≤ CM) (_hCB : 0 ≤ CB) (hCmoment : 0 ≤ Cmoment)
    (hdecay : Ecost < γ * (r : ℝ))
    (hmenu : ∀ ε ∈ Ioo 0 εMax, ((menu ε).card : ℝ) ≤ CM * ε ^ (-Ecost))
    (hbins : ∀ ε ∈ Ioo 0 εMax, ((bins ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ a)
    (hq : ∀ ε ∈ Ioo 0 εMax, ∀ b ∈ bins ε, 0 ≤ q ε b)
    (hA : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε,
      ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A ε e b m ω)
    (htransfer : ∀ ε ∈ Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
      W u ⊆ bad ε ∪ event ε)
    (hbad : ∀ ε ∈ Ioo 0 εMax, P.real (bad ε) ≤ pStar / 4)
    (hpoint : ∀ ε ∈ Ioo 0 εMax, S21WeightedOutputCount (event ε) (menu ε) (bins ε)
      (A ε) (q ε) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2))
    (hmoment : ∀ ε ∈ Ioo 0 εMax,
      S21OutputMoment P (menu ε) (bins ε) (A ε) (q ε) r k Cmoment ε γ) :
    False := by
  let K := ((k : ℝ) + 1) * Cmoment * CM * CB / (cCount * v₀ ^ k)
  have hdec : 0 < γ * (r : ℝ) - Ecost := sub_pos.mpr hdecay
  have hlimit : Tendsto (fun ε : ℝ => K * (Real.log ε⁻¹) ^ (a + 2 * k) *
      ε ^ (γ * (r : ℝ) - Ecost)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (s21_log_power_decay (a + 2 * k) hdec).const_mul K
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < min 1 εMax ∧
      K * (Real.log ε⁻¹) ^ (a + 2 * k) * ε ^ (γ * (r : ℝ) - Ecost) < pStar / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (lt_min zero_lt_one hεMax)).filter_mono nhdsWithin_le_nhds,
      hlimit.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < pStar / 4))]
      with ε hε hcut hbound
    exact ⟨hε, hcut, hbound⟩
  obtain ⟨ε, hε, hcut, hbound⟩ := hev.exists
  have hεM : ε ∈ Ioo 0 εMax := ⟨hε, hcut.trans_le (min_le_right _ _)⟩
  have hε1 : ε < 1 := hcut.trans_le (min_le_left _ _)
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hprob := s21_finite_menu_probability_bound P (event ε) (menu ε) (bins ε)
    (A ε) (q ε) r k hcCount (div_pos hv₀ (sq_pos_of_pos hlog))
    hε hε1.le hγ hCmoment (hq ε hεM) (hA ε hεM) (hpoint ε hεM) (hmoment ε hεM)
  have habsorb := s21_absorb_menu_and_bin_costs (γ := γ) (r := (r : ℝ)) (k := k)
    (Nat.cast_nonneg (bins ε).card) hCM hCmoment hcCount hv₀ hε hε1
    (hmenu ε hεM) (hbins ε hεM)
  have hevent : P.real (event ε) < pStar / 4 := (hprob.trans habsorb).trans_lt hbound
  obtain ⟨u, hu1, hu2, hinc⟩ := htransfer ε hεM
  have hW : (P (W u)).toReal ≤ P.real (bad ε) + P.real (event ε) := by
    have h1 : P (W u) ≤ P (bad ε) + P (event ε) :=
      (measure_mono hinc).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top P _, measure_ne_top P _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h2
  have hlow : pStar ≤ (P (W u)).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top P _) (huniform u hu1 hu2)
    rwa [ENNReal.toReal_ofReal hpStar.le] at this
  linarith [hbad ε hεM]

end PositiveQMetric

#print axioms PositiveQMetric.s21_finite_menu_probability_bound
#print axioms PositiveQMetric.s21_absorb_menu_and_bin_costs
#print axioms PositiveQMetric.s21_suppression_contradiction
