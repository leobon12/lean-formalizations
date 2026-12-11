import PositiveQMetric.S14.CommonWeight
import PositiveQMetric.S14.MixedEvent
import PositiveQMetric.S14.Inputs
import PositiveQMetric.S12.WeightedCalculus

/-!
# SV-14.17: coarse deletion and restoration with fixed geometry

Proposition 13.8, paper text lines 3213–3225 (PDF p. 59). Delete the common
smooth coarse field `G` from both metrics: the fine metrics are the actual
Weyl-weighted metrics `e^{-ξG}·D`, `e^{-ξG}·E` (Lemma 12.15 / Proposition
12.16). On the bounded-oscillation event `sup_V |G - G(z)| ≤ M`, every D- and
E-path length in the buffer changes, after the common scalar `e^{-ξG(z)}`,
by factors in `[e^{-ξM}, e^{ξM}]`; the ratio of the extreme weights is
`e^{2ξM}` for both metrics, so `R_r` is unchanged. Hence

* a full-field mixed success with coefficients `(ε e^{-2ξM}, K)` gives a fine
  mixed success with `(ε, K e^{2ξM})` (`mixedSuccess_fine_of_full`);
* conversely a fine mixed success restores to the full field with both
  coefficients multiplied by `e^{2ξM}` (`mixedSuccess_full_of_fine`), using
  `e^{ξG}·(e^{-ξG}·D) = D` (`S12.weightedMetric_comp`).

The probabilistic statement `exists_fine_mixedSuccess` runs SV-14.14 at the
smaller `ε` and failure `p₀/2`, and intersects with the coarse oscillation
event of failure `≤ p₀/2` (Lemma 2.5, a named input). The determining geometry
`V(z,r)` does not depend on `ε, p₀, L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Single-annulus common-weight transfer: weights in `[m, M]` on `V(z,r)`
multiply both mixed coefficients by `M/m`; nonsingularity is transferred by
the hypothesis `hns`. -/
theorem MixedSuccess.weighted {d : ℕ} (D E : ExtMetric (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ)
    (hwD : Continuous (w ∘ D.val)) (hwE : Continuous (w ∘ E.val)) (hpos : ∀ x, 0 < w x)
    (hns : ∀ q, E.Nonsingular q → (E.weighted w hwE hpos).Nonsingular q)
    {ε A C m M : ℝ} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hm : 0 < m) (hlo : ∀ x ∈ workingAnnulus z r, m ≤ w x)
    (hhi : ∀ x ∈ workingAnnulus z r, w x ≤ M)
    (h : MixedSuccess D E ε A C z r) :
    MixedSuccess (D.weighted w hwD hpos) (E.weighted w hwE hpos) (M/m*ε) (M/m*A) C z r := by
  let succ : (Fin d → ℝ) → ℝ → Prop := fun z' r' => z' = z ∧ r' = r
  have hsr : ∀ z' r', succ z' r' → 0 < r' := fun _ _ hs => hs.2 ▸ hr
  have hslo : ∀ z' r', succ z' r' → ∀ x ∈ workingAnnulus z' r', m ≤ w x := by
    rintro _ _ ⟨rfl, rfl⟩; exact hlo
  have hshi : ∀ z' r', succ z' r' → ∀ x ∈ workingAnnulus z' r', w x ≤ M := by
    rintro _ _ ⟨rfl, rfl⟩; exact hhi
  have h1 := mixedArmConnectors_of_bounded_common_weight D E w hwD hwE hpos
    (successful := succ) hε hA hm hsr hslo hshi (by rintro _ _ ⟨rfl, rfl⟩; exact h.1)
  refine ⟨h1 z r ⟨rfl, rfl⟩, fun AD => ?_⟩
  -- seeds: the same actual path, cost multiplied by `M/m`
  let PD := AD.unweight D w hwD hpos
  obtain ⟨q, hq, hqz, u, hu, hconn⟩ := h.2 PD
  have hband : testBand z r ⊆ workingAnnulus z r := testBand_subset_workingAnnulus z hr
  have hDlen := original_length_le_weighted D w hwD hpos hm hlo
    PD.metric_curve (fun t ht => hband (PD.contained ht))
  have hM : 0 ≤ M := (hpos (AD.curve 0)).le.trans
    (hhi _ (hband (AD.contained ⟨le_rfl, AD.duration_pos.le⟩)))
  have hcost : ENNReal.ofReal A * D.len PD.curve 0 PD.duration ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top PD.finite_length.ne
  obtain ⟨σ, a, b, hσ, h0, h1', hV, hlen⟩ := hconn.weighted w hwE hpos hcost hhi
  refine ⟨q, hns q hq, hqz, u, hu, σ, a, b, hσ, h0, h1', hV, hlen.trans ?_⟩
  have hbound := mul_le_mul' (le_rfl : ENNReal.ofReal M ≤ ENNReal.ofReal M)
    (mul_le_mul' (le_rfl : ENNReal.ofReal A ≤ _) hDlen)
  have hcoeff : ENNReal.ofReal (M/m*A) =
      ENNReal.ofReal M * (ENNReal.ofReal A * ENNReal.ofReal (1/m)) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hM (inv_nonneg.mpr hm.le)),
      ENNReal.ofReal_mul hM, one_div]
    ac_rfl
  rw [hcoeff]
  simpa only [PD, RectArm.unweight, mul_comm, mul_left_comm, mul_assoc] using hbound

/-- The ratio of the extreme weights `e^{a+ξM}` and `e^{a-ξM}` is `e^{2ξM}`. -/
theorem exp_ratio (a ξM : ℝ) :
    Real.exp (a + ξM) / Real.exp (a - ξM) = Real.exp (2 * ξM) := by
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Weighting a length metric by the constant `1` is the identity. -/
theorem weighted_eq_self_of_one {α : Type*} (D : ExtMetric α) (hD : D.IsLength)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (h1 : ∀ x, w x = 1) :
    D.weighted w hw hpos = D := by
  ext ⟨x, y⟩
  change D.weightedDistOn w univ (x, y) = D (x, y)
  rw [D.weightedDistOn_congr_weight (v := fun _ => (1 : ℝ)) univ (fun x _ => h1 x)]
  have h := D.weightedDistOn_const univ (c := 1) one_pos ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  rw [ENNReal.ofReal_one, one_mul] at h
  rw [h]
  exact D.internal_univ hD x y

/-- The fine metric `e^{-ξG}·D` and the restoration identity
`e^{ξG}·(e^{-ξG}·D) = D`. -/
theorem restore_fine_metric {α : Type*} (D : ExtMetric α) (hD : D.IsLength) (ξ : ℝ)
    (G : α → ℝ) (hG : Continuous ((fun x => Real.exp (-ξ * G x)) ∘ D.val))
    (hG' : Continuous ((fun x => Real.exp (ξ * G x)) ∘ D.val)) :
    (D.weighted (fun x => Real.exp (-ξ * G x)) hG (fun _ => Real.exp_pos _)).weighted
        (fun x => Real.exp (ξ * G x))
        (hG'.comp (D.continuous_from_weighted _ hG (fun _ => Real.exp_pos _)))
        (fun _ => Real.exp_pos _) = D := by
  rw [D.weightedMetric_comp hD _ _ hG' hG (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)]
  apply weighted_eq_self_of_one D hD
  intro x
  rw [← Real.exp_add]
  simp

/-- SV-14.17, deletion: on `sup_V |G - G(z)| ≤ M`, a full-field mixed success
`(ε, A)` gives a fine mixed success `(e^{2ξM} ε, e^{2ξM} A)`. -/
theorem mixedSuccess_fine_of_full {d : ℕ} (D E : ExtMetric (Fin d → ℝ)) (hEL : E.IsLength)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (G : (Fin d → ℝ) → ℝ)
    (hGD : Continuous ((fun x => Real.exp (-ξ * G x)) ∘ D.val))
    (hGE : Continuous ((fun x => Real.exp (-ξ * G x)) ∘ E.val))
    {z : Fin d → ℝ} {r M ε A C : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hosc : ∀ x ∈ workingAnnulus z r, |G x - G z| ≤ M)
    (h : MixedSuccess D E ε A C z r) :
    MixedSuccess (D.weighted _ hGD (fun _ => Real.exp_pos _))
      (E.weighted _ hGE (fun _ => Real.exp_pos _))
      (Real.exp (2 * (ξ * M)) * ε) (Real.exp (2 * (ξ * M)) * A) C z r := by
  have hlo : ∀ x ∈ workingAnnulus z r,
      Real.exp (-ξ * G z - ξ * M) ≤ Real.exp (-ξ * G x) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hosc x hx))
    nlinarith [h1.1, h1.2]
  have hhi : ∀ x ∈ workingAnnulus z r,
      Real.exp (-ξ * G x) ≤ Real.exp (-ξ * G z + ξ * M) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hosc x hx))
    nlinarith [h1.1, h1.2]
  have h' := MixedSuccess.weighted D E _ hGD hGE (fun _ => Real.exp_pos _)
    (fun q hq => (E.nonsingular_weighted_iff hEL _ hGE (fun _ => Real.exp_pos _) q).mpr hq)
    hr hε hA (Real.exp_pos _) hlo hhi h
  have hratio : Real.exp (-ξ * G z + ξ * M) / Real.exp (-ξ * G z - ξ * M) =
      Real.exp (2 * (ξ * M)) := exp_ratio _ _
  rwa [hratio] at h'

/-- SV-14.17, restoration: on `sup_V |G - G(z)| ≤ M`, a fine mixed success
`(ε, A)` restores to a full-field mixed success `(e^{2ξM} ε, e^{2ξM} A)`. -/
theorem mixedSuccess_full_of_fine {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (hDL : D.IsLength) (hEL : E.IsLength)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (G : (Fin d → ℝ) → ℝ)
    (hGD : Continuous ((fun x => Real.exp (-ξ * G x)) ∘ D.val))
    (hGE : Continuous ((fun x => Real.exp (-ξ * G x)) ∘ E.val))
    (hGD' : Continuous ((fun x => Real.exp (ξ * G x)) ∘ D.val))
    (hGE' : Continuous ((fun x => Real.exp (ξ * G x)) ∘ E.val))
    {z : Fin d → ℝ} {r M ε A C : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hosc : ∀ x ∈ workingAnnulus z r, |G x - G z| ≤ M)
    (h : MixedSuccess (D.weighted _ hGD (fun _ => Real.exp_pos _))
      (E.weighted _ hGE (fun _ => Real.exp_pos _)) ε A C z r) :
    MixedSuccess D E (Real.exp (2 * (ξ * M)) * ε) (Real.exp (2 * (ξ * M)) * A) C z r := by
  set Df := D.weighted _ hGD (fun _ => Real.exp_pos _)
  set Ef := E.weighted _ hGE (fun _ => Real.exp_pos _)
  have hvD : Continuous ((fun x => Real.exp (ξ * G x)) ∘ Df.val) :=
    hGD'.comp (D.continuous_from_weighted _ hGD (fun _ => Real.exp_pos _))
  have hvE : Continuous ((fun x => Real.exp (ξ * G x)) ∘ Ef.val) :=
    hGE'.comp (E.continuous_from_weighted _ hGE (fun _ => Real.exp_pos _))
  have hlo : ∀ x ∈ workingAnnulus z r,
      Real.exp (ξ * G z - ξ * M) ≤ Real.exp (ξ * G x) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hosc x hx))
    nlinarith [h1.1, h1.2]
  have hhi : ∀ x ∈ workingAnnulus z r,
      Real.exp (ξ * G x) ≤ Real.exp (ξ * G z + ξ * M) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hosc x hx))
    nlinarith [h1.1, h1.2]
  have hDr := restore_fine_metric D hDL ξ G hGD hGD'
  have hEr := restore_fine_metric E hEL ξ G hGE hGE'
  have hns : ∀ q, Ef.Nonsingular q → (Ef.weighted _ hvE (fun _ => Real.exp_pos _)).Nonsingular q := by
    intro q hq
    rw [hEr]
    exact (E.nonsingular_weighted_iff hEL _ hGE (fun _ => Real.exp_pos _) q).mp hq
  have h' := MixedSuccess.weighted Df Ef _ hvD hvE (fun _ => Real.exp_pos _) hns
    hr hε hA (Real.exp_pos _) hlo hhi h
  have hratio : Real.exp (ξ * G z + ξ * M) / Real.exp (ξ * G z - ξ * M) =
      Real.exp (2 * (ξ * M)) := exp_ratio _ _
  rw [hratio, hDr, hEr] at h'
  exact h'

/-- The conclusion of SV-14.14 (`exists_mixed_connector_seed_event`) for the full
field: for all `ε, p₀ > 0` a deterministic `K > 0`, uniform in `z, r`, and an
event of failure `≤ p₀` with mixed success `(ε, K R_r)`. -/
def FullMixedEventBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D E : Ω → LSCMetric (Fin d → ℝ)) (R : ℝ → ℝ) : Prop :=
  ∀ ε p₀ : ℝ, 0 < ε → 0 < p₀ → ∃ K : ℝ, 0 < K ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
    ∃ event : Set Ω, P eventᶜ ≤ ENNReal.ofReal p₀ ∧ ∀ ω ∈ event,
      MixedSuccess (D ω).toExtMetric (E ω).toExtMetric ε (K * R r) 3 z r

/-- SV-14.14 in the form consumed by SV-14.17. -/
theorem fullMixedEventBound_of_mesh {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (hd : 0 < d)
    (D E : Ω → LSCMetric (Fin d → ℝ)) (ρ₁ β : ℕ → ℝ) (R : ℝ → ℝ)
    (sD : (Fin d → ℝ) → ℝ → Ω → ℝ)
    (hβ : ∀ ℓ, 0 ≤ β ℓ) (hsum : Summable (fun ℓ => ρ₁ ℓ * β ℓ))
    (hR : ∀ r, 0 < r → 0 < R r) (hsD : ∀ z r ω, 0 < r → 0 < sD z r ω)
    (hmesh : MeshCoreEventBound P D E ρ₁ β R sD)
    (hinv : DInverseCrossingInput P D sD) : FullMixedEventBound P D E R := by
  intro ε p₀ hε hp₀
  obtain ⟨K, hK, h⟩ := exists_mixed_connector_seed_event P hd D E ρ₁ β R sD hβ hsum hR hsD
    hmesh hinv ε p₀ hε hp₀
  refine ⟨K, hK, fun z r hr => ?_⟩
  obtain ⟨_, _, event, hev, hω⟩ := h z r hr
  exact ⟨event, hev, fun ω hω' => (hω ω hω').1⟩

/-- SV-14.17 (`exists_fine_mixedSuccess`): for all `ε, p₀ > 0` there are
deterministic `K > 0` and `M ≥ 0`, uniform in `z, r`, and for every annulus an
event of failure `≤ p₀` on which the coarse oscillation on `V(z,r)` is at most
`M` and the actual fine metrics `e^{-ξ G_r}·D`, `e^{-ξ G_r}·E` have mixed success
`(ε, K R_r)`. On the oscillation event, `mixedSuccess_full_of_fine` restores
any fine success to the full field with coefficients multiplied by `e^{2ξM}`. -/
theorem exists_fine_mixedSuccess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D E : Ω → LSCMetric (Fin d → ℝ)) (R : ℝ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (G : ℝ → Ω → (Fin d → ℝ) → ℝ)
    (hGD : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (D ω).toExtMetric.val))
    (hGE : ∀ r ω, Continuous ((fun x => Real.exp (-ξ * G r ω x)) ∘ (E ω).toExtMetric.val))
    (hEL : ∀ ω, (E ω).toExtMetric.IsLength) (hR : ∀ r, 0 < r → 0 < R r)
    (hfull : FullMixedEventBound P D E R) (hosc : CoarseOscillationInput P G)
    (ε p₀ : ℝ) (hε : 0 < ε) (hp₀ : 0 < p₀) :
    ∃ K M : ℝ, 0 < K ∧ 0 ≤ M ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
      ∃ event : Set Ω, P eventᶜ ≤ ENNReal.ofReal p₀ ∧ ∀ ω ∈ event,
        (∀ x ∈ workingAnnulus z r, |G r ω x - G r ω z| ≤ M) ∧
        MixedSuccess ((D ω).toExtMetric.weighted _ (hGD r ω) (fun _ => Real.exp_pos _))
          ((E ω).toExtMetric.weighted _ (hGE r ω) (fun _ => Real.exp_pos _))
          ε (K * R r) 3 z r := by
  obtain ⟨M, hM, hoscM⟩ := hosc (p₀ / 2) (by positivity)
  set c : ℝ := Real.exp (2 * (ξ * M)) with hc
  have hcpos : 0 < c := Real.exp_pos _
  obtain ⟨K, hK, hev⟩ := hfull (ε / c) (p₀ / 2) (div_pos hε hcpos) (by positivity)
  refine ⟨c * K, M, mul_pos hcpos hK, hM, fun z r hr => ?_⟩
  obtain ⟨event, hP, hω⟩ := hev z r hr
  refine ⟨event ∩ {ω | ∀ x ∈ workingAnnulus z r, |G r ω x - G r ω z| ≤ M}, ?_, ?_⟩
  · rw [compl_inter]
    calc P (eventᶜ ∪ {ω | ∀ x ∈ workingAnnulus z r, |G r ω x - G r ω z| ≤ M}ᶜ)
        ≤ P eventᶜ + P {ω | ∀ x ∈ workingAnnulus z r, |G r ω x - G r ω z| ≤ M}ᶜ :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (p₀ / 2) + ENNReal.ofReal (p₀ / 2) :=
          add_le_add hP (hoscM z r hr)
      _ = ENNReal.ofReal p₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · rintro ω ⟨hωe, hωo⟩
    refine ⟨hωo, ?_⟩
    have h := mixedSuccess_fine_of_full (D ω).toExtMetric (E ω).toExtMetric (hEL ω) hξ
      (G r ω) (hGD r ω) (hGE r ω) hr (div_pos hε hcpos).le
      (mul_nonneg hK.le (hR r hr).le) hωo (hω ω hωe)
    have h1 : Real.exp (2 * (ξ * M)) * (ε / c) = ε := by
      rw [← hc]
      field_simp
    have h2 : Real.exp (2 * (ξ * M)) * (K * R r) = c * K * R r := by
      rw [← hc]
      ring
    rwa [h1, h2] at h

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.MixedSuccess.weighted
#print axioms PositiveQMetric.S14.mixedSuccess_fine_of_full
#print axioms PositiveQMetric.S14.mixedSuccess_full_of_fine
#print axioms PositiveQMetric.S14.exists_fine_mixedSuccess
#print axioms PositiveQMetric.S14.fullMixedEventBound_of_mesh
