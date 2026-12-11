import MinkowskiContent.Filtration.Decorrelation

/-!
# The scalar inequality and the conditional von Bahr–Esseen inequality (blueprint C, node F6 (a), (b))

Source: [MC] §11 ((11.8), the `p`-th moment bound of the centred occupations); blueprint `blueprint/C.md` §C.F,
**F6 (a), (b)** (the paper's Burkholder/von Bahr–Esseen step, `1 < p ≤ 2`).

* **F6 (a)** `abs_add_rpow_le`: for `1 < p ≤ 2` and all real `v, z`,
  `|v + z|^p ≤ |v|^p + p sgn(v)|v|^{p-1} z + C_p |z|^p` with `C_p = vbeConst p = 3^p + p 2^{p-1} + 1`;
  `sgn(v)|v|^{p-1}` is written `sgnPow p v = v |v|^{p-2}`.
* `setIntegral_eq_zero_of_indep`, `integral_mul_eq_zero_of_indep`: if `X` is `(m₀ ⊔ m₁)`-measurable, integrable and
  centred on `m₀` (`∫_A X = 0`, `A ∈ m₀`), and `m₀ ⊔ m₁` is independent of `M`, then `X` is centred on `m₀ ⊔ M`, hence
  `E[Y X] = 0` for every `(m₀ ⊔ M)`-measurable `Y` with `Y X` integrable.
* **F6 (b)** `integral_abs_sum_rpow_le` (conditional von Bahr–Esseen): if `m_none, m_i` (`i ∈ ι`) are mutually
  independent σ-algebras, `X_i ∈ L^p` is a.e. `(m_none ⊔ m_i)`-measurable and centred on `m_none`, then for every finite
  `s`, `E|∑_{i∈s} X_i|^p ≤ C_p ∑_{i∈s} E|X_i|^p`.

Proof of (b): induction over `s`; with `S = ∑_{i∈s'} X_i` and `X = X_j` (`j ∉ s'`), (a) gives
`E|S + X|^p ≤ E|S|^p + p E[sgnPow(S) X] + C_p E|X|^p`; `sgnPow(S)` is `(m_none ⊔ ⨆_{i∈s'} m_i)`-measurable and
`m_none ⊔ m_j ⊥ ⨆_{i∈s'} m_i`, so `E[sgnPow(S) X] = 0` (π–λ on `{A ∩ B}`, then the conditional expectation);
integrability by `|S|^{p-1}|X| ≤ |S|^p + |X|^p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MinkowskiContent.Filtration

/-! ## F6 (a): the scalar inequality -/

/-- The constant of F6 (a): `C_p = 3^p + p 2^{p-1} + 1`. -/
def vbeConst (p : ℝ) : ℝ := 3 ^ p + p * 2 ^ (p - 1) + 1

theorem one_le_vbeConst {p : ℝ} (hp : 0 ≤ p) : 1 ≤ vbeConst p := by
  have h1 : 0 ≤ (3 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have h2 : 0 ≤ p * (2 : ℝ) ^ (p - 1) := mul_nonneg hp (Real.rpow_nonneg (by norm_num) _)
  unfold vbeConst; linarith

/-- `sgn(v)|v|^{p-1}`, written `v |v|^{p-2}` (`= 0` at `v = 0`). -/
def sgnPow (p v : ℝ) : ℝ := v * |v| ^ (p - 2)

theorem measurable_sgnPow (p : ℝ) : Measurable (sgnPow p) :=
  measurable_id.mul (measurable_abs.pow_const _)

theorem abs_sgnPow {p : ℝ} (hp : 1 < p) (v : ℝ) : |sgnPow p v| = |v| ^ (p - 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [sgnPow, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hv' : 0 < |v| := abs_pos.2 hv
    rw [sgnPow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have : p - 1 = 1 + (p - 2) := by ring
    rw [this, Real.rpow_add hv', Real.rpow_one]

/-- `sgnPow p v · v ζ = |v|^p ζ`. -/
theorem sgnPow_mul_eq {p : ℝ} (v ζ : ℝ) (hv : v ≠ 0) : sgnPow p v * (v * ζ) = |v| ^ p * ζ := by
  have hv' : 0 < |v| := abs_pos.2 hv
  have e : v * v = |v| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs, sq]
  have : p = 2 + (p - 2) := by ring
  rw [sgnPow, show v * |v| ^ (p - 2) * (v * ζ) = (v * v) * |v| ^ (p - 2) * ζ by ring, e,
    ← Real.rpow_add hv', ← this]

/-- **F6 (a)**: for `1 < p ≤ 2` and all real `v, z`,
`|v + z|^p ≤ |v|^p + p sgn(v)|v|^{p-1} z + C_p |z|^p`. -/
theorem abs_add_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (v z : ℝ) :
    |v + z| ^ p ≤ |v| ^ p + p * sgnPow p v * z + vbeConst p * |z| ^ p := by
  have hp0 : 0 < p := by linarith
  have hC := one_le_vbeConst hp0.le
  have hz0 : 0 ≤ |z| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [zero_add, abs_zero, Real.zero_rpow hp0.ne', sgnPow, zero_mul, mul_zero, add_zero]
    nlinarith
  by_cases hzv : |v| ≤ 2 * |z|
  · -- large increment
    have hzpos : 0 < |z| := by have := abs_pos.2 hv; linarith
    have h1 : |v + z| ^ p ≤ 3 ^ p * |z| ^ p := by
      rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le v z).trans (by linarith)) hp0.le
    have h2 : -(p * sgnPow p v * z) ≤ p * 2 ^ (p - 1) * |z| ^ p := by
      have e1 : |p * sgnPow p v * z| = p * |v| ^ (p - 1) * |z| := by
        rw [abs_mul, abs_mul, abs_of_pos hp0, abs_sgnPow hp1]
      have e2 : |v| ^ (p - 1) ≤ 2 ^ (p - 1) * |z| ^ (p - 1) := by
        rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
        exact Real.rpow_le_rpow (abs_nonneg _) hzv (by linarith)
      have e3 : |z| ^ (p - 1) * |z| = |z| ^ p := by
        rw [← Real.rpow_add_one hzpos.ne']; ring_nf
      calc -(p * sgnPow p v * z) ≤ |p * sgnPow p v * z| := neg_le_abs _
        _ = p * |v| ^ (p - 1) * |z| := e1
        _ ≤ p * (2 ^ (p - 1) * |z| ^ (p - 1)) * |z| := by gcongr
        _ = p * 2 ^ (p - 1) * (|z| ^ (p - 1) * |z|) := by ring
        _ = p * 2 ^ (p - 1) * |z| ^ p := by rw [e3]
    have h3 : 0 ≤ |v| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have h4 : (3 ^ p + p * 2 ^ (p - 1)) * |z| ^ p ≤ vbeConst p * |z| ^ p :=
      mul_le_mul_of_nonneg_right (by unfold vbeConst; linarith) hz0
    nlinarith
  · -- small increment: `z = vζ`, `|ζ| < 1/2`
    rw [not_le] at hzv
    have hvpos : 0 < |v| := abs_pos.2 hv
    set ζ : ℝ := z / v with hζ
    have hzeq : z = v * ζ := by rw [hζ]; field_simp
    have hζabs : |ζ| < 1 / 2 := by
      rw [hζ, abs_div, div_lt_iff₀ hvpos]; linarith
    have hζ1 : -1 ≤ ζ := by linarith [neg_abs_le ζ]
    have h1ζ : 0 < 1 + ζ := by linarith [neg_abs_le ζ]
    -- `|v + z|^p = |v|^p (1 + ζ)^p`
    have hvz : |v + z| ^ p = |v| ^ p * (1 + ζ) ^ p := by
      rw [hzeq, show v + v * ζ = v * (1 + ζ) by ring, abs_mul, abs_of_pos h1ζ,
        Real.mul_rpow (abs_nonneg _) h1ζ.le]
    -- Bernoulli: `(1 + ζ)^p ≤ 1 + pζ + ζ²`
    have hB : (1 + ζ) ^ p ≤ 1 + p * ζ + ζ ^ 2 := by
      have hb := rpow_one_add_le_one_add_mul_self hζ1 (p := p - 1) (by linarith) (by linarith)
      have e : (1 + ζ) ^ p = (1 + ζ) ^ (p - 1) * (1 + ζ) := by
        rw [← Real.rpow_add_one h1ζ.ne']; ring_nf
      rw [e]
      calc (1 + ζ) ^ (p - 1) * (1 + ζ) ≤ (1 + (p - 1) * ζ) * (1 + ζ) :=
            mul_le_mul_of_nonneg_right hb h1ζ.le
        _ = 1 + p * ζ + (p - 1) * ζ ^ 2 := by ring
        _ ≤ 1 + p * ζ + ζ ^ 2 := by nlinarith [sq_nonneg ζ]
    -- `ζ² ≤ |ζ|^p`
    have hsq : ζ ^ 2 ≤ |ζ| ^ p := by
      rw [← sq_abs, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (by linarith) hp0.le hp2
    -- `|z|^p = |v|^p |ζ|^p` and `sgnPow(v) z = |v|^p ζ`
    have hzp : |z| ^ p = |v| ^ p * |ζ| ^ p := by
      rw [hzeq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hsg : sgnPow p v * z = |v| ^ p * ζ := by rw [hzeq, sgnPow_mul_eq v ζ hv]
    have hvp : 0 ≤ |v| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [hvz, mul_assoc, hsg, hzp]
    have hζp : 0 ≤ |ζ| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    calc |v| ^ p * (1 + ζ) ^ p ≤ |v| ^ p * (1 + p * ζ + |ζ| ^ p) :=
          mul_le_mul_of_nonneg_left (hB.trans (by linarith)) hvp
      _ = |v| ^ p + p * (|v| ^ p * ζ) + 1 * (|v| ^ p * |ζ| ^ p) := by ring
      _ ≤ |v| ^ p + p * (|v| ^ p * ζ) + vbeConst p * (|v| ^ p * |ζ| ^ p) := by
          gcongr

/-- `|v|^{p-1} |z| ≤ |v|^p + |z|^p` (`p ≥ 1`). -/
theorem rpow_sub_one_mul_le {p : ℝ} (hp : 1 ≤ p) (v z : ℝ) :
    |v| ^ (p - 1) * |z| ≤ |v| ^ p + |z| ^ p := by
  have hv0 : 0 ≤ |v| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have hz0 : 0 ≤ |z| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total |v| |z| with h | h
  · have h1 : |v| ^ (p - 1) ≤ |z| ^ (p - 1) := Real.rpow_le_rpow (abs_nonneg _) h (by linarith)
    rcases eq_or_lt_of_le (abs_nonneg z) with h0 | h0
    · rw [← h0, mul_zero]; exact add_nonneg hv0 (Real.rpow_nonneg le_rfl _)
    · have e : |z| ^ (p - 1) * |z| = |z| ^ p := by rw [← Real.rpow_add_one h0.ne']; ring_nf
      calc |v| ^ (p - 1) * |z| ≤ |z| ^ (p - 1) * |z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |z| ^ p := e
        _ ≤ |v| ^ p + |z| ^ p := by linarith
  · rcases eq_or_lt_of_le (abs_nonneg v) with h0 | h0
    · have hz : |z| = 0 := le_antisymm (h0 ▸ h) (abs_nonneg _)
      rw [hz, mul_zero]; exact add_nonneg hv0 (Real.rpow_nonneg le_rfl _)
    · have e : |v| ^ (p - 1) * |v| = |v| ^ p := by rw [← Real.rpow_add_one h0.ne']; ring_nf
      calc |v| ^ (p - 1) * |z| ≤ |v| ^ (p - 1) * |v| :=
            mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |v| ^ p := e
        _ ≤ |v| ^ p + |z| ^ p := by linarith

/-! ## Orthogonality from independence -/

section Ortho

variable {Ω : Type*} {m₀ m₁ M : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Centering propagates**: if `X` is `(m₀ ⊔ m₁)`-measurable, integrable and centred on `m₀`, and
`m₀ ⊔ m₁ ⊥ M`, then `∫_C X = 0` for every `C ∈ m₀ ⊔ M`. -/
theorem setIntegral_eq_zero_of_indep [IsProbabilityMeasure P] (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
    (hM : M ≤ mΩ) (hind : Indep (m₀ ⊔ m₁) M P) {X : Ω → ℝ} (hX : AEStronglyMeasurable[m₀ ⊔ m₁] X P)
    (hXi : Integrable X P) (hcent : ∀ A, MeasurableSet[m₀] A → ∫ ω in A, X ω ∂P = 0) :
    ∀ C, MeasurableSet[m₀ ⊔ M] C → ∫ ω in C, X ω ∂P = 0 := by
  have h0M : m₀ ⊔ M ≤ mΩ := sup_le h₀ hM
  have hX'm : StronglyMeasurable[m₀ ⊔ m₁] (hX.mk X) := hX.stronglyMeasurable_mk
  have hXX' : X =ᵐ[P] hX.mk X := hX.ae_eq_mk
  have hX'i : Integrable (hX.mk X) P := hXi.congr hXX'
  have hcent' : ∀ A, MeasurableSet[m₀] A → ∫ ω in A, hX.mk X ω ∂P = 0 := fun A hA =>
    (integral_congr_ae (ae_restrict_of_ae hXX')).symm.trans (hcent A hA)
  have htot : ∫ ω, hX.mk X ω ∂P = 0 := by
    rw [← setIntegral_univ]; exact hcent' univ MeasurableSet.univ
  -- the π-system `{A ∩ B : A ∈ m₀, B ∈ M}` generates `m₀ ⊔ M`
  let S : Set (Set Ω) := {C | ∃ A B, MeasurableSet[m₀] A ∧ MeasurableSet[M] B ∧ C = A ∩ B}
  have hS : IsPiSystem S := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ _
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', by ext; simp only [mem_inter_iff]; tauto⟩
  have hgen : m₀ ⊔ M = MeasurableSpace.generateFrom S := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, MeasurableSet.univ, (inter_univ A).symm⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, B, MeasurableSet.univ, hB, (univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact MeasurableSet.inter (le_sup_left (a := m₀) (b := M) A hA) (le_sup_right (a := m₀) (b := M) B hB)
  have key : ∀ C, MeasurableSet[m₀ ⊔ M] C → ∫ ω in C, hX.mk X ω ∂P = 0 := by
    intro C hC
    refine MeasurableSpace.induction_on_inter (C := fun C _ => ∫ ω in C, hX.mk X ω ∂P = 0) hgen hS
      ?_ ?_ ?_ ?_ C hC
    · simp
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      have hAm : MeasurableSet A := h₀ A hA
      have hBm : MeasurableSet B := hM B hB
      have hf : Measurable[m₀ ⊔ m₁] (A.indicator (hX.mk X)) :=
        hX'm.measurable.indicator (le_sup_left (a := m₀) (b := m₁) A hA)
      have hg : Measurable[M] (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hB
      have hfg : IndepFun (A.indicator (hX.mk X)) (B.indicator fun _ => (1 : ℝ)) P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hg.comap_le) hf.comap_le
      have e : ∀ ω, (A ∩ B).indicator (hX.mk X) ω =
          A.indicator (hX.mk X) ω * B.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [indicator, ha, hb]
      rw [← integral_indicator (hAm.inter hBm)]
      simp_rw [e]
      rw [hfg.integral_fun_mul_eq_mul_integral (hf.mono (sup_le h₀ h₁) le_rfl).aestronglyMeasurable
        (hg.mono hM le_rfl).aestronglyMeasurable, integral_indicator hAm, hcent' A hA, zero_mul]
    · intro t htm ht
      have h := integral_add_compl (h0M t htm) hX'i
      rw [ht, zero_add, htot] at h
      exact h
    · intro f hdisj hfm hf
      rw [integral_iUnion (fun i => h0M _ (hfm i)) hdisj hX'i.integrableOn]
      simp [hf]
  intro C hC
  exact (integral_congr_ae (ae_restrict_of_ae hXX')).trans (key C hC)

/-- **Orthogonality from independence**: under the hypotheses of `setIntegral_eq_zero_of_indep`, `E[Y X] = 0` for every
`(m₀ ⊔ M)`-measurable `Y` with `Y X` integrable. -/
theorem integral_mul_eq_zero_of_indep [IsProbabilityMeasure P] (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
    (hM : M ≤ mΩ) (hind : Indep (m₀ ⊔ m₁) M P) {X : Ω → ℝ} (hX : AEStronglyMeasurable[m₀ ⊔ m₁] X P)
    (hXi : Integrable X P) (hcent : ∀ A, MeasurableSet[m₀] A → ∫ ω in A, X ω ∂P = 0) {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable[m₀ ⊔ M] Y P) (hYX : Integrable (fun ω => Y ω * X ω) P) :
    ∫ ω, Y ω * X ω ∂P = 0 := by
  have h0M : m₀ ⊔ M ≤ mΩ := sup_le h₀ hM
  have hce : (fun _ => (0 : ℝ)) =ᵐ[P] P[X | m₀ ⊔ M] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h0M hXi (fun s _ _ => integrableOn_zero)
      (fun s hs _ => ?_) (stronglyMeasurable_const.aestronglyMeasurable)
    rw [integral_zero]
    exact (setIntegral_eq_zero_of_indep h₀ h₁ hM hind hX hXi hcent s hs).symm
  have h1 : P[Y * X | m₀ ⊔ M] =ᵐ[P] Y * P[X | m₀ ⊔ M] :=
    condExp_mul_of_aestronglyMeasurable_left hY hYX hXi
  calc ∫ ω, Y ω * X ω ∂P = ∫ ω, P[Y * X | m₀ ⊔ M] ω ∂P := (integral_condExp h0M).symm
    _ = ∫ ω, (Y * P[X | m₀ ⊔ M]) ω ∂P := integral_congr_ae h1
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hce.mono fun ω h => by
          simp only [Pi.mul_apply, ← h, mul_zero])]
        simp

end Ortho

/-! ## F6 (b): the conditional von Bahr–Esseen inequality -/

section VBE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_abs_rpow {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω => |f ω| ^ p) P := by
  have h := hf.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using h

/-- **F6 (b), conditional von Bahr–Esseen**: let `m_none, m_i` (`i ∈ ι`) be mutually independent sub-σ-algebras,
`1 < p ≤ 2`, and for `i ∈ s` let `X_i ∈ L^p` be a.e. `(m_none ⊔ m_i)`-measurable with `∫_A X_i = 0` for `A ∈ m_none`.
Then `E|∑_{i∈s} X_i|^p ≤ C_p ∑_{i∈s} E|X_i|^p`. -/
theorem integral_abs_sum_rpow_le [IsProbabilityMeasure P] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {ι : Type*} {m : Option ι → MeasurableSpace Ω} (hle : ∀ k, m k ≤ mΩ) (hind : iIndep m P)
    (s : Finset ι) {X : ι → Ω → ℝ} (hXm : ∀ i ∈ s, AEStronglyMeasurable[m none ⊔ m (some i)] (X i) P)
    (hXp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P)
    (hcent : ∀ i ∈ s, ∀ A, MeasurableSet[m none] A → ∫ ω in A, X i ω ∂P = 0) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ≤ vbeConst p * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂P := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hXm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hXp i (Finset.mem_insert_of_mem hi)) (fun i hi => hcent i (Finset.mem_insert_of_mem hi))
    have hYm := hXm j (Finset.mem_insert_self j s)
    have hYp := hXp j (Finset.mem_insert_self j s)
    have hYc := hcent j (Finset.mem_insert_self j s)
    have hS : MemLp (fun ω => ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P :=
      memLp_finsetSum s (f := X) fun i hi => hXp i (Finset.mem_insert_of_mem hi)
    -- strongly measurable versions of the `X_i`, `i ∈ s`
    choose! g hg hXg using fun i (hi : i ∈ s) => hXm i (Finset.mem_insert_of_mem hi)
    have hgG : StronglyMeasurable[m none ⊔ ⨆ i ∈ s, m (some i)] (fun ω => ∑ i ∈ s, g i ω) :=
      Finset.stronglyMeasurable_fun_sum s fun i hi => (hg i hi).mono
        (sup_le_sup_left (le_iSup₂ (f := fun i (_ : i ∈ s) => m (some i)) i hi) _)
    have hSg : (fun ω => ∑ i ∈ s, X i ω) =ᵐ[P] fun ω => ∑ i ∈ s, g i ω := by
      filter_upwards [(Filter.eventually_all_finset s).2 hXg] with ω hω
      exact Finset.sum_congr rfl hω
    have hsgn : AEStronglyMeasurable[m none ⊔ ⨆ i ∈ s, m (some i)]
        (fun ω => sgnPow p (∑ i ∈ s, X i ω)) P :=
      ⟨fun ω => sgnPow p (∑ i ∈ s, g i ω), ((measurable_sgnPow p).comp hgG.measurable).stronglyMeasurable,
        hSg.fun_comp (sgnPow p)⟩
    -- independence of `m_none ⊔ m_j` and `⨆_{i ∈ s} m_i`
    have hind' : Indep (m none ⊔ m (some j)) (⨆ i ∈ s, m (some i)) P := by
      have h := indep_iSup_of_disjoint hle hind (S := {none, some j}) (T := some '' (s : Set ι)) (by
        rw [Set.disjoint_left]
        rintro k hk ⟨i, hi, rfl⟩
        rcases hk with hk | hk
        · exact Option.some_ne_none i hk
        · exact hj (Option.some_injective _ hk ▸ hi))
      rw [iSup_insert, iSup_singleton, iSup_image] at h
      exact h
    have hY1 : Integrable (X j) P := hYp.integrable (by simpa using hp1.le)
    have hSp := integrable_abs_rpow hp0 hS
    have hYpp := integrable_abs_rpow hp0 hYp
    have hprod : Integrable (fun ω => sgnPow p (∑ i ∈ s, X i ω) * X j ω) P := by
      refine (hSp.add hYpp).mono' ((hsgn.mono (sup_le (hle none) (iSup₂_le fun i _ => hle (some i)))).mul
        hYp.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sgnPow hp1]
      exact rpow_sub_one_mul_le hp1.le _ _
    have horth : ∫ ω, sgnPow p (∑ i ∈ s, X i ω) * X j ω ∂P = 0 :=
      integral_mul_eq_zero_of_indep (hle none) (hle (some j)) (iSup₂_le fun i _ => hle (some i)) hind' hYm
        hY1 hYc hsgn hprod
    have hSYp : Integrable (fun ω => |X j ω + ∑ i ∈ s, X i ω| ^ p) P := integrable_abs_rpow hp0 (hYp.add hS)
    simp_rw [Finset.sum_insert hj]
    have hpt : ∀ ω, |X j ω + ∑ i ∈ s, X i ω| ^ p ≤ |∑ i ∈ s, X i ω| ^ p +
        p * (sgnPow p (∑ i ∈ s, X i ω) * X j ω) + vbeConst p * |X j ω| ^ p := by
      intro ω
      rw [add_comm, ← mul_assoc]
      exact abs_add_rpow_le hp1 hp2 _ _
    have hA : Integrable (fun ω => p * (sgnPow p (∑ i ∈ s, X i ω) * X j ω)) P := hprod.const_mul p
    have hB : Integrable (fun ω => vbeConst p * |X j ω| ^ p) P := hYpp.const_mul _
    have hAB : Integrable (fun ω => |∑ i ∈ s, X i ω| ^ p + p * (sgnPow p (∑ i ∈ s, X i ω) * X j ω)) P :=
      hSp.add hA
    have hle1 : ∫ ω, |X j ω + ∑ i ∈ s, X i ω| ^ p ∂P ≤
        ∫ ω, (|∑ i ∈ s, X i ω| ^ p + p * (sgnPow p (∑ i ∈ s, X i ω) * X j ω) +
          vbeConst p * |X j ω| ^ p) ∂P :=
      integral_mono hSYp (hAB.add hB) hpt
    rw [integral_add hAB hB, integral_add hSp hA, integral_const_mul, integral_const_mul, horth, mul_zero,
      add_zero] at hle1
    calc ∫ ω, |X j ω + ∑ i ∈ s, X i ω| ^ p ∂P
        ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P + vbeConst p * ∫ ω, |X j ω| ^ p ∂P := hle1
      _ ≤ vbeConst p * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂P + vbeConst p * ∫ ω, |X j ω| ^ p ∂P := by gcongr
      _ = vbeConst p * (∫ ω, |X j ω| ^ p ∂P + ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂P) := by ring

end VBE

end MinkowskiContent.Filtration
