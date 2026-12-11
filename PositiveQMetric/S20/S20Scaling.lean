import PositiveQMetric.S20.B2_08Quantile
import PositiveQMetric.S21.WitnessTransport
import PositiveQMetric.Interfaces.I11Inputs

/-!
# S20-Scaling: exact covariance of the local detour event (`S20DetourScalingInput`)

Target `S20DetourScalingInput` (`S20/B2_Inputs.lean:55`), the scaling input of SV-20.8
(`s20_08_local_detours`, Lemma 13.39's "use the strong scaling rule at the end"; paper text
4712–4776, Definition 1.1 and Lemma 2.1). The consumer's instantiation is field 3's pair: the
canonical rule `Ecan` (which `Asm6TransferCountField` takes `Canonical ∧ Strong ∧ Normalized`) and a
strong competitor `Dcomp`, on the pinned field law `normLGFLaw p.d`, with the actual unit
`s_r(z) = r^{ξQ} e^{ξ h_r(z)}` (`s21Unit`, the unit of `Asm6TransferCountField`).

* `s20sc_localDetours_similarity` (deterministic): if `E(z + r x, z + r y) = σ E'(x, y)` and the
  same for `D` (`r, σ > 0`), the local detour property of `(E, D)` at centre `z + r w`, radius `r ρ`,
  unit `s` gives the one of `(E', D')` at centre `w`, radius `ρ`, unit `s / σ` (geodesic pieces are
  pushed forward by `x ↦ z + r x`, replacements pulled back; lengths and distances divide by `σ`).
* `s20DetourScalingInput_holds`: for any two `Strong` rules (in particular the canonical rule of
  field 3, which is strong, and every strong competitor) the input holds with `sc ω r z =
  s21Unit p r z ω`. No measurability of the detour event is used (outer measure, both directions).

Proof. Let `T h = h(r·+z) − h_r(z)` (law-preserving, `map_affineComp_sub_sphereAvg`). Exact
covariance and Weyl scaling (`S13.ae_strong_similarity`) give a.s.
`E_h(z + r x, z + r y) = s_r(z) E_{T h}(x, y)`, the same for `D`; so the event at `(z, r)` for `h`
implies the event at `(0, 1)` with unit `1` for `T h`, and `μ(A_{z,r}) ≤ μ(T⁻¹ B) ≤ μ(B)`. For the
reverse, `S h = h(r⁻¹(· − z)) − h_{r⁻¹}(−r⁻¹ z)` is law-preserving and `T (S h) = h + c(h)` with a
constant `c(h)`; pinning (`h_1(0) = 0` a.s. for `h` and for `T (S h)`) forces `c = 0` a.s., so
`T (S h) = h` a.s., and the inverse similarity moves the `(0, 1)`-event of `h = T (S h)` to the
`(z, r)`-event of `S h`: `μ(B) ≤ μ(S⁻¹ A_{z,r}) ≤ μ(A_{z,r})`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {d : ℕ}

/-! ## Deterministic transport of the local detour property -/

/-- Box membership under the similarity `x ↦ z + r x`. -/
theorem s20sc_mem_obox_iff {z w x : Space d} {r ρ : ℝ} (hr : 0 < r) :
    z + r • x ∈ obox (z + r • w) (r * ρ) ↔ x ∈ obox w ρ := by
  simp only [obox, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [show z i + r * x i - (z i + r * w i) = r * (x i - w i) by ring, abs_mul, abs_of_pos hr]
  exact mul_lt_mul_iff_of_pos_left hr

/-- Lengths under a map scaling every distance by `σ`. -/
theorem s20sc_len_comp {E E' : ExtMetric (Space d)} {f : Space d → Space d} {σ : ℝ}
    (hE : ∀ x y, E (f x, f y) = ENNReal.ofReal σ * E' (x, y)) (P : ℝ → Space d) (a b : ℝ) :
    E.len (f ∘ P) a b = ENNReal.ofReal σ * E'.len P a b := by
  unfold ExtMetric.len
  have h1 : (E.pt ∘ (f ∘ P)) = (fun x : E'.Space => E.pt (f (E'.val x))) ∘ (E'.pt ∘ P) := rfl
  rw [h1]
  exact curveLength_comp_of_edist_eq (fun a b => hE (E'.val a) (E'.val b)) _ a b

/-- Metric continuity under a map scaling every distance by `σ`. -/
theorem s20sc_continuousOn_comp {E E' : ExtMetric (Space d)} {f : Space d → Space d} {σ : ℝ}
    (hE : ∀ x y, E (f x, f y) = ENNReal.ofReal σ * E' (x, y)) {P : ℝ → Space d} {s : Set ℝ}
    (hP : ContinuousOn (E'.pt ∘ P) s) : ContinuousOn (E.pt ∘ (f ∘ P)) s := by
  have hlip : LipschitzWith (Real.toNNReal σ) (fun x : E'.Space => E.pt (f (E'.val x))) := by
    intro a b
    change E (f (E'.val a), f (E'.val b)) ≤ _ * E' (E'.val a, E'.val b)
    rw [hE]
    rfl
  exact hlip.continuous.comp_continuousOn hP

/-- **The local detour property under a similarity** (deterministic). If
`E(z + r x, z + r y) = σ E'(x, y)` and `D(z + r x, z + r y) = σ D'(x, y)` with `r, σ > 0`, the
property of `(E, D)` at centre `z + r w`, radius `r ρ` and unit `s` gives the property of
`(E', D')` at centre `w`, radius `ρ` and unit `s / σ`. -/
theorem s20sc_localDetours_similarity {E D E' D' : ExtMetric (Space d)} {z : Space d} {r σ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ)
    (hE : ∀ x y, E (z + r • x, z + r • y) = ENNReal.ofReal σ * E' (x, y))
    (hD : ∀ x y, D (z + r • x, z + r • y) = ENNReal.ofReal σ * D' (x, y))
    {c₀ K s ρ : ℝ} {w : Space d}
    (h : S20LocalDetours E D c₀ K s (z + r • w) (r * ρ)) :
    S20LocalDetours E' D' c₀ K (s / σ) w ρ := by
  let f : Space d → Space d := fun x => z + r • x
  let g : Space d → Space d := fun y => r⁻¹ • (y - z)
  have hfg : ∀ y, f (g y) = y := fun y => by
    simp only [f, g, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hgf : ∀ x, g (f x) = x := fun x => by
    simp only [f, g, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hE' : ∀ x y, E (f x, f y) = ENNReal.ofReal σ * E' (x, y) := hE
  have hD' : ∀ x y, D (f x, f y) = ENNReal.ofReal σ * D' (x, y) := hD
  have hfcont : Continuous f := continuous_const.add (continuous_id.const_smul r)
  have hgcont : Continuous g := (continuous_id.sub continuous_const).const_smul r⁻¹
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hσt : ENNReal.ofReal σ ≠ ∞ := ENNReal.ofReal_ne_top
  have hEinv : ∀ x y, E' (g x, g y) = ENNReal.ofReal σ⁻¹ * E (x, y) := by
    intro x y
    have hxy := hE' (g x) (g y)
    rw [hfg, hfg] at hxy
    rw [hxy, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), inv_mul_cancel₀ hσ.ne',
      ENNReal.ofReal_one, one_mul]
  have hcle : ∀ (L : ℝ≥0∞) (x : ℝ), ENNReal.ofReal σ * L ≤ ENNReal.ofReal (σ * x) →
      L ≤ ENNReal.ofReal x := fun L x hL => by
    rw [ENNReal.ofReal_mul hσ.le] at hL
    exact (ENNReal.mul_le_mul_iff_right hσ0 hσt).mp hL
  have hclt : ∀ (L : ℝ≥0∞) (x : ℝ), ENNReal.ofReal σ * L < ENNReal.ofReal (σ * x) →
      L < ENNReal.ofReal x := fun L x hL => by
    rw [ENNReal.ofReal_mul hσ.le] at hL
    exact (ENNReal.mul_lt_mul_iff_right hσ0 hσt).mp hL
  have hclt' : ∀ (L : ℝ≥0∞) (x : ℝ), ENNReal.ofReal (σ * x) < ENNReal.ofReal σ * L →
      ENNReal.ofReal x < L := fun L x hL => by
    rw [ENNReal.ofReal_mul hσ.le] at hL
    exact (ENNReal.mul_lt_mul_iff_right hσ0 hσt).mp hL
  have hmem : ∀ (x : Space d) (ρ' : ℝ), f x ∈ obox (z + r • w) (r * ρ') ↔ x ∈ obox w ρ' :=
    fun x ρ' => s20sc_mem_obox_iff hr
  have h4 : 4 * (r * ρ) = r * (4 * ρ) := by ring
  intro J c e hJ t ht hJt hJc hJe
  obtain ⟨hce, hcurve, hcont, hinj, hfin, hgeo⟩ := hJ
  have hJ' : S20GeodesicPiece E (f ∘ J) c e := by
    refine ⟨hce, ⟨hcurve.1, s20sc_continuousOn_comp hE' hcurve.2⟩,
      hfcont.comp_continuousOn hcont, (Function.LeftInverse.injective hgf).comp_injOn hinj,
      ?_, ?_⟩
    · rw [s20sc_len_comp hE']
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    · intro a b ha hab hb
      rw [s20sc_len_comp hE', hgeo a b ha hab hb]
      exact (hE' (J a) (J b)).symm
  have hJt' : (f ∘ J) t ∈ obox (z + r • w) (r * ρ) := (hmem _ _).2 hJt
  have hJc' : (f ∘ J) c ∉ obox (z + r • w) (4 * (r * ρ)) := by
    rw [h4]
    exact fun hh => hJc ((hmem _ _).1 hh)
  have hJe' : (f ∘ J) e ∉ obox (z + r • w) (4 * (r * ρ)) := by
    rw [h4]
    exact fun hh => hJe ((hmem _ _).1 hh)
  obtain ⟨R, sm, sp, u, v, a, h1, h2, h3, h4', hRc, hRcont, hRinj, hR0, hR1, havoid, hmaps,
    hlen, hu, huv, hv1, ha, hlenuv, hDuv⟩ := h (f ∘ J) c e hJ' t ht hJt' hJc' hJe'
  have hRR : f ∘ (g ∘ R) = R := funext fun τ => hfg (R τ)
  have hlenR : ∀ a b, E.len R a b = ENNReal.ofReal σ * E'.len (g ∘ R) a b := fun a b => by
    rw [← s20sc_len_comp hE' (g ∘ R) a b, hRR]
  refine ⟨g ∘ R, sm, sp, u, v, a / σ, h1, h2, h3, h4',
    ⟨hRc.1, s20sc_continuousOn_comp hEinv hRc.2⟩, hgcont.comp_continuousOn hRcont,
    (Function.LeftInverse.injective hfg).comp_injOn hRinj, ?_, ?_, ?_, ?_, ?_, hu, huv, hv1,
    div_pos ha hσ, ?_, ?_⟩
  · change g (R 0) = J sm
    rw [hR0]
    exact hgf _
  · change g (R 1) = J sp
    rw [hR1]
    exact hgf _
  · rintro τ hτ ⟨τ', hτ', hJτ⟩
    refine havoid τ hτ ⟨τ', hτ', ?_⟩
    change f (J τ') = R τ
    rw [hJτ]
    exact hfg _
  · intro τ hτ
    have hRτ := hmaps hτ
    rw [← hfg (R τ), h4] at hRτ
    exact (hmem _ _).1 hRτ
  · refine hcle _ _ ?_
    rw [← hlenR, show σ * (K * (s / σ)) = K * s by field_simp]
    exact hlen
  · refine hclt _ _ ?_
    rw [← hlenR, show σ * (c₀ * (a / σ)) = c₀ * a by field_simp]
    exact hlenuv
  · have hDR := hD' (g (R u)) (g (R v))
    rw [hfg, hfg] at hDR
    refine hclt' _ _ ?_
    rw [show σ * (a / σ) = a by field_simp]
    exact hDuv.trans_eq hDR

/-! ## The scaling input for strong rules -/

open Assembly HigherDimLQGMetric

/-- The normalizing map at `(r, z)`: `T h = h(r·+z) − h_r(z)` (Lemma 2.1). -/
def s20scNorm {d : ℕ} (r : ℝ) (z : Space d) (h : Distribution d) : Distribution d :=
  addConst (affineComp r z h) (-sphereAvg h r z)

theorem s20sc_measurable_norm {d : ℕ} (r : ℝ) (z : Space d) :
    Measurable (s20scNorm (d := d) r z) :=
  (measurable_id.affineComp r z).addConst ((measurable_sphereAvg_left r z).comp measurable_id).neg

theorem s20sc_map_norm {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Space d) :
    (normLGFLaw d).map (s20scNorm r z) = normLGFLaw d := by
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd
  have := hnorm.map_affineComp_sub_sphereAvg hd hr z
  rw [Measure.map_id] at this
  exact this

/-- `T_{r,z} (T_{r⁻¹, −r⁻¹ z} h)` is `h` plus a constant (deterministic, `r > 0`). -/
theorem s20sc_norm_norm_inv {d : ℕ} {r : ℝ} (hr : 0 < r) (z : Space d) (h : Distribution d) :
    s20scNorm r z (s20scNorm r⁻¹ (-(r⁻¹ • z)) h) =
      addConst h (-sphereAvg h r⁻¹ (-(r⁻¹ • z)) +
        -sphereAvg (s20scNorm r⁻¹ (-(r⁻¹ • z)) h) r z) := by
  unfold s20scNorm
  rw [affineComp_addConst hr, affineComp_affineComp_inv hr.ne', addConst_addConst]

/-- Almost surely `T_{r,z} ∘ T_{r⁻¹, −r⁻¹ z} = id` on the pinned law (pinning `h_1(0) = 0`). -/
theorem s20sc_ae_norm_norm_inv {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Space d) :
    ∀ᵐ h ∂normLGFLaw d, s20scNorm r z (s20scNorm r⁻¹ (-(r⁻¹ • z)) h) = h := by
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hS := s20sc_measurable_norm (d := d) r⁻¹ (-(r⁻¹ • z))
  have hT := s20sc_measurable_norm (d := d) r z
  have hmapTS : (normLGFLaw d).map (s20scNorm r z ∘ s20scNorm r⁻¹ (-(r⁻¹ • z))) =
      normLGFLaw d := by
    rw [← Measure.map_map hT hS, s20sc_map_norm hd (inv_pos.mpr hr), s20sc_map_norm hd hr]
  have hpin : ∀ᵐ g ∂normLGFLaw d, sphereAvg g 1 0 = 0 := hnorm.2
  have hpinTS : ∀ᵐ h ∂normLGFLaw d,
      sphereAvg (s20scNorm r z (s20scNorm r⁻¹ (-(r⁻¹ • z)) h)) 1 0 = 0 :=
    ae_of_ae_map (hT.comp hS).aemeasurable (by rw [hmapTS]; exact hpin)
  filter_upwards [hpin, hpinTS, hnorm.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0]
    with h hh0 hTS0 hconv
  obtain ⟨a, ha⟩ := hconv
  have ha' : Tendsto (sphereAvgSeq h 1 0) atTop (𝓝 a) := ha
  rw [s20sc_norm_norm_inv hr z h] at hTS0 ⊢
  rw [sphereAvg_addConst_of_tendsto hd1 ha', hh0, zero_add] at hTS0
  rw [hTS0, addConst_zero]

/-- **`S20DetourScalingInput` for strong rules** (Definition 1.1, Lemma 2.1): for any two
`Strong` rules `E, D` (field 3: the canonical rule, which is strong, and any strong competitor),
on the pinned field law with the actual unit `s_r(z) = r^{ξQ} e^{ξ h_r(z)}`, the local detour event
at `(z, r)` with cost `K s_r(z)` has the probability of the normalized event at `(0, 1)` with cost
`K`. -/
theorem s20DetourScalingInput_holds (p : Parameters) {E D : Rule p} (hE : Strong p E)
    (hD : Strong p D) (c₀ : ℝ) :
    S20DetourScalingInput (normLGFLaw p.d) (fun h => (E h).toExtMetric)
      (fun h => (D h).toExtMetric) c₀ (fun h r z => s21Unit p r z h) := by
  intro K z r hr
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  set rr : Scale := ⟨r, hr⟩
  set A := {h : Distribution p.d | S20LocalDetours (E h).toExtMetric (D h).toExtMetric c₀ K
    (s21Unit p r z h) z r}
  set B := {h : Distribution p.d | S20LocalDetours (E h).toExtMetric (D h).toExtMetric c₀ K
    1 0 1}
  -- the similarity at `(r, z)`, almost surely
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm rr z (hE.2.2 μ id hplus rr z)
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm rr z (hD.2.2 μ id hplus rr z)
  set T := s20scNorm (d := p.d) r z
  have hT := s20sc_measurable_norm (d := p.d) r z
  have hTmap : μ.map T = μ := s20sc_map_norm hd2 hr z
  have hunit : ∀ h : Distribution p.d,
      s21Unit p r z h = r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r z) := fun h => by
    simp only [s21Unit, abs_of_pos hr]
  have hσpos : ∀ h : Distribution p.d,
      0 < r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r z) := fun h =>
    mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
  -- `μ(A) ≤ μ(B)`
  have hAB : ∀ᵐ h ∂μ, h ∈ A → T h ∈ B := by
    filter_upwards [hsimE, hsimD] with h hEh hDh hA
    have hA' : S20LocalDetours (E h).toExtMetric (D h).toExtMetric c₀ K
        (r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r z)) (z + r • (0 : Space p.d))
        (r * 1) := by
      rw [smul_zero, add_zero, mul_one, ← hunit]
      exact hA
    have hres := s20sc_localDetours_similarity (E' := (E (T h)).toExtMetric)
      (D' := (D (T h)).toExtMetric) hr (hσpos h) (fun x y => hEh x y) (fun x y => hDh x y) hA'
    rw [div_self (hσpos h).ne'] at hres
    exact hres
  have hle1 : μ A ≤ μ B :=
    (measure_mono_ae (by filter_upwards [hAB] with h hh hA using hh hA)).trans
      (s21_measure_le_of_preimage μ hT hTmap B)
  -- `μ(B) ≤ μ(A)`
  set S := s20scNorm (d := p.d) r⁻¹ (-(r⁻¹ • z))
  have hS := s20sc_measurable_norm (d := p.d) r⁻¹ (-(r⁻¹ • z))
  have hSmap : μ.map S = μ := s20sc_map_norm hd2 (inv_pos.mpr hr) _
  have hpull : ∀ {P : Distribution p.d → Prop}, (∀ᵐ g ∂μ, P g) → ∀ᵐ h ∂μ, P (S h) :=
    fun hP => ae_of_ae_map hS.aemeasurable (by rw [hSmap]; exact hP)
  have hBA : ∀ᵐ h ∂μ, h ∈ B → S h ∈ A := by
    filter_upwards [s20sc_ae_norm_norm_inv hd2 hr z, hpull hsimE, hpull hsimD]
      with h hTS hEh hDh hB
    set g := S h
    set σ := r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg g r z)
    have hσ : 0 < σ := hσpos g
    have hinv : ∀ x : Space p.d, z + r • (-(r⁻¹ • z) + r⁻¹ • x) = x := fun x => by
      rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul]
      abel
    have hEinv : ∀ x y : Space p.d, (E (T g)).toExtMetric (-(r⁻¹ • z) + r⁻¹ • x,
        -(r⁻¹ • z) + r⁻¹ • y) = ENNReal.ofReal σ⁻¹ * (E g).toExtMetric (x, y) := by
      intro x y
      have hxy := hEh (-(r⁻¹ • z) + r⁻¹ • x) (-(r⁻¹ • z) + r⁻¹ • y)
      change E g (z + r • (-(r⁻¹ • z) + r⁻¹ • x), z + r • (-(r⁻¹ • z) + r⁻¹ • y)) =
        ENNReal.ofReal σ * E (T g) (-(r⁻¹ • z) + r⁻¹ • x, -(r⁻¹ • z) + r⁻¹ • y) at hxy
      rw [hinv, hinv] at hxy
      change E (T g) (-(r⁻¹ • z) + r⁻¹ • x, -(r⁻¹ • z) + r⁻¹ • y) =
        ENNReal.ofReal σ⁻¹ * E g (x, y)
      rw [hxy, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), inv_mul_cancel₀ hσ.ne',
        ENNReal.ofReal_one, one_mul]
    have hDinv : ∀ x y : Space p.d, (D (T g)).toExtMetric (-(r⁻¹ • z) + r⁻¹ • x,
        -(r⁻¹ • z) + r⁻¹ • y) = ENNReal.ofReal σ⁻¹ * (D g).toExtMetric (x, y) := by
      intro x y
      have hxy := hDh (-(r⁻¹ • z) + r⁻¹ • x) (-(r⁻¹ • z) + r⁻¹ • y)
      change D g (z + r • (-(r⁻¹ • z) + r⁻¹ • x), z + r • (-(r⁻¹ • z) + r⁻¹ • y)) =
        ENNReal.ofReal σ * D (T g) (-(r⁻¹ • z) + r⁻¹ • x, -(r⁻¹ • z) + r⁻¹ • y) at hxy
      rw [hinv, hinv] at hxy
      change D (T g) (-(r⁻¹ • z) + r⁻¹ • x, -(r⁻¹ • z) + r⁻¹ • y) =
        ENNReal.ofReal σ⁻¹ * D g (x, y)
      rw [hxy, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), inv_mul_cancel₀ hσ.ne',
        ENNReal.ofReal_one, one_mul]
    have hB' : S20LocalDetours (E (T g)).toExtMetric (D (T g)).toExtMetric c₀ K 1
        (-(r⁻¹ • z) + r⁻¹ • z) (r⁻¹ * r) := by
      rw [neg_add_cancel, inv_mul_cancel₀ hr.ne']
      change T (S h) = h at hTS
      change S20LocalDetours (E (T (S h))).toExtMetric (D (T (S h))).toExtMetric c₀ K 1 0 1
      rw [hTS]
      exact hB
    have hres := s20sc_localDetours_similarity (inv_pos.mpr hr) (inv_pos.mpr hσ) hEinv hDinv hB'
    rw [one_div, inv_inv] at hres
    change S20LocalDetours (E g).toExtMetric (D g).toExtMetric c₀ K (s21Unit p r z g) z r
    rw [hunit]
    exact hres
  have hle2 : μ B ≤ μ A :=
    (measure_mono_ae (by filter_upwards [hBA] with h hh hB using hh hB)).trans
      (s21_measure_le_of_preimage μ hS hSmap A)
  exact le_antisymm hle1 hle2

/-- The same input with §13's raw unit `i11RawUnit` at the exact profile `c_r = |r|^{ξQ}`
(definitionally `s21Unit`). -/
theorem s20DetourScalingInput_holds_rawUnit (p : Parameters) {E D : Rule p} (hE : Strong p E)
    (hD : Strong p D) (c₀ : ℝ) :
    S20DetourScalingInput (normLGFLaw p.d) (fun h => (E h).toExtMetric)
      (fun h => (D h).toExtMetric) c₀
      (fun h r z => Interfaces.i11RawUnit p (fun r => |r| ^ (p.ξ.1 * Q p)) r z h) :=
  s20DetourScalingInput_holds p hE hD c₀

/-- **Consumer check (SV-20.8, `s20_08_local_detours`)**: for field 3's pair the scaled marginal
of the local detour property follows from the certified-cost input at `(0, 1)` alone. -/
theorem s20_08_local_detours_strong (p : Parameters) {E D : Rule p} (hE : Strong p E)
    (hD : Strong p D) {c₀ : ℝ}
    (hcert : S20CertifiedDetourBoundInput (normLGFLaw p.d) (fun h => (E h).toExtMetric)
      (fun h => (D h).toExtMetric) c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Space p.d) (r : ℝ), 0 < r →
      ENNReal.ofReal (1 - ε) < normLGFLaw p.d {h | S20LocalDetours (E h).toExtMetric
        (D h).toExtMetric c₀ K (s21Unit p r z h) z r} :=
  s20_08_local_detours hcert (s20DetourScalingInput_holds p hE hD c₀) hε

end PositiveQMetric

#print axioms PositiveQMetric.s20sc_localDetours_similarity
#print axioms PositiveQMetric.s20sc_ae_norm_norm_inv
#print axioms PositiveQMetric.s20DetourScalingInput_holds
#print axioms PositiveQMetric.s20DetourScalingInput_holds_rawUnit
#print axioms PositiveQMetric.s20_08_local_detours_strong
