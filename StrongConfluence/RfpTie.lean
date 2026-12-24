import StrongConfluence.RfpMeas
import StrongConfluence.ResUse
import StrongConfluence.NoiCanon

/-!
# The reference path, part 4: a finite tie has probability zero; the fibres

* `hit_fibre`: **the effect of a weight on a fibre** of the fibre rule: two good coefficient vectors `a, b ∈ cod r` which agree off the label `i`, `a i ≤ b i`.
* `out_fibre`: `F_out` is the same for all good coefficient vectors which agree off `i`.
* `sec_fibre`: the estimate for the preliminary estimate: if `F_hit ≤ F_out + η` at `b` and the crossing at `a` costs at least `a_*`, then `(e^{ξ g_* (b i - a i)} - 1) a_* ≤ η`.
* `as_noTie`: for two compact sets `A`, `B`: almost surely there is no finite tie, for any dyadic test cube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance (IsWholeSpaceField)
open StrongConfluence.Nrm StrongConfluence.Tkt StrongConfluence.Res StrongConfluence.Noi
open scoped ENNReal

namespace StrongConfluence.Rfp
variable {d : ℕ} {I : Type*} [Fintype I] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : I → Nrm.Test d} {A B C S : Set (Space d)}

/-! ### The fibre -/

theorem comb_single {a b : I → ℝ} {i : I} (h : ∀ j, j ≠ i → a j = b j) (x : Space d) : comb g (b - a) x = (b i - a i) * g i x := by
  classical
  rw [comb_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.sub_apply, h j hj, sub_self, zero_mul]) fun h => absurd (Finset.mem_univ i) h, Pi.sub_apply]

/-- the metric at `b` is the metric at `a` with the weight `e^{ξ (b i - a i) g_i}` -/
theorem fibre_eq {r : Dist (Space d)} {a b : I → ℝ} (ha : a ∈ cod ξ ρ D g r) (hb : b ∈ cod ξ ρ D g r) {i : I} (h : ∀ j, j ≠ i → a j = b j) :
    (nrm ξ ρ D (addF r (comb g b))).toExtMetric = weylMet (nrm ξ ρ D (addF r (comb g a))).toExtMetric fun x => Real.exp (ξ * ((b i - a i) * g i x)) := by
  rw [(rel_iff ha.1).1 (rel_of_cod hb ha)]
  simp only [comb_single h]

/-- **The effect of a weight on a fibre.** The dimension-free form: any label `i`, the other coefficients fixed. -/
theorem hit_fibre (hξ : 0 ≤ ξ) {r : Dist (Space d)} {a b : I → ℝ} (ha : a ∈ cod ξ ρ D g r) (hb : b ∈ cod ξ ρ D g r) {i : I} (h : ∀ j, j ≠ i → a j = b j) (hab : a i ≤ b i) {gs : ℝ} (hgs : 0 ≤ gs) (h0 : ∀ x, 0 ≤ g i x)
    {z : Space d} {s : ℝ} (hs : 0 < s) (hg : ∀ x ∈ cshl z s 2 3, gs ≤ g i x) (hC : C ⊆ cbox z (s * 2)) (hA : Disjoint A (obox z (s * 3))) :
    hit (nrm ξ ρ D (addF r (comb g a))).toExtMetric A C B + ENNReal.ofReal (Real.exp (ξ * gs * (b i - a i)) - 1) * shCross (nrm ξ ρ D (addF r (comb g a))).toExtMetric z s 2 3 ≤
      hit (nrm ξ ρ D (addF r (comb g b))).toExtMetric A C B := by
  rw [fibre_eq ha hb h]
  exact hit_exp ha.1.regular hξ (sub_nonneg.2 hab) hgs (continuous_test (g i)) h0 hs hg hC hA

/-- `F_out` is constant on the fibre. -/
theorem out_fibre {r : Dist (Space d)} {a b : I → ℝ} (ha : a ∈ cod ξ ρ D g r) (hb : b ∈ cod ξ ρ D g r) {i : I} (h : ∀ j, j ≠ i → a j = b j) (hS : ∀ x ∈ S, g i x = 0) (A B : Set (Space d)) :
    intSetDist (nrm ξ ρ D (addF r (comb g b))).toExtMetric S A B = intSetDist (nrm ξ ρ D (addF r (comb g a))).toExtMetric S A B := by
  rw [fibre_eq ha hb h]
  refine out_weyl ha.1.regular ?_ (fun _ => Real.exp_pos _) (fun x hx => by rw [hS x hx, mul_zero, mul_zero, Real.exp_zero]) A B
  have := continuous_test (g i)
  fun_prop

/-- **The length of the section** (for the preliminary estimate): on a fibre, if `F_hit ≤ F_out + η < ∞` at `b` and the test crossing costs at least `a_*` at `a`, `a i ≤ b i`, then `(e^{ξ g_* (b i - a i)} - 1) a_* ≤ η`.
`F_out ≤ F_hit` at `a` is the lower bound of the event `0 ≤ F_hit - F_out ≤ η`. -/
theorem sec_fibre (hξ : 0 ≤ ξ) {r : Dist (Space d)} {a b : I → ℝ} (ha : a ∈ cod ξ ρ D g r) (hb : b ∈ cod ξ ρ D g r) {i : I} (h : ∀ j, j ≠ i → a j = b j) (hab : a i ≤ b i) {gs : ℝ} (hgs : 0 ≤ gs) (h0 : ∀ x, 0 ≤ g i x)
    {z : Space d} {s : ℝ} (hs : 0 < s) (hg : ∀ x ∈ cshl z s 2 3, gs ≤ g i x) (hC : C ⊆ cbox z (s * 2)) (hA : Disjoint A (obox z (s * 3))) (hS : ∀ x ∈ S, g i x = 0) {η as : ℝ} (hη : 0 ≤ η)
    (hfin : intSetDist (nrm ξ ρ D (addF r (comb g a))).toExtMetric S A B < ∞) (h1 : intSetDist (nrm ξ ρ D (addF r (comb g a))).toExtMetric S A B ≤ hit (nrm ξ ρ D (addF r (comb g a))).toExtMetric A C B)
    (h2 : hit (nrm ξ ρ D (addF r (comb g b))).toExtMetric A C B ≤ intSetDist (nrm ξ ρ D (addF r (comb g b))).toExtMetric S A B + ENNReal.ofReal η)
    (h3 : ENNReal.ofReal as ≤ shCross (nrm ξ ρ D (addF r (comb g a))).toExtMetric z s 2 3) : (Real.exp (ξ * gs * (b i - a i)) - 1) * as ≤ η := by
  have h4 := ((add_le_add h1 (mul_le_mul' le_rfl h3)).trans (hit_fibre (B := B) hξ ha hb h hab hgs h0 hs hg hC hA)).trans h2
  rw [out_fibre ha hb h hS] at h4
  have h5 := ENNReal.le_of_add_le_add_left hfin.ne h4
  have h6 : 0 ≤ Real.exp (ξ * gs * (b i - a i)) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg (mul_nonneg hξ hgs) (sub_nonneg.2 hab)))
  rwa [← ENNReal.ofReal_mul h6, ENNReal.ofReal_le_ofReal_iff hη] at h5

/-! ### Ties -/

/-- the metric as a function of `(R, a)` -/
theorem aemeasurable_nrm_fibre (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} {Z : Ω → I → ℝ} {R : Ω → Dist (Space d)} (H : Coef P h g Z R) :
    AEMeasurable (fun p : Dist (Space d) × (I → ℝ) => nrm ξ ρ D (addF p.1 (comb g p.2))) ((P.map R).prod volume) := by
  have := H.isProb
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff H.measurable.aemeasurable).2 inferInstance
  have h1 : AEMeasurable (nrm ξ ρ D) (P.map h) := aemeasurable_nrm_field hD (P.map h) id (Pin.field_iff.2 (Pin.field_iff.1 H.field).map_id)
  refine h1.comp_quasiMeasurePreserving ⟨measurable_addF_comb' g, ?_⟩
  rw [← H.map_eq]
  exact (absc_prod _).map (measurable_addF_comb' g)

/-- one test cube -/
theorem ae_not_tie (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Q : Par K) (hA : IsCompact A) (hB : IsCompact B)
    (c : Cube d) (hc : 3 / 2 * Q.A * side c ≤ 1) (hAB : Disjoint (A ∪ B) (obox (ctr c) ((Q.C + 1) * side c))) (n : ℕ) :
    ∀ᵐ ω ∂P, ¬(hit (nrm ξ ρ D (field S ω)).toExtMetric A (cub c) B = intSetDist (nrm ξ ρ D (field S ω)).toExtMetric (far (Q.C + 1) A B c n) A B ∧ hit (nrm ξ ρ D (field S ω)).toExtMetric A (cub c) B < ∞) := by
  have := S.whiteNoise.isProbabilityMeasure
  let i : Res.Idx d := (c, 0)
  have H := coef_one S Q i hc
  let T : Set (LSCMetric (Space d)) := {M | hit M.toExtMetric A (cub c) B = intSetDist M.toExtMetric (far (Q.C + 1) A B c n) A B ∧ hit M.toExtMetric A (cub c) B < ∞}
  let s : Set (Dist (Space d) × (Unit → ℝ)) := {p | nrm ξ ρ D (addF p.1 (comb (fun _ : Unit => Q.g i) p.2)) ∈ Tᶜ}
  have hs : NullMeasurableSet s ((P.map (rst S (fun _ : Unit => Q.e i) fun _ => Q.g i)).prod volume) := (aemeasurable_nrm_fibre hD H).nullMeasurable (measurableSet_tie _ hA hB c n).compl
  have hside := side_pos c
  have hCpos := Q.C_pos
  have hC4 := Q.four_le_C
  -- on almost every fibre there is at most one tie
  have h1 : ∀ᵐ r ∂P.map (rst S (fun _ : Unit => Q.e i) fun _ => Q.g i), ∀ᵐ a : Unit → ℝ, (r, a) ∈ s := by
    filter_upwards [H.ae_ae_cod hd hD] with r hr
    let W : Set (Unit → ℝ) := {a | a ∈ cod ξ ρ D (fun _ : Unit => Q.g i) r ∧ (r, a) ∉ s}
    have key : ∀ a ∈ W, ∀ b ∈ W, ¬a () < b () := fun a ha b hb hlt => by
      have ta : nrm ξ ρ D (addF r (comb (fun _ : Unit => Q.g i) a)) ∈ T := not_not.1 ha.2
      have tb : nrm ξ ρ D (addF r (comb (fun _ : Unit => Q.g i) b)) ∈ T := not_not.1 hb.2
      have hab : ∀ j : Unit, j ≠ () → a j = b j := fun j hj => absurd (Subsingleton.elim j ()) hj
      have e := fibre_eq ha.1 hb.1 hab
      have hg := continuous_test (Q.g i)
      have hτ := sub_pos.2 hlt
      refine no_two_ties (S := far (Q.C + 1) A B c n) (A := A) (B := B) (C := cub c) (z := ctr c) (r := side c) (Λ := Real.exp (ξ * ((b () - a ()) * Q.lo))) ha.1.1.regular (w := fun x => Real.exp (ξ * ((b () - a ()) * Q.g i x))) (by fun_prop)
        (fun x => Real.one_le_exp (mul_nonneg hξ.le (mul_nonneg hτ.le (Q.g_nonneg i x)))) hside (Real.one_lt_exp_iff.2 (mul_pos hξ (mul_pos hτ Q.lo_pos))) (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ ta.1 ta.2 ?_
      · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Q.le_g i ?_) hτ.le) hξ.le)
        exact Nrm.cbox_subset_obox _ (by linarith) hx.1
      · have h2 : Q.g i x = 0 := Q.g_eq_zero i fun h3 => by
          have h4 : x ∈ obox (ctr c) ((Q.C + 1) * side c) := Nrm.cbox_subset_obox _ (by linarith) h3
          rcases hx with hx | hx
          · exact hx.2 h4
          · exact disjoint_left.1 hAB hx h4
        simp only [h2, mul_zero, Real.exp_zero]
      · exact Nrm.cbox_mono _ (by linarith)
      · exact (hAB.mono_left subset_union_left).mono_right (Nrm.obox_mono _ (by nlinarith))
      · rw [← e]; exact tb.1
    have hW : W.Subsingleton := fun a ha b hb => funext fun j => le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))
    have hW0 : volume W = 0 := hW.measure_zero _
    filter_upwards [hr, measure_eq_zero_iff_ae_notMem.1 hW0] with a h2 h3
    by_contra h4
    exact h3 ⟨h2, h4⟩
  filter_upwards [H.of_ae_ae hs h1, H.eq] with ω h2 h3
  rw [h3]; exact h2

theorem noTie_scale {κ σ : ℝ} {M M' : LSCMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ x, M' x = ENNReal.ofReal c * M x) (H : NoTie κ σ M.toExtMetric A B) : NoTie κ σ M'.toExtMetric A B := by
  have e : M'.toExtMetric = smulMet ⟨c, hc⟩ M.toExtMetric := ExtMetric.ext fun x => (h x).trans (smulMet_apply (⟨c, hc⟩ : PosReal) M.toExtMetric x.1 x.2).symm
  have c0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h1 : ∀ C, hit M'.toExtMetric A C B = ENNReal.ofReal c * hit M.toExtMetric A C B := fun C => by
    have h2 : ∀ x : Space d × Space d, M'.toExtMetric x = ENNReal.ofReal c * M.toExtMetric x := h
    simp only [hit, h2, ← mul_add, ENNReal.mul_iInf_of_ne c0 ENNReal.ofReal_ne_top]
  intro k hk hd n ht
  refine H k hk hd n ?_
  rw [h1, e, intSetDist_smulMet] at ht
  exact ⟨(ENNReal.mul_right_inj c0 ENNReal.ofReal_ne_top).1 ht.1, (ENNReal.mul_lt_top_iff.1 ht.2).elim (fun h => h.2) fun h => h.elim (fun h => absurd h c0) fun h => h ▸ ENNReal.zero_lt_top⟩

theorem inv_noTie (κ σ : ℝ) (A B : Set (Space d)) : Inv fun g => NoTie κ σ (nrm ξ ρ D g).toExtMetric A B := inv_nrm (p := fun M => NoTie κ σ M.toExtMetric A B) fun _ _ _ hc h H => noTie_scale hc h H

/-- the constants `κ`, `σ` of the test cubes are chosen before `q`, `ρ`, `D`, `A`, `B` -/
theorem exists_noTie (hd : 2 ≤ d) (hξ : 0 < ξ) : ∃ κ σ : ℝ, ∀ {q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}, IsExponentialMetric ξ q ρ D → ∀ A B : Set (Space d), IsCompact A → IsCompact B →
    AS ρ fun g => NoTie κ σ (nrm ξ ρ D g).toExtMetric A B := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK⟩ := exists_kernel_pos d
  obtain ⟨Q⟩ := exists_par K hK
  refine ⟨Q.C + 1, 3 / 2 * Q.A, fun {q ρ D} hD A B hA hB => ?_⟩
  have h1 : ∀ᵐ ω ∂P₀ d, NoTie (Q.C + 1) (3 / 2 * Q.A) (nrm ξ ρ D (field (canon K) ω)).toExtMetric A B := by
    simp only [NoTie, ae_all_iff]
    exact fun c hc hAB n => ae_not_tie hd hξ hD (canon K) Q hA hB c hc hAB n
  have := (canon K).whiteNoise.isProbabilityMeasure
  have hh := isWholeSpaceField (canon K)
  have hp := Pin.isPinnedField_repin ρ hh
  have hm : NullMeasurableSet {g : Dist (Space d) | NoTie (Q.C + 1) (3 / 2 * Q.A) (nrm ξ ρ D g).toExtMetric A B} (law ρ) := (aemeasurable_nrm_law (by omega) hD ρ).nullMeasurable (measurableSet_noTie _ _ hA hB)
  refine (as_iff (by omega)).2 ?_
  rw [← map_eq_law (by omega) hp] at hm ⊢
  have hf : AEMeasurable (fun ω => Lfp.repin ρ (field (canon K) ω)) (P₀ d) := (measurable_field hp).aemeasurable
  change Measure.map (fun ω => Lfp.repin ρ (field (canon K) ω)) (P₀ d) {g : Dist (Space d) | NoTie (Q.C + 1) (3 / 2 * Q.A) (nrm ξ ρ D g).toExtMetric A B}ᶜ = 0
  rw [Measure.map_apply₀ hf hm.compl]
  exact ae_iff.1 (h1.mono fun ω h => ((inv_noTie _ _ A B).repin ρ _).2 h)

end StrongConfluence.Rfp
