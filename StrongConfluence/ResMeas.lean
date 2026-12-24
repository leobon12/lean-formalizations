import StrongConfluence.NrmMeas
import StrongConfluence.NrmNode
import NonposCharge.Proofs.S15AtoLine

/-!
# The fibre rule, part 1: the Weyl rule for a continuum of shifts

`comb g t = Σ_i t_i g_i` for finitely many test functions `g_i`. The Weyl rule is given for one deterministic shift at a time. Here: for almost every pair `(t, h)` (`ae_weylAt_comb`), for Lebesgue measure in `t ∈ ℝ^I`.
The set of pairs is not known to be measurable; it contains the set of the pairs with `e^{-c|t-q|} D̃(h+f_q) ≤ D̃(h+f_t) ≤ e^{c|t-q|} D̃(h+f_q)` for all rational `q`, up to a null set, and that set is measurable up to a null set.

* `isClosed_le`: `M ≤ M'` is a closed relation of metrics
* `ae_shift`: an a.s. property of the field, invariant under constants, holds for almost every shift `(t,h) ↦ h + Σ t_i g_i`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric hiding Test
open NonposCharge.Proofs
open StrongConfluence.Nrm
open StrongConfluence.Lfp (repin pair)
open scoped ENNReal

namespace StrongConfluence.Res

variable {d : ℕ}

/-! ### Closed relation, products of measures -/

theorem isClosed_le : IsClosed {q : LSCMetric (Space d) × LSCMetric (Space d) | ∀ x, q.1 x ≤ q.2 x} := by
  have hc : Continuous (LSCMetric.toEpigraph (α := Space d)) := LSCMetric.isEmbedding_toEpigraph.continuous
  refine IsSeqClosed.isClosed fun u q hu hlim x => ?_
  have h1 := (hc.tendsto _).comp ((continuous_fst.tendsto q).comp hlim)
  have h2 := (hc.tendsto _).comp ((continuous_snd.tendsto q).comp hlim)
  obtain ⟨p, hp, hpl⟩ := Appendix.EpigraphFun.recovery_of_tendsto h2 x
  refine (Appendix.EpigraphFun.le_liminf_of_tendsto h1 p x hp).trans ?_
  change _ ≤ q.2.toEpigraph x
  rw [← hpl.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => hu n (p n))

theorem nullMeasurableSet_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {M M' : α → LSCMetric (Space d)} (h : AEMeasurable M μ) (h' : AEMeasurable M' μ) : NullMeasurableSet {a | ∀ x, M a x ≤ M' a x} μ := by
  have := secondCountable_metrics (d := d)
  exact (h.prodMk h').nullMeasurable isClosed_le.measurableSet

theorem pi_ac_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1, μ, ν, _, _, h => by
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).map_eq, ← ((measurePreserving_piFinSuccAbove ν 0).symm).map_eq]
    exact ((h 0).prod (pi_ac_fin n _ _ fun i => h _)).map (MeasurableEquiv.measurable _)

theorem pi_ac {I : Type*} [Fintype I] {μ ν : I → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  let e := (Fintype.equivFin I).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq]
  exact (pi_ac_fin _ _ _ fun i => h _).map (MeasurableEquiv.measurable _)

/-- a set of pairs with null sections -/
theorem ae_prod_of_forall {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a, b) ∈ s) : ∀ᵐ p ∂μ.prod ν, p ∈ s := by
  refine mem_ae_iff.2 ?_
  change (μ.prod ν) sᶜ = 0
  rw [Measure.prod_apply₀ hs.compl]
  exact (lintegral_congr_ae (h.mono fun _ ha => mem_ae_iff.1 ha)).trans lintegral_zero

/-! ### Finite combinations -/

variable {I : Type*} [Fintype I] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- `Σ_i t_i g_i` -/
def comb (g : I → Test d) (t : I → ℝ) : Test d := ∑ i, t i • g i

theorem comb_add (g : I → Test d) (s t : I → ℝ) : comb g (s + t) = comb g s + comb g t := by
  simp only [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem comb_neg (g : I → Test d) (t : I → ℝ) : comb g (-t) = -comb g t := by
  simp only [comb, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
theorem comb_sub (g : I → Test d) (s t : I → ℝ) : comb g (s - t) = comb g s - comb g t := by
  rw [sub_eq_add_neg, comb_add, comb_neg, sub_eq_add_neg]
theorem comb_zero (g : I → Test d) : comb g 0 = 0 := by simp [comb]
theorem test_add_apply (f f' : Test d) (x : Space d) : (f + f' : Test d) x = f x + f' x := rfl
theorem test_sub_apply (f f' : Test d) (x : Space d) : (f - f' : Test d) x = f x - f' x := rfl
theorem test_neg_apply (f : Test d) (x : Space d) : (-f : Test d) x = -f x := rfl

/-- the evaluation as a linear map -/
def evL (x : Space d) : Test d →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comb_apply (g : I → Test d) (t : I → ℝ) (x : Space d) : comb g t x = ∑ i, t i * g i x := by
  exact (map_sum (evL x) (fun i => t i • g i) Finset.univ).trans (Finset.sum_congr rfl fun _ _ => rfl)

theorem continuous_test (f : Test d) : Continuous f := f.contDiff.continuous

theorem addF_comb_add (r : Dist (Space d)) (g : I → Test d) (s t : I → ℝ) : addF (addF r (comb g s)) (comb g t) = addF r (comb g (s + t)) := by
  rw [addF_addF, comb_add]

/-- `|Σ t_i g_i| ≤ G |t|` -/
theorem exists_bound (g : I → Test d) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (t : I → ℝ) (x : Space d), |comb g t x| ≤ G * ‖t‖ := by
  have h : ∀ i, ∃ M, ∀ x, ‖g i x‖ ≤ M := fun i => (continuous_test (g i)).bounded_above_of_compact_support (g i).hasCompactSupport
  choose M hM using h
  have h0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0)
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => h0 i, fun t x => ?_⟩
  rw [comb_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul (hM i x) (norm_le_pi_norm t i) (abs_nonneg _) (h0 i)

/-- the map `(t,h) ↦ h + Σ t_i g_i - const`, pinned again -/
def shf (ρ : PinDensity (Space d)) (g : I → Test d) (p : (I → ℝ) × Dist (Space d)) : Dist (Space d) := repin ρ (addF p.2 (comb g p.1))

theorem measurable_addF_comb (g : I → Test d) : Measurable fun p : (I → ℝ) × Dist (Space d) => addF p.2 (comb g p.1) := by
  let G : I → C(Space d, ℝ) := fun i => ⟨g i, continuous_test (g i)⟩
  let F : (I → ℝ) → C(Space d, ℝ) := fun t => ∑ i, t i • G i
  have hF : Continuous F := by fun_prop
  have h : (fun p : (I → ℝ) × Dist (Space d) => addF p.2 (comb g p.1)) = fun p => HigherDimLQGMetric.addFun p.2 (F p.1) := funext fun p => by
    change addF p.2 (comb g p.1) = addF p.2 (F p.1 : Space d → ℝ)
    congr 1; funext x
    rw [comb_apply]
    simp [F, G, ContinuousMap.sum_apply]
  rw [h]
  exact HigherDimLQGMetric.measurable_addFun.comp (measurable_snd.prodMk (hF.measurable.comp measurable_fst))

theorem measurable_shf (ρ : PinDensity (Space d)) (g : I → Test d) : Measurable (shf ρ g) := (Lfp.measurable_repin ρ).comp (measurable_addF_comb g)

/-- the law of the field is quasi-invariant, jointly in the coefficients -/
theorem qmp_shf (hd : 2 ≤ d) (ρ : PinDensity (Space d)) (g : I → Test d) : Measure.QuasiMeasurePreserving (shf ρ g) ((volume : Measure (I → ℝ)).prod (law ρ)) (law ρ) := by
  have := isProb_law (by omega) ρ
  refine ⟨measurable_shf ρ g, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (measurable_shf ρ g) hN]
  have h1 : AS ρ fun h => h ∉ N := (as_iff (by omega)).2 (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 : ∀ᵐ p ∂(volume : Measure (I → ℝ)).prod (law ρ), p ∈ (shf ρ g ⁻¹' N)ᶜ := by
    refine ae_prod_of_forall ((measurable_shf ρ g) hN).compl.nullMeasurableSet (Eventually.of_forall fun t => ?_)
    filter_upwards [((h1.shift_repin hd (comb g t)).and (AS.pinned ρ)).law (by omega)] with h hh
    change shf ρ g (t, h) ∉ N
    rw [shf, Lfp.repin_add_smooth ρ hh.2]; exact hh.1
  exact measure_eq_zero_iff_ae_notMem.2 h2

/-- **An almost sure property of the field holds for almost every shift.** -/
theorem ae_shift (hd : 2 ≤ d) {p : Dist (Space d) → Prop} (hp : Inv p) (H : AS ρ p) (g : I → Test d) : ∀ᵐ y ∂(volume : Measure (I → ℝ)).prod (law ρ), p (addF y.2 (comb g y.1)) :=
  ((qmp_shf hd ρ g).ae (H.law (by omega))).mono fun _ h => (hp.repin ρ _).1 h

/-- `(t,h) ↦ D̃(h + Σ t_i g_i)` is measurable up to a null set -/
theorem aemeasurable_nrm_comb (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (g : I → Test d) : AEMeasurable (fun p : (I → ℝ) × Dist (Space d) => nrm ξ ρ D (addF p.2 (comb g p.1))) ((volume : Measure (I → ℝ)).prod (law ρ)) := by
  have h1 := (aemeasurable_nrm_law (by omega) hD ρ).comp_quasiMeasurePreserving (qmp_shf hd ρ g)
  have hc : Measurable fun p : (I → ℝ) × Dist (Space d) => Real.exp (ξ * (addF p.2 (comb g p.1)) ρ.toFun) := (((HigherDimLQGMetric.measurable_distOn_apply ρ.toFun).comp (measurable_addF_comb g)).const_mul ξ).exp
  refine (aemeasurable_scaleR hc (fun _ => Real.exp_pos _) h1).congr (Eventually.of_forall fun p => lsc_ext fun x => ?_)
  have h2 := nrm_addC (ξ := ξ) (ρ := ρ) (D := D) (repin ρ (addF p.2 (comb g p.1))) ((addF p.2 (comb g p.1)) ρ.toFun) x
  have e : (addF (repin ρ (addF p.2 (comb g p.1))) fun _ => (addF p.2 (comb g p.1)) ρ.toFun) = addF p.2 (comb g p.1) := by
    rw [repin, Lfp.addF_add_const, neg_add_cancel, Lfp.addF_zero]
  rw [e] at h2; exact h2.symm

/-! ### The rule for almost every pair -/

/-- **The Weyl rule for almost every pair `(t,h)`.** -/
theorem ae_weylAt_comb (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (g : I → Test d) : ∀ᵐ p ∂(volume : Measure (I → ℝ)).prod (law ρ), WeylAt ξ ρ D (comb g p.1) p.2 := by
  classical
  have := isProb_law (by omega) ρ
  obtain ⟨G, hG, hb⟩ := exists_bound g
  let v : (I → ℚ) → I → ℝ := fun b i => b i
  let c : (I → ℝ) → (I → ℚ) → ℝ := fun t b => Real.exp (|ξ| * (G * ‖t - v b‖))
  have hc0 : ∀ t b, 0 < c t b := fun _ _ => Real.exp_pos _
  -- weights of near coefficients
  have hw : ∀ (s t : I → ℝ) (x : Space d), Real.exp (ξ * comb g s x) ≤ Real.exp (|ξ| * (G * ‖s - t‖)) * Real.exp (ξ * comb g t x) := fun s t x => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : comb g s x - comb g t x = comb g (s - t) x := by rw [comb_sub]; rfl
    have h2 : ξ * (comb g s x - comb g t x) ≤ |ξ| * (G * ‖s - t‖) := by
      rw [h1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ x) (abs_nonneg ξ)
    linarith
  let N := fun (p : (I → ℝ) × Dist (Space d)) => nrm ξ ρ D (addF p.2 (comb g p.1))
  let N' := fun (b : I → ℚ) (p : (I → ℝ) × Dist (Space d)) => nrm ξ ρ D (addF p.2 (comb g (v b)))
  let E : Set ((I → ℝ) × Dist (Space d)) := ⋂ b : I → ℚ, {p | ∀ x, N p x ≤ (N' b p).scaleR (hc0 p.1 b) x} ∩ {p | ∀ x, N' b p x ≤ (N p).scaleR (hc0 p.1 b) x}
  have hN : AEMeasurable N ((volume : Measure (I → ℝ)).prod (law ρ)) := aemeasurable_nrm_comb hd hD g
  have hN' : ∀ b, AEMeasurable (N' b) ((volume : Measure (I → ℝ)).prod (law ρ)) := fun b => by
    obtain hh := pinned_law (by omega) ρ
    exact (aemeasurable_nrm_shift hd hD (law ρ) id hh (comb g (v b))).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hcm : ∀ b, Measurable fun p : (I → ℝ) × Dist (Space d) => c p.1 b := fun b => by
    have : Continuous fun t : I → ℝ => c t b := by simp only [c]; fun_prop
    exact this.measurable.comp measurable_fst
  have hE : NullMeasurableSet E ((volume : Measure (I → ℝ)).prod (law ρ)) := NullMeasurableSet.iInter fun b =>
    (nullMeasurableSet_le hN (aemeasurable_scaleR (hcm b) (fun p => hc0 p.1 b) (hN' b))).inter (nullMeasurableSet_le (hN' b) (aemeasurable_scaleR (hcm b) (fun p => hc0 p.1 b) hN))
  have hrat : ∀ᵐ h ∂law ρ, ∀ b, WeylAt ξ ρ D (comb g (v b)) h := ae_all_iff.2 fun b => (as_weylAt hd hD (comb g (v b))).law (by omega)
  have h1 : ∀ᵐ p ∂(volume : Measure (I → ℝ)).prod (law ρ), p ∈ E := by
    refine ae_prod_of_forall hE (Eventually.of_forall fun t => ?_)
    filter_upwards [hrat, (as_weylAt hd hD (comb g t)).law (by omega)] with h h2 h3
    refine mem_iInter.2 fun b => ⟨fun x => ?_, fun x => ?_⟩
    · change nrm ξ ρ D (addF h (comb g t)) x ≤ ENNReal.ofReal (c t b) * nrm ξ ρ D (addF h (comb g (v b))) x
      rw [h3 x, h2 b x]; exact weyl_le_mul _ (hc0 t b) (hw t (v b)) x
    · change nrm ξ ρ D (addF h (comb g (v b))) x ≤ ENNReal.ofReal (c t b) * nrm ξ ρ D (addF h (comb g t)) x
      rw [h3 x, h2 b x]
      refine weyl_le_mul _ (hc0 t b) (fun y => ?_) x
      have := hw (v b) t y
      rwa [norm_sub_rev] at this
  have h4 : ∀ᵐ p ∂(volume : Measure (I → ℝ)).prod (law ρ), ∀ b, WeylAt ξ ρ D (comb g (v b)) p.2 := Measure.quasiMeasurePreserving_snd.ae hrat
  filter_upwards [h1, h4] with p hp hq x
  obtain ⟨t, h⟩ := p
  set W := NonposCharge.weyl (nrm ξ ρ D h).toExtMetric (fun y => Real.exp (ξ * comb g t y)) x with hW
  -- rational points near `t`
  have hdense : DenseRange v := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hnear : ∀ δ : ℝ, 0 < δ → ∃ b, c t b * c t b ≤ Real.exp δ := fun δ hδ => by
    have hcont : Continuous fun s : I → ℝ => |ξ| * (G * ‖t - s‖) := by fun_prop
    have h5 : ∀ᶠ s in 𝓝 t, |ξ| * (G * ‖t - s‖) < δ / 2 := hcont.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hδ)
    obtain ⟨b, hb⟩ := hdense.exists_mem_open isOpen_interior (h5.exists_mem.elim fun s hs => ⟨t, mem_interior_iff_mem_nhds.2 h5⟩)
    refine ⟨b, ?_⟩
    have h7 : v b ∈ {s : I → ℝ | |ξ| * (G * ‖t - s‖) < δ / 2} := interior_subset hb
    have h6 : |ξ| * (G * ‖t - v b‖) < δ / 2 := h7
    simp only [c]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hlim : ∀ a a' : ℝ≥0∞, (∀ δ : ℝ, 0 < δ → a ≤ ENNReal.ofReal (Real.exp δ) * a') → a ≤ a' := fun a a' h5 => by
    have h6 : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp δ) * a') (𝓝[>] 0) (𝓝 (1 * a')) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
      have : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp δ)) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp 0))) := (ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto 0
      rw [Real.exp_zero, ENNReal.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [one_mul] at h6
    exact ge_of_tendsto h6 (eventually_mem_nhdsWithin.mono fun δ hδ => h5 δ hδ)
  have key : ∀ b, nrm ξ ρ D (addF h (comb g t)) x ≤ ENNReal.ofReal (c t b * c t b) * W ∧ W ≤ ENNReal.ofReal (c t b * c t b) * nrm ξ ρ D (addF h (comb g t)) x := fun b => by
    have h5 : nrm ξ ρ D (addF h (comb g t)) x ≤ ENNReal.ofReal (c t b) * nrm ξ ρ D (addF h (comb g (v b))) x := (mem_iInter.1 hp b).1 x
    have h6 : nrm ξ ρ D (addF h (comb g (v b))) x ≤ ENNReal.ofReal (c t b) * nrm ξ ρ D (addF h (comb g t)) x := (mem_iInter.1 hp b).2 x
    have h7 := hq b x
    rw [ENNReal.ofReal_mul (hc0 t b).le, mul_assoc, mul_assoc]
    refine ⟨h5.trans (mul_le_mul_right ?_ _), ?_⟩
    · rw [h7]
      refine weyl_le_mul _ (hc0 t b) (fun y => ?_) x
      have := hw (v b) t y
      rwa [norm_sub_rev] at this
    · refine (weyl_le_mul _ (hc0 t b) (hw t (v b)) x).trans (mul_le_mul_right ?_ _)
      rw [← h7]; exact h6
  refine le_antisymm (hlim _ _ fun δ hδ => ?_) (hlim _ _ fun δ hδ => ?_)
  · obtain ⟨b, hb⟩ := hnear δ hδ
    exact (key b).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)
  · obtain ⟨b, hb⟩ := hnear δ hδ
    exact (key b).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)

end StrongConfluence.Res
