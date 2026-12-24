import ChargeContinuity.C6Code

/-!
# `C6`, part 4: the objective and the normalized mass are Borel in the state and the code

* `Lb Q h (x,c)`: `∫ h d 𝓜` of the graph of `c`, as a sum of weighted lengths of codes; Borel (`measurable_Lb`), and correct on `VB` (`lintegral_eq_Lb`);
* `objB`: the objective, Borel, correct on `VB`;
* `nub`: the measure `ν_G` for `(x,c) ∈ VB`, `0` elsewhere; its integrals are Borel (`measurable_nub`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs.Mean (Fld kf)
open HigherDimLFPP.DGZ (cbox)
open ChargeContinuity.A5
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal unitInterval

namespace ChargeContinuity.C6
variable {d : ℕ} {Q : Par d} {R : Set (St d)}

theorem measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → β} (h : Measurable f) (e : ∀ x, f x = g x) : Measurable g := (funext e : f = g) ▸ h

/-! ### The mass -/

open Classical in
/-- the integral of `h⁺` against the mass of the graph of a code -/
def Lb (Q : Par d) (h : Space d → ℝ) (q : St d × Code d) : ℝ≥0∞ :=
  ∑ i : Fin q.2.1, if ∀ t, (q.2.2 i).1 t ∈ V3 d then cWLen (fun p => Q.D q.1.1 p) (fun z => h z * Q.w z) (q.2.2 i).1 0 1 else ∞

theorem measurable_Lb (hQ : Measurable Q.D) (hw : ContinuousOn Q.w (V3 d)) {h : Space d → ℝ} (hh : Continuous h) : Measurable (Lb Q h) := by
  refine measurable_code fun n => ?_
  change Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => ∑ i : Fin n, _
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hM : Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => Q.D q.1.1 := hQ.comp (by fun_prop)
  exact measurable_cWLen_on (rdist_metric hM) Metric.isOpen_ball (hh.continuousOn.mul hw) (by fun_prop : Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => (q.2 i).1) measurable_const measurable_const

/-- weighted length of a path as an integral against its measure -/
theorem lintegral_path_eq {D : ExtMetric (Space d)} {w : Space d → ℝ} {V : Set (Space d)} (hD : Reg D) (hw : ContinuousOn w V) (hw0 : ∀ z ∈ V, 0 ≤ w z) {P : ℝ → Space d} {u v : ℝ}
    (hP : IsPath D P u v) (hV : MapsTo P (Icc u v) V) {h : Space d → ℝ} (hh : Continuous h) : ∫⁻ z, ENNReal.ofReal (h z) ∂pathMeas D w P u v = wlen D (fun z => h z * w z) P u v := by
  rw [lintegral_pathMeas hD hP hw hV (by fun_prop), wlen, dite_eq_left hP]
  change _ = ∫⁻ s, ENNReal.ofReal (h (P s) * w (P s)) ∂C3.al hP
  rw [← C3.al_restrict]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact (ENNReal.ofReal_mul' (hw0 _ (hV (Ioc_subset_Icc_self hs)))).symm

theorem lintegral_eq_Lb (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {q : St d × Code d} (hD : Reg (Q.E q.1)) (hq : q ∈ VB Q R) {h : Space d → ℝ} (hh : Continuous h) :
    ∫⁻ z, ENNReal.ofReal (h z) ∂(gr q.2).mass (Q.E q.1) Q.w = Lb Q h q := by
  have hG := isGr_of_mem hq
  rw [lintegral_mass, Lb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_path_eq hD hw hw0 (hG.path i) (mapsTo_of_isGr hG i) hh]
  have h1 := hq.2.1 i
  change wlen (Q.E q.1) _ (ext (q.2.2 i).1) 0 1 = _
  exact (wlen_code (w := fun z => h z * Q.w z) (U := V3 d) hD (hh.continuousOn.mul hw) h1.1 h1.2).trans (ite_eq_left h1.2).symm

/-! ### The penalty -/

theorem lsc_lexc (α : ℝ) (m : ℕ) (c : Space d) : LowerSemicontinuous fun q : Fld d × Space d => lexc α m c q.1 q.2 := by
  refine lowerSemicontinuous_iSup fun l => Continuous.lowerSemicontinuous ?_
  have h1 : Continuous fun q : Fld d × Space d => q.1 (m + l) q.2 := ((continuous_apply (m + l)).comp continuous_fst).eval continuous_snd
  have h2 : Continuous fun q : Fld d × Space d => q.1 m c := ((continuous_apply m).comp continuous_fst).eval continuous_const
  exact ENNReal.continuous_ofReal.comp ((h1.sub h2).sub continuous_const)

theorem measurable_pen (α : ℝ) (m : ℕ) (T : Tgt d) (j : Fin 2) : Measurable fun q : St d × Code d => pen α m T j q.1.2 (gr q.2).im := by
  refine measurable_code fun n => ?_
  have h1 := measurable_penalty (κ := Fin n) (Z := St d × (ℕ → C(I, Space d) × ℝ)) ((Nrm.isCompact_cbox (T.z j) (2 * msh m)).isClosed : IsClosed (T.W m j)) (p := fun x : Space d => x (T.j j)) (by fun_prop)
    (lsc_lexc α m (T.z j)) (m : ℝ≥0∞) (T.J m j) (y := fun q => q.1.2) (by fun_prop) (g := fun q i => (q.2 i).1) (fun i => by fun_prop)
  refine measurable_of_eq (h1.div_const (volume (T.J m j))) fun q => ?_
  refine congrArg (· / _) (lintegral_congr fun s => congrArg (min _) ?_)
  rw [gr_im]
  refine le_antisymm (le_iInf₂ fun x hx => ?_) (le_iInf fun k => le_iInf₂ fun t ht => ?_)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx.1.1
    exact iInf_le_of_le i (iInf₂_le_of_le t ⟨hx.1.2, hx.2⟩ le_rfl)
  · exact iInf₂_le_of_le ((q.2 k).1 t) ⟨⟨mem_iUnion.2 ⟨k, mem_range_self t⟩, ht.1⟩, ht.2⟩ le_rfl

/-! ### The objective -/

/-- the objective of a code -/
def objB (Q : Par d) (q : St d × Code d) : ℝ≥0∞ := Lb Q (fun _ => 1) q + ∑ j : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T j q.1.2 (gr q.2).im).toReal))

theorem measurable_objB (hQ : Measurable Q.D) (hw : ContinuousOn Q.w (V3 d)) : Measurable (objB Q) := by
  refine (measurable_Lb hQ hw continuous_const).add (Finset.measurable_fun_sum _ fun j _ => ?_)
  exact (Real.measurable_exp.comp ((measurable_pen Q.al Q.m Q.T j).ennreal_toReal.const_mul Q.lam)).ennreal_ofReal

theorem objB_eq (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {q : St d × Code d} (hD : Reg (Q.E q.1)) (hq : q ∈ VB Q R) : objB Q q = Q.obj q.1 (gr q.2) := by
  rw [objB, ← lintegral_eq_Lb hw hw0 hD hq continuous_const, Par.obj]; simp

/-! ### The normalized mass -/

open Classical in
/-- `ν_G` for the codes of competitors, `0` elsewhere -/
def nub (Q : Par d) (R : Set (St d)) (q : St d × Code d) : Measure (Space d) := if q ∈ VB Q R then nu Q q.1 (gr q.2) else 0

theorem nub_of_mem {q : St d × Code d} (h : q ∈ VB Q R) : nub Q R q = nu Q q.1 (gr q.2) := ite_eq_left h

theorem nub_univ_le (q : St d × Code d) : nub Q R q univ ≤ 1 := by
  by_cases h : q ∈ VB Q R
  · rw [nub_of_mem h]; exact nu_univ_le _ _ _
  · rw [nub, ite_eq_right h]; simp

instance (q : St d × Code d) : IsFiniteMeasure (nub Q R q) := ⟨(nub_univ_le q).trans_lt ENNReal.one_lt_top⟩

theorem nub_compl (hR : ∀ x ∈ R, Reg (Q.E x)) (q : St d × Code d) : nub Q R q (V3 d)ᶜ = 0 := by
  by_cases h : q ∈ VB Q R
  · rw [nub_of_mem h]; exact nu_compl (hR _ h.1) (isGr_of_mem h)
  · rw [nub, ite_eq_right h]; simp

theorem measurable_nub (hQ : Measurable Q.D) (hRm : MeasurableSet R) (hR : ∀ x ∈ R, Reg (Q.E x)) (hw : ContinuousOn Q.w (V3 d)) (hw0 : ∀ z ∈ V3 d, 0 ≤ Q.w z) {h : Space d → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) : Measurable fun q => ∫ z, h z ∂nub Q R q := by
  have key : ∀ {h : Space d → ℝ}, Continuous h → Measurable fun q => ∫⁻ z, ENNReal.ofReal (h z) ∂nub Q R q := fun {h} hh => by
    have h1 : Measurable ((VB Q R).indicator fun q => (objB Q q)⁻¹ * Lb Q h q) := ((measurable_objB hQ hw).inv.mul (measurable_Lb hQ hw hh)).indicator (measurableSet_VB hQ hRm)
    refine measurable_of_eq h1 fun q => ?_
    by_cases hq : q ∈ VB Q R
    · rw [indicator_of_mem hq, nub_of_mem hq, nu, lintegral_smul_measure, smul_eq_mul, lintegral_eq_Lb hw hw0 (hR _ hq.1) hq hh, objB_eq hw hw0 (hR _ hq.1) hq]
    · rw [indicator_of_notMem hq, nub, ite_eq_right hq, lintegral_zero_measure]
  refine measurable_of_eq ((key hh).ennreal_toReal.sub (key hh.neg).ennreal_toReal) fun q => ?_
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hh.integrable_of_hasCompactSupport hc)).symm

end ChargeContinuity.C6
