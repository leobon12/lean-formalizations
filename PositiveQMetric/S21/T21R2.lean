import PositiveQMetric.S21.LscCode
import PositiveQMetric.Prelim.E24CappedMeasurable

/-!
# T21-R2: SV-21.3's sublevel locality `S21LocalSublevelInput` (I15 input R2)

`S21LocalSublevelInput p E` asks: for open `U`, compact `A ⊆ U`, a sphere `∂B(z,r) ⊆ U` and a code
index `i = (q, n)`, the event

  `{g | B_n ⊆ {(x,y) | q < e^{-ξ h_r(z)} ρ_A(x,y)}}`,   `ρ_A = S15.localRho (E g) A`,

is a.s. equal to an event measurable for the field modulo constants on `U`
(`restrictionSigma id U`). It is proved here for **every** `PreStrong` rule, in particular for every
canonical strong rule (`t21r2_localSublevel`, the form `hsub` of `s21_theorem12_actual_sublevel(_d3)`
and the conjunct of IF-15's `I15S21SublevelInputs`/`I15S21SublevelD3Inputs`).

Proof.
* **Borel measurability** (`t21r2_measurableSet_sublevel`). For compact `A`, `ρ_A` is A.2's
  constrained speed infimum of the distance function (`t21r2_localRho_eq_csi`), which is jointly
  lower semicontinuous in (A.4 epigraph code, endpoints) (`Appendix.lowerSemicontinuous_constrainedSpeedInf`).
  The event is the preimage, under the Borel map `g ↦ (epi (E g), h_r(z))`, of
  `{w | ∀ x ∈ B_n, (w, x) ∈ O}` with `O` open; writing the open `B_n` as a countable union of
  compact sets, this is a countable intersection of open sets (tube lemma), hence Borel.
  No analytic-set argument is needed.
* **Fibre constancy.** By the constant-shift Weyl identity (`s18b2_addConst_eq_scale`) and the
  scaling of internal metrics (`t21r2_localRho_scale`), `e^{-ξh_r(z)} ρ_A(E g) = ρ_A(E (g - h_r(z)))`.
  `PreStrong.locality` on `U` applied to the recentred field makes the internal metric of
  `E (g - h_r(z))` on `U` a function of the recentred restriction `e24Recentered U z r g`, and
  E-24's `e24_internal_eq_of_sameInternal` transfers equality of internal metrics on `U` to `A ⊆ U`.
* **Local version.** E-24's `e24_localVersion_of_fiber` (Lemma A.8 selection) turns a
  null-measurable, fibre-constant event into one measurable for `restrictionSigma id U`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

attribute [local instance] epigraphBorel

/-! ## Deterministic part -/

/-- The internal metric of a set, for **all** endpoints, is A.2's constrained speed infimum of the
distance function. -/
theorem t21r2_localRho_eq_csi {d : ℕ} (D : ExtMetric (Space d)) (K : Set (Space d))
    (x y : Space d) :
    S15.localRho D K x y = Appendix.constrainedSpeedInf (fun u v => D (u, v)) K x y := by
  unfold S15.localRho
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist]
  have hK : D.pt '' K = K := Set.image_id K
  rw [hK]
  rfl

/-- Scaling the metric scales its internal metric on any set, for all endpoints. -/
theorem t21r2_localRho_scale {d : ℕ} (D : ExtMetric (Space d)) (c : ℝ) (hc : 0 < c)
    (K : Set (Space d)) (x y : Space d) :
    S15.localRho (D.scale c hc) K x y = ENNReal.ofReal c * S15.localRho D K x y := by
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq (D.scaleEquiv c hc)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top (fun _ _ => rfl)
    (D.pt '' K) (D.pt x) (D.pt y)
  have himage : D.scaleEquiv c hc '' (D.pt '' K) = (D.scale c hc).pt '' K := by
    rw [← image_comp]
    rfl
  rw [himage] at h
  exact h

/-- Dividing out the positive unit. -/
theorem t21r2_lt_exp_mul_iff (ξ t u : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal t < ENNReal.ofReal (Real.exp (-ξ * u)) * a ↔
      ENNReal.ofReal (t * Real.exp (ξ * u)) < a := by
  have hc : 0 < Real.exp (-ξ * u) := Real.exp_pos _
  rw [mul_comm (ENNReal.ofReal _) a,
    ← ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hc]
  have he : t / Real.exp (-ξ * u) = t * Real.exp (ξ * u) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
  rw [he]

/-- An open subset of `ℝ^d × ℝ^d` is a countable union of compact sets. -/
theorem t21r2_open_eq_iUnion_compact {d : ℕ} {B : Set (Space d × Space d)} (hB : IsOpen B) :
    ∃ K : ℕ × ℕ → Set (Space d × Space d), (∀ k, IsCompact (K k)) ∧ B = ⋃ k, K k := by
  obtain ⟨F, hFc, hFB, hFU, -⟩ := hB.exists_iUnion_isClosed
  refine ⟨fun k => F k.1 ∩ Metric.closedBall 0 k.2, fun k =>
    (isCompact_closedBall _ _).inter_left (hFc k.1), ?_⟩
  ext q
  constructor
  · intro hq
    rw [← hFU] at hq
    obtain ⟨n, hn⟩ := mem_iUnion.1 hq
    obtain ⟨m, hm⟩ := exists_nat_ge (dist q 0)
    exact mem_iUnion.2 ⟨(n, m), hn, Metric.mem_closedBall.2 hm⟩
  · intro hq
    obtain ⟨k, hk, -⟩ := mem_iUnion.1 hq
    exact hFB k.1 hk

/-- Tube lemma: `{w | {w} × K ⊆ O}` is open for open `O` and compact `K`. -/
theorem t21r2_isOpen_forall_mem {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    {O : Set (W × X)} (hO : IsOpen O) {K : Set X} (hK : IsCompact K) :
    IsOpen {w : W | ∀ x ∈ K, (w, x) ∈ O} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  exact hK.eventually_forall_of_forall_eventually (P := fun w x => (w, x) ∈ O)
    fun x hx => hO.mem_nhds (hw x hx)

/-! ## Measurability -/

/-- **The sublevel-containment event is Borel**, for every Borel rule, compact `A` and open `B`. -/
theorem t21r2_measurableSet_sublevel (p : Parameters) (E : Rule p) (hE : BorelRule E)
    {A : Set (Space p.d)} (hA : IsCompact A) (z : Space p.d) (r t : ℝ)
    {B : Set (Space p.d × Space p.d)} (hB : IsOpen B) :
    MeasurableSet {g : Distribution p.d | B ⊆ {q | ENNReal.ofReal t <
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
        S15.localRho (E g).toExtMetric A q.1 q.2}} := by
  let σ : Distribution p.d → Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ := fun g =>
    (epi (E g), sphereAvg g r z)
  have hσ : Measurable σ := hE.prodMk (measurable_sphereAvg_left r z)
  let Ψ : (Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) × (Space p.d × Space p.d) → ℝ≥0∞ :=
    fun w => Appendix.constrainedSpeedInf (fun u v => w.1.1 (u, v)) A w.2.1 w.2.2
  have hev : LowerSemicontinuous (fun w :
      (Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) × (Space p.d × Space p.d) =>
        w.1.1 (w.2.1, w.2.2)) := by
    have hc : Continuous (fun w :
        (Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) × (Space p.d × Space p.d) =>
          (w.1.1, (w.2.1, w.2.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  have hΨ : LowerSemicontinuous Ψ :=
    Appendix.lowerSemicontinuous_constrainedSpeedInf
      (fun (s : Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) u v => s.1 (u, v)) hev hA
  let gc : (Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) × (Space p.d × Space p.d) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (t * Real.exp (p.ξ.1 * w.1.2))
  have hgc : Continuous gc :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.comp continuous_fst))))
  let O := {w : (Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ) × (Space p.d × Space p.d) |
    gc w < Ψ w}
  have hO : IsOpen O := by
    have h := (e24_isClosed_lsc_le hΨ hgc).isOpen_compl
    convert h using 1
    ext w
    simp only [O, mem_ofPred_eq, mem_compl_iff, not_le]
  obtain ⟨K, hKc, hBK⟩ := t21r2_open_eq_iUnion_compact hB
  let W := {s : Appendix.EpigraphFun (Space p.d × Space p.d) × ℝ | ∀ q ∈ B, (s, q) ∈ O}
  have hWeq : W = ⋂ k, {s | ∀ q ∈ K k, (s, q) ∈ O} := by
    ext s
    simp only [W, mem_ofPred_eq, mem_iInter, hBK, mem_iUnion]
    constructor
    · intro h k q hq
      exact h q ⟨k, hq⟩
    · rintro h q ⟨k, hq⟩
      exact h k q hq
  have hW : MeasurableSet W := by
    rw [hWeq]
    exact MeasurableSet.iInter fun k => (t21r2_isOpen_forall_mem hO (hKc k)).measurableSet
  have hpre : {g : Distribution p.d | B ⊆ {q | ENNReal.ofReal t <
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
        S15.localRho (E g).toExtMetric A q.1 q.2}} = σ ⁻¹' W := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, W, O, gc, Ψ, σ]
    refine forall₂_congr fun q _ => ?_
    change ENNReal.ofReal t < ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
      S15.localRho (E g).toExtMetric A q.1 q.2 ↔ _
    rw [t21r2_lt_exp_mul_iff, t21r2_localRho_eq_csi]
    rfl
  rw [hpre]
  exact hσ hW

/-! ## Locality -/

/-- **`S21LocalSublevelInput` for every `PreStrong` rule.** -/
theorem t21r2_localSublevel_of_preStrong (p : Parameters) (E : Rule p) (hE : PreStrong p E) :
    S21LocalSublevelInput p E := by
  intro U hU A hAc hAU z r hr hS i
  set J : TopologicalSpace.Opens (Space p.d) := ⟨U, hU⟩ with hJ
  set B := s21BasisEnum (Space p.d × Space p.d) i.2 with hBdef
  set Ev : Set (Distribution p.d) := {g | B ⊆ {q | ENNReal.ofReal (i.1 : ℝ) <
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg g r z)) *
        S15.localRho (E g).toExtMetric A q.1 q.2}} with hEv
  have hmeas : NullMeasurableSet Ev (i11Law p) :=
    (t21r2_measurableSet_sublevel p E hE.borel hAc z r (i.1 : ℝ)
      (s21BasisEnum_isOpen (Space p.d × Space p.d) i.2)).nullMeasurableSet
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    addConst ω (-sphereAvg ω r z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (measurable_sphereAvg_left r z).neg
  obtain ⟨FE, -, hFE⟩ := hE.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ,
      (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hE.weyl (i11Law p) id hid.isLGFPlusCont,
      hE.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (E (gf h)) J q.1 q.2 = FE (restrictTo J (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFE] with h h1 h2
    exact ⟨h1, h2⟩
  -- the normalized internal metric is the internal metric of the recentred field
  have hnorm : ∀ h, Good h → ∀ x y : Space p.d,
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg h r z)) *
        S15.localRho (E h).toExtMetric A x y = S15.localRho (E (gf h)).toExtMetric A x y := by
    intro h hg x y
    have h1 := hg.1 (-sphereAvg h r z)
    have h2 : (E (gf h)).toExtMetric = (E h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := h1
    rw [h2, t21r2_localRho_scale]
    congr 3
    ring
  refine (fun hloc => ?_) (e24_localVersion_of_fiber p (J := J) (V := J) le_rfl z hr hS Ev hmeas
    Good hGood ?_)
  · obtain ⟨F, hFm, hFeq⟩ := hloc
    exact ⟨F, hFm, hFeq.symm⟩
  intro h h' hg hg' hrec
  have hrec' : restrictTo J (gf h) = restrictTo J (gf h') := hrec
  have hsame : E24SameInternal (E (gf h)).toExtMetric (E (gf h')).toExtMetric (J : Set (Space p.d)) := by
    intro x hx y hy
    have e1 := hg.2 (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := hg'.2 (⟨x, hx⟩, ⟨y, hy⟩)
    rw [hrec'] at e1
    exact e1.trans e2.symm
  have hval : ∀ x y : Space p.d,
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg h r z)) *
        S15.localRho (E h).toExtMetric A x y =
      ENNReal.ofReal (Real.exp (-p.ξ.1 * sphereAvg h' r z)) *
        S15.localRho (E h').toExtMetric A x y := by
    intro x y
    rw [hnorm h hg, hnorm h' hg']
    exact (e24_internal_eq_of_sameInternal (K := A) hAU hsame x y).symm
  simp only [hEv, mem_ofPred_eq, hval]

/-- **T21-R2: `S21LocalSublevelInput` for every canonical strong rule**, exactly the hypothesis
`hsub` of `s21_theorem12_actual_sublevel_d3` / `s21_theorem12_actual_sublevel` and the
`S21LocalSublevelInput p Ecan` conjunct of IF-15's `I15S21SublevelInputs` /
`I15S21SublevelD3Inputs`. Only `PreStrong` (Borel, length, locality, Weyl) is used. -/
theorem t21r2_localSublevel (p : Parameters) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → S21LocalSublevelInput p Ecan :=
  fun Ecan _ hS => t21r2_localSublevel_of_preStrong p Ecan hS.2.1

end PositiveQMetric

#print axioms PositiveQMetric.t21r2_localRho_eq_csi
#print axioms PositiveQMetric.t21r2_localRho_scale
#print axioms PositiveQMetric.t21r2_measurableSet_sublevel
#print axioms PositiveQMetric.t21r2_localSublevel_of_preStrong
#print axioms PositiveQMetric.t21r2_localSublevel
