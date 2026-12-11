import PositiveQMetric.S11.E24SourceCoarse

/-!
# Lemma 2.9's coarse and transfer clauses on the source model (S11 form)

On F-0's source model (`srcP`, `srcW`, `srcH`, `srcY`) the actual field is, for **every** sample
and every split scale `c`, the fine field below `c` plus S13's smooth correction above `c`
(`srcField_eq_addFun`). With E24SourceCoarse's identification of the mollified correction as
Lemma 2.9's coarse object (`srcE24Coarse_isCoarseIncrement`), S11's events move between the fine and
the actual field at the cost `e^{2ξM}` (`M` the coarse oscillation, E-24's transfer hypothesis):

* `src_events_transfer`: fine events with `C₀` and E-24's oscillation bound `≤ M` on the footprint
  box give the actual events with `e^{2ξM} C₀` — Lemma 2.9's `transfer` clause, for every sample;
* `src_events_fine_of_actual`: the converse direction (the actual field minus the correction);
* `src_fine_small_of_actual`: Lemma 2.9's `fine_small` clause for the fine events from a uniform
  small-failure bound for the actual events (Proposition 11.2 uniformly over the allowed
  radius/cutoff/centre triples) and E-24's uniform coarse mean (Markov), with the coarse level `M`
  added to the label.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

/-- The fine field below an arbitrary split scale `c` (S13's `srcFine`). -/
def srcFineAt (d : ℕ) [NeZero d] (c : Scale) : SrcΩ → Distribution d :=
  S13.srcFine (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) c

/-- S13's whole smooth correction above an arbitrary split scale `c`, pinning included. -/
def srcCorrAt (d : ℕ) [NeZero d] (c : Scale) : SrcΩ → C(Space d, ℝ) :=
  S13.srcCorr (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) c

/-- Lemma 2.9's coarse object on the source model: the correction above `c`, mollified at `ε`,
re-centred at `z`. -/
def srcE24Coarse (d : ℕ) [NeZero d] (c : Scale) (ρ : Mollifier d) (ε : Scale) (z : Space d)
    (x : Space d) (ω : SrcΩ) : ℝ :=
  perturbationMollified ρ ε (srcCorrAt d c ω) x - perturbationMollified ρ ε (srcCorrAt d c ω) z

theorem srcE24Coarse_isCoarseIncrement (d : ℕ) [NeZero d] (c : Scale) (ρ : Mollifier d)
    (ε : Scale) (z : Space d) :
    E24IsCoarseIncrement srcP (srcW d) (srcKernel d) c (mollLaw ρ ε) z
      (srcE24Coarse d c ρ ε z) :=
  src_e24IsCoarseIncrement d c ρ ε z

/-- The source decomposition holds for every sample, at every split scale. -/
theorem srcField_eq_addFun (d : ℕ) [NeZero d] (c : Scale) (ω : SrcΩ) :
    srcField d ω = addFun (srcFineAt d c ω) (srcCorrAt d c ω) := by
  have hn : ContinuousMap.const (Space d) (-S13.srcPin (srcH d) ω) =
      -(ContinuousMap.const (Space d) (S13.srcPin (srcH d) ω)) := rfl
  simp only [srcField, srcFineAt, srcCorrAt, S13.srcField, S13.srcFine, S13.srcCorr,
    HigherDimLQGMetric.addFun_def, HigherDimLQGMetric.addConst_def, hn, sub_eq_add_neg,
    HigherDimLQGMetric.ofCont_add, HigherDimLQGMetric.ofCont_neg]
  abel

theorem srcFineAt_eq_addFun (d : ℕ) [NeZero d] (c : Scale) (ω : SrcΩ) :
    srcFineAt d c ω = addFun (srcField d ω) (-srcCorrAt d c ω) := by
  rw [srcField_eq_addFun d c ω, HigherDimLQGMetric.addFun_def, HigherDimLQGMetric.addFun_def,
    HigherDimLQGMetric.ofCont_neg, add_neg_cancel_right]

theorem perturbationMollified_neg {d : ℕ} (ρ : Mollifier d) (ε : Scale) (f : C(Space d, ℝ))
    (x : Space d) : perturbationMollified ρ ε (-f) x = -perturbationMollified ρ ε f x := by
  rw [perturbationMollified_apply_integral, perturbationMollified_apply_integral, ← integral_neg]
  congr 1
  funext y
  simp only [ContinuousMap.neg_apply, mul_neg]

open Assembly in
/-- S11's two events (attachment and connector) for the normalized prelimit metric of `h`. -/
def S11EventsAt (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (inner outer : RationalCube p.d) (K : Set (Space p.d)) (F : Finset (Fin p.d → ℚ))
    (C0 : ℝ≥0) : Prop :=
  S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p ε h)) inner outer K F C0 ∧
    S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p ε h)) inner outer K C0

theorem zero_mem_oscBox {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Rd d) ∈ HigherDimLFPP.Osc.box (0 : Rd d) R := by
  show ∀ i, |(0 : Rd d) i - (0 : Rd d) i| ≤ R
  intro i
  simp [hR]

open Assembly in
/-- **Lemma 2.9's transfer clause on the source model (every sample).** Fine events with `C₀`,
and E-24's oscillation bound `≤ M` for the coarse object on the box `z + r·[-R,R]^d` covering the
band and the working set, give the actual events with `e^{2ξM} C₀`. -/
theorem src_events_transfer (p : Parameters) (c ε r : Scale) {R : ℝ} (hR : 0 ≤ R)
    (z : Space p.d) (ω : SrcΩ) {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} {M : ℝ}
    (hsub : B_band inner outer ∪ K ⊆
      (fun u => z + r.1 • u) '' HigherDimLFPP.Osc.box (0 : Rd p.d) R)
    (hosc : ∀ u v : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
      |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω -
        srcE24Coarse p.d c p.ρ ε z (z + r.1 • (v : Rd p.d)) ω| ≤ M)
    (hfine : S11EventsAt p ε (srcFineAt p.d c ω) inner outer K F C0) :
    S11EventsAt p ε (srcField p.d ω) inner outer K F
      (Real.toNNReal (Real.exp (p.ξ.1 * (2 * M))) * C0) := by
  rw [srcField_eq_addFun p.d c ω]
  refine s11_events_addFun_osc p ε _ _ z (fun x hx => ?_) hfine.1 hfine.2
  obtain ⟨u, hu, rfl⟩ := hsub hx
  have h := hosc ⟨u, hu⟩ ⟨0, zero_mem_oscBox hR⟩
  simpa [srcE24Coarse] using h

open Assembly in
/-- The converse transfer: actual events with `C₀` and the coarse object bounded by `M` on the box
give the fine events with `e^{2ξM} C₀`. -/
theorem src_events_fine_of_actual (p : Parameters) (c ε r : Scale) {R : ℝ}
    (z : Space p.d) (ω : SrcΩ) {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} {M : ℝ}
    (hsub : B_band inner outer ∪ K ⊆
      (fun u => z + r.1 • u) '' HigherDimLFPP.Osc.box (0 : Rd p.d) R)
    (hsup : ∀ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
      |srcE24Coarse p.d c p.ρ ε z (z + r.1 • (u : Rd p.d)) ω| ≤ M)
    (hact : S11EventsAt p ε (srcField p.d ω) inner outer K F C0) :
    S11EventsAt p ε (srcFineAt p.d c ω) inner outer K F
      (Real.toNNReal (Real.exp (p.ξ.1 * (2 * M))) * C0) := by
  rw [srcFineAt_eq_addFun p.d c ω]
  refine s11_events_addFun_osc p ε _ _ z (fun x hx => ?_) hact.1 hact.2
  obtain ⟨u, hu, rfl⟩ := hsub hx
  have h := hsup ⟨u, hu⟩
  rw [perturbationMollified_neg, perturbationMollified_neg, neg_sub_neg, abs_sub_comm]
  simpa [srcE24Coarse] using h

open Assembly in
/-- **Lemma 2.9's `fine_small` clause on the source model.** A small-failure bound for the actual
events, uniform over a family `i` of (radius, cutoff, centre, annulus) data, gives one for the fine
events below the split scale `γ r_i`, with the label `θ` enlarged by a coarse level `M ∈ ℕ`: the
fine events fail only where the actual events fail or the coarse object exceeds `M` on the box
(E-24's uniform coarse mean and Markov). -/
theorem src_fine_small_of_actual (p : Parameters) (γ : Scale) {R : ℝ} (hR : 0 ≤ R)
    {ι : Type*} (r εc : ι → Scale) (z : ι → Space p.d)
    (inner outer : ι → RationalCube p.d) (K : ι → Set (Space p.d))
    (F : ι → Finset (Fin p.d → ℚ))
    (hsub : ∀ i, B_band (inner i) (outer i) ∪ K i ⊆
      (fun u => z i + (r i).1 • u) '' HigherDimLFPP.Osc.box (0 : Rd p.d) R)
    {Θ : Type*} (C0 : Θ → ℝ≥0)
    (hact : ∀ q : ℝ, 0 < q → ∃ θ, ∀ i, srcP.real {ω |
      ¬ S11EventsAt p (εc i) (srcField p.d ω) (inner i) (outer i) (K i) (F i) (C0 θ)} ≤ q) :
    ∀ q : ℝ, 0 < q → ∃ θ, ∃ M : ℕ, ∀ i, srcP.real {ω |
      ¬ S11EventsAt p (εc i) (srcFineAt p.d (e24SplitScale γ (r i)) ω) (inner i) (outer i) (K i)
        (F i) (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (M : ℝ)))) * C0 θ)} ≤ q := by
  obtain ⟨C, hC, hmean⟩ := e24_coarse_uniform_mean (srcKernel p.d) γ hR
  intro q hq
  obtain ⟨θ, hθ⟩ := hact (q / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / q)
  refine ⟨θ, M, fun i => ?_⟩
  have hG := srcE24Coarse_isCoarseIncrement p.d (e24SplitScale γ (r i)) p.ρ (εc i) (z i)
  obtain ⟨hint, hle⟩ := hmean srcP (srcW p.d) (srcW_spec p.d) (r i) (mollLaw p.ρ (εc i)) (z i)
    _ hG
  set G := srcE24Coarse p.d (e24SplitScale γ (r i)) p.ρ (εc i) (z i) with hGdef
  set S : SrcΩ → ℝ := fun ω => ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) R,
    |G (z i + (r i).1 • (u : Rd p.d)) ω| with hSdef
  have hbdd : ∀ ω, BddAbove (range fun u : HigherDimLFPP.Osc.box (0 : Rd p.d) R =>
      |G (z i + (r i).1 • (u : Rd p.d)) ω|) := by
    intro ω
    have : CompactSpace (HigherDimLFPP.Osc.box (0 : Rd p.d) R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 R)
    have hc : Continuous fun u : HigherDimLFPP.Osc.box (0 : Rd p.d) R =>
        |G (z i + (r i).1 • (u : Rd p.d)) ω| :=
      ((hG.1 ω).comp ((continuous_const (y := z i)).add
        ((continuous_const (y := (r i).1)).smul continuous_subtype_val))).abs
    exact (isCompact_range hc).bddAbove
  have hsubset : {ω | ¬ S11EventsAt p (εc i) (srcFineAt p.d (e24SplitScale γ (r i)) ω)
      (inner i) (outer i) (K i) (F i) (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (M : ℝ)))) * C0 θ)} ⊆
      {ω | ¬ S11EventsAt p (εc i) (srcField p.d ω) (inner i) (outer i) (K i) (F i) (C0 θ)} ∪
        {ω | (M : ℝ) ≤ S ω} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hcon
    exact hω (src_events_fine_of_actual p _ (εc i) (r i) (z i) ω (hsub i)
      (fun u => (le_ciSup (hbdd ω) u).trans hcon.2.le) hcon.1)
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun u => abs_nonneg _
  have hmarkov : (M : ℝ) * srcP.real {ω | (M : ℝ) ≤ S ω} ≤ C :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS0) hint (M : ℝ)).trans hle
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM' : 2 * C < (M : ℝ) * q := by rwa [div_lt_iff₀ hq] at hM
  have hsmall : srcP.real {ω | (M : ℝ) ≤ S ω} ≤ q / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hMpos]
  calc _ ≤ srcP.real ({ω | ¬ S11EventsAt p (εc i) (srcField p.d ω) (inner i) (outer i) (K i)
          (F i) (C0 θ)} ∪ {ω | (M : ℝ) ≤ S ω}) := measureReal_mono hsubset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ q / 2 + q / 2 := add_le_add (hθ i) hsmall
    _ = q := by ring

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.srcField_eq_addFun
#print axioms PositiveQMetric.S11.src_events_transfer
#print axioms PositiveQMetric.S11.src_events_fine_of_actual
#print axioms PositiveQMetric.S11.src_fine_small_of_actual
