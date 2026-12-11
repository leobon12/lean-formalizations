import PositiveQMetric.S18.O1Pers2B
import PositiveQMetric.S18.O1FrameScale

/-!
# O1-Pers, part 7: N4.5(a) on `o1n47DataCfgB` — the limit's regularity from the approximants (reverse Fatou)

`o1pers2B_limReg` reduced N4.5(a) to the same bound for the construction's set `o1pers2RegC` (`hC`). This file
proves that bound in the shape §N and AUD-N (F3) ask for — the constants come from the ORIGINAL pair, carried to the
limit:

* **a generic reduction** (`o1pers2_limReg_of`): if, at every capped level and centre, the approximant
  configuration lies in a set `S` on a measurable event of probability `≥ 1 − η'`, and `S`-membership infinitely
  often passes to the limit (given the approximants' a.s. regularity and an a.s. property `Lim0` of the limit), then
  the limit lies in `Reg` with probability `≥ 1 − η'` (reverse Fatou, `o1pers2_measure_frequently_ge`);
* **comparability is closed** under the convergence (`o1pers2_comparable_closed`, Lemma A.4's lower limit and
  recovery): the limit pair is comparable with the original pair's constants `(cs, Cs)`;
* **the limit's a.s. part** (`o1pers2_lim0_ae`): bounded balls, rational density and the frame inputs
  (`O1FrameReg`) of the limit pair, which is a canonical pair at a field of law `i11Law`;
* **on the B data** (`o1pers2B_limReg_of`, `o1pers2B_limitAt_of`): N4.5(a) from one approximant bound and one
  deterministic closedness statement for the remaining clauses of the construction's regularity — the global marks,
  the port data, the annular density and the connectors of the retained bits (`O1Pers2HardClosed`); comparability,
  continuity, the frame and the menu geometry are proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Comparability is closed under the convergence -/

/-- **Comparability passes to the limit** (Lemma A.4: lower limit along a recovery sequence of the other
coordinate). -/
theorem o1pers2_comparable_closed {d : ℕ} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {cs Cs : ℝ} (h : ∀ᶠ k in atTop, MetricComparable (y k).A.toExtMetric (y k).B.toExtMetric cs Cs) :
    MetricComparable yinf.A.toExtMetric yinf.B.toExtMetric cs Cs := by
  obtain ⟨k₀, hk₀⟩ := h.exists
  have hcs : 0 < cs := hk₀.lower_pos
  refine ⟨hcs, hk₀.constants_le, fun x z => ?_, fun x z => ?_⟩
  · -- lower: recovery for `B`, lower limit for `A`
    obtain ⟨pp, hpp, hB⟩ := Appendix.EpigraphFun.recovery_of_tendsto hconv.2.1 (x, z)
    have hA := Appendix.EpigraphFun.le_liminf_of_tendsto hconv.1 pp (x, z) hpp
    have hne : ENNReal.ofReal cs ≠ 0 := (ENNReal.ofReal_pos.mpr hcs).ne'
    have hdiv : Tendsto (fun k => o1cfgEpi (y k).B (pp k) / ENNReal.ofReal cs) atTop
        (𝓝 (o1cfgEpi yinf.B (x, z) / ENNReal.ofReal cs)) := ENNReal.Tendsto.div_const hB (Or.inr hne)
    have hle : ∀ᶠ k in atTop, o1cfgEpi (y k).A (pp k) ≤ o1cfgEpi (y k).B (pp k) / ENNReal.ofReal cs := by
      filter_upwards [h] with k hk
      rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hk.lower (pp k).1 (pp k).2
    have h1 : o1cfgEpi yinf.A (x, z) ≤ o1cfgEpi yinf.B (x, z) / ENNReal.ofReal cs :=
      hA.trans ((liminf_le_liminf hle).trans hdiv.liminf_eq.le)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at h1
    exact h1
  · -- upper: recovery for `A`, lower limit for `B`
    obtain ⟨pp, hpp, hA⟩ := Appendix.EpigraphFun.recovery_of_tendsto hconv.1 (x, z)
    have hB := Appendix.EpigraphFun.le_liminf_of_tendsto hconv.2.1 pp (x, z) hpp
    have hmul : Tendsto (fun k => ENNReal.ofReal Cs * o1cfgEpi (y k).A (pp k)) atTop
        (𝓝 (ENNReal.ofReal Cs * o1cfgEpi yinf.A (x, z))) :=
      ENNReal.Tendsto.const_mul hA (Or.inr ENNReal.ofReal_ne_top)
    have hle : ∀ᶠ k in atTop, o1cfgEpi (y k).B (pp k) ≤ ENNReal.ofReal Cs * o1cfgEpi (y k).A (pp k) := by
      filter_upwards [h] with k hk
      exact hk.upper (pp k).1 (pp k).2
    exact hB.trans ((liminf_le_liminf hle).trans hmul.liminf_eq.le)

/-! ## §2. Reverse Fatou -/

/-- **Reverse Fatou for events**: if every event `A k` (measurable) has probability `≥ r`, then the event "infinitely
many `A k`" has probability `≥ r`. -/
theorem o1pers2_measure_frequently_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k)) {r : ℝ≥0∞} (hr : ∀ k, r ≤ P (A k)) :
    r ≤ P {ω | ∃ᶠ k in atTop, ω ∈ A k} := by
  set S : ℕ → Set Ω := fun n => ⋃ k ≥ n, A k with hSdef
  have hset : {ω | ∃ᶠ k in atTop, ω ∈ A k} = ⋂ n, S n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Filter.frequently_atTop, mem_iInter, hSdef, mem_iUnion, exists_prop]
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hA k
  have hanti : Antitone S := fun n m hnm => iUnion₂_mono' fun k hk => ⟨k, hnm.trans hk, subset_rfl⟩
  rw [hset, hanti.measure_iInter (fun n => (hSm n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩]
  exact le_iInf fun n => (hr n).trans (measure_mono (subset_iUnion₂_of_subset n le_rfl subset_rfl))

/-! ## §3. The generic reduction -/

/-- **N4.5(a) from an approximant bound and closedness.** -/
theorem o1pers2_limReg_of {p : Parameters} {K₀ : T18C7Consts} (T : O1N47Data p K₀) (D E : Rule p)
    (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (S : ℤ → ℝ → Set (O1Cfg p.d)) (Lim0 : Set (O1Cfg p.d))
    (hRegAS : O1N47RegASAt p D E c ARev pRev b₂ T)
    (hS : ∀ σ : ℤ, T.G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧ (∀ h ∈ M, T.cfg σ j z h ∈ S σ β) ∧
        ENNReal.ofReal (1 - T.η') ≤ i11Law p M)
    (hLim0 : ∀ Dinf Einf : Rule p, Canonical p Dinf → PreStrong p Dinf → Canonical p Einf →
      PreStrong p Einf → ∀ θ : ℝ, 0 < θ → ∀ᵐ h ∂i11Law p, ∀ y : O1Cfg p.d,
        y.A = o1limSmul θ (Dinf h) → y.B = Einf h → y ∈ Lim0)
    (hcl : ∀ σ β (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf → (∀ k, y k ∈ T.RegAS σ β) →
      yinf ∈ Lim0 → (∃ᶠ k in atTop, y k ∈ S σ β) → yinf ∈ T.Reg σ β) :
    O1N47LimRegAt p D E c ARev pRev b₂ T := by
  intro σ hσ β hβ js zs hjs Dinf Einf hDc hDp hEc hEp Ω mΩ P hP X g Y θ hXm hXlaw hgm hglaw hθ hae
  choose M hMm hMS hMP using fun k => hS σ hσ β hβ (js k) (hjs k) (zs k)
  have hAm : ∀ k, MeasurableSet (X k ⁻¹' M k) := fun k => hXm k (hMm k)
  have hAP : ∀ k, ENNReal.ofReal (1 - T.η') ≤ P (X k ⁻¹' M k) := fun k => by
    rw [← Measure.map_apply (hXm k) (hMm k), hXlaw k]
    exact hMP k
  have hF := o1pers2_measure_frequently_ge P hAm hAP
  have hAS : ∀ᵐ ω ∂P, ∀ k, T.cfg σ (js k) (zs k) (X k ω) ∈ T.RegAS σ β :=
    ae_all_iff.mpr fun k => ae_of_ae_map (hXm k).aemeasurable (by
      rw [hXlaw k]; exact hRegAS σ hσ β hβ (js k) (hjs k) (zs k))
  have hL0 : ∀ᵐ ω ∂P, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf (g ω)) → y.B = Einf (g ω) → y ∈ Lim0 :=
    ae_of_ae_map hgm.aemeasurable (by rw [hglaw]; exact hLim0 Dinf Einf hDc hDp hEc hEp θ hθ)
  have hG : ∀ᵐ ω ∂P, (∀ k, T.cfg σ (js k) (zs k) (X k ω) ∈ T.RegAS σ β) ∧ Y ω ∈ Lim0 ∧
      O1CfgConv (fun k => T.cfg σ (js k) (zs k) (X k ω)) (Y ω) := by
    filter_upwards [hAS, hL0, hae] with ω h1 h2 h3
    exact ⟨h1, h2 (Y ω) h3.1 h3.2.1, h3.2.2⟩
  set G := {ω | (∀ k, T.cfg σ (js k) (zs k) (X k ω) ∈ T.RegAS σ β) ∧ Y ω ∈ Lim0 ∧
      O1CfgConv (fun k => T.cfg σ (js k) (zs k) (X k ω)) (Y ω)} with hGdef
  have hGnull : P Gᶜ = 0 := by rw [← ae_iff.mp hG]; rfl
  have hsub : {ω | ∃ᶠ k in atTop, ω ∈ X k ⁻¹' M k} ∩ G ⊆ {ω | Y ω ∈ T.Reg σ β} := by
    rintro ω ⟨hfr, h1, h2, h3⟩
    exact hcl σ β _ (Y ω) h3 h1 h2 (hfr.mono fun k hk => hMS k _ hk)
  calc ENNReal.ofReal (1 - T.η') ≤ P {ω | ∃ᶠ k in atTop, ω ∈ X k ⁻¹' M k} := hF
    _ = P ({ω | ∃ᶠ k in atTop, ω ∈ X k ⁻¹' M k} ∩ G) := (measure_inter_conull hGnull).symm
    _ ≤ P {ω | Y ω ∈ T.Reg σ β} := measure_mono hsub

/-! ## §4. The limit's almost-sure part -/

/-- **The limit's a.s. part**: persistence's regularity `o1persReg` and the frame inputs of `B`. -/
def o1pers2Lim0 {d : ℕ} : Set (O1Cfg d) :=
  o1persReg ∩ {y | O1FrameReg y.B.toExtMetric}

/-- The limit pair `(θ·D∞(g), E∞(g))` of two canonical PreStrong rules is almost surely in `o1pers2Lim0`. -/
theorem o1pers2_lim0_ae (p : Parameters) (hQ : 0 < Q p) (Dinf Einf : Rule p) (hDc : Canonical p Dinf)
    (hEc : Canonical p Einf) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ h ∂i11Law p, ∀ y : O1Cfg p.d, y.A = o1limSmul θ (Dinf h) → y.B = Einf h → y ∈ o1pers2Lim0 := by
  have H := t18pdbc_xferA p hQ
  filter_upwards [o1persN47_canonical_ae p hQ hDc, o1persN47_canonical_ae p hQ hEc,
    s20ch_ae_rationalBufferedBox H hEc, s20ch_ae_density16 H hEc, o1fs_chartInputs_ae H hEc]
    with h hD hE hbox hden hch y hyA hyB
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hyA]; exact o1persN47_balls_smul hθ hD.2.1
  · rw [hyB]; exact hE.2.1
  · rw [hyB]; exact hE.2.2
  · show O1FrameReg y.B.toExtMetric
    rw [hyB]
    exact ⟨t18wl_continuous_val_of_mbb (Einf h) hE.2.1, hbox, hden, hch⟩

/-! ## §5. On the B data -/

/-- **Named input (N4.5(a)'s closed clauses):** the clauses of the construction's regularity that this file does not
prove — Lemma 13.30's global marks, Lemma 13.23's port data, the annular density and the connectors of the retained
bits — pass from approximants in `S` (infinitely often) to the limit, along a convergent sequence of regular
approximants with a limit in `o1pers2Lim0`. -/
def O1Pers2HardClosed (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) (S : Set (O1Cfg p.d)) : Prop :=
  ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf →
    (∀ k, y k ∈ o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs) →
    yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) → (∃ᶠ k in atTop, y k ∈ S) →
    O1CfgMarks p c₁ N yinf ∧ O1CfgPorts p K₀ c₁ cs N yinf ∧
      S11.B_AnnularDensityInput m (o1persMenuWork m) (fun i => yinf.bit i = true) ∧
      S11.B_ActualConnectorInput yinf.B.toExtMetric m (o1persMenuOuter m) (o1persMenuWork m)
        (fun i => yinf.bit i = true) C0

section Facts

variable (p : Parameters) (E0 : Finset (Space p.d)) (a C₀ H ARev pRev b₂ c₁ : ℝ) {K₀ : T18C7Consts}
  (G : O1SlackGeom p.d K₀) (m : ℕ → RationalCube p.d) (cs Cs : ℝ) (N : ℕ) (η' : ℝ)

/-- **N4.5(a) on the B data**, from the approximant bound `hS` (on a set `S` of the user's choice) and the closed
clauses `hhard`. -/
theorem o1pers2B_limReg_of (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (S : ℤ → ℝ → Set (O1Cfg p.d))
    (hS : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧
        (∀ h ∈ M, o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
          S σ β) ∧ ENNReal.ofReal (1 - η') ≤ i11Law p M)
    (hhard : ∀ σ β, O1Pers2HardClosed p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)) (S σ β)) :
    O1N47LimRegAt p D E c ARev pRev b₂
      (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') := by
  refine o1pers2_limReg_of _ D E c ARev pRev b₂ S o1pers2Lim0
    (o1pers2B_regAS p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp)
    hS (fun Dinf Einf hDc _ hEc _ θ hθ => o1pers2_lim0_ae p hQ Dinf Einf hDc hEc hθ) ?_
  intro σ β y yinf hconv hAS hL0 hfr
  obtain ⟨hmarks, hports, hdens, hconn⟩ := hhard σ β y yinf hconv hAS hL0 hfr
  obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := hL0
  refine ⟨⟨hbA, hbB, hdB⟩, ⟨⟨?_, hframe, hmarks, hports⟩, ⟨o1persN47_menu_IO m, o1persN47_menu_band m, hdens,
    hconn⟩⟩⟩
  exact ⟨o1pers2_comparable_closed hconv (Filter.Eventually.of_forall fun k => (hAS k).2.2.2.1),
    t18wl_continuous_val_of_mbb yinf.A hbA, t18wl_continuous_val_of_mbb yinf.B hbB⟩

/-- **The limit facts on `o1n47DataCfgB`, N4.5(a) reduced** (`O1N47LimitAt`): from the construction's corrected
input (`O1PersCoreInputB`), the approximant bound `hS` with the closed clauses `hhard`, and the insertion
persistence `hins`. -/
theorem o1pers2B_limitAt_of (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (hE0 : E0.Nonempty) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H)
    (hcomp : ∀ᵐ h ∂i11Law p, MetricComparable (D h).toExtMetric (E h).toExtMetric cs Cs)
    (HP : O1PersCoreInputB p) (S : ℤ → ℝ → Set (O1Cfg p.d))
    (hS : ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z : Space p.d, ∃ M : Set (Distribution p.d), MeasurableSet M ∧
        (∀ h ∈ M, o1cfgAt p D E c (o1persMenuAnn m) E0 a C₀ H ((64 : ℝ) ^ (j + σ)) (z + G.v (j + σ)) h ∈
          S σ β) ∧ ENNReal.ofReal (1 - η') ≤ i11Law p M)
    (hhard : ∀ σ β, O1Pers2HardClosed p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a)) (S σ β))
    (hins : O1PersN47InsInput
      (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) (Real.toNNReal (C₀ + H / a)) cs Cs)
      (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m (Real.toNNReal (C₀ + H / a))) o1persInsCW) :
    O1N47LimitAt p D E c ARev pRev b₂
      (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m (Real.toNNReal (C₀ + H / a)) cs Cs N η') :=
  ⟨o1pers2B_regAS p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp,
    o1pers2B_closed p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η',
    o1pers2B_limReg_of p E0 a C₀ H ARev pRev b₂ c₁ G m cs Cs N η' hQ hD hDpre hE hEpre hc hE0 ha hC₀ hH hcomp
      S hS hhard,
    o1pers2B_core p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η' HP,
    o1pers2B_persist p D E c E0 a C₀ H ARev b₂ c₁ G m _ cs Cs N η' hins⟩

end Facts

end PositiveQMetric

#print axioms PositiveQMetric.o1pers2_comparable_closed
#print axioms PositiveQMetric.o1pers2_measure_frequently_ge
#print axioms PositiveQMetric.o1pers2_limReg_of
#print axioms PositiveQMetric.o1pers2_lim0_ae
#print axioms PositiveQMetric.o1pers2B_limReg_of
#print axioms PositiveQMetric.o1pers2B_limitAt_of
