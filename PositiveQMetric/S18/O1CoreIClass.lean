import PositiveQMetric.S18.O1InsP
import PositiveQMetric.Appendix.A9

/-!
# O1-CoreI, step C: C7's arm class at the unit placement — closed and compact when `ℓp ≤ H`

Lemma 13.23's insertion datum (`O1InsPData`, O1-InsP) asks for Lemma 13.21's compactness of the arm class:
`{PQ ∈ θ.El | ranges in θ.K}` compact, `θ.K` compact, `θ.A0`, `θ.A1` closed. For C7's class this is not automatic:
C7's occupation clause is not a closed condition (O1-Box's Finding F4, `o1box_modulusC7_not_isClosed`). The failure
sits only at the endpoint `δ = 1` of the occupation clause. There the clause asks `t·L ≤ H`, and **when the clocks
are at most `H` (`ℓp ≤ H`) it holds automatically**. Below `δ = 1` the clause passes to uniform limits (a code close to
the limit stays within any `δ' > δ`, then `δ' ↓ δ`).

## Main results

* `o1coreIC`, `o1coreI_isClosed_C` — one code with C7's modulus and clock in `[ℓm, ℓp]`: a closed set when
  `ℓp ≤ H`, `ℓm ≥ 0`;
* `o1coreI_El_eq`, `o1coreI_isClosed_El`, `o1coreI_isCompact_ElK` — C7's class at the unit placement is closed, and
  its codes with ranges in a compact set form a compact set (Lemma A.9's Arzelà–Ascoli, `isCompact_curveCodes`);
* `o1coreI_occ`, `o1coreI_exit` — the occupation clause in box form (Definition 13.20's occupation clause): an arm
  staying in a cube of side `≤ 2ρ` around its start for time `t` has `t·L ≤ H (2√d ρ)^β`, and it leaves every such
  cube when `H (2√d ρ)^β < ℓm`;
* `o1coreI_isCompact_elig` — the eligible codes for a fixed metric form a compact set (Lemma 13.21).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-! ## §1. One code -/

/-- The unit rescaling is the identity. -/
theorem o1coreI_rescale_unit (c : S17.ArmCode (Space d)) : t18Rescale 0 1 1 c = c := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) ?_
  · simp [t18Rescale]
  · simp [t18Rescale]

/-- C7's modulus with the clock in `[ℓm, ℓp]`, for one code at the unit placement. -/
def o1coreIC (H α β ℓm ℓp : ℝ) : Set (S17.ArmCode (Space d)) :=
  {c | T18PDc3bModulusC7 H α β c ∧ c.2 ∈ Icc ℓm ℓp}

/-- Pointwise closeness of two codes. -/
theorem o1coreI_dist_pt (c b : S17.ArmCode (Space d)) (t : unitInterval) :
    dist (c.1 t) (b.1 t) ≤ dist c b :=
  (ContinuousMap.dist_apply_le_dist t).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)

/-- Closeness of the clocks. -/
theorem o1coreI_dist_clk (c b : S17.ArmCode (Space d)) : |c.2 - b.2| ≤ dist c b := by
  rw [← Real.dist_eq, Prod.dist_eq]
  exact le_max_right _ _

/-- **C7's one-code clause with clocks at most `H` is closed** (the endpoint `δ = 1` is automatic; below it, the
clause passes to uniform limits). -/
theorem o1coreI_isClosed_C {H α β ℓm ℓp : ℝ} (hℓm : 0 ≤ ℓm) (hℓ : ℓp ≤ H) :
    IsClosed (o1coreIC (d := d) H α β ℓm ℓp) := by
  refine isClosed_of_closure_subset fun c hc => ?_
  rw [Metric.mem_closure_iff] at hc
  -- the clock
  have hclk : c.2 ∈ Icc ℓm ℓp := by
    have key : ∀ ε > 0, ℓm ≤ c.2 + ε ∧ c.2 ≤ ℓp + ε := by
      intro ε hε
      obtain ⟨b, hb, hdist⟩ := hc ε hε
      have h2 := (o1coreI_dist_clk c b).trans_lt hdist
      have h3 := abs_lt.mp h2
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    exact ⟨le_of_forall_pos_le_add fun ε hε => (key ε hε).1,
      le_of_forall_pos_le_add fun ε hε => (key ε hε).2⟩
  refine ⟨⟨?_, ?_⟩, hclk⟩
  -- the Hölder clause
  · intro s t
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b, hb, hdist⟩ := hc (ε / 2) (by positivity)
    have h1 := hb.1.1 s t
    have ht := (o1coreI_dist_pt c b t).trans hdist.le
    have hs := (o1coreI_dist_pt c b s).trans hdist.le
    rw [← dist_eq_norm] at h1 ⊢
    have := dist_triangle4 (c.1 t) (b.1 t) (b.1 s) (c.1 s)
    rw [dist_comm (b.1 s) (c.1 s)] at this
    linarith
  -- the occupation clause
  · intro δ hδ hδ1 t hocc
    have hL0 : 0 ≤ c.2 := hℓm.trans hclk.1
    rcases eq_or_lt_of_le hδ1 with rfl | hδ1'
    · rw [Real.one_rpow, mul_one]
      calc (t : ℝ) * c.2 ≤ 1 * c.2 := mul_le_mul_of_nonneg_right t.2.2 hL0
        _ = c.2 := one_mul _
        _ ≤ ℓp := hclk.2
        _ ≤ H := hℓ
    · -- every `δ' ∈ (δ, 1)` bounds it
      have hall : ∀ δ' ∈ Ioo δ 1, (t : ℝ) * c.2 ≤ H * δ' ^ β := by
        intro δ' hδ'
        apply le_of_forall_pos_le_add
        intro η hη
        obtain ⟨b, hb, hdist⟩ := hc (min ((δ' - δ) / 2) η) (lt_min (by linarith [hδ'.1]) hη)
        have hd1 : dist c b < (δ' - δ) / 2 := hdist.trans_le (min_le_left _ _)
        have hd2 : dist c b < η := hdist.trans_le (min_le_right _ _)
        have hbocc : ∀ s : unitInterval, s ≤ t → ‖b.1 s - b.1 0‖ ≤ δ' := by
          intro s hs
          have h1 := hocc s hs
          rw [← dist_eq_norm] at h1 ⊢
          have e1 := (o1coreI_dist_pt c b s).trans hd1.le
          have e2 := (o1coreI_dist_pt c b 0).trans hd1.le
          have := dist_triangle4 (b.1 s) (c.1 s) (c.1 0) (b.1 0)
          rw [dist_comm (b.1 s) (c.1 s)] at this
          linarith
        have hb1 := hb.1.2 δ' (by linarith [hδ'.1]) hδ'.2.le t hbocc
        have hclkb := abs_lt.mp ((o1coreI_dist_clk c b).trans_lt hd2)
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have : (t : ℝ) * c.2 ≤ (t : ℝ) * b.2 + η := by nlinarith [hclkb.1, hclkb.2]
        linarith
      have hcont : ContinuousAt (fun x : ℝ => H * x ^ β) δ :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hδ.ne'))
      have hlim : Tendsto (fun x : ℝ => H * x ^ β) (𝓝[>] δ) (𝓝 (H * δ ^ β)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hδ1'] with x hx
      exact hall x hx

/-! ## §2. The class at the unit placement -/

/-- C7's class at the unit placement, one code at a time. -/
theorem o1coreI_El_eq (ρc H α β ℓm ℓp : ℝ) :
    t18CodeClassC7 (0 : Space d) 1 1 ρc H α β ℓm ℓp =
      {PQ | PQ.1 ∈ o1coreIC H α β ℓm ℓp ∧ t18pdc3bRev PQ.2 ∈ o1coreIC H α β ℓm ℓp ∧
        (∀ t, ρc ≤ cubicalRadius (PQ.1.1 t)) ∧ ∀ t, ρc ≤ cubicalRadius (PQ.2.1 t)} := by
  ext PQ
  simp only [t18CodeClassC7, o1coreIC, o1coreI_rescale_unit, div_one, mul_one, sub_zero, mem_ofPred_eq,
    range_subset_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5, h6⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **C7's class at the unit placement is closed when `ℓp ≤ H`** (Lemma 13.21's closedness). -/
theorem o1coreI_isClosed_El {ρc H α β ℓm ℓp : ℝ} (hℓm : 0 ≤ ℓm) (hℓ : ℓp ≤ H) :
    IsClosed (t18CodeClassC7 (0 : Space d) 1 1 ρc H α β ℓm ℓp) := by
  rw [o1coreI_El_eq]
  have hC := o1coreI_isClosed_C (d := d) (α := α) (β := β) hℓm hℓ
  have hr : ∀ t : unitInterval, IsClosed {c : S17.ArmCode (Space d) | ρc ≤ cubicalRadius (c.1 t)} :=
    fun t => isClosed_le continuous_const
      (continuous_cubicalRadius.comp ((continuous_eval_const t).comp continuous_fst))
  simp only [ofPred_and, ofPred_forall]
  exact (hC.preimage continuous_fst).inter ((hC.preimage (t18d1r4r_continuous_rev.comp continuous_snd)).inter
    ((isClosed_iInter fun t => (hr t).preimage continuous_fst).inter
      (isClosed_iInter fun t => (hr t).preimage continuous_snd)))

/-- The Hölder clause of C7's modulus as a distance modulus. -/
theorem o1coreI_holder_dist {H α β : ℝ} {c : C(unitInterval, Space d)} {L : ℝ}
    (h : T18PDc3bModulusC7 H α β (c, L)) (s t : unitInterval) :
    dist (c s) (c t) ≤ H * dist s t ^ α := by
  have h1 := h.1 s t
  rw [dist_eq_norm, norm_sub_rev, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact h1

/-- The reversed code's Hölder clause gives the code's. -/
theorem o1coreI_holder_rev {H α β : ℝ} {c : S17.ArmCode (Space d)}
    (h : T18PDc3bModulusC7 H α β (t18pdc3bRev c)) (s t : unitInterval) :
    dist (c.1 s) (c.1 t) ≤ H * dist s t ^ α := by
  have h1 := h.1 (unitInterval.symm t) (unitInterval.symm s)
  have e : ∀ u : unitInterval, (t18pdc3bRev c).1 (unitInterval.symm u) = c.1 u := fun u => by
    show c.1 (unitInterval.symm (unitInterval.symm u)) = c.1 u
    rw [unitInterval.symm_symm]
  rw [e, e] at h1
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  have e2 : |((unitInterval.symm s : unitInterval) : ℝ) - (unitInterval.symm t : unitInterval)| =
      |(s : ℝ) - t| := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, abs_sub_comm]
    congr 1
    ring
  rw [e2] at h1
  exact h1

/-- **Lemma 13.21's compactness at the unit placement**: when `ℓp ≤ H`, the code pairs of C7's class with ranges in
a compact set form a compact set (Lemma A.9's Arzelà–Ascoli for the Hölder modulus, the clocks in `[ℓm, ℓp]`). -/
theorem o1coreI_isCompact_ElK {ρc H α β ℓm ℓp : ℝ} (hα : 0 < α) (hℓm : 0 ≤ ℓm) (hℓ : ℓp ≤ H)
    {K : Set (Space d)} (hK : IsCompact K) :
    IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ t18CodeClassC7 (0 : Space d) 1 1 ρc H α β ℓm ℓp ∧ range PQ.1.1 ⊆ K ∧ range PQ.2.1 ⊆ K} := by
  set ω : ℝ → ℝ := fun x => H * x ^ α with hωdef
  have hω : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt ω 0 := continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
    have h0 : ω 0 = 0 := by simp [hωdef, Real.zero_rpow hα.ne']
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h1
  set Kc : Set C(unitInterval, Space d) :=
    {P | (∀ t, P t ∈ K) ∧ ∀ s t, dist (P s) (P t) ≤ ω (dist s t)} with hKcdef
  have hKc : IsCompact Kc := Appendix.isCompact_curveCodes hK ω hω
  have hbig : IsCompact ((Kc ×ˢ Icc ℓm ℓp) ×ˢ (Kc ×ˢ Icc ℓm ℓp)) :=
    (hKc.prod isCompact_Icc).prod (hKc.prod isCompact_Icc)
  refine hbig.of_isClosed_subset ?_ ?_
  · have hr : ∀ t : unitInterval, IsClosed {c : S17.ArmCode (Space d) | c.1 t ∈ K} :=
      fun t => hK.isClosed.preimage ((continuous_eval_const t).comp continuous_fst)
    have hR : IsClosed {c : S17.ArmCode (Space d) | range c.1 ⊆ K} := by
      simp only [range_subset_iff, ofPred_forall]
      exact isClosed_iInter hr
    exact (o1coreI_isClosed_El hℓm hℓ).inter ((hR.preimage continuous_fst).inter (hR.preimage continuous_snd))
  · rintro PQ ⟨hEl, h1K, h2K⟩
    rw [o1coreI_El_eq] at hEl
    obtain ⟨hC1, hC2, -, -⟩ := hEl
    refine ⟨⟨⟨fun t => h1K ⟨t, rfl⟩, fun s t => o1coreI_holder_dist hC1.1 s t⟩, hC1.2⟩,
      ⟨⟨fun t => h2K ⟨t, rfl⟩, fun s t => o1coreI_holder_rev hC2.1 s t⟩, hC2.2⟩⟩

/-! ## §3. Occupation and exit in box form -/

/-- Two points of a closed cube of half-side `ρ` are within `2√d ρ`. -/
theorem o1coreI_cbox_norm {x y z : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : y ∈ cbox x ρ) (hz : z ∈ cbox x ρ) :
    ‖y - z‖ ≤ 2 * (Real.sqrt d * ρ) := by
  have hc : ∀ {u : Space d}, u ∈ cbox x ρ → ‖u - x‖ ≤ Real.sqrt d * ρ := by
    intro u hu
    refine (norm_le_sqrt_mul_cubicalRadius _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [t131mbq_cubicalRadius_le_iff hρ]
    intro i
    rw [PiLp.sub_apply]
    exact hu i
  have e : y - z = (y - x) - (z - x) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [hc hy, hc hz]

/-- **The occupation clause in box form** (Definition 13.20): a code of the class staying, up to time `t`, in a
closed cube of half-side `ρ` that contains its start has `t·L ≤ H (2√d ρ)^β`, when `0 < 2√d ρ ≤ 1`. -/
theorem o1coreI_occ {H α β ℓm ℓp : ℝ} {c : S17.ArmCode (Space d)} (hc : c ∈ o1coreIC H α β ℓm ℓp)
    {x : Space d} {ρ : ℝ} (hδ0 : 0 < 2 * (Real.sqrt d * ρ)) (hρ : 0 ≤ ρ) (hδ1 : 2 * (Real.sqrt d * ρ) ≤ 1)
    (h0 : c.1 0 ∈ cbox x ρ) (t : unitInterval) (ht : ∀ s ≤ t, c.1 s ∈ cbox x ρ) :
    (t : ℝ) * c.2 ≤ H * (2 * (Real.sqrt d * ρ)) ^ β :=
  hc.1.2 _ hδ0 hδ1 t fun s hs => o1coreI_cbox_norm hρ (ht s hs) h0

/-- **Exit from small cubes**: if `H (2√d ρ)^β < ℓm`, a code of the class starting in a closed cube of half-side `ρ`
leaves the open cube. -/
theorem o1coreI_exit {H α β ℓm ℓp : ℝ} {c : S17.ArmCode (Space d)} (hc : c ∈ o1coreIC H α β ℓm ℓp)
    {x : Space d} {ρ : ℝ} (hδ0 : 0 < 2 * (Real.sqrt d * ρ)) (hρ : 0 ≤ ρ) (hδ1 : 2 * (Real.sqrt d * ρ) ≤ 1)
    (hsmall : H * (2 * (Real.sqrt d * ρ)) ^ β < ℓm) (h0 : c.1 0 ∈ cbox x ρ) :
    ∃ t, c.1 t ∉ obox x ρ := by
  by_contra hno
  push Not at hno
  have h := o1coreI_occ hc hδ0 hρ hδ1 h0 1 fun s _ => obox_subset_cbox _ _ (hno s)
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1, one_mul] at h
  linarith [hc.2.1]

/-! ## §4. The eligible codes of a fixed metric -/

/-- The constant configuration sequence converges. -/
theorem o1coreI_conv_const (y : O1Cfg d) : O1CfgConv (fun _ => y) y :=
  ⟨tendsto_const_nhds, tendsto_const_nhds, fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds,
    fun _ => Eventually.of_forall fun _ => rfl⟩

/-- **Lemma 13.21 for a fixed metric**: with `θ.K` compact, `θ.El`, `θ.A0`, `θ.A1` closed and the class's codes with
ranges in `θ.K` compact, the eligible codes of `A` form a compact set. -/
theorem o1coreI_isCompact_elig (y : O1Cfg d) (θ : T18PDc3bArmData d) (hK : IsCompact θ.K)
    (hEl : IsClosed θ.base.El) (hA0 : IsClosed θ.A0) (hA1 : IsClosed θ.A1)
    (hElK : IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K}) :
    IsCompact (o1cfgEligible y.A θ) := by
  refine hElK.of_isClosed_subset ?_ ?_
  · refine IsSeqClosed.isClosed fun PQk PQ hmem hlim => ?_
    exact o1pers_eligible_closed_joint (o1coreI_conv_const y) θ hK hEl hA0 hA1 hlim
      (Frequently.of_forall fun k => hmem k)
  · rintro PQ ⟨hEl', h1, h2⟩
    exact ⟨hEl', o1insP_range_K h1, o1insP_range_rev (o1insP_range_K h2)⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1coreI_rescale_unit
#print axioms PositiveQMetric.o1coreI_isClosed_C
#print axioms PositiveQMetric.o1coreI_El_eq
#print axioms PositiveQMetric.o1coreI_isClosed_El
#print axioms PositiveQMetric.o1coreI_isCompact_ElK
#print axioms PositiveQMetric.o1coreI_occ
#print axioms PositiveQMetric.o1coreI_exit
#print axioms PositiveQMetric.o1coreI_isCompact_elig
