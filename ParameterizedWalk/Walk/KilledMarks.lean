import ParameterizedWalk.Walk.Comparison

/-!
# The killed walk

Paper Def 2.7 and the first equality of Paper (2.17). The marks `R_ξ` of Paper Setup 2.5.A are realised by i.i.d. `Exp(1)`
variables `e` indexed by the addresses and independent of the skeleton (the second factor of `E.jointLaw`): `R_ξ = 1` iff
`e_ξ > log(1 + b/π)(X_ξ)`. Conditionally on the skeleton these are independent Bernoulli variables with parameter `π/(π+b)(X_ξ)`
(`integral_prod_indicator_lt`).

* `killedAlive`: `Z_ξ = 1`; `killedWalk`: `Y_ξ` of Paper (2.14), with cemetery `none`;
* `xiTau`: `τ_A`;
* `IsKilledMinimizer.eq_integral_killedWalk`: Paper (2.17), `u(x) = E_x[φ(Y_τ)]`, with `φ(cemetery) = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

/-- `P(e > t) = exp(-t)`, for `e ~ Exp(1)`, `t ≥ 0`. -/
lemma expMeasure_real_Ioi {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcdf := cdf_expMeasure_eq (r := 1) one_pos t
  rw [cdf_eq_real, if_pos ht, one_mul] at hcdf
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, hcdf]
  simp

/-- **Conditional independence of the marks:** `P(e_a > t_a for a ∈ F) = ∏_{a ∈ F} exp(-t_a)`. -/
theorem integral_prod_indicator_lt (F : Finset (ℕ →₀ ℕ)) {t : (ℕ →₀ ℕ) → ℝ} (ht : ∀ a, 0 ≤ t a) :
    ∫ e, ∏ a ∈ F, (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a) ∂expFamily = ∏ a ∈ F, Real.exp (-t a) := by
  have hind : iIndepFun (fun (a : ℕ →₀ ℕ) (e : (ℕ →₀ ℕ) → ℝ) => e a) expFamily :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hsub : iIndepFun (fun (a : F) (e : (ℕ →₀ ℕ) → ℝ) => e a) expFamily := hind.precomp Subtype.val_injective
  have hmeasf : ∀ a : F, Measurable ((Ioi (t a)).indicator fun _ : ℝ => (1 : ℝ)) := fun a =>
    measurable_const.indicator measurableSet_Ioi
  have hprod := hsub.integral_fun_prod_comp (f := fun (a : F) (x : ℝ) => (Ioi (t a)).indicator (fun _ => (1 : ℝ)) x)
    (fun a => (measurable_pi_apply (a : ℕ →₀ ℕ)).aemeasurable) (fun a => (hmeasf a).aestronglyMeasurable)
  have hsplit : ∀ e : (ℕ →₀ ℕ) → ℝ, ∏ a ∈ F, (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a) =
      ∏ a : F, (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a) := fun e =>
    (Finset.prod_coe_sort F fun a => (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a)).symm
  simp_rw [hsplit]
  rw [hprod, ← Finset.prod_coe_sort F fun a => Real.exp (-t a)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hmap := Existence.expFamily_map_eval (a : ℕ →₀ ℕ)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← expMeasure_real_Ioi (ht a), ← hmap,
    ← integral_map (measurable_pi_apply (a : ℕ →₀ ℕ)).aemeasurable (hmeasf a).aestronglyMeasurable,
    integral_indicator measurableSet_Ioi, setIntegral_const]
  simp

/-- The probability that all marks over a countable set survive is the limit of the finite products. -/
theorem tendsto_prod_integral_indicator_forall {S : Set (ℕ →₀ ℕ)} {F : ℕ → Finset (ℕ →₀ ℕ)} (hF : Monotone F)
    (hsub : ∀ n, (↑(F n) : Set (ℕ →₀ ℕ)) ⊆ S) (hcov : ∀ a ∈ S, ∃ n, a ∈ F n) {t : (ℕ →₀ ℕ) → ℝ} (ht : ∀ a, 0 ≤ t a) :
    Tendsto (fun n => ∏ a ∈ F n, Real.exp (-t a)) atTop
      (𝓝 (∫ e, {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ S, t a < e a}.indicator (fun _ => (1 : ℝ)) e ∂expFamily)) := by
  simp_rw [← integral_prod_indicator_lt _ ht]
  have hval : ∀ (n : ℕ) (e : (ℕ →₀ ℕ) → ℝ), ∏ a ∈ F n, (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a) =
      {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a}.indicator (fun _ => (1 : ℝ)) e := by
    intro n e
    by_cases h : ∀ a ∈ F n, t a < e a
    · rw [indicator_of_mem (show e ∈ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a} from h)]
      exact Finset.prod_eq_one fun a ha => indicator_of_mem (mem_Ioi.mpr (h a ha)) _
    · rw [indicator_of_notMem (show e ∉ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a} from h)]
      push Not at h
      obtain ⟨a, ha, hle⟩ := h
      exact Finset.prod_eq_zero ha (indicator_of_notMem (fun hc => absurd (mem_Ioi.mp hc) (not_lt.mpr hle)) _)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · have hm : Measurable fun e : (ℕ →₀ ℕ) → ℝ => ∏ a ∈ F n, (Ioi (t a)).indicator (fun _ => (1 : ℝ)) (e a) :=
      Finset.measurable_fun_prod _ fun a _ =>
        (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply a)
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun e => ?_
    rw [hval, Real.norm_eq_abs]
    by_cases h : e ∈ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a}
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · refine ae_of_all _ fun e => ?_
    simp_rw [hval]
    by_cases h : ∀ a ∈ S, t a < e a
    · rw [indicator_of_mem (show e ∈ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ S, t a < e a} from h)]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [indicator_of_mem (show e ∈ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a} from
        fun a ha => h a (hsub n (Finset.mem_coe.mpr ha)))]
    · rw [indicator_of_notMem (show e ∉ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ S, t a < e a} from h)]
      push Not at h
      obtain ⟨a, ha, hle⟩ := h
      obtain ⟨m, hm⟩ := hcov a ha
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [indicator_of_notMem (show e ∉ {e : (ℕ →₀ ℕ) → ℝ | ∀ a ∈ F n, t a < e a} from
        fun hc => absurd (hc a (hF hn hm)) (not_lt.mpr hle))]

section Marks

variable {V : Type*} (G : ConductanceGraph V) (b : V → ℝ≥0) (Gs : ℕ → Set V)

/-- The threshold `log(1 + b/π)`, for which `P(e > t) = π/(π+b)`. -/
noncomputable def killThreshold (v : V) : ℝ := Real.log (1 + b v / G.pi v)

lemma killThreshold_nonneg (v : V) : 0 ≤ killThreshold G b v :=
  Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (b v).coe_nonneg (G.pi_nonneg v)))

lemma exp_neg_killThreshold [Nontrivial V] (hG : G.toSimpleGraph.Connected) (v : V) :
    Real.exp (-killThreshold G b v) = killFactor G b v := by
  have hπ := G.pi_pos_of_connected hG v
  have hpos : 0 < 1 + (b v : ℝ) / G.pi v := add_pos_of_pos_of_nonneg one_pos (div_nonneg (b v).coe_nonneg hπ.le)
  rw [killThreshold, Real.exp_neg, Real.exp_log hpos, killFactor]
  field_simp

/-- `Z_ξ = 1` of Paper Setup 2.5.A: all marks before `ξ` survive. -/
def killedAlive (Y : ℕ → ℕ → V) (e : (ℕ →₀ ℕ) → ℝ) (a : ℕ →₀ ℕ) : Prop :=
  ∀ c, Realized Gs Y c → toLex c < toLex a → killThreshold G b (Yxi Gs Y c) < e c

/-- **Paper Def 2.7, (2.14).** The killed walk: `Y_ξ = X_ξ` if `Z_ξ = 1`, the cemetery `none` otherwise. -/
noncomputable def killedWalk (Y : ℕ → ℕ → V) (e : (ℕ →₀ ℕ) → ℝ) (a : ℕ →₀ ℕ) : Option V :=
  if killedAlive G b Gs Y e a then some (Yxi Gs Y a) else none

/-- `τ_A`, with a junk value if `A` is not hit. -/
noncomputable def xiTau (Y : ℕ → ℕ → V) (A : Set V) : ℕ →₀ ℕ :=
  if h : ∃ a, IsFirstHit Gs Y A a then h.choose else 0

variable {Gs}

lemma IsFirstHit.xiTau_eq {Y : ℕ → ℕ → V} {A : Set V} {a : ℕ →₀ ℕ} (h : IsFirstHit Gs Y A a) : xiTau Gs Y A = a := by
  have hex : ∃ a, IsFirstHit Gs Y A a := ⟨a, h⟩
  rw [xiTau, dif_pos hex]
  exact hex.choose_spec.eq h

lemma measurableSet_mem_xiBefore [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] (A : Set V)
    (a : ℕ →₀ ℕ) : MeasurableSet {Y : ℕ → ℕ → V | a ∈ xiBefore Gs Y A} := by
  have hset : {Y : ℕ → ℕ → V | a ∈ xiBefore Gs Y A} = {Y | Realized Gs Y a} ∩
      ⋂ c : ℕ →₀ ℕ, ({Y | Realized Gs Y c}ᶜ ∪ {Y | ¬ toLex c ≤ toLex a}) ∪ {Y | Yxi Gs Y c ∉ A} := by
    ext Y
    simp only [xiBefore, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun c => ?_⟩
      by_cases hc : Realized Gs Y c
      · by_cases hle : toLex c ≤ toLex a
        · exact Or.inr (h2 c hc hle)
        · exact Or.inl (Or.inr hle)
      · exact Or.inl (Or.inl hc)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun c hc hle => ?_⟩
      rcases h2 c with (h | h) | h
      · exact absurd hc h
      · exact absurd hle h
      · exact h
  rw [hset]
  have hY : Measurable fun Y : ℕ → ℕ → V => Y := measurable_id
  refine (PathProperties.measurableSet_realized Gs hY a).inter (MeasurableSet.iInter fun c => ?_)
  refine MeasurableSet.union (MeasurableSet.union (PathProperties.measurableSet_realized Gs hY c).compl
    (MeasurableSet.const _)) ?_
  exact (PathProperties.measurable_Yxi Gs hY c) (Set.to_countable Aᶜ).measurableSet

end Marks

section Coupling

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion)

/-- **Paper Lemma 2.10, (2.17), first equality.** For a non-empty finite boundary `B`, the minimiser `u` with killing `b` satisfies
`u(x) = E_x[φ(Y_τ)]`, `τ = τ_B`, with `Y` the killed walk of Paper Def 2.7 and `φ(cemetery) = 0`. -/
theorem IsKilledMinimizer.eq_integral_killedWalk {b : V → ℝ≥0} {B : Finset V} {φ u : V → ℝ} (hBne : B.Nonempty)
    (hu : IsKilledMinimizer G b (↑B : Set V) φ u) (n₀ : ℕ) (x : V) :
    u x = ∫ p, (killedWalk G b (E.levelSets n₀) p.1 p.2 (xiTau (E.levelSets n₀) p.1 (↑B : Set V))).elim 0 φ
      ∂E.jointLaw hG n₀ x := by
  rw [hu.eq_integral_xiProd hG E hBne n₀ x]
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ B
  have hmono := E.levelSets_mono n₀
  have hcovE := E.exists_mem_levelSets n₀
  set t : V → ℝ := killThreshold G b with ht
  set S : Set ((ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ)) :=
    {p | ∀ a, a ∈ xiBefore (E.levelSets n₀) p.1 (↑B : Set V) → t (Yxi (E.levelSets n₀) p.1 a) < p.2 a} with hS
  have hSmeas : MeasurableSet S := by
    have hset : S = ⋂ a : ℕ →₀ ℕ, ({p | a ∈ xiBefore (E.levelSets n₀) p.1 (↑B : Set V)}ᶜ ∪
        {p : (ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ) | t (Yxi (E.levelSets n₀) p.1 a) < p.2 a}) := by
      ext p
      simp only [hS, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun a => imp_iff_not_or
    rw [hset]
    refine MeasurableSet.iInter fun a => MeasurableSet.union ?_ ?_
    · exact (measurable_fst (measurableSet_mem_xiBefore (Gs := E.levelSets n₀) (↑B : Set V) a)).compl
    · refine measurableSet_lt ?_ ((measurable_pi_apply a).comp measurable_snd)
      exact (measurable_of_countable t).comp
        ((PathProperties.measurable_Yxi (E.levelSets n₀) (Y := fun Y : ℕ → ℕ → V => Y) measurable_id a).comp measurable_fst)
  set Ψ : (ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ) → ℝ := fun p => φ (hitVertex (↑B : Set V) (p.1 N)) * S.indicator (fun _ => 1) p with hΨ
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ x hBne hN
  have hcons := E.coupling_ae_consistent hG n₀ x
  -- the integrand is `Ψ` a.s.
  have hae : ∀ᵐ p ∂E.jointLaw hG n₀ x,
      (killedWalk G b (E.levelSets n₀) p.1 p.2 (xiTau (E.levelSets n₀) p.1 (↑B : Set V))).elim 0 φ = Ψ p := by
    have hh2 : ∀ᵐ p ∂E.jointLaw hG n₀ x, Consistent (E.levelSets n₀) p.1 ∧
        ∀ n, N ≤ n → hitTime (↑B : Set V) (p.1 n) ≠ ⊤ := by
      have := (hcons.and hhit)
      exact Measure.quasiMeasurePreserving_fst.ae this
    filter_upwards [hh2] with p ⟨hc, hh⟩
    have hF := isFirstHit_addr_hitIndex hc hmono hN (hh N le_rfl)
    rw [hF.xiTau_eq]
    have hval : Yxi (E.levelSets n₀) p.1 (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) =
        hitVertex (↑B : Set V) (p.1 N) := hc.Yxi_addr _ _ N _
    by_cases hmem : p ∈ S
    · have halive : killedAlive G b (E.levelSets n₀) p.1 p.2 (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) :=
        fun c hc' hlt => hmem c (hF.mem_xiBefore_iff.2 ⟨hc', hlt⟩)
      simp only [killedWalk, if_pos halive, Option.elim_some, hΨ, indicator_of_mem hmem, mul_one, hval]
    · have halive : ¬ killedAlive G b (E.levelSets n₀) p.1 p.2 (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) := by
        intro hal
        refine hmem fun a ha => ?_
        obtain ⟨hr, hlt⟩ := hF.mem_xiBefore_iff.1 ha
        exact hal a hr hlt
      simp only [killedWalk, if_neg halive, Option.elim_none, hΨ, indicator_of_notMem hmem, mul_zero]
  rw [integral_congr_ae hae]
  have hΨmeas : Measurable Ψ := by
    refine Measurable.mul ?_ (measurable_const.indicator hSmeas)
    exact ((measurable_of_countable φ).comp (measurable_hitVertex _)).comp
      ((measurable_pi_apply N).comp measurable_fst)
  have hbd : ∀ᵐ p ∂E.jointLaw hG n₀ x, ‖Ψ p‖ ≤ ∑ a ∈ B, |φ a| := by
    have hh2 : ∀ᵐ p ∂E.jointLaw hG n₀ x, hitTime (↑B : Set V) (p.1 N) ≠ ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (hhit.mono fun Y h => h N le_rfl)
    filter_upwards [hh2] with p hp
    have hle : |φ (hitVertex (↑B : Set V) (p.1 N))| ≤ ∑ a ∈ B, |φ a| :=
      Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _) (Finset.mem_coe.mp (hitVertex_mem hp))
    rw [Real.norm_eq_abs, hΨ]
    simp only
    rw [abs_mul]
    by_cases hmem : p ∈ S
    · simpa [indicator_of_mem hmem] using hle
    · simpa [indicator_of_notMem hmem] using (abs_nonneg _).trans hle
  rw [integral_prod Ψ (Integrable.of_bound hΨmeas.aestronglyMeasurable _ hbd)]
  refine integral_congr_ae ?_
  filter_upwards [hcons, hhit] with Y hc hh
  have hAn : ∀ n, (↑B : Set V) ⊆ E.levelSets n₀ (n + N) := fun n => hN.trans (hmono (Nat.le_add_left N n))
  have hhit' : ∀ n, hitTime (↑B : Set V) (Y (n + N)) ≠ ⊤ := fun n => hh _ (Nat.le_add_left N n)
  set F : ℕ → Finset (ℕ →₀ ℕ) := fun n => levelVisits (E.levelSets n₀) Y (↑B : Set V) (n + N) with hF
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun n a ha => ?_
    rw [hF, mem_levelVisits_iff hc hmono (hAn n) (hhit' n)] at ha
    show a ∈ levelVisits (E.levelSets n₀) Y (↑B : Set V) (n + 1 + N)
    rw [mem_levelVisits_iff hc hmono (hAn (n + 1)) (hhit' (n + 1))]
    exact ⟨ha.1, hmono (by omega) ha.2⟩
  have hFsub : ∀ n, (↑(F n) : Set (ℕ →₀ ℕ)) ⊆ xiBefore (E.levelSets n₀) Y (↑B : Set V) := fun n a ha =>
    ((mem_levelVisits_iff hc hmono (hAn n) (hhit' n)).1 (Finset.mem_coe.mp ha)).1
  have hFcov : ∀ a ∈ xiBefore (E.levelSets n₀) Y (↑B : Set V), ∃ n, a ∈ F n := by
    intro a ha
    obtain ⟨m, hm⟩ := hcovE (Yxi (E.levelSets n₀) Y a)
    exact ⟨m, (mem_levelVisits_iff hc hmono (hAn m) (hhit' m)).2 ⟨ha, hmono (Nat.le_add_right m N) hm⟩⟩
  have hlim1 := tendsto_prod_integral_indicator_forall hFmono hFsub hFcov
    (t := fun a => t (Yxi (E.levelSets n₀) Y a)) fun a => killThreshold_nonneg G b _
  have hlim2 := tendsto_prod_xiProd (A := (↑B : Set V)) (Gs := E.levelSets n₀) (Y := Y) (d := killFactor G b)
    (killFactor_nonneg G b) (killFactor_le_one G b) hFmono hFsub hFcov
  have hexp : ∀ a, Real.exp (-t (Yxi (E.levelSets n₀) Y a)) = killFactor G b (Yxi (E.levelSets n₀) Y a) := fun a =>
    exp_neg_killThreshold G b hG _
  simp_rw [hexp] at hlim1
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [xiHit_eq_hitVertex hc hmono hN (hh N le_rfl), ← heq, ← integral_const_mul]
  rfl

end Coupling

end ParameterizedWalk
