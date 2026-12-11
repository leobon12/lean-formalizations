import ParameterizedWalk.Revised.S2FeynmanKac

/-!
# The walk settings of §§2.2, 2.4 of the revised paper, and adapters (packet PW2-S2)

* `WalkSetting`, `Setting22`: the standing settings of §2.4 and §2.2 (PDF pp. 9, 12);
* `WalkSetting.P`, `WalkSetting.Pm`: the laws `P_x` of the walk reflected off of `∞` started at `x` (without and with the
  killing marks), the coupling of [GS25, Lemma 3.4] at the base level `n_x`;
* `ae_isFirstHit_xiTau`: Notation 2.6's claim `Ξ_A = {ξ < τ_A}`;
* `tendsto_integral_cemeteryExt_killedWalk`, `integrable_cemeteryExt_killedWalk`, `integrable_xiHit_mul_xiProd`,
  `integral_fst_Pm`: Prop 2.9 and Lemma 2.10 for the killed walk `Y`, with integrability;
* `expFamily_real_marks`: the conditional law of the marks of Def 2.7;
* `greenCount`, `greenCount_eq`, `prop217`: Def 2.16 as an expected count, Prop 2.17;
* `integrable_hitFunctional`, `integrable_laplaceTop_hitT`, `isKilledMinimizer_congr`: Lemma 2.18;
* `ofReal_abs_sub_le_lintegral_xiSum'`: Lemma 2.19 without the hypothesis `b = 0` on `∂V`;
* `real_xiBefore_subset_eq_real_before_tau`: the middle expression of Lemma 2.20;
* `HitsBefore`, `HitsBefore.separates`, `ball1`, `ball1_diff_eq_outerBoundary`: the hypothesis of Lemma 2.21 and `∂A` of (1.5).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S2

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain ParameterizedWalk

/-! ### The walk settings -/

/-- **The walk setting of §§2.2, 2.4** (PDF pp. 9, 12): the graph of `GraphSetting` and an increasing sequence
`G_n = (V_n, E_n)` of finite connected subgraphs increasing to `G`; the discrete-time random walk reflected off of `∞`
`{X_ξ}_{ξ ∈ Ξ}` is formed from the vertex sets `V_n` as in [GS25, §3]. Encoding: a `ReflectedWalk` exhaustion `E`, with
`E.Gsub n = V_n`, the subgraph of `G` induced on `V_n` connected (implied by the printed connectedness of `G_n ⊆ G[V_n]`;
conversely the induced subgraphs form such a sequence), and `⋃ V_n = V`. -/
structure WalkSetting (V : Type*) extends GraphSetting V where
  /-- The finite connected subgraphs `G_n` increasing to `G`, through their vertex sets `V_n`. -/
  E : G.Exhaustion

/-- **The standing setting of §2.2** (PDF p. 9): §2.1 together with the walk of `WalkSetting`. -/
structure Setting22 (V : Type*) extends Setting21 V, WalkSetting V

namespace WalkSetting

variable {V : Type*} (W : WalkSetting V)

/-- `V` is countable: it is the union of the finite sets `V_n`. -/
theorem countable (W : WalkSetting V) : Countable V := W.E.countable

/-- The vertex sets `V_{n_x + i}`, `i ≥ 0`, from which the walk started at `x` is formed ([GS25, (3.11)]). On a sample
`ω : ℕ → ℕ → V` (level `i` ↦ path of the chain `Y^{n_x + i}`), `Ξ` is the set of realised addresses and
`X_ξ = Yxi (W.levels x) ω ξ`. -/
def levels (x : V) : ℕ → Set V := W.E.levelSets (W.E.nz x)

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]

/-- `P_x`: the law of the discrete-time random walk reflected off of `∞` started at `x`, i.e. the coupling of [GS25,
Lemma 3.4] of the chains `Y^n`, `n ≥ n_x`, all started at `x`. -/
noncomputable def P (x : V) : Measure (ℕ → ℕ → V) :=
  haveI := W.countable
  W.E.coupling W.connected (W.E.nz x) x

/-- `P_x` together with the killing marks: the walk and an independent i.i.d. `Exp(1)` family `e` indexed by the addresses;
the mark `R_ξ = 1` iff `e_ξ > log(1 + b/π)(X_ξ)` (Def 2.7, `killedAlive`). -/
noncomputable def Pm (x : V) : Measure ((ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ)) :=
  haveI := W.countable
  W.E.jointLaw W.connected (W.E.nz x) x

instance (x : V) : IsProbabilityMeasure (W.P x) := by
  have := W.countable
  unfold P
  infer_instance

instance (x : V) : IsProbabilityMeasure (W.Pm x) := by
  have := W.countable
  unfold Pm
  infer_instance

lemma Pm_eq (x : V) : W.Pm x = (W.P x).prod expFamily := rfl

/-! #### Notation 2.6: `τ_A` and `Ξ_A = {ξ < τ_A}` -/

/-- For a finite non-empty `A`, a.s. `τ_A` (`xiTau`) is the first element of `Ξ` at which the walk is in `A`, and
`Ξ_A = {ξ ∈ Ξ : ξ < τ_A}` (Notation 2.6). -/
theorem ae_isFirstHit_xiTau {A : Finset V} (hA : A.Nonempty) (x : V) :
    ∀ᵐ ω ∂W.P x, IsFirstHit (W.levels x) ω ↑A (xiTau (W.levels x) ω ↑A) ∧
      xiBefore (W.levels x) ω ↑A =
        {ξ | Realized (W.levels x) ω ξ ∧ toLex ξ < toLex (xiTau (W.levels x) ω ↑A)} := by
  have := W.countable
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets W.E (W.E.nz x) A
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top W.connected W.E (W.E.nz x) x hA hN
  have hcons := W.E.coupling_ae_consistent W.connected (W.E.nz x) x
  show ∀ᵐ ω ∂W.E.coupling W.connected (W.E.nz x) x, _
  unfold levels
  filter_upwards [hcons, hhit] with ω hc hh
  have hF := isFirstHit_addr_hitIndex hc (W.E.levelSets_mono (W.E.nz x)) hN (hh N le_rfl)
  rw [hF.xiTau_eq]
  refine ⟨hF, ?_⟩
  ext ξ
  exact hF.mem_xiBefore_iff

/-! #### Prop 2.9 and Lemma 2.10: the killed walk -/

/-- **Prop 2.9 for the killed walk** `Y` (Def 2.7): `u(x) = lim_n E_x[φ(Y_{τ_{A_n}})]`, with `φ(Cemetery) = 0`. -/
theorem tendsto_integral_cemeteryExt_killedWalk (b : V → ℝ≥0) {B : Set V} {φ u : V → ℝ}
    (hu : IsKilledMinimizer W.G b B φ u) {M : ℝ} (hφM : ∀ v ∈ B, |φ v| ≤ M)
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤)
    {A : ℕ → Finset V} (hAB : ∀ n, (↑(A n) : Set V) ⊆ B) (hAne : ∀ n, (A n).Nonempty)
    (hA : ∀ v ∈ B, ∀ᶠ n in atTop, v ∈ A n) (x : V) :
    Tendsto (fun n => ∫ p, cemeteryExt φ (killedWalk W.G b (W.levels x) p.1 p.2 (xiTau (W.levels x) p.1 ↑(A n)))
      ∂W.Pm x) atTop (𝓝 (u x)) := by
  have := W.countable
  have hex : ∀ n, ∃ U, IsKilledMinimizer W.G ((univ : Set V).indicator b) (↑(A n) : Set V) φ U :=
    fun n => exists_isKilledMinimizer_of_finite_boundary W.connected (Finset.coe_nonempty.2 (hAne n))
      (A n).finite_toSet _ φ
  choose U hU using hex
  have hBne : B.Nonempty := Set.Nonempty.mono (hAB 0) (Finset.coe_nonempty.2 (hAne 0))
  have hlim : Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
    hu.tendsto_of_exhaustion W.connected hBne (W := univ) (subset_univ _) hφM hφ
      (A := fun n => ↑(A n)) (Wn := fun _ => univ) hAB (fun n => Finset.coe_nonempty.2 (hAne n))
      (fun v hv => (hA v hv).mono fun _ h => Finset.mem_coe.mpr h) (fun _ => subset_rfl)
      (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hU x
  refine hlim.congr fun n => ?_
  have hU' := hU n
  rw [indicator_univ] at hU'
  exact hU'.eq_integral_killedWalk W.connected W.E (hAne n) (W.E.nz x) x

/-- `E_x[φ(Y_{τ_B})]` is a genuine expectation: the integrand is integrable, for a finite non-empty `B`. -/
theorem integrable_cemeteryExt_killedWalk (b : V → ℝ≥0) {B : Finset V} (hB : B.Nonempty) (φ : V → ℝ) (x : V) :
    Integrable (fun p => cemeteryExt φ (killedWalk W.G b (W.levels x) p.1 p.2 (xiTau (W.levels x) p.1 ↑B)))
      (W.Pm x) := by
  have := W.countable
  set n₀ := W.E.nz x with hn₀
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets W.E n₀ B
  have hmono := W.E.levelSets_mono n₀
  set t : V → ℝ := killThreshold W.G b with ht
  set S : Set ((ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ)) :=
    {p | ∀ a, a ∈ xiBefore (W.E.levelSets n₀) p.1 (↑B : Set V) → t (Yxi (W.E.levelSets n₀) p.1 a) < p.2 a} with hS
  have hSmeas : MeasurableSet S := by
    have hset : S = ⋂ a : ℕ →₀ ℕ, ({p | a ∈ xiBefore (W.E.levelSets n₀) p.1 (↑B : Set V)}ᶜ ∪
        {p : (ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ) | t (Yxi (W.E.levelSets n₀) p.1 a) < p.2 a}) := by
      ext p
      simp only [hS, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun a => imp_iff_not_or
    rw [hset]
    refine MeasurableSet.iInter fun a => MeasurableSet.union ?_ ?_
    · exact (measurable_fst (measurableSet_mem_xiBefore (Gs := W.E.levelSets n₀) (↑B : Set V) a)).compl
    · refine measurableSet_lt ?_ ((measurable_pi_apply a).comp measurable_snd)
      exact (measurable_of_countable t).comp
        ((PathProperties.measurable_Yxi (W.E.levelSets n₀) (Y := fun Y : ℕ → ℕ → V => Y) measurable_id a).comp
          measurable_fst)
  set Ψ : (ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ) → ℝ :=
    fun p => φ (hitVertex (↑B : Set V) (p.1 N)) * S.indicator (fun _ => 1) p with hΨ
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top W.connected W.E n₀ x hB hN
  have hcons := W.E.coupling_ae_consistent W.connected n₀ x
  have hae : ∀ᵐ p ∂W.Pm x,
      cemeteryExt φ (killedWalk W.G b (W.levels x) p.1 p.2 (xiTau (W.levels x) p.1 ↑B)) = Ψ p := by
    have hh2 : ∀ᵐ p ∂W.Pm x, Consistent (W.E.levelSets n₀) p.1 ∧
        ∀ n, N ≤ n → hitTime (↑B : Set V) (p.1 n) ≠ ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (hcons.and hhit)
    filter_upwards [hh2] with p ⟨hc, hh⟩
    have hF := isFirstHit_addr_hitIndex hc hmono hN (hh N le_rfl)
    show cemeteryExt φ (killedWalk W.G b (W.E.levelSets n₀) p.1 p.2 (xiTau (W.E.levelSets n₀) p.1 ↑B)) = Ψ p
    rw [hF.xiTau_eq]
    have hval : Yxi (W.E.levelSets n₀) p.1 (addr (W.E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) =
        hitVertex (↑B : Set V) (p.1 N) := hc.Yxi_addr _ _ N _
    by_cases hmem : p ∈ S
    · have halive : killedAlive W.G b (W.E.levelSets n₀) p.1 p.2
          (addr (W.E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) :=
        fun c hc' hlt => hmem c (hF.mem_xiBefore_iff.2 ⟨hc', hlt⟩)
      simp only [killedWalk, ite_eq_left halive, cemeteryExt_some, hΨ, indicator_of_mem hmem, mul_one, hval]
    · have halive : ¬ killedAlive W.G b (W.E.levelSets n₀) p.1 p.2
          (addr (W.E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N))) := by
        intro hal
        refine hmem fun a ha => ?_
        obtain ⟨hr, hlt⟩ := hF.mem_xiBefore_iff.1 ha
        exact hal a hr hlt
      simp only [killedWalk, ite_eq_right halive, cemeteryExt_none, hΨ, indicator_of_notMem hmem, mul_zero]
  have hΨmeas : Measurable Ψ := by
    refine Measurable.mul ?_ (measurable_const.indicator hSmeas)
    exact ((measurable_of_countable φ).comp (measurable_hitVertex _)).comp
      ((measurable_pi_apply N).comp measurable_fst)
  have hbd : ∀ᵐ p ∂W.Pm x, ‖Ψ p‖ ≤ ∑ a ∈ B, |φ a| := by
    have hh2 : ∀ᵐ p ∂W.Pm x, hitTime (↑B : Set V) (p.1 N) ≠ ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (hhit.mono fun Y h => h N le_rfl)
    filter_upwards [hh2] with p hp
    have hle : |φ (hitVertex (↑B : Set V) (p.1 N))| ≤ ∑ a ∈ B, |φ a| :=
      Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _)
        (Finset.mem_coe.mp (hitVertex_mem hp))
    rw [Real.norm_eq_abs, hΨ]
    simp only
    rw [abs_mul]
    by_cases hmem : p ∈ S
    · simpa [indicator_of_mem hmem] using hle
    · simpa [indicator_of_notMem hmem] using (abs_nonneg _).trans hle
  exact (Integrable.of_bound hΨmeas.aestronglyMeasurable _ hbd).congr (hae.mono fun p h => h.symm)

/-- `E_x[φ(X_τ) ∏_{ξ < τ} π/(π+b)(X_ξ)]` is a genuine expectation, for a finite non-empty `B`. -/
theorem integrable_xiHit_mul_xiProd (b : V → ℝ≥0) {B : Finset V} (hB : B.Nonempty) (φ : V → ℝ) (x : V) :
    Integrable (fun ω => φ (xiHit (W.levels x) ω ↑B) * xiProd (W.levels x) ω ↑B (killFactor W.G b)) (W.P x) := by
  have := W.countable
  set n₀ := W.E.nz x with hn₀
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets W.E n₀ B
  have hNn : ∀ n, (↑B : Set V) ⊆ W.E.levelSets n₀ (n + N) := fun n =>
    hN.trans (W.E.levelSets_mono n₀ (Nat.le_add_left N n))
  set M : ℝ := ∑ a ∈ B, |φ a| with hM
  have hφM : ∀ v ∈ (↑B : Set V), |φ v| ≤ M := fun v hv =>
    Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _) (Finset.mem_coe.mp hv)
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top W.connected W.E n₀ x hB hN
  have hcons := W.E.coupling_ae_consistent W.connected n₀ x
  have hd0 := killFactor_nonneg W.G b
  have hd1 := killFactor_le_one W.G b
  have hmeasn : ∀ n, AEStronglyMeasurable (fun ω : ℕ → ℕ → V => φ (hitVertex (↑B : Set V) (ω (n + N))) *
      killProd (↑B : Set V) (restrictWeight (W.E.levelSets n₀ (n + N)) (killFactor W.G b)) (ω (n + N))) (W.P x) := by
    intro n
    have hmeas : Measurable fun p : ℕ → V => φ (hitVertex (↑B : Set V) p) *
        killProd (↑B : Set V) (restrictWeight (W.E.levelSets n₀ (n + N)) (killFactor W.G b)) p :=
      ((measurable_of_countable φ).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
    exact (hmeas.comp (measurable_pi_apply (n + N))).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂W.P x, Tendsto (fun n => φ (hitVertex (↑B : Set V) (ω (n + N))) *
      killProd (↑B : Set V) (restrictWeight (W.E.levelSets n₀ (n + N)) (killFactor W.G b)) (ω (n + N))) atTop
      (𝓝 (φ (xiHit (W.levels x) ω ↑B) * xiProd (W.levels x) ω ↑B (killFactor W.G b))) := by
    show ∀ᵐ ω ∂W.E.coupling W.connected n₀ x, _
    filter_upwards [hhit, hcons] with ω hω hc
    have hmono := W.E.levelSets_mono n₀
    have hprod := tendsto_killProd_restrictWeight hc hmono (W.E.exists_mem_levelSets n₀) hN hω hd0 hd1
    rw [← tendsto_add_atTop_iff_nat N] at hprod
    have heq : ∀ n, φ (hitVertex (↑B : Set V) (ω (n + N))) = φ (xiHit (W.E.levelSets n₀) ω (↑B : Set V)) :=
      fun n => by rw [xiHit_eq_hitVertex hc hmono (hNn n) (hω _ (Nat.le_add_left N n))]
    simp_rw [heq]
    exact hprod.const_mul _
  have hasm := aestronglyMeasurable_of_tendsto_ae atTop hmeasn hlim
  refine Integrable.of_bound hasm M ?_
  have hbd : ∀ n, ∀ᵐ ω ∂W.P x, ‖φ (hitVertex (↑B : Set V) (ω (n + N))) *
      killProd (↑B : Set V) (restrictWeight (W.E.levelSets n₀ (n + N)) (killFactor W.G b)) (ω (n + N))‖ ≤ M := by
    intro n
    show ∀ᵐ ω ∂W.E.coupling W.connected n₀ x, _
    filter_upwards [hhit] with ω hω
    have hne := hω (n + N) (Nat.le_add_left N n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (killProd_nonneg (restrictWeight_nonneg hd0) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (killProd_le_one (restrictWeight_nonneg hd0) (restrictWeight_le_one hd1) _)).trans (hφM _ (hitVertex_mem hne))
  filter_upwards [hlim, ae_all_iff.2 hbd] with ω hω hb
  exact le_of_tendsto hω.norm (Eventually.of_forall hb)

/-- The product form is the same expectation under `P_x` and under `P_x` with the marks. -/
theorem integral_fst_Pm (F : (ℕ → ℕ → V) → ℝ) (x : V) :
    ∫ p, F p.1 ∂W.Pm x = ∫ ω, F ω ∂W.P x := by
  rw [Pm_eq, integral_fun_fst, probReal_univ, one_smul]

/-! #### Definition 2.7: the conditional law of the marks -/

/-- Independent `Exp(1)` marks: `P(e_j > t_j, j ∈ F) = ∏_{j ∈ F} exp(-t_j)`, for any index type. -/
lemma infinitePi_exp_real_forall_lt {ι : Type*} (F : Finset ι) {t : ι → ℝ} (ht : ∀ j, 0 ≤ t j) :
    (Measure.infinitePi fun _ : ι => expMeasure 1).real {e : ι → ℝ | ∀ j ∈ F, t j < e j} =
      ∏ j ∈ F, Real.exp (-t j) := by
  have hset : {e : ι → ℝ | ∀ j ∈ F, t j < e j} = (↑F : Set ι).pi fun j => Ioi (t j) := by
    ext e
    simp [Set.mem_pi]
  rw [hset, measureReal_def, Measure.infinitePi_pi _ (fun j _ => measurableSet_Ioi), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← measureReal_def, expMeasure_real_Ioi (ht j)]

/-! #### Definition 2.16: the Green's function as an expected count -/

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] in
open Classical in
lemma xiSum_indicator_eq_encard (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (A : Set V) (w : V) :
    xiSum Gs ω A (fun y => if y = w then 1 else 0) =
      (({ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} : Set (ℕ →₀ ℕ)).encard : ℝ≥0∞) := by
  classical
  rw [← mul_one ((({ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} : Set (ℕ →₀ ℕ)).encard : ℝ≥0∞)),
    ← ENNReal.tsum_set_const, xiSum, tsum_subtype (xiBefore Gs ω A) (fun a => if Yxi Gs ω a = w then (1 : ℝ≥0∞) else 0),
    tsum_subtype ({ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} : Set (ℕ →₀ ℕ)) (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ xiBefore Gs ω A
  · by_cases hw : Yxi Gs ω a = w
    · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ {ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} from ⟨ha, hw⟩),
        ite_eq_left hw]
    · rw [indicator_of_mem ha, indicator_of_notMem (show a ∉ {ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} from
        fun h => hw h.2), ite_eq_right hw]
  · rw [indicator_of_notMem ha, indicator_of_notMem (show a ∉ {ξ | ξ ∈ xiBefore Gs ω A ∧ Yxi Gs ω ξ = w} from
      fun h => ha h.1)]

/-- **The Green's function (2.37)**, `G^A(v, w) = E_v[#{ξ ∈ Ξ_A : X_ξ = w}]`, in `[0, ∞]`. -/
noncomputable def greenCount (A : Set V) (v w : V) : ℝ≥0∞ :=
  ∫⁻ ω, (({ξ | ξ ∈ xiBefore (W.levels v) ω A ∧ Yxi (W.levels v) ω ξ = w} : Set (ℕ →₀ ℕ)).encard : ℝ≥0∞) ∂W.P v

/-- (2.37) is the library's `greenFn` at the base level `n_v`. -/
theorem greenCount_eq (A : Set V) (v w : V) :
    W.greenCount A v w = (haveI := W.countable; greenFn W.connected W.E (W.E.nz v) A v w) := by
  have := W.countable
  rw [greenCount, greenFn]
  refine lintegral_congr fun ω => ?_
  rw [xiSum_indicator_eq_encard]
  rfl

/-- **Prop 2.17** in the walk setting: for `m > 0` with `∑ π/m < ∞`, the continuous-time walk reflected off of `∞` with rate
`m` exists and is unique in law; for non-empty finite `A`, `∑_w G^A(v, w)/m(w) = E_v[∑_{ξ ∈ Ξ_A} 1/m(X_ξ)] < ∞`. -/
theorem prop217 (m : V → ℝ) (hm : ∀ v, 0 < m v) (hsum : Summable fun v => W.G.pi v / m v) :
    (∃ 𝓧 : ProcessFamily V, IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧) ∧
    (∀ (𝓧 𝓧' : ProcessFamily V), IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧 →
      IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧' →
        ∀ z, IdentDistrib 𝓧'.trajectory 𝓧.trajectory (𝓧'.P z) (𝓧.P z)) ∧
    ∀ (A : Finset V), A.Nonempty → ∀ v : V,
      ∑' w, W.greenCount ↑A v w / ENNReal.ofReal (m w) =
        ∫⁻ ω, xiSum (W.levels v) ω ↑A (fun y => ENNReal.ofReal (1 / m y)) ∂W.P v ∧
      ∫⁻ ω, xiSum (W.levels v) ω ↑A (fun y => ENNReal.ofReal (1 / m y)) ∂W.P v < ⊤ := by
  have := W.countable
  refine ⟨exists_isReflectedWalk_of_summable W.connected _ hm hsum,
    fun 𝓧 𝓧' h h' z => identDistrib_of_isReflectedWalk W.connected hm h h' z, fun A hA v => ?_⟩
  set f : V → ℝ≥0 := fun y => (1 / m y).toNNReal with hf
  have hfy : ∀ y, (f y : ℝ≥0∞) = ENNReal.ofReal (1 / m y) := fun y => rfl
  have heq := tsum_mul_greenFn_eq W.connected W.E (W.E.nz v) v hA f
  simp only [hfy] at heq
  refine ⟨?_, ?_⟩
  · rw [show (∫⁻ ω, xiSum (W.levels v) ω ↑A (fun y => ENNReal.ofReal (1 / m y)) ∂W.P v) =
        ∫⁻ ω, xiSum (W.E.levelSets (W.E.nz v)) ω ↑A (fun y => ENNReal.ofReal (1 / m y))
          ∂W.E.coupling W.connected (W.E.nz v) v from rfl, ← heq]
    refine tsum_congr fun w => ?_
    rw [greenCount_eq, div_eq_mul_inv, mul_comm, one_div, ENNReal.ofReal_inv_of_pos (hm w)]
  · by_cases hv : v ∈ A
    · have hae := coupling_ae_xiBefore_eq_empty W.connected W.E (W.E.nz v) (A := (↑A : Set V))
        (Finset.mem_coe.mpr hv)
      have h0 : ∫⁻ ω, xiSum (W.levels v) ω ↑A (fun y => ENNReal.ofReal (1 / m y)) ∂W.P v = 0 := by
        rw [show W.P v = W.E.coupling W.connected (W.E.nz v) v from rfl]
        rw [lintegral_congr_ae (g := fun _ => 0)]
        · simp
        · filter_upwards [hae] with ω hω
          show xiSum (W.E.levelSets (W.E.nz v)) ω ↑A _ = 0
          refine ENNReal.tsum_eq_zero.2 fun a => ?_
          exact absurd a.2 (Set.eq_empty_iff_forall_notMem.1 hω a)
      rw [h0]
      exact ENNReal.zero_lt_top
    · have hfin : ∑' y, ENNReal.ofReal (W.G.pi y) * (f y : ℝ≥0∞) < ⊤ := by
        have hterm : ∀ y, ENNReal.ofReal (W.G.pi y) * (f y : ℝ≥0∞) = ENNReal.ofReal (W.G.pi y / m y) := by
          intro y
          rw [hfy, ← ENNReal.ofReal_mul (W.G.pi_nonneg y)]
          ring_nf
        rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
          (fun y => div_nonneg (W.G.pi_nonneg y) (hm y).le) hsum]
        exact ENNReal.ofReal_lt_top
      have := lintegral_xiSum_lt_top W.connected W.E (W.E.nz v) v hA hv f hfin
      show ∫⁻ ω, xiSum (W.E.levelSets (W.E.nz v)) ω ↑A (fun y => ENNReal.ofReal (1 / m y))
        ∂W.E.coupling W.connected (W.E.nz v) v < ⊤
      simpa only [hfy] using this

/-! #### Lemma 2.19: dropping the hypothesis `b = 0` on `∂V` -/

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- `b(y)/π(y)` in `[0, ∞]` is the library's `killRatio`. -/
lemma ofReal_div_pi_eq_killRatio (G : ConductanceGraph V) (b : V → ℝ≥0) (y : V) :
    ENNReal.ofReal ((b y : ℝ) / G.pi y) = (killRatio G b y : ℝ≥0∞) := by
  rw [killRatio, ENNReal.ofReal, Real.toNNReal_div (b y).coe_nonneg, Real.toNNReal_coe]

/-- **Lemma 2.19, (2.45)**, for any killing `b` (the library's version assumes `b = 0` on `B`; the minimisers and the sum over
`Ξ_B` only see `b` off `B`). -/
theorem ofReal_abs_sub_le_lintegral_xiSum' (b : V → ℝ≥0) {B : Set V} (hB : B.Nonempty) {φ u h : V → ℝ} {M : ℝ}
    (hM : ∀ x ∈ B, |φ x| ≤ M) (hu : IsKilledMinimizer W.G b B φ u)
    (hh : IsKilledMinimizer W.G (fun _ => 0) B φ h) (v : V) :
    ENNReal.ofReal |u v - h v| ≤
      ENNReal.ofReal M * ∫⁻ ω, xiSum (W.levels v) ω B (fun y => killRatio W.G b y) ∂W.P v := by
  have := W.countable
  classical
  set b' : V → ℝ≥0 := Bᶜ.indicator b with hb'
  have hb'B : ∀ x ∈ B, b' x = 0 := fun x hx => indicator_of_notMem (fun h : x ∈ Bᶜ => h hx) _
  have hE : ∀ f : V → ℝ, killedEnergy W.G b' B f = killedEnergy W.G b B f := by
    intro f
    simp only [killedEnergy, killingEnergy]
    congr 1
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ Bᶜ
    · simp only [indicator_of_mem hx, hb']
    · simp only [indicator_of_notMem hx]
  have hu' : IsKilledMinimizer W.G b' B φ u :=
    ⟨hu.eqOn, (hE u).symm ▸ hu.lt_top, fun f hf => by rw [hE, hE]; exact hu.le f hf⟩
  have h := ofReal_abs_sub_le_lintegral_xiSum W.connected W.E hB hb'B hM hu' hh (W.E.nz v) v
  refine h.trans_eq ?_
  congr 1
  refine lintegral_congr fun ω => ?_
  simp only [xiSum]
  refine tsum_congr fun a => ?_
  have hnot : Yxi (W.E.levelSets (W.E.nz v)) ω a ∉ B := a.2.2 a a.2.1 le_rfl
  simp only [killRatio, hb', indicator_of_mem (show Yxi (W.E.levelSets (W.E.nz v)) ω a ∈ Bᶜ from hnot)]
  rfl

/-! #### Lemma 2.20: the middle expression of (2.49) -/

/-- **Lemma 2.20, (2.49), first equality**: for a finite non-empty `A`, a.s. `Ξ_A ⊆ Ξ_B` iff `X_ξ ∉ B` for all `ξ < τ_A`,
so the two probabilities are equal. -/
theorem real_xiBefore_subset_eq_real_before_tau {A : Finset V} (hA : A.Nonempty) (B : Set V) (v : V) :
    (W.P v).real {ω | xiBefore (W.levels v) ω ↑A ⊆ xiBefore (W.levels v) ω B} =
      (W.P v).real {ω | ∀ ξ, Realized (W.levels v) ω ξ → toLex ξ < toLex (xiTau (W.levels v) ω ↑A) →
        Yxi (W.levels v) ω ξ ∉ B} := by
  rw [measureReal_def, measureReal_def, measure_congr]
  filter_upwards [W.ae_isFirstHit_xiTau hA v] with ω hω
  obtain ⟨hF, -⟩ := hω
  apply propext
  constructor
  · intro hsub ξ hξ hlt
    exact (hsub (hF.mem_xiBefore_iff.2 ⟨hξ, hlt⟩)).2 ξ hξ le_rfl
  · intro hall a ha
    refine ⟨ha.1, fun c hc hle => hall c hc ?_⟩
    exact lt_of_le_of_lt hle (hF.mem_xiBefore_iff.1 ha).2

end WalkSetting

/-! ### Lemma 2.21: the printed hypothesis, and the outer boundary (1.5) -/

section Separation

variable {V : Type*} (G : ConductanceGraph V)

/-- The printed hypothesis of Lemma 2.21, "any path in `G` from `v` to `B` hits `A` before or at the same time as `B`":
along every walk from `v`, every visit to `B` is preceded (or accompanied) by a visit to `A`. -/
def HitsBefore (A B : Set V) (v : V) : Prop :=
  ∀ (y : V) (p : G.toSimpleGraph.Walk v y) (j : ℕ), j ≤ p.length → p.getVert j ∈ B → ∃ i ≤ j, p.getVert i ∈ A

/-- The printed hypothesis implies the library's separation hypothesis (and conversely). -/
theorem HitsBefore.separates {A B : Set V} {v : V} (h : HitsBefore G A B v) :
    ∀ y ∈ B, ∀ w : G.toSimpleGraph.Walk v y, ∃ z ∈ w.support, z ∈ A := by
  intro y hy w
  obtain ⟨i, -, hi⟩ := h y w w.length le_rfl (by rw [SimpleGraph.Walk.getVert_length]; exact hy)
  exact ⟨w.getVert i, w.getVert_mem_support i, hi⟩

/-- `B₁A = A ∪ {w : ∃ v ∈ A, {v, w} ∈ E}` of (1.5). -/
def ball1 (A : Set V) : Set V := A ∪ {w | ∃ v ∈ A, s(v, w) ∈ G.toSimpleGraph.edgeSet}

/-- The boundary `∂A = B₁A \ A` of (1.5) is the library's `outerBoundary`. -/
theorem ball1_diff_eq_outerBoundary (A : Set V) : ball1 G A \ A = outerBoundary G A := by
  ext w
  simp only [ball1, Set.mem_sdiff, mem_union, mem_ofPred_eq, SimpleGraph.mem_edgeSet, outerBoundary]
  constructor
  · rintro ⟨h | ⟨v, hv, hvw⟩, hw⟩
    · exact absurd h hw
    · exact ⟨hw, v, hv, hvw⟩
  · rintro ⟨hw, v, hv, hvw⟩
    exact ⟨Or.inr ⟨v, hv, hvw⟩, hw⟩

end Separation

/-! ### Lemma 2.18: the Laplace functionals are integrable -/

section Laplace

variable {V : Type*} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

/-- `E_z[g(X_T) e^{-λT}]` is a genuine expectation, for a finite non-empty `B` and `λ ≥ 0`. -/
theorem integrable_hitFunctional (h : IsReflectedWalk G w hmin 𝓧) {B : Finset V} (hB : B.Nonempty) (g : V → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (z : V) :
    Integrable (fun ω => hitFunctional (↑B : Set V) g lam (𝓧.trajectory ω)) (𝓧.P z) := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  refine Integrable.of_bound (aestronglyMeasurable_hitFunctional h z hB g lam) (∑ a ∈ B, |g a|) ?_
  filter_upwards [ae_abs_hitFunctional_le h z hB g hlam] with ω hω
  rwa [Real.norm_eq_abs]

/-- `E_z[e^{-λT}]` (with `e^{-λ∞} = 0`) is a genuine expectation, for any non-empty `B` and `λ ≥ 0`. -/
theorem integrable_laplaceTop_hitT (h : IsReflectedWalk G w hmin 𝓧) {B : Set V} (hB : B.Nonempty) {lam : ℝ}
    (hlam : 0 ≤ lam) (z : V) :
    Integrable (fun ω => laplaceTop lam (hitT B (𝓧.trajectory ω))) (𝓧.P z) := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨a₀, ha₀⟩ := hB
  have : Nonempty V := ⟨a₀⟩
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion B
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set F : ℕ → Finset V := fun n => F₀ (n + m₀) with hF
  have hFmono : Monotone F := fun m n hmn => hF₀mono (by omega)
  have hFB : ∀ n, (↑(F n) : Set V) ⊆ B := fun n => hF₀B _
  have hFne : ∀ n, (F n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hFcov : ∀ x ∈ B, ∃ n, x ∈ F n := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (Nat.le_add_right m m₀) hm⟩
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun ω => laplaceTop lam (hitT (↑(F n) : Set V) (𝓧.trajectory ω))) (𝓧.P z) := by
    intro n
    have hsm := aestronglyMeasurable_hitFunctional h z (hFne n) (fun _ => 1) lam
    obtain ⟨-, -, -, -, -, -, -, hh⟩ := h z
    refine hsm.congr ?_
    filter_upwards [(hh (F n) (hFne n)).1] with ω hω
    obtain ⟨-, y, -, hyv⟩ := hω
    have hyv' : (𝓧.trajectory ω) (hitT (↑(F n) : Set V) (𝓧.trajectory ω)).untopA = some y := hyv.symm
    rw [hitFunctional, hyv']
    simp
  have hasm := aestronglyMeasurable_of_tendsto_ae atTop hmeas
    (ae_of_all _ fun ω => tendsto_laplaceTop_hitT hFmono hFB hFcov lam _)
  refine Integrable.of_bound hasm 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (laplaceTop_nonneg _ _)]
  exact laplaceTop_le_one hlam _

end Laplace

/-- `IsKilledMinimizer` only depends on the boundary values of `φ`. -/
lemma isKilledMinimizer_congr {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B : Set V} {φ ψ u : V → ℝ}
    (h : EqOn φ ψ B) : IsKilledMinimizer G b B φ u ↔ IsKilledMinimizer G b B ψ u :=
  ⟨fun hu => ⟨hu.eqOn.trans h, hu.lt_top, fun f hf => hu.le f (hf.trans h.symm)⟩,
    fun hu => ⟨hu.eqOn.trans h.symm, hu.lt_top, fun f hf => hu.le f (hf.trans h)⟩⟩

/-- **The marks of Def 2.7**: given the walk (any sample `ω` of the level paths), the marks `R_ξ = 1{e_ξ > log(1 + b/π)(X_ξ)}`
are independent Bernoulli variables with parameters `π(X_ξ)/(π(X_ξ) + b(X_ξ))`: for every finite set `F` of indices,
`P(R_ξ = 1 for all ξ ∈ F) = ∏_{ξ ∈ F} π(X_ξ)/(π(X_ξ) + b(X_ξ))`. (The marks are independent of the walk under `Pm`.) -/
theorem expFamily_real_marks {V : Type*} [Nontrivial V] (G : ConductanceGraph V) (hG : G.toSimpleGraph.Connected)
    (b : V → ℝ≥0) (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (F : Finset (ℕ →₀ ℕ)) :
    expFamily.real {e : (ℕ →₀ ℕ) → ℝ | ∀ ξ ∈ F, killThreshold G b (Yxi Gs ω ξ) < e ξ} =
      ∏ ξ ∈ F, G.pi (Yxi Gs ω ξ) / (G.pi (Yxi Gs ω ξ) + b (Yxi Gs ω ξ)) := by
  rw [expFamily, WalkSetting.infinitePi_exp_real_forall_lt F (fun ξ => killThreshold_nonneg G b _)]
  exact Finset.prod_congr rfl fun ξ _ => exp_neg_killThreshold G b hG _

end ParameterizedWalk.Revised.S2
