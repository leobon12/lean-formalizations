import GMCTilings.Environment.Palm
import GMCTilings.Environment.ExpMarks
import GMCTilings.Limit.Cox

/-!
# T6 Lemma 7.1: the marked clock law, and `ClockLawInput`

`clockLawInput_of_jump`: from T5 Proposition 6.3 (`JumpStationaryInput`) and Proposition 6.6(a) (`JumpErgodicInput`), with the field
inputs `GMCInput`, `MassBoundsInput`, W5's `ConeMassInput`, `PoissonInput`, `NormalizerInput`, the clock law of block J holds:
`n⁻¹ ∑_{j<n} g(V_j) E_j → 1/Z` in probability under the annealed law, at unit intensity (T6 Lemma 7.1 under `Q_cell`, Remark 7.4.a(b)).

The proof: the walk started from `Q_jump` is a stationary chain (`isStationaryChain_jumpAnnealed`); von Neumann's theorem and the
truncation give `L¹` convergence under `Q_jump` with the marks (`IsStationaryChain.tendsto_integral_abs_avg_marks`), whose limit is
`E_{Q_jump} g = Z⁻¹ E_{Q_cell}[(π/m) (m/π)] = 1/Z` (the jump bias cancels); Markov's inequality, and the density
`dQ_jump/dQ_cell ∝ π(o)/m(o) > 0` transfer convergence in probability to `Q_cell`, which is the law of the root of the cone's
tessellation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi GMCTilings.Limit BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-- `μ_{h,β}` is locally finite (or `0`), for every distribution. -/
instance isLocallyFiniteMeasure_gmc_env (β : ℝ) (f : DistRd d) : IsLocallyFiniteMeasure (gmc β f) := by
  classical
  by_cases hex : ∃ μ, IsGMCLimit β f μ
  · rw [gmc_eq_of_isGMCLimit hex.choose_spec]; exact hex.choose_spec.1
  · simp only [gmc, hex, dite_false]; infer_instance

section Field

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)}

omit [IsProbabilityMeasure P] in
lemma ae_pppLaw_goodSet_compl (hmass : MassBoundsInput) (hconeM : ConeMassInput) (hγ : InRange d γ)
    [IsProbabilityMeasure P] (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, pppLaw (gmc γ (h ω)) (goodSet d)ᶜ = 0 := by
  have hd := one_le_of_inRange hγ
  filter_upwards [hmass d γ hγ Ω inferInstance P inferInstance h hc,
    hconeM d γ hγ Ω inferInstance P inferInstance h hc] with ω h1 h2
  have := pppLaw_smul_goodSet_compl hd h1 h2 (c := 1) one_pos
  simpa using this

/-- The unit-intensity Poisson configuration of the cone is good, almost surely (T1 Lemma 3.2, W5's `goodSet`). -/
lemma ae_mem_goodSet (hmass : MassBoundsInput) (hconeM : ConeMassInput) (hγ : InRange d γ)
    (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (hcox : IsCoxGiven h N (gmc γ) P) :
    ∀ᵐ ω ∂P, N ω ∈ goodSet d := by
  have h1 := ae_pppLaw_goodSet_compl hmass hconeM hγ hc
  have h2 : P (N ⁻¹' (goodSet d)ᶜ) = 0 := by
    have := hcox.joint univ (goodSet d)ᶜ MeasurableSet.univ measurableSet_goodSet.compl
    rw [preimage_univ, univ_inter, Measure.restrict_univ] at this
    rw [this, lintegral_congr_ae h1, lintegral_zero]
  exact measure_eq_zero_iff_ae_notMem.1 h2 |>.mono fun ω hω => by simpa using hω

/-- The weight `π(o)/ν(P_o)` at the root of a good configuration, as a jointly measurable function of the field and the
configuration. -/
noncomputable def rootWeight (γ : ℝ) (p : DistRd d × Config (Euc d)) : ℝ≥0∞ :=
  haveI := Classical.dec
  if p.2 ∈ goodSet d then (speedF (gmc (alpha d γ) p.1) p.2 (enum d 0 p.2))⁻¹ else 0

lemma measurable_rootWeight (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) :
    Measurable (rootWeight (d := d) γ) := by
  classical
  refine Measurable.ite (measurable_snd measurableSet_goodSet) ?_ measurable_const
  exact (measurable_speedF (hgmc.comp measurable_fst) measurable_snd ((measurable_enum 0).comp measurable_snd)).inv

lemma rootRatio_eq_rootWeight (hd : 1 ≤ d) (f : DistRd d) {N' : Config (Euc d)} (hN' : N' ∈ goodSet d) :
    rootRatio (gmc (alpha d γ) f) (nuclei N') = rootWeight γ (f, N') := by
  classical
  have h0 := (enum_spec hd hN' 0).1
  have hπ := hpi_of_mem_goodSet hd hN' _ h0
  simp only [rootWeight, hN', ↓reduceIte]
  rw [← speedRatio_eq_speedF hd hN' (fun R => gmc_closedBall_ne_top _ f R) h0, rootRatio, rootNucleus_eq hd hN', speedRatio,
    ENNReal.inv_div (Or.inl hπ.2) (Or.inl hπ.1)]

lemma jumpWeight_rootState_eq (hd : 1 ≤ d) {ω : Ω} (hω : N ω ∈ goodSet d) :
    jumpWeight (rootState γ h N ω) = rootWeight γ (h ω, N ω) := by
  classical
  have hgood : rootState γ h N ω ∈ goodState d :=
    ⟨hω, (enum_spec hd hω 0).1, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
  simp only [jumpWeight, hgood, ↓reduceIte, rootWeight, hω]
  show (speedRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) (enum d 0 (N ω)))⁻¹ = _
  rw [speedRatio_eq_speedF hd hω (fun R => gmc_closedBall_ne_top _ (h ω) R) (enum_spec hd hω 0).1]

/-- **(6.1): `Z = E_{Q_cell}[π(o)/m(o)]`**, i.e. the normalizer (1.3) is the mass of the jump weight under the root law. -/
lemma lintegral_jumpWeight_eq_normalizer (hgmcI : GMCInput) (hpois : PoissonInput) (hmass : MassBoundsInput)
    (hconeM : ConeMassInput) (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hcox : IsCoxGiven h N (gmc γ) P) :
    ∫⁻ ω, jumpWeight (rootState γ h N ω) ∂P = normalizer d γ (P.map h) := by
  have hd := one_le_of_inRange hγ
  have hh : Measurable h := hc.measurable
  have hgmcα := hgmcI.measurable_gmc d (alpha d γ)
  have hgmcγ := hgmcI.measurable_gmc d γ
  have hker : Measurable fun f : DistRd d => pppLaw (gmc γ f) :=
    Measure.measurable_of_measurable_coe _ fun _ hB => hpois.measurable_apply hB hgmcγ fun _ => inferInstance
  have hprob : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (gmc γ f)) := fun f => (hpois.spec (gmc γ f)).1.prob
  have hgood := ae_mem_goodSet hmass hconeM hγ hc hcox
  have h1 := ae_pppLaw_goodSet_compl hmass hconeM hγ hc
  let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (gmc γ f), hker⟩
  haveI : IsMarkovKernel κ := ⟨hprob⟩
  have hin : Measurable fun f : DistRd d => ∫⁻ N', rootWeight γ (f, N') ∂(pppLaw (gmc γ f)) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) (measurable_rootWeight hgmcα)
  calc ∫⁻ ω, jumpWeight (rootState γ h N ω) ∂P = ∫⁻ ω, rootWeight γ (h ω, N ω) ∂P :=
        lintegral_congr_ae (hgood.mono fun ω hω => jumpWeight_rootState_eq hd hω)
    _ = ∫⁻ ω, ∫⁻ N', rootWeight γ (h ω, N') ∂(pppLaw (gmc γ (h ω))) ∂P :=
        hcox.lintegral_eq hh hker hprob (measurable_rootWeight hgmcα)
    _ = ∫⁻ f, ∫⁻ N', rootWeight γ (f, N') ∂(pppLaw (gmc γ f)) ∂(P.map h) := (lintegral_map hin hh).symm
    _ = normalizer d γ (P.map h) := by
        rw [normalizer]
        refine lintegral_congr_ae ?_
        have hset : MeasurableSet {f : DistRd d | pppLaw (gmc γ f) (goodSet d)ᶜ = 0} :=
          (Measure.measurable_coe measurableSet_goodSet.compl).comp hker (measurableSet_singleton 0)
        filter_upwards [(ae_map_iff hh.aemeasurable hset).2 h1] with f hf
        refine lintegral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hf] with N' hN'
        have : N' ∈ goodSet d := by simpa using hN'
        exact (rootRatio_eq_rootWeight hd f this).symm

/-! ### Finiteness of the speed ratios and the clock events -/

lemma speedRatio_ne_top_of_good (hd : 1 ≤ d) {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) {v : Euc d} (hv : v ∈ nuclei N₀)
    {ν : Measure (Euc d)} (hν : ∀ R : ℕ, ν (Metric.closedBall 0 (R : ℝ)) ≠ ⊤) : speedRatio ν (nuclei N₀) v ≠ ⊤ := by
  have hgood := isGoodNuclei_of_mem_goodSet hd hN₀
  obtain ⟨R, hR⟩ := (hgood.bounded_cell v hv).subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hcell : ν (voronoiCell (nuclei N₀) v) ≠ ⊤ :=
    ne_top_of_le_ne_top (hν n) (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn)))
  exact ENNReal.div_ne_top hcell (hgood.pi_ne_zero v hv)

lemma speedObs_ne_top (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) : speedObs s ≠ ⊤ := by
  simp only [speedObs, hs, ↓reduceIte]
  exact speedRatio_ne_top_of_good hd hs.1 hs.2.1 hs.2.2

lemma measurable_clockSum (n : ℕ) : Measurable fun p : (ℕ → ℝ≥0∞) × (ℕ → ℝ) => clockSum p n := by
  unfold clockSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply j).comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))

lemma measurableSet_clockDeviation (Z : ℝ≥0∞) (n : ℕ) (η : ℝ) : MeasurableSet (clockDeviation Z n η) := by
  unfold clockDeviation
  exact measurableSet_le measurable_const
    ((((measurable_clockSum n).ennreal_toReal).div_const _).sub_const _).abs

/-- The clock sum in real form, when the speed ratios are finite and the marks nonnegative. -/
lemma toReal_clockSum {g : ℕ → ℝ≥0∞} {e : ℕ → ℝ} (hg : ∀ j, g j ≠ ⊤) (he : ∀ j, 0 ≤ e j) (n : ℕ) :
    (clockSum (g, e) n).toReal = ∑ j ∈ Finset.range n, (g j).toReal * e j := by
  unfold clockSum
  rw [ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (hg j) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (he j)]

end Field

/-! ### The clock law of block J as an event of the annealed walk -/

section Event

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)}

/-- The empirical clock `n⁻¹ ∑_{j<n} g(V_j) E_j` along the annealed walk with marks. -/
noncomputable def empClock (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (n : ℕ)
    (z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (speedObs (envState γ h N j z.1)).toReal * z.2 j

lemma measurable_empClock (hd : 1 ≤ d) (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N) (n : ℕ) :
    Measurable (empClock γ h N n) := by
  unfold empClock
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  exact (((measurable_speedObs hd).comp (measurable_envState hh hgmc hN j)).comp measurable_fst).ennreal_toReal.mul
    ((measurable_pi_apply j).comp measurable_snd)

lemma ae_marks_nonneg : ∀ᵐ e ∂(marksLaw (expMeasure 1)), ∀ j, 0 ≤ e j := by
  refine ae_all_iff.2 fun j => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) j).quasiMeasurePreserving.ae
    ae_nonneg_expMeasure

/-- **The clock law of block J is an event of the annealed walk with marks** (at unit intensity, no change of measure). -/
lemma lintegral_clockLaw_eq (hd : 1 ≤ d) (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d) (Z : ℝ≥0∞) (n : ℕ) (η : ℝ) :
    ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N ω)) (clockDeviation Z n η) ∂P =
      ((annealed hd P N hN).prod (marksLaw (expMeasure 1))) {z | η ≤ |empClock γ h N n z - 1 / Z.toReal|} := by
  have hE : MeasurableSet {z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ) | η ≤ |empClock γ h N n z - 1 / Z.toReal|} :=
    measurableSet_le measurable_const ((measurable_empClock hd hh hgmc hN n).sub_const _).abs
  have hD := measurableSet_clockDeviation Z n η
  rw [Measure.prod_apply hE, annealed, Measure.lintegral_compProd (measurable_measure_prodMk_left hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  rw [walkOf_of_good hd hN hω, clockLaw, Measure.prod_apply hD]
  have hae := ae_good_of_good hd (γ := γ) (f := h ω) hω
  have hsq : speedSeq (gmc (alpha d γ) (h ω)) (nuclei (N ω)) =ᵐ[walkTrajLaw (nuclei (N ω))]
      fun x j => speedF (gmc (alpha d γ) (h ω)) (N ω) (x j) := by
    filter_upwards [hae] with x hx
    funext j
    exact speedRatio_eq_speedF hd hω (fun R => gmc_closedBall_ne_top _ (h ω) R) (hx.2 j).2.1
  have hsqm : AEMeasurable (speedSeq (gmc (alpha d γ) (h ω)) (nuclei (N ω))) (walkTrajLaw (nuclei (N ω))) := by
    refine (Measurable.aemeasurable ?_).congr hsq.symm
    exact measurable_pi_iff.2 fun j => measurable_speedF measurable_const measurable_const (measurable_pi_apply j)
  rw [lintegral_map' (measurable_measure_prodMk_left hD).aemeasurable hsqm]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  refine measure_congr ?_
  filter_upwards [ae_marks_nonneg] with e he
  have hgj : ∀ j, speedSeq (gmc (alpha d γ) (h ω)) (nuclei (N ω)) x j ≠ ⊤ := fun j =>
    speedRatio_ne_top_of_good hd hω (hx.2 j).2.1 (fun R => gmc_closedBall_ne_top _ (h ω) R)
  have hobs : ∀ j, (speedObs (envState γ h N j (ω, x))).toReal =
      (speedSeq (gmc (alpha d γ) (h ω)) (nuclei (N ω)) x j).toReal := by
    intro j
    have hg : envState γ h N j (ω, x) ∈ goodState d := hx.2 j
    simp only [speedObs, hg, ↓reduceIte]
    rfl
  refine propext ?_
  change η ≤ |(clockSum (speedSeq _ _ x, e) n).toReal / n - 1 / Z.toReal| ↔ η ≤ |empClock γ h N n ((ω, x), e) - 1 / Z.toReal|
  rw [toReal_clockSum hgj he n, empClock]
  simp only [hobs]
  rw [div_eq_inv_mul]

end Event

/-! ### Lemma 7.1 and `ClockLawInput` -/

/-- **T6 Lemma 7.1 in probability under `Q_cell` (Remark 7.4.a(b)), i.e. `ClockLawInput`**, from T5 Propositions 6.3
(`JumpStationaryInput`) and 6.6(a) (`JumpErgodicInput`), with the field inputs. -/
theorem clockLawInput_of_jump (hgmcI : GMCInput) (hmass : MassBoundsInput) (hconeM : ConeMassInput)
    (hpois : PoissonInput) (hnorm : NormalizerInput) (hS : JumpStationaryInput) (hH : JumpErgodicInput) :
    ClockLawInput := by
  intro d γ hγ Ω mΩ P hP h hc N hcox η hη
  have hd := one_le_of_inRange hγ
  have hh : Measurable h := hc.measurable
  have hgmc := hgmcI.measurable_gmc d (alpha d γ)
  have hN : Measurable N := hcox.measurable
  have hgood := ae_mem_goodSet hmass hconeM hγ hc hcox
  set Z := normalizer d γ (P.map h) with hZdef
  obtain ⟨hZ0', hZt'⟩ := hnorm d γ hγ Ω mΩ P hP h hc
  have hZ0 : Z ≠ 0 := hZ0'.ne'
  have hZt : Z ≠ ⊤ := hZt'.ne
  have hZ := lintegral_jumpWeight_eq_normalizer hgmcI hpois hmass hconeM hγ hc hcox
  have hinv := hS d γ hγ Ω mΩ P hP h hc N hcox
  have hharm := hH d γ hγ Ω mΩ P hP h hc N hcox
  have hchain := isStationaryChain_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt hinv
  have hPj := isProbabilityMeasure_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt
  have hQj := isProbabilityMeasure_jumpLaw hd hh hgmc hN hgood hZ hZ0 hZt
  -- the jump weight is finite at the root, almost surely
  have hjwm : Measurable fun ω => jumpWeight (rootState γ h N ω) :=
    (measurable_jumpWeight hd).comp (measurable_rootState hh hgmc hN)
  have hjwlt : ∀ᵐ ω ∂P, jumpWeight (rootState γ h N ω) < ⊤ := ae_lt_top hjwm (by rw [hZ]; exact hZt)
  have hroot : ∀ ω, N ω ∈ goodSet d → rootState γ h N ω ∈ goodState d := fun ω hω =>
    ⟨hω, (enum_spec hd hω 0).1, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
  -- `E_{Q_jump} g = 1/Z`: the jump bias cancels
  set g : WClass d → ℝ := fun c => (speedObs (c : WState d)).toReal with hgdef
  have hsm := measurable_speedObs_class hd
  have hg : Measurable g := hsm.ennreal_toReal
  have hg0 : 0 ≤ g := fun c => ENNReal.toReal_nonneg
  have hlint : ∫⁻ c, speedObs (c : WState d) ∂(jumpLaw γ P h N) = Z⁻¹ := by
    have hdens : Measurable fun c : WClass d => jumpWeight (c : WState d) / Z := (measurable_jumpWeight_class hd).div_const _
    have hrc : Measurable fun ω => toClass (rootState γ h N ω) := measurable_toClass.comp (measurable_rootState hh hgmc hN)
    rw [jumpLaw, lintegral_withDensity_eq_lintegral_mul _ hdens hsm, cellLaw, lintegral_map (hdens.mul hsm) hrc]
    have : ∀ᵐ ω ∂P, ((fun c : WClass d => jumpWeight (c : WState d) / Z) * fun c : WClass d => speedObs (c : WState d))
        (toClass (rootState γ h N ω)) = Z⁻¹ := by
      filter_upwards [hgood, hjwlt] with ω hω hlt
      have hg' := hroot ω hω
      show jumpWeight (rootState γ h N ω) / Z * speedObs (rootState γ h N ω) = Z⁻¹
      have hs : speedObs (rootState γ h N ω) ≠ ⊤ := speedObs_ne_top hd hg'
      have hjw : jumpWeight (rootState γ h N ω) = (speedObs (rootState γ h N ω))⁻¹ := by
        simp only [jumpWeight, speedObs, hg', ↓reduceIte]
      rw [hjw] at hlt ⊢
      have hs0 : speedObs (rootState γ h N ω) ≠ 0 := by
        intro h0; rw [h0, ENNReal.inv_zero] at hlt; exact lt_irrefl _ hlt
      rw [div_eq_mul_inv, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hs0 hs, one_mul]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  have hlint_ne : ∫⁻ c, speedObs (c : WState d) ∂(jumpLaw γ P h N) ≠ ⊤ := by
    rw [hlint]; exact ENNReal.inv_ne_top.2 hZ0
  have hgi : Integrable g (jumpLaw γ P h N) := integrable_toReal_of_lintegral_ne_top hsm.aemeasurable hlint_ne
  have hgint : ∫ c, g c ∂(jumpLaw γ P h N) = 1 / Z.toReal := by
    rw [integral_toReal hsm.aemeasurable (ae_lt_top hsm hlint_ne), hlint, ENNReal.toReal_inv, one_div]
  -- `L¹` under `Q_jump` with the marks, then in probability
  have hL1 := hchain.tendsto_integral_abs_avg_marks hinv hharm ae_nonneg_expMeasure integral_id_expMeasure
    memLp_id_expMeasure hg hg0 hgi
  set R := marksLaw (expMeasure 1) with hRdef
  have hX : ∀ n : ℕ, Integrable (fun z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ) =>
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (envAt γ h N j z.1) * z.2 j - ∫ c, g c ∂(jumpLaw γ P h N))
      ((jumpAnnealed hd γ P h N hN).prod R) := by
    intro n
    refine ((integrable_finsetSum _ fun j _ => ?_).const_mul _).sub (integrable_const _)
    exact (hchain.integrable_comp hgi j).mul_prod ((memLp_mark memLp_id_expMeasure j).integrable (by norm_num))
  have hprob := tendsto_measure_le_abs_of_tendsto_integral hX hL1 hη
  have hsets : ∀ n : ℕ, {z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ) | η ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      g (envAt γ h N j z.1) * z.2 j - ∫ c, g c ∂(jumpLaw γ P h N)|} =
      {z | η ≤ |empClock γ h N n z - 1 / Z.toReal|} := by
    intro n
    rw [hgint]
    rfl
  simp_rw [hsets] at hprob
  -- the transfer from `Q_jump` to `Q_cell`
  have hD : Measurable fun z : Ω × (ℕ → Euc d) => jumpWeight (envState γ h N 0 z) / Z :=
    ((measurable_jumpWeight hd).comp (measurable_envState hh hgmc hN 0)).div_const _
  have hprod : (jumpAnnealed hd γ P h N hN).prod R =
      ((annealed hd P N hN).prod R).withDensity (fun z => jumpWeight (envState γ h N 0 z.1) / Z) := by
    rw [jumpAnnealed, prod_withDensity_left hD]
  have hDpos : ∀ᵐ z ∂((annealed hd P N hN).prod R), 0 < jumpWeight (envState γ h N 0 z.1) / Z := by
    have h1 : ∀ᵐ z1 ∂(annealed hd P N hN), 0 < jumpWeight (envState γ h N 0 z1) / Z := by
      rw [annealed]
      refine Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_const hD) ?_
      filter_upwards [hgood] with ω hω
      filter_upwards [ae_envState_zero hd hN (γ := γ) (h := h) hω] with x hx
      rw [hx]
      have hg' := hroot ω hω
      have hs : speedObs (rootState γ h N ω) ≠ ⊤ := speedObs_ne_top hd hg'
      rw [ENNReal.div_pos_iff]
      refine ⟨?_, hZt⟩
      have hjw : jumpWeight (rootState γ h N ω) = (speedObs (rootState γ h N ω))⁻¹ := by
        simp only [jumpWeight, speedObs, hg', ↓reduceIte]
      rw [hjw]
      exact ENNReal.inv_ne_zero.2 hs
    have hmapfst : ((annealed hd P N hN).prod R).map Prod.fst = annealed hd P N hN := by
      rw [Measure.map_fst_prod]; simp
    rw [← hmapfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hA : ∀ n : ℕ, MeasurableSet {z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ) | η ≤ |empClock γ h N n z - 1 / Z.toReal|} :=
    fun n => measurableSet_le measurable_const ((measurable_empClock hd hh hgmc hN n).sub_const _).abs
  haveI : IsProbabilityMeasure (annealed hd P N hN) := by unfold annealed; infer_instance
  have hD1 : Measurable fun z : (Ω × (ℕ → Euc d)) × (ℕ → ℝ) => jumpWeight (envState γ h N 0 z.1) / Z :=
    hD.comp measurable_fst
  have htr := tendsto_measure_of_withDensity (Q := (annealed hd P N hN).prod R)
    (D := fun z => jumpWeight (envState γ h N 0 z.1) / Z) hD1 hDpos hA (by rw [← hprod]; exact hprob)
  refine htr.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact (lintegral_clockLaw_eq hd hh hgmc hN hgood Z n η).symm


end GMCTilings.Environment
