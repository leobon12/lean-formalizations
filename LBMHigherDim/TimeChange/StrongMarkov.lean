import LBMHigherDim.TimeChange.Filtration

/-!
# The strong Markov property of the time-changed process, integrated form (blueprint L2A, Lemma L2A.1a(c))

Under Hypothesis L2A.1 (prototype form: `2 ≤ d`, `IsKatoPB ν`, `P_x`-a.s. strict increase and divergence of `pcafClock ν`
for every `x`):

* Step 1 (`isStoppingTime_tcStop`, `measurableSet_tcStop_of`): for a `𝒢`-stopping time `S`, `T = C_S` is an
  `𝓕⁺`-stopping time and `𝒢_S ∩ {S < ∞} ⊆ 𝓕⁺_T`;
* Step 2 (`coordShift_tcPath_eq`): on `Λ*`, `X_{S+·} = X ∘ θ_T` and `X_S = B_T`;
* Step 3 (`hasStrongMarkovTCIntegrated'`): **Lemma L2A.1a(c)**, the prototype's `HasStrongMarkovTCIntegrated ν`, from the
  strong Markov property of Brownian motion at `𝓕⁺`-stopping times (LBM-BM's `setLIntegral_bm_strongMarkov`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-! ### Step 1: `T = C_S` is an `𝓕⁺`-stopping time -/

variable (ν) in
/-- `T = C_S = inf{s : F_s > S}` (`= ∞` on `{S = ∞}`). -/
noncomputable def tcStop (S : BrownianPath d → ℝ≥0∞) (ω : BrownianPath d) : ℝ≥0∞ :=
  invClockAt (pcafClock ν) ω (S ω)

/-- For `E ∈ 𝒢_S` (Mathlib's `IsStoppingTime.measurableSpace`), `E ∩ {S < q} ∈ 𝒢_q`. -/
theorem measurableSet_inter_lt_of_stop {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S)
    {E : Set (BrownianPath d)} (hE : MeasurableSet[hS.measurableSpace] E) (q : ℝ≥0) :
    MeasurableSet[tcFiltration ν q] (E ∩ {ω | S ω < q}) := by
  have h2 : MeasurableSet[hS.measurableSpace] (E ∩ {ω | S ω < q}) := hE.inter (hS.measurableSet_lt' q)
  have h3 := h2.2 q
  convert h3 using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hE, hlt⟩; exact ⟨⟨hE, hlt⟩, hlt.le⟩
  · rintro ⟨⟨hE, hlt⟩, -⟩; exact ⟨hE, hlt⟩

/-- For `E` with `E ∩ {C_q < u}`-cuts: `E' ∈ 𝒢_q` implies `E' ∩ {C_q < u} ∈ 𝓕⁺_u`. -/
theorem measurableSet_inter_invClock_lt {q u : ℝ≥0} {E : Set (BrownianPath d)}
    (hE : MeasurableSet[tcFiltration ν q] E) :
    MeasurableSet[pathSigmaPlus d u] (E ∩ {ω | invClock (pcafClock ν) ω q < u}) := by
  have hτ := isStoppingTime_invClock_pcafClock ν q
  have hE' : MeasurableSet[hτ.measurableSpace] E := hE
  have h2 : MeasurableSet[hτ.measurableSpace] (E ∩ {ω | invClock (pcafClock ν) ω q < u}) :=
    hE'.inter (hτ.measurableSet_lt' u)
  have h3 := h2.2 u
  rw [← pathFiltPlus_apply]
  convert h3 using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hE, hlt⟩; exact ⟨⟨hE, hlt⟩, hlt.le⟩
  · rintro ⟨⟨hE, hlt⟩, -⟩; exact ⟨hE, hlt⟩

/-- Step 1: `E ∩ {T < u} ∈ 𝓕⁺_u` for `E ∈ 𝒢_S`. -/
theorem measurableSet_inter_tcStop_lt {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S)
    {E : Set (BrownianPath d)} (hE : MeasurableSet[hS.measurableSpace] E) (u : ℝ≥0) :
    MeasurableSet[pathSigmaPlus d u] (E ∩ {ω | tcStop ν S ω < u}) := by
  have e : E ∩ {ω | tcStop ν S ω < u} = ⋃ q : ℚ, (E ∩ {ω | S ω < (q : ℝ).toNNReal}) ∩
      {ω | invClock (pcafClock ν) ω (q : ℝ).toNNReal < u} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, tcStop]
    constructor
    · rintro ⟨hE, hT⟩
      obtain ⟨s, hSs, hsu⟩ := (invClockAt_lt_iff _ ω _ _).1 hT
      obtain ⟨q, -, hSq, hqs⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hSs
      exact ⟨q, ⟨hE, hSq⟩, (invClock_le_of_lt _ hqs).trans_lt hsu⟩
    · rintro ⟨q, ⟨hE, hSq⟩, hC⟩
      refine ⟨hE, ?_⟩
      obtain ⟨s, hqs, hsu⟩ := (invClock_lt_iff _ ω _ _).1 hC
      exact (invClockAt_lt_iff _ ω _ _).2 ⟨s, hSq.trans hqs, hsu⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => measurableSet_inter_invClock_lt (measurableSet_inter_lt_of_stop hS hE _)

theorem isStoppingTime_tcStop {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    IsStoppingTime (pathFiltPlus d) (tcStop ν S) := by
  rw [isStoppingTime_pathFiltPlus_iff]
  intro u
  have h := measurableSet_inter_le_of_lt (E := univ) (T := tcStop ν S)
    (fun v _ => measurableSet_inter_tcStop_lt hS MeasurableSet.univ v) u
  rwa [univ_inter] at h

/-- Step 1: `𝒢_S ⊆ 𝓕⁺_T`. -/
theorem measurableSet_tcStop_of {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S)
    {E : Set (BrownianPath d)} (hE : MeasurableSet[hS.measurableSpace] E) :
    MeasurableSet[(isStoppingTime_tcStop hS).measurableSpace] E := by
  rw [measurableSet_of_pathFiltPlus]
  exact ⟨hS.measurableSpace_le _ hE, measurableSet_inter_le_of_lt fun v _ => measurableSet_inter_tcStop_lt hS hE v⟩

/-! ### Step 2: the shift identity on `Λ*` -/

/-- Additivity of the inverse clock on `Λ*`: `C_{s+t}(ω) = C_s(ω) + C_t(θ_{C_s} ω)`. -/
theorem invClock_add_of_mem {ω : BrownianPath d} (hω : ω ∈ tcGoodSet ν) (s t : ℝ≥0) :
    invClock (pcafClock ν) ω (s + t) = invClock (pcafClock ν) ω s +
      invClock (pcafClock ν) (shiftPath (invClock (pcafClock ν) ω s).toNNReal ω) t := by
  set T : ℝ≥0 := (invClock (pcafClock ν) ω s).toNNReal with hT
  have hω' : shiftPath T ω ∈ tcGoodSet ν := shiftPath_mem_tcGoodSet hω T
  have hF := isFullClock_clock_of_mem hω
  have hF' := isFullClock_clock_of_mem hω'
  have hTs : T = hF.inv.symm s := by rw [hT, invClock_eq_of_mem hω, ENNReal.toNNReal_coe]
  have h1 : invClock (pcafClock ν) ω s = (T : ℝ≥0∞) := by
    rw [hT, ENNReal.coe_toNNReal (invClock_ne_top_of_mem hω s)]
  rw [invClock_eq_of_mem hω' t, h1, invClock_eq_of_mem hω (s + t), ← ENNReal.coe_add, ENNReal.coe_inj]
  have hcT : clock ν ω T = s := by rw [hTs, hF.apply_symm]
  have hadd := hω.1.clock_add T (hF'.inv.symm t)
  rw [hF'.apply_symm, hcT] at hadd
  rw [← hadd, hF.symm_apply]

/-- Step 2: on `Λ*`, `X_{s+·} = X ∘ θ_T` with `T = C_s`. -/
theorem coordShift_tcPath_eq {ω : BrownianPath d} (hω : ω ∈ tcGoodSet ν) (s : ℝ≥0) :
    coordShift s (tcPath ν ω) = tcPath ν (shiftPath (invClock (pcafClock ν) ω s).toNNReal ω) := by
  set T : ℝ≥0 := (invClock (pcafClock ν) ω s).toNNReal with hT
  have hω' : shiftPath T ω ∈ tcGoodSet ν := shiftPath_mem_tcGoodSet hω T
  refine PathSpace.ext (ContinuousMap.ext fun t => ?_)
  change (tcPath ν ω).path (s + t) = _
  rw [tcPath_path_apply_of_mem hω, tcPath_path_apply_of_mem hω', invClock_add_of_mem hω]
  change ω _ = ω (T + _)
  congr 1
  rw [ENNReal.toNNReal_add (invClock_ne_top_of_mem hω s) (invClock_ne_top_of_mem hω' t)]

/-! ### Step 3: the integrated strong Markov property -/

/-- `E ∩ {S < ∞}` is in Mathlib's `𝒢_S` for `E` in the prototype's `𝒢_S`. -/
theorem measurableSet_inter_lt_top_stop {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S)
    {E : Set (BrownianPath d)} (hE : ∀ t : ℝ≥0, IsTimeChangeEvent (pcafClock ν) t (E ∩ {b | S b ≤ t})) :
    MeasurableSet[hS.measurableSpace] (E ∩ {b | S b < ⊤}) := by
  have hEt : ∀ t : ℝ≥0, MeasurableSet[tcFiltration ν t] (E ∩ {b | S b ≤ t}) :=
    fun t => (measurableSet_tcFiltration_iff t _).2 (hE t)
  refine ⟨?_, fun t => ?_⟩
  · have e : E ∩ {b | S b < ⊤} = ⋃ n : ℕ, E ∩ {b | S b ≤ ((n : ℝ≥0) : ℝ≥0∞)} := by
      ext b
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hE, hlt⟩
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
        exact ⟨n, hE, by rw [ENNReal.coe_natCast]; exact hn.le⟩
      · rintro ⟨n, hE, hle⟩
        exact ⟨hE, hle.trans_lt ENNReal.coe_lt_top⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => le_iSup (fun t => tcFiltration ν t) (n : ℝ≥0) _ (hEt n)
  · convert hEt t using 1
    ext b
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hE, -⟩, hle⟩; exact ⟨hE, hle⟩
    · rintro ⟨hE, hle⟩; exact ⟨⟨hE, hle.trans_lt ENNReal.coe_lt_top⟩, hle⟩

/-- The pointwise content of Steps 1–2 on `Λ* ∩ {S < ∞}`. -/
theorem tcStop_facts_of_mem {S : BrownianPath d → ℝ≥0∞} {b : BrownianPath d} (hb : b ∈ tcGoodSet ν)
    (hSb : S b < ⊤) : tcStop ν S b < ⊤ ∧
      coordShift (S b).toNNReal (GMCTilings.lbmPath ν b) = tcPath ν (shiftPath (tcStop ν S b).toNNReal b) ∧
      (GMCTilings.lbmPath ν b).path (S b).toNNReal = b (tcStop ν S b).toNNReal := by
  have hTS : tcStop ν S b = invClock (pcafClock ν) b (S b).toNNReal := by
    rw [tcStop, invClockAt_eq, ite_eq_right_iff.2 (fun h => absurd h hSb.ne)]
  rw [hTS, lbmPath_eq_tcPath_of_mem hb]
  exact ⟨(invClock_ne_top_of_mem hb _).lt_top, coordShift_tcPath_eq hb _, tcPath_path_apply_of_mem hb _⟩

omit [IsLocallyFiniteMeasure ν] in
/-- **Lemma L2A.1a(c)** (prototype `HasStrongMarkovTCIntegrated`): under Hypothesis L2A.1, for every `𝒢`-stopping time `S`,
`E ∈ 𝒢_S`, `x` and Borel `Ψ ≥ 0`: `E_x[Ψ(X_{S+·}); E ∩ {S < ∞}] = E_x[E_{X_S}[Ψ(X)]; E ∩ {S < ∞}]`. -/
theorem hasStrongMarkovTCIntegrated' (hd : 2 ≤ d) (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) :
    HasStrongMarkovTCIntegrated ν := by
  have := hν.1
  intro x S hS E _ hE Ψ hΨ
  have hS' : IsStoppingTime (tcFiltration ν) S := isStoppingTime_tcFiltration_iff.2 hS
  have hE' := measurableSet_inter_lt_top_stop hS' hE
  have hT := isStoppingTime_tcStop hS'
  have hE'T := measurableSet_tcStop_of hS' hE'
  have hE'm : MeasurableSet (E ∩ {b | S b < ⊤}) := hS'.measurableSpace_le _ hE'
  have hTm : Measurable (tcStop ν S) := hT.measurable'
  have hA : MeasurableSet (E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤}) :=
    hE'm.inter (measurableSet_lt hTm measurable_const)
  have hSM := setLIntegral_bm_strongMarkov x hT hE'T (hΨ.comp (measurable_tcPath (ν := ν)))
  have hgood := ae_mem_tcGoodSet hd hν hinc x
  have hset : E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤} =ᵐ[bm x] E ∩ {b | S b < ⊤} := by
    filter_upwards [hgood] with b hb
    simp only [eq_iff_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h, -⟩; exact h
    · rintro ⟨hE, hSb⟩; exact ⟨⟨hE, hSb⟩, (tcStop_facts_of_mem hb hSb).1⟩
  rw [← setLIntegral_congr hset, ← setLIntegral_congr hset]
  have hL : ∫⁻ b in E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤},
      Ψ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b)) ∂(bm x) =
      ∫⁻ b in E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤},
        (Ψ ∘ tcPath ν) (shiftPath (tcStop ν S b).toNNReal b) ∂(bm x) := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hgood] with b hb hbA
    rw [Function.comp_apply, (tcStop_facts_of_mem hb hbA.1.2).2.1]
  have hR : ∫⁻ b in E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤},
      ∫⁻ p, Ψ p ∂(lbmLawFrom ν ((GMCTilings.lbmPath ν b).path (S b).toNNReal)) ∂(bm x) =
      ∫⁻ b in E ∩ {b | S b < ⊤} ∩ {b | tcStop ν S b < ⊤},
        ∫⁻ ω', (Ψ ∘ tcPath ν) ω' ∂(bm (b (tcStop ν S b).toNNReal)) ∂(bm x) := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hgood] with b hb hbA
    rw [(tcStop_facts_of_mem hb hbA.1.2).2.2, lbmLawFrom_eq_tcKernel hd hν hinc, tcKernel_apply,
      lintegral_map hΨ (measurable_tcPath (ν := ν))]
    rfl
  rw [hL, hR, hSM]

end LBMHigherDim
