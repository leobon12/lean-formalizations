import LBMHigherDim.TimeChange.Conditional

/-!
# The strong Markov property of the law family on the canonical path space (target (a7)(ii′); `isStoppingTime` pull-back)

The prototype's `isStrongMarkovFamily_of_tc` (ruling L19 (1), S-1): under Hypothesis L2A.1, `x ↦ lbmLawFrom ν x` is a
strong Markov family for optional times `τ` of the canonical filtration and events `A ∈ 𝓕_{τ+}`.

`X = tcPath ν` is `𝒢`-adapted only up to `P_x`-null sets (ruling L26), so `τ ∘ X` need not be a `𝒢`-stopping time. It is
replaced by `S'' = inf{q ∈ ℚ : Y|_{[0,q]} ∈ G_q}` (`{τ < q} = {p|_{[0,q]} ∈ G_q}`), built from the `𝒢`-progressive
`Y = tcY ν` (`Filtration.lean`): `S''` is a `𝒢`-optional time, hence a `𝒢`-stopping time (`𝒢` is right-continuous), and
`S'' = τ ∘ X` on `Λ*`. The event is replaced by `E'' = {∃ q > S'', ∀ r ∈ (S'', q], Y|_{[0,r]} ∈ H_r}`
(`A ∩ {τ < r} = {p|_{[0,r]} ∈ H_r}`), which lies in `𝒢_{S''}` and equals `X⁻¹(A) ∩ {τ ∘ X < ∞}` on `Λ*`. The integrated
strong Markov property (`hasStrongMarkovTCIntegrated'`) at `(S'', E'')` is then transported to the canonical space.

* `measurable_coordShift_of`, `measurable_path_eval_of`: measurability of `p ↦ θ_{T p} p` and `p ↦ p(T p)`;
* `measurableSet_inter_le_of_lt_of_rc`: `E ∩ {T ≤ t}` from `E ∩ {T < u}` for a right-continuous filtration;
* `isStrongMarkovFamily_of_tc'`: the prototype lemma, proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-! ### General measurability facts on the path space -/

theorem measurable_pathSpace_uncurry :
    Measurable (Function.uncurry fun (r : ℝ≥0) (p : PathSpace d) => p.path r) :=
  measurable_uncurry_of_continuous_of_measurable (fun p => p.path.continuous) fun r => PathSpace.measurable_eval r

/-- `a ↦ g(a)(T a)` is measurable. -/
theorem measurable_path_eval_of {α : Type*} [MeasurableSpace α] {g : α → PathSpace d} (hg : Measurable g)
    {T : α → ℝ≥0} (hT : Measurable T) : Measurable fun a => (g a).path (T a) := by
  have e : (fun a => (g a).path (T a)) =
      Function.uncurry (fun (r : ℝ≥0) (p : PathSpace d) => p.path r) ∘ fun a => (T a, g a) := by
    funext a; simp only [Function.comp_apply, Function.uncurry_apply_pair]
  rw [e]
  exact measurable_pathSpace_uncurry.comp (hT.prodMk hg)

/-- `a ↦ θ_{T a} g(a)` is measurable. -/
theorem measurable_coordShift_of {α : Type*} [MeasurableSpace α] {g : α → PathSpace d} (hg : Measurable g)
    {T : α → ℝ≥0} (hT : Measurable T) : Measurable fun a => coordShift (T a) (g a) := by
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  simp only [coordShift_path_apply]
  exact measurable_path_eval_of hg (hT.add_const t)

theorem coordSigma_le (t : ℝ≥0) : coordSigma d t ≤ (inferInstance : MeasurableSpace (PathSpace d)) := by
  rw [coordSigma, ← measurable_iff_comap_le]
  exact measurable_pi_iff.2 fun s => PathSpace.measurable_eval s

/-- `τ` with `{τ < t} ∈ 𝓕⁰_t` for all `t` is measurable. -/
theorem measurable_of_coordSigma_lt {τ : PathSpace d → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[coordSigma d t] {p | τ p < t}) : Measurable τ := by
  refine measurable_of_Iio fun a => ?_
  induction a using ENNReal.recTopCoe with
  | top =>
    have e : τ ⁻¹' Iio ⊤ = ⋃ n : ℕ, {p | τ p < ((n : ℝ≥0) : ℝ≥0∞)} := by
      ext p
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
        exact ⟨n, by rw [ENNReal.coe_natCast]; exact hn⟩
      · rintro ⟨n, hn⟩; exact hn.trans ENNReal.coe_lt_top
    rw [e]
    exact MeasurableSet.iUnion fun n => coordSigma_le _ _ (hτ n)
  | coe a => exact coordSigma_le a _ (hτ a)

/-! ### Right-continuous filtrations on `ℝ≥0` -/

/-- For a right-continuous filtration: `E ∩ {T < u} ∈ 𝓕_u` for all `u > 0` implies `E ∩ {T ≤ t} ∈ 𝓕_t`. -/
theorem measurableSet_inter_le_of_lt_of_rc {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    [f.IsRightContinuous] {T : Ω → ℝ≥0∞} {E : Set Ω}
    (h : ∀ u : ℝ≥0, 0 < u → MeasurableSet[f u] (E ∩ {ω | T ω < u})) (t : ℝ≥0) :
    MeasurableSet[f t] (E ∩ {ω | T ω ≤ t}) := by
  refine Filtration.IsRightContinuous.measurableSet ?_
  rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax t)]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro v hv
  set w : ℕ → ℝ≥0 := fun n => t + (v - t) * (1 / 2) ^ (n + 1) with hw
  have hvt : 0 < v - t := tsub_pos_of_lt hv
  have hw_gt : ∀ n, t < w n := fun n => lt_add_of_pos_right _ (mul_pos hvt (pow_pos (by norm_num) _))
  have hw_lt : ∀ n, w n < v := by
    intro n
    have h1 : (v - t) * (1 / 2) ^ (n + 1) < v - t :=
      mul_lt_of_lt_one_right hvt (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    calc w n = t + (v - t) * (1 / 2) ^ (n + 1) := rfl
      _ < t + (v - t) := by gcongr
      _ = v := add_tsub_cancel_of_le hv.le
  have e : E ∩ {ω | T ω ≤ t} = ⋂ n : ℕ, E ∩ {ω | T ω < w n} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨hE, hT⟩ n
      exact ⟨hE, hT.trans_lt (ENNReal.coe_lt_coe.2 (hw_gt n))⟩
    · intro hn
      exact ⟨(hn 0).1, ge_of_tendsto' (tendsto_add_mul_half_pow t (v - t)) fun n => (hn n).2.le⟩
  rw [e]
  exact MeasurableSet.iInter fun n => f.mono (hw_lt n).le _ (h (w n) ((zero_le).trans_lt (hw_gt n)))

/-- `⨅ {q' : q ∈ ℚ, a < q'} = a` (`q' = q.toNNReal`). -/
theorem iInf_rat_gt (a : ℝ≥0∞) :
    ⨅ (q : ℚ) (_ : a < (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞)), (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) = a := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf₂ fun q hq => hq.le)
  obtain ⟨q, -, haq, hqc⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
  exact (iInf₂_le q haq).trans hqc.le

/-! ### Pulling canonical events back through `Y` -/

section Pullback

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

variable (ν) in
/-- `Y|_{[0,t]}`. -/
noncomputable def tcYRestr (t : ℝ≥0) (b : BrownianPath d) : Iic t → Euc d := fun s => tcY ν s b

omit [IsLocallyFiniteMeasure ν] in
theorem measurable_pi_of' {α ι X : Type*} [MeasurableSpace X] (m : MeasurableSpace α) {f : α → ι → X}
    (hf : ∀ i, Measurable[m] fun a => f a i) : Measurable[m] f := by
  letI := m
  exact measurable_pi_iff.2 hf

theorem measurable_tcYRestr (t : ℝ≥0) : Measurable[tcFiltration ν t] (tcYRestr ν t) :=
  measurable_pi_of' _ fun s => (measurable_tcY (ν := ν) s).mono ((tcFiltration ν).mono s.2) le_rfl

/-- An event of `𝓕⁰_t` of the canonical path, pulled back through `Y`: an event of `𝒢_t` that agrees with `X⁻¹(B)` on
`Λ*`. -/
theorem exists_pullback {t : ℝ≥0} {B : Set (PathSpace d)} (hB : MeasurableSet[coordSigma d t] B) :
    ∃ D : Set (BrownianPath d), MeasurableSet[tcFiltration ν t] D ∧
      ∀ b ∈ tcGoodSet ν, (b ∈ D ↔ tcPath ν b ∈ B) := by
  obtain ⟨B', hB', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  refine ⟨tcYRestr ν t ⁻¹' B', measurable_tcYRestr t hB', fun b hb => ?_⟩
  have e : tcYRestr ν t b = fun (s : Iic t) => (tcPath ν b).path s :=
    funext fun s => tcY_eq_tcPath_of_mem hb s
  simp only [mem_preimage, e]

end Pullback

/-! ### The theorem -/

/-- `q' = q.toNNReal` for rational `q`. -/
noncomputable abbrev ratNN (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

/-- **Target (a7)(ii′)** (prototype `isStrongMarkovFamily_of_tc`): under Hypothesis L2A.1 the laws `lbmLawFrom ν x` form a
strong Markov family on the canonical path space, for optional times of the canonical filtration. -/
theorem isStrongMarkovFamily_of_tc' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤))
    (_h : HasStrongMarkovTC ν) : IsStrongMarkovFamily (lbmLawFrom ν) := by
  have := hν.1
  intro x τ hτ A hAm hA Ψ hΨ
  have hτm : Measurable τ := measurable_of_coordSigma_lt hτ
  choose B hBm hB using fun q : ℚ => exists_pullback (ν := ν) (hτ (ratNN q))
  choose D hDm hD using fun q : ℚ => exists_pullback (ν := ν) (hA (ratNN q))
  set S : BrownianPath d → ℝ≥0∞ := fun b => ⨅ (q : ℚ) (_ : b ∈ B q), ((ratNN q : ℝ≥0) : ℝ≥0∞) with hSdef
  -- (F1) `S = τ ∘ X` on `Λ*`
  have hSX : ∀ b ∈ tcGoodSet ν, S b = τ (tcPath ν b) := by
    intro b hb
    rw [hSdef, ← iInf_rat_gt (τ (tcPath ν b))]
    refine iInf_congr fun q => iInf_congr_Prop ?_ fun _ => rfl
    exact hB q b hb
  -- (F2) `{S < t} ∈ 𝒢_t`
  have hSlt : ∀ t : ℝ≥0, MeasurableSet[tcFiltration ν t] {b | S b < t} := by
    intro t
    have e : {b | S b < t} = ⋃ q : ℚ, {b | b ∈ B q ∧ ratNN q < t} := by
      ext b
      simp only [hSdef, mem_ofPred_eq, mem_iUnion, iInf_lt_iff, exists_prop, ENNReal.coe_lt_coe]
    rw [e]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : ratNN q < t
    · simp only [hq, and_true, ofPred_mem_eq]
      exact (tcFiltration ν).mono hq.le _ (hBm q)
    · simp only [hq, and_false, ofPred_false]
      exact @MeasurableSet.empty _ (tcFiltration ν t)
  have hS : IsStoppingTime (tcFiltration ν) S := isStoppingTime_tcFiltration_of_lt hSlt
  -- (F4) the event `E''`
  set P : ℚ → Set (BrownianPath d) := fun q =>
    {b | S b < ratNN q ∧ ∀ r : ℚ, S b < ratNN r → ratNN r ≤ ratNN q → b ∈ D r} with hPdef
  have hPm : ∀ q : ℚ, MeasurableSet[tcFiltration ν (ratNN q)] (P q) := by
    intro q
    have e : P q = {b | S b < ratNN q} ∩
        ⋂ r : ℚ, {b | S b < ratNN r → ratNN r ≤ ratNN q → b ∈ D r} := by
      ext b; simp only [hPdef, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine (hSlt _).inter (MeasurableSet.iInter fun r => ?_)
    by_cases hrq : ratNN r ≤ ratNN q
    · have e2 : {b | S b < ratNN r → ratNN r ≤ ratNN q → b ∈ D r} = {b | S b < ratNN r}ᶜ ∪ D r := by
        ext b; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, hrq, true_implies]; tauto
      rw [e2]
      exact (tcFiltration ν).mono hrq _ ((hSlt _).compl.union (hDm r))
    · have e2 : {b | S b < ratNN r → ratNN r ≤ ratNN q → b ∈ D r} = univ := by
        ext b; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro _ h; exact absurd h hrq
      rw [e2]
      exact @MeasurableSet.univ _ (tcFiltration ν (ratNN q))
  set E : Set (BrownianPath d) := ⋃ q : ℚ, P q with hEdef
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun q => (tcFiltration ν).le _ _ (hPm q)
  have hElt : ∀ t : ℝ≥0, 0 < t → MeasurableSet[tcFiltration ν t] (E ∩ {b | S b < t}) := by
    intro t _
    have e : E ∩ {b | S b < t} = ⋃ q : ℚ, {b | b ∈ P q ∧ ratNN q < t} := by
      ext b
      simp only [hEdef, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨q, hbq⟩, hSt⟩
        obtain ⟨q₂, -, hSq₂, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1
          (lt_min hbq.1 hSt : S b < min ((ratNN q : ℝ≥0) : ℝ≥0∞) (t : ℝ≥0∞))
        have h1 : ratNN q₂ ≤ ratNN q := ENNReal.coe_le_coe.1 (hq₂.le.trans (min_le_left _ _))
        have h2 : ratNN q₂ < t := ENNReal.coe_lt_coe.1 (hq₂.trans_le (min_le_right _ _))
        exact ⟨q₂, ⟨hSq₂, fun r hr hrq => hbq.2 r hr (hrq.trans h1)⟩, h2⟩
      · rintro ⟨q, hbq, hqt⟩
        exact ⟨⟨q, hbq⟩, hbq.1.trans (ENNReal.coe_lt_coe.2 hqt)⟩
    rw [e]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : ratNN q < t
    · simp only [hq, and_true, ofPred_mem_eq]
      exact (tcFiltration ν).mono hq.le _ (hPm q)
    · simp only [hq, and_false, ofPred_false]
      exact @MeasurableSet.empty _ (tcFiltration ν t)
  have hETC : ∀ t : ℝ≥0, IsTimeChangeEvent (pcafClock ν) t (E ∩ {b | S b ≤ t}) := fun t =>
    (measurableSet_tcFiltration_iff t _).1 (measurableSet_inter_le_of_lt_of_rc hElt t)
  -- (F5) on `Λ*`, `E ∩ {S < ∞} = X⁻¹(A ∩ {τ < ∞})`
  have hEX : ∀ b ∈ tcGoodSet ν, (b ∈ E ∩ {b | S b < ⊤} ↔ tcPath ν b ∈ A ∩ {p | τ p < ⊤}) := by
    intro b hb
    have hDr : ∀ r : ℚ, (b ∈ D r ↔ tcPath ν b ∈ A ∧ τ (tcPath ν b) < ratNN r) := fun r => hD r b hb
    simp only [hEdef, hPdef, mem_inter_iff, mem_iUnion, mem_ofPred_eq, hSX b hb]
    constructor
    · rintro ⟨⟨q, hq, hall⟩, hlt⟩
      exact ⟨((hDr q).1 (hall q hq le_rfl)).1, hlt⟩
    · rintro ⟨hAX, hlt⟩
      obtain ⟨q, -, hq, -⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (ENNReal.lt_add_right hlt.ne one_ne_zero)
      refine ⟨⟨q, hq, fun r hr _ => (hDr r).2 ⟨hAX, hr⟩⟩, hlt⟩
  -- the integrated strong Markov property at `(S, E)`
  have hI := hasStrongMarkovTCIntegrated' hd hν hinc x S (isStoppingTime_tcFiltration_iff.1 hS) E hEm hETC Ψ hΨ
  have hgood := ae_mem_tcGoodSet hd hν hinc x
  have hSm : Measurable S := hS.measurable'
  have hESm : MeasurableSet (E ∩ {b | S b < ⊤}) := hEm.inter (measurableSet_lt hSm measurable_const)
  have hAτ : MeasurableSet (A ∩ {p | τ p < ⊤}) := hAm.inter (measurableSet_lt hτm measurable_const)
  have hsets : tcPath ν ⁻¹' (A ∩ {p | τ p < ⊤}) =ᵐ[bm x] E ∩ {b | S b < ⊤} := by
    filter_upwards [hgood] with b hb
    simp only [eq_iff_iff]
    exact (hEX b hb).symm
  have hQ : lbmLawFrom ν = fun y => tcKernel ν y := funext (lbmLawFrom_eq_tcKernel hd hν hinc)
  have hf1 : Measurable fun p : PathSpace d => Ψ (coordShift (τ p).toNNReal p) :=
    hΨ.comp (measurable_coordShift_of measurable_id (ENNReal.measurable_toNNReal.comp hτm))
  have hf2 : Measurable fun p : PathSpace d => ∫⁻ q, Ψ q ∂(tcKernel ν (p.path (τ p).toNNReal)) :=
    (hΨ.lintegral_kernel (κ := tcKernel ν)).comp
      (measurable_path_eval_of measurable_id (ENNReal.measurable_toNNReal.comp hτm))
  rw [hQ]
  simp only []
  rw [tcKernel_apply x, setLIntegral_map hAτ hf1 measurable_tcPath, setLIntegral_map hAτ hf2 measurable_tcPath,
    setLIntegral_congr hsets, setLIntegral_congr hsets]
  have hL : ∫⁻ b in E ∩ {b | S b < ⊤}, Ψ (coordShift (τ (tcPath ν b)).toNNReal (tcPath ν b)) ∂(bm x) =
      ∫⁻ b in E ∩ {b | S b < ⊤}, Ψ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b)) ∂(bm x) := by
    refine setLIntegral_congr_fun_ae hESm ?_
    filter_upwards [hgood] with b hb _
    rw [hSX b hb, lbmPath_eq_tcPath_of_mem hb]
  have hR : ∫⁻ b in E ∩ {b | S b < ⊤},
        ∫⁻ q, Ψ q ∂(tcKernel ν ((tcPath ν b).path (τ (tcPath ν b)).toNNReal)) ∂(bm x) =
      ∫⁻ b in E ∩ {b | S b < ⊤},
        ∫⁻ p, Ψ p ∂(lbmLawFrom ν ((GMCTilings.lbmPath ν b).path (S b).toNNReal)) ∂(bm x) := by
    refine setLIntegral_congr_fun_ae hESm ?_
    filter_upwards [hgood] with b hb _
    rw [hSX b hb, lbmPath_eq_tcPath_of_mem hb, lbmLawFrom_eq_tcKernel hd hν hinc]
  rw [hL, hR]
  exact hI

end LBMHigherDim
