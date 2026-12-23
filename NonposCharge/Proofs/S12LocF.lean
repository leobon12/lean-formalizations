import NonposCharge.Proofs.S12LocE

/-!
# Theorem 12.4 (`thm:localconv`), sixth part: the limit of `a_{t+s}/a_t` does not depend on the sequence

`ratio_unique`: two sequences `t_n`, `t'_n` are used at the same time, for the metrics `d_{t_n+s}`, `d_{t'_n+s}` and `d'_{t_n}`, `d'_{t'_n}`. By Proposition 12.3 the limits agree in pairs, and the
relation of `scale_identity` holds in the limit with the same function `f` for both sequences. So the two constants agree.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Loc12
open S10Lim S10Loc S10Can S10Scl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem tendsto_posReal_mul (r : PosReal) {f : ℕ → PosReal} {k : PosReal} (h : Tendsto f atTop (𝓝 k)) : Tendsto (fun n => r * f n) atTop (𝓝 (r * k)) :=
  tendsto_subtype_rng.2 (((continuous_subtype_val.tendsto k).comp h).const_mul (r : ℝ))

omit [NeZero d] in
/-- Comparison of the constants at one pair of points. -/
theorem const_unique {D Z : ExtMetric (Space d)} {r c c' : PosReal} (h : affMet 1 r 0 D = smulMet (r * c) Z) (h' : affMet 1 r 0 D = smulMet (r * c') Z)
    {x y : Space d} (hxy : x ≠ y) (hD : D (x, y) < ∞) : c = c' := by
  have e : ∀ z : Space d, 0 + (r : ℝ) • ((r : ℝ)⁻¹ • z) = z := fun z => by rw [zero_add, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul]
  have key : ∀ c : PosReal, affMet 1 r 0 D = smulMet (r * c) Z → D (x, y) = ENNReal.ofReal ((r * c : PosReal) : ℝ) * Z ((r : ℝ)⁻¹ • x, (r : ℝ)⁻¹ • y) := fun c h => by
    have h1 := congrArg (fun E : ExtMetric (Space d) => E ((r : ℝ)⁻¹ • x, (r : ℝ)⁻¹ • y)) h
    beta_reduce at h1
    rw [affMet_apply, smulMet_apply, e, e] at h1
    simpa using h1
  have h1 := key c h
  have h2 := key c' h'
  have hD0 : D (x, y) ≠ 0 := fun h0 => hxy ((D.eq_zero_iff _ _).1 h0)
  have hZ0 : Z ((r : ℝ)⁻¹ • x, (r : ℝ)⁻¹ • y) ≠ 0 := fun h0 => hD0 (by rw [h1, h0, mul_zero])
  have hZt : Z ((r : ℝ)⁻¹ • x, (r : ℝ)⁻¹ • y) ≠ ∞ := fun h0 => hD.ne (by
    rw [h1, h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (r * c).2).ne'])
  have h3 := (ENNReal.mul_left_inj hZ0 hZt).1 (h1.symm.trans h2)
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (r * c).2.le (r * c').2.le).1 h3
  exact mul_left_cancel (Subtype.ext h4 : r * c = r * c')

/-- `d_{t_n+s}` and `d'_{t_n}` for two sequences. -/
def quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S S' : Setup K P) (ξ : ℝ) (s : ℝ≥0) (T : Fin 2 → ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : Fin 2 → FamLSC d × FamLSC d :=
  fun i => ((S.dMet ξ (T i n + s) ω).fam, (S'.dMet ξ (T i n) ω).fam)

theorem measurable_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S S' : Setup K P) (hξ : 0 ≤ ξ) (s : ℝ≥0) (T : Fin 2 → ℕ → ℝ≥0) (n : ℕ) :
    Measurable (quad S S' ξ s T n) :=
  measurable_pi_iff.2 fun _ => (measurable_dMet_fam S hξ _).prodMk (measurable_dMet_fam S' hξ _)

/-- The relation in the limit, with one function `g` for both sequences. -/
theorem ae_relation.{u} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S S' : Setup K P) {s : ℝ≥0} (hs : 0 < s)
    (hS' : ∀ u t : ℝ, u < t → ∀ᵐ ω ∂P, ∀ y, S.H (s + u) (s + t) (0 + (2 : ℝ) ^ (-(s : ℝ)) • y) ω = S'.H u t y ω)
    {T : Fin 2 → ℕ → ℝ≥0} (hT : ∀ i, Tendsto (T i) atTop atTop) {k : Fin 2 → PosReal}
    (hk : ∀ i, Tendsto (fun n => toPos (S.a ξ (T i n)) * (toPos (S.a ξ (T i n + s)))⁻¹) atTop (𝓝 (k i)))
    {ν : NoiseLaw d (Fin 2 → FamLSC d × FamLSC d)} (h : Tendsto (fun n => S.lawWith (quad S S' ξ s T n)) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, ∃ g : C(Space d, ℝ), ∀ i, affMet 1 (twoPow (-(s : ℝ))) 0 (famMet (p.2 i).1) =
      smulMet (twoPow (-(s : ℝ)) * k i) (weylMet (famMet (p.2 i).2) (ew g)) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := S.isProbabilityMeasure
  obtain ⟨Lc, Λ, hLc, hG⟩ := goodEvt_prob.{u} hd K hξ hq
  let R : ℕ → Set Ω := fun n => {ω | ∀ i, affMet 1 (twoPow (-(s : ℝ))) 0 (S.dMet ξ (T i n + s) ω) =
      smulMet (twoPow (-(s : ℝ)) * (toPos (S.a ξ (T i n)) * (toPos (S.a ξ (T i n + s)))⁻¹)) (weylMet (S'.dMet ξ (T i n) ω) (ew (ξ • fs S s ω)))}
  have hR : ∀ n, P (R n)ᶜ = 0 := fun n => ae_iff.1 (ae_all_iff.2 fun i => scale_identity hd S S' ξ hs hS' (T i n))
  let G : ℕ → (ℕ × ℕ → ℝ) → Set C(Space d, ℝ) → ℕ → Set Ω := fun J₀ v C n =>
    ((⋂ i, goodEvt S ξ Lc Λ J₀ v (T i n + s)) ∩ ⋂ i, goodEvt S' ξ Lc Λ J₀ v (T i n)) ∩ (fs S s ⁻¹' C ∩ R n)
  have h1 := ae_limit S (measurable_quad S S' hξ.le s T) h (g := id) continuous_id measurable_id
    (𝒢 := {G' | ∃ J₀ v C, IsCompact C ∧ G' = G J₀ v C}) fun ε hε => by
      have hε' : ε / 5 ≠ 0 := by simpa using hε
      obtain ⟨J₀, v, hJ⟩ := hG _ hε'
      have hfm := measurable_fs S s
      have := Measure.isFiniteMeasure_map P (fs S s)
      obtain ⟨C, hC, hC'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (isTightMeasureSet_singleton (μ := P.map (fs S s))) (ε / 5) (pos_iff_ne_zero.2 hε')
      refine ⟨_, ⟨J₀, v, C, hC, rfl⟩, fun n => ?_⟩
      have h2 : P (fs S s ⁻¹' C)ᶜ ≤ ε / 5 := (Measure.le_map_apply hfm.aemeasurable Cᶜ).trans (hC' _ rfl)
      have h3 : ∀ A : Fin 2 → Set Ω, (∀ i, P (A i)ᶜ ≤ ε / 5) → P (⋂ i, A i)ᶜ ≤ ε / 5 + ε / 5 := fun A hA => by
        rw [compl_iInter]
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype, Fin.sum_univ_two]
        exact add_le_add (hA 0) (hA 1)
      calc P (G J₀ v C n)ᶜ ≤ ((ε / 5 + ε / 5) + (ε / 5 + ε / 5)) + (ε / 5 + 0) := by
            simp only [G, compl_inter]
            exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (h3 _ fun i => hJ S _) (h3 _ fun i => hJ S' _)))
              ((measure_union_le _ _).trans (add_le_add h2 (hR n).le)))
        _ = 5 * (ε / 5) := by ring
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  filter_upwards [h1] with p hp
  obtain ⟨_, ⟨J₀, v, C, hC, rfl⟩, n, ω, hn, hω, hlim⟩ := hp
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨g₀, -, φ, hφ, hg⟩ := hC.tendsto_subseq fun j => (hω j).2.1
  have hφ' := hn'.comp hφ.tendsto_atTop
  refine ⟨ξ • g₀, fun i => ?_⟩
  have hlim' := (tendsto_pi_nhds.1 (hlim.comp hφ.tendsto_atTop)) i
  have hTs : Tendsto (fun j => T i (n (φ j)) + s) atTop atTop := tendsto_atTop_mono (fun _ => le_self_add) ((hT i).comp hφ')
  exact famMet_scale (good_of_mem hd hξ hLc S hTs fun j => mem_iInter.1 (hω (φ j)).1.1 i)
    (good_of_mem hd hξ hLc S' ((hT i).comp hφ') fun j => mem_iInter.1 (hω (φ j)).1.2 i)
    (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim')) (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim'))
    (hg.const_smul ξ) (tendsto_posReal_mul _ ((hk i).comp hφ')) fun j => (hω (φ j)).2.2 i

/-- **The limit does not depend on the sequence.** -/
theorem ratio_unique (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {s : ℝ≥0} (hs : 0 < s)
    {T : Fin 2 → ℕ → ℝ≥0} (hT : ∀ i, Tendsto (T i) atTop atTop) {k : Fin 2 → PosReal}
    (hk : ∀ i, Tendsto (fun n => toPos (S.a ξ (T i n)) * (toPos (S.a ξ (T i n + s)))⁻¹) atTop (𝓝 (k i))) : k 0 = k 1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨S', hW, hS'⟩ := exists_scaled_real S s
  obtain ⟨φ, hφ, ν, hν, hlim⟩ := exists_subseq S (f := quad S S' ξ s T) (measurable_quad S S' hξ.le s T)
  have := isProbabilityMeasure_of_mem hν
  have hT' : ∀ i, Tendsto (fun n => T i (φ n)) atTop atTop := fun i => (hT i).comp hφ.tendsto_atTop
  have hTs : ∀ i, Tendsto (fun n => T i (φ n) + s) atTop atTop := fun i => tendsto_atTop_mono (fun _ => le_self_add) (hT' i)
  have hA := ae_relation hd hξ hq S S' hs hS' (T := fun i n => T i (φ n)) hT' (fun i => (hk i).comp hφ.tendsto_atTop) hlim
  -- the pairs of limits
  let g₁ : (Fin 2 → FamLSC d × FamLSC d) → FamLSC d × FamLSC d := fun q => ((q 0).1, (q 1).1)
  let g₂ : (Fin 2 → FamLSC d × FamLSC d) → FamLSC d × FamLSC d := fun q => ((q 0).2, (q 1).2)
  have hg₁ : Continuous g₁ := by fun_prop
  have hg₂ : Continuous g₂ := by fun_prop
  have l₁ := tendsto_map hlim hg₁ hg₁.measurable
  simp only [lawWith_map S (measurable_quad S S' hξ.le s T _) hg₁.measurable] at l₁
  have hB := ae_of_ae_map (measurable_id.prodMap hg₁.measurable).aemeasurable (pair_agree hd hξ hq S (hTs 0) (hTs 1) l₁)
  have l₂ := tendsto_map hlim hg₂ hg₂.measurable
  simp only [lawWith_map S (measurable_quad S S' hξ.le s T _) hg₂.measurable] at l₂
  let e : WhiteNoiseIndex d → WhiteNoiseIndex d := noiseSim (s : ℝ) 0 (LinearIsometryEquiv.refl ℝ (Space d))
  have l₃ := tendsto_noiseR l₂ e
  have e₃ : ∀ n, (⟨(S.lawWith (g₂ ∘ quad S S' ξ s T (φ n))).toMeasure.map (Prod.map (noiseR e) id)⟩ : NoiseLaw d (FamLSC d × FamLSC d)) =
      S'.lawWith fun ω => ((S'.dMet ξ (T 0 (φ n)) ω).fam, (S'.dMet ξ (T 1 (φ n)) ω).fam) := fun n => by
    refine NoiseLaw.ext ((Measure.map_map ((measurable_noiseR e).prodMap measurable_id)
      ((measurable_noise S).prodMk (hg₂.measurable.comp (measurable_quad S S' hξ.le s T _)))).trans ?_)
    rw [Setup.lawWith, hW]
    rfl
  simp only [e₃] at l₃
  have hC := ae_of_ae_map (measurable_id.prodMap hg₂.measurable).aemeasurable
    (ae_of_ae_map ((measurable_noiseR e).prodMap measurable_id).aemeasurable (pair_agree hd hξ hq S' (hT' 0) (hT' 1) l₃))
  obtain ⟨p, ⟨g, hp⟩, ⟨hp₁, x, y, hxy, hfin⟩, hp₂, -⟩ := (hA.and (hB.and hC)).exists
  have hp₁' : famMet (p.2 0).1 = famMet (p.2 1).1 := hp₁
  have hp₂' : famMet (p.2 0).2 = famMet (p.2 1).2 := hp₂
  have h1 := hp 1
  rw [← hp₁', ← hp₂'] at h1
  exact const_unique (hp 0) h1 hxy hfin

end NonposCharge.Proofs.Loc12
