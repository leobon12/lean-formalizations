import AlmostSureLFPP.LwcLow
import AlmostSureLFPP.DirMain
import AlmostSureLFPP.DirGirs
import AlmostSureLFPP.LimMain
import HigherDimLQGMetric.Thm13.Coupling

/-!
# Step C5 (`Lwc`), part 11: convergence with the micro-noise, and the limits without it

* `conv_all`: for almost every `h` and almost every value of the micro-noise the normalized metrics of `h ∗ ϱ + N` tend to `D(h)`, for all bounded weights, along a subsequence;
* `cluster`: for a fixed field, all limits of the metrics without the noise are in `KLow`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem epi_congr {F F' : ℕ → Space d × Space d → ℝ≥0∞} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges F E) (hF : ∀ᶠ n in atTop, F n = F' n) : Assembly.EpiConverges F' E := by
  refine ⟨fun z x hz => (h.1 z x hz).trans_eq (liminf_congr (hF.mono fun n hn => by rw [hn])), fun x => ?_⟩
  obtain ⟨z, hz, hz'⟩ := h.2 x
  exact ⟨z, hz, hz'.congr' (hF.mono fun n hn => by rw [hn])⟩

theorem tim_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {x y : Ω → ℝ} (h1 : TendstoInMeasure P X atTop x) (h2 : TendstoInMeasure P Y atTop y) : TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop fun ω => x ω + y ω := by
  rw [tendstoInMeasure_iff_norm] at *
  intro ε hε
  have h := (h1 (ε / 2) (by positivity)).add (h2 (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon hω
  have := norm_add_le (X n ω - x ω) (Y n ω - y ω)
  rw [show X n ω - x ω + (Y n ω - y ω) = X n ω + Y n ω - (x ω + y ω) by ring] at this
  linarith [hcon.1, hcon.2]

theorem normalized_fst {Ω Ω₂ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₂] {P : Measure Ω} {P₂ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure P₂] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    IsNormalizedLGF (fun p : Ω × Ω₂ => h p.1) (P.prod P₂) := by
  refine HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq (hh.1.measurable.comp measurable_fst) hh ?_
  have h1 : (P.prod P₂).map (h ∘ Prod.fst) = ((P.prod P₂).map Prod.fst).map h := (Measure.map_map hh.1.measurable measurable_fst).symm
  rw [show (fun p : Ω × Ω₂ => h p.1) = h ∘ Prod.fst from rfl, h1, measurePreserving_fst.map_eq]

section
variable [NeZero d] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- **the convergence with the noise**, for countably many weights -/
theorem conv (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W' : World (d := d) P') (o' : Option (Mollifier d)) {ρ₀ : ℝ} (ho : W'.Adm o' ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε)
    (hW : ConvP P' ψ a (W'.cut o') fun ω => D (W'.h ω)) {ϱ : Mollifier d} {L σ : ℝ} {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {N : Ω₂ → C(Space d, ℝ)} (hN : Micro P₂ N σ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    (hlaw : ∀ v : ℝ, 0 < v → P'.map (fun ω => pin0 (W'.cut o' (dep (v + L)) ω)) = (P.prod P₂).map fun p => pin0 (mollifiedField ϱ (dep v) (h p.1) + dil ((2 : ℝ) ^ v) (N p.2)))
    (hcm : ∀ ε, Measurable (W'.cut o' ε)) (hpair : ∀ (φ : Test d) (w : ℕ → ℝ), Tendsto w atTop atTop → TendstoInMeasure P' (fun n ω => ∫ x, φ x * W'.cut o' (dep (w n)) ω x) atTop fun ω => W'.h ω φ)
    {v : ℕ → ℝ} (hv0 : ∀ n, 0 < v n) (hv : Tendsto v atTop atTop) :
    ∃ g : ℕ → C(Space d, ℝ), IsDir g ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ p ∂(P.prod P₂), ∀ i, Assembly.EpiConverges
      (fun n q => lfppDist ψ (mollifiedField ϱ (dep (v (t n))) (h p.1) + dil ((2 : ℝ) ^ v (t n)) (N p.2) - ContinuousMap.const _ (Real.log (a (dep (v (t n) + L))) / ψ) + g i : C(Space d, ℝ)) q) (expWeight ψ (g i) (D (h p.1))) := by
  obtain ⟨g, hg⟩ := Dir.main_g d hd W'.ker
  have hvL : Tendsto (fun n => v n + L) atTop atTop := tendsto_atTop_add_const_right _ _ hv
  obtain ⟨s, hs, hsc⟩ := (Dir.main d hd W'.ker g hg ψ q D hD P' W' rfl o' ρ₀ ho a ha).1 hW (fun n => dep (v n + L)) (ST.tendsto_smallScales.2 (tendsto_dep hvL))
  have m1 : ∀ n, Measurable fun p : Ω × Ω₂ => mollifiedField ϱ (dep (v n)) (h p.1) := fun n => (measurable_mollifiedField ϱ _).comp (hh.1.measurable.comp measurable_fst)
  have m2 : ∀ n, Measurable fun p : Ω × Ω₂ => dil ((2 : ℝ) ^ v n) (N p.2) := fun n => (measurable_dil _).comp (hN.gauss.measurable.comp measurable_snd)
  have hh1 := normalized_fst (P₂ := P₂) hh
  have hr : Tendsto (fun n => (2 : ℝ) ^ v n) atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp hv
  obtain ⟨t, ht, H⟩ := joint hd hD g W'.isNormalizedLGF hh1 (Z := fun n => W'.cut o' (dep (v n + L))) (F := fun n p => mollifiedField ϱ (dep (v n)) (h p.1) + dil ((2 : ℝ) ^ v n) (N p.2)) (fun n => hcm _)
    (fun n => ContinuousMap.measurable_iff_eval.2 fun x => ((measurable_eval x).comp (m1 n)).add ((measurable_eval x).comp (m2 n))) (fun n => hlaw _ (hv0 n)) (fun φ => hpair φ _ hvL) (fun φ => by
      have p1 := pair_field (P := P.prod P₂) hh1.1.measurable ϱ φ hv
      have p2 := hN.pair_small φ hr (P₁ := P.prod P₂) (X := fun n p => dil ((2 : ℝ) ^ v n) (N p.2)) (Eventually.of_forall fun n => ⟨m2 n, by
        have e : (fun p : Ω × Ω₂ => dil ((2 : ℝ) ^ v n) (N p.2)) = (fun ν => dil ((2 : ℝ) ^ v n) (N ν)) ∘ Prod.snd := rfl
        have m : Measurable fun ν => dil ((2 : ℝ) ^ v n) (N ν) := (measurable_dil _).comp hN.gauss.measurable
        rw [e, ← Measure.map_map m measurable_snd, measurePreserving_snd.map_eq]⟩)
      have p3 := tim_add p1 p2
      simp only [add_zero] at p3
      refine p3.congr_left fun n => ae_of_all _ fun p => ?_
      have hi : ∀ f : C(Space d, ℝ), Integrable fun x => φ x * f x := fun f => (φ.continuous.mul f.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
      simp only [Pi.add_apply, pr, ContinuousMap.add_apply, mul_add]
      exact (integral_add (hi _) (hi _)).symm) (fun n => Real.log (a (dep (v n + L))) / ψ) hs hsc
  exact ⟨g, hg.dir, t, ht, H⟩

omit [NeZero d] in
/-- **the convergence with the noise**, for all bounded weights -/
theorem conv_all (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {ϱ : Mollifier d} {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {N : Ω₂ → C(Space d, ℝ)}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (hS : ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric) {g : ℕ → C(Space d, ℝ)} (hg : IsDir g) {v l : ℕ → ℝ}
    (H : ∀ᵐ p ∂(P.prod P₂), ∀ i, Assembly.EpiConverges (fun n q => lfppDist ψ (mollifiedField ϱ (dep (v n)) (h p.1) + dil ((2 : ℝ) ^ v n) (N p.2) - ContinuousMap.const _ (l n) + g i : C(Space d, ℝ)) q) (expWeight ψ (g i) (D (h p.1)))) :
    ∀ᵐ ω ∂P, ∀ᵐ ν ∂P₂, ∀ (f : C(Space d, ℝ)) (B : ℝ), (∀ x, |f x| ≤ B) → Assembly.EpiConverges (fun n q => lfppDist ψ (mollifiedField ϱ (dep (v n)) (h ω) + dil ((2 : ℝ) ^ v n) (N ν) - ContinuousMap.const _ (l n) + f : C(Space d, ℝ)) q) (expWeight ψ f (D (h ω))) := by
  filter_upwards [Measure.ae_ae_of_ae_prod H, hS, ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h1 h2 h3 h4
  filter_upwards [h1] with ν h5 f B hf
  have hL : Lim ψ 1 g (D (h ω)) fun n => mollifiedField ϱ (dep (v n)) (h ω) + dil ((2 : ℝ) ^ v n) (N ν) - ContinuousMap.const _ (l n) :=
    ⟨Dir.pos_of_isLQGMetric hD, le_rfl, hg, h3, eucCont_of h4, fun i => ⟨_, Skel.lsc_of_epi (h5 i)⟩, fun i => epi_iff' (h5 i), fun i p => by
      rw [inv_one, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  exact Lcz.main d hd ψ g (D (h ω)) _ hL h2 (fun _ => f) f B (fun _ => hf) tendsto_const_nhds

end

/-- **a fixed field**: from some index on the pairs are near `KLow` -/
theorem cluster {Ω₂ : Type} [MeasurableSpace Ω₂] {Q : Measure Ω₂} [IsProbabilityMeasure Q] {N : Ω₂ → C(Space d, ℝ)} {σ ψ : ℝ} (hN : Micro Q N σ) (hψ : 0 < ψ) {M : LSCMetric (Space d)} (hl : M.toExtMetric.IsLength) (hc : EucCont M.toExtMetric) (hS : SInf M.toExtMetric)
    {X : ℕ → C(Space d, ℝ)} {r la lb : ℕ → ℝ} {β : ℝ} (hr : Tendsto r atTop atTop) (hβ : ∀ᶠ k in atTop, lb k ≤ β + la k)
    (hconv : ∀ᵐ ν ∂Q, ∀ (f : C(Space d, ℝ)) (B : ℝ), (∀ x, |f x| ≤ B) → Assembly.EpiConverges (fun n q => lfppDist ψ (X n + dil (r n) (N ν) - ContinuousMap.const _ (la n) + f : C(Space d, ℝ)) q) (expWeight ψ f M))
    {f : ℕ → C(Space d, ℝ)} (hf : BddAll f) {U : Set (ℕ → LSC d × LSC d)} (hU : IsOpen U) (hKU : KLow d (Real.exp (ψ * β) * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2))) ⊆ U) :
    ∀ᶠ k in atTop, (fun i => (ewLSC ψ (f i) M, pLSC ψ (X k - ContinuousMap.const _ (lb k) + f i))) ∈ U := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  by_contra hcon
  obtain ⟨s, hs, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨L, s', hs', hL⟩ := CompactSpace.tendsto_subseq fun j => (fun i => (ewLSC ψ (f i) M, pLSC ψ (X (s j) - ContinuousMap.const _ (lb (s j)) + f i)) : ℕ → LSC d × LSC d)
  have hLU : L ∉ U := hU.isClosed_compl.mem_of_tendsto hL (Eventually.of_forall fun j => h1 (s' j))
  refine hLU (hKU fun i x => ?_)
  set u : ℕ → ℕ := fun j => s (s' j) with hu
  have hut : Tendsto u atTop atTop := (hs.comp hs').tendsto_atTop
  have hLi := tendsto_pi_nhds.1 hL i
  have e1 : (L i).1 = ewLSC ψ (f i) M := tendsto_nhds_unique ((continuous_fst.tendsto _).comp hLi) tendsto_const_nhds
  have e2 : Tendsto (fun j => pLSC ψ (X (u j) - ContinuousMap.const _ (lb (u j)) + f i)) atTop (𝓝 (L i).2) := (continuous_snd.tendsto _).comp hLi
  obtain ⟨B, hB⟩ := hf i
  obtain ⟨ν₀, hν₀⟩ := hconv.exists
  rw [e1, Lim.ewLSC_apply (Skel.lsc_of_epi (hν₀ (f i) B hB))]
  obtain ⟨z, hz, hz'⟩ := (epi_iff.2 e2).2 x
  set C := Real.exp (ψ * β) * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) with hC
  have hC0 : 0 < C := by positivity
  refine le_of_forall_gt_imp_ge_of_dense fun c hlt => ?_
  rcases eq_or_ne c ∞ with rfl | hct
  · exact le_top
  have hc0 : 0 < c.toReal := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' hct
  have key := low_of hN hψ hl hc hS hB (φ := fun j => X (u j) - ContinuousMap.const _ (la (u j)) + f i) (hr.comp hut) (hconv.mono fun ν hν => by
    refine epi_congr (epi_sub (hν (f i) B hB) hut) (Eventually.of_forall fun j => funext fun p => congrArg (fun Y : C(Space d, ℝ) => lfppDist ψ Y p) ?_)
    ext y; simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, Function.comp]; ring) hz (t := Real.exp (ψ * β) * c.toReal) (by positivity) (Eventually.frequently ?_)
  · calc ENNReal.ofReal C⁻¹ * expWeight ψ (f i) M x ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * (Real.exp (ψ * β) * c.toReal)) := by gcongr
      _ = ENNReal.ofReal c.toReal := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [hC]; field_simp
      _ = c := ENNReal.ofReal_toReal hct
  · filter_upwards [hz'.eventually (gt_mem_nhds hlt), hut.eventually hβ] with j h2 h3
    have h4 := PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ (X (u j) - ContinuousMap.const _ (lb (u j)) + f i : C(Space d, ℝ)).continuous (lb (u j) - la (u j)) univ (z j).1 (z j).2
    have h5 : lfppDist ψ (X (u j) - ContinuousMap.const _ (la (u j)) + f i : C(Space d, ℝ)) (z j) = ENNReal.ofReal (Real.exp (ψ * (lb (u j) - la (u j)))) * lfppDist ψ (X (u j) - ContinuousMap.const _ (lb (u j)) + f i : C(Space d, ℝ)) (z j) := by
      refine Eq.trans ?_ h4
      refine congrArg (fun Y : Space d → ℝ => lfppDist ψ Y (z j)) (funext fun y => ?_)
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
    rw [h5, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hct]
    calc _ ≤ ENNReal.ofReal (Real.exp (ψ * β)) * lfppDist ψ (X (u j) - ContinuousMap.const _ (lb (u j)) + f i : C(Space d, ℝ)) (z j) := by
          gcongr; linarith
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h2

end AlmostSureLFPP.Lwc
