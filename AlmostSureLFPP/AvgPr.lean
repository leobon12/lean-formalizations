import AlmostSureLFPP.AvgLoc
import AlmostSureLFPP.RwlFld
import AlmostSureLFPP.CptRow
import AlmostSureLFPP.ShjCell

/-!
# Step C9, third part: the comparison in probability for one direction

* `prob_zero`: if `X_n → m` in law and `m`-almost no point is a limit of values of `X_n` on the events `B_n`, then `P(B_n) → 0`. No measurability of `B_n`.
* `exists_ae_seq`: a diagonal sequence for countably many such statements.
* `row_law`: the laws in a row are the same for all setups with the same kernel.
* `base`: if the rows tend to a law under which `E = c·D`, then for every setup `P[LC(T̄_k, cD̄)` and `LC(cD̄, T̄_k)] → 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Loc
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Avg

theorem prob_zero {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [MetrizableSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) {ν : Measure F} [IsProbabilityMeasure ν] {g : F → E} (hg : Measurable g)
    (h : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (X n ω) ∂P) atTop (𝓝 (∫ x, φ x ∂ν.map g))) {B : ℕ → Set Ω}
    (H : ∀ᵐ x ∂ν, ¬ ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), (∀ k, k ≤ n k) ∧ (∀ k, ω k ∈ B (n k)) ∧ Tendsto (fun k => X (n k) (ω k)) atTop (𝓝 (g x))) : Tendsto (fun n => P (B n)) atTop (𝓝 0) := by
  let _ := metrizableSpaceMetric E
  set m := ν.map g with hm
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨P.map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).2 inferInstance⟩
  have hlim : Tendsto μ atTop (𝓝 (⟨m, inferInstance⟩ : ProbabilityMeasure E)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => (h φ).congr fun n => ?_
    exact (integral_map (hX n).aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm
  let C : ℕ → Set E := fun N => closure (⋃ n ≥ N, X n '' B n)
  have hCa : Antitone C := fun N N' hN => closure_mono (biUnion_subset_biUnion_left fun n hn => le_trans hN hn)
  have hC0 : m (⋂ N, C N) = 0 := by
    rw [hm, Measure.map_apply hg (MeasurableSet.iInter fun N => isClosed_closure.measurableSet)]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 H)
    rw [mem_ofPred_eq, not_not]
    have h1 : ∀ k : ℕ, ∃ n ≥ k, ∃ ω ∈ B n, dist (X n ω) (g x) < 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 (show g x ∈ ⋂ N, C N from hx) k) _ (Nat.one_div_pos_of_nat (n := k))
      obtain ⟨n, hn, ω, hω, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨n, hn, ω, hω, by rwa [dist_comm]⟩
    choose n hn ω hω hd using h1
    exact ⟨n, ω, hn, hω, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  have hC1 : Tendsto (fun N => m (C N)) atTop (𝓝 0) := by
    rw [← hC0]
    exact tendsto_measure_iInter_atTop (fun N => isClosed_closure.measurableSet.nullMeasurableSet) hCa ⟨0, measure_ne_top _ _⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := (hC1.eventually (gt_mem_nhds hε)).exists
  have h5 := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_closure : IsClosed (C N))).trans_lt hN)
  filter_upwards [h5, eventually_ge_atTop N] with n h6 h7
  refine le_trans ?_ h6.le
  refine (measure_mono fun ω hω => ?_).trans (Measure.le_map_apply (hX n).aemeasurable _)
  exact subset_closure (mem_iUnion₂.2 ⟨n, h7, ω, hω, rfl⟩)

/-- a diagonal sequence; the measures `Q j` may be different -/
theorem exists_ae_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : ℕ → Measure Ω} (hac : ∀ j, P ≪ Q j) {E : ℕ → ℕ → Set Ω} (h : ∀ j, Tendsto (fun k => Q j (E j k)) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P, ∀ j, ∀ᶠ k in atTop, ω ∉ E j (r k) := by
  have h1 : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ j ≤ n, Q j (E j k) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n =>
    (Set.finite_Iic n).eventually_all.2 fun j _ => ENNReal.tendsto_nhds_zero.1 (h j) _ (ENNReal.pow_pos (by simp) n)
  obtain ⟨r, hr, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨r, hr, ae_all_iff.2 fun j => (hac j).ae_le ?_⟩
  have h3 : ∑' k, Q j (E j (r (k + j))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => h2 (k + j) j (by omega))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun k => (2⁻¹ : ℝ≥0∞) ^ k) fun k => pow_le_pow_right_of_le_one' (by simp) (by omega))
    rw [ENNReal.tsum_geometric]; simp
  filter_upwards [ae_eventually_notMem h3] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + j, fun k hk => ?_⟩
  have := hN (k - j) (by omega)
  rwa [show k - j + j = k by omega] at this

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- the fields of a setup are functions of the noise which do not depend on the setup -/
theorem ae_pull (S : Setup K P) (S' : Setup K P') (t : ℝ≥0) : ∀ᵐ ω ∂P', S'.Hfine ω = (setup₀ S).Hfine (fun v => S'.W v ω) ∧ S'.sharp t ω = (setup₀ S).sharp t fun v => S'.W v ω := by
  have hm := (measurable_noise S').aemeasurable (μ := P')
  have hl : P'.map (fun ω v => S'.W v ω) = noiseLaw S := noiseLaw_eq S S'
  have hF : IsFineVersion P' S'.W K ⟨1, zero_lt_one⟩ fun ω => (setup₀ S).Hfine fun v => S'.W v ω := by
    refine ⟨(setup₀ S).fine.measurable.comp (measurable_noise S'), fun φ => ?_⟩
    have h := (setup₀ S).fine.ae_pairing φ
    rw [setup₀_W] at h
    exact ae_of_ae_map hm (by rw [hl]; exact h)
  have h3 : ∀ᵐ ω ∂P', ∀ j : ℕ, S'.sharp t ω (denseSeq (Space d) j) = (setup₀ S).sharp t (fun v => S'.W v ω) (denseSeq (Space d) j) := by
    refine ae_all_iff.2 fun j => ?_
    have h := Shj.sharp_ae_eq (setup₀ S) t (denseSeq (Space d) j)
    rw [setup₀_W] at h
    filter_upwards [ae_of_ae_map hm (by rw [hl]; exact h), Shj.sharp_ae_eq S' t (denseSeq (Space d) j)] with ω e1 e2
    exact e2.trans e1.symm
  filter_upwards [PositiveQMetric.S01.fineVersion_ae_eq S'.fine hF, h3] with ω h1 h2
  exact ⟨h1, ContinuousMap.ext fun x => congrFun (Continuous.ext_on (denseRange_denseSeq (Space d)) (ContinuousMap.continuous _) (ContinuousMap.continuous _) (by rintro _ ⟨j, rfl⟩; exact h2 j)) x⟩

variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- the pair of families in a row -/
def pr (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : Option (Mollifier d)) (a : ℝ) (t : ℝ≥0) (ω : Ω) : FamLSC d × FamLSC d := ((S.barMet D ω).fam, (pathMet ψ (nfld ψ a (finF S θ o t ω))).fam)

theorem measurable_pr (S : Setup K P) (hd : 3 ≤ d) (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) (θ : Bool) (o : Option (Mollifier d)) (a : ℝ) (t : ℝ≥0) : Measurable (pr S θ ψ D o a t) :=
  (Rwl.measurable_bar S hd hD).prodMk (Rwl.measurable_finFam S hψ θ o a t)

theorem row_law (S : Setup K P) (S' : Setup K P') (hd : 3 ≤ d) (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) (θ : Bool) (o : Option (Mollifier d)) (a : ℝ) (t : ℝ≥0) : S'.lawWith (pr S' θ ψ D o a t) = S.lawWith (pr S θ ψ D o a t) := by
  have key : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K P'), S'.lawWith (pr S' θ ψ D o a t) = ⟨(noiseLaw S).map fun w => (w, pr (setup₀ S) θ ψ D o a t w)⟩ := fun {Ω'} _ {P'} S' => by
    refine NoiseLaw.ext ?_
    have hm : Measurable fun w : Noise d => (w, pr (setup₀ S) θ ψ D o a t w) := measurable_id.prodMk (measurable_pr (setup₀ S) hd hψ hD θ o a t)
    change P'.map (fun ω => ((fun v => S'.W v ω : Noise d), pr S' θ ψ D o a t ω)) = (noiseLaw S).map fun w => (w, pr (setup₀ S) θ ψ D o a t w)
    refine Eq.trans ?_ (congrArg (Measure.map fun w => (w, pr (setup₀ S) θ ψ D o a t w)) (noiseLaw_eq S S'))
    change _ = (P'.map fun ω v => S'.W v ω).map _
    rw [Measure.map_map hm (measurable_noise S')]
    refine Measure.map_congr ?_
    filter_upwards [ae_pull S S' t] with ω hω
    have e : finF S' θ o t ω = finF (setup₀ S) θ o t fun v => S'.W v ω := by
      match θ, o with
      | false, none => exact hω.2
      | true, none => exact hω.2
      | false, some κ => simp only [finF, hω.2]
      | true, some κ => simp only [finF, hω.1]
    simp only [Function.comp_apply, pr, Setup.barMet, hω.1, e]
  rw [key S', key S]

/-- what is needed of a limit law: both metrics are regular, and `E = c·D` -/
def Mult (c : PosReal) (ν : NoiseLaw d (FamLSC d × FamLSC d)) : Prop := ∀ᵐ q ∂ν.toMeasure, Rws.LimO q.2.1 ∧ Rws.LimO q.2.2 ∧ famMet q.2.2 = smulMet c (famMet q.2.1)

/-- the comparison of `F` and `G` with the parameters `N, m, n` -/
def Cp (F G : ExtMetric (Space d)) (N m n : ℕ) : Prop := LC F G N (N + 1) m (1 / ((n : ℝ) + 1)) ∧ LC G F N (N + 1) m (1 / ((n : ℝ) + 1))

/-- **one direction** -/
theorem base (S : Setup K P) (hd : 3 ≤ d) (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) {θ : Bool} {o : ℕ → Option (Mollifier d)} {a : ℕ → ℝ} {t : ℕ → ℝ≥0} {ν : NoiseLaw d (FamLSC d × FamLSC d)}
    (hlim : Tendsto (fun k => S.lawWith (pr S θ ψ D (o k) (a k) (t k))) atTop (𝓝 ν)) {c : PosReal} (hν : Mult c ν) (S' : Setup K P') (N m n : ℕ) :
    Tendsto (fun k => P' {ω | ¬ Cp (pathMet ψ (nfld ψ (a k) (finF S' θ (o k) (t k) ω))) (smulMet c (S'.barMet D ω)) N m n}) atTop (𝓝 0) := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  have := borelSpace_famLSC (d := d)
  have := secondCountable_of_compact (FamLSC d)
  have := S'.isProbabilityMeasure
  have hX : ∀ k, Measurable (pr S' θ ψ D (o k) (a k) (t k)) := fun k => measurable_pr S' hd hψ hD θ _ _ _
  have hlim' : Tendsto (fun k => S'.lawWith (pr S' θ ψ D (o k) (a k) (t k))) atTop (𝓝 ν) := by simpa only [row_law S S' hd hψ hD] using hlim
  have hp : IsProbabilityMeasure ν.toMeasure := isProbabilityMeasure_of_tendsto (fun k => S'.isProbabilityMeasure_lawWith (hX k).aemeasurable) hlim'
  have hreg := ae_isLocallyRegular_barMet hd hψ (Rwl.strong_of hd hD) S'
  have h1 : Tendsto (fun k => P' ({ω | ¬ Cp (pathMet ψ (nfld ψ (a k) (finF S' θ (o k) (t k) ω))) (smulMet c (S'.barMet D ω)) N m n} ∩ {ω | IsLocallyRegular (S'.barMet D ω)})) atTop (𝓝 0) := by
    refine prob_zero hX measurable_snd (tendsto_integral_snd S' hX hlim') ?_
    filter_upwards [hν] with x ⟨h1, h2, h3⟩
    rintro ⟨r, ω, hr, hω, hx⟩
    have hs1 := swLim_smul (swLim_of_fam (E := fun k => S'.barMet D (ω k)) (fun k => (hω k).2) ((continuous_fst.tendsto _).comp hx) h1) c
    have hs2 := swLim_of_fam (E := fun k => pathMet ψ (nfld ψ (a (r k)) (finF S' θ (o (r k)) (t (r k)) (ω k)))) (fun k => pathMet_isLocallyRegular _ _) ((continuous_snd.tendsto _).comp hx) h2
    rw [← h3] at hs1
    have hr1 : ∀ k, IsLocallyRegular (smulMet c (S'.barMet D (ω k))) := fun k => Nor.isLocallyRegular_smulMet (hω k).2 c
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨k, h4, h5⟩ := ((lc_of_swLim hs2 hs1 (fun k => pathMet_isLocallyRegular _ _) hr1 h2.reg (lt_add_one (N : ℝ)) m hpos).and (lc_of_swLim hs1 hs2 hr1 (fun k => pathMet_isLocallyRegular _ _) h2.reg (lt_add_one (N : ℝ)) m hpos)).exists
    exact (hω k).1 ⟨h4, h5⟩
  refine h1.congr fun k => measure_congr ?_
  filter_upwards [hreg] with ω hω
  exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩

end AlmostSureLFPP.Avg
