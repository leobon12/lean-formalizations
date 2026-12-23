import NonposCharge.Proofs.S12CloB
import NonposCharge.Proofs.S10CanB

/-!
# Lemma 12.2 (`lem:close`), fourth part: sequences in `𝔒_*`

`exists_closed`: a statement on weak limits in a compact metrizable space with a closed relation. `limit_sets`: let `ω_k → ω₀` in `𝔒_*` and `D = E` almost surely under `P_{ω₀}`. If no sequence of outcomes in the events
`G_{n_i}`, `n_i → ∞`, has pairs `(D_i,E_i)` which converge to a pair `(X,X)`, then `P_{ω_k}(G_k) → 0`. The events need not be measurable. This replaces the coupling in Step 1 of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Clo12
open S10Loc S10Lim S10Can

theorem exists_closed {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure Y} {m : ProbabilityMeasure Y} (hμ : Tendsto μ atTop (𝓝 m)) {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {g : Z → Y}
    (hg : Measurable g) (hm : (m : Measure Y) = ρ.map g) {R : Set (Y × Y)} (hR : IsClosed R) (F : ℕ → Set Y)
    (h : ∀ᵐ x ∂ρ, ¬ ∃ (n : ℕ → ℕ) (z : ℕ → Y) (y' : Y), Tendsto n atTop atTop ∧ (∀ i, z i ∈ F (n i)) ∧ Tendsto z atTop (𝓝 y') ∧ (g x, y') ∈ R)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ A : Set Y, IsClosed A ∧ (∀ᶠ k in atTop, F k ⊆ A) ∧ ∀ᶠ k in atTop, (μ k : Measure Y) {y | ∃ y' ∈ A, (y, y') ∈ R} ≤ ε := by
  let _ := metrizableSpaceMetric Y
  let C : ℕ → Set Y := fun N => closure (⋃ n ≥ N, F n)
  have hCc : ∀ N, IsClosed (C N) := fun N => isClosed_closure
  have hCa : Antitone C := fun N N' hN => closure_mono (biUnion_subset_biUnion_left fun n (hn : N' ≤ n) => hN.trans hn)
  let B : ℕ → Set Y := fun N => {y | ∃ y' ∈ C N, (y, y') ∈ R}
  have hBc : ∀ N, IsClosed (B N) := fun N => by
    have h1 : B N = Prod.fst '' (R ∩ Prod.snd ⁻¹' C N) := by
      ext y
      constructor
      · rintro ⟨y', h1, h2⟩; exact ⟨(y, y'), ⟨h2, h1⟩, rfl⟩
      · rintro ⟨⟨y₁, y'⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨y', h2, h1⟩
    rw [h1]
    exact ((hR.inter ((hCc N).preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  have hBa : Antitone B := fun N N' hN y ⟨y', h1, h2⟩ => ⟨y', hCa hN h1, h2⟩
  have h0 : (m : Measure Y) (⋂ N, B N) = 0 := by
    rw [hm, Measure.map_apply hg (MeasurableSet.iInter fun N => (hBc N).measurableSet)]
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h)
    refine not_not.2 ?_
    have hy' := fun N => mem_iInter.1 hy N
    choose y' h1 h2 using hy'
    obtain ⟨w, -, ψ, hψ, hw⟩ := isCompact_univ.tendsto_subseq (x := y') fun _ => mem_univ _
    have hwC : ∀ N, w ∈ C N := fun N => (hCc N).mem_of_tendsto hw ((eventually_ge_atTop N).mono fun i hi => hCa (hi.trans (hψ.id_le i)) (h1 _))
    have key : ∀ k : ℕ, ∃ (n : ℕ) (z : Y), k ≤ n ∧ z ∈ F n ∧ dist z w < 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨z, hz, hzw⟩ := Metric.mem_closure_iff.1 (hwC k) (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
      obtain ⟨n, hkn, hz'⟩ := mem_iUnion₂.1 hz
      exact ⟨n, z, hkn, hz', by rwa [dist_comm]⟩
    choose n z g1 g2 g3 using key
    refine ⟨n, z, w, tendsto_atTop_mono g1 tendsto_id, g2, tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (g3 k).le) tendsto_one_div_add_atTop_nhds_zero_nat), ?_⟩
    exact hR.mem_of_tendsto ((tendsto_const_nhds (x := g y)).prodMk_nhds hw) (Eventually.of_forall fun i => h2 _)
  have h3 : Tendsto (fun N => (m : Measure Y) (B N)) atTop (𝓝 0) := by
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun N => (hBc N).measurableSet.nullMeasurableSet) hBa ⟨0, measure_ne_top _ _⟩
  obtain ⟨N, hN⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  refine ⟨C N, hCc N, (eventually_ge_atTop N).mono fun k hk => (subset_biUnion_of_mem (u := F) (show k ∈ {n | n ≥ N} from hk)).trans subset_closure, ?_⟩
  have h4 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hBc N)
  exact (eventually_lt_of_limsup_lt (h4.trans_lt hN)).mono fun k hk => hk.le

variable {d : ℕ}

/-- `M'` is between the family `M` and its outer regularization. -/
def Rl (M M' : FamLSC d) : Prop :=
  (∀ (F : Polycube d) (p : F.1 × F.1), M' F p ≤ M F p) ∧ ∀ (F F₀ : Polycube d) (h : F₀.Inside F) (p : F₀.1 × F₀.1), M F (incl h p) ≤ M' F₀ p

/-- Short cuts for the instance search. -/
local instance topFF : TopologicalSpace (FamLSC d × FamLSC d) := instTopologicalSpaceProd

local instance topFFFF : TopologicalSpace ((FamLSC d × FamLSC d) × (FamLSC d × FamLSC d)) := instTopologicalSpaceProd

theorem isClosed_Rl : IsClosed {x : FamLSC d × FamLSC d | Rl x.1 x.2} := by
  have := compactSpace_famLSC (d := d)
  have := metrizableSpace_famLSC (d := d)
  refine IsSeqClosed.isClosed fun x y hx hlim => ?_
  have h1 : ∀ F, Tendsto (fun k => (x k).1 F) atTop (𝓝 (y.1 F)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim)
  have h2 : ∀ F, Tendsto (fun k => (x k).2 F) atTop (𝓝 (y.2 F)) := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim)
  refine ⟨fun F p => ?_, fun F F₀ h p => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 (h1 F)).2 p
    rw [← hq'.liminf_eq]
    exact (((lscOn_tendsto_iff _ _ _).1 (h2 F)).1 q p hq).trans (liminf_le_liminf (Eventually.of_forall fun k => (hx k).1 F (q k)))
  · obtain ⟨q, hq, hq'⟩ := ((lscOn_tendsto_iff _ _ _).1 (h2 F₀)).2 p
    rw [← hq'.liminf_eq]
    exact (((lscOn_tendsto_iff _ _ _).1 (h1 F)).1 (fun k => incl h (q k)) (incl h p) (((continuous_incl h).tendsto p).comp hq)).trans
      (liminf_le_liminf (Eventually.of_forall fun k => (hx k).2 F F₀ h (q k)))

theorem Rl_psi {M : FamLSC d} (h : ∀ (F F₀ : Polycube d) (h : F₀.Inside F) (p : F₀.1 × F₀.1), M F (incl h p) ≤ M F₀ p) : Rl M (psi M) :=
  ⟨fun F p => iSup₂_le fun F' hF' => h F' F hF' p, fun F F₀ hF p => le_iSup₂ (f := fun (F' : Polycube d) (h : F₀.Inside F') => M F' (inclIn h p)) F hF⟩

theorem mem_sandwich_of_Rl {M M' : FamLSC d} (hr : IsLocallyRegular (famMet M)) (hf : (famMet M).fam = psi M) (h : Rl M M') :
    M' ∈ sandwichSet (famMet M) := by
  have e : ∀ (F : Polycube d) (p : F.1 × F.1), intDist (famMet M) F p.1 p.2 = psi M F p := fun F p => by
    rw [← hf]; exact (hr.fam_apply F p).symm
  refine ⟨fun F p => ?_, fun F F₀ hF p => ?_⟩
  · rw [e]; exact iSup₂_le fun F' hF' => h.2 F' F hF' p
  · rw [e]; exact (h.1 F (incl hF p)).trans (le_iSup₂ (f := fun (F' : Polycube d) (h : F₀.Inside F') => M F' (inclIn h p)) F hF)

theorem good_anti {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F)))
    (F F₀ : Polycube d) (h : F₀.Inside F) (p : F₀.1 × F₀.1) : M F (incl h p) ≤ M F₀ p := by
  rw [← ev_eq M p, ← ev_eq M (incl h p)]
  rcases eq_top_or_lt_top (ev M F₀ p.1 p.2) with ht | ht
  · rw [ht]; exact le_top
  · exact ev_le hD.reg hM ((apr_ev hD.reg hM ht).mono (h.trans interior_subset) le_rfl)

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem ae_Rl.{u} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {e : Env d} (he : e ∈ S.limitSet ξ) : ∀ᵐ p ∂(e.2.2 0).toMeasure, Rl p.2.1 (psi p.2.1) ∧ Rl p.2.2 (psi p.2.2) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  obtain ⟨t, s, ht, hs, h⟩ := he
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (e.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hX : ∀ n, Measurable fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam) := fun n =>
    (measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))
  filter_upwards [ae_good hd K hξ hq S ht hX h0 (g := Prod.fst) continuous_fst measurable_fst,
    ae_good hd K hξ hq S hs hX h0 (g := Prod.snd) continuous_snd measurable_snd] with p h1 h2
  obtain ⟨n, ω, hD, hlim⟩ := h1
  obtain ⟨n', ω', hD', hlim'⟩ := h2
  exact ⟨Rl_psi (good_anti hD (tendsto_pi_nhds.1 hlim)), Rl_psi (good_anti hD' (tendsto_pi_nhds.1 hlim'))⟩

theorem limit_sets (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {ω : ℕ → S.limitSet ξ} {ω₀ : S.limitSet ξ} (hω : Tendsto ω atTop (𝓝 ω₀)) (hDE : ∀ᵐ p ∂(S.canon ξ).law ω₀, p.2.1 = p.2.2)
    (G : ℕ → Set (Triple d)) (hG : ∀ X : ExtMetric (Space d), IsLocallyRegular X → ∀ (n : ℕ → ℕ) (p : ℕ → Triple d), Tendsto n atTop atTop →
      (∀ i, p i ∈ G (n i)) → SwLim (fun i => (p i).2.1) X → SwLim (fun i => (p i).2.2) X → False) :
    Tendsto (fun k => (S.canon ξ).law (ω k) (G k)) atTop (𝓝 0) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have hpr : ∀ e : S.limitSet ξ, IsProbabilityMeasure (e.1.2.2 0).toMeasure := fun e => isProbabilityMeasure_of_mem (snd_mem_of_mem_limitSet S hξ.le e.2 0)
  have hpr' : ∀ e : S.limitSet ξ, IsProbabilityMeasure ((e.1.2.2 0).toMeasure.map Prod.snd) := fun e =>
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 (hpr e)
  let μ : S.limitSet ξ → ProbabilityMeasure (FamLSC d × FamLSC d) := fun e => ⟨(e.1.2.2 0).toMeasure.map Prod.snd, hpr' e⟩
  have hμ : Tendsto (fun k => μ (ω k)) atTop (𝓝 (μ ω₀)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
    have hc : Continuous fun e : S.limitSet ξ => e.1.2.2 0 := (continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have h1 := noiseLaw_tendsto_iff.1 ((hc.tendsto ω₀).comp hω) 0 Fin.elim0 (φ.compContinuous ⟨fun q => q.2, continuous_snd⟩)
    have e : ∀ e : S.limitSet ξ, ∫ x, φ x ∂(μ e : Measure (FamLSC d × FamLSC d)) = ∫ p, φ p.2 ∂(e.1.2.2 0).toMeasure := fun e =>
      integral_map measurable_snd.aemeasurable φ.continuous.measurable.aestronglyMeasurable
    simp only [e]
    exact h1
  let f : Triple d → FamLSC d × FamLSC d := fun p => (p.2.1.fam, p.2.2.fam)
  have hf : Measurable f := (measurable_fam.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_fam.comp (measurable_snd.comp measurable_snd))
  let R : Set ((FamLSC d × FamLSC d) × (FamLSC d × FamLSC d)) := {x | Rl x.1.1 x.2.1 ∧ Rl x.1.2 x.2.2}
  have hR : IsClosed R := by
    have h1 : Continuous fun x : (FamLSC d × FamLSC d) × (FamLSC d × FamLSC d) => (x.1.1, x.2.1) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun x : (FamLSC d × FamLSC d) × (FamLSC d × FamLSC d) => (x.1.2, x.2.2) :=
      (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    exact (isClosed_Rl.preimage h1).inter (isClosed_Rl.preimage h2)
  have hae : ∀ᵐ x ∂(ω₀.1.2.2 0).toMeasure, ¬ ∃ (n : ℕ → ℕ) (z : ℕ → FamLSC d × FamLSC d) (y' : FamLSC d × FamLSC d),
      Tendsto n atTop atTop ∧ (∀ i, z i ∈ f '' G (n i)) ∧ Tendsto z atTop (𝓝 y') ∧ (x.2, y') ∈ R := by
    filter_upwards [ae_limit_law hd hξ hq S ω₀.2, ae_of_ae_map (aemeasurable_canon hd hξ hq S ω₀.2) hDE] with x h3 h4
    rintro ⟨n, z, y', hn, hz, hlim, hxy⟩
    choose p hp hpz using hz
    have h5 : famMet x.2.1 = famMet x.2.2 := h4
    have h6 : Tendsto (fun i => f (p i)) atTop (𝓝 y') := by simp only [hpz]; exact hlim
    refine hG (famMet x.2.1) h3.1.1 n p hn hp ⟨y'.1, mem_sandwich_of_Rl h3.1.1 h3.1.2 hxy.1, tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h6)⟩
      ⟨y'.2, ?_, tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h6)⟩
    rw [h5]
    exact mem_sandwich_of_Rl h3.2.1 h3.2.2 hxy.2
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨A, hA, hFA, hle⟩ := exists_closed hμ measurable_snd rfl hR (fun k => f '' G k) hae hε
  filter_upwards [hFA, hle] with k h1 h2
  have hs : MeasurableSet (f ⁻¹' A) := hf hA.measurableSet
  refine (measure_mono (fun p hp => h1 ⟨p, hp, rfl⟩ : G k ⊆ f ⁻¹' A)).trans ?_
  change (((ω k).1.2.2 0).toMeasure.map fun p => (p.1, famMet p.2.1, famMet p.2.2)) (f ⁻¹' A) ≤ ε
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_canon hd hξ hq S (ω k).2) hs]
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply (μ := ((ω k).1.2.2 0).toMeasure) measurable_snd.aemeasurable _).trans h2)
  filter_upwards [ae_limit_law hd hξ hq S (ω k).2, ae_Rl hd hξ hq S (ω k).2] with p h3 h4 hp
  have hp' : ((famMet p.2.1).fam, (famMet p.2.2).fam) ∈ A := hp
  rw [h3.1.2, h3.2.2] at hp'
  exact ⟨_, hp', h4⟩

end NonposCharge.Proofs.Clo12
