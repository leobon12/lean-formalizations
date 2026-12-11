import GMCTilings.Limit.Prop710
import GMCTilings.Skorokhod.Transfer

/-!
# The conditional coupling of the two clocks: (1.4) of Theorem 1.1 (T7, Lemma 7.11, completion of the proof)

On one walk with marks, `X = Y ∘ λ`. If `λ` is near the identity on `[0, T]` (Proposition 7.4, `UnifDev`) and `Y` has small modulus of continuity on `[0, T + 1]`, then `X` and `Y` are close. The modulus of `Y` is controlled by the modulus of the LBM through `d^Pr`, on the closed event
`modEvent`, with no tightness argument (ARCHITECTURE §3.6). No measurability of the coupling probability in the field is needed: only inclusions of events, with `P` as an outer measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ}

/-- `ω_f(L, r) ≥ a`. -/
def modEvent (d : ℕ) (L : ℝ≥0) (r a : ℝ) : Set (PathSpace d) :=
  {f | ∃ u v : ℝ≥0, u ≤ L ∧ v ≤ L ∧ |(u : ℝ) - v| ≤ r ∧ a ≤ ‖f.path u - f.path v‖}

lemma isClosed_modEvent (L : ℝ≥0) (r a : ℝ) : IsClosed (modEvent d L r a) := by
  have hcomp : CompactSpace (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) := by
    have : CompactSpace (Icc (0 : ℝ≥0) L) := isCompact_iff_compactSpace.1 isCompact_Icc
    infer_instance
  have hset : modEvent d L r a = Prod.snd '' {p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d |
      |((p.1.1 : ℝ≥0) : ℝ) - (p.1.2 : ℝ≥0)| ≤ r ∧ a ≤ ‖p.2.path p.1.1 - p.2.path p.1.2‖} := by
    ext f
    constructor
    · rintro ⟨u, v, hu, hv, h1, h2⟩
      exact ⟨((⟨u, zero_le, hu⟩, ⟨v, zero_le, hv⟩), f), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨⟨u, v⟩, g⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨u, v, u.2.2, v.2.2, h1, h2⟩
  have h1 : Continuous fun p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d => p.2.path :=
    PathSpace.continuous_path.comp continuous_snd
  have hu : Continuous fun p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d => (p.1.1 : ℝ≥0) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hv : Continuous fun p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d => (p.1.2 : ℝ≥0) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hclosed : IsClosed {p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d |
      |((p.1.1 : ℝ≥0) : ℝ) - (p.1.2 : ℝ≥0)| ≤ r ∧ a ≤ ‖p.2.path p.1.1 - p.2.path p.1.2‖} := by
    have c1 : Continuous fun p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d => |((p.1.1 : ℝ≥0) : ℝ) - (p.1.2 : ℝ≥0)| :=
      ((NNReal.continuous_coe.comp hu).sub (NNReal.continuous_coe.comp hv)).abs
    have c2 : Continuous fun p : (Icc (0 : ℝ≥0) L × Icc (0 : ℝ≥0) L) × PathSpace d => ‖p.2.path p.1.1 - p.2.path p.1.2‖ :=
      ((h1.eval hu).sub (h1.eval hv)).norm
    exact (isClosed_le c1 continuous_const).inter (isClosed_le continuous_const c2)
  rw [hset]
  exact isClosedMap_snd_of_compactSpace _ hclosed

/-- For a law on paths, the modulus event vanishes as `r → 0`. -/
lemma tendsto_modEvent (X : Measure (PathSpace d)) [IsFiniteMeasure X] (L : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => X (modEvent d L (1 / ((k : ℝ) + 1)) a)) atTop (𝓝 0) := by
  have hanti : Antitone fun k : ℕ => modEvent d L (1 / ((k : ℝ) + 1)) a := by
    intro j k hjk f hf
    obtain ⟨u, v, hu, hv, h1, h2⟩ := hf
    refine ⟨u, v, hu, hv, h1.trans ?_, h2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
  have hinter : ⋂ k : ℕ, modEvent d L (1 / ((k : ℝ) + 1)) a = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun f hf => ?_
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L)).uniformContinuousOn_of_continuous f.path.continuous.continuousOn
    obtain ⟨δ, hδ, hδa⟩ := Metric.uniformContinuousOn_iff.1 huc a ha
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨u, v, hu, hv, h1, h2⟩ := mem_iInter.1 hf k
    have hd : dist u v < δ := by
      rw [NNReal.dist_eq]
      exact h1.trans_lt hk
    have := hδa u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ hd
    rw [dist_eq_norm] at this
    exact absurd h2 (not_le.2 this)
  have hlim := tendsto_measure_iInter_atTop (μ := X)
    (fun k : ℕ => (isClosed_modEvent L (1 / ((k : ℝ) + 1)) a).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at hlim

/-- `ρ(f, g) < 2^{-(T+1)} c` forces `sup_{t ≤ T+1} |f t - g t| < c`, for `c ≤ 1`. -/
lemma edist_apply_lt_of_edist_lt {T : ℕ} {c : ℝ≥0∞} (hc : c ≤ 1) {f g : PathSpace d} (h : edist f g < 2⁻¹ ^ (T + 1) * c) {t : ℝ≥0} (ht : t ≤ (T + 1 : ℕ)) :
    edist (f.path t) (g.path t) < c := by
  by_contra hcon
  rw [not_lt] at hcon
  have hw : c ≤ PathSpace.windowDist (T + 1) f g :=
    le_min hc (hcon.trans (le_iSup₂_of_le t ht le_rfl))
  have := PathSpace.mul_windowDist_le_edist T f g
  exact absurd h (not_lt.2 ((mul_le_mul_right hw _).trans this))

/-- A path close to one with a large increment has a large increment. -/
lemma thickening_modEvent_subset {T : ℕ} {r a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {δ : ℝ} (hδ : ENNReal.ofReal δ ≤ 2⁻¹ ^ (T + 1) * ENNReal.ofReal b) :
    thickening δ (modEvent d (T + 1 : ℕ) r a) ⊆ modEvent d (T + 1 : ℕ) r (a - 2 * b) := by
  intro g hg
  rw [mem_thickening_iff_infEDist_lt, infEDist_lt_iff] at hg
  obtain ⟨f, ⟨u, v, hu, hv, h1, h2⟩, hgf⟩ := hg
  have hclose : edist g f < 2⁻¹ ^ (T + 1) * ENNReal.ofReal b := hgf.trans_le hδ
  have hc : ENNReal.ofReal b ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hb1
  have hbound : ∀ t : ℝ≥0, t ≤ (T + 1 : ℕ) → ‖g.path t - f.path t‖ < b := fun t ht => by
    have := edist_apply_lt_of_edist_lt hc hclose ht
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hb, dist_eq_norm] at this
    exact this
  refine ⟨u, v, hu, hv, h1, ?_⟩
  have hu' := hbound u hu
  have hv' := hbound v hv
  have htri : ‖f.path u - f.path v‖ ≤ ‖g.path u - g.path v‖ + ‖g.path u - f.path u‖ + ‖g.path v - f.path v‖ := by
    have e : f.path u - f.path v = (g.path u - g.path v) - (g.path u - f.path u) + (g.path v - f.path v) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _)) le_rfl)
  linarith

/-- **`X = Y ∘ λ` and closeness of `X` and `Y`** (Lemma 7.11(b), pathwise). -/
lemma edist_interp_natPath_le {A : ℕ → ℝ≥0} (hA : GoodTimes A) (x : ℕ → Euc d) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {T N : ℕ}
    (hN : (T : ℝ≥0) / t₀ < N) {r a : ℝ} (hr1 : r ≤ 1) (hr : ∀ n ≤ N, |(A n : ℝ) - n * t₀| ≤ r)
    (hmod : natPath A x ∉ modEvent d (T + 1 : ℕ) r a) :
    edist (interpPath t₀ x) (natPath A x) ≤ ENNReal.ofReal a + 2⁻¹ ^ T := by
  refine PathSpace.edist_le_of_forall_le fun t ht => ?_
  rw [interpPath_apply_eq hA, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hcon
  rw [not_le] at hcon
  refine hmod ⟨timeLine A (t / t₀), t, ?_, ?_, ?_, hcon.le⟩
  all_goals
    have hdiv : t / t₀ ≤ (T : ℝ≥0) / t₀ := div_le_div_of_nonneg_right ht ht₀.le
    have habs := abs_timeLine_sub_le hA.monotone ht₀ (hdiv.trans_lt hN) hr
  · have h1 := (abs_le.1 habs).2
    have h2 : (t : ℝ) ≤ T := by exact_mod_cast ht
    have : (timeLine A (t / t₀) : ℝ) ≤ ((T + 1 : ℕ) : ℝ≥0) := by
      push_cast
      linarith
    exact_mod_cast this
  · refine ht.trans ?_
    exact_mod_cast Nat.le_succ T
  · exact habs

/-- The natural-clock map is a.e. measurable. -/
lemma IsWalkLaw.aemeasurable_natMap {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) (ν : Measure (Euc d)) (ho : o ∈ S) (hS : S.Countable)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : AEMeasurable (natMap ν S) (L.prod expIid) := by
  have := hL.prob
  refine ⟨natOnNuclei S ν ∘ Prod.map (toSeq ho) id,
    (measurable_natOnNuclei ν hS).comp ((measurable_toSeq hS ho).prodMap measurable_id), ?_⟩
  have hae : ∀ᵐ p ∂L.prod expIid, ∀ i, p.1 i ∈ S := Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hS ho hπ)
  filter_upwards [hae] with p hp
  have hc := coe_toSeq ho hp
  change natPath _ p.1 = natPath _ fun j => (toSeq ho p.1 j : Euc d)
  rw [hc]
  congr 2
  funext j
  change holdScale ν S (p.1 j) * p.2 j = holdScale ν S (toSeq ho p.1 j) * p.2 j
  rw [show (toSeq ho p.1 j : Euc d) = p.1 j from congrFun hc j]

/-- Convergence in probability of a sum. -/
lemma TendstoZeroInProb.of_le_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D D₁ D₂ : ℝ → Ω → ℝ≥0∞} (h₁ : TendstoZeroInProb P D₁) (h₂ : TendstoZeroInProb P D₂)
    (hle : ∀ ε ω, D ε ω ≤ D₁ ε ω + D₂ ε ω) : TendstoZeroInProb P D := by
  intro η hη
  have hsum := (h₁ (η / 2) (by positivity)).add (h₂ (η / 2) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun ε => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  have hω' : ENNReal.ofReal η ≤ D ε ω := hω
  have h3 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have := hω'.trans (hle ε ω)
  rw [h3] at this
  exact absurd this (not_le.2 (ENNReal.add_lt_add hcon.1 hcon.2))

section Cone

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

/-- The law of the walk with marks: `Q = P^ξ ⊗ Exp(1)^ℕ`. -/
noncomputable def markedWalk (S : Set (Euc d)) : Measure ((ℕ → Euc d) × (ℕ → ℝ)) := (walkTrajLaw S).prod expIid

/-- **The coupling on one configuration.** If `X` and `Y` are far apart, then the clocks are far apart, or `Y` has a large modulus. -/
lemma markedWalk_far_le {M ν : Measure (Euc d)} (hmb : IsMassBounded M ν) {S : Set (Euc d)} (hS : GoodChain ν S) {Nε : ℝ} (hNε : 1 ≤ Nε) {Z : ℝ≥0∞} (hZ : 0 < Z.toReal)
    {t₀ : ℝ≥0} (ht₀pos : 0 < t₀) (ht₀ : (t₀ : ℝ) = 2 / Z.toReal / Nε) {T : ℕ} {r a : ℝ} (hr1 : r ≤ 1) {ρ : ℝ≥0∞}
    (hρ : ENNReal.ofReal a + 2⁻¹ ^ T < ρ) :
    markedWalk S {q | ρ ≤ edist (interpPath t₀ q.1) (natMap ν S q)} ≤
      clockLaw (ENNReal.ofReal Nε • ν) S (UnifDev Z Nε ((T : ℝ) * Z.toReal / 2 + 2) (r / 2)) + natWalkLaw ν S (modEvent d (T + 1 : ℕ) r a) := by
  classical
  have hNεpos : 0 < Nε := by linarith
  set c := ENNReal.ofReal Nε with hc
  have hL := hS.walk
  have hgood := hS.good
  have := hL.prob
  have hae := hL.aemeasurable_speedSeq hgood.countable hgood.root_mem.1 hgood.pi (c • ν)
  have hm : AEMeasurable (Prod.map (speedSeq (c • ν) S) id : (ℕ → Euc d) × (ℕ → ℝ) → _) (markedWalk S) :=
    (hae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have hnm := hL.aemeasurable_natMap ν hgood.root_mem.1 hgood.countable hgood.pi
  have hE₁ := measurableSet_unifDev Z Nε ((T : ℝ) * Z.toReal / 2 + 2) (r / 2)
  have hE₂ : MeasurableSet (modEvent d (T + 1 : ℕ) r a) := (isClosed_modEvent _ _ _).measurableSet
  have hcl : clockLaw (c • ν) S (UnifDev Z Nε ((T : ℝ) * Z.toReal / 2 + 2) (r / 2)) =
      markedWalk S (Prod.map (speedSeq (c • ν) S) id ⁻¹' UnifDev Z Nε ((T : ℝ) * Z.toReal / 2 + 2) (r / 2)) := by
    rw [clockLaw, map_prod_eq_of_aemeasurable hae expIid]
    exact Measure.map_apply_of_aemeasurable hm hE₁
  have hnat : natWalkLaw ν S (modEvent d (T + 1 : ℕ) r a) = markedWalk S (natMap ν S ⁻¹' modEvent d (T + 1 : ℕ) r a) :=
    Measure.map_apply_of_aemeasurable hnm hE₂
  rw [hcl, hnat]
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  have hmem : ∀ᵐ q ∂markedWalk S, ∀ i, q.1 i ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hgood.countable hgood.root_mem.1 hgood.pi)
  have hepos : ∀ᵐ q ∂markedWalk S, ∀ j, 0 < q.2 j := Measure.quasiMeasurePreserving_snd.ae ae_expIid_pos
  filter_upwards [hS.nonexplosive, hmem, hepos] with q hA hqS hqe hfar
  by_contra hcon
  simp only [mem_union, not_or, mem_preimage] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨x, e⟩ := q
  simp only at hA hqS hqe hfar h1
  have hg : ∀ j, speedRatio ν S (x j) ≠ 0 ∧ speedRatio ν S (x j) ≠ ⊤ := fun j => speedRatio_ne hmb hgood (hqS j)
  set g : ℕ → ℝ≥0∞ := fun j => speedRatio ν S (x j) with hgdef
  set A := jumpTimes fun j => holdScale ν S (x j) * e j with hAdef
  have hfunE : (fun j => holdScale ν S (x j) * e j) = fun j => 2 * (g j).toReal * e j := rfl
  have hsp : speedSeq (c • ν) S x = fun j => c * g j := by
    funext j
    exact speedRatio_smul c ν S (x j)
  have hscale : ∀ n, clockReal (speedSeq (c • ν) S x, e) n = Nε * clockReal (g, e) n := by
    intro n
    have hmul : clockSum (speedSeq (c • ν) S x, e) n = c * clockSum (g, e) n := by
      simp only [clockSum, hsp, Finset.mul_sum, mul_assoc]
    rw [clockReal, hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hNεpos.le]
    rfl
  have hAval : ∀ n, (A n : ℝ) = 2 * clockReal (g, e) n := fun n => by
    rw [hAdef, hfunE]
    exact coe_jumpTimes_eq (fun j => (hg j).2) (fun j => (hqe j).le) n
  set N := ⌈(T : ℝ≥0) / t₀⌉₊ + 1 with hN
  have hNlt : (T : ℝ≥0) / t₀ < N := by
    rw [hN]
    push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have ht₀r : (0 : ℝ) < t₀ := by exact_mod_cast ht₀pos
  have hNle : (N : ℝ) ≤ ((T : ℝ) * Z.toReal / 2 + 2) * Nε := by
    have h1' : ((⌈(T : ℝ≥0) / t₀⌉₊ : ℕ) : ℝ) < (T : ℝ) / t₀ + 1 := by
      have := Nat.ceil_lt_add_one (zero_le : (0 : ℝ≥0) ≤ (T : ℝ≥0) / t₀)
      exact_mod_cast this
    have h2' : (T : ℝ) / t₀ = (T : ℝ) * Z.toReal / 2 * Nε := by
      rw [ht₀]
      field_simp
    rw [hN]
    push_cast
    nlinarith
  have hr : ∀ n ≤ N, |(A n : ℝ) - n * t₀| ≤ r := by
    intro n hn
    have hnle : (n : ℝ) ≤ ((T : ℝ) * Z.toReal / 2 + 2) * Nε := le_trans (by exact_mod_cast hn) hNle
    have hnot : |clockReal (speedSeq (c • ν) S x, e) n / Nε - 1 / Z.toReal * ((n : ℝ) / Nε)| < r / 2 := by
      by_contra hc2
      exact h1 ⟨n, hnle, not_lt.1 hc2⟩
    have hid : (A n : ℝ) - n * t₀ = 2 * (clockReal (speedSeq (c • ν) S x, e) n / Nε - 1 / Z.toReal * ((n : ℝ) / Nε)) := by
      rw [hAval, hscale, ht₀]
      field_simp
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hclose := edist_interp_natPath_le hA x ht₀pos hNlt hr1 hr h2
  exact absurd (hfar.trans hclose) (not_le.2 hρ)

/-- The interpolated walk law is the first image of the marked walk. -/
lemma map_markedWalk_interp (S : Set (Euc d)) [IsProbabilityMeasure (walkTrajLaw S)] (t₀ : ℝ≥0) :
    (markedWalk S).map (fun q => interpPath t₀ q.1) = interpWalkLaw S t₀ := by
  have h1 : (markedWalk S).map Prod.fst = walkTrajLaw S := by
    simp [markedWalk]
  have h2 : (fun q : (ℕ → Euc d) × (ℕ → ℝ) => interpPath t₀ q.1) = interpPath t₀ ∘ Prod.fst := rfl
  rw [h2, ← Measure.map_map (measurable_interpPath t₀) measurable_fst, h1]
  rfl

namespace ConeData

variable (D : ConeData d γ P h G)

include D

/-- The scale `N_ε` and the time of one step. -/
lemma stepTime_spec {ε : ℝ} (hε : 0 < ε) :
    0 < stepTime d γ (normalizer d γ (P.map h)) ε ∧
    ((stepTime d γ (normalizer d γ (P.map h)) ε : ℝ≥0) : ℝ) = 2 / (normalizer d γ (P.map h)).toReal / ε ^ (-theta d γ) := by
  obtain ⟨hZ0, hZtop⟩ := D.inputs.normalizer d γ D.range Ω _ P inferInstance h D.cone
  have hZr : 0 < (normalizer d γ (P.map h)).toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  have hval : 2 / (normalizer d γ (P.map h)).toReal * ε ^ theta d γ = 2 / (normalizer d γ (P.map h)).toReal / ε ^ (-theta d γ) := by
    rw [Real.rpow_neg hε.le, div_inv_eq_mul]
  have hpos : 0 < 2 / (normalizer d γ (P.map h)).toReal * ε ^ theta d γ := mul_pos (by positivity) (Real.rpow_pos_of_pos hε _)
  refine ⟨Real.toNNReal_pos.2 hpos, ?_⟩
  rw [stepTime, Real.coe_toNNReal _ hpos.le, hval]

/-- **The clocks couple (Lemma 7.11, Proposition 7.4).** Given the convergence of the natural-clock laws, the laws of `X^ε` and `Y^ε` given `(h, P^ε)` are close in probability. -/
theorem tendstoZeroInProb_interp_nat {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) (stepTime d γ (normalizer d γ (P.map h)) ε))
      (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) := by
  classical
  intro η hη
  set Z := normalizer d γ (P.map h) with hZdef
  obtain ⟨hZ0, hZtop⟩ := D.inputs.normalizer d γ D.range Ω _ P inferInstance h D.cone
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0.ne' hZtop.ne
  refine ENNReal.tendsto_nhds_zero.2 fun τ hτ => ?_
  by_cases hτtop : τ = ⊤
  · simp [hτtop]
  have hτ₃ : 0 < τ / 3 := ENNReal.div_pos hτ.ne' (by simp)
  -- parameters
  set ρ := ENNReal.ofReal (η / 2) with hρdef
  have hη8 : 0 < η / 8 := by positivity
  set a := min (η / 8) 1 with ha
  have hapos : 0 < a := lt_min hη8 one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (2⁻¹ : ℝ≥0∞) ^ T < ENNReal.ofReal (η / 4) := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by simp [ENNReal.inv_lt_one])
    exact (h0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).exists
  have hρa : ENNReal.ofReal a + 2⁻¹ ^ T < ρ := by
    have h1 : ENNReal.ofReal a ≤ ENNReal.ofReal (η / 8) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have h2 : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) = ρ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hρdef]
      congr 1
      ring
    have h3 : ENNReal.ofReal (η / 8) ≤ ENNReal.ofReal (η / 4) := ENNReal.ofReal_le_ofReal (by linarith)
    calc _ < ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top (h1.trans h3) hT
      _ = ρ := h2
  set b := a / 4 with hb
  have hbpos : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have hsmallpos : 0 < (2⁻¹ : ℝ≥0∞) ^ (T + 1) * ENNReal.ofReal b :=
    ENNReal.mul_pos (pow_ne_zero _ (by simp)) (ENNReal.ofReal_pos.2 hbpos).ne'
  have hsmalltop : (2⁻¹ : ℝ≥0∞) ^ (T + 1) * ENNReal.ofReal b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top
  set δ := min (η / 8) ((2⁻¹ : ℝ≥0∞) ^ (T + 1) * ENNReal.ofReal b).toReal with hδ
  have hδpos : 0 < δ := lt_min hη8 (ENNReal.toReal_pos hsmallpos.ne' hsmalltop)
  have hδsmall : ENNReal.ofReal δ ≤ 2⁻¹ ^ (T + 1) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal hsmalltop]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hδ8 : ENNReal.ofReal δ ≤ ENNReal.ofReal (η / 8) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hsubmod : ∀ r : ℝ, thickening δ (modEvent d (T + 1 : ℕ) r a) ⊆ modEvent d (T + 1 : ℕ) r (a / 2) := by
    intro r
    have := thickening_modEvent_subset (d := d) (T := T) (r := r) (a := a) hbpos hb1 hδsmall
    have hid : a - 2 * b = a / 2 := by rw [hb]; ring
    rwa [hid] at this
  -- the modulus of the limit
  obtain ⟨L₁, hL₁m, hL₁f, hL₁⟩ := D.exists_lbmVersion
  set θ₀ := ENNReal.ofReal (η / 8) with hθ₀
  have hθ₀pos : 0 < θ₀ := ENNReal.ofReal_pos.2 hη8
  let Ak : ℕ → Set Ω := fun k => {ω | θ₀ ≤ L₁ (h ω) (modEvent d (T + 1 : ℕ) (1 / ((k : ℝ) + 1)) (a / 2))}
  have hAkm : ∀ k, MeasurableSet (Ak k) := fun k =>
    measurableSet_le measurable_const ((Measure.measurable_coe (isClosed_modEvent _ _ _).measurableSet).comp (hL₁m.comp D.cone.measurable))
  have hAk : Tendsto (fun k => P (Ak k)) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually hAkm (ae_of_all _ fun ω => ?_)
    have := hL₁f (h ω)
    have hlim := tendsto_modEvent (L₁ (h ω)) ((T + 1 : ℕ) : ℝ≥0) (a := a / 2) (by positivity)
    filter_upwards [hlim.eventually (gt_mem_nhds hθ₀pos)] with k hk hmem
    exact absurd hmem (not_le.2 hk)
  obtain ⟨k, hk⟩ := (hAk.eventually (gt_mem_nhds hτ₃)).exists
  set r : ℝ := 1 / ((k : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  -- the clocks
  set M' : ℝ := (T : ℝ) * Z.toReal / 2 + 2 with hM'
  set x := ENNReal.ofReal (η / 4) with hx
  have hxpos : 0 < x := ENNReal.ofReal_pos.2 (by positivity)
  have hU := D.tendsto_unifDev_intensity hcox M' (ρ := r / 2) (by positivity)
  have hU' : Tendsto (fun ε : ℝ => (∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))
      (UnifDev Z (ε ^ (-theta d γ)) M' (r / 2)) ∂P) / x) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hU (Or.inr hxpos.ne')
    simpa using this
  -- the natural-clock limit
  have hδ710 := D.tendstoZeroInProb_nat hcox δ hδpos
  filter_upwards [hU'.eventually (gt_mem_nhds hτ₃), hδ710.eventually (gt_mem_nhds hτ₃), Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with ε hε1 hε2 hε3
  have hε : 0 < ε := hε3.1
  have hNε : 1 ≤ ε ^ (-theta d γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε3.2.le (by linarith [D.range.theta_pos])
  obtain ⟨ht₀pos, ht₀⟩ := D.stepTime_spec hε
  rw [← hZdef] at ht₀pos ht₀
  set t₀ := stepTime d γ Z ε with ht₀def
  set U₀ : Ω → ℝ≥0∞ := fun ω => clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))
      (UnifDev Z (ε ^ (-theta d γ)) M' (r / 2)) with hU₀
  have hU₀m : AEMeasurable U₀ P := D.aemeasurable_clockLaw hε (hcox ε hε) (measurableSet_unifDev _ _ _ _)
  have hMarkov : P {ω | x ≤ U₀ ω} ≤ (∫⁻ ω, U₀ ω ∂P) / x := meas_ge_le_lintegral_div hU₀m hxpos.ne' ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal η ≤ levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) t₀) (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)))} ≤ᵐ[P]
      (Ak k ∪ {ω | x ≤ U₀ ω}) ∪ {ω | ENNReal.ofReal δ ≤ levyProkhorovEDist (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) (lbmLaw (gmc (alpha d γ) (h ω)))} := by
    filter_upwards [D.ae_goodChain_pts hcox hε, D.hmass, hL₁] with ω hgc hmb hL₁ω hmem
    by_contra hcon
    simp only [mem_union, not_or, mem_ofPred_eq, not_le] at hcon
    obtain ⟨⟨hcA, hcU⟩, hcd⟩ := hcon
    have hmem' : ENNReal.ofReal η ≤ levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) t₀) (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) := hmem
    obtain ⟨hN, hchain⟩ := hgc
    set S := nuclei (pts ε ω) with hS
    set ν := gmc (alpha d γ) (h ω) with hν
    have hprob := hchain.walk.prob
    have hbound := markedWalk_far_le hmb hchain hNε hZr ht₀pos ht₀ hr1 hρa
    have hnatlt : natWalkLaw ν S (modEvent d (T + 1 : ℕ) r a) < ENNReal.ofReal (η / 8) + ENNReal.ofReal (η / 8) := by
      have hfin := hchain.isProbabilityMeasure
      have hE₂ : MeasurableSet (modEvent d (T + 1 : ℕ) r a) := (isClosed_modEvent _ _ _).measurableSet
      have h1 := left_measure_le_of_levyProkhorovEDist_lt hcd hE₂
      rw [ENNReal.toReal_ofReal hδpos.le] at h1
      have h2 : lbmLaw ν (thickening δ (modEvent d (T + 1 : ℕ) r a)) ≤ lbmLaw ν (modEvent d (T + 1 : ℕ) r (a / 2)) := measure_mono (hsubmod r)
      have h3 : lbmLaw ν (modEvent d (T + 1 : ℕ) r (a / 2)) < θ₀ := by
        have := hcA
        simp only [Ak, mem_ofPred_eq, not_le, hL₁ω] at this
        exact this
      calc _ ≤ lbmLaw ν (thickening δ (modEvent d (T + 1 : ℕ) r a)) + ENNReal.ofReal δ := h1
        _ < θ₀ + ENNReal.ofReal (η / 8) := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top (h2.trans_lt h3) hδ8
    have hq : markedWalk S {q | ρ ≤ edist (interpPath t₀ q.1) (natMap ν S q)} < ρ := by
      have hsum : x + (ENNReal.ofReal (η / 8) + ENNReal.ofReal (η / 8)) = ρ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), hx, ← ENNReal.ofReal_add (by positivity) (by positivity), hρdef]
        congr 1
        ring
      refine hbound.trans_lt ?_
      rw [← hsum]
      exact ENNReal.add_lt_add hcU hnatlt
    have hUm : AEMeasurable (fun q : (ℕ → Euc d) × (ℕ → ℝ) => interpPath t₀ q.1) (markedWalk S) :=
      ((measurable_interpPath t₀).comp measurable_fst).aemeasurable
    have hVm := hchain.walk.aemeasurable_natMap ν hchain.good.root_mem.1 hchain.good.countable hchain.pi
    have hd := levyProkhorovEDist_map_le_of_coupling_max hUm hVm (ρ := ρ) (q := ρ) hq.le
    rw [map_markedWalk_interp, max_self] at hd
    have hρη : ρ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)
    exact absurd (hmem'.trans hd) (not_le.2 hρη)
  calc P {ω | ENNReal.ofReal η ≤ levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) t₀) (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)))}
      ≤ P ((Ak k ∪ {ω | x ≤ U₀ ω}) ∪ {ω | ENNReal.ofReal δ ≤ levyProkhorovEDist (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) (lbmLaw (gmc (alpha d γ) (h ω)))}) :=
        measure_mono_ae hsub
    _ ≤ P (Ak k) + P {ω | x ≤ U₀ ω} + P {ω | ENNReal.ofReal δ ≤ levyProkhorovEDist (natWalkLaw (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω))) (lbmLaw (gmc (alpha d γ) (h ω)))} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ τ / 3 + τ / 3 + τ / 3 := by
        refine add_le_add (add_le_add hk.le (hMarkov.trans hε1.le)) hε2.le
    _ = τ := ENNReal.add_thirds τ

/-- **(1.4) of Theorem 1.1**, clause (b). -/
theorem tendstoZeroInProb_interp {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P) :
    TendstoZeroInProb P fun ε ω => levyProkhorovEDist (interpWalkLaw (nuclei (pts ε ω)) (stepTime d γ (normalizer d γ (P.map h)) ε)) (lbmLaw (gmc (alpha d γ) (h ω))) :=
  TendstoZeroInProb.of_le_add (D.tendstoZeroInProb_interp_nat hcox) (D.tendstoZeroInProb_nat hcox) fun _ _ => levyProkhorovEDist_triangle _ _ _

end ConeData

end Cone

end GMCTilings
