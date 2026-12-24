import AlmostSureLFPP.SkelVocC
import AlmostSureLFPP.SkelC1
import AlmostSureLFPP.SkelD2

/-!
# Part C, words: sequences of cutoffs, units, one-sided comparison of limits (everything here is proved)

* `W.med o ψ s ε`: the unit of the cutoff `W.cut o`, the median of its crossing cost of `{s ≤ |x| ≤ 2s}`. For a field world it is `aEps ψ κ s` (`med_field`).
* `ConvSeq P ψ φ D`: the path metrics of `φ_n` tend to `D` in probability (lsc topology); `convP_of_seq`: `ConvP` is `ConvSeq` for all sequences of cutoffs.
* `W.Seq o ψ a D Λ p ρ v`: the hypothesis of the rigidity theorems C1, C2 (and of B6n, B8): cutoffs `o n` with radius `ρ n` and normalizers `a n`, depths `v n → ∞`, the package for `o n` at ALL depths `≤ v n` with constants which do not depend on `n`. The radii may grow, `vk (ρ n)/v n → 0` (in the plane they are not in one ball).
* `NearTo P ψ (KUp d C)`, `NearTo P ψ (KLow d C)`: the two halves of `Near` (`near_of_halves`), the conclusions of C4 and C5.
* `resc k ϱ`: the mollifier `ϱ` at the scale `2^{-k}`; `cutoff (resc k ϱ) 2^{-v} = cutoff ϱ 2^{-v-k}` (`field_resc`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Convergence in probability along a sequence -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the path metrics of `e^{ψ φ_n}` tend to `D` in probability in the lsc topology: every subsequence has a subsequence along which they converge almost surely -/
def ConvSeq (P : Measure Ω) (ψ : ℝ) (φ : ℕ → Ω → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => lfppDist ψ (φ (s (t n)) ω) p) (D ω)

theorem lfppDist_nfld {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ : C(Space d, ℝ)) (p : Space d × Space d) : lfppDist ψ (nfld ψ a φ) p = ENNReal.ofReal a⁻¹ * lfppDist ψ φ p :=
  (pathMet_apply ψ (nfld ψ a φ) p.1 p.2).symm.trans (pathMet_nfld hψ ha φ p)

theorem tendsto_dpt {ε : ℕ → Scale} (hε : Tendsto ε atTop Assembly.smallScales) : Tendsto (fun n => dpt (ε n)) atTop atTop := by
  have h1 : Tendsto (fun n => (ε n).1) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ST.tendsto_smallScales.1 hε, Eventually.of_forall fun n => (ε n).2⟩
  exact tendsto_neg_atBot_atTop.comp ((Real.tendsto_logb_nhdsGT_zero one_lt_two).comp h1)

/-- **From sequences to all cutoffs**: convergence along all sequences of depths `v_n → ∞` is convergence through all real `ε ↓ 0` in the sense of `ConvP`. -/
theorem convP_of_seq {ψ : ℝ} (hψ : 0 < ψ) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) {φ : Scale → Ω → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)}
    (h : ∀ v : ℕ → ℝ, Tendsto v atTop atTop → ConvSeq P ψ (fun n ω => nfld ψ (m (dep (v n))) (φ (dep (v n)) ω)) D) : ConvP P ψ m φ D := fun ε hε => by
  obtain ⟨t, ht, H⟩ := h _ (tendsto_dpt hε) id strictMono_id
  refine ⟨t, ht, H.mono fun ω hω => ?_⟩
  simpa only [dep_dpt, id, lfppDist_nfld hψ (hm _)] using hω

end

/-! ### Units -/

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the median of the crossing cost of the shell `{s ≤ |x| ≤ 2s}` for the cutoff `W.cut o ε` -/
def World.med (W : World (d := d) P) (o : Option (Mollifier d)) (ψ s : ℝ) (ε : Scale) : ℝ := (lowerMed P fun ω => crossT (lfppDist ψ (W.cut o ε ω)) s (2 * s)).toReal

/-- For the convolution it is the number `a_ε` of page 1. -/
theorem med_field [IsProbabilityMeasure P] (hd : 2 ≤ d) (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (κ : Mollifier d) (ψ s : ℝ) (ε : Scale) : (World.field h hh).med (some κ) ψ s ε = aEps ψ κ s ε :=
  congrArg ENNReal.toReal (lowerMed_comp' hd hh (ST.measurable_crossT_lfppDist ψ κ s ε).aemeasurable)

/-- the hypothesis of the rigidity theorems C1 and C2: cutoffs `o n` with supports of radius `ρ n`, normalizers `a n`, depths `v n → ∞`, `vk (ρ n) / v n → 0`; each member satisfies `World.Fam` (the package at ALL depths in `[vk (ρ n), v n]`) with constants `Λ`, `p` which do not depend on `n`. It is the hypothesis of B6n and B8. -/
structure World.Seq (W : World (d := d) P) (o : ℕ → Option (Mollifier d)) (ψ : ℝ) (a : ℕ → Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p : ℝ) (ρ v : ℕ → ℝ) : Prop where
  top : Tendsto v atTop atTop
  rad : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)
  fam : ∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p (v n)

theorem World.Seq.subseq {W : World (d := d) P} {o : ℕ → Option (Mollifier d)} {ψ : ℝ} {a : ℕ → Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p : ℝ} {ρ v : ℕ → ℝ}
    (h : W.Seq o ψ a D Λ p ρ v) {t : ℕ → ℕ} (ht : StrictMono t) : W.Seq (fun n => o (t n)) ψ (fun n => a (t n)) D Λ p (fun n => ρ (t n)) fun n => v (t n) :=
  ⟨h.1.comp ht.tendsto_atTop, h.2.comp ht.tendsto_atTop, fun _ => h.3 _⟩

theorem World.Seq.mono {W : World (d := d) P} {o : ℕ → Option (Mollifier d)} {ψ : ℝ} {a : ℕ → Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p p' : ℝ} {ρ v : ℕ → ℝ}
    (h : W.Seq o ψ a D Λ p ρ v) (h0 : 0 < Λ) (hp : p ≤ p') : W.Seq o ψ a D Λ p' ρ v := ⟨h.1, h.2, fun n => (h.3 n).mono h0 le_rfl hp le_rfl⟩

end

/-! ### The two halves of the comparison of limits -/

/-- pairs of sequences with `E_i ≤ C A_i` -/
def KUp (d : ℕ) (C : ℝ) : Set (ℕ → LSC d × LSC d) := {p | ∀ i x, (p i).2 x ≤ ENNReal.ofReal C * (p i).1 x}

/-- pairs of sequences with `C⁻¹ A_i ≤ E_i` -/
def KLow (d : ℕ) (C : ℝ) : Set (ℕ → LSC d × LSC d) := {p | ∀ i x, ENNReal.ofReal C⁻¹ * (p i).1 x ≤ (p i).2 x}

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- `Near` with a closed set `Z` of sequences of pairs in the place of `KComp d C` -/
structure NearTo (P : Measure Ω) (ψ : ℝ) (Z : Set (ℕ → LSC d × LSC d)) (f : ℕ → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) (φ : ℕ → Ω → C(Space d, ℝ)) : Prop where
  meas : ∀ᶠ n in atTop, AEMeasurable (φ n) P
  near : ∀ U : Set (ℕ → LSC d × LSC d), IsOpen U → Z ⊆ U → Tendsto (fun n => P {ω | (fun i => (ewLSC ψ (f i) (D ω), pLSC ψ (φ n ω + f i))) ∉ U}) atTop (𝓝 0)

private theorem isClosed_mul_le (c c' : ℝ≥0∞) (hc : c ≠ ∞) (hc' : c' ≠ ∞) : IsClosed {p : LSC d × LSC d | ∀ x, c * p.1 x ≤ c' * p.2 x} := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  refine IsSeqClosed.isClosed fun p q hp hq x => ?_
  have h1 := (lsc_tendsto_iff _ _).1 ((continuous_fst.tendsto q).comp hq)
  have h2 := (lsc_tendsto_iff _ _).1 ((continuous_snd.tendsto q).comp hq)
  obtain ⟨z, hz, hz'⟩ := h2.2 x
  have h3 := h1.1 z x hz
  have h4 : Tendsto (fun n => c' * (p n).2 (z n)) atTop (𝓝 (c' * q.2 x)) := ENNReal.Tendsto.const_mul hz' (.inr hc')
  calc c * q.1 x ≤ c * liminf (fun n => (p n).1 (z n)) atTop := mul_le_mul_right h3 _
    _ = liminf (fun n => c * (p n).1 (z n)) atTop := (ENNReal.liminf_const_mul_of_ne_top hc).symm
    _ ≤ liminf (fun n => c' * (p n).2 (z n)) atTop := liminf_le_liminf (Eventually.of_forall fun n => hp n _)
    _ = c' * q.2 x := h4.liminf_eq

theorem isClosed_KUp (C : ℝ) : IsClosed (KUp d C) := by
  have h : KUp d C = ⋂ i, (fun p : ℕ → LSC d × LSC d => ((p i).2, (p i).1)) ⁻¹' {p : LSC d × LSC d | ∀ x, 1 * p.1 x ≤ ENNReal.ofReal C * p.2 x} := by ext p; simp [KUp]
  rw [h]
  exact isClosed_iInter fun i => (isClosed_mul_le _ _ ENNReal.one_ne_top ENNReal.ofReal_ne_top).preimage ((continuous_snd.comp (continuous_apply i)).prodMk (continuous_fst.comp (continuous_apply i)))

theorem isClosed_KLow (C : ℝ) : IsClosed (KLow d C) := by
  have h : KLow d C = ⋂ i, (fun p : ℕ → LSC d × LSC d => p i) ⁻¹' {p : LSC d × LSC d | ∀ x, ENNReal.ofReal C⁻¹ * p.1 x ≤ 1 * p.2 x} := by ext p; simp [KLow]
  rw [h]
  exact isClosed_iInter fun i => (isClosed_mul_le _ _ ENNReal.ofReal_ne_top ENNReal.one_ne_top).preimage (continuous_apply i)

/-- **C4 + C5 ⇒ NEAR**, the hypothesis of B2. Both halves have to be about the same unit. -/
theorem near_of_halves {P : Measure Ω} {ψ C C' : ℝ} (hC' : 0 < C') {f : ℕ → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} {φ : ℕ → Ω → C(Space d, ℝ)} (h1 : NearTo P ψ (KUp d C) f D φ) (h2 : NearTo P ψ (KLow d C') f D φ) :
    Near P ψ (max C C') f D φ := ⟨h1.meas, fun U hU hK => by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have hd : Disjoint (KUp d C ∩ Uᶜ) (KLow d C') := disjoint_left.2 fun p hp hp' => hp.2 (hK fun i x =>
    ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hC' (le_max_right _ _))) _).trans (hp' i x), (hp.1 i x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩)
  obtain ⟨V, V', hV, hV', hs, hs', hdis⟩ := normal_separation ((isClosed_KUp C).inter hU.isClosed_compl) (isClosed_KLow C') hd
  have h3 := (h1.near (U ∪ V) (hU.union hV) fun p hp => (em (p ∈ U)).imp_right fun h => hs ⟨hp, h⟩).add (h2.near V' hV' hs')
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact h.1 ⟨hω, fun h' => disjoint_left.1 hdis h' h.2⟩⟩

end

/-- the members of the family are bounded functions; the families of J20g have this property (`GirsDir.bdd`). (For unbounded `f` and `q < 0` the lower half may fail: curves which run far away.) -/
def BddAll (f : ℕ → C(Space d, ℝ)) : Prop := ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B

/-! ### Rescaled mollifiers -/

/-- `x ↦ 2^{kd} ϱ(2^k x)` -/
def resc (k : ℝ) (ϱ : Mollifier d) : Mollifier d := ⟨mollifierTest ϱ (dep k) 0,
  fun x => by rw [mollifierTest_apply]; exact mul_nonneg (inv_nonneg.2 (pow_nonneg (dep k).2.le _)) (ϱ.2.1 _),
  fun x y h => by rw [mollifierTest_apply, mollifierTest_apply, ϱ.2.2.1 _ ((dep k).1⁻¹ • (0 - y)) (by rw [norm_smul, norm_smul, zero_sub, zero_sub, norm_neg, norm_neg, h])],
  integral_mollifierTest ϱ (dep k) 0⟩

theorem field_resc (k v : ℝ) (ϱ : Mollifier d) (g : Distribution d) : mollifiedField (resc k ϱ) (dep v) g = mollifiedField ϱ (dep (v + k)) g := by
  refine ContinuousMap.ext fun x => congrArg g (DFunLike.ext _ _ fun y => ?_)
  rw [mollifierTest_apply, mollifierTest_apply]
  show _ * mollifierTest ϱ (dep k) 0 _ = _
  have e : (dep (v + k)).1 = (dep v).1 * (dep k).1 := by simp only [dep]; rw [neg_add, Real.rpow_add two_pos]
  rw [mollifierTest_apply, ← mul_assoc, e, mul_pow, mul_inv]
  congr 1
  refine ϱ.2.2.1 _ _ ?_
  rw [zero_sub, smul_neg, norm_neg, smul_smul, mul_inv, mul_comm]

end AlmostSureLFPP.Skel
