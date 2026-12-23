import NonposCharge.Proofs.S05MtaClu

/-!
# Lemma 5.5 (`lem:Mtail`): the event `{M_t ≤ m}` is determined by the noise near `Ω`

`𝓡_k` is a condition on finitely many labels, `𝓢_k` on countably many crossings, and `𝓞_k` can be tested on a countable dense set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal unitInterval Pointwise

namespace NonposCharge.Proofs.S05Mta

open S04Edg

variable {d : ℕ}

/-! ### Two general lemmas, for any `σ`-algebra -/

/-- A property of a random set whose complement is in a fixed finite set. -/
theorem measurableSet_pred {Ω : Type*} (m : MeasurableSpace Ω) {O : Ω → Set (Zd d)} {F : Finset (Zd d)} (hF : ∀ ω z, z ∉ O ω → z ∈ F)
    (hO : ∀ z, MeasurableSet[m] {ω | z ∈ O ω}) (Q : Set (Zd d) → Prop) : MeasurableSet[m] {ω | Q (O ω)} := by
  classical
  have e : {ω | Q (O ω)} = ⋃ A ∈ (F.powerset.filter (fun A : Finset (Zd d) => Q ((A : Set (Zd d))ᶜ)) : Finset (Finset (Zd d))), ⋂ z, {ω | z ∈ O ω ↔ z ∉ A} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion₂, mem_iInter, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      have h1 : ((F.filter fun z => z ∉ O ω : Finset (Zd d)) : Set (Zd d))ᶜ = O ω := by
        ext z
        simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_filter, not_and, not_not]
        exact ⟨fun h2 => by_contra fun h3 => h3 (h2 (hF ω z h3)), fun h2 _ => h2⟩
      refine ⟨F.filter fun z => z ∉ O ω, ⟨Finset.filter_subset _ _, by rwa [h1]⟩, fun z => ?_⟩
      rw [Finset.mem_filter, not_and, not_not]
      exact ⟨fun h2 _ => h2, fun h2 => by_contra fun h3 => h3 (h2 (hF ω z h3))⟩
    · rintro ⟨A, ⟨-, hA⟩, h⟩
      have h1 : O ω = (A : Set (Zd d))ᶜ := by ext z; exact h z
      rwa [h1]
  rw [e]
  refine Finset.measurableSet_biUnion _ fun A _ => MeasurableSet.iInter fun z => ?_
  by_cases hz : z ∈ A
  · have e2 : {ω | z ∈ O ω ↔ z ∉ A} = {ω | z ∈ O ω}ᶜ := by ext ω; simp [hz]
    rw [e2]; exact (hO z).compl
  · have e2 : {ω | z ∈ O ω ↔ z ∉ A} = {ω | z ∈ O ω} := by ext ω; simp [hz]
    rw [e2]; exact hO z

/-- A uniform bound for a continuous random function on any set. -/
theorem measurableSet_forall_le {Ω E : Type*} (m : MeasurableSpace Ω) [TopologicalSpace E] [SecondCountableTopology E] (A : Set E) {g : Ω → E → ℝ} (c : ℝ)
    (hg : ∀ ω, Continuous (g ω)) (hm : ∀ p ∈ A, Measurable[m] fun ω => g ω p) : MeasurableSet[m] {ω | ∀ p ∈ A, g ω p ≤ c} := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense A
  have e : {ω | ∀ p ∈ A, g ω p ≤ c} = ⋂ p ∈ s, {ω | g ω (p : E) ≤ c} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h p _ => h p p.2, fun h p hp => ?_⟩
    have hcl : IsClosed {p : A | g ω (p : E) ≤ c} := isClosed_le ((hg ω).comp continuous_subtype_val) continuous_const
    have h1 := closure_minimal (show s ⊆ {p : A | g ω (p : E) ≤ c} from fun p hp => h p hp) hcl
    rw [hd.closure_eq] at h1
    exact h1 (mem_univ (⟨p, hp⟩ : A))
  rw [e]
  exact MeasurableSet.biInter hs fun p _ => hm p p.2 measurableSet_Iic

/-! ### The region -/

/-- The constant `C'` of Lemma 5.5. -/
def cReg (d : ℕ) (R : ℝ) : ℝ := 6 * Real.sqrt d + Real.sqrt d * meshL d + 2 * ellZero d + qRad d |R| + |R|

theorem noiseBox_sub {U V : Set (Space d)} {q q' lo lo' hi hi' : ℝ} (h : ∀ u ∈ U, ∃ y ∈ V, ‖u - y‖ + q ≤ q') (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    noiseBox U q lo' hi' ⊆ noiseBox V q' lo hi := by
  rintro p ⟨⟨a1, a2⟩, u, hu, b, hb, hub⟩
  obtain ⟨y, hy, hq⟩ := h u hu
  rw [mem_closedBall_zero_iff] at hb
  refine ⟨⟨h1.trans_lt a1, a2.trans h2⟩, y, hy, p.2 - y, ?_, add_sub_cancel y p.2⟩
  rw [mem_closedBall_zero_iff]
  have e : p.2 - y = (u - y) + b := by rw [← hub]; exact add_sub_right_comm _ b y
  rw [e]
  linarith [norm_add_le (u - y) b]

/-- The indices of the uniform variables in Lemma 5.5. -/
def regIdx (G : Geometry d) (q : ℝ) : Set (ℕ × Zd d) := {p | vtx p.1 p.2 ∈ G.dom + Metric.closedBall 0 q}

def regBox (G : Geometry d) (q : ℝ) (t : ℝ≥0) : Set (ℝ × Space d) := noiseBox G.dom q ((2 : ℝ) ^ (-(t : ℝ))) 1

theorem scale_le_one {s : ℝ} (hs : 0 ≤ s) : (2 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

theorem mem_regIdx {G : Geometry d} {q : ℝ} {k k' : ℕ} {z n : Zd d} (hz : vtx k z ∈ G.dom) (h : ‖vtx k' n - vtx k z‖ ≤ q) : (k', n) ∈ regIdx G q :=
  ⟨vtx k z, hz, vtx k' n - vtx k z, mem_closedBall_zero_iff.2 h, add_sub_cancel _ _⟩

theorem dist_domPlus {G : Geometry d} {x : Space d} (hx : x ∈ G.domPlus) : ∃ y ∈ G.dom, ‖x - y‖ ≤ 4 * Real.sqrt d := by
  obtain ⟨y, hy, h⟩ := hx
  refine ⟨y, hy, ?_⟩
  rw [mul_comm]
  exact norm_le_of_mem_cbox_S04Aco fun i => (h i).le

theorem cReg_bounds (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) : qRad d R ≤ cReg d R ∧ Real.sqrt d * meshL d ≤ cReg d R ∧ 2 * ellZero d ≤ cReg d R ∧
    6 * Real.sqrt d + R ≤ cReg d R := by
  have h1 := qRad_nonneg hd hR
  have h2 := meshL_large hd
  have h3 := twentyFour_le hd
  have h4 := Real.sqrt_nonneg (d : ℝ)
  have h5 : 0 ≤ Real.sqrt d * meshL d := by positivity
  unfold cReg
  rw [abs_of_nonneg hR]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem cReg_pos (hd : 3 ≤ d) (R : ℝ) : 0 < cReg d R := by
  have h1 := cReg_bounds hd (abs_nonneg R)
  have h3 := twentyFour_le hd
  have : cReg d |R| = cReg d R := by unfold cReg; rw [abs_abs]
  linarith [h1.2.2.1]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

omit [NeZero d] in
/-- The region covers all labels. -/
theorem covers_reg (hd : 3 ≤ d) (D : DepthParam d) {R : ℝ} (hR : 0 ≤ R) (t : ℝ≥0) (k : ℕ) (n : Zd d) :
    Covers D R t (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R)) k n ∧ (vtx k n ∈ D.geo.dom → (k + 1, child n) ∈ regIdx D.geo (cReg d R)) := by
  obtain ⟨h1, h2, h3, -⟩ := cReg_bounds hd hR
  have hs := scale_pos (-(k : ℝ))
  have hs1 := scale_le_one (k.cast_nonneg (α := ℝ))
  have hL := meshL_large hd
  have h24 := twentyFour_le hd
  have h0 : 0 ≤ Real.sqrt d * meshL d := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  refine ⟨fun hz => ⟨noiseBox_sub (fun u hu => ⟨u, by rwa [mem_singleton_iff.1 hu], ?_⟩) le_rfl hs1, fun n' hn' => mem_regIdx hz ?_⟩, fun hz => mem_regIdx hz ?_⟩
  · rw [sub_self, norm_zero, zero_add]
    exact (mul_le_of_le_one_right (qRad_nonneg hd hR) hs1).trans h1
  · refine (norm_le_of_mem_cbox_S04Aco (s := meshL d * (2 : ℝ) ^ (-(k : ℝ))) fun i => ?_).trans ?_
    · have h5 : |(n' i : ℝ) - n i| ≤ 1 := by exact_mod_cast hn' i
      rw [vtx_sub_apply, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h5
    · rw [← mul_assoc]
      exact (mul_le_of_le_one_right h0 hs1).trans h2
  · rw [norm_vtx_child hd]
    exact (mul_le_of_le_one_right (by linarith) hs1).trans h3

/-- `H_{s,s'}(x)`, `x ∈ Ω⁺`, is determined by the noise in the region. -/
theorem measurable_H_reg (hd : 3 ≤ d) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) (G : Geometry d) {t : ℝ≥0} {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (ht : s' ≤ t) {x : Space d} (hx : x ∈ G.domPlus) : Measurable[locSig X (regBox G (cReg d R) t) (regIdx G (cReg d R))] (S.H s s' x) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  obtain ⟨y, hy, hxy⟩ := dist_domPlus hx
  refine (measurable_H_loc S hR le_rfl hss (ρ := 0) (z := x) (q := R * (2 : ℝ) ^ (-s)) (by simp) (by rw [zero_add])).mono
    ((noiseBlockSigma_mono (noiseBox_sub (fun u hu => ⟨y, hy, ?_⟩) (scale_le ht) (scale_le_one hs))).trans le_sup_left) le_rfl
  rw [mem_singleton_iff.1 hu]
  have h1 := mul_le_of_le_one_right hR0 (scale_le_one hs)
  linarith [(cReg_bounds hd hR0).2.2.2, Real.sqrt_nonneg (d : ℝ)]

/-- **Locality of `𝓡_k ∩ 𝓢_k ∩ 𝓞_k`.** -/
theorem measurableSet_goodLevel (hd : 3 ≤ d) (hξ : 0 < ξ) (X : MeshPoints S ξ) {R : ℝ} (hR : IsKernelRadius K R) (D : DepthParam d) {t : ℝ≥0} {k : ℕ}
    (hkt : (k : ℝ≥0) ≤ t) : MeasurableSet[locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))] {ω | X.GoodLevel D t k ω} := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨N, hN⟩ := exists_geo_bound D.geo
  have hcov := covers_reg hd D hR0 t
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_pred _ (O := fun ω => (X.labels D t ω).good k) (F := bigBox d N k) (fun ω z hz => bad_mem_bigBox hd (G := D.geo) rfl hN (Or.inl hz))
      (fun z => measurableSet_good hd hξ X hR D hkt (hcov k z).1) (fun O => ∀ C, HigherDimLFPP.Perc.IsClosedCluster O C → ∀ x ∈ C, ∀ y ∈ C, HigherDimLFPP.Perc.WithinInf (((k : ℤ) + 1) ^ 2) x y)
  · exact measurableSet_pred _ (O := fun ω => (X.labels D t ω).nice k) (F := bigBox d N k) (fun ω z hz => bad_mem_bigBox hd (G := D.geo) rfl hN (Or.inr hz))
      (fun z => measurableSet_nice hd hξ X hR D hkt (hcov k z).1 (hcov k z).2 fun _ n' _ => (hcov (k + 1) n').1)
      (fun O => ∀ C, HigherDimLFPP.Perc.IsClosedCluster O C → ∀ x ∈ C, ∀ y ∈ C, HigherDimLFPP.Perc.WithinInf (((k : ℤ) + 1) ^ 2) x y)
  · have e : {ω | S.eventS ξ D t k ω} = ⋂ n : Zd d, ⋂ _ : latPt ((2 : ℝ) ^ (-(k : ℝ))) n ∈ D.geo.domPlus,
        (fun ω => shellCross ξ (fun x => S.H k t x ω) k (latPt ((2 : ℝ) ^ (-(k : ℝ))) n)) ⁻¹' Ici (ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k))) := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_Ici]
      exact Iff.rfl
    change MeasurableSet[locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))] {ω | S.eventS ξ D t k ω}
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => ?_
    refine ((shell_scaling hd hξ hR S hkt _).2.mono ((noiseBlockSigma_mono (noiseBox_sub (fun u hu => ?_) le_rfl (scale_le_one hk0))).trans le_sup_left) le_rfl) measurableSet_Ici
    obtain ⟨y, hy, hxy⟩ := dist_domPlus hn
    refine ⟨y, hy, ?_⟩
    have h1 := norm_le_of_mem_cbox_S04Aco hu
    have h2 : (2 : ℝ) ^ (1 - (k : ℝ)) ≤ 2 := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      linarith [scale_le_one hk0]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (d : ℝ))
    have h4 := mul_le_of_le_one_right hR0 (scale_le_one hk0)
    have h5 := norm_sub_le_norm_sub_add_norm_sub u (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) y
    linarith [(cReg_bounds hd hR0).2.2.2]
  · have h := measurableSet_forall_le (locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R)))
      {p : Space d × Space d | p.1 ∈ D.geo.domPlus ∧ p.2 ∈ D.geo.domPlus ∧ ∀ i, |p.1 i - p.2 i| ≤ 16 * D.P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))}
      (g := fun ω p => |S.H 0 k p.1 ω - S.H 0 k p.2 ω|) (Real.log 2 / (200 * ξ) * k)
      (fun ω => (((S.continuous_H hk0 ω).comp continuous_fst).sub ((S.continuous_H hk0 ω).comp continuous_snd)).abs)
      (fun p hp => continuous_abs.measurable.comp ((measurable_H_reg hd X hR D.geo le_rfl hk0 hkt' hp.1).sub (measurable_H_reg hd X hR D.geo le_rfl hk0 hkt' hp.2.1)))
    refine (congrArg (MeasurableSet[locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))]) (Set.ext fun ω => ?_)).mpr h
    exact ⟨fun h1 p hp => h1 p.1 hp.1 p.2 hp.2.1 hp.2.2, fun h1 x hx y hy hxy => h1 (x, y) ⟨hx, hy, hxy⟩⟩
  · by_cases hk : k = ⌊t⌋₊
    · have h := measurableSet_forall_le (locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))) D.geo.domPlus
        (g := fun ω x => |S.H k t x ω|) (Real.log 2 / (200 * ξ) * k) (fun ω => (S.continuous_H hkt' ω).abs)
        (fun x hx => continuous_abs.measurable.comp (measurable_H_reg hd X hR D.geo hk0 hkt' le_rfl hx))
      refine (congrArg (MeasurableSet[locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))]) (Set.ext fun ω => ?_)).mpr h
      exact ⟨fun h1 => h1 hk, fun h1 _ => h1⟩
    · refine (congrArg (MeasurableSet[locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))]) (eq_univ_of_forall fun ω h => ?_)).mpr
        (@MeasurableSet.univ _ (locSig X (regBox D.geo (cReg d R) t) (regIdx D.geo (cReg d R))))
      exact absurd h hk

end NonposCharge.Proofs.S05Mta
