import StrongConfluence.RfpUni
import StrongConfluence.MshLocal
import StrongConfluence.ScaCross

/-!
# The reference path, part 3: measurability

* `measurable_hit`, `measurable_out`: `F_hit` and `F_out` are Borel functions of the metric `M : LSCMetric` (all `M`, no exceptional set), so `measurableSet_noTie`.
* `exists_borel_path`: **one Borel map** `G : LSCMetric → ℝ × C([0,1], ℝ^d)` such that `G M = (L, s ↦ K(sL))` for every metric `M` of the class `Reg` with a reference path `(K, L)` from `A` to `B`.
  Proof: `K(sL)` is the only point with `M(A,x) ≤ sL`, `M(x,B) ≤ (1-s)L`. The set of the `(M,ℓ)` for which there is such a point in a compact box is closed (`isClosed_sec`).
  So every coordinate of `K(sL)` is Borel (`crd`); a path is a Borel function of its values at a dense sequence of times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Tkt StrongConfluence.Res
open scoped ENNReal unitInterval

namespace StrongConfluence.Rfp
variable {d : ℕ} {A B C F : Set (Space d)}

theorem lsc_eval : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2 :=
  Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)

/-! ### `F_hit` and `F_out` -/

theorem lsc_hit (hA : IsCompact A) (hC : IsCompact C) (hB : IsCompact B) : LowerSemicontinuous fun M : LSCMetric (Space d) => hit M.toExtMetric A C B := by
  have : CompactSpace ↥(C ×ˢ (A ×ˢ B)) := isCompact_iff_compactSpace.1 (hC.prod (hA.prod hB))
  have h1 : LowerSemicontinuous fun p : LSCMetric (Space d) × ↥(C ×ˢ (A ×ˢ B)) => p.1.toExtMetric (p.2.1.2.1, p.2.1.1) + p.1.toExtMetric (p.2.1.1, p.2.1.2.2) :=
    (lsc_eval.comp (g := fun p : LSCMetric (Space d) × ↥(C ×ˢ (A ×ˢ B)) => (p.1, (p.2.1.2.1, p.2.1.1))) (by fun_prop)).add (lsc_eval.comp (g := fun p : LSCMetric (Space d) × ↥(C ×ˢ (A ×ˢ B)) => (p.1, (p.2.1.1, p.2.1.2.2))) (by fun_prop))
  convert Appendix.lowerSemicontinuous_iInf_compact_parameter h1 using 2 with M
  refine le_antisymm (le_iInf fun p => hit_le p.2.1 p.2.2.1 p.2.2.2) (le_iInf₂ fun x hx => le_iInf₂ fun a ha => le_iInf₂ fun b hb => ?_)
  exact iInf_le (fun p : ↥(C ×ˢ (A ×ˢ B)) => M.toExtMetric (p.1.2.1, p.1.1) + M.toExtMetric (p.1.1, p.1.2.2)) ⟨(x, (a, b)), hx, ha, hb⟩

theorem measurable_hit (hA : IsCompact A) (hC : IsCompact C) (hB : IsCompact B) : Measurable fun M : LSCMetric (Space d) => hit M.toExtMetric A C B := (lsc_hit hA hC hB).measurable

theorem measurable_out (hF : IsCompact F) (hA : IsClosed A) (hB : IsClosed B) (hAF : A ⊆ F) (hBF : B ⊆ F) : Measurable fun M : LSCMetric (Space d) => intSetDist M.toExtMetric F A B := by
  let F' : Closeds (Space d) := ⟨F, hF.isClosed⟩
  have h := (Sca.Crs.measurable_setInf (F := F') hF hA hB).comp (Msh.measurable_code (F := F') hF)
  convert h using 2 with M
  exact (Sca.Crs.setInf_eq (F := F') hAF hBF (Msh.code_apply hF M)).symm

theorem isCompact_cub (c : Cube d) : IsCompact (cub c) := Nrm.isCompact_cbox _ _

theorem measurableSet_tie (κ : ℝ) (hA : IsCompact A) (hB : IsCompact B) (c : Cube d) (n : ℕ) :
    MeasurableSet {M : LSCMetric (Space d) | hit M.toExtMetric A (cub c) B = intSetDist M.toExtMetric (far κ A B c n) A B ∧ hit M.toExtMetric A (cub c) B < ∞} := by
  have h1 := measurable_hit hA (isCompact_cub c) hB
  have h2 := measurable_out (isCompact_far (κ := κ) hA hB c n) hA.isClosed hB.isClosed (fun _ h => Or.inr (Or.inl h)) fun _ h => Or.inr (Or.inr h)
  exact (measurableSet_eq_fun h1 h2).inter (measurableSet_lt h1 measurable_const)

theorem measurableSet_noTie (κ sg : ℝ) (hA : IsCompact A) (hB : IsCompact B) : MeasurableSet {M : LSCMetric (Space d) | NoTie κ sg M.toExtMetric A B} := by
  have : {M : LSCMetric (Space d) | NoTie κ sg M.toExtMetric A B} = ⋂ (c : Cube d) (_ : sg * side c ≤ 1) (_ : Disjoint (A ∪ B) (obox (ctr c) (κ * side c))) (n : ℕ),
      {M : LSCMetric (Space d) | hit M.toExtMetric A (cub c) B = intSetDist M.toExtMetric (far κ A B c n) A B ∧ hit M.toExtMetric A (cub c) B < ∞}ᶜ := by
    ext M; simp only [NoTie, mem_iInter, mem_ofPred_eq, mem_compl_iff]
  rw [this]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n => (measurableSet_tie κ hA hB c n).compl

/-! ### The point at the time `sL` -/

/-- `L = M(A,B)` as a Borel function of the metric -/
def lng (A B : Set (Space d)) (M : LSCMetric (Space d)) : ℝ := (hit M.toExtMetric A A B).toReal

theorem measurable_lng (hA : IsCompact A) (hB : IsCompact B) : Measurable (lng (d := d) A B) := (measurable_hit hA hA hB).ennreal_toReal

theorem hit_self {E : ExtMetric (Space d)} (hE : E.IsLength) : hit E A A B = intSetDist E univ A B := by
  refine le_antisymm (le_iInf₂ fun a ha => le_iInf₂ fun b hb => ?_) (dist_le_hit hE)
  rw [intDist_univ hE]
  exact (hit_le ha ha hb).trans (by rw [E.self, zero_add])

theorem lng_eq {M : LSCMetric (Space d)} (hE : M.toExtMetric.IsLength) {K : ℝ → Space d} {L : ℝ} (h : IsMinimizer M.toExtMetric univ A B K L) : lng A B M = L := by
  rw [lng, hit_self hE, ← h.length, ENNReal.toReal_ofReal h.nonneg]

/-- the pairs `(M,ℓ)` with a point `x ∈ F`, `M(a,x) ≤ sℓ`, `M(x,b) ≤ (1-s)ℓ` for some `a ∈ A`, `b ∈ B` -/
def sec (A B F : Set (Space d)) (s : ℝ) : Set (LSCMetric (Space d) × ℝ) :=
  {p | ∃ x ∈ F, ∃ a ∈ A, ∃ b ∈ B, p.1.toExtMetric (a, x) ≤ ENNReal.ofReal (s * p.2) ∧ p.1.toExtMetric (x, b) ≤ ENNReal.ofReal ((1 - s) * p.2)}

theorem isClosed_sec (hA : IsCompact A) (hB : IsCompact B) (hF : IsCompact F) (s : ℝ) : IsClosed (sec A B F s) := by
  have : CompactSpace ↥(F ×ˢ (A ×ˢ B)) := isCompact_iff_compactSpace.1 (hF.prod (hA.prod hB))
  have key : ∀ (u : (LSCMetric (Space d) × ℝ) × ↥(F ×ˢ (A ×ˢ B)) → Space d × Space d) (v : (LSCMetric (Space d) × ℝ) × ↥(F ×ˢ (A ×ˢ B)) → ℝ), Continuous u → Continuous v → IsClosed {p : (LSCMetric (Space d) × ℝ) × ↥(F ×ˢ (A ×ˢ B)) | p.1.1.toExtMetric (u p) ≤ ENNReal.ofReal (v p)} := fun u v hu hv => by
    have h := (lsc_eval.comp (g := fun p : (LSCMetric (Space d) × ℝ) × ↥(F ×ˢ (A ×ˢ B)) => (p.1.1, u p)) ((continuous_fst.comp continuous_fst).prodMk hu)).isClosed_epigraph
    exact h.preimage (f := fun p : (LSCMetric (Space d) × ℝ) × ↥(F ×ˢ (A ×ˢ B)) => (p, ENNReal.ofReal (v p))) (continuous_id.prodMk (ENNReal.continuous_ofReal.comp hv))
  have h1 := (key (fun p => (p.2.1.2.1, p.2.1.1)) (fun p => s * p.1.2) (by fun_prop) (by fun_prop)).inter (key (fun p => (p.2.1.1, p.2.1.2.2)) (fun p => (1 - s) * p.1.2) (by fun_prop) (by fun_prop))
  have h2 := isClosedMap_fst_of_compactSpace (X := LSCMetric (Space d) × ℝ) (Y := ↥(F ×ˢ (A ×ˢ B))) _ h1
  convert h2 using 1
  ext p
  constructor
  · rintro ⟨x, hx, a, ha, b, hb, h3, h4⟩; exact ⟨(p, ⟨(x, (a, b)), hx, ha, hb⟩), ⟨h3, h4⟩, rfl⟩
  · rintro ⟨⟨p', ⟨x, a, b⟩, hx, ha, hb⟩, ⟨h3, h4⟩, rfl⟩; exact ⟨x, hx, a, ha, b, hb, h3, h4⟩

/-- the box `{|x| ≤ m, x_i ≤ q}` -/
def half (i : Fin d) (q : ℚ) (m : ℕ) : Set (Space d) := cbox 0 m ∩ {x | x i ≤ q}

theorem isCompact_half (i : Fin d) (q : ℚ) (m : ℕ) : IsCompact (half (d := d) i q m) := (Nrm.isCompact_cbox 0 _).inter_right (isClosed_le (by fun_prop) continuous_const)

open Classical in
/-- the coordinate `i` of the point at the time `sL` -/
def crd (A B : Set (Space d)) (s : ℝ) (i : Fin d) (M : LSCMetric (Space d)) : ℝ := (⨅ q : ℚ, if ∃ m : ℕ, (M, lng A B M) ∈ sec A B (half i q m) s then ((q : ℝ) : EReal) else ⊤).toReal

theorem measurable_crd (hA : IsCompact A) (hB : IsCompact B) (s : ℝ) (i : Fin d) : Measurable (crd (d := d) A B s i) := by
  classical
  have := Nrm.secondCountable_metrics (d := d)
  refine Measurable.ereal_toReal (Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const)
  have h1 : Measurable fun M : LSCMetric (Space d) => (M, lng A B M) := measurable_id.prodMk (measurable_lng hA hB)
  have h2 : {M : LSCMetric (Space d) | ∃ m : ℕ, (M, lng A B M) ∈ sec A B (half i q m) s} = ⋃ m : ℕ, (fun M : LSCMetric (Space d) => (M, lng A B M)) ⁻¹' sec A B (half i q m) s := by ext M; simp
  rw [h2]
  exact MeasurableSet.iUnion fun m => h1 (isClosed_sec hA hB (isCompact_half i q m) s).measurableSet

theorem crd_eq {M : LSCMetric (Space d)} (hE : Reg M.toExtMetric) {K : ℝ → Space d} {L : ℝ} (h : IsRef M.toExtMetric A B K L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin d) : crd A B s i M = K (s * L) i := by
  have ht : s * L ∈ Icc 0 L := ⟨mul_nonneg hs.1 h.nonneg, mul_le_of_le_one_left h.nonneg hs.2⟩
  have hl := hE.isLength
  have key : ∀ q : ℚ, (∃ m : ℕ, (M, lng A B M) ∈ sec A B (half i q m) s) ↔ K (s * L) i ≤ q := fun q => by
    rw [lng_eq hl h.toIsMinimizer]
    constructor
    · rintro ⟨m, x, hx, a, ha, b, hb, h1, h2⟩
      have h5 : intSetDist M.toExtMetric univ {x} B ≤ ENNReal.ofReal (L - s * L) := by
        refine ((iInf₂_le x (mem_singleton x)).trans (iInf₂_le b hb)).trans ((intDist_univ hl x b).le.trans (h2.trans_eq ?_))
        congr 1; ring
      have h3 := h.point (s * L) ht x (((iInf₂_le a ha).trans (iInf₂_le x (mem_singleton x))).trans ((intDist_univ hl a x).le.trans h1))
        h5
      rw [← h3]; exact hx.2
    · intro hq
      obtain ⟨m, hm⟩ := exists_nat_ge ‖K (s * L)‖
      refine ⟨m, K (s * L), ⟨Nrm.closedBall_subset_cbox 0 _ (by simpa using hm), hq⟩, K 0, h.left, K L, h.right, ?_, ?_⟩
      · have h1 := h.toIsArc.dist_le (left_mem_Icc.2 h.nonneg) ht
        rwa [zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
      · have h1 := h.toIsArc.dist_le ht (right_mem_Icc.2 h.nonneg)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
        exact h1.trans_eq (by congr 1; ring)
  simp only [crd, key]
  have h1 : (⨅ q : ℚ, if K (s * L) i ≤ q then ((q : ℝ) : EReal) else ⊤) = ((K (s * L) i : ℝ) : EReal) := by
    refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hz)
      exact (iInf_le _ q).trans (by rw [ite_eq_left hq1.le]; exact EReal.coe_le_coe_iff.2 hq2.le)
    · split_ifs with hq
      · exact EReal.coe_le_coe_iff.2 hq
      · exact le_top
  rw [h1, EReal.toReal_coe]

/-! ### The path -/

/-- the path in the clock `s ∈ [0,1]` -/
def clk {E : ExtMetric (Space d)} (hE : Reg E) {K : ℝ → Space d} {L : ℝ} (h : IsArc E univ K L) : C(I, Space d) :=
  ⟨fun s => K (s * L), (h.continuousOn hE).comp_continuous (by fun_prop) fun s => ⟨mul_nonneg s.2.1 h.nonneg, mul_le_of_le_one_left h.nonneg s.2.2⟩⟩

/-- a path is a Borel function of its values at a dense sequence of times -/
theorem exists_of_values : ∃ g : (ℕ → Space d) → C(I, Space d), Measurable g ∧ ∀ f : C(I, Space d), g (fun n => f (denseSeq I n)) = f := by
  have hc : Continuous fun (f : C(I, Space d)) (n : ℕ) => f (denseSeq I n) := continuous_pi fun n => ContinuousEvalConst.continuous_eval_const _
  have hi : Function.Injective fun (f : C(I, Space d)) (n : ℕ) => f (denseSeq I n) := fun f f' h => ContinuousMap.coe_injective ((denseRange_denseSeq I).equalizer f.continuous f'.continuous (funext fun n => congrFun h n))
  obtain ⟨g, hg, h⟩ := (hc.measurableEmbedding hi).exists_measurable_extend (g := id) measurable_id fun _ => ⟨0⟩
  exact ⟨g, hg, fun f => congrFun h f⟩

/-- **The reference path is a Borel function of the metric**: one Borel map for all metrics which have a reference path from `A` to `B`. The second component is the path in the clock `s = t/L ∈ [0,1]`. -/
theorem exists_borel_path (hA : IsCompact A) (hB : IsCompact B) : ∃ G : LSCMetric (Space d) → ℝ × C(I, Space d), Measurable G ∧
    ∀ (M : LSCMetric (Space d)) (K : ℝ → Space d) (L : ℝ), Reg M.toExtMetric → IsRef M.toExtMetric A B K L → (G M).1 = L ∧ (∀ s : I, (G M).2 s = K (s * L)) ∧ ∀ t ∈ Icc 0 L, (G M).2 (projIcc 0 1 zero_le_one (t / L)) = K t := by
  obtain ⟨g, hg, hgf⟩ := exists_of_values (d := d)
  refine ⟨fun M => (lng A B M, g fun n => WithLp.toLp 2 fun i => crd A B (denseSeq I n) i M), (measurable_lng hA hB).prodMk (hg.comp (measurable_pi_iff.2 fun n => ?_)), fun M K L hE h => ?_⟩
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => measurable_crd hA hB _ i)
  · have h1 : (g fun n => WithLp.toLp 2 fun i => crd A B (denseSeq I n) i M) = clk hE h.toIsArc := by
      rw [← hgf (clk hE h.toIsArc)]; congr 1; funext n; ext i
      exact crd_eq hE h (denseSeq I n).2 i
    have h2 : ∀ s : I, (g fun n => WithLp.toLp 2 fun i => crd A B (denseSeq I n) i M) s = K (s * L) := fun s => by rw [h1]; rfl
    refine ⟨lng_eq hE.isLength h.toIsMinimizer, h2, fun t ht => (h2 _).trans ?_⟩
    rw [projIcc_of_mem zero_le_one ⟨div_nonneg ht.1 h.nonneg, (div_le_one h.pos).2 ht.2⟩, div_mul_cancel₀ _ h.pos.ne']

end StrongConfluence.Rfp
