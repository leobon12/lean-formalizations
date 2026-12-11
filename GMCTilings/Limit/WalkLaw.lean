import GMCTilings.Limit.MarkedChain

/-!
# The walk law on a good set of nuclei

`IsWalkLaw S o L` pins `L` down when `S` is countable and `0 < π < ∞`: the walk stays in `S` (`IsWalkLaw.ae_mem`), and two walk laws agree (`IsWalkLaw.unique`). So on good sets
`walkTrajLaw S` is the law of the walk from the root (`isWalkLaw_walkTrajLaw`). The walk is read as a sequence in the countable type `↥S` through `toNuclei`.

`natLaw ν S L` is the law of the natural-clock path of (7.2): holding time `2 g(V_j) E_j` at `V_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk ReflectedWalk ReflectedWalk.Theorem16 Limit

variable {d : ℕ} {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)}

/-- The jump probabilities out of a nucleus with `0 < π < ∞` sum to one. -/
lemma tsum_jumpProb {v : Euc d} (hv : v ∈ S) (h0 : voronoiPi S v ≠ 0) (htop : voronoiPi S v ≠ ⊤) :
    ∑' w : S, jumpProb S v w = 1 := by
  classical
  have hterm : ∀ w : S, jumpProb S v w = (if (w : Euc d) = v then 0 else voronoiCond S v w) * (voronoiPi S v)⁻¹ := by
    intro w
    by_cases hw : (w : Euc d) = v
    · simp [jumpProb, hw]
    · simp [jumpProb, hw, hv, w.2, div_eq_mul_inv]
  have hpi : voronoiPi S v = ∑' w : S, if (w : Euc d) = v then 0 else voronoiCond S v w := by
    unfold voronoiPi
    refine tsum_congr fun w => ?_
    congr
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← hpi, ENNReal.mul_inv_cancel h0 htop]

/-- The cylinder of the prefix up to `n`. -/
def walkCyl (n : ℕ) (v : ℕ → Euc d) : Set (ℕ → Euc d) := {x | ∀ i ≤ n, x i = v i}

lemma measurableSet_walkCyl (n : ℕ) (v : ℕ → Euc d) : MeasurableSet (walkCyl n v) := by
  have : walkCyl n v = ⋂ i ∈ Finset.range (n + 1), (fun x : ℕ → Euc d => x i) ⁻¹' {v i} := by
    ext x
    simp [walkCyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)

namespace IsWalkLaw

variable (hL : IsWalkLaw S o L)

include hL

lemma ae_start : ∀ᵐ x ∂L, x 0 = o := by
  have := hL.prob
  have h1 := hL.cylinder 0 fun _ => o
  have hset : {x : ℕ → Euc d | ∀ i ≤ 0, x i = o} = {x | x 0 = o} := by
    ext x; simp
  rw [hset] at h1
  simp only [ite_true, Finset.range_zero, Finset.prod_empty, mul_one] at h1
  have hm : MeasurableSet {x : ℕ → Euc d | x 0 = o} := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  exact (prob_compl_eq_zero_iff hm).2 h1

/-- The mass of a prefix is the sum of the masses of its one-step extensions in `S`. -/
lemma walkCyl_eq_tsum (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) {n : ℕ} {v : ℕ → Euc d} (hv : v n ∈ S) :
    L (walkCyl n v) = ∑' w : S, L (walkCyl (n + 1) (Function.update v (n + 1) w)) := by
  have hext : ∀ w : S, L (walkCyl (n + 1) (Function.update v (n + 1) w)) = L (walkCyl n v) * jumpProb S (v n) w := by
    intro w
    have h1 := hL.cylinder (n + 1) (Function.update v (n + 1) w)
    have h2 := hL.cylinder n v
    change L (walkCyl (n + 1) _) = _ at h1
    change L (walkCyl n v) = _ at h2
    rw [h1, h2, Finset.prod_range_succ]
    have hzero : Function.update v (n + 1) (w : Euc d) 0 = v 0 := Function.update_of_ne (by omega) _ _
    have hn : Function.update v (n + 1) (w : Euc d) n = v n := Function.update_of_ne (by omega) _ _
    have hs : Function.update v (n + 1) (w : Euc d) (n + 1) = w := Function.update_self _ _ _
    have hprod : ∏ i ∈ Finset.range n, jumpProb S (Function.update v (n + 1) (w : Euc d) i)
        (Function.update v (n + 1) (w : Euc d) (i + 1)) = ∏ i ∈ Finset.range n, jumpProb S (v i) (v (i + 1)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [hzero, hprod, hn, hs, mul_assoc]
  simp_rw [hext]
  rw [ENNReal.tsum_mul_left, tsum_jumpProb hv (hπ _ hv).1 (hπ _ hv).2, mul_one]

/-- **The walk stays in `S`.** -/
theorem ae_mem (hS : S.Countable) (ho : o ∈ S) (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) :
    ∀ᵐ x ∂L, ∀ i, x i ∈ S := by
  classical
  have := hL.prob
  have : Countable S := hS.to_subtype
  have hind : ∀ n, ∀ᵐ x ∂L, ∀ i ≤ n, x i ∈ S := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hL.ae_start] with x hx i hi
      obtain rfl : i = 0 := by omega
      rwa [hx]
    | succ n ih =>
      let ext : (Fin (n + 1) → S) → ℕ → Euc d := fun u j => if h : j < n + 1 then (u ⟨j, h⟩ : Euc d) else o
      let N : (Fin (n + 1) → S) → Set (ℕ → Euc d) := fun u =>
        walkCyl n (ext u) \ ⋃ w : S, walkCyl (n + 1) (Function.update (ext u) (n + 1) w)
      have hN : ∀ u, L (N u) = 0 := by
        intro u
        have hextn : ext u n ∈ S := by simp [ext]
        have hdisj : Pairwise (Function.onFun Disjoint fun w : S => walkCyl (n + 1) (Function.update (ext u) (n + 1) w)) := by
          intro w w' hww
          refine Set.disjoint_left.2 fun x hx hx' => hww ?_
          have h1 := hx (n + 1) le_rfl
          have h2 := hx' (n + 1) le_rfl
          rw [Function.update_self] at h1 h2
          exact Subtype.ext (h1.symm.trans h2)
        have hsub : (⋃ w : S, walkCyl (n + 1) (Function.update (ext u) (n + 1) w)) ⊆ walkCyl n (ext u) := by
          refine iUnion_subset fun w x hx i hi => ?_
          rw [hx i (by omega), Function.update_of_ne (by omega)]
        have hm : MeasurableSet (⋃ w : S, walkCyl (n + 1) (Function.update (ext u) (n + 1) w)) :=
          MeasurableSet.iUnion fun w => measurableSet_walkCyl _ _
        rw [measure_sdiff hsub hm.nullMeasurableSet (measure_ne_top _ _), measure_iUnion hdisj fun w => measurableSet_walkCyl _ _,
          ← hL.walkCyl_eq_tsum hπ hextn, tsub_self]
      have hNall : ∀ᵐ x ∂L, ∀ u, x ∉ N u := ae_all_iff.2 fun u => measure_eq_zero_iff_ae_notMem.1 (hN u)
      filter_upwards [ih, hNall] with x hx hxN i hi
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · exact hx i hi
      · let u : Fin (n + 1) → S := fun j => ⟨x j, hx j (Nat.lt_succ_iff.1 j.2)⟩
        have hxc : x ∈ walkCyl n (ext u) := fun j hj => by
          have hlt : j < n + 1 := Nat.lt_succ_of_le hj
          simp only [ext, u, hlt, dite_true]
        have hmem : x ∈ ⋃ w : S, walkCyl (n + 1) (Function.update (ext u) (n + 1) w) := by
          by_contra hcon
          exact hxN u ⟨hxc, hcon⟩
        obtain ⟨w, hw⟩ := mem_iUnion.1 hmem
        have h1 := hw (n + 1) le_rfl
        rw [Function.update_self] at h1
        rw [h1]
        exact w.2
  filter_upwards [ae_all_iff.2 hind] with x hx i using hx i i le_rfl

end IsWalkLaw

section Nuclei

open Classical in
/-- The retraction of `ℝ^d` to the nuclei. -/
noncomputable def toNuclei (ho : o ∈ S) (c : Euc d) : S := if h : c ∈ S then ⟨c, h⟩ else ⟨o, ho⟩

lemma toNuclei_of_mem (ho : o ∈ S) {c : Euc d} (hc : c ∈ S) : toNuclei ho c = ⟨c, hc⟩ := by
  simp [toNuclei, hc]

lemma measurable_toNuclei (hS : S.Countable) (ho : o ∈ S) : Measurable (toNuclei ho) := by
  classical
  have : Countable S := hS.to_subtype
  refine measurable_to_countable' fun c => ?_
  have hset : toNuclei ho ⁻¹' {c} = {(c : Euc d)} ∪ (if (c : Euc d) = o then Sᶜ else ∅) := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_union]
    by_cases hy : y ∈ S
    · rw [toNuclei_of_mem ho hy]
      constructor
      · intro h
        exact Or.inl (congrArg Subtype.val h)
      · rintro (h | h)
        · exact Subtype.ext h
        · split_ifs at h with hc
          · exact absurd hy h
          · exact absurd h (notMem_empty _)
    · have hval : toNuclei ho y = ⟨o, ho⟩ := by simp [toNuclei, hy]
      rw [hval]
      constructor
      · intro h
        have hco : (c : Euc d) = o := (congrArg Subtype.val h).symm
        exact Or.inr (by simp [hco, hy])
      · rintro (h | h)
        · subst h
          exact absurd c.2 hy
        · split_ifs at h with hc
          · exact Subtype.ext hc.symm
          · exact absurd h (notMem_empty _)
  rw [hset]
  refine (measurableSet_singleton _).union ?_
  split_ifs
  · exact hS.measurableSet.compl
  · exact MeasurableSet.empty

/-- A sequence in `ℝ^d` as a sequence of nuclei. -/
noncomputable def toSeq (ho : o ∈ S) (x : ℕ → Euc d) (j : ℕ) : S := toNuclei ho (x j)

lemma measurable_toSeq (hS : S.Countable) (ho : o ∈ S) : Measurable (toSeq ho) :=
  measurable_pi_iff.2 fun j => (measurable_toNuclei hS ho).comp (measurable_pi_apply j)

lemma coe_toSeq (ho : o ∈ S) {x : ℕ → Euc d} (hx : ∀ i, x i ∈ S) : (fun j => (toSeq ho x j : Euc d)) = x :=
  funext fun j => by simp [toSeq, toNuclei_of_mem ho (hx j)]

variable (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S) (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤)

include hL hS hπ

/-- The prefix probabilities of the walk, on the nuclei. -/
theorem IsWalkLaw.map_toSeq_prefix (n : ℕ) (g : ℕ → S) :
    (L.map (toSeq ho)) {y | ∀ j ≤ n, y j = g j} =
      (if (g 0 : Euc d) = o then 1 else 0) * ∏ i ∈ Finset.range n, jumpProb S (g i) (g (i + 1)) := by
  have : Countable S := hS.to_subtype
  have hm : MeasurableSet {y : ℕ → S | ∀ j ≤ n, y j = g j} := measurableSet_prefixEvent g n
  rw [Measure.map_apply (measurable_toSeq hS ho) hm, ← hL.cylinder n (fun j => g j)]
  refine measure_congr ?_
  filter_upwards [hL.ae_mem hS ho hπ] with x hx
  refine propext ?_
  change (∀ j ≤ n, toSeq ho x j = g j) ↔ ∀ j ≤ n, x j = g j
  refine forall₂_congr fun j _ => ?_
  rw [toSeq, toNuclei_of_mem ho (hx j), Subtype.ext_iff]

/-- `L` is the image of its law on sequences of nuclei. -/
theorem IsWalkLaw.map_toSeq_map (hm : Measurable fun y : ℕ → S => fun j => (y j : Euc d)) :
    (L.map (toSeq ho)).map (fun y j => (y j : Euc d)) = L := by
  rw [Measure.map_map hm (measurable_toSeq hS ho)]
  have hae : (fun y : ℕ → S => fun j => (y j : Euc d)) ∘ toSeq ho =ᵐ[L] id := by
    filter_upwards [hL.ae_mem hS ho hπ] with x hx
    exact coe_toSeq ho hx
  rw [Measure.map_congr hae, Measure.map_id]

end Nuclei

/-- **Two walk laws agree.** -/
theorem IsWalkLaw.unique {L' : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) (hL' : IsWalkLaw S o L') (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : L = L' := by
  have : Countable S := hS.to_subtype
  have := hL.prob
  have := hL'.prob
  have hmS := measurable_toSeq hS ho
  have hm : Measurable fun y : ℕ → S => fun j => (y j : Euc d) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have : IsProbabilityMeasure (L.map (toSeq ho)) := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (L'.map (toSeq ho)) := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  have hprod : (L.map (toSeq ho)).prod expIid = (L'.map (toSeq ho)).prod expIid := by
    refine MeasureTheory.ext_of_generate_finite (pairRects S)
      (generateFrom_pairRects (⟨o, ho⟩ : S)).symm isPiSystem_pairRects ?_ (by simp)
    rintro _ ⟨m, g, B, hB, rfl⟩
    rw [pairRect, Measure.prod_prod, Measure.prod_prod, hL.map_toSeq_prefix hS ho hπ, hL'.map_toSeq_prefix hS ho hπ]
  have hfst : L.map (toSeq ho) = L'.map (toSeq ho) := by
    have h1 := congrArg (fun μ => μ.map Prod.fst) hprod
    simpa using h1
  rw [← hL.map_toSeq_map hS ho hπ hm, ← hL'.map_toSeq_map hS ho hπ hm, hfst]


/-- On a good set of nuclei the nuclei are countable. -/
lemma IsGoodNuclei.countable {S : Set (Euc d)} (h : IsGoodNuclei S) : S.Countable := by
  have : S = ⋃ n : ℕ, S ∩ Metric.closedBall 0 n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_and_left, iff_self_and]
    intro _
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, by simpa using hn⟩
  rw [this]
  exact countable_iUnion fun n => (h.locallyFinite n).countable

lemma IsGoodNuclei.root_mem {S : Set (Euc d)} (h : IsGoodNuclei S) :
    rootNucleus S ∈ S ∧ (0 : Euc d) ∈ voronoiCell S (rootNucleus S) := by
  classical
  obtain ⟨o, ho, -⟩ := h.existsUnique_root
  have hex : ∃ o ∈ S, (0 : Euc d) ∈ voronoiCell S o := ⟨o, ho⟩
  simp only [rootNucleus, hex, dite_true]
  exact hex.choose_spec

/-- On a good set of nuclei, `walkTrajLaw` is the walk law from the root, as soon as a walk law exists. -/
theorem isWalkLaw_walkTrajLaw {S : Set (Euc d)} (hex : ∃ L, IsWalkLaw S (rootNucleus S) L) :
    IsWalkLaw S (rootNucleus S) (walkTrajLaw S) := by
  classical
  simp only [walkTrajLaw, hex, dite_true]
  exact hex.choose_spec

/-! ### The natural-clock law -/

/-- The factor `2 g(v)` of the holding time at `v`. -/
noncomputable def holdScale (ν : Measure (Euc d)) (S : Set (Euc d)) (c : Euc d) : ℝ := 2 * (speedRatio ν S c).toReal

/-- The natural-clock path of (7.2) of a walk with exponential marks. -/
noncomputable def natMap (ν : Measure (Euc d)) (S : Set (Euc d)) (p : (ℕ → Euc d) × (ℕ → ℝ)) : PathSpace d :=
  natPath (jumpTimes fun j => holdScale ν S (p.1 j) * p.2 j) p.1

/-- The law of the natural-clock path for a law of the walk. -/
noncomputable def natLaw (ν : Measure (Euc d)) (S : Set (Euc d)) (L : Measure (ℕ → Euc d)) : Measure (PathSpace d) :=
  (L.prod expIid).map (natMap ν S)

/-- `Law(Y^ε | h, P^ε)`: T7, Proposition 7.10, Step 0. -/
noncomputable def natWalkLaw (ν : Measure (Euc d)) (S : Set (Euc d)) : Measure (PathSpace d) :=
  natLaw ν S (walkTrajLaw S)

section Pair

variable (ν : Measure (Euc d))

/-- The holding times attached to a sequence of nuclei. -/
noncomputable def withHolds (S : Set (Euc d)) (ν : Measure (Euc d)) (p : (ℕ → S) × (ℕ → ℝ)) : (ℕ → S) × (ℕ → ℝ) :=
  (p.1, fun j => holdScale ν S (p.1 j) * p.2 j)

/-- The law of the walk with its holding times, on the nuclei. -/
noncomputable def pairLaw (L : Measure (ℕ → Euc d)) (ho : o ∈ S) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  ((L.map (toSeq ho)).prod expIid).map (withHolds S ν)

lemma measurable_withHolds (hS : S.Countable) : Measurable (withHolds S ν) := by
  have : Countable S := hS.to_subtype
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
  have h1 : Measurable fun y : S => holdScale ν S y := measurable_of_countable _
  exact (h1.comp ((measurable_pi_apply j).comp measurable_fst)).mul ((measurable_pi_apply j).comp measurable_snd)

/-- The natural-clock path of a sequence of nuclei with marks. -/
noncomputable def natOnNuclei (S : Set (Euc d)) (ν : Measure (Euc d)) (p : (ℕ → S) × (ℕ → ℝ)) : PathSpace d :=
  natPath (jumpTimes (withHolds S ν p).2) fun j => (p.1 j : Euc d)

lemma measurable_natOnNuclei (hS : S.Countable) : Measurable (natOnNuclei S ν) := by
  have : Countable S := hS.to_subtype
  have hcoe : Measurable fun y : ℕ → S => fun j => (y j : Euc d) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  exact measurable_natPath.comp
    ((measurable_jumpTimes.comp (measurable_snd.comp (measurable_withHolds ν hS))).prodMk (hcoe.comp measurable_fst))

/-- The natural-clock law is computed on the nuclei. -/
theorem IsWalkLaw.natLaw_eq (hL : IsWalkLaw S o L) (ν : Measure (Euc d)) (ho : o ∈ S) (hS : S.Countable)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) :
    natLaw ν S L = ((L.map (toSeq ho)).prod expIid).map (natOnNuclei S ν) := by
  have := hL.prob
  have hprod : (L.map (toSeq ho)).prod expIid = (L.prod expIid).map (Prod.map (toSeq ho) id) := by
    conv_lhs => rw [← Measure.map_id (μ := expIid)]
    rw [Measure.map_prod_map _ _ (measurable_toSeq hS ho) measurable_id]
  rw [natLaw, hprod, Measure.map_map (measurable_natOnNuclei ν hS) ((measurable_toSeq hS ho).prodMap measurable_id)]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ p ∂L.prod expIid, ∀ i, p.1 i ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (hL.ae_mem hS ho hπ)
  filter_upwards [hae] with p hp
  have hc := coe_toSeq ho hp
  change natPath _ p.1 = natPath _ fun j => (toSeq ho p.1 j : Euc d)
  rw [hc]
  congr 2
  funext j
  change holdScale ν S (p.1 j) * p.2 j = holdScale ν S (toSeq ho p.1 j) * p.2 j
  rw [show (toSeq ho p.1 j : Euc d) = p.1 j from congrFun hc j]

theorem IsWalkLaw.isProbabilityMeasure_natLaw (hL : IsWalkLaw S o L) (ν : Measure (Euc d)) (ho : o ∈ S) (hS : S.Countable)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : IsProbabilityMeasure (natLaw ν S L) := by
  have := hL.prob
  have : IsProbabilityMeasure (L.map (toSeq ho)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_toSeq hS ho).aemeasurable).2 inferInstance
  rw [hL.natLaw_eq ν ho hS hπ]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_natOnNuclei ν hS).aemeasurable).2 inferInstance

/-- The stopped natural-clock law is the image of `pairLaw`. -/
theorem IsWalkLaw.map_natLaw_stopped (hL : IsWalkLaw S o L) (ν : Measure (Euc d)) (ho : o ∈ S) {U : Set (Euc d)} (hU : IsOpen U) (hS : S.Countable)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) :
    (natLaw ν S L).map (fun f => stoppedPath U f.path) = (pairLaw ν L ho).map (stoppedNat U fun c : S => (c : Euc d)) := by
  have : Countable S := hS.to_subtype
  have hw := measurable_withHolds (S := S) ν hS
  have hcoe : Measurable fun y : ℕ → S => fun j => (y j : Euc d) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hstop : Measurable fun f : PathSpace d => stoppedPath U f.path := (measurable_stoppedPath hU).comp PathSpace.measurable_path
  have hsN : Measurable (stoppedNat U fun c : S => (c : Euc d)) :=
    hstop.comp (measurable_natPath.comp ((measurable_jumpTimes.comp measurable_snd).prodMk (hcoe.comp measurable_fst)))
  rw [hL.natLaw_eq ν ho hS hπ, Measure.map_map hstop (measurable_natOnNuclei ν hS), pairLaw, Measure.map_map hsN hw]
  rfl

end Pair

end GMCTilings
