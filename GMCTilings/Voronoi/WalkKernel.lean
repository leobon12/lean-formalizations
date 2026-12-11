import GMCTilings.Voronoi.Conductance
import GMCTilings.Voronoi.WalkExists
import GMCTilings.Limit.WalkLaw

/-!
# The walk as a measurable kernel of the configuration (T1 Definition 1.O, Lemma 1.S(a))

* `walkTrajLaw_pi`: on `goodSet` the probability of a finite rectangle is a countable sum over paths along the enumeration of the nuclei;
* `measurable_walkK`: hence `N ↦ walkTrajLaw (nuclei N)` is measurable on `goodSet` (π-λ);
* `measurable_walkSpeed`: the same for the walk with its speed ratios;
* `goodConfigInput_of`: **the input `GoodConfigInput` of block J**, from `GMCInput`, `MassBoundsInput` and T1 Lemma 3.2(i) (`ConeMassInput`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ} {N : Config (Euc d)}

lemma enum_zero_mem_cell (hd : 1 ≤ d) (h : N ∈ goodSet d) : (0 : Euc d) ∈ voronoiCell (nuclei N) (enum d 0 N) := by
  rw [mem_voronoiCell_iff_locPart h, locPart_of_mem_goodSet h]
  have := (enum_spec hd h 0).2
  simpa [atomCount] using this

/-- **The root is the nearest nucleus.** -/
lemma rootNucleus_eq (hd : 1 ≤ d) (h : N ∈ goodSet d) : rootNucleus (nuclei N) = enum d 0 N := by
  have hgood := isGoodNuclei_of_mem_goodSet hd h
  have hroot := hgood.root_mem
  obtain ⟨o, -, huniq⟩ := hgood.existsUnique_root
  rw [huniq _ hroot, huniq (enum d 0 N) ⟨(enum_spec hd h 0).1, enum_zero_mem_cell hd h⟩]

/-- `walkTrajLaw` is the walk from the nearest nucleus. -/
lemma isWalkLaw_of_mem_goodSet (hd : 1 ≤ d) (h : N ∈ goodSet d) : IsWalkLaw (nuclei N) (enum d 0 N) (walkTrajLaw (nuclei N)) := by
  have hgood := isGoodNuclei_of_mem_goodSet hd h
  have := isWalkLaw_walkTrajLaw (exists_walkLaw_of_good hgood hgood.root_mem.1)
  rwa [rootNucleus_eq hd h] at this

lemma hpi_of_mem_goodSet (hd : 1 ≤ d) (h : N ∈ goodSet d) : ∀ v ∈ nuclei N, voronoiPi (nuclei N) v ≠ 0 ∧ voronoiPi (nuclei N) v ≠ ⊤ := by
  have hgood := isGoodNuclei_of_mem_goodSet hd h
  exact fun v hv => ⟨hgood.pi_ne_zero v hv, hgood.pi_ne_top v hv⟩

lemma ae_mem_of_mem_goodSet (hd : 1 ≤ d) (h : N ∈ goodSet d) : ∀ᵐ x ∂walkTrajLaw (nuclei N), ∀ i, x i ∈ nuclei N :=
  (isWalkLaw_of_mem_goodSet hd h).ae_mem (LocFin.countable (locFin_of_mem_goodSet h)) (enum_spec hd h 0).1 (hpi_of_mem_goodSet hd h)

/-! ### Paths along the enumeration -/

/-- The index of a path at time `i`. -/
def pathIdx {n : ℕ} (k : Fin (n + 1) → ℕ) (i : ℕ) : ℕ := if h : i < n + 1 then k ⟨i, h⟩ else 0

/-- The probability of a path. -/
noncomputable def pathProb (N : Config (Euc d)) {n : ℕ} (k : Fin (n + 1) → ℕ) : ℝ≥0∞ :=
  (if pathIdx k 0 = 0 then 1 else 0) * ∏ i ∈ Finset.range n, jumpF N (pathIdx k i) (pathIdx k (i + 1))

lemma measurable_pathProb {n : ℕ} (k : Fin (n + 1) → ℕ) : Measurable fun N : Config (Euc d) => pathProb N k :=
  measurable_const.mul (Finset.measurable_prod _ fun _ _ => measurable_jumpF _ _)

/-- The cylinder of a path. -/
def pathCyl (N : Config (Euc d)) {n : ℕ} (k : Fin (n + 1) → ℕ) : Set (ℕ → Euc d) :=
  {x | ∀ i ≤ n, x i = enum d (pathIdx k i) N}

lemma measure_pathCyl (hd : 1 ≤ d) (h : N ∈ goodSet d) {n : ℕ} (k : Fin (n + 1) → ℕ) :
    walkTrajLaw (nuclei N) (pathCyl N k) = pathProb N k := by
  have hL := isWalkLaw_of_mem_goodSet hd h
  have hc := hL.cylinder n fun i => enum d (pathIdx k i) N
  rw [pathCyl, hc, pathProb]
  congr 1
  · by_cases h0 : pathIdx k 0 = 0
    · simp [h0]
    · have hne : enum d (pathIdx k 0) N ≠ enum d 0 N := fun e => h0 (enum_injective hd h e)
      simp [h0, hne]
  · exact Finset.prod_congr rfl fun i _ => jumpProb_enum hd h _ _

lemma measurableSet_pathCyl (N : Config (Euc d)) {n : ℕ} (k : Fin (n + 1) → ℕ) : MeasurableSet (pathCyl N k) := by
  have : pathCyl N k = ⋂ i ∈ Finset.range (n + 1), (fun x : ℕ → Euc d => x i) ⁻¹' {enum d (pathIdx k i) N} := by
    ext x
    simp [pathCyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)

/-- **The probability of a finite rectangle, along the enumeration.** -/
theorem walkTrajLaw_pi (hd : 1 ≤ d) (h : N ∈ goodSet d) {n : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ n) (t : ℕ → Set (Euc d))
    (ht : ∀ i, MeasurableSet (t i)) :
    walkTrajLaw (nuclei N) ((s : Set ℕ).pi t) =
      ∑' k : Fin (n + 1) → ℕ, haveI := Classical.dec; if ∀ i ∈ s, enum d (pathIdx k i) N ∈ t i then pathProb N k else 0 := by
  classical
  set L := walkTrajLaw (nuclei N) with hL
  have hrect : MeasurableSet ((s : Set ℕ).pi t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (n + 1) → ℕ => (s : Set ℕ).pi t ∩ pathCyl N k) := by
    intro k k' hkk'
    refine Set.disjoint_left.2 fun x hx hx' => hkk' ?_
    funext ⟨i, hi⟩
    have hin : i ≤ n := Nat.lt_succ_iff.1 hi
    have h1 := hx.2 i hin
    have h2 := hx'.2 i hin
    rw [h1] at h2
    have h3 := enum_injective hd h h2
    simpa [pathIdx, hi] using h3
  have hcover : ∀ᵐ x ∂L, x ∈ ⋃ k : Fin (n + 1) → ℕ, pathCyl N k := by
    filter_upwards [ae_mem_of_mem_goodSet hd h] with x hx
    have hidx : ∀ i : Fin (n + 1), ∃ m, enum d m N = x i := fun i => enum_surjective hd h (hx i)
    choose k hk using hidx
    refine mem_iUnion.2 ⟨k, fun i hi => ?_⟩
    have hi' : i < n + 1 := Nat.lt_succ_of_le hi
    simp only [pathIdx, hi', ↓reduceDIte]
    exact (hk ⟨i, hi'⟩).symm
  have heq : L ((s : Set ℕ).pi t) = L (⋃ k : Fin (n + 1) → ℕ, (s : Set ℕ).pi t ∩ pathCyl N k) := by
    rw [← inter_iUnion]
    refine measure_congr ?_
    filter_upwards [hcover] with x hx
    exact propext ⟨fun hxA => ⟨hxA, hx⟩, fun hxA => hxA.1⟩
  rw [heq, measure_iUnion hdisj fun k => hrect.inter (measurableSet_pathCyl N k)]
  refine tsum_congr fun k => ?_
  by_cases hall : ∀ i ∈ s, enum d (pathIdx k i) N ∈ t i
  · have hsub : pathCyl N k ⊆ (s : Set ℕ).pi t := fun x hx i hi => by
      rw [hx i (hs i hi)]
      exact hall i hi
    rw [ite_eq_left hall, inter_eq_right.2 hsub, hL, measure_pathCyl hd h]
  · simp only [hall, ite_false]
    push Not at hall
    obtain ⟨i, hi, hit⟩ := hall
    have hempty : (s : Set ℕ).pi t ∩ pathCyl N k = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxA hxC
      exact hit (hxC i (hs i hi) ▸ hxA i hi)
    rw [hempty, measure_empty]

/-! ### The walk kernel -/

open Classical in
/-- `N ↦ walkTrajLaw (nuclei N)` on `goodSet`, and a Dirac mass off it. -/
noncomputable def walkK (N : Config (Euc d)) : Measure (ℕ → Euc d) :=
  if N ∈ goodSet d then walkTrajLaw (nuclei N) else Measure.dirac fun _ => 0

lemma isProbabilityMeasure_walkK (hd : 1 ≤ d) (N : Config (Euc d)) : IsProbabilityMeasure (walkK N) := by
  classical
  by_cases h : N ∈ goodSet d
  · simp only [walkK, h, ite_true]
    exact (isWalkLaw_of_mem_goodSet hd h).prob
  · simp only [walkK, h, ite_false]
    infer_instance

/-- **The walk is a measurable function of the configuration.** -/
theorem measurable_walkK (hd : 1 ≤ d) : Measurable (walkK : Config (Euc d) → Measure (ℕ → Euc d)) := by
  classical
  have hprob := isProbabilityMeasure_walkK (d := d) hd
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable fun N : Config (Euc d) => walkK N B)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => by simp)
    (by simp) ?_ ?_ ?_ B hB
  · rintro _ ⟨s, t, ht, rfl⟩
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
    set n := s.sup id with hn
    have hs : ∀ i ∈ s, i ≤ n := fun i hi => Finset.le_sup (f := id) hi
    have heq : (fun N : Config (Euc d) => walkK N ((s : Set ℕ).pi t)) = fun N =>
        if N ∈ goodSet d then (∑' k : Fin (n + 1) → ℕ, if ∀ i ∈ s, enum d (pathIdx k i) N ∈ t i then pathProb N k else 0)
        else Measure.dirac (fun _ => (0 : Euc d)) ((s : Set ℕ).pi t) := by
      funext N
      by_cases h : N ∈ goodSet d
      · simp only [walkK, h, ite_true]
        rw [walkTrajLaw_pi hd h hs t ht']
        refine tsum_congr fun k => ?_
        congr
      · simp only [walkK, h, ite_false]
    rw [heq]
    refine Measurable.ite measurableSet_goodSet (Measurable.tsum fun k => ?_) measurable_const
    refine Measurable.ite ?_ (measurable_pathProb k) measurable_const
    have : {N : Config (Euc d) | ∀ i ∈ s, enum d (pathIdx k i) N ∈ t i} = ⋂ i ∈ s, enum d (pathIdx k i) ⁻¹' t i := by
      ext N
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurable_enum _ (ht' i)
  · intro A hA ih
    have heq : (fun N : Config (Euc d) => walkK N Aᶜ) = fun N => 1 - walkK N A := by
      funext N
      rw [prob_compl_eq_one_sub hA]
    rw [heq]
    exact measurable_const.sub ih
  · intro g hdisj hgm ih
    have heq : (fun N : Config (Euc d) => walkK N (⋃ i, g i)) = fun N => ∑' i, walkK N (g i) := by
      funext N
      rw [measure_iUnion hdisj hgm]
    rw [heq]
    exact Measurable.tsum ih

/-- The kernel of the walk. -/
noncomputable def walkKernel (hd : 1 ≤ d) : Kernel (Config (Euc d)) (ℕ → Euc d) := ⟨walkK, measurable_walkK hd⟩

instance isMarkovKernel_walkKernel (hd : 1 ≤ d) : IsMarkovKernel (walkKernel hd) := ⟨isProbabilityMeasure_walkK hd⟩

/-! ### The speed ratios -/

/-- The speed ratio, as a jointly measurable function. -/
noncomputable def speedF (ν N : Config (Euc d)) (v : Euc d) : ℝ≥0∞ :=
  locPart ν {x | locPart N (ball x ‖x - v‖) = 0} / piF N v

theorem measurable_speedF {P : Type*} [MeasurableSpace P] {Mν M : P → Config (Euc d)} (hν : Measurable Mν) (hM : Measurable M) {V : P → Euc d}
    (hV : Measurable V) : Measurable fun p => speedF (Mν p) (M p) (V p) := by
  have hA : MeasurableSet {q : P × Euc d | locPart (M q.1) (ball q.2 ‖q.2 - V q.1‖) = 0} :=
    measurableSet_cellRel (hM.comp measurable_fst) (hV.comp measurable_fst) measurable_snd
  exact (measurable_locPart_section hν hA).div (measurable_piF hM hV)

lemma speedRatio_eq_speedF (hd : 1 ≤ d) (h : N ∈ goodSet d) {ν : Measure (Euc d)} (hν : ∀ R : ℕ, ν (closedBall 0 (R : ℝ)) ≠ ⊤) {v : Euc d}
    (hv : v ∈ nuclei N) : speedRatio ν (nuclei N) v = speedF ν N v := by
  have hset : voronoiCell (nuclei N) v = {x | locPart N (ball x ‖x - v‖) = 0} := by
    ext x
    exact mem_voronoiCell_iff_locPart h v x
  rw [speedRatio, speedF, hset, locPart_eq hν, voronoiPi_eq_piF hd h hv]

/-- The pair of the walk and its speed ratios, in jointly measurable form. -/
noncomputable def speedPair (ν N : Config (Euc d)) (x : ℕ → Euc d) : (ℕ → Euc d) × (ℕ → ℝ≥0∞) := (x, fun j => speedF ν N (x j))

lemma walkSpeedLaw_eq_map (hd : 1 ≤ d) (h : N ∈ goodSet d) {ν : Measure (Euc d)} (hν : ∀ R : ℕ, ν (closedBall 0 (R : ℝ)) ≠ ⊤) :
    walkSpeedLaw ν (nuclei N) = (walkTrajLaw (nuclei N)).map (speedPair ν N) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_of_mem_goodSet hd h] with x hx
  refine Prod.ext rfl ?_
  funext j
  exact speedRatio_eq_speedF hd h hν (hx j)

/-- **The walk with its speed ratios is a measurable kernel of the intensity and of the configuration.** -/
theorem measurable_walkSpeed (hd : 1 ≤ d) {F : Type*} [MeasurableSpace F] {ν : F → Measure (Euc d)} (hν : Measurable ν)
    (hfin : ∀ f, ∀ R : ℕ, ν f (closedBall 0 (R : ℝ)) ≠ ⊤) :
    Measurable (haveI := Classical.dec; fun p : F × Config (Euc d) =>
      if p.2 ∈ goodSet d then walkSpeedLaw (ν p.1) (nuclei p.2) else 0) := by
  classical
  have hpair : Measurable fun q : (F × Config (Euc d)) × (ℕ → Euc d) => speedPair (ν q.1.1) q.1.2 q.2 := by
    refine measurable_snd.prodMk (measurable_pi_iff.2 fun j => ?_)
    exact measurable_speedF (hν.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hT := hpair hA
  let κ : Kernel (F × Config (Euc d)) (ℕ → Euc d) := (walkKernel hd).comap Prod.snd measurable_snd
  have hκ := Kernel.measurable_kernel_prodMk_left (κ := κ) hT
  have heq : (fun p : F × Config (Euc d) => (if p.2 ∈ goodSet d then walkSpeedLaw (ν p.1) (nuclei p.2) else 0 : Measure _) A) =
      fun p => if p.2 ∈ goodSet d then κ p
        (Prod.mk p ⁻¹' ((fun q : (F × Config (Euc d)) × (ℕ → Euc d) => speedPair (ν q.1.1) q.1.2 q.2) ⁻¹' A)) else 0 := by
    funext p
    by_cases hp : p.2 ∈ goodSet d
    · simp only [hp, ite_true]
      have hm : Measurable (speedPair (ν p.1) p.2) := hpair.comp measurable_prodMk_left
      rw [walkSpeedLaw_eq_map hd hp (hfin p.1), Measure.map_apply hm hA]
      show _ = walkK p.2 _
      simp only [walkK, hp, ite_true]
      rfl
    · simp [hp]
  rw [heq]
  exact Measurable.ite (measurable_snd measurableSet_goodSet) hκ measurable_const

/-! ### The input of block J -/

/-- **T1 Lemma 3.2(i)** on the cone: `M_h` has infinite mass on every open cone. This belongs to the field blocks; it is in no `…Input` of ARCHITECTURE §4 (request W5-R1). -/
def ConeMassInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → HigherDimLQGMetric.DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P → ∀ᵐ ω ∂P, ConeInfiniteMass (gmc γ (h ω))

lemma gmc_closedBall_ne_top (β : ℝ) (f : HigherDimLQGMetric.DistRd d) (R : ℕ) : gmc β f (closedBall 0 (R : ℝ)) ≠ ⊤ := by
  classical
  by_cases hex : ∃ μ, IsGMCLimit β f μ
  · have hμ := hex.choose_spec
    rw [gmc_eq_of_isGMCLimit hμ]
    have := hμ.1
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  · simp [gmc, hex]

/-- **`GoodConfigInput`**, from the field inputs. -/
theorem goodConfigInput_of (hg : GMCInput) (hm : MassBoundsInput) (hc : ConeMassInput) : GoodConfigInput where
  exists_good := fun d γ hγ => by
    have hd : 1 ≤ d := by
      have := hγ.three_le
      omega
    refine ⟨goodSet d, measurableSet_goodSet, fun N hN => isGoodNuclei_of_mem_goodSet hd hN, fun Ω mΩ P hP h hcone => ?_, ?_⟩
    · filter_upwards [hm d γ hγ Ω mΩ P hP h hcone, hc d γ hγ Ω mΩ P hP h hcone] with ω h1 h2 c hc₀
      exact pppLaw_smul_goodSet_compl hd h1 h2 hc₀
    · have := measurable_walkSpeed hd (hg.measurable_gmc d (alpha d γ)) (fun f R => gmc_closedBall_ne_top _ f R)
      convert this
  exists_walkLaw := fun hS _ ho => exists_walkLaw_of_good hS ho

end GMCTilings.Voronoi
