import NonposCharge.Defs.S02
import NonposCharge.Proofs.S02PathApprox
import Mathlib.Topology.TietzeExtension

/-!
# Lemma 2.21 (`lem:polygonal`)

`f` is continuous on `U` only. Near a given path it is replaced by a continuous function on `ℝ^d` (`exists_local_extension`); then open sets and
closed convex sets are treated together.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (IsPcwC1Path segPath polygonPath ratPoly ratPt ratVert RatPolyIdx concatPath lfppLength)
open scoped ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} {ξ : ℝ} {U : Set (Space d)}

/-- The two kinds of sets of Lemma 2.21. -/
abbrev OpenOrConvex (U : Set (Space d)) : Prop := IsOpen U ∨ (IsClosed U ∧ Convex ℝ U ∧ (interior U).Nonempty)

theorem weightedLength_congr {f g : Space d → ℝ} {W : Set (Space d)} (h : EqOn f g W) {P : ℝ → Space d}
    (hP : MapsTo P (Icc 0 1) W) : weightedLength ξ f P = weightedLength ξ g P :=
  setLIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [h (hP ht)]

/-- A continuous function on a closed set extends. -/
theorem exists_continuous_eqOn {f : Space d → ℝ} {F : Set (Space d)} (hF : IsClosed F) (hf : ContinuousOn f F) :
    ∃ φ : Space d → ℝ, Continuous φ ∧ EqOn f φ F := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hF (⟨F.domRestrict f, hf.domRestrict⟩ : C(F, ℝ))
  exact ⟨g, g.continuous, fun x hx => (DFunLike.congr_fun hg ⟨x, hx⟩).symm⟩

/-- Near a compact `K ⊆ U` the function `f` is the restriction of a continuous `φ`; segments between points of `U` which are close to `K` stay in the
set `W ⊆ U` on which `f = φ`. -/
theorem exists_local_extension (hU : OpenOrConvex U) {f : Space d → ℝ} (hf : ContinuousOn f U) {K : Set (Space d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (φ : Space d → ℝ) (r : ℝ) (W : Set (Space d)), Continuous φ ∧ 0 < r ∧ W ⊆ U ∧ K ⊆ W ∧ EqOn f φ W ∧
      ∀ a ∈ U, ∀ b ∈ U, MapsTo (segPath a b) (Icc 0 1) (Metric.cthickening r K) → MapsTo (segPath a b) (Icc 0 1) W := by
  rcases hU with hU | ⟨hc, hconv, -⟩
  · obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨φ, hφ, h⟩ := exists_continuous_eqOn Metric.isClosed_cthickening (hf.mono hrU)
    exact ⟨φ, r, _, hφ, hr, hrU, Metric.self_subset_cthickening K, h, fun _ _ _ _ h => h⟩
  · obtain ⟨φ, hφ, h⟩ := exists_continuous_eqOn hc hf
    exact ⟨φ, 1, U, hφ, one_pos, subset_rfl, hKU, h, fun a ha b hb _ => HigherDimLFPP.mapsTo_segPath hconv ha hb⟩

/-- The rational points of the interior of `U` are dense in `U`. -/
theorem subset_closure_rat (hU : OpenOrConvex U) : U ⊆ closure (interior U ∩ range (ratPt (d := d))) := by
  refine Subset.trans ?_ (closure_minimal (HigherDimLFPP.dense_range_ratPt.open_subset_closure_inter isOpen_interior) isClosed_closure)
  rcases hU with hU | ⟨-, hconv, hne⟩
  · rw [hU.interior_eq]; exact subset_closure
  · rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure

/-- A polygonal path with rational inner vertices is a `ratPoly`. -/
theorem exists_ratPoly_eq {T : Set (Space d)} {N : ℕ} {p : ℕ → Space d} (hN : 0 < N)
    (hp : ∀ i, 0 < i → i < N → p i ∈ T ∩ range (ratPt (d := d))) :
    ∃ q : RatPolyIdx d, (∀ i, ratPt (q.2 i) ∈ T) ∧ ratPoly (p 0) (p N) q = polygonPath p N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hex : ∀ j : Fin M, ∃ r : Fin d → ℚ, ratPt r = p (j + 1) := fun j => (hp (j + 1) (Nat.succ_pos _) (by omega)).2
  choose qv hqv using hex
  refine ⟨⟨M, qv⟩, fun (i : Fin M) => (hqv i).symm ▸ (hp (i + 1) (Nat.succ_pos _) (by omega)).1, ?_⟩
  refine HigherDimLFPP.polygonPath_congr (N := M + 1) fun i (hi : i ≤ M + 1) => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact HigherDimLFPP.ratVert_zero _ _ _
  rcases hi.lt_or_eq with hiM | rfl
  · have h1 : i - 1 < M := by omega
    have hne : i ≠ 0 := by omega
    show (if i = 0 then p 0 else if h : i - 1 < M then ratPt (qv ⟨i - 1, h⟩) else p (M + 1)) = p i
    rw [ite_eq_right hne, dite_eq_left h1, hqv]
    show p (i - 1 + 1) = p i
    congr 1
    omega
  · exact HigherDimLFPP.ratVert_last _ _ _

/-- Approximation of one path by a polygonal path of the countable family. -/
theorem exists_ratPolyIn_le (hU : OpenOrConvex U) {f : Space d → ℝ} (hf : ContinuousOn f U) {x y : Space d} {γ : ℝ → Space d}
    (hγ : IsPcwC1Path γ x y) (hγU : MapsTo γ (Icc 0 1) U) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ ratPolyIn U x y, weightedLength ξ f (ratPoly x y q) ≤ weightedLength ξ f γ + ENNReal.ofReal η := by
  obtain ⟨φ, r, W, hφ, hr, hWU, hKW, hfφ, hseg⟩ := exists_local_extension hU hf
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn) hγU.image_subset
  obtain ⟨N, p, hN, h0, h1, hS, hnear, hlen⟩ := exists_polygonPath_near (ζ := ξ) hφ hγ
    (fun t ht => subset_closure_rat hU (hγU ht)) hr hη
  have hxy := hγ.mem_of_mapsTo hγU
  have hpU : ∀ i ≤ N, p i ∈ U := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 ▸ hxy.1
    rcases hi.lt_or_eq with hi | rfl
    · exact interior_subset (hS i hi0 hi).1
    · exact h1 ▸ hxy.2
  have hγW : MapsTo γ (Icc 0 1) W := fun t ht => hKW ⟨t, ht, rfl⟩
  have hpW : MapsTo (polygonPath p N) (Icc 0 1) W := by
    refine HigherDimLFPP.mapsTo_polygonPath p N ?_ fun i hi => hseg _ (hpU i hi.le) _ (hpU (i + 1) hi) (hnear i hi)
    rw [h0, ← hγ.source]; exact hγW ⟨le_rfl, zero_le_one⟩
  obtain ⟨q, hq, hqe⟩ := exists_ratPoly_eq hN hS
  rw [h0, h1] at hqe
  refine ⟨q, ⟨hq, hqe ▸ hpW.mono_right hWU⟩, ?_⟩
  rw [hqe, weightedLength_congr hfφ hpW, weightedLength_congr hfφ hγW]
  have hpC := HigherDimLFPP.isPcwC1Path_polygonPath p N
  change lfppLen ξ φ _ ≤ lfppLen ξ φ _ + _
  rw [lfppLen_eq_ofReal hφ hpC, lfppLen_eq_ofReal hφ hγ, ← ENNReal.ofReal_add (HigherDimLFPP.lfppLength_nonneg _ _ _) hη.le]
  exact ENNReal.ofReal_le_ofReal hlen

/-- **Lemma 2.21(a)**. -/
theorem weightedDistanceIn_eq_iInf_ratPoly (hU : OpenOrConvex U) {f : Space d → ℝ} (hf : ContinuousOn f U) (x y : Space d) :
    weightedDistanceIn ξ f U x y = ⨅ q ∈ ratPolyIn U x y, weightedLength ξ f (ratPoly x y q) := by
  apply le_antisymm
  · exact le_iInf₂ fun q hq => fieldDistIn_le_lfppLen (HigherDimLFPP.isPcwC1Path_ratPoly x y q) hq.2
  · refine le_iInf fun γ => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨q, hq, h⟩ := exists_ratPolyIn_le (ξ := ξ) hU hf γ.2.1 γ.2.2 (NNReal.coe_pos.2 hη)
    rw [ENNReal.ofReal_coe_nnreal] at h
    exact (iInf₂_le q hq).trans h

/-- One path between points of `A`, `B` is approximated by paths between points of dense subsets. -/
theorem weightedSetDistanceIn_dense_le (hU : OpenOrConvex U) {f : Space d → ℝ} (hf : ContinuousOn f U)
    {A₀ B₀ : Set (Space d)} (hA : A₀ ⊆ U) (hB : B₀ ⊆ U) {x y : Space d} (hx : x ∈ closure A₀) (hy : y ∈ closure B₀)
    {γ : ℝ → Space d} (hγ : IsPcwC1Path γ x y) (hγU : MapsTo γ (Icc 0 1) U) {η : ℝ} (hη : 0 < η) :
    weightedSetDistanceIn ξ f U A₀ B₀ ≤ weightedLength ξ f γ + ENNReal.ofReal η := by
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨φ, r, W, hφ, hr, hWU, hKW, hfφ, hseg⟩ := exists_local_extension hU hf hK hγU.image_subset
  have hγW : MapsTo γ (Icc 0 1) W := fun t ht => hKW ⟨t, ht, rfl⟩
  have hxy := hγ.mem_of_mapsTo hγU
  have hxK : x ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ.source⟩
  have hyK : y ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ.target⟩
  obtain ⟨B, hBb⟩ := (hK.cthickening (r := r)).exists_bound_of_continuousOn (f := fun z => Real.exp (ξ * φ z))
    (Real.continuous_exp.comp (continuous_const.mul hφ)).continuousOn
  have hB' : ∀ z ∈ Metric.cthickening r (γ '' Icc 0 1), Real.exp (ξ * φ z) ≤ B := fun z hz => (Real.le_norm_self _).trans (hBb z hz)
  have hB0 : 0 < B := (Real.exp_pos _).trans_le (hB' x (Metric.self_subset_cthickening _ hxK))
  set δ := min r (η / (2 * B)) with hδ
  have hδ0 : 0 < δ := lt_min hr (by positivity)
  have hδB : B * δ ≤ η / 2 := by
    calc B * δ ≤ B * (η / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le
      _ = η / 2 := by field_simp
  obtain ⟨x', hx', hxd⟩ := Metric.mem_closure_iff.1 hx δ hδ0
  obtain ⟨y', hy', hyd⟩ := Metric.mem_closure_iff.1 hy δ hδ0
  have ball : ∀ z ∈ γ '' Icc 0 1, Metric.closedBall z r ⊆ Metric.cthickening r (γ '' Icc 0 1) := fun z hz w hw =>
    Metric.mem_cthickening_of_dist_le w z r _ hz hw
  have near : ∀ z ∈ γ '' Icc 0 1, ∀ a b : Space d, dist a z ≤ r → dist b z ≤ r →
      MapsTo (segPath a b) (Icc 0 1) (Metric.cthickening r (γ '' Icc 0 1)) := fun z hz a b ha hb =>
    (HigherDimLFPP.mapsTo_segPath (convex_closedBall z r) ha hb).mono_right (ball z hz)
  have s₁ := near x hxK x' x (by rw [dist_comm]; exact hxd.le.trans (min_le_left _ _)) (by rw [dist_self]; exact hr.le)
  have s₂ := near y hyK y y' (by rw [dist_self]; exact hr.le) (by rw [dist_comm]; exact hyd.le.trans (min_le_left _ _))
  have c₁ : lfppLength ξ φ (segPath x' x) ≤ η / 2 := by
    refine (HigherDimLFPP.lfppLength_segPath_le hφ x' x fun u hu => hB' _ (s₁ hu)).trans (le_trans ?_ hδB)
    rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hxd.le hB0.le
  have c₂ : lfppLength ξ φ (segPath y y') ≤ η / 2 := by
    refine (HigherDimLFPP.lfppLength_segPath_le hφ y y' fun u hu => hB' _ (s₂ hu)).trans (le_trans ?_ hδB)
    rw [← dist_eq_norm, dist_comm]; exact mul_le_mul_of_nonneg_left hyd.le hB0.le
  have p₁ := HigherDimLFPP.isPcwC1Path_segPath x' x
  have p₂ := HigherDimLFPP.isPcwC1Path_segPath y y'
  have hP := p₁.concat (hγ.concat p₂)
  have hPW : MapsTo (concatPath (segPath x' x) (concatPath γ (segPath y y'))) (Icc 0 1) W :=
    HigherDimLFPP.mapsTo_concatPath (hseg _ (hA hx') _ hxy.1 s₁)
      (HigherDimLFPP.mapsTo_concatPath hγW (hseg _ hxy.2 _ (hB hy') s₂))
  refine (weightedSetDistanceIn_le ξ f hx' hy').trans ((fieldDistIn_le_lfppLen hP (hPW.mono_right hWU)).trans ?_)
  change weightedLength ξ f _ ≤ _
  rw [weightedLength_congr hfφ hPW, weightedLength_congr hfφ hγW]
  change lfppLen ξ φ _ ≤ lfppLen ξ φ _ + _
  rw [lfppLen_eq_ofReal hφ hP, lfppLen_eq_ofReal hφ hγ, ← ENNReal.ofReal_add (HigherDimLFPP.lfppLength_nonneg _ _ _) hη.le,
    HigherDimLFPP.lfppLength_concatPath hφ p₁ (hγ.concat p₂), HigherDimLFPP.lfppLength_concatPath hφ hγ p₂]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 2.21(b)**. -/
theorem weightedSetDistanceIn_dense (hU : OpenOrConvex U) {f : Space d → ℝ} (hf : ContinuousOn f U) {A B A₀ B₀ : Set (Space d)}
    (hA : A ⊆ U) (hB : B ⊆ U) (hA₀ : A₀ ⊆ A) (hB₀ : B₀ ⊆ B) (hAc : A ⊆ closure A₀) (hBc : B ⊆ closure B₀) :
    weightedSetDistanceIn ξ f U A₀ B₀ = weightedSetDistanceIn ξ f U A B := by
  refine le_antisymm (le_iInf fun p => le_iInf fun γ => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
    (weightedSetDistanceIn_anti ξ f subset_rfl hA₀ hB₀)
  have h := weightedSetDistanceIn_dense_le (ξ := ξ) hU hf (hA₀.trans hA) (hB₀.trans hB) (hAc p.1.2) (hBc p.2.2) γ.2.1 γ.2.2
    (NNReal.coe_pos.2 hη)
  rwa [ENNReal.ofReal_coe_nnreal] at h

/-- The length of a fixed path in `U` is a measurable function of `f`; `f` is continuous on `U` only. -/
theorem measurable_weightedLength {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Space d → ℝ} (hc : ∀ ω, ContinuousOn (f ω) U)
    (hm : ∀ x ∈ U, Measurable fun ω => f ω x) {Q : ℝ → Space d} (hQ : ContinuousOn Q (Icc 0 1)) (hQU : MapsTo Q (Icc 0 1) U) :
    Measurable fun ω => weightedLength ξ (f ω) Q := by
  set c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t with hcdef
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc _ _ _ t).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hH : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => f ω (Q (c t))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ((hc ω).comp hQ hQU).comp_continuous hcc hcI) fun t => hm _ (hQU (hcI t))
  have heq : (fun ω => weightedLength ξ (f ω) Q) = fun ω => ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (ξ * f ω (Q (c t))) * ‖deriv Q t‖) :=
    funext fun ω => setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp only [hcdef, projIcc_of_mem zero_le_one ht]
  rw [heq]
  have hF : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (ξ * f p.1 (Q (c p.2))) * ‖deriv Q p.2‖) :=
    ((((hH.comp measurable_swap).const_mul ξ).exp).mul ((measurable_deriv Q).comp measurable_snd).norm).ennreal_ofReal
  exact hF.lintegral_prod_right'

/-- Measurable choice of a near-minimizer in a countable family. -/
theorem exists_measurable_choice {Ω E : Type*} [MeasurableSpace Ω] [Nonempty E] {𝓠 : Set E} (h𝓠 : 𝓠.Countable) {L : Ω → E → ℝ≥0∞}
    (hL : ∀ Q ∈ 𝓠, Measurable fun ω => L ω Q) {D : Ω → ℝ≥0∞} (hD : ∀ ω, D ω = ⨅ Q ∈ 𝓠, L ω Q) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Φ : Ω → E, (∀ ω, D ω < ∞ → Φ ω ∈ 𝓠 ∧ L ω (Φ ω) ≤ D ω + ε) ∧ ∀ Q, MeasurableSet {ω | D ω < ∞ ∧ Φ ω = Q} := by
  have hDm : Measurable D := by
    rw [show D = fun ω => ⨅ Q ∈ 𝓠, L ω Q from funext hD]
    exact Measurable.biInf _ h𝓠 hL
  rcases 𝓠.eq_empty_or_nonempty with rfl | hne
  · have h : ∀ ω, ¬ D ω < ∞ := fun ω => by simp [hD]
    exact ⟨fun _ => Classical.arbitrary E, fun ω hω => absurd hω (h ω), fun Q => by simp [h]⟩
  obtain ⟨e, rfl⟩ := h𝓠.exists_eq_range hne
  have hLe : ∀ n, Measurable fun ω => L ω (e n) := fun n => hL _ ⟨n, rfl⟩
  have hex : ∀ ω, D ω < ∞ → ∃ n, L ω (e n) ≤ D ω + ε := by
    intro ω hω
    have h : (⨅ Q ∈ range e, L ω Q) < D ω + ε := (hD ω).symm.trans_lt (ENNReal.lt_add_right hω.ne hε)
    simp only [iInf_range, iInf_lt_iff] at h
    exact h.imp fun n hn => hn.le
  have hG : ∀ n, MeasurableSet {ω | L ω (e n) ≤ D ω + ε} := fun n => measurableSet_le (hLe n) (hDm.add_const ε)
  refine ⟨fun ω => e (sInf {n | L ω (e n) ≤ D ω + ε}), fun ω hω => ⟨⟨_, rfl⟩, Nat.sInf_mem (hex ω hω)⟩, fun Q => ?_⟩
  have key : {ω | D ω < ∞ ∧ e (sInf {n | L ω (e n) ≤ D ω + ε}) = Q} = ⋃ n ∈ {n | e n = Q},
      ({ω | D ω < ∞} ∩ ({ω | L ω (e n) ≤ D ω + ε} ∩ ⋂ m ∈ {m | m < n}, {ω | L ω (e m) ≤ D ω + ε}ᶜ)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, exists_prop]
    constructor
    · rintro ⟨hω, hQ⟩
      exact ⟨_, hQ, hω, Nat.sInf_mem (hex ω hω), fun m hm => Nat.notMem_of_lt_sInf hm⟩
    · rintro ⟨n, hn, hω, h1, h2⟩
      refine ⟨hω, ?_⟩
      have : sInf {n | L ω (e n) ≤ D ω + ε} = n :=
        le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h => h2 _ h (Nat.sInf_mem (hex ω hω)))
      rw [this, hn]
  rw [key]
  exact MeasurableSet.biUnion (to_countable _) fun n _ => (measurableSet_lt hDm measurable_const).inter
    ((hG n).inter (MeasurableSet.biInter (to_countable _) fun m _ => (hG m).compl))

/-- Every set has a countable dense subset. -/
theorem exists_countable_dense_subset (A : Set (Space d)) : ∃ A₀ ⊆ A, A₀.Countable ∧ A ⊆ closure A₀ :=
  let ⟨A₀, h, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace A).exists_countable_dense_subset
  ⟨A₀, h, hc, hd⟩

/-- **Lemma 2.21** (`lem:polygonal`). -/
theorem polygonal_paths_suffice (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {U : Set (Space d)}
    (hU : IsOpen U ∨ (IsClosed U ∧ Convex ℝ U ∧ (interior U).Nonempty)) :
    (∀ f : Space d → ℝ, ContinuousOn f U → ∀ x ∈ U, ∀ y ∈ U,
      weightedDistanceIn ξ f U x y = ⨅ q ∈ ratPolyIn U x y, weightedLength ξ f (HigherDimLFPP.ratPoly x y q)) ∧
    (∀ f : Space d → ℝ, ContinuousOn f U → ∀ A B A₀ B₀ : Set (Space d), A ⊆ U → B ⊆ U → A₀ ⊆ A → B₀ ⊆ B →
      A ⊆ closure A₀ → B ⊆ closure B₀ → weightedSetDistanceIn ξ f U A₀ B₀ = weightedSetDistanceIn ξ f U A B) ∧
    ∀ A B : Set (Space d), A ⊆ U → B ⊆ U → ∃ 𝓠 : Set (ℝ → Space d), 𝓠.Countable ∧
      (∀ Q ∈ 𝓠, ∃ x ∈ A, ∃ y ∈ B, ∃ q ∈ ratPolyIn U x y, Q = HigherDimLFPP.ratPoly x y q) ∧
      (∀ f : Space d → ℝ, ContinuousOn f U → weightedSetDistanceIn ξ f U A B = ⨅ Q ∈ 𝓠, weightedLength ξ f Q) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Space d → ℝ), (∀ ω, ContinuousOn (f ω) U) →
        (∀ x ∈ U, Measurable fun ω => f ω x) →
        (Measurable fun ω => weightedSetDistanceIn ξ (f ω) U A B) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Φ : Ω → ℝ → Space d,
          (∀ ω, weightedSetDistanceIn ξ (f ω) U A B < ∞ → Φ ω ∈ 𝓠 ∧
            weightedLength ξ (f ω) (Φ ω) ≤ weightedSetDistanceIn ξ (f ω) U A B + ENNReal.ofReal ε) ∧
          ∀ Q : ℝ → Space d, MeasurableSet {ω | weightedSetDistanceIn ξ (f ω) U A B < ∞ ∧ Φ ω = Q} := by
  refine ⟨fun f hf x _ y _ => weightedDistanceIn_eq_iInf_ratPoly hU hf x y,
    fun f hf A B A₀ B₀ hA hB hA₀ hB₀ hAc hBc => weightedSetDistanceIn_dense hU hf hA hB hA₀ hB₀ hAc hBc, fun A B hA hB => ?_⟩
  obtain ⟨A₀, hA₀, hAn, hAc⟩ := exists_countable_dense_subset A
  obtain ⟨B₀, hB₀, hBn, hBc⟩ := exists_countable_dense_subset B
  set 𝓠 : Set (ℝ → Space d) := ⋃ x ∈ A₀, ⋃ y ∈ B₀, (fun q => ratPoly x y q) '' ratPolyIn U x y with h𝓠def
  have h𝓠 : 𝓠.Countable := hAn.biUnion fun x _ => hBn.biUnion fun y _ => (to_countable _).image _
  have hmem : ∀ Q ∈ 𝓠, ∃ x ∈ A, ∃ y ∈ B, ∃ q ∈ ratPolyIn U x y, Q = ratPoly x y q := by
    intro Q hQ
    simp only [h𝓠def, mem_iUnion, exists_prop] at hQ
    obtain ⟨x, hx, y, hy, q, hq, rfl⟩ := hQ
    exact ⟨x, hA₀ hx, y, hB₀ hy, q, hq, rfl⟩
  have hinf : ∀ f : Space d → ℝ, ContinuousOn f U → weightedSetDistanceIn ξ f U A B = ⨅ Q ∈ 𝓠, weightedLength ξ f Q := by
    intro f hf
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => ?_
      obtain ⟨x, hx, y, hy, q, hq, rfl⟩ := hmem Q hQ
      exact (weightedSetDistanceIn_le ξ f hx hy).trans
        (fieldDistIn_le_lfppLen (HigherDimLFPP.isPcwC1Path_ratPoly x y q) hq.2)
    · rw [← weightedSetDistanceIn_dense hU hf hA hB hA₀ hB₀ hAc hBc]
      refine le_iInf fun p => ?_
      rw [weightedDistanceIn_eq_iInf_ratPoly hU hf]
      refine le_iInf₂ fun q hq => iInf₂_le (ratPoly (p.1 : Space d) p.2 q) ?_
      exact mem_iUnion₂.2 ⟨p.1, p.1.2, mem_iUnion₂.2 ⟨p.2, p.2.2, q, hq, rfl⟩⟩
  refine ⟨𝓠, h𝓠, hmem, hinf, ?_⟩
  intro Ω _ f hc hm
  have hL : ∀ Q ∈ 𝓠, Measurable fun ω => weightedLength ξ (f ω) Q := by
    intro Q hQ
    obtain ⟨x, -, y, -, q, hq, rfl⟩ := hmem Q hQ
    exact measurable_weightedLength hc hm (HigherDimLFPP.isPcwC1Path_ratPoly x y q).continuousOn hq.2
  have hD : ∀ ω, weightedSetDistanceIn ξ (f ω) U A B = ⨅ Q ∈ 𝓠, weightedLength ξ (f ω) Q := fun ω => hinf _ (hc ω)
  refine ⟨?_, fun ε hε => exists_measurable_choice h𝓠 hL hD (ENNReal.ofReal_pos.2 hε).ne'⟩
  simp_rw [hD]
  exact Measurable.biInf _ h𝓠 hL

end NonposCharge.Proofs
