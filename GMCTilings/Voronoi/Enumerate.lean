import GMCTilings.Voronoi.Good

/-!
# Measurable enumeration of the nuclei

On `goodSet` the atoms have distinct norms and mass one, so they are enumerated by the number of atoms strictly closer to `0`: `enum k N` is the `k`-th nearest nucleus. `measurable_enum`: it is
measurable in `N` (T1 Lemma 1.S(a)).

The integrals against configurations are taken through `locPart`, an s-finite kernel which is the identity on locally finite measures.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ}

/-! ### Integrals against locally finite configurations -/

/-- The annuli. -/
def annulus (d : ℕ) (j : ℕ) : Set (Euc d) := disjointed (fun n : ℕ => closedBall 0 (n : ℝ)) j

lemma measurableSet_annulus (j : ℕ) : MeasurableSet (annulus d j) :=
  MeasurableSet.disjointed (fun _ => measurableSet_closedBall) j

lemma iUnion_annulus : ⋃ j, annulus d j = univ := by
  show ⋃ j, disjointed (fun n : ℕ => closedBall (0 : Euc d) (n : ℝ)) j = univ
  rw [iUnion_disjointed]
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact ⟨n, by simpa using hn⟩

/-- `N` on locally finite measures, assembled from finite pieces. -/
noncomputable def locPart (N : Config (Euc d)) : Config (Euc d) := Measure.sum fun j => finPart (N.restrict (annulus d j))

lemma locPart_eq {N : Config (Euc d)} (h : ∀ R : ℕ, N (closedBall 0 (R : ℝ)) ≠ ⊤) : locPart N = N := by
  have hfin : ∀ j, (N.restrict (annulus d j) : Config (Euc d)) univ ≠ ⊤ := fun j => by
    rw [Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top (h j) (measure_mono (disjointed_subset _ j))
  simp_rw [locPart, finPart_of_ne_top (hfin _)]
  have hsum := Measure.restrict_iUnion (μ := N) (s := annulus d) (disjoint_disjointed _) measurableSet_annulus
  rw [← hsum, iUnion_annulus, Measure.restrict_univ]

lemma locPart_zero : locPart (0 : Config (Euc d)) = 0 := locPart_eq fun _ => by simp

/-- `locPart` as a kernel. -/
noncomputable def locKernel : Kernel (Config (Euc d)) (Euc d) :=
  Kernel.sum fun j => finPartKernel.comap (fun N : Config (Euc d) => (N.restrict (annulus d j) : Config (Euc d)))
    (measurable_config_restrict (measurableSet_annulus j))

instance isSFiniteKernel_locKernel : IsSFiniteKernel (locKernel (d := d)) := by
  unfold locKernel
  infer_instance

lemma locKernel_apply (N : Config (Euc d)) : locKernel N = locPart N := by
  ext s hs
  rw [locKernel, Kernel.sum_apply' _ _ hs, locPart, Measure.sum_apply _ hs]
  rfl

/-- Joint measurability of `locPart`. -/
lemma measurable_locPart_section {P : Type*} [MeasurableSpace P] {N : P → Config (Euc d)} (hN : Measurable N)
    {A : Set (P × Euc d)} (hA : MeasurableSet A) : Measurable fun p => locPart (N p) (Prod.mk p ⁻¹' A) := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := locKernel.comap N hN) hA
  simpa only [Kernel.comap_apply, locKernel_apply] using h

/-! ### Atoms on the good set -/

variable {N : Config (Euc d)}

lemma locPart_of_mem_goodSet (h : N ∈ goodSet d) : locPart N = N := locPart_eq (measure_closedBall_ne_top_of_mem h)

/-- Masses of bounded sets are natural numbers on `goodSet`. -/
lemma exists_natCast_apply (h : N ∈ goodSet d) {T : Set (Euc d)} (hT : MeasurableSet T) {R : ℕ} (hTR : T ⊆ closedBall 0 (R : ℝ)) :
    ∃ k : ℕ, N T = (k : ℝ≥0∞) := by
  classical
  obtain ⟨n, z, hz⟩ := restrict_isPointMeasure h R
  have h1 : (N.restrict (closedBall 0 (R : ℝ))) T = N T := by rw [Measure.restrict_apply hT, inter_eq_left.2 hTR]
  rw [← h1, hz, Measure.finsetSum_apply]
  refine ⟨∑ i, if z i ∈ T then 1 else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ hT]
  by_cases hi : z i ∈ T <;> simp [hi]

/-- **Atoms have mass one on `goodSet`.** -/
theorem singleton_le_one_of_mem_goodSet (h : N ∈ goodSet d) (x : Euc d) : N {x} ≤ 1 := by
  classical
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  have hxR : x ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa using hR
  obtain ⟨n, z, hz⟩ := restrict_isPointMeasure h R
  have hres : (N.restrict (closedBall 0 (R : ℝ))) {x} = N {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 hxR)]
  have hfin : (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) univ ≠ ⊤ := by
    rw [hz]
    simp [Measure.finsetSum_apply]
  have hdiag := h.2.2.2 R
  have hg : Measurable fun p : Euc d × Euc d => (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator isClosed_diagonal.measurableSet
  have hmass : N (closedBall 0 (R : ℝ)) = (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) univ := by
    rw [Measure.restrict_apply_univ]
  rw [hmass, diagCount, finPart_of_ne_top hfin, hz, lintegral_lintegral_sum_dirac z hg] at hdiag
  -- the multiplicities, in `ℕ`
  let m : Fin n → ℕ := fun i => (Finset.univ.filter fun j => z j = z i).card
  have hmval : ∀ i, ∑ j, (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) (z i, z j) = (m i : ℝ≥0∞) := by
    intro i
    show _ = (((Finset.univ.filter fun j => z j = z i).card : ℕ) : ℝ≥0∞)
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : z j = z i
    · simp [hj]
    · have : (z i, z j) ∉ diagonal (Euc d) := fun e => hj (Eq.symm e)
      simp [this, hj]
  simp_rw [hmval] at hdiag
  have hunit : (∑ i, Measure.dirac (z i) : Config (Euc d)) univ = ((n : ℕ) : ℝ≥0∞) := by
    simp [Measure.finsetSum_apply]
  rw [hunit, ← Nat.cast_sum] at hdiag
  have hdiag' : ∑ i, m i = n := by exact_mod_cast hdiag
  have hm1 : ∀ i, 1 ≤ m i := fun i => Finset.card_pos.2 ⟨i, by simp⟩
  have hallone : ∀ i, m i = 1 := by
    have heq : ∑ i, m i = ∑ _i : Fin n, 1 := by simp [hdiag']
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hm1 i).1 heq.symm i (Finset.mem_univ i)).symm
  rw [← hres, hz, Measure.finsetSum_apply]
  by_cases hex : ∃ i, z i = x
  · obtain ⟨i, rfl⟩ := hex
    have h1 : ∀ j, Measure.dirac (z j) {z i} = if z j = z i then (1 : ℝ≥0∞) else 0 := fun j => by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases hj : z j = z i <;> simp [hj]
    simp_rw [h1]
    have h2 : ∑ j, (if z j = z i then (1 : ℝ≥0∞) else 0) = (m i : ℝ≥0∞) := by
      show _ = (((Finset.univ.filter fun j => z j = z i).card : ℕ) : ℝ≥0∞)
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z j = z i <;> simp [hj]
    rw [h2, hallone i]
    simp
  · push Not at hex
    refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) zero_le_one
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hex i]

/-- A nucleus has mass one. -/
lemma singleton_eq_one (h : N ∈ goodSet d) {x : Euc d} (hx : x ∈ nuclei N) : N {x} = 1 := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  obtain ⟨k, hk⟩ := exists_natCast_apply h (measurableSet_singleton x) (R := R)
    (singleton_subset_iff.2 (by simpa using hR))
  have h1 := singleton_le_one_of_mem_goodSet h x
  have hx' : N {x} ≠ 0 := hx
  rw [hk] at h1 hx' ⊢
  have hk1 : k ≤ 1 := by exact_mod_cast h1
  have hk0 : k ≠ 0 := fun e => hx' (by simp [e])
  have : k = 1 := by omega
  simp [this]

/-- A set of positive mass has an atom. -/
lemma exists_atom_of_goodSet (h : N ∈ goodSet d) {T : Set (Euc d)} (hT : MeasurableSet T) (hne : N T ≠ 0) : ∃ x ∈ T, N {x} ≠ 0 := by
  have hunion : T ⊆ ⋃ k : ℕ, T ∩ closedBall 0 (k : ℝ) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨k, hx, by simpa using hk⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N (T ∩ closedBall 0 (k : ℝ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (measure_mono_null hunion (measure_iUnion_null hcon))
  obtain ⟨x, hx, hxN⟩ := exists_atom_of_ne_zero (restrict_isPointMeasure h k) inter_subset_right
    (hT.inter measurableSet_closedBall) hk
  exact ⟨x, hx.1, hxN⟩

/-- The number of atoms strictly closer to `0` than `x`. -/
noncomputable def atomCount (N : Config (Euc d)) (x : Euc d) : ℝ≥0∞ := N (ball 0 ‖x‖)

lemma exists_natCast_atomCount (h : N ∈ goodSet d) (x : Euc d) : ∃ k : ℕ, atomCount N x = (k : ℝ≥0∞) := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  exact exists_natCast_apply h measurableSet_ball (R := R) (ball_subset_closedBall.trans (closedBall_subset_closedBall hR))

lemma atomCount_ne_top (h : N ∈ goodSet d) (x : Euc d) : atomCount N x ≠ ⊤ := by
  obtain ⟨k, hk⟩ := exists_natCast_atomCount h x
  rw [hk]
  exact ENNReal.natCast_ne_top k

/-- The count is strictly increasing in the norm. -/
lemma atomCount_lt (h : N ∈ goodSet d) {x y : Euc d} (hx : x ∈ nuclei N) (hxy : ‖x‖ < ‖y‖) : atomCount N x < atomCount N y := by
  have hsub : ball (0 : Euc d) ‖x‖ ∪ {x} ⊆ ball 0 ‖y‖ := by
    rintro a (ha | rfl)
    · exact ball_subset_ball hxy.le ha
    · simpa using hxy
  have hdisj : Disjoint (ball (0 : Euc d) ‖x‖) {x} := by
    rw [Set.disjoint_singleton_right]
    simp
  have h1 : atomCount N x + 1 ≤ atomCount N y := by
    rw [atomCount, atomCount, ← singleton_eq_one h hx, ← measure_union hdisj (measurableSet_singleton x)]
    exact measure_mono hsub
  exact (ENNReal.lt_add_right (atomCount_ne_top h x) one_ne_zero).trans_le h1

/-- Nuclei are determined by the count. -/
lemma eq_of_atomCount_eq (h : N ∈ goodSet d) {x y : Euc d} (hx : x ∈ nuclei N) (hy : y ∈ nuclei N) (hxy : atomCount N x = atomCount N y) : x = y := by
  refine eq_of_norm_eq_of_mem_goodSet h hx hy ?_
  rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
  · exact absurd hxy (atomCount_lt h hx hlt).ne
  · exact heq
  · exact absurd hxy.symm (atomCount_lt h hy hgt).ne

/-- A nonempty set of nuclei has a point of minimal norm. -/
lemma exists_min_norm (h : N ∈ goodSet d) {T : Set (Euc d)} (hT : T ⊆ nuclei N) (hne : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ‖x‖ ≤ ‖y‖ := by
  obtain ⟨p, hp⟩ := hne
  have hfin : (T ∩ closedBall 0 ‖p‖).Finite := (locFin_of_mem_goodSet h ‖p‖).subset (inter_subset_inter_left _ hT)
  obtain ⟨x, hx, hmin⟩ := hfin.exists_minimalFor (fun q => ‖q‖) _ ⟨p, hp, by simp⟩
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases hyp : ‖y‖ ≤ ‖p‖
  · by_contra hlt
    rw [not_le] at hlt
    exact absurd (hmin ⟨hy, by simpa using hyp⟩ hlt.le) (not_le.2 hlt)
  · have : ‖x‖ ≤ ‖p‖ := by simpa using hx.2
    linarith [not_le.1 hyp]

/-- There are nuclei beyond any radius. -/
lemma exists_nuclei_gt (hd : 1 ≤ d) (h : N ∈ goodSet d) (r : ℝ) : ∃ x ∈ nuclei N, r < ‖x‖ := by
  obtain ⟨u, hu⟩ : ∃ u : Euc d, ‖u‖ = 1 := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hu' : u ∈ closure (denseSphere d) := denseSphere_dense (by simpa using hu)
  obtain ⟨q, hq, -⟩ := Metric.mem_closure_iff.1 hu' 1 one_pos
  obtain ⟨R, hR⟩ := exists_nat_ge r
  obtain ⟨x, -, hxR, hxN⟩ := exists_far_atom h hq 0 R
  exact ⟨x, hxN, hR.trans_lt hxR⟩

/-- **Every count is attained.** -/
theorem exists_atomCount_eq (hd : 1 ≤ d) (h : N ∈ goodSet d) (k : ℕ) : ∃ x ∈ nuclei N, atomCount N x = (k : ℝ≥0∞) := by
  induction k with
  | zero =>
    obtain ⟨p, hp, -⟩ := exists_nuclei_gt hd h 0
    obtain ⟨x, hx, hmin⟩ := exists_min_norm h subset_rfl ⟨p, hp⟩
    refine ⟨x, hx, ?_⟩
    by_contra hne
    have hne' : N (ball 0 ‖x‖) ≠ 0 := by simpa [atomCount] using hne
    obtain ⟨a, ha, haN⟩ := exists_atom_of_goodSet h measurableSet_ball hne'
    have := hmin a haN
    have ha' : ‖a‖ < ‖x‖ := by simpa using ha
    linarith
  | succ k ih =>
    obtain ⟨E, hE, hEk⟩ := ih
    obtain ⟨p, hp, hpn⟩ := exists_nuclei_gt hd h ‖E‖
    obtain ⟨y, hy, hmin⟩ := exists_min_norm (T := {a | a ∈ nuclei N ∧ ‖E‖ < ‖a‖}) h (fun a ha => ha.1) ⟨p, hp, hpn⟩
    refine ⟨y, hy.1, ?_⟩
    -- the ball of radius `‖y‖` is the ball of radius `‖E‖`, the point `E`, and a null set
    set Rest : Set (Euc d) := ball 0 ‖y‖ \ (ball 0 ‖E‖ ∪ {E}) with hRest
    have hRm : MeasurableSet Rest := measurableSet_ball.diff (measurableSet_ball.union (measurableSet_singleton E))
    have hR0 : N Rest = 0 := by
      by_contra hne
      obtain ⟨a, ha, haN⟩ := exists_atom_of_goodSet h hRm hne
      have ha1 : ‖a‖ < ‖y‖ := by simpa using ha.1
      have ha2 : ¬ ‖a‖ < ‖E‖ := fun hlt => ha.2 (Or.inl (by simpa using hlt))
      have ha3 : a ≠ E := fun e => ha.2 (Or.inr e)
      have ha4 : ‖a‖ ≠ ‖E‖ := fun e => ha3 (eq_of_norm_eq_of_mem_goodSet h haN hE e)
      have ha5 : ‖E‖ < ‖a‖ := lt_of_le_of_ne (not_lt.1 ha2) (Ne.symm ha4)
      have := hmin a ⟨haN, ha5⟩
      linarith
    have hsub1 : ball (0 : Euc d) ‖E‖ ∪ {E} ⊆ ball 0 ‖y‖ := by
      rintro a (ha | rfl)
      · exact ball_subset_ball hy.2.le ha
      · simpa using hy.2
    have hdisj : Disjoint (ball (0 : Euc d) ‖E‖) {E} := by
      rw [Set.disjoint_singleton_right]
      simp
    have hsplit : N (ball 0 ‖y‖) = N (ball 0 ‖E‖ ∪ {E}) := by
      rw [← measure_inter_add_sdiff (ball (0 : Euc d) ‖y‖) (measurableSet_ball.union (measurableSet_singleton E)),
        ← hRest, hR0, add_zero, inter_eq_right.2 hsub1]
    rw [atomCount, hsplit, measure_union hdisj (measurableSet_singleton E), singleton_eq_one h hE]
    rw [atomCount] at hEk
    rw [hEk]
    push_cast
    rfl

open Classical in
/-- **The `k`-th nearest nucleus**; junk `0` off `goodSet`. -/
noncomputable def enum (d : ℕ) (k : ℕ) (N : Config (Euc d)) : Euc d :=
  if h : 1 ≤ d ∧ N ∈ goodSet d then (exists_atomCount_eq h.1 h.2 k).choose else 0

lemma enum_spec (hd : 1 ≤ d) (h : N ∈ goodSet d) (k : ℕ) : enum d k N ∈ nuclei N ∧ atomCount N (enum d k N) = (k : ℝ≥0∞) := by
  have hh : 1 ≤ d ∧ N ∈ goodSet d := ⟨hd, h⟩
  simp only [enum, hh, and_self, ↓reduceDIte]
  exact (exists_atomCount_eq hd h k).choose_spec

lemma enum_injective (hd : 1 ≤ d) (h : N ∈ goodSet d) : Function.Injective fun k => enum d k N := by
  intro a b hab
  have h1 := (enum_spec hd h a).2
  have h2 := (enum_spec hd h b).2
  simp only at hab
  rw [hab, h2] at h1
  exact_mod_cast h1.symm

lemma enum_surjective (hd : 1 ≤ d) (h : N ∈ goodSet d) {x : Euc d} (hx : x ∈ nuclei N) : ∃ k, enum d k N = x := by
  obtain ⟨k, hk⟩ := exists_natCast_atomCount h x
  exact ⟨k, eq_of_atomCount_eq h (enum_spec hd h k).1 hx (by rw [(enum_spec hd h k).2, hk])⟩

/-- The equivalence between `ℕ` and the nuclei. -/
noncomputable def enumEquiv (hd : 1 ≤ d) (h : N ∈ goodSet d) : ℕ ≃ nuclei N :=
  Equiv.ofBijective (fun k => ⟨enum d k N, (enum_spec hd h k).1⟩)
    ⟨fun a b hab => enum_injective hd h (Subtype.ext_iff.1 hab), fun x => by
      obtain ⟨k, hk⟩ := enum_surjective hd h x.2
      exact ⟨k, Subtype.ext hk⟩⟩

@[simp] lemma coe_enumEquiv (hd : 1 ≤ d) (h : N ∈ goodSet d) (k : ℕ) : (enumEquiv hd h k : Euc d) = enum d k N := rfl

/-- The joint measurable set `{(N, x) : atomCount (locPart) x = k}`. -/
lemma measurable_atomCount_loc {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M) {X : P → Euc d} (hX : Measurable X) :
    Measurable fun p => locPart (M p) (ball 0 ‖X p‖) := by
  have hA : MeasurableSet {q : P × Euc d | ‖q.2‖ < ‖X q.1‖} :=
    measurableSet_lt (by fun_prop) (hX.comp measurable_fst).norm
  have := measurable_locPart_section hM hA
  convert this using 2 with p
  congr 1
  ext y
  simp

/-- **The `k`-th nearest nucleus is measurable** (T1 Lemma 1.S(a)). -/
theorem measurable_enum (k : ℕ) : Measurable (enum d k) := by
  classical
  by_cases hd : 1 ≤ d
  swap
  · have : enum d k = fun _ => 0 := by
      funext N
      simp [enum, hd]
    rw [this]
    exact measurable_const
  intro B hB
  have hG := measurableSet_goodSet (d := d)
  -- the mass of the atoms with count `k` in `B`
  let T : Set (Config (Euc d) × Euc d) := {q | q.2 ∈ B ∧ locPart q.1 (ball 0 ‖q.2‖) = (k : ℝ≥0∞)}
  have hT : MeasurableSet T := by
    refine (measurable_snd hB).inter (measurableSet_eq_fun ?_ measurable_const)
    exact measurable_atomCount_loc measurable_fst measurable_snd
  have hmass : Measurable fun N : Config (Euc d) => locPart N (Prod.mk N ⁻¹' T) := measurable_locPart_section measurable_id hT
  have hset : enum d k ⁻¹' B = (goodSet d ∩ {N | locPart N (Prod.mk N ⁻¹' T) ≠ 0}) ∪
      {N | N ∉ goodSet d ∧ (0 : Euc d) ∈ B} := by
    ext N
    by_cases hN : N ∈ goodSet d
    · have hlocN : locPart N = N := locPart_of_mem_goodSet hN
      have hsec : Prod.mk N ⁻¹' T = {x | x ∈ B ∧ N (ball 0 ‖x‖) = (k : ℝ≥0∞)} := by
        ext x
        simp [T, hlocN]
      simp only [mem_preimage, mem_union, mem_inter_iff, hN, true_and, mem_ofPred_eq, not_true_eq_false, false_and, or_false]
      rw [hsec, hlocN]
      have hTm : MeasurableSet {x | x ∈ B ∧ N (ball 0 ‖x‖) = (k : ℝ≥0∞)} := by
        rw [← hsec]
        exact measurable_prodMk_left hT
      constructor
      · intro hmem hzero
        have hsp := enum_spec hd hN k
        have hm : enum d k N ∈ {x | x ∈ B ∧ N (ball 0 ‖x‖) = (k : ℝ≥0∞)} := ⟨hmem, hsp.2⟩
        exact hsp.1 (measure_mono_null (singleton_subset_iff.2 hm) hzero)
      · intro hne
        obtain ⟨x, hx, hxN⟩ := exists_atom_of_goodSet hN hTm hne
        have hxe : x = enum d k N := eq_of_atomCount_eq hN hxN (enum_spec hd hN k).1 (by
          rw [(enum_spec hd hN k).2]
          exact hx.2)
        rw [← hxe]
        exact hx.1
    · have : enum d k N = 0 := by simp [enum, hN]
      simp [this, hN]
  rw [hset]
  refine (hG.inter (hmass (measurableSet_singleton 0).compl)).union ?_
  by_cases h0 : (0 : Euc d) ∈ B
  · have : {N : Config (Euc d) | N ∉ goodSet d ∧ (0 : Euc d) ∈ B} = (goodSet d)ᶜ := by
      ext N
      simp [h0]
    rw [this]
    exact hG.compl
  · have : {N : Config (Euc d) | N ∉ goodSet d ∧ (0 : Euc d) ∈ B} = ∅ := by
      ext N
      simp [h0]
    rw [this]
    exact MeasurableSet.empty

end GMCTilings.Voronoi
