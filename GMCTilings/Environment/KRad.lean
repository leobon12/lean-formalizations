import GMCTilings.Environment.Decoration

/-!
# The `k`-th neighbour radius (T5 Definition 6.C, 6.M)

`kRadE k N z ∈ [0, ∞]` is the distance from `z` to its `k`-th nearest point of `N`, counted with multiplicity: the infimum of the rational
`q ≥ 0` with `N(B̄(z, q)) ≥ k`. It is computed on `locPart N`, so it is jointly measurable in `(N, z)` for every configuration, and it is
the true radius for locally finite `N`.

* `kRadE_le_iff`: for locally finite `N` and `r ≥ 0`, `kRadE k N z ≤ r ↔ N(B̄(z, r)) ≥ k`;
* monotone in `k`, `1`-Lipschitz in `z`, positive at `k = 2` for simple `N`, finite when `N` has infinitely many points, and tending to
  `∞` with `k` for locally finite `N`;
* `measurable_withDensity_map`: parametrized images of an s-finite kernel are measurable, the tool for all measure-valued maps below.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

/-! ### Parametrized images of an s-finite kernel -/

lemma measurable_withDensity_map {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    (κ : Kernel Y X) [IsSFiniteKernel κ] {g : Y × X → ℝ≥0∞} (hg : Measurable g) {T : Y × X → Z} (hT : Measurable T) :
    Measurable fun y => ((κ y).withDensity fun x => g (y, x)).map fun x => T (y, x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : ∀ y, (((κ y).withDensity fun x => g (y, x)).map fun x => T (y, x)) A =
      ∫⁻ x, A.indicator 1 (T (y, x)) * g (y, x) ∂(κ y) := by
    intro y
    have hTy : Measurable fun x => T (y, x) := hT.comp measurable_prodMk_left
    rw [Measure.map_apply hTy hA, withDensity_apply _ (hTy hA), ← lintegral_indicator (hTy hA)]
    refine lintegral_congr fun x => ?_
    by_cases hx : T (y, x) ∈ A <;> simp [Set.indicator, hx]
  simp_rw [e]
  exact Measurable.lintegral_kernel_prod_right' (((measurable_one.indicator hA).comp hT).mul hg)

variable {d : ℕ}

/-- `locPart` of a measurable family of configurations, as an s-finite kernel. -/
noncomputable def locKernelOf {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F) :
    Kernel Y (Euc d) :=
  locKernel.comap F hF

instance {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F) :
    IsSFiniteKernel (locKernelOf hF) := by
  unfold locKernelOf; infer_instance

lemma locKernelOf_apply {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F) (y : Y) :
    locKernelOf hF y = locPart (F y) := by
  rw [locKernelOf, Kernel.comap_apply, locKernel_apply]

/-- `locPart` is measurable. -/
lemma measurable_locPart : Measurable (locPart : Config (Euc d) → Config (Euc d)) := by
  have := (locKernel (d := d)).measurable
  simpa only [funext locKernel_apply] using this

/-! ### The radius -/

/-- The distance from `z` to its `k`-th nearest point of `N`, with multiplicity, in `[0, ∞]`. -/
noncomputable def kRadE (k : ℕ) (N : Config (Euc d)) (z : Euc d) : ℝ≥0∞ :=
  ⨅ (q : ℚ) (_ : 0 ≤ q ∧ (k : ℝ≥0∞) ≤ locPart N (closedBall z q)), ENNReal.ofReal q

lemma measurable_locPart_closedBall {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F)
    {Z : Y → Euc d} (hZ : Measurable Z) {r : Y → ℝ} (hr : Measurable r) :
    Measurable fun y => locPart (F y) (closedBall (Z y) (r y)) := by
  have hA : MeasurableSet {p : Y × Euc d | dist p.2 (Z p.1) ≤ r p.1} :=
    measurableSet_le (measurable_snd.dist (hZ.comp measurable_fst)) (hr.comp measurable_fst)
  have e : ∀ y, Prod.mk y ⁻¹' {p : Y × Euc d | dist p.2 (Z p.1) ≤ r p.1} = closedBall (Z y) (r y) := fun y => by
    ext x; simp only [mem_preimage, mem_ofPred_eq, mem_closedBall]
  have h := measurable_locPart_section hF hA
  simp only [e] at h
  exact h

lemma measurable_kRadE (k : ℕ) : Measurable fun p : Config (Euc d) × Euc d => kRadE k p.1 p.2 := by
  refine Measurable.iInf fun q => ?_
  have hset : MeasurableSet {p : Config (Euc d) × Euc d | 0 ≤ q ∧ (k : ℝ≥0∞) ≤ locPart p.1 (closedBall p.2 q)} :=
    (MeasurableSet.const _).inter (measurableSet_le measurable_const
      (measurable_locPart_closedBall measurable_fst measurable_snd measurable_const))
  have e : (fun p : Config (Euc d) × Euc d => ⨅ (_ : 0 ≤ q ∧ (k : ℝ≥0∞) ≤ locPart p.1 (closedBall p.2 q)),
      ENNReal.ofReal q) = fun p => if 0 ≤ q ∧ (k : ℝ≥0∞) ≤ locPart p.1 (closedBall p.2 q) then ENNReal.ofReal q else ⊤ := by
    funext p
    split_ifs with h
    · exact iInf_pos h
    · exact iInf_neg h
  rw [e]
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_kRadE_comp {Y : Type*} [MeasurableSpace Y] {N : Y → Config (Euc d)} (hN : Measurable N) {Z : Y → Euc d}
    (hZ : Measurable Z) (k : ℕ) : Measurable fun y => kRadE k (N y) (Z y) := by
  have h2 : Measurable fun y => (N y, Z y) := hN.prodMk hZ
  exact Measurable.comp (g := fun p : Config (Euc d) × Euc d => kRadE k p.1 p.2) (f := fun y => (N y, Z y))
    (measurable_kRadE k) h2

/-! ### Characterization for locally finite configurations -/

/-- Locally finite: finite on the closed balls of integer radius about `0`. -/
def LocFinite (N : Config (Euc d)) : Prop := ∀ R : ℕ, N (closedBall 0 (R : ℝ)) ≠ ⊤

lemma LocFinite.closedBall_ne_top {N : Config (Euc d)} (hN : LocFinite N) (z : Euc d) (s : ℝ) :
    N (closedBall z s) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := exists_nat_ge (s + dist z 0)
  exact ne_top_of_le_ne_top (hN R) (measure_mono (closedBall_subset_closedBall' hR))

lemma LocFinite.locPart_eq {N : Config (Euc d)} (hN : LocFinite N) : locPart N = N := Voronoi.locPart_eq hN

lemma ENNReal_eq_of_forall_le_ofReal_iff {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → (a ≤ ENNReal.ofReal s ↔ b ≤ ENNReal.ofReal s)) : a = b := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne b ⊤ with hb | hb
    · rw [hb]; exact le_top
    · have := (h b.toReal ENNReal.toReal_nonneg).2 (by rw [ENNReal.ofReal_toReal hb])
      rwa [ENNReal.ofReal_toReal hb] at this
  · rcases eq_or_ne a ⊤ with ha | ha
    · rw [ha]; exact le_top
    · have := (h a.toReal ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal ha])
      rwa [ENNReal.ofReal_toReal ha] at this

section Char

variable {k : ℕ} {N : Config (Euc d)} {z : Euc d}

/-- An upper bound for the radius from a count. -/
lemma kRadE_le_of_le_locPart {r : ℝ} (hr : 0 ≤ r) (h : (k : ℝ≥0∞) ≤ locPart N (closedBall z r)) :
    kRadE k N z ≤ ENNReal.ofReal r := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have hq0 : (0 : ℝ) ≤ q := hr.trans hq1.le
  calc kRadE k N z ≤ ENNReal.ofReal q :=
        iInf₂_le q ⟨by exact_mod_cast hq0, h.trans (measure_mono (closedBall_subset_closedBall hq1.le))⟩
    _ ≤ ENNReal.ofReal (r + ε) := ENNReal.ofReal_le_ofReal hq2.le
    _ = ENNReal.ofReal r + ε := by rw [ENNReal.ofReal_add hr ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A count from an upper bound for the radius, for locally finite `N`. -/
lemma le_measure_of_kRadE_le (hN : LocFinite N) {r : ℝ} (hr : 0 ≤ r) (h : kRadE k N z ≤ ENNReal.ofReal r) :
    (k : ℝ≥0∞) ≤ N (closedBall z r) := by
  have hloc := hN.locPart_eq
  have hδ : ∀ n : ℕ, (k : ℝ≥0∞) ≤ N (closedBall z (r + 1 / ((n : ℝ) + 1))) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : kRadE k N z < ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨q, hq⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hcond, hq'⟩ := iInf_lt_iff.1 hq
    rw [hloc] at hcond
    have hq'' : (q : ℝ) < r + 1 / ((n : ℝ) + 1) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hq'
    exact hcond.2.trans (measure_mono (closedBall_subset_closedBall hq''.le))
  have hanti : Antitone fun n : ℕ => closedBall z (r + 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine closedBall_subset_closedBall ?_
    have : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hInter : ⋂ n : ℕ, closedBall z (r + 1 / ((n : ℝ) + 1)) = closedBall z r := by
    ext x
    simp only [mem_iInter, mem_closedBall]
    constructor
    · intro hx
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact lt_of_le_of_lt (hx n) (by linarith)
    · intro hx n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (fun n => measurableSet_closedBall.nullMeasurableSet) hanti
    ⟨0, hN.closedBall_ne_top z _⟩
  rw [hInter] at ht
  exact ge_of_tendsto' ht hδ

lemma kRadE_le_iff (hN : LocFinite N) {r : ℝ} (hr : 0 ≤ r) :
    kRadE k N z ≤ ENNReal.ofReal r ↔ (k : ℝ≥0∞) ≤ N (closedBall z r) :=
  ⟨le_measure_of_kRadE_le hN hr, fun h => kRadE_le_of_le_locPart hr (by rwa [hN.locPart_eq])⟩

end Char

lemma kRadE_mono {j k : ℕ} (hjk : j ≤ k) (N : Config (Euc d)) (z : Euc d) : kRadE j N z ≤ kRadE k N z :=
  le_iInf₂ fun q hq => iInf₂_le q ⟨hq.1, le_trans (by exact_mod_cast hjk) hq.2⟩

lemma kRadE_le_add (k : ℕ) (N : Config (Euc d)) (z z' : Euc d) :
    kRadE k N z' ≤ kRadE k N z + ENNReal.ofReal (dist z z') := by
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun q hq => ?_
  rw [tsub_le_iff_right]
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.1
  calc kRadE k N z' ≤ ENNReal.ofReal (q + dist z z') :=
        kRadE_le_of_le_locPart (by positivity)
          (hq.2.trans (measure_mono (closedBall_subset_closedBall' (by rw [dist_comm]))))
    _ = ENNReal.ofReal q + ENNReal.ofReal (dist z z') := ENNReal.ofReal_add hq0 dist_nonneg

lemma iSup_kRadE {N : Config (Euc d)} (hN : LocFinite N) (z : Euc d) : ⨆ k, kRadE k N z = ⊤ := by
  by_contra hne
  have hk : ∀ k : ℕ, (k : ℝ≥0∞) ≤ N (closedBall z (⨆ k, kRadE k N z).toReal) := fun k =>
    le_measure_of_kRadE_le hN ENNReal.toReal_nonneg
      (by rw [ENNReal.ofReal_toReal hne]; exact le_iSup (fun j => kRadE j N z) k)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hN.closedBall_ne_top z (⨆ k, kRadE k N z).toReal)
  exact absurd (hk n) (not_le.2 hn)

lemma tendsto_kRadE {N : Config (Euc d)} (hN : LocFinite N) (z : Euc d) :
    Tendsto (fun k => kRadE k N z) atTop (𝓝 ⊤) := by
  have := tendsto_atTop_iSup (f := fun k => kRadE k N z) (fun j k (hjk : j ≤ k) => kRadE_mono hjk N z)
  rwa [iSup_kRadE hN z] at this

lemma kRadE_two_pos {N : Config (Euc d)} (hN : LocFinite N) (hs : ∀ x, N {x} ≤ 1) (z : Euc d) : 0 < kRadE 2 N z := by
  rw [pos_iff_ne_zero]
  intro h0
  have h : ∀ n : ℕ, ((2 : ℕ) : ℝ≥0∞) ≤ N (closedBall z (1 / ((n : ℝ) + 1))) := fun n =>
    le_measure_of_kRadE_le hN (by positivity) (by rw [h0]; exact bot_le)
  have hanti : Antitone fun n : ℕ => closedBall z (1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine closedBall_subset_closedBall ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hInter : ⋂ n : ℕ, closedBall z (1 / ((n : ℝ) + 1)) = {z} := by
    ext x
    simp only [mem_iInter, mem_closedBall, mem_singleton_iff]
    constructor
    · intro hx
      refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact lt_of_le_of_lt (hx n) (by linarith)
    · intro hx n
      rw [hx, dist_self]
      positivity
  have ht := tendsto_measure_iInter_atTop (fun n => measurableSet_closedBall.nullMeasurableSet) hanti
    ⟨0, hN.closedBall_ne_top z _⟩
  rw [hInter] at ht
  have h2 := ge_of_tendsto' ht h
  have h1 := hs z
  have : ((2 : ℕ) : ℝ≥0∞) ≤ 1 := h2.trans h1
  norm_num at this

lemma kRadE_lt_top {N : Config (Euc d)} (hN : LocFinite N) (htop : N univ = ⊤) (k : ℕ) (z : Euc d) :
    kRadE k N z < ⊤ := by
  have ht : Tendsto (fun n : ℕ => N (closedBall z n)) atTop (𝓝 (N univ)) := by
    rw [← iUnion_closedBall_nat z]
    exact tendsto_measure_iUnion_atTop fun m n hmn => closedBall_subset_closedBall (by exact_mod_cast hmn)
  rw [htop] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (ENNReal.natCast_lt_top k))).exists
  exact lt_of_le_of_lt (kRadE_le_of_le_locPart (Nat.cast_nonneg n) (by rw [hN.locPart_eq]; exact hn.le))
    ENNReal.ofReal_lt_top

/-! ### Similarities and locality -/

lemma LocFinite.map_simPt {N : Config (Euc d)} (hN : LocFinite N) {z : Euc d} {r : ℝ} (hr : 0 < r) :
    LocFinite (N.map (simPt z r)) := fun R => by
  rw [Measure.map_apply (measurable_simPt z r) measurableSet_closedBall, preimage_simPt_closedBall hr]
  exact hN.closedBall_ne_top _ _

lemma LocFinite.smul {N : Config (Euc d)} (hN : LocFinite N) {c : ℝ≥0∞} (hc : c ≠ ⊤) : LocFinite (c • N) := fun R => by
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top hc (hN R)

lemma LocFinite.simMeasure {N : Config (Euc d)} (hN : LocFinite N) {z : Euc d} {r : ℝ} (hr : 0 < r) :
    LocFinite (simMeasure z r N) :=
  (hN.map_simPt hr).smul (simFactor_ne_top r)

lemma LocFinite.restrict {N : Config (Euc d)} (hN : LocFinite N) (S : Set (Euc d)) : LocFinite (N.restrict S) := fun R =>
  ne_top_of_le_ne_top (hN R) (Measure.restrict_apply_le _ _)

/-- **Scaling of the radius.** -/
lemma kRadE_map_simPt {N : Config (Euc d)} (hN : LocFinite N) {z : Euc d} {r : ℝ} (hr : 0 < r) (k : ℕ) (w : Euc d) :
    kRadE k (N.map (simPt z r)) (simPt z r w) = kRadE k N w / ENNReal.ofReal r := by
  have hN' := hN.map_simPt hr (z := z)
  have hr' : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hw : z + r • simPt z r w = w := by
    simp only [simPt, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  refine ENNReal_eq_of_forall_le_ofReal_iff fun s hs => ?_
  rw [kRadE_le_iff hN' hs, Measure.map_apply (measurable_simPt z r) measurableSet_closedBall,
    preimage_simPt_closedBall hr, hw, ENNReal.div_le_iff hr' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hs,
    kRadE_le_iff hN (mul_nonneg hs hr.le), mul_comm]

/-- **Locality of the radius**: it only depends on `N` on the closed balls inside a ball containing the `k`-th neighbour. -/
lemma kRadE_congr {N N' : Config (Euc d)} (hN : LocFinite N) (hN' : LocFinite N') {k : ℕ} {z : Euc d} {r : ℝ}
    (hr : 0 ≤ r) (hk : kRadE k N z ≤ ENNReal.ofReal r)
    (hagree : ∀ s, s ≤ r → N (closedBall z s) = N' (closedBall z s)) : kRadE k N' z = kRadE k N z := by
  refine ENNReal_eq_of_forall_le_ofReal_iff fun s hs => ?_
  rcases le_or_gt s r with hsr | hsr
  · rw [kRadE_le_iff hN' hs, kRadE_le_iff hN hs, hagree s hsr]
  · have h1 : kRadE k N z ≤ ENNReal.ofReal s := hk.trans (ENNReal.ofReal_le_ofReal hsr.le)
    have h2 : kRadE k N' z ≤ ENNReal.ofReal s := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsr.le)
      rw [kRadE_le_iff hN' hr, ← hagree r le_rfl]
      exact (kRadE_le_iff hN hr).1 hk
    exact ⟨fun _ => h1, fun _ => h2⟩

end GMCTilings.Environment
