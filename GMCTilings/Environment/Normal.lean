import GMCTilings.Environment.KRad

/-!
# Normal forms and local data (T5 Definitions 6.C, 6.M)

* `simPair_simPair`: the composition law (6.A), `S_{z',r'} ∘ S_{z,r} = S_{z + r z', r r'}`, with no exceptional set;
* `nf`: the normal form `n(ω) = S_{0, R_2(0)} ω`, computed on the locally finite parts; `nf_simPair_zero`: `n ∘ S_{0,r} = n` on regular
  environments;
* `loc k`: the local data `𝐋_k(0)`, the normal form restricted to the `k`-th neighbour ball (open for the measure, closed for the
  configuration); `loc_simPair_eq_of_agree`: the local data at `z` only depend on the environment on the closed `k`-th neighbour ball of
  `z` (the locality behind T5 Lemma 6.N(iii)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-! ### The composition law (6.A) -/

lemma simPt_simPt (z z' : Euc d) {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (y : Euc d) :
    simPt z' r' (simPt z r y) = simPt (z + r • z') (r * r') y := by
  have e' : r'⁻¹ * r⁻¹ * r = r'⁻¹ := by field_simp
  simp only [simPt, smul_sub, smul_smul, sub_add_eq_sub_sub, mul_inv_rev, e']

lemma simFactor_mul {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : simFactor d r' * simFactor d r = simFactor d (r * r') := by
  simp only [simFactor]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr'.le _), Real.mul_rpow hr.le hr'.le, mul_comm]

lemma simMeasure_simMeasure (z z' : Euc d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ν : Measure (Euc d)) :
    simMeasure z' r' (simMeasure z r ν) = simMeasure (z + r • z') (r * r') ν := by
  simp only [simMeasure]
  rw [Measure.map_smul _ (measurable_simPt z' r').aemeasurable,
    Measure.map_map (measurable_simPt z' r') (measurable_simPt z r), smul_smul, simFactor_mul hr hr']
  congr 2
  funext y
  exact simPt_simPt z z' hr.ne' hr'.ne' y

lemma map_simPt_map_simPt (z z' : Euc d) {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (N : Config (Euc d)) :
    (N.map (simPt z r)).map (simPt z' r') = N.map (simPt (z + r • z') (r * r')) := by
  rw [Measure.map_map (measurable_simPt z' r') (measurable_simPt z r)]
  congr 1
  funext y
  exact simPt_simPt z z' hr hr' y

lemma simPair_simPair (z z' : Euc d) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (p : EnvPair d) :
    simPair z' r' (simPair z r p) = simPair (z + r • z') (r * r') p := by
  simp only [simPair]
  rw [simMeasure_simMeasure z z' hr hr', map_simPt_map_simPt z z' hr.ne' hr'.ne']

lemma simPt_self (z : Euc d) (r : ℝ) : simPt z r z = 0 := by simp [simPt]

lemma simPt_zero_one (y : Euc d) : simPt 0 1 y = y := by simp [simPt]

/-! ### Regular environments -/

/-- Regular environments: both measures locally finite, the configuration simple with infinitely many points. Invariant under all
similarities; good environments are regular. -/
def RegPair (p : EnvPair d) : Prop :=
  LocFinite p.1 ∧ LocFinite p.2 ∧ (∀ x, p.2 {x} ≤ 1) ∧ p.2 univ = ⊤

lemma RegPair.simPair {p : EnvPair d} (hp : RegPair p) (z : Euc d) {r : ℝ} (hr : 0 < r) : RegPair (simPair z r p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨h1.simMeasure hr, h2.map_simPt hr, fun x => ?_, ?_⟩
  · show p.2.map (simPt z r) {x} ≤ 1
    rw [Measure.map_apply (measurable_simPt z r) (measurableSet_singleton x), preimage_simPt_singleton hr]
    exact h3 _
  · show p.2.map (simPt z r) univ = ⊤
    rw [Measure.map_apply (measurable_simPt z r) MeasurableSet.univ, preimage_univ, h4]

/-! ### The normal form -/

/-- The scale of the normal form, `R_2(0)`. -/
noncomputable def nfScale (p : EnvPair d) : ℝ := (kRadE 2 p.2 0).toReal

/-- **The normal form** `n(ω) = S_{0, R_2(0)} ω`, computed on the locally finite parts. -/
noncomputable def nf (p : EnvPair d) : EnvPair d := simPair 0 (nfScale p) (locPart p.1, locPart p.2)

lemma nfScale_pos {p : EnvPair d} (hp : RegPair p) : 0 < nfScale p :=
  ENNReal.toReal_pos (kRadE_two_pos hp.2.1 hp.2.2.1 0).ne' (kRadE_lt_top hp.2.1 hp.2.2.2 2 0).ne

lemma nf_eq {p : EnvPair d} (hp : RegPair p) : nf p = simPair 0 (nfScale p) p := by
  rw [nf, hp.1.locPart_eq, hp.2.1.locPart_eq]

lemma nfScale_simPair_zero {p : EnvPair d} (hp : RegPair p) {r : ℝ} (hr : 0 < r) :
    nfScale (simPair 0 r p) = nfScale p / r := by
  simp only [nfScale, simPair]
  have h := kRadE_map_simPt hp.2.1 hr (z := 0) 2 0
  rw [simPt_self] at h
  rw [h, ENNReal.toReal_div, ENNReal.toReal_ofReal hr.le]

/-- **`n ∘ S_{0,r} = n`** on regular environments. -/
lemma nf_simPair_zero {p : EnvPair d} (hp : RegPair p) {r : ℝ} (hr : 0 < r) : nf (simPair 0 r p) = nf p := by
  have hp' := hp.simPair 0 hr
  rw [nf_eq hp', nf_eq hp, nfScale_simPair_zero hp hr, simPair_simPair 0 0 hr (div_pos (nfScale_pos hp) hr)]
  rw [smul_zero, add_zero, mul_div_cancel₀ _ hr.ne']

/-! ### The local data -/

/-- The radius `R̄_k` of the local data, in normalized coordinates. -/
noncomputable def locRad (k : ℕ) (p : EnvPair d) : ℝ≥0∞ := kRadE k (nf p).2 0

/-- **The local data** `𝐋_k(0)` (T5 Definition 6.M): the normal form restricted to the `k`-th neighbour ball, open for the measure and
closed for the configuration. -/
noncomputable def loc (k : ℕ) (p : EnvPair d) : EnvPair d :=
  ((nf p).1.restrict (eball 0 (locRad k p)), (nf p).2.restrict (closedEBall 0 (locRad k p)))

lemma loc_simPair_zero {p : EnvPair d} (hp : RegPair p) {r : ℝ} (hr : 0 < r) (k : ℕ) : loc k (simPair 0 r p) = loc k p := by
  simp only [loc, locRad, nf_simPair_zero hp hr]

/-! ### Measurability -/

lemma measurable_lintegral_locPart {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F)
    {g : Y × Euc d → ℝ≥0∞} (hg : Measurable g) : Measurable fun y => ∫⁻ x, g (y, x) ∂(locPart (F y)) := by
  have := Measurable.lintegral_kernel_prod_right' (κ := locKernelOf hF) hg
  simpa only [locKernelOf_apply] using this

lemma measurable_simFactor : Measurable (simFactor d) :=
  ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)

lemma measurable_nfScale : Measurable (nfScale (d := d)) := by
  have h2 : Measurable fun p : EnvPair d => kRadE 2 p.2 0 := measurable_kRadE_comp measurable_snd measurable_const 2
  exact Measurable.comp (g := ENNReal.toReal) (f := fun p : EnvPair d => kRadE 2 p.2 0) ENNReal.measurable_toReal h2

lemma simMeasure_apply (z : Euc d) (r : ℝ) (μ : Measure (Euc d)) {A : Set (Euc d)} (hA : MeasurableSet A) :
    simMeasure z r μ A = simFactor d r * ∫⁻ x, A.indicator 1 (simPt z r x) ∂μ := by
  rw [simMeasure, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_simPt z r) hA,
    ← lintegral_indicator_one ((measurable_simPt z r) hA)]
  rfl

lemma measurable_simPt_uncurry : Measurable fun q : (Euc d × ℝ) × Euc d => simPt q.1.1 q.1.2 q.2 := by
  unfold simPt
  exact ((measurable_snd.comp measurable_fst).inv).smul (measurable_snd.sub (measurable_fst.comp measurable_fst))

/-- Measurability of `y ↦ S_{z(y), r(y)} (locPart (F y))`, restricted to a measurable family of sets. -/
lemma measurable_simMeasure_locPart_apply {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F)
    {Z : Y → Euc d} (hZ : Measurable Z) {R : Y → ℝ} (hR : Measurable R) {S : Set (Y × Euc d)} (hS : MeasurableSet S) :
    Measurable fun y => simMeasure (Z y) (R y) (locPart (F y)) (Prod.mk y ⁻¹' S) := by
  have hT : Measurable fun q : Y × Euc d => simPt (Z q.1) (R q.1) q.2 :=
    measurable_simPt_uncurry.comp (((hZ.comp measurable_fst).prodMk (hR.comp measurable_fst)).prodMk measurable_snd)
  have e : ∀ y, simMeasure (Z y) (R y) (locPart (F y)) (Prod.mk y ⁻¹' S) =
      simFactor d (R y) * ∫⁻ x, S.indicator 1 (y, simPt (Z y) (R y) x) ∂(locPart (F y)) := by
    intro y
    rw [simMeasure_apply _ _ _ (measurable_prodMk_left hS)]
    rfl
  simp_rw [e]
  refine (measurable_simFactor.comp hR).mul (measurable_lintegral_locPart hF
    (g := fun q : Y × Euc d => S.indicator 1 (q.1, simPt (Z q.1) (R q.1) q.2)) ?_)
  exact (measurable_one.indicator hS).comp (measurable_fst.prodMk hT)

lemma measurable_map_simPt_locPart_apply {Y : Type*} [MeasurableSpace Y] {F : Y → Config (Euc d)} (hF : Measurable F)
    {Z : Y → Euc d} (hZ : Measurable Z) {R : Y → ℝ} (hR : Measurable R) {S : Set (Y × Euc d)} (hS : MeasurableSet S) :
    Measurable fun y => (locPart (F y)).map (simPt (Z y) (R y)) (Prod.mk y ⁻¹' S) := by
  have hT : Measurable fun q : Y × Euc d => simPt (Z q.1) (R q.1) q.2 :=
    measurable_simPt_uncurry.comp (((hZ.comp measurable_fst).prodMk (hR.comp measurable_fst)).prodMk measurable_snd)
  have e : ∀ y, (locPart (F y)).map (simPt (Z y) (R y)) (Prod.mk y ⁻¹' S) =
      ∫⁻ x, S.indicator 1 (y, simPt (Z y) (R y) x) ∂(locPart (F y)) := by
    intro y
    rw [Measure.map_apply (measurable_simPt _ _) (measurable_prodMk_left hS),
      ← lintegral_indicator_one ((measurable_simPt _ _) (measurable_prodMk_left hS))]
    rfl
  simp_rw [e]
  exact measurable_lintegral_locPart hF (g := fun q : Y × Euc d => S.indicator 1 (q.1, simPt (Z q.1) (R q.1) q.2))
    ((measurable_one.indicator hS).comp (measurable_fst.prodMk hT))

lemma measurable_nf_fst_apply {Y : Type*} [MeasurableSpace Y] {P : Y → EnvPair d} (hP : Measurable P)
    {S : Set (Y × Euc d)} (hS : MeasurableSet S) : Measurable fun y => (nf (P y)).1 (Prod.mk y ⁻¹' S) :=
  measurable_simMeasure_locPart_apply (hF := measurable_fst.comp hP) measurable_const (measurable_nfScale.comp hP) hS

lemma measurable_nf_snd_apply {Y : Type*} [MeasurableSpace Y] {P : Y → EnvPair d} (hP : Measurable P)
    {S : Set (Y × Euc d)} (hS : MeasurableSet S) : Measurable fun y => (nf (P y)).2 (Prod.mk y ⁻¹' S) :=
  measurable_map_simPt_locPart_apply (hF := measurable_snd.comp hP) measurable_const (measurable_nfScale.comp hP) hS

lemma measurable_nf : Measurable (nf (d := d)) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := measurable_nf_fst_apply (d := d) measurable_id (S := univ ×ˢ A) (MeasurableSet.univ.prod hA)
    have e : ∀ y : EnvPair d, Prod.mk y ⁻¹' (univ ×ˢ A) = A := fun y => by ext x; simp
    simp only [e, id] at h
    exact h
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := measurable_nf_snd_apply (d := d) measurable_id (S := univ ×ˢ A) (MeasurableSet.univ.prod hA)
    have e : ∀ y : EnvPair d, Prod.mk y ⁻¹' (univ ×ˢ A) = A := fun y => by ext x; simp
    simp only [e, id] at h
    exact h

lemma measurable_locRad (k : ℕ) : Measurable (locRad (d := d) k) :=
  measurable_kRadE_comp (measurable_snd.comp measurable_nf) measurable_const k

lemma measurable_loc (k : ℕ) : Measurable (loc (d := d) k) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {q : EnvPair d × Euc d | q.2 ∈ A ∧ edist q.2 0 < locRad k q.1} :=
      (measurable_snd hA).inter (measurableSet_lt (measurable_snd.edist measurable_const)
        ((measurable_locRad k).comp measurable_fst))
    have h := measurable_nf_fst_apply (d := d) measurable_id hS
    have e : (fun p : EnvPair d => (loc k p).1 A) =
        fun y => (nf (id y)).1 (Prod.mk y ⁻¹' {q : EnvPair d × Euc d | q.2 ∈ A ∧ edist q.2 0 < locRad k q.1}) := by
      funext p
      simp only [loc, Measure.restrict_apply hA, id]
      rfl
    exact e ▸ h
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {q : EnvPair d × Euc d | q.2 ∈ A ∧ edist q.2 0 ≤ locRad k q.1} :=
      (measurable_snd hA).inter (measurableSet_le (measurable_snd.edist measurable_const)
        ((measurable_locRad k).comp measurable_fst))
    have h := measurable_nf_snd_apply (d := d) measurable_id hS
    have e : (fun p : EnvPair d => (loc k p).2 A) =
        fun y => (nf (id y)).2 (Prod.mk y ⁻¹' {q : EnvPair d × Euc d | q.2 ∈ A ∧ edist q.2 0 ≤ locRad k q.1}) := by
      funext p
      simp only [loc, Measure.restrict_apply hA, id]
      rfl
    exact e ▸ h

/-! ### Locality of the local data -/

lemma ENNReal_div_lt_div_iff {a b c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) : a / c < b / c ↔ a < b := by
  constructor
  · intro h
    by_contra hba
    exact absurd h (not_lt.2 (ENNReal.div_le_div_right (not_lt.1 hba) c))
  · exact ENNReal.div_lt_div_right h0 ht

lemma ENNReal_div_le_div_iff {a b c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) : a / c ≤ b / c ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, ENNReal_div_lt_div_iff h0 ht]

lemma measurableSet_closedEBall' {z : Euc d} {ρ : ℝ≥0∞} : MeasurableSet (closedEBall z ρ) :=
  Metric.isClosed_closedEBall.measurableSet

lemma restrict_simMeasure (z : Euc d) (r : ℝ) (μ : Measure (Euc d)) {S : Set (Euc d)} (hS : MeasurableSet S) :
    (simMeasure z r μ).restrict S = simMeasure z r (μ.restrict (simPt z r ⁻¹' S)) := by
  simp only [simMeasure]
  rw [Measure.restrict_smul, Measure.restrict_map (measurable_simPt z r) hS]

lemma edist_simPt_zero {z : Euc d} {r : ℝ} (hr : 0 < r) (x : Euc d) :
    edist (simPt z r x) 0 = edist x z / ENNReal.ofReal r := by
  rw [edist_zero_right, edist_eq_enorm_sub, simPt, enorm_smul, div_eq_mul_inv, mul_comm,
    ← ENNReal.ofReal_inv_of_pos hr, Real.enorm_eq_ofReal (inv_nonneg.2 hr.le)]

lemma preimage_simPt_eball {z : Euc d} {r : ℝ} (hr : 0 < r) (ρ : ℝ≥0∞) :
    simPt z r ⁻¹' eball 0 (ρ / ENNReal.ofReal r) = eball z ρ := by
  ext x
  have h0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  simp only [mem_preimage, mem_eball, edist_simPt_zero hr]
  exact ENNReal_div_lt_div_iff h0 ENNReal.ofReal_ne_top

lemma preimage_simPt_closedEBall {z : Euc d} {r : ℝ} (hr : 0 < r) (ρ : ℝ≥0∞) :
    simPt z r ⁻¹' closedEBall 0 (ρ / ENNReal.ofReal r) = closedEBall z ρ := by
  ext x
  have h0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  simp only [mem_preimage, mem_closedEBall, edist_simPt_zero hr]
  exact ENNReal_div_le_div_iff h0 ENNReal.ofReal_ne_top

lemma eball_subset_ball_of_le {z : Euc d} {ρ : ℝ≥0∞} {r : ℝ} (h : ρ ≤ ENNReal.ofReal r) : eball z ρ ⊆ ball z r :=
  fun x hx => by
    rw [mem_eball] at hx
    exact mem_ball.2 (edist_lt_ofReal.1 (lt_of_lt_of_le hx h))

lemma closedEBall_subset_closedBall_of_le {z : Euc d} {ρ : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (h : ρ ≤ ENNReal.ofReal r) :
    closedEBall z ρ ⊆ closedBall z r :=
  fun x hx => by
    rw [mem_closedEBall] at hx
    exact mem_closedBall.2 ((edist_le_ofReal hr).1 (hx.trans h))

/-- The data at `z` of a regular environment, after the translation `θ_z`. -/
lemma nfScale_simPair_one {p : EnvPair d} (hp : RegPair p) (z : Euc d) :
    nfScale (simPair z 1 p) = (kRadE 2 p.2 z).toReal := by
  have h := kRadE_map_simPt hp.2.1 one_pos (z := z) 2 z
  rw [simPt_self, ENNReal.ofReal_one, div_one] at h
  show (kRadE 2 (p.2.map (simPt z 1)) 0).toReal = _
  rw [h]

lemma nf_simPair_one {p : EnvPair d} (hp : RegPair p) (z : Euc d) :
    nf (simPair z 1 p) = simPair z (kRadE 2 p.2 z).toReal p := by
  have hq := hp.simPair z one_pos
  rw [nf_eq hq, simPair_simPair z 0 one_pos (nfScale_pos hq), smul_zero, add_zero, one_mul,
    nfScale_simPair_one hp z]

lemma locRad_simPair_one {p : EnvPair d} (hp : RegPair p) (z : Euc d) (k : ℕ) :
    locRad k (simPair z 1 p) = kRadE k p.2 z / ENNReal.ofReal (kRadE 2 p.2 z).toReal := by
  have hs : 0 < (kRadE 2 p.2 z).toReal :=
    ENNReal.toReal_pos (kRadE_two_pos hp.2.1 hp.2.2.1 z).ne' (kRadE_lt_top hp.2.1 hp.2.2.2 2 z).ne
  rw [locRad, nf_simPair_one hp z]
  simp only [simPair]
  have h := kRadE_map_simPt hp.2.1 hs (z := z) k z
  rw [simPt_self] at h
  exact h

/-- **Locality** (T5 Lemma 6.N(iii)): the local data `𝐋_j(z)`, `j ≤ k`, only depend on the environment on the `k`-th neighbour ball of
`z` (open for the measure, closed for the configuration). -/
lemma loc_simPair_eq_of_agree {p p' : EnvPair d} (hp : RegPair p) (hp' : RegPair p') {k : ℕ} (hk : 2 ≤ k) (z : Euc d)
    (h1 : p.1.restrict (ball z (kRadE k p.2 z).toReal) = p'.1.restrict (ball z (kRadE k p.2 z).toReal))
    (h2 : p.2.restrict (closedBall z (kRadE k p.2 z).toReal) = p'.2.restrict (closedBall z (kRadE k p.2 z).toReal))
    {j : ℕ} (hj : j ≤ k) : loc j (simPair z 1 p) = loc j (simPair z 1 p') := by
  set r := (kRadE k p.2 z).toReal with hr
  have hktop : kRadE k p.2 z ≠ ⊤ := (kRadE_lt_top hp.2.1 hp.2.2.2 k z).ne
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hkr : kRadE k p.2 z ≤ ENNReal.ofReal r := by rw [hr, ENNReal.ofReal_toReal hktop]
  have hagree : ∀ s, s ≤ r → p.2 (closedBall z s) = p'.2 (closedBall z s) := by
    intro s hs
    have hsub : closedBall z s ⊆ closedBall z r := closedBall_subset_closedBall hs
    rw [← Measure.restrict_eq_self _ hsub, h2, Measure.restrict_eq_self _ hsub]
  have hcongr : ∀ i, i ≤ k → kRadE i p'.2 z = kRadE i p.2 z := fun i hi =>
    kRadE_congr hp.2.1 hp'.2.1 hr0 ((kRadE_mono hi _ _).trans hkr) hagree
  have h2' := hcongr 2 hk
  have hj' := hcongr j hj
  have hs : 0 < (kRadE 2 p.2 z).toReal :=
    ENNReal.toReal_pos (kRadE_two_pos hp.2.1 hp.2.2.1 z).ne' (kRadE_lt_top hp.2.1 hp.2.2.2 2 z).ne
  have hjr : kRadE j p.2 z ≤ ENNReal.ofReal r := (kRadE_mono hj _ _).trans hkr
  simp only [loc]
  rw [locRad_simPair_one hp z j, locRad_simPair_one hp' z j, nf_simPair_one hp z, nf_simPair_one hp' z, h2', hj']
  simp only [simPair]
  congr 1
  · rw [restrict_simMeasure _ _ _ measurableSet_eball, restrict_simMeasure _ _ _ measurableSet_eball,
      preimage_simPt_eball hs]
    congr 1
    rw [← Measure.restrict_restrict_of_subset (eball_subset_ball_of_le hjr), h1,
      Measure.restrict_restrict_of_subset (eball_subset_ball_of_le hjr)]
  · rw [Measure.restrict_map (measurable_simPt _ _) measurableSet_closedEBall',
      Measure.restrict_map (measurable_simPt _ _) measurableSet_closedEBall', preimage_simPt_closedEBall hs]
    congr 1
    rw [← Measure.restrict_restrict_of_subset (closedEBall_subset_closedBall_of_le hr0 hjr), h2,
      Measure.restrict_restrict_of_subset (closedEBall_subset_closedBall_of_le hr0 hjr)]

end GMCTilings.Environment
