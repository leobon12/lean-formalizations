import StrongConfluence.RecZeroOne

/-!
# The recurrence at large scales, part 2: events of the field

`recurrence`: let `p` be a property of the field pinned by `ρ₀` with positive probability, which does not change under shifts supported in one fixed cube around `0`. For scales `r_n → ∞`, almost surely `p(k_{0,r_n})` holds for infinitely many `n`.

Proof: all the events have the same probability `δ > 0`, so the limsup event has probability at least `δ`. A fixed `f ∈ C_c^∞` becomes, in the coordinates `r_n·`, a function supported in a small cube. For large `n` it changes neither `h_{r_n}(0)` nor the event. So the limsup event is invariant, and `zero_one` applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric hiding Test
open AllChargeCovariance NonposCharge.Proofs
open StrongConfluence.Nrm StrongConfluence.Lfp
open HigherDimLQGMetric (affineComp)
open scoped ENNReal Distributions

namespace StrongConfluence.Rec

variable {d : ℕ} {ρ : PinDensity (Space d)}

/-! ### Infinitely often -/

theorem setOf_frequently {α : Type*} (p : ℕ → α → Prop) : {g | ∃ᶠ n in atTop, p n g} = ⋂ n, ⋃ m, ⋃ (_ : n ≤ m), {g | p m g} := by
  ext g
  simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, frequently_atTop, exists_prop]

theorem nullMeasurableSet_frequently {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℕ → α → Prop} (h : ∀ n, NullMeasurableSet {g | p n g} μ) : NullMeasurableSet {g | ∃ᶠ n in atTop, p n g} μ := by
  rw [setOf_frequently]
  exact .iInter fun n => .iUnion fun m => .iUnion fun _ => h m

/-- `P(limsup A_n) ≥ δ` if `P(A_n) ≥ δ` for all `n`. -/
theorem le_measure_frequently {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {p : ℕ → α → Prop} (h : ∀ n, NullMeasurableSet {g | p n g} μ) {δ : ℝ≥0∞} (hδ : ∀ n, δ ≤ μ {g | p n g}) :
    δ ≤ μ {g | ∃ᶠ n in atTop, p n g} := by
  rw [setOf_frequently]
  have hanti : Antitone fun n => ⋃ m, ⋃ (_ : n ≤ m), {g | p m g} := fun a b hab => iUnion_mono fun m => iUnion_subset fun hm => subset_iUnion_of_subset (hab.trans hm) Subset.rfl
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => .iUnion fun m => .iUnion fun _ => h m) hanti ⟨0, measure_ne_top _ _⟩) fun n => (hδ n).trans (measure_mono ?_)
  exact subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl Subset.rfl)

/-! ### A test function in the coordinates `r·` -/

/-- `x ↦ f(r x)` -/
def zoomT (f : Test d) (r : ℝ) (hr : 0 < r) : Test d where
  toFun x := f (r • x)
  contDiff' := f.contDiff.comp (contDiff_const_smul r)
  hasCompactSupport' := f.hasCompactSupport.comp_smul hr.ne'
  tsupport_subset' := fun _ _ => mem_univ _

@[simp] theorem zoomT_apply (f : Test d) {r : ℝ} (hr : 0 < r) (x : Space d) : zoomT f r hr x = f (r • x) := rfl

theorem supD_zero_smul {r : ℝ} (hr : 0 < r) (x : Space d) : supD 0 (r • x) = r * supD 0 x := by
  simp only [supD, PiLp.zero_apply, sub_zero, PiLp.smul_apply]
  rw [show (fun i => r • x i) = r • fun i => x i from rfl, norm_smul, Real.norm_of_nonneg hr.le]

/-- `f` vanishes off a cube -/
theorem exists_cube (f : Test d) : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ supD 0 x → f x = 0 := by
  obtain ⟨R, hR, hf⟩ := f.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  refine ⟨R, hR, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have h1 := Metric.mem_ball.1 (hf h)
  have h2 : supD 0 x ≤ ‖x - 0‖ := by rw [supD, pi_norm_le_iff_of_nonneg (norm_nonneg _)]; exact fun i => PiLp.norm_apply_le (x - 0) i
  rw [dist_zero_right] at h1; rw [sub_zero] at h2
  linarith

theorem zoomT_eq_zero {f : Test d} {R : ℝ} (hf : ∀ x, R ≤ supD 0 x → f x = 0) {r b : ℝ} (hr : 0 < r) (hb : R ≤ r * b) {x : Space d} (hx : b ≤ supD 0 x) : zoomT f r hr x = 0 :=
  hf _ (hb.trans (by rw [supD_zero_smul hr]; exact mul_le_mul_of_nonneg_left hx hr.le))

/-- For large `r` the field `k_{0,r}` changes by `f(r·)` only. -/
theorem loc_addF (hd : 0 < d) {f : Test d} {R : ℝ} (hf : ∀ x, R ≤ supD 0 x → f x = 0) {r : ℝ} (hr : 0 < r) (hR : R ≤ r * (1 / 2)) (g : Dist (Space d)) :
    loc (addF g f) r 0 = addF (loc g r 0) (zoomT f r hr) := by
  let F : C(Space d, ℝ) := ⟨f, f.continuous⟩
  have h1 : avg (addF g F) r 0 = avg g r 0 + 0 := avg_addF_of_eqOn hd hr g F fun x hx => hf x (hR.trans ((mem_shl hr (by norm_num) (by norm_num)).1 hx).1.le)
  have h2 : affineComp r 0 (addF g F) = addF (affineComp r 0 g) (zoomT f r hr) := by
    rw [affineComp_addF hr]; congr 1; funext x; rw [zero_add]; rfl
  change addF (affineComp r 0 (addF g F)) (fun _ => -avg (addF g F) r 0) = addF (addF (affineComp r 0 g) fun _ => -avg g r 0) _
  rw [h1, add_zero, h2, addF_right_comm]

/-! ### Recurrence -/

/-- a property of the field pinned by `ρ₀`, in the coordinates `r·` -/
theorem as_loc {p : Dist (Space d) → Prop} (H : AS (rho0 d) p) {r : ℝ} (hr : 0 < r) (z : Space d) : AS ρ fun g => p (loc g r z) :=
  ⟨fun P _ _ hh => H.on P _ (isPinned_loc hh.field hr z)⟩

/-- **Recurrence at large scales, for events of the field.** `hinv`: `p` does not change under shifts supported in the cube `{|x| ≤ a}`. -/
theorem recurrence (hd : 2 ≤ d) {p : Dist (Space d) → Prop} (hp : NullMeasurableSet {g | p g} (law (rho0 d))) (hpos : law (rho0 d) {g | p g} ≠ 0)
    {a : ℝ} (ha : 0 < a) (hinv : ∀ f : Test d, (∀ x, a ≤ supD 0 x → f x = 0) → AS (rho0 d) fun g => (p (addF g f) ↔ p g))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop) (ρ : PinDensity (Space d)) : AS ρ fun g => ∃ᶠ n in atTop, p (loc g (r n) 0) := by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 ρ
  have hmap : ∀ n, (law ρ).map (fun g => loc g (r n) 0) = law (rho0 d) := fun n => map_loc hd1 (pinned_law hd1 ρ).field (hr n) 0
  have hn : ∀ n, NullMeasurableSet {g | p (loc g (r n) 0)} (law ρ) := fun n =>
    NullMeasurableSet.preimage (by exact hp) ⟨measurable_loc (r n) 0, (hmap n).absolutelyContinuous⟩
  have hm : ∀ n, law (rho0 d) {g | p g} ≤ law ρ {g | p (loc g (r n) 0)} := fun n => by
    rw [← hmap n, Measure.map_apply₀ (measurable_loc (r n) 0).aemeasurable (by rw [hmap n]; exact hp)]; rfl
  have h1 := le_measure_frequently hn hm
  have hL := nullMeasurableSet_frequently hn
  have h2 : law ρ {g | ∃ᶠ n in atTop, p (loc g (r n) 0)} = 1 := by
    refine (zero_one hd hL (fun g c h => h.mono fun n hn => ?_) fun f => ?_).resolve_left fun h0 => hpos (le_zero_iff.1 (h1.trans h0.le))
    · rwa [loc_addC (hr n)]
    obtain ⟨R, hR, hf⟩ := exists_cube f
    have hall : AS ρ fun g => ∀ n, R ≤ r n * a → (p (addF (loc g (r n) 0) (zoomT f (r n) (hr n))) ↔ p (loc g (r n) 0)) := AS.all fun n => by
      by_cases hn : R ≤ r n * a
      · exact (as_loc (hinv (zoomT f (r n) (hr n)) fun x hx => zoomT_eq_zero hf (hr n) hn hx) (hr n) 0).mono fun g h _ => h
      · exact .of_forall fun g h => absurd h hn
    refine hall.mono fun g hg => frequently_congr ?_
    filter_upwards [hr'.eventually_ge_atTop (R / a), hr'.eventually_ge_atTop (R / (1 / 2))] with n h3 h4
    rw [loc_addF (by omega) hf (hr n) ((div_le_iff₀ (by norm_num)).1 h4)]
    exact hg n ((div_le_iff₀ ha).1 h3)
  exact (as_iff hd1).2 ((prob_compl_eq_zero_iff₀ hL).2 h2)

/-! ### Positive probability by a shift -/

/-- **Positive probability by shifts.** If almost surely one of the shifts `h + f_n` has the property `p`, then `p` has positive probability. -/
theorem pos_of_shift (hd : 2 ≤ d) {p : Dist (Space d) → Prop} (hp : Inv p) (f : ℕ → Test d) (h : AS ρ fun g => ∃ n, p (addF g (f n))) : law ρ {g | p g} ≠ 0 := fun h0 => by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 ρ
  have h1 : AS ρ fun g => ¬ p g := (as_iff hd1).2 (measure_eq_zero_iff_ae_notMem.1 h0)
  have hp' : Inv fun g => ¬ p g := fun g c hg hg' => hg ((hp.iff g c).1 hg')
  have h2 : AS ρ fun g => ∀ n, ¬ p (addF g (f n)) := AS.all fun n => h1.shift' hd hp' (f n)
  have h3 : AS ρ fun _ => False := (h.and h2).mono fun g hg => hg.1.elim hg.2
  obtain ⟨_, h4⟩ := ((as_iff hd1).1 h3).exists
  exact h4

end StrongConfluence.Rec
