import AlmostSureLFPP.DirMeas

/-!
# J20, third part: transfer of the convergence to the law

`conv_map` (all real `ε`) and `epi_map` (sequences): if `T_ε(ω)/a_ε → D(ω)` almost surely for the values at `T(ω)`, then almost everywhere for the law of `T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-- the upper semicontinuous envelope of `a` -/
def env (a : Scale → ℝ≥0∞) (ε : Scale) : ℝ≥0∞ := limsup a (𝓝 ε)

theorem le_env (a : Scale → ℝ≥0∞) (ε : Scale) : a ε ≤ env a ε :=
  le_limsup_of_frequently_le' fun h => h.self_of_nhds le_rfl

theorem isOpen_env_lt (a : Scale → ℝ≥0∞) (q : ℝ≥0∞) : IsOpen {ε | env a ε < q} := by
  refine isOpen_iff_mem_nhds.2 fun ε hε => ?_
  obtain ⟨t, ht, htq⟩ := exists_between (show env a ε < q from hε)
  have h1 : ∀ᶠ e in 𝓝 ε, a e < t := eventually_lt_of_limsup_lt ht
  filter_upwards [eventually_eventually_nhds.2 h1] with e he
  exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) (he.mono fun _ h => h.le)) htq

theorem isOpen_mul_env_lt (a : Scale → ℝ≥0∞) {c : ℝ} (hc : 0 < c) (q : ℝ≥0∞) : IsOpen {ε | ENNReal.ofReal c * env a ε < q} := by
  have h : {ε | ENNReal.ofReal c * env a ε < q} = {ε | env a ε < q / ENNReal.ofReal c} := by
    ext ε
    change ENNReal.ofReal c * env a ε < q ↔ env a ε < q / ENNReal.ofReal c
    rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  rw [h]; exact isOpen_env_lt a _

/-- `B(u_i, 2/(2n+2)) = B(u_i, 1/(n+1))` -/
theorem bl_two (i n : ℕ) : bl d 2 i (2 * n + 1) = bl d 1 i n := by
  unfold bl
  congr 1
  push_cast
  field_simp
  ring

/-- **The envelope is not larger than `a` asymptotically**, if `T_ε/a_ε → D` for one realization of the field. -/
theorem env_le {ψ : ℝ} {φ : Scale → C(Space d, ℝ)} (hφ : Continuous φ) {a : Scale → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D)
    (hL : CL Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) a D) (hU : CU Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) a D) {x : Space d × Space d} (h0 : D x ≠ 0) (h1 : D x ≠ ∞)
    {k : ℝ} (hk : 1 < k) : ∀ᶠ ε in Assembly.smallScales, env a ε ≤ ENNReal.ofReal k * a ε := by
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, D x = ENNReal.ofReal δ ∧ 0 < δ := ⟨(D x).toReal, (ENNReal.ofReal_toReal h1).symm, ENNReal.toReal_pos h0 h1⟩
  obtain ⟨c₂, hc2, hc2'⟩ := exists_rat_btwn (show δ < δ * ((1 + k) / 2) by nlinarith)
  obtain ⟨c₁, hc1, hc1'⟩ := exists_rat_btwn (show δ * ((1 + k) / 2) / k < δ by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  have hc10 : (0 : ℝ) < c₁ := lt_trans (by positivity) hc1
  have hc12 : (c₂ : ℝ) ≤ k * c₁ := by
    rw [div_lt_iff₀ (by linarith)] at hc1; linarith
  -- a small ball
  obtain ⟨c', hc3, hc3'⟩ := exists_between (show ENNReal.ofReal c₁ < D x by rw [hδ]; exact (ENNReal.ofReal_lt_ofReal_iff hδ0).2 hc1')
  obtain ⟨r, hr, hr'⟩ := exists_ball_gt hD (x := x.1) (y := x.2) hc3'
  obtain ⟨N, hN⟩ := exists_small hr
  obtain ⟨i, hi⟩ := exists_bl x.1 (2 * N + 1)
  obtain ⟨j, hj⟩ := exists_bl x.2 (2 * N + 1)
  have hNN := hN (2 * N + 1) (by omega)
  have e1 : ENNReal.ofReal c₁ < setDist D (bl d 1 i N) (bl d 1 j N) := by
    refine lt_of_lt_of_le hc3 ?_
    rw [setDist_eq_iInf_prod, ← bl_two i N, ← bl_two j N]
    exact le_iInf₂ fun p hp => (hr' p.1 p.2 ((bl_near hi hp.1).trans hNN) ((bl_near hj hp.2).trans hNN)).le
  have e2 : setDist D (bl d 1 i (2 * N + 1)) (bl d 1 j (2 * N + 1)) < ENNReal.ofReal c₂ :=
    (setDist_le_apply D (mem_bl hi) (mem_bl hj)).trans_lt (by rw [hδ]; exact (ENNReal.ofReal_lt_ofReal_iff (hδ0.trans hc2)).2 hc2)
  have h2 := hL i j N c₁ e1
  have h3 := hU i j (2 * N + 1) c₂ e2
  rw [bl_two, bl_two] at h3
  obtain ⟨m, hm⟩ := eventually_iff_lo.1 h2
  obtain ⟨m', hm'⟩ := eventually_iff_lo.1 h3
  refine eventually_iff_lo.2 ⟨max m m', fun ε hε => ?_⟩
  have hsub : ∀ {n : ℕ}, n ≤ max m m' → lo (max m m') ⊆ lo n := fun {n} hn e he => by
    have h8 : (n : ℝ) + 1 ≤ ((max m m' : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact lt_of_lt_of_le he (one_div_le_one_div_of_le (by positivity) h8)
  have hc1e : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.2 hc10).ne'
  -- `c₁ a ≤ g` near `ε`, and `g` is upper semicontinuous at `ε`
  have h4 : env a ε ≤ setDist (lfppDist ψ (φ ε)) (bl d 1 i N) (bl d 1 j N) / ENNReal.ofReal c₁ := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rw [ENNReal.div_lt_iff (.inl hc1e) (.inl ENNReal.ofReal_ne_top)] at ht
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [((isOpen_setDist_lt ψ _ _ _).preimage hφ).mem_nhds ht, (isOpen_lo (max m m')).mem_nhds hε] with e h5 h6
    have h7 := (hm e (hsub (le_max_left _ _) h6)).trans (le_of_lt h5)
    rw [mul_comm] at h7
    exact (ENNReal.mul_le_mul_iff_left hc1e ENNReal.ofReal_ne_top).1 h7
  refine h4.trans (ENNReal.div_le_of_le_mul ?_)
  refine (hm' ε (hsub (le_max_right _ _) hε)).trans ?_
  calc ENNReal.ofReal c₂ * a ε ≤ ENNReal.ofReal (k * c₁) * a ε := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by linarith)]; ring

/-- the criterion with the envelope in the upper part gives back the one with `a` -/
theorem cu_of_env {ψ : ℝ} {φ : Scale → C(Space d, ℝ)} {a : Scale → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} (hk : ∀ k : ℝ, 1 < k → ∀ᶠ ε in Assembly.smallScales, env a ε ≤ ENNReal.ofReal k * a ε)
    (hU : CU Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) (env a) D) : CU Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) a D := fun i j n c hc => by
  obtain ⟨c', _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
  have h3 : (0 : ℝ) < c' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le h1)
  have h4 : (c' : ℝ) < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h3.le).1 h2
  filter_upwards [hU i j n c' h1, hk (c / c') ((one_lt_div h3).2 h4)] with ε h5 h6
  refine h5.trans ((mul_le_mul_right h6 _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul h3.le, mul_div_cancel₀ _ h3.ne']

theorem cu_env {ψ : ℝ} {φ : Scale → C(Space d, ℝ)} {a : Scale → ℝ≥0∞} {D : Space d × Space d → ℝ≥0∞} (hU : CU Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) a D) :
    CU Assembly.smallScales (fun ε => lfppDist ψ (φ ε)) (env a) D := fun i j n c hc => (hU i j n c hc).mono fun ε h => h.trans (mul_le_mul_right (le_env a ε) _)

/-! ### The transfer -/

/-- a random family of fields, almost surely continuous in `ε`, and a random lsc metric, on a space with the measure `μ` -/
structure Mdl {E : Type*} [MeasurableSpace E] (μ : Measure E) (Φ : Scale → E → C(Space d, ℝ)) (D : E → LSCMetric (Space d)) : Prop where
  meas : ∀ ε, AEMeasurable (Φ ε) μ
  joint : ∀ᵐ x ∂μ, Continuous fun ε => Φ ε x
  dist : ∀ A B : Set (Space d), IsCompact A → IsCompact B → AEMeasurable (fun x => setDist (D x) A B) μ
  fin : ∀ᵐ x ∂μ, ∃ p, D x p ≠ 0 ∧ D x p ≠ ∞

section
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Φ : Scale → E → C(Space d, ℝ)} {D : E → LSCMetric (Space d)}

theorem nullMeas_imp {p : E → Prop} (h : NullMeasurableSet {x | p x} μ) (q : E → Prop) (h' : NullMeasurableSet {x | q x} μ) : NullMeasurableSet {x | q x → p x} μ := by
  have : {x | q x → p x} = {x | q x}ᶜ ∪ {x | p x} := by ext x; exact imp_iff_not_or
  rw [this]; exact h'.compl.union h

/-- **the event of convergence is null-measurable** (in the form with the envelope) -/
theorem nullMeas_event (M : Mdl μ Φ D) (ψ : ℝ) (a : Scale → ℝ≥0∞) :
    NullMeasurableSet {x | CL Assembly.smallScales (fun ε => lfppDist ψ (Φ ε x)) a (D x) ∧ CU Assembly.smallScales (fun ε => lfppDist ψ (Φ ε x)) (env a) (D x)} μ := by
  refine NullMeasurableSet.inter ?_ ?_
  · have h : {x | CL Assembly.smallScales (fun ε => lfppDist ψ (Φ ε x)) a (D x)} = ⋂ (i : ℕ) (j : ℕ) (n : ℕ) (c : ℚ), {x | ENNReal.ofReal c < setDist (D x) (bl d 1 i n) (bl d 1 j n) →
        ∀ᶠ e in Assembly.smallScales, ENNReal.ofReal c * a e ≤ setDist (lfppDist ψ (Φ e x)) (bl d 1 i n) (bl d 1 j n)} := by
      ext x; simp only [mem_iInter]; rfl
    refine (congrArg (NullMeasurableSet · μ) h).mpr ?_
    exact .iInter fun i => .iInter fun j => .iInter fun n => .iInter fun c => nullMeas_imp (nullMeas_low M.meas M.joint ψ _ _ _) _
      ((M.dist _ _ (isCompact_bl _ _ _) (isCompact_bl _ _ _)).nullMeasurableSet_preimage measurableSet_Ioi)
  · have h : {x | CU Assembly.smallScales (fun ε => lfppDist ψ (Φ ε x)) (env a) (D x)} = ⋂ (i : ℕ) (j : ℕ) (n : ℕ) (c : ℚ), {x | setDist (D x) (bl d 1 i n) (bl d 1 j n) < ENNReal.ofReal c →
        ∀ᶠ e in Assembly.smallScales, setDist (lfppDist ψ (Φ e x)) (bl d 2 i n) (bl d 2 j n) ≤ ENNReal.ofReal c * env a e} := by
      ext x; simp only [mem_iInter]; rfl
    refine (congrArg (NullMeasurableSet · μ) h).mpr ?_
    refine .iInter fun i => .iInter fun j => .iInter fun n => .iInter fun c => ?_
    rcases le_or_gt (c : ℝ) 0 with hc | hc
    · have : {x | setDist (D x) (bl d 1 i n) (bl d 1 j n) < ENNReal.ofReal c → ∀ᶠ e in Assembly.smallScales, setDist (lfppDist ψ (Φ e x)) (bl d 2 i n) (bl d 2 j n) ≤ ENNReal.ofReal c * env a e} = univ := by
        rw [ENNReal.ofReal_of_nonpos hc]; exact eq_univ_of_forall fun x h => absurd h not_lt_bot
      rw [this]; exact .univ
    · exact nullMeas_imp (nullMeas_up M.meas M.joint ψ _ _ (isOpen_mul_env_lt a hc)) _ ((M.dist _ _ (isCompact_bl _ _ _) (isCompact_bl _ _ _)).nullMeasurableSet_preimage measurableSet_Iio)

theorem nullMeas_event_seq (M : Mdl μ Φ D) (ψ : ℝ) (a : ℕ → ℝ≥0∞) (s : ℕ → Scale) :
    NullMeasurableSet {x | CL atTop (fun m => lfppDist ψ (Φ (s m) x)) a (D x) ∧ CU atTop (fun m => lfppDist ψ (Φ (s m) x)) a (D x)} μ := by
  have h3 : ∀ (m : ℕ) (A B : Set (Space d)), AEMeasurable (fun x => setDist (lfppDist ψ (Φ (s m) x)) A B) μ := fun m A B => (ST.measurable_setDist_lfppDist ψ A B).comp_aemeasurable (M.meas (s m))
  have hev : ∀ {p : ℕ → E → Prop}, (∀ m, NullMeasurableSet {x | p m x} μ) → NullMeasurableSet {x | ∀ᶠ m in atTop, p m x} μ := fun {p} hp => by
    have : {x | ∀ᶠ m in atTop, p m x} = ⋃ N : ℕ, ⋂ m : ℕ, ⋂ _ : N ≤ m, {x | p m x} := by
      ext x; simp only [mem_iUnion, mem_iInter]; exact eventually_atTop
    rw [this]; exact .iUnion fun N => .iInter fun m => .iInter fun _ => hp m
  refine NullMeasurableSet.inter ?_ ?_
  · have h : {x | CL atTop (fun m => lfppDist ψ (Φ (s m) x)) a (D x)} = ⋂ (i : ℕ) (j : ℕ) (n : ℕ) (c : ℚ), {x | ENNReal.ofReal c < setDist (D x) (bl d 1 i n) (bl d 1 j n) →
        ∀ᶠ m in atTop, ENNReal.ofReal c * a m ≤ setDist (lfppDist ψ (Φ (s m) x)) (bl d 1 i n) (bl d 1 j n)} := by
      ext x; simp only [mem_iInter]; rfl
    refine (congrArg (NullMeasurableSet · μ) h).mpr ?_
    exact .iInter fun i => .iInter fun j => .iInter fun n => .iInter fun c => nullMeas_imp (hev fun m => (h3 m _ _).nullMeasurableSet_preimage measurableSet_Ici) _
      ((M.dist _ _ (isCompact_bl _ _ _) (isCompact_bl _ _ _)).nullMeasurableSet_preimage measurableSet_Ioi)
  · have h : {x | CU atTop (fun m => lfppDist ψ (Φ (s m) x)) a (D x)} = ⋂ (i : ℕ) (j : ℕ) (n : ℕ) (c : ℚ), {x | setDist (D x) (bl d 1 i n) (bl d 1 j n) < ENNReal.ofReal c →
        ∀ᶠ m in atTop, setDist (lfppDist ψ (Φ (s m) x)) (bl d 2 i n) (bl d 2 j n) ≤ ENNReal.ofReal c * a m} := by
      ext x; simp only [mem_iInter]; rfl
    refine (congrArg (NullMeasurableSet · μ) h).mpr ?_
    exact .iInter fun i => .iInter fun j => .iInter fun n => .iInter fun c => nullMeas_imp (hev fun m => (h3 m _ _).nullMeasurableSet_preimage measurableSet_Iic) _
      ((M.dist _ _ (isCompact_bl _ _ _) (isCompact_bl _ _ _)).nullMeasurableSet_preimage measurableSet_Iio)

/-- a null-measurable event which holds almost surely at `T(ω)` holds almost everywhere for the law of `T` -/
theorem ae_map_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → E} (hT : AEMeasurable T P) (hμ : P.map T = μ) {p : E → Prop} (hp : NullMeasurableSet {x | p x} μ) (h : ∀ᵐ ω ∂P, p (T ω)) :
    ∀ᵐ x ∂μ, p x := by
  subst hμ
  rw [ae_iff]
  exact (Measure.map_apply₀ hT hp.compl).trans h

/-- **Transfer to the law, all real `ε`.** -/
theorem conv_map (M : Mdl μ Φ D) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → E} (hT : AEMeasurable T P) (hμ : P.map T = μ) (ψ : ℝ) {a : Scale → ℝ≥0∞} (h0 : ∀ ε, a ε ≠ 0) (h1 : ∀ ε, a ε ≠ ∞)
    (h : ∀ᵐ ω ∂P, LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (Φ ε (T ω)) p) (D (T ω))) : ∀ᵐ x ∂μ, LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (Φ ε x) p) (D x) := by
  have hj : ∀ᵐ ω ∂P, Continuous fun ε => Φ ε (T ω) := ae_of_ae_map hT (hμ ▸ M.joint)
  have hf : ∀ᵐ ω ∂P, ∃ p, D (T ω) p ≠ 0 ∧ D (T ω) p ≠ ∞ := ae_of_ae_map hT (hμ ▸ M.fin)
  have h' : ∀ᵐ ω ∂P, CL Assembly.smallScales (fun ε => lfppDist ψ (Φ ε (T ω))) a (D (T ω)) ∧ CU Assembly.smallScales (fun ε => lfppDist ψ (Φ ε (T ω))) a (D (T ω)) :=
    h.mono fun ω hω => (lsc_iff h0 h1 (D (T ω)).2.2).1 hω
  obtain ⟨ω, h2, h3, ⟨p, h4, h5⟩⟩ := (h'.and (hj.and hf)).exists
  have hk : ∀ k : ℝ, 1 < k → ∀ᶠ ε in Assembly.smallScales, env a ε ≤ ENNReal.ofReal k * a ε := fun k hk => env_le h3 (D (T ω)).2.2 h2.1 h2.2 h4 h5 hk
  filter_upwards [ae_map_of_ae hT hμ (nullMeas_event M ψ a) (h'.mono fun ω hω => ⟨hω.1, cu_env hω.2⟩)] with x hx
  exact (lsc_iff h0 h1 (D x).2.2).2 ⟨hx.1, cu_of_env hk hx.2⟩

/-- **Transfer to the law, sequences.** -/
theorem epi_map (M : Mdl μ Φ D) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → E} (hT : AEMeasurable T P) (hμ : P.map T = μ) (ψ : ℝ) {a : ℕ → ℝ≥0∞} (h0 : ∀ n, a n ≠ 0) (h1 : ∀ n, a n ≠ ∞) (s : ℕ → Scale)
    (h : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => (a n)⁻¹ * lfppDist ψ (Φ (s n) (T ω)) p) (D (T ω))) : ∀ᵐ x ∂μ, Assembly.EpiConverges (fun n p => (a n)⁻¹ * lfppDist ψ (Φ (s n) x) p) (D x) := by
  filter_upwards [ae_map_of_ae hT hμ (nullMeas_event_seq M ψ a s) (h.mono fun ω hω => (epi_iff h0 h1 (D (T ω)).2.2).1 hω)] with x hx
  exact (epi_iff h0 h1 (D x).2.2).2 hx

end

end AlmostSureLFPP.Dir
