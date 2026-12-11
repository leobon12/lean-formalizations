import ConformalDimension.Hull.Basic

/-!
# Escape levels (blueprint A §A2.1, Definition E and E0–E6, E7(e); packet PA-1)

For a filter `F` on `E = ℝ^d`, a point `p` and a centre `y`:
* `escPaths F p` (`Path(p, F)`): continuous `γ : ℝ → E` with `γ 0 = p` and `γ t → F` as `t → ∞`;
* `lev D y γ = inf_{t ≥ 0} D(y, γ t)`;
* `escLevel D F y p = sup {lev D y γ : γ ∈ Path(p, F)}` (`e^F_y(p)`; `0` if there is no such path).
`escLevel D (cocompact _) y` is the escape level `e_y`, `escLevel D (𝓝 z) y` the joining level `g^z_y`.

Main results: E0 (`escPaths_cocompact_nonempty`, `escPaths_nhds_nonempty`, the reparametrization `exists_unit_reparam`),
E1 (`escLevel_nonneg`, `escLevel_le_metric`, `lev_le_escLevel`, `escLevel_self`, `escLevel_nhds_self`),
E2 (`min_le_escLevel_of_path`, `min_le_escLevel_of_continuousOn`), E3 (`lev_le_escLevel_apply`),
E4 (`abs_escLevel_sub_le`, `abs_escLevel_sub_le_center`, `continuous_escLevel_prod`), E5 (`eventually_escLevel_eq`),
E6 (`escLevel_le_of_descent`, `exists_geodesicMap_descent`), E7(e) (`escLevel_mul_le`, `escLevel_le_mul`,
`escLevel_smul`).

Only E4 and E6 (geodesics) use the standing hypotheses `D.IsLength` and `[ProperSpace D.Space]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Definitions -/

/-- `Path(p, F)`: continuous maps `γ : ℝ → ℝ^d` with `γ 0 = p` and `γ t → F` as `t → ∞` (only `t ≥ 0` matters). -/
def escPaths (F : Filter (Rd d)) (p : Rd d) : Set C(ℝ, Rd d) :=
  {γ | γ 0 = p ∧ Tendsto γ atTop F}

/-- `lev_y(γ) = inf_{t ≥ 0} D(y, γ t)`. -/
def lev (D : ContMetric d) (y : Rd d) (γ : C(ℝ, Rd d)) : ℝ :=
  ⨅ t : Ici (0 : ℝ), D.1 (y, γ t)

/-- The level `e^F_y(p) = sup {lev_y γ : γ ∈ Path(p, F)}` (`0` if `Path(p, F)` is empty). For `F = cocompact` this is
the escape level `e_y(p)`, for `F = 𝓝 z` the joining level `g^z_y(p)`. -/
def escLevel (D : ContMetric d) (F : Filter (Rd d)) (y p : Rd d) : ℝ :=
  sSup (lev D y '' escPaths F p)

variable (D : ContMetric d)

/-! ### `lev` -/

theorem bddBelow_range_metric (y : Rd d) (γ : C(ℝ, Rd d)) :
    BddBelow (range fun t : Ici (0 : ℝ) => D.1 (y, γ t)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact D.nonneg _ _⟩

theorem lev_nonneg (y : Rd d) (γ : C(ℝ, Rd d)) : 0 ≤ lev D y γ :=
  Real.iInf_nonneg fun _ => D.nonneg _ _

theorem lev_le {y : Rd d} {γ : C(ℝ, Rd d)} {t : ℝ} (ht : 0 ≤ t) : lev D y γ ≤ D.1 (y, γ t) :=
  ciInf_le (bddBelow_range_metric D y γ) ⟨t, ht⟩

theorem le_lev {y : Rd d} {γ : C(ℝ, Rd d)} {c : ℝ} (h : ∀ t, 0 ≤ t → c ≤ D.1 (y, γ t)) : c ≤ lev D y γ := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.2 le_rfl⟩⟩
  exact le_ciInf fun t => h t t.2

theorem lev_le_start (y : Rd d) (γ : C(ℝ, Rd d)) : lev D y γ ≤ D.1 (y, γ 0) :=
  lev_le D le_rfl

/-! ### E1: bounds -/

theorem bddAbove_lev_image (F : Filter (Rd d)) (y p : Rd d) : BddAbove (lev D y '' escPaths F p) := by
  refine ⟨D.1 (y, p), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have h := lev_le_start D y γ
  rwa [hγ.1] at h

/-- **E1**: `0 ≤ e^F_y(p)`. -/
theorem escLevel_nonneg (F : Filter (Rd d)) (y p : Rd d) : 0 ≤ escLevel D F y p :=
  Real.sSup_nonneg (by rintro _ ⟨γ, -, rfl⟩; exact lev_nonneg D y γ)

/-- **E1**: `lev_y(γ) ≤ e^F_y(p)` for `γ ∈ Path(p, F)`. -/
theorem lev_le_escLevel {F : Filter (Rd d)} {y p : Rd d} {γ : C(ℝ, Rd d)} (hγ : γ ∈ escPaths F p) :
    lev D y γ ≤ escLevel D F y p :=
  le_csSup (bddAbove_lev_image D F y p) (mem_image_of_mem _ hγ)

/-- **E1**: a common bound `c ≥ 0` of the levels bounds `e^F_y(p)`. -/
theorem escLevel_le_of_forall {F : Filter (Rd d)} {y p : Rd d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ γ ∈ escPaths F p, lev D y γ ≤ c) : escLevel D F y p ≤ c :=
  Real.sSup_le (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ) hc

/-- **E1**: `e^F_y(p) ≤ D(y, p)`. -/
theorem escLevel_le_metric (F : Filter (Rd d)) (y p : Rd d) : escLevel D F y p ≤ D.1 (y, p) :=
  escLevel_le_of_forall D (D.nonneg y p) fun γ hγ => by
    have h := lev_le_start D y γ
    rwa [hγ.1] at h

/-- **E1**: `e^F_y(y) = 0`. -/
theorem escLevel_self (F : Filter (Rd d)) (y : Rd d) : escLevel D F y y = 0 :=
  le_antisymm ((escLevel_le_metric D F y y).trans_eq (D.apply_self y)) (escLevel_nonneg D F y y)

/-- Above a level below `e^F_y(p)` there is a path of larger level. -/
theorem exists_lev_gt {F : Filter (Rd d)} {y p : Rd d} {c : ℝ} (hc : 0 ≤ c) (h : c < escLevel D F y p) :
    ∃ γ ∈ escPaths F p, c < lev D y γ := by
  have hne : (lev D y '' escPaths F p).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [escLevel, he, Real.sSup_empty] at h
    exact absurd hc (not_le.2 h)
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨γ, hγ, hlt⟩

/-! ### E0: paths exist -/

/-- The constant path at `z` lies in `Path(z, 𝓝 z)`. -/
theorem const_mem_escPaths_nhds (z : Rd d) : ContinuousMap.const ℝ z ∈ escPaths (𝓝 z) z :=
  ⟨rfl, tendsto_const_nhds⟩

/-- **E0**: `t ↦ z + e^{−t}(p − z)` lies in `Path(p, 𝓝 z)`. -/
theorem escPaths_nhds_nonempty (p z : Rd d) : (escPaths (𝓝 z) p).Nonempty := by
  refine ⟨⟨fun t => z + Real.exp (-t) • (p - z), by fun_prop⟩, ?_, ?_⟩
  · simp
  · have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 := (h.smul_const (p - z)).const_add z
    simpa using h2

/-- **E0**: for `d ≥ 1`, `t ↦ p + t v` (`v ≠ 0`) lies in `Path(p, cocompact)`. -/
theorem escPaths_cocompact_nonempty (hd : 0 < d) (p : Rd d) : (escPaths (cocompact (Rd d)) p).Nonempty := by
  have := nontrivial_rd hd
  obtain ⟨v, hv⟩ := exists_ne (0 : Rd d)
  refine ⟨⟨fun t => p + t • v, by fun_prop⟩, by simp, ?_⟩
  rw [tendsto_cocompact_iff_norm p]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnorm : ∀ t : ℝ, ‖(p + t • v) - p‖ = |t| * ‖v‖ := fun t => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  simp only [ContinuousMap.coe_mk, hnorm]
  exact (tendsto_abs_atTop_atTop.comp tendsto_id).atTop_mul_const hvpos

/-- `s / (1 − s) → ∞` as `s → 1⁻`. -/
theorem tendsto_div_one_sub_nhdsLT_one : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 (mem_Iio.1 hs)
  have h2 : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)
  refine h3.congr fun s => ?_
  simp [div_eq_mul_inv]

/-- **E0 (reparametrization)**: a path `γ ∈ Path(p, 𝓝 z)` gives a curve on `[0, 1]` from `p` to `z`, continuous there,
whose points on `[0, 1)` are points `γ t` with `t ≥ 0` (`s ↦ γ (s / (1 − s))`, `1 ↦ z`). -/
theorem exists_unit_reparam {p z : Rd d} {γ : C(ℝ, Rd d)} (hγ : γ ∈ escPaths (𝓝 z) p) :
    ∃ π : ℝ → Rd d, ContinuousOn π (Icc 0 1) ∧ π 0 = p ∧ π 1 = z ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ π s = γ t := by
  classical
  let π : ℝ → Rd d := fun s => if s < 1 then γ (s / (1 - s)) else z
  have hπlt : ∀ s, s < 1 → π s = γ (s / (1 - s)) := fun s hs => by simp [π, hs]
  have hπ1 : π 1 = z := by simp [π]
  refine ⟨π, ?_, by rw [hπlt 0 one_pos]; simpa using hγ.1, hπ1, fun s hs => ⟨s / (1 - s),
    div_nonneg hs.1 (by linarith [hs.2]), hπlt s hs.2⟩⟩
  intro s hs
  rcases hs.2.lt_or_eq with hs1 | rfl
  · -- interior points: `π` agrees with a continuous function near `s`
    have hg : ContinuousAt (fun s : ℝ => γ (s / (1 - s))) s :=
      γ.continuous.continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (by linarith))
    have heq : (fun s : ℝ => γ (s / (1 - s))) =ᶠ[𝓝 s] π := by
      filter_upwards [Iio_mem_nhds hs1] with s' hs'
      exact (hπlt s' hs').symm
    exact (hg.congr heq).continuousWithinAt
  · -- the endpoint `1`
    have hIcc : Icc (0 : ℝ) 1 = Ico 0 1 ∪ {1} := (Ico_union_right zero_le_one).symm
    rw [hIcc, ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [hπ1]
      have h := hγ.2.comp tendsto_div_one_sub_nhdsLT_one
      refine (h.mono_left (nhdsWithin_mono _ fun x hx => hx.2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      exact (hπlt s' hs'.2).symm
    · rw [nhdsWithin_singleton]
      exact tendsto_pure_nhds _ _

/-- **E1**: `g^z_y(z) = D(y, z)` (the constant path). -/
theorem escLevel_nhds_self (y z : Rd d) : escLevel D (𝓝 z) y z = D.1 (y, z) := by
  refine le_antisymm (escLevel_le_metric D _ y z) ?_
  have h := lev_le_escLevel D (y := y) (const_mem_escPaths_nhds z)
  refine le_trans ?_ h
  exact le_lev D fun t _ => le_rfl

/-! ### E3: tails -/

/-- **E3**: the tail `γ(s + ·)` of `γ ∈ Path(p, F)` lies in `Path(γ s, F)`. -/
theorem shift_mem_escPaths {F : Filter (Rd d)} {p : Rd d} {γ : C(ℝ, Rd d)} (hγ : γ ∈ escPaths F p) (s : ℝ) :
    (⟨fun t => γ (t + s), by fun_prop⟩ : C(ℝ, Rd d)) ∈ escPaths F (γ s) := by
  refine ⟨by simp, ?_⟩
  exact hγ.2.comp (tendsto_atTop_add_const_right _ s tendsto_id)

/-- **E3**: `e^F_y(γ s) ≥ lev_y(γ)` for `γ ∈ Path(p, F)` and `s ≥ 0`. -/
theorem lev_le_escLevel_apply {F : Filter (Rd d)} {y p : Rd d} {γ : C(ℝ, Rd d)} (hγ : γ ∈ escPaths F p)
    {s : ℝ} (hs : 0 ≤ s) : lev D y γ ≤ escLevel D F y (γ s) := by
  refine le_trans ?_ (lev_le_escLevel D (shift_mem_escPaths hγ s))
  exact le_lev D fun t ht => lev_le D (by linarith)

/-! ### E2: prepending -/

/-- The concatenation of `π` on `(-∞, a]` and `γ(· − a)` on `[a, ∞)`. -/
def prepend (π γ : C(ℝ, Rd d)) (a : ℝ) (h : π a = γ 0) : C(ℝ, Rd d) :=
  ⟨fun t => if t ≤ a then π t else γ (t - a), by
    refine Continuous.if_le π.continuous (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    simp [ht, h]⟩

theorem prepend_apply_of_le (π γ : C(ℝ, Rd d)) {a t : ℝ} (h : π a = γ 0) (ht : t ≤ a) :
    prepend π γ a h t = π t := by
  simp [prepend, ht]

theorem prepend_apply_of_lt (π γ : C(ℝ, Rd d)) {a t : ℝ} (h : π a = γ 0) (ht : a < t) :
    prepend π γ a h t = γ (t - a) := by
  simp [prepend, not_le.2 ht]

theorem prepend_mem_escPaths {F : Filter (Rd d)} (π γ : C(ℝ, Rd d)) {a : ℝ} (ha : 0 ≤ a) (h : π a = γ 0)
    (hγ : γ ∈ escPaths F (π a)) : prepend π γ a h ∈ escPaths F (π 0) := by
  refine ⟨prepend_apply_of_le π γ h ha, ?_⟩
  have h1 : Tendsto (fun t => γ (t - a)) atTop F :=
    hγ.2.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop a] with t ht
  rw [prepend_apply_of_lt π γ h ht]

theorem min_le_lev_prepend (y : Rd d) (π γ : C(ℝ, Rd d)) {a m : ℝ} (h : π a = γ 0)
    (hm : ∀ s ∈ Icc 0 a, m ≤ D.1 (y, π s)) : min m (lev D y γ) ≤ lev D y (prepend π γ a h) := by
  refine le_lev D fun t ht => ?_
  rcases le_or_gt t a with hta | hta
  · rw [prepend_apply_of_le π γ h hta]
    exact (min_le_left _ _).trans (hm t ⟨ht, hta⟩)
  · rw [prepend_apply_of_lt π γ h hta]
    exact (min_le_right _ _).trans (lev_le D (by linarith))

/-- **E2 (prepending)**: if `D(y, π s) ≥ m` for `s ∈ [0, a]`, then `e^F_y(π 0) ≥ min(m, e^F_y(π a))`. -/
theorem min_le_escLevel_of_path (F : Filter (Rd d)) (y : Rd d) (π : C(ℝ, Rd d)) {a m : ℝ} (ha : 0 ≤ a)
    (hm : ∀ s ∈ Icc 0 a, m ≤ D.1 (y, π s)) : min m (escLevel D F y (π a)) ≤ escLevel D F y (π 0) := by
  refine le_of_forall_lt fun c hc => ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.trans_le (escLevel_nonneg D F y _)
  obtain ⟨γ, hγ, hlt⟩ := exists_lev_gt D hc0 (hc.trans_le (min_le_right _ _))
  have h0 : π a = γ 0 := hγ.1.symm
  have hmem := prepend_mem_escPaths π γ ha h0 hγ
  refine lt_of_lt_of_le ?_ (lev_le_escLevel D hmem)
  refine lt_of_lt_of_le ?_ (min_le_lev_prepend D y π γ h0 hm)
  exact lt_min (hc.trans_le (min_le_left _ _)) hlt

/-- **E2** for curves continuous on `[a, b]`: if `D(y, π s) ≥ m` on `[a, b]`, then
`e^F_y(π a) ≥ min(m, e^F_y(π b))`. -/
theorem min_le_escLevel_of_continuousOn (F : Filter (Rd d)) (y : Rd d) {π : ℝ → Rd d} {a b m : ℝ}
    (hab : a ≤ b) (hπ : ContinuousOn π (Icc a b)) (hm : ∀ s ∈ Icc a b, m ≤ D.1 (y, π s)) :
    min m (escLevel D F y (π b)) ≤ escLevel D F y (π a) := by
  let f : ℝ → ℝ := fun t => (projIcc a b hab (a + t) : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hfmem : ∀ t, f t ∈ Icc a b := fun t => (projIcc a b hab (a + t)).2
  let π' : C(ℝ, Rd d) := ⟨π ∘ f, hπ.comp_continuous hf hfmem⟩
  have hf0 : f 0 = a := by simp [f]
  have hf1 : f (b - a) = b := by simp [f]
  have h := min_le_escLevel_of_path D F y π' (a := b - a) (m := m) (by linarith)
    (fun s _ => hm (f s) (hfmem s))
  simpa [π', hf0, hf1] using h

/-! ### E4: Lipschitz bounds and continuity -/

variable {D}

/-- **E4**: `e^F_y(p) − e^F_y(p') ≤ D(p, p')`. -/
theorem escLevel_sub_le (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d)) (y p p' : Rd d) :
    escLevel D F y p - escLevel D F y p' ≤ D.1 (p, p') := by
  obtain ⟨P, hP0, hP1, hPd, -, -⟩ := exists_geodesicMap D hL p' p
  set L := D.1 (p', p) with hLdef
  have hL0 : 0 ≤ L := D.nonneg p' p
  have hm : ∀ s ∈ Icc 0 L, D.1 (y, p) - L ≤ D.1 (y, P s) := by
    intro s hs
    have h1 := D.apply_triangle y (P s) p
    have h2 : D.1 (P s, p) = L - s := by
      rw [← hP1, hPd s hs L ⟨hL0, le_rfl⟩, abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  have h := min_le_escLevel_of_path D F y P hL0 hm
  rw [hP0, hP1] at h
  have he := escLevel_le_metric D F y p
  rw [D.apply_comm p p']
  have : escLevel D F y p - L ≤ min (D.1 (y, p) - L) (escLevel D F y p) :=
    le_min (by linarith) (by linarith)
  linarith

/-- **E4**: `|e^F_y(p) − e^F_y(p')| ≤ D(p, p')`. -/
theorem abs_escLevel_sub_le (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d)) (y p p' : Rd d) :
    |escLevel D F y p - escLevel D F y p'| ≤ D.1 (p, p') := by
  rw [abs_sub_le_iff]
  refine ⟨escLevel_sub_le hL F y p p', ?_⟩
  rw [D.apply_comm]
  exact escLevel_sub_le hL F y p' p

/-- `lev_y ≥ lev_{y'} − D(y, y')`. -/
theorem lev_sub_le (y y' : Rd d) (γ : C(ℝ, Rd d)) : lev D y' γ - D.1 (y, y') ≤ lev D y γ := by
  refine le_lev D fun t ht => ?_
  have h1 := lev_le D (y := y') (γ := γ) ht
  have h2 := D.apply_triangle y' y (γ t)
  rw [D.apply_comm y' y] at h2
  linarith

/-- **E4** (in the centre): `e^F_{y'}(p) − e^F_y(p) ≤ D(y, y')`. -/
theorem escLevel_sub_le_center (F : Filter (Rd d)) (y y' p : Rd d) :
    escLevel D F y' p - escLevel D F y p ≤ D.1 (y, y') := by
  have hb : escLevel D F y' p ≤ escLevel D F y p + D.1 (y, y') :=
    escLevel_le_of_forall D (add_nonneg (escLevel_nonneg D F y p) (D.nonneg y y')) fun γ hγ => by
      have := lev_sub_le (D := D) y y' γ
      have := lev_le_escLevel D (y := y) hγ
      linarith
  linarith

/-- **E4** (in the centre): `|e^F_y(p) − e^F_{y'}(p)| ≤ D(y, y')`. -/
theorem abs_escLevel_sub_le_center (F : Filter (Rd d)) (y y' p : Rd d) :
    |escLevel D F y p - escLevel D F y' p| ≤ D.1 (y, y') := by
  rw [abs_sub_le_iff]
  refine ⟨?_, escLevel_sub_le_center F y y' p⟩
  rw [D.apply_comm]
  exact escLevel_sub_le_center F y' y p

/-- **E4**: `|e^F_y(p) − e^F_{y'}(p')| ≤ D(y, y') + D(p, p')`. -/
theorem abs_escLevel_sub_le_both (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d))
    (y y' p p' : Rd d) :
    |escLevel D F y p - escLevel D F y' p'| ≤ D.1 (y, y') + D.1 (p, p') := by
  have h1 := abs_escLevel_sub_le_center (D := D) F y y' p
  have h2 := abs_escLevel_sub_le hL F y' p p'
  calc |escLevel D F y p - escLevel D F y' p'|
      = |(escLevel D F y p - escLevel D F y' p) + (escLevel D F y' p - escLevel D F y' p')| := by ring_nf
    _ ≤ |escLevel D F y p - escLevel D F y' p| + |escLevel D F y' p - escLevel D F y' p'| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- **E4**: `(y, p) ↦ e^F_y(p)` is continuous on `E × E` (Euclidean topology). -/
theorem continuous_escLevel_prod (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d)) :
    Continuous fun q : Rd d × Rd d => escLevel D F q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hg : Continuous fun q' : Rd d × Rd d => D.1 (q'.1, q.1) + D.1 (q'.2, q.2) :=
    ((continuous_metric_right D q.1).comp continuous_fst).add ((continuous_metric_right D q.2).comp continuous_snd)
  have hg0 : Tendsto (fun q' : Rd d × Rd d => D.1 (q'.1, q.1) + D.1 (q'.2, q.2)) (𝓝 q) (𝓝 0) := by
    have := hg.tendsto q
    simpa [D.apply_self] using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun q' => ?_) hg0
  rw [Real.dist_eq]
  exact abs_escLevel_sub_le_both hL F q'.1 q.1 q'.2 q.2

/-- **E4**: `p ↦ e^F_y(p)` is continuous. -/
theorem continuous_escLevel (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d)) (y : Rd d) :
    Continuous (escLevel D F y) :=
  (continuous_escLevel_prod hL F).comp (continuous_const.prodMk continuous_id)

/-- **E4, corollary**: along a curve `π` on `[a, b]`, `e^F_y(π b) − e^F_y(π a) ≤ len_D(π; [a, b])` (paths between levels
`v < w` pay at least `w − v`). -/
theorem escLevel_sub_le_len (hL : D.IsLength) [ProperSpace D.Space] (F : Filter (Rd d)) (y : Rd d)
    (π : ℝ → Rd d) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (escLevel D F y (π b) - escLevel D F y (π a)) ≤ D.len π a b := by
  refine le_trans ?_ (D.ofReal_le_len π hab)
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_escLevel_sub_le hL F y (π b) (π a)
  rw [D.apply_comm] at this
  exact (le_abs_self _).trans this

/-! ### E5: local constancy -/

variable (D)

/-- **E5 (local constancy)**: if `e^F_y(p) < D(y, p)` then `e^F_y ≡ e^F_y(p)` near `p`. -/
theorem eventually_escLevel_eq {F : Filter (Rd d)} {y p : Rd d} (hlt : escLevel D F y p < D.1 (y, p)) :
    ∀ᶠ q in 𝓝 p, escLevel D F y q = escLevel D F y p := by
  set c := escLevel D F y p with hc
  set ε := (D.1 (y, p) - c) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hopen : IsOpen {z | c + ε < D.1 (y, z)} := isOpen_lt continuous_const (continuous_metric_left D y)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen p (by show c + ε < D.1 (y, p); rw [hε]; linarith)
  filter_upwards [Metric.ball_mem_nhds p hρ] with q hq
  have hseg : ∀ x ∈ Metric.ball p ρ, ∀ z ∈ Metric.ball p ρ, ∀ s ∈ Icc (0 : ℝ) 1,
      c + ε < D.1 (y, x + s • (z - x)) := fun x hx z hz s hs =>
    hball ((convex_ball p ρ).add_smul_sub_mem hx hz hs)
  -- forward segment from `q` to `p`
  let π₁ : C(ℝ, Rd d) := ⟨fun s => q + s • (p - q), by fun_prop⟩
  have h₁ := min_le_escLevel_of_path D F y π₁ zero_le_one (m := c + ε)
    (fun s hs => (hseg q hq p (Metric.mem_ball_self hρ) s hs).le)
  have hπ₁0 : π₁ 0 = q := by simp [π₁]
  have hπ₁1 : π₁ 1 = p := by simp [π₁]
  rw [hπ₁0, hπ₁1, ← hc] at h₁
  -- backward segment from `p` to `q`
  let π₂ : C(ℝ, Rd d) := ⟨fun s => p + s • (q - p), by fun_prop⟩
  have h₂ := min_le_escLevel_of_path D F y π₂ zero_le_one (m := c + ε)
    (fun s hs => (hseg p (Metric.mem_ball_self hρ) q hq s hs).le)
  have hπ₂0 : π₂ 0 = p := by simp [π₂]
  have hπ₂1 : π₂ 1 = q := by simp [π₂]
  rw [hπ₂0, hπ₂1, ← hc] at h₂
  have hge : c ≤ escLevel D F y q := by
    rw [min_eq_right (by linarith)] at h₁
    exact h₁
  refine le_antisymm ?_ hge
  by_contra hgt
  push Not at hgt
  have : c < min (c + ε) (escLevel D F y q) := lt_min (by linarith) hgt
  linarith

/-! ### E6: descent along geodesics -/

/-- **E6 (descent)**: if every point of `π` on `[0, a]` is at least as far from `y` as `π a`, then
`e^F_y(π a) ≤ e^F_y(π 0)`. -/
theorem escLevel_le_of_descent (F : Filter (Rd d)) (y : Rd d) (π : C(ℝ, Rd d)) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ s ∈ Icc 0 a, D.1 (y, π a) ≤ D.1 (y, π s)) : escLevel D F y (π a) ≤ escLevel D F y (π 0) := by
  have h := min_le_escLevel_of_path D F y π ha hm
  rwa [min_eq_right (escLevel_le_metric D F y (π a))] at h

variable {D}

/-- **E6**: a geodesic from `p` to the centre `y` along which `e^F_y` decreases from `e^F_y(p)`, for every filter `F`. -/
theorem exists_geodesicMap_descent (hL : D.IsLength) [ProperSpace D.Space] (p y : Rd d) :
    ∃ P : C(ℝ, Rd d), P 0 = p ∧ P (D.1 (p, y)) = y ∧
      (∀ s ∈ Icc 0 (D.1 (p, y)), D.1 (y, P s) = D.1 (p, y) - s) ∧
      (∀ s t, D.1 (P s, P t) ≤ |t - s|) ∧
      ∀ F : Filter (Rd d), ∀ s ∈ Icc 0 (D.1 (p, y)), escLevel D F y (P s) ≤ escLevel D F y p := by
  obtain ⟨P, hP0, hP1, hPd, hPlip, -⟩ := exists_geodesicMap D hL p y
  set L := D.1 (p, y) with hLdef
  have hL0 : 0 ≤ L := D.nonneg p y
  have hdy : ∀ s ∈ Icc 0 L, D.1 (y, P s) = L - s := by
    intro s hs
    rw [← hP1, hPd L ⟨hL0, le_rfl⟩ s hs, abs_of_nonpos (by linarith [hs.2])]
    ring
  refine ⟨P, hP0, hP1, hdy, hPlip, fun F s hs => ?_⟩
  have h := escLevel_le_of_descent D F y P hs.1 (fun s' hs' => by
    rw [hdy s hs, hdy s' ⟨hs'.1, hs'.2.trans hs.2⟩]
    linarith [hs'.2])
  rwa [hP0] at h

/-! ### E7(e): comparison of metrics -/

/-- Pointwise comparison of `lev`: `c D ≤ D'` gives `c lev^D ≤ lev^{D'}`. -/
theorem mul_lev_le {D D' : ContMetric d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x z, c * D.1 (x, z) ≤ D'.1 (x, z))
    (y : Rd d) (γ : C(ℝ, Rd d)) : c * lev D y γ ≤ lev D' y γ :=
  le_lev D' fun t ht => (mul_le_mul_of_nonneg_left (lev_le D ht) hc).trans (h y (γ t))

/-- **E7(e)**: if `c D ≤ D'` (`c ≥ 0`) then `c e^{F,D}_y ≤ e^{F,D'}_y`. -/
theorem escLevel_mul_le {D D' : ContMetric d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x z, c * D.1 (x, z) ≤ D'.1 (x, z))
    (F : Filter (Rd d)) (y p : Rd d) : c * escLevel D F y p ≤ escLevel D' F y p := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · rw [← hc0, zero_mul]
    exact escLevel_nonneg D' F y p
  rw [← le_div_iff₀' hcpos]
  refine escLevel_le_of_forall D (div_nonneg (escLevel_nonneg D' F y p) hcpos.le) fun γ hγ => ?_
  rw [le_div_iff₀' hcpos]
  exact (mul_lev_le hc h y γ).trans (lev_le_escLevel D' hγ)

/-- **E7(e)**: if `D' ≤ C D` (`C ≥ 0`) then `e^{F,D'}_y ≤ C e^{F,D}_y`. -/
theorem escLevel_le_mul {D D' : ContMetric d} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x z, D'.1 (x, z) ≤ C * D.1 (x, z))
    (F : Filter (Rd d)) (y p : Rd d) : escLevel D' F y p ≤ C * escLevel D F y p := by
  refine escLevel_le_of_forall D' (mul_nonneg hC (escLevel_nonneg D F y p)) fun γ hγ => ?_
  have h1 : lev D' y γ ≤ C * lev D y γ := by
    have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.2 le_rfl⟩⟩
    rw [lev, lev, Real.mul_iInf_of_nonneg hC]
    exact ciInf_mono (bddBelow_range_metric D' y γ) fun t => h y (γ t)
  exact h1.trans (mul_le_mul_of_nonneg_left (lev_le_escLevel D hγ) hC)

/-- **E7(e)**: `e^{F, λD}_y = λ e^{F,D}_y` for `λ > 0`. -/
theorem escLevel_smul {c : ℝ} (hc : 0 < c) (D : ContMetric d) (F : Filter (Rd d)) (y p : Rd d) :
    escLevel (D.smul c hc) F y p = c * escLevel D F y p :=
  le_antisymm (escLevel_le_mul hc.le (fun x z => (ContMetric.smul_apply c hc D (x, z)).le) F y p)
    (escLevel_mul_le hc.le (fun x z => (ContMetric.smul_apply c hc D (x, z)).ge) F y p)

end ConformalDimension.Hull
