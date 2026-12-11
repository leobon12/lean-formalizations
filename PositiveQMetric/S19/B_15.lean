import PositiveQMetric.S19.B_Inputs
import PositiveQMetric.S17.Comparison
import PositiveQMetric.Appendix.A78
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-!
# SV-19.15: actual shell connectors (pathwise part of Lemma 13.36, (13.33))

Lemma 13.36, paper pp. 87–88, text lines 4623–4656, proof paragraph two:
"Anchor that crossing arm and connect all mesh anchors by finite rational
internal E-paths in similarly buffered small boxes. This one connected network
gives (13.33). All images stay in the hollow shell, including at corners."

This file proves the deterministic assembly on one outcome. The shell
geometry of SV-19.13 (subarm crossing of one patch annulus, buffers and edge
boxes inside the open shell, a connected anchor graph) and the anchored
all-arm bound of SV-19.14 enter as explicit hypotheses with the blueprint's
wording. Arms of the competitor `D` become `E`-arms through the deterministic
comparison `E ≤ C D` (U8): a `D`-continuous arm is `E`-continuous and
`len_E ≤ C len_D` by partition sums. The connector between the selected
contacts is an *actual* `E`-path in the shell, extracted from the internal
infimum with the strict reserve supplied by the arm charge: the anchors are
attached with coefficient `θ` and `2 θ C ≤ ε`, so positive finite arm length
leaves room for a strict inequality. No `D`-length of an `E`-path and no
competitor upper moment is used.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S19

variable {X κ : Type*}

/-- Internal distance in `S` between the endpoints of an actual path in `S`. -/
theorem internal_le_of_path (E : ExtMetric X) {S : Set X} {x y : S} {γ : ℝ → X}
    {c₀ c₁ : ℝ} (hγ : E.IsCurve γ c₀ c₁) (h0 : γ c₀ = x) (h1 : γ c₁ = y)
    (hS : MapsTo γ (Icc c₀ c₁) S) :
    E.internal S (x, y) ≤ E.len γ c₀ c₁ := by
  have h := E.internal_le_len S hγ hS
  have hx : (⟨γ c₀, hS (left_mem_Icc.mpr hγ.1)⟩ : S) = x := Subtype.ext h0
  have hy : (⟨γ c₁, hS (right_mem_Icc.mpr hγ.1)⟩ : S) = y := Subtype.ext h1
  rwa [hx, hy] at h

/-- Strict reserve over the internal infimum gives an actual path. -/
theorem exists_path_of_internal_lt (E : ExtMetric X) {S : Set X} {x y : S}
    {c : ℝ≥0∞} (h : E.internal S (x, y) < c) :
    ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧ γ c₀ = x ∧ γ c₁ = y ∧
      MapsTo γ (Icc c₀ c₁) S ∧ E.len γ c₀ c₁ ≤ c := by
  rw [E.internal_eq_iInf_len] at h
  simp only [iInf_lt_iff, exists_prop] at h
  obtain ⟨P, a, b, hP, hS, h0, h1, hlen⟩ := h
  exact ⟨P, a, b, hP, h0, h1, hS, hlen.le⟩

/-- Internal distance along a walk of the anchor graph is at most the sum of
the edge budgets met by the walk. -/
theorem internal_le_walk_sum (E : ExtMetric X) (S : Set X) (G : SimpleGraph κ)
    (u : κ → X) (b : Sym2 κ → ℝ≥0∞)
    (hedge : ∀ v w, G.Adj v w → ∃ (hv : u v ∈ S) (hw : u w ∈ S),
      E.internal S (⟨u v, hv⟩, ⟨u w, hw⟩) ≤ b s(v, w)) :
    ∀ {v w : κ} (p : G.Walk v w) (hv : u v ∈ S) (hw : u w ∈ S),
      E.internal S (⟨u v, hv⟩, ⟨u w, hw⟩) ≤ (p.edges.map b).sum := by
  intro v w p
  induction p with
  | nil => intro hv hw; simp
  | @cons a c e hadj p ih =>
    intro ha he
    obtain ⟨_, hc, h1⟩ := hedge a c hadj
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (E.internal_triangle S ⟨u a, ha⟩ ⟨u c, hc⟩ ⟨u e, he⟩).trans
      (add_le_add h1 (ih hc he))

/-- In a connected anchor graph, any two anchors are joined at internal cost
at most the total of all edge budgets: a simple path uses each edge once. -/
theorem internal_le_edgeSum [DecidableEq κ] (E : ExtMetric X) (S : Set X)
    (G : SimpleGraph κ) (u : κ → X) (b : Sym2 κ → ℝ≥0∞) (Ed : Finset (Sym2 κ))
    (hEd : ∀ v w, G.Adj v w → s(v, w) ∈ Ed)
    (hedge : ∀ v w, G.Adj v w → ∃ (hv : u v ∈ S) (hw : u w ∈ S),
      E.internal S (⟨u v, hv⟩, ⟨u w, hw⟩) ≤ b s(v, w))
    {v w : κ} (hvw : G.Reachable v w) (hv : u v ∈ S) (hw : u w ∈ S) :
    E.internal S (⟨u v, hv⟩, ⟨u w, hw⟩) ≤ ∑ e ∈ Ed, b e := by
  obtain ⟨p⟩ := hvw
  let q := p.toPath
  have h1 := internal_le_walk_sum E S G u b hedge (q : G.Walk v w) hv hw
  have hnd : (q : G.Walk v w).edges.Nodup := q.2.edges_nodup
  rw [← List.sum_toFinset b hnd] at h1
  refine h1.trans (Finset.sum_le_sum_of_subset ?_)
  intro e he
  rw [List.mem_toFinset] at he
  have hset := SimpleGraph.Walk.edges_subset_edgeSet _ he
  induction e using Sym2.ind with
  | h x y => exact hEd x y hset

/-- A subarm of a `D`-arm of finite `D`-length is an `E`-arm whose `E`-length
is at most `C` times the `D`-length of the whole arm. -/
theorem subarm_E_bound (D E : ExtMetric X) {C : ℝ}
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) {A : ℝ → X}
    {a b a' b' : ℝ} (hA : D.IsCurve A a b) (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
    E.IsCurve A a' b' ∧ E.len A a' b' ≤ ENNReal.ofReal C * D.len A a b := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨⟨hab, ?_⟩, ?_⟩
  · exact (ExtMetric.lipschitz_identity_of_dist_le (k := C.toNNReal) hED).continuous.comp_continuousOn
      (hA.2.mono hsub)
  · refine (ExtMetric.len_le_mul_of_dist_le hED A a' b').trans ?_
    gcongr
    calc D.len A a' b' ≤ D.len A a a' + D.len A a' b' + D.len A b' b := by
          exact le_add_self.trans le_self_add
      _ = D.len A a b := by
          rw [D.len_add A ha hab, D.len_add A (ha.trans hab) hb]

/-- **SV-19.15, pathwise assembly (one outcome, one shell).** Hypotheses:
SV-19.13's geometry (`hsub`: every crossing arm of the closed shell contains
a subarm crossing one patch annulus; buffers inside the open shell `S`; a
connected anchor graph whose edges admit actual `E`-routes inside `S` with
budgets `b`), SV-19.14's anchored all-arm bound with patch budget `m v`
(`= s_v (M_v + 1)`), and U8 (`E ≤ C D`). Conclusion (13.33): every two
finite `D`-arms crossing the shell have selected actual contacts joined by an
actual `E`-path in `S` of cost at most
`ε (len_D A⁻ + len_D A⁺) + 2 (Σ_v m v + Σ_e b e)`. -/
theorem shell_connector_of_network [DecidableEq κ] (D E : ExtMetric X)
    {C θ ε : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ) (hε : 0 < ε) (hθC : 2 * (θ * C) ≤ ε)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (S : Set X) (IsArm : (ℝ → X) → ℝ → ℝ → Prop)
    (harm : ∀ A a b, IsArm A a b → A a ≠ A b)
    (V : Finset κ) (u : κ → X) (buf : κ → Set X) (hbuf : ∀ v ∈ V, buf v ⊆ S)
    (PatchArm : κ → (ℝ → X) → ℝ → ℝ → Prop)
    (hsub : ∀ A a b, IsArm A a b → ∃ v ∈ V, ∃ a' b' : ℝ,
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ PatchArm v A a' b')
    (m : κ → ℝ≥0∞)
    (hanchor : ∀ v ∈ V, ∀ (A : ℝ → X) (a b : ℝ), PatchArm v A a b →
      E.IsCurve A a b → E.len A a b < ∞ →
      ∃ t ∈ Icc a b, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧ γ c₀ = A t ∧
        γ c₁ = u v ∧ MapsTo γ (Icc c₀ c₁) (buf v) ∧
        E.len γ c₀ c₁ ≤ ENNReal.ofReal θ * E.len A a b + m v)
    (G : SimpleGraph κ) (Ed : Finset (Sym2 κ)) (b : Sym2 κ → ℝ≥0∞)
    (hEd : ∀ v w, G.Adj v w → s(v, w) ∈ Ed)
    (hconn : ∀ v ∈ V, ∀ w ∈ V, G.Reachable v w)
    (hedge : ∀ v w, G.Adj v w → ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧
      γ c₀ = u v ∧ γ c₁ = u w ∧ MapsTo γ (Icc c₀ c₁) S ∧ E.len γ c₀ c₁ ≤ b s(v, w))
    (hfin : (∑ v ∈ V, m v) + ∑ e ∈ Ed, b e < ∞)
    (Am Ap : ℝ → X) (am bm ap bp : ℝ) (hAm : IsArm Am am bm) (hAp : IsArm Ap ap bp)
    (hDm : D.IsCurve Am am bm) (hDp : D.IsCurve Ap ap bp)
    (hLm : D.len Am am bm < ∞) (hLp : D.len Ap ap bp < ∞) :
    ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧
      γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) S ∧
      E.len γ c₀ c₁ ≤ ENNReal.ofReal ε * (D.len Am am bm + D.len Ap ap bp) +
        2 * ((∑ v ∈ V, m v) + ∑ e ∈ Ed, b e) := by
  -- attach each arm to its patch anchor
  have attach : ∀ (A : ℝ → X) (a₀ b₀ : ℝ), IsArm A a₀ b₀ → D.IsCurve A a₀ b₀ →
      D.len A a₀ b₀ < ∞ → ∃ v ∈ V, ∃ t ∈ Icc a₀ b₀, ∃ (hx : A t ∈ S) (hu : u v ∈ S),
        E.internal S (⟨A t, hx⟩, ⟨u v, hu⟩) ≤
          ENNReal.ofReal θ * (ENNReal.ofReal C * D.len A a₀ b₀) + m v := by
    intro A a₀ b₀ hA hDA hLA
    obtain ⟨v, hv, a', b', ha', hab', hb', hpatch⟩ := hsub A a₀ b₀ hA
    obtain ⟨hEA, hlen⟩ := subarm_E_bound D E hED hDA ha' hab' hb'
    have hfinE : E.len A a' b' < ∞ :=
      hlen.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLA)
    obtain ⟨t, ht, γ, c₀, c₁, hγ, h0, h1, hmaps, hγlen⟩ :=
      hanchor v hv A a' b' hpatch hEA hfinE
    have hmS : MapsTo γ (Icc c₀ c₁) S := hmaps.mono_right (hbuf v hv)
    have hx : A t ∈ S := h0 ▸ hmS (left_mem_Icc.mpr hγ.1)
    have hu : u v ∈ S := h1 ▸ hmS (right_mem_Icc.mpr hγ.1)
    refine ⟨v, hv, t, Icc_subset_Icc ha' hb' ht, hx, hu, ?_⟩
    refine (internal_le_of_path E hγ h0 h1 hmS).trans (hγlen.trans ?_)
    gcongr
  obtain ⟨vm, hvm, tm, htm, hxm, hum, hcm⟩ := attach Am am bm hAm hDm hLm
  obtain ⟨vp, hvp, tp, htp, hxp, hup, hcp⟩ := attach Ap ap bp hAp hDp hLp
  have hedge' : ∀ v w, G.Adj v w → ∃ (hv : u v ∈ S) (hw : u w ∈ S),
      E.internal S (⟨u v, hv⟩, ⟨u w, hw⟩) ≤ b s(v, w) := by
    intro v w hvw
    obtain ⟨γ, c₀, c₁, hγ, h0, h1, hmS, hlen⟩ := hedge v w hvw
    have hv : u v ∈ S := h0 ▸ hmS (left_mem_Icc.mpr hγ.1)
    have hw : u w ∈ S := h1 ▸ hmS (right_mem_Icc.mpr hγ.1)
    exact ⟨hv, hw, (internal_le_of_path E hγ h0 h1 hmS).trans hlen⟩
  have hnet := internal_le_edgeSum E S G u b Ed hEd hedge' (hconn vm hvm vp hvp) hum hup
  set Lm := D.len Am am bm
  set Lp := D.len Ap ap bp
  set Sm := ∑ v ∈ V, m v
  set Sb := ∑ e ∈ Ed, b e
  have hmvm : m vm ≤ Sm := Finset.single_le_sum (fun _ _ => bot_le) hvm
  have hmvp : m vp ≤ Sm := Finset.single_le_sum (fun _ _ => bot_le) hvp
  -- the three legs
  have htot : E.internal S (⟨Am tm, hxm⟩, ⟨Ap tp, hxp⟩) ≤
      ENNReal.ofReal (θ * C) * (Lm + Lp) + (m vm + m vp + Sb) := by
    have hcp' : E.internal S (⟨u vp, hup⟩, ⟨Ap tp, hxp⟩) ≤
        ENNReal.ofReal θ * (ENNReal.ofReal C * Lp) + m vp := by
      rw [E.internal_comm]; exact hcp
    calc E.internal S (⟨Am tm, hxm⟩, ⟨Ap tp, hxp⟩)
        ≤ E.internal S (⟨Am tm, hxm⟩, ⟨u vm, hum⟩) +
            E.internal S (⟨u vm, hum⟩, ⟨Ap tp, hxp⟩) := E.internal_triangle S _ _ _
      _ ≤ E.internal S (⟨Am tm, hxm⟩, ⟨u vm, hum⟩) +
            (E.internal S (⟨u vm, hum⟩, ⟨u vp, hup⟩) +
              E.internal S (⟨u vp, hup⟩, ⟨Ap tp, hxp⟩)) :=
          add_le_add le_rfl (E.internal_triangle S _ _ _)
      _ ≤ (ENNReal.ofReal θ * (ENNReal.ofReal C * Lm) + m vm) +
            (Sb + (ENNReal.ofReal θ * (ENNReal.ofReal C * Lp) + m vp)) := by
          gcongr
      _ = ENNReal.ofReal (θ * C) * (Lm + Lp) + (m vm + m vp + Sb) := by
          rw [ENNReal.ofReal_mul hθ]; ring
  -- strict reserve from the arm charge
  have hLpos : 0 < Lm := by
    have h1 := D.le_len Am hDm.1
    have h2 : 0 < D (Am am, Am bm) := by
      rw [pos_iff_ne_zero]; intro h0
      exact harm Am am bm hAm ((D.eq_zero_iff _ _).mp h0)
    exact h2.trans_le h1
  have hLfin : Lm + Lp ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨hLm, hLp⟩).ne
  have hLne : (Lm + Lp).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ne_of_gt (hLpos.trans_le le_self_add)) hLfin).ne'
  have hLpos' : 0 < (Lm + Lp).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hLne)
  have hstrict : ENNReal.ofReal (θ * C) * (Lm + Lp) < ENNReal.ofReal ε * (Lm + Lp) := by
    rw [← ENNReal.ofReal_toReal hLfin, ← ENNReal.ofReal_mul (mul_nonneg hθ hC.le),
      ← ENNReal.ofReal_mul hε.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hLpos')).mpr
    exact mul_lt_mul_of_pos_right (by linarith) hLpos'
  have hrest : m vm + m vp + Sb ≤ 2 * (Sm + Sb) := by
    calc m vm + m vp + Sb ≤ Sm + Sm + (Sb + Sb) := by gcongr; exact le_add_self
      _ = 2 * (Sm + Sb) := by ring
  have hrest_fin : m vm + m vp + Sb ≠ ∞ :=
    (hrest.trans_lt (ENNReal.mul_lt_top (by norm_num) hfin)).ne
  have hlt := (htot.trans_lt (ENNReal.add_lt_add_of_lt_of_le hrest_fin hstrict hrest))
  obtain ⟨γ, c₀, c₁, hγ, h0, h1, hmS, hlen⟩ := exists_path_of_internal_lt E hlt
  exact ⟨tm, htm, tp, htp, γ, c₀, c₁, hγ, h0, h1, hmS, hlen⟩

/-! ### Edge costs, the shell budget, measurability and the almost-sure statement -/

/-- A finite buffered edge distance plus one positive local unit of slack is
realized by an actual route; a box inside the shell keeps it in the shell. -/
theorem edge_route {E : ExtMetric X} {S K : Set X} (hK : K ⊆ S) {x y : X} (hx : x ∈ K)
    (hy : y ∈ K) {σ : ℝ≥0∞} (hσ : 0 < σ) (hfin : pairInternal E K x y < ∞) :
    ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ ∧ γ c₀ = x ∧ γ c₁ = y ∧
      MapsTo γ (Icc c₀ c₁) S ∧ E.len γ c₀ c₁ ≤ pairInternal E K x y + σ := by
  have heq : pairInternal E K x y = E.internal K (⟨x, hx⟩, ⟨y, hy⟩) := by
    simp only [pairInternal, hx, hy, and_self, dite_true]
  have hlt : E.internal K (⟨x, hx⟩, ⟨y, hy⟩) < pairInternal E K x y + σ := by
    rw [← heq]; exact ENNReal.lt_add_right hfin.ne hσ.ne'
  obtain ⟨γ, c₀, c₁, hγ, h0, h1, hmK, hlen⟩ := exists_path_of_internal_lt E hlt
  exact ⟨γ, c₀, c₁, hγ, h0, h1, hmK.mono_right hK, hlen⟩

/-- SV-19.15's explicit shell budget (blueprint: "twice the sum over all vertex
and edge normalized budgets multiplied by their local units; divide that
total by `s`"): `H = 2 Σ_i (s_i / s) cost_i`. -/
def shellBudget {ι : Type*} (nodes : Finset ι) (s : ℝ≥0∞) (unit cost : ι → ℝ≥0∞) :
    ℝ≥0∞ :=
  2 * ∑ i ∈ nodes, unit i / s * cost i

theorem mul_shellBudget {ι : Type*} (nodes : Finset ι) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hst : s ≠ ∞) (unit cost : ι → ℝ≥0∞) :
    s * shellBudget nodes s unit cost = 2 * ∑ i ∈ nodes, unit i * cost i := by
  unfold shellBudget
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ENNReal.mul_div_cancel hs0 hst]

/-- The shell budget is a.e.-measurable for any measure for which its units
and normalized costs are; no independence or global measurability is used. -/
theorem shellBudget_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (nodes : Finset ι) {s : Ω → ℝ≥0∞} {unit cost : ι → Ω → ℝ≥0∞}
    (hs : AEMeasurable s P) (hu : ∀ i ∈ nodes, AEMeasurable (unit i) P)
    (hc : ∀ i ∈ nodes, AEMeasurable (cost i) P) :
    AEMeasurable (fun ω => shellBudget nodes (s ω) (fun i => unit i ω) (fun i => cost i ω)) P := by
  unfold shellBudget
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum nodes fun i hi => ?_)
  simp_rw [div_eq_mul_inv]
  exact ((hu i hi).mul hs.inv).mul (hc i hi)

/-- **SV-19.15, completed measurability (the A.8 step).** A supremum over a
Polish code space of a jointly Borel cost is measurable for the completion of
every finite measure on the Polish parameter space: its strict superlevel sets
are projections of Borel sets. The intrinsic all-arm excess of SV-19.14 is of
this form, with the arm codes `C(unitInterval, X)` of `S14.ArmCode`. -/
theorem iSup_codes_nullMeasurable {S T : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] (F : S × T → ℝ≥0∞) (hF : Measurable F)
    (μ : Measure S) [IsFiniteMeasure μ] :
    NullMeasurable (fun s => ⨆ t, F (s, t)) μ := by
  show @Measurable (NullMeasurableSpace S μ) ℝ≥0∞ _ _ (fun s => ⨆ t, F (s, t))
  refine measurable_of_Ioi fun x => ?_
  have hset : (fun s => ⨆ t, F (s, t)) ⁻¹' Ioi x = Prod.fst '' (F ⁻¹' Ioi x) := by
    ext s
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff, mem_image, Prod.exists,
      exists_and_right, exists_eq_right]
  change NullMeasurableSet ((fun s : S => ⨆ t, F (s, t)) ⁻¹' Ioi x) μ
  rw [hset]
  exact ((Appendix.lemmaA8_borel_projection (hF measurableSet_Ioi)).2 μ inferInstance).1

/-- The completed-local form: composing with a measurable local coordinate
(for instance the restriction of the field to `U_data`, followed by the local
canonical reconstruction) gives an a.e.-measurable variable for the ambient
law, measurable for the completion of the local law. -/
theorem iSup_codes_comp_aemeasurable {Ω S T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    (P : Measure Ω) [IsFiniteMeasure P] (block : Ω → S) (hb : Measurable block)
    (F : S × T → ℝ≥0∞) (hF : Measurable F) :
    AEMeasurable (fun ω => ⨆ t, F (block ω, t)) P :=
  (iSup_codes_nullMeasurable F hF (P.map block)).aemeasurable.comp_measurable hb

/-- **SV-19.15 (13.33) for a fixed arm charge `ε`, all shells on one
full-probability event.** The shell budget has the blueprint's explicit form:
vertex budgets `M_v + 1` (SV-19.14's excess plus a unit of slack) and edge
budgets `I_e / s_e + 1` (the canonical buffered internal distance of the edge
divided by its own unit, plus slack), each weighted by its local unit over the
shell unit `s`. -/
theorem ae_shell_connectors [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric X) {C θ ε : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ)
    (hε : 0 < ε) (hθC : 2 * (θ * C) ≤ ε)
    (hED : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (S : ℕ → Set X) (IsArm : ℕ → (ℝ → X) → ℝ → ℝ → Prop)
    (harm : ∀ j A a b, IsArm j A a b → A a ≠ A b)
    (V : ℕ → Finset κ) (u : ℕ → κ → X) (buf : ℕ → κ → Set X)
    (hbuf : ∀ j, ∀ v ∈ V j, buf j v ⊆ S j)
    (PatchArm : ℕ → κ → (ℝ → X) → ℝ → ℝ → Prop)
    (hsub : ∀ j A a b, IsArm j A a b → ∃ v ∈ V j, ∃ a' b' : ℝ,
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ PatchArm j v A a' b')
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set X)
    (hEd : ∀ j v w, (G j).Adj v w → s(v, w) ∈ Ed j)
    (hconn : ∀ j, ∀ v ∈ V j, ∀ w ∈ V j, (G j).Reachable v w)
    (hbox : ∀ j v w, (G j).Adj v w →
      box j s(v, w) ⊆ S j ∧ u j v ∈ box j s(v, w) ∧ u j w ∈ box j s(v, w))
    (s : Ω → ℝ≥0∞) (hs : ∀ ω, s ω ≠ 0 ∧ s ω ≠ ∞)
    (sV : ℕ → κ → Ω → ℝ≥0∞) (hsV : ∀ j v ω, sV j v ω ≠ ∞)
    (sE : ℕ → Sym2 κ → Ω → ℝ≥0∞) (hsE : ∀ j e ω, 0 < sE j e ω ∧ sE j e ω ≠ ∞)
    (M : ℕ → κ → Ω → ℝ≥0∞)
    (hanchor : ∀ᵐ ω ∂P, ∀ j, ∀ v ∈ V j, ∀ (A : ℝ → X) (a b : ℝ), PatchArm j v A a b →
      (E ω).IsCurve A a b → (E ω).len A a b < ∞ →
      ∃ t ∈ Icc a b, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ), (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = A t ∧
        γ c₁ = u j v ∧ MapsTo γ (Icc c₀ c₁) (buf j v) ∧
        (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal θ * (E ω).len A a b + sV j v ω * (M j v ω + 1))
    (hfin : ∀ᵐ ω ∂P, ∀ j, (∀ v ∈ V j, M j v ω < ∞) ∧
      ∀ e ∈ Ed j, edgeInternal (E ω) (box j) (u j) e < ∞) :
    ∀ᵐ ω ∂P, ∀ (j : ℕ) (Am Ap : ℝ → X) (am bm ap bp : ℝ), IsArm j Am am bm →
      IsArm j Ap ap bp → (D ω).IsCurve Am am bm → (D ω).IsCurve Ap ap bp →
      (D ω).len Am am bm < ∞ → (D ω).len Ap ap bp < ∞ →
      ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → X) (c₀ c₁ : ℝ),
        (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) (S j) ∧
        (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal ε * ((D ω).len Am am bm + (D ω).len Ap ap bp) +
          s ω * shellBudget ((V j).disjSum (Ed j)) (s ω)
            (Sum.elim (fun v => sV j v ω) (fun e => sE j e ω))
            (Sum.elim (fun v => M j v ω + 1)
              (fun e => edgeInternal (E ω) (box j) (u j) e / sE j e ω + 1)) := by
  filter_upwards [hED, hanchor, hfin] with ω hEDω hanc hf
  intro j Am Ap am bm ap bp hAm hAp hDm hDp hLm hLp
  set b : Sym2 κ → ℝ≥0∞ := fun e => edgeInternal (E ω) (box j) (u j) e + sE j e ω
  have hbudget : s ω * shellBudget ((V j).disjSum (Ed j)) (s ω)
      (Sum.elim (fun v => sV j v ω) (fun e => sE j e ω))
      (Sum.elim (fun v => M j v ω + 1)
        (fun e => edgeInternal (E ω) (box j) (u j) e / sE j e ω + 1)) =
      2 * ((∑ v ∈ V j, sV j v ω * (M j v ω + 1)) + ∑ e ∈ Ed j, b e) := by
    rw [mul_shellBudget _ (hs ω).1 (hs ω).2, Finset.sum_disjSum]
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Sum.elim_inr, b]
    rw [mul_add, mul_one, ENNReal.mul_div_cancel (hsE j e ω).1.ne' (hsE j e ω).2]
  rw [hbudget]
  refine shell_connector_of_network (D ω) (E ω) hC hθ hε hθC hEDω (S j) (IsArm j)
    (harm j) (V j) (u j) (buf j) (hbuf j) (PatchArm j) (hsub j)
    (fun v => sV j v ω * (M j v ω + 1)) (hanc j) (G j) (Ed j) b (hEd j) (hconn j) ?_ ?_
    Am Ap am bm ap bp hAm hAp hDm hDp hLm hLp
  · intro v w hvw
    obtain ⟨hK, hv, hw⟩ := hbox j v w hvw
    have hI := (hf j).2 _ (hEd j v w hvw)
    exact edge_route hK hv hw (hsE j s(v, w) ω).1 hI
  · refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun v hv => ?_,
      ENNReal.sum_lt_top.mpr fun e he => ?_⟩
    · exact ENNReal.mul_lt_top (hsV j v ω).lt_top
        (ENNReal.add_lt_top.mpr ⟨(hf j).1 v hv, ENNReal.one_lt_top⟩)
    · exact ENNReal.add_lt_top.mpr ⟨(hf j).2 e he, (hsE j e ω).2.lt_top⟩

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.internal_le_edgeSum
#print axioms PositiveQMetric.S19.shell_connector_of_network
#print axioms PositiveQMetric.S19.iSup_codes_comp_aemeasurable
#print axioms PositiveQMetric.S19.shellBudget_aemeasurable
#print axioms PositiveQMetric.S19.ae_shell_connectors
