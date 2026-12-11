import PositiveQMetric.S20.FixedDataBridges
import PositiveQMetric.S20.Baseline
import PositiveQMetric.S20.S20ChainSpanCap
import PositiveQMetric.S20.S20ChainBracket
import PositiveQMetric.S08.BandGeometry

/-!
# S20-Chain, per sample: the fixed data of SV-20.16 and one fixed-depth contract

Proposition 13.42 (paper pp. 92–94, text lines 4859–4956), proof paragraphs SV-20.14–SV-20.20, at
one sample. The deterministic geometry of the proposition is fixed here once and for all (all
radii in sup norm `s20Rad`):

* the annular path buffer `U = {1 < r < 15/4}` and the working region `W = {r < 4}` (`s20W`);
* the tree region `H = {3/2 < r < 29/10}` (as `s08Band`, path connected for `d ≥ 2`), which
  contains the attachment band `{13/5 < r < 14/5}`; profile supports lie in
  `O = {3/2 < r < 29/10}` (paper 4885–4886);
* the baseline plateau `Kpl = {17/10 ≤ r ≤ 23/10}` inside `{8/5 < r < 12/5}`;
* the five crossing pairs (gap `53/20 ↦ 5/2`, collector `16/5 ↦ 3`, outer exit `17/5 ↦ 18/5`,
  inner exit `7/5 ↦ 6/5`, plateau `17/10 ↦ 23/10`); the collector `{r ≤ 3}`; the attachment
  radii `53/20 < 11/4`.

`s20ch_sample_contract`: on one sample carrying SV-20.15's quantiles, SV-20.14's inputs, the
protected-tree property of SV-20.10 (as `s20_ae_protected_trees` gives it) and `E ≤ C·D`, the fixed
data `S20FixedDataR` are built and `exists_fixed_depth_contractR` gives a pure profile with discount
below the baseline and the local chronological contract with budget `ε/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-! ### The fixed geometry -/

/-- The annular path buffer `U = {1 < r < 15/4}`. -/
def s20chU (d : ℕ) : Set (Space d) := {x | 1 < s20Rad x ∧ s20Rad x < 15 / 4}

/-- The profile region `O = {3/2 < r < 29/10}`. -/
def s20chO (d : ℕ) : Set (Space d) := {x | 3 / 2 < s20Rad x ∧ s20Rad x < 29 / 10}

/-- The open tree region `H = {3/2 < r < 29/10}` in coordinates. -/
def s20chH (d : ℕ) : Set (Space d) := s08Band (3 / 2) (29 / 10)

/-- The baseline plateau `{17/10 ≤ r ≤ 23/10}`. -/
def s20chKpl (d : ℕ) : Set (Space d) := {x | 17 / 10 ≤ s20Rad x ∧ s20Rad x ≤ 23 / 10}

/-- The open annulus `{8/5 < r < 12/5}` around the plateau, carrying the baseline. -/
def s20chUann (d : ℕ) : Set (Space d) := {x | 8 / 5 < s20Rad x ∧ s20Rad x < 12 / 5}

/-- Inner faces of the five crossing pairs. -/
def s20chIn (d : ℕ) : Fin 5 → Set (Space d) :=
  ![{x | s20Rad x = 53 / 20}, {x | s20Rad x = 16 / 5}, {x | s20Rad x = 17 / 5},
    {x | s20Rad x = 7 / 5}, {x | s20Rad x = 17 / 10}]

/-- Outer faces of the five crossing pairs. -/
def s20chOut (d : ℕ) : Fin 5 → Set (Space d) :=
  ![{x | s20Rad x = 5 / 2}, {x | s20Rad x = 3}, {x | s20Rad x = 18 / 5},
    {x | s20Rad x = 6 / 5}, {x | s20Rad x = 23 / 10}]

/-- The collector `{r ≤ 3}`. -/
def s20chColl (d : ℕ) : Set (Space d) := {x | s20Rad x ≤ 3}

theorem s20ch_in_compact (i : Fin 5) : IsCompact (s20chIn d i) := by
  fin_cases i <;> exact s20_isCompact_sphere _

theorem s20ch_out_compact (i : Fin 5) : IsCompact (s20chOut d i) := by
  fin_cases i <;> exact s20_isCompact_sphere _

theorem s20ch_inout_disjoint (i : Fin 5) : Disjoint (s20chIn d i) (s20chOut d i) := by
  fin_cases i <;> exact s20_sphere_disjoint (by norm_num)

theorem s20ch_isOpen_U : IsOpen (s20chU d) :=
  (isOpen_lt continuous_const (continuous_s20Rad d)).inter
    (isOpen_lt (continuous_s20Rad d) continuous_const)

theorem s20ch_isOpen_Uann : IsOpen (s20chUann d) :=
  (isOpen_lt continuous_const (continuous_s20Rad d)).inter
    (isOpen_lt (continuous_s20Rad d) continuous_const)

theorem s20ch_isCompact_Kpl : IsCompact (s20chKpl d) :=
  (s20_isCompact_radLe (23 / 10)).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_s20Rad d)).inter
      (isClosed_le (continuous_s20Rad d) continuous_const)) (fun _ hx => hx.2)

theorem s20ch_Kpl_sub_Uann : s20chKpl d ⊆ s20chUann d := fun x hx =>
  ⟨by have := hx.1; norm_num at this ⊢; linarith, by have := hx.2; norm_num at this ⊢; linarith⟩

theorem s20ch_isOpen_W : IsOpen (s20W d) := isOpen_lt (continuous_s20Rad d) continuous_const

theorem s20ch_isCompact_closure_W : IsCompact (closure (s20W d)) :=
  (s20_isCompact_radLe 4).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x (hx : s20Rad x < 4) => hx.le)
      (isClosed_le (continuous_s20Rad d) continuous_const))

theorem s20ch_U_sub_W : s20chU d ⊆ s20W d := fun x hx => by
  change s20Rad x < 4
  linarith [hx.2]

/-- Coordinates against the sup norm: below. -/
theorem s20ch_abs_le_rad (x : Space d) (i : Fin d) : |x i| ≤ s20Rad x := by
  have h := norm_le_pi_norm (WithLp.ofLp x) i
  rw [Real.norm_eq_abs] at h
  exact h

/-- Coordinates against the sup norm: the norm is attained up to any slack. -/
theorem s20ch_rad_lt_iff {x : Space d} {β : ℝ} (hβ : 0 < β) :
    s20Rad x < β ↔ ∀ i, |x i| < β := by
  unfold s20Rad
  rw [pi_norm_lt_iff hβ]
  simp only [Real.norm_eq_abs]

theorem s20ch_lt_rad_iff {x : Space d} {α : ℝ} (hα : 0 ≤ α) :
    α < s20Rad x ↔ ∃ i, α < |x i| := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : s20Rad x ≤ α := by
      unfold s20Rad
      rw [pi_norm_le_iff_of_nonneg hα]
      intro i
      rw [Real.norm_eq_abs]
      exact hne i
    linarith
  · rintro ⟨i, hi⟩
    exact hi.trans_le (s20ch_abs_le_rad x i)

theorem s20ch_mem_H_iff {x : Space d} :
    x ∈ s20chH d ↔ 3 / 2 < s20Rad x ∧ s20Rad x < 29 / 10 := by
  unfold s20chH s08Band
  rw [mem_ofPred_eq, s20ch_rad_lt_iff (by norm_num), s20ch_lt_rad_iff (by norm_num)]
  exact And.comm

theorem s20ch_H_eq_O : s20chH d = s20chO d := by
  ext x
  exact s20ch_mem_H_iff

theorem s20ch_isOpen_H : IsOpen (s20chH d) := isOpen_s08Band _ _

theorem s20ch_isConnected_H (hd : 2 ≤ d) : IsConnected (s20chH d) :=
  (isPathConnected_s08Band hd (by norm_num) (by norm_num)).isConnected

theorem s20ch_band_sub_H : attachmentBand d ⊆ s20chH d := fun x hx => by
  rw [s20ch_mem_H_iff]
  change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5 at hx
  constructor <;> linarith [hx.1, hx.2]

theorem s20ch_Uann_sub_H : s20chUann d ⊆ s20chH d := fun x hx => by
  rw [s20ch_mem_H_iff]
  constructor <;> linarith [hx.1, hx.2]

/-! ### The empty marked tree -/

/-- With no ports the tree may be taken empty: the marked-tree interface is then vacuous. -/
def s20chEmptyTree (E D : ExtMetric (Space d)) (U : Set (Space d)) (c₀ δ : ℝ) :
    S20MarkedTree E D U ∅ c₀ δ where
  dT := fun _ _ => 0
  ι := Empty
  fin := inferInstance
  u := fun i => i.elim
  v := fun i => i.elim
  Lu := fun i => i.elim
  Ru := fun i => i.elim
  Lv := fun i => i.elim
  Rv := fun i => i.elim
  aR := fun i => i.elim
  T_sub_U := empty_subset _
  routes := fun _ hx => hx.elim
  modulus := fun _ _ => ⟨1, one_pos, fun _ _ _ _ hx => hx.elim⟩
  u_mem := fun i => i.elim
  v_mem := fun i => i.elim
  v_in_Ru := fun i => i.elim
  Lu_sub_T := fun i => i.elim
  Rv_sub_T := fun i => i.elim
  Lv_sub_T := fun i => i.elim
  Ru_sub_T := fun i => i.elim
  Lu_sub_Lv := fun i => i.elim
  cut_mono_u := fun i => i.elim
  cut_mono_v := fun i => i.elim
  dT_nonneg := fun _ _ => le_rfl
  aR_pos := fun i => i.elim
  mark_len := fun i => i.elim
  mark_lower := fun i => i.elim
  unmarked := fun _ _ _ _ hx => hx.elim

/-! ### The protected-tree property of one sample -/

/-- The per-sample conclusion of `s20_ae_protected_trees` (Proposition 13.40). -/
def S20chTreeProp (E D : ExtMetric (Space d)) (c₀ : ℝ) : Prop :=
  ∀ (U : Set (Space d)), IsOpen U → IsConnected U →
    ∀ (ports : Finset (Space d)), (∀ x ∈ ports, x ∈ U ∧ E.Nonsingular x) →
    ∀ δ : ℝ, 0 < δ →
    ∃ T : Set (Space d),
      (∀ x ∈ ports, x ∈ T) ∧ IsCompact T ∧ T ⊆ U ∧
      (∃ LT : ℝ, S16CarrierRoutes E T (ENNReal.ofReal LT)) ∧
      (ports.Nonempty → ∀ x ∈ T, E.Nonsingular x) ∧
      ∀ V : Set (Space d), T ⊆ V → ∃ MT : S20MarkedTree E D V T c₀ δ,
      (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
      (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
      (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
      (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
    (∀ i, MT.Lu i ∪ MT.Ru i = T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = T)

/-- The tree data used by the depth assembly: a compact nonsingular tree in `H` through the menu,
with a finite route budget and a marked tree in the path buffer `U` with its side conditions. -/
def S20chTreeData (E D : ExtMetric (Space d)) (c₀ δ : ℝ) (menu : Set (Space d)) : Prop :=
  ∃ T : Set (Space d), menu ⊆ T ∧ IsCompact T ∧ T ⊆ s20chH d ∧
    (∃ LT : ℝ, 0 ≤ LT ∧ S16CarrierRoutes E T (ENNReal.ofReal LT)) ∧
    (∀ x ∈ T, E.Nonsingular x) ∧
    ∃ MT : S20MarkedTree E D (s20chU d) T c₀ δ,
      (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
      (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
      (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
      (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
      (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
      (∀ i, MT.Lu i ∪ MT.Ru i = T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = T)

theorem s20ch_H_sub_U : s20chH d ⊆ s20chU d := fun x hx => by
  rw [s20ch_mem_H_iff] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The tree data from the protected-tree property, for a finite nonsingular menu in the
attachment band (an empty menu gets the empty tree). -/
theorem s20ch_treeData (hd : 2 ≤ d) {E D : ExtMetric (Space d)} {c₀ : ℝ}
    (htree : S20chTreeProp E D c₀) {menu : Set (Space d)} (hfin : menu.Finite)
    (hband : menu ⊆ attachmentBand d) (hns : ∀ q ∈ menu, E.Nonsingular q) {δ : ℝ}
    (hδ : 0 < δ) : S20chTreeData E D c₀ δ menu := by
  classical
  by_cases hne : menu.Nonempty
  · set ports : Finset (Space d) := hfin.toFinset with hports
    have hp : ∀ x ∈ ports, x ∈ s20chH d ∧ E.Nonsingular x := fun x hx => by
      rw [hports, Set.Finite.mem_toFinset] at hx
      exact ⟨s20ch_band_sub_H (hband hx), hns x hx⟩
    obtain ⟨T, hpT, hTc, hTH, ⟨LT, hLT⟩, hTns, hMT⟩ :=
      htree (s20chH d) s20ch_isOpen_H (s20ch_isConnected_H hd) ports hp δ hδ
    have hpne : ports.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, by rw [hports, Set.Finite.mem_toFinset]; exact hx⟩
    obtain ⟨MT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      hMT (s20chU d) (hTH.trans s20ch_H_sub_U)
    refine ⟨T, fun x hx => hpT x (by rw [hports, Set.Finite.mem_toFinset]; exact hx), hTc, hTH,
      ⟨max LT 0, le_max_right _ _, ?_⟩, hTns hpne, MT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12⟩
    intro x hx y hy
    obtain ⟨Q, hQT, hQL⟩ := hLT x hx y hy
    exact ⟨Q, hQT, hQL.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  · have hmenu : menu = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅, hmenu.le, isCompact_empty, empty_subset _, ⟨0, le_rfl, fun x hx => hx.elim⟩,
      fun x hx => hx.elim, s20chEmptyTree E D (s20chU d) c₀ δ, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim⟩

/-! ### One sample: the fixed data and the fixed-depth contract -/

/-- **SV-20.14–SV-20.20 at one sample.** On a sample carrying SV-20.15's quantiles for the five
fixed crossing pairs and the thin-shell span cap (`S20LocalQuantilesR`), SV-20.14's inputs
(local intrinsic rational density and bounded-path germ access of `E`), the protected-tree
property of Proposition 13.40 at mark constant `c₀ < c_A`, and `E ≤ C·D`: the fixed data
`S20FixedDataR` are built with the deterministic baseline `w₀` and `exists_fixed_depth_contractR`
gives a pure profile supported in `O = {3/2 < r < 29/10}`, with discount below `w₀`, a positive
threshold and the local chronological contract in `U = {1 < r < 15/4}`, `W = {r < 4}` with
ratio `c_A` and budget `ε/2`. -/
theorem s20ch_sample_contract (hd : 3 ≤ d) (E D : LSCMetric (Space d)) (C : ℝ≥0)
    (hEC : ∀ x y, E.toExtMetric (x, y) ≤ C * D.toExtMetric (x, y))
    (hdens : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    {c₀ : ℝ} (htree : S20chTreeProp E.toExtMetric D.toExtMetric c₀)
    {shells ends : Set (Space d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {a₀ : ℝ} (ha₀ : 0 < a₀) {w₀ : Space d → ℝ} {G : Set (Space d)}
    (hw₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀) (hG : IsCompact G) (hGU : G ⊆ s20chUann d)
    (hw₀b : ∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1) (hw₀out : ∀ x ∉ G, w₀ x = 1)
    {lower : Fin 5 → ℝ} (hlow : ∀ i, 0 < lower i) {csh A : ℝ}
    (hq : S20LocalQuantilesR E.toExtMetric D.toExtMetric (s20chIn d) (s20chOut d) lower
      (s20chColl d) (s20W d) shells ends csh A)
    {ξ cA ε : ℝ} (hξ : 0 < ξ) (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hε : 0 < ε) :
    ∃ (f : S20.PureProfile (s20chO d)) (b : ℝ), 0 < b ∧ (∀ x, S20.discount ξ f.1 x ≤ w₀ x) ∧
      S20.LocalChronologicalContract E.toExtMetric D.toExtMetric (S20.discount ξ f.1) f.1
        (s20chU d) (s20W d) cA b (ε / 2) := by
  classical
  -- the menu (SV-20.14)
  set M : ℝ := (C : ℝ) * (A / a₀) with hMdef
  set η₀ : ℝ := cA * (a₀ * lower 0) / 4 with hη₀def
  have hη₀ : 0 < η₀ := by have := hlow 0; positivity
  obtain ⟨menu, hmfin, hmband, hmns, hmenu⟩ := s20_exists_menu_field E hdens hgerm M hη₀
    (r₀ := 53 / 20) (r₁ := 11 / 4) (by norm_num) (by norm_num) (by norm_num)
  -- the protected tree through the menu (SV-20.10)
  obtain ⟨T, hmT, hTc, hTH, ⟨LT, hLT0, hLT⟩, hTns, MT, hLuc, hRuc, hLvc, hRvc, hLuRu, hLvRv,
      hvLu, huv, hnearU, hnearV, hLuRuT, hLvRvT⟩ :=
    s20ch_treeData (by omega) htree hmfin hmband hmns (show 0 < ε / 4 by positivity)
  -- the baseline fields (SV-20.15)
  have hGUann : ∀ x ∈ G, 8 / 5 < s20Rad x ∧ s20Rad x < 12 / 5 := fun x hx => hGU hx
  have hshG : Disjoint shells G := Set.disjoint_left.mpr fun x hx hxG => by
    have h1 := (hsh hx).1
    have h2 := (hGUann x hxG).2
    linarith
  obtain ⟨hw₀supp, hw₀sh⟩ := s20_baseline_fields hG.isClosed hw₀out hshG
  have hHrad : ∀ x ∈ s20chH d, 3 / 2 < s20Rad x ∧ s20Rad x < 29 / 10 :=
    fun x hx => s20ch_mem_H_iff.mp hx
  let F : S20FixedDataR d :=
    { E := E.toExtMetric
      D := D.toExtMetric
      C := C
      hEC := hEC
      U := s20chU d
      T := T
      H := s20chH d
      band := attachmentBand d
      G := G
      menu := menu
      shells := shells
      ends := ends
      t₁ := 3 / 2
      t₂ := 29 / 10
      ρc := 3
      ρe := 16 / 5
      e₁ := 17 / 5
      e₂ := 18 / 5
      r₀ := 53 / 20
      r₁ := 11 / 4
      g₁ := 5 / 2
      i₁ := 6 / 5
      i₂ := 7 / 5
      a₀ := a₀
      agap := lower 0
      acoll := lower 1
      aout := lower 2
      ain := lower 3
      A := A
      M := M
      η₀ := η₀
      LT := LT
      csh := csh
      w₀ := w₀
      hGc := hG
      hGann := fun x hx => ⟨by linarith [(hGUann x hx).1], by linarith [(hGUann x hx).2]⟩
      hH := fun x hx => hHrad x hx
      hHo := s20ch_isOpen_H
      hTc := hTc
      hTH := hTH
      hns := hTns
      hbandU := fun x hx => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5 at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      hendsU := fun x hx => ⟨by linarith [(hends hx).1], (hends hx).2⟩
      hT := fun x hx => by
        change s20Rad x < 4
        linarith [(hHrad x (hTH hx)).2]
      hband := fun x h1 h2 => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5
        exact ⟨by linarith, by linarith⟩
      hbandW := fun x hx => by
        change (13 : ℝ) / 5 < s20Rad x ∧ s20Rad x < (14 : ℝ) / 5 at hx
        change s20Rad x < 4
        linarith [hx.2]
      hGr := fun x hx => by
        change s20Rad x ≤ 5 / 2
        linarith [(hGUann x hx).2]
      hU := fun x h1 h2 => ⟨by linarith, by linarith⟩
      hends := fun x hx => (hends hx).1
      hr := by norm_num
      ht₁₂ := by norm_num
      hi := by norm_num
      ha₀ := ha₀
      hw₀ := hw₀
      hw₀supp := hw₀supp
      hw₀b := hw₀b
      hw₀sh := hw₀sh
      hshH := Set.disjoint_left.mpr fun x hx hxH => by
        have h1 := (hsh hx).1
        have h2 := (hHrad x hxH).2
        linarith
      hshU := fun x hx => ⟨by linarith [(hsh hx).1], (hsh hx).2⟩
      hgap := fun x y hx hy => hq.crossing 0 x hx y hy
      hcoll := fun x y hx hy => hq.crossing 1 x hx y hy
      hout := fun x y hx hy => hq.crossing 2 x hx y hy
      hin := fun x y hx hy => hq.crossing 3 x hx y hy
      hspan := hq.spanCap
      hmenuT := hmT
      hmenu := hmenu
      hroutes := hLT }
  -- the remaining hypotheses of the depth assembly
  have hO : F.G ∪ F.H ⊆ s20chO d := by
    rw [← s20ch_H_eq_O]
    exact union_subset (hGU.trans s20ch_Uann_sub_H) le_rfl
  have hDlsc : LowerSemicontinuous (fun p : Space d × Space d => F.D p) := D.2.2
  have hbarrier : ∀ δ > 0, ∃ b > 0, ∀ x y, x ∈ F.U → y ∈ F.U →
      F.E (x, y) < ENNReal.ofReal b → dist x y < δ := by
    intro δ hδ
    obtain ⟨b, hb, hbar⟩ := E.compact_metric_controls_ambient (s20_isCompact_radLe (d := d) 4) hδ
    refine ⟨b, hb, fun x y hx hy hxy => hbar x ?_ y ?_ hxy⟩
    · change s20Rad x ≤ 4
      linarith [hx.2]
    · change s20Rad y ≤ 4
      linarith [hy.2]
  obtain ⟨amin, hamin, haR⟩ := (haveI := MT.fin; s20_exists_pos_lower MT.aR MT.aR_pos)
  have hcA0 : 0 < cA * (a₀ * lower 0) := by have := hlow 0; positivity
  obtain ⟨lam, f, -, -, hdisc, -, hthr, hcon⟩ := exists_fixed_depth_contractR F
    (germAccessInput_of_boundedPathGermAccess _ hgerm) hξ hO hDlsc MT hLuc hRuc hLvc hRvc
    hLuRu hLvRv hLuRuT hLvRvT hvLu huv hnearU hnearV hbarrier s20ch_U_sub_W
    (cA := cA) (T₀ := (LT + 1) / cA) (ε := ε / 2) (amin := amin) le_rfl hη₀.le hLT0 hcA hcsh
    (by positivity) (hlow 0) (hlow 1) (hlow 2) (hlow 3) hamin hc₀
    (by change 2 * η₀ < cA * (a₀ * lower 0); rw [hη₀def]; linarith)
    (by change LT < cA * ((LT + 1) / cA); rw [mul_div_cancel₀ _ hcA.ne']; linarith)
    (by linarith) haR
  exact ⟨f, _, hthr, fun x => (hdisc x).2, hcon⟩

end PositiveQMetric

#print axioms PositiveQMetric.s20ch_sample_contract
