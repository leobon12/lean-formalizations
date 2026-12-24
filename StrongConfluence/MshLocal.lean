import StrongConfluence.ScaLaw
import NonposCharge.Proofs.S14StrMet

/-!
# The density of the finite component: finite curves in every open set; `𝒞` is dense

* `HasPath E F`: there are two different points of `F` at finite distance in `F`; the same as a nonconstant curve of finite length in `F` (`hasPath_iff_arc`).
* `prob_hasPath`: for `D(h)` and the cube `cbox z r` its probability does not depend on `z`, `r > 0`; so it is `1`, since `𝒞` is not empty.
* **`as_hasPath`** (every nonempty open set), **`as_dense`** (`𝒞` is dense), for the field pinned by `ρ`; `ae_hasPath` for the field of a setup and any additive constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence.Nrm
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Msh

variable {d : ℕ}

/-- two different points of `F` at finite distance in `F` -/
def HasPath (E : ExtMetric (Space d)) (F : Set (Space d)) : Prop := ∃ x y, x ≠ y ∧ intDist E F x y < ∞

variable {E : ExtMetric (Space d)} {F F' : Set (Space d)}

theorem HasPath.mono (h : HasPath E F) (hF : F ⊆ F') : HasPath E F' := by
  obtain ⟨x, y, hxy, h⟩ := h
  exact ⟨x, y, hxy, (Tkt.intDist_anti hF x y).trans_lt h⟩

/-- **a nonconstant curve of finite length in `F`** -/
theorem hasPath_iff_arc : HasPath E F ↔ ∃ (P : ℝ → Space d) (L : ℝ), Tkt.IsArc E F P L ∧ P 0 ≠ P L := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    obtain ⟨P, L, hP, h0, h1, -⟩ := Tkt.exists_arc_lt h
    exact ⟨P, L, hP, by rwa [h0, h1]⟩
  · rintro ⟨P, L, hP, h⟩
    exact ⟨P 0, P L, h, (hP.intDist_le (left_mem_Icc.2 hP.nonneg) (right_mem_Icc.2 hP.nonneg)).trans_lt ENNReal.ofReal_lt_top⟩

theorem mem_finitePoints {x y : Space d} (hxy : y ≠ x) (h : intDist E F x y < ∞) : x ∈ finitePoints E := ⟨y, hxy, Tkt.le_intDist.trans_lt h⟩

theorem hasPath_affMet (c r : PosReal) (z : Space d) : HasPath (affMet c r z E) F ↔ HasPath E ((fun x => z + (r : ℝ) • x) '' F) := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  constructor
  · rintro ⟨x, y, hxy, h⟩
    rw [NonposCharge.Proofs.affMet_intDist] at h
    exact ⟨_, _, fun h1 => hxy ((NonposCharge.Proofs.affE r z).injective h1), lt_top_iff_ne_top.2 fun h1 => by
      change intDist E ((NonposCharge.Proofs.affE r z) '' F) (NonposCharge.Proofs.affE r z x) (NonposCharge.Proofs.affE r z y) = ∞ at h1
      rw [h1, ENNReal.mul_top hc] at h; exact lt_irrefl _ h⟩
  · rintro ⟨x, y, hxy, h⟩
    obtain ⟨x, rfl⟩ := (NonposCharge.Proofs.affE r z).surjective x
    obtain ⟨y, rfl⟩ := (NonposCharge.Proofs.affE r z).surjective y
    refine ⟨x, y, fun h1 => hxy (by rw [h1]), ?_⟩
    rw [NonposCharge.Proofs.affMet_intDist]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem image_cbox (z : Space d) {r : ℝ} (hr : 0 < r) (s : ℝ) : (fun x => z + r • x) '' cbox 0 s = cbox z (r * s) := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := (cbox_sim (z := z) (w := (0 : Space d)) (x := x) (s := s) hr).2 hx
    rwa [smul_zero, add_zero] at h
  · intro hx
    refine ⟨r⁻¹ • (x - z), ?_, by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
    refine (cbox_sim (z := z) (w := (0 : Space d)) (s := s) hr).1 ?_
    rwa [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The scaling for `HasPath`. -/
theorem hasPath_loc {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : Dist (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) (h : ScalingAt ξ q ρ D z r g) :
    HasPath (nrm ξ ρ D (loc g r z)).toExtMetric (cbox 0 1) ↔ HasPath (nrm ξ ρ D g).toExtMetric (cbox z r) := by
  have hu := unit_pos hr ξ q g z
  let c : PosReal := ⟨(Nrm.unit ξ q g r z)⁻¹, inv_pos.2 hu⟩
  have e : (nrm ξ ρ D (loc g r z)).toExtMetric = affMet c ⟨r, hr⟩ z (nrm ξ ρ D g).toExtMetric := ExtMetric.ext fun ⟨u, v⟩ => by
    rw [affMet_apply]
    change nrm ξ ρ D (loc g r z) (u, v) = ENNReal.ofReal (Nrm.unit ξ q g r z)⁻¹ * nrm ξ ρ D g (z + r • u, z + r • v)
    rw [h u v, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hu).le, inv_mul_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]
  rw [e, hasPath_affMet]
  change HasPath _ ((fun x => z + r • x) '' cbox 0 1) ↔ _
  rw [image_cbox z hr, mul_one]

/-! ### Measurability -/

/-- the codes with a pair of different points at finite distance -/
def codeSet (F : Closeds (Space d)) : Set (LSCOn F) := {f | ∃ p : F × F, p.1 ≠ p.2 ∧ f p < ∞}

theorem measurableSet_codeSet {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) : MeasurableSet (codeSet F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  have hK : ∀ n : ℕ, IsCompact {p : F × F | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} := fun n => (isClosed_le continuous_const continuous_dist).isCompact
  have e : codeSet F = ⋃ n : ℕ, {f : LSCOn F | ⨅ p ∈ {p : F × F | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}, f p < ∞} := by
    ext f
    simp only [codeSet, mem_iUnion, mem_ofPred_eq, iInf_lt_iff]
    constructor
    · rintro ⟨p, h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 h1)
      exact ⟨n, p, hn.le, h2⟩
    · rintro ⟨n, p, h1, h2⟩
      exact ⟨p, dist_pos.1 (lt_of_lt_of_le (by positivity) h1), h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_lt (Lem.measurable_infOn (hK n)) measurable_const

theorem lsc_code {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) : LowerSemicontinuous fun p : LSCMetric (Space d) × (F × F) => intDist p.1.toExtMetric F p.2.1 p.2.2 :=
  (NonposCharge.Proofs.lsc_internal_joint hF).comp (g := fun p : LSCMetric (Space d) × (F × F) => (p.1, ((p.2.1 : Space d), (p.2.2 : Space d)))) (by fun_prop)

theorem code_apply {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) (M : LSCMetric (Space d)) (x : F × F) : Lem.code F M.toExtMetric x = intDist M.toExtMetric F x.1 x.2 :=
  epiOn_apply ((lsc_code hF).comp (g := fun x : F × F => (M, x)) (by fun_prop)) x

theorem measurable_code {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) : Measurable fun M : LSCMetric (Space d) => Lem.code F M.toExtMetric := by
  refine Lem.measurable_of_lsc ?_
  simp only [code_apply hF]; exact lsc_code hF

theorem mem_codeSet_iff {F : Closeds (Space d)} (h : ∀ x : F × F, Lem.code F E x = intDist E F x.1 x.2) : Lem.code F E ∈ codeSet F ↔ HasPath E F := by
  constructor
  · rintro ⟨p, h1, h2⟩; rw [h] at h2; exact ⟨p.1, p.2, fun h3 => h1 (Subtype.ext h3), h2⟩
  · rintro ⟨x, y, h1, h2⟩
    obtain ⟨hx, hy⟩ := NonposCharge.Proofs.Sys.mem_of_intDist_lt h2
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h3 => h1 (congrArg Subtype.val h3), by rw [h]; exact h2⟩

theorem measurableSet_hasPath (hF : IsCompact F) : MeasurableSet {M : LSCMetric (Space d) | HasPath M.toExtMetric F} := by
  let F' : Closeds (Space d) := ⟨F, hF.isClosed⟩
  have e : {M : LSCMetric (Space d) | HasPath M.toExtMetric F} = (fun M : LSCMetric (Space d) => Lem.code F' M.toExtMetric) ⁻¹' codeSet F' := Set.ext fun M => (mem_codeSet_iff (F := F') (code_apply hF M)).symm
  rw [e]; exact measurable_code (F := F') hF (measurableSet_codeSet hF)

/-! ### Probability one -/

/-- one realization: a curve of finite length in a large cube -/
theorem exists_hasPath {M : LSCMetric (Space d)} (h : Good M) : ∃ n : ℕ, HasPath M.toExtMetric (cbox 0 (n + 1)) := by
  obtain ⟨x, y, hxy, hx⟩ := h.component.nonempty
  rw [Sca.apply_eq_iInf h.regular, iInf_lt_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, HasPath.mono ⟨x, y, hxy.symm, hn⟩ ((closedBall_subset_cbox 0 _).trans (cbox_mono 0 (by linarith)))⟩

variable {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem prob_hasPath (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    P {ω | HasPath (nrm ξ ρ D (h ω)).toExtMetric (cbox z r)} = (law (rho0 d)).map (nrm ξ ρ D) {M | HasPath M.toExtMetric (cbox 0 1)} := by
  have h1 := aemeasurable_nrm_loc hD P h hh hr z
  rw [← map_nrm_loc hd hD P h hh hr z, Measure.map_apply_of_aemeasurable h1 (measurableSet_hasPath (isCompact_cbox 0 1))]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [(as_scaling (by omega) hD z hr).field (inv_scalingAt hr z) P h hh] with ω h2
  exact (hasPath_loc hr h2).symm

theorem ae_hasPath_cbox (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (z : Space d) :
    ∀ᵐ ω ∂P, HasPath (nrm ξ ρ D (h ω)).toExtMetric (cbox z r) := by
  have hm : ∀ (z : Space d) (r : ℝ), NullMeasurableSet {ω | HasPath (nrm ξ ρ D (h ω)).toExtMetric (cbox z r)} P := fun z r =>
    (aemeasurable_nrm_field hD P h hh).nullMeasurable (measurableSet_hasPath (isCompact_cbox z r))
  refine (prob_compl_eq_zero_iff₀ (hm z r)).2 ?_
  rw [prob_hasPath hd hD P h hh hr z]
  have hmono : Monotone fun n : ℕ => {ω | HasPath (nrm ξ ρ D (h ω)).toExtMetric (cbox 0 ((n : ℝ) + 1))} := fun m n hmn ω hω => by
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact HasPath.mono hω (cbox_mono 0 (by linarith))
  have h1 := hmono.measure_iUnion (μ := P)
  simp only [fun n : ℕ => prob_hasPath hd hD P h hh (r := (n : ℝ) + 1) (by positivity) 0, iSup_const] at h1
  rw [← h1, ← prob_compl_eq_zero_iff₀ (NullMeasurableSet.iUnion fun n => hm _ _)]
  refine ae_iff.1 (((as_good hD).field inv_good P h hh).mono fun ω h2 => ?_)
  exact mem_iUnion.2 (exists_hasPath h2)

theorem exists_ratBox {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ (v : Fin d → ℚ) (n : ℕ), cbox (HigherDimLFPP.ratPt v) (1 / ((n : ℝ) + 1)) ⊆ U := by
  obtain ⟨v, hv⟩ := HigherDimLFPP.denseRange_ratPt.exists_mem_open hU hne
  obtain ⟨ε, hε, hU'⟩ := Metric.isOpen_iff.1 hU _ hv
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < √d + 1))
  refine ⟨v, n, (cbox_subset_closedBall _ (by positivity)).trans ((Metric.closedBall_subset_ball ?_).trans hU')⟩
  have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < √d + 1)).1 hn
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

theorem inv_hasPath : Inv fun g => ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasPath (nrm ξ ρ D g).toExtMetric U :=
  inv_nrm (p := fun M => ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasPath M.toExtMetric U) fun M M' c hc h H U hU hne => by
    have e : M'.toExtMetric = affMet ⟨c, hc⟩ 1 0 M.toExtMetric := ExtMetric.ext fun x => (h x).trans (smulMet_apply ⟨c, hc⟩ M.toExtMetric x.1 x.2).symm
    rw [e, hasPath_affMet]
    simpa using H U hU hne

/-- **The density of the finite component**: almost surely every nonempty open set contains a nonconstant curve of finite length. -/
theorem as_hasPath (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) : AS ρ fun g => ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasPath (nrm ξ ρ D g).toExtMetric U := ⟨fun P _ h hh => by
  have h1 : ∀ᵐ ω ∂P, ∀ (v : Fin d → ℚ) (n : ℕ), HasPath (nrm ξ ρ D (h ω)).toExtMetric (cbox (HigherDimLFPP.ratPt v) (1 / ((n : ℝ) + 1))) :=
    ae_all_iff.2 fun v => ae_all_iff.2 fun n => ae_hasPath_cbox hd hD P h hh.field (by positivity) _
  filter_upwards [h1] with ω h2 U hU hne
  obtain ⟨v, n, hv⟩ := exists_ratBox hU hne
  exact (h2 v n).mono hv⟩

theorem dense_of_hasPath (h : ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasPath E U) : Dense (finitePoints E) := dense_iff_inter_open.2 fun U hU hne => by
  obtain ⟨x, y, hxy, h1⟩ := h U hU hne
  exact ⟨x, (NonposCharge.Proofs.Sys.mem_of_intDist_lt h1).1, mem_finitePoints hxy.symm h1⟩

/-- **The density of the finite component**: `𝒞` is dense. -/
theorem as_dense (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) : AS ρ fun g => Dense (finitePoints (nrm ξ ρ D g).toExtMetric) := (as_hasPath hd hD).mono fun _ h => dense_of_hasPath h

/-- the same for a field with any additive constant -/
theorem ae_hasPath (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) :
    ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasPath (nrm ξ ρ D (h ω)).toExtMetric U := (as_hasPath hd hD).field inv_hasPath P h hh

end StrongConfluence.Msh
