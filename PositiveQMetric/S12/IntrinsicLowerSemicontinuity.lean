import PositiveQMetric.S12.Inputs
import PositiveQMetric.S12.IntrinsicPaths
import Mathlib.Topology.Sequences

/-!
# Relative lower semicontinuity of the actual intrinsic metric

SV-12.3, Proposition 12.11, paper pp. 45–46, text lines 2410–2446.
Endpoint access is applied to ordered initial and terminal segments. The
entire original middle segment is retained; it need not have a common
compact buffer inside the domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- A continuous curve between disjoint open neighborhoods has an ordered
splitting point outside both neighborhoods. -/
theorem exists_curve_split_outside {α : Type*} [TopologicalSpace α]
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {V W : Set α} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (ha : P a ∈ V) (hb : P b ∈ W) :
    ∃ c ∈ Icc a b, P c ∉ V ∪ W := by
  by_contra! h
  have hsub : P '' Icc a b ⊆ V ∪ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  rcases (isPreconnected_Icc.image P hP).subset_or_subset hV hW hVW hsub with hPV | hPW
  · exact Set.disjoint_left.mp hVW (hPV ⟨b, right_mem_Icc.mpr hab, rfl⟩) hb
  · exact Set.disjoint_left.mp hVW ha (hPW ⟨a, left_mem_Icc.mpr hab, rfl⟩)

/-- Bounded-path germ access gives uniformly cheap ordered endpoint surgery.
Only the endpoint pieces are replaced; the middle path stays in `U`. -/
theorem intrinsic_endpoint_surgery {d : ℕ} (D : ExtMetric (Space d))
    (hgerm : BoundedPathGermAccessInput D) (hforget : Continuous D.val)
    {U : Set (Space d)} (hU : IsOpen U) (x y : U)
    (hxy : (x : Space d) ≠ y) (hx : D.Nonsingular x) (hy : D.Nonsingular y)
    (T η : ℝ) (hη : 0 < η) :
    ∃ (Nx Ny : Set (Space d)), IsOpen Nx ∧ IsOpen Ny ∧
      (x : Space d) ∈ Nx ∧ (y : Space d) ∈ Ny ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b →
        MapsTo P (Icc a b) U → D.len P a b < ∞ → (D.len P a b).toReal ≤ T →
        P a ∈ Nx → P b ∈ Ny →
          D.internal U (x, y) ≤ D.len P a b +
            (ENNReal.ofReal η + ENNReal.ofReal η) := by
  obtain ⟨Wx, Wy, hWx, hWy, hxW, hyW, hdisj⟩ := t2_separation hxy
  obtain ⟨ρx, rx, hρx, hρrx, hxcl, hgx⟩ := hgerm x hx U Wx hU x.2 hWx hxW T η hη
  obtain ⟨ρy, ry, hρy, hρry, hycl, hgy⟩ := hgerm y hy U Wy hU y.2 hWy hyW T η hη
  let Nx := HigherDimLFPP.DGZ.obox (x : Space d) ρx
  let Ny := HigherDimLFPP.DGZ.obox (y : Space d) ρy
  have hNx : Nx ⊆ Wx := by
    intro z hz
    exact (hxcl (subset_closure (fun i => (hz i).trans hρrx))).2
  have hNy : Ny ⊆ Wy := by
    intro z hz
    exact (hycl (subset_closure (fun i => (hz i).trans hρry))).2
  refine ⟨Nx, Ny, HigherDimLFPP.DGZ.isOpen_obox _ _,
    HigherDimLFPP.DGZ.isOpen_obox _ _, HigherDimLFPP.DGZ.mem_obox_self _ hρx,
    HigherDimLFPP.DGZ.mem_obox_self _ hρy, ?_⟩
  intro P a b hP hPU hfin hT hPa hPb
  have hPc : ContinuousOn P (Icc a b) := hforget.comp_continuousOn hP.2
  obtain ⟨c, hc, hcW⟩ := exists_curve_split_outside hP.1 hPc hWx hWy hdisj
    (hNx hPa) (hNy hPb)
  have hac : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  have hcb : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
  have hlenac : D.len P a c ≤ D.len P a b := D.len_subinterval_le P le_rfl hc.2
  have hlencb : D.len P c b ≤ D.len P a b := D.len_subinterval_le P hc.1 le_rfl
  obtain ⟨s, hs, hPs, hxs⟩ := hgx P a c ⟨hc.1, hP.2.mono hac⟩
    (hlenac.trans_lt hfin)
    ((ENNReal.toReal_mono hfin.ne hlenac).trans hT)
    ⟨a, left_mem_Icc.mpr hc.1, hPa⟩
    ⟨c, right_mem_Icc.mpr hc.1, fun hz => hcW (Or.inl (hxcl (subset_closure hz)).2)⟩
  obtain ⟨t, ht, hPt, hyt⟩ := hgy P c b ⟨hc.2, hP.2.mono hcb⟩
    (hlencb.trans_lt hfin)
    ((ENNReal.toReal_mono hfin.ne hlencb).trans hT)
    ⟨b, right_mem_Icc.mpr hc.2, hPb⟩
    ⟨c, left_mem_Icc.mpr hc.2, fun hz => hcW (Or.inr (hycl (subset_closure hz)).2)⟩
  have hxs' : D.internal U (x, ⟨P s, hPs.1⟩) ≤ ENNReal.ofReal η :=
    (D.internal_anti inter_subset_left _ _).trans hxs.le
  have hty' : D.internal U (⟨P t, hPt.1⟩, y) ≤ ENNReal.ofReal η := by
    rw [D.internal_comm]
    exact (D.internal_anti inter_subset_left _ _).trans hyt.le
  have hst : s ≤ t := hs.2.trans ht.1
  have hmid : D.internal U (⟨P s, hPs.1⟩, ⟨P t, hPt.1⟩) ≤ D.len P a b := by
    exact (D.internal_le_len U ⟨hst, hP.2.mono (Icc_subset_Icc hs.1 ht.2)⟩
      (hPU.mono_left (Icc_subset_Icc hs.1 ht.2))).trans
      (D.len_subinterval_le P hs.1 ht.2)
  calc
    D.internal U (x, y) ≤ D.internal U (x, ⟨P s, hPs.1⟩) +
        (D.internal U (⟨P s, hPs.1⟩, ⟨P t, hPt.1⟩) +
          D.internal U (⟨P t, hPt.1⟩, y)) :=
      (D.internal_triangle U x ⟨P s, hPs.1⟩ y).trans
        (add_le_add le_rfl (D.internal_triangle U ⟨P s, hPs.1⟩ ⟨P t, hPt.1⟩ y))
    _ ≤ ENNReal.ofReal η + (D.len P a b + ENNReal.ofReal η) :=
      add_le_add hxs' (add_le_add hmid hty')
    _ = D.len P a b + (ENNReal.ofReal η + ENNReal.ofReal η) := by ac_rfl

end PositiveQMetric

namespace PositiveQMetric

/-- Generic relative intrinsic lower semicontinuity from endpoint germ
access. The endpoint-limit premise is a local helper: applications must
prove it using their own bounded-cost exit argument. -/
theorem lowerSemicontinuous_intrinsic_of_endpoint_limits {d : ℕ}
    (E : ExtMetric (Space d)) (hforget : Continuous E.val)
    (hgerm : BoundedPathGermAccessInput E)
    {U : Set (Space d)} (hU : IsOpen U)
    (hendpoint : ∀ (z : ℕ → U × U) (zlim : U × U) (C : ℝ≥0∞), C < ⊤ →
      (∀ n, E.internal U (z n) ≤ C) → Tendsto z atTop (𝓝 zlim) →
      (zlim.1 : Space d) ≠ zlim.2 → E.Nonsingular zlim.1 ∧ E.Nonsingular zlim.2) :
    LowerSemicontinuous (E.internal U) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro C
  apply IsSeqClosed.isClosed
  intro z zlim hz hconv
  change E.internal U zlim ≤ C
  by_cases hC : C = ⊤
  · exact hC ▸ le_top
  have hCfin : C < ⊤ := lt_top_iff_ne_top.mpr hC
  by_cases hxy : (zlim.1 : Space d) = zlim.2
  · have heq : zlim.1 = zlim.2 := Subtype.ext hxy
    change E.internal U (zlim.1, zlim.2) ≤ C
    rw [heq, E.internal_self]
    exact bot_le
  obtain ⟨hx, hy⟩ := hendpoint z zlim C hCfin hz hconv hxy
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let η : ℝ := (ε : ℝ) / 3
  have hη : 0 < η := div_pos (by exact_mod_cast hε) (by norm_num)
  let r : ℝ≥0∞ := C + ENNReal.ofReal η
  have hr : r < ⊤ := ENNReal.add_lt_top.mpr ⟨hCfin, ENNReal.ofReal_lt_top⟩
  obtain ⟨Nx, Ny, hNx, hNy, hxNx, hyNy, hsurgery⟩ :=
    intrinsic_endpoint_surgery E hgerm hforget hU zlim.1 zlim.2 hxy hx hy r.toReal η hη
  have hxc : Tendsto (fun n => ((z n).1 : Space d)) atTop (𝓝 (zlim.1 : Space d)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto zlim).comp hconv
  have hyc : Tendsto (fun n => ((z n).2 : Space d)) atTop (𝓝 (zlim.2 : Space d)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto zlim).comp hconv
  obtain ⟨n, hnNx, hnNy⟩ := ((hxc.eventually (hNx.mem_nhds hxNx)).and
    (hyc.eventually (hNy.mem_nhds hyNy))).exists
  have hnr : E.internal U (z n) < r :=
    (hz n).trans_lt (ENNReal.lt_add_right hC (ENNReal.ofReal_pos.mpr hη).ne')
  obtain ⟨P, a, b, hP, hPU, hPa, hPb, hlen⟩ :=
    E.exists_curve_of_internal_lt (z n).1 (z n).2 hnr
  have hbound := hsurgery P a b hP hPU (hlen.trans hr)
    (ENNReal.toReal_mono hr.ne hlen.le)
    (hPa.symm ▸ hnNx) (hPb.symm ▸ hnNy)
  calc
    E.internal U zlim ≤ E.len P a b + (ENNReal.ofReal η + ENNReal.ofReal η) := hbound
    _ ≤ (C + ENNReal.ofReal η) + (ENNReal.ofReal η + ENNReal.ofReal η) :=
      add_le_add hlen.le le_rfl
    _ = C + ε := by
      rw [add_assoc, ← ENNReal.ofReal_add hη.le hη.le,
        ← ENNReal.ofReal_add hη.le (add_nonneg hη.le hη.le)]
      have hsum : η + (η + η) = (ε : ℝ) := by dsimp [η]; ring
      rw [hsum, ENNReal.ofReal_coe_nnreal]

/-- SV-12.3: actual intrinsic distances in every open domain are relatively
lower semicontinuous. The only conditional geometric premises are the
exact metric-ball boundedness and germ access predecessors. -/
theorem lowerSemicontinuous_intrinsic {d : ℕ} (D : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    {U : Set (Space d)} (hU : IsOpen U) :
    LowerSemicontinuous (D.toExtMetric.internal U) := by
  let E := D.toExtMetric
  have hforget : Continuous E.val := D.continuous_val_of_bounded_balls (fun x => by
    have h := hbounded x 1 (by simp)
    change Bornology.IsBounded {y : Space d | E (x, y) ≤ 1} at h
    change Bornology.IsBounded {y : Space d | E (y, x) ≤ 1}
    simpa only [E.comm x] using h)
  apply lowerSemicontinuous_intrinsic_of_endpoint_limits E hforget hgerm hU
  intro z zlim C hCfin hz hconv hxy
  have hglobal : LowerSemicontinuous (fun z : U × U => D ((z.1 : Space d), z.2)) :=
    D.lowerSemicontinuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hD : D ((zlim.1 : Space d), zlim.2) ≤ C :=
    (hglobal.isClosed_preimage C).mem_of_tendsto hconv
      (Eventually.of_forall fun n => (E.le_internal U (z n)).trans (hz n))
  exact ⟨⟨zlim.2, Ne.symm hxy, hD.trans_lt hCfin⟩, ⟨zlim.1, hxy, by
    change E ((zlim.2 : Space d), zlim.1) < ⊤
    rw [E.comm]
    exact hD.trans_lt hCfin⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.intrinsic_endpoint_surgery
#print axioms PositiveQMetric.lowerSemicontinuous_intrinsic_of_endpoint_limits
#print axioms PositiveQMetric.lowerSemicontinuous_intrinsic
