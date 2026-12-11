import PositiveQMetric.Metric.Internal
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S11.B_23
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# The finite-shell computation in bounded-path germ access

SV-15.10–SV-15.11, Lemma 13.12 and (13.11), paper text lines 3372–3396.
The geometric predecessor supplies disjoint crossing arms and actual
connectors. This file proves the finite pigeonhole and concatenation step,
retaining the actual contact point and the actual path in the open buffer.
It does not assert the missing §12 annular construction.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S15

/-- One of finitely many disjoint crossing arms has at most the mean budget. -/
theorem exists_arm_le_average {N : ℕ} (hN : 0 < N) (arm : Fin N → ℝ) {T : ℝ}
    (hsum : ∑ i, arm i ≤ T) : ∃ i, arm i ≤ T / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_contra hn
  push Not at hn
  have hlt : ∑ _i : Fin N, T / N < ∑ i, arm i :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun i _ => hn i)
  have heq : (∑ _i : Fin N, T / N) = T := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith

variable {X : Type*}

/-- SV-15.10: Lemma 13.12 is the bounded-path access conclusion of Lemma
12.10, with the two prescribed open neighborhoods chosen equal. The actual
curve is extracted from the genuine internal infimum, preserving its contact
on the tested path and the strict cost reserve. -/
theorem bounded_path_germ_access {d : ℕ} (D : ExtMetric (Space d))
    (haccess : BoundedPathGermAccessInput D) {x : Space d} (hx : D.Nonsingular x)
    {O : Set (Space d)} (hO : IsOpen O) (hxO : x ∈ O) (T η : ℝ) (hη : 0 < η) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ closure (HigherDimLFPP.DGZ.obox x R) ⊆ O ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b →
        D.len P a b < ∞ → (D.len P a b).toReal ≤ T →
        (∃ t ∈ Icc a b, P t ∈ HigherDimLFPP.DGZ.obox x ρ) →
        (∃ t ∈ Icc a b, P t ∉ HigherDimLFPP.DGZ.obox x R) →
          ∃ s ∈ Icc a b, ∃ (γ : ℝ → Space d) (c e : ℝ),
            D.IsCurve γ c e ∧ MapsTo γ (Icc c e) O ∧ γ c = x ∧
              γ e = P s ∧ D.len γ c e < ENNReal.ofReal η := by
  obtain ⟨ρ, R, hρ, hρR, hRO, hpaths⟩ := haccess x hx O O hO hxO hO hxO T η hη
  refine ⟨ρ, R, hρ, hρR, fun y hy => (hRO hy).1, ?_⟩
  intro P a b hP hfin hT hmeet hleave
  obtain ⟨s, hs, hPs, hcost⟩ := hpaths P a b hP hfin hT hmeet hleave
  rw [D.internal_eq_iInf_len] at hcost
  simp only [iInf_lt_iff, exists_prop] at hcost
  obtain ⟨γ, c, e, hγ, hγO, hγx, hγs, hlen⟩ := hcost
  exact ⟨s, hs, γ, c, e, hγ, fun t ht => (hγO ht).1, hγx, hγs, hlen⟩

/-- The actual finite-certificate access estimate. Each reference prefix and
each all-arm connector is a path in the specified buffer. The reference
prefixes may have different attachment points but share one length cap. -/
theorem finite_shell_access (D : ExtMetric X) {N : ℕ} (hN : 0 < N)
    {O : Set X} {x : X} {δ C T : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (arm : Fin N → ℝ) (harm : ∀ i, 0 ≤ arm i)
    (hsum : ∑ i, arm i ≤ T)
    (referencePoint contact : Fin N → X)
    (reference : ∀ i, Path (D.pt x) (D.pt (referencePoint i)))
    (connector : ∀ i, Path (D.pt (referencePoint i)) (D.pt (contact i)))
    (href_in : ∀ i t, (reference i) t ∈ D.pt '' O)
    (hconnector_in : ∀ i t, (connector i) t ∈ D.pt '' O)
    (href_len : ∀ i, pathLength (reference i) ≤ ENNReal.ofReal δ)
    (hconnector_len : ∀ i, pathLength (connector i) ≤ ENNReal.ofReal (C * (δ + arm i))) :
    ∃ i, ∃ γ : Path (D.pt x) (D.pt (contact i)),
      (∀ t, γ t ∈ D.pt '' O) ∧
      pathLength γ ≤ ENNReal.ofReal ((1 + C) * δ + C * T / N) := by
  obtain ⟨i, hi⟩ := exists_arm_le_average hN arm hsum
  refine ⟨i, (reference i).trans (connector i), ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact href_in i _
    · exact hconnector_in i _
  · rw [pathLength_trans]
    calc
      pathLength (reference i) + pathLength (connector i)
          ≤ ENNReal.ofReal δ + ENNReal.ofReal (C * (δ + arm i)) :=
        add_le_add (href_len i) (hconnector_len i)
      _ = ENNReal.ofReal (δ + C * (δ + arm i)) :=
        (ENNReal.ofReal_add hδ (mul_nonneg hC (add_nonneg hδ (harm i)))).symm
      _ ≤ ENNReal.ofReal ((1 + C) * δ + C * T / N) := by
        apply ENNReal.ofReal_le_ofReal
        have hmul := mul_le_mul_of_nonneg_left hi hC
        rw [← mul_div_assoc] at hmul
        nlinarith

/-- The strict bounded-length conclusion after selecting the reference germ
and enough successful shells. In particular the endpoint is an actual contact
on the tested path when the supplied `contact` array consists of its points. -/
theorem finite_shell_access_lt (D : ExtMetric X) {N : ℕ} (hN : 0 < N)
    {O : Set X} {x : X} {δ C T η : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hreserve : (1 + C) * δ + C * T / N < η)
    (arm : Fin N → ℝ) (harm : ∀ i, 0 ≤ arm i)
    (hsum : ∑ i, arm i ≤ T)
    (referencePoint contact : Fin N → X)
    (reference : ∀ i, Path (D.pt x) (D.pt (referencePoint i)))
    (connector : ∀ i, Path (D.pt (referencePoint i)) (D.pt (contact i)))
    (href_in : ∀ i t, (reference i) t ∈ D.pt '' O)
    (hconnector_in : ∀ i t, (connector i) t ∈ D.pt '' O)
    (href_len : ∀ i, pathLength (reference i) ≤ ENNReal.ofReal δ)
    (hconnector_len : ∀ i, pathLength (connector i) ≤ ENNReal.ofReal (C * (δ + arm i))) :
    ∃ i, ∃ γ : Path (D.pt x) (D.pt (contact i)),
      (∀ t, γ t ∈ D.pt '' O) ∧ pathLength γ < ENNReal.ofReal η := by
  obtain ⟨i, γ, hγO, hγlen⟩ := finite_shell_access D hN hδ hC arm harm hsum
    referencePoint contact reference connector href_in hconnector_in href_len hconnector_len
  refine ⟨i, γ, hγO, hγlen.trans_lt ?_⟩
  have hT : 0 ≤ T := (Finset.sum_nonneg fun i _ => harm i).trans hsum
  have hnonneg : 0 ≤ (1 + C) * δ + C * T / N := by positivity
  exact (ENNReal.ofReal_lt_ofReal_iff (hnonneg.trans_lt hreserve)).mpr hreserve

/-- SV-15.11's relative finite-certificate estimate: after the finite
certificate is fixed with `C/N ≤ ε`, the same estimate applies to *every*
finite tested length `T`. The shell count is independent of that length. -/
theorem finite_shell_relative_access (D : ExtMetric X) {N : ℕ} (hN : 0 < N)
    {O : Set X} {x : X} {δ C T η ε : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (_hε : 0 < ε) (hcount : C / N ≤ ε) (hreserve : (1 + C) * δ < η)
    (arm : Fin N → ℝ) (harm : ∀ i, 0 ≤ arm i) (hsum : ∑ i, arm i ≤ T)
    (referencePoint contact : Fin N → X)
    (reference : ∀ i, Path (D.pt x) (D.pt (referencePoint i)))
    (connector : ∀ i, Path (D.pt (referencePoint i)) (D.pt (contact i)))
    (href_in : ∀ i t, (reference i) t ∈ D.pt '' O)
    (hconnector_in : ∀ i t, (connector i) t ∈ D.pt '' O)
    (href_len : ∀ i, pathLength (reference i) ≤ ENNReal.ofReal δ)
    (hconnector_len : ∀ i, pathLength (connector i) ≤ ENNReal.ofReal (C * (δ + arm i))) :
    ∃ i, ∃ γ : Path (D.pt x) (D.pt (contact i)),
      (∀ t, γ t ∈ D.pt '' O) ∧ pathLength γ < ENNReal.ofReal (η + ε * T) := by
  have hT : 0 ≤ T := (Finset.sum_nonneg fun i _ => harm i).trans hsum
  have hcost : (1 + C) * δ + C * T / N < η + ε * T := by
    have hmul := mul_le_mul_of_nonneg_right hcount hT
    rw [div_mul_eq_mul_div] at hmul
    nlinarith
  exact finite_shell_access_lt D hN hδ hC hcost arm harm hsum referencePoint contact
    reference connector href_in hconnector_in href_len hconnector_len

/-- Choosing the shell count for the relative form does not depend on the
length of the tested path. -/
theorem exists_shell_count {C ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ C / N ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  have hNr : (0 : ℝ) < N + 1 := by positivity
  push_cast
  apply (div_le_iff₀ hNr).mpr
  have hmul : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  nlinarith

/-- A compact set admits a finite collection of the pointwise access holes.
The retained conclusion is access from the selected centers; it makes no
unsupported claim about intrinsic diameter of the whole compact set. -/
theorem finite_access_hole_cover [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hole : X → Set X) (hopen : ∀ x ∈ K, IsOpen (hole x))
    (hcenter : ∀ x ∈ K, x ∈ hole x) :
    ∃ centers : Finset X, (↑centers : Set X) ⊆ K ∧ K ⊆ ⋃ x ∈ centers, hole x := by
  classical
  obtain ⟨s, hsK, hsfin, hs⟩ := hK.elim_finite_subcover_image hopen (by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, hcenter x hx⟩)
  exact ⟨hsfin.toFinset, by simpa using hsK, by simpa using hs⟩

open S11 in
/-- SV-15.11 / (13.11): relative germ access from the actual annular
predecessors. The number of disjoint shells is chosen from `ε` before the
tested path. Its finite length appears only in the pigeonhole budget. -/
theorem relative_path_germ_access_conditional {d : ℕ} {A : Type*}
    (hd : 3 ≤ d) (D : LSCMetric (Space d)) (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0)
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, S11.B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : S11.B_AnnularDensityInput inner work success)
    (hGeo : S11.B_GeodesicInput D.toExtMetric)
    (hBound : S11.B_BoundedBallsInput D.toExtMetric)
    (hConn : S11.B_ActualConnectorInput D.toExtMetric inner outer work success C0)
    {x : Space d} (hx : D.toExtMetric.Nonsingular x)
    {U W : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U)
    (hW : IsOpen W) (hxW : x ∈ W) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧
      closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b →
        D.toExtMetric.len P a b < ∞ →
        ((P '' Icc a b) ∩ HigherDimLFPP.DGZ.obox x ρ).Nonempty →
        ((P '' Icc a b) \ HigherDimLFPP.DGZ.obox x r).Nonempty →
        ∃ (y : Space d), y ∈ P '' Icc a b ∧ ∃ hy : y ∈ U ∩ W,
          ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
            (∀ u, D.toExtMetric.val (γ u) ∈ U ∩ W) ∧
            pathLength γ < ENNReal.ofReal (η + ε * (D.toExtMetric.len P a b).toReal) ∧
            D.toExtMetric.internal (U ∩ W) (⟨x, hxU, hxW⟩, ⟨y, hy⟩) <
              ENNReal.ofReal (η + ε * (D.toExtMetric.len P a b).toReal) := by
  classical
  let E := D.toExtMetric
  have hval : Continuous E.val := D.continuous_val_of_bounded_balls fun z => by
    have hb := hBound z 1 zero_le_one
    change Bornology.IsBounded {y | E (y, z) ≤ 1}
    have heq : {y | E (y, z) ≤ 1} = {y | E (z, y) ≤ ENNReal.ofReal 1} := by
      ext y
      change E (y, z) ≤ 1 ↔ E (z, y) ≤ ENNReal.ofReal 1
      rw [E.comm y z, ENNReal.ofReal_one]
    rw [heq]
    exact hb
  obtain ⟨R, tR, htR, hR, hR0, hRne, hRU, hRfin, hRsmall⟩ :=
    B_short_reference E hGeo hval hx (hU.inter hW) ⟨hxU, hxW⟩ C0 hη
  have hcoord : ∃ j : Fin d, R tR j ≠ x j := by
    by_contra h
    push Not at h
    exact hRne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hcoord
  have hjpos : 0 < |R tR j - x j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  obtain ⟨r, hr, hrj, hrUW⟩ := B_small_cube (hU.inter hW) ⟨hxU, hxW⟩ hjpos
  have hRout : R tR ∉ HigherDimLFPP.DGZ.obox x r := fun h =>
    (not_lt_of_gt hrj) (h j)
  obtain ⟨N, hN, hcount⟩ := exists_shell_count (C := (C0 : ℝ)) hε
  obtain ⟨ann, hsuccess, hinner, hwork, hdisj⟩ := hDensity x N r hr
  have houter (i : Fin N) : (outer (ann i)).closedSet ⊆ HigherDimLFPP.DGZ.obox x r :=
    (B_outer_subset_band_hull (by omega) _ _ (hIO (ann i))).trans
      ((convexHull_mono (hband (ann i))).trans
        (convexHull_min (hwork i) (HigherDimLFPP.DGZ.convex_obox x r)))
  have hRarm (i : Fin N) : ∃ s t : ℝ,
      0 ≤ s ∧ s ≤ t ∧ t ≤ tR ∧ B_IsArm E (inner (ann i)) (outer (ann i)) R s t :=
    B_extract_arm E hR (hval.comp_continuousOn hR.2) hRfin _ _ (hIO (ann i))
      ⟨le_rfl, htR.le⟩ ⟨htR.le, le_rfl⟩ (hR0 ▸ hinner i)
      (fun h => hRout (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose rs rt hrs using hRarm
  have hholes : IsOpen (⋂ i : Fin N, (inner (ann i)).openSet) :=
    isOpen_iInter_of_finite fun i => (inner (ann i)).isOpen
  obtain ⟨ρ, hρ, hρr, hρholes⟩ := B_small_cube hholes (mem_iInter.mpr hinner) hr
  refine ⟨ρ, r, hρ, hρr, hrUW, ?_⟩
  intro P a b hP hfin hhit hexit
  obtain ⟨_, ⟨u, hu, rfl⟩, huρ⟩ := hhit
  obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := hexit
  have hPe : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hPcl (i : Fin N) : ∃ s t : ℝ,
      a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ B_IsArm E (inner (ann i)) (outer (ann i)) P s t :=
    B_extract_arm E hP hPe hfin _ _ (hIO (ann i)) hu hv
      (mem_iInter.mp (hρholes (subset_closure huρ)) i)
      (fun h => hvr (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose ps pt hps using hPcl
  have htimeDisj : Pairwise (fun i j => Disjoint (Icc (ps i) (pt i)) (Icc (ps j) (pt j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro s hsi hsj
    exact Set.disjoint_left.mp (hdisj hij)
      (hband _ ((hps i).2.2.2.2.2.1 hsi)) (hband _ ((hps j).2.2.2.2.2.1 hsj))
  obtain ⟨i, hcheap⟩ := B_cheap_arm (E.pt ∘ P) hN ps pt
    (fun i => ⟨(hps i).1, (hps i).2.1, (hps i).2.2.1⟩) htimeDisj hfin
    (T := (E.len P a b).toReal) le_rfl
  have hRP : B_IsArm E (inner (ann i)) (outer (ann i)) R (rs i) (rt i) := (hrs i).2.2.2
  have hPP : B_IsArm E (inner (ann i)) (outer (ann i)) P (ps i) (pt i) := (hps i).2.2.2
  obtain ⟨s, hs, t, ht, γ, hγwork, hγlen⟩ := hConn (ann i) (hsuccess i)
    R P (rs i) (rt i) (ps i) (pt i) hRP hPP
  have hs0 : 0 ≤ s := (hrs i).1.trans hs.1
  have hstR : s ≤ tR := hs.2.trans (hrs i).2.2.1
  have htbig : t ∈ Icc a b := ⟨(hps i).1.trans ht.1, ht.2.trans (hps i).2.2.1⟩
  obtain ⟨β, hβlen, hβrange⟩ := exists_path_of_curve hs0
    (hR.2.mono (Icc_subset_Icc le_rfl hstR))
  let β' : Path (E.pt x) (E.pt (R s)) := β.cast (congrArg E.pt hR0).symm rfl
  let access := β'.trans γ
  have hβ'len : pathLength β' = E.len R 0 s := hβlen
  have hδ : E.len R 0 s ≤ E.len R 0 tR := curveLength_mono (E.pt ∘ R) le_rfl hstR
  have hδarm : E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    curveLength_mono (E.pt ∘ R) (hrs i).1 (hrs i).2.2.1
  have haccess : pathLength access ≤ E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) := by
    rw [pathLength_trans, hβ'len]
    exact add_le_add hδ (hγlen.trans (mul_le_mul le_rfl (add_le_add hδarm le_rfl) (bot_le) (bot_le)))
  have hPifin : E.len P (ps i) (pt i) ≠ ∞ := hPP.2.1.ne
  have hrhsfin : E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨hRfin.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)⟩
  have htarget : 0 < η + ε * (E.len P a b).toReal :=
    add_pos_of_pos_of_nonneg hη (mul_nonneg hε.le ENNReal.toReal_nonneg)
  have hlength : pathLength access < ENNReal.ofReal (η + ε * (E.len P a b).toReal) := by
    have hreal := ENNReal.toReal_mono hrhsfin haccess
    rw [ENNReal.toReal_add hRfin.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)), ENNReal.toReal_mul,
      ENNReal.toReal_add hRfin.ne hPifin, ENNReal.coe_toReal] at hreal
    have hless : (pathLength access).toReal < η + ε * (E.len P a b).toReal := by
      change (E.len P (ps i) (pt i)).toReal ≤ (E.len P a b).toReal / N at hcheap
      have hc := mul_le_mul_of_nonneg_left hcheap C0.coe_nonneg
      rw [← mul_div_assoc] at hc
      have hrelative := mul_le_mul_of_nonneg_right hcount
        (ENNReal.toReal_nonneg (a := E.len P a b))
      rw [div_mul_eq_mul_div] at hrelative
      nlinarith
    exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hrhsfin haccess)
      ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal htarget.le] using hless)
  have haccessU : ∀ u, E.val (access u) ∈ U ∩ W := by
    intro z
    have hz : access z ∈ range (β'.trans γ) := mem_range_self z
    rw [Path.trans_range] at hz
    rcases hz with hβ | hγ
    · obtain ⟨q, hq, hqe⟩ := hβrange hβ
      change E.pt (R q) = access z at hqe
      rw [← hqe]
      exact hRU ⟨hq.1, hq.2.trans hstR⟩
    · obtain ⟨q, hqe⟩ := hγ
      rw [← hqe]
      exact hrUW (subset_closure (hwork i (hγwork q)))
  have hy : P t ∈ U ∩ W := by
    have h := haccessU 1
    change E.val (access 1) ∈ U ∩ W at h
    rw [Path.target] at h
    exact h
  refine ⟨P t, mem_image_of_mem P htbig, hy, access, haccessU, hlength, ?_⟩
  change internalEDist (E.pt '' (U ∩ W)) (E.pt x) (E.pt (P t)) < ENNReal.ofReal (η + ε * (E.len P a b).toReal)
  exact (internalEDist_le_pathLength (Y := E.pt '' (U ∩ W)) access (fun q => ⟨E.val (access q), haccessU q, rfl⟩)).trans_lt hlength



open S11 in
/-- SV-15.11, closed-exterior version of (13.11): the same finite-shell
argument for paths constrained to a closed exterior `F`, using CLIPPED shells
(the all-arm connector of arms lying in `F` stays in `work ∩ F`) and an
incoming reference germ in `F` of arbitrarily small cost (the one-sided
port/core reference arm of §12.6/§13). The access path stays in `F`. -/
theorem clipped_relative_access {d : ℕ} {A : Type*}
    (hd : 3 ≤ d) (D : LSCMetric (Space d)) (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0) (F : Set (Space d))
    (hIO : ∀ ann, closure (inner ann).openSet ⊆ (outer ann).openSet)
    (hband : ∀ ann, S11.B_band (inner ann) (outer ann) ⊆ work ann)
    (hDensity : S11.B_AnnularDensityInput inner work success)
    (hBound : S11.B_BoundedBallsInput D.toExtMetric)
    (hConnF : ∀ (ann : A), success ann →
      ∀ (P R : ℝ → Space d) (a b c e : ℝ),
        S11.B_IsArm D.toExtMetric (inner ann) (outer ann) P a b →
        S11.B_IsArm D.toExtMetric (inner ann) (outer ann) R c e →
        MapsTo P (Icc a b) F → MapsTo R (Icc c e) F →
        ∃ s ∈ Icc a b, ∃ t ∈ Icc c e,
          ∃ γ : Path (D.toExtMetric.pt (P s)) (D.toExtMetric.pt (R t)),
            (∀ u, D.toExtMetric.val (γ u) ∈ work ann ∩ F) ∧
            pathLength γ ≤ (C0 : ℝ≥0∞) * (D.toExtMetric.len P a b + D.toExtMetric.len R c e))
    {x : Space d}
    (hgerm : ∀ (V : Set (Space d)), IsOpen V → x ∈ V → ∀ η' : ℝ, 0 < η' →
      ∃ (R : ℝ → Space d) (t : ℝ), 0 < t ∧ D.toExtMetric.IsCurve R 0 t ∧
        R 0 = x ∧ R t ≠ x ∧ MapsTo R (Icc 0 t) (V ∩ F) ∧ D.toExtMetric.len R 0 t < ∞ ∧
        (1 + (C0 : ℝ)) * (D.toExtMetric.len R 0 t).toReal < η' / 2)
    {U W : Set (Space d)} (hU : IsOpen U) (hxU : x ∈ U)
    (hW : IsOpen W) (hxW : x ∈ W) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧
      closure (HigherDimLFPP.DGZ.obox x r) ⊆ U ∩ W ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b →
        D.toExtMetric.len P a b < ∞ → MapsTo P (Icc a b) F →
        ((P '' Icc a b) ∩ HigherDimLFPP.DGZ.obox x ρ).Nonempty →
        ((P '' Icc a b) \ HigherDimLFPP.DGZ.obox x r).Nonempty →
        ∃ (y : Space d), y ∈ P '' Icc a b ∧
          ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
            (∀ u, D.toExtMetric.val (γ u) ∈ (U ∩ W) ∩ F) ∧
            pathLength γ < ENNReal.ofReal (η + ε * (D.toExtMetric.len P a b).toReal) := by
  classical
  let E := D.toExtMetric
  have hval : Continuous E.val := D.continuous_val_of_bounded_balls fun z => by
    have hb := hBound z 1 zero_le_one
    change Bornology.IsBounded {y | E (y, z) ≤ 1}
    have heq : {y | E (y, z) ≤ 1} = {y | E (z, y) ≤ ENNReal.ofReal 1} := by
      ext y
      change E (y, z) ≤ 1 ↔ E (z, y) ≤ ENNReal.ofReal 1
      rw [E.comm y z, ENNReal.ofReal_one]
    rw [heq]
    exact hb
  obtain ⟨R, tR, htR, hR, hR0, hRne, hRUF, hRfin, hRsmall⟩ :=
    hgerm (U ∩ W) (hU.inter hW) ⟨hxU, hxW⟩ η hη
  have hRU : MapsTo R (Icc 0 tR) (U ∩ W) := fun q hq => (hRUF hq).1
  have hcoord : ∃ j : Fin d, R tR j ≠ x j := by
    by_contra h
    push Not at h
    exact hRne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hcoord
  have hjpos : 0 < |R tR j - x j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  obtain ⟨r, hr, hrj, hrUW⟩ := B_small_cube (hU.inter hW) ⟨hxU, hxW⟩ hjpos
  have hRout : R tR ∉ HigherDimLFPP.DGZ.obox x r := fun h =>
    (not_lt_of_gt hrj) (h j)
  obtain ⟨N, hN, hcount⟩ := exists_shell_count (C := (C0 : ℝ)) hε
  obtain ⟨ann, hsuccess, hinner, hwork, hdisj⟩ := hDensity x N r hr
  have houter (i : Fin N) : (outer (ann i)).closedSet ⊆ HigherDimLFPP.DGZ.obox x r :=
    (B_outer_subset_band_hull (by omega) _ _ (hIO (ann i))).trans
      ((convexHull_mono (hband (ann i))).trans
        (convexHull_min (hwork i) (HigherDimLFPP.DGZ.convex_obox x r)))
  have hRarm (i : Fin N) : ∃ s t : ℝ,
      0 ≤ s ∧ s ≤ t ∧ t ≤ tR ∧ B_IsArm E (inner (ann i)) (outer (ann i)) R s t :=
    B_extract_arm E hR (hval.comp_continuousOn hR.2) hRfin _ _ (hIO (ann i))
      ⟨le_rfl, htR.le⟩ ⟨htR.le, le_rfl⟩ (hR0 ▸ hinner i)
      (fun h => hRout (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose rs rt hrs using hRarm
  have hholes : IsOpen (⋂ i : Fin N, (inner (ann i)).openSet) :=
    isOpen_iInter_of_finite fun i => (inner (ann i)).isOpen
  obtain ⟨ρ, hρ, hρr, hρholes⟩ := B_small_cube hholes (mem_iInter.mpr hinner) hr
  refine ⟨ρ, r, hρ, hρr, hrUW, ?_⟩
  intro P a b hP hfin hPF hhit hexit
  obtain ⟨_, ⟨u, hu, rfl⟩, huρ⟩ := hhit
  obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := hexit
  have hPe : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hPcl (i : Fin N) : ∃ s t : ℝ,
      a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ B_IsArm E (inner (ann i)) (outer (ann i)) P s t :=
    B_extract_arm E hP hPe hfin _ _ (hIO (ann i)) hu hv
      (mem_iInter.mp (hρholes (subset_closure huρ)) i)
      (fun h => hvr (houter i ((outer (ann i)).closure_subset_closedSet (subset_closure h))))
  choose ps pt hps using hPcl
  have htimeDisj : Pairwise (fun i j => Disjoint (Icc (ps i) (pt i)) (Icc (ps j) (pt j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro s hsi hsj
    exact Set.disjoint_left.mp (hdisj hij)
      (hband _ ((hps i).2.2.2.2.2.1 hsi)) (hband _ ((hps j).2.2.2.2.2.1 hsj))
  obtain ⟨i, hcheap⟩ := B_cheap_arm (E.pt ∘ P) hN ps pt
    (fun i => ⟨(hps i).1, (hps i).2.1, (hps i).2.2.1⟩) htimeDisj hfin
    (T := (E.len P a b).toReal) le_rfl
  have hRP : B_IsArm E (inner (ann i)) (outer (ann i)) R (rs i) (rt i) := (hrs i).2.2.2
  have hPP : B_IsArm E (inner (ann i)) (outer (ann i)) P (ps i) (pt i) := (hps i).2.2.2
  obtain ⟨s, hs, t, ht, γ, hγwork, hγlen⟩ := hConnF (ann i) (hsuccess i)
    R P (rs i) (rt i) (ps i) (pt i) hRP hPP
    (fun q hq => (hRUF ⟨(hrs i).1.trans hq.1, hq.2.trans (hrs i).2.2.1⟩).2)
    (fun q hq => hPF ⟨(hps i).1.trans hq.1, hq.2.trans (hps i).2.2.1⟩)
  have hs0 : 0 ≤ s := (hrs i).1.trans hs.1
  have hstR : s ≤ tR := hs.2.trans (hrs i).2.2.1
  have htbig : t ∈ Icc a b := ⟨(hps i).1.trans ht.1, ht.2.trans (hps i).2.2.1⟩
  obtain ⟨β, hβlen, hβrange⟩ := exists_path_of_curve hs0
    (hR.2.mono (Icc_subset_Icc le_rfl hstR))
  let β' : Path (E.pt x) (E.pt (R s)) := β.cast (congrArg E.pt hR0).symm rfl
  let access := β'.trans γ
  have hβ'len : pathLength β' = E.len R 0 s := hβlen
  have hδ : E.len R 0 s ≤ E.len R 0 tR := curveLength_mono (E.pt ∘ R) le_rfl hstR
  have hδarm : E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    curveLength_mono (E.pt ∘ R) (hrs i).1 (hrs i).2.2.1
  have haccess : pathLength access ≤ E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) := by
    rw [pathLength_trans, hβ'len]
    exact add_le_add hδ (hγlen.trans (mul_le_mul le_rfl (add_le_add hδarm le_rfl) (bot_le) (bot_le)))
  have hPifin : E.len P (ps i) (pt i) ≠ ∞ := hPP.2.1.ne
  have hrhsfin : E.len R 0 tR +
      (C0 : ℝ≥0∞) * (E.len R 0 tR + E.len P (ps i) (pt i)) ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨hRfin.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)⟩
  have htarget : 0 < η + ε * (E.len P a b).toReal :=
    add_pos_of_pos_of_nonneg hη (mul_nonneg hε.le ENNReal.toReal_nonneg)
  have hlength : pathLength access < ENNReal.ofReal (η + ε * (E.len P a b).toReal) := by
    have hreal := ENNReal.toReal_mono hrhsfin haccess
    rw [ENNReal.toReal_add hRfin.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨hRfin.ne, hPifin⟩)), ENNReal.toReal_mul,
      ENNReal.toReal_add hRfin.ne hPifin, ENNReal.coe_toReal] at hreal
    have hless : (pathLength access).toReal < η + ε * (E.len P a b).toReal := by
      change (E.len P (ps i) (pt i)).toReal ≤ (E.len P a b).toReal / N at hcheap
      have hc := mul_le_mul_of_nonneg_left hcheap C0.coe_nonneg
      rw [← mul_div_assoc] at hc
      have hrelative := mul_le_mul_of_nonneg_right hcount
        (ENNReal.toReal_nonneg (a := E.len P a b))
      rw [div_mul_eq_mul_div] at hrelative
      nlinarith
    exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hrhsfin haccess)
      ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal htarget.le] using hless)
  have haccessU : ∀ u, E.val (access u) ∈ (U ∩ W) ∩ F := by
    intro z
    have hz : access z ∈ range (β'.trans γ) := mem_range_self z
    rw [Path.trans_range] at hz
    rcases hz with hβ | hγ
    · obtain ⟨q, hq, hqe⟩ := hβrange hβ
      change E.pt (R q) = access z at hqe
      rw [← hqe]
      exact hRUF ⟨hq.1, hq.2.trans hstR⟩
    · obtain ⟨q, hqe⟩ := hγ
      rw [← hqe]
      exact ⟨hrUW (subset_closure (hwork i (hγwork q).1)), (hγwork q).2⟩
  exact ⟨P t, mem_image_of_mem P htbig, access, haccessU, hlength⟩

#print axioms clipped_relative_access

#print axioms relative_path_germ_access_conditional

#print axioms finite_shell_access_lt
#print axioms finite_access_hole_cover
#print axioms bounded_path_germ_access
#print axioms finite_shell_relative_access

end PositiveQMetric.S15
