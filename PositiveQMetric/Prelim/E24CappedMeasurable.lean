import PositiveQMetric.Prelim.E24LabelLocality
import PositiveQMetric.Appendix.A9
import PositiveQMetric.Appendix.A34
import PositiveQMetric.Appendix.A78
import PositiveQMetric.S12.OriginalSpaceEvent
import HigherDimLQGMetric.Metric.Partition

/-!
# E-24 round 4: the capped-witness event is null-measurable (Lemmas A.2, A.4, A.8, A.9)

SV-18.5's note says the "no capped witness" event is the complement of a Borel curve-code
projection, so it lies in the completed local field σ-algebra. Here the capped witness of two
lower semicontinuous metrics is the projection of a Borel set of pairs
(metric codes in A.4's Polish epigraph space, unit) × (length `L`, two times, a
Euclidean-continuous curve code on `[0,1]`):
* the parent is the code run at constant `A`-speed `L`: an `L`-Lipschitz bound (closed) plus
  total length `L` (Borel by A.9);
* geodesicity compares that length with the compactly constrained distance (A.2);
* the witness inequality uses `len_A(P_{uv}) = L(v'-u')` and the constrained `B`-distance (A.2).

`e24_cappedWitness_iff_code` is the exact equivalence with S18's literal `CappedWitness`, by a time
shift and an affine reparametrization. Lemma A.8 makes the projection null-measurable
(`e24_nullMeasurable_cappedEvent`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

attribute [local instance] epigraphBorel

/-- Curve codes. -/
abbrev E24Curve (d : ℕ) := C(Icc (0 : ℝ) 1, Space d)

/-- The parameter `t` projected to `[0,1]`. -/
def e24p01 (t : ℝ) : Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one t

theorem e24p01_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (e24p01 t : ℝ) = t := by
  simp only [e24p01, Set.projIcc_of_mem _ ht]

/-- **The code-level capped witness.** `fA, fB` are the two distance codes, `s` the unit;
`L` the parent length, `u, v` the (rescaled) middle times, `Q` the parent at constant speed. -/
def e24CodeWitness {d : ℕ} (z : Space d) (r c AH : ℝ)
    (fA fB : Space d → Space d → ℝ≥0∞) (s L u v : ℝ) (Q : E24Curve d) : Prop :=
  0 < L ∧ L ≤ AH * s ∧ (∀ τ, Q τ ∈ cappedConstraint z r) ∧
  (∀ τ τ' : Icc (0 : ℝ) 1, fA (Q τ) (Q τ') ≤ ENNReal.ofReal (L * dist τ τ')) ∧
  HigherDimLQGMetric.curveLengthWith fA (IccExtend zero_le_one Q) 0 1 = ENNReal.ofReal L ∧
  HigherDimLQGMetric.curveLengthWith fA (IccExtend zero_le_one Q) 0 1 =
    Appendix.constrainedSpeedInf fA (cappedConstraint z r) (Q (e24p01 0)) (Q (e24p01 1)) ∧
  cubicalRadius (Q (e24p01 0) - z) = r / 2 ∧ cubicalRadius (Q (e24p01 1) - z) = 3 * r ∧
  0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
  cubicalRadius (Q (e24p01 u) - z) = r ∧ cubicalRadius (Q (e24p01 v) - z) = 2 * r ∧
  (∀ τ : ℝ, r ≤ cubicalRadius (Q (e24p01 (max u (min v τ))) - z) ∧
    cubicalRadius (Q (e24p01 (max u (min v τ))) - z) ≤ 2 * r) ∧
  ENNReal.ofReal c * ENNReal.ofReal (L * (v - u)) <
    Appendix.constrainedSpeedInf fB (cappedConstraint z r) (Q (e24p01 u)) (Q (e24p01 v))

/-! ## Deterministic part: the literal witness is a code witness -/

section Deterministic

/-- Lemma A.2 for a V-0 metric: the constrained speed infimum is the internal metric. -/
theorem e24_csi_eq_internal {α : Type*} (A : ExtMetric α) (K : Set α) (x y : K) :
    Appendix.constrainedSpeedInf (fun u v => A (u, v)) K x y = A.internal K (x, y) := by
  unfold ExtMetric.internal
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist]
  have hK : A.pt '' K = K := Set.image_id K
  rw [hK]
  rfl

/-- The code length is the `A`-length of the extended code. -/
theorem e24_curveLengthWith_eq_len {α : Type*} (A : ExtMetric α) (P : ℝ → α) (a b : ℝ) :
    HigherDimLQGMetric.curveLengthWith (fun x y => A (x, y)) P a b = A.len P a b :=
  HigherDimLQGMetric.curveLengthWith_edist (X := A.Space) (A.pt ∘ P) a b

/-- A unit-speed curve is 1-Lipschitz. -/
theorem e24_unitSpeed_le {α : Type*} (A : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : A (P x, P y) ≤ ENNReal.ofReal |y - x| := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → A (P x, P y) ≤ ENNReal.ofReal |y - x| := by
    intro x hx y hy hxy
    have hu := hunit hx hy
    have hx' : x ∈ Icc a b ∩ Icc x y := ⟨hx, le_rfl, hxy⟩
    have hy' : y ∈ Icc a b ∩ Icc x y := ⟨hy, hxy, le_rfl⟩
    have h1 := eVariationOn.edist_le (A.pt ∘ P) hx' hy'
    rw [hu, NNReal.coe_one, one_mul] at h1
    rw [abs_of_nonneg (by linarith)]
    exact h1
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [A.comm, abs_sub_comm]
    exact key y hy x hx hxy

/-- The variation of a unit-speed curve on a subinterval. -/
theorem e24_unitSpeed_len {α : Type*} (A : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y)
    (hyb : y ≤ b) : A.len P x y = ENNReal.ofReal (y - x) := by
  have hu := hunit (⟨hax, hxy.trans hyb⟩ : x ∈ Icc a b) (⟨hax.trans hxy, hyb⟩ : y ∈ Icc a b)
  rw [inter_eq_right.2 (Icc_subset_Icc hax hyb), NNReal.coe_one, one_mul] at hu
  exact hu

/-- A 1-Lipschitz curve whose total variation is the parameter length has unit speed. -/
theorem e24_unitSpeed_of_lip {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {L : ℝ}
    (hlip : LipschitzOnWith 1 f (Icc 0 L)) (htot : curveLength f 0 L = ENNReal.ofReal L) :
    HasUnitSpeedOn f (Icc 0 L) := by
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx.1 hy.2
  rw [inter_eq_right.2 hsub, NNReal.coe_one, one_mul]
  have hup : ∀ {p q : ℝ}, Icc p q ⊆ Icc 0 L → curveLength f p q ≤ ENNReal.ofReal (q - p) := by
    intro p q hs
    have := (hlip.mono hs).comp_eVariationOn_le (g := id) (s := Icc p q) (mapsTo_id _)
    simpa [eVariationOn_id_Icc, curveLength] using this
  change curveLength f x y = _
  refine le_antisymm (hup hsub) ?_
  have h1 := curveLength_add f hx.1 hxy
  have h2 := curveLength_add f (hx.1.trans hxy) hy.2
  have hA : curveLength f 0 x ≤ ENNReal.ofReal (x - 0) := hup (Icc_subset_Icc le_rfl hx.2)
  have hC : curveLength f y L ≤ ENNReal.ofReal (L - y) :=
    hup (Icc_subset_Icc (hx.1.trans hxy) le_rfl)
  have key : ENNReal.ofReal L ≤
      ENNReal.ofReal (x - 0) + curveLength f x y + ENNReal.ofReal (L - y) := by
    calc ENNReal.ofReal L = curveLength f 0 L := htot.symm
      _ = curveLength f 0 x + curveLength f x y + curveLength f y L := by rw [h1, h2]
      _ ≤ _ := add_le_add (add_le_add hA le_rfl) hC
  have hsplit : ENNReal.ofReal L =
      (ENNReal.ofReal (x - 0) + ENNReal.ofReal (L - y)) + ENNReal.ofReal (y - x) := by
    rw [← ENNReal.ofReal_add (by linarith [hx.1]) (by linarith [hy.2]),
      ← ENNReal.ofReal_add (by linarith [hx.1, hy.2]) (by linarith)]
    congr 1; ring
  rw [hsplit] at key
  have key' : (ENNReal.ofReal (x - 0) + ENNReal.ofReal (L - y)) + ENNReal.ofReal (y - x) ≤
      (ENNReal.ofReal (x - 0) + ENNReal.ofReal (L - y)) + curveLength f x y :=
    key.trans (le_of_eq (by ring))
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 key'

variable {d : ℕ}

/-- **The capped witness is a code witness**, exactly. -/
theorem e24_cappedWitness_iff_code (A B : ExtMetric (Space d)) (z : Space d)
    (r c s AH : ℝ) :
    CappedWitness A B z r c s AH ↔ ∃ (L u v : ℝ) (Q : E24Curve d),
      e24CodeWitness z r c AH (fun x y => A (x, y)) (fun x y => B (x, y)) s L u v Q := by
  set K := cappedConstraint z r with hK
  constructor
  · rintro ⟨a, b, P, u, v, hab, ⟨-, hgeo⟩, hunit, hcont, hlen, hra, hrb, hau, huv, hvb,
      hru, hrv, hmid, hwit⟩
    set Pc : ℝ → Space d := fun t => (P t : Space d) with hPc
    set L := b - a with hLdef
    have hL : 0 < L := by rw [hLdef]; linarith
    have hmem : ∀ τ : Icc (0 : ℝ) 1, a + L * (τ : ℝ) ∈ Icc a b := fun τ =>
      ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩
    have hQc : Continuous (fun τ : Icc (0 : ℝ) 1 => Pc (a + L * (τ : ℝ))) :=
      hcont.comp_continuous (by fun_prop) hmem
    let Q : E24Curve d := ⟨fun τ => Pc (a + L * (τ : ℝ)), hQc⟩
    have hQ : ∀ τ : Icc (0 : ℝ) 1, Q τ = Pc (a + L * (τ : ℝ)) := fun τ => rfl
    have hQat : ∀ t ∈ Icc (0 : ℝ) 1, Q (e24p01 t) = Pc (a + L * t) := fun t ht => by
      rw [hQ, e24p01_val ht]
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hQ0 : Q (e24p01 0) = Pc a := by rw [hQat 0 h01, mul_zero, add_zero]
    have hQ1 : Q (e24p01 1) = Pc b := by rw [hQat 1 h11, mul_one, hLdef]; ring_nf
    -- the code length
    have hlenQ : HigherDimLQGMetric.curveLengthWith (fun x y => A (x, y))
        (IccExtend zero_le_one Q) 0 1 = ENNReal.ofReal L := by
      rw [e24_curveLengthWith_eq_len]
      have he : A.len (IccExtend zero_le_one Q) 0 1 = A.len (Pc ∘ fun t => a + L * t) 0 1 := by
        unfold ExtMetric.len
        refine curveLength_congr fun t ht => ?_
        simp only [Function.comp_apply, IccExtend_of_mem zero_le_one Q ht]
        rfl
      rw [he]
      unfold ExtMetric.len
      rw [← Function.comp_assoc, curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one
        (by fun_prop) (fun x _ y _ hxy => by nlinarith)]
      simp only [mul_zero, add_zero, mul_one]
      rw [show a + L = b by rw [hLdef]; ring]
      have := e24_unitSpeed_len A hunit le_rfl hab le_rfl
      exact this
    set u' := (u - a) / L with hu'
    set v' := (v - a) / L with hv'
    have hLu : a + L * u' = u := by rw [hu']; field_simp; ring
    have hLv : a + L * v' = v := by rw [hv']; field_simp; ring
    have hu0 : 0 ≤ u' := div_nonneg (by linarith) hL.le
    have huv' : u' < v' := div_lt_div_of_pos_right (by linarith) hL
    have hv1 : v' ≤ 1 := (div_le_one hL).2 (by rw [hLdef]; linarith)
    have hu'm : u' ∈ Icc (0 : ℝ) 1 := ⟨hu0, huv'.le.trans hv1⟩
    have hv'm : v' ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans huv'.le, hv1⟩
    have hQu : Q (e24p01 u') = Pc u := by rw [hQat u' hu'm, hLu]
    have hQv : Q (e24p01 v') = Pc v := by rw [hQat v' hv'm, hLv]
    refine ⟨L, u', v', Q, hL, hlen, fun τ => (P _).2, ?_, hlenQ, ?_, ?_, ?_, hu0, huv', hv1, ?_, ?_,
      ?_, ?_⟩
    · intro τ τ'
      rw [hQ, hQ]
      refine (e24_unitSpeed_le A hunit (hmem τ) (hmem τ')).trans (le_of_eq ?_)
      congr 1
      rw [Subtype.dist_eq, Real.dist_eq,
        show a + L * (τ' : ℝ) - (a + L * (τ : ℝ)) = L * ((τ' : ℝ) - τ) by ring, abs_mul,
        abs_of_pos hL, abs_sub_comm]
    · rw [hlenQ, hQ0, hQ1]
      change ENNReal.ofReal L = Appendix.constrainedSpeedInf (fun x y => A (x, y)) K
        ((P a : K) : Space d) ((P b : K) : Space d)
      rw [e24_csi_eq_internal A K (P a) (P b), ← hgeo]
      exact (e24_unitSpeed_len A hunit le_rfl hab le_rfl).symm
    · rw [hQ0]; exact hra
    · rw [hQ1]; exact hrb
    · rw [hQu]; exact hru
    · rw [hQv]; exact hrv
    · intro τ
      have hm1 : u' ≤ max u' (min v' τ) := le_max_left _ _
      have hm2 : max u' (min v' τ) ≤ v' := max_le huv'.le (min_le_left _ _)
      have hmm : max u' (min v' τ) ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans hm1, hm2.trans hv1⟩
      rw [hQat _ hmm]
      refine hmid _ ⟨?_, ?_⟩
      · rw [← hLu]; nlinarith
      · rw [← hLv]; nlinarith
    · rw [hQu, hQv]
      change ENNReal.ofReal c * ENNReal.ofReal (L * (v' - u')) <
        Appendix.constrainedSpeedInf (fun x y => B (x, y)) K ((P u : K) : Space d)
          ((P v : K) : Space d)
      rw [e24_csi_eq_internal B K (P u) (P v)]
      have hl : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (L * (v' - u')) := by
        rw [e24_unitSpeed_len A hunit hau huv.le hvb]
        congr 1
        linarith [hLu, hLv]
      rw [← hl]
      exact hwit
  · rintro ⟨L, u', v', Q, hL, hlen, hK', hlip, hlenQ, hgeoQ, hr0, hr1, hu0, huv', hv1, hru,
      hrv, hmid, hwit⟩
    set Pf : ℝ → Space d := fun t => Q (e24p01 (t / L)) with hPf
    let P : ℝ → K := fun t => ⟨Pf t, hK' _⟩
    -- the reparametrized curve is 1-Lipschitz for `A`
    have hLip : LipschitzWith 1 (A.pt ∘ Pf) := by
      intro x y
      change A (Pf x, Pf y) ≤ _
      refine (hlip _ _).trans ?_
      rw [Subtype.dist_eq, edist_dist, ENNReal.coe_one, one_mul, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |((e24p01 (x / L) : ℝ) - e24p01 (y / L))| ≤ |x / L - y / L| :=
        Set.abs_projIcc_sub_projIcc zero_le_one
      have h2 : |x / L - y / L| = |x - y| / L := by
        rw [← sub_div, abs_div, abs_of_pos hL]
      rw [h2] at h1
      calc L * |((e24p01 (x / L) : ℝ) - e24p01 (y / L))| ≤ L * (|x - y| / L) :=
            mul_le_mul_of_nonneg_left h1 hL.le
        _ = |x - y| := by field_simp
    have hcomp : (A.pt ∘ Pf) = (A.pt ∘ IccExtend zero_le_one Q) ∘ fun t => t / L := rfl
    have htot : A.len Pf 0 L = ENNReal.ofReal L := by
      unfold ExtMetric.len
      rw [hcomp, curveLength_comp_of_continuousOn_monotoneOn _ hL.le (by fun_prop)
        (fun x _ y _ hxy => div_le_div_of_nonneg_right hxy hL.le)]
      simp only [zero_div, div_self hL.ne']
      rw [← hlenQ, e24_curveLengthWith_eq_len]
      rfl
    have hunit : HasUnitSpeedOn (A.pt ∘ Pf) (Icc 0 L) :=
      e24_unitSpeed_of_lip (hLip.lipschitzOnWith) htot
    have hP0 : Pf 0 = Q (e24p01 0) := by simp only [hPf, zero_div]
    have hPL : Pf L = Q (e24p01 1) := by simp only [hPf, div_self hL.ne']
    have hPat : ∀ t : ℝ, Pf (L * t) = Q (e24p01 t) := fun t => by
      simp only [hPf, mul_div_cancel_left₀ t hL.ne']
    refine ⟨0, L, P, L * u', L * v', hL.le, ⟨⟨hL.le, hLip.continuous.continuousOn⟩, ?_⟩,
      hunit, ?_, by rw [sub_zero]; exact hlen, ?_, ?_, by positivity,
      mul_lt_mul_of_pos_left huv' hL, by nlinarith, ?_, ?_, ?_, ?_⟩
    · change A.len Pf 0 L = A.internal K (P 0, P L)
      rw [htot, ← e24_csi_eq_internal A K (P 0) (P L)]
      change ENNReal.ofReal L = Appendix.constrainedSpeedInf (fun x y => A (x, y)) K (Pf 0) (Pf L)
      rw [hP0, hPL, ← hgeoQ, hlenQ]
    · change ContinuousOn Pf (Icc 0 L)
      refine Continuous.continuousOn ?_
      exact Q.continuous.comp ((continuous_projIcc (h := zero_le_one)).comp
        (continuous_id.div_const L))
    · change cubicalRadius (Pf 0 - z) = r / 2
      rw [hP0]; exact hr0
    · change cubicalRadius (Pf L - z) = 3 * r
      rw [hPL]; exact hr1
    · change cubicalRadius (Pf (L * u') - z) = r
      rw [hPat]; exact hru
    · change cubicalRadius (Pf (L * v') - z) = 2 * r
      rw [hPat]; exact hrv
    · intro t ht
      change r ≤ cubicalRadius (Pf t - z) ∧ cubicalRadius (Pf t - z) ≤ 2 * r
      have ht1 : u' ≤ t / L := (le_div_iff₀ hL).2 (by linarith [ht.1])
      have ht2 : t / L ≤ v' := (div_le_iff₀ hL).2 (by linarith [ht.2])
      have hcl : max u' (min v' (t / L)) = t / L := by
        rw [min_eq_right ht2, max_eq_right ht1]
      have := hmid (t / L)
      rw [hcl] at this
      exact this
    · change ENNReal.ofReal c * A.len Pf (L * u') (L * v') < B.internal K (P (L * u'), P (L * v'))
      rw [e24_unitSpeed_len A hunit (by positivity) (by nlinarith) (by nlinarith),
        ← e24_csi_eq_internal B K (P (L * u')) (P (L * v'))]
      change ENNReal.ofReal c * ENNReal.ofReal (L * v' - L * u') <
        Appendix.constrainedSpeedInf (fun x y => B (x, y)) K (Pf (L * u')) (Pf (L * v'))
      rw [hPat, hPat, ← mul_sub]
      exact hwit

end Deterministic

/-! ## Measurability: a Borel set of codes and A.8 -/

section Measurability

variable {d : ℕ}

local instance e24CurveMeas : MeasurableSpace (E24Curve d) := borel _
local instance e24CurveBorel : BorelSpace (E24Curve d) := ⟨rfl⟩

/-- The witness data: length, two times, curve code. -/
abbrev E24Data (d : ℕ) := ℝ × ℝ × ℝ × E24Curve d

theorem e24_isCompact_cappedConstraint (z : Space d) (r : ℝ) :
    IsCompact (cappedConstraint z r) := by
  have hc : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hcl : IsClosed (cappedConstraint z r) :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  refine (isCompact_closedBall z (Real.sqrt d * |4 * r|)).of_isClosed_subset hcl ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_sqrt_mul_cubicalRadius _).trans
    (mul_le_mul_of_nonneg_left (hx.2.trans (le_abs_self _)) (Real.sqrt_nonneg _))

/-- `{f ≤ g}` is closed for `f` lower semicontinuous and `g` continuous. -/
theorem e24_isClosed_lsc_le {X : Type*} [TopologicalSpace X] {f g : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hg : Continuous g) : IsClosed {x | f x ≤ g x} := by
  have hopen : IsOpen {x | g x < f x} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨m, hm1, hm2⟩ := exists_between (show g x < f x from hx)
    have h1 : ∀ᶠ y in 𝓝 x, m < f y := hf x m hm2
    have h2 : ∀ᶠ y in 𝓝 x, g y < m := hg.continuousAt.eventually (gt_mem_nhds hm1)
    filter_upwards [h1, h2] with y h1' h2'
    exact h2'.trans h1'
  have := hopen.isClosed_compl
  simpa only [compl_ofPred, not_lt] using this

/-- **The set of code-level witnesses is Borel**, for any Polish code space with jointly lower
semicontinuous evaluations (A.4) and a continuous unit. -/
theorem e24_measurableSet_codeWitness {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (evA evB : S → Space d → Space d → ℝ≥0∞)
    (hevA : LowerSemicontinuous (fun p : S × (Space d × Space d) => evA p.1 p.2.1 p.2.2))
    (hevB : LowerSemicontinuous (fun p : S × (Space d × Space d) => evB p.1 p.2.1 p.2.2))
    (us : S → ℝ) (hus : Continuous us) (z : Space d) (r c AH : ℝ) :
    MeasurableSet {q : S × E24Data d |
      e24CodeWitness z r c AH (evA q.1) (evB q.1) (us q.1) q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2} := by
  classical
  set K := cappedConstraint z r with hK
  have hKc : IsCompact K := e24_isCompact_cappedConstraint z r
  have hQ : Continuous (fun q : S × E24Data d => q.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hL : Continuous (fun q : S × E24Data d => q.2.1) := continuous_fst.comp continuous_snd
  have hu : Continuous (fun q : S × E24Data d => q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hv : Continuous (fun q : S × E24Data d => q.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hs : Continuous (fun q : S × E24Data d => us q.1) := hus.comp continuous_fst
  have hp01 : Continuous e24p01 := continuous_projIcc (h := zero_le_one)
  have hevalt : ∀ g : S × E24Data d → ℝ, Continuous g →
      Continuous (fun q : S × E24Data d => q.2.2.2.2 (e24p01 (g q))) := fun g hg =>
    Continuous.eval hQ (hp01.comp hg)
  have hevalc : ∀ τ : Icc (0 : ℝ) 1, Continuous (fun q : S × E24Data d => q.2.2.2.2 τ) :=
    fun τ => (continuous_eval_const τ).comp hQ
  have hrad : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hcsA := Appendix.lowerSemicontinuous_constrainedSpeedInf evA hevA hKc
  have hcsB := Appendix.lowerSemicontinuous_constrainedSpeedInf evB hevB hKc
  have hcs : ∀ (ev : S → Space d → Space d → ℝ≥0∞),
      LowerSemicontinuous (fun p : S × (Space d × Space d) =>
        Appendix.constrainedSpeedInf (ev p.1) K p.2.1 p.2.2) →
      ∀ g₁ g₂ : S × E24Data d → ℝ, Continuous g₁ → Continuous g₂ →
      Measurable (fun q : S × E24Data d => Appendix.constrainedSpeedInf (ev q.1) K
        (q.2.2.2.2 (e24p01 (g₁ q))) (q.2.2.2.2 (e24p01 (g₂ q)))) := by
    intro ev hev g₁ g₂ hg₁ hg₂
    have hc : Continuous (fun q : S × E24Data d =>
        (q.1, (q.2.2.2.2 (e24p01 (g₁ q)), q.2.2.2.2 (e24p01 (g₂ q))))) :=
      continuous_fst.prodMk ((hevalt g₁ hg₁).prodMk (hevalt g₂ hg₂))
    exact (hev.comp hc).measurable
  have hDm : Appendix.DistanceEvaluationMeasurable (fun q : S × E24Data d => evA q.1) := by
    unfold Appendix.DistanceEvaluationMeasurable
    exact hevA.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDt : ∀ q : S × E24Data d,
      LowerSemicontinuous (fun xy : Space d × Space d => evA q.1 xy.1 xy.2) :=
    fun q => LowerSemicontinuous.comp hevA (continuous_const.prodMk continuous_id)
  have hlen : Measurable (fun q : S × E24Data d =>
      HigherDimLQGMetric.curveLengthWith (evA q.1) (IccExtend zero_le_one q.2.2.2.2) 0 1) :=
    Appendix.measurable_curveCode_length zero_le_one (fun q : S × E24Data d => evA q.1)
      (fun q => q.2.2.2.2) hDt hDm (fun t => (hevalc t).measurable)
  have hLip : IsClosed {q : S × E24Data d | ∀ τ τ' : Icc (0 : ℝ) 1,
      evA q.1 (q.2.2.2.2 τ) (q.2.2.2.2 τ') ≤ ENNReal.ofReal (q.2.1 * dist τ τ')} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun τ => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun τ' => ?_
    have hc : Continuous (fun q : S × E24Data d => (q.1, (q.2.2.2.2 τ, q.2.2.2.2 τ'))) :=
      continuous_fst.prodMk ((hevalc τ).prodMk (hevalc τ'))
    exact e24_isClosed_lsc_le (hevA.comp hc)
      (ENNReal.continuous_ofReal.comp (hL.mul continuous_const))
  have hInK : IsClosed {q : S × E24Data d | ∀ τ, q.2.2.2.2 τ ∈ K} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun τ => hKc.isClosed.preimage (hevalc τ)
  have hMid : IsClosed {q : S × E24Data d | ∀ τ : ℝ,
      r ≤ cubicalRadius (q.2.2.2.2 (e24p01 (max q.2.2.1 (min q.2.2.2.1 τ))) - z) ∧
      cubicalRadius (q.2.2.2.2 (e24p01 (max q.2.2.1 (min q.2.2.2.1 τ))) - z) ≤ 2 * r} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun τ => ?_
    have hc : Continuous (fun q : S × E24Data d =>
        cubicalRadius (q.2.2.2.2 (e24p01 (max q.2.2.1 (min q.2.2.2.1 τ))) - z)) :=
      hrad.comp (hevalt _ (hu.max (hv.min continuous_const)))
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hm1 : Measurable (fun q : S × E24Data d => q.2.1) := hL.measurable
  have hmu : Measurable (fun q : S × E24Data d => q.2.2.1) := hu.measurable
  have hmv : Measurable (fun q : S × E24Data d => q.2.2.2.1) := hv.measurable
  have hms : Measurable (fun q : S × E24Data d => us q.1) := hs.measurable
  have hrc : ∀ g : S × E24Data d → ℝ, Continuous g →
      Measurable (fun q : S × E24Data d => cubicalRadius (q.2.2.2.2 (e24p01 (g q)) - z)) :=
    fun g hg => (hrad.comp (hevalt g hg)).measurable
  rw [measurableSet_setOfPred]
  unfold e24CodeWitness
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hm1)) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_le hm1 (measurable_const.mul hms))) ?_
  refine Measurable.and (measurableSet_setOfPred.1 hInK.measurableSet) ?_
  refine Measurable.and (measurableSet_setOfPred.1 hLip.measurableSet) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun hlen (ENNReal.measurable_ofReal.comp hm1))) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun hlen (hcs evA hcsA _ _ continuous_const continuous_const))) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun (hrc _ continuous_const) measurable_const)) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun (hrc _ continuous_const) measurable_const)) ?_
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_le measurable_const hmu)) ?_
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt hmu hmv)) ?_
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_le hmv measurable_const)) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun (hrc _ hu) measurable_const)) ?_
  refine Measurable.and (measurableSet_setOfPred.1
    (measurableSet_eq_fun (hrc _ hv) measurable_const)) ?_
  refine Measurable.and (measurableSet_setOfPred.1 hMid.measurableSet) ?_
  exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_const.mul
    (ENNReal.measurable_ofReal.comp (hm1.mul (hmv.sub hmu)))) (hcs evB hcsB _ _ hu hv))

/-- The metric codes: the two A.4 epigraphs and the unit. -/
abbrev E24Codes (d : ℕ) :=
  Appendix.EpigraphFun (Space d × Space d) × Appendix.EpigraphFun (Space d × Space d) × ℝ

/-- **The capped-witness event is null-measurable** for any two Borel rules (A.8 on the Borel
code set of `e24_measurableSet_codeWitness`, pulled back along the Borel code map). -/
theorem e24_nullMeasurable_cappedEvent (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (c : ℝ → ℝ) (z : Space p.d) (R cc AH : ℝ) :
    NullMeasurableSet (s18CappedEvent p D E c z R cc AH) (i11Law p) := by
  let σ : Distribution p.d → E24Codes p.d := fun h =>
    (epi (D h), epi (E h), i11RawUnit p c R z h)
  have hs : Measurable (fun h : Distribution p.d => i11RawUnit p c R z h) :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left R z)))
  have hσ : Measurable σ := hD.prodMk (hE.prodMk hs)
  let evA : E24Codes p.d → Space p.d → Space p.d → ℝ≥0∞ := fun q x y => q.1 (x, y)
  let evB : E24Codes p.d → Space p.d → Space p.d → ℝ≥0∞ := fun q x y => q.2.1 (x, y)
  have hevA : LowerSemicontinuous (fun p : E24Codes p.d × (Space p.d × Space p.d) =>
      evA p.1 p.2.1 p.2.2) := by
    have hc : Continuous (fun p : E24Codes p.d × (Space p.d × Space p.d) =>
        (p.1.1, (p.2.1, p.2.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  have hevB : LowerSemicontinuous (fun p : E24Codes p.d × (Space p.d × Space p.d) =>
      evB p.1 p.2.1 p.2.2) := by
    have hc : Continuous (fun p : E24Codes p.d × (Space p.d × Space p.d) =>
        (p.1.2.1, (p.2.1, p.2.2))) :=
      (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  have hus : Continuous (fun q : E24Codes p.d => q.2.2) := continuous_snd.comp continuous_snd
  set W := {q : E24Codes p.d × E24Data p.d |
      e24CodeWitness z R cc AH (evA q.1) (evB q.1) q.1.2.2 q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2} with hWdef
  have hW : MeasurableSet W :=
    e24_measurableSet_codeWitness evA evB hevA hevB (fun q => q.2.2) hus z R cc AH
  have hpre : s18CappedEvent p D E c z R cc AH = σ ⁻¹' (Prod.fst '' W) := by
    ext h
    simp only [s18CappedEvent, mem_ofPred_eq, mem_preimage, mem_image, hWdef]
    rw [e24_cappedWitness_iff_code]
    constructor
    · rintro ⟨L, u, v, Q, hw⟩
      exact ⟨(σ h, (L, u, v, Q)), hw, rfl⟩
    · rintro ⟨⟨q, L, u, v, Q⟩, hw, hq⟩
      simp only at hq
      subst hq
      exact ⟨L, u, v, Q, hw⟩
  rw [hpre]
  have hproj := ((Appendix.lemmaA8_borel_projection hW).2 ((i11Law p).map σ)
    inferInstance).1
  exact hproj.preimage (hσ.quasiMeasurePreserving (i11Law p))

end Measurability

end PositiveQMetric
