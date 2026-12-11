import PositiveQMetric.S18.O17LocDet
import PositiveQMetric.Appendix.A12Compact
import PositiveQMetric.Appendix.A9Speed

/-!
# O17-Loc, code form: the all-arm property through constrained internal distances

For a lower semicontinuous metric `A` on a Hausdorff space whose identity map `A.val` is
continuous, and a compact constraint `K`, the all-arm property `S15.AllArmAnnulus A H O univ K C`
(arms and connectors constrained to `K`) is equivalent to a statement about **codes**: for all
Euclidean-continuous unit-time curves `P, Q : C(I, X)` with `K`-valued range, ends in `H` and
outside `O`, and `A`-speed bounds `LP, LQ` (`Appendix.MetricSpeedBound`), the minimal
`K`-constrained distance between them, `o17locConn A K P Q = ⨅_{u,v} csi_K(P u, Q v)` (A.2's
constrained speed infimum), is at most `C (LP + LQ)` (`o17loc_allArm_iff_code`).

Ingredients:
* `o17loc_csi_attained`: the constrained speed infimum is attained on a compact constraint
  (product compactness of `I → K`, as in A.2's `isClosed_constrained_speed_feasible`, and a
  directed intersection of closed sets);
* `o17loc_csi_le_len`: it is at most the length of any connecting curve in `K`;
* `o17loc_conn_attained`: the infimum over the pair of times is attained (lower semicontinuity on
  `I × I`);
* `o17loc_code_of_arm`: an arm of finite length has a constant-speed code with the same ends, a
  range inside the arm's image and speed bound equal to its length (length parametrization,
  Euclidean continuity from `A.val`).

This is the deterministic half of the null-measurability of `t18o17ShellWin`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal NNReal
open LQGMetric.MetricGeometry

section Code

variable {X : Type*} [TopologicalSpace X]

/-- A.2's constrained speed infimum of an extended metric in `K`. -/
def o17locCSI (A : ExtMetric X) (K : Set X) (x y : X) : ℝ≥0∞ :=
  Appendix.constrainedSpeedInf (fun x y => A (x, y)) K x y

/-- The minimal `K`-constrained distance between two codes. -/
def o17locConn (A : ExtMetric X) (K : Set X) (P Q : C(unitInterval, X)) : ℝ≥0∞ :=
  ⨅ uv : unitInterval × unitInterval, o17locCSI A K (P uv.1) (Q uv.2)

/-- Arm codes: `K`-valued range, start in `H`, end outside `O`, `A`-speed at most `L`. -/
def O17LocArm (A : ExtMetric X) (H O K : Set X) (P : C(unitInterval, X)) (L : ℝ≥0) : Prop :=
  (∀ t, P t ∈ K) ∧ P 0 ∈ H ∧ P 1 ∉ O ∧
    Appendix.MetricSpeedBound (fun x y => A (x, y)) (IccExtend zero_le_one P) L 0 1

theorem o17loc_edist_unit_le_one (s t : unitInterval) : edist s t ≤ 1 := by
  rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_one.2 ?_
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]

/-- **The constrained speed infimum is attained on a compact constraint.** -/
theorem o17loc_csi_attained [T2Space X] {δ : X → X → ℝ≥0∞}
    (hδ : LowerSemicontinuous (fun q : X × X => δ q.1 q.2)) {K : Set X} (hK : IsCompact K)
    {x y : X} {c : ℝ≥0} (h : Appendix.constrainedSpeedInf δ K x y ≤ c) :
    ∃ P : unitInterval → K, (P 0 : X) = x ∧ (P 1 : X) = y ∧
      ∀ s t, δ (P s) (P t) ≤ c * edist s t := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : {ε : ℝ≥0 // 0 < ε} → Set (unitInterval → K) := fun ε =>
    {P | (P 0 : X) = x ∧ (P 1 : X) = y ∧
      ∀ s t, δ (P s) (P t) ≤ ((c + ε.1 : ℝ≥0) : ℝ≥0∞) * edist s t}
  have hclosed : ∀ ε, IsClosed (F ε) := by
    intro ε
    have heq : {P : unitInterval → K |
        ∀ s t, δ (P s) (P t) ≤ ((c + ε.1 : ℝ≥0) : ℝ≥0∞) * edist s t} =
        ⋂ s, ⋂ t, (fun P : unitInterval → K => ((P s : X), (P t : X))) ⁻¹'
          ((fun q : X × X => δ q.1 q.2) ⁻¹' Iic (((c + ε.1 : ℝ≥0) : ℝ≥0∞) * edist s t)) := by
      ext P
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic]
    have h3 : IsClosed {P : unitInterval → K |
        ∀ s t, δ (P s) (P t) ≤ ((c + ε.1 : ℝ≥0) : ℝ≥0∞) * edist s t} := by
      rw [heq]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        (hδ.isClosed_preimage _).preimage (by fun_prop)
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter h3)
  have hne : ∀ ε, (F ε).Nonempty := by
    intro ε
    have hlt : Appendix.constrainedSpeedInf δ K x y < ((c + ε.1 : ℝ≥0) : ℝ≥0∞) := by
      refine h.trans_lt ?_
      exact_mod_cast (lt_add_of_pos_right c ε.2)
    unfold Appendix.constrainedSpeedInf at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨c', P, h0, h1, hP, hc'⟩ := hlt
    refine ⟨P, h0, h1, fun s t => (hP s t).trans ?_⟩
    exact mul_le_mul' (by exact_mod_cast hc'.le) le_rfl
  have hdir : Directed (· ⊇ ·) F := by
    intro ε₁ ε₂
    refine ⟨⟨min ε₁.1 ε₂.1, lt_min ε₁.2 ε₂.2⟩, ?_, ?_⟩
    · rintro P ⟨h0, h1, hP⟩
      refine ⟨h0, h1, fun s t => (hP s t).trans ?_⟩
      exact mul_le_mul' (ENNReal.coe_le_coe.2 (add_le_add le_rfl (min_le_left ε₁.1 ε₂.1))) le_rfl
    · rintro P ⟨h0, h1, hP⟩
      refine ⟨h0, h1, fun s t => (hP s t).trans ?_⟩
      exact mul_le_mul' (ENNReal.coe_le_coe.2 (add_le_add le_rfl (min_le_right ε₁.1 ε₂.1))) le_rfl
  have : Nonempty {ε : ℝ≥0 // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne
    (fun ε => (hclosed ε).isCompact) hclosed
  rw [mem_iInter] at hP
  obtain ⟨h0, h1, -⟩ := hP ⟨1, one_pos⟩
  refine ⟨P, h0, h1, fun s t => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_⟩
  obtain ⟨-, -, hPε⟩ := hP ⟨ε, hε⟩
  refine (hPε s t).trans ?_
  have he := o17loc_edist_unit_le_one s t
  calc ((c + ε : ℝ≥0) : ℝ≥0∞) * edist s t = (c : ℝ≥0∞) * edist s t + (ε : ℝ≥0∞) * edist s t := by
        rw [ENNReal.coe_add, add_mul]
    _ ≤ (c : ℝ≥0∞) * edist s t + (ε : ℝ≥0∞) * 1 := by gcongr
    _ = (c : ℝ≥0∞) * edist s t + ε := by rw [mul_one]

/-- **The constrained speed infimum is at most the length of a connecting curve in `K`.** -/
theorem o17loc_csi_le_len {A : ExtMetric X} {K : Set X} {γ : ℝ → X} {e f : ℝ}
    (hγ : A.IsCurve γ e f) (hK : MapsTo γ (Icc e f) K) :
    o17locCSI A K (γ e) (γ f) ≤ A.len γ e f := by
  have h := Appendix.constrainedSpeedInf_eq_internalEDist (X := A.Space) (K : Set A.Space)
    (A.pt (γ e)) (A.pt (γ f))
  unfold o17locCSI
  refine (le_of_eq h).trans ?_
  exact internalEDist_le_curveLength hγ.1 hγ.2 (fun t ht => hK ht)

/-- The constrained speed infimum of a lower semicontinuous metric is lower semicontinuous. -/
theorem o17loc_csi_lsc [T2Space X] {A : ExtMetric X}
    (hA : LowerSemicontinuous (fun q : X × X => A q)) {K : Set X} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : X × X => o17locCSI A K q.1 q.2) := by
  have hD : LowerSemicontinuous (fun p : Unit × (X × X) => A (p.2.1, p.2.2)) := by
    have h1 : Continuous (fun p : Unit × (X × X) => p.2) := continuous_snd
    exact hA.comp h1
  have h := Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (_ : Unit) (x y : X) => A (x, y)) hD hK
  have h2 : Continuous (fun q : X × X => ((), q)) := continuous_const.prodMk continuous_id
  have h3 := h.comp h2
  have e : (fun q : X × X => o17locCSI A K q.1 q.2) =
      ((fun p : Unit × (X × X) => Appendix.constrainedSpeedInf
        ((fun (_ : Unit) (x y : X) => A (x, y)) p.1) K p.2.1 p.2.2) ∘
          fun q : X × X => ((), q)) := rfl
  rw [e]
  exact h3

/-- **The infimum over the pair of times is attained.** -/
theorem o17loc_conn_attained [T2Space X] {A : ExtMetric X}
    (hA : LowerSemicontinuous (fun q : X × X => A q)) {K : Set X} (hK : IsCompact K)
    (P Q : C(unitInterval, X)) :
    ∃ uv : unitInterval × unitInterval, o17locCSI A K (P uv.1) (Q uv.2) = o17locConn A K P Q := by
  have hc : Continuous (fun uv : unitInterval × unitInterval => (P uv.1, Q uv.2)) := by
    fun_prop
  have hf0 := (o17loc_csi_lsc hA hK).comp hc
  have e : (fun uv : unitInterval × unitInterval => o17locCSI A K (P uv.1) (Q uv.2)) =
      ((fun q : X × X => o17locCSI A K q.1 q.2) ∘
        fun uv : unitInterval × unitInterval => (P uv.1, Q uv.2)) := rfl
  have hf : LowerSemicontinuous (fun uv : unitInterval × unitInterval =>
      o17locCSI A K (P uv.1) (Q uv.2)) := by
    rw [e]; exact hf0
  obtain ⟨a, -, ha⟩ := (hf.lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
  refine ⟨a, le_antisymm (le_iInf fun b => ha (mem_univ b)) (iInf_le _ a)⟩

/-- A path of `δ`-speed `c` gives an `A`-curve on `[0,1]` of length `≤ c`. -/
theorem o17loc_curve_of_speed {A : ExtMetric X} {K : Set X} {c : ℝ≥0}
    (P : unitInterval → K) (hP : ∀ s t, A ((P s : X), (P t : X)) ≤ c * edist s t) :
    A.IsCurve (fun τ => (P (projIcc 0 1 zero_le_one τ) : X)) 0 1 ∧
      MapsTo (fun τ => (P (projIcc 0 1 zero_le_one τ) : X)) (Icc 0 1) K ∧
      A.len (fun τ => (P (projIcc 0 1 zero_le_one τ) : X)) 0 1 ≤ c := by
  set γ : ℝ → X := fun τ => (P (projIcc 0 1 zero_le_one τ) : X) with hγ
  have hL : LipschitzOnWith c (A.pt ∘ γ) (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    have e1 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs⟩ := projIcc_of_mem _ hs
    have e2 : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem _ ht
    have := hP ⟨s, hs⟩ ⟨t, ht⟩
    rw [Subtype.edist_eq] at this
    show A ((P (projIcc 0 1 zero_le_one s) : X), (P (projIcc 0 1 zero_le_one t) : X)) ≤
      c * edist s t
    rw [e1, e2]
    exact this
  refine ⟨⟨zero_le_one, hL.continuousOn⟩, fun τ _ => (P _).2, ?_⟩
  have hv := hL.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  have hv' : eVariationOn (A.pt ∘ γ) (Icc (0 : ℝ) 1) ≤ c := by
    simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one] using hv
  exact hv'

/-- **Codes of arms.** An `A`-curve of finite length with `A.val` continuous has a code
(Euclidean-continuous unit-time curve) with the same ends, range inside its image, and `A`-speed
equal to its length. -/
theorem o17loc_code_of_arm {A : ExtMetric X} (hval : Continuous A.val) {P : ℝ → X} {a b : ℝ}
    (hP : A.IsCurve P a b) (hfin : A.len P a b < ∞) :
    ∃ P' : C(unitInterval, X), P' 0 = P a ∧ P' 1 = P b ∧
      (∀ t, ∃ τ ∈ Icc a b, P' t = P τ) ∧
      Appendix.MetricSpeedBound (fun x y => A (x, y)) (IccExtend zero_le_one P')
        (A.len P a b).toNNReal 0 1 ∧
      ((A.len P a b).toNNReal : ℝ≥0∞) = A.len P a b := by
  have hab := hP.1
  have hfin' : curveLength (A.pt ∘ P) a b ≠ ∞ := hfin.ne
  set L : ℝ := (curveLength (A.pt ∘ P) a b).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have himg := variationOnFromTo_image_Icc hab hP.2 hfin'
  have hlip := lipschitzOnWith_lengthParam hab hP.2 hfin'
  set G : ℝ → A.Space := lengthParam (A.pt ∘ P) a b with hGdef
  have hmapsL : ∀ t : unitInterval, L * (t : ℝ) ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg hL0 t.2.1, mul_le_of_le_one_right hL0 t.2.2⟩
  have hGc : ContinuousOn G (Icc 0 L) := hlip.continuousOn
  have hcont : Continuous fun t : unitInterval => A.val (G (L * (t : ℝ))) := by
    refine hval.comp ?_
    refine hGc.comp_continuous (by fun_prop) hmapsL
  let P' : C(unitInterval, X) := ⟨fun t => A.val (G (L * (t : ℝ))), hcont⟩
  have hGP : ∀ u ∈ Icc 0 L, ∃ τ ∈ Icc a b, A.val (G u) = P τ := by
    intro u hu
    rw [← himg] at hu
    obtain ⟨τ, hτ, rfl⟩ := hu
    exact ⟨τ, hτ, lengthParam_variationOnFromTo hfin' hτ⟩
  have hσa : variationOnFromTo (A.pt ∘ P) (Icc a b) a a = 0 := variationOnFromTo.self _ _ _
  have hσb : variationOnFromTo (A.pt ∘ P) (Icc a b) a b = L := by
    rw [variationOnFromTo.eq_of_le _ _ hab, inter_self]
    rfl
  have hP'0 : P' 0 = P a := by
    show A.val (G (L * ((0 : unitInterval) : ℝ))) = P a
    rw [Set.Icc.coe_zero, mul_zero, ← hσa]
    exact lengthParam_variationOnFromTo hfin' ⟨le_rfl, hab⟩
  have hP'1 : P' 1 = P b := by
    show A.val (G (L * ((1 : unitInterval) : ℝ))) = P b
    rw [Set.Icc.coe_one, mul_one, ← hσb]
    exact lengthParam_variationOnFromTo hfin' ⟨hab, le_rfl⟩
  have hlen : ((A.len P a b).toNNReal : ℝ≥0∞) = A.len P a b := ENNReal.coe_toNNReal hfin.ne
  refine ⟨P', hP'0, hP'1, fun t => hGP _ (hmapsL t), ?_, hlen⟩
  intro s hs t ht
  rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
  have h1 := hlip (hmapsL ⟨s, hs⟩) (hmapsL ⟨t, ht⟩)
  show edist (G (L * s)) (G (L * t)) ≤ _
  refine h1.trans ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, Real.dist_eq,
    ← mul_sub, abs_mul, abs_of_nonneg hL0]
  apply le_of_eq
  congr 1

/-- **The code form of the all-arm property** (compact constraint, buffer `univ`). -/
theorem o17loc_allArm_iff_code [T2Space X] {A : ExtMetric X}
    (hA : LowerSemicontinuous (fun q : X × X => A q)) (hval : Continuous A.val)
    {H O K : Set X} (hK : IsCompact K) (C : ℝ) :
    S15.AllArmAnnulus A H O univ K C ↔
      ∀ (P Q : C(unitInterval, X)) (LP LQ : ℝ≥0), O17LocArm A H O K P LP →
        O17LocArm A H O K Q LQ → o17locConn A K P Q ≤ ENNReal.ofReal C * ((LP : ℝ≥0∞) + LQ) := by
  constructor
  · intro hAA P Q LP LQ hP hQ
    -- the codes as arms on `[0, 1]`
    have harm : ∀ (R : C(unitInterval, X)) (LR : ℝ≥0), O17LocArm A H O K R LR →
        A.IsCurve (IccExtend zero_le_one R) 0 1 ∧
        ContinuousOn (IccExtend zero_le_one R) (Icc 0 1) ∧
        A.len (IccExtend zero_le_one R) 0 1 ≤ LR ∧
        MapsTo (IccExtend zero_le_one R) (Icc 0 1) K ∧
        IccExtend zero_le_one R 0 ∈ H ∧ IccExtend zero_le_one R 1 ∉ O := by
      intro R LR hR
      have hL : LipschitzOnWith LR (A.pt ∘ IccExtend zero_le_one R) (Icc (0 : ℝ) 1) := by
        intro s hs t ht
        have := hR.2.2.2 s hs t ht
        show A (IccExtend zero_le_one R s, IccExtend zero_le_one R t) ≤ LR * edist s t
        refine this.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, edist_dist]
      refine ⟨⟨zero_le_one, hL.continuousOn⟩, R.continuous.Icc_extend'.continuousOn, ?_,
        fun t ht => by rw [IccExtend_of_mem _ _ ht]; exact hR.1 _, ?_, ?_⟩
      · have hv := hL.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
        have hv' : eVariationOn (A.pt ∘ IccExtend zero_le_one R) (Icc (0 : ℝ) 1) ≤ LR := by
          simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
            mul_one] using hv
        exact hv'
      · rw [IccExtend_left]; exact hR.2.1
      · rw [IccExtend_right]; exact hR.2.2.1
    obtain ⟨hPc, hPe, hPl, hPK, hP0, hP1⟩ := harm P LP hP
    obtain ⟨hQc, hQe, hQl, hQK, hQ0, hQ1⟩ := harm Q LQ hQ
    obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγK, h1, h2, h3⟩ :=
      hAA _ _ 0 1 0 1 hPc hQc hPe hQe (hPl.trans_lt ENNReal.coe_lt_top)
        (hQl.trans_lt ENNReal.coe_lt_top) hPK hQK hP0 hP1 hQ0 hQ1
    have hγK' : MapsTo γ (Icc e f) K := fun τ hτ => (hγK hτ).2
    calc o17locConn A K P Q ≤ o17locCSI A K (P ⟨u, hu⟩) (Q ⟨v, hv⟩) :=
          iInf_le (fun uv : unitInterval × unitInterval => o17locCSI A K (P uv.1) (Q uv.2))
            (⟨u, hu⟩, ⟨v, hv⟩)
      _ = o17locCSI A K (γ e) (γ f) := by
          rw [h1, h2, IccExtend_of_mem _ _ hu, IccExtend_of_mem _ _ hv]
      _ ≤ A.len γ e f := o17loc_csi_le_len hγ hγK'
      _ ≤ ENNReal.ofReal C * (A.len (IccExtend zero_le_one P) 0 1 +
            A.len (IccExtend zero_le_one Q) 0 1) := h3
      _ ≤ ENNReal.ofReal C * ((LP : ℝ≥0∞) + LQ) := by gcongr
  · intro hcode P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
    obtain ⟨P', hP'0, hP'1, hP'img, hP'spd, hP'len⟩ := o17loc_code_of_arm hval hP hPf
    obtain ⟨Q', hQ'0, hQ'1, hQ'img, hQ'spd, hQ'len⟩ := o17loc_code_of_arm hval hQ hQf
    have hP'arm : O17LocArm A H O K P' (A.len P a b).toNNReal := by
      refine ⟨fun t => ?_, by rw [hP'0]; exact hPa, by rw [hP'1]; exact hPb, hP'spd⟩
      obtain ⟨τ, hτ, e⟩ := hP'img t
      rw [e]; exact hPK hτ
    have hQ'arm : O17LocArm A H O K Q' (A.len Q c e).toNNReal := by
      refine ⟨fun t => ?_, by rw [hQ'0]; exact hQa, by rw [hQ'1]; exact hQb, hQ'spd⟩
      obtain ⟨τ, hτ, e⟩ := hQ'img t
      rw [e]; exact hQK hτ
    have hconn := hcode P' Q' _ _ hP'arm hQ'arm
    rw [hP'len, hQ'len] at hconn
    obtain ⟨uv, huv⟩ := o17loc_conn_attained hA hK P' Q'
    rw [← huv] at hconn
    set B : ℝ≥0∞ := ENNReal.ofReal C * (A.len P a b + A.len Q c e) with hB
    have hBfin : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hPf.ne, hQf.ne⟩)
    have hle : Appendix.constrainedSpeedInf (fun x y => A (x, y)) K (P' uv.1) (Q' uv.2) ≤
        (B.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hBfin]; exact hconn
    obtain ⟨Γ, hΓ0, hΓ1, hΓ⟩ := o17loc_csi_attained (δ := fun x y => A (x, y))
      (hA.comp (show Continuous (fun q : X × X => (q.1, q.2)) by fun_prop)) hK hle
    obtain ⟨hγc, hγK, hγl⟩ := o17loc_curve_of_speed (A := A) Γ hΓ
    obtain ⟨τ₁, hτ₁, e₁⟩ := hP'img uv.1
    obtain ⟨τ₂, hτ₂, e₂⟩ := hQ'img uv.2
    refine ⟨τ₁, hτ₁, τ₂, hτ₂, fun τ => (Γ (projIcc 0 1 zero_le_one τ) : X), 0, 1, hγc,
      fun τ hτ => ⟨mem_univ _, hγK hτ⟩, ?_, ?_, ?_⟩
    · show (Γ (projIcc 0 1 zero_le_one 0) : X) = P τ₁
      rw [projIcc_left]
      exact hΓ0.trans e₁
    · show (Γ (projIcc 0 1 zero_le_one 1) : X) = Q τ₂
      rw [projIcc_right]
      exact hΓ1.trans e₂
    · refine hγl.trans ?_
      rw [ENNReal.coe_toNNReal hBfin]

end Code

end PositiveQMetric

end

#print axioms PositiveQMetric.o17loc_csi_attained
#print axioms PositiveQMetric.o17loc_csi_le_len
#print axioms PositiveQMetric.o17loc_csi_lsc
#print axioms PositiveQMetric.o17loc_conn_attained
#print axioms PositiveQMetric.o17loc_curve_of_speed
#print axioms PositiveQMetric.o17loc_code_of_arm
#print axioms PositiveQMetric.o17loc_allArm_iff_code
