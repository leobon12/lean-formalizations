import PositiveQMetric.S15.CoreLocality
import PositiveQMetric.S15.ArmPassage

/-!
# Properties of the intrinsic local core excess (XR-F03 repair, continued)

* `localCoreExcess_congr`: only the local metric on `K × K` matters;
* `localCoreExcess_const_mul`: positive homogeneity under a constant factor;
* `shortcut_of_localCoreExcess`: (13.1) holds with the intrinsic excess for
  every pair of actual finite crossing arms (connector in the open buffer `U`);
* `localCoreExcess_le_of_admissible`: the intrinsic excess is at most any core
  value admissible in (13.1) with connectors in the compact working set `K`
  (so it is dominated by the retained all-moment core of §12).

Here the local metric is `localRho D U x y = internalEDist (D.pt '' U) (D.pt x) (D.pt y)`,
the actual internal metric of `D` on the buffer `U ⊇ K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S15

/-- Internal distance along a Lipschitz curve inside the constraint. -/
theorem internalEDist_le_of_lipschitzOn {X : Type*} [EMetricSpace X] {Y : Set X}
    {f : ℝ → X} {L : ℝ≥0} {s t : ℝ} (hst : s ≤ t) (hf : LipschitzOnWith L f (Icc s t))
    (hY : MapsTo f (Icc s t) Y) :
    internalEDist Y (f s) (f t) ≤ L * ENNReal.ofReal (t - s) := by
  obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hst hf.continuousOn
  refine (internalEDist_le_pathLength γ (fun u => ?_)).trans ?_
  · obtain ⟨v, hv, hve⟩ := hγrange (mem_range_self u)
    rw [← hve]; exact hY hv
  · rw [hγlen]
    have h := hf.comp_eVariationOn_le (g := id) (s := Icc s t) (fun _ h => h)
    simpa only [curveLength, Function.comp_id, eVariationOn_id_Icc] using h

variable {d : ℕ}

/-- The actual internal metric of `D` on `U`, as a function of points. -/
def localRho (D : ExtMetric (Space d)) (U : Set (Space d)) : Space d → Space d → ℝ≥0∞ :=
  fun x y => internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem le_localRho (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    D (x, y) ≤ localRho D U x y :=
  edist_le_internalEDist (D.pt '' U) (D.pt x) (D.pt y)

/-- A `ρ`-Lipschitz function on the unit interval into `K ⊆ U` is a path of
`D`-length at most its speed. -/
theorem internal_le_constrainedSpeedInf (D : ExtMetric (Space d)) {K U : Set (Space d)}
    (hKU : K ⊆ U) (x y : Space d) :
    internalEDist (D.pt '' U) (D.pt x) (D.pt y) ≤
      Appendix.constrainedSpeedInf (localRho D U) K x y := by
  unfold Appendix.constrainedSpeedInf
  refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
  have hlip : LipschitzWith c (fun t => D.pt (P t)) := fun s t =>
    (le_localRho D U _ _).trans (hP s t)
  let γ : Path (D.pt x) (D.pt y) :=
    { toFun := fun t => D.pt (P t)
      continuous_toFun := hlip.continuous
      source' := by simp [h0]
      target' := by simp [h1] }
  refine (internalEDist_le_pathLength (Y := D.pt '' U) γ
    fun t => ⟨(P t : Space d), hKU (P t).2, rfl⟩).trans ?_
  have hext : LipschitzOnWith c γ.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    rw [γ.extend_apply hs, γ.extend_apply ht]
    exact hlip ⟨s, hs⟩ ⟨t, ht⟩
  have hvar := hext.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [pathLength, curveLength, Function.comp_id, eVariationOn_id_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hvar

/-- Conversely, every finite `K`-constrained path gives a `ρ`-Lipschitz
parametrization of the same speed (arclength reparametrization). -/
theorem constrainedSpeedInf_le_internal (D : ExtMetric (Space d)) {K U : Set (Space d)}
    (hKU : K ⊆ U) (x y : Space d) :
    Appendix.constrainedSpeedInf (localRho D U) K x y ≤
      internalEDist (D.pt '' K) (D.pt x) (D.pt y) := by
  refine le_iInf fun γ => ?_
  by_cases hfin : pathLength γ.1 = ∞
  · rw [hfin]; exact le_top
  obtain ⟨γ', hγ'len, hγ'range, hγ'lip⟩ := exists_lipschitz_path γ.1 hfin
  have hmemK : ∀ u, D.val (γ' u) ∈ K := by
    intro u
    obtain ⟨v, hv⟩ := hγ'range (mem_range_self u)
    obtain ⟨z, hz, hze⟩ := γ.2 v
    rw [← hv, ← hze]; exact hz
  let P : unitInterval → K := fun u => ⟨D.val (γ' u), hmemK u⟩
  have hP0 : (P 0 : Space d) = x := by
    change D.val (γ' 0) = x
    rw [Path.source]; rfl
  have hP1 : (P 1 : Space d) = y := by
    change D.val (γ' 1) = y
    rw [Path.target]; rfl
  have hPlip : ∀ s t : unitInterval, localRho D U (P s) (P t) ≤
      ((pathLength γ.1).toNNReal : ℝ≥0∞) * edist s t := by
    have hext : LipschitzOnWith (pathLength γ.1).toNNReal γ'.extend (Icc (0 : ℝ) 1) := by
      intro s hs t ht
      rw [γ'.extend_apply hs, γ'.extend_apply ht]
      exact hγ'lip ⟨s, hs⟩ ⟨t, ht⟩
    have hmaps : MapsTo γ'.extend (Icc (0 : ℝ) 1) (D.pt '' U) := by
      intro s hs
      rw [γ'.extend_apply hs]
      exact ⟨D.val (γ' ⟨s, hs⟩), hKU (hmemK _), rfl⟩
    have key : ∀ s t : unitInterval, (s : ℝ) ≤ t → localRho D U (P s) (P t) ≤
        ((pathLength γ.1).toNNReal : ℝ≥0∞) * edist s t := by
      intro s t hst
      have h := internalEDist_le_of_lipschitzOn (Y := D.pt '' U) hst
        (hext.mono (Icc_subset_Icc s.2.1 t.2.2)) (hmaps.mono_left (Icc_subset_Icc s.2.1 t.2.2))
      rw [γ'.extend_apply s.2, γ'.extend_apply t.2] at h
      change internalEDist (D.pt '' U) (γ' s) (γ' t) ≤ _
      convert h using 2
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]
    intro s t
    rcases le_total (s : ℝ) t with hst | hts
    · exact key s t hst
    · rw [edist_comm s t]
      change internalEDist (D.pt '' U) (γ' s) (γ' t) ≤ _
      rw [internalEDist_comm]
      exact key t s hts
  have hkey : Appendix.constrainedSpeedInf (localRho D U) K x y ≤
      ((pathLength γ.1).toNNReal : ℝ≥0∞) := by
    unfold Appendix.constrainedSpeedInf
    exact iInf_le_of_le (pathLength γ.1).toNNReal (iInf_le_of_le P (iInf_le_of_le hP0
      (iInf_le_of_le hP1 (iInf_le_of_le hPlip le_rfl))))
  refine hkey.trans ?_
  rw [ENNReal.coe_toNNReal hfin]


/-- The speed formula evaluates the metric only at points of `K`. -/
theorem constrainedSpeedInf_congr {ρ ρ' : Space d → Space d → ℝ≥0∞} {K : Set (Space d)}
    (h : ∀ x ∈ K, ∀ y ∈ K, ρ x y = ρ' x y) (x y : Space d) :
    Appendix.constrainedSpeedInf ρ K x y = Appendix.constrainedSpeedInf ρ' K x y := by
  unfold Appendix.constrainedSpeedInf
  refine iInf_congr fun c => iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ => ?_
  refine iInf_congr_Prop ⟨fun hP s t => ?_, fun hP s t => ?_⟩ (fun _ => rfl)
  · rw [← h _ (P s).2 _ (P t).2]; exact hP s t
  · rw [h _ (P s).2 _ (P t).2]; exact hP s t

/-- **Locality**: the excess depends only on the local metric on `K × K`. -/
theorem localCoreExcess_congr {ρ ρ' : Space d → Space d → ℝ≥0∞}
    {K hole outer : Set (Space d)} (h : ∀ x ∈ K, ∀ y ∈ K, ρ x y = ρ' x y) (ε s : ℝ) :
    localCoreExcess ρ K hole outer ε s = localCoreExcess ρ' K hole outer ε s := by
  unfold localCoreExcess
  refine iSup_congr fun x => ?_
  have hlip : ∀ (M : ℕ) (P : CurveCode d), (∀ t, P t ∈ K) →
      (IsLipCode ρ M P ↔ IsLipCode ρ' M P) := by
    intro M P hP
    constructor
    · intro hl s t; rw [← h _ (hP s) _ (hP t)]; exact hl s t
    · intro hl s t; rw [h _ (hP s) _ (hP t)]; exact hl s t
  refine iSup_congr_Prop ?_ (fun hx => ?_)
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (hlip _ _ h1.1).1 h3, (hlip _ _ h2.1).1 h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (hlip _ _ h1.1).2 h3, (hlip _ _ h2.1).2 h4⟩
  · have hlen : ∀ P : CurveCode d, (∀ t, P t ∈ K) → codeLen ρ P = codeLen ρ' P := by
      intro P hP
      unfold codeLen
      exact HigherDimLQGMetric.curveLengthWith_congr fun u v _ _ _ =>
        h _ (by rw [IccExtend_apply]; exact hP _) _ (by rw [IccExtend_apply]; exact hP _)
    unfold coreExcessValue codeSetDist
    rw [hlen _ hx.1.1, hlen _ hx.2.1.1]
    simp_rw [constrainedSpeedInf_congr h]

/-- One-sided scaling of the constrained speed formula. -/
theorem constrainedSpeedInf_const_mul_le {ρ : Space d → Space d → ℝ≥0∞} {K : Set (Space d)}
    {lam : ℝ≥0∞} (hlam0 : lam ≠ 0) (hlam : lam ≠ ∞) (x y : Space d) :
    Appendix.constrainedSpeedInf (fun a b => lam * ρ a b) K x y ≤
      lam * Appendix.constrainedSpeedInf ρ K x y := by
  set X := Appendix.constrainedSpeedInf (fun a b => lam * ρ a b) K x y
  have hY : lam⁻¹ * X ≤ Appendix.constrainedSpeedInf ρ K x y := by
    unfold Appendix.constrainedSpeedInf
    refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
    have hX : X ≤ ((lam.toNNReal * c : ℝ≥0) : ℝ≥0∞) := by
      change Appendix.constrainedSpeedInf _ K x y ≤ _
      unfold Appendix.constrainedSpeedInf
      refine iInf_le_of_le (lam.toNNReal * c) (iInf_le_of_le P (iInf_le_of_le h0
        (iInf_le_of_le h1 (iInf_le_of_le (fun s t => ?_) le_rfl))))
      calc lam * ρ (P s) (P t) ≤ lam * ((c : ℝ≥0∞) * edist s t) := mul_le_mul_right (hP s t) _
        _ = ((lam.toNNReal * c : ℝ≥0) : ℝ≥0∞) * edist s t := by
            rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hlam, mul_assoc]
    calc lam⁻¹ * X ≤ lam⁻¹ * ((lam.toNNReal * c : ℝ≥0) : ℝ≥0∞) := mul_le_mul_right hX _
      _ = (c : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hlam, ← mul_assoc,
            ENNReal.inv_mul_cancel hlam0 hlam, one_mul]
  calc X = lam * (lam⁻¹ * X) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hlam0 hlam, one_mul]
    _ ≤ lam * Appendix.constrainedSpeedInf ρ K x y := mul_le_mul_right hY _

theorem constrainedSpeedInf_const_mul {ρ : Space d → Space d → ℝ≥0∞} {K : Set (Space d)}
    {lam : ℝ≥0∞} (hlam0 : lam ≠ 0) (hlam : lam ≠ ∞) (x y : Space d) :
    Appendix.constrainedSpeedInf (fun a b => lam * ρ a b) K x y =
      lam * Appendix.constrainedSpeedInf ρ K x y := by
  refine le_antisymm (constrainedSpeedInf_const_mul_le hlam0 hlam x y) ?_
  have hinv0 : lam⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hlam
  have hinv : lam⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hlam0
  have h := constrainedSpeedInf_const_mul_le (ρ := fun a b => lam * ρ a b) (K := K)
    hinv0 hinv x y
  have hsimp : (fun a b => lam⁻¹ * (lam * ρ a b)) = ρ := by
    funext a b; rw [← mul_assoc, ENNReal.inv_mul_cancel hlam0 hlam, one_mul]
  rw [hsimp] at h
  calc lam * Appendix.constrainedSpeedInf ρ K x y
      ≤ lam * (lam⁻¹ * Appendix.constrainedSpeedInf (fun a b => lam * ρ a b) K x y) :=
        mul_le_mul_right h _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hlam0 hlam, one_mul]

/-- The excess as a supremum over code pairs with some common speed bound. -/
theorem localCoreExcess_eq_iSup_exists (ρ : Space d → Space d → ℝ≥0∞)
    (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess ρ K hole outer ε s =
      ⨆ (PQ : CurveCode d × CurveCode d) (_ : IsArmCode K hole outer PQ.1 ∧
        IsArmCode K hole outer PQ.2 ∧ ∃ M : ℕ, IsLipCode ρ M PQ.1 ∧ IsLipCode ρ M PQ.2),
        coreExcessValue ρ K ε s PQ.1 PQ.2 := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => ?_
    exact le_iSup₂_of_le (f := fun (PQ : CurveCode d × CurveCode d) (_ : IsArmCode K hole outer PQ.1 ∧
        IsArmCode K hole outer PQ.2 ∧ ∃ M : ℕ, IsLipCode ρ M PQ.1 ∧ IsLipCode ρ M PQ.2) =>
        coreExcessValue ρ K ε s PQ.1 PQ.2) x.1 ⟨hx.1, hx.2.1, x.2, hx.2.2.1, hx.2.2.2⟩ le_rfl
  · refine iSup_le fun PQ => iSup_le fun ⟨h1, h2, M, h3, h4⟩ => ?_
    exact le_iSup₂_of_le (f := fun (x : (CurveCode d × CurveCode d) × ℕ)
      (_ : AdmissiblePair ρ K hole outer x) => coreExcessValue ρ K ε s x.1.1 x.1.2)
      (PQ, M) ⟨h1, h2, h3, h4⟩ le_rfl

/-- Scaling the speed bound by a finite nonzero factor. -/
theorem exists_lip_const_mul_iff {ρ : Space d → Space d → ℝ≥0∞} {lam : ℝ≥0∞}
    (hlam0 : lam ≠ 0) (hlam : lam ≠ ∞) (P Q : CurveCode d) :
    (∃ M : ℕ, IsLipCode (fun a b => lam * ρ a b) M P ∧ IsLipCode (fun a b => lam * ρ a b) M Q) ↔
      ∃ M : ℕ, IsLipCode ρ M P ∧ IsLipCode ρ M Q := by
  have key : ∀ (μ : ℝ≥0∞) (σ : Space d → Space d → ℝ≥0∞), μ ≠ ∞ →
      (∃ M : ℕ, IsLipCode σ M P ∧ IsLipCode σ M Q) →
      ∃ M : ℕ, IsLipCode (fun a b => μ * σ a b) M P ∧ IsLipCode (fun a b => μ * σ a b) M Q := by
    rintro μ σ hμ ⟨M, hP, hQ⟩
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hμ (ENNReal.natCast_ne_top M))
    have hb : ∀ (R : CurveCode d), IsLipCode σ M R → IsLipCode (fun a b => μ * σ a b) N R :=
      fun R hR s t => calc μ * σ (R s) (R t) ≤ μ * ((M : ℝ≥0∞) * edist s t) :=
            mul_le_mul_right (hR s t) _
        _ = (μ * M) * edist s t := (mul_assoc _ _ _).symm
        _ ≤ (N : ℝ≥0∞) * edist s t := mul_le_mul_left hN.le _
    exact ⟨N, hb P hP, hb Q hQ⟩
  constructor
  · intro h
    have h' := key lam⁻¹ _ (ENNReal.inv_ne_top.mpr hlam0) h
    have hsimp : (fun a b => lam⁻¹ * (lam * ρ a b)) = ρ := by
      funext a b; rw [← mul_assoc, ENNReal.inv_mul_cancel hlam0 hlam, one_mul]
    simpa only [hsimp] using h'
  · exact key lam ρ hlam

/-- **Homogeneity** under a finite nonzero constant factor. -/
theorem localCoreExcess_const_mul (ρ : Space d → Space d → ℝ≥0∞) {lam : ℝ≥0∞}
    (hlam0 : lam ≠ 0) (hlam : lam ≠ ∞) (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess (fun a b => lam * ρ a b) K hole outer ε s =
      lam * localCoreExcess ρ K hole outer ε s := by
  rw [localCoreExcess_eq_iSup_exists, localCoreExcess_eq_iSup_exists, ENNReal.mul_iSup]
  refine iSup_congr fun PQ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr_Prop ?_ (fun _ => ?_)
  · rw [exists_lip_const_mul_iff hlam0 hlam]
  · unfold coreExcessValue codeLen codeSetDist
    simp_rw [constrainedSpeedInf_const_mul hlam0 hlam, HigherDimLQGMetric.curveLengthWith_const_mul]
    rw [← ENNReal.mul_iInf_of_ne hlam0 hlam, ← mul_add, mul_left_comm (ENNReal.ofReal ε),
      ← ENNReal.mul_sub (fun _ _ => hlam), mul_div_assoc]


/-- `ρ`-length of a code with a speed bound `L`. -/
theorem codeLen_le_of_speed {ρ : Space d → Space d → ℝ≥0∞} {P : CurveCode d} {L : ℝ≥0∞}
    (h : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t → ρ (P s) (P t) ≤ L * ENNReal.ofReal (t - s)) :
    codeLen ρ P ≤ L := by
  unfold codeLen HigherDimLQGMetric.curveLengthWith
  calc HigherDimLQGMetric.partitionSup (fun u v => ρ (IccExtend zero_le_one P u)
        (IccExtend zero_le_one P v)) 0 1
      ≤ HigherDimLQGMetric.partitionSup (fun u v => L * edist u v) 0 1 := by
        apply HigherDimLQGMetric.partitionSup_mono
        intro u v hu huv hv
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
        have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
        rw [IccExtend_of_mem _ _ hu', IccExtend_of_mem _ _ hv', edist_dist, Real.dist_eq,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact h ⟨u, hu'⟩ ⟨v, hv'⟩ huv
    _ = L * HigherDimLQGMetric.partitionSup (fun u v => edist u v) 0 1 :=
        HigherDimLQGMetric.partitionSup_const_mul L _ 0 1
    _ = L := by
        have h1 : HigherDimLQGMetric.partitionSup (fun u v : ℝ => edist u v) 0 1 = 1 := by
          have := HigherDimLQGMetric.curveLengthWith_edist (id : ℝ → ℝ) 0 1
          unfold HigherDimLQGMetric.curveLengthWith at this
          simp only [id] at this
          rw [this, curveLength, eVariationOn_id_Icc]
          simp
        rw [h1, mul_one]

/-- **(13.1) with the intrinsic excess.** For every pair of actual finite
crossing arms in `K`, the `U`-constrained connector cost is at most
`ε (len A₁ + len A₂) + s · localCoreExcess`. -/
theorem shortcut_of_localCoreExcess (D : ExtMetric (Space d)) (hval : Continuous D.val)
    {K U hole outer : Set (Space d)} (hKU : K ⊆ U) {ε s : ℝ} (hs : 0 < s)
    {A₁ A₂ : ℝ → Space d} {a b c e : ℝ}
    (h₁ : D.IsCurve A₁ a b) (h₂ : D.IsCurve A₂ c e)
    (hf₁ : D.len A₁ a b < ∞) (hf₂ : D.len A₂ c e < ∞)
    (hK₁ : MapsTo A₁ (Icc a b) K) (hK₂ : MapsTo A₂ (Icc c e) K)
    (hs₁ : A₁ a ∈ hole) (ho₁ : A₁ b ∉ outer) (hs₂ : A₂ c ∈ hole) (ho₂ : A₂ e ∉ outer) :
    (⨅ (t : Icc a b) (t' : Icc c e),
        internalEDist (D.pt '' U) (D.pt (A₁ t)) (D.pt (A₂ t'))) ≤
      ENNReal.ofReal ε * (D.len A₁ a b + D.len A₂ c e) +
        ENNReal.ofReal s * localCoreExcess (localRho D U) K hole outer ε s := by
  -- constant-speed codes of the two arms
  have hcode : ∀ {A : ℝ → Space d} {a b : ℝ}, D.IsCurve A a b → D.len A a b < ∞ →
      MapsTo A (Icc a b) K → ∃ P : CurveCode d, P code0 = A a ∧ P code1 = A b ∧
        (∀ t, ∃ u ∈ Icc a b, P t = A u) ∧
        (∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
          localRho D U (P s) (P t) ≤ D.len A a b * ENNReal.ofReal (t - s)) := by
    intro A a b hA hfA hKA
    obtain ⟨Γ, hΓc, hΓlip, hΓ0, hΓ1, hΓmaps, -⟩ := exists_lipschitz_unit_code D hA hfA
    have hΓe : ContinuousOn Γ (Icc 0 1) := by
      have h := hval.comp_continuousOn hΓc.2
      simpa only [Function.comp_def, D.val_pt] using h
    refine ⟨⟨fun t => Γ t, hΓe.restrict⟩, hΓ0, hΓ1, fun t => ?_, fun s t hst => ?_⟩
    · obtain ⟨u, hu, hue⟩ := hΓmaps t.2
      exact ⟨u, hu, hue.symm⟩
    · have hY : MapsTo (D.pt ∘ Γ) (Icc (s : ℝ) t) (D.pt '' U) := by
        intro v hv
        obtain ⟨u, hu, hue⟩ := hΓmaps (Icc_subset_Icc s.2.1 t.2.2 hv)
        exact ⟨Γ v, by rw [← hue]; exact hKU (hKA hu), rfl⟩
      have h := internalEDist_le_of_lipschitzOn hst
        (hΓlip.mono (Icc_subset_Icc s.2.1 t.2.2)) hY
      rw [ENNReal.coe_toNNReal hfA.ne] at h
      exact h
  obtain ⟨P, hP0, hP1, hPimg, hPlip⟩ := hcode h₁ hf₁ hK₁
  obtain ⟨Q, hQ0, hQ1, hQimg, hQlip⟩ := hcode h₂ hf₂ hK₂
  -- a common natural speed bound
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.add_ne_top.mpr ⟨hf₁.ne, hf₂.ne⟩)
  have hlipM : ∀ (R : CurveCode d) (L : ℝ≥0∞), L ≤ D.len A₁ a b + D.len A₂ c e →
      (∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
        localRho D U (R s) (R t) ≤ L * ENNReal.ofReal (t - s)) → IsLipCode (localRho D U) M R := by
    intro R L hL hR s t
    have key : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
        localRho D U (R s) (R t) ≤ (M : ℝ≥0∞) * edist s t := by
      intro s t hst
      refine (hR s t hst).trans ?_
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_left (hL.trans hM.le) _
    rcases le_total (s : ℝ) t with hst | hts
    · exact key s t hst
    · change internalEDist (D.pt '' U) (D.pt (R s)) (D.pt (R t)) ≤ _
      rw [internalEDist_comm, edist_comm]
      exact key t s hts
  have hKP : ∀ t, P t ∈ K := fun t => by
    obtain ⟨u, hu, hue⟩ := hPimg t; rw [hue]; exact hK₁ hu
  have hKQ : ∀ t, Q t ∈ K := fun t => by
    obtain ⟨u, hu, hue⟩ := hQimg t; rw [hue]; exact hK₂ hu
  have hadm : AdmissiblePair (localRho D U) K hole outer ((P, Q), M) :=
    ⟨⟨hKP, by rw [hP0]; exact hs₁, by rw [hP1]; exact ho₁⟩,
      ⟨hKQ, by rw [hQ0]; exact hs₂, by rw [hQ1]; exact ho₂⟩,
      hlipM P _ le_self_add hPlip, hlipM Q _ le_add_self hQlip⟩
  have hle : coreExcessValue (localRho D U) K ε s P Q ≤
      localCoreExcess (localRho D U) K hole outer ε s :=
    le_iSup₂_of_le (f := fun (x : (CurveCode d × CurveCode d) × ℕ)
      (_ : AdmissiblePair (localRho D U) K hole outer x) =>
        coreExcessValue (localRho D U) K ε s x.1.1 x.1.2) ((P, Q), M) hadm le_rfl
  -- comparison of the two set distances and of the lengths
  have hdist : (⨅ (t : Icc a b) (t' : Icc c e),
      internalEDist (D.pt '' U) (D.pt (A₁ t)) (D.pt (A₂ t'))) ≤
        codeSetDist (localRho D U) K P Q := by
    refine le_iInf fun uv => ?_
    obtain ⟨u, hu, hue⟩ := hPimg uv.1
    obtain ⟨v, hv, hve⟩ := hQimg uv.2
    refine (iInf₂_le (f := fun (t : Icc a b) (t' : Icc c e) =>
      internalEDist (D.pt '' U) (D.pt (A₁ t)) (D.pt (A₂ t'))) ⟨u, hu⟩ ⟨v, hv⟩).trans ?_
    rw [← hue, ← hve]
    exact internal_le_constrainedSpeedInf D hKU _ _
  have hlenP : codeLen (localRho D U) P ≤ D.len A₁ a b := codeLen_le_of_speed hPlip
  have hlenQ : codeLen (localRho D U) Q ≤ D.len A₂ c e := codeLen_le_of_speed hQlip
  have hsne : ENNReal.ofReal s ≠ 0 := by simpa using hs
  calc (⨅ (t : Icc a b) (t' : Icc c e),
        internalEDist (D.pt '' U) (D.pt (A₁ t)) (D.pt (A₂ t')))
      ≤ codeSetDist (localRho D U) K P Q := hdist
    _ ≤ ENNReal.ofReal ε * (codeLen (localRho D U) P + codeLen (localRho D U) Q) +
        (codeSetDist (localRho D U) K P Q -
          ENNReal.ofReal ε * (codeLen (localRho D U) P + codeLen (localRho D U) Q)) :=
        le_add_tsub
    _ = ENNReal.ofReal ε * (codeLen (localRho D U) P + codeLen (localRho D U) Q) +
        ENNReal.ofReal s * coreExcessValue (localRho D U) K ε s P Q := by
        rw [coreExcessValue, ENNReal.mul_div_cancel hsne ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ε * (D.len A₁ a b + D.len A₂ c e) +
        ENNReal.ofReal s * localCoreExcess (localRho D U) K hole outer ε s := by
        gcongr

/-- **Domination.** Any core value admissible in (13.1) for all unit-interval
crossing arms in `K` (connector constrained to the compact working set `K`)
bounds the intrinsic excess. -/
theorem localCoreExcess_le_of_admissible (D : ExtMetric (Space d))
    {K U hole outer : Set (Space d)} (hKU : K ⊆ U) {ε s : ℝ} (hs : 0 < s) {Y : ℝ≥0∞}
    (hY : ∀ (A₁ A₂ : ℝ → Space d), D.IsCurve A₁ 0 1 → D.IsCurve A₂ 0 1 →
      ContinuousOn A₁ (Icc 0 1) → ContinuousOn A₂ (Icc 0 1) →
      D.len A₁ 0 1 < ∞ → D.len A₂ 0 1 < ∞ → MapsTo A₁ (Icc 0 1) K → MapsTo A₂ (Icc 0 1) K →
      A₁ 0 ∈ hole → A₁ 1 ∉ outer → A₂ 0 ∈ hole → A₂ 1 ∉ outer →
      (⨅ (t : Icc (0 : ℝ) 1) (t' : Icc (0 : ℝ) 1),
          internalEDist (D.pt '' K) (D.pt (A₁ t)) (D.pt (A₂ t'))) ≤
        ENNReal.ofReal ε * (D.len A₁ 0 1 + D.len A₂ 0 1) + ENNReal.ofReal s * Y) :
    localCoreExcess (localRho D U) K hole outer ε s ≤ Y := by
  refine iSup_le fun x => iSup_le fun hx => ?_
  obtain ⟨hP, hQ, hlP, hlQ⟩ := hx
  set P := x.1.1
  set Q := x.1.2
  -- the codes as actual arms
  have harm : ∀ (R : CurveCode d), IsArmCode K hole outer R → IsLipCode (localRho D U) x.2 R →
      D.IsCurve (IccExtend zero_le_one R) 0 1 ∧ ContinuousOn (IccExtend zero_le_one R) (Icc 0 1) ∧
      D.len (IccExtend zero_le_one R) 0 1 ≤ codeLen (localRho D U) R ∧
      MapsTo (IccExtend zero_le_one R) (Icc 0 1) K ∧
      IccExtend zero_le_one R 0 ∈ hole ∧ IccExtend zero_le_one R 1 ∉ outer := by
    intro R hR hlR
    have hlipD : LipschitzOnWith (x.2 : ℝ≥0) (D.pt ∘ IccExtend zero_le_one R) (Icc 0 1) := by
      intro u hu v hv
      change D (IccExtend zero_le_one R u, IccExtend zero_le_one R v) ≤ _
      rw [IccExtend_of_mem _ _ hu, IccExtend_of_mem _ _ hv]
      refine (le_localRho D U _ _).trans ((hlR ⟨u, hu⟩ ⟨v, hv⟩).trans ?_)
      simp [Subtype.edist_eq]
    refine ⟨⟨zero_le_one, hlipD.continuousOn⟩, R.continuous.Icc_extend'.continuousOn, ?_,
      fun u hu => by rw [IccExtend_of_mem _ _ hu]; exact hR.1 _, ?_, ?_⟩
    · rw [PositiveQMetric.ExtMetric.len_eq_curveLengthWith]
      unfold codeLen
      exact HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ => le_localRho D U _ _
    · rw [IccExtend_left]; exact hR.2.1
    · rw [IccExtend_right]; exact hR.2.2
  obtain ⟨c₁, e₁, l₁, m₁, s₁, o₁⟩ := harm P hP hlP
  obtain ⟨c₂, e₂, l₂, m₂, s₂, o₂⟩ := harm Q hQ hlQ
  have hfin : ∀ (R : CurveCode d), IsLipCode (localRho D U) x.2 R →
      codeLen (localRho D U) R < ∞ := by
    intro R hlR
    refine (codeLen_le_of_speed (L := x.2) fun u v huv => ?_).trans_lt
      (ENNReal.natCast_lt_top x.2)
    refine (hlR u v).trans ?_
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
  have hret := hY _ _ c₁ c₂ e₁ e₂ (l₁.trans_lt (hfin P hlP)) (l₂.trans_lt (hfin Q hlQ))
    m₁ m₂ s₁ o₁ s₂ o₂
  have hdist : codeSetDist (localRho D U) K P Q ≤
      ⨅ (t : Icc (0 : ℝ) 1) (t' : Icc (0 : ℝ) 1),
        internalEDist (D.pt '' K) (D.pt (IccExtend zero_le_one P t))
          (D.pt (IccExtend zero_le_one Q t')) := by
    refine le_iInf fun t => le_iInf fun t' => ?_
    rw [IccExtend_of_mem _ _ t.2, IccExtend_of_mem _ _ t'.2]
    exact (iInf_le_of_le (⟨t, t.2⟩, ⟨t', t'.2⟩) le_rfl).trans
      (constrainedSpeedInf_le_internal D hKU _ _)
  have hsne : ENNReal.ofReal s ≠ 0 := by simpa using hs
  unfold coreExcessValue
  rw [ENNReal.div_le_iff hsne ENNReal.ofReal_ne_top]
  rw [tsub_le_iff_right]
  calc codeSetDist (localRho D U) K P Q
      ≤ ENNReal.ofReal ε * (D.len (IccExtend zero_le_one P) 0 1 +
          D.len (IccExtend zero_le_one Q) 0 1) + ENNReal.ofReal s * Y := hdist.trans hret
    _ ≤ ENNReal.ofReal ε * (codeLen (localRho D U) P + codeLen (localRho D U) Q) +
          ENNReal.ofReal s * Y := by gcongr
    _ = Y * ENNReal.ofReal s +
          ENNReal.ofReal ε * (codeLen (localRho D U) P + codeLen (localRho D U) Q) := by
        rw [add_comm, mul_comm]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.internal_le_constrainedSpeedInf
#print axioms PositiveQMetric.S15.constrainedSpeedInf_le_internal
#print axioms PositiveQMetric.S15.localCoreExcess_congr
#print axioms PositiveQMetric.S15.localCoreExcess_const_mul
#print axioms PositiveQMetric.S15.shortcut_of_localCoreExcess
#print axioms PositiveQMetric.S15.localCoreExcess_le_of_admissible
