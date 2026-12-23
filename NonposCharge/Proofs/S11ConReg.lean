import NonposCharge.Proofs.S11ConTim
import NonposCharge.Proofs.S11BindConst
import NonposCharge.Proofs.S10SysD
import NonposCharge.Proofs.S10NorA
import NonposCharge.Proofs.S09Sta
import NonposCharge.Proofs.S11MarA
import NonposCharge.Checks.S09

/-!
# `prop:contract`, part 2: regular outcomes and the functions `g ∈ 𝔹_a` (Step 1)

`IsGood`: the properties of a typical outcome, with the exponent `C_7` in (R1) and `4/5` in (R2). `IsGood.regular`: for `g ∈ 𝔹_a` the triple `((η_ℓ + g)_ℓ, D^g, E^g)` is regular.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con

variable {d : ℕ}

/-! ### The functions `g ∈ 𝔹_a` -/

theorem cubeProj_mem {r : ℝ} (hr : 0 ≤ r) (x : Space d) : cubeProj r x ∈ cbox (0 : Space d) r := fun i => by
  change |max (-r) (min r (x i)) - 0| ≤ r
  rw [sub_zero, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem continuous_cubeProj (r : ℝ) : Continuous (cubeProj r : Space d → Space d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact continuous_const.max (continuous_const.min (EuclideanSpace.proj i).continuous)

theorem mem_cbox_dist (x y : Space d) : y ∈ cbox x (dist x y) := fun i => by
  have h := PiLp.norm_apply_le (y - x) i
  rw [dist_comm, dist_eq_norm]
  simpa using h

theorem coarse_bdd {a : ℝ} {g : Space d → ℝ} (hg : IsCoarseFn a g) (x : Space d) : |g x| ≤ a := by
  rw [hg.2.2 x]; exact hg.1 _ (cubeProj_mem (by norm_num) x)

theorem coarse_dist {a : ℝ} {g : Space d → ℝ} (hg : IsCoarseFn a g) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 17) (hy : y ∈ cbox (0 : Space d) 17) :
    |g x - g y| ≤ d * a * dist x y := hg.2.1 x hx y hy _ (mem_cbox_dist x y)

theorem coarse_continuous {a : ℝ} (ha : 0 ≤ a) {g : Space d → ℝ} (hg : IsCoarseFn a g) : Continuous g := by
  have h1 : ContinuousOn g (cbox (0 : Space d) 17) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (d * a).toNNReal) fun x hx y hy => ?_).continuousOn
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    exact coarse_dist hg hx hy
  have h2 : Continuous fun x => g (cubeProj 17 x) := h1.comp_continuous (continuous_cubeProj 17) (cubeProj_mem (by norm_num))
  rwa [show (fun x => g (cubeProj 17 x)) = g from funext fun x => (hg.2.2 x).symm] at h2

/-! ### Weights and labels -/

theorem le_tilt {ξ a : ℝ} (hξ : 0 < ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {g : Space d → ℝ} (hg : Continuous g)
    (ha : ∀ x, |g x| ≤ a) (p : Space d × Space d) : ENNReal.ofReal (Real.exp (-(ξ * a))) * D p ≤ tiltMet ξ g D p := by
  rw [tiltMet, hD.weylMet_apply (continuous_tilt ξ hg) fun _ => Real.exp_pos _]
  refine le_weyl fun P s t hP hL hs ht => ?_
  refine le_trans (mul_le_mul' le_rfl ?_) (Bind.le_arcIntegral hP hL fun r _ => Real.exp_le_exp.2 (?_ : -(ξ * a) ≤ ξ * g (P r)))
  · have h1 := D.le_len P hP.1
    rwa [hs, ht] at h1
  · have := mul_le_mul_of_nonneg_left (abs_le.1 (ha (P r))).1 hξ.le
    linarith

/-- The data of a sub-label after a change of the weight. -/
theorem labelMet_tilt (ξ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {g : Space d → ℝ}
    (hg : Continuous g) (z : Space d) (j : ℕ) :
    labelMet ξ κ (fun l x => η l x + g x) (tiltMet ξ g D) z j =
      tiltMet ξ (fun x => g (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - g z) (labelMet ξ κ η D z j) := by
  have hw : Continuous fun x => Real.exp (ξ * (g x - g z)) := by fun_prop
  have h1 := Sys.weyl_affMet hD (unitAt ξ κ η z j)⁻¹ (twoPow (-(j : ℝ))) z hw fun _ => Real.exp_pos _
  have h2 : (weylMet D fun x => Real.exp (ξ * (g x - g z))) = smulMet (expPos (-(ξ * g z))) (tiltMet ξ g D) := by
    rw [← Nor.weylMet_const (tilt_regular hD hg), tiltMet, weylMet_weylMet hD (continuous_tilt ξ hg) (fun _ => Real.exp_pos _) continuous_const fun _ => (expPos _).2]
    congr 1; funext x
    change _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]; ring_nf
  have h3 : (unitAt ξ κ (fun l x => η l x + g x) z j)⁻¹ = (unitAt ξ κ η z j)⁻¹ * expPos (-(ξ * g z)) := by
    have : unitAt ξ κ (fun l x => η l x + g x) z j = unitAt ξ κ η z j * expPos (ξ * g z) := by
      rw [unitAt, unitAt, mul_assoc _ (expPos _) (expPos _)]
      congr 1
      refine Subtype.ext ?_
      change Real.exp _ = Real.exp _ * Real.exp _
      rw [← Real.exp_add, mul_add]
    rw [this, mul_inv]
    congr 1
    refine Subtype.ext ?_
    change (Real.exp _)⁻¹ = Real.exp _
    rw [Real.exp_neg]
  rw [labelMet, h3, ← Nor.affMet_smulMet, ← h2, ← h1]
  rfl

theorem labelEta_tilt (η : ℕ → Space d → ℝ) (g : Space d → ℝ) (z : Space d) (j : ℕ) :
    labelEta (fun l x => η l x + g x) z j = fun l x => labelEta η z j l x + (g (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - g z) := by
  funext l x; simp only [labelEta]; ring

/-- Lemma 9.6 with `c = c' = 1`, `|g| ≤ 1` on `𝐀`. -/
theorem exists_level (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ L' : ℕ, ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)),
    (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E → ∀ g : Space d → ℝ, Continuous g → (∀ x ∈ annA, |g x| ≤ 1) → Certified ξ q L ⊤ η D E →
      Certified ξ q L' ⊤ (fun l x => η l x + g x) (tiltMet ξ g D) (tiltMet ξ g E) := by
  obtain ⟨C, -, h⟩ := certificate_stable hd hξ q
  obtain ⟨L', hL'⟩ := exists_nat_ge (C * 1 ^ 2 * Real.exp (2 * ξ * 1) * (L + 1 + 1))
  refine ⟨L', fun η D E hη hD hE g hg hb hc => ?_⟩
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ)⁻¹ 1 := by norm_num
  have := (h L 1 1 le_rfl zero_le_one L' hL' ⊤ η D E hη hD hE g hg 1 h1 1 h1).1 hb hc
  simp only [one_mul] at this
  exact this

/-! ### Regular outcomes -/

/-- The properties of a typical outcome (Step 1), before the change of the weight. -/
structure IsGood (ξ q C₇ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (L₃ : ℕ) : Prop where
  continuous : ∀ l, Continuous (η l)
  kappa_zero : κ 0 = 1
  regular_D : IsLocallyRegular D
  regular_E : IsLocallyRegular E
  le : ∀ x y, E (x, y) ≤ D (x, y)
  lower : ∃ l₁ : ℕ, ∀ l : ℕ, l₁ ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * l))) ≤ D (x, y) ∧ ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * l))) ≤ E (x, y)
  certified : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 12,
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ η D E L₃ ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 5 * J
  marks : ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasMark D E U

/-- **Step 1**: `((η_ℓ + g)_ℓ, D^g, E^g)` is regular. -/
theorem IsGood.regular (hd : 3 ≤ d) {ξ q C₇ : ℝ} (hξ : 0 < ξ) {κ : ℕ → PosReal} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} {L₃ : ℕ}
    (h : IsGood ξ q C₇ κ η D E L₃) {a : ℝ} (ha : 1 ≤ a) {g : Space d → ℝ} (hg : IsCoarseFn a g) :
    ∃ L₅ J₅ : ℕ, IsRegularTriple ξ q C₇ κ (fun l x => η l x + g x) (tiltMet ξ g D) (tiltMet ξ g E) L₅ J₅ := by
  have ha0 : 0 ≤ a := by linarith
  have hgc := coarse_continuous ha0 hg
  have hgb := coarse_bdd hg
  obtain ⟨L₅, hL₅⟩ := exists_level hd hξ q L₃
  obtain ⟨l₁, hl₁⟩ := h.lower
  obtain ⟨J₀, hJ₀⟩ := h.certified
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (Bind.eventually_two_pow' 0 (show (0 : ℝ) < 1 / (d * a * 16 + 1) by positivity))
  obtain ⟨l₂, hl₂⟩ := eventually_atTop.1 (Bind.eventually_two_pow' 0 (Real.exp_pos (-(ξ * a))))
  refine ⟨L₅, max (max J₀ J₁) 5, fun l => (h.continuous l).add hgc, h.kappa_zero, tilt_regular h.regular_D hgc, tilt_regular h.regular_E hgc,
    fun ⟨x, y⟩ => Nor.weylMet_mono h.regular_D h.regular_E h.le (continuous_tilt ξ hgc) (fun _ => Real.exp_pos _) x y, by omega,
    ⟨max l₁ l₂, fun l hl x hx y hy => ?_⟩, fun J hJ x hx => ?_, fun U hU hne _ => ?_⟩
  · obtain ⟨h1, h2⟩ := hl₁ l (by omega) x hx y hy
    have h3 : ENNReal.ofReal ((2 : ℝ) ^ (-((C₇ + 1) * l))) ≤ ENNReal.ofReal (Real.exp (-(ξ * a))) * ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * l))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show -((C₇ + 1) * l) = (0 - (l : ℝ)) + -(C₇ * l) by ring, Real.rpow_add two_pos]
      exact mul_le_mul_of_nonneg_right (hl₂ l (by omega)) (by positivity)
    exact ⟨h3.trans ((mul_le_mul' le_rfl h1).trans (le_tilt hξ h.regular_D hgc hgb _)),
      h3.trans ((mul_le_mul' le_rfl h2).trans (le_tilt hξ h.regular_E hgc hgb _))⟩
  · have h1 := hJ₀ J (by omega) x hx
    set S := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ LabelCertified ξ q κ κ (fun l x => η l x + g x) (tiltMet ξ g D) (tiltMet ξ g E) L₅ ⊤ (centerAt j x) j} with hS
    set B := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ η D E L₃ ⊤ (centerAt j x) j} with hB
    have hfin : (S ∪ B).Finite := (finite_Icc J (2 * J)).subset (by rintro j (hj | hj) <;> exact ⟨hj.1, hj.2.1⟩)
    have hsub : Icc J (2 * J) ⊆ S ∪ B := fun j hj => by
      by_cases hc : LabelCertified ξ q κ κ η D E L₃ ⊤ (centerAt j x) j
      · refine Or.inl ⟨hj.1, hj.2, ?_⟩
        have hjJ : J₁ ≤ j := le_trans (by omega) hj.1
        have hj5 : 5 ≤ j := le_trans (by omega) hj.1
        have e1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 32 := by
          have : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj5))
          exact this.trans (by norm_num)
        have e0 : 0 < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
        have e2 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / (d * a * 16 + 1) := by simpa using hJ₁ j hjJ
        have hz : centerAt (j : ℤ) x ∈ cbox (0 : Space d) 13 := fun i => by
          have k1 := centerAt_near (j : ℤ) x i
          have k2 := hx i
          have k3 : (2 : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) : ℝ)) ≤ 1 := by
            have : (2 : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by norm_num
            rw [Int.cast_natCast]; nlinarith
          have k4 := k1.trans k3
          simp only [PiLp.zero_apply, sub_zero] at k2 ⊢
          rw [abs_le] at *
          constructor <;> linarith [k4.1, k4.2, k2.1, k2.2]
        have hc' := hL₅ _ _ _ (fun l => by
            have := h.continuous (j + l)
            change Continuous fun y => η (j + l) (centerAt j x + (2 : ℝ) ^ (-(j : ℝ)) • y) - η j (centerAt j x)
            fun_prop) (affMet_isLocallyRegular h.regular_D _ _ _) (affMet_isLocallyRegular h.regular_E _ _ _)
          (fun y => g (centerAt j x + (2 : ℝ) ^ (-(j : ℝ)) • y) - g (centerAt j x)) (by fun_prop) (fun y hy => ?_) hc
        · change Certified ξ q L₅ ⊤ _ _ _
          rw [labelEta_tilt, labelMet_tilt ξ κ η h.regular_D hgc, labelMet_tilt ξ κ η h.regular_E hgc]
          exact hc'
        · have k1 : ∀ i, |(2 : ℝ) ^ (-(j : ℝ)) * y i| ≤ (2 : ℝ) ^ (-(j : ℝ)) * 16 := fun i => by
            rw [abs_mul, abs_of_pos e0]
            refine mul_le_mul_of_nonneg_left ?_ e0.le
            simpa using hy.1 i
          have k2 : centerAt (j : ℤ) x + (2 : ℝ) ^ (-(j : ℝ)) • y ∈ cbox (0 : Space d) 17 := fun i => by
            have k3 := hz i
            have k4 := k1 i
            simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at k3 ⊢
            refine (abs_add_le _ _).trans ?_
            linarith
          have k5 := hg.2.1 _ k2 _ (fun i => (hz i).trans (by norm_num)) ((2 : ℝ) ^ (-(j : ℝ)) * 16) fun i => by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [abs_sub_comm, add_sub_cancel_left]; exact k1 i
          refine k5.trans ?_
          have k6 : (0 : ℝ) < d * a * 16 + 1 := by positivity
          rw [le_div_iff₀ k6] at e2
          nlinarith
      · exact Or.inr ⟨hj.1, hj.2, hc⟩
    have h2 := (ncard_le_ncard hsub hfin).trans (ncard_union_le S B)
    rw [← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc] at h2
    have h3 : ((2 * J + 1 - J : ℕ) : ℝ) ≤ S.ncard + B.ncard := by exact_mod_cast h2
    have h4 : ((2 * J + 1 - J : ℕ) : ℝ) = J + 1 := by rw [show 2 * J + 1 - J = J + 1 by omega]; push_cast; ring
    have h5 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    linarith
  · exact (hasMark_weylMet_iff h.regular_D h.regular_E (continuous_tilt ξ hgc) (fun _ => Real.exp_pos _) U).2 (h.marks U hU hne)

end NonposCharge.Proofs.Con
