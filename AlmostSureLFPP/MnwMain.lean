import AlmostSureLFPP.SkelJ2
import AlmostSureLFPP.MnhMesh
import AlmostSureLFPP.MnwEvt
import AlmostSureLFPP.MnwCoarse

/-!
# Step J7 (many good scales, noise model), part 3: assembly

* `coarse_mem`: at one outcome, the coarse field of the level `j` is in `Wgt d B` if the band field `H_{j+l}` is good at the scale `2^{-(j+l)}` around finitely many points, and `2^{-j}|∇g| ≤ b`.
* `centre_bound`: the statement at one centre. `main`: the theorem.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (gridPts)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Mnw

variable {d : ℕ}

/-! ### Deterministic part -/

theorem wgt_of_fderiv {f : C(Space d, ℝ)} (hf : Differentiable ℝ f) (h0 : f 0 = 0) {b B : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ f x‖ ≤ b) (hB : b * (√(d : ℝ) * 80 + 1) ≤ B) : f ∈ Wgt d B := by
  have h1 : ∀ x ∈ cbox (0 : Space d) 80, ∀ y ∈ cbox (0 : Space d) 80, |f x - f y| ≤ b * ‖x - y‖ := fun x hx y hy =>
    (convex_cbox_zero 80).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hf z) h hy hx
  have h2 : (0 : ℝ) ≤ √(d : ℝ) * 80 := by positivity
  have hbB : b ≤ B := by nlinarith
  refine ⟨fun x hx => ?_, fun x hx y hy => (h1 x hx y hy).trans (by gcongr)⟩
  have h3 := h1 x hx 0 (fun i => by simp)
  rw [h0, sub_zero, sub_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left (norm_le_of_mem_cbox (by norm_num) hx) hb
  linarith

/-- the chain rule for `x ↦ F(u + c x)` -/
theorem hasFDerivAt_affine {F : Space d → ℝ} (hF : Differentiable ℝ F) (u : Space d) {c : ℝ} (hc : 0 ≤ c) (x : Space d) {b : ℝ} (hb : ‖fderiv ℝ F (u + c • x)‖ ≤ b) :
    ∃ L : Space d →L[ℝ] ℝ, HasFDerivAt (fun x => F (u + c • x)) L x ∧ ‖L‖ ≤ c * b := by
  have h1 : HasFDerivAt (fun x : Space d => u + c • x) (c • ContinuousLinearMap.id ℝ (Space d)) x := ((hasFDerivAt_id x).const_smul c).const_add u
  refine ⟨_, (hF (u + c • x)).hasFDerivAt.comp x h1, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hc, mul_comm c b]
  exact mul_le_mul hb (mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le) (by positivity) ((norm_nonneg _).trans hb)

theorem rad_coe (j : ℕ) : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl
theorem rad_eq_inv (j : ℕ) : (rad j : ℝ) = ((2 : ℝ) ^ j)⁻¹ := by rw [rad_coe, Real.rpow_neg two_pos.le, Real.rpow_natCast]
theorem rad_le_one (j : ℕ) : (rad j : ℝ) ≤ 1 := by rw [rad_eq_inv]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem fderiv_le_of_star {g : Space d → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : starNorm g ≤ ENNReal.ofReal ε) {x : Space d} (hx : x ∈ cbox (0 : Space d) 17) : ‖fderiv ℝ g x‖ ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff hε).1 ((le_max_right _ _).trans ((le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) => max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖)) x hx).trans h))

theorem coarse_mem [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {l j : ℕ} {z : Space d} {ω : Ω} {ε v b₁ B : ℝ} {G : Finset (Space d)} (hε : 0 ≤ ε)
    (hG : ∀ x ∈ cbox (0 : Space d) 80, ∃ w ∈ G, ∃ y ∈ cbox (0 : Space d) 17, x = w + (rad l : ℝ) • y)
    (hH : Differentiable ℝ fun x => S.H 0 (j + l : ℕ) x ω) (hg : Differentiable ℝ (S.g ω)) (hb : ∀ w ∈ G, BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω)
    (hv : ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v) (hb₁ : (rad j : ℝ) * v ≤ b₁) (hB : (2 ^ l * ε + b₁) * (√(d : ℝ) * 80 + 1) ≤ B) :
    coarse S l z j ω ∈ Wgt d B := by
  have hj : (0 : ℝ) < rad j := (rad j).2
  have key : ∀ x : Space d, coarse S l z j ω x = (S.H 0 (j + l : ℕ) (z + (rad j : ℝ) • x) ω - S.H 0 (j + l : ℕ) z ω) + (S.g ω (z + (rad j : ℝ) • x) - S.g ω z) := fun x => by
    simp only [coarse, ContinuousMap.coe_mk, Setup.ht_apply, NNReal.coe_natCast]; ring
  have hd : ∀ x ∈ cbox (0 : Space d) 80, ∃ L : Space d →L[ℝ] ℝ, HasFDerivAt (coarse S l z j ω) L x ∧ ‖L‖ ≤ 2 ^ l * ε + b₁ := fun x hx => by
    obtain ⟨w, hw, y, hy, hxy⟩ := hG x hx
    have hn : (rad j : ℝ) = (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) * 2 ^ l := by
      rw [rad_eq_inv, Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_add]; field_simp
    set φ := S.coarseIncr 0 (z + (rad j : ℝ) • w) (j + l) ω with hφ
    have hφd : Differentiable ℝ φ := (hH.comp (by fun_prop : Differentiable ℝ fun x : Space d => z + (rad j : ℝ) • w + (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) • x)).sub_const _
    have hy' : -(2 ^ l : ℝ) • w + (2 ^ l : ℝ) • x = y := by
      rw [hxy, smul_add, smul_smul, rad_eq_inv, mul_inv_cancel₀ (by positivity), one_smul, neg_smul, neg_add_cancel_left]
    obtain ⟨L₁, h1, h1'⟩ := hasFDerivAt_affine hφd (-(2 ^ l : ℝ) • w) (c := 2 ^ l) (by positivity) x (b := ε) (by rw [hy']; exact fderiv_le_of_star hε (hb w hw) hy)
    have hγ : Differentiable ℝ fun y => S.g ω (z + y) := hg.comp (by fun_prop)
    obtain ⟨L₂, h2, h2'⟩ := hasFDerivAt_affine hγ 0 hj.le x (b := v) (by
      rw [zero_add]
      refine hv _ fun i => ?_
      have h3 := hx i
      simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hj] at h3 ⊢
      nlinarith [rad_le_one j, abs_nonneg (x i)])
    refine ⟨L₁ + L₂, ?_, (norm_add_le _ _).trans (add_le_add h1' (h2'.trans hb₁))⟩
    have h4 := ((h1.add h2).add_const (S.H 0 (j + l : ℕ) (z + (rad j : ℝ) • w) ω - S.H 0 (j + l : ℕ) z ω - S.g ω z))
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
    have e : z + (rad j : ℝ) • w + (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) • (-(2 ^ l : ℝ) • w + (2 ^ l : ℝ) • x') = z + (rad j : ℝ) • x' := by
      rw [smul_add, smul_smul, smul_smul, mul_neg, ← hn, neg_smul]; abel
    rw [key]
    simp only [Pi.add_apply, hφ, Setup.coarseIncr, Nat.sub_zero, e, zero_add]
    ring
  have hdiff : Differentiable ℝ (coarse S l z j ω) := by
    have e : (coarse S l z j ω : Space d → ℝ) = fun x => (S.H 0 (j + l : ℕ) (z + (rad j : ℝ) • x) ω - S.H 0 (j + l : ℕ) z ω) + (S.g ω (z + (rad j : ℝ) • x) - S.g ω z) := funext key
    rw [e]
    exact ((hH.comp (by fun_prop : Differentiable ℝ fun x : Space d => z + (rad j : ℝ) • x)).sub_const _).add ((hg.comp (by fun_prop : Differentiable ℝ fun x : Space d => z + (rad j : ℝ) • x)).sub_const _)
  have hb0 : 0 ≤ 2 ^ l * ε + b₁ := by
    obtain ⟨L, -, h⟩ := hd 0 fun i => by simp
    exact (norm_nonneg _).trans h
  refine wgt_of_fderiv hdiff (by rw [key]; simp) hb0 (fun x hx => ?_) hB
  obtain ⟨L, h1, h2⟩ := hd x hx
  rwa [h1.fderiv]

/-- the regions of levels at distance `≥ J₀` are disjoint -/
theorem disjoint_noiseReg {α β : ℝ} (hβ : 0 < β) {J₀ : ℕ} (hJ₀ : β < α * 2 ^ J₀) (l : ℕ) (z : Space d) {i j : ℕ} (h : i + J₀ ≤ j) : Disjoint (noiseReg α β l z i) (noiseReg α β l z j) := by
  refine disjoint_left.2 fun p hp hq => hp.2.2.2 fun k => (hq.2.2.1 k).trans_lt ?_
  rw [rad_eq_inv, rad_eq_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (i + J₀) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two h
  have hα : 0 < α := by by_contra hn; push Not at hn; nlinarith [pow_pos (two_pos (α := ℝ)) J₀]
  calc β * 2 ^ i < α * 2 ^ J₀ * 2 ^ i := by gcongr
    _ = α * 2 ^ (i + J₀) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

/-! ### One centre -/

open Classical in
/-- **J7 at one centre.** -/
theorem centre_bound [NeZero d] (K : NoiseKernel d) {α β δ cs A : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) (hcs : 0 < cs) (hA : 0 ≤ A) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ l : ℕ, ∃ B C : ℝ, 0 < B ∧ 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (m : ℕ) (J : Finset ℕ) (z : Space d) (E : ℕ → Set Ω), 1 ≤ m → (∀ j ∈ J, j ≤ m) → cs * m ≤ J.card →
      (∀ j ∈ J, DeterminedBy P (noiseBlockSigma P S.W (noiseReg α β l z j)) (E j) ∧ P (E j)ᶜ ≤ ENNReal.ofReal p₀) →
      P {ω | δ * J.card < ((J.filter fun j => ¬ (ω ∈ E j ∧ coarse S l z j ω ∈ Wgt d B)).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  have hβ := hα.trans hαβ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt (β / α) (one_lt_two (α := ℝ))
  set J₀ := J₁ + 1
  have hJ₀ : β < α * 2 ^ J₀ := by
    rw [div_lt_iff₀ hα] at hJ₁
    calc β < 2 ^ J₁ * α := hJ₁
      _ ≤ 2 ^ J₀ * α := by gcongr; exacts [one_le_two, Nat.le_succ _]
      _ = _ := mul_comm _ _
  have hJr : (0 : ℝ) < J₀ := by positivity
  set e₀ : ℝ := (A + 2) * (2 * J₀) / (δ * cs) with he₀
  have he₀' : 0 ≤ e₀ := by positivity
  refine ⟨(2 : ℝ) ^ (-e₀), by positivity, fun l => ?_⟩
  obtain ⟨G, hGne, hG⟩ := exists_cover d (rad l).2
  have hg1 : (1 : ℝ) ≤ G.card := by exact_mod_cast hGne.card_pos
  have hg0 : (0 : ℝ) < G.card := by linarith
  set ϑ : ℝ := min (δ * cs / (8 * G.card)) (1 / 2)
  have hϑ : ϑ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨ε, hε, HB⟩ := exists_band_count K hϑ (A * Real.log 2)
  obtain ⟨c, C, hc, hC, HG⟩ := exists_coarse_grad_tail K (R := 80) (by norm_num)
  set b₁ : ℝ := 1 + 4 * A * Real.log 2 / (c * δ * cs)
  have hb₁ : 1 ≤ b₁ := le_add_of_nonneg_right (by positivity)
  have hb₁c : A * Real.log 2 ≤ c * b₁ ^ 2 * (δ * cs / 4) := by
    calc A * Real.log 2 = c * (4 * A * Real.log 2 / (c * δ * cs)) * (δ * cs / 4) := by field_simp
      _ ≤ c * b₁ ^ 2 * (δ * cs / 4) := by gcongr; exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hb₁ two_ne_zero)
  refine ⟨(2 ^ l * ε + b₁) * (√(d : ℝ) * 80 + 1), 2 + 2 * G.card + C, by positivity, by linarith, ?_⟩
  intro Ω _ P S m J z E hm hJ hcard hE
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hJm : (J.card : ℝ) ≤ m + 1 := by
    have h1 : J ⊆ Finset.range (m + 1) := fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (hJ j hj))
    have := (Finset.card_le_card h1).trans_eq (Finset.card_range _)
    exact_mod_cast this
  have h2exp : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := fun x => Real.rpow_def_of_pos two_pos x
  set k := ⌊δ * J.card / 4⌋₊
  have hk : (k : ℝ) ≤ δ * J.card / 4 := Nat.floor_le (by positivity)
  have hk1 : δ * cs / 4 * m ≤ k + 1 := by
    have h1 := (Nat.lt_floor_add_one (δ * J.card / 4)).le
    have h2 := mul_le_mul_of_nonneg_left hcard hδ.le
    linarith
  set v : ℝ := 2 ^ k * b₁
  -- the three bad events
  set X : Set Ω := {ω | δ * J.card / 2 < ((J.filter fun j => ω ∉ E j).card : ℝ)}
  set Y : Space d → Set Ω := fun w => {ω | ϑ * (m + 1) ≤ (((Finset.range (m + 1)).filter fun j => ¬ BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω).card : ℝ)}
  set Z : Set Ω := {ω | ¬ ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v}
  have hX : P X ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(A * m))) := by
    refine (evt_count S.whiteNoise (Nat.succ_pos J₁) (fun i j h => disjoint_noiseReg hβ hJ₀ l z h) J (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hE _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 2 * (2 : ℝ) ^ (-(A * m)) = (2 : ℝ) ^ (1 + -(A * m)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
    rw [h0, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : e₀ * (δ * J.card / 2 / J₀) = (A + 2) * (J.card / cs) := by rw [he₀]; field_simp
    have h2 : (m : ℝ) ≤ J.card / cs := by rw [le_div_iff₀ hcs]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ A + 2)
    change (J.card : ℝ) + -e₀ * (δ * J.card / 2 / J₀) ≤ _
    rw [neg_mul, h1]; linarith
  have hY : ∀ w ∈ G, P (Y w) ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(A * m))) := fun w _ => by
    refine (HB S l m fun j => z + (rad j : ℝ) • w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
    rw [h2exp]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ A * Real.log 2 := by positivity
    linarith
  have hZ : P Z ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
    refine (HG S z v (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
    rw [h2exp]
    refine Real.exp_le_exp.2 ?_
    have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h2 : (k : ℝ) + 1 ≤ (2 ^ k) ^ 2 := h1.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)
    have h3 : c * v ^ 2 = c * b₁ ^ 2 * (2 ^ k) ^ 2 := by simp only [v]; ring
    have h4 : A * Real.log 2 * m ≤ c * v ^ 2 := by
      rw [h3]
      calc A * Real.log 2 * m ≤ c * b₁ ^ 2 * (δ * cs / 4) * m := by gcongr
        _ = c * b₁ ^ 2 * (δ * cs / 4 * m) := by ring
        _ ≤ _ := by gcongr; exact hk1.trans h2
    linarith
  -- the inclusion
  have hH : ∀ᵐ ω ∂P, ∀ n : ℕ, Differentiable ℝ fun x => S.H 0 n x ω := ae_all_iff.2 (ae_differentiable_H S)
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | δ * J.card < ((J.filter fun j => ¬ (ω ∈ E j ∧ coarse S l z j ω ∈ Wgt d ((2 ^ l * ε + b₁) * (√(d : ℝ) * 80 + 1)))).card : ℝ)} → ω ∈ X ∪ ((⋃ w ∈ G, Y w) ∪ Z) := by
    filter_upwards [hH, S.ae_contDiff_g] with ω hω hgω hbad
    by_contra hn
    simp only [mem_union, not_or, mem_iUnion, not_exists] at hn
    obtain ⟨hn1, hn2, hn3⟩ := hn
    have hn1' : ((J.filter fun j => ω ∉ E j).card : ℝ) ≤ δ * J.card / 2 := not_lt.1 hn1
    have hn2' : ∀ w ∈ G, (((Finset.range (m + 1)).filter fun j => ¬ BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω).card : ℝ) ≤ ϑ * (m + 1) := fun w hw => (not_le.1 (hn2 w hw)).le
    have hn3' : ∀ x ∈ cbox (0 : Space d) 80, ‖fderiv ℝ (fun y => S.g ω (z + y)) x‖ ≤ v := not_not.1 hn3
    have hinc : (J.filter fun j => ¬ (ω ∈ E j ∧ coarse S l z j ω ∈ Wgt d ((2 ^ l * ε + b₁) * (√(d : ℝ) * 80 + 1)))) ⊆
        (J.filter fun j => ω ∉ E j) ∪ (G.biUnion (fun w => (Finset.range (m + 1)).filter fun j => ¬ BandOK S ε (z + (rad j : ℝ) • w) (j + l) ω) ∪ Finset.range k) := fun j hj => by
      obtain ⟨hjJ, hj⟩ := Finset.mem_filter.1 hj
      by_contra hc'
      simp only [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, not_exists, not_and, not_not, not_lt] at hc'
      obtain ⟨h1, h2, h3⟩ := hc'
      refine hj ⟨h1 hjJ, coarse_mem S hε.le hG (hω _) (hgω.differentiable (by simp)) (fun w hw => h2 w hw (Nat.lt_succ_of_le (hJ j hjJ))) hn3' (b₁ := b₁) ?_ le_rfl⟩
      rw [rad_eq_inv, inv_mul_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h3) (by positivity)
    have h1 := (Finset.card_le_card hinc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)) _))
    rw [Finset.card_range] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    have h3 := Finset.sum_le_sum hn2'
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (G.card : ℝ) * (ϑ * (m + 1)) ≤ δ * J.card / 4 := by
      calc (G.card : ℝ) * (ϑ * (m + 1)) ≤ G.card * (δ * cs / (8 * G.card) * (m + m)) := by gcongr; exact min_le_left _ _
        _ = δ * (cs * m) / 4 := by field_simp; ring
        _ ≤ _ := by gcongr
    have h5 : δ * J.card < _ := hbad
    linarith
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add hX ((measure_union_le _ _).trans (add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hY)) hZ))).trans (le_of_eq ?_)))
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (-(A * m)) := by positivity
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ### All points of the mesh -/

theorem mesh_eq_grid (m : ℕ) : mesh d m = gridPts ((2 : ℝ) ^ (-(m : ℝ)) / 100) := by
  ext z
  rw [Mnh.mem_gridPts, mesh, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ i; exact ⟨k i, by rw [hk i, mul_comm]⟩
  · intro h; choose k hk using h; exact ⟨k, fun i => by rw [hk i, mul_comm]⟩

/-- **J7 (many good scales, noise model).** -/
theorem main (d : ℕ) [NeZero d] : Skel.StJ7 d := by
  classical
  intro _ K α β δ cs A hα hαβ hδ hcs
  obtain ⟨p₀, hp₀, H⟩ := centre_bound K hα hαβ hδ hcs (A := max A 0 + d) (by positivity)
  refine ⟨p₀, hp₀, fun l => ?_⟩
  obtain ⟨B, C, hB, hC, H⟩ := H l
  refine ⟨B, 201 ^ d * C, hB, by positivity, ?_⟩
  intro Ω _ P S R m J E hR hJ hcard hE
  have := S.isProbabilityMeasure
  have hRd : 1 ≤ R ^ d := one_le_pow₀ hR
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) hRd
  have h2m : (0 : ℝ) < 2 ^ (m : ℝ) := by positivity
  obtain ⟨G, hG, hGc⟩ := Mnh.exists_finset (t := (2 : ℝ) ^ (-(m : ℝ)) / 100) (ρ := R) (by positivity) (by linarith) (0 : Space d)
  rw [← mesh_eq_grid] at hG
  have hGc' : (G.card : ℝ) ≤ 201 ^ d * R ^ d * (2 : ℝ) ^ ((d : ℝ) * m) := by
    refine hGc.trans ?_
    rw [mul_comm (d : ℝ) m, Real.rpow_mul zero_le_two, Real.rpow_natCast, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have e : R / ((2 : ℝ) ^ (-(m : ℝ)) / 100) = 100 * R * 2 ^ (m : ℝ) := by rw [Real.rpow_neg zero_le_two]; field_simp
    have h3 : (1 : ℝ) ≤ 2 ^ (m : ℝ) := Real.one_le_rpow one_le_two (Nat.cast_nonneg m)
    rw [e]; nlinarith
  have hsub : {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (ω ∈ E z j ∧ coarse S l z j ω ∈ Wgt d B)}.ncard : ℝ)} ⊆
      ⋃ z ∈ G, {ω | δ * J.card < ((J.filter fun j => ¬ (ω ∈ E z j ∧ coarse S l z j ω ∈ Wgt d B)).card : ℝ)} := by
    rintro ω ⟨z, hz, h⟩
    rw [← hG] at hz
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    have e := ncard_coe_finset (J.filter fun j => ¬ (ω ∈ E z j ∧ coarse S l z j ω ∈ Wgt d B))
    rw [Finset.coe_filter] at e
    rw [mem_ofPred_eq, ← e]
    exact h
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => H P S m J z (E z) hm hJ hcard (hE z)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (G.card : ℝ) * (C * (2 : ℝ) ^ (-((max A 0 + d) * m))) ≤ 201 ^ d * R ^ d * (2 : ℝ) ^ ((d : ℝ) * m) * (C * (2 : ℝ) ^ (-((max A 0 + d) * m))) := by gcongr
    _ = 201 ^ d * C * R ^ d * (2 : ℝ) ^ (-(max A 0 * m)) := by
        have : (2 : ℝ) ^ (-(max A 0 * m)) = (2 : ℝ) ^ ((d : ℝ) * m) * (2 : ℝ) ^ (-((max A 0 + d) * m)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := by
        gcongr
        · exact one_le_two
        · exact le_max_left _ _

end AlmostSureLFPP.Mnw
