import AllChargeCovariance.CerCertB

/-!
# The certificate for `q > 0`, part 4c: chains over the levels

`to_point`: from the mesh point of level `i` to `x`. `horizontal`: between two mesh points of one level. `in_cube`: from level `l` to level `j` inside a cube, at points moved to its centre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open Sta

variable {d : ℕ}

theorem sum_term_le (ξ q : ℝ) (η : ℕ → Space d → ℝ) (x : Space d) {l : ℕ} (F : Finset ℕ) (hF : ∀ i ∈ F, l ≤ i) :
    ∑ i ∈ F, ENNReal.ofReal (1 / 8 * termE ξ q η x i) ≤ gFun ξ q η ⊤ l x := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ENNReal.sum_le_tsum F)
  rw [ite_eq_left ⟨hF i hi, le_top⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  have := termE_pos ξ q η x i
  change _ ≤ termE ξ q η x i
  linarith

theorem sum_term_le' (ξ q : ℝ) (η : ℕ → Space d → ℝ) (x : Space d) {l m n : ℕ} (hm : l ≤ m) :
    ∑ i ∈ Finset.Ico m n, ENNReal.ofReal (1 / 8 * termE ξ q η x (i + 1)) ≤ gFun ξ q η ⊤ l x := by
  refine le_trans (le_of_eq ?_) (sum_term_le ξ q η x (l := l) (Finset.Ico (m + 1) (n + 1)) fun i hi => by have := (Finset.mem_Ico.1 hi).1; omega)
  exact (Finset.sum_Ico_add' (fun i => ENNReal.ofReal (1 / 8 * termE ξ q η x i)) m n 1)

theorem two_rpow_half_tendsto : Tendsto (fun i : ℕ => (2 : ℝ) ^ (-(i : ℝ) / 2)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-(1 : ℝ) / 2)) (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  refine h1.congr fun i => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring

variable [NeZero d]

namespace Ctx

variable {K : NoiseKernel d} {ξ : ℝ} {P₀ : Polynomial ℝ} {T C₁ : ℝ} {Λ : ℕ} {η : ℕ → Space d → ℝ} {E : ExtMetric (Space d)} {v : ℕ → Space d → Zd d}
  (h : Ctx K ξ P₀ T C₁ Λ η E v)
include h

theorem rad_anti {i j : ℕ} (hi : Λ ≤ i) (hij : i ≤ j) : radP P₀ j ≤ radP P₀ i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h.rad_succ n (hi.trans hn)).trans ih

theorem spt_tendsto (x : Space d) (i₀ : ℕ) (hi₀ : Λ ≤ i₀) : Tendsto (fun n => spt v (i₀ + n) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => Real.sqrt d * (2 : ℝ) ^ (-((i₀ + n : ℕ) : ℝ) / 2)) atTop (𝓝 0) := by
    have h2 := (two_rpow_half_tendsto.comp (tendsto_add_atTop_nat i₀)).const_mul (Real.sqrt d)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, add_comm n i₀]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have h3 : Λ ≤ i₀ + n := hi₀.trans (Nat.le_add_right _ _)
  refine norm_le_of_mem_cbox_S04Aco (cbox_sub_cbox ?_ (h.spt_mem h3 x))
  linarith [h.rad_le _ h3, h.rad_pos (i₀ + n)]

/-- From the mesh point of level `i` to that of level `n`, near `x`. -/
theorem to_level {i n : ℕ} (hi : Λ ≤ i) (hin : i ≤ n) {x : Space d} (hx : x ∈ cbox (0 : Space d) 16) :
    NonposCharge.intDist E (cbox x (radP P₀ i)) (spt v i x) (spt v n x) ≤
      ∑ k ∈ Finset.Ico i n, (ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x k) + ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (k + 1))) := by
  induction n, hin using Nat.le_induction with
  | base => rw [Bind.intDist_self E (h.spt_mem' hi x)]; exact zero_le
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    exact (Bind.intDist_triangle E _ _ _ _).trans (add_le_add ih (h.near_up (hi.trans hn) hx (self_mem_cbox x (by have := h.rad_pos n; positivity)) (cbox_sub_cbox (h.rad_anti hi hn))))

/-- From the mesh point of level `i` to `x`. -/
theorem to_point {i : ℕ} (hi : Λ ≤ i) {x : Space d} (hx : x ∈ cbox (0 : Space d) 16) :
    NonposCharge.intDist E (cbox x (radP P₀ i)) (spt v i x) x ≤ 2 * gFun ξ (charge K ξ) η ⊤ i x := by
  refine (intDist_le_liminf h.reg (F := cbox x (radP P₀ i)) (G := fun _ => cbox x (radP P₀ i)) (fun _ => NonposCharge.isCompact_cbox _ _) (fun _ _ _ => le_rfl) (iInter_const _)
    (tendsto_const_nhds (x := spt v i x)) (h.spt_tendsto x i hi)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  refine (h.to_level hi (Nat.le_add_right i n) hx).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (sum_term_le _ _ _ _ _ fun k hk => (Finset.mem_Ico.1 hk).1) (sum_term_le' _ _ _ _ le_rfl)

/-- Two mesh points of level `l` near a connected set. -/
theorem horizontal {l : ℕ} (hl : Λ ≤ l) {A V : Set (Space d)} (hA : IsPreconnected A) (hA16 : A ⊆ cbox 0 16) (hV : ∀ z ∈ A, cbox z (radP P₀ l) ⊆ V)
    {x y : Space d} (hx : x ∈ A) (hy : y ∈ A) :
    NonposCharge.intDist E V (spt v l x) (spt v l y) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((7 * d + 2 + ξ * C₁ / Real.log 2 + |ξ * charge K ξ|) * (l : ℝ))) := by
  have hs := Sha.two_rpow_pos (l : ℝ)
  have hr0 := h.rad_pos l
  have hdom : ∀ z ∈ A, cbox z (radP P₀ l) ⊆ obox 0 18 := fun z hz => h.sub_dom (hA16 hz) hl (by linarith)
  obtain ⟨n, z, hn, hz0, hzn, hzA, hzs⟩ := S05Cor.exists_core_chain hA (by norm_num : (1 : ℝ) ≤ 16) hA16 hs (rpow_neg_le l) hx hy
  have h1 := h.chain_level hl (V := V) (b := C₁ * l) (fun a => hV _ (hzA a)) (fun a => hdom _ (hzA a))
    (fun a p hp => (le_abs_self _).trans (h.mesh.sup l hl p fun k => (hdom _ (hzA a) hp k).le)) hzs n
  rw [hz0, hzn] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast h.one_le.trans hl
  have hP := h.eval_pos l
  have hT := h.hT
  have hlog := Real.log_pos one_lt_two
  have b1 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (7 * d * (l : ℝ)) := by
    refine hn.trans ?_
    have e : 3 * ((16 : ℝ) + 1) / (2 : ℝ) ^ (-(l : ℝ)) = 51 * (2 : ℝ) ^ (l : ℝ) := by rw [Real.rpow_neg two_pos.le, div_inv_eq_mul]; norm_num
    have e2 : (2 : ℝ) ^ (7 * d * (l : ℝ)) = ((2 : ℝ) ^ (7 * (l : ℝ))) ^ d := by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [e, e2]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) zero_le_two
    have e3 : (2 : ℝ) ^ (7 * (l : ℝ)) = (2 : ℝ) ^ (6 * (l : ℝ)) * (2 : ℝ) ^ (l : ℝ) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [e3]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (51 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have b2 : P₀.eval (l : ℝ) * T ≤ 1 / 8 * (2 : ℝ) ^ (l : ℝ) := by
    have h3 := h.bud l hl
    have h4 : (2 : ℝ) ^ (1 / 50 * (l : ℝ)) ≤ (2 : ℝ) ^ (l : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h5 : P₀.eval (l : ℝ) * T ≤ (12 * P₀.eval (l : ℝ) + 1) * P₀.eval (l : ℝ) * T := by
      refine mul_le_mul_of_nonneg_right ?_ hT.le
      exact le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  have b3 : Real.exp (ξ * (C₁ * l)) = (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * (l : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  have b4 : (2 : ℝ) ^ (-(ξ * charge K ξ) * (l : ℝ)) ≤ (2 : ℝ) ^ (|ξ * charge K ξ| * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (neg_le_abs _) l.cast_nonneg)
  unfold unitE
  rw [b3]
  calc (n : ℝ) * (P₀.eval (l : ℝ) * ((2 : ℝ) ^ (ξ * C₁ / Real.log 2 * (l : ℝ)) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (l : ℝ)) * T))
      = n * (P₀.eval (l : ℝ) * T) * ((2 : ℝ) ^ (ξ * C₁ / Real.log 2 * (l : ℝ)) * (2 : ℝ) ^ (-(ξ * charge K ξ) * (l : ℝ))) := by ring
    _ ≤ (2 * (2 : ℝ) ^ (7 * d * (l : ℝ))) * (1 / 8 * (2 : ℝ) ^ (l : ℝ)) * ((2 : ℝ) ^ (ξ * C₁ / Real.log 2 * (l : ℝ)) * (2 : ℝ) ^ (|ξ * charge K ξ| * (l : ℝ))) := by gcongr
    _ = 1 / 4 * ((2 : ℝ) ^ (7 * d * (l : ℝ)) * (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ (ξ * C₁ / Real.log 2 * (l : ℝ)) * (2 : ℝ) ^ (|ξ * charge K ξ| * (l : ℝ))) := by ring
    _ ≤ 1 * (2 : ℝ) ^ ((7 * d + 2 + ξ * C₁ / Real.log 2 + |ξ * charge K ξ|) * (l : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity) zero_le_one
    _ = _ := one_mul _

end Ctx

/-- The point `x` of `C_r(c)`, moved to `C_{r-s}(c)`. -/
def pull (c x : Space d) (r s : ℝ) : Space d := WithLp.toLp 2 fun i => c i + (1 - s / r) * (x i - c i)

theorem pull_mem {c x : Space d} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r) (hx : x ∈ cbox c r) : pull c x r s ∈ cbox c (r - s) ∧ pull c x r s ∈ cbox x s := by
  have h1 : 0 ≤ 1 - s / r := sub_nonneg.2 ((div_le_one hr).2 hsr)
  have h2 : 0 ≤ s / r := by positivity
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change |c i + (1 - s / r) * (x i - c i) - c i| ≤ r - s
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h1]
    refine (mul_le_mul_of_nonneg_left (hx i) h1).trans (le_of_eq ?_)
    field_simp
  · change |c i + (1 - s / r) * (x i - c i) - x i| ≤ s
    have e : c i + (1 - s / r) * (x i - c i) - x i = -(s / r * (x i - c i)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg h2]
    refine (mul_le_mul_of_nonneg_left (hx i) h2).trans (le_of_eq ?_)
    field_simp

namespace Ctx

variable {K : NoiseKernel d} {ξ : ℝ} {P₀ : Polynomial ℝ} {T C₁ : ℝ} {Λ : ℕ} {η : ℕ → Space d → ℝ} {E : ExtMetric (Space d)} {v : ℕ → Space d → Zd d}
  (h : Ctx K ξ P₀ T C₁ Λ η E v)
include h

/-- The chain in a cube. -/
theorem in_cube {l j : ℕ} (hl : Λ ≤ l) (hlj : l ≤ j) {c x : Space d} {r : ℝ} (hr : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ r) (hx : x ∈ cbox c r) (hx16 : x ∈ cbox (0 : Space d) 16) :
    NonposCharge.intDist E (cbox c (r - (2 : ℝ) ^ (5 - (j : ℝ)))) (spt v l (pull c x r (2 * radP P₀ l))) (spt v j (pull c x r (2 * radP P₀ j))) ≤ 3 * gFun ξ (charge K ξ) η ⊤ l x := by
  have h2 := Sha.two_rpow_pos (l : ℝ)
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hr
  have hle : ∀ i, l ≤ i → 2 * radP P₀ i ≤ r := fun i hi => by
    have := h.rad_anti hl hi; have := h.rad_le l hl; have := h.rad_pos l
    linarith
  have hpull : ∀ i, l ≤ i → pull c x r (2 * radP P₀ i) ∈ cbox c (r - 2 * radP P₀ i) ∧ pull c x r (2 * radP P₀ i) ∈ cbox x (2 * radP P₀ i) := fun i hi =>
    pull_mem hr0 (by have := h.rad_pos i; positivity) (hle i hi) hx
  have h5 : (2 : ℝ) ^ (5 - (j : ℝ)) = 32 * (2 : ℝ) ^ (-(j : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
  have hsm : ∀ i, i ≤ j → (2 : ℝ) ^ (5 - (j : ℝ)) ≤ radP P₀ i := fun i hi => by
    have h6 : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(i : ℝ)) := scale_le (by exact_mod_cast hi)
    have := h.rad_ge i; have := Sha.two_rpow_pos (i : ℝ)
    rw [h5]; linarith
  have hsm' : ∀ i, i ≤ j → ∀ z ∈ cbox c (r - 2 * radP P₀ i), cbox z (radP P₀ i) ⊆ cbox c (r - (2 : ℝ) ^ (5 - (j : ℝ))) := fun i hi z hz w hw =>
    cbox_sub_cbox (by linarith [hsm i hi]) (mem_cbox_trans hw hz)
  have key : ∀ n, l ≤ n → n ≤ j → NonposCharge.intDist E (cbox c (r - (2 : ℝ) ^ (5 - (j : ℝ)))) (spt v l (pull c x r (2 * radP P₀ l))) (spt v n (pull c x r (2 * radP P₀ n))) ≤
      ∑ k ∈ Finset.Ico l n, (ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x k) + ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (k + 1)) +
        ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (k + 1))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      rw [Bind.intDist_self E (hsm' l hlj _ (hpull l le_rfl).1 (h.spt_mem' hl _))]; exact zero_le
    | succ n hn ih =>
      intro hnj
      rw [Finset.sum_Ico_succ_top hn]
      obtain ⟨p1, p2⟩ := hpull n hn
      obtain ⟨p3, p4⟩ := hpull (n + 1) (hn.trans (Nat.le_succ n))
      have hΛ : Λ ≤ n := hl.trans hn
      have g0 := h.rad_succ n hΛ
      have g1 := h.rad_le_two n
      have g2 := h.rad_pos (n + 1)
      have a1 := h.near_up hΛ hx16 p2 (hsm' n (by omega) _ p1)
      have a2 : NonposCharge.intDist E (cbox c (r - (2 : ℝ) ^ (5 - (j : ℝ)))) (spt v (n + 1) (pull c x r (2 * radP P₀ n))) (spt v (n + 1) (pull c x r (2 * radP P₀ (n + 1)))) ≤
          ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x (n + 1)) := by
        refine h.seg_near (hΛ.trans (Nat.le_succ n)) (A := cbox c (r - 2 * radP P₀ (n + 1)) ∩ cbox x (15 * radP P₀ (n + 1)))
          ((PositiveQMetric.convex_cbox' _ _).inter (PositiveQMetric.convex_cbox' _ _)) (fun z hz => hsm' (n + 1) hnj z hz.1) hx16 inter_subset_right
          ⟨cbox_sub_cbox (by linarith) p1, cbox_sub_cbox (by linarith) p2⟩ ⟨p3, cbox_sub_cbox (by linarith) p4⟩ ?_
        exact cbox_sub_cbox (by linarith) (mem_cbox_trans p4 (Con.cbox_symm p2))
      refine (Bind.intDist_triangle E _ _ _ _).trans (add_le_add (ih (by omega)) ?_)
      exact (Bind.intDist_triangle E _ _ _ _).trans (add_le_add a1 a2)
  refine (key j hlj le_rfl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 := sum_term_le ξ (charge K ξ) η x (l := l) (Finset.Ico l j) fun k hk => (Finset.mem_Ico.1 hk).1
  have s2 := sum_term_le' ξ (charge K ξ) η x (l := l) (m := l) (n := j) le_rfl
  refine (add_le_add (add_le_add s1 s2) s2).trans (le_of_eq ?_)
  ring

/-- From `x` to the mesh point at the moved point. -/
theorem to_pull {j : ℕ} (hj : Λ ≤ j) {c x : Space d} {r : ℝ} (hr : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ r) (hx : x ∈ cbox c r) (hx16 : x ∈ cbox (0 : Space d) 16) :
    spt v j (pull c x r (2 * radP P₀ j)) ∈ cbox c r ∧
      NonposCharge.intDist E (cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2))) x (spt v j (pull c x r (2 * radP P₀ j))) ≤ 3 * gFun ξ (charge K ξ) η ⊤ j x := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hr
  have g1 := h.rad_le j hj
  have g2 := h.rad_pos j
  obtain ⟨p1, p2⟩ := pull_mem (s := 2 * radP P₀ j) hr0 (by positivity) (by linarith) hx
  refine ⟨cbox_sub_cbox (by linarith) (mem_cbox_trans (h.spt_mem' hj _) p1), ?_⟩
  have a1 := h.to_point hj hx16
  rw [Bind.intDist_comm] at a1
  have a2 : NonposCharge.intDist E (cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2))) (spt v j x) (spt v j (pull c x r (2 * radP P₀ j))) ≤ ENNReal.ofReal (1 / 8 * termE ξ (charge K ξ) η x j) :=
    h.seg_near hj (A := cbox x (2 * radP P₀ j)) (PositiveQMetric.convex_cbox' _ _) (fun z hz w hw => cbox_sub_cbox (by linarith) (mem_cbox_trans hw hz)) hx16
      (cbox_sub_cbox (by linarith)) (self_mem_cbox x (by positivity)) p2 (cbox_sub_cbox (by linarith) p2)
  have a3 := sum_term_le ξ (charge K ξ) η x (l := j) {j} fun k hk => (Finset.mem_singleton.1 hk).ge
  rw [Finset.sum_singleton] at a3
  refine (Bind.intDist_triangle E _ _ (spt v j x) _).trans ((add_le_add ((Bind.intDist_anti E (cbox_sub_cbox (by linarith)) _ _).trans a1) (a2.trans a3)).trans (le_of_eq ?_))
  ring

end Ctx

end AllChargeCovariance.Cer
