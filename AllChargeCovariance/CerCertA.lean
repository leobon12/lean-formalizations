import AllChargeCovariance.CerEdge
import NonposCharge.Proofs.S08ConChain
import NonposCharge.Proofs.S05CorA
import NonposCharge.Proofs.S09ApxUp
import NonposCharge.Proofs.S09LocB
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S10SavB

/-!
# The certificate for `q > 0`, part 4a: distances along edges and routes

An edge of cost `≤ T` at level `k` gives an `E`-distance `≤ e^{ξb} 2^{-ξqk} T`, if `η_k ≤ b` near the edge. A route of `N` good vertices gives `N` times this.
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

variable {d : ℕ}

/-- `e^{ξb} 2^{-ξqk} T`. -/
def unitE (ξ q T b : ℝ) (k : ℕ) : ℝ := Real.exp (ξ * b) * (2 : ℝ) ^ (-(ξ * q) * (k : ℝ)) * T

theorem unitE_nonneg {ξ q T b : ℝ} (hT : 0 ≤ T) (k : ℕ) : 0 ≤ unitE ξ q T b k := by unfold unitE; positivity

theorem le_of_mul_ofReal {a T : ℝ} (ha : 0 < a) {I : ℝ≥0∞} (h : ENNReal.ofReal a * I ≤ ENNReal.ofReal T) : I ≤ ENNReal.ofReal (a⁻¹ * T) := by
  rw [ENNReal.ofReal_mul (inv_pos.2 ha).le, ENNReal.ofReal_inv_of_pos ha]
  calc I = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * I) := by
        rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul' le_rfl h

theorem vtx_level (k : ℕ) (n n' : Zd d) : vtx k n + (2 : ℝ) ^ (-(k : ℝ)) • levVec n n' = vtx k n' := by
  ext i
  change meshL d * (2 : ℝ) ^ (-(k : ℝ)) * (n i : ℝ) + (2 : ℝ) ^ (-(k : ℝ)) * (meshL d * (((n' - n) i : ℤ) : ℝ)) = meshL d * (2 : ℝ) ^ (-(k : ℝ)) * (n' i : ℝ)
  rw [Pi.sub_apply]; push_cast; ring

theorem vtx_inter (k : ℕ) (n : Zd d) : vtx k n + (2 : ℝ) ^ (-(k : ℝ)) • intVec d = vtx (k + 1) (child n) := by
  ext i
  change meshL d * (2 : ℝ) ^ (-(k : ℝ)) * (n i : ℝ) + (2 : ℝ) ^ (-(k : ℝ)) * (meshL d / 2 * ((child (0 : Zd d) i : ℤ) : ℝ)) =
    meshL d * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * ((child n i : ℤ) : ℝ)
  rw [S05Mta.two_rpow_succ]
  unfold child
  rw [Pi.zero_apply]
  split_ifs <;> push_cast <;> ring

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {η : ℕ → Space d → ℝ} {E : ExtMetric (Space d)} {T : ℝ}

theorem edge_le (hξ : 0 < ξ) {k : ℕ} (hη : Continuous (η k)) (hE : IsLocallyRegular E) {z u : Space d} {b : ℝ}
    (h : edgeCost ξ (kapX K ξ) η E k z u ≤ ENNReal.ofReal T) (hb : ∀ p ∈ obox z (rOne d * (2 : ℝ) ^ (-(k : ℝ))), η k p ≤ b) :
    NonposCharge.intDist E (obox z (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) z (z + (2 : ℝ) ^ (-(k : ℝ)) • u) ≤ ENNReal.ofReal (unitE ξ (charge K ξ) T b k) := by
  have e0 : affE (twoPow (-(k : ℝ))) z 0 = z := by rw [affE_apply, smul_zero, add_zero]
  have e1 : affE (twoPow (-(k : ℝ))) z u = z + (2 : ℝ) ^ (-(k : ℝ)) • u := rfl
  have e2 : affE (twoPow (-(k : ℝ))) z '' obox 0 (rOne d) = obox z (rOne d * (2 : ℝ) ^ (-(k : ℝ))) := affE_image_obox _ _ _
  rw [edgeCost, zoomMet, affMet_intDist, e0, e1, e2] at h
  have h1 := mul_le_intDist_weylMet hE (w := fun x => Real.exp (-ξ * η k x)) (by fun_prop) (fun _ => Real.exp_pos _)
    (U := obox z (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) (m := Real.exp (-ξ * b)) (fun p hp => Real.exp_le_exp.2 (by nlinarith [hb p hp])) z (z + (2 : ℝ) ^ (-(k : ℝ)) • u)
  have hc : (0 : ℝ) < (twoPow (k : ℝ) * (kapX K ξ k)⁻¹ : PosReal) := (twoPow (k : ℝ) * (kapX K ξ k)⁻¹ : PosReal).2
  have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal (twoPow (k : ℝ) * (kapX K ξ k)⁻¹ : PosReal))) h1).trans h
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le] at h2
  refine (le_of_mul_ofReal (mul_pos hc (Real.exp_pos _)) h2).trans (le_of_eq ?_)
  congr 1
  have e3 : ((twoPow (k : ℝ) * (kapX K ξ k)⁻¹ : PosReal) : ℝ) = (2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ (chi K ξ * (k : ℝ)))⁻¹ := rfl
  rw [e3, unitE, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, mul_inv, ← Real.rpow_neg two_pos.le, ← Real.exp_neg, mul_comm (_ ^ _) (Real.exp _)]
  congr 3
  · ring
  · unfold chi; ring

omit [NeZero d] in
theorem nice_top {κ : ℕ → PosReal} {k top top' : ℕ} (h : k < top) (h' : k < top') : (meshLab ξ κ η E T top).nice k = (meshLab ξ κ η E T top').nice k := by
  ext n
  refine and_congr Iff.rfl ?_
  exact ⟨fun H _ => H h, fun H _ => H h'⟩

omit [NeZero d] in
theorem eventR_top {κ : ℕ → PosReal} {k top top' : ℕ} (h : k < top) (h' : k < top') (hR : (meshLab ξ κ η E T top).eventR k) : (meshLab ξ κ η E T top').eventR k := by
  refine ⟨hR.1, ?_⟩
  rw [nice_top h' h]; exact hR.2

omit [NeZero d] in
theorem isNear_top {κ : ℕ → PosReal} {k top top' : ℕ} (h : k < top) (h' : k < top') {x : Space d} {w : Zd d} (hR : (meshLab ξ κ η E T top).IsNear k x w) :
    (meshLab ξ κ η E T top').IsNear k x w := by
  refine ⟨?_, hR.2⟩
  rw [nice_top h' h]; exact hR.1

/-- The distance along a route. -/
theorem route_le (hξ : 0 < ξ) (hT : 0 ≤ T) {k top : ℕ} (hη : Continuous (η k)) (hE : IsLocallyRegular E) {B : Set (Space d)} (hB : B ⊆ obox 0 18) {b : ℝ} (hb : ∀ p ∈ B, η k p ≤ b)
    {N : ℝ} {u v : Zd d} {γ : List (Zd d)} (h : (meshLab ξ (kapX K ξ) η E T top).IsRoute k N B u v γ) :
    NonposCharge.intDist E B (vtx k u) (vtx k v) ≤ ENNReal.ofReal (N * unitE ξ (charge K ξ) T b k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hu := unitE_nonneg (ξ := ξ) (q := charge K ξ) (b := b) hT k
  have hr : 0 < rOne d * (2 : ℝ) ^ (-(k : ℝ)) := mul_pos (zero_lt_one.trans_le (Sha.one_le_rOne d)) (scale_pos _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hu))
  clear h4
  induction γ generalizing u with
  | nil => simp at h2
  | cons a γ ih =>
    have ha : a = u := by simpa using h2
    subst ha
    have hself : vtx k a ∈ B := (h5 a (by simp)).2 fun i => by simpa using hr.le
    cases γ with
    | nil =>
      have hv : a = v := by simpa using h3
      subst hv
      rw [Bind.intDist_self E hself]; exact zero_le
    | cons c γ =>
      rw [List.isChain_cons_cons] at h1
      have h6 := ih (u := c) h1.2 (by simp) (by simpa using h3) fun z hz => h5 z (List.mem_cons_of_mem _ hz)
      obtain ⟨g1, g2⟩ := h5 a (by simp)
      have g3 : obox (vtx k a) (rOne d * (2 : ℝ) ^ (-(k : ℝ))) ⊆ B := fun p hp => g2 fun i => (hp i).le
      have h7 := edge_le (K := K) hξ hη hE (g1 (hB hself) c h1.1) fun p hp => hb p (g3 hp)
      rw [vtx_level] at h7
      refine (Bind.intDist_triangle E B _ (vtx k c) _).trans ((add_le_add ((Bind.intDist_anti E g3 _ _).trans h7) h6).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add hu (by positivity)]
      congr 1; simp only [List.length_cons]; push_cast; ring

/-- The interlevel edge at a nice vertex. -/
theorem inter_le (hξ : 0 < ξ) {k top : ℕ} (hk : k < top) (hη : Continuous (η k)) (hE : IsLocallyRegular E) {n : Zd d}
    (hn : n ∈ (meshLab ξ (kapX K ξ) η E T top).nice k) (hd : vtx k n ∈ obox (0 : Space d) 18) {b : ℝ} (hb : ∀ p ∈ obox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ))), η k p ≤ b) :
    NonposCharge.intDist E (obox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) (vtx k n) (vtx (k + 1) (child n)) ≤ ENNReal.ofReal (unitE ξ (charge K ξ) T b k) := by
  have h := edge_le (K := K) hξ hη hE ((hn.2 hk).1 hd) hb
  rwa [vtx_inter] at h

end AllChargeCovariance.Cer
