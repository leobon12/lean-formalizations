import ChargeContinuity.D3Det
import ChargeContinuity.SkelD

/-!
# `StD3`, part 2: cones, one realization (deterministic)

`part_a`: clause (a), from the clause `join` of `LocEv` and the second clause of `StD2` in the region `B̄(0,ρ+2)`; the function `PhiA` of the class `𝒯` is explicit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D3
open A1 (InT)

variable {d : ℕ}

/-- the second clause of `StD2` -/
def Pts2 (φ : PinDensity (Space d)) (g : Distr d) (q ρ δs N C : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ δ H k₀ C₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → 0 ≤ C₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ + C₀) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ g q δ H k₀ x →
    ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ‖y - x‖ ≤ C₀ * msh k → ∃ v, ‖v - y‖ ≤ msh k ∧ RegPt φ g q (min δ δs / 2) (H + C) (C * (N + k₀) + Φ (1 / δ + C₀)) v

/-- the threshold and the cost in (a) -/
def PhiA (b C₁ C₂ cs δs : ℝ) (Φ₁ Φ₂ : ℝ → ℝ) (X : ℝ) : ℝ := (C₁ + 1) * Φ₂ (128 * X) + Φ₁ (2 / δs * X) + (1 / cs ^ 2 * X ^ 2 + (C₁ + 1) * Real.exp (b * C₂) * (128 * X + 1))

theorem phiA_inT {b C₁ C₂ cs δs : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} (hb : 0 ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hcs : 0 < cs) (hcs1 : cs ≤ 1) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (h1 : InT Φ₁) (h2 : InT Φ₂) : InT (PhiA b C₁ C₂ cs δs Φ₁ Φ₂) := by
  have e1 : 1 ≤ 2 / δs := by rw [le_div_iff₀ hδs]; linarith
  have e2 : 1 ≤ 1 / cs ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hcs.le hcs1
  have e3 : 1 ≤ (C₁ + 1) * Real.exp (b * C₂) := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  exact (((h2.comp (InT.id.const_mul (by norm_num))).const_mul (by linarith)).add (h1.comp (InT.id.const_mul e1))).add (((InT.id.pow 2).const_mul e2).add (((InT.id.const_mul (by norm_num)).add (InT.const le_rfl)).const_mul e3))

/-- a scale for the aperture -/
theorem exists_scale {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) : ∃ m : ℕ, msh m ≤ κ / 16 ∧ (2 : ℝ) ^ (m + 2) ≤ 128 * (1 / κ) := by
  obtain ⟨p, h1, h2⟩ := exists_nat_pow_near (x := 1 / κ) (y := (2 : ℝ)) (by rw [le_div_iff₀ hκ0]; linarith) (by norm_num)
  refine ⟨p + 5, ?_, ?_⟩
  · have h3 : 1 < 2 ^ (p + 1) * κ := (div_lt_iff₀ hκ0).1 h2
    have h4 := D1.msh_mul_pow (p + 5)
    have h5 : (2 : ℝ) ^ (p + 5) = 16 * 2 ^ (p + 1) := by ring
    rw [h5] at h4
    have h6 := msh_pos (p + 5)
    nlinarith
  · calc (2 : ℝ) ^ (p + 5 + 2) = 128 * 2 ^ p := by ring
      _ ≤ _ := by gcongr

variable {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b b₁ c₁ ρ L₀ w₁ C₁ C₂ N δs C qb : ℝ} {Φ₁ Φ₂ Φ : ℝ → ℝ}

theorem min_facts {δ δs : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδs : 0 < δs) (hδs1 : δs ≤ 1) : 0 < min δ δs ∧ min δ δs ≤ 1 ∧ δ * δs ≤ min δ δs :=
  ⟨lt_min hδ hδs, (min_le_left _ _).trans hδ1, le_min (mul_le_of_le_one_right hδ.le hδs1) (mul_le_of_le_one_left hδs.le hδ1)⟩

/-- the three thresholds: the depth of the new points, the threshold of `join`, the absorption of the geometric sum -/
theorem thresholds {cs δ k₀ X T : ℝ} (hcs0 : 0 < cs) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hN : 0 ≤ N) (hk₀ : 0 ≤ k₀) (hX1 : 1 ≤ X) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδX : 1 / δ ≤ X) (h1 : InT Φ₁) (h2 : InT Φ₂)
    (hT : (C₁ * (1 + C₂) + C₂) * (N + k₀) + PhiA b C₁ C₂ cs δs Φ₁ Φ₂ X ≤ T) :
    C₂ * (N + k₀) + Φ₂ (128 * X) ≤ T ∧ C₁ * (N + (C₂ * (N + k₀) + Φ₂ (128 * X))) + Φ₁ (1 / (min δ δs / 2)) ≤ T ∧ 1 / (2 * (cs * δ) ^ 2) ≤ T := by
  obtain ⟨hd0, hd1, hdd⟩ := min_facts hδ hδ1 hδs hδs1
  simp only [PhiA] at hT
  have hNk : 0 ≤ N + k₀ := by linarith
  have hδi : 0 < 1 / δ := by positivity
  set F : ℝ := Φ₂ (128 * X)
  have hF1 : 1 ≤ F := h2.one_le _ (by linarith)
  have hG1 : 1 ≤ Φ₁ (2 / δs * X) := h1.one_le _ (one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hδs]; linarith) hX1)
  have pE : 0 ≤ (C₁ + 1) * Real.exp (b * C₂) * (128 * X + 1) := by positivity
  have pS : 0 ≤ 1 / cs ^ 2 * X ^ 2 := by positivity
  have pC : 0 ≤ C₁ * (1 + C₂) * (N + k₀) := by positivity
  have pC2 : 0 ≤ C₂ * (N + k₀) := by positivity
  have pF : 0 ≤ C₁ * F := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have e1 : 1 / (min δ δs / 2) ≤ 2 / δs * X := by
      calc 1 / (min δ δs / 2) = 2 / min δ δs := by field_simp
        _ ≤ 2 / (δ * δs) := by gcongr
        _ = 2 / δs * (1 / δ) := by field_simp
        _ ≤ _ := by gcongr
    have e2 := h1.le_of_le (by rw [le_div_iff₀ (by positivity)]; linarith) e1
    have e3 : C₁ * (N + (C₂ * (N + k₀) + F)) ≤ C₁ * (1 + C₂) * (N + k₀) + C₁ * F := by
      have : C₁ * N ≤ C₁ * (N + k₀) := by gcongr; linarith
      calc C₁ * (N + (C₂ * (N + k₀) + F)) = C₁ * N + C₁ * C₂ * (N + k₀) + C₁ * F := by ring
        _ ≤ _ := by linarith
    linarith
  · have e1 : 1 / (2 * (cs * δ) ^ 2) ≤ 1 / cs ^ 2 * X ^ 2 := by
      calc 1 / (2 * (cs * δ) ^ 2) = 1 / cs ^ 2 * (1 / δ) ^ 2 / 2 := by field_simp
        _ ≤ 1 / cs ^ 2 * (1 / δ) ^ 2 := half_le_self (by positivity)
        _ ≤ _ := by gcongr
    linarith

/-- the cost at the level `j`: half of the exponent absorbs the geometric sum -/
theorem cost_a {cs r t H B Y : ℝ} {m j : ℕ} (hC₁ : 0 ≤ C₁) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (h1 : InT Φ₁) (h2 : InT Φ₂) (hY : 1 ≤ Y) (hm : (2 : ℝ) ^ (m + 2) ≤ 128 * Y)
    (hB : PhiA b C₁ C₂ cs δs Φ₁ Φ₂ Y ≤ B) (hr : 0 < r) (hj : 1 / (2 * r ^ 2) ≤ j) :
    (2 ^ m + 1) * (C₁ * Real.exp (b * C₂) * Real.exp (t * H)) * (1 + 1 / (2 * r)) * Real.exp (-(2 * r * j)) ≤ B * Real.exp (t * H - r * j) := by
  have e1 : (1 + 1 / (2 * r)) * Real.exp (-(r * j)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have e3 : 1 / (2 * r) ≤ r * j := by
      calc 1 / (2 * r) = r * (1 / (2 * r ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    linarith [Real.add_one_le_exp (r * j)]
  have e4 : Real.exp (-(2 * r * j)) = Real.exp (-(r * j)) * Real.exp (-(r * j)) := by rw [← Real.exp_add]; congr 1; ring
  have e5 : (2 : ℝ) ^ m ≤ 128 * Y := (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm
  simp only [PhiA] at hB
  have e7 := h2.one_le (128 * Y) (by linarith)
  have e8 := h1.one_le (2 / δs * Y) (one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hδs]; linarith) hY)
  have e9 : 0 ≤ (C₁ + 1) * Φ₂ (128 * Y) := by positivity
  have e10 : 0 ≤ 1 / cs ^ 2 * Y ^ 2 := by positivity
  have e11 : (2 ^ m + 1) * (C₁ * Real.exp (b * C₂)) ≤ B := by
    calc _ ≤ (128 * Y + 1) * ((C₁ + 1) * Real.exp (b * C₂)) := by gcongr; linarith
      _ = (C₁ + 1) * Real.exp (b * C₂) * (128 * Y + 1) := by ring
      _ ≤ _ := by linarith
  calc _ = (2 ^ m + 1) * (C₁ * Real.exp (b * C₂)) * (Real.exp (t * H) * Real.exp (-(r * j))) * ((1 + 1 / (2 * r)) * Real.exp (-(r * j))) := by rw [e4]; ring
    _ ≤ (2 ^ m + 1) * (C₁ * Real.exp (b * C₂)) * (Real.exp (t * H) * Real.exp (-(r * j))) * 1 := by gcongr
    _ ≤ B * (Real.exp (t * H) * Real.exp (-(r * j))) := by rw [mul_one]; gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2

/-- **`StD3`(a)** for one realization -/
theorem part_a (hM : Tkt.Reg M) (ht : 0 < t) (htb : t ≤ b) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (h1 : InT Φ₁) (h2 : InT Φ₂) (hN : 1 ≤ N)
    (hL : LocEv M φ g χ t b₁ c₁ (ρ + 2) L₀ w₁ C₁ N Φ₁) (hP : Pts2 φ g (chg χ t) (ρ + 2) δs N C₂ Φ₂) (hC : C₁ * (1 + C₂) + C₂ ≤ C) (hΦ : ∀ X, 1 ≤ X → PhiA b C₁ C₂ (c₁ * δs / 4) δs Φ₁ Φ₂ X ≤ Φ X)
    {δ H k₀ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk₀ : 0 ≤ k₀) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) {x : Space d} (hx : x ∈ Metric.closedBall (0 : Space d) ρ) (hr : RegPt φ g (chg χ t) δ H k₀ x) {e : Space d} (he : ‖e‖ = 1) :
    ∃ y : ℕ → Space d, ∀ j : ℕ, C * (N + k₀) + Φ (1 / δ + 1 / κ) ≤ j →
      ‖y j - (x + msh j • e)‖ ≤ κ * msh j ∧ RegPt φ g (chg χ t) (c₁ * δs / 4 * δ) (H + C) (C * (N + k₀) + Φ (1 / δ + 1 / κ)) (y j) ∧
      intDist M (Cone x e κ ∩ Metric.closedBall x (2 * msh j)) x (y j) ≤ ENNReal.ofReal (Φ (1 / κ) * Real.exp (t * H - c₁ * δs / 4 * δ * j)) ∧
      ∀ i : ℕ, j ≤ i → intDist M (Cone x e κ ∩ {z | msh i / 4 ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 2 * msh j}) (y j) (y i) ≤ ENNReal.ofReal (Φ (1 / κ) * Real.exp (t * H - c₁ * δs / 4 * δ * j)) := by
  have hb : 0 < b := ht.trans_le htb
  obtain ⟨m, hm, hm2⟩ := exists_scale hκ0 hκ
  obtain ⟨hd0, hd1, hdd⟩ := min_facts hδ hδ1 hδs hδs1
  set cs : ℝ := c₁ * δs / 4 with hcs
  have hcs0 : 0 < cs := by positivity
  have hcs1 : c₁ * δs ≤ δs := mul_le_of_le_one_left hδs.le hc₁1
  have hκi : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hδi : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  set X : ℝ := 1 / δ + 1 / κ with hX
  have hX1 : 1 ≤ X := by linarith
  set F : ℝ := Φ₂ (128 * X) with hF
  have hF1 : 1 ≤ F := h2.one_le _ (by linarith)
  have hG1 : 1 ≤ Φ₁ (2 / δs * X) := h1.one_le _ (one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hδs]; linarith) hX1)
  set k' : ℝ := C₂ * (N + k₀) + F with hk'
  have hNk : 0 ≤ N + k₀ := by linarith
  have hk'0 : 0 ≤ k' := by positivity
  have hGN : 0 ≤ N + k₀ := hNk
  set T : ℝ := C * (N + k₀) + Φ X with hT
  obtain ⟨t1, t2, t3⟩ := thresholds (N := N) (k₀ := k₀) (b := b) (X := X) (T := T) hcs0 hC₁.le hC₂.le (by linarith) hk₀ hX1 hδs hδs1 hδ hδ1 (by linarith) h1 h2 (by
    have hCN : (C₁ * (1 + C₂) + C₂) * (N + k₀) ≤ C * (N + k₀) := by gcongr
    linarith [hΦ X hX1])
  have hxn : ‖x‖ ≤ ρ := by simpa using hx
  have hx2 : x ∈ Metric.closedBall (0 : Space d) (ρ + 2) := by simp; linarith
  have hreg2 : 0 < cs * δ := by positivity
  set A : ℝ := C₁ * Real.exp (b * C₂) * Real.exp (t * H) with hA
  have hax : Axis M x e (RegPt φ g (chg χ t) (min δ δs / 2) (H + C₂) k') (m) ⌈T⌉₊ fun j => ENNReal.ofReal (A * Real.exp (-(2 * (cs * δ) * j))) := by
    refine ⟨fun j hj s hs hs' => ?_, fun j hj p q hp hq hp' hq' hpq => ?_⟩
    · have hjT : T ≤ j := Nat.ceil_le.1 hj
      have hs0 : 0 ≤ s := by linarith [msh_pos j]
      have f1 : (0 : ℝ) < 2 ^ (m + 2) := by positivity
      have f2 : 128 * X = 128 * (1 / δ) + 128 * (1 / κ) := by rw [hX]; ring
      have e0 : Φ₂ (1 / δ + 2 ^ (m + 2)) ≤ F := h2.le_of_le (by linarith) (by linarith)
      have e1 : ‖x + s • e - x‖ = s := by rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hs0]
      obtain ⟨v, hv, hv'⟩ := hP δ H k₀ (2 ^ (m + 2)) hδ hδ1 hk₀ (by positivity) (j + (m + 2)) (by push_cast; have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith) x hx2 hr (x + s • e) (by
        have := norm_add_le x (s • e)
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs0] at this
        simp only [Metric.mem_closedBall, dist_zero_right]
        linarith [msh_le_one j]) (by
        rw [e1, D1.msh_add]
        have := D1.msh_mul_pow (m + 2)
        calc s ≤ msh j * (msh (m + 2) * 2 ^ (m + 2)) := by rw [this, mul_one]; exact hs'
          _ = _ := by ring)
      refine ⟨v, hv.trans_eq ?_, hv'.mono le_rfl le_rfl (by linarith)⟩
      rw [show j + (m + 2) = j + m + 1 + 1 by ring, D1.msh_succ, D1.msh_succ]; ring
    · have hjT : T ≤ j := Nat.ceil_le.1 hj
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      have inB : ∀ {w : Space d}, ‖w - x‖ ≤ 2 → w ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun {w} hw => by
        have := norm_sub_norm_le w x
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      refine (hL.join (min δ δs / 2) (H + C₂) k' (by positivity) (by linarith) hk'0 (j + m) (by push_cast; linarith) p (inB hp) q (inB hq) hp' hq' hpq).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA, mul_assoc C₁, mul_assoc C₁, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
      have e1 : t * C₂ ≤ b * C₂ := by gcongr
      have e2 : 2 * (cs * δ) * j ≤ c₁ * (min δ δs / 2) * ((j + m : ℕ) : ℝ) := by
        calc 2 * (cs * δ) * (j : ℝ) = c₁ * (δ * δs / 2) * j := by rw [hcs]; ring
          _ ≤ c₁ * (min δ δs / 2) * ((j + m : ℕ) : ℝ) := by gcongr; linarith
      linarith
  have hΦκ := hΦ (1 / κ) hκi
  obtain ⟨y, hy⟩ := cone hM (by positivity : 0 ≤ A) (by positivity : 0 < 2 * (cs * δ)) hax he hκ0 hκ hm
  refine ⟨y, fun j hj => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hy j (Nat.ceil_le.2 hj)
  refine ⟨g1, g2.mono ?_ ?_ t1, g3.trans (ENNReal.ofReal_le_ofReal (cost_a hC₁.le hδs hδs1 h1 h2 hκi hm2 hΦκ hreg2 (t3.trans hj))), fun i hi => (g4 i hi).trans (ENNReal.ofReal_le_ofReal (cost_a hC₁.le hδs hδs1 h1 h2 hκi hm2 hΦκ hreg2 (t3.trans hj)))⟩
  · have e1 : cs * δ ≤ δ * δs / 2 := by
      calc cs * δ = δ * (c₁ * δs) / 4 := by rw [hcs]; ring
        _ ≤ δ * δs / 4 := by gcongr
        _ ≤ δ * δs / 2 := by gcongr; norm_num
    linarith
  · have : 0 ≤ C₁ * (1 + C₂) := by positivity
    linarith

end ChargeContinuity.D3
