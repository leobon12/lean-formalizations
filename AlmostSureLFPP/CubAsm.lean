import AlmostSureLFPP.CubMdl
import AlmostSureLFPP.CubNum
import AlmostSureLFPP.CubLvl
import AlmostSureLFPP.CuaMain

/-!
# Step CUb, part 12: from a multi-level model to partners of all curves

`det`: at one outcome, if the points near the grid cells of `Q_{R+9}` do not have the rank `Q + 1`, the hypotheses of CUa hold with the sets "rank `≥ q - 1`". `of_mdl`: the union bound over the grid cells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (gridPts)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ}

theorem allPart_C {F G : ExtMetric (Space d)} {R M C C' δ : ℝ} (h : AllPart F G R M C δ) (hC : C ≤ C') : AllPart F G R M C' δ := fun P a b hP hl =>
  (h P a b hP hl).mono le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

theorem nfld_add (ψ b : ℝ) (φ U : C(Space d, ℝ)) : nfld ψ b (φ + U) = nfld ψ b φ + U := by unfold nfld; abel

theorem bt_mono {i₀ : ℕ} {q q' : ℕ} (hq : q < q') : tp i₀ q + 10 ≤ bt i₀ q' := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = q + k + 1 := ⟨q' - q - 1, by omega⟩
  have h1 : tp i₀ q ≤ tp i₀ (q + k) := by
    unfold tp
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  change _ ≤ tp i₀ (q + k) + 10
  omega

theorem tp_mono (i₀ : ℕ) {q q' : ℕ} (h : q ≤ q') : tp i₀ q ≤ tp i₀ q' := by
  unfold tp
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h))

theorem mem_wn {i₀ q s : ℕ} : s ∈ wn i₀ q ↔ (bt i₀ q ≤ s ∧ s ≤ tp i₀ q) ∧ 7 ∣ s := by simp [wn]

theorem bt_ge {i₀ : ℕ} (q : ℕ) : i₀ ≤ bt i₀ q := by
  cases q with
  | zero => exact le_rfl
  | succ q => have := tp_ge (i₀ := i₀) q; change i₀ ≤ tp i₀ q + 10; omega

open Classical in
theorem det {ψ L e R rm b : ℝ} (hψ : 0 < ψ) (hL : 0 ≤ L) (he : 0 < e) {i₀ T Q : ℕ} (h50 : 50 ≤ i₀) (hrm : ∀ s ≤ tp i₀ Q, rs e s ≤ rm) {Ω : Type*} {V : ℕ → Space d → Set Ω} {A : ℕ → Space d → ℕ → Set Ω} {ω : Ω} {φ U : C(Space d, ℝ)}
    (hV : ∀ z, ∀ x ∈ cbox z (e / 2), 1 < |U x| → ω ∈ V T z) (hA : ∀ z s, i₀ ≤ s → s ≤ tp i₀ Q → ω ∈ A T z s → Contact (pathMet ψ φ) z (rs e s) L)
    (hgood : ∀ z ∈ gridPts e, z ∈ cbox 0 (R + 8 * rm + e / 2) → ω ∉ X e V A (wn i₀) T (Q + 1) z) (M : ℝ) :
    AllPart (pathMet ψ (nfld ψ b φ)) (pathMet ψ (nfld ψ b (φ + U))) R M (Real.exp ψ * Real.exp (64 * (L + 1))) (10 * rm) ∧ AllPart (pathMet ψ (nfld ψ b (φ + U))) (pathMet ψ (nfld ψ b φ)) R M (Real.exp ψ * Real.exp (64 * (L + 1))) (10 * rm) := by
  set Y : ℕ → Set (Space d) := fun q => if q ≤ Q + 1 then {x | ω ∈ X e V A (wn i₀) T (q - 1) (Mnh.near e x)} else ∅ with hY
  set Rad : ℕ → Finset ℝ := fun q => if 1 ≤ q ∧ q ≤ Q + 1 then (wn i₀ (q - 1)).image (rs e) else ∅ with hRad
  have hrm0 : 0 < rm := (rs_pos he 0).trans_le (hrm 0 (Nat.zero_le _))
  have hinj : Function.Injective (rs e) := fun s s' h => by
    rcases lt_trichotomy s s' with h1 | h1 | h1
    · have := rs_mono he (Nat.succ_le_of_lt h1); have h2 := rs_pos he s
      rw [rs, pow_succ] at this; rw [← h] at this; unfold rs at this h2; nlinarith
    · exact h1
    · have := rs_mono he (Nat.succ_le_of_lt h1); have h2 := rs_pos he s'
      rw [rs, pow_succ] at this; rw [h] at this; unfold rs at this h2; nlinarith
  have hgap : ∀ s s', s + 7 ≤ s' → 100 * rs e s ≤ rs e s' := fun s s' h => by
    have h1 := rs_mono he h
    have h2 : rs e (s + 7) = 128 * rs e s := by unfold rs; rw [pow_add]; ring
    have h3 := rs_pos he s
    linarith
  have hanti : ∀ q, Y (q + 1) ⊆ Y q := fun q x hx => by
    simp only [hY] at hx ⊢
    by_cases h : q + 1 ≤ Q + 1
    · rw [ite_eq_left h] at hx
      rw [ite_eq_left (by omega)]
      cases q with
      | zero => exact hx
      | succ q => exact (X_succ.1 hx).1
    · rw [ite_eq_right h] at hx; exact absurd hx (notMem_empty x)
  have hnear : ∀ x : Space d, x ∈ cbox (Mnh.near e x) (e / 2) := fun x i => by rw [abs_sub_comm]; exact Mnh.near_mem_cbox he x i
  have H := Cua.main (d := d) ψ L R rm hψ hL hrm0 (nfld ψ b φ) U (Q + 1) Y Rad (fun q => nq i₀ (q - 1)) hanti
    (fun x hx => by
      simp only [hY]; rw [ite_eq_left (by omega)]
      exact hV _ x (hnear x) hx)
    (by simp only [hY]; exact ite_eq_right (by omega))
    (fun q r hr => by
      simp only [hRad] at hr
      by_cases hq : 1 ≤ q ∧ q ≤ Q + 1
      swap
      · rw [ite_eq_right hq] at hr; exact absurd hr (Finset.notMem_empty r)
      rw [ite_eq_left hq] at hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
      have hs' := mem_wn.1 hs
      refine ⟨rs_pos he s, hrm s (hs'.1.2.trans (tp_mono i₀ (by omega))), fun q' hq' r' hr' hor => ?_⟩
      simp only [hRad] at hr'
      by_cases hq1 : 1 ≤ q' ∧ q' ≤ Q + 1
      swap
      · rw [ite_eq_right hq1] at hr'; exact absurd hr' (Finset.notMem_empty r')
      rw [ite_eq_left hq1] at hr'
      obtain ⟨s', hs1, rfl⟩ := Finset.mem_image.1 hr'
      have hs1' := mem_wn.1 hs1
      refine hgap s s' ?_
      rcases hq'.eq_or_lt with rfl | hlt
      · have h1 : s < s' := by
          by_contra hn
          rcases hor with h | h
          · exact lt_irrefl _ h
          · exact absurd (rs_mono he (not_lt.1 hn)) (not_le.2 h)
        have := hs'.2; have := hs1'.2; omega
      · have := bt_mono (i₀ := i₀) (show q - 1 < q' - 1 by omega)
        omega)
    (fun q => nq_pos h50 _)
    (fun q hq x hx hxq hxq' => by
      have hq := Finset.mem_Icc.1 hq
      simp only [hY] at hxq
      rw [ite_eq_left hq.2] at hxq
      set z := Mnh.near e x with hz
      have hn : ω ∉ X e V A (wn i₀) T q z := by
        rcases hq.2.eq_or_lt with h | h
        · rw [h]
          refine hgood z (Mnh.near_mem e x) fun i => ?_
          have h1 := abs_add_le (z i - x i) (x i - (0 : Space d) i)
          rw [sub_add_sub_cancel] at h1
          linarith [hx i, Mnh.near_mem_cbox he x i]
        · intro h'
          refine hxq' ?_
          simp only [hY]; rw [ite_eq_left (by omega)]; exact h'
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hxq ⊢
      have hxq : ω ∈ X e V A (wn i₀) T p z := hxq
      have h2 : ¬ 2 * {s | s ∈ wn i₀ p ∧ ω ∈ A T z s ∧ ∀ z' ∈ Sh e z s, ω ∉ X e V A (wn i₀) T p z'}.ncard < (wn i₀ p).card := fun h => hn (X_succ.2 ⟨hxq, h⟩)
      set Z := (wn i₀ p).filter fun s => ω ∈ A T z s ∧ ∀ z' ∈ Sh e z s, ω ∉ X e V A (wn i₀) T p z' with hZ
      have h3 : {s | s ∈ wn i₀ p ∧ ω ∈ A T z s ∧ ∀ z' ∈ Sh e z s, ω ∉ X e V A (wn i₀) T p z'}.ncard = Z.card := by
        rw [← ncard_coe_finset]; congr 1; ext s; simp [hZ]
      rw [h3] at h2
      refine ⟨Z.image (rs e), ?_, ?_, fun r hr => ?_⟩
      · simp only [hRad]; rw [ite_eq_left hq]
        exact Finset.image_subset_image (Finset.filter_subset _ _)
      · rw [Finset.card_image_of_injective _ hinj]; unfold nq; omega
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.1 hs
        have hs1' := mem_wn.1 hs1
        have hsi : i₀ ≤ s := (bt_ge p).trans hs1'.1.1
        have hr := rs_pos he s
        have h4 : 1024 * e ≤ rs e s := by
          have := rs_gap he (s := 0) (t := s) (by omega)
          rwa [show rs e 0 = e by simp [rs]] at this
        refine ⟨z, fun i => (Mnh.near_mem_cbox he x i).trans (by linarith), (contact_nfld hψ b φ hr).2 (hA z s hsi (hs1'.1.2.trans (tp_mono i₀ (by omega))) hs2), fun y hy hyz => ?_⟩
        have hy' : ω ∈ X e V A (wn i₀) T p (Mnh.near e y) := by
          simp only [hY] at hy; rw [ite_eq_left hq.2] at hy; exact hy
        have h5 : Mnh.near e y ∉ Sh e z s := fun h => hs3 _ h hy'
        have h6 : Mnh.near e y ∈ cbox z (8 * rs e s) := fun i => by
          have h1 := abs_add_le (Mnh.near e y i - y i) (y i - z i)
          rw [sub_add_sub_cancel] at h1
          linarith [hyz i, Mnh.near_mem_cbox he y i]
        have h7 : Mnh.near e y ∈ obox z (1 / 5 * rs e s) := by
          by_contra hn'; exact h5 ⟨Mnh.near_mem e y, h6, hn'⟩
        intro i
        have h1 := abs_add_le (y i - Mnh.near e y i) (Mnh.near e y i - z i)
        rw [sub_add_sub_cancel, abs_sub_comm (y i) (Mnh.near e y i)] at h1
        linarith [h7 i, Mnh.near_mem_cbox he y i])
    M
  have hprod := mul_le_mul_of_nonneg_left (prod_le h50 hL (Q + 1) (fun q => nq i₀ (q - 1)) fun q _ => rfl) (Real.exp_pos ψ).le
  rw [nfld_add]
  exact ⟨allPart_C H.1 hprod, allPart_C H.2 hprod⟩

theorem of_mdl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ e lB M θ p₀ A₀ C π₀ R rm : ℝ} {i₀ T Q : ℕ} {φ U : ℕ → Ω → C(Space d, ℝ)} {G : ℕ → Space d → ℕ → Set Ω} {𝓛 : Space d → ℕ → MeasurableSpace Ω}
    (hψ : 0 < ψ) (h : Mdl P ψ e i₀ T φ U G 𝓛 lB M θ p₀ A₀ C π₀) (hW : Win d i₀ (wn i₀) (bt i₀) (tp i₀) p₀ A₀ C π₀) (h50 : 50 ≤ i₀) (hQ : tp i₀ Q + 10 ≤ T) (hrm : ∀ s ≤ tp i₀ Q, rs e s ≤ rm) (hrm1 : 8 * rm + e / 2 ≤ 9) (hR : 0 ≤ R) (b : ℝ) :
    P {ω | ¬ ∀ M' : ℝ, AllPart (pathMet ψ (nfld ψ b (φ T ω))) (pathMet ψ (nfld ψ b (φ T ω + U T ω))) R M' (Real.exp ψ * Real.exp (64 * (lB * Real.exp (6 * ψ * M) + 1))) (10 * rm) ∧
        AllPart (pathMet ψ (nfld ψ b (φ T ω + U T ω))) (pathMet ψ (nfld ψ b (φ T ω))) R M' (Real.exp ψ * Real.exp (64 * (lB * Real.exp (6 * ψ * M) + 1))) (10 * rm)} ≤
      ENNReal.ofReal ((2 * ((R + 9) / e) + 1) ^ d * (C * (2 : ℝ) ^ (-(A₀ * (tp i₀ Q - bt i₀ Q : ℕ))))) := by
  have he := h.he
  have hlB := h.hlB
  obtain ⟨F, hF, hFc⟩ := Mnh.exists_finset he (ρ := R + 9) (by linarith) (0 : Space d)
  have hp : ∀ z, P (X e (evV e θ U) (evA ψ e lB M φ) (wn i₀) T (Q + 1) z) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A₀ * (tp i₀ Q - bt i₀ Q : ℕ)))) := fun z =>
    prob_X (h.sys hψ) hW (Q + 1) T hQ le_rfl z
  have hC0 : 0 ≤ C := hW.nonneg.1
  refine (measure_mono (t := ⋃ z ∈ F, X e (evV e θ U) (evA ψ e lB M φ) (wn i₀) T (Q + 1) z) fun ω hω => ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => hp z).trans ?_))
  · by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    refine hω fun M' => det hψ (by positivity) he h50 hrm (V := evV e θ U) (A := evA ψ e lB M φ) (T := T) (fun z x hx hu => ⟨x, hx, ?_⟩) (fun z s _ _ hc => ?_) (fun z hz hzR => hn z ?_) M'
    · have h1 : 0 ≤ θ / 2 ^ T := div_nonneg h.hθ (by positivity)
      unfold uu; linarith
    · exact Contact.mono hc (lam_le hψ h.hM h.hlB T s)
    · have : z ∈ (F : Set (Space d)) := by rw [hF]; exact ⟨hz, fun i => (hzR i).trans (by linarith)⟩
      exact this
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFc (by positivity))

end AlmostSureLFPP.Cub
