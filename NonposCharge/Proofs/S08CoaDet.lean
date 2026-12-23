import NonposCharge.Proofs.S08CoaPath

/-!
# Proposition 6.4 (`prop:coarse`): the estimates for one outcome

`mid_le`: from `X^m_{v_m(x)}` to `X^m_{v_m(y)}`, Steps 2 and 3 of the text. `end_le`: from `X^m_{v_m(w)}` to the inserted point `w`, Step 4, with an arbitrary constant in the
bound of the profile.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S08Coa

open Sha

variable {d : ℕ}

theorem clampPt_lip (y : Space d) (ρ : ℝ) (u u' : Space d) (i : Fin d) : |Con.clampPt y ρ u i - Con.clampPt y ρ u' i| ≤ |u i - u' i| := by
  change |max (y i - ρ) (min (u i) (y i + ρ)) - max (y i - ρ) (min (u' i) (y i + ρ))| ≤ _
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))))

theorem clampPt_eq {y x : Space d} {ρ : ℝ} (hx : x ∈ cbox y ρ) : Con.clampPt y ρ x = x := by
  ext i
  change max (y i - ρ) (min (x i) (y i + ρ)) = x i
  have := abs_le.1 (hx i)
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {X : MeshPoints S ξ}
  {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {m : ℕ} {v : ℕ → Space d → Zd d}

/-- The constant of the coarse comparison for one outcome. -/
def kap (D : DepthParam d) (ξ : ℝ) (t : ℝ≥0) (m : ℕ) (err : ℝ) : ℝ :=
  Real.exp (2 * ξ * err) * (D.P₀.eval (m : ℝ) * (2 * D.C₀ * D.B (t - m)))

theorem mid_le (h : Con.Good X D t ω m v) (hmT : m ≤ ⌊t⌋₊) {R : ℝ} (hR : 1 ≤ R) (hdom : D.geo.dom = obox 0 R) (hrad : Con.rad D m ≤ 1 / 2)
    {x y : Space d} (hx : x ∈ cbox (0 : Space d) (R - 1)) (hy : y ∈ cbox (0 : Space d) (R - 1)) (hxy : (2 : ℝ) ^ (-(m : ℝ)) ≤ ‖y - x‖)
    {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ z, g z ≤ f z + S.H m t z ω) {err : ℝ}
    (hosc : ∀ a ∈ D.geo.domPlus, ∀ b ∈ D.geo.domPlus, (∀ i, |a i - b i| ≤ 16 * D.P₀.eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) → f a ≤ f b + err) :
    weightedDistanceIn ξ g D.geo.dom (X.pt t m (v m x) ω) (X.pt t m (v m y) ω) ≤
      ENNReal.ofReal (2 * kap D ξ t m err) * weightedDistanceIn ξ f (cbox 0 R) x y := by
  have hξ := h.hξ
  have hC := h.C₀_pos
  have hB := h.B_pos m
  have hP := h.eval_ge m
  have hs := Sha.two_rpow_pos (m : ℝ)
  have hrp := h.rad_pos m
  have hrg := h.rad_ge m
  set s := (2 : ℝ) ^ (-(m : ℝ)) with hsd
  set r := Con.rad D m with hr
  have hre : 16 * D.P₀.eval (m : ℝ) * s = 16 * r := by rw [hr, Con.rad]; ring
  simp only [hre] at hosc
  set c : Space d → Space d := Con.clampPt 0 (R - 2 * r)
  have hcm : ∀ u, c u ∈ cbox (0 : Space d) (R - 2 * r) := fun u => Con.clampPt_mem (by linarith) u
  have hcn : ∀ u ∈ cbox (0 : Space d) R, c u ∈ cbox u (2 * r) := fun u hu => Con.clampPt_near (by linarith) hu
  have hcV : ∀ u, cbox (c u) r ⊆ D.geo.dom := fun u z hz => by
    rw [hdom]; intro i
    have := Con.cbox_trans hz (hcm u) i
    linarith
  have hdp : D.geo.dom ⊆ D.geo.domPlus := fun a ha => ⟨a, ha, fun i => by simp⟩
  have hcd : ∀ u, c u ∈ D.geo.dom := fun u => hcV u fun i => by rw [sub_self, abs_zero]; exact hrp.le
  have hplus : ∀ u ∈ cbox (0 : Space d) R, ∀ z ∈ cbox u s, z ∈ D.geo.domPlus := fun u hu z hz =>
    ⟨c u, hcd u, fun i => by
      have := Con.cbox_trans hz (Con.cbox_symm (hcn u hu)) i
      linarith⟩
  set G : Space d → Space d := fun u => X.pt t m (v m (c u)) ω with hG
  have hGm : ∀ u, G u ∈ D.geo.dom := fun u => hcV u (h.pt_mem_rad le_rfl hmT _)
  have hκ : 0 ≤ kap D ξ t m err := by unfold kap; positivity
  have ex : c x = x := clampPt_eq (Con.cbox_le (by linarith) hx)
  have ey : c y = y := clampPt_eq (Con.cbox_le (by linarith) hy)
  have main : ∀ γ : ℝ → Space d, HigherDimLFPP.IsPcwC1Path γ x y → MapsTo γ (Icc 0 1) (cbox 0 R) →
      weightedDistanceIn ξ g D.geo.dom (G x) (G y) ≤ ENNReal.ofReal (2 * kap D ξ t m err * HigherDimLFPP.lfppLength ξ f γ) := fun γ hγ hU => by
    refine coarse_path hf hγ hU hs hκ hxy (M := fun u => ξ * (f u - err)) (fun u hu z hz => ?_)
      (E := fun a b => weightedDistanceIn ξ g D.geo.dom (G a) (G b)) (fun a _ => ?_) (fun a b => weightedDistanceIn_comm ξ hg _ _ _)
      (fun a b e => weightedDistanceIn_triangle ξ hg _ _ _ _) fun u hu u' hu' huu => ?_
    · refine mul_le_mul_of_nonneg_left ?_ hξ.le
      have hz' : z ∈ cbox u s := mem_cbox_of_norm_le (mem_closedBall_iff_norm.1 hz)
      have := hosc u (hplus u hu u fun i => by rw [sub_self, abs_zero]; exact hs.le) z (hplus u hu z hz') fun i => by
        rw [abs_sub_comm]; have := hz' i; linarith
      linarith
    · exact le_antisymm (Con.Joined.dist_le (joined_self (hGm a))) zero_le
    · obtain ⟨γ', hγ'⟩ := h.poly.route_level (X.labels D t ω) m D.geo.isBounded_dom hmT (h.evR m le_rfl hmT) (c u) (c u') _ _
        (fun i => by
          have h1 := clampPt_lip 0 (R - 2 * r) u u' i
          have h2 := mem_cbox_of_norm_le huu i
          rw [abs_sub_comm] at h2
          exact h1.trans (h2.trans (by linarith))) (h.near m le_rfl hmT _) (h.near m le_rfl hmT _)
      have h1 := joined_route X (D := D) (Con.natCast_le hmT) hC hB (hcV u) hγ'
      have h2 := S06Tam.joined_change hξ (f := g) (b := f u + err) h1 fun z hz => by
        have h3 := hosc z (hdp (hcV u hz)) u (hplus u hu u fun i => by rw [sub_self, abs_zero]; exact hs.le) fun i => by
          have := Con.cbox_trans hz (hcn u hu) i
          change |z i - u i| ≤ 2 * r + r at this
          linarith
        have := hfg z
        linarith
      refine (Con.Joined.dist_le (h2.mono (hcV u) le_rfl)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have e1 : Real.exp (ξ * (f u + err)) = Real.exp (2 * ξ * err) * Real.exp (ξ * (f u - err)) := by rw [← Real.exp_add]; congr 1; ring
      rw [e1]; unfold kap; ring
  have e : weightedDistanceIn ξ g D.geo.dom (X.pt t m (v m x) ω) (X.pt t m (v m y) ω) = weightedDistanceIn ξ g D.geo.dom (G x) (G y) := by
    simp only [hG, ex, ey]
  rw [e]
  change _ ≤ ENNReal.ofReal (2 * kap D ξ t m err) * ⨅ Q : {Q : ℝ → Space d // HigherDimLQGMetric.IsPiecewiseC1Path Q x y ∧ MapsTo Q (Icc 0 1) (cbox 0 R)},
    HigherDimLQGMetric.lfppLen ξ f Q.1
  have hκ' : 0 < kap D ξ t m err := by unfold kap; positivity
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun Q => ?_
  rw [lfppLen_eq_ofReal hf Q.2.1, ← ENNReal.ofReal_mul (by positivity)]
  exact main Q.1 Q.2.1 Q.2.2

/-- The chain at an inserted point `w`, if `𝔅_{t-j} ≤ M 2^{(χ+1/100)j}` for the levels `j` of the chain. -/
theorem end_le (h : Con.Good X D t ω m v) (hmT : m ≤ ⌊t⌋₊) {w : Space d} (hw : w ∈ D.geo.core) {M : ℝ} (hM : 0 ≤ M)
    (hsub : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → D.B (t - j) ≤ M * (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (j : ℝ)))
    (chain : ∃ (Q : ℕ → ℝ → Space d) (p : ℕ → Space d), p m = X.pt t m (v m w) ω ∧ p (⌊t⌋₊ + 1) = w ∧
      ∀ j : ℕ, m ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (p j) (p (j + 1)) ∧ MapsTo (Q j) (Icc 0 1) (cbox w (Con.rad D j)) ∧
        weightedLength ξ (fun y => S.H j t y ω) (Q j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 1 / 50) * (j : ℝ)) * D.B (t - j)))
    {f : Space d → ℝ} (hf : Continuous f) (hfw : ∀ z, f z ≤ S.H 0 t z ω - betaPar d ξ * S.bandCov 0 t z w) (hβ : 0 < betaPar d ξ)
    {L : ℕ → ℝ} (ins : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → ∀ z ∈ cbox w (Con.rad D j), j * Real.log 2 - L j ≤ S.bandCov 0 t z w)
    (hL : ∀ j, m ≤ j → ξ * betaPar d ξ * L j ≤ Real.log 2 * (j / 100)) :
    weightedDistanceIn ξ f D.geo.dom (X.pt t m (v m w) ω) w ≤
      ENNReal.ofReal (M * ∑ j ∈ Finset.Icc m ⌊t⌋₊, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) := by
  obtain ⟨Q, p, hp, hpw, hQ⟩ := chain
  set β := betaPar d ξ with hβd
  have hpc : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → weightedDistanceIn ξ f D.geo.dom (p j) (p (j + 1)) ≤
      ENNReal.ofReal (M * Real.exp (ξ * S.H 0 j w ω) * (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ))) := fun j hj hjt => by
    obtain ⟨h1, h2, h3⟩ := hQ j hj hjt
    have h4 := S06Tam.joined_change h.hξ (f := f) (b := S.H 0 j w ω + Real.log 2 / (200 * ξ) * j - β * (j * Real.log 2 - L j))
      ⟨Q j, h1, h2, h3⟩ fun z hz => by
        have h5 := h.osc hj hjt hw (h.sub_dom hw hj hz) (by linarith [h.rad_pos j]) hz
        have h6 := mul_le_mul_of_nonneg_left (ins j hj hjt z hz) hβ.le
        have h7 := hfw z
        rw [h.split j hjt z] at h7
        linarith
    refine (Con.Joined.dist_le (h4.mono (h.sub_dom hw hj) le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h8 := S06Tam.term_le (ξb := ξ * (S.H 0 j w ω + Real.log 2 / (200 * ξ) * j - β * (j * Real.log 2 - L j))) (ξu := ξ * S.H 0 j w ω)
      (e₁ := (j : ℝ) / 200 - ξ * β * j + j / 100) (e₂ := -(1 - 1 / 50) * (j : ℝ)) (e₃ := -S06Mom.rate K ξ * (j : ℝ)) (K₀ := M) (B := 1)
      (by simpa using hsub j hj hjt) (by simpa using hM) ?_ ?_
    · simpa using h8
    · have h3 := hL j hj
      have hξ := h.hξ
      have h5 : ξ * (Real.log 2 / (200 * ξ) * j) = Real.log 2 * ((j : ℝ) / 200) := by field_simp
      calc _ = ξ * S.H 0 j w ω + ξ * (Real.log 2 / (200 * ξ) * j) - ξ * β * j * Real.log 2 + ξ * β * L j := by ring
        _ ≤ _ := by rw [h5]; linarith
    · have h3 := j.cast_nonneg (α := ℝ)
      unfold chi S06Mom.rate
      nlinarith
  rw [← hp]
  conv_lhs => rw [← hpw]
  refine (Sha.dist_chain_le hf hmT hpc).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (le_of_eq (Finset.sum_congr rfl fun j _ => by ring))

end NonposCharge.Proofs.S08Coa
