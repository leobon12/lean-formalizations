import NonposCharge.Proofs.S06MarGraph
import NonposCharge.Proofs.S06Tam
import NonposCharge.Proofs.S03Env
import NonposCharge.Proofs.S07LipMark

/-!
# Proposition 7.7 (`prop:marktoinsert`): from cheap marked graphs to inserted distances
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

namespace S06Mar

variable {d : ℕ}

/-- If `U^𝗐(G) < u ≤ K̂`, there is a point `x ∈ G ∩ 𝖶` with `X^𝗐(x) < u`. -/
theorem exists_point {m : ℕ} (w : NonposCharge.Target d m) {α κ u : ℝ} (hκ : 0 ≤ κ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d))
    (huκ : u ≤ κ) (h : w.mark α κ f n G < u) : ∃ x ∈ G ∩ w.win, w.barrier α f n x < u := by
  by_contra hcon
  push Not at hcon
  refine h.not_ge ?_
  have hpos := sub_pos.2 w.lo_lt_hi
  rw [Target.mark_eq, le_div_iff₀ hpos]
  refine (ENNReal.ofReal_le_iff_le_toReal ((Target.lintegral_slice_le w hκ α f n G).trans_lt ENNReal.ofReal_lt_top).ne).1 ?_
  calc ENNReal.ofReal (u * (w.hi - w.lo)) = ∫⁻ _ in Icc w.lo w.hi, ENNReal.ofReal u := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul' hpos.le]
    _ ≤ _ := lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (le_csInf (insert_nonempty _ _) (by
        rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact huκ
        · exact hcon x hx.1))

/-- `2^{-m/5} e^{ξ(τm+1)} ≤ e^ξ 2^{-m/10}` for `τ ≤ log 2/(20ξ)`. -/
theorem num_le {ξ τ : ℝ} (hξ : 0 < ξ) (hτ : τ ≤ Real.log 2 / (20 * ξ)) (m : ℕ) :
    (2 : ℝ) ^ (-((m : ℝ) / 5)) * Real.exp (ξ * (τ * m + 1)) ≤ Real.exp ξ * (2 : ℝ) ^ (-((m : ℝ) / 10)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ (by positivity)] at hτ
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_right hτ hm
  nlinarith [mul_nonneg hl.le hm]

theorem center_mem {m : ℕ} (w : NonposCharge.Target d m) : w.center ∈ cbox (0 : Space d) 3 := fun i => (w.site_mem i).trans (by norm_num)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem continuous_bandCov' (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (y : Space d) : Continuous fun x => S.bandCov s t x y := by
  simp only [S.bandCov_eq_inner hst]
  exact (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _).inner continuous_const

/-- The estimate at one outcome: the conclusion of Proposition 6.3 for both targets gives the claim. -/
theorem marked_det (S : Setup K P) {ξ η : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) (a : ℕ) {M : MarkData d} (hM : M.Valid) {ω : Ω}
    (H : ∀ w : NonposCharge.Target d M.m, w = M.w₀ ∨ w = M.w₁ → ∀ u : ℝ, 0 ≤ u → ∀ x ∈ cbox w.center (2 * (2 : ℝ) ^ (-(M.m : ℝ))),
      (∀ i : ℕ, ((M.m + i : ℕ) : ℝ≥0) ≤ (M.n : ℝ≥0) →
        S.H 0 ((M.m + i : ℕ) : ℝ) x ω - S.H 0 M.m w.center ω ≤ alphaPar K ξ * i * Real.log 2 + u) →
      weightedDistanceIn ξ (fun y => S.insertedOne ξ M.n w.center y ω) (cbox 0 8) x w.center ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((M.m : ℝ) / 5)) * Real.exp (ξ * u) * S.envB ξ η M.n))
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (min 1 (Real.log 2 / (20 * ξ))))
    (hF : S.markF ξ η a M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * τ * M.m))) :
    weightedDistanceIn ξ (fun x => S.inserted ξ M.n M.w₀.center M.w₁.center x ω) (cbox 0 8) M.w₀.center M.w₁.center ≤
      ENNReal.ofReal (2 * S.envC ξ η M.n * Real.exp (M.lam * τ * M.m) +
        2 * Real.exp ξ * (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envB ξ η M.n) := by
  have hC := S.envC_pos hξ η M.n
  have hB := S.envB_pos hξ η M.n
  have hm : (0 : ℝ) ≤ M.m := M.m.cast_nonneg
  set T := S.envC ξ η M.n * Real.exp (M.lam * τ * M.m) with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨G, hG, hJ⟩ : ∃ G ∈ segGraphs d, S.markJ ξ η a M (S.levels ω) G < ENNReal.ofReal (2 * T) := by
    have h : S.markF ξ η a M (S.levels ω) < ENNReal.ofReal (2 * T) :=
      hF.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    simpa only [Setup.markF, iInf_lt_iff, exists_prop] using h
  have hlen : graphLen ξ a (S.levels ω M.n) G ≤ ENNReal.ofReal (2 * T) := (le_self_add.trans le_self_add).trans hJ.le
  have hmark : ∀ w : NonposCharge.Target d M.m, w = M.w₀ ∨ w = M.w₁ →
      w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n G < τ * M.m + 1 := by
    intro w hw
    have h1 : ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.levels ω) M.n G)) <
        ENNReal.ofReal (2 * T) := by
      refine lt_of_le_of_lt ?_ hJ
      rcases hw with rfl | rfl
      · exact le_add_self.trans le_self_add
      · exact le_add_self
    have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h1
    rw [hT, mul_left_comm] at h2
    have h3 := lt_of_mul_lt_mul_left h2 hC.le
    have h4 : 2 * Real.exp (M.lam * τ * M.m) < Real.exp (M.lam * τ * M.m + 1) := by
      rw [Real.exp_add, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)
    have h5 := Real.exp_lt_exp.1 (h3.trans h4)
    have h6 := hM.one_le
    refine lt_of_mul_lt_mul_left (a := M.lam) ?_ (by linarith)
    linarith
  have hu : τ * M.m + 1 ≤ S.kHat ξ η M := by
    have h1 := S.one_le_sN ξ η M.n
    have h2 : τ * M.m ≤ 1 * M.m := mul_le_mul_of_nonneg_right (hτ.2.trans (min_le_left _ _)) hm
    unfold Setup.kHat; linarith
  have hu0 : 0 ≤ τ * M.m + 1 := by have := hτ.1; positivity
  have hpt : ∀ w : NonposCharge.Target d M.m, w = M.w₀ ∨ w = M.w₁ → ∃ x ∈ G,
      weightedDistanceIn ξ (fun y => S.insertedOne ξ M.n w.center y ω) (cbox 0 8) x w.center ≤
        ENNReal.ofReal (Real.exp ξ * (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envB ξ η M.n) := by
    intro w hw
    obtain ⟨x, hx, hbar⟩ := exists_point w (hu0.trans hu) _ _ G hu (hmark w hw)
    refine ⟨x, hx.1, (H w hw _ hu0 x (fun i => (hx.2 i).le) fun i hi => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (num_le hξ (hτ.2.trans (min_le_right _ _)) M.m) hB.le))⟩
    have hi' : M.m + i ≤ M.n := by exact_mod_cast hi
    have h1 := (Finset.le_sup' (fun l : ℕ => max 0 (S.levels ω (M.m + l) x - S.levels ω M.m w.center - alphaPar K ξ * l * Real.log 2))
      (Finset.mem_range.2 (by omega : i < M.n - M.m + 1))).trans hbar.le
    have h2 := (le_max_right _ _).trans h1
    change S.levels ω (M.m + i) x - S.levels ω M.m w.center ≤ _
    linarith
  obtain ⟨x₀, hx₀, h₀⟩ := hpt _ (Or.inl rfl)
  obtain ⟨x₁, hx₁, h₁⟩ := hpt _ (Or.inr rfl)
  have hn0 : (0 : ℝ) ≤ ((M.n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hcov : ∀ x y, 0 ≤ betaPar d ξ * S.bandCov 0 ((M.n : ℝ≥0) : ℝ) x y := fun x y => mul_nonneg hβ (by
    rw [bandCov_eq_covInt S hn0]; exact covInt_nonneg K _ (scale_pos _) (scale_le hn0))
  set g : Space d → ℝ := fun x => S.inserted ξ M.n M.w₀.center M.w₁.center x ω with hg
  have hgc : Continuous g := ((S.continuous_H hn0 ω).sub ((continuous_bandCov' S hn0 _).const_mul _)).sub
    ((continuous_bandCov' S hn0 _).const_mul _)
  have hg0 : ∀ x, g x ≤ S.insertedOne ξ M.n M.w₀.center x ω := fun x => by
    have := hcov x M.w₁.center
    simp only [hg, Setup.inserted, Setup.insertedOne]; linarith
  have hg1 : ∀ x, g x ≤ S.insertedOne ξ M.n M.w₁.center x ω := fun x => by
    have := hcov x M.w₀.center
    simp only [hg, Setup.inserted, Setup.insertedOne]; linarith
  have hgH : ∀ x, g x ≤ S.levels ω M.n x := fun x => by
    have h1 := hcov x M.w₀.center
    have h2 := hcov x M.w₁.center
    change S.H 0 ((M.n : ℝ≥0) : ℝ) x ω - _ - _ ≤ S.H 0 (M.n : ℝ) x ω
    rw [NNReal.coe_natCast] at h1 h2 ⊢
    linarith
  have hGU : G ⊆ cbox 0 8 := fun x hx i => (hG.2.1 hx i).le
  have d0 : weightedDistanceIn ξ g (cbox 0 8) M.w₀.center x₀ ≤ _ :=
    (weightedDistanceIn_comm ξ hgc _ _ _).trans_le ((weightedDistanceIn_mono hξ.le hg0 _ _ _).trans h₀)
  have d1 : weightedDistanceIn ξ g (cbox 0 8) x₁ M.w₁.center ≤ _ := (weightedDistanceIn_mono hξ.le hg1 _ _ _).trans h₁
  have d2 : weightedDistanceIn ξ g (cbox 0 8) x₀ x₁ ≤ _ := (weightedDistanceIn_mono hξ.le hgH _ _ _).trans
    ((distance_le_graphLen ξ a (S.continuous_H (Nat.cast_nonneg M.n) ω) hG hGU hx₀ hx₁).trans hlen)
  refine (weightedDistanceIn_triangle ξ hgc _ _ x₁ _).trans ((add_le_add ((weightedDistanceIn_triangle ξ hgc _ _ x₀ _).trans
    (add_le_add d0 d2)) d1).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hT]; ring

end S06Mar

variable {d : ℕ} [NeZero d]

/-- **Proposition 7.7** (`prop:marktoinsert`). -/
theorem marked_to_inserted (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ (c C : ℝ) (m₃ : ℕ), 0 < c ∧ 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (M : MarkData d), M.Valid → m₃ ≤ M.m →
        P {ω | ¬ ∀ τ ∈ Ioc (0 : ℝ) (min 1 (Real.log 2 / (20 * ξ))),
          S.markF ξ η (expA ξ Cpp) M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * τ * M.m)) →
          weightedDistanceIn ξ (fun x => S.inserted ξ M.n M.w₀.center M.w₁.center x ω) (cbox 0 8) M.w₀.center M.w₁.center ≤
            ENNReal.ofReal (2 * S.envC ξ η M.n * Real.exp (M.lam * τ * M.m) +
              C * (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envB ξ η M.n)} ≤ ENNReal.ofReal (C * Real.exp (-c * M.m)) := by
  obtain ⟨-, -, ⟨hβ, -⟩, -⟩ := parameter_margins hd K hξ hq
  obtain ⟨K₀, -, hK⟩ := envelope_properties hd K hξ hq
  obtain ⟨c, C, m₁, hc, hC0, h⟩ := tame_attachment hd K hξ hq K₀ 2
  refine ⟨c, 2 * C + 2 * Real.exp ξ, m₁, hc, by positivity, fun η hη {Ω _ P} S M hM hm => ?_⟩
  have hB := S.envB_pos hξ η M.n
  have hmn : (M.m : ℝ≥0) ≤ (M.n : ℝ≥0) := by exact_mod_cast hM.le
  have hE := fun w : Target d M.m => h S _ _ (hK η hη S).2.1.1 (M.n : ℝ≥0) ⟨M.n, rfl⟩ M.m hm hmn w.center (S06Mar.center_mem w)
  have hprof : S.envProfile ξ η (M.n : ℝ≥0) = S.envB ξ η M.n := by rw [Setup.envProfile, Nat.floor_natCast]
  simp only [hprof] at hE
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add (hE M.w₀) (hE M.w₁)).trans ?_))
  · by_contra hcon
    have h0 := not_or.1 hcon
    refine hω fun τ hτ hF => ?_
    refine (S06Mar.marked_det S hξ hβ.le _ hM (fun w hw => ?_) hτ hF).trans (ENNReal.ofReal_le_ofReal ?_)
    · rcases hw with rfl | rfl
      · exact not_not.1 h0.1
      · exact not_not.1 h0.2
    · have : 0 ≤ 2 * C * ((2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envB ξ η M.n) := by positivity
      linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 2 * Real.exp ξ * Real.exp (-c * M.m) := by positivity
    linarith

end NonposCharge.Proofs
