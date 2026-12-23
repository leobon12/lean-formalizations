import NonposCharge.Proofs.S06TamDet
import NonposCharge.Proofs.S06TamPro
import NonposCharge.Proofs.S06TamExt
import NonposCharge.Proofs.S06Ins
import NonposCharge.Proofs.S05Mta
import NonposCharge.Proofs.S02LipMargins
import NonposCharge.Proofs.S11ProfRoutes
import NonposCharge.Proofs.S08ConChain
import NonposCharge.Proofs.S04LawTop

/-!
# Proposition 6.3 (`prop:tame`): tame points attach to the inserted point
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S06Tam

variable {d : ℕ}

/-- The geometry `𝖪 = C_4`, `Ω = C_7°`, `ϱ = 1/2`. -/
def geo (d : ℕ) : Geometry d where
  core := cbox 0 4
  dom := obox 0 7
  rad := 1 / 2
  isOpen_dom := HigherDimLFPP.DGZ.isOpen_obox _ _
  isBounded_dom := (Metric.isBounded_closedBall (x := (0 : Space d)) (r := Real.sqrt d * 7)).subset fun x hx =>
    mem_closedBall_iff_norm.2 (norm_le_of_mem_cbox_S04Aco fun i => (hx i).le)
  isConnected_dom := (HigherDimLFPP.DGZ.convex_obox _ _).isConnected ⟨0, HigherDimLFPP.DGZ.mem_obox_self _ (by norm_num)⟩
  core_eq := ⟨{(0, 4)}, by simp, by simp⟩
  isConnected_core := (PositiveQMetric.convex_cbox' _ _).isConnected ⟨0, fun i => by simp⟩
  core_subset := fun x hx i => (hx i).trans_lt (by norm_num)
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    simp only [obox, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    refine ⟨i, ?_⟩
    have h1 := hx i
    simp only [PiLp.zero_apply, sub_zero] at h1 hi
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm] at h2
    linarith

theorem geo_dom : (geo d).dom ⊆ cbox 0 8 := fun x hx i => (hx i).le.trans (by norm_num)

/-- The tail of Lemma 5.5 is at most `e^{-cm/2}`. -/
theorem tail_exp_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) ≤ Real.exp (-(c / 2) * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  have h1 : Real.log ((m : ℝ) + 2) ≤ 2 * m := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + 2 by linarith)]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ hl]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / 2 * m by positivity)]

variable [NeZero d]

/-- Proposition 6.3 on a probability space with mesh points. -/
theorem tame_mesh (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ Cs : ℝ) :
    ∃ (c C : ℝ) (m₁ : ℕ), 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (_ : MeshPoints S ξ)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ m : ℕ, m₁ ≤ m → (m : ℝ≥0) ≤ t →
        ∀ z ∈ cbox (0 : Space d) 3,
        P {ω | ¬ ∀ u : ℝ, 0 ≤ u → ∀ x ∈ cbox z (Cs * (2 : ℝ) ^ (-(m : ℝ))),
          (∀ i : ℕ, ((m + i : ℕ) : ℝ≥0) ≤ t →
            S.H 0 ((m + i : ℕ) : ℝ) x ω - S.H 0 m z ω ≤ alphaPar K ξ * i * Real.log 2 + u) →
          weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) x z ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) / 5)) * Real.exp (ξ * u) * B t)} ≤
          ENNReal.ofReal (C * Real.exp (-c * m)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨-, -, ⟨hβ, -⟩, -, -, hm1, hm2, hm3, -, -⟩ := parameter_margins hd K hξ hq
  have hab : 0 < alphaPar K ξ + betaPar d ξ := pos_of_mul_pos_right (by linarith : 0 < ξ * (alphaPar K ξ + betaPar d ξ)) hξ.le
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  obtain ⟨C', -, hM⟩ := good_depth_tail hd RK
  obtain ⟨C₀, hC₀, hM⟩ := hM K hRK ξ hξ hq (geo d) K₀ P₀ hP₀
  obtain ⟨c₁, D₁, hc₁, hD₁, htail⟩ := hM C₀ le_rfl
  obtain ⟨c₂, D₂, hc₂, hD₂, hwalk⟩ := walk_tail hd K (mul_pos hab hl) (by positivity : 0 < Real.log 2 / (16 * ξ)) (by positivity : 0 < Real.log 2 / (8 * ξ))
  obtain ⟨σ, hσ, hsum⟩ := exists_sum_le
  set R := max Cs 0 with hR
  set N := ⌈R⌉₊ + 1 with hN
  have hRN : R ≤ N := (Nat.le_ceil R).trans (by rw [hN]; push_cast; linarith)
  obtain ⟨Ci, hCi, hins⟩ := insertion_log_lower hd K (Polynomial.C (Real.sqrt d) * (Polynomial.C R + P₀))
  obtain ⟨n₁, hn₁⟩ := chains hd hξ hq (geo d) K₀ hP₀ hC₀
  obtain ⟨n₂, hn₂⟩ := Con.exists_rad_succ_le hP₀.coeff_nonneg
  obtain ⟨n₃, hn₃⟩ := Sha.exists_poly_le P₀ one_pos (geo d).rad_pos
  obtain ⟨n₄, hn₄⟩ := Sha.exists_poly_le ((Polynomial.C 12 * P₀ + 1) * P₀ * Polynomial.C (2 * C₀)) (by norm_num : (0 : ℝ) < 1 / 50)
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨n₅, hn₅⟩ := exists_log_small (ξ * betaPar d ξ * Ci)
  obtain ⟨n₆, hn₆⟩ := Sha.exists_poly_le P₀ (by norm_num : (0 : ℝ) < 1 / 100) one_pos
  obtain ⟨n₇, hn₇⟩ := Sha.exists_poly_le (Polynomial.C R) one_pos one_pos
  obtain ⟨n₈, hn₈⟩ := Sha.exists_poly_le (Polynomial.C (K₀ * (2 * σ + 2 * C₀ * N))) (by norm_num : (0 : ℝ) < 1 / 20) one_pos
  set M := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + N with hMd
  refine ⟨min (c₁ / 2) c₂, D₁ + D₂, M, lt_min (half_pos hc₁) hc₂, add_pos hD₁ hD₂, fun {Ω _ P} S X Θ B hB t ht m hm hmt z hz => ?_⟩
  set D : DepthParam d := ⟨geo d, C₀, P₀, M, B⟩ with hD
  have hm1' : 1 ≤ m := by omega
  have hP1 := (htail M X Θ B hB t ht m hm hmt).1
  have hP2 := hwalk S z m hm1'
  have hmT : m ≤ ⌊t⌋₊ := Nat.le_floor hmt
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hBt : 0 < B t := hB.pos t ht
  have hK₀ : 0 < K₀ := by
    have h := hB.sub_le t ht 0 (by simp)
    simp only [Nat.cast_zero, tsub_zero, mul_zero, Real.rpow_zero, mul_one] at h
    exact pos_of_mul_pos_left (hBt.trans_le h) hBt.le
  refine (measure_mono_ae (t := {ω | ¬ X.depth D t ω ≤ m} ∪ {ω | ¬ (S.H 0 m z ω ≤ Real.log 2 / (8 * ξ) * m ∧ ∀ i : ℕ,
    S.H 0 ((m + i : ℕ) : ℝ) z ω - S.H 0 m z ω ≤ (alphaPar K ξ + betaPar d ξ) * Real.log 2 * i + Real.log 2 / (16 * ξ) * m)}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hP1 hP2).trans ?_))
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-c₁ * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) ≤ Real.exp (-min (c₁ / 2) c₂ * m) :=
      (tail_exp_le hc₁ hm1').trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) m.cast_nonneg))
    have h2 : Real.exp (-c₂ * m) ≤ Real.exp (-min (c₁ / 2) c₂ * m) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) m.cast_nonneg)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hD₁.le) (mul_le_mul_of_nonneg_left h2 hD₂.le)
  filter_upwards [hn₁ M (by omega) X Θ B hB t ht, ae_band_split hd S t] with ω hch hsplit hbad
  by_contra hcon
  obtain ⟨hdep, hwalk0, hwalk1⟩ : X.depth D t ω ≤ m ∧ _ ∧ _ := by
    have h := not_or.1 hcon
    exact ⟨not_not.1 h.1, not_not.1 h.2⟩
  refine hbad fun u hu x hx htame => ?_
  have hgood : ∀ j, m ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hdep.trans (by exact_mod_cast hkj)) (hcast j hj)
  have hv : ∀ (i : ℕ) (x : Space d), ∃ w : Zd d, m ≤ i → i ≤ ⌊t⌋₊ → (X.labels D t ω).IsNear i x w := fun i x => by
    by_cases h : m ≤ i ∧ i ≤ ⌊t⌋₊
    · obtain ⟨w, hw⟩ := (hP₀.component (X.labels D t ω) i (geo d).isBounded_dom h.2 (hgood i h.1 h.2).2.1).2 x
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv using hv
  have hG : Con.Good X D t ω m v :=
    { hξ := hξ
      poly := hP₀
      C₀_pos := hC₀
      split := fun i hi z => hsplit i (hcast i hi) z
      B_pos := fun i => by
        refine hB.pos _ ?_
        rcases hB.index with h | h
        · rw [h] at ht ⊢
          obtain ⟨n, rfl⟩ := ht
          exact ⟨n - i, by simp⟩
        · rw [h]; trivial
      near := fun i hi hiT x => hv i x hi hiT
      evR := fun i hi hiT => (hgood i hi hiT).2.1
      evO := fun i hi hiT => (hgood i hi hiT).2.2.2
      rad_le := fun i hi => by
        have h1 := hn₃ i (by omega)
        have h2 : (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
        calc P₀.eval (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ)) ≤ (geo d).rad * (2 : ℝ) ^ (1 * (i : ℝ)) * (2 : ℝ) ^ (-(i : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Sha.two_rpow_pos _).le
          _ = (geo d).rad := by rw [mul_assoc, h2, mul_one]
      rad_succ := fun i hi => hn₂ i (by omega)
      bud := fun i hi => by simpa using hn₄ i (by omega) }
  have hNm : R ≤ m := hRN.trans (by exact_mod_cast (by omega : N ≤ m))
  have hT : Tame X D t ω m v z K₀ R fun j => Ci * Real.log ((j : ℝ) + 2) :=
    { good := hG
      hmt := hmT
      core := rfl
      dom := geo_dom
      hz := hz
      R_nonneg := le_max_right _ _
      R_le := by
        have h1 := hn₇ m (by omega)
        rw [Polynomial.eval_C, one_mul, one_mul] at h1
        calc R * (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right h1 (Sha.two_rpow_pos _).le
          _ = 1 := by rw [← Real.rpow_add two_pos]; simp
      R_le' := by
        have h1 := hP₀.near_le m
        have h2 : (1 : ℝ) ≤ meshL d := by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd
          unfold meshL ellZero; linarith
        have h3 : (0 : ℝ) ≤ m := m.cast_nonneg
        have h4 : ((m : ℝ) + 1) ^ 2 + 2 ≤ (((m : ℝ) + 1) ^ 2 + 2) * meshL d := le_mul_of_one_le_right (by positivity) h2
        change R ≤ P₀.eval (m : ℝ)
        nlinarith
      Bt_pos := hBt
      K₀_nonneg := hK₀.le
      sub_le := fun j hj => hB.sub_le t ht j (hcast j hj)
      m1 := hm1
      m2 := hm3
      beta := hβ
      poly_le := by simpa using hn₆ m (by omega)
      ins := fun j _ hj y hy => hins S j t (hcast j hj) y z (hy.trans_eq (by
        simp only [Con.rad, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, hD]; ring))
      L_le := fun j hj => by
        have := hn₅ j (by omega)
        linarith
      walk0 := hwalk0
      walk := hwalk1
      chain := fun x hx => by
        obtain ⟨⟨Q, p, h1, h2, h3⟩, -, -⟩ := hch x hx m hdep hmt _ (hv m x le_rfl hmT)
        exact ⟨Q, p, h1, h2, fun j hj hjT => ⟨(h3 j hj hjT).1, (h3 j hj hjT).2.1, (h3 j hj hjT).2.2.2⟩⟩ }
  refine hT.total (Con.cbox_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Sha.two_rpow_pos _).le) hx) hu hσ (Nat.succ_pos _) hRN (hsum m)
    (fun i hi => htame i (hcast _ hi)) ?_
  have h9 := hn₈ m (by omega)
  rw [Polynomial.eval_C, one_mul] at h9
  exact h9

end S06Tam

variable {d : ℕ} [NeZero d]

/-- **Proposition 6.3** (`prop:tame`). -/
theorem tame_attachment (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (K₀ Cs : ℝ) :
    ∃ (c C : ℝ) (m₁ : ℕ), 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ m : ℕ, m₁ ≤ m → (m : ℝ≥0) ≤ t →
        ∀ z ∈ cbox (0 : Space d) 3,
        P {ω | ¬ ∀ u : ℝ, 0 ≤ u → ∀ x ∈ cbox z (Cs * (2 : ℝ) ^ (-(m : ℝ))),
          (∀ i : ℕ, ((m + i : ℕ) : ℝ≥0) ≤ t →
            S.H 0 ((m + i : ℕ) : ℝ) x ω - S.H 0 m z ω ≤ alphaPar K ξ * i * Real.log 2 + u) →
          weightedDistanceIn ξ (fun y => S.insertedOne ξ t z y ω) (cbox 0 8) x z ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) / 5)) * Real.exp (ξ * u) * B t)} ≤
          ENNReal.ofReal (C * Real.exp (-c * m)) := by
  obtain ⟨c, C, m₁, hc, hC, h⟩ := S06Tam.tame_mesh hd K hξ hq K₀ Cs
  refine ⟨c, C, m₁, hc, hC, fun {Ω _ P} S Θ B hB t ht m hm hmt z hz => ?_⟩
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, hle⟩ := S06Tam.exists_mesh S ξ
  refine (hle _).trans ?_
  have h1 := h (S06Tam.pull S he) X Θ B (NonposCharge.Proofs.IsUpperProfile.transfer hd hξ _ hB) t ht m hm hmt z hz
  simp only [S06Tam.insertedOne_pull] at h1
  exact h1

end NonposCharge.Proofs
