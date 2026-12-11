import MinkowskiContent.Toll.Pieces

/-!
# The deterministic toll estimates (9.3) and (9.5) (blueprint B §5.2; packet MB-3)

Source: [MC] §9 ((9.3), (9.5)); blueprint `blueprint/B.md` §5.2.

For a length metric `D`, `d ≥ 1`, the parent `A = cube a s` (`s > 0`) with `M = m^d` children (`m ≥ 1`), `ε > 0`, and the
quantities of `Toll/Defs.lean` (`B = tollB`, `J_ε = tollJ`, `U_ε = tollU`, `Z_ε = tollZ`, `𝔅_{ε,η} = tollBad`):

* **(9.3)** `toll_le_93`: for every `η > 0`, `A_ε ≤ (M + 2) [B + min{J_ε, η U_ε} + Z_{ηε}]`;
* **(9.5)** `toll_le_95`: for `0 < η ≤ 1/4`, `A_ε ≤ (M + 10) [J_ε + 1_{𝔅_{ε,η}} + min{B, η U_ε} + Z_{ηε}]`;
* `tollBadInd_le`: `1_{𝔅_{ε,η}} ≤ (ηε)^{−q} diam(S; D^U)^q + J_{ηε}^R` (`q, R > 0`; blueprint §5.3 (iv): Markov for the
  skeleton, and two large children force `J_{ηε} ≥ 1` by N5).

The blueprint's constants `C` are explicit here (`M + 2`, `M + 10`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen mem_gen subCorner skeleton isCompact_cube isOpen_tripleCube cube_subset_tripleCube
  cubeExcess cubeDiam)

variable {d : ℕ}

open Classical in
/-- The indicator `1_{𝔅_{ε,η}} ∈ {0, 1}`. -/
def tollBadInd (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s ε η : ℝ) : ℝ≥0∞ :=
  if tollBad D m a s ε η then 1 else 0

theorem tollBadInd_of_bad {D : ContMetric d} {m : ℕ} {a : Fin d → ℝ} {s ε η : ℝ} (h : tollBad D m a s ε η) :
    tollBadInd D m a s ε η = 1 := by
  simp [tollBadInd, h]

theorem tollBadInd_of_not_bad {D : ContMetric d} {m : ℕ} {a : Fin d → ℝ} {s ε η : ℝ} (h : ¬tollBad D m a s ε η) :
    tollBadInd D m a s ε η = 0 := by
  simp [tollBadInd, h]

/-- `Σ min(x_k, y_k) ≤ min(Σ x_k, Σ y_k)`. -/
theorem sum_min_le_min_sum {ι : Type*} (t : Finset ι) (x y : ι → ℝ≥0∞) :
    ∑ k ∈ t, min (x k) (y k) ≤ min (∑ k ∈ t, x k) (∑ k ∈ t, y k) :=
  le_min (Finset.sum_le_sum fun _ _ => min_le_left _ _) (Finset.sum_le_sum fun _ _ => min_le_right _ _)

/-- `min(J, 2x) ≤ 2 min(J, x)`. -/
theorem min_two_mul_le (J x : ℝ≥0∞) : min J (2 * x) ≤ 2 * min J x := by
  rcases le_total J x with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by rw [two_mul]; exact le_self_add)
  · rw [min_eq_right h]; exact min_le_right _ _

/-- Markov's indicator bound: `ofReal c < x` gives `1 ≤ c^{−q} x^q` (`c, q > 0`). -/
theorem one_le_ofReal_rpow_neg_mul {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 < q) {x : ℝ≥0∞}
    (hx : ENNReal.ofReal c < x) : 1 ≤ ENNReal.ofReal (c ^ (-q)) * x ^ q := by
  have h1 : ENNReal.ofReal c ^ q ≤ x ^ q := ENNReal.rpow_le_rpow hx.le hq.le
  rw [ENNReal.ofReal_rpow_of_pos hc] at h1
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal (c ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc]; simp
    _ ≤ _ := mul_le_mul_right h1 _

section Main

variable {a : Fin d → ℝ} {s : ℝ} {m : ℕ}

theorem one_le_card_gen (hm : 0 < m) : (1 : ℝ≥0∞) ≤ (gen d m 1).card := by
  have := (gen_one_nonempty d hm).card_pos
  exact_mod_cast this

theorem ofReal_card_sub_one_add_one (hm : 0 < m) :
    ENNReal.ofReal ((gen d m 1).card - 1) + 1 = (gen d m 1).card := by
  have h1 : (1 : ℝ) ≤ (gen d m 1).card := by exact_mod_cast (gen_one_nonempty d hm).card_pos
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one, sub_add_cancel,
    ENNReal.ofReal_natCast]

/-- `Σ_k k_k(ε) ≤ U_ε` (`k_k(ε) = K_ε(A_k; D^U) ≤ V_ε(A_k) ≤ V_{ε/4}(A_k)`). -/
theorem sum_coverExcess_childU_le_tollU (D : ContMetric d) (hs : 0 < s) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∑ k ∈ gen d m 1, coverExcess D (tripleCube a s) (child a s m k) ε ≤ tollU D m a s ε := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) le_add_self
  exact tsub_le_tsub_right (ENat.toENNReal_le.2 ((internalCoverNum_childU_le D hs hm hk ε).trans
    (MinkowskiContent.Coarse.internalCoverNum_anti_radius D _ _ (by linarith)))) 1

/-- `V_ε(A_k) ≤ V_{ε/4}(A_k)`, the child term of `U_ε`. -/
theorem coverExcess_childIn_le (D : ContMetric d) {k : Fin d → ℕ} {ε : ℝ} (hε : 0 < ε) :
    coverExcess D (childTriple a s m k) (child a s m k) ε ≤
      cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) :=
  coverExcess_anti D _ _ (by linarith)

/-- **(9.3)**: `A_ε ≤ (M + 2) [B + min{J_ε, η U_ε} + Z_{ηε}]` for every `η > 0`. -/
theorem toll_le_93 [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    tollA D m a s ε ≤ ((gen d m 1).card + 2 : ℝ≥0∞) *
      (tollB D m a s + min (tollJ D m a s ε) (ENNReal.ofReal η * tollU D m a s ε) + tollZ D m a s (η * ε)) := by
  set M : ℝ≥0∞ := ((gen d m 1).card : ℝ≥0∞) with hM
  set B := tollB D m a s with hB
  set J := tollJ D m a s ε with hJ
  set U := tollU D m a s ε with hU
  set Z := tollZ D m a s (η * ε) with hZ
  set cS := coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4) with hcS
  set capSum := ∑ k ∈ gen d m 1, capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) with hcapSum
  have hP := lintegral_posPart_le hD hs hm hε (a := a)
  have hN1 := lintegral_negPart_le_J hD hs hm hε (a := a)
  have hN2 := lintegral_negPart_le_net hD hs hm hε hη (a := a)
  have hL : ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) ≤ capSum :=
    Finset.sum_le_sum fun k hk => lintegral_ell_le_capB hD hs hm hk hε
  have hkU := sum_coverExcess_childU_le_tollU D hs hm hε (a := a)
  have hcSZ : cS ≤ Z := le_self_add
  have hNmin : ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) ≤
      min J (2 * (ENNReal.ofReal η * U)) + 1 + M * cS := by
    have h2 : ENNReal.ofReal (2 * η) * ∑ k ∈ gen d m 1, coverExcess D (tripleCube a s) (child a s m k) ε ≤
        2 * (ENNReal.ofReal η * U) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right hkU _) _
    rcases le_total J (2 * (ENNReal.ofReal η * U)) with h | h
    · rw [min_eq_left h, add_assoc]; exact hN1.trans le_self_add
    · rw [min_eq_right h]
      exact hN2.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)
  have hB1 : (1 : ℝ≥0∞) ≤ B := le_self_add
  have hM1 : (1 : ℝ≥0∞) ≤ M := one_le_card_gen hm
  calc tollA D m a s ε
      ≤ (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0)) +
        (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0)) +
        ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) :=
        toll_le_pieces hD hs hm hε
    _ ≤ ENNReal.ofReal ((gen d m 1).card - 1) + (min J (2 * (ENNReal.ofReal η * U)) + 1 + M * cS) + capSum :=
        add_le_add (add_le_add hP hNmin) hL
    _ = M + capSum + min J (2 * (ENNReal.ofReal η * U)) + M * cS := by
        rw [hM, ← ofReal_card_sub_one_add_one hm]; ring
    _ ≤ M * B + 2 * min J (ENNReal.ofReal η * U) + M * Z := by
        refine add_le_add (add_le_add ?_ (min_two_mul_le _ _)) (mul_le_mul_right hcSZ _)
        rw [hB, tollB, mul_add, mul_one]
        exact add_le_add le_rfl (le_mul_of_one_le_left zero_le hM1)
    _ ≤ (M + 2) * B + (M + 2) * min J (ENNReal.ofReal η * U) + (M + 2) * Z := by
        refine add_le_add (add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl))
          (mul_le_mul' le_self_add le_rfl)
    _ = (M + 2) * (B + min J (ENNReal.ofReal η * U) + Z) := by ring

/-- `min(M, 8x) ≤ (M + 8) min(1, x)` in `[0, ∞]`. -/
theorem min_le_mul_min_one (M x : ℝ≥0∞) : min M (8 * x) ≤ (M + 8) * min 1 x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (mul_le_mul' le_add_self le_rfl)
  · rw [min_eq_left h, mul_one]
    exact (min_le_left _ _).trans le_self_add

/-- **(9.5)**: for `0 < η ≤ 1/4`, `A_ε ≤ (M + 10) [J_ε + 1_{𝔅_{ε,η}} + min{B, η U_ε} + Z_{ηε}]`. -/
theorem toll_le_95 [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    tollA D m a s ε ≤ ((gen d m 1).card + 10 : ℝ≥0∞) *
      (tollJ D m a s ε + tollBadInd D m a s ε η + min (tollB D m a s) (ENNReal.ofReal η * tollU D m a s ε) +
        tollZ D m a s (η * ε)) := by
  set M : ℝ≥0∞ := ((gen d m 1).card : ℝ≥0∞) with hM
  set B := tollB D m a s with hB
  set J := tollJ D m a s ε with hJ
  set U := tollU D m a s ε with hU
  set Z := tollZ D m a s (η * ε) with hZ
  set I := tollBadInd D m a s ε η with hI
  set W := min B (ENNReal.ofReal η * U) with hW
  have hB1 : (1 : ℝ≥0∞) ≤ B := le_self_add
  have hM1 : (1 : ℝ≥0∞) ≤ M := one_le_card_gen hm
  have hMreal : ENNReal.ofReal ((gen d m 1).card - 1) ≤ M := by
    rw [hM, ← ofReal_card_sub_one_add_one hm]; exact le_self_add
  -- the positive part
  have hP : ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) ≤ M * I + (M + 8) * W := by
    by_cases hbad : tollBad D m a s ε η
    · rw [hI, tollBadInd_of_bad hbad, mul_one]
      exact ((lintegral_posPart_le hD hs hm hε).trans hMreal).trans le_self_add
    · rw [hI, tollBadInd_of_not_bad hbad, mul_zero, zero_add]
      simp only [tollBad, not_or, not_exists, not_and, not_lt] at hbad
      obtain ⟨hS, hpairs⟩ := hbad
      -- the possibly large child
      obtain ⟨k₀, hk₀, hsmall⟩ : ∃ k₀ ∈ gen d m 1, ∀ k ∈ gen d m 1, k ≠ k₀ →
          cubeDiam D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ≤ ENNReal.ofReal (η * ε) := by
        by_cases hlarge : ∃ k₀ ∈ gen d m 1, ENNReal.ofReal (η * ε) < cubeDiam D (subCorner a s m 1 k₀) (s / (m : ℝ) ^ 1)
        · obtain ⟨k₀, hk₀, hl⟩ := hlarge
          exact ⟨k₀, hk₀, fun k hk hne => hpairs k₀ hk₀ k hk hne.symm hl⟩
        · simp only [not_exists, not_and, not_lt] at hlarge
          obtain ⟨k₀, hk₀⟩ := gen_one_nonempty d hm
          exact ⟨k₀, hk₀, fun k hk _ => hlarge k hk⟩
      have h8 := lintegral_posPart_le_of_one_large hD hs hm hε hη hη4 hS hk₀ hsmall
      have hVU : cubeExcess D (ε / 4) (subCorner a s m 1 k₀) (s / (m : ℝ) ^ 1) ≤ U :=
        (Finset.single_le_sum (f := fun k => cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))
          (fun _ _ => zero_le) hk₀).trans le_add_self
      have h8' : ENNReal.ofReal (8 * η) * cubeExcess D (ε / 4) (subCorner a s m 1 k₀) (s / (m : ℝ) ^ 1) ≤
          8 * (ENNReal.ofReal η * U) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right hVU _) _
      calc ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0)
          ≤ min M (8 * (ENNReal.ofReal η * U)) :=
            le_min ((lintegral_posPart_le hD hs hm hε).trans hMreal) (h8.trans h8')
        _ ≤ (M + 8) * min 1 (ENNReal.ofReal η * U) := min_le_mul_min_one _ _
        _ ≤ (M + 8) * W := mul_le_mul_right (min_le_min hB1 le_rfl) _
  -- the negative part
  have hN := lintegral_negPart_le_J hD hs hm hε (a := a)
  -- the localization part
  have hL : ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) ≤ 2 * W + 2 * Z := by
    have hk : ∀ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) ≤
        2 * min (capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))
          (ENNReal.ofReal η * cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)) +
        2 * coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
          (η * ε / 4) := by
      intro k hk
      set cB := capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)
      set V := cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)
      set cE := coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
        (η * ε / 4)
      have h1 := lintegral_ell_le_capB hD hs hm hk hε (a := a)
      have h2 := lintegral_ell_le_net hD hs hm hk hε hη (a := a)
      have h2' : ENNReal.ofReal (2 * η) * coverExcess D (childTriple a s m k) (child a s m k) ε ≤
          2 * (ENNReal.ofReal η * V) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (coverExcess_childIn_le D hε) _) _
      rcases le_total cB (2 * (ENNReal.ofReal η * V)) with h | h
      · calc _ ≤ cB := h1
          _ ≤ 2 * min cB (ENNReal.ofReal η * V) := by
              rcases le_total cB (ENNReal.ofReal η * V) with h' | h'
              · rw [min_eq_left h', two_mul]; exact le_self_add
              · rw [min_eq_right h']; exact h
          _ ≤ _ := le_self_add
      · calc _ ≤ 2 * (ENNReal.ofReal η * V) + 2 * cE := h2.trans (add_le_add h2' le_rfl)
          _ ≤ 2 * min cB (ENNReal.ofReal η * V) + 2 * cE := by
              refine add_le_add ?_ le_rfl
              rcases le_total cB (ENNReal.ofReal η * V) with h' | h'
              · rw [min_eq_left h']
                calc 2 * (ENNReal.ofReal η * V) ≤ cB := h
                  _ ≤ 2 * cB := by rw [two_mul]; exact le_self_add
              · rw [min_eq_right h']
    calc ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε))
        ≤ ∑ k ∈ gen d m 1, (2 * min (capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))
            (ENNReal.ofReal η * cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)) +
          2 * coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
            (η * ε / 4)) := Finset.sum_le_sum hk
      _ = 2 * ∑ k ∈ gen d m 1, min (capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))
            (ENNReal.ofReal η * cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)) +
          2 * ∑ k ∈ gen d m 1, coverExcess D (childTriple a s m k)
            (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) (η * ε / 4) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * W + 2 * Z := by
          refine add_le_add (mul_le_mul_right ((sum_min_le_min_sum _ _ _).trans (min_le_min ?_ ?_)) _)
            (mul_le_mul_right ?_ _)
          · rw [hB, tollB]; exact le_add_self
          · rw [← Finset.mul_sum, hU, tollU]; exact mul_le_mul_right le_add_self _
          · rw [hZ, tollZ]
            exact le_add_self
  calc tollA D m a s ε
      ≤ (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0)) +
        (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0)) +
        ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) :=
        toll_le_pieces hD hs hm hε
    _ ≤ (M * I + (M + 8) * W) + J + (2 * W + 2 * Z) := add_le_add (add_le_add hP hN) hL
    _ ≤ (M + 10) * J + (M + 10) * I + (M + 10) * W + (M + 10) * Z := by
        have e1 : M * I ≤ (M + 10) * I := mul_le_mul' le_self_add le_rfl
        have e2 : J ≤ (M + 10) * J := le_mul_of_one_le_left zero_le (hM1.trans le_self_add)
        have e3 : (M + 8) * W + 2 * W ≤ (M + 10) * W := by
          rw [← add_mul, add_assoc]; norm_num
        have e4 : 2 * Z ≤ (M + 10) * Z :=
          mul_le_mul' ((by norm_num : (2 : ℝ≥0∞) ≤ 10).trans le_add_self) le_rfl
        calc M * I + (M + 8) * W + J + (2 * W + 2 * Z) = J + M * I + ((M + 8) * W + 2 * W) + 2 * Z := by ring
          _ ≤ (M + 10) * J + (M + 10) * I + (M + 10) * W + (M + 10) * Z :=
            add_le_add (add_le_add (add_le_add e2 e1) e3) e4
    _ = (M + 10) * (J + I + W + Z) := by ring

/-- **The bad event** (blueprint §5.3 (iv)): `1_{𝔅_{ε,η}} ≤ (ηε)^{−q} diam(S; D^U)^q + J_{ηε}^R` (`q, R > 0`). -/
theorem tollBadInd_le (D : ContMetric d) {ε η q R : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hq : 0 < q) (hR : 0 < R) :
    tollBadInd D m a s ε η ≤ ENNReal.ofReal ((η * ε) ^ (-q)) * diamIn D (tripleCube a s) (skeleton m a s) ^ q +
      tollJ D m a s (η * ε) ^ R := by
  by_cases hbad : tollBad D m a s ε η
  · rw [tollBadInd_of_bad hbad]
    rcases hbad with hS | ⟨k, hk, k', hk', hne, h1, h2⟩
    · exact (one_le_ofReal_rpow_neg_mul (by positivity) hq hS).trans le_self_add
    · -- two large children: `V_{ηε/4} ≥ 1` for both, so `J_{ηε} ≥ 1`
      have hV : ∀ j, ENNReal.ofReal (η * ε) < cubeDiam D (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) →
          1 ≤ cubeExcess D (η * ε / 4) (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) := by
        intro j hj
        by_contra hlt
        have hle1 : MinkowskiContent.Scale.cubeCount D (η * ε / 4) (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) ≤ 1 := by
          have h' : (MinkowskiContent.Scale.cubeCount D (η * ε / 4) (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) :
              ℝ≥0∞) < 2 := by
            refine not_le.1 fun h2 => hlt ?_
            exact (ENNReal.le_sub_iff_add_le_right (by norm_num) (one_le_two.trans h2)).2
              (by rw [one_add_one_eq_two]; exact h2)
          have h2' : MinkowskiContent.Scale.cubeCount D (η * ε / 4) (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) < 2 := by
            exact_mod_cast h'
          exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using h2')
        have hdiam := MinkowskiContent.Coarse.diamIn_le_of_internalCoverNum_le_one hle1
        have : cubeDiam D (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) ≤ ENNReal.ofReal (η * ε) := by
          calc cubeDiam D (subCorner a s m 1 j) (s / (m : ℝ) ^ 1) ≤ 2 * ENNReal.ofReal (η * ε / 4) := hdiam
            _ = ENNReal.ofReal (2 * (η * ε / 4)) := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            _ ≤ ENNReal.ofReal (η * ε) := ENNReal.ofReal_le_ofReal (by nlinarith)
        exact absurd hj (not_lt.2 this)
      have hJ1 : 1 ≤ tollJ D m a s (η * ε) := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) =>
          min (cubeExcess D (η * ε / 4) (subCorner a s m 1 p.1) (s / (m : ℝ) ^ 1))
            (cubeExcess D (η * ε / 4) (subCorner a s m 1 p.2) (s / (m : ℝ) ^ 1))) (fun _ _ => zero_le)
          (show (k, k') ∈ (gen d m 1).offDiag from Finset.mem_offDiag.2 ⟨hk, hk', hne⟩))
        exact le_min (hV k h1) (hV k' h2)
      exact (ENNReal.one_le_rpow hJ1 hR).trans le_add_self
  · rw [tollBadInd_of_not_bad hbad]; exact zero_le

end Main

end MinkowskiContent.Toll
