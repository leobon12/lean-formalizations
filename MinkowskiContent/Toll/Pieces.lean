import MinkowskiContent.Toll.Pointwise
import MinkowskiContent.Toll.Integral

/-!
# Integrated pieces of the toll (blueprint B §5.2, proofs of (9.3) and (9.5); packet MB-3)

Source: [MC] §9 ((9.3)–(9.5)); blueprint `blueprint/B.md` §5.2.

With the notation of `Toll/Defs.lean` (`k_k(r) = K_r(A_k; D^U)`, `V_r(A_k)`, `S` the skeleton, `S_k = ∂(2A_k)`), for a
length metric, `d ≥ 1`, `s > 0`, `m ≥ 1`, `ε > 0` and integrals over `u ∈ [1, 2]` at radius `uε`:

* `toll_le_pieces`: `A_ε ≤ ∫ (φ)_+ + ∫ (φ)_− + Σ_k ∫ ℓ(A_k)` (from `χ = φ − Σ ℓ`, `ℓ ≥ 0`);
* `lintegral_posPart_le`: `∫ (φ)_+ ≤ M − 1`; `lintegral_negPart_le_J`: `∫ (φ)_− ≤ J_ε`;
* `lintegral_negPart_le_net`: `∫ (φ)_− ≤ 2η Σ_k k_k(ε) + 1 + M K_{ηε/4}(S; D^U)` (child nets + (9.4));
* `lintegral_ell_le_capB`: `∫ ℓ(A_k) ≤ B_{A_k}`; `lintegral_ell_le_net`: `∫ ℓ(A_k) ≤ 2η V_ε(A_k) + 2 K_{ηε/4}(S_k; D^{3A_k})`
  (Lemma 9.1 (c) + (9.4));
* `lintegral_posPart_le_of_one_large`: off the bad event, `∫ (φ)_+ ≤ 8η V_{ε/4}(A_{k₀})` (`0 < η ≤ 1/4`; one large child
  + (9.4) at the base point `(1 − 2η)ε`).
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

/-! ## Integration over `[1, 2]` -/

theorem volume_Icc_one_two : volume (Icc (1 : ℝ) 2) = 1 := by
  rw [Real.volume_Icc]; norm_num

theorem setLIntegral_le_const {F : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ u ∈ Icc (1 : ℝ) 2, F u ≤ c) :
    ∫⁻ u in Icc (1 : ℝ) 2, F u ≤ c := by
  calc ∫⁻ u in Icc (1 : ℝ) 2, F u ≤ ∫⁻ _ in Icc (1 : ℝ) 2, c := setLIntegral_mono' measurableSet_Icc h
    _ = c := by rw [setLIntegral_const, volume_Icc_one_two, mul_one]

/-- **Cancellation**: `F + G ≤ H` on `[1, 2]`, `∫ H ≤ ∫ G + c`, `∫ G < ∞` (`G` measurable) give `∫ F ≤ c`. -/
theorem setLIntegral_le_of_add_le {F G H : ℝ → ℝ≥0∞} (hG : Measurable G) {c : ℝ≥0∞}
    (hpt : ∀ u ∈ Icc (1 : ℝ) 2, F u + G u ≤ H u)
    (hH : ∫⁻ u in Icc (1 : ℝ) 2, H u ≤ (∫⁻ u in Icc (1 : ℝ) 2, G u) + c)
    (hGfin : ∫⁻ u in Icc (1 : ℝ) 2, G u ≠ ⊤) : ∫⁻ u in Icc (1 : ℝ) 2, F u ≤ c := by
  have h1 : (∫⁻ u in Icc (1 : ℝ) 2, G u) + ∫⁻ u in Icc (1 : ℝ) 2, F u ≤ (∫⁻ u in Icc (1 : ℝ) 2, G u) + c := by
    rw [add_comm, ← lintegral_add_right _ hG]
    exact (setLIntegral_mono' measurableSet_Icc hpt).trans hH
  exact ENNReal.le_of_add_le_add_left hGfin h1

/-- `∫_1^2 g((1+η)u) du ≤ g(1) < ∞` for antitone `g` with `g(1) < ∞`. -/
theorem setLIntegral_comp_mul_ne_top {g : ℝ → ℝ≥0∞} (hg : Antitone g) {η : ℝ} (hη : 0 ≤ η) (h1 : g 1 ≠ ⊤) :
    ∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u) ≠ ⊤ :=
  ne_top_of_le_ne_top h1 (setLIntegral_le_const fun u hu => hg (by nlinarith [hu.1]))

section Pieces

variable {a : Fin d → ℝ} {s : ℝ} {m : ℕ}

/-! ## Measurability in the radius -/

theorem measurable_phiR (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable fun u : ℝ => phiR D m a s (u * ε) := by
  simp only [phiR]
  exact ((measurable_cntR_comp_mul D _ _ hε).sub measurable_const).sub
    (Finset.measurable_sum _ fun k _ => (measurable_cntR_comp_mul D _ _ hε).sub measurable_const)

theorem measurable_ellR (D : ContMetric d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) (k : Fin d → ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : Measurable fun u : ℝ => ellR D m a s k (u * ε) := by
  simp only [ellR]
  exact (measurable_cntR_comp_mul D _ _ hε).sub (measurable_cntR_comp_mul D _ _ hε)

/-! ## The decomposition `|χ| ≤ φ_+ + φ_− + Σ ℓ` -/

theorem ofReal_abs_charac_le [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal |charac D m a s r| ≤ ENNReal.ofReal (max (phiR D m a s r) 0) +
      ENNReal.ofReal (max (-phiR D m a s r) 0) + ∑ k ∈ gen d m 1, ENNReal.ofReal (ellR D m a s k r) := by
  have hℓ : ∀ k ∈ gen d m 1, 0 ≤ ellR D m a s k r := fun k hk => ellR_nonneg hD hs hm hk hr
  have hsum0 : 0 ≤ ∑ k ∈ gen d m 1, ellR D m a s k r := Finset.sum_nonneg hℓ
  rw [← ENNReal.ofReal_sum_of_nonneg hℓ, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add (by positivity) hsum0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [charac_eq]
  rcases le_total 0 (phiR D m a s r) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    rw [abs_le]; constructor <;> linarith
  · rw [max_eq_right h, max_eq_left (by linarith)]
    rw [abs_le]; constructor <;> linarith

/-- `A_ε ≤ ∫ φ_+ + ∫ φ_− + Σ_k ∫ ℓ(A_k)`. -/
theorem toll_le_pieces [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) :
    tollA D m a s ε ≤ (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0)) +
      (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0)) +
      ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) := by
  have hφ := measurable_phiR D m a s hε.le
  have hmp : Measurable fun u : ℝ => ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) :=
    ENNReal.measurable_ofReal.comp (hφ.max measurable_const)
  have hmn : Measurable fun u : ℝ => ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) :=
    ENNReal.measurable_ofReal.comp (hφ.neg.max measurable_const)
  have hml : ∀ k ∈ gen d m 1, Measurable fun u : ℝ => ENNReal.ofReal (ellR D m a s k (u * ε)) :=
    fun k _ => ENNReal.measurable_ofReal.comp (measurable_ellR D m a s k hε.le)
  have e1 : ∫⁻ u in Icc (1 : ℝ) 2, (ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) +
      ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) + ∑ k ∈ gen d m 1, ENNReal.ofReal (ellR D m a s k (u * ε))) =
      (∫⁻ u in Icc (1 : ℝ) 2, (ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) +
        ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0))) +
      ∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, ENNReal.ofReal (ellR D m a s k (u * ε)) :=
    lintegral_add_left (hmp.add hmn) _
  have e2 : ∫⁻ u in Icc (1 : ℝ) 2, (ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) +
      ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0)) =
      (∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0)) +
      ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) :=
    lintegral_add_left hmp _
  have e3 : ∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, ENNReal.ofReal (ellR D m a s k (u * ε)) =
      ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) :=
    lintegral_finsetSum _ hml
  rw [← e3, ← e2, ← e1]
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  exact ofReal_abs_charac_le hD hs hm (by nlinarith [hu.1])

/-! ## The positive part -/

theorem lintegral_posPart_le {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) ≤
      ENNReal.ofReal ((gen d m 1).card - 1) :=
  setLIntegral_le_const fun u hu => ENNReal.ofReal_le_ofReal (max_le (phiR_le hD hs hm (by nlinarith [hu.1]))
    (by have := (gen_one_nonempty d hm).card_pos; have : (1 : ℝ) ≤ (gen d m 1).card := by exact_mod_cast this
        linarith))

/-! ## The negative part -/

/-- Pointwise `(φ_r)_− ≤ J_ε` for `r ≥ ε/4`. -/
theorem ofReal_negPart_le_J {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε r : ℝ}
    (hε : 0 < ε) (hr : ε / 4 ≤ r) :
    ENNReal.ofReal (max (-phiR D m a s r) 0) ≤ tollJ D m a s ε := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hfin : ∀ k ∈ gen d m 1, internalCoverNum D (tripleCube a s) r (child a s m k) ≠ ⊤ :=
    fun k hk => ne_top_childU hD hs hm hk hr0
  have h1 : ∀ k ∈ gen d m 1, 0 ≤ cntR D (tripleCube a s) (child a s m k) r - 1 :=
    fun k hk => by linarith [one_le_cntR_childU hD hs hm hk hr0 (a := a)]
  have hmin0 : ∀ p ∈ (gen d m 1).offDiag, 0 ≤ min (cntR D (tripleCube a s) (child a s m p.1) r - 1)
      (cntR D (tripleCube a s) (child a s m p.2) r - 1) := fun p hp => by
    obtain ⟨hp1, hp2, -⟩ := Finset.mem_offDiag.1 hp
    exact le_min (h1 _ hp1) (h1 _ hp2)
  have hkV : ∀ k ∈ gen d m 1, ENNReal.ofReal (cntR D (tripleCube a s) (child a s m k) r - 1) ≤
      cubeExcess D (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) := fun k hk => by
    rw [ofReal_cntR_sub_one (hfin k hk)]
    exact tsub_le_tsub_right (ENat.toENNReal_le.2 ((internalCoverNum_childU_le D hs hm hk r).trans
      (MinkowskiContent.Coarse.internalCoverNum_anti_radius D _ _ hr))) 1
  calc ENNReal.ofReal (max (-phiR D m a s r) 0)
      ≤ ENNReal.ofReal (∑ p ∈ (gen d m 1).offDiag, min (cntR D (tripleCube a s) (child a s m p.1) r - 1)
          (cntR D (tripleCube a s) (child a s m p.2) r - 1)) :=
        ENNReal.ofReal_le_ofReal (max_le (neg_phiR_le hD hs hm hr0) (Finset.sum_nonneg hmin0))
    _ = ∑ p ∈ (gen d m 1).offDiag, min (ENNReal.ofReal (cntR D (tripleCube a s) (child a s m p.1) r - 1))
          (ENNReal.ofReal (cntR D (tripleCube a s) (child a s m p.2) r - 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg hmin0]
        exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_min _ _
    _ ≤ tollJ D m a s ε := Finset.sum_le_sum fun p hp => by
        obtain ⟨hp1, hp2, -⟩ := Finset.mem_offDiag.1 hp
        exact min_le_min (hkV _ hp1) (hkV _ hp2)

theorem lintegral_negPart_le_J {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) ≤ tollJ D m a s ε :=
  setLIntegral_le_const fun u hu => ofReal_negPart_le_J hD hs hm hε (by nlinarith [hu.1])

/-- **Child nets + (9.4)**: `∫ (φ)_− ≤ 2η Σ_k k_k(ε) + 1 + M K_{ηε/4}(S; D^U)`. -/
theorem lintegral_negPart_le_net [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) ≤
      ENNReal.ofReal (2 * η) * ∑ k ∈ gen d m 1, coverExcess D (tripleCube a s) (child a s m k) ε + 1 +
        (gen d m 1).card * coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4) := by
  set g : (Fin d → ℕ) → ℝ → ℝ≥0∞ := fun k v => coverExcess D (tripleCube a s) (child a s m k) (v * ε) with hg
  have hganti : ∀ k, Antitone (g k) := fun k => coverExcess_comp_mul_anti D _ _ hε.le
  have hGk : ∀ k, Measurable fun u : ℝ => g k ((1 + η) * u) :=
    fun k => (hganti k).measurable.comp (measurable_const_mul _)
  have hgk : ∀ k, Measurable fun u : ℝ => g k u := fun k => (hganti k).measurable
  have hG : Measurable fun u : ℝ => ∑ k ∈ gen d m 1, g k ((1 + η) * u) :=
    Finset.measurable_sum _ fun k _ => hGk k
  have hfin1 : ∀ k ∈ gen d m 1, g k 1 ≠ ⊤ := fun k hk => by
    simp only [hg, one_mul]
    rw [← ofReal_cntR_sub_one (ne_top_childU hD hs hm hk hε)]; exact ENNReal.ofReal_ne_top
  refine setLIntegral_le_of_add_le (G := fun u => ∑ k ∈ gen d m 1, g k ((1 + η) * u))
    (H := fun u => ∑ k ∈ gen d m 1, g k u + (1 + (gen d m 1).card *
      coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4))) hG ?_ ?_ ?_
  · -- pointwise: child nets
    intro u hu
    have hr : 0 < u * ε := by nlinarith [hu.1]
    have hρ : 0 < η * (u * ε) / 4 := by positivity
    have hfinS : internalCoverNum D (tripleCube a s) (η * (u * ε) / 4) (skeleton m a s) ≠ ⊤ :=
      internalCoverNum_ne_top hD (isOpen_tripleCube a s) (isCompact_skeleton m a s)
        (skeleton_subset_tripleCube hs) hρ
    have hS1 : 1 ≤ cntR D (tripleCube a s) (skeleton m a s) (η * (u * ε) / 4) := by
      obtain ⟨k, hk⟩ := gen_one_nonempty d hm
      obtain ⟨x, -, hx⟩ := child_inter_skeleton_nonempty (a := a) hs.le hk
      exact one_le_cntR hfinS ⟨x, hx⟩
    have hnet := neg_phiR_le_net hD hs hm (a := a) hr hη
    have hanti : ∀ k ∈ gen d m 1, cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε)) ≤
        cntR D (tripleCube a s) (child a s m k) (u * ε) :=
      fun k hk => cntR_anti (by nlinarith) (ne_top_childU hD hs hm hk hr)
    have hfin' : ∀ k ∈ gen d m 1, internalCoverNum D (tripleCube a s) ((1 + η) * (u * ε)) (child a s m k) ≠ ⊤ :=
      fun k hk => ne_top_childU hD hs hm hk (by nlinarith)
    have hnn : ∀ k ∈ gen d m 1, 0 ≤ cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε)) - 1 :=
      fun k hk => by linarith [one_le_cntR_childU hD hs hm hk (show 0 < (1 + η) * (u * ε) by nlinarith) (a := a)]
    have hnn' : ∀ k ∈ gen d m 1, 0 ≤ cntR D (tripleCube a s) (child a s m k) (u * ε) - 1 :=
      fun k hk => by linarith [one_le_cntR_childU hD hs hm hk hr (a := a)]
    have hcard : (0 : ℝ) ≤ (gen d m 1).card := Nat.cast_nonneg _
    have key : max (-phiR D m a s (u * ε)) 0 +
        ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε)) - 1) ≤
        ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) (u * ε) - 1) +
          (1 + (gen d m 1).card * (cntR D (tripleCube a s) (skeleton m a s) (η * (u * ε) / 4) - 1)) := by
      have hsplit : ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) (u * ε) -
          cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε))) =
          ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) (u * ε) - 1) -
            ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε)) - 1) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hmono := Finset.sum_le_sum fun k hk => sub_le_sub_right (hanti k hk) 1
      have hM : 0 ≤ (gen d m 1).card * (cntR D (tripleCube a s) (skeleton m a s) (η * (u * ε) / 4) - 1) :=
        mul_nonneg hcard (by linarith)
      rcases le_total 0 (-phiR D m a s (u * ε)) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    -- convert to `[0, ∞]`
    have hL : ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0) + ∑ k ∈ gen d m 1, g k ((1 + η) * u) =
        ENNReal.ofReal (max (-phiR D m a s (u * ε)) 0 +
          ∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) ((1 + η) * (u * ε)) - 1)) := by
      rw [ENNReal.ofReal_add (le_max_right _ _) (Finset.sum_nonneg hnn), ENNReal.ofReal_sum_of_nonneg hnn]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hg]
      rw [mul_assoc, ofReal_cntR_sub_one (hfin' k hk)]
    have hR : ENNReal.ofReal (∑ k ∈ gen d m 1, (cntR D (tripleCube a s) (child a s m k) (u * ε) - 1) +
          (1 + (gen d m 1).card * (cntR D (tripleCube a s) (skeleton m a s) (η * (u * ε) / 4) - 1))) ≤
        ∑ k ∈ gen d m 1, g k u + (1 + (gen d m 1).card *
          coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4)) := by
      rw [ENNReal.ofReal_add (Finset.sum_nonneg hnn') (by positivity), ENNReal.ofReal_sum_of_nonneg hnn',
        ENNReal.ofReal_add zero_le_one (mul_nonneg hcard (by linarith)), ENNReal.ofReal_one,
        ENNReal.ofReal_mul hcard, ENNReal.ofReal_natCast, ofReal_cntR_sub_one hfinS]
      refine add_le_add (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (add_le_add le_rfl
        (mul_le_mul_right (coverExcess_anti D _ _ (by nlinarith [hu.1])) _))
      simp only [hg]; rw [ofReal_cntR_sub_one (ne_top_childU hD hs hm hk hr)]
    rw [hL]
    exact (ENNReal.ofReal_le_ofReal key).trans hR
  · -- (9.4) for each child
    have e1 : ∫⁻ u in Icc (1 : ℝ) 2, (∑ k ∈ gen d m 1, g k u + (1 + (gen d m 1).card *
        coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4))) =
        (∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, g k u) + ∫⁻ _ in Icc (1 : ℝ) 2, (1 + (gen d m 1).card *
          coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4)) :=
      lintegral_add_left (Finset.measurable_sum _ fun k _ => hgk k) _
    have e2 : ∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, g k u = ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, g k u :=
      lintegral_finsetSum _ fun k _ => hgk k
    have e3 : ∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, g k ((1 + η) * u) =
        ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, g k ((1 + η) * u) :=
      lintegral_finsetSum _ fun k _ => hGk k
    rw [e1, e2, e3, setLIntegral_const, volume_Icc_one_two, mul_one]
    have hg1 : ∀ k, g k 1 = coverExcess D (tripleCube a s) (child a s m k) ε := fun k => by simp [hg]
    calc (∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, g k u) +
          (1 + (gen d m 1).card * coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4))
        ≤ (∑ k ∈ gen d m 1, ((∫⁻ u in Icc (1 : ℝ) 2, g k ((1 + η) * u)) + ENNReal.ofReal (2 * η) * g k 1)) +
          (1 + (gen d m 1).card * coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4)) :=
          add_le_add (Finset.sum_le_sum fun k _ => lintegral_Icc_le_comp_mul (hganti k) hη.le) le_rfl
      _ = (∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, g k ((1 + η) * u)) +
          (ENNReal.ofReal (2 * η) * ∑ k ∈ gen d m 1, coverExcess D (tripleCube a s) (child a s m k) ε + 1 +
            (gen d m 1).card * coverExcess D (tripleCube a s) (skeleton m a s) (η * ε / 4)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun k _ => hg1 k]
          ring

  · -- finiteness of the subtracted integral
    have e3 : ∫⁻ u in Icc (1 : ℝ) 2, ∑ k ∈ gen d m 1, g k ((1 + η) * u) =
        ∑ k ∈ gen d m 1, ∫⁻ u in Icc (1 : ℝ) 2, g k ((1 + η) * u) :=
      lintegral_finsetSum _ fun k _ => hGk k
    rw [e3]
    exact ENNReal.sum_ne_top.2 fun k hk => setLIntegral_comp_mul_ne_top (hganti k) hη.le (hfin1 k hk)

/-! ## The localization part -/

theorem lintegral_ell_le_capB [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {k : Fin d → ℕ} (hk : k ∈ gen d m 1) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) ≤ capB D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) :=
  setLIntegral_le_const fun u hu => by
    rw [← ENNReal.ofReal_toReal (capB_ne_top hD (child_side_pos hs hm) (b := subCorner a s m 1 k))]
    exact ENNReal.ofReal_le_ofReal (ellR_le_capB hD hs hm hk (by nlinarith [hu.1]))

/-- **Lemma 9.1 (c) + (9.4)**: `∫ ℓ(A_k) ≤ 2η V_ε(A_k) + 2 K_{ηε/4}(∂(2A_k); D^{3A_k})`. -/
theorem lintegral_ell_le_net [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s) (hm : 0 < m)
    {k : Fin d → ℕ} (hk : k ∈ gen d m 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (ellR D m a s k (u * ε)) ≤
      ENNReal.ofReal (2 * η) * coverExcess D (childTriple a s m k) (child a s m k) ε +
        2 * coverExcess D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
          (η * ε / 4) := by
  set g : ℝ → ℝ≥0∞ := fun v => coverExcess D (childTriple a s m k) (child a s m k) (v * ε) with hg
  set cE : ℝ → ℝ≥0∞ := fun ρ => coverExcess D (childTriple a s m k)
    (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) ρ with hcE
  have hganti : Antitone g := coverExcess_comp_mul_anti D _ _ hε.le
  have ht := child_side_pos hs hm (s := s)
  have hfin1 : g 1 ≠ ⊤ := by
    simp only [hg, one_mul]
    rw [← ofReal_cntR_sub_one (ne_top_childIn hD hs hm k hε)]; exact ENNReal.ofReal_ne_top
  refine setLIntegral_le_of_add_le (G := fun u => g ((1 + η) * u)) (H := fun u => g u + 2 * cE (η * ε / 4))
    (hganti.measurable.comp (measurable_const_mul _)) ?_ ?_ (setLIntegral_comp_mul_ne_top hganti hη.le hfin1)
  · intro u hu
    have hr : 0 < u * ε := by nlinarith [hu.1]
    have hr' : 0 < (1 + η) * (u * ε) := by nlinarith
    have hρ : 0 < η * (u * ε) / 4 := by positivity
    have hfinS : internalCoverNum D (childTriple a s m k) (η * (u * ε) / 4)
        (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) ≠ ⊤ :=
      internalCoverNum_ne_top hD (isOpen_childTriple k) (isCompact_frontier_dblCube _ _)
        (frontier_dblCube_subset ht) hρ
    have hS1 := one_le_cntR hfinS (frontier_dblCube_nonempty (subCorner a s m 1 k) ht.le)
    have hI1 := one_le_cntR (ne_top_childIn hD hs hm k hr') (child_nonempty hs.le k (a := a))
    have hI2 := one_le_cntR (ne_top_childIn hD hs hm k hr) (child_nonempty hs.le k (a := a))
    have hnet := ellR_le_net hD hs hm hk hr hη (a := a)
    have hℓ0 := ellR_nonneg hD hs hm hk hr (a := a)
    have key : ellR D m a s k (u * ε) + (cntR D (childTriple a s m k) (child a s m k) ((1 + η) * (u * ε)) - 1) ≤
        (cntR D (childTriple a s m k) (child a s m k) (u * ε) - 1) +
          2 * (cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
            (η * (u * ε) / 4) - 1) := by linarith
    calc ENNReal.ofReal (ellR D m a s k (u * ε)) + g ((1 + η) * u)
        = ENNReal.ofReal (ellR D m a s k (u * ε) +
            (cntR D (childTriple a s m k) (child a s m k) ((1 + η) * (u * ε)) - 1)) := by
          rw [ENNReal.ofReal_add hℓ0 (by linarith)]
          simp only [hg]
          rw [mul_assoc, ofReal_cntR_sub_one (ne_top_childIn hD hs hm k hr')]
      _ ≤ ENNReal.ofReal ((cntR D (childTriple a s m k) (child a s m k) (u * ε) - 1) +
            2 * (cntR D (childTriple a s m k) (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1)))
              (η * (u * ε) / 4) - 1)) := ENNReal.ofReal_le_ofReal key
      _ = g u + 2 * cE (η * (u * ε) / 4) := by
          rw [ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          simp only [hg, hcE]
          rw [ofReal_cntR_sub_one (ne_top_childIn hD hs hm k hr), ofReal_cntR_sub_one hfinS]
      _ ≤ g u + 2 * cE (η * ε / 4) :=
          add_le_add le_rfl (mul_le_mul_right (coverExcess_anti D _ _ (by nlinarith [hu.1])) _)
  · rw [lintegral_add_left hganti.measurable, setLIntegral_const, volume_Icc_one_two, mul_one]
    calc (∫⁻ u in Icc (1 : ℝ) 2, g u) + 2 * cE (η * ε / 4)
        ≤ ((∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u)) + ENNReal.ofReal (2 * η) * g 1) + 2 * cE (η * ε / 4) :=
          add_le_add (lintegral_Icc_le_comp_mul hganti hη.le) le_rfl
      _ = (∫⁻ u in Icc (1 : ℝ) 2, g ((1 + η) * u)) + (ENNReal.ofReal (2 * η) *
            coverExcess D (childTriple a s m k) (child a s m k) ε + 2 * coverExcess D (childTriple a s m k)
              (frontier (dblCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1))) (η * ε / 4)) := by
          simp only [hg, hcE, one_mul]; ring

/-! ## The positive part off the bad event -/

/-- **One large child + (9.4)**: off `𝔅_{ε,η}` (`0 < η ≤ 1/4`), `∫ (φ)_+ ≤ 8η V_{ε/4}(A_{k₀})` for the possibly large
child `k₀`. -/
theorem lintegral_posPart_le_of_one_large [NeZero d] {D : ContMetric d} (hD : D.IsLength) (hs : 0 < s)
    (hm : 0 < m) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hS : diamIn D (tripleCube a s) (skeleton m a s) ≤ ENNReal.ofReal (η * ε)) {k₀ : Fin d → ℕ}
    (hk₀ : k₀ ∈ gen d m 1)
    (hsmall : ∀ k ∈ gen d m 1, k ≠ k₀ → cubeDiam D (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ≤ ENNReal.ofReal (η * ε)) :
    ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) ≤
      ENNReal.ofReal (8 * η) * cubeExcess D (ε / 4) (subCorner a s m 1 k₀) (s / (m : ℝ) ^ 1) := by
  have hc : 0 < 1 - 2 * η := by linarith
  set ε' : ℝ := (1 - 2 * η) * ε with hε'
  have hε'0 : 0 < ε' := by positivity
  set η' : ℝ := 2 * η / (1 - 2 * η) with hη'
  have hη'0 : 0 < η' := by positivity
  have hlam : (1 + η') * ε' = ε := by
    rw [hη', hε']; field_simp; ring
  set g : ℝ → ℝ≥0∞ := fun v => coverExcess D (tripleCube a s) (child a s m k₀) (v * ε') with hg
  have hganti : Antitone g := coverExcess_comp_mul_anti D _ _ hε'0.le
  have hfin1 : g 1 ≠ ⊤ := by
    simp only [hg, one_mul]
    rw [← ofReal_cntR_sub_one (ne_top_childU hD hs hm hk₀ hε'0)]; exact ENNReal.ofReal_ne_top
  have hmain : ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) ≤
      ENNReal.ofReal (2 * η') * g 1 := by
    refine setLIntegral_le_of_add_le (G := fun u => g ((1 + η') * u)) (H := g)
      (hganti.measurable.comp (measurable_const_mul _)) ?_ ?_ (setLIntegral_comp_mul_ne_top hganti hη'0.le hfin1)
    · intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hr : 0 < u * ε := by positivity
      have hφ := phiR_le_of_one_large hD hs hm hε hη (by linarith) hu.1 hS hk₀ hsmall (a := a)
      have hrad : (1 - 2 * η) * u * ε = u * ε' := by rw [hε']; ring
      have hrad' : (1 + η') * u * ε' = u * ε := by rw [mul_comm (1 + η') u, mul_assoc, hlam]
      have hρ : 0 < u * ε' := by positivity
      have hanti := cntR_anti (show u * ε' ≤ u * ε by nlinarith) (ne_top_childU hD hs hm hk₀ hρ (a := a))
      have h1 := one_le_cntR_childU hD hs hm hk₀ hr (a := a)
      rw [hrad] at hφ
      have key : max (phiR D m a s (u * ε)) 0 + (cntR D (tripleCube a s) (child a s m k₀) (u * ε) - 1) ≤
          cntR D (tripleCube a s) (child a s m k₀) (u * ε') - 1 := by
        rcases le_total 0 (phiR D m a s (u * ε)) with h | h
        · rw [max_eq_left h]; linarith
        · rw [max_eq_right h]; linarith
      calc ENNReal.ofReal (max (phiR D m a s (u * ε)) 0) + g ((1 + η') * u)
          = ENNReal.ofReal (max (phiR D m a s (u * ε)) 0 +
              (cntR D (tripleCube a s) (child a s m k₀) (u * ε) - 1)) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (by linarith)]
            simp only [hg]
            rw [hrad', ofReal_cntR_sub_one (ne_top_childU hD hs hm hk₀ hr)]
        _ ≤ ENNReal.ofReal (cntR D (tripleCube a s) (child a s m k₀) (u * ε') - 1) := ENNReal.ofReal_le_ofReal key
        _ = g u := by simp only [hg]; rw [ofReal_cntR_sub_one (ne_top_childU hD hs hm hk₀ hρ)]
    · exact lintegral_Icc_le_comp_mul hganti hη'0.le
  refine hmain.trans ?_
  have h2η' : 2 * η' ≤ 8 * η := by
    rw [hη', mul_div_assoc', div_le_iff₀ hc]; nlinarith
  have hgV : g 1 ≤ cubeExcess D (ε / 4) (subCorner a s m 1 k₀) (s / (m : ℝ) ^ 1) := by
    simp only [hg, one_mul]
    exact tsub_le_tsub_right (ENat.toENNReal_le.2 ((internalCoverNum_childU_le D hs hm hk₀ ε').trans
      (MinkowskiContent.Coarse.internalCoverNum_anti_radius D _ _ (by rw [hε']; nlinarith)))) 1
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2η') hgV

end Pieces

end MinkowskiContent.Toll
