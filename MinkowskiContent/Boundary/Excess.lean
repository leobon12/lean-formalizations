import MinkowskiContent.Boundary.Cover

/-!
# (5.3): moments of the covering excess of boundary complexes (blueprint A §A5.3; packet MA-4)

Source: [MC] §5, Lemma 5.1, (5.3): `E[K_ε(S; D_X^U)^P] ≤ C min{ε^{−Pα}, ε^{−q}}`, `K_ε = N_ε − 1`; blueprint A §A5.3.

`exists_lintegral_coverExcess_le`: for finitely many template boxes `box (b j) (ℓ j)` (`j ∈ J`, nonempty) with a
preconnected union and at most `k` non-flat directions each, a margin `R > 0`, exponents `0 < q < 2Q/ξ`, `p ≥ 1` and a
target exponent `β ∈ (0, q]` with `k p q < χ(q) β`, there is `C` such that for every translation `z`, every scale
`r ∈ (0, 1]`, every domain `U` containing the margin neighbourhoods `nbhd (z + r b_j) (r ℓ_j) (r R)` and every `ε > 0`,

  `E[(N_ε(S_{z,r}; D_X^U) − 1)^p] ≤ C ε^{−β} r^{χ(q) β / q}`,  `S_{z,r} = ⋃_j box (z + r b_j) (r ℓ_j)`.

Proof (the paper's): a sub-box is *bad* when its diameter in its own margin neighbourhood exceeds `ε/#J`; the pruned
trees give `K_ε ≤ (#J + 2^d) Σ_n B_n` for every `ω` (`coverExcess_le_tree`; the root case uses the face-chain bound
`diam(S; D^U) ≤ Σ_j diam(F_j)`); `P(bad) ≤ min(1, (#J/ε)^q C (r 2^{-n})^{χ(q)}) ≤ (…)^{β/q}` (Markov and (5.2) at scale
`r 2^{-n}`); `E B_n^p ≤ #Λ_n^p max P(bad)` with `#Λ_n ≤ #J 2^{kn}`; the generations are summed with geometric weights.
The paper's two regimes are the two choices `β = pα` and `β = q` (see `Boundary/Geometry.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn)
open MinkowskiContent.Endgame (internalCoverNum)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Field (fieldX)

namespace MinkowskiContent.Boundary

variable {d : ℕ}

/-- The algebra of the Markov bound at generation `n`. -/
theorem markov_rpow_eq {Jc C₁ r ε q χ β : ℝ} (hJc : 0 < Jc) (hC₁ : 0 ≤ C₁) (hr : 0 < r) (hε : 0 < ε)
    (hq : 0 < q) (n : ℕ) :
    (C₁ * (r / 2 ^ n) ^ χ / (ε / Jc) ^ q) ^ (β / q) =
      (Jc ^ q * C₁) ^ (β / q) * ε ^ (-β) * r ^ (χ * β / q) * ((((2 : ℝ) ^ χ)⁻¹) ^ (β / q)) ^ n := by
  have hw : 0 ≤ ((2 : ℝ) ^ χ)⁻¹ := by positivity
  rw [div_two_pow_rpow hr.le, Real.div_rpow hε.le hJc.le]
  have e1 : C₁ * (r ^ χ * (((2 : ℝ) ^ χ)⁻¹) ^ n) / (ε ^ q / Jc ^ q) =
      (Jc ^ q * C₁) * r ^ χ * (ε ^ q)⁻¹ * (((2 : ℝ) ^ χ)⁻¹) ^ n := by
    have : ε ^ q ≠ 0 := (Real.rpow_pos_of_pos hε q).ne'
    have : Jc ^ q ≠ 0 := (Real.rpow_pos_of_pos hJc q).ne'
    field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le, Real.inv_rpow (by positivity),
    ← Real.rpow_mul hε.le, ← Real.rpow_pow_comm hw, show q * (β / q) = β by field_simp,
    show χ * (β / q) = χ * β / q by ring, ← Real.rpow_neg hε.le]
  ring

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(5.3), general form**: moments of the covering excess of a connected union of boxes. -/
theorem exists_lintegral_coverExcess_le (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {ι : Type*} [DecidableEq ι] (J : Finset ι) (hJ : J.Nonempty) (b ℓ : ι → Fin d → ℝ)
    (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) {R : ℝ} (hR : 0 < R) (hconn : IsPreconnected (⋃ j ∈ J, box (b j) (ℓ j)))
    {k : ℕ} (hk : ∀ j ∈ J, boxDim (ℓ j) ≤ k) {q p β : ℝ} (hq : 0 < q) (hq' : q < 2 * Q / ξ) (hp : 1 ≤ p)
    (hβ0 : 0 < β) (hβq : β ≤ q) (hkχ : (k : ℝ) * p * q < chi ξ Q q * β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ U : Set (Rd d),
      (∀ j ∈ J, nbhd (z + r • b j) (r • ℓ j) (r * R) ⊆ U) → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) U ε (⋃ j ∈ J, box (z + r • b j) (r • ℓ j)) : ℝ≥0∞) - 1) ^ p
          ∂P ≤ ENNReal.ofReal (C * ε ^ (-β) * r ^ (chi ξ Q q * β / q)) := by
  classical
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set χ := chi ξ Q q with hχdef
  set c' : ℝ := β / q with hc'def
  have hc'0 : 0 < c' := div_pos hβ0 hq
  have hc'1 : c' ≤ 1 := (div_le_one hq).2 hβq
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hχk : (k : ℝ) < χ := by
    have h1 : (k : ℝ) * β ≤ (k : ℝ) * p * q := by
      have : β ≤ p * q := hβq.trans (le_mul_of_one_le_left hq.le hp)
      calc (k : ℝ) * β ≤ k * (p * q) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = k * p * q := by ring
    exact lt_of_mul_lt_mul_right (h1.trans_lt hkχ) hβ0.le
  -- single-box constants ((5.2) for each template)
  have hex : ∀ j ∈ J, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ ω, diamIn (D (fieldX P W ω)) (nbhd a (r • ℓ j) (r * R)) (box a (r • ℓ j)) ^ q ∂P ≤
        ENNReal.ofReal (C * r ^ χ) := fun j hj =>
    exists_lintegral_diamIn_box_le hd hξ hD hW (hℓ j hj) hR hq hq' ((Nat.cast_le.2 (hk j hj)).trans_lt hχk)
  choose! Cb hCb0 hCb using hex
  set C₁ : ℝ := ∑ j ∈ J, Cb j with hC₁def
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg hCb0
  have hCbC₁ : ∀ j ∈ J, Cb j ≤ C₁ := fun j hj => Finset.single_le_sum hCb0 hj
  set Jc : ℝ := (J.card : ℝ) with hJcdef
  have hJc : 1 ≤ Jc := by rw [hJcdef]; exact_mod_cast Finset.card_pos.2 hJ
  have hJc0 : 0 < Jc := lt_of_lt_of_le one_pos hJc
  set w : ℝ := ((2 : ℝ) ^ χ)⁻¹ with hwdef
  have hw0 : 0 ≤ w := by positivity
  set κ : ℝ := ((2 : ℝ) ^ k) ^ p * w ^ c' with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ < 1 := by
    have e1 : ((2 : ℝ) ^ k) ^ p = (2 : ℝ) ^ ((k : ℝ) * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e2 : w ^ c' = ((2 : ℝ) ^ (χ * c'))⁻¹ := by
      rw [hwdef, Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num)]
    rw [hκdef, e1, e2, ← div_eq_mul_inv, div_lt_one (by positivity)]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [hc'def, mul_div_assoc', lt_div_iff₀ hq]
    linarith
  set C : ℝ := (Jc + 2 ^ d) ^ p * (Jc ^ p * (Jc ^ q * C₁) ^ c' * seriesConst p κ) with hCdef
  have hS0 := seriesConst_nonneg (s := p) hp0 hκ1
  refine ⟨C, by positivity, fun z r hr hr1 U hU ε hε => ?_⟩
  -- the scaled family
  set c : ι → Fin d → ℝ := fun j => z + r • b j with hcdef
  set L : ι → Fin d → ℝ := fun j => r • ℓ j with hLdef
  have hL : ∀ j ∈ J, 0 ≤ L j := fun j hj => smul_nonneg hr.le (hℓ j hj)
  have hLdim : ∀ j ∈ J, boxDim (L j) ≤ k := fun j hj => by rw [hLdef, boxDim_smul hr.ne']; exact hk j hj
  have hSconn : IsPreconnected (⋃ j ∈ J, box (c j) (L j)) := by
    have h := hconn.image (fun x => r • x + rpt z)
      (by fun_prop : Continuous fun x : Rd d => r • x + rpt z).continuousOn
    rw [image_iUnion₂] at h
    simp only [image_box_affine hr] at h
    exact h
  -- sub-boxes, their margin neighbourhoods, and badness
  set Nb : ι → ℕ → (Fin d → ℕ) → Set (Rd d) := fun j n m =>
    nbhd (subCorner (c j) (L j) n m) ((r / 2 ^ n) • ℓ j) ((r / 2 ^ n) * R) with hNbdef
  set Bx : ι → ℕ → (Fin d → ℕ) → Set (Rd d) := fun j n m =>
    box (subCorner (c j) (L j) n m) ((r / 2 ^ n) • ℓ j) with hBxdef
  have hside : ∀ j n, subSide (L j) n = (r / 2 ^ n) • ℓ j := fun j n => subSide_smul r (ℓ j) n
  have hNbU : ∀ j ∈ J, ∀ n, ∀ m ∈ subIdx (L j) n, Nb j n m ⊆ U := by
    intro j hj n m hm
    have h := subNbhd_subset (a := c j) (hL j hj) hm (R := r * R) (by positivity)
    rw [hside, show r * R / 2 ^ n = r / 2 ^ n * R by ring] at h
    exact h.trans (hU j hj)
  have hBxNb : ∀ j n m, Bx j n m ⊆ Nb j n m := fun j n m =>
    box_subset_nbhd _ _ (mul_pos (div_pos hr (by positivity)) hR)
  set good : Ω → ι → ℕ → (Fin d → ℕ) → Prop := fun ω j n m =>
    diamIn (D (fieldX P W ω)) (Nb j n m) (Bx j n m) ≤ ENNReal.ofReal (ε / Jc) with hgooddef
  -- the deterministic bound, for every `ω`
  have hdet : ∀ ω, (internalCoverNum (D (fieldX P W ω)) U ε (⋃ j ∈ J, box (c j) (L j)) : ℝ≥0∞) - 1 ≤
      (J.card + 2 ^ d) * ∑' n, ((badSet J L (good ω) n).card : ℝ≥0∞) := by
    intro ω
    set D₀ := D (fieldX P W ω)
    refine coverExcess_le_tree J c L hL (fun j hj => (box_subset_nbhd _ _ (mul_pos hr hR)).trans (hU j hj))
      (good ω) ?_ ?_
    · intro j hj n m hm hg x hx
      rw [hside] at hx
      have hcorner : rpt (subCorner (c j) (L j) n m) ∈ Bx j n m :=
        rpt_mem_box _ (smul_nonneg (div_pos hr (by positivity)).le (hℓ j hj))
      calc D₀.internal U x (rpt (subCorner (c j) (L j) n m))
          ≤ D₀.internal (Nb j n m) x (rpt (subCorner (c j) (L j) n m)) :=
            D₀.internal_anti (hNbU j hj n m hm) _ _
        _ ≤ diamIn D₀ (Nb j n m) (Bx j n m) := internal_le_diamIn _ _ hx hcorner
        _ ≤ ENNReal.ofReal (ε / Jc) := hg
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (div_le_self hε.le hJc)
    · intro hall
      have hroot : ∀ j ∈ J, diamIn D₀ (nbhd (c j) (L j) (r * R)) (box (c j) (L j)) ≤ ENNReal.ofReal (ε / Jc) := by
        intro j hj
        have h := hall j hj
        simp only [hgooddef, hNbdef, hBxdef, pow_zero, div_one, subCorner_zero _ _ _ (zero_mem_subIdx _)] at h
        exact h
      refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
      refine (le_sum_diam_of_isPreconnected J (fun j => box (c j) (L j)) (fun j _ => isClosed_box _ _) hSconn
        (D₀.internal U) (D₀.internal_triangle U) hx hy).trans ?_
      calc ∑ j ∈ J, diamIn D₀ U (box (c j) (L j))
          ≤ ∑ j ∈ J, diamIn D₀ (nbhd (c j) (L j) (r * R)) (box (c j) (L j)) :=
            Finset.sum_le_sum fun j hj => diamIn_anti D₀ (hU j hj) _
        _ ≤ ∑ _j ∈ J, ENNReal.ofReal (ε / Jc) := Finset.sum_le_sum fun j hj => hroot j hj
        _ = ENNReal.ofReal ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              ← hJcdef]
            congr 1
            field_simp
  -- bad events
  set Λ : ℕ → Finset (Σ _ : ι, Fin d → ℕ) := fun n => J.sigma fun j => subIdx (L j) n with hΛdef
  set E : ℕ → (Σ _ : ι, Fin d → ℕ) → Set Ω := fun n a =>
    {ω | ENNReal.ofReal (ε / Jc) < diamIn (D (fieldX P W ω)) (Nb a.1 n a.2) (Bx a.1 n a.2)} with hEdef
  have hcount : ∀ n ω, ((badSet J L (good ω) n).card : ℝ≥0∞) = ∑ a ∈ Λ n, (E n a).indicator 1 ω := by
    intro n ω
    rw [badSet, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hEdef, hgooddef, Set.indicator_apply, mem_ofPred_eq, Pi.one_apply, not_le]
  have hdiamm : ∀ j n m, AEMeasurable (fun ω => diamIn (D (fieldX P W ω)) (Nb j n m) (Bx j n m)) P :=
    fun j n m => aemeasurable_diamIn_fieldX hD hW (isOpen_nbhd _ _ _) (hBxNb j n m)
  have hEnull : ∀ n a, NullMeasurableSet (E n a) P := fun n a =>
    (hdiamm a.1 n a.2).nullMeasurable measurableSet_Ioi
  have hBm : ∀ n, AEMeasurable (fun ω => ((badSet J L (good ω) n).card : ℝ≥0∞)) P := by
    intro n
    simp_rw [hcount n]
    exact Finset.aemeasurable_fun_sum _ fun a _ =>
      (measurable_one : Measurable (1 : Ω → ℝ≥0∞)).aemeasurable.indicator₀ (hEnull n a)
  -- probability of a bad sub-box
  have hPE : ∀ n, ∀ a ∈ Λ n, P (E n a) ≤
      ENNReal.ofReal ((C₁ * (r / 2 ^ n) ^ χ / (ε / Jc) ^ q) ^ c') := by
    intro n a ha
    obtain ⟨hj, hm⟩ := Finset.mem_sigma.1 ha
    have hr' : 0 < r / 2 ^ n := div_pos hr (by positivity)
    have hr1' : r / 2 ^ n ≤ 1 := (div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr1
    have hE := hCb a.1 hj (subCorner (c a.1) (L a.1) n a.2) (r / 2 ^ n) hr' hr1'
    refine measure_lt_le_rpow (hdiamm a.1 n a.2) (div_pos hε hJc0) hq (by positivity) (hE.trans ?_)
      hc'0.le hc'1
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCbC₁ a.1 hj) (by positivity))
  -- moments of the bad counts
  set A : ℝ := Jc ^ p * ((Jc ^ q * C₁) ^ c' * ε ^ (-β) * r ^ (χ * β / q)) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hBb : ∀ n, ∫⁻ ω, ((badSet J L (good ω) n).card : ℝ≥0∞) ^ p ∂P ≤ ENNReal.ofReal (A * κ ^ n) := by
    intro n
    simp_rw [hcount n]
    refine (lintegral_sum_indicator_rpow_le (Λ n) (fun a _ => hEnull n a) hp (hPE n)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Λ n).card : ℝ) ≤ Jc * ((2 : ℝ) ^ k) ^ n := card_sigma_subIdx_le J L hLdim n
    rw [markov_rpow_eq hJc0 hC₁0 hr hε hq n]
    calc ((Λ n).card : ℝ) ^ p * ((Jc ^ q * C₁) ^ c' * ε ^ (-β) * r ^ (χ * β / q) * (w ^ c') ^ n)
        ≤ (Jc * ((2 : ℝ) ^ k) ^ n) ^ p * ((Jc ^ q * C₁) ^ c' * ε ^ (-β) * r ^ (χ * β / q) * (w ^ c') ^ n) := by
          gcongr
      _ = A * κ ^ n := by
          rw [Real.mul_rpow hJc0.le (by positivity), ← Real.rpow_pow_comm (by positivity), hAdef, hκdef,
            mul_pow]
          ring
  have hsum := lintegral_tsum_rpow_le P hBm hp0 hκ0 hκ1 hA0 hBb
  -- conclusion
  have hfac : ((J.card : ℝ≥0∞) + 2 ^ d) = ENNReal.ofReal (Jc + 2 ^ d) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), hJcdef, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc ∫⁻ ω, ((internalCoverNum (D (fieldX P W ω)) U ε (⋃ j ∈ J, box (z + r • b j) (r • ℓ j)) : ℝ≥0∞) - 1) ^ p
        ∂P ≤ ∫⁻ ω, ((J.card + 2 ^ d) * ∑' n, ((badSet J L (good ω) n).card : ℝ≥0∞)) ^ p ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_le_rpow (hdet ω) hp0.le
    _ = ENNReal.ofReal ((Jc + 2 ^ d) ^ p) * ∫⁻ ω, (∑' n, ((badSet J L (good ω) n).card : ℝ≥0∞)) ^ p ∂P := by
        rw [hfac, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← lintegral_const_mul'
          _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        exact lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ ≤ ENNReal.ofReal ((Jc + 2 ^ d) ^ p) * ENNReal.ofReal (A * seriesConst p κ) := by gcongr
    _ = ENNReal.ofReal (C * ε ^ (-β) * r ^ (χ * β / q)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hCdef, hAdef]
        congr 1
        ring

end Field

end MinkowskiContent.Boundary
