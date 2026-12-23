import NonposCharge.Proofs.S11CntV
import NonposCharge.Proofs.S11CntU
import NonposCharge.Proofs.S11CntJ

/-!
# Proposition 11.17 (`prop:count`), Step 3: the types
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ}

/-- The color classes. -/
abbrev Color (d : ℕ) := Fin d → ZMod 32768

/-- The centers of one color. -/
theorem exists_colors (d : ℕ) (j : ℕ) : ∃ 𝒵 : Color d → Finset (Space d), (∀ c, ∀ z ∈ 𝒵 c, z ∉ obox 0 5.4 ∧ z ∈ cbox 0 6.6) ∧ (∀ c, Sep (twoPow (-(j : ℝ))) (𝒵 c)) ∧
    ∀ x : Space d, centerAt j x ∉ obox 0 5.4 → centerAt j x ∈ cbox 0 6.6 → ∃ c, centerAt j x ∈ 𝒵 c := by
  classical
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have e9 : (2 : ℝ) ^ (-(j : ℝ) - 9) = 1 / 512 * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, mul_comm]; congr 1
    rw [Real.rpow_neg two_pos.le]; norm_num
  obtain ⟨g, hg⟩ : ∃ g : Zd d → Space d, g = fun n => latPt ((2 : ℝ) ^ (-(j : ℝ) - 9)) n := ⟨_, rfl⟩
  have hgi : ∀ n i, g n i = 1 / 512 * (2 : ℝ) ^ (-(j : ℝ)) * n i := fun n i => by rw [hg, ← e9]; rfl
  have hfin : ({n : Zd d | g n ∈ cbox 0 6.6}).Finite := by
    refine (Set.Finite.pi' (t := fun _ : Fin d => {k : ℤ | |k| ≤ ⌈6.6 * 512 / (2 : ℝ) ^ (-(j : ℝ))⌉}) fun _ => ?_).subset fun n hn i => ?_
    · exact (Set.finite_Icc (-⌈6.6 * 512 / (2 : ℝ) ^ (-(j : ℝ))⌉) ⌈6.6 * 512 / (2 : ℝ) ^ (-(j : ℝ))⌉).subset fun k hk => abs_le.1 hk
    · have h3 := hn i
      rw [hgi, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (by positivity)] at h3
      have h4 : |(n i : ℝ)| ≤ 6.6 * 512 / (2 : ℝ) ^ (-(j : ℝ)) := by rw [le_div_iff₀ h2]; linarith
      have h5 := h4.trans (Int.le_ceil _)
      change |n i| ≤ _
      exact_mod_cast h5
  refine ⟨fun c => (hfin.toFinset.filter fun n => (∀ i, ((n i : ℤ) : ZMod 32768) = c i) ∧ g n ∉ obox 0 5.4).image g, fun c z hz => ?_, fun c z hz z' hz' hne => ?_, fun x h3 h4 => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hn
    exact ⟨h4.2, hfin.mem_toFinset.1 h3⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hz'
    have h3 := (Finset.mem_filter.1 hn).2.1
    have h4 := (Finset.mem_filter.1 hn').2.1
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ n' i := by
      by_contra h
      push Not at h
      exact hne (congrArg g (funext h))
    have h5 : (32768 : ℤ) ∣ n i - n' i := by
      have : ((n i - n' i : ℤ) : ZMod 32768) = 0 := by rw [Int.cast_sub, h3, h4, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have h6 : (32768 : ℤ) ≤ |n i - n' i| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 h5)
    have h7 : (32768 : ℝ) ≤ |(n i : ℝ) - n' i| := by exact_mod_cast h6
    refine disjoint_left.2 fun x hx hx' => ?_
    have h8 := hx i
    have h9 := hx' i
    rw [hgi] at h8 h9
    change _ ≤ 16 * (2 : ℝ) ^ (-(j : ℝ)) at h8 h9
    generalize (2 : ℝ) ^ (-(j : ℝ)) = r at *
    have h10 : r * 64 ≤ |1 / 512 * r * n i - 1 / 512 * r * n' i| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have h11 : |1 / 512 * r * n i - 1 / 512 * r * n' i| ≤ |x i - 1 / 512 * r * n i| + |x i - 1 / 512 * r * n' i| := by
      rw [abs_sub_comm (x i) (1 / 512 * r * n i)]
      exact abs_sub_le _ _ _
    linarith
  · obtain ⟨n, hn⟩ : ∃ n : Zd d, centerAt j x = g n := ⟨_, by rw [hg]; rfl⟩
    rw [hn] at h3 h4
    refine ⟨fun i => ((n i : ℤ) : ZMod 32768), hn ▸ Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 h4, fun i => rfl, h3⟩)⟩

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- What is known at one center. -/
def CenterOK (V : A.Field K ω) (ξ : ℝ) (v : ℕ → TestNoise d) (P : ℝ → Space d) (l As b₁ ε₀ ℓ₀ K₁ Ac : ℝ) (M : ℕ) (p : C(Space d, ℝ) × Triple d) (j q i : ℕ) (z : Space d) : Prop :=
  ∃ s : PosReal, Cell ξ ((v i).T K) (V.winD ξ p) (V.winE ξ p) ringU (twoPow (-(j : ℝ))) s ((2 : ℝ) ^ (-(q : ℝ))) As b₁ M ε₀ z ∧
    1 / 2 * ℓ₀ * s ≤ ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * (v i).T K ((affE (twoPow (-(j : ℝ))) z).symm (P t)))) ∧ |p.2.1 (vz (v i) z j)| ≤ K₁ ∧
    visitSpan P l z (8 * twoPow (-(j : ℝ))) ≤ Ac * s

omit [NeZero d] in
theorem vol_visit {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {P : ℝ → Space d} {l : ℝ} (hP : D.IsCurve P 0 l) (z : Space d) (r : ℝ) :
    volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z r} ≤ ENNReal.ofReal (visitSpan P l z r) := by
  by_cases h : ∃ t ∈ Icc 0 l, P t ∈ cbox z r
  · obtain ⟨t, ht, htz⟩ := h
    obtain ⟨α, β, h⟩ := exists_span (isCurve_continuousOn hD hP) ht htz
    rw [h.span, ← Real.volume_Icc]
    exact measure_mono fun t ht => ⟨h.first.2 ht, h.last.2 ht⟩
  · have : {t | t ∈ Icc 0 l ∧ P t ∈ cbox z r} = ∅ := eq_empty_iff_forall_notMem.2 fun t ht => h ⟨t, ht.1, ht.2⟩
    rw [this, measure_empty]; exact zero_le

theorem exists_type {V : A.Field K ω} {p : C(Space d, ℝ) × Triple d} (hreg : RegW V ξ p) {v : ℕ → TestNoise d} {B₁ B₂ : Set (Space d)} {P : ℝ → Space d} {l As b₁ ε₀ ℓ₀ δ AQ K₁ Ac τ₀ : ℝ} {M m : ℕ}
    (hP : IsGeo (V.winD ξ p) ringU B₁ B₂ P l) (hl : l ≤ AQ) (hext : ENNReal.ofReal (l - δ) ≤ intSetDist (V.winE ξ p) ringU B₁ B₂) (hm : 4 ≤ m) (hAc : 0 < Ac) (hτ : 0 < τ₀)
    {𝒵 : ℕ → Color d → Finset (Space d)} (h𝒵 : ∀ (j : ℕ) (x : Space d), centerAt j x ∉ obox 0 5.4 → centerAt j x ∈ cbox 0 6.6 → ∃ c, centerAt j x ∈ 𝒵 j c) {𝒬 : Finset ℕ}
    (hvol : ENNReal.ofReal τ₀ ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox 0 6.5 ∧ P t ∉ obox 0 5.5})
    (H : ∀ t ∈ Icc 0 l, P t ∈ cbox 0 6.5 → P t ∉ obox 0 5.5 → ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬, ∃ i ∈ Finset.range (M + 1), CenterOK V ξ v P l As b₁ ε₀ ℓ₀ K₁ Ac M p j q i (centerAt j (P t))) :
    ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬, ∃ i ∈ Finset.range (M + 1), ∃ c, ∀ n : ℕ, (n : ℝ) < τ₀ / (2 * Ac * (2 : ℝ) ^ (-(q : ℝ)) * ((m + 1) * (𝒬.card * ((M + 1) * Fintype.card (Color d))))) + 1 →
      p ∈ FT V ξ B₁ B₂ (v i) j (𝒵 j c) ((2 : ℝ) ^ (-(q : ℝ))) As b₁ ε₀ ℓ₀ δ AQ K₁ M n := by
  classical
  let 𝒯 : Finset (ℕ × ℕ × ℕ × Color d) := Finset.Icc m (2 * m) ×ˢ 𝒬 ×ˢ Finset.range (M + 1) ×ˢ Finset.univ
  let G : ℕ × ℕ × ℕ × Color d → Finset (Space d) := fun τ => (𝒵 τ.1 τ.2.2.2).filter fun z => CenterOK V ξ v P l As b₁ ε₀ ℓ₀ K₁ Ac M p τ.1 τ.2.1 τ.2.2.1 z
  let w : ℕ × ℕ × ℕ × Color d → ℝ := fun τ => 2 * Ac * (2 : ℝ) ^ (-(τ.2.1 : ℝ))
  have hw : ∀ τ, 0 < w τ := fun τ => mul_pos (by positivity) (Real.rpow_pos_of_pos two_pos _)
  have hcov : {t | t ∈ Icc 0 l ∧ P t ∈ cbox 0 6.5 ∧ P t ∉ obox 0 5.5} ⊆ ⋃ τ ∈ 𝒯, ⋃ z ∈ G τ, {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * twoPow (-(τ.1 : ℝ)))} := by
    rintro t ⟨ht, h1, h2⟩
    obtain ⟨j, hj, q, hq, i, hi, hok⟩ := H t ht h1 h2
    have hj4 : 4 ≤ j := hm.trans (Finset.mem_Icc.1 hj).1
    have e0 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 16 := (Ext.scale_le (m := 4) hj4).trans_eq (show (2 : ℝ) ^ (-((4 : ℕ) : ℝ)) = 1 / 16 by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
    have h3 : ∀ i, |P t i - centerAt j (P t) i| ≤ 0.1 := fun i => (centerAt_near' j (P t) i).trans (by linarith)
    obtain ⟨c, hc⟩ := h𝒵 j (P t) (fun h => h2 fun i => by
        have h4 := h i
        have h5 := h3 i
        rw [PiLp.zero_apply, sub_zero] at h4 ⊢
        have := abs_sub_abs_le_abs_sub (P t i) (centerAt j (P t) i)
        linarith) fun i => by
        have h4 := h1 i
        have h5 := h3 i
        rw [PiLp.zero_apply, sub_zero] at h4 ⊢
        have := abs_sub_abs_le_abs_sub (centerAt j (P t) i) (P t i)
        rw [abs_sub_comm] at this
        linarith
    refine mem_iUnion₂.2 ⟨(j, q, i, c), Finset.mem_product.2 ⟨hj, Finset.mem_product.2 ⟨hq, Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩⟩⟩, mem_iUnion₂.2 ⟨centerAt j (P t), Finset.mem_filter.2 ⟨hc, hok⟩, ht, ?_⟩⟩
    exact cube_mono (by norm_num) (mem_center j (P t))
  have hsum : τ₀ ≤ ∑ τ ∈ 𝒯, (G τ).card * w τ := by
    have h0 : 0 ≤ ∑ τ ∈ 𝒯, (G τ).card * w τ := Finset.sum_nonneg fun τ _ => mul_nonneg (Nat.cast_nonneg _) (hw τ).le
    refine (ENNReal.ofReal_le_ofReal_iff h0).1 (hvol.trans ((measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)))
    rw [ENNReal.ofReal_sum_of_nonneg fun τ _ => mul_nonneg (Nat.cast_nonneg _) (hw τ).le]
    refine Finset.sum_le_sum fun τ _ => (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => (vol_visit hreg.regD hP.curve z _).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨s, h1, -, -, h4⟩ := (Finset.mem_filter.1 hz).2
    exact h4.trans (by have := mul_le_mul_of_nonneg_left h1.hi hAc.le; simp only [w]; linarith)
  have hne : 𝒯.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    linarith
  have hcard : (𝒯.card : ℝ) = (m + 1) * (𝒬.card * ((M + 1) * Fintype.card (Color d))) := by
    have : 𝒯.card = (m + 1) * (𝒬.card * ((M + 1) * Fintype.card (Color d))) := by
      simp only [𝒯, Finset.card_product, Nat.card_Icc, Finset.card_range, Finset.card_univ]
      congr 1; omega
    rw [this]; push_cast; ring
  have hc0 : (0 : ℝ) < 𝒯.card := by exact_mod_cast hne.card_pos
  obtain ⟨⟨j, q, i, c⟩, hτ', hge⟩ := Finset.exists_le_of_sum_le hne (f := fun _ => τ₀ / 𝒯.card) (g := fun τ => (G τ).card * w τ) (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0.ne']; exact hsum)
  obtain ⟨hj, h1⟩ := Finset.mem_product.1 hτ'
  obtain ⟨hq, h1⟩ := Finset.mem_product.1 h1
  obtain ⟨hi, -⟩ := Finset.mem_product.1 h1
  refine ⟨j, hj, q, hq, i, hi, c, fun n hn => ⟨hreg, P, l, hP, hl, hext, G (j, q, i, c), Finset.filter_subset _ _, ?_, fun z hz => ?_⟩⟩
  · have h2 : τ₀ / (w (j, q, i, c) * 𝒯.card) ≤ (G (j, q, i, c)).card := by
      rw [mul_comm, ← div_div, div_le_iff₀ (hw _)]; exact hge
    rw [hcard] at h2
    have h3 : (n : ℝ) < (G (j, q, i, c)).card + 1 := hn.trans_le (by simp only [w] at h2; linarith)
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)
  · obtain ⟨s, h1, h2, h3, -⟩ := (Finset.mem_filter.1 hz).2
    exact ⟨s, h1, h2, h3⟩

end NonposCharge.Proofs.Cnt
