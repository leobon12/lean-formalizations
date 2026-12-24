import AlmostSureLFPP.StpDet
import AlmostSureLFPP.SkelB2
import AlmostSureLFPP.NzrMetric

/-!
# Step B3s: the induction step with gain, from many good levels

`StMANYu` is `Skel.StMANY` for the tests `pkg Λ` with `v₀, C` chosen BEFORE `Λ`. `StMANY` has them after the test, so they may depend on `Λ`; the step needs `J, δ₁, v₀` before `Λ`. `main_u : StMANYu d → StB3s d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Stp
variable {d : ℕ}

/-- **MANY for the package, uniform in `Λ`**: `∀ δ, cs, A ∃ p₀ ∀ ψ ∃ B, b, v₀, C ∀ Λ`. -/
def StMANYu (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b v₀ C : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ 1 ≤ v₀ ∧ 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ →
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D (.pkg Λ) B (v - j)) ≤ ENNReal.ofReal p₀) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ ((Tst.pkg Λ).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))

/-! ### One level -/

theorem affE_zero (r : PosReal) (z : Space d) : affE r z 0 = z := by simp [affE_apply]

/-- the package at `(z,2^{-j})`, in words of the pair at depth `v` -/
theorem of_at {ψ q v Λ : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : (Tst.pkg Λ).At ψ q a v D T z j) :
    Contact D z (rad j) Λ ∧ Contact T z (rad j) Λ ∧ MixedContact D T (kap ψ q a v j) z (rad j) Λ (gap v) ∧ MixedContact T D (kap ψ q a v j)⁻¹ z (rad j) Λ (gap v) := by
  obtain ⟨c, h⟩ := h
  have hk : (uT ψ a v j c : ℝ) / uD ψ q j c = kap ψ q a v j := uT_div_uD ha j
  have h1 : (0 : ℝ) < uT ψ a v j c := (uT ψ a v j c).2
  have h2 : (0 : ℝ) < uD ψ q j c := (uD ψ q j c).2
  have hD := h.half_D.contact
  have hT := h.half_T.contact
  have hDT := h.toT
  have hTD := h.toD
  simp only [lvl] at hD hT hDT hTD
  have e1 : (1 : ℝ) = (((uT ψ a v j c)⁻¹ : PosReal) : ℝ) / ((uD ψ q j c)⁻¹ : PosReal) * kap ψ q a v j := by
    rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp
  have e2 : (1 : ℝ) = (((uD ψ q j c)⁻¹ : PosReal) : ℝ) / ((uT ψ a v j c)⁻¹ : PosReal) * (kap ψ q a v j)⁻¹ := by
    rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp
  rw [contact_aff, affE_zero, mul_one] at hD hT
  have h3 := mixedContact_aff.1 (e1 ▸ hDT : MixedContact (affMet (uD ψ q j c)⁻¹ (rad j) z D) (affMet (uT ψ a v j c)⁻¹ (rad j) z T) ((((uT ψ a v j c)⁻¹ : PosReal) : ℝ) / ((uD ψ q j c)⁻¹ : PosReal) * kap ψ q a v j) 0 1 Λ (gap (v - j)))
  have h4 := mixedContact_aff.1 (e2 ▸ hTD : MixedContact (affMet (uT ψ a v j c)⁻¹ (rad j) z T) (affMet (uD ψ q j c)⁻¹ (rad j) z D) ((((uD ψ q j c)⁻¹ : PosReal) : ℝ) / ((uT ψ a v j c)⁻¹ : PosReal) * (kap ψ q a v j)⁻¹) 0 1 Λ (gap (v - j)))
  rw [affE_zero, mul_one] at h3 h4
  exact ⟨hD, hT, h3.mono le_rfl gap_level, h4.mono le_rfl gap_level⟩

/-- every point of `Q_2(0)` is near a point of the mesh in `Q_3(0)` -/
theorem exists_mesh (m : ℕ) {x : Space d} (hx : x ∈ cbox 0 2) : ∃ z ∈ mesh d m ∩ cbox 0 3, x ∈ cbox z ((2⁻¹ : ℝ) ^ m / 200) := by
  set s : ℝ := (2 : ℝ) ^ (-(m : ℝ)) / 100 with hs
  have hs' : s = 2⁻¹ ^ m / 100 := by rw [hs]; congr 1; exact rad_pow m
  have hs0 : 0 < s := by rw [hs']; positivity
  have hs1 : s ≤ 1 / 100 := by rw [hs']; have : (2⁻¹ : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have key : ∀ i, |x i - round (x i / s) * s| ≤ s / 2 := fun i => by
    have h1 := abs_sub_round (x i / s)
    have h2 : x i - round (x i / s) * s = (x i / s - round (x i / s)) * s := by field_simp
    rw [h2, abs_mul, abs_of_pos hs0]; nlinarith
  refine ⟨WithLp.toLp 2 fun i => round (x i / s) * s, ⟨⟨fun i => round (x i / s), fun i => rfl⟩, fun i => ?_⟩, fun i => (key i).trans (by rw [hs']; linarith)⟩
  have h1 := abs_le.1 (key i); have h2 := abs_le.1 (hx i)
  have e : (0 : Space d) i = 0 := rfl
  change |round (x i / s) * s - (0 : Space d) i| ≤ 3
  rw [e] at h2 ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The step -/

/-- the levels which are used: `[M,2M) ∪ [3M,4M)` -/
def lev (M : ℕ) : Finset ℕ := Finset.Ico M (2 * M) ∪ Finset.Ico (3 * M) (4 * M)

theorem card_lev (M : ℕ) : (lev M).card = 2 * M := by
  rw [lev, Finset.card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
  · omega
  · exact Finset.disjoint_left.2 fun j h1 h2 => by rw [Finset.mem_Ico] at h1 h2; omega

open Classical in
/-- few bad levels: at least `2N` good ones in each group of `M ≥ 4N` levels -/
theorem card_good {M N : ℕ} (hMN : 4 * N ≤ M) {q : ℕ → Prop} (h : ({j | j ∈ lev M ∧ ¬ q j}.ncard : ℝ) ≤ 1 / 4 * (lev M).card) {I : Finset ℕ} (hI : I ⊆ lev M) (hc : I.card = M) :
    2 * N ≤ (I.filter q).card := by
  have h1 : (I.filter fun j => ¬ q j).card ≤ {j | j ∈ lev M ∧ ¬ q j}.ncard := by
    rw [← ncard_coe_finset]
    exact ncard_le_ncard (fun j hj => by rw [Finset.coe_filter] at hj; exact ⟨hI hj.1, hj.2⟩) ((lev M).finite_toSet.subset fun j hj => hj.1)
  have h2 := Finset.card_filter_add_card_filter_not (s := I) q
  rw [card_lev] at h
  have h3 : (2 * {j | j ∈ lev M ∧ ¬ q j}.ncard : ℝ) ≤ M := by push_cast at h; linarith
  have h4 : 2 * {j | j ∈ lev M ∧ ¬ q j}.ncard ≤ M := by exact_mod_cast h3
  omega

/-- **The step at one `ω`.** -/
theorem step_det {ψ q v Λ' Λ C₁ B δ₁ : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {D T : ExtMetric (Space d)} (hD : EucCont D) (hT : EucCont T) {M N : ℕ} (hN : 0 < N) (hM : 4 ≤ M) (hMN : 4 * N ≤ M) (hC₁ : 1 ≤ C₁) (hB : 0 ≤ B) (hΛ' : 0 ≤ Λ')
    (hδ : δ₁ ≤ (2⁻¹ : ℝ) ^ (4 * M) / 2) (hv : (4 * M : ℕ) ≤ v) (hrat : RatB ψ q a B (4 * M) v) (hnear : NearPkg D T C₁ δ₁) (hΛ : C₁ + Λ' * Real.exp B / N * (1 + 2 * C₁) ≤ Λ)
    (hgood : ∀ z ∈ mesh d (4 * M) ∩ cbox 0 3, ({j | j ∈ lev M ∧ ¬ (Tst.pkg Λ').At ψ q a v D T z j}.ncard : ℝ) ≤ 1 / 4 * (lev M).card) : PkgEv D T Λ (gap v) := by
  classical
  have hK : 1 ≤ Real.exp B := Real.one_le_exp hB
  have hC0 : 0 ≤ C₁ := by linarith
  have hC1Λ : C₁ ≤ Λ := le_trans (by have : 0 ≤ Λ' * Real.exp B / N * (1 + 2 * C₁) := by positivity
                                     linarith) hΛ
  have hkap : ∀ j < 4 * M, kap ψ q a v j ≤ Real.exp B ∧ (kap ψ q a v j)⁻¹ ≤ Real.exp B := fun j hj => by
    have h1 := abs_le.1 (hrat j hj.le ((Nat.cast_le.2 hj.le).trans hv))
    have h0 := kap_pos (ψ := ψ) (q := q) (v := v) ha j
    refine ⟨(Real.log_le_iff_le_exp h0).1 h1.2, (Real.log_le_iff_le_exp (inv_pos.2 h0)).1 ?_⟩
    rw [Real.log_inv]; linarith
  -- the good levels near a point, for any property which follows from the test
  have hlev : ∀ {F G : ExtMetric (Space d)} {κ : ℕ → ℝ} {ρ : ℝ}, (∀ z j, (Tst.pkg Λ').At ψ q a v D T z j → Contact G z (rad j) Λ' ∧ MixedContact F G (κ j) z (rad j) Λ' ρ) →
      ∀ x ∈ shl (0 : Space d) 1, Levels F G κ Λ' ρ M N x := fun {F G κ ρ} H x hx => by
    obtain ⟨z, hz, hxz⟩ := exists_mesh (4 * M) (x := x) (by simpa using hx.1)
    have hc := hgood z hz
    refine ⟨z, hxz, (Finset.Ico M (2 * M)).filter ((Tst.pkg Λ').At ψ q a v D T z), (Finset.Ico (3 * M) (4 * M)).filter ((Tst.pkg Λ').At ψ q a v D T z), card_good hMN hc Finset.subset_union_left (by rw [Nat.card_Ico]; omega),
      card_good hMN hc Finset.subset_union_right (by rw [Nat.card_Ico]; omega), fun j hj => Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1, fun j hj => Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1,
      fun j hj => H z j (Finset.mem_filter.1 hj).2, fun j hj => H z j (Finset.mem_filter.1 hj).2⟩
  have hTT := improve hT hT (κ := fun _ => 1) (ρ := 0) hN hΛ' hK hC0 hM hδ hnear.tt (fun _ _ => hK) (hlev fun z j h => ⟨(of_at ha h).2.1, (of_at ha h).2.1.mixed le_rfl⟩)
  have hDT := improve hD hT (κ := kap ψ q a v) (ρ := gap v) hN hΛ' hK hC0 hM hδ hnear.dt (fun j hj => (hkap j hj).1) (hlev fun z j h => ⟨(of_at ha h).2.1, (of_at ha h).2.2.1⟩)
  have hTD := improve hT hD (κ := fun j => (kap ψ q a v j)⁻¹) (ρ := gap v) hN hΛ' hK hC0 hM hδ hnear.td (fun j hj => (hkap j hj).2) (hlev fun z j h => ⟨(of_at ha h).1, (of_at ha h).2.2.2⟩)
  have hle := ENNReal.ofReal_le_ofReal hC1Λ
  refine ⟨hnear.half_D.mono (by linarith) hC1Λ, ⟨(ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) hC1Λ)).trans hnear.cross_lower, hnear.cross_upper.trans hle, fun w hw w' hw' => (hnear.solid w hw w' hw').trans hle, ?_⟩,
    hDT.mono hΛ le_rfl, hTD.mono hΛ le_rfl⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h1 h2
  have h3 := hTT P₂ a₂ b₂ P₁ a₁ b₁ h2 h1
  rw [ENNReal.ofReal_one, one_mul] at h3
  exact ((intSetDist_mono_right _ _ _ (nb_zero _)).trans h3).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hΛ) _)

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := fun _ _ _ hP _ => (S11.continuous_contExtMetric_val _).comp_continuousOn hP.2

/-- **B3s from MANY with constants uniform in `Λ`.** -/
theorem main_u [NeZero d] (hMany : StMANYu d) : StB3s d := by
  intro hd k
  obtain ⟨pM, hpM, hMany⟩ := hMany hd k (1 / 4) (1 / 2) 1 (by norm_num) (by norm_num)
  refine ⟨min (pM / 2) (1 / 2), lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro ψ q D hD p C₁ B hp hpp hC₁ hB
  have hψ : 0 < ψ := by
    cases hD with
    | plane h _ => exact h
    | higher h _ _ => exact h
  obtain ⟨B', b, v₀, C, -, hb, hv₀, hC, hMany⟩ := hMany ψ hψ
  obtain ⟨N, hN⟩ := exists_nat_ge (64 * (1 + C₁) * Real.exp (b + B))
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < p / 8 / (C * 3 ^ d) by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
  set M := max 4 (max (4 * N) n) with hMdef
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMN : 4 * N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMn : n ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hCp : C * 3 ^ d * (2 : ℝ) ^ (-(1 * ((4 * M : ℕ) : ℝ))) ≤ p / 8 := by
    have h1 : (2 : ℝ) ^ (-(1 * ((4 * M : ℕ) : ℝ))) = 2⁻¹ ^ (4 * M) := by rw [one_mul]; exact rad_pow _
    have h2 : (2⁻¹ : ℝ) ^ (4 * M) ≤ 2⁻¹ ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [h1, mul_comm, ← le_div_iff₀ (by positivity)]
    exact h2.trans hn.le
  refine ⟨4 * M, (2⁻¹ : ℝ) ^ (4 * M) / 2, 8 * C₁, v₀ + (4 * M : ℕ), by omega, by positivity, by linarith, by have : (0 : ℝ) ≤ (4 * M : ℕ) := Nat.cast_nonneg _; linarith, ?_⟩
  intro Ω _ P _ W hW o ρ₀ ho a ha Λ v hΛ hv hrat hnear hpkg
  have hΛ0 : 0 < Λ := by linarith
  have hvk := four_le_vk ρ₀
  have hJ0 : (0 : ℝ) ≤ (4 * M : ℕ) := Nat.cast_nonneg _
  have hv' : v₀ * vk ρ₀ + (4 * M : ℕ) ≤ v := by nlinarith
  have hvJ : ((4 * M : ℕ) : ℝ) ≤ v := by nlinarith
  have h1 := hMany (2 * Λ) (by linarith) q D hD P W hW o ρ₀ ho a ha v 3 (4 * M) (lev M) (by norm_num) (fun j hj => by
    have hj' : 1 ≤ j ∧ j ≤ 4 * M := by
      rcases Finset.mem_union.1 hj with h | h <;> rw [Finset.mem_Ico] at h <;> omega
    have hj2 : (j : ℝ) ≤ (4 * M : ℕ) := Nat.cast_le.2 hj'.2
    exact ⟨hj'.2, by linarith, (hpkg j hj'.1 hj'.2).trans (ENNReal.ofReal_le_ofReal (by have := hpp.trans (min_le_left _ _); linarith))⟩) (by rw [card_lev]; push_cast; linarith)
  have h2 : P {ω | ¬ EucCont (W.M D ω)} = 0 := by
    have h3 : ∀ᵐ ω ∂P, EucCont (W.M D ω) := (Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF).mono fun ω h _ _ _ hP _ => h.comp_continuousOn hP.2
    exact ae_iff.1 h3
  have hconst : C₁ + 2 * Λ * Real.exp b * Real.exp B / N * (1 + 2 * C₁) ≤ Λ / 2 := by
    have h3 : 2 * Λ * Real.exp b * Real.exp B / N * (1 + 2 * C₁) ≤ Λ / 16 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      rw [Real.exp_add] at hN
      have h4 := mul_le_mul_of_nonneg_left hN (show 0 ≤ Λ / 16 by positivity)
      have h5 : 0 ≤ Λ * (Real.exp b * Real.exp B) := by positivity
      nlinarith
    linarith
  have hsub : {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) (Λ / 2) (gap v)} ⊆ ({ω | ¬ NearPkg (W.M D ω) (W.T o ψ a v ω) C₁ ((2⁻¹ : ℝ) ^ (4 * M) / 2)} ∪
      {ω | ∃ z ∈ mesh d (4 * M) ∩ cbox 0 3, 1 / 4 * ((lev M).card : ℝ) < ({j | j ∈ lev M ∧ ¬ ((Tst.pkg (2 * Λ)).loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)}) ∪ {ω | ¬ EucCont (W.M D ω)} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_lt] at hcon
    obtain ⟨⟨h3, h4⟩, h5⟩ := hcon
    exact hω (step_det ha h5 (eucCont_pathMet _ _) (by exact_mod_cast hN0) hM4 hMN hC₁ hB (by positivity) le_rfl hvJ hrat h3 hconst fun z hz => h4 z hz)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h2, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add hnear (h1.trans (ENNReal.ofReal_le_ofReal hCp))).trans ?_)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end AlmostSureLFPP.Stp
