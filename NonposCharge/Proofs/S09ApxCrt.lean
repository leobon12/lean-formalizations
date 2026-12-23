import NonposCharge.Proofs.S09ApxUp
import NonposCharge.Proofs.S08Con
import NonposCharge.Proofs.S09Sta
import NonposCharge.Proofs.S06MomDet

/-!
# Proposition 9.9 (`prop:certapprox`), part 4: the certificate with margins for the label `(0,0)`

`cert_zero`: if `M_t ≤ Λ` and `|H_i| ≤ C₁ i` on `C_18` for `i ≥ Λ`, then `(H, d_t)` is `Λ`-certified with margins up to level `⌊t⌋`, for all `Λ ≥ Λ₀`, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

variable {d : ℕ}

theorem mem_of_dist_ne_top {ξ : ℝ} {f : Space d → ℝ} {U : Set (Space d)} {x y : Space d} (h : weightedDistanceIn ξ f U x y ≠ ∞) : x ∈ U ∧ y ∈ U := by
  obtain ⟨Q, -⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 h)
  exact Q.2.1.mem_of_mapsTo Q.2.2

/-- The two terms of the bounds in (C3), (C4). -/
theorem cost_le {a g g' c C c₂ : ℝ} {L l : ℕ} {G G' : ℝ≥0∞} (hg : 0 ≤ g) (hg' : 0 ≤ g') (hc : 0 ≤ c) (hC : C ≤ L) (hc₂ : c₂ ≤ L)
    (h1 : ENNReal.ofReal a * ENNReal.ofReal g ≤ ENNReal.ofReal C * G) (h2 : ENNReal.ofReal a * ENNReal.ofReal g' ≤ ENNReal.ofReal C * G')
    (h3 : ENNReal.ofReal a * ENNReal.ofReal c ≤ ENNReal.ofReal ((2 : ℝ) ^ (c₂ * l))) :
    ENNReal.ofReal a * ENNReal.ofReal (g + g' + c) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (G + G') := by
  have hL : ENNReal.ofReal C ≤ L := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hC
  rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add hg hg', mul_add, mul_add, add_comm, mul_add]
  refine add_le_add (h3.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)))
    (add_le_add (h1.trans (mul_le_mul' hL le_rfl)) (h2.trans (mul_le_mul' hL le_rfl)))
  exact mul_le_mul_of_nonneg_right hc₂ l.cast_nonneg

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The parameters `𝖪 = C_17`, `Ω = C_18°`, `𝔅_t = C̄ a_t`. -/
def par (S₀ : ℝ≥0 → ℝ) (C₀ : ℝ) (P₀ : Polynomial ℝ) (m₀ : ℕ) (Cb : ℝ) : DepthParam d := ⟨S06Mom.geo d 17 (by norm_num), C₀, P₀, m₀, fun t => Cb * S₀ t⟩

theorem cert_zero (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cb : ℝ} (hCb : 0 < Cb) (K₀ : ℝ) {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (C₁ : ℝ) :
    ∃ (m₁ : ℕ) (Λ₀ : ℝ), ∀ m₀ : ℕ, m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ),
      IsUpperProfile S ξ univ K₀ (fun t => Cb * S.a ξ t) → ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ L : ℕ, Λ₀ ≤ L → X.depth (par (S.a ξ) C₀ P₀ m₀ Cb) t ω ≤ L →
        (∀ i : ℕ, L ≤ i → ∀ x ∈ cbox (0 : Space d) 18, |S.H 0 i x ω| ≤ C₁ * i) →
        CertifiedM ξ (charge K ξ) L (⌊t⌋₊ : ℕ∞) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) := by
  obtain ⟨m₁, hcone⟩ := chains_in_cubes hd hξ hq (S06Mom.geo d 17 (by norm_num)) K₀ hP₀ hC₀
  obtain ⟨c, hc, hlow⟩ := lower_zero hd K hξ hq
  obtain ⟨C, hC, hg⟩ := gCost_le hd K hξ hq hCb
  obtain ⟨c₂, hcc⟩ := cCost_le hd K hξ hq hCb C₁
  obtain ⟨l₀, hl₀⟩ := exists_poly_small P₀
  refine ⟨m₁, max 1 (max l₀ (max C (max c₂ (max C₁ c⁻¹)))), fun m₀ hm₀ {Ω _ P S} X hprof t => ?_⟩
  filter_upwards [hcone m₀ hm₀ X univ _ hprof t (mem_univ _), hlow (par (S.a ξ) C₀ P₀ m₀ Cb) hP₀ X t] with ω hcone hlow L hL hdepth hsup
  simp only [max_le_iff, Nat.cast_le, Nat.one_le_cast] at hL
  obtain ⟨hL1, hLl, hLC, hLc, hLC₁, hLi⟩ := hL
  set D : DepthParam d := par (S.a ξ) C₀ P₀ m₀ Cb with hD
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hd17 : cbox (0 : Space d) 17 ⊆ obox 0 (17 + 1) := fun x hx i => (hx i).trans_lt (by norm_num)
  have h18 : obox (0 : Space d) (17 + 1) ⊆ cbox 0 18 := fun x hx i => (hx i).le.trans (by norm_num)
  have hfl : ∀ l : ℕ, (l : ℕ∞) ≤ (⌊t⌋₊ : ℕ∞) → l ≤ ⌊t⌋₊ ∧ (l : ℝ≥0) ≤ t := fun l hl => by
    have h : l ≤ ⌊t⌋₊ := by exact_mod_cast hl
    exact ⟨h, (Nat.cast_le.2 h).trans (Nat.floor_le t.2)⟩
  have hdl : ∀ l : ℕ, L ≤ l → X.depth D t ω ≤ l := fun l hl => hdepth.trans (by exact_mod_cast hl)
  have hP1 : ∀ l : ℕ, 128 ≤ P₀.eval (l : ℝ) := fun l => by
    have h1 := hP₀.le_eval l l.cast_nonneg
    have h2 : 0 ≤ rOne d := by unfold rOne rZero; positivity
    linarith
  -- the costs at a level `l ≥ Λ`
  have hcost : ∀ l : ℕ, L ≤ l → (l : ℝ≥0) ≤ t → ∀ x y : Space d, ENNReal.ofReal (S.a ξ t)⁻¹ * ENNReal.ofReal (S.gCost ξ D t l x ω + S.gCost ξ D t l y ω + S.cCost ξ D t l ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ (charge K ξ) (S.levels ω) (⌊t⌋₊ : ℕ∞) l x + gFun ξ (charge K ξ) (S.levels ω) (⌊t⌋₊ : ℕ∞) l y) := fun l hl hlt x y => by
    have h1 := hg D S rfl t l x ω
    have h2 := hg D S rfl t l y ω
    have h3 := hcc D S rfl t l ω (hL1.trans hl) hlt fun x hx => (le_abs_self _).trans (hsup l hl x (h18 hx))
    exact cost_le h1.1 h2.1 h3.1 hLC hLc h1.2 h2.2 h3.2
  have hs0 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  -- (C3) and (C5) come from the two paths of Proposition 5.7(a)
  have hT : ∀ l : ℕ, L ≤ l → l ≤ ⌊t⌋₊ → ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T → supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
      (∀ z, (∃ y ∈ supNhd T ((2 : ℝ) ^ (-(l : ℝ))), z ∈ cbox y (P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)))) → z ∈ supNhd T (1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2))) ∧
      supNhd T ((2 : ℝ) ^ (-(l : ℝ))) ⊆ cbox 0 17 := fun l hl _ T _ _ hTA => by
    constructor
    · rintro z ⟨y, ⟨w, hw, hy⟩, hz⟩
      refine ⟨w, hw, Sta.cbox_sub_cbox ?_ (Sta.mem_cbox_trans hz hy)⟩
      have h1 := hl₀ l (hLl.trans hl)
      nlinarith [hP1 l, hs0 (-(l : ℝ))]
    · have h1 : T ⊆ cbox 0 16 := (Sta.sub_supNhd (hs0 _).le).trans (hTA.trans (Sta.annA_sub le_rfl))
      exact (Sta.supNhd_sub h1).trans (Sta.cbox_sub_cbox (by linarith [Sta.rpow_neg_le l]))
  refine ⟨hL1, fun i hi x hx => ?_, fun l hl hln X' hX' x hx y hy => ?_, fun l hl hln T hTc hTn hTA x hx y hy => ?_, fun l j hl hlj hjn r v hr hrA x hx y hy => ?_,
    fun l hl hln T hTc hTn hTA x hx y hy => ?_⟩
  · exact (hsup i hi x (Sta.cbox_sub_cbox (by norm_num) hx)).trans (mul_le_mul_of_nonneg_right hLC₁ i.cast_nonneg)
  · have hX : X' = S.dMet ξ t ω := by rcases hX' with h | h <;> exact h
    rw [hX]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow l (hdl l hl) (hfl l hln).2 x (hd17 hx) y hy)
    refine mul_le_mul_of_nonneg_right ?_ (uFun_pos_all _ _ _ _ _).le
    have h1 : (L : ℝ)⁻¹ ≤ c := inv_le_of_inv_le₀ hc hLi
    have h2 : 1 ≤ (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) := Real.one_le_rpow one_le_two (by positivity)
    nlinarith
  · obtain ⟨h1, h2⟩ := hT l hl (hfl l hln).1 T hTc hTn hTA
    obtain ⟨F, hF⟩ := supNhd_cubeUnion hTc
    obtain ⟨⟨Q, hQ, hQm, hQl⟩, -⟩ := (hcone l (hdl l hl) (hfl l hln).1).1 F _ hF (isConnected_supNhd hTn (hs0 _).le) h2 x hx y hy
    refine (intDist_dMet_le S hξ t ω _ x y).trans (le_trans (mul_le_mul' le_rfl ?_) (hcost l hl (hfl l hln).2 x y))
    exact (fieldDistIn_le_lfppLen (IsPolygonal.isPcw hQ) fun s hs => h1 _ (hQm s hs)).trans hQl
  · have hl2 := (hfl j hjn)
    have hlt : l ≤ ⌊t⌋₊ := hlj.trans hl2.1
    have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
    have hjl : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(l : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hll : (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [l.cast_nonneg (α := ℝ)])
    have hsub : cbox v (r + (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox 0 17 :=
      (Sta.cbox_sub_cbox (by linarith)).trans (hrA.trans (Sta.annA_sub (by norm_num)))
    have hr4 : 4 * P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) ≤ r + (2 : ℝ) ^ (-(j : ℝ)) := by
      have h1 := hl₀ l (hLl.trans hl)
      nlinarith [hP1 l, hs0 (-(l : ℝ)), hs0 (-(j : ℝ)), mul_pos (show 0 < P₀.eval (l : ℝ) by linarith [hP1 l]) (hs0 (-(l : ℝ)))]
    obtain ⟨f, hf1, hf2⟩ := (hcone l (hdl l hl) hlt).2 j hlj hl2.1 v _ hsub hr4
    have h3 := hf2 x hx y hy
    have h2j : (2 : ℝ) ^ (8 - (j : ℝ)) = 256 * (2 : ℝ) ^ (-(j : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
    have h2j' : (2 : ℝ) ^ (6 - (j : ℝ)) = 64 * (2 : ℝ) ^ (-(j : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
    have hbox : cbox v (r + (2 : ℝ) ^ (-(j : ℝ)) - (2 : ℝ) ^ (8 - (j : ℝ))) ⊆ cbox v (r - (2 : ℝ) ^ (6 - (j : ℝ))) :=
      Sta.cbox_sub_cbox (by rw [h2j, h2j']; linarith [hs0 (-(j : ℝ))])
    have hbox' : cbox v (r - (2 : ℝ) ^ (6 - (j : ℝ))) ⊆ cbox v r := Sta.cbox_sub_cbox (by linarith [hs0 (6 - (j : ℝ))])
    have hmem := mem_of_dist_ne_top (h3.trans_lt ENNReal.ofReal_lt_top).ne
    have hnear : ∀ x ∈ cbox v (r + (2 : ℝ) ^ (-(j : ℝ))), intDist (S.dMet ξ t ω) (cbox x (1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2))) x (f x) ≤ L * gFun ξ (charge K ξ) (S.levels ω) (⌊t⌋₊ : ℕ∞) j x := fun x hx => by
      have h4 := hg D S rfl t j x ω
      refine (intDist_anti _ (Sta.cbox_sub_cbox ?_) x (f x)).trans ((intDist_dMet_le S hξ t ω _ x (f x)).trans ((mul_le_mul' le_rfl (hf1 x hx).2).trans (h4.2.trans (mul_le_mul' ?_ le_rfl))))
      · linarith [hl₀ j (hLl.trans (hl.trans hlj))]
      · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hLC
    exact ⟨f x, hbox' (hbox hmem.1), f y, hbox' (hbox hmem.2), hnear x hx, hnear y hy,
      (intDist_anti _ hbox _ _).trans ((intDist_dMet_le S hξ t ω _ _ _).trans ((mul_le_mul' le_rfl h3).trans (hcost l hl ((Nat.cast_le.2 hlt).trans (Nat.floor_le t.2)) x y)))⟩
  · obtain ⟨h1, h2⟩ := hT l hl (hfl l hln).1 T hTc hTn hTA
    obtain ⟨F, hF⟩ := supNhd_cubeUnion hTc
    obtain ⟨-, Q, u, u', hQ, hu, hu', hQm, hQl⟩ := (hcone l (hdl l hl) (hfl l hln).1).1 F _ hF (isConnected_supNhd hTn (hs0 _).le) h2 x hx y hy
    have h3 := hcc D S rfl t l ω (hL1.trans hl) (hfl l hln).2 fun x hx => (le_abs_self _).trans (hsup l hl x (h18 hx))
    have hrad : P₀.eval (l : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2) := by
      have h4 := hl₀ l (hLl.trans hl)
      nlinarith [mul_pos (show 0 < P₀.eval (l : ℝ) by linarith [hP1 l]) (hs0 (-(l : ℝ)))]
    refine (iInf₂_le_of_le u (Sta.cbox_sub_cbox hrad hu) (iInf₂_le u' (Sta.cbox_sub_cbox hrad hu'))).trans ?_
    refine (intDist_dMet_le S hξ t ω _ u u').trans ((mul_le_mul' le_rfl ?_).trans (h3.2.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hLc l.cast_nonneg)))))
    exact (fieldDistIn_le_lfppLen (IsPolygonal.isPcw hQ) fun s hs => h1 _ (hQm s hs)).trans hQl

end NonposCharge.Proofs.Apx
