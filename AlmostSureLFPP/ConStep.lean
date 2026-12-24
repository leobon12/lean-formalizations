import AlmostSureLFPP.ConTime

/-!
# Step B8, part 3: one contraction step on one band, deterministic form

`step_det`: `F`, `G` two metrics, `J` a set of levels in `[lo, m]`; at every mesh point the tests hold at `≥ 3/4` of the levels of `J`; curves of diameter `≥ 2^{-m}` have length `≥ ℓ`.
Then partners with factor `c` and errors `≤ η 2^{-m}` give partners with the factor of J4 and errors `1000·2^{-lo}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (intDist_triangle isCurve_sub len_mono)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

theorem rad_pos (j : ℕ) : (0 : ℝ) < rad j := (rad j).2

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (by have : (i : ℝ) ≤ j := by exact_mod_cast h
                                                  linarith)

theorem rad_add (i j : ℕ) : (rad (i + j) : ℝ) = rad i * rad j := by rw [rad_eq, rad_eq, rad_eq, one_mul, one_mul, one_mul, pow_add]

theorem rad_add_three (j : ℕ) : (rad (j + 3) : ℝ) = rad j / 8 := by rw [rad_add, rad_eq 3]; ring

/-- a point of the mesh near `x` -/
theorem exists_mesh (m : ℕ) (x : Space d) : ∃ z ∈ mesh d m, z ∈ cbox x (rad m / 100) := by
  have hu : (0 : ℝ) < rad m / 100 := div_pos (rad_pos m) (by norm_num)
  refine ⟨WithLp.toLp 2 fun i => (⌊x i / (rad m / 100)⌋ : ℝ) * (rad m / 100), ⟨fun i => ⌊x i / (rad m / 100)⌋, fun i => rfl⟩, fun i => ?_⟩
  change |(⌊x i / (rad m / 100)⌋ : ℝ) * (rad m / 100) - x i| ≤ _
  have h1 := Int.floor_le (x i / (rad m / 100))
  have h2 := (Int.lt_floor_add_one (x i / (rad m / 100))).le
  rw [le_div_iff₀ hu] at h1
  rw [div_le_iff₀ hu] at h2
  rw [abs_le]
  constructor <;> linarith

/-- the tests at `(z, 2^{-j})` for the pair `(F, G)`, in the units `sF`, `sG` with `sG ≤ K sF` -/
def LvlOK (F G : ExtMetric (Space d)) (K H τ η C ζ : ℝ) (N : ℕ) (z : Space d) (j : ℕ) : Prop :=
  ∃ sF sG : PosReal, (sG : ℝ) ≤ K * sF ∧ RootOK (affMet sF⁻¹ (rad j) z F) H τ ∧ JuncOK (affMet sG⁻¹ (rad j) z G) η C N ∧ LocalMatch (affMet sF⁻¹ (rad j) z F) (affMet sG⁻¹ (rad j) z G) 1 1 0 1 (2 * H) η ζ

theorem LvlOK.root4 {F G : ExtMetric (Space d)} {K H τ η C ζ : ℝ} {N : ℕ} {z : Space d} {j : ℕ} {P : ℝ → Space d} {L A₁ : ℝ} (h : LvlOK F G K H τ η C ζ N z j)
    (ht : tm P L z (100 * rad j) ≤ ENNReal.ofReal A₁ * tm P L z (20 * rad j)) : ∃ s, Root F P L H⁻¹ H τ A₁ z (rad j) s ∧ Root4 F G H K η ζ C N z (rad j) s := by
  obtain ⟨sF, sG, h1, h2, h3, h4⟩ := h
  exact ⟨sF, ⟨sF.2, root_lower h2, root_join h2, ht⟩, ⟨⟨sG, sG.2, h1, match_at h4⟩, junc_at h3⟩⟩

/-- **One step on one band.** -/
theorem step_det (hJ4 : StJ4 d) (hd : 1 ≤ d) {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {R M K H τ A₁ η ζ C c δ ℓ : ℝ} {N lo m : ℕ} {J : Finset ℕ}
    (hH : 1 ≤ H) (hτ : 0 ≤ τ) (hA : 1 < A₁) (hτA : 4 * τ * A₁ ≤ 1) (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1 / 200) (hζ : 0 < ζ) (hC : 0 < C) (hc : 0 < c) (hN : 0 < N) (hδ : 0 ≤ δ) (hδ' : δ ≤ η * rad m)
    (hJ : ∀ j ∈ J, lo ≤ j ∧ j ≤ m) (hJ0 : J.Nonempty) (hlo : 200 * (rad lo : ℝ) ≤ 1) (hℓ : 0 < ℓ) (hw : LongGE F (max R 1) (rad m) ℓ)
    (hnum : 3 * (Real.log (max M 1) - Real.log ℓ) ≤ J.card / 4 * Real.log A₁)
    (hgood : ∀ z ∈ mesh d m ∩ cbox 0 (max R 1 + 1), ({j | j ∈ J ∧ ¬ LvlOK F G K H τ η C ζ N z j}.ncard : ℝ) ≤ 1 / 4 * J.card) (hprev : GeoPart F G R M c δ) :
    GeoPart F G R M ((1 + 4 * C / N) * max ((1 - H⁻¹ / (2 * H)) * c + H⁻¹ / (2 * H) * ((1 + ζ * (1 + 1 / H⁻¹)) * K)) ((1 + ζ * (1 + 1 / H⁻¹)) * K)) (1000 * rad lo) := by
  classical
  have hH0 : 0 < H := by linarith
  have hHi : 0 < H⁻¹ := inv_pos.2 hH0
  have hHi1 : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
  have hlogA : 0 < Real.log A₁ := Real.log_pos hA
  obtain ⟨j₀, hj₀⟩ := hJ0
  have hlm : lo ≤ m := (hJ j₀ hj₀).1.trans (hJ j₀ hj₀).2
  intro P a b hP hR hM
  obtain ⟨Q, L, hL, hLl, hQ, hlp, e0, e1, htr⟩ := exists_par hP
  refine partner_of_par ?_ e0 e1 htr
  rw [← hLl, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (le_max_of_le_right (by positivity)))]
  have hQR : MapsTo Q (Icc 0 L) (cbox 0 R) := mapsTo_iff_image_subset.2 (htr.le.trans (mapsTo_iff_image_subset.1 hR))
  have hLM : L ≤ max M 1 := by
    rw [← hLl] at hM
    by_cases h : 0 ≤ M
    · exact ((ENNReal.ofReal_le_ofReal_iff h).1 hM).trans (le_max_left _ _)
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hM
      exact hM.trans (zero_le_one.trans (le_max_right _ _))
  have hcont : ContinuousOn Q (Icc 0 L) := hF Q 0 L hQ.curve hQ.finite
  have hrad : ∀ x : ℝ, x ∈ J.image (fun j => (rad j : ℝ)) → (rad m : ℝ) ≤ x ∧ x ≤ rad lo := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨rad_anti (hJ j hj).2, rad_anti (hJ j hj).1⟩
  refine hJ4 hd F G hF hG (cbox 0 (R + 1)) Q L hL hQ hlp H⁻¹ H τ A₁ (rad m) (rad lo) K η ζ C c δ N (J.image fun j => (rad j : ℝ)) hHi (by linarith) hτ (by linarith) hτA (rad_pos m) hrad ?_
    hK hη hη' hζ hC hc hN hδ hδ' ?_ ?_
  · rintro x ⟨_, ⟨t, ht, rfl⟩, hx⟩ i
    have h1 := hx i
    have h2 := hQR ht i
    have h3 := abs_sub_le (x i) (Q t i) ((0 : Space d) i)
    linarith
  · intro s t h1 h2 h3
    have h4 := hprev Q s t (geod_sub hQ h1 h2 h3) (hQR.mono_left (Icc_subset_Icc h1 h3)) ((len_mono F Q h1 h3).trans (by rw [hlp 0 L le_rfl hL le_rfl, sub_zero, hLl]; exact hM))
    rwa [hlp s t h1 h2 h3, ← ENNReal.ofReal_mul hc.le] at h4
  · intro t ht _ hfar
    obtain ⟨z, hz, hzt⟩ := exists_mesh m (Q t)
    have hzR : z ∈ cbox (0 : Space d) (max R 1 + 1) := fun i => by
      have h1 := hzt i
      have h2 := hQR ht i
      have h3 := abs_sub_le (z i) (Q t i) ((0 : Space d) i)
      have h4 := rad_anti hlm
      have h5 := le_max_left R 1
      linarith
    set g : ℕ → ℝ := fun j => (tm Q L z (100 * rad j)).toReal with hg
    have hfin : ∀ x, tm Q L z x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tm_le Q L z x)
    have hanti : Antitone g := fun i j hij => ENNReal.toReal_mono (hfin _) (tm_mono Q L z (mul_le_mul_of_nonneg_left (rad_anti hij) (by norm_num)))
    have hlow : ∀ j ≤ m + 3, ℓ ≤ g j := fun j hj => by
      have h1 : ENNReal.ofReal ℓ ≤ tm Q L z (12 * rad m) := time_ge (rad_pos m) hcont ⟨hQ.curve, hQ.finite, fun s hs i => (hQR hs i).trans (le_max_left _ _)⟩ hlp hw ht
        (fun i => (hzt i).trans (by have := rad_pos m; linarith)) fun h => hfar fun i => (h i).trans_le (by have := rad_anti hlm; have := rad_pos m; linarith)
      have h2 := rad_anti hj
      rw [rad_add_three] at h2
      have h3 := h1.trans (tm_mono Q L z (show 12 * (rad m : ℝ) ≤ 100 * rad j by linarith [rad_pos m]))
      exact (ENNReal.ofReal_le_iff_le_toReal (hfin _)).1 h3
    have hup : ∀ j, g j ≤ max M 1 := fun j => (ENNReal.toReal_le_of_le_ofReal hL (tm_le Q L z _)).trans hLM
    have h1 := card_log hℓ hA hanti hlow hup (J.filter fun j => A₁ * g (j + 3) < g j) fun j hj => ⟨(hJ j (Finset.mem_filter.1 hj).1).2, (Finset.mem_filter.1 hj).2⟩
    have h2 : ((J.filter fun j => A₁ * g (j + 3) < g j).card : ℝ) ≤ J.card / 4 := le_of_mul_le_mul_right (h1.trans hnum) hlogA
    have h3 := hgood z ⟨hz, hzR⟩
    have h4 : {j | j ∈ J ∧ ¬ LvlOK F G K H τ η C ζ N z j}.ncard = (J.filter fun j => ¬ LvlOK F G K H τ η C ζ N z j).card := by
      rw [← ncard_coe_finset, Finset.coe_filter]
    rw [h4] at h3
    have h5 : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 ⟨j₀, hj₀⟩
    obtain ⟨j, hj, hj1, hj2⟩ : ∃ j ∈ J, LvlOK F G K H τ η C ζ N z j ∧ g j ≤ A₁ * g (j + 3) := by
      by_contra hcon
      push Not at hcon
      have h6 : J ⊆ (J.filter fun j => ¬ LvlOK F G K H τ η C ζ N z j) ∪ J.filter fun j => A₁ * g (j + 3) < g j := fun j hj => by
        by_cases h7 : LvlOK F G K H τ η C ζ N z j
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hcon j hj h7⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h7⟩)
      have h7 : (J.card : ℝ) ≤ _ := Nat.cast_le.2 ((Finset.card_le_card h6).trans (Finset.card_union_le _ _))
      push_cast at h7
      linarith
    have h6 : tm Q L z (100 * rad j) ≤ ENNReal.ofReal A₁ * tm Q L z (20 * rad j) := by
      rw [← ENNReal.ofReal_toReal (hfin (100 * rad j))]
      refine (ENNReal.ofReal_le_ofReal hj2).trans ?_
      rw [ENNReal.ofReal_mul (by linarith), hg, ENNReal.ofReal_toReal (hfin _)]
      refine mul_le_mul_right (tm_mono Q L z ?_) _
      rw [rad_add_three]
      linarith [rad_pos j]
    obtain ⟨s, hs1, hs2⟩ := hj1.root4 h6
    refine ⟨z, rad j, Finset.mem_image_of_mem _ hj, s, hs1, hs2, fun i => (hzt i).trans ?_⟩
    have := rad_anti (hJ j hj).2
    linarith [rad_pos j]

end AlmostSureLFPP.Con
