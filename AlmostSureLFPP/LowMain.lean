import AlmostSureLFPP.SkelJ2
import AlmostSureLFPP.LowGeom
import AlmostSureLFPP.LowSite
import AlmostSureLFPP.LowNum

/-!
# Step J18 (lower tail by percolation)

`main : Skel.StJ18 d`. A curve of diameter `≥ 2^{-k} ≥ 4·2^{-m}` crosses the shell of every site of `2^{-m} ℤ^d` whose cube it visits. Off the event `E₁` of a bad component of diameter `≥ 2^{m-k}/2` one of these shells has crossing cost `≥ s` for `e^{ψF}`; off the event `E₂` the coarse field is `≥ -u`, `u = B m log 2/ψ`, on `Q_{R+2}`; so the curve has length `≥ 2^{-Bm} s`. For `2^{m-k} ≤ 2` or `B = 0` the bound is `≥ 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt roundLat)
open HigherDimLFPP.Perc
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Low
variable {d : ℕ}

theorem rad_inv (m : ℕ) : ((rad m : ℝ))⁻¹ = 2 ^ m := by
  change ((2 : ℝ) ^ (-(m : ℝ)))⁻¹ = _
  rw [Real.rpow_neg two_pos.le, inv_inv, Real.rpow_natCast]

theorem rad_le_one (m : ℕ) : (rad m : ℝ) ≤ 1 := by
  rw [← inv_inv (rad m : ℝ), rad_inv]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem rad_mul {k m : ℕ} (h : k ≤ m) : (rad k : ℝ) = 2 ^ (m - k) * rad m := by
  rw [← inv_inv (rad k : ℝ), ← inv_inv (rad m : ℝ), rad_inv, rad_inv, ← pow_sub_mul_pow 2 h]
  field_simp

/-- The deterministic step. -/
theorem event_subset {Ω : Type} {ψ u s R : ℝ} {k m : ℕ} (hψ : 0 < ψ) (hkm : k ≤ m) (hn : (4 : ℝ) ≤ 2 ^ (m - k)) (G F : Ω → C(Space d, ℝ)) :
    {ω | ∃ (Q : ℝ → Space d) (a b : ℝ), FinCurve (pathMet ψ (G ω + F ω)) (cbox 0 R) Q a b ∧ Wide Q a b (rad k) ∧ (pathMet ψ (G ω + F ω)).len Q a b < ENNReal.ofReal (Real.exp (-(ψ * u)) * s)} ⊆
      largeBadComponent (fun z : Zd d => {ω | latPt (rad m) z ∈ cbox 0 (R + 4) ∧ ω ∉ {ω | CrossGE ψ (F ω) m (latPt (rad m) z) s}}) (sites d R (rad m)) (2 ^ (m - k) / 2) ∪
        ⋃ w ∈ sites d (R + 2) (rad m), {ω | ∃ x ∈ cbox (latPt (rad m) w) (rad m), G ω x < -u} := by
  rintro ω ⟨Q, a, b, hQ, hW, hlen⟩
  have hr : (0 : ℝ) < rad m := (rad m).2
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hc : ContinuousOn Q (Icc a b) := ((pathMet_isCurve_iff ψ (G ω + F ω) Q a b).1 hQ.curve).2
  rw [Wide, rad_mul hkm] at hW
  obtain ⟨t, ht, hgood⟩ : ∃ t ∈ Icc a b, CrossGE ψ (F ω) m (latPt (rad m) (roundLat (rad m) (Q t))) s := by
    by_contra! h
    exact h1 (large_of_curve hr hn hc hQ.mapsTo hW fun t ht => ⟨fun i => (site_mem hr (hQ.mapsTo ht) i).trans (by linarith), h t ht⟩)
  have hz := site_mem hr (hQ.mapsTo ht)
  refine absurd hlen (not_lt.2 (len_ge_of_cross hψ hr hc hgood (fun x hx => ?_) ⟨t, ht, mem_cbox_site hr _⟩ (leaves (by gcongr) hW _)))
  have hxR : x ∈ cbox 0 (R + 2) := fun i => by
    have h3 := hx i
    have h4 := hz i
    have h5 := rad_le_one m
    have h6 := abs_sub_le (x i) (latPt (rad m) (roundLat (rad m) (Q t)) i) ((0 : Space d) i)
    linarith
  by_contra hlt
  exact h2 (mem_iUnion₂.2 ⟨_, mem_sites hr (site_mem hr hxR), x, mem_cbox_site hr x, not_le.1 hlt⟩)

/-- **J18 (lower tail by percolation).** -/
theorem main (d : ℕ) : Skel.StJ18 d := by
  intro _ ρ _
  refine ⟨pd d ⌈ρ⌉₊, pd_pos _ _, fun ψ C₀ hψ hC₀ => ⟨cJ ψ C₀, CJ d C₀, cJ_pos hψ hC₀, CJ_pos d hC₀, ?_⟩⟩
  intro Ω _ P _ G F k m s R B hkm hs hR hB hp hind hG
  have hr : (0 : ℝ) < rad m := (rad m).2
  have hn0 : (0 : ℝ) < 2 ^ (m - k) := by positivity
  by_cases ht : (2 : ℝ) ^ (m - k) ≤ 2 ∨ B = 0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_rhs d m hψ hC₀ hR hn0 ht)
  rw [not_or, not_le] at ht
  have hmk : 2 ≤ m - k := by
    by_contra h
    have h1 : (2 : ℝ) ^ (m - k) ≤ 2 ^ 1 := pow_le_pow_right₀ one_le_two (by omega)
    linarith [ht.1]
  have hn : (4 : ℝ) ≤ 2 ^ (m - k) := by
    have h1 : (2 : ℝ) ^ 2 ≤ 2 ^ (m - k) := pow_le_pow_right₀ one_le_two hmk
    linarith
  have hm : 1 ≤ m := by omega
  have hB0 : 0 < B := lt_of_le_of_ne hB (Ne.symm ht.2)
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 0 < B * m * Real.log 2 / ψ := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have he : Real.exp (-(ψ * (B * m * Real.log 2 / ψ))) = (2 : ℝ) ^ (-(B * m)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp
  have hsub := event_subset (u := B * m * Real.log 2 / ψ) (s := s) (R := R) hψ hkm hn G F
  rw [he] at hsub
  have hmono : {ω | ∃ (Q : ℝ → Space d) (a b : ℝ), FinCurve (pathMet ψ (G ω + F ω)) (cbox 0 R) Q a b ∧ Wide Q a b (rad k) ∧ (pathMet ψ (G ω + F ω)).len Q a b < ENNReal.ofReal (cJ ψ C₀ * (2 : ℝ) ^ (-(B * m)) * s)} ⊆
      {ω | ∃ (Q : ℝ → Space d) (a b : ℝ), FinCurve (pathMet ψ (G ω + F ω)) (cbox 0 R) Q a b ∧ Wide Q a b (rad k) ∧ (pathMet ψ (G ω + F ω)).len Q a b < ENNReal.ofReal ((2 : ℝ) ^ (-(B * m)) * s)} := by
    rintro ω ⟨Q, a, b, h1, h2, h3⟩
    refine ⟨Q, a, b, h1, h2, h3.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
    have h4 : (0 : ℝ) < (2 : ℝ) ^ (-(B * m)) := Real.rpow_pos_of_pos two_pos _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h4.le (min_le_left _ _)) hs.le
  have hE1 := perc_tail (P := P) (N := ⌈ρ⌉₊) (B := fun z : Zd d => {ω | latPt (rad m) z ∈ cbox 0 (R + 4) ∧ ω ∉ {ω | CrossGE ψ (F ω) m (latPt (rad m) z) s}})
    (fun z => by
      by_cases hz : latPt (rad m) z ∈ cbox 0 (R + 4)
      · exact (measure_mono fun ω hω => hω.2).trans (hp _ hz)
      · rw [show {ω | latPt (rad m) z ∈ cbox 0 (R + 4) ∧ ω ∉ {ω | CrossGE ψ (F ω) m (latPt (rad m) z) s}} = ∅ from eq_empty_of_forall_notMem fun ω hω => hz hω.1, measure_empty]
        exact zero_le)
    (productBound_of_indep hr (Nat.le_ceil ρ) (fun z => {ω | CrossGE ψ (F ω) m z s}) (cbox 0 (R + 4)) hind) (sites d R (rad m)) hn0
  have hE2 : P (⋃ w ∈ sites d (R + 2) (rad m), {ω | ∃ x ∈ cbox (latPt (rad m) w) (rad m), G ω x < -(B * m * Real.log 2 / ψ)}) ≤
      ENNReal.ofReal ((sites d (R + 2) (rad m)).card * (C₀ * Real.exp (-((B * m * Real.log 2 / ψ) ^ 2 / (C₀ * (m + 1)))))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun w hw => hG _ (fun i => (mem_of_sites hr (by linarith) hw i).trans (by linarith)) _ hu).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_mono (hmono.trans hsub)).trans ((measure_union_le _ _).trans ((add_le_add hE1 hE2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (sum_le d m hψ hC₀ hR hn0 hm ?_ ?_)
  · rw [← rad_inv]; exact card_sites hr (rad_le_one m) hR (by linarith) (by linarith)
  · rw [← rad_inv]; exact card_sites hr (rad_le_one m) hR (by linarith) le_rfl

end AlmostSureLFPP.Low
