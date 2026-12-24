import AlmostSureLFPP.CmpDet
import AlmostSureLFPP.CmpNum
import AlmostSureLFPP.FstMain
import AlmostSureLFPP.NzrMetric
import NonposCharge.Proofs.S09LocP

/-!
# Step B6: comparison of all curves with a constant factor

`main_a : StMANY d → StB4 d → StB5u d → StB5l d → StB6 d`; J2 is `Fst.main`.
Order of the constants: `p₀`; `B, b` (MANY); `A₁` (B5u), `A₀` (B5l); `θ`; `τ = θe^{-b}/2`; `H` (B4); `C` (J2), `C₀ = max C 1`; then `R, M` and `m₀`.
In place of `K` the smaller number `K' = min K (A₁ 2^{Am})` is used: it still bounds the ratios, and it is not too large for J2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Cmp
variable {d : ℕ}

theorem psi_pos' {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane h _ => exact h
  | higher h _ _ => exact h

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := fun _ _ _ hP _ => (NonposCharge.Proofs.pathMet_isLocallyRegular ψ φ).continuous_val.comp_continuousOn hP.2

/-- if at most half of the levels are bad, at least half are good -/
theorem half_good {J : Finset ℕ} {p : ℕ → Prop} [DecidablePred p] (h : ({j | j ∈ J ∧ ¬ p j}.ncard : ℝ) ≤ 1 / 2 * J.card) : J.card ≤ 2 * (J.filter p).card := by
  classical
  have h1 : {j | j ∈ J ∧ ¬ p j} = ((J.filter fun j => ¬ p j : Finset ℕ) : Set ℕ) := by ext j; simp
  rw [h1, ncard_coe_finset] at h
  have h2 : 2 * (J.filter fun j => ¬ p j).card ≤ J.card := by
    have : 2 * ((J.filter fun j => ¬ p j).card : ℝ) ≤ J.card := by linarith
    exact_mod_cast this
  have h3 := Finset.card_filter_add_card_filter_not (s := J) p
  omega

/-- the hypothesis of MANY for the test `pkg Λ ∧ tau H τ` at the depth `w` -/
theorem bad_le [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) {o : Option (Mollifier d)} {ψ : ℝ} {a : Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ H τ B w p : ℝ} (hp : 0 < p)
    (h1 : W.Pkg o ψ a D Λ (p / 2) w) (h2 : P (W.badHyp o ψ a D (.tau H τ) 0 w) ≤ ENNReal.ofReal (p / 2)) : P (W.badHyp o ψ a D ((Tst.pkg Λ).and (.tau H τ)) B w) ≤ ENNReal.ofReal p := by
  have h3 : W.badHyp o ψ a D ((Tst.pkg Λ).and (.tau H τ)) B w ⊆ {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a w ω) Λ (gap w)} ∪ W.badHyp o ψ a D (.tau H τ) 0 w := fun ω hω => by
    by_contra h
    rw [mem_union, not_or] at h
    exact hω ⟨not_not.1 h.1, not_not.1 h.2⟩
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- the exceptional set of MANY, `δ = 1/2` -/
def badMany [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : Option (Mollifier d)) (ψ q : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (t : Tst) (v R : ℝ) (m : ℕ) (J : Finset ℕ) : Set Ω :=
  {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, 1 / 2 * J.card < ({j | j ∈ J ∧ ¬ t.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)}

/-- **Step B6** from MANY, B4, B5 (u), B5 (l). -/
theorem main_a (d : ℕ) [NeZero d] (hMany : Skel.StMANY d) (hB4 : Skel.StB4 d) (hB5u : Skel.StB5u d) (hB5l : Skel.StB5l d) : Skel.StB6 d := by
  classical
  intro hd k
  obtain ⟨p₁, hp₁, hMany⟩ := hMany hd k (1 / 2) (1 / 30) 1 (by norm_num) (by norm_num)
  obtain ⟨p₂, hp₂, hB4⟩ := hB4 hd k
  obtain ⟨p₃, hp₃, hB5u⟩ := hB5u hd k
  obtain ⟨p₄, hp₄, hB5l⟩ := hB5l hd k
  refine ⟨min (p₁ / 2) (min p₂ (min p₃ p₄)), by positivity, fun ψ q D hD Λ hΛ => ?_⟩
  have hψ := psi_pos' hD
  obtain ⟨B, b, hB, hb, hMany⟩ := hMany ψ hψ
  obtain ⟨A₁, v₃, hA₁, hv₃, hB5u⟩ := hB5u ψ q D hD Λ hΛ
  obtain ⟨A₀, c, C₅, v₄, hA₀, hc, hC₅, hv₄, hB5l⟩ := hB5l ψ q D hD Λ hΛ
  have hA : 0 ≤ A₁ + |ψ * q| := by have := abs_nonneg (ψ * q); linarith
  obtain ⟨θ, hθ, hθ1, hnum⟩ := exists_theta hA₀ hA
  have hτ : 0 < θ / 2 * Real.exp (-b) := by positivity
  obtain ⟨H, v₂, hH, hv₂, hB4⟩ := hB4 ψ q D hD Λ (θ / 2 * Real.exp (-b)) (p₁ / 2) hΛ hτ (by linarith)
  obtain ⟨v₁, C₁, hv₁, hC₁, hMany⟩ := hMany ((Tst.pkg Λ).and (.tau H (θ / 2 * Real.exp (-b)))) ⟨hΛ, hH, hτ⟩
  have hΛ' : 0 < Λ * Real.exp b := by have := Real.exp_pos b; positivity
  have hH' : 0 < H * Real.exp b := by have := Real.exp_pos b; positivity
  have hτ' : θ / 2 * Real.exp (-b) * Real.exp b = θ / 2 := by rw [mul_assoc, ← Real.exp_add]; simp
  obtain ⟨C, hC, hJ2⟩ := Fst.main (d := d) (by omega) θ (H * Real.exp b * (1 + Λ * Real.exp b)) hθ hθ1 (by positivity)
  refine ⟨max C 1, min c 1, le_max_right _ _, by positivity, fun R M hR hM => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hnum M
  obtain ⟨m₂, hm₂⟩ := hnum (C * A₁ * M)
  refine ⟨(2 * C₁ + C₅) * (R + 1) ^ d, 2 * max v₁ (max v₂ (max v₃ v₄)), max 3000 (max m₁ m₂), by positivity, by linarith [hv₁.trans (le_max_left v₁ (max v₂ (max v₃ v₄)))], ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv m J K hm hmv hJ hJc hK
  have hvk := four_le_vk ρ₀
  have ha := hF.nrm
  have hm3 : 3000 ≤ m := (le_max_left _ _).trans hm
  have hm3' : (3000 : ℝ) ≤ m := by exact_mod_cast hm3
  have large : ∀ x, x ≤ max v₁ (max v₂ (max v₃ v₄)) → ∀ j : ℕ, j ≤ m → x * vk ρ₀ ≤ v - j := fun x hx j hj => by
    have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ vk ρ₀ by linarith)
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  have l₁ := le_max_left v₁ (max v₂ (max v₃ v₄))
  have l₂ := (le_max_left v₂ (max v₃ v₄)).trans (le_max_right v₁ _)
  have l₃ := ((le_max_left v₃ v₄).trans (le_max_right v₂ _)).trans (le_max_right v₁ _)
  have l₄ := ((le_max_right v₃ v₄).trans (le_max_right v₂ _)).trans (le_max_right v₁ _)
  have hle : ∀ j ∈ J, j ≤ m := fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 (hJ hj)).1)
  have q₁ := min_le_left (p₁ / 2) (min p₂ (min p₃ p₄))
  have q₂ := (min_le_right (p₁ / 2) (min p₂ (min p₃ p₄))).trans (min_le_left _ _)
  have q₃ := ((min_le_right (p₁ / 2) (min p₂ (min p₃ p₄))).trans (min_le_right _ _)).trans (min_le_left _ _)
  have q₄ := ((min_le_right (p₁ / 2) (min p₂ (min p₃ p₄))).trans (min_le_right _ _)).trans (min_le_right _ _)
  -- the exceptional sets
  obtain ⟨t, ht1, ht2⟩ := split_levels hm3 hJc
  set tst := ((Tst.pkg Λ).and (.tau H (θ / 2 * Real.exp (-b)))).loose b with htst
  have many : ∀ J' ⊆ J, m ≤ 30 * J'.card → P (badMany W o ψ q a D tst v (R + 1) m J') ≤ ENNReal.ofReal (C₁ * (R + 1) ^ d * (2 : ℝ) ^ (-(1 * (m : ℝ)))) := fun J' hJ' hc' => by
    refine hMany q D hD P W hW o ρ₀ hF.adm a ha v (R + 1) m J' (by linarith) (fun j hj => ?_) ?_
    · have hj1 := hle j (hJ' hj)
      have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
      refine ⟨hj1, large v₁ l₁ j hj1, bad_le W hp₁ ?_ ?_⟩
      · have h1 := large 1 (hv₁.trans l₁) j hj1
        exact (hF.pkg (v - j) ⟨by linarith, by linarith⟩).mono (by linarith) le_rfl q₁
      · exact hB4 P W hW o ρ₀ a (v - j) (hF.mono (by linarith) le_rfl q₂ (by linarith)) (large v₂ l₂ j hj1)
    · have : (m : ℝ) ≤ 30 * J'.card := by exact_mod_cast hc'
      linarith
  have e1 := many _ (Finset.filter_subset (fun j => j ≤ t) J) ht1
  have e2 := many _ (Finset.filter_subset (fun j => t + 7 ≤ j) J) ht2
  have e3 := hB5l P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl q₄ le_rfl) (by simpa using large v₄ l₄ 0 (Nat.zero_le _)) (m + 1) (R + 1) (by omega) (by push_cast; linarith) (by linarith)
  have e4 : P {ω | ¬ Continuous (D (W.h ω)).toExtMetric.val} = 0 := Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF
  -- bounds for the ratios
  have hu := hB5u P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl q₃ le_rfl) (by simpa using large v₃ l₃ 0 (Nat.zero_le _))
  have hkap : ∀ j ∈ J, kap ψ q a v j ≤ A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) ∧ (kap ψ q a v j)⁻¹ ≤ A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) := fun j hj => by
    have h1 : (j : ℝ) ≤ m := by exact_mod_cast hle j hj
    exact kap_le hA₁ (hle j hj) (hu j (by linarith))
  set K₁ : ℝ := A₁ * (2 : ℝ) ^ ((A₁ + |ψ * q|) * m) with hK₁
  have p2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos _
  have hK₁0 : 0 < K₁ := mul_pos (by linarith) (p2 _)
  set K' := min K K₁ with hK'
  have hK'0 : 0 < K' := lt_min hK hK₁0
  set μ : ℝ := (2 : ℝ) ^ (-(A₀ * ((m + 1 : ℕ) : ℝ))) with hμ
  have n1 : M ≤ μ * θ⁻¹ ^ (m / 1000) := by
    refine le_trans ?_ (hm₁ m (((le_max_left _ _).trans (le_max_right _ _)).trans hm))
    exact le_mul_of_one_le_right hM.le (Real.one_le_rpow one_le_two (by positivity))
  have n2 : C * K' * M ≤ μ * θ⁻¹ ^ (m / 1000) := by
    refine le_trans ?_ (hm₂ m (((le_max_right _ _).trans (le_max_right _ _)).trans hm))
    calc C * K' * M ≤ C * K₁ * M := by gcongr; exact min_le_right _ _
      _ = _ := by rw [hK₁]; ring
  have hρ : (0 : ℝ) ≤ (2 : ℝ) ^ (-(v / 4)) := (p2 _).le
  -- the comparison off the exceptional sets, for a pair of metrics
  have core : ∀ ω, ω ∉ badMany W o ψ q a D tst v (R + 1) m (J.filter fun j => j ≤ t) → ω ∉ badMany W o ψ q a D tst v (R + 1) m (J.filter fun j => t + 7 ≤ j) →
      ∀ F G : ExtMetric (Space d), EucCont F → EucCont G → LongGE F (R + 1) (rad (m + 1)) μ → LongGE G (R + 1) (rad (m + 1)) μ →
      (∀ j ∈ J, ∀ z, tst.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j → Lev F G z (rad j) ((2 : ℝ) ^ (-(v / 4))) (θ / 2) (H * Real.exp b * (1 + Λ * Real.exp b) * K')) →
      AllPart F G R M (max C 1 * K) ((2 : ℝ) ^ (-((m : ℝ) / 8))) := by
    intro ω g1 g2 F G hEF hEG hLF hLG hlev
    have half : ∀ J' : Finset ℕ, ω ∉ badMany W o ψ q a D tst v (R + 1) m J' → ∀ z ∈ mesh d m ∩ cbox 0 (R + 1), J'.card ≤ 2 * (J'.filter fun j => tst.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j).card := fun J' hJ' z hz =>
      half_good (not_lt.1 fun h => hJ' ⟨z, hz, h⟩)
    have h := allPart_of (R := R) (M := M) (J := J) (t := t) hJ2 hEF hEG hC hK'0 (by linarith) le_rfl hρ (gap_small (by omega) hmv) (p2 _) hm3 hJ (fun z hz => ?_) (fun z hz => ?_) hLF hLG hM n1 n2
    · intro Q a' b' hQ hl
      refine (h Q a' b' hQ hl).mono le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact mul_le_mul (le_max_left _ _) (min_le_left _ _) hK'0.le (by positivity)
    · have h1 := half _ g1 z hz
      obtain ⟨j, hj⟩ : ((J.filter fun j => j ≤ t).filter fun j => tst.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      obtain ⟨hj1, hj3⟩ := Finset.mem_filter.1 hj1
      exact ⟨j, hj1, hj3, hlev j hj1 z hj2⟩
    · have h1 := half _ g2 z hz
      refine ⟨_, show m ≤ 60 * ((J.filter fun j => t + 7 ≤ j).filter fun j => tst.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j).card by omega, fun j hj => ?_⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      obtain ⟨hj1, hj3⟩ := Finset.mem_filter.1 hj1
      exact ⟨hj1, hj3, hlev j hj1 z hj2⟩
  have test : ∀ ω, ∀ j, ∀ z, tst.At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j →
      Lev (W.M D ω) (W.T o ψ a v ω) z (rad j) ((2 : ℝ) ^ (-(v / 4))) (θ / 2) (H * Real.exp b * (1 + Λ * Real.exp b) * kap ψ q a v j) ∧
      Lev (W.T o ψ a v ω) (W.M D ω) z (rad j) ((2 : ℝ) ^ (-(v / 4))) (θ / 2) (H * Real.exp b * (1 + Λ * Real.exp b) * (kap ψ q a v j)⁻¹) := fun ω j z h => by
    have h1 := lev_of_test ha hΛ' hH' h
    rw [hτ'] at h1
    exact ⟨h1.1.mono (gap_lvl j) le_rfl, h1.2.mono (gap_lvl j) le_rfl⟩
  have fin : ∀ S : Set Ω, (∀ ω, ω ∉ badMany W o ψ q a D tst v (R + 1) m (J.filter fun j => j ≤ t) → ω ∉ badMany W o ψ q a D tst v (R + 1) m (J.filter fun j => t + 7 ≤ j) → LongGE (W.M D ω) (R + 1) (rad (m + 1)) μ → LongGE (W.T o ψ a v ω) (R + 1) (rad (m + 1)) μ → EucCont (W.M D ω) → ω ∈ S) →
      P Sᶜ ≤ ENNReal.ofReal ((2 * C₁ + C₅) * (R + 1) ^ d * (2 : ℝ) ^ (-(min c 1 * m))) := fun S hS => by
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add e1 e2)) e3)) e4.le).trans ?_))
    · by_contra h
      simp only [mem_union, not_or] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have h3 := not_not.1 h3
      exact hω (hS ω h1 h2 h3.1 h3.2 (fun _ _ _ hP _ => (not_not.1 h4).comp_continuousOn hP.2))
    · rw [add_zero]; exact prob_sum hC₁ hC₅ (by positivity) hc
  have hHΛ : 0 ≤ H * Real.exp b * (1 + Λ * Real.exp b) := by positivity
  constructor
  · intro hκ
    exact fin {ω | AllPart (W.M D ω) (W.T o ψ a v ω) R M (max C 1 * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} fun ω g1 g2 g3 g4 g5 =>
      core ω g1 g2 _ _ g5 (eucCont_pathMet ψ _) g3 g4 fun j hj z h => (test ω j z h).1.mono le_rfl (mul_le_mul_of_nonneg_left (le_min (hκ j hj) (hkap j hj).1) hHΛ)
  · intro hκ
    exact fin {ω | AllPart (W.T o ψ a v ω) (W.M D ω) R M (max C 1 * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} fun ω g1 g2 g3 g4 g5 =>
      core ω g1 g2 _ _ (eucCont_pathMet ψ _) g5 g4 g3 fun j hj z h => (test ω j z h).2.mono le_rfl (mul_le_mul_of_nonneg_left (le_min (hκ j hj) (hkap j hj).2) hHΛ)

end AlmostSureLFPP.Cmp
