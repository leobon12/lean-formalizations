import AlmostSureLFPP.RwlCnt
import AlmostSureLFPP.SkelB3
import AlmostSureLFPP.SkelC2

/-!
# Step C6, probabilities from the package

For a sequence of cutoffs with the package (`World.Seq`, here also used at the depths of a coordinate of a row):
* `contacts`: contact at half of the levels `1,…,m` at every mesh point, for `D` and for the cutoffs, off a small probability (from `StMANY` with the test `pkg`);
* `parts`: partners with a constant factor and errors `→ 0`, with probability `→ 1` (`StB6b`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

theorem allPart_mono {F G : ExtMetric (Space d)} {R R' M M' C δ : ℝ} (h : AllPart F G R M C δ) (hR : R' ≤ R) (hM : M' ≤ M) : AllPart F G R' M' C δ := fun P a b hP hl =>
  h P a b ⟨hP.curve, hP.finite, fun t ht => cbox_mono 0 hR (hP.mapsTo ht)⟩ (hl.trans (ENNReal.ofReal_le_ofReal hM))

/-- the error of the partners at depth `v` -/
def err (v : ℝ) : ℝ := (2 : ℝ) ^ (-((⌊v / 8⌋₊ : ℝ) / 8))

theorem tendsto_floor {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (fun n => ⌊v n / 8⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (hv.atTop_div_const (by norm_num))

theorem tendsto_two_rpow {c : ℝ} (hc : 0 < c) : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(c * m))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop hc))

theorem tendsto_err {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (fun n => err (v n)) atTop (𝓝 0) := by
  have h := (tendsto_two_rpow (show (0 : ℝ) < 1 / 8 by norm_num)).comp (tendsto_floor hv)
  refine h.congr fun n => ?_
  simp only [Function.comp, err]; congr 2; ring

variable [NeZero d]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : ℕ → Option (Mollifier d)} {ψ q : ℝ} {a : ℕ → Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p : ℝ} {ρ v : ℕ → ℝ}

theorem seq_large (h : W.Seq o ψ a D Λ p ρ v) {v₀ : ℝ} (hv₀ : 0 < v₀) (c : ℝ) : ∀ᶠ n in atTop, v₀ * vk (ρ n) + c ≤ v n := by
  filter_upwards [h.rad.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * v₀) by positivity)), h.top.eventually_ge_atTop (max 1 (2 * c))] with n h1 h2
  have h3 : 0 < v n := one_pos.trans_le ((le_max_left _ _).trans h2)
  have h4 := (le_max_right _ _).trans h2
  rw [div_lt_div_iff₀ h3 (by positivity)] at h1
  linarith

omit [NeZero d] in
theorem contact_at {t : ℝ} {D' T' : ExtMetric (Space d)} {z : Space d} {j : ℕ} {a : Scale → ℝ} (h : (Tst.pkg Λ).At ψ q a t D' T' z j) : Contact D' z (rad j) Λ ∧ Contact T' z (rad j) Λ := by
  obtain ⟨c, h⟩ := h
  have e : ∀ {F : ExtMetric (Space d)} {u : PosReal}, Contact (affMet u (rad j) z F) 0 1 Λ → Contact F z (rad j) Λ := fun {F u} h => by
    have h1 := contact_aff.1 h
    rwa [mul_one, show affE (rad j) z 0 = z by ext i; simp [affE_apply]] at h1
  exact ⟨e h.half_D.contact, e h.half_T.contact⟩

end

/-- the event that contact holds at half of the levels at each mesh point -/
def ConEv (C : ℝ) (R m : ℕ) (F G : ExtMetric (Space d)) : Prop := ∀ z ∈ mesh d m ∩ cbox 0 (R : ℝ), m ≤ 2 * (lev F C z m).card ∧ m ≤ 2 * (lev G C z m).card

theorem contacts (hd : 3 ≤ d) (hM : StMANY d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ : ℝ), 0 < ψ → IsLQGMetric ψ q D → 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p₀ ρ v →
      ∀ (R N : ℕ) (ε : ℝ≥0∞), ε ≠ 0 → ∃ m, N ≤ m ∧ ∀ᶠ n in atTop, P {ω | ConEv C R m (W.M D ω) (W.T (o n) ψ (a n) (v n) ω)}ᶜ ≤ ε := by
  classical
  obtain ⟨p₀, hp₀, H⟩ := hM (by omega) k (1 / 2) 1 1 (by norm_num) one_pos
  refine ⟨p₀, hp₀, fun ψ q D Λ hψ hD hΛ => ?_⟩
  obtain ⟨B, b, hB, hb, H⟩ := H ψ hψ
  obtain ⟨v₀, C', hv₀, hC', H⟩ := H (.pkg Λ) hΛ
  refine ⟨Λ * Real.exp b, by positivity, ?_⟩
  intro Ω _ P _ W hW o a ρ v hS R N ε hε
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℕ, N ≤ m ∧ ENNReal.ofReal (C' * (max R 1 : ℝ) ^ d * (2 : ℝ) ^ (-(1 * (m : ℝ)))) ≤ ε := by
    have h1 := ENNReal.tendsto_ofReal ((tendsto_two_rpow one_pos).const_mul (C' * (max R 1 : ℝ) ^ d))
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    exact ((eventually_ge_atTop N).and (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε)))).exists
  refine ⟨m, hm, ?_⟩
  filter_upwards [seq_large hS (zero_lt_one.trans_le hv₀) m] with n hn
  have hF := hS.fam n
  have hvk : 0 ≤ vk (ρ n) := by linarith [four_le_vk (ρ n)]
  refine le_trans (measure_mono fun ω hω => ?_) ((H q D hD P W hW (o n) (ρ n) hF.adm (a n) hF.nrm (v n) (max R 1) m (Finset.Icc 1 m) (le_max_right _ _) (fun j hj => ?_) (by simp)).trans hmε)
  · by_contra hcon
    refine hω fun z hz => ?_
    have h1 : ¬ (1 / 2 * ((Finset.Icc 1 m).card : ℝ) < ({j | j ∈ Finset.Icc 1 m ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q (a n) (v n) (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) z j}.ncard : ℝ)) :=
      fun h => hcon ⟨z, ⟨hz.1, cbox_mono 0 (le_max_left _ _) hz.2⟩, h⟩
    set S := {j | j ∈ Finset.Icc 1 m ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q (a n) (v n) (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) z j} with hS
    have hSf : S.Finite := (Finset.Icc 1 m).finite_toSet.subset fun j hj => hj.1
    rw [not_lt, Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : 2 * S.ncard ≤ m := by have : (2 : ℝ) * S.ncard ≤ m := by linarith
                                    exact_mod_cast this
    have key : ∀ F : ExtMetric (Space d), (∀ j, (Tst.pkg (Λ * Real.exp b)).At ψ q (a n) (v n) (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) z j → Contact F z (rad j) (Λ * Real.exp b)) → m ≤ 2 * (lev F (Λ * Real.exp b) z m).card := fun F hF => by
      have h3 : (Finset.Icc 1 m).card ≤ (lev F (Λ * Real.exp b) z m).card + S.ncard := by
        rw [ncard_eq_toFinset_card S hSf]
        refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
        by_cases h : (Tst.pkg (Λ * Real.exp b)).At ψ q (a n) (v n) (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) z j
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hF j h⟩)
        · exact Finset.mem_union_right _ (hSf.mem_toFinset.2 ⟨hj, h⟩)
      rw [Nat.card_Icc] at h3
      omega
    exact ⟨key _ fun j h => (contact_at h).1, key _ fun j h => (contact_at h).2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have h3 : (j : ℝ) ≤ m := by exact_mod_cast h2
    have h4 : vk (ρ n) ≤ v₀ * vk (ρ n) := le_mul_of_one_le_left hvk hv₀
    exact ⟨h2, by linarith, hF.pkg (v n - j) ⟨by linarith, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩⟩

theorem parts (hd : 3 ≤ d) (hB : StB6b d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ : ℝ), IsLQGMetric ψ q D → 1 ≤ Λ → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p₀ ρ v →
      ∀ (R M : ℕ) (ε : ℝ≥0∞), ε ≠ 0 → ∀ᶠ n in atTop, P {ω | AllPart (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) R M C₀ (err (v n)) ∧ AllPart (W.T (o n) ψ (a n) (v n) ω) (W.M D ω) R M C₀ (err (v n))}ᶜ ≤ ε := by
  obtain ⟨p₀, hp₀, H⟩ := hB (by omega) k
  refine ⟨p₀, hp₀, fun ψ q D Λ hD hΛ => ?_⟩
  obtain ⟨C₀, γ, hC₀, hγ, H⟩ := H ψ q D hD Λ hΛ
  refine ⟨C₀, hC₀, ?_⟩
  intro Ω _ P _ W hW o a ρ v hS R M ε hε
  obtain ⟨C, v₁, m₀, hC, hv₁, H⟩ := H (max R 1) (max M 1) (le_max_right _ _) (by positivity)
  have h1 := ENNReal.tendsto_ofReal (((tendsto_two_rpow hγ).comp (tendsto_floor hS.top)).const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds (ENNReal.half_pos hε)), (tendsto_floor hS.top).eventually_ge_atTop m₀, seq_large hS (zero_lt_one.trans_le hv₁) 0, hS.top.eventually_ge_atTop 0] with n h2 h3 h4 h5
  have h6 : 8 * (⌊v n / 8⌋₊ : ℝ) ≤ v n := by linarith [Nat.floor_le (show 0 ≤ v n / 8 by linarith)]
  obtain ⟨h7, h8⟩ := H P W hW (o n) (ρ n) (a n) (v n) (hS.fam n) (by linarith) _ h3 h6
  have hmono : ∀ {F G : ExtMetric (Space d)}, AllPart F G (max R 1) (max M 1) C₀ (err (v n)) → AllPart F G R M C₀ (err (v n)) := fun h => allPart_mono h (le_max_left _ _) (le_max_left _ _)
  refine (measure_mono (t := {ω | ¬ AllPart (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) (max R 1) (max M 1) C₀ (err (v n))} ∪ {ω | ¬ AllPart (W.T (o n) ψ (a n) (v n) ω) (W.M D ω) (max R 1) (max M 1) C₀ (err (v n))}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h7.trans h2) (h8.trans h2)).trans (ENNReal.add_halves ε).le))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  exact hω ⟨hmono hcon.1, hmono hcon.2⟩

end AlmostSureLFPP.Rwl
