import AlmostSureLFPP.ConMain
import AlmostSureLFPP.CtrFinal

/-!
# Step B8, part 7: no gain, and the conclusion

`main_gen` is the statement under any condition `Cd ψ q` on the parameters; `main : StB8 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

/-- If `Q n` holds infinitely often and gives small probabilities for all `R, M`, there is one subsequence for all `R, M`. -/
theorem exists_seq {Q : ℕ → Prop} {X : ℝ → ℝ → ℕ → ℝ≥0∞} {v : ℕ → ℝ} {g : ℝ} (hg : 0 < g) (hv : Tendsto v atTop atTop) (hQ : ∃ᶠ n in atTop, Q n)
    (h : ∀ R M, ∃ E : ℝ, ∀ᶠ n in atTop, Q n → X R M n ≤ ENNReal.ofReal (E * (2 : ℝ) ^ (-(g * v n)))) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ R M, Tendsto (fun n => X R M (s n)) atTop (𝓝 0) := by
  obtain ⟨s, hs, hsQ⟩ := extraction_of_frequently_atTop hQ
  refine ⟨s, hs, fun R M => ?_⟩
  obtain ⟨E, hE⟩ := h R M
  have h1 : Tendsto (fun n => ENNReal.ofReal (E * (2 : ℝ) ^ (-(g * v (s n))))) atTop (𝓝 0) := by
    have h2 := ((tendsto_pow hg).comp (hv.comp hs.tendsto_atTop)).const_mul E
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs.tendsto_atTop.eventually hE] with n hn
  exact hn (hsQ n)

theorem main_gen [NeZero d] {Cd : ℝ → ℝ → Prop} (hJ4 : StJ4 d) (hM : GMANY d Cd) (hr : GB4r d Cd) (hj : GB4j d Cd) (hl : GB5l d Cd) (h6 : GB6b d Cd) : GB8 d Cd := by
  intro hd k
  obtain ⟨p₁, hp₁, hst⟩ := step_prob hJ4 hM hr hj hl hd k
  obtain ⟨p₂, hp₂, hco⟩ := core h6 hd k
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D hq hD Λ u hΛ hu => ?_⟩
  obtain ⟨lam, hl0, hl1, hst⟩ := hst ψ q D hq hD Λ hΛ
  obtain ⟨C₀, hC₀, hco⟩ := hco ψ q D hq hD Λ hΛ
  obtain ⟨e, ζ, w, cm, N, he, hζ, hw, -, -, -, hcm1, hN, hall⟩ := Itr.exists_constants hl0 hl1 (by linarith : 0 ≤ C₀) hu
  obtain ⟨B, cap, η, ζ₀, p, g, hB, hcap, hη, hζ₀, hp, hg, hco⟩ := hco p₁ e ζ lam (3 * N) he.le hζ.le (hst e ζ he hζ)
  have hk : 0 < (1 + w)⁻¹ := by positivity
  have hsmall : Itr.itr e ζ lam (1 + w)⁻¹ C₀ N ≤ cm :=
    (hall e ζ he.le le_rfl hζ.le le_rfl (Itr.itr e ζ lam (1 + w)⁻¹ C₀) (fun _ => (1 + w)⁻¹) le_rfl (fun _ _ => hk.le) fun _ _ => le_rfl).1 fun _ _ => le_rfl
  have hlarge : Itr.itr e ζ lam (1 + w) C₀ N ≤ 1 + u :=
    ((hall e ζ he.le le_rfl hζ.le le_rfl (Itr.itr e ζ lam (1 + w) C₀) (fun _ => 1 + w) le_rfl (fun _ _ => by linarith) fun _ _ => le_rfl).2 fun _ _ => le_rfl).le
  obtain ⟨r, hr3⟩ : ∃ r, 3 * N = r + 1 := ⟨3 * N - 1, by omega⟩
  refine ⟨bb r / 4, g / 2, by have := bb_pos r; positivity, by positivity, ?_⟩
  intro Ω _ P _ W hW o ρ a v hv hρ hF hA hG R M _ _
  have hs : Sq W o ρ a v ψ D Λ (min p₁ p₂) := ⟨hv, hρ, hF⟩
  have hco := hco P W hW o ρ a v hs
  set Bd : ℕ → ℕ → Finset ℕ := fun n i => Finset.Icc (bLo (v n) i) (bTop (v n) i) with hBd
  set bad : ℕ → Set ℕ := fun n => {j | p < (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ₀) B (v n - j))).toReal} with hbad
  set κ : ℕ → ℕ → ℝ := fun n => kap ψ q (a n) (v n) with hκ
  have hlast : ∀ᶠ n in atTop, era (v n) (3 * N) ≤ (2 : ℝ) ^ (-(bb r / 4 * v n)) := by rw [hr3]; exact hv.eventually (ev_last r)
  have hera : Tendsto (fun n => era (v n) (3 * N)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_pow (show 0 < bb r / 4 by have := bb_pos r; positivity)).comp hv) (Eventually.of_forall fun n => era_nonneg _ _) hlast
  -- the types of the bands
  set Low : ℕ → Prop := fun n => ∃ S ⊆ Finset.range (3 * N), S.card = N ∧ ∀ i ∈ S, ∃ J, Itr.Usable (Bd n i) (bad n) (κ n) (1 + w)⁻¹ J with hLow
  set High : ℕ → Prop := fun n => ∃ S ⊆ Finset.range (3 * N), S.card = N ∧ ∀ i ∈ S, ∃ J, Itr.Usable (Bd n i) (bad n) (fun j => (κ n j)⁻¹) (1 + w)⁻¹ J with hHigh
  set Mid : ℕ → Prop := fun n => ∃ S ⊆ Finset.range (3 * N), S.card = N ∧ (∀ i ∈ S, ∃ J, Itr.Usable (Bd n i) (bad n) (κ n) (1 + w) J) ∧ ∀ i ∈ S, ∃ J, Itr.Usable (Bd n i) (bad n) (fun j => (κ n j)⁻¹) (1 + w) J with hMid
  have types : ∀ᶠ n in atTop, Low n ∨ High n ∨ Mid n := by
    have h1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (3 * N), 5 * (Itr.badIn (Bd n i) (bad n)).card ≤ (Bd n i).card := (Finset.eventually_all _).2 fun i _ => by
      have hb := bb_pos i
      exact ev_bad (f := fun n j => (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ₀) B (v n - j))).toReal) hp hv (fun _ _ => ENNReal.toReal_nonneg) i
        (hA B cap η ζ₀ hB hcap hη hζ₀ (bb i / 2) (bb i) (by positivity) (by linarith) ((bb_le i).trans_lt (by norm_num)))
    have h2 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (3 * N), (Bd n i).Nonempty := (Finset.eventually_all _).2 fun i _ => by
      filter_upwards [hv.eventually (ev_band one_pos 0 i)] with n hn
      exact Finset.nonempty_Icc.2 hn.ne
    filter_upwards [h1, h2] with n h1 h2
    obtain ⟨S, hS, hc, h | h | h⟩ := Itr.exists_same_type (Bd n) (bad n) hk (fun i _ j _ => kap_pos (hF n).nrm j : ∀ i < 3 * N, ∀ j ∈ Bd n i, 0 < κ n j) fun i hi => h1 i (Finset.mem_range.2 hi)
    · exact Or.inl ⟨S, hS, hc, fun i hi => ⟨_, Itr.usable_low (h2 i (hS hi)) (h i hi)⟩⟩
    · exact Or.inr (Or.inl ⟨S, hS, hc, fun i hi => ⟨_, Itr.usable_high (h2 i (hS hi)) (h i hi)⟩⟩)
    · have h3 := fun i hi => Itr.usable_mid (κ := κ n) hk (h2 i (hS hi)) (show (Bd n i).card ≤ 5 * (Itr.mid (Bd n i) (bad n) (κ n) (1 + w)⁻¹).card by have h5 : 2 * (Bd n i).card < 5 * (Itr.mid (Bd n i) (bad n) (κ n) (1 + w)⁻¹).card := h i hi; omega)
      rw [inv_inv] at h3
      exact Or.inr (Or.inr ⟨S, hS, hc, fun i hi => ⟨_, (h3 i hi).1⟩, fun i hi => ⟨_, (h3 i hi).2⟩⟩)
  have nlow : ∀ᶠ n in atTop, ¬ Low n := by
    by_contra hcon
    obtain ⟨s, hs1, hs2⟩ := exists_seq (X := fun R M n => P {ω | ¬ GeoPart (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) R M cm (era (v n) (3 * N))}) hg hv (by simpa [Filter.Frequently] using hcon) fun R M => by
      obtain ⟨E, -, hE⟩ := hco R M
      refine ⟨E, hE.mono fun n hn hQ => ?_⟩
      obtain ⟨S, hS, hc, h⟩ := hQ
      exact weak_part hsmall le_rfl ((hn _ N S hk hS hc).1 h)
    exact (hG cm hcm1 (fun n => era (v (s n)) (3 * N)) (hera.comp hs1.tendsto_atTop) s hs1).1 hs2
  have nhigh : ∀ᶠ n in atTop, ¬ High n := by
    by_contra hcon
    obtain ⟨s, hs1, hs2⟩ := exists_seq (X := fun R M n => P {ω | ¬ GeoPart (W.T (o n) ψ (a n) (v n) ω) (W.M D ω) R M cm (era (v n) (3 * N))}) hg hv (by simpa [Filter.Frequently] using hcon) fun R M => by
      obtain ⟨E, -, hE⟩ := hco R M
      refine ⟨E, hE.mono fun n hn hQ => ?_⟩
      obtain ⟨S, hS, hc, h⟩ := hQ
      exact weak_part hsmall le_rfl ((hn _ N S hk hS hc).2 h)
    exact (hG cm hcm1 (fun n => era (v (s n)) (3 * N)) (hera.comp hs1.tendsto_atTop) s hs1).2 hs2
  -- the conclusion
  obtain ⟨E, hE0, hE⟩ := hco R M
  filter_upwards [types, nlow, nhigh, hE, hlast, hv.eventually (ev_pow (c := g / 2) (A := 2 * E) (by positivity))] with n h1 h2 h3 h4 h5 h7
  obtain ⟨S, hS, hc, hJ1, hJ2⟩ := (h1.resolve_left h2).resolve_left h3
  have h8 := h4 (1 + w) N S (by linarith) hS hc
  have e1 := h8.1 hJ1
  have e2 := h8.2 hJ2
  refine (measure_mono (t := {ω | ¬ GeoPart (W.M D ω) (W.T (o n) ψ (a n) (v n) ω) R M (Itr.itr e ζ lam (1 + w) C₀ N) (era (v n) (3 * N))} ∪
    {ω | ¬ GeoPart (W.T (o n) ψ (a n) (v n) ω) (W.M D ω) R M (Itr.itr e ζ lam (1 + w) C₀ N) (era (v n) (3 * N))}) fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add e1 e2).trans ?_))
  · by_contra hcon
    simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not] at hcon
    exact hω ⟨GeoPart.mono hcon.1 hlarge h5, GeoPart.mono hcon.2 hlarge h5⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 : (2 : ℝ) ^ (g / 2 * v n) * (2 : ℝ) ^ (-(g * v n)) = (2 : ℝ) ^ (-(g / 2 * v n)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [← h9, ← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_right h7 (by positivity)

/-- **Step B8.** -/
theorem main (d : ℕ) [NeZero d] (hMany : Skel.StMANY d) (hB4r : Skel.StB4r d) (hB4j : Skel.StB4j d) (hB5l : Skel.StB5l d) (hB6b : Skel.StB6b d) : Skel.StB8 d :=
  gB8_t (main_gen (Ctr.main d) (gMANY_t hMany) (gB4r_t hB4r) (gB4j_t hB4j) (gB5l_t hB5l) (gB6b_t hB6b))

end AlmostSureLFPP.Con
