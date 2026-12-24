import AlmostSureLFPP.CubTree
import AlmostSureLFPP.CubCt

/-!
# Step CUb, part 4: from truncated fields to the abstract multi-level system

`Mdl`: truncated fields `φ t` (the reference cutoff) and `U t` (the difference of the two cutoffs), `t > n` means "not truncated". On `G t y s` the difference of the truncations `t` and `s` is almost constant near `(y,s)`; what is truncated at `s` is, up to a constant, local in a shell about `(y, 2^s e)`.
`Mdl.sys`: with thresholds which grow with `t`, the events "`|U t| > u t` in the cell" and "contact of `φ t` with the constant `lam t k`" form a system `Sys`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} {ψ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- the shell in which everything at the level `(y,s)` is local -/
def ring (e : ℝ) (y : Space d) (s : ℕ) : Set (Space d) := {x | x ∈ cbox y (10 * rs e s) ∧ x ∉ obox y (1 / 7 * rs e s)}

structure Mdl (P : Measure Ω) (ψ e : ℝ) (i₀ T : ℕ) (φ U : ℕ → Ω → C(Space d, ℝ)) (G : ℕ → Space d → ℕ → Set Ω) (𝓛 : Space d → ℕ → MeasurableSpace Ω) (lB M θ p₀ A₀ C π₀ : ℝ) : Prop where
  he : 0 < e
  i₀_ge : 10 ≤ i₀
  hM : 0 ≤ M
  hθ : 0 ≤ θ
  hθi : θ ≤ 2 ^ i₀ / 8
  hlB : 0 ≤ lB
  oscφ : ∀ {s t : ℕ} {y : Space d} {ω : Ω}, i₀ ≤ s → s < t → t ≤ T → ω ∈ G t y s → ∀ z ∈ cbox y (9 * rs e s), ∀ k ≤ s, ∃ c : ℝ, ∀ x ∈ cbox z (9 / 4 * rs e k), |φ t ω x - φ s ω x - c| ≤ M * (2 ^ k / 2 ^ s)
  oscU : ∀ {s t : ℕ} {y : Space d} {ω : Ω}, i₀ ≤ s → s < t → t ≤ T → ω ∈ G t y s → ∀ x ∈ cbox y (10 * rs e s), |U t ω x - U s ω x| ≤ θ / 2 ^ s
  locφ : ∀ y s, i₀ ≤ s → s < T → ∀ x ∈ ring e y s, ∀ x₀ ∈ ring e y s, Measurable[𝓛 y s] fun ω => φ s ω x - φ s ω x₀
  locU : ∀ y s, i₀ ≤ s → s < T → ∀ x ∈ ring e y s, Measurable[𝓛 y s] fun ω => U s ω x
  count : ∀ (y : Space d) (t a w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), i₀ ≤ a → a + w < t → t ≤ T → 1 ≤ w → (∀ s ∈ J, a ≤ s ∧ s ≤ a + w) → w ≤ 8 * J.card →
    (∀ s ∈ J, MeasurableSet[𝓛 y s] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal p₀) → P {ω | J.card < 4 * {s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ G t y s)}.ncard} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A₀ * w)))
  probC : ∀ y s, i₀ ≤ s → s < T → P {ω | ¬ Contact (pathMet ψ (φ s ω)) y (rs e s) lB} ≤ ENNReal.ofReal (p₀ / 2)
  probU : ∀ t z, i₀ ≤ t → t ≤ T → P {ω | ∃ x ∈ cbox z (e / 2), 3 / 4 < |U t ω x|} ≤ ENNReal.ofReal π₀

/-- the threshold for `U t` -/
def uu (θ : ℝ) (t : ℕ) : ℝ := 1 - 2 * (θ / 2 ^ t)

/-- the contact constant for `φ t` at the level `k < t` -/
def lam (ψ lB M : ℝ) (t k : ℕ) : ℝ := lB * Real.exp (2 * ψ * (M * (3 - 2 * (2 ^ k / 2 ^ t))))

def evV (e θ : ℝ) (U : ℕ → Ω → C(Space d, ℝ)) (t : ℕ) (z : Space d) : Set Ω := {ω | ∃ x ∈ cbox z (e / 2), uu θ t < |U t ω x|}
def evA (ψ e lB M : ℝ) (φ : ℕ → Ω → C(Space d, ℝ)) (t : ℕ) (z : Space d) (k : ℕ) : Set Ω := {ω | Contact (pathMet ψ (φ t ω)) z (rs e k) (lam ψ lB M t k)}
def evB (ψ e lB : ℝ) (φ : ℕ → Ω → C(Space d, ℝ)) (y : Space d) (s : ℕ) : Set Ω := {ω | Contact (pathMet ψ (φ s ω)) y (rs e s) lB}

theorem lam_le {lB M : ℝ} (hψ : 0 < ψ) (hM : 0 ≤ M) (hl : 0 ≤ lB) (t k : ℕ) : lam ψ lB M t k ≤ lB * Real.exp (6 * ψ * M) := by
  unfold lam
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hl
  have h1 : 0 ≤ (2 : ℝ) ^ k / 2 ^ t := by positivity
  nlinarith [mul_nonneg hψ.le (mul_nonneg hM h1)]

theorem half_pow {s t : ℕ} (h : s < t) (a : ℝ) (ha : 0 ≤ a) : 2 * (a / 2 ^ t) ≤ a / 2 ^ s := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 : ℝ) ^ (s + 1) ≤ 2 ^ t := pow_le_pow_right₀ one_le_two h
  rw [pow_succ] at h1
  nlinarith

theorem ring_of_near {e : ℝ} (he : 0 < e) {y z x : Space d} {s : ℕ} (hz : z ∈ Zn e y s) (hx : x ∈ cbox z (rs e s / 200)) : x ∈ ring e y s := by
  have hr := rs_pos he s
  refine ⟨fun i => ?_, fun hn => hz.2.2 fun i => ?_⟩
  · have h1 := abs_add_le (x i - z i) (z i - y i)
    rw [sub_add_sub_cancel] at h1
    linarith [hx i, hz.2.1 i]
  · have h1 := abs_add_le (z i - x i) (x i - y i)
    rw [sub_add_sub_cancel, abs_sub_comm (z i) (x i)] at h1
    linarith [hx i, hn i]

variable {P : Measure Ω} {e : ℝ} {i₀ T : ℕ} {φ U : ℕ → Ω → C(Space d, ℝ)} {G : ℕ → Space d → ℕ → Set Ω} {𝓛 : Space d → ℕ → MeasurableSpace Ω} {lB M θ p₀ A₀ C π₀ : ℝ}

theorem Mdl.uu_ge (h : Mdl P ψ e i₀ T φ U G 𝓛 lB M θ p₀ A₀ C π₀) {t : ℕ} (ht : i₀ ≤ t) : 3 / 4 ≤ uu θ t := by
  have h1 : (2 : ℝ) ^ i₀ ≤ 2 ^ t := pow_le_pow_right₀ one_le_two ht
  have h2 : θ / 2 ^ t ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith [h.hθi]
  unfold uu; linarith

theorem Mdl.sys (hψ : 0 < ψ) (h : Mdl P ψ e i₀ T φ U G 𝓛 lB M θ p₀ A₀ C π₀) : Sys P e i₀ T (evV e θ U) (evA ψ e lB M φ) G (evB ψ e lB φ) 𝓛 p₀ A₀ C π₀ where
  he := h.he
  growV := fun {s t y ω} hs hst ht hG z hz ⟨x, hx, hu⟩ => by
    have hr := rs_pos h.he s
    have h1 : e / 2 ≤ rs e s := by
      have h2 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ one_le_two
      unfold rs; nlinarith [h.he]
    have h3 := h.oscU hs hst ht hG x fun i => by
      have h1' := abs_add_le (x i - z i) (z i - y i)
      rw [sub_add_sub_cancel] at h1'
      linarith [hx i, hz.2.1 i]
    have h4 := abs_sub_abs_le_abs_sub (U t ω x) (U s ω x)
    have h5 := half_pow hst θ h.hθ
    exact ⟨x, hx, by unfold uu at hu ⊢; linarith⟩
  growA := fun {s t y ω} hs hst ht hG z hz k _ hk hA => by
    obtain ⟨c, hc⟩ := h.oscφ hs hst ht hG z hz.2.1 k (by omega)
    refine (contact_change hψ (rs_pos h.he k) (fun x hx => hc x (buf_sub_kbuf z _ hx).1) hA).mono ?_
    rw [lam, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hlB
    have h5 := half_pow hst (2 ^ k) (by positivity)
    have h6 : M * (3 - 2 * (2 ^ k / 2 ^ s)) + M * (2 ^ k / 2 ^ s) ≤ M * (3 - 2 * (2 ^ k / 2 ^ t)) := by nlinarith [mul_le_mul_of_nonneg_left h5 h.hM]
    nlinarith
  growB := fun {s t y ω} hs hst ht hG hB => by
    have hr := rs_pos h.he s
    obtain ⟨c, hc⟩ := h.oscφ hs hst ht hG y (fun i => by simp; positivity) s le_rfl
    refine (contact_change hψ hr (fun x hx => hc x (buf_sub_kbuf y _ hx).1) hB).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.hlB)
    have h5 := half_pow hst (2 ^ s) (by positivity)
    rw [div_self (by positivity)] at h5 ⊢
    have h6 : M * 1 ≤ M * (3 - 2 * (2 ^ s / 2 ^ t)) := mul_le_mul_of_nonneg_left (by linarith) h.hM
    nlinarith
  locB := fun y s hs hsT => by
    have hr := rs_pos h.he s
    have hsub : ∀ x ∈ kbuf y (rs e s), x ∈ ring e y s := fun x hx => ⟨fun i => (hx.1 i).trans (by linarith), fun hn => hx.2 fun i => (hn i).trans_le (by linarith)⟩
    by_cases hne : (kbuf y (rs e s)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      exact meas_contact hψ lB hr x₀ fun x hx => h.locφ y s hs hsT x (hsub x hx) x₀ (hsub _ hx₀)
    · exact meas_contact hψ lB hr y fun x hx => absurd ⟨x, hx⟩ hne
  locV := fun y s hs hsT z hz => by
    have h10 := h.i₀_ge
    refine meas_exceed (uu θ s) fun x hx => h.locU y s hs hsT x (ring_of_near h.he hz fun i => (hx i).trans ?_)
    have h1 := rs_gap h.he (s := 0) (t := s) (by omega)
    have h2 : rs e 0 = e := by simp [rs]
    rw [h2] at h1; linarith [h.he]
  locA := fun y s hs hsT z hz k _ hk => by
    have hr := rs_pos h.he k
    have h1 := rs_gap h.he hk
    have hsub : ∀ x ∈ kbuf z (rs e k), x ∈ ring e y s := fun x hx => ring_of_near h.he hz fun i => (hx.1 i).trans (by linarith)
    by_cases hne : (kbuf z (rs e k)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      exact meas_contact hψ _ hr x₀ fun x hx => h.locφ y s hs hsT x (hsub x hx) x₀ (hsub _ hx₀)
    · exact meas_contact hψ _ hr y fun x hx => absurd ⟨x, hx⟩ hne
  count := h.count
  probB := h.probC
  probV := fun t z ht htT => by
    refine le_trans (measure_mono ?_) (h.probU t z ht htT)
    rintro ω ⟨x, hx, hu⟩
    exact ⟨x, hx, (h.uu_ge ht).trans_lt hu⟩

end AlmostSureLFPP.Cub
