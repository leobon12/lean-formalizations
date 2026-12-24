import ChargeContinuity.R4Step

/-!
# `StR4`, part 4: the deterministic theorem

`Env`: one realization. `M = 𝔇 0` is locally regular with a Hölder lower bound on the annulus, and `𝔇 f_Z = e^{t f_Z}·M` for the sums `f_Z` of the labels (the Weyl rule). Nothing is asked of `𝔈`.
`Inv Z`: the budget `D_0^{f_Z}(x,y) + 2g₀ku ≤ D_0(x,y) + (k-|Z|) g₀u/2`. `Inv 𝒮` is `gain`; if some geodesic is not active at some `z ∈ Z`, then `Inv (Z \ {z})` (`remove`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4
variable {d : ℕ}

/-- one realization, with the data of the statement of `StR4` -/
structure Env (𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)) (w₀ : Space d → ℝ) (p b₁ m t : ℝ) (F : Fix) (v bv lam ρ r u : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)) : Prop where
  sit : Sit r 𝒮 lab
  weight : IsBdyWeight (annA d) w₀ p (platA d)
  reg : Reg (𝔇 0)
  weyl : ∀ Z ⊆ 𝒮, 𝔇 (ff lab r Z) = weylMet (𝔇 0) fun x => Real.exp (t * ff lab r Z x)
  b_nonneg : 0 ≤ b₁
  b_lt : b₁ < p
  m_pos : 0 < m
  low : A6.LowB (𝔇 0) (annA d) m b₁
  t_nonneg : 0 ≤ t
  bv_nonneg : 0 ≤ bv
  lam_pos : 0 < lam
  lower : ∀ z ∈ 𝒮, ∀ x, lam ≤ Real.exp (t * lab z x)
  upper : ∀ z ∈ 𝒮, ∀ x, Real.exp (t * lab z x) ≤ lam⁻¹
  A_nonneg : 0 ≤ F.A₀
  g_pos : 0 < F.g₀
  rho_ge : 12 * r ≤ ρ
  rho_le : ρ ≤ 1 / 20
  u_pos : 0 < u
  geo : IsMin (𝔇 0) w₀ (annA d) P u₁ u₂
  coll : Collars (P u₁) (P u₂)
  cost : wlen (𝔇 0) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀
  legal : Legal ρ r P u₁ u₂ 𝒮
  sup : ∀ z ∈ 𝒮, IsSup 𝔇 𝔈 w₀ F v bv ρ r u P u₁ u₂ z (lab z)

variable {𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)} {w₀ : Space d → ℝ} {p b₁ m t : ℝ} {F : Fix} {v bv lam ρ r u : ℝ} {P : ℝ → Space d} {u₁ u₂ : ℝ} {𝒮 Z : Finset (Space d)} {lab : Space d → C(Space d, ℝ)} {z : Space d}

namespace Env

theorem wdist_eq (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hZ : Z ⊆ 𝒮) (x y : Space d) : wdist (𝔇 (ff lab r Z)) w₀ (annA d) x y = wdist (𝔇 0) (W w₀ t (ff lab r Z)) (annA d) x y := by
  rw [h.weyl Z hZ]; exact wdist_weyl h.reg (exp_cont t _) (fun _ => Real.exp_pos _) (A6.bdy_cont h.weight) (A6.bdy_pos h.weight) x y

theorem isMin (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hZ : Z ⊆ 𝒮) {Q : ℝ → Space d} {a b : ℝ} (hQ : IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b) : IsMin (𝔇 0) (W w₀ t (ff lab r Z)) (annA d) Q a b := by
  rw [h.weyl Z hZ] at hQ; exact isMin_weyl h.reg (exp_cont t _) (fun _ => Real.exp_pos _) (A6.bdy_cont h.weight) (A6.bdy_pos h.weight) hQ

theorem U₀_fin (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) : wdist (𝔇 0) w₀ (annA d) (P u₁) (P u₂) ≤ ENNReal.ofReal F.U₀ := h.geo.eq ▸ h.cost

/-- the end points are at distance `≥ ρ` from the sites -/
theorem ends (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hz : z ∈ 𝒮) : ρ ≤ ‖P u₁ - z‖ ∧ ρ ≤ ‖P u₂ - z‖ := by
  have h1 := h.sit.shell z hz
  have h4 := abs_le.1 h.coll.1
  have h5 := abs_le.1 h.coll.2
  have h6 := norm_sub_norm_le z (P u₁)
  have h7 := norm_sub_norm_le (P u₂) z
  rw [norm_sub_rev] at h6
  have := h.rho_le
  exact ⟨by linarith, by linarith⟩

/-- `f_Z` vanishes on `5.5 r ≤ |x - z| ≤ ρ` -/
theorem vanish (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hZ : Z ⊆ 𝒮) (hz : z ∈ 𝒮) (x : Space d) (h1 : 11 / 2 * r ≤ ‖x - z‖) (h2 : ‖x - z‖ ≤ ρ) : ff lab r Z x = 0 := by
  have hr := h.sit.pos
  have hρ := h.rho_ge
  refine h.sit.ff_zero hZ fun z' hz' => ?_
  by_cases e : z' = z
  · subst e; linarith
  · have h3 := (h.legal z' (hZ hz') z hz e).1
    have h4 : ‖z' - z‖ ≤ ‖x - z‖ + ‖x - z'‖ := by
      rw [show z' - z = (x - z) - (x - z') by abel]; exact norm_sub_le _ _
    linarith

/-- the budget -/
def Inv (𝔇 : C(Space d, ℝ) → ExtMetric (Space d)) (w₀ : Space d → ℝ) (F : Fix) (r u : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)) (Z : Finset (Space d)) : Prop :=
  wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (2 * (F.g₀ * 𝒮.card * u)) ≤ wdist (𝔇 0) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal ((𝒮.card - Z.card) * (F.g₀ * u / 2))

theorem inv_start (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab 𝒮 := by
  have hr := h.sit.pos
  have hsub : ∀ z : Space d, Metric.closedBall z (r / 1000) ⊆ Metric.closedBall z r := fun z => Metric.closedBall_subset_closedBall (by linarith)
  have h1 := gain (t := t) (G := ENNReal.ofReal (2 * F.g₀ * u)) h.sit h.weight h.reg h.geo.toIsPath h.geo.mapsTo h.legal
    (fun z hz => by
      obtain ⟨σ, -, -, -, ⟨τ, hτ⟩, -⟩ := h.sup z hz
      exact ⟨τ, hτ.1, hsub z hτ.2⟩)
    fun z hz => by
      obtain ⟨σ, hσ, -, -, -, hl⟩ := h.sup z hz
      have h2 := hl.gain
      have h3 := h.weyl {z} (Finset.singleton_subset_iff.2 hz)
      rw [ff_single] at h3
      rw [← h3]
      refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)).trans h2
      exact mul_le_mul_of_nonneg_left hσ (by linarith [h.g_pos])
  rw [Inv, sub_self, zero_mul, ENNReal.ofReal_zero, add_zero, h.wdist_eq Subset.rfl, ← h.geo.eq]
  refine le_trans (add_le_add le_rfl (le_of_eq ?_)) h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

theorem inv_gain (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) :
    wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (F.g₀ * 𝒮.card * u) ≤ wdist (𝔇 0) w₀ (annA d) (P u₁) (P u₂) := by
  have h0 : 0 ≤ F.g₀ * u := (mul_pos h.g_pos h.u_pos).le
  have hk : (0 : ℝ) ≤ 𝒮.card := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  have h1 : 0 ≤ F.g₀ * 𝒮.card * u := by have := mul_nonneg h0 hk; linarith
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (F.g₀ * 𝒮.card * u)) ENNReal.ofReal_ne_top).1 ?_
  rw [add_assoc, ← ENNReal.ofReal_add h1 h1, ← two_mul]
  refine hI.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  nlinarith [mul_nonneg h0 hk, mul_nonneg h0 hz]

theorem inv_le (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) : wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) ≤ ENNReal.ofReal F.U₀ :=
  le_self_add.trans ((h.inv_gain hI).trans h.U₀_fin)

/-- (7.6) for the output geodesics -/
theorem span (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) (hZ : Z ⊆ 𝒮) (hz : z ∈ 𝒮) {σ : ℝ} (hs : IsSite 𝔇 w₀ F.U₀ F.A₀ F.a₀ ρ σ z r)
    {Q : ℝ → Space d} {a b : ℝ} (hQ : IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b) (ha : Q a = P u₁) (hb : Q b = P u₂) : spn (𝔇 (ff lab r Z)) Q a b (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (F.A₀ * σ) := by
  have he := h.ends hz
  refine hs.span _ (h.vanish hZ hz) (fun x hx => h.sit.supp hZ hx) Q a b hQ (by rw [ha]; exact he.1) (by rw [hb]; exact he.2) ?_
  rw [hQ.eq, ha, hb]; exact h.inv_le hI

/-- an output geodesic is minimizing for comparisons in `𝒱` -/
theorem isQGeo (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hZ : Z ⊆ 𝒮) (hz : z ∈ 𝒮) {Q : ℝ → Space d} {a b : ℝ} (hQ : IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b) : IsQGeo (𝔇 (ff lab r Z)) (insR z r) 1 Q a b := by
  refine ⟨hQ.toIsPath, fun s t' hs hst ht hQs hQt => ?_⟩
  have hreg : Reg (𝔇 (ff lab r Z)) := by rw [h.weyl Z hZ]; exact h.reg.weyl (exp_cont t _) fun _ => Real.exp_pos _
  have h1 := A6.isMin_sub hreg (A6.bdy_cont h.weight) (A6.bdy_pos h.weight) hQ hs hst ht
  have h2 := A6.le_wlen (c := 1) (w := w₀) h1.toIsPath fun x hx => h.weight.one_le _ (h1.mapsTo hx)
  refine h2.trans' (by simp) |>.trans ?_
  rw [h1.eq, ENNReal.ofReal_one, one_mul]
  exact wdist_le_intDist ((h.sit.insR_sub hz).trans plat_sub) (fun x hx => h.weight.plateau x (h.sit.insR_sub hz hx)) _ _

open Classical in
/-- **one removal** -/
theorem step (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) (hZ : Z ⊆ 𝒮) (hz : z ∈ Z) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b) (ha : Q a = P u₁) (hb : Q b = P u₂) : Active (𝔇 (ff lab r Z)) (𝔈 (ff lab r Z)) v (bv * u) z r Q a b ∨ Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab (Z.erase z) := by
  have hr := h.sit.pos
  have hZ' : Z.erase z ⊆ 𝒮 := (Finset.erase_subset _ _).trans hZ
  obtain ⟨σ, hσ, hσ2, hsite, -, hl⟩ := h.sup z (hZ hz)
  have he := h.ends (hZ hz)
  have hρ := h.rho_ge
  have h1 := hl.alt (ff lab r (Z.erase z)) (fun x hx => h.sit.ff_off hZ' (hZ hz) (Finset.notMem_erase z Z) (by rwa [Metric.mem_closedBall, dist_eq_norm] at hx)) (fun x hx => h.sit.supp hZ' hx) Q a b
  rw [ff_erase lab r hz] at h1
  rcases h1 (h.isQGeo hZ (hZ hz) hQ) (by rw [ha]; linarith [he.1]) (by rw [hb]; linarith [he.2]) (h.span hI hZ (hZ hz) hsite hQ ha hb) with h2 | h2
  · exact Or.inl (h2.mono (mul_le_mul_of_nonneg_left hσ h.bv_nonneg))
  · right
    have h3 := h.isMin hZ hQ
    have h4 := remove h.sit h.weight h.reg h.t_nonneg hZ hz h3.toIsPath h3.mapsTo h2
    rw [h3.eq, ha, hb, ← h.wdist_eq hZ, ← h.wdist_eq hZ'] at h4
    have hc : ((Z.erase z).card : ℝ) = Z.card - 1 := by rw [Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.card_pos.2 ⟨z, hz⟩), Nat.cast_one]
    have hcl : (Z.card : ℝ) ≤ 𝒮.card := by exact_mod_cast Finset.card_le_card hZ
    have hg := h.g_pos
    have hu := h.u_pos
    have hgu : 0 < F.g₀ * u := mul_pos hg hu
    rw [Inv, hc]
    refine (add_le_add h4 le_rfl).trans ?_
    rw [add_right_comm]
    refine (add_le_add hI le_rfl).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (hu.le.trans hσ))]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

/-- **the deletion**: a set of sites at which every geodesic is active -/
theorem exists_Z (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) : ∃ Z ⊆ 𝒮, Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z ∧ ∀ (Q : ℝ → Space d) (a b : ℝ), IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b → Q a = P u₁ → Q b = P u₂ →
    ∀ z ∈ Z, Active (𝔇 (ff lab r Z)) (𝔈 (ff lab r Z)) v (bv * u) z r Q a b := by
  classical
  suffices H : ∀ Z : Finset (Space d), Z ⊆ 𝒮 → Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z → ∃ Z' ⊆ 𝒮, Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z' ∧ ∀ (Q : ℝ → Space d) (a b : ℝ), IsMin (𝔇 (ff lab r Z')) w₀ (annA d) Q a b → Q a = P u₁ → Q b = P u₂ →
      ∀ z ∈ Z', Active (𝔇 (ff lab r Z')) (𝔈 (ff lab r Z')) v (bv * u) z r Q a b from H 𝒮 Finset.Subset.rfl h.inv_start
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro hZ hI
    by_cases hA : ∀ (Q : ℝ → Space d) (a b : ℝ), IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b → Q a = P u₁ → Q b = P u₂ → ∀ z ∈ Z, Active (𝔇 (ff lab r Z)) (𝔈 (ff lab r Z)) v (bv * u) z r Q a b
    · exact ⟨Z, hZ, hI, hA⟩
    · push Not at hA
      obtain ⟨Q, a, b, hQ, ha, hb, z, hz, hn⟩ := hA
      exact ih _ (Finset.erase_ssubset hz) ((Finset.erase_subset _ _).trans hZ) ((h.step hI hZ hz hQ ha hb).resolve_left hn)

/-! ### Undoing the change -/

theorem exp_low (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hZ : Z ⊆ 𝒮) (x : Space d) : min lam 1 ≤ Real.exp (t * ff lab r Z x) ∧ Real.exp (t * ff lab r Z x) ≤ max lam⁻¹ 1 := by
  rcases h.sit.ff_cases hZ x with h0 | ⟨z, hz, -, h0⟩
  · rw [h0, mul_zero, Real.exp_zero]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [h0]; exact ⟨(min_le_left _ _).trans (h.lower z (hZ hz) _), (h.upper z (hZ hz) _).trans (le_max_left _ _)⟩

theorem lam_le_one (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hz : z ∈ 𝒮) : lam ≤ 1 := by
  by_contra h1
  have h2 := (h.lower z hz 0).trans (h.upper z hz 0)
  exact absurd (h2.trans_lt (inv_lt_one_of_one_lt₀ (not_le.1 h1))) (not_lt.2 (not_le.1 h1).le)

theorem undo (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) (hZ : Z ⊆ 𝒮) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b) (ha : Q a = P u₁) (hb : Q b = P u₂) :
    wlen (𝔇 0) w₀ Q a b ≤ wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (2 * F.A₀ / lam * Z.card * u) := by
  have hr := h.sit.pos
  have h3 := h.isMin hZ hQ
  have h4 := wlen_undo (w := w₀) (w' := W w₀ t (ff lab r Z)) Z (fun z => Metric.closedBall z r) h3.toIsPath fun s hs => by
    by_cases h0 : ∀ z ∈ Z, r ≤ ‖Q s - z‖
    · exact Or.inl (W_zero (h.sit.ff_zero hZ h0)).ge
    · push Not at h0
      obtain ⟨z, hz, h1⟩ := h0
      exact Or.inr ⟨z, hz, by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.le, (h.weight.plateau _ (h.sit.plat (hZ hz) (by linarith))).le⟩
  rw [h3.eq, ha, hb, ← h.wdist_eq hZ] at h4
  refine h4.trans (add_le_add le_rfl ?_)
  have hsp : ∀ z ∈ Z, spn (𝔇 0) Q a b (Metric.closedBall z r) ≤ ENNReal.ofReal (2 * F.A₀ / lam * u) := fun z hz => by
    obtain ⟨σ, hσ, hσ2, hsite, -, -⟩ := h.sup z (hZ hz)
    have h5 := h.span hI hZ (hZ hz) hsite hQ ha hb
    refine (spn_mono _ Q a b (Metric.closedBall_subset_closedBall (by linarith : r ≤ 5 * r))).trans ?_
    by_cases hn : (visits Q a b (Metric.closedBall z (5 * r))).Nonempty
    · rw [spn_eq_len hn, h.weyl Z hZ] at h5
      rw [spn_eq_len hn]
      obtain ⟨b1, b2, b3⟩ := visits_bds hn
      have hq := A7.isPath_sub h3.toIsPath b1 b2 b3
      have h6 := (Tkt.len_weylMet_bounds (l := lam) (Λ := max lam⁻¹ 1) h.reg (exp_cont t (ff lab r Z)) (fun _ => Real.exp_pos _) hq.curve hq.finite
        (fun x _ => by have := (h.exp_low hZ (Q x)).1; rwa [min_eq_left (h.lam_le_one (hZ hz))] at this) fun x _ => (h.exp_low hZ (Q x)).2).1.trans h5
      have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 h.lam_pos).ne'
      have e : F.A₀ * σ = lam * (F.A₀ * σ / lam) := by field_simp [h.lam_pos.ne']
      rw [e, ENNReal.ofReal_mul h.lam_pos.le] at h6
      refine ((ENNReal.mul_le_mul_iff_right hl0 ENNReal.ofReal_ne_top).1 h6).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h.lam_pos.le
      nlinarith [h.A_nonneg]
    · rw [spn, ite_eq_right hn]; exact zero_le
  refine (Finset.sum_le_sum hsp).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

/-- an output geodesic exists (`StA6`(b)) -/
theorem exists_geo (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) (hZ : Z ⊆ 𝒮) : ∃ Q : ℝ → Space d, IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q 0 1 ∧ Q 0 = P u₁ ∧ Q 1 = P u₂ := by
  have hdom : IsDom (annA d) := Or.inr ⟨0, 1, 1 / 4, 4, one_pos, by norm_num, by norm_num, rfl⟩
  obtain ⟨ho, hbd⟩ := A6.isDom_isOpen hdom
  have hl : 0 < min lam 1 := lt_min h.lam_pos one_pos
  refine A6.exists_isMin ho hbd h.weight h.b_nonneg h.b_lt (D := 𝔇 (ff lab r Z)) (m := min lam 1 * m) ?_ (mul_pos hl h.m_pos) ?_ ((h.inv_le hI).trans_lt ENNReal.ofReal_lt_top)
  · rw [h.weyl Z hZ]; exact h.reg.weyl (exp_cont t _) fun _ => Real.exp_pos _
  · intro x hx y hy
    rw [h.weyl Z hZ, mul_assoc, ENNReal.ofReal_mul hl.le]
    exact (mul_le_mul_right (h.low x hx y hy) _).trans (Tkt.weylMet_bounds h.reg (exp_cont t (ff lab r Z)) (fun _ => Real.exp_pos _) hl (fun x => (h.exp_low hZ x).1) (fun x => (h.exp_low hZ x).2) x y).1

theorem card_le (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) (hI : Inv 𝔇 w₀ F r u P u₁ u₂ 𝒮 lab Z) (hZ : Z ⊆ 𝒮) : F.g₀ * 𝒮.card * lam ≤ 2 * F.A₀ * Z.card := by
  obtain ⟨Q, hQ, h0, h1⟩ := h.exists_geo hI hZ
  have h2 := h.undo hI hZ hQ h0 h1
  have h3 := h.isMin hZ hQ
  have h4 := A6.wdist_le (w := w₀) h3.toIsPath h3.mapsTo
  rw [h0, h1] at h4
  have h5 := (h.inv_gain hI).trans (h4.trans h2)
  have h6 := (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.inv_le hI))).1 h5
  have h7 : 0 ≤ 2 * F.A₀ / lam * Z.card * u := mul_nonneg (mul_nonneg (div_nonneg (by linarith [h.A_nonneg]) h.lam_pos.le) (Nat.cast_nonneg _)) h.u_pos.le
  have h8 := le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff h7).1 h6) h.u_pos
  have h9 := mul_le_mul_of_nonneg_right h8 h.lam_pos.le
  rwa [show 2 * F.A₀ / lam * Z.card * lam = 2 * F.A₀ * Z.card by field_simp [h.lam_pos.ne']] at h9

end Env

/-- **`StR4` for one realization** -/
theorem core (h : Env 𝔇 𝔈 w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab) : ∃ Z ⊆ 𝒮, F.g₀ * 𝒮.card * lam ≤ 2 * F.A₀ * Z.card ∧
    wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (F.g₀ * 𝒮.card * u) ≤ wdist (𝔇 0) w₀ (annA d) (P u₁) (P u₂) ∧
    ∀ (Q : ℝ → Space d) (a b : ℝ), IsMin (𝔇 (ff lab r Z)) w₀ (annA d) Q a b → Q a = P u₁ → Q b = P u₂ →
      wlen (𝔇 0) w₀ Q a b ≤ wdist (𝔇 (ff lab r Z)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (2 * F.A₀ / lam * Z.card * u) ∧ ∀ z ∈ Z, Active (𝔇 (ff lab r Z)) (𝔈 (ff lab r Z)) v (bv * u) z r Q a b := by
  obtain ⟨Z, hZ, hI, hA⟩ := h.exists_Z
  exact ⟨Z, hZ, h.card_le hI hZ, h.inv_gain hI, fun Q a b hQ ha hb => ⟨h.undo hI hZ hQ ha hb, hA Q a b hQ ha hb⟩⟩

end ChargeContinuity.R4
