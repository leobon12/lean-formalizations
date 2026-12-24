import ChargeContinuity.SkelR
import ChargeContinuity.P4Det
import ChargeContinuity.A7Skel
import ChargeContinuity.R3Comb

/-!
# `StR3`, part 2: one path (deterministic)

* `exists_arms`: every site of `IsCnd` has its own arc of `P` in `B̄(z,r)`, of length `≥ a₀u`; the arcs are disjoint.
* `card_order`: at most `6A₀/a₀` sites `z'` are visited between two visits to `B̄(z,5r)`.
* `card_near`: the number of sites within `2ρ` of `z` is at most the span at radius `3ρ` divided by `a₀u`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge.Proofs StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R3
variable {d : ℕ} {M : ExtMetric (Space d)} {w₀ : Space d → ℝ} {P : ℝ → Space d} {u₁ u₂ : ℝ} {F : Fix} {r ρ u : ℝ} {𝒩 : Finset (Space d)}

/-- the ends of `P` are far from the sites -/
theorem ends_far (hc : Collars (P u₁) (P u₂)) {z : Space d} (hz : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) : 1 / 10 ≤ ‖P u₁ - z‖ ∧ 1 / 10 ≤ ‖P u₂ - z‖ := by
  have h4 := abs_le.1 hc.1
  have h5 := abs_le.1 hc.2
  have h6 := norm_sub_norm_le z (P u₁)
  have h7 := norm_sub_norm_le (P u₂) z
  rw [norm_sub_rev] at h6
  constructor <;> linarith [hz.1, hz.2]

/-- the arc of `P` at the site `z` -/
structure Arc (M : ExtMetric (Space d)) (P : ℝ → Space d) (u₁ u₂ r c : ℝ) (z : Space d) (α β : ℝ) : Prop where
  left : u₁ ≤ α
  le : α ≤ β
  right : β ≤ u₂
  mapsTo : MapsTo P (Icc α β) (Metric.closedBall z r)
  len : ENNReal.ofReal c ≤ M.len P α β

theorem exists_arms (hM : Reg M) (hP : IsPath M P u₁ u₂) (hc : Collars (P u₁) (P u₂)) (hr : 0 < r) (hr' : r ≤ 1 / 10) (h : IsCnd M F r u P u₁ u₂ 𝒩) :
    ∃ α β : Space d → ℝ, ∀ z ∈ 𝒩, Arc M P u₁ u₂ r (F.a₀ * u) z (α z) (β z) := by
  have key : ∀ z : Space d, ∃ α β : ℝ, z ∈ 𝒩 → Arc M P u₁ u₂ r (F.a₀ * u) z α β := fun z => by
    by_cases hz : z ∈ 𝒩
    · obtain ⟨q, hq, hqz⟩ := h.visit z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hqz
      obtain ⟨s, t, hs, hst, ht, hA⟩ := A7.exists_isArm (σ := .round) (z := z) (r := r) (a := 1 / 2) (b := 1) hM (A7.isPath_sub hP le_rfl hq.1 hq.2) (by linarith)
        (Or.inr ⟨show r * 1 ≤ ‖P u₁ - z‖ by linarith [(ends_far hc (h.shell z hz)).1], show ‖P q - z‖ ≤ r * (1 / 2) by linarith⟩)
      refine ⟨s, t, fun _ => ⟨hs, hst.le, ht.trans hq.2, fun x hx => ?_, (h.cross z hz).trans (iInf₂_le_of_le P s (iInf₂_le_of_le t hA le_rfl))⟩⟩
      have := (hA.mapsTo hx).2
      rw [mul_one] at this
      rw [Metric.mem_closedBall, dist_eq_norm]; exact this
    · exact ⟨0, 0, fun h => absurd h hz⟩
  choose α β h1 using key
  exact ⟨α, β, h1⟩

theorem arcs_disjoint (hr : 0 < r) (h : IsCnd M F r u P u₁ u₂ 𝒩) {α β : Space d → ℝ} {c : ℝ} (hA : ∀ z ∈ 𝒩, Arc M P u₁ u₂ r c z (α z) (β z)) :
    ∀ z ∈ 𝒩, ∀ z' ∈ 𝒩, z ≠ z' → Disjoint (Icc (α z) (β z)) (Icc (α z') (β z')) := fun z hz z' hz' hne => disjoint_left.2 fun q hq hq' => by
  have h1 := (hA z hz).mapsTo hq
  have h2 := (hA z' hz').mapsTo hq'
  rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
  have h3 := h.apart z hz z' hz' hne
  have h4 := norm_sub_le_norm_sub_add_norm_sub z (P q) z'
  rw [norm_sub_rev z (P q)] at h4
  linarith

/-- an interval between two visits is between the first and the last one -/
theorem between {B : Set (Space d)} {q : ℝ} (hq : q ∈ visits P u₁ u₂ B) : sInf (visits P u₁ u₂ B) ≤ q ∧ q ≤ sSup (visits P u₁ u₂ B) :=
  ⟨csInf_le ⟨u₁, fun _ h => h.1.1⟩ hq, le_csSup ⟨u₂, fun _ h => h.1.2⟩ hq⟩

/-- `z'` is visited between two visits to `z` -/
def Mixed (r : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (z z' : Space d) : Prop :=
  ∃ τ₁ τ τ₂, u₁ ≤ τ₁ ∧ τ₁ ≤ τ ∧ τ ≤ τ₂ ∧ τ₂ ≤ u₂ ∧ P τ₁ ∈ Metric.closedBall z (5 * r) ∧ P τ₂ ∈ Metric.closedBall z (5 * r) ∧ P τ ∈ Metric.closedBall z' (5 * r)

theorem legal_iff {𝒮 : Finset (Space d)} : Legal ρ r P u₁ u₂ 𝒮 ↔ ∀ z ∈ 𝒮, ∀ z' ∈ 𝒮, z ≠ z' → ¬ (‖z - z'‖ < 2 * ρ ∨ Mixed r P u₁ u₂ z z') := by
  refine forall₂_congr fun z _ => forall₂_congr fun z' _ => forall_congr' fun _ => ?_
  rw [not_or, not_lt]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro h ⟨τ₁, τ, τ₂, h1, h2, h3, h4, h5, h6, h7⟩
    exact h τ₁ τ τ₂ h1 h2 h3 h4 h5 h6 h7
  · exact fun h τ₁ τ τ₂ h1 h2 h3 h4 h5 h6 h7 => h ⟨τ₁, τ, τ₂, h1, h2, h3, h4, h5, h6, h7⟩

open Classical in
/-- **Order**: few sites are visited between two visits to `B̄(z,5r)` -/
theorem card_order (hP : IsPath M P u₁ u₂) (hr : 0 < r) (hA₀ : 0 < F.A₀) (hu : 0 < u) (h : IsCnd M F r u P u₁ u₂ 𝒩) {α β : Space d → ℝ} (hA : ∀ z ∈ 𝒩, Arc M P u₁ u₂ r (F.a₀ * u) z (α z) (β z)) {z : Space d} (hz : z ∈ 𝒩) :
    ((𝒩.filter fun z' => z ≠ z' ∧ Mixed r P u₁ u₂ z z').card : ℝ) * (F.a₀ * u) ≤ 6 * F.A₀ * u := by
  set ℓ : ℝ → ℝ := fun s => (M.len P u₁ s).toReal with hℓ
  have hAu : 0 < F.A₀ * u := by positivity
  have hmono : MonotoneOn ℓ (Icc u₁ u₂) := fun _ hs _ ht hst => ENNReal.toReal_mono (hP.sub le_rfl ht.1 ht.2).finite (eVariationOn.mono _ (Icc_subset_Icc le_rfl hst))
  set B : Space d → Set (Space d) := fun y => Metric.closedBall y (5 * r)
  have hspan : ∀ y ∈ 𝒩, (visits P u₁ u₂ (B y)).Nonempty → ℓ (sSup (visits P u₁ u₂ (B y))) - ℓ (sInf (visits P u₁ u₂ (B y))) ≤ 2 * F.A₀ * u := fun y hy hn => by
    have h1 := h.span y hy
    rw [← rspan_len hP, ENNReal.ofReal_le_ofReal_iff (by linarith), rspan, ite_eq_left hn] at h1
    exact h1
  have hvz : (visits P u₁ u₂ (B z)).Nonempty := (h.visit z hz).mono fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall (by linarith) hq.2⟩
  obtain ⟨b1, b2, b3⟩ := visits_bounds hvz
  have key : ∀ z' ∈ 𝒩.filter fun z' => z ≠ z' ∧ Mixed r P u₁ u₂ z z', ℓ (sInf (visits P u₁ u₂ (B z))) - 2 * F.A₀ * u ≤ ℓ (α z') ∧ ℓ (β z') ≤ ℓ (sSup (visits P u₁ u₂ (B z))) + 2 * F.A₀ * u := fun z' hz' => by
    obtain ⟨hz', -, τ₁, τ, τ₂, h1, h2, h3, h4, h5, h6, h7⟩ := Finset.mem_filter.1 hz'
    have a := hA z' hz'
    have hin : ∀ q ∈ Icc (α z') (β z'), q ∈ visits P u₁ u₂ (B z') := fun q hq => ⟨⟨a.left.trans hq.1, hq.2.trans a.right⟩, Metric.closedBall_subset_closedBall (by linarith) (a.mapsTo hq)⟩
    have hτ : τ ∈ visits P u₁ u₂ (B z') := ⟨⟨h1.trans h2, h3.trans h4⟩, h7⟩
    obtain ⟨c1, c2, c3⟩ := visits_bounds ⟨τ, hτ⟩
    have hs := hspan z' hz' ⟨τ, hτ⟩
    have t1 := (between (B := B z) (P := P) (u₁ := u₁) (u₂ := u₂) (q := τ₁) ⟨⟨h1, (h2.trans h3).trans h4⟩, h5⟩).1.trans h2
    have t2 := h3.trans (between (B := B z) (P := P) (u₁ := u₁) (u₂ := u₂) (q := τ₂) ⟨⟨h1.trans (h2.trans h3), h4⟩, h6⟩).2
    have e1 := hmono ⟨b1, b2.trans b3⟩ hτ.1 t1
    have e2 := hmono hτ.1 ⟨b1.trans b2, b3⟩ t2
    have e3 := hmono ⟨c1, c2.trans c3⟩ hτ.1 (between hτ).1
    have e4 := hmono hτ.1 ⟨c1.trans c2, c3⟩ (between hτ).2
    have hαv := hin _ (left_mem_Icc.2 a.le)
    have hβv := hin _ (right_mem_Icc.2 a.le)
    have e5 := hmono ⟨c1, c2.trans c3⟩ hαv.1 (between hαv).1
    have e6 := hmono hβv.1 ⟨c1.trans c2, c3⟩ (between hβv).2
    constructor <;> linarith
  have h0 := hspan z hz hvz
  have h1 := hmono ⟨b1, b2.trans b3⟩ ⟨b1.trans b2, b3⟩ b2
  have hsub : ∀ z' ∈ 𝒩.filter (fun z' => z ≠ z' ∧ Mixed r P u₁ u₂ z z'), z' ∈ 𝒩 := fun z' hz' => (Finset.mem_filter.1 hz').1
  refine (card_mul_le (𝒩.filter fun z' => z ≠ z' ∧ Mixed r P u₁ u₂ z z') (α := α) (β := β) hmono (by linarith) (fun i hi => ⟨(hA i (hsub i hi)).left, (hA i (hsub i hi)).le, (hA i (hsub i hi)).right⟩)
    (fun i hi j hj => arcs_disjoint hr h hA i (hsub i hi) j (hsub j hj)) (fun i hi => ?_) (fun i hi => (key i hi).1) fun i hi => (key i hi).2).trans (by linarith)
  have a := hA i (hsub i hi)
  have h2 := a.len
  rwa [← hP.len_sub a.left a.le a.right, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hmono ⟨a.left, a.le.trans a.right⟩ ⟨a.left.trans a.le, a.right⟩ a.le))] at h2

open Classical in
/-- **Distances**: the sites within `2ρ` of `z` have their arcs between the first and the last visit to `B̄(z,3ρ)`; `ℓ` is any length as in `StD4` -/
theorem card_near (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 3 * ρ < 1 / 10) (h : IsCnd M F r u P u₁ u₂ 𝒩) {α β : Space d → ℝ} (hA : ∀ z ∈ 𝒩, Arc M P u₁ u₂ r (F.a₀ * u) z (α z) (β z)) {z : Space d}
    {K : ℝ} {ℓ : ℝ → ℝ} (hrun : IsRun M (Metric.ball z (1 / 10)) (Metric.ball z (1 / 10)) K P ℓ u₁ u₂) :
    ((𝒩.filter fun z' => z ≠ z' ∧ ‖z - z'‖ < 2 * ρ).card : ℝ) * (F.a₀ * u) ≤ rspan P ℓ u₁ u₂ (Metric.closedBall z (3 * ρ)) := by
  rcases (𝒩.filter fun z' => z ≠ z' ∧ ‖z - z'‖ < 2 * ρ).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, Finset.card_empty, Nat.cast_zero, zero_mul]; exact rspan_nonneg hrun.mono _
  have hin : ∀ z' ∈ 𝒩.filter (fun z' => z ≠ z' ∧ ‖z - z'‖ < 2 * ρ), ∀ q ∈ Icc (α z') (β z'), q ∈ visits P u₁ u₂ (Metric.closedBall z (3 * ρ)) := fun z' hz' q hq => by
    obtain ⟨hz', -, h1⟩ := Finset.mem_filter.1 hz'
    have a := hA z' hz'
    refine ⟨⟨a.left.trans hq.1, hq.2.trans a.right⟩, ?_⟩
    have h2 := a.mapsTo hq
    rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
    have h3 := norm_sub_le_norm_sub_add_norm_sub (P q) z' z
    rw [norm_sub_rev z' z] at h3
    linarith
  have hsub : ∀ z' ∈ 𝒩.filter (fun z' => z ≠ z' ∧ ‖z - z'‖ < 2 * ρ), z' ∈ 𝒩 := fun z' hz' => (Finset.mem_filter.1 hz').1
  have hn : (visits P u₁ u₂ (Metric.closedBall z (3 * ρ))).Nonempty := ⟨_, hin y hy _ (left_mem_Icc.2 (hA y (hsub y hy)).le)⟩
  obtain ⟨b1, b2, b3⟩ := visits_bounds hn
  rw [rspan, ite_eq_left hn]
  refine card_mul_le _ (α := α) (β := β) hrun.mono (hrun.mono ⟨b1, b2.trans b3⟩ ⟨b1.trans b2, b3⟩ b2) (fun i hi => ⟨(hA i (hsub i hi)).left, (hA i (hsub i hi)).le, (hA i (hsub i hi)).right⟩)
    (fun i hi j hj => arcs_disjoint hr h hA i (hsub i hi) j (hsub j hj)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · have a := hA i (hsub i hi)
    have h2 := (hrun.arc _ _ a.left a.le a.right fun q hq => Metric.closedBall_subset_ball hρ (hin i hi q hq).2).2
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hrun.mono ⟨a.left, a.le.trans a.right⟩ ⟨a.left.trans a.le, a.right⟩ a.le))).1 (a.len.trans h2)
  · have hv := hin i hi _ (left_mem_Icc.2 (hA i (hsub i hi)).le)
    exact hrun.mono ⟨b1, b2.trans b3⟩ hv.1 (between hv).1
  · have hv := hin i hi _ (right_mem_Icc.2 (hA i (hsub i hi)).le)
    exact hrun.mono hv.1 ⟨b1.trans b2, b3⟩ (between hv).2

/-- near a site the `D_0`-geodesic is a guarded path with `K = 8`, of total length at most `2U₀` -/
theorem run_at {p : ℝ} (hM : Reg M) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hP : IsMin M w₀ (annA d) P u₁ u₂) {U₀ : ℝ} (hU : 0 ≤ U₀) (hL : wlen M w₀ P u₁ u₂ ≤ ENNReal.ofReal U₀) {z : Space d} (hz : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) :
    ∃ ℓ : ℝ → ℝ, IsRun M (Metric.ball z (1 / 10)) (Metric.ball z (1 / 10)) 8 P ℓ u₁ u₂ ∧ ℓ u₂ - ℓ u₁ ≤ 2 * U₀ := by
  have h1 : ∀ y ∈ Metric.ball z (1 / 10), 129 / 100 ≤ ‖y‖ ∧ ‖y‖ ≤ 171 / 100 := fun y hy => by
    rw [mem_ball_iff_norm] at hy
    have h2 := norm_sub_norm_le y z
    have h3 := norm_sub_norm_le z y
    rw [norm_sub_rev z y] at h3
    constructor <;> linarith [hz.1, hz.2]
  have h2 : ∀ y ∈ Metric.ball z (1 / 10), w₀ y = 1 := fun y hy => hw.plateau y (mem_platA.2 ⟨by linarith [(h1 y hy).1], by linarith [(h1 y hy).2]⟩)
  have h3 := h2 z (Metric.mem_ball_self (by norm_num))
  refine ⟨_, P4.isRun_ball hM (A6.bdy_cont hw) (A6.bdy_pos hw) hP (by rw [h3]; norm_num) (fun y hy => mem_annA.2 ⟨by linarith [(h1 y hy).1], by linarith [(h1 y hy).2]⟩)
    fun y hy => by rw [h2 y hy, h3]; norm_num, P4.lng_le hU h3.ge hL⟩

end ChargeContinuity.R3
