import ChargeContinuity.SkelQ
import ChargeContinuity.SkelD
import ChargeContinuity.A7Skel
import StrongConfluence.TktMin

/-!
# `StQ5b`, deterministic part: an entrance from two stops

`E = D_s`. The exterior path `α` and the lead `β` are stopped at the distance `ℓ = 2^{-k}/2` from `g`; the stops are joined by a shortest path of `E` in `B̄(g,ρ/8)`.
* `D1(b)` (`LocEv.join`) bounds its length; `D1(a)` (`LocEv.low`) keeps it in `B̄(g,ρ/16)`.
* Its points with `0 ≤ |z| - s₀ ≤ 3w₀` are at distance `≥ u = 2^{-k}/122` from both ends, so `StD4`(b) applies to them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (IsArc)
open NonposCharge (Setup intDist intSetDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5b

variable {d : ℕ}

/-- a shortest path in a set `F ⊇ F'` is a guarded path in `F'`, with the factor `1` -/
theorem isRun_of_geo {E : ExtMetric (Space d)} (hE : Tkt.Reg E) {F F' : Set (Space d)} {Q : ℝ → Space d} {L : ℝ} (hQ : IsArc E F Q L) (hL : ENNReal.ofReal L ≤ intDist E F (Q 0) (Q L)) (hF : F' ⊆ F) :
    IsRun E F' F' 1 Q (fun s => s) 0 L where
  le := hQ.nonneg
  cont := hQ.continuousOn hE
  mono := fun _ _ _ _ h => h
  arc := fun s s' h1 h2 h3 _ => ⟨A7.isPath_sub (A7.isPath_of_arc hQ) h1 h2 h3, (hQ.len_eq s s' h1 h2 h3).le⟩
  cmp := fun s s' h1 h2 h3 _ _ => by
    rw [ENNReal.ofReal_one, one_mul]
    refine le_trans ?_ (Tkt.intDist_anti hF _ _)
    have hg := (hQ.isGeo_constrained Subset.rfl hL).1.2 s ⟨h1, h2.trans h3⟩ s' ⟨h1.trans h2, h3⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)] at hg
    rw [← hg]
    change (if Q s = Q s' then 0 else intDist E F (Q s) (Q s')) ≤ _
    split_ifs
    exacts [zero_le, le_rfl]

/-- the same arc on `[0,1]` -/
theorem unit_time {E : ExtMetric (Space d)} {F : Set (Space d)} {Q : ℝ → Space d} {L : ℝ} (hQ : IsArc E F Q L) : IsPath E (fun s => Q (L * s)) 0 1 ∧ E.len (fun s => Q (L * s)) 0 1 = ENNReal.ofReal L := by
  have hL := hQ.nonneg
  have hmap : MapsTo (fun s : ℝ => L * s) (Icc 0 1) (Icc 0 L) := fun s hs => ⟨mul_nonneg hL hs.1, mul_le_of_le_one_right hL hs.2⟩
  have hlen : E.len (fun s => Q (L * s)) 0 1 = ENNReal.ofReal L := by
    rw [← hQ.len]
    change eVariationOn ((E.pt ∘ Q) ∘ (L * ·)) (Icc 0 1) = eVariationOn (E.pt ∘ Q) (Icc 0 L)
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL]
    congr 1
    refine Subset.antisymm hmap.image_subset fun x hx => ?_
    rcases hL.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by have := hx.1; have := hx.2; simp only [mul_zero]; linarith⟩
    · exact ⟨x / L, ⟨div_nonneg hx.1 hL, (div_le_one h).2 hx.2⟩, mul_div_cancel₀ x h.ne'⟩
  exact ⟨⟨⟨zero_le_one, hQ.isCurve.2.comp (continuous_const.mul continuous_id).continuousOn hmap⟩, by rw [hlen]; exact ENNReal.ofReal_ne_top⟩, hlen⟩

/-- **The entrance**, for one realization. `R u x`: the regularity which `StD4`(b) gives with the radius `u`. -/
theorem exists_door {E : ExtMetric (Space d)} (hE : Tkt.Reg E) {φ : PinDensity (Space d)} {gω : Distr d} {χ : ℝ → ℝ} {s b₁ c₁ C N : ℝ} {Φ₁ : ℝ → ℝ} (hD : LocEv E φ gω χ s b₁ c₁ 2 0 1 C N Φ₁)
    {R : ℝ → Space d → Prop} (hb₁ : 0 < b₁) (hC : 0 ≤ C)
    (hocc : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun E (Metric.ball x u) (Metric.ball x u) 1 γ ℓ s₀ s₁ →
      u ≤ ‖γ s₀ - x‖ → u ≤ ‖γ s₁ - x‖ → ℓ s₁ - ℓ s₀ ≤ 1 → x ∈ γ '' Icc s₀ s₁ → R u x)
    {reg : Space d → Prop} {X : ℝ} (hX : 1 ≤ X) (hreg : ∀ x, reg x → RegPt φ gω (chg χ s) X⁻¹ X X x) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) {k : ℕ}
    (hk1 : C * (N + X) + Φ₁ X ≤ k) (hk2 : msh k ≤ X⁻¹) (hk3 : msh k ≤ ρ / 96) (hk4 : C * Real.exp (s * X - c₁ * X⁻¹ * k) ≤ X⁻¹)
    (hk5 : C * Real.exp (s * X - c₁ * X⁻¹ * k) < Real.exp (-(C * N)) * (ρ / 32) ^ b₁)
    {x g e p : Space d} {s₀ c Λ : ℝ} {α β : ℝ → Space d} (_h1 : 1 - 10 * ρ ≤ s₀) (h2 : s₀ ≤ 1 - 9 * ρ) (hg : ‖g‖ = s₀) (hα : ExtPath E reg x g s₀ ρ c X α) (hβ : LeadPath E reg e g p s₀ ρ Λ X β)
    {w₀ : ℝ} (hw : w₀ ≤ msh k / 800) : ∃ (τα τβ : ℝ) (γ : ℝ → Space d), Door E (R (msh k / 122)) g s₀ ρ X⁻¹ w₀ α β τα τβ γ := by
  have hm := msh_pos k
  have hX0 : 0 < X := by linarith
  have hXi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX
  have hXi0 : 0 < X⁻¹ := by positivity
  obtain ⟨τα, mα, rα, dα, fα⟩ := hα.stops (msh k / 2) (by positivity) (by linarith)
  obtain ⟨τβ, mβ, rβ, dβ, fβ⟩ := hβ.stops (msh k / 2) (by positivity) (by linarith)
  have ball2 : ∀ z : Space d, dist z g ≤ 1 → z ∈ Metric.closedBall (0 : Space d) 2 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z g]
  have hAB : ‖α τα - β τβ‖ ≤ msh k := by
    rw [← dist_eq_norm]; linarith [dist_triangle_right (α τα) (β τβ) g]
  -- the join
  have hj := hD.join X⁻¹ X X hXi0 hXi hX0.le k (by rwa [one_div, inv_inv]) (α τα) (ball2 _ (by linarith)) (β τβ) (ball2 _ (by linarith)) (hreg _ rα) (hreg _ rβ) hAB
  have hsub : Metric.ball (α τα) (5 * msh k) ⊆ Metric.closedBall g (ρ / 8) := fun z hz => by
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z (α τα) g]
  have hj' := (Tkt.intDist_anti hsub _ _).trans hj
  obtain ⟨Q, L, hQ, q0, q1, hL⟩ := Tkt.exists_geo_compact hE (isCompact_closedBall g (ρ / 8)) (hj'.trans_lt ENNReal.ofReal_lt_top)
  have hL0 := hQ.nonneg
  have hcost : L ≤ C * Real.exp (s * X - c₁ * X⁻¹ * k) := by
    by_contra hlt
    push Not at hlt
    rcases hL0.eq_or_lt with h0 | h0
    · have := mul_nonneg hC (Real.exp_pos (s * X - c₁ * X⁻¹ * k)).le
      linarith
    · rw [← hL] at hj'
      exact absurd hj' (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff h0).2 hlt))
  -- the path stays near `g`
  have hnear : ∀ τ ∈ Icc 0 L, dist (Q τ) g ≤ ρ / 16 := fun τ hτ => by
    have hq0 : dist (Q 0) g ≤ msh k / 2 := q0 ▸ dα
    have hin := hQ.mapsTo hτ
    rw [Metric.mem_closedBall] at hin
    have h3 := hD.low (Q 0) (ball2 _ (by linarith)) (Q τ) (ball2 _ (by linarith))
    have h4 := h3.trans (hQ.dist_le (left_mem_Icc.2 hL0) hτ)
    rw [zero_sub, abs_neg, abs_of_nonneg hτ.1, ENNReal.ofReal_le_ofReal_iff hτ.1] at h4
    have h5 : min ‖Q 0 - Q τ‖ 1 < ρ / 32 := by
      by_contra h6
      push Not at h6
      have h7 := Real.rpow_le_rpow (by positivity) h6 hb₁.le
      have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-(C * N))).le
      linarith [hτ.2]
    have h6 : ‖Q 0 - Q τ‖ < ρ / 32 := (min_lt_iff.1 h5).resolve_right (by linarith)
    rw [← dist_eq_norm, dist_comm] at h6
    linarith [dist_triangle (Q τ) (Q 0) g]
  obtain ⟨u1, u2⟩ := unit_time hQ
  have hmap : MapsTo (fun s : ℝ => L * s) (Icc 0 1) (Icc 0 L) := fun s hs => ⟨mul_nonneg hL0 hs.1, mul_le_of_le_one_right hL0 hs.2⟩
  -- heights at the two stops
  have high : ∀ τ ∈ Icc 0 τα, msh k / 40 ≤ ‖α τ‖ - s₀ := fun τ hτ => by
    linarith [fα τ hτ, (hα.height τ ⟨hτ.1, hτ.2.trans mα.2⟩).1]
  have low : ∀ τ ∈ Icc τβ 1, ‖β τ‖ - s₀ ≤ -(msh k / 120) := fun τ hτ => by
    linarith [fβ τ hτ, hβ.depth τ ⟨mβ.1.trans hτ.1, hτ.2⟩]
  refine ⟨τα, τβ, fun s => Q (L * s), ⟨mα, mβ, u1, by simp [q0], by simp [q1], ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [u2]; exact ENNReal.ofReal_le_ofReal (hcost.trans hk4)
  · exact hQ.mapsTo.comp hmap
  · intro τ hτ; linarith [high τ hτ]
  · intro τ hτ; linarith [low τ hτ]
  · intro τ hτ h3 h4
    have hτ' := hmap hτ
    have hz := hnear _ hτ'
    refine hocc (Q (L * τ)) (ball2 _ (by linarith)) (msh k / 122) (by positivity) (by linarith [msh_le_one k]) Q (fun s => s) 0 L (isRun_of_geo hE hQ (by rw [q0, q1]; exact hL.le) fun z hz' => ?_) ?_ ?_
      (by linarith) ⟨_, hτ', rfl⟩
    · rw [Metric.mem_ball] at hz'
      rw [Metric.mem_closedBall]
      linarith [dist_triangle z (Q (L * τ)) g]
    · rw [q0]
      linarith [high τα ⟨mα.1, le_rfl⟩, norm_sub_norm_le (α τα) (Q (L * τ))]
    · rw [q1, norm_sub_rev]
      linarith [low τβ ⟨le_rfl, mβ.2⟩, norm_sub_norm_le (Q (L * τ)) (β τβ)]

end ChargeContinuity.Q5b
