import ChargeContinuity.SkelSJoin2
import ChargeContinuity.SkelS1

/-!
# Derivations between the steps of Section 8, part 3: `StS10`

* `continuousOn_chg`: `q(t) = χ(t)/t` is continuous on `[a,b]`, from `StB7`(a).
* `exists_data`: `max(ᾱ(x), ᾱ(y)) < q(t)` gives rational data: `x`, `y` are regular with `(q₂, q₂ - q₁, 0, k₀)` for some rational `q₁ < q₂ < q(t)` and natural `k₀`.
* `stS10`: `StS10` from `StS4a`, `StS4b`, `StS5`, `StS6b`, `StS6c`, `StS8`, `StS10d` and `StB7`(a). There are countably many data `(q₁,q₂,k₀,r)`; for each, `StS4b` and `StS6c` hold almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

theorem continuousOn_chi {χ : ℝ → ℝ} (h : ∀ s t : ℝ, 0 < s → 0 < t → |χ t - χ s| ≤ √(2 * d) * |t - s|) : ContinuousOn χ (Ioi 0) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨√(2 * d), Real.sqrt_nonneg _⟩) fun t ht s hs => by rw [Real.dist_eq, Real.dist_eq]; exact h s t hs ht).continuousOn

theorem continuousOn_chg {χ : ℝ → ℝ} (h : ∀ s t : ℝ, 0 < s → 0 < t → |χ t - χ s| ≤ √(2 * d) * |t - s|) : ContinuousOn (chg χ) (Ioi 0) :=
  (continuousOn_chi h).div continuousOn_id fun t ht => (ne_of_gt ht : t ≠ 0)

/-- a point with `ᾱ(x) < q₁` is regular with the data `(q₂, q₂ - q₁, 0, k₀)` for all large `k₀` -/
theorem exists_reg {φ : PinDensity (Space d)} {g : Distr d} {x : Space d} {q₁ : ℝ} (h : upperThickness φ g x < (q₁ : EReal)) (q₂ : ℝ) : ∃ k₀ : ℕ, ∀ k₁ : ℕ, k₀ ≤ k₁ → RegPt φ g q₂ (q₂ - q₁) 0 k₁ x := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt h)
  refine ⟨max n 1, fun k₁ hk₁ k hk => ?_⟩
  have h1 : k₁ ≤ k := by exact_mod_cast hk
  have h2 : 0 < k := by omega
  have h3 : (0 : ℝ) < k * Real.log 2 := mul_pos (by exact_mod_cast h2) (Real.log_pos one_lt_two)
  have h4 := EReal.coe_lt_coe_iff.1 (hn k (by omega))
  rw [div_lt_iff₀ h3] at h4
  linarith

theorem exists_data {φ : PinDensity (Space d)} {g : Distr d} {x y : Space d} {q : ℝ} (h : max (upperThickness φ g x) (upperThickness φ g y) < (q : EReal)) :
    ∃ (q₁ q₂ : ℚ) (k₀ r : ℕ), (q₁ : ℝ) < q₂ ∧ (q₂ : ℝ) < q ∧ x ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r) ∧ y ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r) := by
  obtain ⟨q₁, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 h
  have h2' : ((q₁ : ℚ) : ℝ) < q := by exact_mod_cast h2
  obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn h2'
  have h1' : max (upperThickness φ g x) (upperThickness φ g y) < (((q₁ : ℚ) : ℝ) : EReal) := h1
  obtain ⟨k, hk⟩ := exists_reg (lt_of_le_of_lt (le_max_left _ _) h1') q₂
  obtain ⟨k', hk'⟩ := exists_reg (lt_of_le_of_lt (le_max_right _ _) h1') q₂
  obtain ⟨r, hr⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  refine ⟨q₁, q₂, max k k', r, h3, h4, ⟨?_, hk _ (le_max_left _ _)⟩, ⟨?_, hk' _ (le_max_right _ _)⟩⟩
  · simpa using (le_max_left _ _).trans hr
  · simpa using (le_max_right _ _).trans hr

variable [NeZero d]

/-- the property of the field which `StS10` uses for one datum `(q₁,q₂,k₀,r)`: `StS4b` for all large `j` and `StS6c` -/
def Dat10 (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (S : Set ℝ) (w : ℕ → Space d → ℝ) (φ : PinDensity (Space d)) (q₁ q₂ : ℝ) (k₀ r : ℕ) (g : Distr d) : Prop :=
  (∀ j : ℕ, (r : ℝ) ≤ 2 * (j + 1) →
    (∃ C : ℝ, ∀ s ∈ parI χ S q₂, ∀ x ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r), ∀ y ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r), Mloc D (w j) (Uj d j) g s x y ≤ ENNReal.ofReal C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ parI χ S q₂, ∀ s' ∈ parI χ S q₂, |s - s'| ≤ ρ → ∀ x ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r), ∀ y ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r),
      Mloc D (w j) (Uj d j) g s x y ≤ Mloc D (w j) (Uj d j) g s' x y + ENNReal.ofReal ε) ∧
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ parI χ S q₂, ∀ x ∈ Reg φ g q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r), ∃ y : Space d, ρ ≤ ‖y - x‖ ∧ D s g (x, y) ≤ ENNReal.ofReal ε

/-- **`StS10` from `StS4a`, `StS4b`, `StS5`, `StS6b`, `StS6c`, `StS8`, `StS10d` and `StB7`(a)** -/
theorem stS10 (hd : 2 ≤ d) (hB7 : NdB7 d) (h4 : StS4a d) (h4b : StS4b d) (h5 : StS5 d) (h6 : StS6b d) (h6c : StS6c d) (h8 : StS8 d) (h10 : StS10d d) : StS10 d := by
  intro K χ D hD a b ha hab hI Dhat hDhat φ hφ Ω _ P _ g hg
  set S := ratI a b with hSdef
  have hSc : S.Countable := ratI_countable a b
  have hS : S ⊆ Icc a b := ratI_subset a b
  have hSd : Icc a b ⊆ closure S := ratI_dense hab
  obtain ⟨p₁, hp₁⟩ := h4b K χ D a b hI φ hφ
  obtain ⟨p, w, C, hp, hw, hev⟩ := ae_simEvent hd h4 h5 h6 hD ha hab hI hSc hS p₁
  -- one property of the field which has probability one
  have key : ∀ᵐ ω ∂P, SimEvent S (Icc a b) (fun s => D s (g ω)) p w C ∧ ∀ (q₁ q₂ : ℚ) (k₀ r : ℕ), (q₁ : ℝ) < q₂ → Dat10 χ D S w φ q₁ q₂ k₀ r (g ω) := by
    refine ae_transfer hd K (Q := fun g => SimEvent S (Icc a b) (fun s => D s g) p w C ∧ ∀ (q₁ q₂ : ℚ) (k₀ r : ℕ), (q₁ : ℝ) < q₂ → Dat10 χ D S w φ q₁ q₂ k₀ r g) (fun {Ω _ P} N => ?_) hg
    refine (hev N).and (ae_all_iff.2 fun q₁ => ae_all_iff.2 fun q₂ => ae_all_iff.2 fun k₀ => ae_all_iff.2 fun r => ?_)
    by_cases hq : (q₁ : ℝ) < q₂
    · have h1 : ∀ᵐ ω ∂P, ∀ j : ℕ, (r : ℝ) ≤ 2 * (j + 1) → _ := ae_all_iff.2 fun j => by
        by_cases hj : (r : ℝ) ≤ 2 * (j + 1)
        · exact (hp₁ p hp _ _ _ _ (hw j) 0 r (Metric.closedBall_subset_closedBall hj) q₂ (q₂ - q₁) 0 k₀ (sub_pos.2 hq) S hSc hS N).mono fun ω h _ => h
        · exact .of_forall fun ω h => absurd h hj
      filter_upwards [h1, h6c K χ D hD a b ha hab hI S hSc hS φ hφ q₂ (q₂ - q₁) 0 k₀ r (sub_pos.2 hq) N] with ω a1 a2 _
      exact ⟨a1, a2⟩
    · exact .of_forall fun ω h => absurd h hq
  have hmod : ∀ᵐ ω ∂P, ∀ s ∈ S, Dhat (g ω) s = D s (g ω) := (ae_ball_iff hSc).2 fun s hs => hDhat.modification P g hg s (hS hs)
  filter_upwards [key, hmod, hDhat.continuous P g hg] with ω ⟨hE, hdat⟩ hm hc t ht x y hxy
  obtain ⟨Eh, e1, e2, e3⟩ := h8 S (Icc a b) _ p w C hE hS hSd
  -- the given modification is the family of limits
  have heq : ∀ t ∈ Icc a b, Dhat (g ω) t = Eh t := fun t ht => by
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (hSd ht)
    have a1 := (ST.lscConverges_iff _ _).1 (hc u t (fun n => hS (hu n)) ht hl)
    have a2 := (ST.lscConverges_iff _ _).1 (e2 t ht u hu hl)
    exact tendsto_nhds_unique (a1.congr fun n => hm _ (hu n)) a2
  obtain ⟨q₁, q₂, k₀, r, b1, b2, b3, b4⟩ := exists_data hxy
  obtain ⟨c1, c2⟩ := hdat q₁ q₂ k₀ r b1
  have ht0 : 0 < t := ha.trans_le ht.1
  -- near `t` the charge is larger than `q₂`
  have hnear : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ S, |s - t| < η → s ∈ parI χ S q₂ := by
    have h1 : ∀ᶠ s in 𝓝 t, (q₂ : ℝ) < chg χ s := ((continuousOn_chg (hB7 K χ D hD).1).continuousAt (Ioi_mem_nhds ht0)).eventually_const_lt b2
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨η, hη, fun s hs hst => ⟨hs, (h2 (by rwa [Real.dist_eq])).le⟩⟩
  obtain ⟨f1, f2⟩ := h10 S (Icc a b) (fun s => D s (g ω)) Eh p w C hE hS hSd e2 (Reg φ (g ω) q₂ (q₂ - q₁) 0 k₀ (Metric.closedBall 0 r)) r (parI χ S q₂) (fun z hz => hz.1) (fun s hs => hs.1) c1 c2 t ht hnear x b3 y b4
  rw [heq t ht]
  exact ⟨f1, f2.congr (fun s hs => by rw [heq s hs]) (by rw [heq t ht])⟩

end ChargeContinuity.SkelS
