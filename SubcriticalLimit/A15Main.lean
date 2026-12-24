import SubcriticalLimit.A15Num

/-!
# The family modulus

The logarithmic modulus for a countable family of parameters at the same time, with a bound linear in the edge quantile `A`. With one parameter it gives (1.2); for all rational parameters near `c` it takes the place of (9.2).

`main_of`: the statement `Skel.StA15 d` from the statements of `StA08`, `StA10`, `StA12`.

Order of the constants: `η ∈ (2qθ, c₋)`; `κ`, `B` from `exists_exponent` with the constant `C` of `StA08`; `a`, `C₁`, `m₁`, `F` from `StA12` (with `ε/2`); `N₀` from `StA10` (with `ε/2`, the box `R + 1`);
then `m₀ = max m₁ N₀` and `C₀ = 6 e^B C₁`. None of them sees `Λ`, `D`, `A`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open SubcriticalLimit.Skel
open scoped ENNReal

namespace SubcriticalLimit.A15

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- one term `e^{-η V_n(x)}` of the sums of `StA12` -/
def g (S : Setup K P) (η : ℝ) (ω : Ω) (x : Space d) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(η * Mx.V S n x ω)))

/-- What the events of `StA10` and `StA12` give at one scale `n` and one point `x` -/
structure Nice (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A κ : ℝ) (ω : Ω) (n : ℕ) (x : Space d) : Prop where
  pos : 0 ≤ Mx.V S n (near n x) ω
  er : Er S D Λ A n (near n x) ω ≤ ENNReal.ofReal (κ * Mx.V S n (near n x) ω)
  osc : OscLe S n (near n x) (Mx.V S n (near n x) ω ^ (3 / 4 : ℝ)) ω

variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A κ : ℝ} {ω : Ω}

theorem Nice.jok {n : ℕ} {x : Space d} (h : Nice S D Λ A κ ω n x) : ∃ j, Jok S D Λ A n (near n x) j ω :=
  exists_jok_of_er_lt_top (h.er.trans_lt ENNReal.ofReal_lt_top)

/-- `V_n(x) ≤ V_n(z_n(x)) + V_n(z_n(x))^{3/4}` -/
theorem Nice.height {n : ℕ} {x : Space d} (h : Nice S D Λ A κ ω n x) : Mx.V S n x ω ≤ Mx.V S n (near n x) ω + Mx.V S n (near n x) ω ^ (3 / 4 : ℝ) := by
  have h1 := h.osc x fun i => by
    rw [abs_sub_comm]
    have := near_mem_cbox n x i
    have := Real.exp_pos (-(n : ℝ))
    linarith
  have h2 := (abs_le.1 h1).1
  simp only [Mx.V] at h2 ⊢
  linarith

omit [NeZero d] in
/-- The two chains and the link, summed: a deterministic step. `L` is the bound of a link at `ζ`, `T` the bound of the two sums. -/
theorem chain_sum {M : LSCMetric (Space d)} {x y : Space d} {m : ℕ} (hxy : y ∈ cbox x (Real.exp (-m))) {v w : ℕ → Space d} {f h : ℕ → ℝ≥0∞} {L T : ℝ≥0∞}
    (hv : ∀ n, m ≤ n → v n ∈ cbox x (Real.exp (-n) / 100)) (hw : ∀ n, m ≤ n → w n ∈ cbox y (Real.exp (-n) / 100))
    (h1 : ∀ n, m ≤ n → intDist M.toExtMetric (cbox x (4 * Real.exp (-n))) (v n) (v (n + 1)) ≤ L * (f n + f (n + 1)))
    (h2 : ∀ n, m ≤ n → intDist M.toExtMetric (cbox y (4 * Real.exp (-n))) (w n) (w (n + 1)) ≤ L * (h n + h (n + 1)))
    (h3 : intDist M.toExtMetric (cbox x (4 * Real.exp (-m))) (v m) (w m) ≤ L * (f m + h m))
    (hf : ∑' n, f (n + m) ≤ T) (hh : ∑' n, h (n + m) ≤ T) :
    intDist M.toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ L * (6 * T) := by
  have he := Real.exp_pos (-(m : ℝ))
  have hb : ∀ n, m ≤ n → Real.exp (-(n : ℝ)) ≤ Real.exp (-(m : ℝ)) := fun n hn => Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hn))
  have hx0 : x ∈ cbox x 0 := fun i => by simp
  have key : ∀ f : ℕ → ℝ≥0∞, ∑' n, f (n + m) ≤ T → f m ≤ T ∧ ∑' n, L * (f (n + m) + f (n + m + 1)) ≤ L * (2 * T) := fun f hf => by
    refine ⟨?_, ?_⟩
    · have := (ENNReal.le_tsum (f := fun n => f (n + m)) 0).trans hf
      simpa using this
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, two_mul]
      gcongr
      refine le_trans ?_ hf
      have := ENNReal.tsum_comp_le_tsum_of_injective (Nat.succ_injective) (fun n => f (n + m))
      refine le_trans (le_of_eq (tsum_congr fun n => ?_)) this
      rw [Nat.succ_eq_add_one, add_right_comm]
  refine (A13.two_chains_cbox M (tendsto_rep hv) (tendsto_rep hw)
    (fun n hn => (Proofs.intDist_anti _ (cbox_subset hx0 (by linarith [hb n hn])) _ _).trans (h1 n hn))
    (fun n hn => (Proofs.intDist_anti _ (cbox_subset hxy (by linarith [hb n hn])) _ _).trans (h2 n hn))
    ((Proofs.intDist_anti _ (cbox_subset hx0 (by linarith)) _ _).trans h3)).trans ?_
  calc _ ≤ L * (2 * T) + L * (T + T) + L * (2 * T) := by
        gcongr
        exacts [(key f hf).2, (key f hf).1, (key h hh).1, (key h hh).2]
    _ = L * (6 * T) := by ring

/-- **`StA15` from `StA08`, `StA10`, `StA12`.** -/
theorem main_of (hd : 3 ≤ d) (h8 : StA08 d) (h10 : StA10 d) (h12 : StA12 d) : StA15 d := by
  intro K
  obtain ⟨C, hC, h8⟩ := h8
  obtain ⟨p₀, hp₀, h10⟩ := h10 K
  refine ⟨p₀, hp₀, ?_⟩
  intro Ω _ P S R cm θ ε hcm hθ hθc hε
  have hq : 0 < 2 * Mx.qd d := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    unfold Mx.qd; positivity
  obtain ⟨η, hη1, hη2⟩ := exists_between ((lt_div_iff₀ hq).1 hθc)
  have hη : 0 < η := (mul_pos hθ hq).trans hη1
  obtain ⟨κ, B, hκ, hB⟩ := exists_exponent hη hη2 hC
  obtain ⟨a, C₁, m₁, F, ha, hC₁, hm₁, hF, hPF, hFω⟩ := h12 K S R η θ (ε / 2) hη hθ ((lt_div_iff₀ hq).2 hη1) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := h10 S (R + 1) κ a (ε / 2) hκ ha (half_pos hε)
  refine ⟨max m₁ N₀, 6 * Real.exp B * C₁, hm₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro Λ D hD hΛ A hA hpE
  have hbad := hN₀ Λ D hD A hpE
  have hlink := h8 K S Λ D hD cm hcm hΛ A hA.le
  set b₁ : Set Ω := {ω | ∃ n : ℕ, N₀ ≤ n ∧ ∃ z ∈ Mx.mesh 1 n (cbox 0 (R + 1)), a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < Er S D Λ A n z ω} with hb₁
  rw [ae_iff] at hlink
  set b₂ : Set Ω := {ω | ¬ _} with hb₂
  refine ⟨(toMeasurable P (Fᶜ ∪ b₁ ∪ b₂))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    calc P (Fᶜ ∪ b₁ ∪ b₂) ≤ P Fᶜ + P b₁ + P b₂ := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) + 0 := add_le_add (add_le_add hPF hbad) hlink.le
      _ = ENNReal.ofReal ε := by rw [add_zero, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  intro ω hω ζ hζ m hm x hx y hy hxy
  have hω' : ω ∉ Fᶜ ∪ b₁ ∪ b₂ := fun h => hω (subset_toMeasurable _ _ h)
  simp only [mem_union, not_or] at hω'
  obtain ⟨⟨hωF, hω1⟩, hω2⟩ := hω'
  have hωF : ω ∈ F := not_not.1 hωF
  have hlink := not_not.1 hω2 ζ hζ
  have hm₁' : ∀ n, m ≤ n → m₁ ≤ n := fun n hn => (le_max_left _ _).trans (hm.trans hn)
  -- the configurations at the points of the box
  have nice : ∀ u ∈ cbox (0 : Space d) R, ∀ n, m ≤ n → Nice S D Λ A κ ω n u := fun u hu n hn => by
    have hz := near_mem_mesh n hu
    obtain ⟨h1, h2⟩ := (hFω ω hωF n (hm₁' n hn)).2 _ hz
    refine ⟨(mul_nonneg ha.le (Real.log_natCast_nonneg n)).trans h2, not_lt.1 fun h => hω1 ?_, h1⟩
    exact ⟨n, (le_max_right _ _).trans (hm.trans hn), _, hz, h2, h⟩
  -- the cost of a link
  have link : ∀ (n n' : ℕ) (u u' p p' : Space d), m ≤ n → m ≤ n' → u ∈ cbox (0 : Space d) R → u' ∈ cbox (0 : Space d) R → IsLink n n' u u' →
      IsRep S D Λ A n u ω p → IsRep S D Λ A n' u' ω p' →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox u (4 * Real.exp (-n))) p p' ≤ ENNReal.ofReal (A * Real.exp B) * (g S η ω u n + g S η ω u' n') := by
    intro n n' u u' p p' hn hn' hu hu' hl hp hp'
    have N := nice u hu n hn
    have N' := nice u' hu' n' hn'
    have r1 := Real.rpow_nonneg N.pos (3 / 4)
    have r1' := Real.rpow_nonneg N'.pos (3 / 4)
    have r2 := mul_nonneg hκ.le N.pos
    have r2' := mul_nonneg hκ.le N'.pos
    refine (hlink n n' u u' p p' (κ * Mx.V S n (near n u) ω + Mx.V S n (near n u) ω ^ (3 / 4 : ℝ))
      (κ * Mx.V S n' (near n' u') ω + Mx.V S n' (near n' u') ω ^ (3 / 4 : ℝ)) hl hp hp' (add_nonneg r2 r1) (add_nonneg r2' r1')
      (N.er.trans (ENNReal.ofReal_le_ofReal (by linarith))) (N'.er.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      (fun w hw => (N.osc w hw).trans (by linarith)) (fun w hw => (N'.osc w hw).trans (by linarith)) N.pos N'.pos).trans ?_
    rw [g, g, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_add (Real.exp B), ← Real.exp_add, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_exp.2 (hB _ _ N.pos N.height)) (Real.exp_le_exp.2 (hB _ _ N'.pos N'.height))) hA.le)
  -- one representative for each scale
  have reps : ∀ u ∈ cbox (0 : Space d) R, ∃ v : ℕ → Space d, ∀ n, m ≤ n → IsRep S D Λ A n u ω (v n) := fun u hu => by
    have : ∀ n, ∃ p, m ≤ n → IsRep S D Λ A n u ω p := fun n => by
      by_cases hn : m ≤ n
      · exact (exists_rep hd (nice u hu n hn).jok).imp fun p hp _ => hp
      · exact ⟨0, fun h => absurd h hn⟩
    exact ⟨fun n => (this n).choose, fun n => (this n).choose_spec⟩
  obtain ⟨v, hv⟩ := reps x hx
  obtain ⟨w, hw⟩ := reps y hy
  have near' : ∀ {n : ℕ} {u p : Space d}, IsRep S D Λ A n u ω p → p ∈ cbox u (Real.exp (-n) / 100) := fun h => by
    obtain ⟨_, _, _, h⟩ := h; exact h
  have hsum := (hFω ω hωF m (hm₁' m le_rfl)).1
  refine (chain_sum (M := D ζ (S.Hfine ω)) (L := ENNReal.ofReal (A * Real.exp B)) (T := ENNReal.ofReal (C₁ * (m : ℝ) ^ (-θ))) (f := g S η ω x) (h := g S η ω y) hxy
    (fun n hn => near' (hv n hn)) (fun n hn => near' (hw n hn))
    (fun n hn => link n (n + 1) x x _ _ hn (hn.trans n.le_succ) hx hx (Or.inl ⟨rfl, rfl⟩) (hv n hn) (hv _ (hn.trans n.le_succ)))
    (fun n hn => link n (n + 1) y y _ _ hn (hn.trans n.le_succ) hy hy (Or.inl ⟨rfl, rfl⟩) (hw n hn) (hw _ (hn.trans n.le_succ)))
    (link m m x y _ _ le_rfl le_rfl hx hy (Or.inr ⟨rfl, hxy⟩) (hv m le_rfl) (hw m le_rfl)) (hsum x hx) (hsum y hy)).trans (le_of_eq ?_)
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end SubcriticalLimit.A15
