import SubcriticalLimit.A06Main
import SubcriticalLimit.A07Main
import SubcriticalLimit.SkelT1
import NonposCharge.Proofs.S10SysA

/-!
# The cost of a link (gluing in the proof of Theorem A)

The link chain of `StA06` has at most `C₆ (2^d)^J` edges, all paid by one configuration `(m, z)`, `J = Jd m z`. By `A07Main` (`A07.ae_good_edge_er`) each edge costs at most `A e^{-ζV + ζr + ζ(r - J)}` in its own box, and this
box lies in `cbox x (4e^{-n})`. With `J ≤ r`, `c₋ ≤ ζ ≤ c` and `V ≥ 0` the sum is at most `A e^{-c₋V + C(1 + r)}`, `C = C₆ + d + 2|c|`.

* `chain_le`: the triangle inequality along a chain of edges.
* `cost_le`: the numbers.
* `of_A06`: `StA06 d → StA08 d`.
* `main`: `StA08 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open HigherDimLFPP.DGZ (latPt cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace SubcriticalLimit.A08

variable {d : ℕ}

/-- **The triangle inequality along a chain**; each edge is measured in its own set `W e ⊆ U`. -/
theorem chain_le (M : ExtMetric (Space d)) {U : Set (Space d)} {W : Edge d → Set (Space d)} {t : ℝ≥0∞} : ∀ (L : List (Edge d)) {p q : Space d}, p ∈ U → IsChainFrom L p q →
    (∀ e ∈ L, W e ⊆ U ∧ intDist M (W e) e.src e.tgt ≤ t) → (∀ e ∈ L, e.tgt ∈ U) → intDist M U p q ≤ L.length * t
  | [], p, q, hp, h, _, _ => by
    obtain rfl : p = q := h
    exact (LQGMetric.MetricGeometry.internalEDist_self (mem_image_of_mem M.pt hp)).trans_le zero_le
  | e :: L, p, q, _, h, hW, hU => by
    obtain ⟨rfl, h2⟩ := h
    have h3 := chain_le M L (hU e List.mem_cons_self) h2 (fun e' he' => hW e' (List.mem_cons_of_mem _ he')) fun e' he' => hU e' (List.mem_cons_of_mem _ he')
    obtain ⟨h4, h5⟩ := hW e List.mem_cons_self
    refine (Proofs.intDist_tri M U _ e.tgt _).trans ((add_le_add ((Proofs.intDist_anti M h4 _ _).trans h5) h3).trans_eq ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **The numbers.** -/
theorem cost_le {C₆ cm ζ zc A V r N : ℝ} {J : ℕ} (hA : 0 ≤ A) (hC : 0 < C₆) (hcm : cm ≤ ζ) (hζ : 0 ≤ ζ) (hz : ζ ≤ zc) (hV : 0 ≤ V) (hJ : (J : ℝ) ≤ r)
    (hN : N ≤ C₆ * (2 ^ d) ^ J) : N * (A * Real.exp (-(ζ * V) + ζ * r + ζ * (r - J))) ≤ A * Real.exp (-(cm * V) + (C₆ + d + 2 * zc) * (1 + r)) := by
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  have hr : 0 ≤ r := hJ0.trans hJ
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : ((2 : ℝ) ^ d) ^ J ≤ Real.exp (d * J) := by
    rw [← pow_mul, show (d : ℝ) * J = ((d * J : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two h2 _
  have h4 : N ≤ Real.exp (C₆ + d * J) := by
    rw [Real.exp_add]
    exact hN.trans (mul_le_mul (by linarith [Real.add_one_le_exp C₆]) h3 (by positivity) (Real.exp_pos _).le)
  calc _ ≤ Real.exp (C₆ + d * J) * (A * Real.exp (-(ζ * V) + ζ * r + ζ * (r - J))) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hA (Real.exp_pos _).le)
    _ = A * Real.exp ((C₆ + d * J) + (-(ζ * V) + ζ * r + ζ * (r - J))) := by rw [Real.exp_add (C₆ + d * J)]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
      have h5 := mul_le_mul_of_nonneg_right hcm hV
      have h6 := mul_le_mul_of_nonneg_left hJ hd0
      have h7 := mul_le_mul_of_nonneg_right hz hr
      have h8 := mul_nonneg hζ hJ0
      have h9 := mul_nonneg hC.le hr
      linarith

variable [NeZero d]

theorem of_A06 (hd : 3 ≤ d) (h6 : StA06 d) : StA08 d := by
  obtain ⟨C₆, hC₆, h6⟩ := h6
  refine ⟨C₆ + d + 2 * |zetaC d|, by positivity, fun K Ω _ P S Λ D hD cm _ hΛ A hA => ?_⟩
  filter_upwards [A07.ae_good_edge_er hd S hD A] with ω h7 ζ hζ n n' x x' p p' r r' hl hp hp' hr hr' hE hE' ho ho' hV hV'
  obtain ⟨m, y, hm, L, hL, hlen, hedge⟩ := h6 S D Λ A ω n n' x x' p p' hl (exists_jok_of_er_lt_top (hE.trans_lt ENNReal.ofReal_lt_top))
    (exists_jok_of_er_lt_top (hE'.trans_lt ENNReal.ofReal_lt_top)) hp hp'
  -- the paying configuration
  obtain ⟨s, hs, hEs, hos, hVs, hnm, hle⟩ : ∃ s : ℝ, 0 ≤ s ∧ Er S D Λ A m (near m y) ω ≤ ENNReal.ofReal s ∧ OscLe S m (near m y) s ω ∧ 0 ≤ Mx.V S m (near m y) ω ∧ n ≤ m ∧
      A * Real.exp (-(cm * Mx.V S m (near m y) ω) + (C₆ + d + 2 * |zetaC d|) * (1 + s)) ≤
        A * (Real.exp (-(cm * Mx.V S n (near n x) ω) + (C₆ + d + 2 * |zetaC d|) * (1 + r)) + Real.exp (-(cm * Mx.V S n' (near n' x') ω) + (C₆ + d + 2 * |zetaC d|) * (1 + r'))) := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, hr, hE, ho, hV, le_rfl, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hA⟩
    · refine ⟨r', hr', hE', ho', hV', ?_, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hA⟩
      rcases hl with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hJ := (of_er_le hEs hs).2.1
  have hexp : Real.exp (-(m : ℝ)) ≤ Real.exp (-n) := Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hnm))
  have hbox : ∀ e ∈ L, cbox e.src (2 * msh e.l) ⊆ cbox x (4 * Real.exp (-n)) := fun e he w hw i => by
    obtain ⟨-, -, h1, -, -, h2⟩ := hedge e he
    linarith [hw i, h2 i, abs_sub_le (w i) (e.src i) (x i), A07.two_msh_le h1]
  have hen := Real.exp_pos (-(n : ℝ))
  obtain ⟨-, -, -, hpx⟩ := hp
  have hpU : p ∈ cbox x (4 * Real.exp (-n)) := fun i => (hpx i).trans (by linarith)
  have hcost : ∀ e ∈ L, intDist (D ζ (S.Hfine ω)).toExtMetric (cbox e.src (2 * msh e.l)) e.src e.tgt ≤
      ENNReal.ofReal (A * Real.exp (-(ζ * Mx.V S m (near m y) ω) + ζ * s + ζ * (s - Jd S D Λ A m (near m y) ω))) := fun e he => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hedge e he
    exact h7 ζ hζ m (near m y) s s hs hEs hos e.l h3 h4 e.v h2 h5 e.v' h1
  have htgt : ∀ e ∈ L, e.tgt ∈ cbox x (4 * Real.exp (-n)) := fun e he =>
    hbox e he (Proofs.Sys.mem_of_intDist_lt ((hcost e he).trans_lt ENNReal.ofReal_lt_top)).2
  refine (chain_le _ L hpU hL (fun e he => ⟨hbox e he, hcost e he⟩) htgt).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hz := hD.subset hζ
  exact ENNReal.ofReal_le_ofReal ((cost_le hA hC₆ (hΛ ζ hζ) hz.1.le (hz.2.trans (le_abs_self _)) hVs hJ hlen).trans hle)

/-- **`StA08`, cost of a link.** -/
theorem main (hd : 3 ≤ d) : StA08 d := of_A06 hd (A06.main hd)

end SubcriticalLimit.A08
