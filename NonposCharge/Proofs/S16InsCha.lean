import NonposCharge.Proofs.S16InsSup
import NonposCharge.Proofs.S06MomPro

/-!
# Proposition 16.20 (`prop:insert`), Steps 1 and 2: the chain at an inserted point

`chainBd` is the random variable `Σ_x^{p'}` of the text. In place of the independence of `S_{j₀}` and `S'` we use `e^{a+b} ≤ e^{5a/4} + e^{5b}`; this costs only a
smaller exponent `p'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Ins

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The radius `P(j) 2^{-j}`. -/
def rd (p : Polynomial ℝ) (j : ℕ) : ℝ := p.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))

/-- The sum of the bounds for the pieces of the chain, for one outcome. -/
def chainS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (p : Polynomial ℝ) (ξ G κ : ℝ) (m n : ℕ) (t : ℝ) (w : Space d) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc m n, G * (2 : ℝ) ^ (-κ * (j : ℝ)) * Real.exp (ξ * locSup S (rd p j) 0 j w ω) +
    G * (2 : ℝ) ^ (-κ * (n : ℝ)) * Real.exp (ξ * locSup S (rd p n) 0 n w ω + ξ * locSup S (rd p n) n t w ω)

/-- The bound for `chainS ^ u`, a series over all levels. -/
def chainBd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (p : Polynomial ℝ) (ξ G κ u : ℝ) (n : ℕ) (t : ℝ) (w : Space d) (ω : Ω) : ℝ≥0∞ :=
  (∑' j : ℕ, ENNReal.ofReal ((G * (2 : ℝ) ^ (-κ * (j : ℝ))) ^ u) * ENNReal.ofReal (Real.exp (u * ξ * locSup S (rd p j) 0 j w ω))) +
    ENNReal.ofReal ((G * (2 : ℝ) ^ (-κ * (n : ℝ))) ^ u) *
      (ENNReal.ofReal (Real.exp (5 / 4 * (u * ξ) * locSup S (rd p n) 0 n w ω)) + ENNReal.ofReal (Real.exp (5 * (u * ξ) * locSup S (rd p n) n t w ω)))

theorem exp_add_le (a b : ℝ) : Real.exp (a + b) ≤ Real.exp (5 / 4 * a) + Real.exp (5 * b) := by
  rcases le_total (5 * b) (5 / 4 * a) with h | h
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem le_chainBd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (p : Polynomial ℝ) {ξ G κ u : ℝ} (hG : 0 ≤ G) (hu : 0 < u) (hu1 : u ≤ 1)
    (m n : ℕ) (t : ℝ) (w : Space d) (ω : Ω) : ENNReal.ofReal (chainS S p ξ G κ m n t w ω) ^ u ≤ chainBd S p ξ G κ u n t w ω := by
  have key : ∀ a x : ℝ, 0 ≤ a → ENNReal.ofReal (a * Real.exp x) ^ u = ENNReal.ofReal (a ^ u) * ENNReal.ofReal (Real.exp (u * x)) := fun a x ha => by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hu.le, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow ha (Real.exp_pos _).le, ← Real.exp_mul,
      mul_comm x u]
  unfold chainS chainBd
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine (ENNReal.rpow_add_le_add_rpow _ _ hu.le hu1).trans (add_le_add ?_ ?_)
  · refine (S06Mom.sum_rpow_le hu hu1 _ _).trans ((Finset.sum_le_sum fun j _ => le_of_eq ?_).trans (ENNReal.sum_le_tsum (Finset.Icc m n)))
    rw [key _ _ (by positivity), mul_assoc u ξ]
  · rw [key _ _ (by positivity)]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := exp_add_le (u * ξ * locSup S (rd p n) 0 n w ω) (u * ξ * locSup S (rd p n) n t w ω)
    have e1 : u * (ξ * locSup S (rd p n) 0 n w ω + ξ * locSup S (rd p n) n t w ω) = u * ξ * locSup S (rd p n) 0 n w ω + u * ξ * locSup S (rd p n) n t w ω := by ring
    rw [e1, mul_assoc (5 / 4), mul_assoc 5]
    exact h

/-- `E Σ_x^{u} ≤ C`, uniformly in `x` and `t`: here the exponent `θ = ξ(q+𝖻) > 0` is used, with `κ = ¾θ` and `u ξ² ≤ ½θ`. -/
theorem chainBd_moment (K : NoiseKernel d) (p : Polynomial ℝ) (hp : ∀ j : ℕ, 1 ≤ p.eval (j : ℝ)) {ξ θ G u : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ) (hG : 0 < G)
    (hu : 0 < u) (huθ : u * ξ ^ 2 ≤ θ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (w : Space d),
      AEMeasurable (chainBd S p ξ G (3 / 4 * θ) u ⌊t⌋₊ t w) P ∧ ∫⁻ ω, chainBd S p ξ G (3 / 4 * θ) u ⌊t⌋₊ t w ω ∂P ≤ ENNReal.ofReal C := by
  have huξ : 0 < u * ξ := by positivity
  have hε : 0 < u * θ / 16 := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := locSup_moment K p hp huξ hε
  obtain ⟨C₂, hC₂, h2⟩ := locSup_moment K p hp (by positivity : 0 < 5 / 4 * (u * ξ)) hε
  obtain ⟨C₃, hC₃, h3⟩ := locSup_fine_moment K p hp (by positivity : 0 < 5 * (u * ξ)) hε
  have hsq : (u * ξ) ^ 2 ≤ u * θ / 2 := by nlinarith [mul_le_mul_of_nonneg_left huθ hu.le]
  set r : ℝ := (2 : ℝ) ^ (-(u * θ / 4)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [mul_pos hu hθ])
  have hGu : 0 < G ^ u := Real.rpow_pos_of_pos hG _
  have hs := (summable_geometric_of_lt_one hr0.le hr1).mul_left (G ^ u * C₁)
  -- one term
  have key : ∀ (j : ℕ) (C e : ℝ), 0 < C → e ≤ u * θ / 2 → ∀ I : ℝ≥0∞, I ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (e * (j : ℝ))) →
      ENNReal.ofReal ((G * (2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ))) ^ u) * I ≤ ENNReal.ofReal (G ^ u * C * r ^ j) := fun j C e hC he I hI => by
    refine (mul_le_mul' le_rfl hI).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ) * u) * (2 : ℝ) ^ (e * (j : ℝ)) ≤ r ^ j := by
      rw [← Real.rpow_add two_pos, hr, ← Real.rpow_mul_natCast two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := mul_le_mul_of_nonneg_right he (j.cast_nonneg (α := ℝ))
      linarith
    rw [Real.mul_rpow hG.le (by positivity), ← Real.rpow_mul two_pos.le]
    calc _ = G ^ u * C * ((2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ) * u) * (2 : ℝ) ^ (e * (j : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨G ^ u * C₁ * (1 - r)⁻¹ + (G ^ u * C₂ + G ^ u * C₃), by have := inv_pos.2 (sub_pos.2 hr1); positivity, fun {Ω _ P} S t w => ?_⟩
  set n := ⌊t⌋₊ with hn
  have hnt : (n : ℝ) ≤ t := by exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ t)
  have htn : (t : ℝ) ≤ n + 1 := by exact_mod_cast (Nat.lt_floor_add_one t).le
  have m1 : ∀ j : ℕ, AEMeasurable (fun ω => ENNReal.ofReal ((G * (2 : ℝ) ^ (-(3 / 4 * θ) * (j : ℝ))) ^ u) *
      ENNReal.ofReal (Real.exp (u * ξ * locSup S (rd p j) 0 j w ω))) P := fun j => (h1 S w j).1.const_mul _
  have m2 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (5 / 4 * (u * ξ) * locSup S (rd p n) 0 n w ω))) P := (h2 S w n).1
  have m3 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (5 * (u * ξ) * locSup S (rd p n) n t w ω))) P := (h3 S w n t hnt htn).1
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
  unfold chainBd
  refine ⟨(AEMeasurable.tsum m1).add ((m2.add m3).const_mul _), ?_⟩
  rw [lintegral_add_left' (AEMeasurable.tsum m1), lintegral_tsum m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' m2, mul_add,
    ENNReal.ofReal_add (by have := inv_pos.2 (sub_pos.2 hr1); positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · refine (ENNReal.tsum_le_tsum fun j => ?_).trans_eq
      ((ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs).symm.trans (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact key j C₁ _ hC₁ (by nlinarith) _ (h1 S w j).2
  · refine (key n C₂ _ hC₂ (by nlinarith) _ (h2 S w n).2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right (by positivity) hrn
  · refine (key n C₃ _ hC₃ (by nlinarith) _ (h3 S w n t hnt htn).2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right (by positivity) hrn

/-- Step 2 for one outcome: the chain `Q` of Proposition 16.19 from `p m` to `w`, in a field `f ≤ H_t - 𝖻 C_t(·,w)`. `B` is the profile, `a = 𝔅_t`. -/
theorem end_le {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {t : ℝ≥0} {ω : Ω} {U : Set (Space d)} {w : Space d}
    {m : ℕ} (hm : m ≤ ⌊t⌋₊) (split : ∀ j : ℕ, (j : ℝ≥0) ≤ t → ∀ z, S.H 0 t z ω = S.H 0 j z ω + S.H j t z ω) {P₀ P₁ p : Polynomial ℝ}
    (hP₀ : ∀ j : ℕ, 0 ≤ P₀.eval (j : ℝ)) (hrd : ∀ j : ℕ, cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ Metric.closedBall w (rd p j))
    {B : ℝ≥0 → ℝ} {Q : ℕ → ℝ → Space d} {q : ℕ → Space d} (hqw : q (⌊t⌋₊ + 1) = w)
    (hQ : ∀ j : ℕ, m ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (q j) (q (j + 1)) ∧
      MapsTo (Q j) (Icc 0 1) (cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) ∧
      cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ U ∧
      (j < ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤ ENNReal.ofReal (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j))) ∧
      (j = ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤ ENNReal.ofReal (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) *
        (B (t - j) + Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))))))))
    {f : Space d → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b) (hfw : ∀ z, f z ≤ S.H 0 t z ω - b * S.bandCov 0 t z w) {L : ℕ → ℝ}
    (ins : ∀ j : ℕ, j ≤ ⌊t⌋₊ → ∀ z ∈ cbox w (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))), j * Real.log 2 - L j ≤ S.bandCov 0 t z w)
    {G κ a : ℝ} (hG : 0 ≤ G) (ha : 0 ≤ a)
    (h1 : ∀ j : ℕ, j ≤ ⌊t⌋₊ → Real.exp (-(ξ * b * (j * Real.log 2 - L j))) * (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j)) ≤ a * (G * (2 : ℝ) ^ (-κ * (j : ℝ))))
    (h2 : Real.exp (-(ξ * b * (⌊t⌋₊ * Real.log 2 - L ⌊t⌋₊))) * (P₁.eval (⌊t⌋₊ : ℝ) * (2 : ℝ) ^ (-(⌊t⌋₊ : ℝ))) ≤ a * (G * (2 : ℝ) ^ (-κ * (⌊t⌋₊ : ℝ)))) :
    weightedDistanceIn ξ f U (q m) w ≤ ENNReal.ofReal (chainS S p ξ G κ m ⌊t⌋₊ t w ω * a) := by
  set n := ⌊t⌋₊ with hn
  have hcast : ∀ j : ℕ, j ≤ n → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  -- the change of the field on the piece `j`
  have hch : ∀ j, m ≤ j → j ≤ n → ∀ c : ℝ, weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤ ENNReal.ofReal c →
      weightedDistanceIn ξ f U (q j) (q (j + 1)) ≤ ENNReal.ofReal (Real.exp (ξ * locSup S (rd p j) 0 j w ω) * (Real.exp (-(ξ * b * (j * Real.log 2 - L j))) * c)) :=
    fun j hj hjn c hc => by
      obtain ⟨k1, k2, k3, -, -⟩ := hQ j hj hjn
      have h4 := S06Tam.joined_change hξ (f := f) (b := locSup S (rd p j) 0 j w ω - b * (j * Real.log 2 - L j)) ⟨Q j, k1, k2, hc⟩ fun z hz => by
        have h5 := le_locSup S (s := 0) (t := j) j.cast_nonneg (hrd j hz) ω
        have h6 := mul_le_mul_of_nonneg_left (ins j hjn z hz) hb
        have h7 := hfw z
        rw [split j (hcast j hjn) z] at h7
        linarith
      refine (Con.Joined.dist_le (h4.mono k3 le_rfl)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
  set A : ℕ → ℝ := fun j => G * (2 : ℝ) ^ (-κ * (j : ℝ)) * Real.exp (ξ * locSup S (rd p j) 0 j w ω) with hA
  set E : ℝ := G * (2 : ℝ) ^ (-κ * (n : ℝ)) * Real.exp (ξ * locSup S (rd p n) 0 n w ω + ξ * locSup S (rd p n) n t w ω) with hE
  have hA0 : ∀ j, 0 ≤ A j := fun j => by positivity
  have hE0 : 0 ≤ E := by positivity
  have hpc : ∀ j, m ≤ j → j ≤ n → weightedDistanceIn ξ f U (q j) (q (j + 1)) ≤ ENNReal.ofReal ((A j + if j = n then E else 0) * a) := fun j hj hjn => by
    obtain ⟨-, -, -, k4, k5⟩ := hQ j hj hjn
    have e1 := mul_le_mul_of_nonneg_left (h1 j hjn) (Real.exp_pos (ξ * locSup S (rd p j) 0 j w ω)).le
    rcases hjn.lt_or_eq with hlt | heq
    · refine (hch j hj hjn _ (k4 hlt)).trans (ENNReal.ofReal_le_ofReal (e1.trans (le_of_eq ?_)))
      rw [ite_eq_right hlt.ne, add_zero, hA]; ring
    · subst heq
      refine (hch _ hj hjn _ (k5 rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hjt : (n : ℝ) ≤ t := by exact_mod_cast hcast n le_rfl
      have hsup : supOn (fun z => S.H n t z ω) (cbox w (P₀.eval (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)))) ≤ locSup S (rd p n) n t w ω := by
        refine csSup_le (Set.Nonempty.image _ ⟨w, fun i => ?_⟩) ?_
        · have := hP₀ n; simp only [sub_self, abs_zero]; positivity
        · rintro _ ⟨z, hz, rfl⟩; exact le_locSup S hjt (hrd n hz) ω
      have e2 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsup hξ.le)
      have e3 := mul_le_mul h2 e2 (Real.exp_pos _).le (by positivity)
      have e4 := mul_le_mul_of_nonneg_left e3 (Real.exp_pos (ξ * locSup S (rd p n) 0 n w ω)).le
      rw [ite_eq_left rfl, hA, hE, Real.exp_add]
      simp only
      linarith
  rw [← hqw]
  conv_lhs => rw [hqw, ← hqw]
  refine (Sha.dist_chain_le hf hm hpc).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (add_nonneg (hA0 j) (by split_ifs <;> simp [hE0])) ha]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.2 ⟨hm, le_rfl⟩), hqw]
  rfl

end NonposCharge.Proofs.S16Ins
