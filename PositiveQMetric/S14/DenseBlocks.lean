import PositiveQMetric.S14.PrefixComparison

/-!
# SV-14.18 (geometric part): stage data give successful nested blocks

Corollary 13.9's density argument, paper text lines 3224–3240 (PDF p. 60),
with the SV-14.4 hypotheses (Lemma 13.3, lines 2860–2877): at arbitrarily
large stages `n` a common center `z` and at least `κ n` dyadic exponents
`m ∈ [n, 2n+L]` whose annuli are successful and contain `x` deep in their
holes give literal `SuccessfulAnnularBlocks`. The annuli are concentric, so
nesting only needs distinct exponents; the innermost inner boundary keeps the
margin `(1-a) 2^(-L) 2^(-2n)` from `x`, and the outer cubes shrink to `x`.

Also defined here: the single-annulus mixed success predicate (13.3)/(13.10),
whose two clauses are literally the hypotheses `MixedArmConnectors` and
`ArmSeeds` of SV-14.5 restricted to one annulus.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Mixed success of one annulus `A(z,r)` with coefficients `(ε, A)` and seed
range `C`: (13.3) for all actual arm pairs, and an actual E-path from a
contact of every D-arm to an E-nonsingular seed `q` with `‖q-z‖ ≤ C r`. -/
def MixedSuccess {d : ℕ} (D E : ExtMetric (Fin d → ℝ)) (ε A C : ℝ)
    (z : Fin d → ℝ) (r : ℝ) : Prop :=
  (∀ AD : RectArm D z r, ∀ AE : RectArm E z r,
    ∃ u ∈ Icc (0 : ℝ) AD.duration, ∃ v ∈ Icc (0 : ℝ) AE.duration,
      ActualConnector E z r (AE.curve v) (AD.curve u)
        (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
          ENNReal.ofReal A * D.len AD.curve 0 AD.duration)) ∧
  (∀ AD : RectArm D z r,
    ∃ q, E.Nonsingular q ∧ ‖q-z‖ ≤ C*r ∧
      ∃ u ∈ Icc (0 : ℝ) AD.duration,
        ActualConnector E z r q (AD.curve u)
          (ENNReal.ofReal A * D.len AD.curve 0 AD.duration))

theorem ActualConnector.mono_cost {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    {z u v : Fin d → ℝ} {r : ℝ} {c c' : ℝ≥0∞}
    (h : ActualConnector E z r u v c) (hc : c ≤ c') : ActualConnector E z r u v c' := by
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := h
  exact ⟨σ,a,b,hσ,h0,h1,hV,hlen.trans hc⟩

/-- Mixed success is monotone in the D-coefficient. -/
theorem MixedSuccess.mono {d : ℕ} {D E : ExtMetric (Fin d → ℝ)} {ε A A' C : ℝ}
    {z : Fin d → ℝ} {r : ℝ} (h : MixedSuccess D E ε A C z r) (hA : A ≤ A') :
    MixedSuccess D E ε A' C z r := by
  have hof : ENNReal.ofReal A ≤ ENNReal.ofReal A' := ENNReal.ofReal_le_ofReal hA
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨u,hu,v,hv,hc⟩ := h.1 AD AE
    exact ⟨u,hu,v,hv,hc.mono_cost (add_le_add le_rfl (mul_le_mul' hof le_rfl))⟩
  · obtain ⟨q,hq,hqz,u,hu,hc⟩ := h.2 AD
    exact ⟨q,hq,hqz,u,hu,hc.mono_cost (mul_le_mul' hof le_rfl)⟩

theorem mixedArmConnectors_of_mixedSuccess {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (ε A C : ℝ) : MixedArmConnectors D E (fun z r => MixedSuccess D E ε A C z r) ε A :=
  fun _ _ h => h.1

theorem armSeeds_of_mixedSuccess {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    (ε A C : ℝ) : ArmSeeds D E (fun z r => MixedSuccess D E ε A C z r) A C :=
  fun _ _ h => h.2

/-- The dyadic weight in `SuccessfulAnnularBlocks.boundary_margin`. -/
theorem two_rpow_neg_two_mul (n : ℕ) :
    (2 : ℝ) ^ (-2 * (n : ℝ)) = (2⁻¹ : ℝ) ^ (2 * n) := by
  rw [show -2 * (n : ℝ) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

/-- SV-14.18, geometric part. Concentric stage data at arbitrarily large
stages give literal shrinking dense successful blocks around `x`. -/
theorem successfulAnnularBlocks_of_stages {d : ℕ}
    (successful : (Fin d → ℝ) → ℝ → Prop) (κ a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (L : ℕ) (x : Fin d → ℝ) (good : ℕ → Prop)
    (hstage : ∀ n, good n → ∃ (z : Fin d → ℝ) (S : Finset ℕ),
      κ * n ≤ S.card ∧ ∀ m ∈ S, n ≤ m ∧ m ≤ 2 * n + L ∧
        ‖x - z‖ < a * (2⁻¹ : ℝ) ^ m ∧ successful z ((2⁻¹ : ℝ) ^ m))
    (hgood : ∀ N : ℕ, ∃ n ≥ N, good n) :
    Nonempty (SuccessfulAnnularBlocks successful κ x) := by
  classical
  have hch : ∀ n, ∃ (z : Fin d → ℝ) (S : Finset ℕ),
      (good n → κ * n ≤ S.card) ∧ ∀ m ∈ S, n ≤ m ∧ m ≤ 2 * n + L ∧
        ‖x - z‖ < a * (2⁻¹ : ℝ) ^ m ∧ successful z ((2⁻¹ : ℝ) ^ m) := by
    intro n
    by_cases hn : good n
    · obtain ⟨z, S, hc, hS⟩ := hstage n hn
      exact ⟨z, S, fun _ => hc, hS⟩
    · exact ⟨x, ∅, fun h => absurd h hn, fun m hm => absurd hm (Finset.notMem_empty m)⟩
  choose z S hcard hS using hch
  -- the increasing enumeration of the chosen exponents
  let e : ∀ n, Fin (S n).card ↪o ℕ := fun n => (S n).orderEmbOfFin rfl
  let rad : ℕ → ℕ → ℝ := fun n i =>
    if h : i < (S n).card then (2⁻¹ : ℝ) ^ (e n ⟨i, h⟩) else 1
  have hrad : ∀ n i (h : i < (S n).card), rad n i = (2⁻¹ : ℝ) ^ (e n ⟨i, h⟩) :=
    fun n i h => by simp only [rad, h, dite_true]
  have hmem : ∀ n i (h : i < (S n).card), e n ⟨i, h⟩ ∈ S n :=
    fun n i h => (S n).orderEmbOfFin_mem rfl _
  let blocks : ℕ → NestedAnnularBlock x := fun n =>
    { count := (S n).card
      center := fun _ => z n
      radius := rad n
      radius_pos := fun i hi => by rw [hrad n i hi]; positivity
      hole := fun i hi => by
        rw [hrad n i hi]
        have h := (hS n _ (hmem n i hi)).2.2.1
        have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ (e n ⟨i, hi⟩) := by positivity
        nlinarith
      nested := fun i hi => by
        have hi' : i < (S n).card := by omega
        rw [hrad n i hi', hrad n (i+1) hi, sub_self, norm_zero, zero_add]
        have hlt : e n ⟨i, hi'⟩ < e n ⟨i+1, hi⟩ :=
          (e n).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        have hle : (2⁻¹ : ℝ) ^ (e n ⟨i+1, hi⟩) ≤ (2⁻¹ : ℝ) ^ (e n ⟨i, hi'⟩ + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
        rw [pow_succ] at hle
        linarith }
  refine ⟨{ margin := (1 - a) * (2⁻¹ : ℝ) ^ L
            margin_pos := by have : 0 < 1 - a := by linarith
                             positivity
            blocks := blocks
            density := ?_
            boundary_margin := ?_
            shrink := ?_ }⟩
  · intro n₀
    obtain ⟨n, hn, hg⟩ := hgood n₀
    refine ⟨n, hn, hcard n hg, fun i hi => ?_⟩
    change successful (z n) (rad n i)
    rw [hrad n i hi]
    exact (hS n _ (hmem n i hi)).2.2.2
  · intro n hn y hy
    change ‖y - z n‖ = rad n ((S n).card - 1) at hy
    have hk : (S n).card - 1 < (S n).card := by
      change 0 < (S n).card at hn
      omega
    rw [hrad n _ hk] at hy
    obtain ⟨_, hm2, hxz, _⟩ := hS n _ (hmem n _ hk)
    set m := e n ⟨(S n).card - 1, hk⟩
    rw [two_rpow_neg_two_mul]
    have htri : ‖y - z n‖ ≤ ‖y - x‖ + ‖x - z n‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - z n)
    have hpow : (2⁻¹ : ℝ) ^ L * (2⁻¹ : ℝ) ^ (2 * n) ≤ (2⁻¹ : ℝ) ^ m := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1a : 0 ≤ 1 - a := by linarith
    have hpm : 0 ≤ (2⁻¹ : ℝ) ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow h1a]
  · intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n₀, fun n hn i hi y hy => ?_⟩
    change ‖y - z n‖ ≤ 2 * rad n i at hy
    rw [hrad n i hi] at hy
    obtain ⟨hmn, _, hxz, _⟩ := hS n _ (hmem n i hi)
    set m := e n ⟨i, hi⟩
    have hpow : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ n₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.trans hmn)
    have htri : ‖y - x‖ ≤ ‖y - z n‖ + ‖z n - x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - z n) (z n - x)
    rw [norm_sub_rev (z n) x] at htri
    have hpm : 0 ≤ (2⁻¹ : ℝ) ^ m := by positivity
    have hxz' : ‖x - z n‖ < (2⁻¹ : ℝ) ^ m := by nlinarith
    linarith

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.MixedSuccess.mono
#print axioms PositiveQMetric.S14.successfulAnnularBlocks_of_stages
