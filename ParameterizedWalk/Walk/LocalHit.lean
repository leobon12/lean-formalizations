import ParameterizedWalk.Walk.LaplaceTransform
import ParameterizedWalk.Walk.PathRegularity
import ParameterizedWalk.Walk.LocalMinimizer

/-!
# Hitting laws for an infinite boundary, tracking the hitting point (PW-WP3C)

Paper Lemma 2.18 gives `u(z) = E_z[g(X_T) e^{-λT}]` for a finite boundary (2.41), and for an arbitrary boundary if `g ≡ 1`
(2.42). Paper Lemma 2.22 uses the point-tracking form for an infinite boundary (the Laplace-transform form of Paper
Lemma 2.20, (2.49)). Here:

* `hitT_*`: pathwise facts about the hitting time of an arbitrary set by a right regular trajectory;
* `tendsto_hitFunctional_indicator`: along finite sets increasing to `A`, `1_{X_T = p} e^{-λT}` converges;
* `eq_integral_hitFunctional_indicator`: `u(z) = E_z[1_{X_T = p} e^{-λT}]`, `T` the hitting time of an arbitrary set `A`,
  `u` the minimiser with killing `λ π/w` and boundary values `1_p` on `A`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk

section Pathwise

variable {V : Type u} {A : Set V} {γ : Trajectory V}

lemma hitT_le_of_mem_image {t : ℝ≥0} (h : γ t ∈ some '' A) : hitT A γ ≤ (t : WithTop ℝ≥0) :=
  hittingAfter_le_of_mem (zero_le) h

lemma notMem_of_lt_hitT {t : ℝ≥0} (h : (t : WithTop ℝ≥0) < hitT A γ) : γ t ∉ some '' A :=
  fun hm => absurd (hitT_le_of_mem_image hm) (not_le.2 h)

lemma hitT_eq_top_iff : hitT A γ = ⊤ ↔ ∀ t, γ t ∉ some '' A := by
  constructor
  · intro h t ht
    have := hitT_le_of_mem_image (A := A) ht
    rw [h] at this
    exact absurd this (not_le.2 (WithTop.coe_lt_top t))
  · intro h
    have hne : ¬ ∃ j : ℝ≥0, 0 ≤ j ∧ γ j ∈ some '' A := by
      rintro ⟨j, -, hj⟩
      exact h j hj
    rw [hitT, hittingAfter]
    simp only [hne, ↓reduceIte]

/-- There are visits to `A` arbitrarily soon after a finite hitting time. -/
lemma exists_hit_lt {t ε : ℝ≥0} (h : hitT A γ = t) (hε : 0 < ε) : ∃ r, t ≤ r ∧ r < t + ε ∧ γ r ∈ some '' A := by
  have hex : ∃ j : ℝ≥0, 0 ≤ j ∧ γ j ∈ some '' A := by
    by_contra hne
    have : hitT A γ = ⊤ := by
      rw [hitT, hittingAfter]
      simp only [hne, ↓reduceIte]
    rw [this] at h
    exact WithTop.top_ne_coe h
  have hval : hitT A γ = ((sInf {i | 0 ≤ i ∧ γ i ∈ some '' A} : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hitT, hittingAfter]
    simp only [hex, ↓reduceIte]
  have hts : sInf {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' A} = t := WithTop.coe_injective (hval.symm.trans h)
  obtain ⟨r, ⟨-, hr⟩, hrlt⟩ := exists_lt_of_csInf_lt (s := {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' A}) hex
    (show sInf {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' A} < t + ε by
      rw [hts]
      exact lt_add_of_pos_right _ hε)
  refine ⟨r, ?_, hrlt, hr⟩
  rw [← hts]
  exact csInf_le (OrderBot.bddBelow _) ⟨zero_le, hr⟩

/-- The value of a right regular trajectory at a finite hitting time is in `A` or `∞`. -/
lemma hit_or_none_of_hitT_eq (hreg : RightRegular γ) {t : ℝ≥0} (h : hitT A γ = t) :
    γ t ∈ some '' A ∨ γ t = none := by
  cases hv : γ t with
  | none => exact Or.inr rfl
  | some v =>
    left
    obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨v, hv⟩
    obtain ⟨r, h1, h2, h3⟩ := exists_hit_lt h hε
    rw [hc r ⟨h1, h2⟩, hv] at h3
    exact h3

end Pathwise

section Limit

variable {V : Type u} {γ : Trajectory V}

open Classical in
/-- **Along finite sets increasing to `A`, `1_{X_T = p} e^{-λT}` converges** for a right regular trajectory. Here a passage
through `∞` at the hitting time of `A` contributes `0`: the first hits of the finite sets leave every finite set. -/
theorem tendsto_hitFunctional_indicator (hreg : RightRegular γ) {A : Set V} {F : ℕ → Finset V} (hF : Monotone F)
    (hFA : ∀ n, (↑(F n) : Set V) ⊆ A) (hcov : ∀ x ∈ A, ∃ n, x ∈ F n) (p : V) (lam : ℝ) :
    Tendsto (fun n => hitFunctional (↑(F n) : Set V) (fun v => if v = p then 1 else 0) lam γ) atTop
      (𝓝 (hitFunctional A (fun v => if v = p then 1 else 0) lam γ)) := by
  set g : V → ℝ := fun v => if v = p then 1 else 0 with hg
  have hlap := tendsto_laplaceTop_hitT hF hFA hcov lam γ
  cases hT : hitT A γ with
  | top =>
    have hn : ∀ n, hitT (↑(F n) : Set V) γ = ⊤ := fun n =>
      hitT_eq_top_iff.2 fun t ht => hitT_eq_top_iff.1 hT t (image_mono (hFA n) ht)
    simp [hitFunctional, hT, hn]
  | coe t =>
    have hle : ∀ n, (t : WithTop ℝ≥0) ≤ hitT (↑(F n) : Set V) γ := by
      intro n
      rw [← hT]
      cases hn : hitT (↑(F n) : Set V) γ with
      | top => exact le_top
      | coe s =>
        obtain ⟨hs, -⟩ : γ s ∈ some '' (↑(F n) : Set V) ∧ True := by
          refine ⟨?_, trivial⟩
          have hsome := hit_or_none_of_hitT_eq hreg hn
          rcases hsome with h | h
          · exact h
          · obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0, 0 < ε := ⟨1, one_pos⟩
            -- a hit of the finite set right after `s` contradicts right regularity at `∞`
            exfalso
            have hfin : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ r ∈ Ioo s (s + ε), ∀ y ∈ F n, γ r ≠ some y :=
              Theorem16.exists_Ioo_forall_finset (X := fun (t : ℝ≥0) (γ : Trajectory V) => γ t) (ω := γ) (t := s) (F n)
                (fun y _ => hreg.2 s h y)
            obtain ⟨δ, hδ, hav⟩ := hfin
            obtain ⟨r, h1, h2, y, hy, hyr⟩ := exists_hit_lt hn hδ
            rcases h1.eq_or_lt with rfl | h1
            · rw [h] at hyr
              exact absurd hyr (by simp)
            · exact hav r ⟨h1, h2⟩ y hy hyr.symm
        exact hitT_le_of_mem_image (image_mono (hFA n) hs)
    rcases hit_or_none_of_hitT_eq hreg hT with ⟨a, ha, hav⟩ | hnone
    · -- the hitting time is attained: the sequence is eventually constant
      obtain ⟨m, hm⟩ := hcov a ha
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hTn : hitT (↑(F n) : Set V) γ = t := by
        refine le_antisymm ?_ (hle n)
        exact hitT_le_of_mem_image ⟨a, Finset.mem_coe.2 (hF hn hm), hav⟩
      simp only [hitFunctional, hTn, hT]
    · -- a passage through `∞`
      have hzero : hitFunctional A g lam γ = 0 := by
        have : γ (hitT A γ).untopA = none := by
          rw [hT]
          exact hnone
        rw [hitFunctional, this]
        simp
      rw [hzero]
      obtain ⟨ε, hε, hav⟩ := hreg.2 t hnone p
      -- soon the first hit is in `(t, t + ε)`, where `p` is not visited
      obtain ⟨r, h1, h2, y, hy, hyr⟩ := exists_hit_lt hT hε
      obtain ⟨m, hm⟩ := hcov y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hup : hitT (↑(F n) : Set V) γ ≤ (r : WithTop ℝ≥0) :=
        hitT_le_of_mem_image ⟨y, Finset.mem_coe.2 (hF hn hm), hyr⟩
      cases hs : hitT (↑(F n) : Set V) γ with
      | top =>
        rw [hs] at hup
        exact absurd hup (not_le.2 (WithTop.coe_lt_top r))
      | coe s =>
        have hts : t ≤ s := WithTop.coe_le_coe.1 (hs ▸ hle n)
        have hsr : s ≤ r := WithTop.coe_le_coe.1 (hs ▸ hup)
        have hval : γ (hitT (↑(F n) : Set V) γ).untopA = γ s := by rw [hs]; rfl
        have hsne : γ s ≠ some p := by
          rcases hts.eq_or_lt with rfl | hlt
          · rw [hnone]; simp
          · exact hav s ⟨hlt, lt_of_le_of_lt hsr h2⟩
        rw [hitFunctional, hval]
        cases hγs : γ s with
        | none => simp
        | some v =>
          have hvp : v ≠ p := fun h => hsne (by rw [hγs, h])
          simp [hg, hvp]

end Limit

section Main

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
  {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

open Classical in
include hG in
/-- **Paper Lemma 2.18 for an arbitrary boundary, tracking the hitting point** (the Laplace-transform form of Paper
(2.49)). For every reflected walk with rate `w`, `∑ π/w < ∞`: if `u` minimises the energy with killing `c = λ π/w` among
`f = 1_p` on `A`, then `u(z) = E_z[1_{X_T = p} e^{-λT}]`, `T` the hitting time of `A`. -/
theorem eq_integral_hitFunctional_indicator (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) {lam : ℝ} (hlam : 0 ≤ lam) {c : V → ℝ≥0}
    (hc : ∀ v, (c v : ℝ) = lam * G.pi v / w v) {A : Set V} (hA : A.Nonempty) (p : V) {u : V → ℝ}
    (hu : IsKilledMinimizer G c A (fun v => if v = p then 1 else 0) u) (z : V) :
    u z = ∫ ω, hitFunctional A (fun v => if v = p then 1 else 0) lam (𝓧.trajectory ω) ∂𝓧.P z := by
  set g : V → ℝ := fun v => if v = p then 1 else 0 with hg
  have hgM : ∀ v, |g v| ≤ 1 := fun v => by
    by_cases hv : v = p <;> simp [hg, hv]
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion A
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set F : ℕ → Finset V := fun n => F₀ (n + m₀) with hF
  have hFmono : Monotone F := fun m n hmn => hF₀mono (by omega)
  have hFB : ∀ n, (↑(F n) : Set V) ⊆ A := fun n => hF₀B _
  have hFne : ∀ n, (F n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hFcov : ∀ x ∈ A, ∃ n, x ∈ F n := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (Nat.le_add_right m m₀) hm⟩
  have hex : ∀ n, ∃ U, IsKilledMinimizer G c (↑(F n) : Set V) g U := fun n =>
    exists_isKilledMinimizer_of_finite_boundary hG (Finset.coe_nonempty.2 (hFne n)) (F n).finite_toSet _ _
  choose U hU using hex
  have hUuniv : ∀ n, IsKilledMinimizer G ((univ : Set V).indicator c) (↑(F n) : Set V) g (U n) :=
    fun n => by
      rw [indicator_univ]
      exact hU n
  have hcsum : ∑' v, A.indicator (fun v => ENNReal.ofReal ((c v : ℝ) * g v ^ 2)) v < ⊤ := by
    have hsumc : Summable fun v => (c v : ℝ) := by
      refine (hsum.mul_left lam).congr fun v => ?_
      rw [hc]
      ring
    have hle : ∑' v, A.indicator (fun v => ENNReal.ofReal ((c v : ℝ) * g v ^ 2)) v ≤
        ∑' v, ENNReal.ofReal (c v : ℝ) := by
      refine ENNReal.tsum_le_tsum fun v => ?_
      by_cases hv : v ∈ A
      · rw [indicator_of_mem hv]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : g v ^ 2 ≤ 1 := by
          have := hgM v
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) this
        nlinarith [(c v).coe_nonneg]
      · rw [indicator_of_notMem hv]
        exact zero_le
    refine lt_of_le_of_lt hle ?_
    have htsum := ENNReal.ofReal_tsum_of_nonneg (f := fun v => (c v : ℝ)) (fun v => (c v).coe_nonneg) hsumc
    rw [← htsum]
    exact ENNReal.ofReal_lt_top
  have hlim : Tendsto (fun n => U n z) atTop (𝓝 (u z)) :=
    hu.tendsto_of_exhaustion hG ⟨a₀, ha₀⟩ (W := univ) (M := 1) (subset_univ _) (fun x _ => hgM x) hcsum
      (A := fun n => ↑(F n)) (Wn := fun _ => univ) hFB (fun n => Finset.coe_nonempty.2 (hFne n))
      (fun x hx => by
        obtain ⟨m, hm⟩ := hFcov x hx
        filter_upwards [eventually_ge_atTop m] with k hk
        exact Finset.mem_coe.mpr (hFmono hk hm))
      (fun _ => subset_rfl) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hUuniv z
  have hrep : ∀ n, U n z = ∫ ω, hitFunctional (↑(F n) : Set V) g lam (𝓧.trajectory ω) ∂𝓧.P z := fun n =>
    eq_integral_hitFunctional hG hw hsum h hlam hc (hFne n) (hU n) z
  have hlim2 : Tendsto (fun n => ∫ ω, hitFunctional (↑(F n) : Set V) g lam (𝓧.trajectory ω) ∂𝓧.P z) atTop
      (𝓝 (∫ ω, hitFunctional A g lam (𝓧.trajectory ω) ∂𝓧.P z)) := by
    let _ : MeasurableSpace V := ⊤
    have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) ?_
    · exact aestronglyMeasurable_hitFunctional h z (hFne n) g lam
    · rw [Real.norm_eq_abs, hitFunctional, abs_mul, abs_of_nonneg (laplaceTop_nonneg _ _)]
      have h1 : |(𝓧.trajectory ω (hitT (↑(F n) : Set V) (𝓧.trajectory ω)).untopA).elim 0 g| ≤ 1 := by
        cases (𝓧.trajectory ω (hitT (↑(F n) : Set V) (𝓧.trajectory ω)).untopA) with
        | none => simp
        | some v => exact hgM v
      calc _ ≤ 1 * laplaceTop lam (hitT (↑(F n) : Set V) (𝓧.trajectory ω)) :=
            mul_le_mul_of_nonneg_right h1 (laplaceTop_nonneg _ _)
        _ ≤ 1 := by simpa using laplaceTop_le_one hlam _
    · filter_upwards [ae_rightRegular h z] with ω hω
      exact tendsto_hitFunctional_indicator hω hFmono hFB hFcov p lam
  simp_rw [← hrep] at hlim2
  exact tendsto_nhds_unique hlim hlim2

end Main

end ParameterizedWalk
