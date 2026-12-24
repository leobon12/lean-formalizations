import ChargeContinuity.SkelS

/-!
# Derivations between the steps of Section 8, part 1: `StS4b` from `Incr` and `S3`; continuity of the limit family; templates exist

* `ldist` is a pseudometric with `ldist A B ≤ u ↔ 1+A ≤ e^u (1+B) ∧ 1+B ≤ e^u (1+A)`, also at `∞`: so `StS2` has the form which `S3` wants.
* `stS4b`: `StS4b` follows from the conclusion of `StS2` and `S3.chaining`, `S3.chaining_bounded`.
* `lscContOn_of_ext`: continuity on `I` from the limits along sequences in `S` (used after `StS8`).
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

/-! ### The distance of `log(1+A)` and `log(1+B)` -/

/-- the two inequalities in `ldist` -/
def Close (u : ℝ) (A B : ℝ≥0∞) : Prop := 1 + A ≤ ENNReal.ofReal (Real.exp u) * (1 + B) ∧ 1 + B ≤ ENNReal.ofReal (Real.exp u) * (1 + A)

theorem Close.mono {u v : ℝ} {A B : ℝ≥0∞} (h : Close u A B) (huv : u ≤ v) : Close v A B :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

theorem close_of_ldist_lt {u : ℝ} {A B : ℝ≥0∞} (h : ldist A B < ENNReal.ofReal u) : Close u A B := by
  simp only [ldist, iInf_lt_iff] at h
  obtain ⟨v, ⟨h0, h1⟩, h2⟩ := h
  exact Close.mono (u := v) h1 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 h2).le

theorem ldist_le {u : ℝ} {A B : ℝ≥0∞} (hu : 0 ≤ u) (h : Close u A B) : ldist A B ≤ ENNReal.ofReal u := iInf₂_le u ⟨hu, h⟩

theorem ldist_le_iff {u : ℝ} {A B : ℝ≥0∞} (hu : 0 ≤ u) : ldist A B ≤ ENNReal.ofReal u ↔ Close u A B := by
  refine ⟨fun h => ?_, ldist_le hu⟩
  have key : ∀ C E : ℝ≥0∞, (∀ v : ℝ, u < v → C ≤ ENNReal.ofReal (Real.exp v) * E) → C ≤ ENNReal.ofReal (Real.exp u) * E := fun C E hv => by
    have hc : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp v) * E) (𝓝[>] u) (𝓝 (ENNReal.ofReal (Real.exp u) * E)) :=
      ENNReal.Tendsto.mul_const (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto u).mono_left nhdsWithin_le_nhds) (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    exact ge_of_tendsto hc (by filter_upwards [self_mem_nhdsWithin] with v hv' using hv v hv')
  have h1 : ∀ v, u < v → Close v A B := fun v hv => close_of_ldist_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu).2 hv))
  exact ⟨key _ _ fun v hv => (h1 v hv).1, key _ _ fun v hv => (h1 v hv).2⟩

theorem ldist_self (A : ℝ≥0∞) : ldist A A = 0 := by
  have h := ldist_le (u := 0) (A := A) (B := A) le_rfl ⟨by simp, by simp⟩
  simpa using h

theorem ldist_comm (A B : ℝ≥0∞) : ldist A B = ldist B A := by simp only [ldist, and_comm (a := 1 + A ≤ _)]

theorem ldist_triangle (A B C : ℝ≥0∞) : ldist A C ≤ ldist A B + ldist B C := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hfin
  set u := (ldist A B).toReal; set v := (ldist B C).toReal
  have hu : ldist A B = ENNReal.ofReal u := (ENNReal.ofReal_toReal h1.ne).symm
  have hv : ldist B C = ENNReal.ofReal v := (ENNReal.ofReal_toReal h2.ne).symm
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have a := (ldist_le_iff hu0).1 hu.le
  have b := (ldist_le_iff hv0).1 hv.le
  have he : ENNReal.ofReal (Real.exp (u + v)) = ENNReal.ofReal (Real.exp u) * ENNReal.ofReal (Real.exp v) := by rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hc : Close (u + v) A C := by
    constructor
    · rw [he, mul_assoc]; exact a.1.trans (by gcongr; exact b.1)
    · rw [he, mul_comm (ENNReal.ofReal (Real.exp u)), mul_assoc]; exact b.2.trans (by gcongr; exact a.2)
  rw [hu, hv, ← ENNReal.ofReal_add hu0 hv0]
  exact (ldist_le (by positivity) hc).trans le_self_add

/-- at `∞`: `ldist` is `∞` if exactly one of the values is `∞` -/
theorem ldist_top {A : ℝ≥0∞} (hA : A ≠ ∞) : ldist ∞ A = ∞ := by
  by_contra h
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ldist ∞ A < ENNReal.ofReal u := ⟨(ldist ∞ A).toReal + 1, by
    rw [ENNReal.lt_ofReal_iff_toReal_lt h]; linarith⟩
  have h1 := (close_of_ldist_lt hu).1
  rw [add_top, top_le_iff] at h1
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hA⟩) h1

/-- two bounded values are at bounded distance -/
theorem ldist_le_of_le {A B : ℝ≥0∞} {C : ℝ} (hA : A ≤ ENNReal.ofReal C) (hB : B ≤ ENNReal.ofReal C) : ldist A B ≤ ENNReal.ofReal (max C 0) := by
  have h : ∀ {A B : ℝ≥0∞}, A ≤ ENNReal.ofReal C → 1 + A ≤ ENNReal.ofReal (Real.exp (max C 0)) * (1 + B) := fun {A B} hA => by
    refine le_trans ?_ (le_mul_of_one_le_right zero_le (le_self_add : (1 : ℝ≥0∞) ≤ 1 + B))
    have h1 : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by simp [ENNReal.ofReal_max]
    rw [h1] at hA
    calc 1 + A ≤ ENNReal.ofReal 1 + ENNReal.ofReal (max C 0) := by rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal (1 + max C 0) := (ENNReal.ofReal_add zero_le_one (le_max_right _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (max C 0)])
  exact ldist_le (le_max_right _ _) ⟨h hA, h hB⟩

/-- from the distance of the logarithms to the values, below a bound -/
theorem le_add_of_ldist {A B : ℝ≥0∞} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hB : B ≤ ENNReal.ofReal C) (h : ldist A B ≤ ENNReal.ofReal (Real.log (1 + ε / (1 + C)))) : A ≤ B + ENNReal.ofReal ε := by
  have h0 : 0 < ε / (1 + C) := by positivity
  have h1 := ((ldist_le_iff (Real.log_nonneg (by linarith))).1 h).1
  rw [Real.exp_log (by linarith)] at h1
  lift B to ℝ≥0 using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have hA : A ≠ ∞ := fun h2 => by
    rw [h2, add_top, top_le_iff] at h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp) h1
  lift A to ℝ≥0 using hA
  have hB' : (B : ℝ) ≤ C := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hC] at this
  have h2 : 1 + (A : ℝ) ≤ (1 + ε / (1 + C)) * (1 + B) := by
    have := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp), ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_one] at this
  have h3 : ε / (1 + C) * (1 + B) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h4 : (A : ℝ) ≤ B + ε := by nlinarith
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := B), ← ENNReal.ofReal_add (p := (B : ℝ)) B.2 hε.le]
  exact ENNReal.ofReal_le_ofReal h4

/-! ### `StS4b` -/

section
variable [NeZero d]

theorem stS4b : StS4b d := by
  intro K χ D a b hI φ hφ
  obtain ⟨p₀, hp₀⟩ := hI.2 φ hφ
  refine ⟨p₀, fun p hp c R w Pl hT z r hz q δ H k₀ hδ S hSc hS Ω _ P N => ?_⟩
  obtain ⟨Ψ, hΨ, hN⟩ := hp₀ p hp c R w Pl hT z r hz q δ H k₀ hδ
  obtain ⟨h1, h2⟩ := hN N
  have := N.isProbabilityMeasure
  set M : Ω → ℝ → Space d → Space d → ℝ≥0∞ := fun ω => Mloc D w (Metric.ball c R) (N.h ω)
  set Rg : Ω → Set (Space d) := fun ω => Reg φ (N.h ω) q δ H k₀ (Metric.closedBall z r)
  set ρ : Ω → ℝ → ℝ → ℝ≥0∞ := fun ω s t => ⨆ x ∈ Rg ω, ⨆ y ∈ Rg ω, ldist (M ω s x y) (M ω t x y) with hρdef
  have hle : ∀ ω s t, ∀ x ∈ Rg ω, ∀ y ∈ Rg ω, ldist (M ω s x y) (M ω t x y) ≤ ρ ω s t := fun ω s t x hx y hy =>
    (le_iSup₂ (f := fun y (_ : y ∈ Rg ω) => ldist (M ω s x y) (M ω t x y)) y hy).trans (le_iSup₂ (f := fun x (_ : x ∈ Rg ω) => ⨆ y ∈ Rg ω, ldist (M ω s x y) (M ω t x y)) x hx)
  have hsub : parI χ S q ⊆ parI χ (Icc a b) q := fun s hs => ⟨hS hs.1, hs.2⟩
  have hc : (parI χ S q).Countable := hSc.mono fun s hs => hs.1
  have hI : parI χ S q ⊆ Icc a b := fun s hs => hS hs.1
  have hps : ∀ᵐ ω ∂P, S3.IsPseudo (parI χ S q) (ρ ω) := .of_forall fun ω =>
    ⟨fun s _ => by simp [hρdef, ldist_self], fun s _ t _ => by simp only [hρdef, ldist_comm (M ω s _ _)], fun s _ t _ u _ =>
      iSup₂_le fun x hx => iSup₂_le fun y hy => (ldist_triangle _ (M ω t x y) _).trans (add_le_add (hle ω s t x hx y hy) (hle ω t u x hx y hy))⟩
  have hT' : S3.Tail P Ψ (parI χ S q) ρ := S3.Tail.mono h1 hsub
  have hfin : ∀ s ∈ parI χ S q, ∀ t ∈ parI χ S q, ∀ᵐ ω ∂P, ρ ω s t < ∞ := fun s hs t ht => by
    filter_upwards [h2 s (hsub hs), h2 t (hsub ht)] with ω ⟨C, hC⟩ ⟨C', hC'⟩
    refine lt_of_le_of_lt (iSup₂_le fun x hx => iSup₂_le fun y hy => ldist_le_of_le (C := max C C') ((hC x hx y hy).trans ?_) ((hC' x hx y hy).trans ?_)) ENNReal.ofReal_lt_top
    · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hall : ∀ᵐ ω ∂P, ∀ t ∈ parI χ S q, ∃ C : ℝ, ∀ x ∈ Rg ω, ∀ y ∈ Rg ω, M ω t x y ≤ ENNReal.ofReal C := (ae_ball_iff hc).2 fun t ht => h2 t (hsub ht)
  filter_upwards [S3.chaining hΨ hc hI hps hT', S3.chaining_bounded hΨ hc hI hps hT' hfin, hall] with ω g1 ⟨B, hB, g2⟩ g3
  -- the uniform bound
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ parI χ S q, ∀ x ∈ Rg ω, ∀ y ∈ Rg ω, M ω s x y ≤ ENNReal.ofReal C := by
    rcases (parI χ S q).eq_empty_or_nonempty with he | ⟨t, ht⟩
    · exact ⟨0, le_rfl, fun s hs => by rw [he] at hs; exact hs.elim⟩
    obtain ⟨C, hC⟩ := g3 t ht
    have hB' : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
    refine ⟨Real.exp B.toReal * (1 + max C 0), by positivity, fun s hs x hx y hy => ?_⟩
    have h4 := ((ldist_le_iff ENNReal.toReal_nonneg).1 (((hle ω s t x hx y hy).trans (g2 s hs t ht)).trans hB'.le)).1
    refine (le_add_self.trans h4).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
    gcongr
    exact (hC x hx y hy).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨C, hC0, hC⟩ := hbd
  refine ⟨⟨C, hC⟩, fun ε hε => ?_⟩
  have h0 : 0 < ε / (1 + C) := by positivity
  have hl : 0 < Real.log (1 + ε / (1 + C)) := Real.log_pos (by linarith)
  obtain ⟨ρ', hρ', h5⟩ := g1 (ENNReal.ofReal (Real.log (1 + ε / (1 + C)))) (ENNReal.ofReal_pos.2 hl)
  exact ⟨ρ', hρ', fun s hs s' hs' hss x hx y hy => le_add_of_ldist hC0 hε (hC s' hs' x hx y hy) ((hle ω s s' x hx y hy).trans (h5 s hs s' hs' hss))⟩

end

/-! ### Continuity on `I` from the limits along `S` -/

theorem lscContOn_of_ext {S I : Set ℝ} {E Eh : ℝ → LSCMetric (Space d)} (hSI : I ⊆ closure S)
    (h : ∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (Eh t)) : LscContOn I Eh := by
  have h1 : ∀ t ∈ I, Tendsto E (𝓝[S] t) (𝓝 (Eh t)) := fun t ht => tendsto_of_seq_tendsto fun u hu => by
    obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hu2
    have h2 := (ST.lscConverges_iff _ _).1 (h t ht (fun n => u (n + n₀)) (fun n => hn₀ _ (by omega)) (hu1.comp (tendsto_add_atTop_nat n₀)))
    exact (tendsto_add_atTop_iff_nat (f := fun n => E (u n)) n₀).1 h2
  have h2 : ContinuousOn (extendFrom S E) I := continuousOn_extendFrom hSI fun t ht => ⟨_, h1 t ht⟩
  have h3 : ∀ t ∈ I, extendFrom S E t = Eh t := fun t ht => extendFrom_eq (hSI ht) (h1 t ht)
  intro ψn ψ hψn hψ hlim
  rw [ST.lscConverges_iff]
  have h4 : Tendsto (fun n => extendFrom S E (ψn n)) atTop (𝓝 (extendFrom S E ψ)) := (h2 ψ hψ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hψn⟩)
  rw [h3 ψ hψ] at h4
  exact h4.congr fun n => h3 _ (hψn n)

end ChargeContinuity.SkelS
