import ParameterizedWalk.Walk.HoldingLaplace
import ParameterizedWalk.Walk.HitFunctional
import ParameterizedWalk.Walk.Hitting

/-!
# Laplace transforms of hitting times via killed minimisers

Paper Lemma 2.18. Let `w > 0` be a rate with `∑ π/w < ∞`, `λ ≥ 0`, and let the killing be `c = λ π/w` (the paper's
`λ b`, with `w = π/b`). For every reflected walk with rate `w`:

* `eq_integral_hitFunctional`: Paper (2.41), `u(z) = E_z[g(X_T) e^{-λT}]`, for a finite boundary;
* `eq_integral_laplaceTop_hitT`: Paper (2.42), `u(z) = E_z[e^{-λT}]`, for an arbitrary boundary and `g ≡ 1`.

The computation is made on the construction of [GS25] (`integral_hitFunctional_processFamily`): conditionally on the skeleton
the holding times are independent exponentials (Paper (2.43)), and Paper Lemma 2.10 applies with killing `c`. The transfer to
every reflected walk is `integral_hitFunctional_eq`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

universe u

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

section Weights

variable {V : Type u} {G : ConductanceGraph V} {w : V → ℝ}

/-- The weight `(1 + λ/w)⁻¹` is the survival factor for the killing `c = λ π/w`. -/
lemma killFactor_eq_inv [Nontrivial V] (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x) {lam : ℝ} {c : V → ℝ≥0}
    (hc : ∀ v, (c v : ℝ) = lam * G.pi v / w v) (v : V) :
    killFactor G c v = (1 + lam * (w v)⁻¹)⁻¹ := by
  have hπ := G.pi_pos_of_connected hG v
  have hwv := (hw v).ne'
  have hsum : G.pi v + lam * G.pi v / w v = G.pi v * (1 + lam * (w v)⁻¹) := by
    field_simp
  rw [killFactor, hc, hsum, div_mul_eq_div_div, div_self hπ.ne', one_div]

lemma inv_one_add_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (hw : ∀ x, 0 < w x) (v : V) :
    0 ≤ (1 + lam * (w v)⁻¹)⁻¹ :=
  inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg hlam (inv_nonneg.mpr (hw v).le)))

lemma inv_one_add_le_one {lam : ℝ} (hlam : 0 ≤ lam) (hw : ∀ x, 0 < w x) (v : V) :
    (1 + lam * (w v)⁻¹)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hlam (inv_nonneg.mpr (hw v).le)))

end Weights

section Skeleton

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] {Gs : ℕ → Set V}
  {Y : ℕ → ℕ → V} {w : V → ℝ}

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
/-- **Paper (2.43), first equality**, for one consistent skeleton: conditionally on the skeleton,
`E[e^{-λ τ}] = ∏_{ξ < τ_A} w/(w+λ)(X_ξ)`, with `τ` the time at which `τ_A` starts. -/
theorem integral_exp_neg_tau_eq_xiProd (h : Consistent Gs Y) (hGs : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n)
    (hw : ∀ x, 0 < w x) {A : Set V} {N : ℕ} (hAN : A ⊆ Gs N) (hhit : ∀ n, N ≤ n → hitTime A (Y n) ≠ ⊤) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hfin : ∀ᵐ e ∂expFamily, tau Gs Y w e (addr Gs Y N (hitIndex A (Y N))) ≠ ⊤) :
    ∫ e, Real.exp (-lam * (tau Gs Y w e (addr Gs Y N (hitIndex A (Y N)))).toReal) ∂expFamily =
      xiProd Gs Y A fun v => (1 + lam * (w v)⁻¹)⁻¹ := by
  have hF0 := isFirstHit_addr_hitIndex h hGs hAN (hhit N le_rfl)
  set η := addr Gs Y N (hitIndex A (Y N)) with hη
  have hS : below Gs Y η = xiBefore Gs Y A := by
    ext a
    exact hF0.mem_xiBefore_iff.symm
  have htau : ∀ e : (ℕ →₀ ℕ) → ℝ, tau Gs Y w e η =
      ∑' a : xiBefore Gs Y A, ENNReal.ofReal (e a * (w (Yxi Gs Y a))⁻¹) := by
    intro e
    rw [tau, hS, ← tsum_subtype]
    exact tsum_congr fun a => by rw [holding, div_eq_mul_inv]
  have hAn : ∀ n, A ⊆ Gs (n + N) := fun n => hAN.trans (hGs (Nat.le_add_left N n))
  have hhit' : ∀ n, hitTime A (Y (n + N)) ≠ ⊤ := fun n => hhit _ (Nat.le_add_left N n)
  set F : ℕ → Finset (ℕ →₀ ℕ) := fun n => levelVisits Gs Y A (n + N) with hF
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun n a ha => ?_
    rw [hF, mem_levelVisits_iff h hGs (hAn n) (hhit' n)] at ha
    show a ∈ levelVisits Gs Y A (n + 1 + N)
    rw [mem_levelVisits_iff h hGs (hAn (n + 1)) (hhit' (n + 1))]
    exact ⟨ha.1, hGs (by omega) ha.2⟩
  have hFsub : ∀ n, (↑(F n) : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A := fun n a ha =>
    ((mem_levelVisits_iff h hGs (hAn n) (hhit' n)).1 (Finset.mem_coe.mp ha)).1
  have hFcov : ∀ a ∈ xiBefore Gs Y A, ∃ n, a ∈ F n := by
    intro a ha
    obtain ⟨m, hm⟩ := hcov (Yxi Gs Y a)
    exact ⟨m, (mem_levelVisits_iff h hGs (hAn m) (hhit' m)).2 ⟨ha, hGs (Nat.le_add_right m N) hm⟩⟩
  have hlim1 := tendsto_prod_integral_exp_neg_tsum hFmono hFsub hFcov hlam
    (r := fun a => (w (Yxi Gs Y a))⁻¹) (fun a => inv_nonneg.mpr (hw _).le)
    (hfin.mono fun e he => by rwa [htau] at he)
  have hlim2 := tendsto_prod_xiProd (A := A) (Gs := Gs) (Y := Y) (d := fun v => (1 + lam * (w v)⁻¹)⁻¹)
    (inv_one_add_nonneg hlam hw) (inv_one_add_le_one hlam hw) hFmono hFsub hFcov
  simp_rw [htau]
  exact tendsto_nhds_unique hlim1 hlim2

end Skeleton

section Construction

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

/-- **Paper (2.41) for the construction of [GS25].** -/
theorem integral_hitFunctional_processFamily (hmin : G.EnergyMinimizer) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) {lam : ℝ} (hlam : 0 ≤ lam) {c : V → ℝ≥0}
    (hc : ∀ v, (c v : ℝ) = lam * G.pi v / w v) {B : Finset V} (hB : B.Nonempty) {g u : V → ℝ}
    (hu : IsKilledMinimizer G c (↑B : Set V) g u) (z : V) :
    u z = ∫ p, hitFunctional (↑B : Set V) g lam ((Existence.processFamily E hG w).trajectory p)
      ∂Existence.sampleLaw E hG z := by
  set n₀ := E.nz z with hn₀
  have hmono := E.levelSets_mono n₀
  have hcovE := E.exists_mem_levelSets n₀
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ B
  have hrw := isReflectedWalk_processFamily E hG hmin hw hsum
  have hs := sampleLaw_ae_holdingTimesSummable E hG hw hsum z
  set Ψ : Existence.Sample V → ℝ := fun p =>
    hitFunctional (↑B : Set V) g lam ((Existence.processFamily E hG w).trajectory p) with hΨ
  -- the functional on the construction
  have hkey : ∀ᵐ p ∂Existence.sampleLaw E hG z, Consistent (E.levelSets n₀) p.1 → p.1 N 0 = z →
      hitTime (↑B : Set V) (p.1 N) ≠ ⊤ → Ψ p = g (hitVertex (↑B : Set V) (p.1 N)) *
      Real.exp (-lam * (tau (E.levelSets n₀) p.1 w p.2
        (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N)))).toReal) := by
    filter_upwards [Existence.sampleLaw_ae_start E hG z, Existence.sampleLaw_ae_pos E hG z, hs]
      with p h0 hpos hsm hc' _ hhit
    have hu' : ∀ t, (fun t (γ : Trajectory V) => γ t) t ((Existence.processFamily E hG w).trajectory p) =
        X (E.levelSets n₀) p.1 w p.2 t := fun t => Existence.process_eq E w (h0 0) hc' t
    obtain ⟨h1, h2⟩ := Existence.hittingAfter_eq_of_hitTime (E.levelSets n₀) p.1 w p.2 hu' hc' hmono hcovE hsm
      hpos hw hN hhit
    have h1' : hitT (↑B : Set V) ((Existence.processFamily E hG w).trajectory p) =
        ((tau (E.levelSets n₀) p.1 w p.2
          (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N)))).toNNReal : WithTop ℝ≥0) := h1
    rw [hΨ]
    simp only
    rw [hitFunctional, h1', laplaceTop_coe]
    have h2' : (Existence.processFamily E hG w).trajectory p
        ((tau (E.levelSets n₀) p.1 w p.2
          (addr (E.levelSets n₀) p.1 N (hitIndex (↑B : Set V) (p.1 N)))).toNNReal : WithTop ℝ≥0).untopA =
        some (hitVertex (↑B : Set V) (p.1 N)) := h2
    rw [h2']
    rfl
  -- Fubini
  have hΨint : Integrable Ψ (Existence.sampleLaw E hG z) := by
    refine Integrable.of_bound (aestronglyMeasurable_hitFunctional hrw z hB g lam) (∑ a ∈ B, |g a|) ?_
    filter_upwards [ae_abs_hitFunctional_le hrw z hB g hlam] with p hp
    rw [Real.norm_eq_abs]
    exact hp
  have hfub : ∫ p, Ψ p ∂Existence.sampleLaw E hG z = ∫ Y, ∫ e, Ψ (Y, e) ∂expFamily ∂E.coupling hG n₀ z :=
    integral_prod Ψ hΨint
  have hkey2 := Measure.ae_ae_of_ae_prod hkey
  have hs2 := Measure.ae_ae_of_ae_prod hs
  have hd : (fun v => (1 + lam * (w v)⁻¹)⁻¹) = killFactor G c := by
    funext v
    exact (killFactor_eq_inv hG hw hc v).symm
  rw [hfub, hu.eq_integral_xiProd hG E hB n₀ z]
  refine integral_congr_ae ?_
  filter_upwards [hkey2, hs2, E.coupling_ae_consistent hG n₀ z, E.coupling_ae_start hG n₀ z,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ z hB hN] with Y hY1 hY2 hcY h0Y hhitY
  have hin : ∫ e, Ψ (Y, e) ∂expFamily = g (hitVertex (↑B : Set V) (Y N)) *
      xiProd (E.levelSets n₀) Y (↑B : Set V) (killFactor G c) := by
    rw [← hd, ← integral_exp_neg_tau_eq_xiProd hcY hmono hcovE hw hN hhitY hlam
      (hY2.mono fun e he => (he.2 _ (realized_addr _ _ _ _)).ne), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hY1] with e he
    exact he hcY (h0Y N) (hhitY N le_rfl)
  rw [hin, xiHit_eq_hitVertex hcY hmono hN (hhitY N le_rfl)]

end Construction

section Family

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
  {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

include hG in
/-- **Paper Lemma 2.18, (2.41).** Let `w > 0` with `∑ π/w < ∞` and `λ ≥ 0`, `B` finite and non-empty, and let `u` minimise the
energy with killing `c = λ π/w` among `f = g` on `B`. Then for every reflected walk with rate `w`,
`u(z) = E_z[g(X_T) e^{-λT}]`, `T` the hitting time of `B`. -/
theorem eq_integral_hitFunctional (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) {lam : ℝ} (hlam : 0 ≤ lam) {c : V → ℝ≥0}
    (hc : ∀ v, (c v : ℝ) = lam * G.pi v / w v) {B : Finset V} (hB : B.Nonempty) {g u : V → ℝ}
    (hu : IsKilledMinimizer G c (↑B : Set V) g u) (z : V) :
    u z = ∫ ω, hitFunctional (↑B : Set V) g lam (𝓧.trajectory ω) ∂𝓧.P z := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  rw [integral_hitFunctional_processFamily E hG hmin hw hsum hlam hc hB hu z]
  exact integral_hitFunctional_eq hG hw h (isReflectedWalk_processFamily E hG hmin hw hsum) z hB g hlam

omit [Countable V] [Nontrivial V] in
/-- Along an exhaustion of `B` by finite sets, the hitting times decrease to the hitting time of `B`, Paper proof of (2.42). -/
lemma tendsto_laplaceTop_hitT {B : Set V} {F : ℕ → Finset V} (hF : Monotone F) (hFB : ∀ n, (↑(F n) : Set V) ⊆ B)
    (hcov : ∀ x ∈ B, ∃ n, x ∈ F n) (lam : ℝ) (γ : Trajectory V) :
    Tendsto (fun n => laplaceTop lam (hitT (↑(F n) : Set V) γ)) atTop (𝓝 (laplaceTop lam (hitT B γ))) := by
  by_cases hex : ∃ j : ℝ≥0, 0 ≤ j ∧ γ j ∈ some '' B
  swap
  · have htop : hitT B γ = ⊤ := by
      rw [hitT, hittingAfter, if_neg hex]
    have htopn : ∀ n, hitT (↑(F n) : Set V) γ = ⊤ := fun n => by
      rw [hitT, hittingAfter, if_neg]
      rintro ⟨j, hj, y, hy, hyv⟩
      exact hex ⟨j, hj, y, hFB n hy, hyv⟩
    simp [htop, htopn]
  set T : ℝ≥0 := sInf {i | 0 ≤ i ∧ γ i ∈ some '' B} with hT
  have hTval : hitT B γ = (T : WithTop ℝ≥0) := by
    rw [hitT, hittingAfter, if_pos hex]
  rw [hTval, laplaceTop_coe]
  -- exp is continuous at `T`
  have hcont : Tendsto (fun s : ℝ≥0 => Real.exp (-lam * s)) (𝓝 T) (𝓝 (Real.exp (-lam * T))) :=
    (by fun_prop : Continuous fun s : ℝ≥0 => Real.exp (-lam * s)).tendsto T
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hnear := Metric.tendsto_nhds.1 hcont δ hδ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  -- a time in the set within `ε` of the infimum
  have hne : {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' B}.Nonempty := hex
  obtain ⟨t, ⟨-, ht⟩, htlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' B} < T + ⟨ε, hε.le⟩ by
      rw [← hT]
      exact lt_add_of_pos_right _ (by exact_mod_cast hε))
  obtain ⟨y, hy, hyv⟩ := ht
  obtain ⟨m, hm⟩ := hcov y hy
  refine ⟨m, fun n hn => ?_⟩
  have hexn : ∃ j : ℝ≥0, 0 ≤ j ∧ γ j ∈ some '' (↑(F n) : Set V) :=
    ⟨t, zero_le, y, Finset.mem_coe.mpr (hF hn hm), hyv⟩
  have hTn : hitT (↑(F n) : Set V) γ = ((sInf {i | 0 ≤ i ∧ γ i ∈ some '' (↑(F n) : Set V)} : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hitT, hittingAfter, if_pos hexn]
  set Tn : ℝ≥0 := sInf {i | 0 ≤ i ∧ γ i ∈ some '' (↑(F n) : Set V)} with hTndef
  have hlow : T ≤ Tn := by
    refine le_csInf hexn ?_
    rintro b ⟨-, y', hy', hyv'⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨zero_le, y', hFB n hy', hyv'⟩
  have hup : Tn ≤ t := csInf_le (OrderBot.bddBelow _) ⟨zero_le, y, Finset.mem_coe.mpr (hF hn hm), hyv⟩
  rw [hTn, laplaceTop_coe]
  refine hball ?_
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 hlow))]
  have : (t : ℝ) < T + ε := by exact_mod_cast htlt
  have hle : (Tn : ℝ) ≤ t := NNReal.coe_le_coe.2 hup
  linarith

include hG in
/-- **Paper Lemma 2.18, (2.42).** For an arbitrary non-empty boundary `B` and `g ≡ 1`, `u(z) = E_z[e^{-λT}]`, `T` the hitting
time of `B`. Since `∑ c < ∞` the constant function `1` is admissible; `u` exists by `exists_isKilledMinimizer`. -/
theorem eq_integral_laplaceTop_hitT (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) {lam : ℝ} (hlam : 0 ≤ lam) {c : V → ℝ≥0}
    (hc : ∀ v, (c v : ℝ) = lam * G.pi v / w v) {B : Set V} (hB : B.Nonempty) {u : V → ℝ}
    (hu : IsKilledMinimizer G c B (fun _ => 1) u) (z : V) :
    u z = ∫ ω, laplaceTop lam (hitT B (𝓧.trajectory ω)) ∂𝓧.P z := by
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion B
  obtain ⟨a₀, ha₀⟩ := hB
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set F : ℕ → Finset V := fun n => F₀ (n + m₀) with hF
  have hFmono : Monotone F := fun m n hmn => hF₀mono (by omega)
  have hFB : ∀ n, (↑(F n) : Set V) ⊆ B := fun n => hF₀B _
  have hFne : ∀ n, (F n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hFcov : ∀ x ∈ B, ∃ n, x ∈ F n := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (Nat.le_add_right m m₀) hm⟩
  have hex : ∀ n, ∃ U, IsKilledMinimizer G c (↑(F n) : Set V) (fun _ => 1) U := fun n =>
    exists_isKilledMinimizer_of_finite_boundary hG (Finset.coe_nonempty.2 (hFne n)) (F n).finite_toSet _ _
  choose U hU using hex
  have hUuniv : ∀ n, IsKilledMinimizer G ((univ : Set V).indicator c) (↑(F n) : Set V) (fun _ => 1) (U n) :=
    fun n => by
      rw [indicator_univ]
      exact hU n
  -- `∑_B c < ∞`
  have hcsum : ∑' v, B.indicator (fun v => ENNReal.ofReal ((c v : ℝ) * (fun _ => (1 : ℝ)) v ^ 2)) v < ⊤ := by
    have hsumc : Summable fun v => (c v : ℝ) := by
      refine (hsum.mul_left lam).congr fun v => ?_
      rw [hc]
      ring
    have hle : ∑' v, B.indicator (fun v => ENNReal.ofReal ((c v : ℝ) * (fun _ => (1 : ℝ)) v ^ 2)) v ≤
        ∑' v, ENNReal.ofReal (c v : ℝ) := by
      refine ENNReal.tsum_le_tsum fun v => ?_
      by_cases hv : v ∈ B
      · simp [hv]
      · simp [hv]
    refine lt_of_le_of_lt hle ?_
    have htsum := ENNReal.ofReal_tsum_of_nonneg (f := fun v => (c v : ℝ)) (fun v => (c v).coe_nonneg) hsumc
    rw [← htsum]
    exact ENNReal.ofReal_lt_top
  have hlim : Tendsto (fun n => U n z) atTop (𝓝 (u z)) :=
    hu.tendsto_of_exhaustion hG ⟨a₀, ha₀⟩ (W := univ) (M := 1) (subset_univ _) (fun _ _ => by simp) hcsum
      (A := fun n => ↑(F n)) (Wn := fun _ => univ) hFB (fun n => Finset.coe_nonempty.2 (hFne n))
      (fun x hx => by
        obtain ⟨m, hm⟩ := hFcov x hx
        filter_upwards [eventually_ge_atTop m] with k hk
        exact Finset.mem_coe.mpr (hFmono hk hm))
      (fun _ => subset_rfl) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hUuniv z
  have hrep : ∀ n, U n z = ∫ ω, laplaceTop lam (hitT (↑(F n) : Set V) (𝓧.trajectory ω)) ∂𝓧.P z := by
    intro n
    rw [eq_integral_hitFunctional hG hw hsum h hlam hc (hFne n) (hU n) z]
    obtain ⟨-, -, -, -, -, -, -, hh⟩ := h z
    refine integral_congr_ae ?_
    filter_upwards [(hh (F n) (hFne n)).1] with ω hω
    obtain ⟨-, y, -, hyv⟩ := hω
    have hyv' : (𝓧.trajectory ω) (hitT (↑(F n) : Set V) (𝓧.trajectory ω)).untopA = some y := hyv.symm
    rw [hitFunctional, hyv']
    simp
  have hlim2 : Tendsto (fun n => ∫ ω, laplaceTop lam (hitT (↑(F n) : Set V) (𝓧.trajectory ω)) ∂𝓧.P z) atTop
      (𝓝 (∫ ω, laplaceTop lam (hitT B (𝓧.trajectory ω)) ∂𝓧.P z)) := by
    let _ : MeasurableSpace V := ⊤
    have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => tendsto_laplaceTop_hitT hFmono hFB hFcov lam _)
    · have hsm := aestronglyMeasurable_hitFunctional h z (hFne n) (fun _ => 1) lam
      obtain ⟨-, -, -, -, -, -, -, hh⟩ := h z
      refine hsm.congr ?_
      filter_upwards [(hh (F n) (hFne n)).1] with ω hω
      obtain ⟨-, y, -, hyv⟩ := hω
      have hyv' : (𝓧.trajectory ω) (hitT (↑(F n) : Set V) (𝓧.trajectory ω)).untopA = some y := hyv.symm
      rw [hitFunctional, hyv']
      simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (laplaceTop_nonneg _ _)]
      exact laplaceTop_le_one hlam _
  simp_rw [← hrep] at hlim2
  exact tendsto_nhds_unique hlim hlim2

include hG in
/-- **Paper Lemma 2.18, (2.41), in the form of the paper:** `b > 0` with `∑ b < ∞`, the walk has rate `π/b`, and `u` minimises the
energy with killing `λ b`. -/
theorem eq_integral_hitFunctional_of_killing {b : V → ℝ≥0} (hbpos : ∀ v, 0 < b v) (hbsum : Summable fun v => (b v : ℝ))
    (h : IsReflectedWalk G (fun v => G.pi v / b v) hmin 𝓧) (lam : ℝ≥0) {B : Finset V} (hB : B.Nonempty) {g u : V → ℝ}
    (hu : IsKilledMinimizer G (fun v => lam * b v) (↑B : Set V) g u) (z : V) :
    u z = ∫ ω, hitFunctional (↑B : Set V) g lam (𝓧.trajectory ω) ∂𝓧.P z := by
  have hπ := G.pi_pos_of_connected hG
  have hratio : ∀ v, G.pi v / (G.pi v / b v) = b v := fun v => by
    have := (hπ v).ne'
    have hb : (b v : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hbpos v)).ne'
    field_simp
  refine eq_integral_hitFunctional hG (fun v => div_pos (hπ v) (NNReal.coe_pos.2 (hbpos v))) ?_ h lam.coe_nonneg
    (fun v => ?_) hB hu z
  · exact hbsum.congr fun v => (hratio v).symm
  · rw [NNReal.coe_mul, mul_div_assoc, hratio]

include hG in
/-- **Paper Lemma 2.18, (2.42), in the form of the paper.** -/
theorem eq_integral_laplaceTop_hitT_of_killing {b : V → ℝ≥0} (hbpos : ∀ v, 0 < b v) (hbsum : Summable fun v => (b v : ℝ))
    (h : IsReflectedWalk G (fun v => G.pi v / b v) hmin 𝓧) (lam : ℝ≥0) {B : Set V} (hB : B.Nonempty) {u : V → ℝ}
    (hu : IsKilledMinimizer G (fun v => lam * b v) B (fun _ => 1) u) (z : V) :
    u z = ∫ ω, laplaceTop lam (hitT B (𝓧.trajectory ω)) ∂𝓧.P z := by
  have hπ := G.pi_pos_of_connected hG
  have hratio : ∀ v, G.pi v / (G.pi v / b v) = b v := fun v => by
    have := (hπ v).ne'
    have hb : (b v : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hbpos v)).ne'
    field_simp
  refine eq_integral_laplaceTop_hitT hG (fun v => div_pos (hπ v) (NNReal.coe_pos.2 (hbpos v))) ?_ h lam.coe_nonneg
    (fun v => ?_) hB hu z
  · exact hbsum.congr fun v => (hratio v).symm
  · rw [NNReal.coe_mul, mul_div_assoc, hratio]

omit [Countable V] [Nontrivial V] in
/-- `hitFunctional` of a trajectory is `g(X_T) e^{-λT}` in terms of `Theorem16.hittingTime` and `stoppedValue`. -/
lemma hitFunctional_trajectory (A : Finset V) (g : V → ℝ) (lam : ℝ) (ω : 𝓧.Ω) :
    hitFunctional (↑A : Set V) g lam (𝓧.trajectory ω) =
      (stoppedValue 𝓧.X (Theorem16.hittingTime 𝓧.X A) ω).elim 0 g * laplaceTop lam (Theorem16.hittingTime 𝓧.X A ω) :=
  rfl

end Family

end ParameterizedWalk
