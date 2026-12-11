import ParameterizedWalk.Walk.Assembly

/-!
# The functional `g(X_T) e^{-λT}` of a trajectory, and its transfer between reflected walks

The hitting time `T` of a set and the value `X_T` are not measurable for the cylinder σ-field of `Trajectory V`. For a
right-continuous path that attains `T`, the functional `g(X_T) e^{-λT}` is the limit of the measurable functionals obtained by
reading the path at the dyadic times (`tendsto_dyadicFunctional`). This gives

* `aestronglyMeasurable_hitFunctional_comp`: a.e.-measurability for every reflected walk;
* `integral_hitFunctional_eq`: `E_z[g(X_T) e^{-λT}]` is the same for all reflected walks with the same rate (uniqueness in law,
  Paper Prop 2.17(2)).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.MarkovChain

universe u

variable {V : Type u}

/-- `e^{-λ t}`, for `t ∈ [0, ∞]`, with the value `0` at `∞`. -/
noncomputable def laplaceTop (lam : ℝ) (t : WithTop ℝ≥0) : ℝ :=
  WithTop.recTopCoe 0 (fun s : ℝ≥0 => Real.exp (-lam * s)) t

@[simp] lemma laplaceTop_top (lam : ℝ) : laplaceTop lam ⊤ = 0 := rfl

@[simp] lemma laplaceTop_coe (lam : ℝ) (s : ℝ≥0) : laplaceTop lam (s : WithTop ℝ≥0) = Real.exp (-lam * s) :=
  rfl

lemma laplaceTop_nonneg (lam : ℝ) (t : WithTop ℝ≥0) : 0 ≤ laplaceTop lam t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe s =>
    rw [laplaceTop_coe]
    exact (Real.exp_pos _).le

lemma laplaceTop_le_one {lam : ℝ} (hlam : 0 ≤ lam) (t : WithTop ℝ≥0) : laplaceTop lam t ≤ 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe s =>
    rw [laplaceTop_coe, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hlam s.coe_nonneg]

/-- The hitting time of `A` by a trajectory. -/
noncomputable def hitT (A : Set V) (γ : Trajectory V) : WithTop ℝ≥0 :=
  hittingAfter (fun t (γ : Trajectory V) => γ t) (some '' A) 0 γ

/-- `g(X_T) e^{-λT}`, `T` the hitting time of `A`. -/
noncomputable def hitFunctional (A : Set V) (g : V → ℝ) (lam : ℝ) (γ : Trajectory V) : ℝ :=
  (γ (hitT A γ).untopA).elim 0 g * laplaceTop lam (hitT A γ)

lemma hittingTime_eq_hitT {Ω : Type u} (X : ℝ≥0 → Ω → Option V) (A : Finset V) (ω : Ω) :
    Theorem16.hittingTime X A ω = hitT (↑A : Set V) (fun t => X t ω) := rfl

/-- The dyadic time `j/2^k`. -/
noncomputable def dyadicTime (k j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ k

/-- The trajectory read at the dyadic times of level `k`. -/
noncomputable def dyadicSkeleton (k : ℕ) (γ : Trajectory V) (j : ℕ) : Option V := γ (dyadicTime k j)

/-- The discrete approximation of `hitFunctional`. -/
noncomputable def dyadicFunctional [MeasurableSpace V] (A : Set V) (g : V → ℝ) (lam : ℝ) (k : ℕ) (γ : Trajectory V) : ℝ :=
  open Classical in
  if hitTime (some '' A) (dyadicSkeleton k γ) = ⊤ then 0
  else (hitVertex (some '' A) (dyadicSkeleton k γ)).elim 0 g *
    Real.exp (-lam * dyadicTime k (hitIndex (some '' A) (dyadicSkeleton k γ)))

lemma measurable_dyadicFunctional [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] (A : Set V)
    (g : V → ℝ) (lam : ℝ) (k : ℕ) : Measurable (dyadicFunctional A g lam k) := by
  classical
  have hsk : Measurable (dyadicSkeleton (V := V) k) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (dyadicTime k j)
  have hset : MeasurableSet {γ : Trajectory V | hitTime (some '' A) (dyadicSkeleton k γ) = ⊤} :=
    hsk (measurableSet_hitTime_top (some '' A))
  refine Measurable.ite hset measurable_const ?_
  refine Measurable.mul ?_ ?_
  · exact (measurable_of_countable fun o : Option V => o.elim 0 g).comp
      ((measurable_hitVertex _).comp hsk)
  · have : Measurable fun j : ℕ => Real.exp (-lam * dyadicTime k j) := measurable_from_nat
    exact this.comp ((measurable_hitIndex _).comp hsk)

/-- **The dyadic functionals converge to `g(X_T) e^{-λT}`** on a path which attains the hitting time and is right-continuous
there. -/
theorem tendsto_dyadicFunctional [MeasurableSpace V] {A : Set V} (g : V → ℝ) (lam : ℝ) {γ : Trajectory V}
    {t : ℝ≥0} (ht : hitT A γ = t) {y : V} (hy : y ∈ A) (hγ : γ t = some y) {ε : ℝ≥0} (hε : 0 < ε)
    (hrc : ∀ s ∈ Set.Ico t (t + ε), γ s = γ t) :
    Tendsto (fun k => dyadicFunctional A g lam k γ) atTop (𝓝 (hitFunctional A g lam γ)) := by
  classical
  have hval : hitFunctional A g lam γ = g y * Real.exp (-lam * t) := by
    rw [hitFunctional, ht, laplaceTop_coe]
    show (γ t).elim 0 g * _ = _
    rw [hγ]
    rfl
  rw [hval]
  have hlow : ∀ s : ℝ≥0, s < t → γ s ∉ some '' A := by
    intro s hs hmem
    have hlt : (s : WithTop ℝ≥0) < hitT A γ := by
      rw [ht]
      exact WithTop.coe_lt_coe.2 hs
    exact notMem_of_lt_hittingAfter hlt (by simp) hmem
  -- at level `k` with `2⁻ᵏ < ε` the first hit is within `2⁻ᵏ` of `t`, with value `y`
  have hkey : ∀ k, (2⁻¹ : ℝ≥0) ^ k < ε → dyadicFunctional A g lam k γ =
        g y * Real.exp (-lam * dyadicTime k (hitIndex (some '' A) (dyadicSkeleton k γ))) ∧
      t ≤ dyadicTime k (hitIndex (some '' A) (dyadicSkeleton k γ)) ∧
      dyadicTime k (hitIndex (some '' A) (dyadicSkeleton k γ)) < t + (2⁻¹ : ℝ≥0) ^ k := by
    intro k hk
    have hpow : (0 : ℝ≥0) < 2 ^ k := by positivity
    set j₀ : ℕ := ⌈(t * 2 ^ k : ℝ≥0)⌉₊ with hj₀
    have hdiv : ∀ j : ℕ, dyadicTime k j = (j : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ k := by
      intro j
      rw [dyadicTime, inv_pow, div_eq_mul_inv]
    have hj₀low : t ≤ dyadicTime k j₀ := by
      rw [dyadicTime, le_div_iff₀ hpow]
      exact Nat.le_ceil _
    have hj₀high : dyadicTime k j₀ < t + (2⁻¹ : ℝ≥0) ^ k := by
      rw [dyadicTime, div_lt_iff₀ hpow, add_mul, inv_pow, inv_mul_cancel₀ hpow.ne']
      exact Nat.ceil_lt_add_one zero_le
    have hj₀val : γ (dyadicTime k j₀) = some y := by
      rw [hrc _ ⟨hj₀low, hj₀high.trans_le (by gcongr)⟩, hγ]
    have hj₀mem : dyadicSkeleton k γ j₀ ∈ some '' A := ⟨y, hy, hj₀val.symm⟩
    have hle : hitTime (some '' A) (dyadicSkeleton k γ) ≤ WithTop.some j₀ :=
      hitTime_le_iff.2 ⟨j₀, le_rfl, hj₀mem⟩
    have hne : hitTime (some '' A) (dyadicSkeleton k γ) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hne
    have hj' := hj.symm
    obtain ⟨hjmem, -⟩ := hitTime_eq_coe_iff.mp hj'
    have hjle : j ≤ j₀ := by
      rw [hj'] at hle
      exact WithTop.coe_le_coe.1 hle
    have hidx : hitIndex (some '' A) (dyadicSkeleton k γ) = j := hitIndex_eq_of_eq hj'
    have hjlow : t ≤ dyadicTime k j := by
      by_contra hcon
      exact hlow _ (not_le.mp hcon) hjmem
    have hjhigh : dyadicTime k j ≤ dyadicTime k j₀ := by
      rw [hdiv, hdiv]
      gcongr
    have hjval : γ (dyadicTime k j) = some y := by
      rw [hrc _ ⟨hjlow, (hjhigh.trans_lt hj₀high).trans_le (by gcongr)⟩, hγ]
    have hvert : hitVertex (some '' A) (dyadicSkeleton k γ) = some y := by
      rw [hitVertex, hidx]
      exact hjval
    rw [hidx]
    refine ⟨?_, hjlow, hjhigh.trans_lt hj₀high⟩
    rw [dyadicFunctional, if_neg hne, hvert, hidx]
    rfl
  have hpow0 : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num [NNReal.inv_lt_one_iff] )
  have hev : ∀ᶠ k in atTop, (2⁻¹ : ℝ≥0) ^ k < ε := hpow0.eventually (gt_mem_nhds hε)
  -- the times converge
  set τ : ℕ → ℝ := fun k => (dyadicTime k (hitIndex (some '' A) (dyadicSkeleton k γ)) : ℝ) with hτ
  have hτlim : Tendsto τ atTop (𝓝 (t : ℝ)) := by
    have hupper : Tendsto (fun k : ℕ => (t : ℝ) + ((2⁻¹ : ℝ≥0) ^ k : ℝ≥0)) atTop (𝓝 (t : ℝ)) := by
      have h := (NNReal.tendsto_coe.2 hpow0).const_add (t : ℝ)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hev] with k hk
      exact_mod_cast (hkey k hk).2.1
    · filter_upwards [hev] with k hk
      exact_mod_cast (hkey k hk).2.2.le
  have hlimit : Tendsto (fun k => g y * Real.exp (-lam * τ k)) atTop (𝓝 (g y * Real.exp (-lam * t))) :=
    ((Real.continuous_exp.tendsto _).comp (hτlim.const_mul (-lam))).const_mul _
  refine hlimit.congr' ?_
  filter_upwards [hev] with k hk
  exact (hkey k hk).1.symm

lemma abs_dyadicFunctional_le [MeasurableSpace V] {A : Finset V} {g : V → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (γ : Trajectory V) : |dyadicFunctional (↑A : Set V) g lam k γ| ≤ ∑ a ∈ A, |g a| := by
  classical
  have hM : 0 ≤ ∑ a ∈ A, |g a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  rw [dyadicFunctional]
  split_ifs with hne
  · simpa using hM
  · obtain ⟨a, ha, hav⟩ := hitVertex_mem hne
    rw [← hav, abs_mul, Option.elim_some, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-lam * dyadicTime k (hitIndex (some '' (↑A : Set V)) (dyadicSkeleton k γ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_nonneg hlam (dyadicTime k (hitIndex (some '' (↑A : Set V)) (dyadicSkeleton k γ))).coe_nonneg]
    calc |g a| * _ ≤ |g a| * 1 := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = |g a| := mul_one _
      _ ≤ _ := Finset.single_le_sum (f := fun a => |g a|) (fun a _ => abs_nonneg _) (Finset.mem_coe.mp ha)

section Family

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

omit [Countable V] [Nontrivial V] in
/-- Almost surely, a reflected walk attains the hitting time of a non-empty finite set, and the dyadic functionals converge. -/
theorem ae_tendsto_dyadicFunctional [MeasurableSpace V] (h : IsReflectedWalk G w hmin 𝓧) (z : V)
    {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) (lam : ℝ) :
    ∀ᵐ ω ∂𝓧.P z, Tendsto (fun k => dyadicFunctional (↑A : Set V) g lam k (𝓧.trajectory ω)) atTop
      (𝓝 (hitFunctional (↑A : Set V) g lam (𝓧.trajectory ω))) := by
  obtain ⟨-, -, hrc, -, -, -, -, hh⟩ := h z
  filter_upwards [hrc, (hh A hA).1] with ω hω hhit
  obtain ⟨hne, hmem⟩ := hhit
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have ht' : hitT (↑A : Set V) (𝓧.trajectory ω) = t := ht.symm
  obtain ⟨y, hy, hyv⟩ := hmem
  have hval : 𝓧.trajectory ω t = some y := by
    have : stoppedValue 𝓧.X (Theorem16.hittingTime 𝓧.X A) ω = 𝓧.X t ω := by
      rw [stoppedValue, ← ht]
      rfl
    exact this.symm.trans hyv.symm
  obtain ⟨ε, hε, hrcε⟩ := hω t ⟨y, hval⟩
  exact tendsto_dyadicFunctional g lam ht' hy hval hε hrcε

omit [Nontrivial V] in
/-- The functional `g(X_T) e^{-λT}` is a.e.-measurable under every reflected walk. -/
theorem aestronglyMeasurable_hitFunctional [MeasurableSpace V] [MeasurableSingletonClass V]
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) (lam : ℝ) :
    AEStronglyMeasurable (fun ω => hitFunctional (↑A : Set V) g lam (𝓧.trajectory ω)) (𝓧.P z) := by
  have hX : Measurable 𝓧.trajectory := measurable_pi_iff.mpr fun t => 𝓧.measurable_X t
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => ?_)
    (ae_tendsto_dyadicFunctional h z hA g lam)
  exact ((measurable_dyadicFunctional _ g lam k).comp hX).aestronglyMeasurable

omit [Countable V] [Nontrivial V] in
/-- The functional is bounded a.s. -/
theorem ae_abs_hitFunctional_le [MeasurableSpace V] (h : IsReflectedWalk G w hmin 𝓧) (z : V)
    {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂𝓧.P z, |hitFunctional (↑A : Set V) g lam (𝓧.trajectory ω)| ≤ ∑ a ∈ A, |g a| := by
  filter_upwards [ae_tendsto_dyadicFunctional h z hA g lam] with ω hω
  exact le_of_tendsto hω.abs (Eventually.of_forall fun k => abs_dyadicFunctional_le hlam k _)

/-- **Transfer.** `E_z[g(X_T) e^{-λT}]` is the same for all reflected walks with a given rate `w > 0`. -/
theorem integral_hitFunctional_eq (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x) {hmin' : G.EnergyMinimizer}
    {𝓧' : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓧) (h' : IsReflectedWalk G w hmin' 𝓧') (z : V)
    {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, hitFunctional (↑A : Set V) g lam (𝓧'.trajectory ω) ∂𝓧'.P z =
      ∫ ω, hitFunctional (↑A : Set V) g lam (𝓧.trajectory ω) ∂𝓧.P z := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have hid := identDistrib_of_isReflectedWalk hG hw h h' z
  have hk : ∀ k, ∫ ω, dyadicFunctional (↑A : Set V) g lam k (𝓧'.trajectory ω) ∂𝓧'.P z =
      ∫ ω, dyadicFunctional (↑A : Set V) g lam k (𝓧.trajectory ω) ∂𝓧.P z := fun k =>
    (hid.comp (measurable_dyadicFunctional _ g lam k)).integral_eq
  have hlim : ∀ {𝓨 : ProcessFamily V} {hm : G.EnergyMinimizer}, IsReflectedWalk G w hm 𝓨 →
      Tendsto (fun k => ∫ ω, dyadicFunctional (↑A : Set V) g lam k (𝓨.trajectory ω) ∂𝓨.P z) atTop
        (𝓝 (∫ ω, hitFunctional (↑A : Set V) g lam (𝓨.trajectory ω) ∂𝓨.P z)) := by
    intro 𝓨 hm h𝓨
    have hX : Measurable 𝓨.trajectory := measurable_pi_iff.mpr fun t => 𝓨.measurable_X t
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑ a ∈ A, |g a|) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_tendsto_dyadicFunctional h𝓨 z hA g lam)
    · exact ((measurable_dyadicFunctional _ g lam k).comp hX).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_dyadicFunctional_le hlam k _
  have h1 := hlim h'
  simp_rw [hk] at h1
  exact tendsto_nhds_unique h1 (hlim h)

end Family

end ParameterizedWalk
