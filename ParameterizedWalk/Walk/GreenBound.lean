import ParameterizedWalk.Walk.FeynmanKac
import ParameterizedWalk.Walk.KilledGreen
import ParameterizedWalk.Discrete.KilledPDE

/-!
# The expected sum over the times before hitting a finite set

Paper Prop 2.17(1), (2.38). For a non-empty finite `A`, `v ∉ A`, and `f ≥ 0`,
`E_v[∑_{ξ ∈ Ξ_A} f(X_ξ)] ≤ Cap(v, A)⁻¹ ∑_y π(y) f(y)`, where `Cap(v, A)` is the energy of the minimiser `h` equal to `1` at
`v` and to `0` on `A`. This is uniform in the level of the exhaustion.

The blueprint (Lemma 2.17.A) reverses paths of the trace chain. Here the same bound is obtained from the Green identity,
which needs neither the trace chain nor the strong Markov property: for `ψ` of finite energy, harmonic off the vertex set `S`
of `Yⁿ` and vanishing on `A`, `ψ(v) Cap(v, A) = 𝒟(h, ψ) = ∑_{y ∈ S} h(y) (-Δψ)(y)`. Applied to the iterates of the
resolvent equation (`greenIter`), this gives a supersolution of `ψ = f + κψ` off `A`, to which
`lintegral_tsum_killed_le` applies.

* `dirichletForm_energyMin_eq_sum`: the Green identity;
* `greenIter`: the iterates, and `greenIter_mul_energy_le`: their bound;
* `chainLaw_tsum_before_hit_le`: the bound for `Yⁿ`;
* `lintegral_xiSum_le`: the bound for `Ξ_A`;
* `greenFn`: Paper Def 2.16, (2.37); `tsum_div_greenFn_eq`, `lintegral_xiSum_lt_top`: Paper (2.38).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

variable {V : Type*} {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)

/-- The Green identity: for the harmonic extension `ψ` of `φ|_S` and `g` of finite energy,
`𝒟(ψ, g) = -∑_{y ∈ S} Δψ(y) g(y)`. -/
theorem dirichletForm_energyMin_eq_sum {S : Finset V} (hS : S.Nonempty) (φ : V → ℝ) {g : V → ℝ}
    (hg : G.HasFiniteEnergy g) :
    G.dirichletForm (G.energyMin hG S φ) g =
      -∑ y ∈ S, graphLaplacian G (G.energyMin hG S φ) y * g y := by
  set ψ := G.energyMin hG S φ with hψ
  have hψE : G.HasFiniteEnergy ψ := G.energyMin_hasFiniteEnergy hG hS φ
  set g' : V → ℝ := fun x => if x ∈ S then g x else 0 with hg'
  have hg'0 : ∀ x ∉ S, g' x = 0 := fun x hx => by simp [hg', hx]
  have hg'E : G.HasFiniteEnergy g' := G.hasFiniteEnergy_of_support_subset S hg'0
  have h0 : G.dirichletForm ψ (fun x => g x - g' x) = 0 :=
    dirichletForm_energyMin_eq_zero G hG hS φ (hg.sub hg'E) fun x hx => by simp [hg', hx]
  have hsplit : G.dirichletForm ψ g = G.dirichletForm ψ g' := by
    have hg_eq : g = g' + fun x => g x - g' x := by
      funext x
      simp
    have : G.dirichletForm ψ g =
        G.dirichletForm ψ g' + G.dirichletForm ψ (fun x => g x - g' x) := by
      have hsubE : G.HasFiniteEnergy (fun x => g x - g' x) := hg.sub hg'E
      conv_lhs => rw [hg_eq, G.dirichletForm_comm]
      rw [G.dirichletForm_add_left hg'E hsubE hψE, G.dirichletForm_comm g',
        G.dirichletForm_comm (fun x => g x - g' x)]
    rw [this, h0, add_zero]
  rw [hsplit, dirichletForm_eq_neg_sum_of_finite_support hψE S hg'0]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by simp [hg', hy]

section Iterates

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {S : Finset V} (hS : S.Nonempty) (A : Finset V) (f : V → ℝ)

/-- The iterates of `ψ = f + κ ψ` off `A`, `ψ = 0` on `A`, on the vertex set `S` of `Yⁿ`, extended harmonically off `S`. -/
noncomputable def greenIter : ℕ → V → ℝ
  | 0 => 0
  | J + 1 => G.energyMin hG S fun x =>
      if x ∈ A then 0 else f x + ∫ y, greenIter J y ∂G.stepKernel hG hS x

lemma greenIter_bounded (J : ℕ) : ∃ C, ∀ y, |greenIter hG hS A f J y| ≤ C := by
  cases J with
  | zero => exact ⟨0, fun y => by simp [greenIter]⟩
  | succ J => exact G.energyMin_bounded hG hS _

lemma integrable_greenIter (J : ℕ) (x : V) :
    Integrable (greenIter hG hS A f J) (G.stepKernel hG hS x) := by
  obtain ⟨C, hC⟩ := greenIter_bounded hG hS A f J
  exact integrable_of_bounded _ (measurable_of_countable _).aestronglyMeasurable C hC

lemma greenIter_succ_of_mem {J : ℕ} {x : V} (hx : x ∈ S) :
    greenIter hG hS A f (J + 1) x =
      if x ∈ A then 0 else f x + ∫ y, greenIter hG hS A f J y ∂G.stepKernel hG hS x :=
  G.energyMin_eqOn hG hS _ (Finset.mem_coe.mpr hx)

variable {f}

lemma greenIter_nonneg (hf : ∀ x, 0 ≤ f x) (J : ℕ) (y : V) : 0 ≤ greenIter hG hS A f J y := by
  induction J generalizing y with
  | zero => simp [greenIter]
  | succ J ih =>
    refine le_trans ?_ (G.min_le_energyMin hG hS _ y)
    refine Finset.le_inf' _ _ fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hf x) (integral_nonneg ih)

lemma greenIter_le_succ (hf : ∀ x, 0 ≤ f x) (J : ℕ) (y : V) :
    greenIter hG hS A f J y ≤ greenIter hG hS A f (J + 1) y := by
  induction J generalizing y with
  | zero => exact greenIter_nonneg hG hS A hf 1 y
  | succ J ih =>
    show G.energyMin hG S _ y ≤ G.energyMin hG S _ y
    rw [G.energyMin_eq_sum_harmonicMeasure hG hS, G.energyMin_eq_sum_harmonicMeasure hG hS]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
      (G.harmonicMeasure_nonneg hG hS _ _)
    split_ifs
    · exact le_rfl
    · have := integral_mono (integrable_greenIter hG hS A f J x)
        (integrable_greenIter hG hS A f (J + 1) x) ih
      linarith

lemma integral_greenIter_of_notMem (J : ℕ) {x : V} (hx : x ∉ S) :
    ∫ y, greenIter hG hS A f J y ∂G.stepKernel hG hS x = greenIter hG hS A f J x := by
  cases J with
  | zero => simp [greenIter]
  | succ J =>
    exact G.integral_stepKernel_energyMin_of_not_mem hG hS hS (Finset.Subset.refl S) _ hx

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- `Cap(v, A) > 0`. -/
lemma energy_energyMin_indic_pos {A : Finset V} (hA : A.Nonempty) {v : V} (hv : v ∉ A) :
    0 < G.Energy (G.energyMin hG (insert v A) (G.indic v)) := by
  set h := G.energyMin hG (insert v A) (G.indic v) with hh
  refine lt_of_le_of_ne (G.Energy_nonneg h) fun h0 => ?_
  obtain ⟨a, ha⟩ := hA
  have hne : (insert v A).Nonempty := Finset.insert_nonempty v A
  have hvv : h v = 1 := by
    rw [hh, G.energyMin_eqOn hG hne _ (Finset.mem_coe.mpr (Finset.mem_insert_self v A))]
    simp [ConductanceGraph.indic]
  have haa : h a = 0 := by
    rw [hh, G.energyMin_eqOn hG hne _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha))]
    have : a ≠ v := fun e => hv (e ▸ ha)
    simp [ConductanceGraph.indic, this]
  obtain ⟨w⟩ := hG.preconnected a v
  have := G.abs_sub_le_walkConst_mul (G.energyMin_hasFiniteEnergy hG hne (G.indic v)) w
  rw [← hh, ← h0] at this
  simp [hvv, haa] at this
  exact absurd this (by norm_num)

/-- The bound for the iterates: `ψ_J(v) Cap(v, A) ≤ ∑_{y ∈ S} π(y) f(y)`, `v ∉ A ⊆ S`. -/
theorem greenIter_mul_energy_le (hAS : A ⊆ S) (hf : ∀ x, 0 ≤ f x) {v : V} (hv : v ∉ A) (J : ℕ) :
    greenIter hG hS A f J v * G.Energy (G.energyMin hG (insert v A) (G.indic v)) ≤
      ∑ y ∈ S, G.pi y * f y := by
  have hRHS : 0 ≤ ∑ y ∈ S, G.pi y * f y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (G.pi_nonneg y) (hf y)
  cases J with
  | zero => simpa [greenIter] using hRHS
  | succ J =>
    set ψ := greenIter hG hS A f (J + 1) with hψdef
    set h := G.energyMin hG (insert v A) (G.indic v) with hh
    have hne : (insert v A).Nonempty := Finset.insert_nonempty v A
    have hψE : G.HasFiniteEnergy ψ := G.energyMin_hasFiniteEnergy hG hS _
    have hhE : G.HasFiniteEnergy h := G.energyMin_hasFiniteEnergy hG hne _
    have hψA : ∀ a ∈ A, ψ a = 0 := fun a ha => by
      rw [hψdef, greenIter_succ_of_mem hG hS A f (hAS ha), if_pos ha]
    have hhv : h v = 1 := by
      rw [hh, G.energyMin_eqOn hG hne _ (Finset.mem_coe.mpr (Finset.mem_insert_self v A))]
      simp [ConductanceGraph.indic]
    have hhA : ∀ a ∈ A, h a = 0 := fun a ha => by
      rw [hh, G.energyMin_eqOn hG hne _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha))]
      have : a ≠ v := fun e => hv (e ▸ ha)
      simp [ConductanceGraph.indic, this]
    have hh0 : ∀ y, 0 ≤ h y := fun y => le_trans
      (Finset.le_inf' hne _ fun x _ => G.indic_nonneg v x) (G.min_le_energyMin hG hne _ y)
    have hh1 : ∀ y, h y ≤ 1 := fun y => le_trans (G.energyMin_le_max hG hne _ y)
      (Finset.sup'_le hne _ fun x _ => G.indic_le_one v x)
    -- `𝒟(h, ψ) = ψ(v) Cap`
    have hform : G.dirichletForm h ψ = ψ v * G.Energy h := by
      have hzero : G.dirichletForm h (fun x => ψ x - ψ v * h x) = 0 := by
        refine dirichletForm_energyMin_eq_zero G hG hne _ (hψE.sub (hhE.smul (ψ v))) fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · rw [hhv]; ring
        · rw [hψA x hxA, hhA x hxA]; ring
      have hsplit : ψ = (fun x => ψ x - ψ v * h x) + fun x => ψ v * h x := by
        funext x
        simp
      rw [← G.dirichletForm_self h]
      have hsm : G.dirichletForm (fun x => ψ v * h x) h = ψ v * G.dirichletForm h h :=
        G.dirichletForm_smul_left (ψ v) h h
      have hE1 : G.HasFiniteEnergy (fun x => ψ x - ψ v * h x) := hψE.sub (hhE.smul (ψ v))
      have hE2 : G.HasFiniteEnergy (fun x => ψ v * h x) := hhE.smul (ψ v)
      rw [G.dirichletForm_comm h ψ]
      conv_lhs => rw [hsplit]
      rw [G.dirichletForm_add_left hE1 hE2 hhE, hsm, G.dirichletForm_comm _ h, hzero, zero_add]
    -- `𝒟(ψ, h) ≤ ∑_S π f`
    have hgreen := dirichletForm_energyMin_eq_sum hG hS
      (fun x => if x ∈ A then 0 else f x + ∫ y, greenIter hG hS A f J y ∂G.stepKernel hG hS x) hhE
    have hψeq : G.energyMin hG S
        (fun x => if x ∈ A then 0 else f x + ∫ y, greenIter hG hS A f J y ∂G.stepKernel hG hS x) = ψ :=
      rfl
    rw [hψeq] at hgreen
    have hterm : ∀ y ∈ S, -(graphLaplacian G ψ y * h y) ≤ G.pi y * f y := by
      intro y hyS
      by_cases hyA : y ∈ A
      · rw [hhA y hyA, mul_zero, neg_zero]
        exact mul_nonneg (G.pi_nonneg y) (hf y)
      have hπ : 0 < G.pi y := G.pi_pos_of_connected hG y
      have hlapSum : Summable fun z => G.lapTerm ψ y z :=
        Summable.of_abs ((G.absSummableAt_iff ψ y).1 (G.absSummableAt_of_hasFiniteEnergy hψE y))
      have hs2 : Summable fun z => G.c y z * ψ y := (G.summable_c y).mul_right _
      have hkey : ∑' z, G.c y z * ψ z = graphLaplacian G ψ y + G.pi y * ψ y := by
        have heq : (fun z => G.c y z * ψ z) = fun z => G.lapTerm ψ y z + G.c y z * ψ y := by
          funext z
          rw [ConductanceGraph.lapTerm]
          ring
        rw [heq, hlapSum.tsum_add hs2, tsum_mul_right]
        rfl
      have hint : ∫ z, ψ z ∂G.stepKernel hG hS y = (∑' z, G.c y z * ψ z) / G.pi y := by
        rw [G.integral_stepKernel hG hS y (integrable_greenIter hG hS A f (J + 1) y), ← tsum_div_const]
        exact tsum_congr fun z => by rw [G.transProb_of_mem hG hyS]; ring
      have hψy : ψ y = f y + ∫ z, greenIter hG hS A f J z ∂G.stepKernel hG hS y := by
        rw [hψdef, greenIter_succ_of_mem hG hS A f hyS, if_neg hyA]
      have hmono := integral_mono (integrable_greenIter hG hS A f J y)
        (integrable_greenIter hG hS A f (J + 1) y) (greenIter_le_succ hG hS A hf J)
      have hlap : -graphLaplacian G ψ y ≤ G.pi y * f y := by
        have h1 : graphLaplacian G ψ y = G.pi y * (∫ z, ψ z ∂G.stepKernel hG hS y) - G.pi y * ψ y := by
          rw [hint, hkey]
          field_simp
          ring
        have h2 : G.pi y * (∫ z, greenIter hG hS A f J z ∂G.stepKernel hG hS y) ≤
            G.pi y * ∫ z, ψ z ∂G.stepKernel hG hS y :=
          mul_le_mul_of_nonneg_left hmono hπ.le
        rw [h1, hψy]
        nlinarith
      have hπf : 0 ≤ G.pi y * f y := mul_nonneg hπ.le (hf y)
      calc -(graphLaplacian G ψ y * h y) = (-graphLaplacian G ψ y) * h y := by ring
        _ ≤ (G.pi y * f y) * h y := mul_le_mul_of_nonneg_right hlap (hh0 y)
        _ ≤ G.pi y * f y := mul_le_of_le_one_right hπf (hh1 y)
    calc ψ v * G.Energy h = G.dirichletForm ψ h := by rw [← hform, G.dirichletForm_comm]
      _ = ∑ y ∈ S, -(graphLaplacian G ψ y * h y) := by rw [hgreen, Finset.sum_neg_distrib]
      _ ≤ ∑ y ∈ S, G.pi y * f y := Finset.sum_le_sum hterm

/-- **The bound for `Yⁿ`.** For `v ∉ A ⊆ S`, `f ≥ 0` vanishing off `S`: the expected sum of `f` along `Yⁿ` before `τ_A` is
at most `Cap(v, A)⁻¹ ∑_{y ∈ S} π(y) f(y)`. -/
theorem chainLaw_tsum_before_hit_le (hAS : A ⊆ S) (hA : A.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (hfS : ∀ x, x ∉ S → f x = 0) {v : V} (hv : v ∉ A) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (f (ω j)) *
        killedProduct (fun y => if y ∈ A then 0 else 1) ω j ∂chainLaw (G.stepKernel hG hS) v ≤
      ENNReal.ofReal ((G.Energy (G.energyMin hG (insert v A) (G.indic v)))⁻¹ * ∑ y ∈ S, G.pi y * f y) := by
  set ψ := greenIter hG hS A f with hψ
  set Φ : V → ℝ≥0∞ := fun y => ⨆ J, ENNReal.ofReal (ψ J y) with hΦ
  have hψ0 := greenIter_nonneg hG hS A hf
  have hψmono := greenIter_le_succ hG hS A hf
  have hintΦ : ∀ y, ∫⁻ u, Φ u ∂G.stepKernel hG hS y =
      ⨆ J, ENNReal.ofReal (∫ u, ψ J u ∂G.stepKernel hG hS y) := by
    intro y
    rw [lintegral_iSup (fun J => (measurable_of_countable _).ennreal_ofReal)
      (monotone_nat_of_le_succ fun J u => ENNReal.ofReal_le_ofReal (hψmono J u))]
    refine iSup_congr fun J => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_greenIter hG hS A f J y)
      (ae_of_all _ (hψ0 J))]
  have hsuper : ∀ y, (if y ∈ A then (0 : ℝ≥0∞) else 1) *
      (ENNReal.ofReal (f y) + ∫⁻ u, Φ u ∂G.stepKernel hG hS y) ≤ Φ y := by
    intro y
    by_cases hyA : y ∈ A
    · simp [hyA]
    rw [if_neg hyA, one_mul, hintΦ, ENNReal.add_iSup]
    refine iSup_le fun J => ?_
    by_cases hyS : y ∈ S
    · have hval : ψ (J + 1) y = f y + ∫ u, ψ J u ∂G.stepKernel hG hS y := by
        rw [hψ, greenIter_succ_of_mem hG hS A f hyS, if_neg hyA]
      rw [← ENNReal.ofReal_add (hf y) (integral_nonneg (hψ0 J)), ← hval]
      exact le_iSup (fun J => ENNReal.ofReal (ψ J y)) (J + 1)
    · rw [hfS y hyS, ENNReal.ofReal_zero, zero_add, hψ, integral_greenIter_of_notMem hG hS A J hyS]
      exact le_iSup (fun J => ENNReal.ofReal (ψ J y)) J
  refine (lintegral_tsum_killed_le (G.stepKernel hG hS) (d := fun y => if y ∈ A then 0 else 1)
    (f := fun y => ENNReal.ofReal (f y)) hsuper v).trans (iSup_le fun J => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos := energy_energyMin_indic_pos hG hA hv
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  exact greenIter_mul_energy_le hG hS A hAS hf hv J

end Iterates

section Index

variable {Gs : ℕ → Set V} {Y : ℕ → ℕ → V}

/-- A sum over `T` is the limit of the sums over finite subsets exhausting `T`. -/
lemma tsum_subtype_eq_iSup_sum {α : Type*} {T : Set α} (g : α → ℝ≥0∞) {F : ℕ → Finset α}
    (hF : Monotone F) (hsub : ∀ n, (↑(F n) : Set α) ⊆ T) (hcov : ∀ a ∈ T, ∃ n, a ∈ F n) :
    ∑' a : T, g a = ⨆ n, ∑ a ∈ F n, g a := by
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ s, (a : α) ∈ F n := by
      have : ∀ a : T, ∃ n, (a : α) ∈ F n := fun a => hcov a a.2
      choose k hk using this
      exact ⟨s.sup k, fun a ha => hF (Finset.le_sup ha) (hk a)⟩
    refine le_trans ?_ (le_iSup _ n)
    calc ∑ a ∈ s, g a = ∑ a ∈ s.image Subtype.val, g a :=
          (Finset.sum_image fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ ∑ a ∈ F n, g a := Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact hn b hb)
  · have hsum : ∑ a ∈ F n, g a = ∑ a ∈ (F n).subtype (· ∈ T), g a := by
      rw [Finset.sum_subtype_of_mem g fun a ha => hsub n (Finset.mem_coe.mpr ha)]
    rw [hsum]
    exact ENNReal.sum_le_tsum _

/-- The weight `1` before hitting `A` and `0` afterwards. -/
lemma killedProduct_indicator_eq [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (A : Finset V) (p : ℕ → V) (j : ℕ) :
    killedProduct (fun y => if y ∈ A then (0 : ℝ≥0∞) else 1) p j =
      if survives (↑A : Set V) j p then 1 else 0 := by
  rw [killedProduct]
  split_ifs with hs
  · exact Finset.prod_eq_one fun i hi => if_neg fun h =>
      hs i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Finset.mem_coe.mpr h)
  · simp only [survives, not_forall, not_not] at hs
    obtain ⟨i, hi, hm⟩ := hs
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      (if_pos (Finset.mem_coe.mp hm))

/-- The level-`n` sum over the visits to `Gₙ` before `τ_A`, in terms of the level-`n` path. -/
noncomputable def levelSum [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (A : Finset V) (S : Set V) (f : V → ℝ≥0) (p : ℕ → V) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (if p j ∈ S then (f (p j) : ℝ) else 0) *
    killedProduct (fun y => if y ∈ A then 0 else 1) p j

lemma measurable_levelSum [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (A : Finset V) (S : Set V) (f : V → ℝ≥0) : Measurable (levelSum A S f) := by
  refine Measurable.ennreal_tsum fun j => Measurable.mul ?_ (measurable_killedProduct _ j)
  exact (measurable_of_countable fun y =>
    ENNReal.ofReal (if y ∈ S then (f y : ℝ) else 0)).comp (measurable_pi_apply j)

lemma levelSum_eq_sum [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (h : Consistent Gs Y) (A : Finset V) (f : V → ℝ≥0) {n : ℕ}
    (hhit : hitTime (↑A : Set V) (Y n) ≠ ⊤) :
    levelSum A (Gs n) f (Y n) = ∑ a ∈ levelVisits Gs Y (↑A : Set V) n, (f (Yxi Gs Y a) : ℝ≥0∞) := by
  rw [levelSum, levelVisits, Finset.sum_image (fun _ _ _ _ he => addr_injective Gs Y n he),
    Finset.sum_filter, tsum_eq_sum (s := Finset.range (hitIndex (↑A : Set V) (Y n)))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [killedProduct_indicator_eq, if_pos ((survives_iff_lt_hitIndex hhit).2 (Finset.mem_range.mp hj)),
      mul_one, h.Yxi_addr]
    split_ifs
    · exact ENNReal.ofReal_coe_nnreal
    · simp
  · intro j hj
    rw [killedProduct_indicator_eq, if_neg fun hs => hj (Finset.mem_range.mpr
      ((survives_iff_lt_hitIndex hhit).1 hs)), mul_zero]

lemma xiSum_eq_iSup_levelSum [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (h : Consistent Gs Y) (hGs : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n) {A : Finset V} {N : ℕ}
    (hAN : (↑A : Set V) ⊆ Gs N) (hhit : ∀ n, N ≤ n → hitTime (↑A : Set V) (Y n) ≠ ⊤) (f : V → ℝ≥0) :
    xiSum Gs Y (↑A : Set V) (fun y => f y) = ⨆ n, levelSum A (Gs (n + N)) f (Y (n + N)) := by
  have hAn : ∀ n, (↑A : Set V) ⊆ Gs (n + N) := fun n => hAN.trans (hGs (Nat.le_add_left N n))
  have hhit' : ∀ n, hitTime (↑A : Set V) (Y (n + N)) ≠ ⊤ := fun n => hhit _ (Nat.le_add_left N n)
  simp_rw [fun n => levelSum_eq_sum h A f (hhit' n)]
  refine tsum_subtype_eq_iSup_sum (fun a => (f (Yxi Gs Y a) : ℝ≥0∞)) ?_ ?_ ?_
  · refine monotone_nat_of_le_succ fun n a ha => ?_
    rw [mem_levelVisits_iff h hGs (hAn n) (hhit' n)] at ha
    rw [mem_levelVisits_iff h hGs (hAn (n + 1)) (hhit' (n + 1))]
    exact ⟨ha.1, hGs (by omega) ha.2⟩
  · intro n a ha
    exact ((mem_levelVisits_iff h hGs (hAn n) (hhit' n)).1 (Finset.mem_coe.mp ha)).1
  · intro a ha
    obtain ⟨m, hm⟩ := hcov (Yxi Gs Y a)
    exact ⟨m, (mem_levelVisits_iff h hGs (hAn m) (hhit' m)).2 ⟨ha, hGs (Nat.le_add_right m N) hm⟩⟩

end Index

section Coupling

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  (E : G.Exhaustion)

/-- `xiSum` for a finite `A` is a.s. a limit of measurable functions of the coupling. -/
lemma coupling_ae_xiSum_eq (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) {N : ℕ}
    (hAN : (↑A : Set V) ⊆ E.levelSets n₀ N) (f : V → ℝ≥0) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y) =
      ⨆ n, levelSum A (E.levelSets n₀ (n + N)) f (ω (n + N)) := by
  filter_upwards [E.coupling_ae_consistent hG n₀ v,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hAN] with ω hc hhit
  exact xiSum_eq_iSup_levelSum hc (E.levelSets_mono n₀) (E.exists_mem_levelSets n₀) hAN hhit f

/-- `xiSum` is a.e.-measurable for finite `A`. -/
lemma aemeasurable_xiSum (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (f : V → ℝ≥0) :
    AEMeasurable (fun ω => xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y))
      (E.coupling hG n₀ v) := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  refine ⟨_, Measurable.iSup fun n => (measurable_levelSum A _ f).comp (measurable_pi_apply (n + N)),
    coupling_ae_xiSum_eq hG E n₀ v hA hN f⟩

/-- **The bound for `Ξ_A`**, the key estimate behind Paper (2.38):
`E_v[∑_{ξ ∈ Ξ_A} f(X_ξ)] ≤ Cap(v, A)⁻¹ ∑_y π(y) f(y)`, `A` finite and non-empty, `v ∉ A`. -/
theorem lintegral_xiSum_le (n₀ : ℕ) {v : V} {A : Finset V} (hA : A.Nonempty) (hv : v ∉ A) (f : V → ℝ≥0) :
    ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y) ∂E.coupling hG n₀ v ≤
      ENNReal.ofReal (G.Energy (G.energyMin hG (insert v A) (G.indic v)))⁻¹ *
        ∑' y, ENNReal.ofReal (G.pi y) * f y := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  have hCpos := energy_energyMin_indic_pos hG hA hv
  set C := G.Energy (G.energyMin hG (insert v A) (G.indic v)) with hC
  have hmono := E.levelSets_mono n₀
  have hAn : ∀ n, (↑A : Set V) ⊆ E.levelSets n₀ (n + N) := fun n =>
    hN.trans (hmono (Nat.le_add_left N n))
  have hlevel : ∀ n, ∫⁻ ω, levelSum A (E.levelSets n₀ (n + N)) f (ω (n + N)) ∂E.coupling hG n₀ v ≤
      ENNReal.ofReal C⁻¹ * ∑' y, ENNReal.ofReal (G.pi y) * f y := by
    intro n
    have hm : Measurable fun ω : ℕ → ℕ → V => ω (n + N) := measurable_pi_apply _
    rw [← lintegral_map (measurable_levelSum A _ f) hm, E.coupling_map_apply hG n₀ v (n + N)]
    set S := E.Gsub (n₀ + (n + N)) with hS
    have hAS : A ⊆ S := fun y hy => hAn n (Finset.mem_coe.mpr hy)
    have hmem : ∀ y, y ∈ E.levelSets n₀ (n + N) ↔ y ∈ S := fun y => Iff.rfl
    set g : V → ℝ := fun y => if y ∈ E.levelSets n₀ (n + N) then (f y : ℝ) else 0 with hg
    have hg0 : ∀ y, 0 ≤ g y := fun y => by
      simp only [hg]
      split_ifs
      exacts [(f y).2, le_rfl]
    have hgS : ∀ y, y ∉ S → g y = 0 := fun y hy => by simp [hg, hmem, hy]
    have := chainLaw_tsum_before_hit_le hG (E.nonempty (n₀ + (n + N))) A hAS hA hg0 hgS hv
    refine this.trans ?_
    have hsum : 0 ≤ ∑ y ∈ S, G.pi y * g y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (G.pi_nonneg y) (hg0 y)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le)]
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (G.pi_nonneg y) (hg0 y)]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (ENNReal.sum_le_tsum S)
    rw [ENNReal.ofReal_mul (G.pi_nonneg y)]
    gcongr
    simp only [hg]
    split_ifs
    · exact ENNReal.ofReal_coe_nnreal.le
    · simp
  rw [lintegral_congr_ae (coupling_ae_xiSum_eq hG E n₀ v hA hN f)]
  have hae_mono : ∀ n, ∀ᵐ ω ∂E.coupling hG n₀ v, levelSum A (E.levelSets n₀ (n + N)) f (ω (n + N)) ≤
      levelSum A (E.levelSets n₀ (n.succ + N)) f (ω (n.succ + N)) := by
    intro n
    filter_upwards [E.coupling_ae_consistent hG n₀ v,
      Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN] with ω hc hhit
    rw [levelSum_eq_sum hc A f (hhit _ (Nat.le_add_left N n)),
      levelSum_eq_sum hc A f (hhit _ (Nat.le_add_left N n.succ))]
    refine Finset.sum_le_sum_of_subset fun a ha => ?_
    rw [mem_levelVisits_iff hc hmono (hAn n) (hhit _ (Nat.le_add_left N n))] at ha
    rw [mem_levelVisits_iff hc hmono (hAn n.succ) (hhit _ (Nat.le_add_left N n.succ))]
    exact ⟨ha.1, hmono (by omega) ha.2⟩
  have hmeasn : ∀ n, Measurable fun ω : ℕ → ℕ → V =>
      levelSum A (E.levelSets n₀ (n + N)) f (ω (n + N)) := fun n =>
    (measurable_levelSum A _ f).comp (measurable_pi_apply (n + N))
  rw [lintegral_iSup_ae hmeasn hae_mono]
  exact iSup_le hlevel

/-- **Paper Def 2.16, (2.37).** The Green's function `G^A(v, w) = E_v[#{ξ ∈ Ξ_A : X_ξ = w}]`, with the coupling at the base
level `n₀`. -/
noncomputable def greenFn (n₀ : ℕ) (A : Set V) (v w : V) : ℝ≥0∞ :=
  ∫⁻ ω, xiSum (E.levelSets n₀) ω A (fun y => if y = w then 1 else 0) ∂E.coupling hG n₀ v

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- Deterministic Tonelli: `∑_{ξ ∈ Ξ_A} f(X_ξ) = ∑_w f(w) #{ξ ∈ Ξ_A : X_ξ = w}`. -/
lemma xiSum_eq_tsum_mul_count [Countable V] (A : Set V) (f : V → ℝ≥0∞) :
    xiSum Gs Y A f = ∑' w, f w * xiSum Gs Y A (fun y => if y = w then 1 else 0) := by
  simp only [xiSum]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (Yxi Gs Y a)]
  · simp
  · intro w hw
    simp [Ne.symm hw]

/-- **Paper Prop 2.17(1), (2.38), the equality** (Tonelli): `∑_w f(w) G^A(v, w) = E_v[∑_{ξ ∈ Ξ_A} f(X_ξ)]`. -/
theorem tsum_mul_greenFn_eq (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (f : V → ℝ≥0) :
    ∑' w, (f w : ℝ≥0∞) * greenFn hG E n₀ (↑A : Set V) v w =
      ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => f y) ∂E.coupling hG n₀ v := by
  simp_rw [fun ω => xiSum_eq_tsum_mul_count (Gs := E.levelSets n₀) (Y := ω) (↑A : Set V) (fun y => (f y : ℝ≥0∞))]
  have hmeas : ∀ w : V, AEMeasurable (fun ω => xiSum (E.levelSets n₀) ω (↑A : Set V)
      (fun y => if y = w then 1 else 0)) (E.coupling hG n₀ v) := fun w => by
    have := aemeasurable_xiSum hG E n₀ v hA (fun y => if y = w then 1 else 0)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [xiSum]
    refine tsum_congr fun a => ?_
    split_ifs <;> simp
  rw [lintegral_tsum fun w => (hmeas w).const_mul _]
  refine tsum_congr fun w => ?_
  rw [greenFn, lintegral_const_mul'' _ (hmeas w)]

/-- **Paper Prop 2.17(1), (2.38), finiteness**, for `v ∉ A`. Here the function `m` of this statement is the paper's `1/m`: if
`∑_v π(v) m(v) < ∞` and `A` is finite and non-empty, then `E_v[∑_{ξ ∈ Ξ_A} m(X_ξ)] < ∞`. See `lintegral_xiSum_lt_top'` for all `v`. -/
theorem lintegral_xiSum_lt_top (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (hv : v ∉ A) (m : V → ℝ≥0)
    (hm : ∑' y, ENNReal.ofReal (G.pi y) * (m y : ℝ≥0∞) < ⊤) :
    ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑A : Set V) (fun y => m y) ∂E.coupling hG n₀ v < ⊤ :=
  (lintegral_xiSum_le hG E n₀ hA hv m).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)

/-- If the walk starts in `A`, then `Ξ_A` is a.s. empty. -/
lemma coupling_ae_xiBefore_eq_empty (n₀ : ℕ) {v : V} {A : Set V} (hv : v ∈ A) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, xiBefore (E.levelSets n₀) ω A = ∅ := by
  filter_upwards [E.coupling_ae_start hG n₀ v] with ω h0
  refine eq_empty_of_forall_notMem fun a ha => ?_
  refine ha.2 0 (realized_zero _ _) (zero_le_xi a) ?_
  rw [Yxi_zero, h0 0]
  exact hv

end Coupling

end ParameterizedWalk
