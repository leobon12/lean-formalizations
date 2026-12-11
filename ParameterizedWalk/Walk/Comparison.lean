import ParameterizedWalk.Walk.TimeSum

/-!
# Comparison of minimisers with and without killing

Paper Lemma 2.19, (2.45): `|u^φ(v) - h^φ(v)| ≤ sup_B |φ| E_v[∑_{ξ ∈ Ξ_B} b(X_ξ)/π(X_ξ)]`, as an inequality in `ℝ≥0∞`.

* `one_sub_xiProd_le`: `1 - ∏ d ≤ ∑ (1 - d)` over `Ξ_A`, Paper (2.47);
* `ofReal_abs_sub_le_of_finite_support`: the case of a killing with finite support (Step 1);
* `ofReal_abs_sub_le_lintegral_xiSum`: the general case (Step 2).

The integral on the right is the lower integral `∫⁻`; the inequality for it implies the one for any measurable majorant.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

section Deterministic

variable {V : Type*} {Gs : ℕ → Set V} {Y : ℕ → ℕ → V}

lemma one_sub_prod_le_sum {ι : Type*} (F : Finset ι) {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) :
    1 - ∏ i ∈ F, d i ≤ ∑ i ∈ F, (1 - d i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hP0 : 0 ≤ ∏ i ∈ s, d i := Finset.prod_nonneg fun _ _ => h0 _
    have hP1 : ∏ i ∈ s, d i ≤ 1 := Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
    nlinarith [h0 a, h1 a]

/-- Paper (2.47): `1 - ∏_{ξ ∈ Ξ_A} d(X_ξ) ≤ ∑_{ξ ∈ Ξ_A} (1 - d(X_ξ))`. -/
theorem one_sub_xiProd_le {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∀ v, d v ≤ 1) :
    ENNReal.ofReal (1 - xiProd Gs Y A d) ≤ xiSum Gs Y A fun v => ENNReal.ofReal (1 - d v) := by
  set X := xiSum Gs Y A fun v => ENNReal.ofReal (1 - d v) with hX
  by_cases htop : X = ⊤
  · rw [htop]
    exact le_top
  have hfinite : ∀ F : {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A},
      1 - ∏ a ∈ F.1, d (Yxi Gs Y a) ≤ X.toReal := by
    intro F
    refine (one_sub_prod_le_sum F.1 (fun _ => h0 _) (fun _ => h1 _)).trans ?_
    have hle : ∑ a ∈ F.1, ENNReal.ofReal (1 - d (Yxi Gs Y a)) ≤ X := by
      have hsum : ∑ a ∈ F.1, ENNReal.ofReal (1 - d (Yxi Gs Y a)) =
          ∑ a ∈ F.1.subtype (· ∈ xiBefore Gs Y A), ENNReal.ofReal (1 - d (Yxi Gs Y a)) := by
        rw [Finset.sum_subtype_of_mem (fun a => ENNReal.ofReal (1 - d (Yxi Gs Y a)))
          fun a ha => F.2 (Finset.mem_coe.mpr ha)]
      rw [hsum]
      exact ENNReal.sum_le_tsum _
    have := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
      Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h1 _))] at this
  have : Nonempty {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} := ⟨⟨∅, by simp⟩⟩
  have hinf : 1 - X.toReal ≤ xiProd Gs Y A d := le_ciInf fun F => by linarith [hfinite F]
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma xiProd_one (A : Set V) : xiProd Gs Y A (fun _ => (1 : ℝ)) = 1 := by
  have : Nonempty {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} := ⟨⟨∅, by simp⟩⟩
  simp [xiProd]

lemma xiProd_nonneg {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) : 0 ≤ xiProd Gs Y A d := by
  have : Nonempty {F : Finset (ℕ →₀ ℕ) // (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} := ⟨⟨∅, by simp⟩⟩
  exact le_ciInf fun F => Finset.prod_nonneg fun _ _ => h0 _

lemma xiProd_le_one {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) : xiProd Gs Y A d ≤ 1 := by
  have hbdd : BddBelow (range fun F : {F : Finset (ℕ →₀ ℕ) //
      (↑F : Set (ℕ →₀ ℕ)) ⊆ xiBefore Gs Y A} => ∏ a ∈ F.1, d (Yxi Gs Y a)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Finset.prod_nonneg fun _ _ => h0 _⟩
  calc xiProd Gs Y A d ≤ ∏ a ∈ (∅ : Finset (ℕ →₀ ℕ)), d (Yxi Gs Y a) := ciInf_le hbdd ⟨∅, by simp⟩
    _ = 1 := by simp

lemma xiSum_mono_right {A : Set V} {f g : V → ℝ≥0∞} (h : ∀ v, f v ≤ g v) : xiSum Gs Y A f ≤ xiSum Gs Y A g :=
  ENNReal.tsum_le_tsum fun _ => h _

lemma xiSum_antitone_set {A B : Set V} (hAB : A ⊆ B) (f : V → ℝ≥0∞) : xiSum Gs Y B f ≤ xiSum Gs Y A f := by
  simp only [xiSum]
  rw [tsum_subtype (xiBefore Gs Y B) (fun a => f (Yxi Gs Y a)),
    tsum_subtype (xiBefore Gs Y A) (fun a => f (Yxi Gs Y a))]
  exact ENNReal.tsum_le_tsum fun a => indicator_le_indicator_of_subset (xiBefore_mono hAB) (fun _ => zero_le) a

end Deterministic

variable {V : Type*} {G : ConductanceGraph V}

/-- The ratio `b/π`, Paper (2.45). -/
noncomputable def killRatio (G : ConductanceGraph V) (b : V → ℝ≥0) (v : V) : ℝ≥0 := b v / (G.pi v).toNNReal

lemma ofReal_one_sub_killFactor_le [Nontrivial V] (hG : G.toSimpleGraph.Connected) (b : V → ℝ≥0) (v : V) :
    ENNReal.ofReal (1 - killFactor G b v) ≤ (killRatio G b v : ℝ≥0∞) := by
  have hπ := G.pi_pos_of_connected hG v
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : (0 : ℝ) ≤ b v := (b v).coe_nonneg
  have hval : ((killRatio G b v : ℝ≥0) : ℝ) = (b v : ℝ) / G.pi v := by
    rw [killRatio, NNReal.coe_div, Real.coe_toNNReal _ hπ.le]
  have hsum : 0 < G.pi v + b v := add_pos_of_pos_of_nonneg hπ hb
  have heq : 1 - killFactor G b v = (b v : ℝ) / (G.pi v + b v) := by
    rw [killFactor]
    field_simp
    ring
  rw [hval, heq]
  exact div_le_div_of_nonneg_left hb hπ (le_add_of_nonneg_right hb)

section Coupling

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion)

/-- The integrand of Paper (2.17) is a.e.-measurable. -/
lemma aestronglyMeasurable_mul_xiProd (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (φ : V → ℝ) {d : V → ℝ}
    (h0 : ∀ v, 0 ≤ d v) (h1 : ∀ v, d v ≤ 1) :
    AEStronglyMeasurable (fun ω => φ (xiHit (E.levelSets n₀) ω (↑A : Set V)) * xiProd (E.levelSets n₀) ω (↑A : Set V) d)
      (E.coupling hG n₀ v) := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  have hhit := Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n (ω : ℕ → ℕ → V) => φ (hitVertex (↑A : Set V) (ω (N + n))) *
      killProd (↑A : Set V) (restrictWeight (E.levelSets n₀ (N + n)) d) (ω (N + n))) (fun n => ?_) ?_
  · have : Measurable fun p : ℕ → V => φ (hitVertex (↑A : Set V) p) *
        killProd (↑A : Set V) (restrictWeight (E.levelSets n₀ (N + n)) d) p :=
      ((measurable_of_countable φ).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
    exact (this.comp (measurable_pi_apply (N + n))).aestronglyMeasurable
  · filter_upwards [hhit, E.coupling_ae_consistent hG n₀ v] with ω hω hc
    have hmono := E.levelSets_mono n₀
    have hprod := tendsto_killProd_restrictWeight hc hmono (E.exists_mem_levelSets n₀) hN hω h0 h1
    have hprod' := (tendsto_add_atTop_iff_nat (f := fun n => killProd (↑A : Set V)
      (restrictWeight (E.levelSets n₀ n) d) (ω n)) N).2 hprod
    have heq : ∀ n, φ (hitVertex (↑A : Set V) (ω (N + n))) = φ (xiHit (E.levelSets n₀) ω (↑A : Set V)) := fun n => by
      rw [xiHit_eq_hitVertex hc hmono (hN.trans (hmono (Nat.le_add_right N n))) (hω _ (Nat.le_add_right N n))]
    simp_rw [heq]
    have hprod'' : Tendsto (fun n => killProd (↑A : Set V) (restrictWeight (E.levelSets n₀ (N + n)) d) (ω (N + n)))
        atTop (𝓝 (xiProd (E.levelSets n₀) ω (↑A : Set V) d)) := by
      refine hprod'.congr fun n => ?_
      rw [Nat.add_comm]
    exact hprod''.const_mul _

/-- **Paper Lemma 2.19, Step 1**: the case where `b` vanishes off a finite set. -/
theorem ofReal_abs_sub_le_of_finite_support {b : V → ℝ≥0} {B : Set V} (hB : B.Nonempty) (hbB : ∀ x ∈ B, b x = 0)
    {S₀ : Finset V} (hbS : ∀ x, x ∉ S₀ → b x = 0) {φ u h : V → ℝ} {M : ℝ} (hM : ∀ x ∈ B, |φ x| ≤ M)
    (hu : IsKilledMinimizer G b B φ u) (hh : IsKilledMinimizer G (fun _ => 0) B φ h) (n₀ : ℕ) (v : V) :
    ENNReal.ofReal |u v - h v| ≤
      ENNReal.ofReal M * ∫⁻ ω, xiSum (E.levelSets n₀) ω B (fun y => killRatio G b y) ∂E.coupling hG n₀ v := by
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion B
  obtain ⟨a₀, ha₀⟩ := hB
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set A : ℕ → Finset V := fun n => F₀ (n + m₀) with hAdef
  have hAmono : Monotone A := fun m n hmn => hF₀mono (by omega)
  have hAB : ∀ n, (↑(A n) : Set V) ⊆ B := fun n => hF₀B _
  have hAne : ∀ n, (A n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hAcov : ∀ x ∈ B, ∀ᶠ n in atTop, x ∈ A n := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hF₀mono (hn.trans (Nat.le_add_right n m₀)) hm
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a₀ ha₀)
  -- the two limits of Paper Prop 2.9
  have hzero : ∀ c : V → ℝ≥0, (∀ x ∈ B, c x = 0) →
      ∑' x, B.indicator (fun x => ENNReal.ofReal ((c x : ℝ) * φ x ^ 2)) x < ⊤ := by
    intro c hc
    have : ∀ x, B.indicator (fun x => ENNReal.ofReal ((c x : ℝ) * φ x ^ 2)) x = 0 := by
      intro x
      by_cases hx : x ∈ B
      · simp [hx, hc x hx]
      · simp [hx]
    rw [tsum_congr this, tsum_zero]
    exact ENNReal.zero_lt_top
  have hlimU := hu.tendsto_integral_xiProd hG E hM (hzero b hbB) hAB hAne hAcov n₀ v
  have hlimH := hh.tendsto_integral_xiProd hG E hM (hzero _ fun _ _ => rfl) hAB hAne hAcov n₀ v
  have hk0 : killFactor G (fun _ => (0 : ℝ≥0)) = fun _ => (1 : ℝ) := by
    funext y
    have := (G.pi_pos_of_connected hG y).ne'
    simp [killFactor, this]
  simp_rw [hk0, xiProd_one, mul_one] at hlimH
  have hd0 := killFactor_nonneg G b
  have hd1 := killFactor_le_one G b
  set f : V → ℝ≥0∞ := fun y => killRatio G b y with hf
  -- the bound along the sequence
  have hbound : ∀ n, ENNReal.ofReal |∫ ω, φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
        xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b) ∂E.coupling hG n₀ v -
      ∫ ω, φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) ∂E.coupling hG n₀ v| ≤
      ENNReal.ofReal M * ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑(A n) : Set V) f ∂E.coupling hG n₀ v := by
    intro n
    have hm1 := aestronglyMeasurable_mul_xiProd hG E n₀ v (hAne n) φ hd0 hd1
    have hm2 : AEStronglyMeasurable (fun ω => φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V))) (E.coupling hG n₀ v) := by
      have := aestronglyMeasurable_mul_xiProd hG E n₀ v (hAne n) φ (d := fun _ => 1) (fun _ => zero_le_one)
        (fun _ => le_rfl)
      simpa [xiProd_one] using this
    have hbd : ∀ᵐ ω ∂E.coupling hG n₀ v, |φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V))| ≤ M := by
      obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ (A n)
      filter_upwards [E.coupling_ae_consistent hG n₀ v,
        Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v (hAne n) hN] with ω hc hhit
      rw [xiHit_eq_hitVertex hc (E.levelSets_mono n₀) hN (hhit N le_rfl)]
      exact hM _ (hAB n (hitVertex_mem (hhit N le_rfl)))
    have hi2 : Integrable (fun ω => φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V))) (E.coupling hG n₀ v) :=
      Integrable.of_bound hm2 M (hbd.mono fun ω h => by rwa [Real.norm_eq_abs])
    have hi1 : Integrable (fun ω => φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
        xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b)) (E.coupling hG n₀ v) := by
      refine Integrable.of_bound hm1 M (hbd.mono fun ω h => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xiProd_nonneg hd0)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (xiProd_le_one hd0)).trans h
    rw [← integral_sub hi1 hi2]
    have hnorm := enorm_integral_le_lintegral_enorm (μ := E.coupling hG n₀ v)
      (fun ω => φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
        xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b) -
        φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)))
    rw [Real.enorm_eq_ofReal_abs] at hnorm
    refine hnorm.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hbd] with ω hω
    rw [Real.enorm_eq_ofReal_abs]
    have hab : |φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
        xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b) -
        φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V))| ≤
        M * (1 - xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b)) := by
      have heq : φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
          xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b) -
          φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) =
          -(φ (xiHit (E.levelSets n₀) ω (↑(A n) : Set V)) *
            (1 - xiProd (E.levelSets n₀) ω (↑(A n) : Set V) (killFactor G b))) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (xiProd_le_one hd0))]
      exact mul_le_mul_of_nonneg_right hω (sub_nonneg.mpr (xiProd_le_one hd0))
    refine (ENNReal.ofReal_le_ofReal hab).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
    exact (one_sub_xiProd_le hd0 hd1).trans (xiSum_mono_right fun y => ofReal_one_sub_killFactor_le hG b y)
  -- the limit of the right side
  have hsumf : ∑' y, ENNReal.ofReal (G.pi y) * (killRatio G b y : ℝ≥0∞) < ⊤ := by
    rw [tsum_eq_sum (s := S₀) fun y hy => by simp [killRatio, hbS y hy]]
    exact ENNReal.sum_lt_top.2 fun y _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  have hfirst := lintegral_xiSum_lt_top' hG E n₀ v (hAne 0) (killRatio G b) hsumf
  have hBeq : B = ⋃ n, (↑(A n) : Set V) := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨m, hm⟩ => hAB m hm⟩
    obtain ⟨n, hn⟩ := (hAcov x hx).exists
    exact ⟨n, Finset.mem_coe.mpr hn⟩
  have hae0 : ∀ᵐ ω ∂E.coupling hG n₀ v, xiSum (E.levelSets n₀) ω (↑(A 0) : Set V) f ≠ ⊤ :=
    ae_lt_top' (aemeasurable_xiSum hG E n₀ v (hAne 0) (killRatio G b)) hfirst.ne |>.mono fun _ h => h.ne
  have hlimR : Tendsto (fun n => ∫⁻ ω, xiSum (E.levelSets n₀) ω (↑(A n) : Set V) f ∂E.coupling hG n₀ v) atTop
      (𝓝 (∫⁻ ω, xiSum (E.levelSets n₀) ω B f ∂E.coupling hG n₀ v)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun n => aemeasurable_xiSum hG E n₀ v (hAne n) (killRatio G b)) ?_ hfirst.ne ?_
    · exact ae_of_all _ fun ω m n hmn => xiSum_antitone_set (Finset.coe_subset.2 (hAmono hmn)) f
    · filter_upwards [hae0] with ω hω
      refine tendsto_tsum_subtype_of_antitone (g := fun a => f (Yxi (E.levelSets n₀) ω a))
        (fun m n hmn => xiBefore_mono (Finset.coe_subset.2 (hAmono hmn))) (fun a => ?_) hω
      constructor
      · exact fun ha n => xiBefore_mono (hAB n) ha
      · intro ha
        rw [hBeq]
        exact (mem_xiBefore_iUnion (ha 0).1).2 ha
  have hlimL := ENNReal.tendsto_ofReal (hlimU.sub hlimH).abs
  have hlimR' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hlimR (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' hlimL hlimR' hbound

/-- **Paper Lemma 2.19, (2.45).** Let `B` be non-empty, `b = 0` on `B`, `|φ| ≤ M` on `B`. If `u` minimises the energy with killing
`b` subject to `u = φ` on `B`, and `h` minimises the Dirichlet energy subject to `h = φ` on `B`, then
`|u(v) - h(v)| ≤ M E_v[∑_{ξ ∈ Ξ_B} b(X_ξ)/π(X_ξ)]`. -/
theorem ofReal_abs_sub_le_lintegral_xiSum {b : V → ℝ≥0} {B : Set V} (hB : B.Nonempty) (hbB : ∀ x ∈ B, b x = 0) {φ u h : V → ℝ}
    {M : ℝ} (hM : ∀ x ∈ B, |φ x| ≤ M) (hu : IsKilledMinimizer G b B φ u)
    (hh : IsKilledMinimizer G (fun _ => 0) B φ h) (n₀ : ℕ) (v : V) :
    ENNReal.ofReal |u v - h v| ≤
      ENNReal.ofReal M * ∫⁻ ω, xiSum (E.levelSets n₀) ω B (fun y => killRatio G b y) ∂E.coupling hG n₀ v := by
  obtain ⟨F, hFmono, -, hFcov⟩ := exists_finset_exhaustion (univ : Set V)
  -- the truncated killings
  have hsubW : ∀ (k : ℕ) (f : V → ℝ), killedEnergy G ((↑(F k) : Set V).indicator b) B f ≤ killedEnergy G b B f := by
    intro k f
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun x => ?_)
    refine indicator_le_indicator ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact NNReal.coe_le_coe.2 (indicator_le_self _ b x)
  have hex : ∀ k, ∃ U, IsKilledMinimizer G ((↑(F k) : Set V).indicator b) B φ U := fun k =>
    exists_isKilledMinimizer hG hB ⟨u, hu.eqOn, (hsubW k u).trans_lt hu.lt_top⟩
  choose U hU using hex
  have hzero : ∑' x, B.indicator (fun x => ENNReal.ofReal ((b x : ℝ) * φ x ^ 2)) x < ⊤ := by
    have : ∀ x, B.indicator (fun x => ENNReal.ofReal ((b x : ℝ) * φ x ^ 2)) x = 0 := by
      intro x
      by_cases hx : x ∈ B
      · simp [hx, hbB x hx]
      · simp [hx]
    rw [tsum_congr this, tsum_zero]
    exact ENNReal.zero_lt_top
  have hlim : Tendsto (fun k => U k v) atTop (𝓝 (u v)) :=
    hu.tendsto_of_exhaustion hG hB (W := univ) (subset_univ _) hM hzero (A := fun _ => B)
      (Wn := fun k => ↑(F k)) (fun _ => subset_rfl) (fun _ => hB) (fun _ hx => Eventually.of_forall fun _ => hx)
      (fun _ => subset_univ _)
      (fun x _ => by
        obtain ⟨m, hm⟩ := hFcov x (mem_univ x)
        filter_upwards [eventually_ge_atTop m] with k hk
        exact Finset.mem_coe.mpr (hFmono hk hm))
      hU v
  have hstep : ∀ k, ENNReal.ofReal |U k v - h v| ≤
      ENNReal.ofReal M * ∫⁻ ω, xiSum (E.levelSets n₀) ω B (fun y => killRatio G b y) ∂E.coupling hG n₀ v := by
    intro k
    refine (ofReal_abs_sub_le_of_finite_support hG E hB (S₀ := F k) (fun x hx => ?_)
      (fun x hx => indicator_of_notMem (fun h => hx (Finset.mem_coe.mp h)) _) hM (hU k) hh n₀ v).trans ?_
    · by_cases hxF : x ∈ (↑(F k) : Set V)
      · rw [indicator_of_mem hxF, hbB x hx]
      · exact indicator_of_notMem hxF _
    · gcongr
      refine xiSum_mono_right fun y => ?_
      refine ENNReal.coe_le_coe.2 ?_
      exact div_le_div_of_nonneg_right (indicator_le_self _ b y) zero_le
  exact le_of_tendsto' (ENNReal.tendsto_ofReal (hlim.sub_const (h v)).abs) hstep

end Coupling

end ParameterizedWalk
