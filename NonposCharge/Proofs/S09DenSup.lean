import NonposCharge.Defs.S02
import LQGMetric.Gaussian.SupTailField
import LQGMetric.Gaussian.FerniqueFinite

/-!
# Concentration of a sum of suprema of Gaussian fields (for Lemma 9.10 (b))

`sup_sum_tail`: for smooth families `u_i` of vectors in `L²` with norm and Lipschitz constant at most `σ`, the sum `∑_i sup_{C_17} |W(u_i(·))|` has mean at most `C σ · #ι`
and Gaussian tails with the variance proxy `sup ‖∑ ± u_i(x_i)‖²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem isCompact_cbox17 : IsCompact (cbox (0 : Space d) 17) := by
  have h : cbox (0 : Space d) 17 = (WithLp.toLp 2) '' (Icc (fun _ => (-17 : ℝ)) (fun _ => (17 : ℝ)) : Set (Fin d → ℝ)) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ⟨fun i => ?_, fun i => ?_⟩, rfl⟩
      · have := (abs_le.1 (hx i)).1; simpa using this
      · have := (abs_le.1 (hx i)).2; simpa using this
    · rintro ⟨y, hy, rfl⟩ i
      have h1 := hy.1 i
      have h2 := hy.2 i
      simpa using abs_le.2 ⟨h1, h2⟩
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem zero_mem_cbox17 : (0 : Space d) ∈ cbox (0 : Space d) 17 := fun i => by simp

/-- The sign `±1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- The parameter set `C_17 × {±1}`. -/
abbrev SgBox (d : ℕ) := cbox (0 : Space d) 17 × Bool

instance : CompactSpace (cbox (0 : Space d) 17) := isCompact_iff_compactSpace.1 isCompact_cbox17
instance : Nonempty (cbox (0 : Space d) 17) := ⟨⟨0, zero_mem_cbox17⟩⟩

/-- `sup_{C_17} |f|`. -/
def supBox (f : Space d → ℝ) : ℝ := ⨆ x : cbox (0 : Space d) 17, |f x|

theorem le_supBox {f : Space d → ℝ} (hf : Continuous f) {x : Space d} (hx : x ∈ cbox (0 : Space d) 17) : |f x| ≤ supBox f :=
  le_ciSup (f := fun x : cbox (0 : Space d) 17 => |f x|)
    (isCompact_range (hf.comp continuous_subtype_val).abs).bddAbove ⟨x, hx⟩

theorem exists_supBox {f : Space d → ℝ} (hf : Continuous f) :
    ∃ p : SgBox d, sg p.2 * f p.1 = supBox f := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := cbox (0 : Space d) 17))
    (hf.comp continuous_subtype_val).abs.continuousOn
  have h : supBox f = |f x| := le_antisymm (ciSup_le fun y => hx (mem_univ y)) (le_supBox hf x.2)
  rcases le_total 0 (f x) with h0 | h0
  · exact ⟨(x, true), by simp [sg, h, abs_of_nonneg h0]⟩
  · exact ⟨(x, false), by simp [sg, h, abs_of_nonpos h0]⟩

theorem sg_mul_le_supBox {f : Space d → ℝ} (hf : Continuous f) (p : SgBox d) : sg p.2 * f p.1 ≤ supBox f := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sg, one_mul]
  exact le_supBox hf p.1.2

theorem iSup_sg_eq {f : Space d → ℝ} (hf : Continuous f) : ⨆ p : SgBox d, sg p.2 * f p.1 = supBox f := by
  refine le_antisymm (ciSup_le fun p => sg_mul_le_supBox hf p) ?_
  obtain ⟨p, hp⟩ := exists_supBox hf
  rw [← hp]
  exact le_ciSup (f := fun p : SgBox d => sg p.2 * f p.1)
    ⟨supBox f, by rintro _ ⟨q, rfl⟩; exact sg_mul_le_supBox hf q⟩ p

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The constant of the mean. -/
def supC (d : ℕ) : ℝ := 20 * √5 * √(34 * d + 4) * √(((d + 1 : ℕ) + 1) * 34)

theorem supC_nonneg (d : ℕ) : 0 ≤ supC d := by unfold supC; positivity

theorem continuous_sg : Continuous fun p : SgBox d => sg p.2 := (continuous_of_discreteTopology (f := sg)).comp continuous_snd

/-- The mean of one supremum. -/
theorem integrable_supBox (hW : IsWhiteNoise P W) {u : Space d → WhiteNoiseIndex d} {Y : Space d → Ω → ℝ}
    (hYc : ∀ ω, Continuous fun x => Y x ω) (hY : ∀ x, Y x =ᵐ[P] W (u x)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hu : ∀ x ∈ cbox (0 : Space d) 17, ‖u x‖ ≤ σ)
    (hu' : ∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, ‖u x - u y‖ ≤ σ * ‖x - y‖) :
    Integrable (fun ω => supBox fun x => Y x ω) P ∧ ∫ ω, supBox (fun x => Y x ω) ∂P ≤ supC d * σ := by
  set F : SgBox d → WhiteNoiseIndex d := fun p => sg p.2 • u p.1
  set X : SgBox d → Ω → ℝ := fun p ω => sg p.2 * Y p.1 ω
  have hXF : ∀ p, X p =ᵐ[P] W (F p) := fun p => by
    filter_upwards [hY p.1, hW.smul_ae (sg p.2) (u p.1)] with ω h1 h2
    simp only [X, F, h1, h2]
  have hX : IsGaussianProcess X P := (hW.isGaussianProcess_comp F).congr fun p => (hXF p).symm
  have hXc : ∀ ω, Continuous fun p => X p ω := fun ω =>
    continuous_sg.mul ((hYc ω).comp (continuous_subtype_val.comp continuous_fst))
  have h0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by rw [integral_congr_ae (hXF p)]; exact hW.integral_eq_zero _
  have hinc : ∀ p q, ∫ ω, (X p ω - X q ω) ^ 2 ∂P = ‖F p - F q‖ ^ 2 := fun p q => by
    have h1 : (fun ω => (X p ω - X q ω) ^ 2) =ᵐ[P] fun ω => W (F p - F q) ω ^ 2 := by
      filter_upwards [hXF p, hXF q, hW.sub_ae (F p) (F q)] with ω h1 h2 h3
      rw [h1, h2, h3]
    rw [integral_congr_ae h1, ← hW.variance_eq (F p - F q),
      variance_of_integral_eq_zero (hW.measurable _).aemeasurable (hW.integral_eq_zero _)]
  set pt : SgBox d → Fin (d + 1) → ℝ := fun p => Fin.cons (if p.2 then 1 else 0) (WithLp.ofLp (p.1 : Space d))
  have hco : ∀ (p q : SgBox d) (i : Fin d), |(p.1 : Space d) i - (q.1 : Space d) i| ≤ 34 := fun p q i => by
    have h1 := p.1.2 i
    have h2 := q.1.2 i
    simp only [PiLp.zero_apply, sub_zero] at h1 h2
    have := abs_sub (p.1.1 i) (q.1.1 i)
    linarith
  have hpt : ∀ p q, ‖pt p - pt q‖ ≤ 34 := fun p q => by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rcases p with ⟨p, _ | _⟩ <;> rcases q with ⟨q, _ | _⟩ <;> simp [pt]
    · simpa [pt] using hco p q i
  have hbd : ∀ p q, ‖F p - F q‖ ^ 2 ≤ (σ * √(34 * d + 4)) ^ 2 * ‖pt p - pt q‖ := by
    intro p q
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hn := norm_nonneg (pt p - pt q)
    by_cases hb : p.2 = q.2
    · have h1 : ‖F p - F q‖ = ‖u p.1 - u q.1‖ := by
        simp only [F, hb]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
      have h2 : ‖(p.1 : Space d) - q.1‖ ^ 2 ≤ d * 34 * ‖pt p - pt q‖ := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i, ‖((p.1 : Space d) - q.1) i‖ ^ 2 ≤ ∑ _i : Fin d, 34 * ‖pt p - pt q‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h3 : ‖((p.1 : Space d) - q.1) i‖ ≤ ‖pt p - pt q‖ := by
                simpa [pt] using norm_le_pi_norm (pt p - pt q) i.succ
              rw [sq]
              exact mul_le_mul (by simpa using hco p q i) h3 (norm_nonneg _) (by norm_num)
          _ = _ := by simp; ring
      calc ‖F p - F q‖ ^ 2 ≤ (σ * ‖(p.1 : Space d) - q.1‖) ^ 2 := by
            rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (hu' _ p.1.2 _ q.1.2) 2
        _ = σ ^ 2 * ‖(p.1 : Space d) - q.1‖ ^ 2 := by ring
        _ ≤ σ ^ 2 * (d * 34 * ‖pt p - pt q‖) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg σ) hn]
    · have h1 : 1 ≤ ‖pt p - pt q‖ := by
        have h3 := norm_le_pi_norm (pt p - pt q) 0
        rcases p with ⟨p, _ | _⟩ <;> rcases q with ⟨q, _ | _⟩ <;> simp_all [pt]
      have h2 : ‖F p - F q‖ ≤ 2 * σ := by
        refine (norm_sub_le _ _).trans ?_
        simp only [F, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
        linarith [hu _ p.1.2, hu _ q.1.2]
      calc ‖F p - F q‖ ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = σ ^ 2 * 4 * 1 := by ring
        _ ≤ σ ^ 2 * (34 * d + 4) * ‖pt p - pt q‖ := by gcongr; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hfin : ∀ (n : ℕ) (t : Fin (n + 1) → SgBox d), ∫ ω, (⨆ i, X (t i) ω) ∂P ≤ supC d * σ := fun n t => by
    refine (LQGMetric.SupTail.integral_iSup_family_le hX h0 (Nat.succ_pos n) t pt (L := σ * √(34 * d + 4)) (a := 34)
      (by positivity) (fun i j => hpt _ _) fun i j => by rw [hinc]; exact hbd _ _).trans (le_of_eq ?_)
    rw [supC]; ring
  have h := LQGMetric.SupTail.integrable_iSup_of_continuous hX hXc hfin
  have he : (fun ω => ⨆ p, X p ω) = fun ω => supBox fun x => Y x ω := funext fun ω => iSup_sg_eq (hYc ω)
  rwa [he] at h

/-- **Concentration of the sum of the suprema.** -/
theorem sup_sum_tail (hW : IsWhiteNoise P W) {ι : Type*} [Fintype ι] {u : ι → Space d → WhiteNoiseIndex d}
    {Y : ι → Space d → Ω → ℝ} (hYc : ∀ i ω, Continuous fun x => Y i x ω) (hY : ∀ i x, Y i x =ᵐ[P] W (u i x)) {σ Λ : ℝ}
    (hσ : 0 ≤ σ) (hu : ∀ i, ∀ x ∈ cbox (0 : Space d) 17, ‖u i x‖ ≤ σ)
    (hu' : ∀ i, ∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, ‖u i x - u i y‖ ≤ σ * ‖x - y‖)
    (hΛ : ∀ (s : ι → ℝ) (x : ι → Space d), (∀ i, |s i| = 1) → (∀ i, x i ∈ cbox (0 : Space d) 17) →
      ‖∑ i, s i • u i (x i)‖ ^ 2 ≤ Λ ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | supC d * σ * Fintype.card ι + r ≤ ∑ i, supBox fun x => Y i x ω} ≤ Real.exp (-r ^ 2 / (2 * Λ ^ 2)) := by
  set F : (ι → SgBox d) → WhiteNoiseIndex d := fun t => ∑ i, sg (t i).2 • u i (t i).1
  set X : (ι → SgBox d) → Ω → ℝ := fun t ω => ∑ i, sg (t i).2 * Y i (t i).1 ω
  have hXF : ∀ t, X t =ᵐ[P] W (F t) := fun t => by
    have h1 : ∀ᵐ ω ∂P, ∀ i, Y i (t i).1 ω = W (u i (t i).1) ω := ae_all_iff.2 fun i => hY i _
    filter_upwards [h1, hW.sum_smul_ae (fun i => u i (t i).1) fun i => sg (t i).2] with ω h1 h2
    simp only [X, F, h1, h2]
  have hX : IsGaussianProcess X P := (hW.isGaussianProcess_comp F).congr fun p => (hXF p).symm
  have hXc : ∀ ω, Continuous fun t => X t ω := fun ω => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_sg.comp (continuous_apply i)).mul
      ((hYc i ω).comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))))
  have h0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by rw [integral_congr_ae (hXF p)]; exact hW.integral_eq_zero _
  have hv : ∀ t, Var[X t; P] ≤ Λ ^ 2 := fun t => by
    rw [variance_congr (hXF t), hW.variance_eq]
    exact hΛ _ _ (fun i => abs_sg _) fun i => (t i).1.2
  have hS : (fun ω => ⨆ t, X t ω) = fun ω => ∑ i, supBox fun x => Y i x ω := by
    funext ω
    have hle : ∀ t, X t ω ≤ ∑ i, supBox fun x => Y i x ω := fun t =>
      Finset.sum_le_sum fun i _ => sg_mul_le_supBox (hYc i ω) (t i)
    refine le_antisymm (ciSup_le hle) ?_
    choose t ht using fun i => exists_supBox (hYc i ω)
    calc ∑ i, supBox (fun x => Y i x ω) = X t ω := Finset.sum_congr rfl fun i _ => (ht i).symm
      _ ≤ _ := le_ciSup (f := fun t => X t ω) ⟨_, by rintro _ ⟨q, rfl⟩; exact hle q⟩ t
  have h1 := fun i => integrable_supBox hW (hYc i) (hY i) hσ (hu i) (hu' i)
  have hint : Integrable (fun ω => ⨆ t, X t ω) P := by rw [hS]; exact integrable_finsetSum _ fun i _ => (h1 i).1
  have hM : ∫ ω, (⨆ t, X t ω) ∂P ≤ supC d * σ * Fintype.card ι := by
    rw [hS, integral_finsetSum _ fun i _ => (h1 i).1]
    refine (Finset.sum_le_sum fun i _ => (h1 i).2).trans (le_of_eq ?_)
    simp; ring
  have h := LQGMetric.SupTail.tail_iSup_le hX h0 hXc hint hM hv hr
  have hS' : ∀ ω, ⨆ t, X t ω = ∑ i, supBox fun x => Y i x ω := fun ω => congrFun hS ω
  simpa only [hS'] using h

end NonposCharge.Proofs
