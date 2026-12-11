import PositiveQMetric.S18.O1LimPinned
import PositiveQMetric.Interfaces.I11Inputs

/-!
# O1-Lim, part 2 (N4.3): Proposition 13.11's cross-level closure on ONE field (QAUDIT-9 §N; ruling Q72)

Paper 3335–3347 (Proposition 13.11): "for each member of a sequence, use its defining LFPP subsequence … diagonal
LFPP pairs have exactly the same subsequential limits". In Lean:

* `o1lim_closure_of` — from `Q > 0`, the five §§8, 10–11 inputs of `s11_lfpp_constructionA`, and the I08/I09/I10
  statements (`SubsequenceCompactness`, `FieldDeterminationStatement`, `ReconstructionStatement`): every sequence of
  canonical rules `E k` has a subsequence `φ` and a canonical `PreStrong` rule `Einf` such that, for almost every field
  `h`, the codes `o1limCode (E (φ k) h)` converge to `o1limCode (Einf h)` (epigraph and every rational pair).
* `o1lim_closure` (in `O1LimHolds.lean`) is §N's N4.3 exactly as typed, from `0 < Q p` alone.

Route (no Skorokhod): (i) `o1lim_pinned` for each `E k` (its own LFPP converges in probability to it on the pinned
field, in code × rational evaluations); (ii) a deterministic late cutoff per `k` (failure `≤ 1/(k+1)` at accuracy
`1/(k+1)`, cutoff `< 1/(k+1)`), so the diagonal cutoffs tend to zero; (iii) `SubsequenceCompactness` along the diagonal,
`FieldDeterminationStatement` and `ReconstructionStatement` give a canonical `PreStrong` `Einf` agreeing with the coupled
limit; (iv) `o1lim_pinned` for `Einf` along the diagonal; the diagonal error passes the convergence to the codes of
`E (φ k)` (triangle inequality), and an almost surely convergent subsequence is extracted.

Only `Canonical` of the members is used (their `PreStrong` is not).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- **Passing a convergence in probability through a diagonal error.** If `X m → G` in probability and the error
between `X m` and `Y m` is at most `1/(j m + 1)` outside a set of measure at most `1/(j m + 1)` with `j → ∞`, then
`Y m → G` in probability. -/
theorem o1lim_tendstoInMeasure_of_diag {Ω T : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
    (μ : Measure Ω) (X Y : ℕ → Ω → T) (G : Ω → T) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (hX : TendstoInMeasure μ X atTop G)
    (herr : ∀ m, μ {ω | (1 : ℝ) / (j m + 1) ≤ dist (X m ω) (Y m ω)} ≤
      ENNReal.ofReal ((1 : ℝ) / (j m + 1))) :
    TendstoInMeasure μ Y atTop G := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hr : Tendsto (fun m => (1 : ℝ) / (j m + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  have hX2 := hX (ε / 2) hε2
  have hsmall : ∀ᶠ m in atTop, (1 : ℝ) / (j m + 1) ≤ ε / 2 :=
    hr.eventually (ge_mem_nhds hε2)
  have hr' : Tendsto (fun m => ENNReal.ofReal ((1 : ℝ) / (j m + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hr
    rwa [ENNReal.ofReal_zero] at this
  have hsum : Tendsto (fun m => ENNReal.ofReal ((1 : ℝ) / (j m + 1)) +
      μ {ω | ε / 2 ≤ dist (X m ω) (G ω)}) atTop (𝓝 0) := by
    simpa using hr'.add hX2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsmall] with m hm
  calc μ {ω | ε ≤ dist (Y m ω) (G ω)}
      ≤ μ ({ω | (1 : ℝ) / (j m + 1) ≤ dist (X m ω) (Y m ω)} ∪
          {ω | ε / 2 ≤ dist (X m ω) (G ω)}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        have := dist_triangle (Y m ω) (X m ω) (G ω)
        have h2 := dist_comm (Y m ω) (X m ω)
        linarith [hcon.1, hcon.2]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (herr m) le_rfl)

variable {p : Parameters}

/-- **N4.3 from its inputs.** Every sequence of canonical rules has a subsequence converging, for almost every field,
in epigraph and at every rational pair, to a canonical `PreStrong` rule. -/
theorem o1lim_closure_of (hQ : 0 < Q p)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε))
    (hcomp : SubsequenceCompactness p) (hdet : FieldDeterminationStatement p)
    (hrec : ReconstructionStatement p) (Ek : ℕ → Rule p) (hEk : ∀ k, Canonical p (Ek k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Einf : Rule p, Canonical p Einf ∧ PreStrong p Einf ∧
      ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
        Tendsto (fun k => o1limCode (Ek (φ k) h)) atTop (𝓝 (o1limCode (Einf h))) := by
  letI := o1limMetric p.d
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  -- (i) each member is the pinned limit of its own LFPP codes
  have hstep : ∀ k, ∃ (ε : ℕ → Scale) (ψ : ℕ → ℕ), Tendsto ε atTop smallScales ∧ StrictMono ψ ∧
      TendstoInMeasure μ (fun n h => o1limLFPP p (ε (ψ n)) h) atTop (fun h => o1limCode (Ek k h)) := by
    intro k
    obtain ⟨hB, ε, C, hC, hEC⟩ := hEk k
    obtain ⟨ψ, hψ, hconv⟩ := o1lim_pinned hQ I1 I2c I3 hI2 hI8 hB hC hEC
    exact ⟨ε, ψ, hC.1, hψ, hconv⟩
  choose ε ψ hε hψ hX using hstep
  -- (ii) late deterministic cutoffs
  have hcut : ∀ k, ∃ n : ℕ, μ {h | (1 : ℝ) / (k + 1) ≤
      dist (o1limLFPP p (ε k (ψ k n)) h) (o1limCode (Ek k h))} ≤ ENNReal.ofReal ((1 : ℝ) / (k + 1)) ∧
      (ε k (ψ k n)).1 < (1 : ℝ) / (k + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / (k + 1) := by positivity
    have h1 := (tendstoInMeasure_iff_dist.mp (hX k)) _ hpos
    have h2 : ∀ᶠ n in atTop, μ {h | (1 : ℝ) / (k + 1) ≤
        dist (o1limLFPP p (ε k (ψ k n)) h) (o1limCode (Ek k h))} ≤
          ENNReal.ofReal ((1 : ℝ) / (k + 1)) :=
      h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hpos))
    have h3 : Tendsto (fun n => (ε k (ψ k n)).1) atTop (𝓝 0) :=
      (tendsto_comap_iff.mp (hε k)).comp (hψ k).tendsto_atTop
    have h4 : ∀ᶠ n in atTop, (ε k (ψ k n)).1 < (1 : ℝ) / (k + 1) := h3.eventually (gt_mem_nhds hpos)
    exact (h2.and h4).exists
  choose n hn hnε using hcut
  set δ : ℕ → Scale := fun k => ε k (ψ k (n k))
  have hδ : Tendsto δ atTop smallScales := by
    apply tendsto_comap_iff.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (δ k).2.le) (fun k => (hnε k).le)
  -- (iii) the diagonal's coupled limit, its Borel version and its PreStrong reconstruction
  obtain ⟨φ₁, C, hφ₁, hC⟩ := hcomp δ hδ
  obtain ⟨D₀, hD₀B, hD₀C⟩ := hdet (δ ∘ φ₁) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀B, δ ∘ φ₁, C, hC, hD₀C⟩
  obtain ⟨Einf, hEinf, hEinfpre, hEinfD₀⟩ := hrec D₀ hD₀
  have hEinfC : ∀ᵐ ω ∂C.P, Einf (C.field ω) = C.metric ω := by
    obtain ⟨-, hP, -, hfm, hflaw, -, -⟩ := hC
    have h1 : ∀ᵐ x ∂C.P.map C.field, Einf x = D₀ x := by rw [hflaw]; exact hEinfD₀
    filter_upwards [ae_of_ae_map hfm.aemeasurable h1, hD₀C] with ω h1 h2
    rw [h1, h2]
  -- (iv) the pinned limit of the diagonal is `Einf`
  obtain ⟨φ₂, hφ₂, hXinf⟩ := o1lim_pinned hQ I1 I2c I3 hI2 hI8 hEinf.1 hC hEinfC
  set j : ℕ → ℕ := fun m => φ₁ (φ₂ m)
  have hj : StrictMono j := hφ₁.comp hφ₂
  have hY : TendstoInMeasure μ (fun m h => o1limCode (Ek (j m) h)) atTop
      (fun h => o1limCode (Einf h)) := by
    refine o1lim_tendstoInMeasure_of_diag μ (fun m h => o1limLFPP p ((δ ∘ φ₁) (φ₂ m)) h) _ _ j
      hj.tendsto_atTop hXinf fun m => ?_
    exact hn (j m)
  obtain ⟨φ₃, hφ₃, hae⟩ := hY.exists_seq_tendsto_ae
  exact ⟨fun m => j (φ₃ m), hj.comp hφ₃, Einf, hEinf, hEinfpre, hae⟩

/-- **N4.3, §N's two-clause form, from its inputs.** -/
theorem o1lim_closure_of' (hQ : 0 < Q p)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε))
    (hcomp : SubsequenceCompactness p) (hdet : FieldDeterminationStatement p)
    (hrec : ReconstructionStatement p) (Ek : ℕ → Rule p) (hEk : ∀ k, Canonical p (Ek k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Einf : Rule p, Canonical p Einf ∧ PreStrong p Einf ∧
      ∀ᵐ h ∂i11Law p,
        Tendsto (fun k => epi (Ek (φ k) h)) atTop (𝓝 (epi (Einf h))) ∧
        ∀ q q' : Fin p.d → ℚ, Tendsto (fun k => Ek (φ k) h (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))
          atTop (𝓝 (Einf h (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))) := by
  obtain ⟨φ, hφ, Einf, h1, h2, hae⟩ :=
    o1lim_closure_of hQ I1 I2c I3 hI2 hI8 hcomp hdet hrec Ek hEk
  exact ⟨φ, hφ, Einf, h1, h2, hae.mono fun h hh => o1lim_tendsto_code_iff.mp hh⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1lim_tendstoInMeasure_of_diag
#print axioms PositiveQMetric.o1lim_closure_of
#print axioms PositiveQMetric.o1lim_closure_of'
