import AlmostSureLFPP.SkelC5

/-!
# Part C, rigidity in dimension `d ≥ 3`: words for the rows; exact statements of C9, C10b

**Rows.** `S` is a noise with kernel `K`, `H_t = S.sharp t` its field of the scales `[2^{-t},1]`. The world is `wld S hd hS θ`: the noise world (`θ = false`), or the field world of `S.hp .sphere` (`θ = true`, convolution of the full field). `S.fin θ o t` is the cutoff field without the scales `> 1` and the pinning constant.
The row of a cutoff `o` with the unit `a` at the depth `t` is a point of the library's space `Env d`: the ratios `2^{χj}` for `D` and `a_{t-j}/a_t` for the cutoff, and the laws of `(W, D̄, T̄_{t-j}/a_{t-j})`, `j = 0,1,…`, all metrics by their internal metrics on polycubes.
The set of all limits of rows, `Rws.rowSet`, its scale data `Rws.rowSys` and the statements C6, C7, C8 (`Rws.StC6`, `Rws.StC7`, `Rws.StC8`) are in `RwsDef.lean`. The assembly C10 is `c1_of_ch` in `SkelChSeamC.lean`, the statement of C10a is `StC10ac` in `SkelChC.lean`.

(S5), (S6) are `S5`, `S6`, the last two clauses of `IsScaleFamily`; C7 is "S5, S6 ⇒ `IsScaleFamily`" and C8 is S5 and S6. Averages over levels are `World.AvgLm`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### Rows -/

section Rows
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the noise world of `S`, or the field world of its pinned field -/
def wld [IsProbabilityMeasure P] (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) : Bool → World (d := d) P
  | false => .noise hd K S hS
  | true => .field (S.hp .sphere) (S.isNormalizedLGF_h hd)

/-- the cutoff field at the depth `t`, without the scales `> 1` -/
def finF (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) (ω : Ω) : C(Space d, ℝ) :=
  match θ, o with
  | _, none => S.sharp t ω
  | false, some κ => mollifiedField κ (dep t) (ofCont (S.sharp t ω))
  | true, some κ => mollifiedField κ (dep t) (S.Hfine ω)

/-- the row of the cutoff `o` with the unit `a` at the depth `t` -/
def row (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) : Env d :=
  (fun j => twoPow (chi K ψ * j), fun j => toPos (a (dep (t - j : ℝ≥0))) * (toPos (a (dep t)))⁻¹,
    fun j => S.lawWith fun ω => ((S.barMet D ω).fam, (pathMet ψ (nfld ψ (a (dep (t - j : ℝ≥0))) (finF S θ o (t - j) ω))).fam))

theorem row_shift (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) : row S θ ψ D o a (t - 1) = envShift (row S θ ψ D o a t) := by
  have h : ∀ j : ℕ, t - 1 - (j : ℝ≥0) = t - ((j + 1 : ℕ) : ℝ≥0) := fun j => by rw [tsub_tsub]; push_cast; rw [add_comm]
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · refine Subtype.ext ?_
    show (2 : ℝ) ^ (chi K ψ * j) = (2 : ℝ) ^ (chi K ψ * ((j + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (chi K ψ * ((1 : ℕ) : ℝ)))⁻¹
    rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  · simp only [row, envShift, h, Nat.cast_one]
    group
  · simp only [row, envShift, h]

end Rows

/-- clause (S5) of `IsScaleFamily` -/
def S5 {O : Type*} (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) : Prop := ∀ p₀ : ℝ, 0 < p₀ → ∃ L : ℕ, ∀ (ω : O) (V : A.Field K ω) (b : ℕ),
  A.law ω {p | ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ ENNReal.ofReal p₀

/-- clause (S6) of `IsScaleFamily` -/
def S6 {O : Type*} (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) : Prop := ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ (ω : O) (V : A.Field K ω) (b J : ℕ), 1 ≤ J →
  A.law ω {p | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (V.1.levels p) 0 b) l ∧
    ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤ labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 0 b (x, y) ∧
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤ labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J)))

/-! ### C6 to C9 -/

/-- the common hypothesis of C6 to C9 and the quantifiers in front of it: `X S hS θ o ρ v` is the conclusion, for the units `a n` = medians of the shell crossing, constant `C(Λ)` -/
def OnRows (d : ℕ) [NeZero d] (X : ∀ (_ : 3 ≤ d) (K : NoiseKernel d) (_ _ _ : ℝ) (_ : Distribution d → LSCMetric (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (_ : HasJointSharpField S) (_ : Bool) (_ : ℕ → Option (Mollifier d)) (_ : ℕ → ℝ), Prop) : Prop :=
  ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool) (o : ℕ → Option (Mollifier d)) (ρ v : ℕ → ℝ),
      (wld S hd hS θ).Seq o ψ (fun n => (wld S hd hS θ).med (o n) ψ s) D Λ p₀ ρ v → X hd K ψ s C D P S hS θ o v

/-- **C9 (AVERAGE)**: the averages over the levels of the probability that the local match fails tend to `0`. (An invariant law on the rows by Krylov-Bogoliubov; `normalized_scaleSystem`, `rigidity`: `E = c(e) D`; `c = 1` because the medians are `1` and D1, D2; `{E = D}` is closed; B7. Pattern `Proofs.S12Clo`, `Clo12.avg_tendsto_zero`.) -/
def StC9 (d : ℕ) [NeZero d] : Prop := OnRows d fun hd _ ψ s _ D _ _ _ _ S hS θ o v => (wld S hd hS θ).AvgLm o ψ (fun n => (wld S hd hS θ).med (o n) ψ s) D v

/-- **C7 + C8**: an invariant law on the rows gives a scale system, the hypothesis of `normalized_scaleSystem`. -/
theorem system_of {K : NoiseKernel d} {ψ : ℝ} {O : Type*} [TopologicalSpace O] [MeasurableSpace O] [CompactSpace O] [MetrizableSpace O] [BorelSpace O] {A : ScaleData d O} (hs : Continuous A.shift) (hk : ∀ j, Continuous (A.kD j) ∧ Continuous (A.kE j)) (hl : Measurable A.law)
    (hF : S5 K ψ A → S6 K ψ A → IsScaleFamily K ψ A) (h5 : S5 K ψ A) (h6 : S6 K ψ A) (Pi : Measure O) [IsProbabilityMeasure Pi] (hinv : Pi.map A.shift = Pi) : IsScaleSystem K ψ A Pi := by
  let _ : MetricSpace O := metrizableSpaceMetric O
  have : SecondCountableTopology O := inferInstance
  exact { hF h5 h6 with
    borel := inferInstance
    measurable_kD := fun j => (hk j).1.measurable
    measurable_kE := fun j => (hk j).2.measurable
    measurable_law := hl
    probability := inferInstance
    invariant := ⟨hs.measurable, hinv⟩ }

/-! ### C10 -/

/-- **C10b (only the law of the world counts)**: two worlds with the same kernel, on any two probability spaces, give the same units and the same probabilities to the events of the package and of the tests, at the depths `v ≥ 0`. (`B0L`: the laws of `(h, W.cut o ε)` agree; the events are null-measurable by the coding of B1. In B8, C9 the probability is the one of the world itself, but the rows need a noise: a field world is replaced by the field world of a noise.) -/
def StC10b (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), 0 < ψ → IsLQGMetric ψ q D → ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (W : World (d := d) P) (W' : World (d := d) P'), W.ker = W'.ker →
  ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ v : ℝ, 0 ≤ v → (∀ s : ℝ, W.med o ψ s (dep v) = W'.med o ψ s (dep v)) ∧ ∀ a a' : Scale → ℝ, 0 < a (dep v) → a (dep v) = a' (dep v) →
    (∀ Λ p : ℝ, W.Pkg o ψ a D Λ p v → W'.Pkg o ψ a' D Λ p v) ∧ ∀ (t : Tst) (B : ℝ), P (W.badHyp o ψ a D t B v) = P' (W'.badHyp o ψ a' D t B v)

theorem adm_congr {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : World (d := d) P} {W' : World (d := d) P'} (h : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) : W'.Adm o ρ₀ := by
  match W, W', o, h, ho with
  | .field _ _, .field _ _, some _, _, ho => exact ho
  | .noise _ _ _ _, .noise _ _ _ _, none, _, _ => trivial
  | .noise _ _ _ _, .noise _ _ _ _, some _, _, ho => exact ho

omit [NeZero d] in
/-- it is enough to have convergence for the tail of a sequence -/
theorem ConvSeq.of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℝ} {φ : ℕ → Ω → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} (N : ℕ) (h : ConvSeq P ψ (fun n => φ (n + N)) D) : ConvSeq P ψ φ D := fun s hs => by
  have h1 : ∀ k, k + N ≤ s (k + N) := fun k => hs.id_le (k + N)
  obtain ⟨t, ht, H⟩ := h (fun k => s (k + N) - N) fun a b hab => by
    have h2 := h1 a; have h3 : s (a + N) < s (b + N) := hs (by omega)
    show s (a + N) - N < s (b + N) - N
    omega
  refine ⟨fun n => t n + N, fun a b hab => Nat.add_lt_add_right (ht hab) N, H.mono fun ω hω => ?_⟩
  have e : ∀ n, s (t n + N) - N + N = s (t n + N) := fun n => by have := h1 (t n); omega
  simpa only [e] using hω

theorem lowerMed_nfld {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : Option (Mollifier d)) {ψ s v : ℝ} (hψ : 0 < ψ) (hm : 0 < W.med o ψ s (dep v)) :
    lowerMed P (fun ω => crossT (lfppDist ψ (W.φ o ψ (W.med o ψ s) v ω)) s (2 * s)) = 1 := by
  have h0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hm)).ne'
  have e : ∀ ω, crossT (lfppDist ψ (W.φ o ψ (W.med o ψ s) v ω)) s (2 * s) = ENNReal.ofReal (W.med o ψ s (dep v))⁻¹ * crossT (lfppDist ψ (W.cut o (dep v) ω)) s (2 * s) := fun ω => by
    have : (lfppDist ψ (W.φ o ψ (W.med o ψ s) v ω)) = fun p => ENNReal.ofReal (W.med o ψ s (dep v))⁻¹ * lfppDist ψ (W.cut o (dep v) ω) p := funext fun p => lfppDist_nfld hψ hm _ p
    rw [this]; exact setDist_mul _ h0 ENNReal.ofReal_ne_top _ _ _
  simp only [e]
  rw [lowerMed_mul h0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_toReal (a := lowerMed P fun ω => crossT (lfppDist ψ (W.cut o (dep v) ω)) s (2 * s)) fun h => by simp [World.med, h] at hm]
  rw [← ENNReal.ofReal_mul (inv_pos.2 hm).le]
  show ENNReal.ofReal ((W.med o ψ s (dep v))⁻¹ * W.med o ψ s (dep v)) = 1
  rw [inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

end AlmostSureLFPP.Skel
