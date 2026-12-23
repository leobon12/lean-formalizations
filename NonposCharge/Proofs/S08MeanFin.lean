import NonposCharge.Proofs.S08MeanAsm

/-!
# Proposition 8.5 (`prop:conc`), part 20: the inequality for finitely many graphs and coordinates

`psi θ x = g_κ(τ_u (h + ⟨V x,k⟩))`, `θ = (h,u)`; `mpsi` is its gradient in the noise, without the marks. `finite_step`: Lemma 8.4 for these functions, for an event of the first `N` coordinates of the noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

section Generic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {F : Y → Z → ℝ}

theorem meas_comp₁ (hF : Measurable fun p : Y × Z => F p.1 p.2) {g : X → Y} (hg : Measurable g) : Measurable fun z : X × Z => F (g z.1) z.2 :=
  hF.comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem meas_sec (hF : Measurable fun p : Y × Z => F p.1 p.2) (q : Z) : Measurable fun y => F y q := hF.comp (measurable_id.prodMk measurable_const)

end Generic

variable {d : ℕ} {K : NoiseKernel d}
variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)
variable {N : ℕ} (e : Fin N → WhiteNoiseIndex d)

/-- `g_κ(τ_u (h + ⟨V x,k⟩))` -/
def psi (θ : Fld d × Space d) (x : GSpace N) : ℝ := gk S ξ η a M G k (sh θ.2 (θ.1 + kf K (Vb e x)))

/-- `𝖬` at the same field -/
def mpsi (x : GSpace N) (θ : Fld d × Space d) (q : ℝ × Space d) : ℝ := M0 S ξ η a M G k (θ.2, sh θ.2 (θ.1 + kf K (Vb e x))) q

variable {S ξ η a M G k e}

theorem continuous_psi (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Continuous (Function.uncurry (psi S ξ η a M G k e)) := by
  have h1 : Continuous fun z : (Fld d × Space d) × GSpace N => (z.1.2, z.1.1 + kf K (Vb e z.2)) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.add ((continuous_kf K).comp ((Vb e).continuous.comp continuous_snd)))
  exact (continuous_gk hξ hM hG).comp (continuous_sh.comp h1)

theorem lip_psi (he : Orthonormal ℝ e) {L : ℝ≥0} (hL : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d), |gk S ξ η a M G k (h + kf K v) - gk S ξ η a M G k (h + kf K v')| ≤ L * ‖v - v'‖)
    (θ : Fld d × Space d) : LipschitzWith L (psi S ξ η a M G k e θ) := LipschitzWith.of_dist_le_mul fun x y => by
  have h1 := hL (sh θ.2 θ.1) (tr θ.2 (Vb e x)) (tr θ.2 (Vb e y))
  rw [← sh_add_kf, ← sh_add_kf, ← map_sub, LinearIsometryEquiv.norm_map, ← map_sub, norm_Vb he] at h1
  rw [Real.dist_eq, dist_eq_norm]; exact h1

theorem measurable_mpsi (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (he : Orthonormal ℝ e) :
    Measurable fun z : (GSpace N × (Fld d × Space d)) × (ℝ × Space d) => mpsi S ξ η a M G k e z.1.1 z.1.2 z.2 := by
  have h1 := (law_sh S he M.m).measurable
  have h2 := meas_comp₁ (F := M0 S ξ η a M G k) (measurable_M0 hξ hM hG) h1
  unfold mpsi
  exact h2

theorem grad_psi (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {c : ℝ} (hc : 0 < c)
    (hmk : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d) (A : Set (Space d)), mk S ξ η M (h + kf K v) A ≤ Real.exp (c * M.lam * ‖v - v'‖) * mk S ξ η M (h + kf K v') A)
    {R : ℝ} (hR : IsKernelRadius K R) (he : Orthonormal ℝ e) (Λ : Measure (Fld d)) :
    ∀ᵐ θ ∂(Λ.prod (uni d M.m)), ∀ x, DifferentiableAt ℝ (psi S ξ η a M G k e θ) x → ∀ h,
      |fderiv ℝ (psi S ξ η a M G k e θ) x h - ∑ i, h i * ∫ q, mpsi S ξ η a M G k e x θ q * e i q| ≤ c * M.lam * ‖h‖ := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (uni_mem (d := d) M.m)] with θ hθ x hdx h
  have h1 := grad_Mk (S := S) (η := η) (a := a) (k := k) hξ hM hG hc hmk hR he hθ θ.1 x hdx h
  have h2 : ∀ q, mpsi S ξ η a M G k e x θ q = Mk S ξ η a M G k θ.2 (sh θ.2 (θ.1 + kf K (Vb e x))) q := fun q => by
    rw [mpsi, M0, indicator_of_mem hθ]
  simp only [h2]
  exact h1

theorem hyp_mpsi (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (he : Orthonormal ℝ e) (q : ℝ × Space d) :
    hypInt ((stdGaussian (GSpace N)).prod ((P.map (perp S e)).prod (uni d M.m))) (fun p => mpsi S ξ η a M G k e p.1 p.2 q) =
      hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η a M G k p q) := by
  have hlaw := law_sh S he M.m
  have h1 : Measurable fun p : Space d × Fld d => M0 S ξ η a M G k p q := meas_sec (F := M0 S ξ η a M G k) (measurable_M0 hξ hM hG) q
  rw [← hlaw.map_eq, hyp_map _ hlaw.measurable h1]
  rfl

theorem integral_psi (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (Λ : Measure (Fld d)) [IsProbabilityMeasure Λ] (x : GSpace N) :
    ∫ θ, psi S ξ η a M G k e θ x ∂(Λ.prod (uni d M.m)) = ∫ h, gbk S ξ η a M G k (h + kf K (Vb e x)) ∂Λ := by
  have h1 : Measurable fun θ => psi S ξ η a M G k e θ x := ((continuous_psi hξ hM hG).comp (Continuous.prodMk_left x)).measurable
  rw [integral_prod _ (Integrable.of_bound h1.aestronglyMeasurable (cap S ξ η M) (ae_of_all _ fun p => abs_gk_le hξ hM hG _))]
  rfl

/-- **The inequality for finitely many graphs and coordinates.** -/
theorem finite_step (K : NoiseKernel d) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ η : ℝ} {a : ℕ} {M : MarkData d} {G : ℕ → Set (Space d)} {k : ℕ},
    0 < ξ → M.Valid → (∀ l, G l ∈ segGraphs d) → ∀ {V : ℝ}, 0 ≤ V →
      ∫⁻ q, hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η a M G k p q) ≤ ENNReal.ofReal V →
      ∀ {N : ℕ} {φ : GSpace N → ℝ}, Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∀ {p : ℝ}, ∫ ω, φ (xi S.W (eb d N) ω) ∂P = p → 0 < p →
        ∫ ω, gk S ξ η a M G k (lev S ω) ∂P ≤ 1 / p * ∫ ω, gbk S ξ η a M G k (lev S ω) * φ (xi S.W (eb d N) ω) ∂P +
          C * M.lam * √(Real.log (Real.exp 1 / p)) + √(V / p) := by
  obtain ⟨C, hC, havg⟩ := avg_ineq
  obtain ⟨c, hc, hmk⟩ := exists_mk_lip K
  refine ⟨C * c, by positivity, fun {Ω _ P} S {ξ η a M G k} hξ hM hG {V} hV0 hV {N φ} hφ hφ1 {p} hp hp0 => ?_⟩
  have hPp := S.whiteNoise.isProbabilityMeasure
  have he := orthonormal_eb (d := d) N
  have := isProb_perp S (eb d N)
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K M.n
  obtain ⟨L, hL⟩ := exists_gk_lip (S := S) (η := η) (a := a) (k := k) hξ hM hG
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hVV : ∫⁻ q, hypInt ((stdGaussian (GSpace N)).prod ((P.map (perp S (eb d N))).prod (uni d M.m))) (fun p => mpsi S ξ η a M G k (eb d N) p.1 p.2 q) ≤ ENNReal.ofReal V := by
    simp only [hyp_mpsi hξ hM hG he]; exact hV
  have hφp : ∫ x, φ x ∂(stdGaussian (GSpace N)) = p := by
    rw [← map_xi S he, integral_map (measurable_xi S.whiteNoise _).aemeasurable hφ.aestronglyMeasurable, hp]
  have key := havg ((P.map (perp S (eb d N))).prod (uni d M.m)) (volume : Measure (ℝ × Space d)) (m := mpsi S ξ η a M G k (eb d N)) (measurable_mpsi hξ hM hG he) (B := ξ * B)
    (fun x θ q => M0_nonneg hξ _ _) (fun x θ q => (M0_le_Mk hξ _ _).trans (Mk_le hξ hM hG hB0 hB _ _ _)) (measurableSet_region M.n R) (volume_region M.n R)
    (fun x θ q hq => M0_region hR hG _ hq) he (continuous_psi (S := S) (η := η) (a := a) (k := k) hξ hM hG) (lip_psi he hL)
    (B' := cap S ξ η M) (fun θ x => abs_gk_le hξ hM hG _) (Λ := c * M.lam) (by positivity) (grad_psi hξ hM hG hc (fun h v v' A => hmk S hξ hM h v v' A) hR he _) hφ hφ1 hφp hp0 hV0 hVV
  simp only [integral_psi hξ hM hG] at key
  have i1 := integral_split S he (measurable_gbk (S := S) (η := η) (a := a) (k := k) hξ hM hG) (φ := fun _ => 1) measurable_const (abs_gbk_le hξ hM hG) fun _ => ⟨zero_le_one, le_rfl⟩
  simp only [mul_one] at i1
  rw [i1, integral_gbk hξ hM hG, integral_split S he (measurable_gbk hξ hM hG) hφ (abs_gbk_le hξ hM hG) hφ1] at key
  rw [mul_assoc C c]
  exact key

end NonposCharge.Proofs.Mean
