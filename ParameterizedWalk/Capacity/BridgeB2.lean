import ParameterizedWalk.Capacity.ExitCharge
import ParameterizedWalk.Capacity.Penalization
import ParameterizedWalk.Capacity.Subadditive
import ParameterizedWalk.Capacity.Targets

/-!
# Bridge B2: the PCAF charges immediately from every start ⇒ full quasi-support (packet PW2-C1)

Converse of bridge B1 (`ParameterizedWalk.Capacity.BridgeB1`), needed by Remark 1.5's claim that GMC measures are
admissible (LBM's clock is strictly increasing from every start). With B1 it gives `definition_1_3 D µ ↔ IsAdmissible D µ`
(`ParameterizedWalk.Paper.definition_1_3_iff_isAdmissible`).

Proof (no general Dirichlet-form theory). By `hasFullQuasiSupport_iff` it suffices that every quasi-open `µ`-null
`Q ⊆ D` has zero capacity. Fix a ball `W = B_{4ρ}(z)` with `B̄_{4ρ}(z) ⊆ D`, `ε > 0`, and an open `G ⊆ D` with
`Cap(G) < ε` and `O = Q ∪ G` open. For a compact `K ⊆ O ∩ B_ρ(z)`:
* step 1 (`exists_feynmanKacValue_innerSet_lt_on`): some `m` gives `v = 1 - u_m > 1/2` on `K`, where `v = G_W σ` is the
  Green potential of the Riesz measure `σ` of `u_m`, carried by a compact `K_m ⊆ G ∩ B_{2ρ}(z)`;
* the penalised Dirichlet principle (`energy_le_of_ge_one`), the `L¹` bound via the torsion function
  (`integral_measureBallGreenPotential_le`) and the capacity bound from `C¹` functions (`compactCapacity_le_of_ball`)
  give `Cap_D(K) ≤ (8 + 2(4ρ)²/d) ∫_W |∇φ|²` for every `φ ∈ C¹_c(W)` with `φ ≥ 1` on `K_m`
  (`compactCapacity_le_of_greenPotential`);
* a fixed cutoff `χ` (`exists_cutoff_energy_le`) turns test functions of `Cap_D(K_m) ≤ Cap_D(G) < ε` into such `φ`.
Hence `Cap(Q ∩ B_ρ(z)) ≤ C(ρ) ε` for every `ε`, so it vanishes (`brownianCapacity_inter_ball_eq_zero`), and a countable
cover gives `Cap(Q) = 0` (`brownianCapacity_eq_zero_of_isQuasiOpen`).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Countable unions of capacity-null sets are capacity-null (any countable index type). -/
theorem brownianCapacity_iUnion_eq_zero_of_countable {ι : Type*} [Countable ι] {D : Set (Euc d)}
    {A : ι → Set (Euc d)} (h : ∀ i, brownianCapacity D (A i) = 0) : brownianCapacity D (⋃ i, A i) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [brownianCapacity_empty]
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have : (⋃ i, A i) = ⋃ n, A (f n) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨n, rfl⟩ := hf i
        exact ⟨n, hi⟩
      · rintro ⟨n, hn⟩
        exact ⟨f n, hn⟩
    rw [this]
    exact brownianCapacity_iUnion_eq_zero fun n => h (f n)

/-- **A cutoff with controlled energy**: `χ ∈ C_c^∞(B_R(q))`, `χ = 1` on `B̄_r(q)`, and
`E₁(χψ) ≤ C_χ E₁(ψ)` for every `ψ ∈ C¹_c`. -/
theorem exists_cutoff_energy_le {q : Euc d} {r R : ℝ} (hrR : r < R) :
    ∃ (χ : Euc d → ℝ) (Cχ : ℝ), 0 ≤ Cχ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball q R ∧
      (∀ x ∈ closedBall q r, χ x = 1) ∧
      ∀ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        ∫ x, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 + (χ x * ψ x) ^ 2 ≤
          Cχ * ∫ x, ‖gradient ψ x‖ ^ 2 + ψ x ^ 2 := by
  obtain ⟨χ, V, hχ, hχc, hχB, -, hKV, hχ1⟩ := exists_cutoff_eq_one (isCompact_closedBall q r) isOpen_ball
    (closedBall_subset_ball hrR)
  have hχt : IsCapTestFunction (ball q R) χ := ⟨hχ, hχc, hχB⟩
  have hχ1' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨M0, hM0⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨M1, hM1⟩ := hχt.continuous_gradient.bounded_above_of_compact_support hχt.hasCompactSupport_gradient
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  refine ⟨χ, 3 * M0 ^ 2 + 2 * M1 ^ 2, by positivity, hχ, hχc, hχB, fun x hx => hχ1 (hKV hx), ?_⟩
  intro ψ hψ hψc
  have hφ : ContDiff ℝ 1 fun y => χ y * ψ y := hχ1'.mul hψ
  have hφc : HasCompactSupport fun y => χ y * ψ y := hχc.mul_right
  rw [← integral_const_mul]
  refine integral_mono (integrable_energy_of_contDiff hφ hφc) ((integrable_energy_of_contDiff hψ hψc).const_mul _)
    fun x => ?_
  have hgrad : gradient (fun y => χ y * ψ y) x = χ x • gradient ψ x + ψ x • gradient χ x :=
    gradient_mul_of_mem isOpen_univ hχ1' hψ.contDiffOn (mem_univ x)
  have hA0 : |χ x| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x
  have hA1 : ‖gradient χ x‖ ≤ M1 := hM1 x
  set a := ‖gradient ψ x‖
  set b := |ψ x|
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have h1 : ‖gradient (fun y => χ y * ψ y) x‖ ≤ M0 * a + M1 * b := by
    rw [hgrad]
    calc ‖χ x • gradient ψ x + ψ x • gradient χ x‖ ≤ ‖χ x • gradient ψ x‖ + ‖ψ x • gradient χ x‖ := norm_add_le _ _
      _ = |χ x| * a + b * ‖gradient χ x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ M0 * a + b * M1 := by gcongr
      _ = M0 * a + M1 * b := by ring
  have h2 : ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 ≤ (M0 * a + M1 * b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (χ x * ψ x) ^ 2 ≤ M0 ^ 2 * b ^ 2 := by
    rw [mul_pow, ← sq_abs (ψ x), ← sq_abs (χ x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA0 2) (sq_nonneg _)
  have hb2 : ψ x ^ 2 = b ^ 2 := (sq_abs _).symm
  rw [hb2]
  nlinarith [sq_nonneg (M0 * a - M1 * b), mul_nonneg (sq_nonneg M0) (sq_nonneg a),
    mul_nonneg (sq_nonneg M1) (sq_nonneg a), mul_nonneg (sq_nonneg M0) (sq_nonneg b),
    mul_nonneg (sq_nonneg M1) (sq_nonneg b)]

/-- **The capacity estimate**: if the Green potential `v = G_Bσ` of a measure carried by `B̄_r(q)` takes values in
`[0, 1]` on `B` and exceeds `1/2` on the compact `K ⊆ B`, then `Cap_D(K) ≤ (8 + 2R²/d) ∫_B |∇φ|²` for every
`φ ∈ C¹_c(B)` with `φ ≥ 1` `σ`-a.e. -/
theorem compactCapacity_le_of_greenPotential (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) {q : Euc d}
    {r R δ A : ℝ} (hR : 0 < R) (hBD : ball q R ⊆ D) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A)
    {σ : Measure (Euc d)} [IsFiniteMeasure σ] (hσ : HasDecayBound (σ.restrict (ball q R)) δ A) (hrR : r < R)
    (hσr : σ (closedBall q r)ᶜ = 0)
    (hv01 : ∀ x ∈ ball q R, 0 ≤ measureBallGreenPotential d q R σ x ∧ measureBallGreenPotential d q R σ x ≤ 1)
    {K : Set (Euc d)} (hK : IsCompact K) (hKB : K ⊆ ball q R)
    (hKv : ∀ x ∈ K, 1 / 2 < measureBallGreenPotential d q R σ x) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ ball q R) (hφ1 : ∀ᵐ x ∂σ, 1 ≤ φ x) :
    compactCapacity D K ≤ ENNReal.ofReal ((8 + 2 * R ^ 2 / d) * ∫ x in ball q R, ‖gradient φ x‖ ^ 2) := by
  set v := measureBallGreenPotential d q R σ with hv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hvC1 : ContDiffOn ℝ 1 v (ball q R) := (isC1HolderOn_measureBallGreenPotential hd hR hδ0 hδ1 hA hσ).1
  obtain ⟨Mv, hMv0, hMv⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ hrR hσr
  have hK0 := measureBallGreenConst_nonneg' hd hR hδ1 hA
  have hvK : ∀ x ∈ ball q R, |v x| ≤ measureBallGreenConst d δ A R * (R - ‖x - q‖) := fun x hx =>
    abs_measureBallGreenPotential_le hd hR hδ1 hA hσ (ball_subset_closedBall hx)
  -- `v ≤ 1` `σ`-a.e.
  have hv1 : ∀ᵐ x ∂σ, v x ≤ 1 := by
    have hae : ∀ᵐ x ∂σ, x ∈ closedBall q r := by rw [ae_iff]; exact hσr
    filter_upwards [hae] with x hx
    exact (hv01 x (closedBall_subset_ball hrR hx)).2
  obtain ⟨hgrad, hmass⟩ := energy_le_of_ge_one hd hR hδ0 hδ1 hA hσ hrR hσr hv1 hφ hφc hφB hφ1
  have hL1 := integral_measureBallGreenPotential_le hd hR hδ0 hδ1 hA hσ hrR hσr
  -- `∫_B v² ≤ ∫_B v`
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hvint : IntegrableOn v (ball q R) := by
    refine Integrable.of_bound (C := measureBallGreenConst d δ A R * R)
      (hvC1.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (hvK x hx).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) hK0)
  have hv2int : IntegrableOn (fun x => v x ^ 2) (ball q R) := by
    refine Integrable.of_bound (C := 1)
      ((hvC1.continuousOn.pow 2).aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    obtain ⟨h0, h1⟩ := hv01 x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have hsq : ∫ x in ball q R, v x ^ 2 ≤ ∫ x in ball q R, v x :=
    setIntegral_mono_on hv2int hvint isOpen_ball.measurableSet fun x hx => by
      obtain ⟨h0, h1⟩ := hv01 x hx
      nlinarith
  -- the capacity bound from `g = 2v`
  have hg1 : ContDiffOn ℝ 1 (fun x => 2 * v x) (ball q R) := contDiffOn_const.mul hvC1
  have hgradg : ∀ x ∈ ball q R, gradient (fun y => 2 * v y) x = (2 : ℝ) • gradient v x := fun x hx =>
    gradient_const_mul ((hvC1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero) 2
  have hcap := compactCapacity_le_of_ball hD hR hBD hg1 (Mg := 2 * Mv)
    (Kg := 2 * measureBallGreenConst d δ A R) (by positivity)
    (fun x hx => by
      rw [hgradg x hx, norm_smul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left (hMv x hx) (by norm_num))
    (fun x hx => by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hvK x hx) (by norm_num))
    hK hKB (fun x hx => by have := hKv x hx; linarith)
  refine hcap.trans (ENNReal.ofReal_le_ofReal ?_)
  have hI1 : ∫ x in ball q R, ‖gradient (fun y => 2 * v y) x‖ ^ 2 = 4 * ∫ x in ball q R, ‖gradient v x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ?_
    simp only [hgradg x hx, norm_smul, Real.norm_two]
    ring
  have hI2 : ∫ x in ball q R, (2 * v x) ^ 2 = 4 * ∫ x in ball q R, v x ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hI1, hI2]
  set c := ∫ x in ball q R, ‖gradient φ x‖ ^ 2 with hc
  have hR2 : 0 ≤ R ^ 2 / (2 * d) := by positivity
  have hvc : ∫ x in ball q R, v x ≤ R ^ 2 / (2 * d) * c := hL1.trans (mul_le_mul_of_nonneg_left hmass hR2)
  have hident : 2 * R ^ 2 / d * c = 4 * (R ^ 2 / (2 * d) * c) := by field_simp; ring
  calc 2 * (4 * ∫ x in ball q R, ‖gradient v x‖ ^ 2) + 4 * ∫ x in ball q R, v x ^ 2
      ≤ 2 * (4 * c) + 4 * (R ^ 2 / (2 * d) * c) := by
        have := hsq.trans hvc
        linarith
    _ = (8 + 2 * R ^ 2 / d) * c := by rw [add_mul, hident]; ring

section Bridge

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hfs : HasFullSupport D (measurePCAF μ D))
include hd hD hDb hμ h hfs

/-- **Bridge B2 on a ball**: a quasi-open `µ`-null `Q` meets `B_ρ(z)` (with `B̄_{4ρ}(z) ⊆ D`) in a set of zero
capacity. -/
theorem brownianCapacity_inter_ball_eq_zero {Q : Set (Euc d)} (hQ : IsQuasiOpen D Q) (hμQ : μ Q = 0) {z : Euc d}
    {ρ : ℝ} (hρ : 0 < ρ) (hBD : closedBall z (4 * ρ) ⊆ D) : brownianCapacity D (Q ∩ ball z ρ) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set R := 4 * ρ with hRdef
  set r := 2 * ρ with hrdef
  have hR : 0 < R := by positivity
  have hrR : r < R := by linarith
  have hBD' : ball z R ⊆ D := ball_subset_closedBall.trans hBD
  obtain ⟨hg, hgc, hg1⟩ := boundaryOneFun_spec z R
  set g := boundaryOneFun z R with hgdef
  obtain ⟨χ, Cχ, hCχ, hχ, hχc, hχB, hχ1, hχE⟩ := exists_cutoff_energy_le (q := z) hrR
  set c₀ : ℝ := (8 + 2 * R ^ 2 / d) * Cχ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- the key estimate: `Cap(Q ∩ B_ρ(z)) ≤ c₀ ε` for every `ε > 0`
  have hkey : ∀ ε : ℝ, 0 < ε → brownianCapacity D (Q ∩ ball z ρ) ≤ ENNReal.ofReal (c₀ * ε) := by
    intro ε hε
    obtain ⟨G, hGo, hGD, hGcap, hQG⟩ := hQ.2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    have hOD : Q ∪ G ⊆ D := union_subset hQ.1 hGD
    have hOG : μ ((Q ∪ G) \ G) = 0 := by
      refine measure_mono_null ?_ hμQ
      intro y hy
      exact hy.1.resolve_right hy.2
    have hOB : IsOpen ((Q ∪ G) ∩ ball z ρ) := hQG.inter isOpen_ball
    calc brownianCapacity D (Q ∩ ball z ρ) ≤ brownianCapacity D ((Q ∪ G) ∩ ball z ρ) :=
          brownianCapacity_mono (inter_subset_inter_left _ subset_union_left)
      _ = openCapacity D ((Q ∪ G) ∩ ball z ρ) :=
          brownianCapacity_eq_openCapacity hOB (inter_subset_left.trans hOD)
      _ ≤ ENNReal.ofReal (c₀ * ε) := openCapacity_le fun K hK hKO => ?_
    -- a compact `K ⊆ O ∩ B_ρ(z)`
    have hKO' : K ⊆ (Q ∪ G) ∩ ball z r :=
      hKO.trans (inter_subset_inter_right _ (ball_subset_ball (by linarith)))
    obtain ⟨m, hm⟩ := exists_feynmanKacValue_innerSet_lt_on hd hD hDb hμ h hfs hR hrR hBD hGo hQG
      subset_union_right hOG hg hgc hg1 hK hKO'
    set Km := innerSet (G ∩ ball z r) m with hKm
    set μm := μ.restrict Km with hμm
    have hKmc : IsCompact Km := isCompact_innerSet (isBounded_ball.subset inter_subset_right) m
    have hKmG : Km ⊆ G ∩ ball z r := innerSet_subset _ m
    have hμmD : μm Dᶜ = 0 := restrict_compl_eq_zero_of hμ Km
    have hμmh : DecayCondition D μm δ C := decayCondition_restrict h
    have hμmr : μm (closedBall z r)ᶜ = 0 := by
      rw [hμm, Measure.restrict_apply measurableSet_closedBall.compl]
      refine measure_mono_null ?_ measure_empty
      intro y hy
      exact hy.1 (ball_subset_closedBall (hKmG hy.2).2)
    have hlam : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set σ := fkRiesz μm D (m : ℝ) g z R with hσdef
    have hσfin : IsFiniteMeasure σ := isFiniteMeasure_fkRiesz hd hμmh hR hBD hg1 hrR hμmr hlam
    have hσdec := hasDecayBound_fkRiesz hd hμmh hR hBD hg1 hlam
    have hδ'0 : 0 < max δ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hδ'1 : max δ (1 / 2) < 1 := max_lt h.2.1 (by norm_num)
    have hA' : 0 ≤ (m : ℝ) * (2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μm (ball z R)).toReal) :=
      mul_nonneg hlam (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (h.2.2.1.le.trans (le_max_left _ _)))
    have hσr : σ (closedBall z r)ᶜ = 0 := fkRiesz_compl hμmr
    -- `v = 1 - u_m` on the ball
    have hveq : ∀ x ∈ ball z R, measureBallGreenPotential d z R σ x =
        1 - feynmanKacValue (measurePCAF μm D) (m : ℝ) g (ball z R) x := fun x hx =>
      (one_sub_feynmanKacValue_eq hd hD hDb hμmD hμmh hR hBD hg hgc hg1 hlam hx).symm
    have hv01 : ∀ x ∈ ball z R, 0 ≤ measureBallGreenPotential d z R σ x ∧
        measureBallGreenPotential d z R σ x ≤ 1 := fun x hx => by
      rw [hveq x hx]
      have := feynmanKacValue_mem_Icc hd1 hR hg1 hlam (ball_subset_closedBall hx) (measurePCAF μm D)
      constructor <;> linarith [this.1, this.2]
    have hKB : K ⊆ ball z R := fun x hx => ball_subset_ball (by linarith) (hKO hx).2
    have hKv : ∀ x ∈ K, 1 / 2 < measureBallGreenPotential d z R σ x := fun x hx => by
      rw [hveq x (hKB hx)]
      have := hm x hx
      linarith
    -- a test function for `K_m` with energy `< ε`
    have hKmcap : compactCapacity D Km < ENNReal.ofReal ε :=
      lt_of_le_of_lt (compactCapacity_le_openCapacity hKmc (hKmG.trans inter_subset_left))
        (by rwa [← brownianCapacity_eq_openCapacity hGo hGD])
    obtain ⟨ψ, hψ, hψ1, hψE⟩ :
        ∃ ψ, IsCapTestFunction D ψ ∧ (∀ x ∈ Km, 1 ≤ ψ x) ∧ energyOne ψ < ENNReal.ofReal ε := by
      unfold compactCapacity at hKmcap
      simp only [iInf_lt_iff] at hKmcap
      obtain ⟨ψ, hψ, hψ1, hψE⟩ := hKmcap
      exact ⟨ψ, hψ, hψ1, hψE⟩
    have hψC1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
    -- the product `φ = χψ`
    have hφ : ContDiff ℝ 1 fun y => χ y * ψ y := (hχ.of_le (by simp)).mul hψC1
    have hφc : HasCompactSupport fun y => χ y * ψ y := hχc.mul_right
    have hφB : tsupport (fun y => χ y * ψ y) ⊆ ball z R := tsupport_mul_subset_left.trans hχB
    have hφ1 : ∀ᵐ x ∂σ, 1 ≤ χ x * ψ x := by
      have hae : ∀ᵐ x ∂μm, x ∈ Km := ae_restrict_mem (isClosed_innerSet _ m).measurableSet
      have hae' : ∀ᵐ x ∂σ, x ∈ Km := (withDensity_absolutelyContinuous _ _).ae_le hae
      filter_upwards [hae'] with x hx
      have hxr : x ∈ closedBall z r := ball_subset_closedBall (hKmG hx).2
      rw [hχ1 x hxr, one_mul]
      exact hψ1 x hx
    have hcapK := compactCapacity_le_of_greenPotential hd hD hR hBD' hδ'0 hδ'1 hA' hσdec hrR hσr hv01 hK hKB hKv
      hφ hφc hφB hφ1
    refine hcapK.trans (ENNReal.ofReal_le_ofReal ?_)
    -- the energy of `φ`
    have hφE : ∫ x in ball z R, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 ≤ Cχ * ε := by
      have hEψ : energyOne ψ = ENNReal.ofReal (∫ x, ‖gradient ψ x‖ ^ 2 + ψ x ^ 2) :=
        energyOne_eq_ofReal_of_contDiff hψC1 hψ.2.1
      rw [hEψ] at hψE
      have hψε : ∫ x, ‖gradient ψ x‖ ^ 2 + ψ x ^ 2 < ε := (ENNReal.ofReal_lt_ofReal_iff hε).1 hψE
      have hE := integrable_energy_of_contDiff hφ hφc
      have hcg : Continuous (gradient fun y => χ y * ψ y) :=
        (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
      have hG : Integrable fun x => ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 := by
        refine hE.mono' (hcg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (χ x * ψ x)]
      calc ∫ x in ball z R, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2
          ≤ ∫ x, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 :=
            setIntegral_le_integral hG (Eventually.of_forall fun x => by positivity)
        _ ≤ ∫ x, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2 + (χ x * ψ x) ^ 2 :=
            integral_mono hG hE fun x => le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ Cχ * ∫ x, ‖gradient ψ x‖ ^ 2 + ψ x ^ 2 := hχE ψ hψC1 hψ.2.1
        _ ≤ Cχ * ε := mul_le_mul_of_nonneg_left hψε.le hCχ
    have h8 : (0 : ℝ) ≤ 8 + 2 * R ^ 2 / d := by positivity
    calc (8 + 2 * R ^ 2 / d) * ∫ x in ball z R, ‖gradient (fun y => χ y * ψ y) x‖ ^ 2
        ≤ (8 + 2 * R ^ 2 / d) * (Cχ * ε) := mul_le_mul_of_nonneg_left hφE h8
      _ = c₀ * ε := by rw [hc₀]; ring
  -- conclusion
  by_contra hne
  have hfin : brownianCapacity D (Q ∩ ball z ρ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkey 1 one_pos)
  have hapos : 0 < (brownianCapacity D (Q ∩ ball z ρ)).toReal := ENNReal.toReal_pos hne hfin
  set a := (brownianCapacity D (Q ∩ ball z ρ)).toReal with ha
  have hε : 0 < a / (2 * (c₀ + 1)) := by positivity
  have h2 : c₀ * (a / (2 * (c₀ + 1))) < a := by
    have hfrac : c₀ / (2 * (c₀ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc c₀ * (a / (2 * (c₀ + 1))) = a * (c₀ / (2 * (c₀ + 1))) := by ring
      _ < a * 1 := mul_lt_mul_of_pos_left hfrac hapos
      _ = a := mul_one a
  have h3 : ENNReal.ofReal (c₀ * (a / (2 * (c₀ + 1)))) < brownianCapacity D (Q ∩ ball z ρ) :=
    calc ENNReal.ofReal (c₀ * (a / (2 * (c₀ + 1)))) < ENNReal.ofReal a := (ENNReal.ofReal_lt_ofReal_iff hapos).2 h2
      _ = brownianCapacity D (Q ∩ ball z ρ) := ENNReal.ofReal_toReal hfin
  exact absurd (hkey _ hε) (not_le.2 h3)

/-- **Bridge B2, main step**: under full support, every quasi-open `µ`-null `Q ⊆ D` has zero capacity. -/
theorem brownianCapacity_eq_zero_of_isQuasiOpen {Q : Set (Euc d)} (hQ : IsQuasiOpen D Q) (hμQ : μ Q = 0) :
    brownianCapacity D Q = 0 := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Euc d)
  have := hSc.to_subtype
  set piece : S × ℕ → Set (Euc d) := fun i => {y | y ∈ Q ∧
    closedBall (i.1 : Euc d) (4 * (1 / ((i.2 : ℝ) + 1))) ⊆ D ∧ y ∈ ball (i.1 : Euc d) (1 / ((i.2 : ℝ) + 1))}
    with hpiece
  have hcover : Q ⊆ ⋃ i, piece i := by
    intro y hy
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD y (hQ.1 hy)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 5)
    have hρ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨z, hzS, hyz⟩ := hSd.exists_dist_lt y hρ
    refine mem_iUnion.2 ⟨(⟨z, hzS⟩, j), hy, fun w hw => hεD ?_, ?_⟩
    · rw [mem_closedBall] at hw
      rw [mem_ball]
      calc dist w y ≤ dist w z + dist z y := dist_triangle _ _ _
        _ < 4 * (1 / ((j : ℝ) + 1)) + 1 / ((j : ℝ) + 1) := by
            rw [dist_comm z y]
            linarith
        _ < ε := by linarith
    · rw [mem_ball]
      exact hyz
  have hzero : ∀ i, brownianCapacity D (piece i) = 0 := by
    intro i
    by_cases hi : closedBall (i.1 : Euc d) (4 * (1 / ((i.2 : ℝ) + 1))) ⊆ D
    · have hsub : piece i ⊆ Q ∩ ball (i.1 : Euc d) (1 / ((i.2 : ℝ) + 1)) := fun y hy => ⟨hy.1, hy.2.2⟩
      refine le_antisymm ((brownianCapacity_mono hsub).trans
        (le_of_eq (brownianCapacity_inter_ball_eq_zero hd hD hDb hμ h hfs hQ hμQ (by positivity) hi))) zero_le
    · have : piece i = ∅ := eq_empty_of_forall_notMem fun y hy => hi hy.2.1
      rw [this, brownianCapacity_empty]
  exact le_antisymm ((brownianCapacity_mono hcover).trans
    (le_of_eq (brownianCapacity_iUnion_eq_zero_of_countable hzero))) zero_le

end Bridge

/-- **Bridge B2** (Remark 1.5's GMC claim): if the PCAF of `µ` is positive at all positive times from every start, then
`µ` has full quasi-support. -/
theorem bridgeB2 : BridgeB2 := by
  intro d D μ δ C hd hD hDb hμ h hfs
  refine hasFullQuasiSupport_iff.2 fun A hAD hA hcap => ?_
  rw [pos_iff_ne_zero]
  intro hμA
  rw [brownianCapacity_eq_zero_of_isQuasiOpen hd hD hDb hμ h hfs hA hμA] at hcap
  exact lt_irrefl _ hcap

/-- Bridge B2 for every PCAF of `µ` with full support. -/
theorem hasFullQuasiSupport_of_hasFullSupport (hd : 2 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
    {A : BrownianPath d → NNReal → NNReal} (hA : IsRevuzPCAF D μ A) (hfs : HasFullSupport D A) :
    HasFullQuasiSupport D μ :=
  bridgeB2 d D μ δ C hd hD hDb hμ h (HasFullSupport.of_isRevuzPCAF hd hD hDb hμ h hA
    (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h) hfs)

end ParameterizedWalk
