import ParameterizedWalk.LInfty.DiscreteSolutions
import ParameterizedWalk.Tiling.LinearEnergy

/-!
# The quadratic barrier and the comparison principle (Paper §5.1)

Blueprint W3, Lemmas 5.A and 5.B. For `A ⊆ T.V` with connected induced subgraph, consisting of essentially covered
cells, and `Θ(v) = (R² - ‖v - x‖²) / d`:

* `tsum_volume_mul_le_cellForm_quadraticBarrier`: Lemma 5.A, (5.A1) (divided by `d`);
* `IsDiscreteSolution.sub_le_add_barrier`, `IsDiscreteSolution.abs_sub_le_add_barrier`: the weak comparison with
  `c + M + κ Θ`, of which Lemma 5.B is the case `c = M = 0`, and which directly gives Lemma 5.1 (see `LocalBound.lean`).
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

/-- The barrier `Θ(v) = W(v) / d = (R² - ‖v - x‖²) / d` of Lemma 5.A. -/
noncomputable def quadraticBarrier (T : OrthogonalTiling d) (x : Euc d) (R : ℝ) (v : T.V) : ℝ :=
  (R ^ 2 - ‖T.pos v - x‖ ^ 2) / d

lemma quadraticBarrier_nonneg {x : Euc d} {R : ℝ} {v : T.V} (hR : ‖T.pos v - x‖ ≤ R) :
    0 ≤ quadraticBarrier T x R v := by
  have h : ‖T.pos v - x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  exact div_nonneg (by linarith) (Nat.cast_nonneg d)

lemma quadraticBarrier_le (x : Euc d) (R : ℝ) (v : T.V) : quadraticBarrier T x R v ≤ R ^ 2 / d := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  nlinarith [norm_nonneg (T.pos v - x)]

/-- Every set of essentially covered cells is accessible (Lemma 4.A(e), through Cor 3.F). -/
lemma cellsAccessible_of_essentiallyCovered (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hcov : ∀ v ∈ A, EssentiallyCovered T v) : CellsAccessible T A :=
  fun _ hS hne => vertexBoundary_nonempty hd hbd hz hne fun v hv => hcov v (hS hv)

/-- Finite energy from its two parts. -/
lemma cellEnergy_lt_top_of_edgeEnergy {f : T.V → ℝ} (h : edgeEnergy T A f ≠ ⊤)
    (hs : Summable fun v : A => (b v : ℝ) * f v ^ 2) : cellEnergy T hfin b A f < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
  · rw [← dirichletEnergy_lt_top_iff, dirichletEnergy_touchingCellGraph]
    exact lt_top_iff_ne_top.2 h
  · rw [compl_compl]
    exact (summable_subtype_iff_indicator (s := A) (f := fun v => (b v : ℝ) * f v ^ 2)).1 hs

lemma cellEnergy_const_lt_top (hsb : Summable fun v : A => (b v : ℝ)) (c : ℝ) :
    cellEnergy T hfin b A (fun _ => c) < ⊤ := by
  refine killedEnergy_const_lt_top ?_ c
  rw [compl_compl]
  exact (summable_subtype_iff_indicator (s := A) (f := fun v => (b v : ℝ))).1 hsb

lemma cellForm_const_left (c : ℝ) (ψ : T.V → ℝ) :
    cellForm T hfin b A (fun _ => c) ψ = c * ∑' v : A, (b v : ℝ) * ψ v := by
  rw [cellForm_eq, ← tsum_mul_left]
  have h1 : ∀ p, pairingTerm T A (gradField T fun _ => c) ψ p = 0 := fun p => by
    by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
    · simp [pairingTerm, Set.indicator_of_mem hp, gradField]
    · simp [pairingTerm, Set.indicator_of_notMem hp]
  simp_rw [h1]
  simp only [tsum_zero, zero_div, zero_add]
  exact tsum_congr fun v => by ring

/-- `Θ` has finite energy (first assertion of Lemma 5.A). -/
lemma cellEnergy_quadraticBarrier_lt_top (hd : 1 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) {x : Euc d} {R : ℝ}
    (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) (hsb : Summable fun v : A => (b v : ℝ)) :
    cellEnergy T hfin b A (quadraticBarrier T x R) < ⊤ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine cellEnergy_lt_top_of_edgeEnergy (edgeEnergy_ne_top_of_lipschitz hd hbd (C := 2 * R / d)
    fun v w hvw => ?_) ?_
  · have h1 := hR v (mem_closedVertexSet_left hvw)
    have h2 := hR w (mem_closedVertexSet_right hvw)
    have h3 : |‖T.pos v - x‖ - ‖T.pos w - x‖| ≤ ‖T.pos v - T.pos w‖ := by
      have := abs_norm_sub_norm_le (T.pos v - x) (T.pos w - x)
      simpa using this
    have h4 : quadraticBarrier T x R v - quadraticBarrier T x R w =
        (‖T.pos w - x‖ - ‖T.pos v - x‖) * (‖T.pos w - x‖ + ‖T.pos v - x‖) / d := by
      unfold quadraticBarrier
      field_simp
      ring
    rw [h4, abs_div, abs_of_pos hd0, abs_mul, abs_sub_comm, div_le_iff₀ hd0,
      show 2 * R / (d : ℝ) * ‖T.pos v - T.pos w‖ * d = ‖T.pos v - T.pos w‖ * (2 * R) by
        field_simp]
    refine mul_le_mul h3 ?_ (abs_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    linarith
  · refine (hsb.mul_right ((R ^ 2 / d) ^ 2)).of_nonneg_of_le (fun v => ?_) (fun v => ?_)
    · have := (b v).coe_nonneg
      positivity
    · have h1 := quadraticBarrier_nonneg (T := T) (hR v (Or.inl v.2))
      have h2 := quadraticBarrier_le (T := T) x R (v : T.V)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2) (b v).coe_nonneg

/-- The volumes of the star cells are summable over a set of essentially covered cells. -/
lemma summable_volume_starCell (hfin : GraphLocallyFinite T) (hd : 1 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hcov : ∀ v ∈ A, EssentiallyCovered T v) : Summable fun v : A => (volume (starCell T v)).toReal := by
  have hle := tsum_volume_starCell_le hd hcov (fun v _ => hfin v)
  have htop : ∑' v : A, volume (starCell T v) ≠ ⊤ := by
    rw [tsum_subtype A fun v => volume (starCell T v)]
    exact (hle.trans_lt (ENNReal.mul_lt_top (by simp) hbd.measure_lt_top)).ne
  exact ENNReal.summable_toReal htop

lemma volume_starCell_ne_top (hd : 1 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    {v : T.V} (hcov : EssentiallyCovered T v) (hv : (T.neighbors v).Finite) :
    volume (starCell T v) ≠ ⊤ := by
  have hle := tsum_volume_starCell_le (A := {v}) hd (fun w hw => by rw [mem_singleton_iff.1 hw]; exact hcov)
    (fun w hw => by rw [mem_singleton_iff.1 hw]; exact hv)
  rw [tsum_eq_single v (fun w hw => indicator_of_notMem (by simpa using hw) _),
    indicator_of_mem (mem_singleton v)] at hle
  exact (hle.trans_lt (ENNReal.mul_lt_top (by simp) hbd.measure_lt_top)).ne

lemma volume_cell_toReal_le_starCell (hd : 1 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    {v : T.V} (hcov : EssentiallyCovered T v) (hv : (T.neighbors v).Finite) :
    (volume (T.cell v).carrier).toReal ≤ (volume (starCell T v)).toReal :=
  ENNReal.toReal_mono (volume_starCell_ne_top hd hbd hcov hv) (volume_cell_le_volume_starCell v)

/-- **Blueprint W3 Lemma 5.A, (5.A1)** (divided by `d`): for `ψ ∈ ℋ₀(A)`, `ψ ≥ 0`,
`∑_{v ∈ A} Vol(P_v) ψ(v) ≤ 𝓔_A(Θ, ψ)`. -/
theorem tsum_volume_mul_le_cellForm_quadraticBarrier (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hconn : (inducedGraph T A).Connected) (hcov : ∀ v ∈ A, EssentiallyCovered T v) {x : Euc d} {R : ℝ}
    (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R)
    {ψ : T.V → ℝ} (hψ : IsCellTest T hfin b A ψ) (hψ0 : ∀ v ∈ A, 0 ≤ ψ v) :
    ∑' v : A, (volume (T.cell v).carrier).toReal * ψ v ≤
      cellForm T hfin b A (quadraticBarrier T x R) ψ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M, hM⟩ := hψ.bounded
  have hM' : ∀ v : A, |ψ v| ≤ M := fun v => hM v v.2
  have hVQ := summable_volume_starCell hfin hd1 hbd hcov
  have hVQψ : Summable fun v : A => (volume (starCell T v)).toReal * ψ v :=
    summable_mul_of_abs_le (by simpa using hVQ.congr fun v => (abs_of_nonneg ENNReal.toReal_nonneg).symm) hM'
  have hle : ∀ v : A, (volume (T.cell v).carrier).toReal ≤ (volume (starCell T v)).toReal := fun v =>
    volume_cell_toReal_le_starCell hd1 hbd (hcov v v.2) (hfin v)
  have hVP : Summable fun v : A => (volume (T.cell v).carrier).toReal :=
    hVQ.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hle
  have hVPψ : Summable fun v : A => (volume (T.cell v).carrier).toReal * ψ v :=
    summable_mul_of_abs_le (by simpa using hVP.congr fun v => (abs_of_nonneg ENNReal.toReal_nonneg).symm) hM'
  have hpair := tsum_pairing_normSq_eq hd hbd hz hconn (fun v _ => hfin v) hcov hR hM hψ.boundary
    (edgeEnergy_ne_top_of_cellEnergy hψ.energy_lt_top)
  have hgrad : gradField T (quadraticBarrier T x R) = edgeGradient T fun v => (R ^ 2 - ‖T.pos v - x‖ ^ 2) / d := rfl
  rw [cellForm_eq, hgrad, hpair]
  have hkill : 0 ≤ ∑' v : A, (b v : ℝ) * (quadraticBarrier T x R v * ψ v) :=
    tsum_nonneg fun v => mul_nonneg (b v).coe_nonneg
      (mul_nonneg (quadraticBarrier_nonneg (hR v (Or.inl v.2))) (hψ0 v v.2))
  have hmono : ∑' v : A, (volume (T.cell v).carrier).toReal * ψ v ≤
      ∑' v : A, (volume (starCell T v)).toReal * ψ v :=
    hVPψ.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_right (hle v) (hψ0 v v.2)) hVQψ
  linarith

/-- **Weak comparison with the barrier** (blueprint W3 Lemma 5.B, in the form that also yields Lemma 5.1): if `u` is a
discrete solution on `A` with data `f`, `f - c b ≤ κ Vol(P_·)` on `A` and `u - c ≤ M` on `∂A`, then
`u - c ≤ M + κ Θ` on `A`. Connectedness of `A` is only used through Lemma 5.A. -/
theorem IsDiscreteSolution.sub_le_add_barrier (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hconn : (inducedGraph T A).Connected) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {f u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u) (hsb : Summable fun v : A => (b v : ℝ))
    (hsf : Summable fun v : A => |f v|) {x : Euc d} {R c M κ : ℝ}
    (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hf : ∀ v ∈ A, f v - c * b v ≤ κ * (volume (T.cell v).carrier).toReal)
    (hbdry : ∀ v ∈ T.vertexBoundary A, u v - c ≤ M) {v : T.V} (hv : v ∈ A) :
    u v - c ≤ M + κ * quadraticBarrier T x R v := by
  have hd1 : 1 ≤ d := by omega
  have hΘE := cellEnergy_quadraticBarrier_lt_top (hfin := hfin) (b := b) hd1 hbd hR hsb
  have hcE := cellEnergy_const_lt_top (hfin := hfin) hsb (-(c + M))
  set Θ := quadraticBarrier T x R with hΘ
  set ω : T.V → ℝ := (u + fun _ => -(c + M)) + (-κ) • Θ with hω
  have hωv : ∀ y, ω y = u y - c - M - κ * Θ y := fun y => by
    simp only [hω, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu1E : cellEnergy T hfin b A (u + fun _ => -(c + M)) < ⊤ :=
    killedEnergy_add_lt_top hu.energy_lt_top hcE
  have hκΘE : cellEnergy T hfin b A ((-κ) • Θ) < ⊤ := killedEnergy_smul_lt_top _ hΘE
  have hωE : cellEnergy T hfin b A ω < ⊤ := killedEnergy_add_lt_top hu1E hκΘE
  have hbd0 : ∀ y ∈ T.vertexBoundary A, ω y ≤ 0 := fun y hy => by
    rw [hωv]
    have h1 := hbdry y hy
    have h2 := quadraticBarrier_nonneg (T := T) (hR y (Or.inr hy))
    have := mul_nonneg hκ h2
    linarith
  set ψ : T.V → ℝ := fun y => max (ω y - 0) 0 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => le_max_right _ _
  have htest : IsCellTest T hfin b A ψ := by
    refine ⟨?_, fun y hy => max_eq_right (by linarith [hbd0 y hy]), cellEnergy_posPart_lt_top hωE le_rfl⟩
    obtain ⟨N, hN⟩ := hu.bounded
    refine ⟨N + |c + M| + κ * (R ^ 2 / d), fun y hy => ?_⟩
    rw [abs_of_nonneg (hψ0 y)]
    have h1 := hN y (Or.inl hy)
    have h2 := quadraticBarrier_nonneg (T := T) (hR y (Or.inl hy))
    have h3 := quadraticBarrier_le (T := T) x R y
    have h4 := le_abs_self (u y)
    have h5 := neg_abs_le (c + M)
    have h6 : κ * Θ y ≤ κ * (R ^ 2 / d) := mul_le_mul_of_nonneg_left h3 hκ
    have h7 := mul_nonneg hκ h2
    have h8 : 0 ≤ N := (abs_nonneg _).trans h1
    refine max_le ?_ (by positivity)
    rw [hωv]
    linarith
  have hform : cellForm T hfin b A ω ψ ≤ 0 := by
    have h1 : cellForm T hfin b A ω ψ = cellForm T hfin b A u ψ +
        cellForm T hfin b A (fun _ => -(c + M)) ψ + -κ * cellForm T hfin b A Θ ψ := by
      have e1 := killedForm_add_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ) hu1E hκΘE
        htest.energy_lt_top
      have e2 := killedForm_add_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ)
        hu.energy_lt_top hcE htest.energy_lt_top
      have e3 := killedForm_smul_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ) (-κ) hΘE
        htest.energy_lt_top
      simp only [cellForm, hω]
      rw [e1, e2, e3]
    rw [h1, hu.weak ψ htest, cellForm_const_left]
    obtain ⟨N, hN⟩ := htest.bounded
    have hN' : ∀ y : A, |ψ y| ≤ N := fun y => hN y y.2
    have hVP : Summable fun y : A => (volume (T.cell y).carrier).toReal :=
      (summable_volume_starCell hfin hd1 hbd hcov).of_nonneg_of_le
        (fun _ => ENNReal.toReal_nonneg) fun y =>
          volume_cell_toReal_le_starCell hd1 hbd (hcov y y.2) (hfin y)
    have hVPψ : Summable fun y : A => (volume (T.cell y).carrier).toReal * ψ y :=
      summable_mul_of_abs_le (by simpa using hVP.congr fun y => (abs_of_nonneg ENNReal.toReal_nonneg).symm) hN'
    have hfψ : Summable fun y : A => f y * ψ y := summable_mul_of_abs_le hsf hN'
    have hbψ : Summable fun y : A => (b y : ℝ) * ψ y :=
      summable_mul_of_abs_le (by simpa using hsb.congr fun y => (abs_of_nonneg (b y).coe_nonneg).symm) hN'
    have h5A := tsum_volume_mul_le_cellForm_quadraticBarrier hd hbd hz hconn hcov hR htest fun y _ => hψ0 y
    have h2 : ∑' y : A, f y * ψ y + -(c + M) * ∑' y : A, (b y : ℝ) * ψ y ≤
        κ * ∑' y : A, (volume (T.cell y).carrier).toReal * ψ y := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hfψ.tsum_add (hbψ.mul_left _)]
      refine (hfψ.add (hbψ.mul_left _)).tsum_le_tsum (fun y => ?_) (hVPψ.mul_left _)
      have h3 := hf y y.2
      have h4 := mul_nonneg hM (b y).coe_nonneg
      have h5 := hψ0 y
      calc f y * ψ y + -(c + M) * ((b y : ℝ) * ψ y) = (f y - c * b y - M * b y) * ψ y := by ring
        _ ≤ (κ * (volume (T.cell (y : T.V)).carrier).toReal) * ψ y :=
            mul_le_mul_of_nonneg_right (by linarith) h5
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_left h5A hκ
    linarith
  have h := (cellsAccessible_of_essentiallyCovered hd hbd hz hcov).le_of_cellForm_posPart_nonpos hωE le_rfl hbd0
    hform hv
  rw [hωv] at h
  linarith

/-- The negative of a discrete solution solves the problem with data `-f`. -/
lemma IsDiscreteSolution.neg_data {f u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u) :
    IsDiscreteSolution T hfin b A (-f) (-u) := by
  obtain ⟨M, hM⟩ := hu.bounded
  refine ⟨⟨M, fun v hv => by simpa using hM v hv⟩, by rw [cellEnergy_neg]; exact hu.energy_lt_top,
    fun ψ hψ => ?_⟩
  rw [cellForm_neg_left hu.energy_lt_top hψ.energy_lt_top, hu.weak ψ hψ, ← tsum_neg]
  exact tsum_congr fun v => by simp

/-- **Two-sided comparison**: `|u - c| ≤ M + κ Θ` on `A`, for `|f - c b| ≤ κ Vol(P_·)` and `|u - c| ≤ M` on `∂A`
(blueprint W3 Lemma 5.B for `c = M = 0`, where `Θ ≤ R² / d`). -/
theorem IsDiscreteSolution.abs_sub_le_add_barrier (hd : 2 ≤ d)
    (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hconn : (inducedGraph T A).Connected) (hcov : ∀ v ∈ A, EssentiallyCovered T v)
    {f u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u) (hsb : Summable fun v : A => (b v : ℝ))
    (hsf : Summable fun v : A => |f v|) {x : Euc d} {R c M κ : ℝ}
    (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hf : ∀ v ∈ A, |f v - c * b v| ≤ κ * (volume (T.cell v).carrier).toReal)
    (hbdry : ∀ v ∈ T.vertexBoundary A, |u v - c| ≤ M) {v : T.V} (hv : v ∈ A) :
    |u v - c| ≤ M + κ * quadraticBarrier T x R v := by
  refine _root_.abs_le.2 ⟨?_, hu.sub_le_add_barrier hd hbd hz hconn hcov hsb hsf hR hκ hM
    (fun y hy => (le_abs_self _).trans (hf y hy)) (fun y hy => (le_abs_self _).trans (hbdry y hy)) hv⟩
  have h := hu.neg_data.sub_le_add_barrier (c := -c) hd hbd hz hconn hcov hsb
    (by simpa using hsf) hR hκ hM (fun y hy => by
      have := (neg_le_abs _).trans (hf y hy)
      simp only [Pi.neg_apply]
      linarith) (fun y hy => by
      have := (neg_le_abs _).trans (hbdry y hy)
      simp only [Pi.neg_apply]
      linarith) hv
  simp only [Pi.neg_apply] at h
  linarith

end ParameterizedWalk
