import SubcriticalLimit.SkelDef
import NonposCharge.Proofs.S14Ax
import NonposCharge.Proofs.S11SolA

/-!
# The cost of one good edge (the corresponding bound of the paper is (3.5))

`X = X_l + H_{0,l}`, so on a box where `H_{0,l} ≤ M` the metric of `X` is at most `e^{ζM}` times the metric of `X_l` (`ae_edge`). For a good edge the latter is at most `A 2^{-lφ(ζ)} ≤ A e^{-nζq}`,
`l ≥ λ(n)`, because `Q_d(ζ) ≥ √(2d) = q` for `0 < ζ ≤ c`.

* `ae_edge`: all levels `l`, only an upper bound for `H_{0,l}` on the box of the edge.
* `ae_edge_height`: `l ≥ λ(n)`, `H_{0,l} ≤ H_n(z) + M` on the box of the edge; `z` arbitrary.
* `ae_good_edge`: with numbers `b`, `s` as bounds for `osc_n(z)` and `|H_{0,l} - H_n|` on `cbox z (6e^{-n})`.
* `ae_good_edge_sup`: with the suprema themselves (`oscS`, `diffS`, finite by compactness).
* `ae_good_edge_er`: the form for `StA08`, with `Er n z ≤ r` and levels `λ(n) < l ≤ λ(n) + Jd n z`.

**The levels.** The box of an edge has radius `2·2^{-l}`. For `l ≥ λ(n) + 1` it lies in `cbox z (6e^{-n})`; for `l = λ(n)` it can leave this box, so the levels start at `λ(n) + 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open HigherDimLQGMetric (addFun ofCont)
open HigherDimLFPP.DGZ (latPt cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace SubcriticalLimit.A07

variable {d : ℕ}

/-! ### Numbers -/

theorem le_mul_log {n l : ℕ} (h : lam n ≤ l) : (n : ℝ) ≤ l * Real.log 2 := by
  have h1 : (lam n : ℝ) ≤ l := by exact_mod_cast h
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).1 ((le_lam n).trans h1)

theorem msh_eq_exp (l : ℕ) : msh l = Real.exp (-(l * Real.log 2)) := by
  rw [msh_eq_rpow, Real.rpow_def_of_pos two_pos]; ring_nf

theorem msh_le {n l : ℕ} (h : lam n ≤ l) : msh l ≤ Real.exp (-n) := by
  rw [msh_eq_exp]; exact Real.exp_le_exp.2 (neg_le_neg (le_mul_log h))

theorem two_msh_le {n l : ℕ} (h : lam n + 1 ≤ l) : 2 * msh l ≤ Real.exp (-n) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [msh_succ]
  linarith [msh_le (n := n) (l := k) (by omega)]

/-- `2^{-lφ(ζ)} ≤ e^{-ζqn}` -/
theorem msh_rpow_le (hd : 2 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {n l : ℕ} (h : lam n ≤ l) : msh l ^ phi d ζ ≤ Real.exp (-(ζ * (Mx.qd d * n))) := by
  have h1 : Mx.qd d ≤ Q d ζ := ST.sqrt_le_Q hd hζ
  have h2 : 0 ≤ Mx.qd d := Real.sqrt_nonneg _
  have h3 : Mx.qd d * n ≤ Q d ζ * (l * Real.log 2) := mul_le_mul h1 (le_mul_log h) n.cast_nonneg (h2.trans h1)
  rw [msh_eq_exp, ← Real.exp_mul, phi]
  refine Real.exp_le_exp.2 ?_
  have h4 := mul_le_mul_of_nonneg_left h3 hζ.1.le
  linarith

theorem edge_box_subset {n l : ℕ} (h : lam n + 1 ≤ l) {z p : Space d} (hp : p ∈ cbox z (5 * Real.exp (-n))) :
    cbox p (2 * msh l) ⊆ cbox z (6 * Real.exp (-n)) := fun x hx i => by
  have h1 := hx i
  have h2 := hp i
  have h3 := abs_sub_le (x i) (p i) (z i)
  linarith [two_msh_le h]

/-! ### The Weyl law between `X_l` and `X` -/

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ}

omit [NeZero d] in
theorem addFun_fineBelow (F : Distribution d) (f : C(Space d, ℝ)) : addFun (fineBelow F f) f = F := by
  rw [addFun, fineBelow, sub_add_cancel]

/-- `D_X = e^{ζ H_{0,l}} · D_{X_l}` -/
theorem ae_weyl_level (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ l : ℕ,
    IsLocallyRegular (D ζ (Xf S l ω)).toExtMetric ∧ (D ζ (S.Hfine ω)).toExtMetric = weylMet (D ζ (Xf S l ω)).toExtMetric fun x => Real.exp (ζ * S.H 0 l x ω) := by
  have := S.isProbabilityMeasure
  refine (ae_ball_iff hD.countable).2 fun ζ hζ => ae_all_iff.2 fun l => ?_
  have hη := Proofs.isLGFPlusCont_fineBelow hd S (l : ℝ≥0)
  have hZ := (hD.strong ζ hζ).strong
  filter_upwards [hZ.weyl P _ hη, Proofs.axioms_locallyRegular hd (hD.subset hζ).1 hZ P _ hη] with ω h1 h2
  refine ⟨h2, ExtMetric.ext fun ⟨x, y⟩ => ?_⟩
  have hc : Continuous fun x => Real.exp (ζ * S.H 0 l x ω) := Real.continuous_exp.comp (continuous_const.mul (S.sharp (l : ℝ≥0) ω).continuous)
  have h3 := h1 (S.sharp (l : ℝ≥0) ω) x y
  rw [addFun_fineBelow] at h3
  exact h3.trans (h2.weylMet_apply hc (fun x => Real.exp_pos _) (x, y)).symm

/-- **One edge, any level.** -/
theorem ae_edge (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (l : ℕ) (v v' : Zd d) (M : ℝ),
    (∀ x ∈ cbox (latPt (msh l) v) (2 * msh l), S.H 0 l x ω ≤ M) →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v') ≤ ENNReal.ofReal (Real.exp (ζ * M)) * ec S D ζ l v v' ω := by
  filter_upwards [ae_weyl_level hd S hD] with ω h ζ hζ l v v' M hM
  obtain ⟨h1, h2⟩ := h ζ hζ l
  rw [h2]
  exact Proofs.intDist_weylMet_le h1 (Real.continuous_exp.comp (continuous_const.mul (S.sharp (l : ℝ≥0) ω).continuous)) (fun x => Real.exp_pos _) (Real.exp_pos _)
    (fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM x hx) (hD.subset hζ).1.le)) _ _

/-- **A good edge at a level `l ≥ λ(n)`**, if `H_{0,l} ≤ H_n(z) + M` on the box of the edge. -/
theorem ae_edge_height (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ), lam n ≤ l → ∀ v : Zd d, ω ∈ Gd S D Λ A l v →
    ∀ M : ℝ, (∀ x ∈ cbox (latPt (msh l) v) (2 * msh l), S.H 0 l x ω ≤ Mx.Ht S n z ω + M) → ∀ v' : Zd d, LAdj v v' →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v') ≤ ENNReal.ofReal (A * Real.exp (-(ζ * Mx.V S n z ω) + ζ * M)) := by
  filter_upwards [ae_edge hd S hD] with ω h ζ hζ A n z l hl v hv M hM v' hv'
  refine (h ζ hζ l v v' _ hM).trans ((mul_le_mul' le_rfl (hv ζ hζ v' hv')).trans ?_)
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (msh_pos l).le _), ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (msh_rpow_le (by omega) (hD.subset hζ) hl) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, Mx.V]
  congr 1; ring

/-- **`A07Main`, cost of one good edge**: `b` bounds the oscillation of `H_n` and `s` the difference `|H_{0,l} - H_n|` on `cbox z (6e^{-n})`. One event for all `ζ`, `A`, `n`, `z`, `l`, `v`, `b`, `s`. -/
theorem ae_good_edge (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ), lam n + 1 ≤ l →
    ∀ v : Zd d, ω ∈ Gd S D Λ A l v → latPt (msh l) v ∈ cbox z (5 * Real.exp (-n)) → ∀ b s : ℝ,
      (∀ x ∈ cbox z (6 * Real.exp (-n)), |Mx.Ht S n x ω - Mx.Ht S n z ω| ≤ b) → (∀ x ∈ cbox z (6 * Real.exp (-n)), |S.H 0 l x ω - Mx.Ht S n x ω| ≤ s) →
        ∀ v' : Zd d, LAdj v v' → intDist (D ζ (S.Hfine ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v') ≤
          ENNReal.ofReal (A * Real.exp (-(ζ * Mx.V S n z ω) + ζ * b + ζ * s)) := by
  filter_upwards [ae_edge_height hd S hD] with ω h ζ hζ A n z l hl v hv hvz b s hb hs v' hv'
  have h1 := h ζ hζ A n z l (by omega) v hv (b + s) (fun x hx => ?_) v' hv'
  · rwa [mul_add, ← add_assoc] at h1
  · have hx' := edge_box_subset hl hvz hx
    linarith [(abs_le.1 (hb x hx')).2, (abs_le.1 (hs x hx')).2]

/-! ### The suprema -/

/-- `osc_n(z) = sup_{|x-z|_∞ ≤ 6e^{-n}} |H_n(x) - H_n(z)|` -/
def oscS (S : Setup K P) (n : ℕ) (z : Space d) (ω : Ω) : ℝ := ⨆ x : cbox z (6 * Real.exp (-n)), |Mx.Ht S n x ω - Mx.Ht S n z ω|

/-- `sup_{|x-z|_∞ ≤ 6e^{-n}} |H_{0,l}(x) - H_n(x)|` -/
def diffS (S : Setup K P) (n l : ℕ) (z : Space d) (ω : Ω) : ℝ := ⨆ x : cbox z (6 * Real.exp (-n)), |S.H 0 l x ω - Mx.Ht S n x ω|

theorem continuous_Ht (S : Setup K P) (n : ℕ) (ω : Ω) : Continuous fun x => Mx.Ht S n x ω :=
  S.continuous_H (div_nonneg n.cast_nonneg (Real.log_nonneg one_le_two)) ω

omit [NeZero d] in
theorem le_sup_cbox {f : Space d → ℝ} (hf : Continuous f) {z : Space d} {r : ℝ} {x : Space d} (hx : x ∈ cbox z r) : f x ≤ ⨆ y : cbox z r, f y := by
  have h1 : IsCompact (cbox z r) := isCompact_cbox z r
  have h2 : BddAbove (range fun y : cbox z r => f y) := by
    have := h1.bddAbove_image hf.continuousOn
    rwa [image_eq_range] at this
  exact le_ciSup h2 ⟨x, hx⟩

theorem le_oscS (S : Setup K P) {n : ℕ} {z x : Space d} (ω : Ω) (hx : x ∈ cbox z (6 * Real.exp (-n))) : |Mx.Ht S n x ω - Mx.Ht S n z ω| ≤ oscS S n z ω :=
  le_sup_cbox (f := fun x => |Mx.Ht S n x ω - Mx.Ht S n z ω|) ((continuous_Ht S n ω).sub continuous_const).abs hx

theorem le_diffS (S : Setup K P) {n : ℕ} (l : ℕ) {z x : Space d} (ω : Ω) (hx : x ∈ cbox z (6 * Real.exp (-n))) : |S.H 0 l x ω - Mx.Ht S n x ω| ≤ diffS S n l z ω :=
  le_sup_cbox (f := fun x => |S.H 0 l x ω - Mx.Ht S n x ω|) ((S.sharp (l : ℝ≥0) ω).continuous.sub (continuous_Ht S n ω)).abs hx

/-- **`A07Main` with the suprema.** -/
theorem ae_good_edge_sup (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ), lam n + 1 ≤ l →
    ∀ v : Zd d, ω ∈ Gd S D Λ A l v → latPt (msh l) v ∈ cbox z (5 * Real.exp (-n)) →
      ∀ v' : Zd d, LAdj v v' → intDist (D ζ (S.Hfine ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v') ≤
        ENNReal.ofReal (A * Real.exp (-(ζ * Mx.V S n z ω) + ζ * oscS S n z ω + ζ * diffS S n l z ω)) := by
  filter_upwards [ae_good_edge hd S hD] with ω h ζ hζ A n z l hl v hv hvz v' hv'
  exact h ζ hζ A n z l hl v hv hvz _ _ (fun x hx => le_oscS S ω hx) (fun x hx => le_diffS S l ω hx) v' hv'

/-- **`A07Main` with `Er`**, for `StA08`: the levels `λ(n) + 1 ≤ l ≤ λ(n) + Jd n z`. The term `Jd` with a minus sign pays for a part of the number of edges. -/
theorem ae_good_edge_er (hd : 3 ≤ d) (S : Setup K P) (hD : IsFam Λ D) (A : ℝ) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (n : ℕ) (z : Space d) (b r : ℝ), 0 ≤ r → Er S D Λ A n z ω ≤ ENNReal.ofReal r →
    (∀ x ∈ cbox z (6 * Real.exp (-n)), |Mx.Ht S n x ω - Mx.Ht S n z ω| ≤ b) → ∀ l : ℕ, lam n + 1 ≤ l → l ≤ lam n + Jd S D Λ A n z ω →
      ∀ v : Zd d, ω ∈ Gd S D Λ A l v → latPt (msh l) v ∈ cbox z (5 * Real.exp (-n)) →
        ∀ v' : Zd d, LAdj v v' → intDist (D ζ (S.Hfine ω)).toExtMetric (cbox (latPt (msh l) v) (2 * msh l)) (latPt (msh l) v) (latPt (msh l) v') ≤
          ENNReal.ofReal (A * Real.exp (-(ζ * Mx.V S n z ω) + ζ * b + ζ * (r - Jd S D Λ A n z ω))) := by
  filter_upwards [ae_good_edge hd S hD] with ω h ζ hζ n z b r hr hE hb l hl hl' v hv hvz v' hv'
  refine h ζ hζ A n z l hl v hv hvz b _ hb (fun x hx => ?_) v' hv'
  have h1 := (of_er_le hE hr).2.2 (l - lam n) (by omega) x hx
  rwa [Nat.add_sub_cancel' (by omega : lam n ≤ l)] at h1

end SubcriticalLimit.A07
