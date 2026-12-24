import ChargeContinuity.SkelDef2
import NonposCharge.Proofs.S08MeanSpl
import NonposCharge.Proofs.S02BandCov

/-!
# Words for Section 3 of the paper (`StC1` to `StC11`)

| paper | Lean |
|---|---|
| `V` | `V3 d`, the open ball of radius `6√d` (not the cube: a weight `d_U^{-p}` is not smooth near the edges of a cube); `V3c d` its closure, `Pl3 d` the plateau, the closed ball of radius `3√d ⊇ [-3,3]^d` |
| finite connected graph with rectifiable edges in `V` | `G : Gr d` with `IsGr D V G`: finitely many paths whose union is connected. (A finite union of paths is connected iff the paths can be subdivided to the edges of a connected abstract graph.) |
| weighted length with multiplicity, as a measure on `ℝ^d` | `G.mass D w`; `𝓜(G) = G.mass D w univ` |
| targets `z_i, j_i, J_i, W_i`, `i = 1, 2` | `T : Tgt d`, `T.W m i` (cube of radius `2·2^{-m}` about `z_i`), `T.J m i` (interval of length `2^{-m}/(2d)`), `T.Ok` |
| `B_i(x)`, (3.3) | `lexc α m (T.z i) f x ∈ [0,∞]` |
| `U_i(G)`, (3.4) | `pen α m T i f G.im ∈ [0,m]` |
| all parameters of the functional | `Q : Par d` = `(t, D, w, α, λ, m, T)` |
| the noise, as it is seen by the functional | `x : St d = 𝓓' × (ℕ → C(ℝ^d))`; `stX S ω = (X, (H_j)_j)` |
| objective, `F`, `g`, `ḡ` | `Q.obj x G`, `Q.F x ∈ [0,∞]`, `Q.g x`, `Q.gbar x` |
| translation `X(· + v)`, `H_j(· + v)` | `shSt v x` |
| shift of the noise by `v ∈ 𝓗_L` | `addSt K v L x`, `BandL L v` |
| `ν`, a weak limit of `ν_{G_n}` along near minimizers | `Q.IsLim x ν` |
| `C_X(x,z)` (starting depth `k`) | `covX K k x z` |
| `W_β`-weighted distance of `B̄(z,a')` and `B̄(z',a')` in `F ∖ (B(z,a'/2) ∪ B(z',a'/2))` | `punD D w F z z' a'` |
| the choices made once for Section 3 | `Y : Dat d`, `Y.Ok K` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open NonposCharge.Proofs (covInt)
open NonposCharge.Proofs.Mean (Fld lev kf sh bk)
open HigherDimLQGMetric (affineComp)
open HigherDimLFPP.DGZ (cbox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.Sec3

variable {d : ℕ}

/-! ### The region -/

variable (d) in
/-- `V`, the open ball of radius `6√d` -/
def V3 : Set (Space d) := Metric.ball 0 (6 * √d)
variable (d) in
/-- `V̄` -/
def V3c : Set (Space d) := Metric.closedBall 0 (6 * √d)
variable (d) in
/-- the plateau `{w = 1}`; it contains `[-3,3]^d` -/
def Pl3 : Set (Space d) := Metric.closedBall 0 (3 * √d)

/-! ### Graphs -/

/-- a finite family of parametrized paths -/
structure Gr (d : ℕ) where
  n : ℕ
  P : Fin n → ℝ → Space d
  u : Fin n → ℝ
  v : Fin n → ℝ

/-- the image -/
def Gr.im (G : Gr d) : Set (Space d) := ⋃ i, G.P i '' Icc (G.u i) (G.v i)

/-- **A competitor**: finitely many Euclidean continuous paths in `V` of finite `D`-length, whose union is connected (so there is at least one path). A single point is allowed. -/
structure IsGr (D : ExtMetric (Space d)) (V : Set (Space d)) (G : Gr d) : Prop where
  path : ∀ i, IsPath D (G.P i) (G.u i) (G.v i)
  cont : ∀ i, ContinuousOn (G.P i) (Icc (G.u i) (G.v i))
  sub : G.im ⊆ V
  conn : IsConnected G.im

open Classical in
/-- the measure `A ↦ ∫_{P ∩ A} w ds_D` of a path -/
def pathMeas (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v : ℝ) : Measure (Space d) :=
  if h : IsPath D P u v then ((curveArclengthMeasure (D.pt ∘ P) h.curve.1 h.curve.2 h.finite).withDensity fun s => ENNReal.ofReal (w (P s))).map P else 0

/-- **the weighted length of `G` in `A`**, with multiplicity -/
def Gr.mass (D : ExtMetric (Space d)) (w : Space d → ℝ) (G : Gr d) : Measure (Space d) := ∑ i, pathMeas D w (G.P i) (G.u i) (G.v i)

/-! ### Targets and the penalty -/

/-- two targets: centres `z_i`, coordinates `j_i`, signs `s_i` -/
structure Tgt (d : ℕ) where
  z : Fin 2 → Space d
  j : Fin 2 → Fin d
  s : Fin 2 → ℝ

/-- `z_i ∈ [-5/2,5/2]^d`, `|z_1 - z_2| ≥ 1/4`, `s_i = ±1`. (`|z_1 - z_2| ≤ 5√d` follows.) -/
structure Tgt.Ok (T : Tgt d) : Prop where
  mem : ∀ i, T.z i ∈ cbox (0 : Space d) (5 / 2)
  sep : 1 / 4 ≤ ‖T.z 0 - T.z 1‖
  sgn : ∀ i, T.s i = 1 ∨ T.s i = -1

/-- the cube `W_i` of radius `2·2^{-m}` about `z_i` -/
def Tgt.W (T : Tgt d) (m : ℕ) (i : Fin 2) : Set (Space d) := cbox (T.z i) (2 * msh m)
/-- the interval `J_i`, the points between `2^{-m}/(4d)` and `3·2^{-m}/(4d)` from the coordinate `j_i` of `z_i`, on the side `s_i` -/
def Tgt.J (T : Tgt d) (m : ℕ) (i : Fin 2) : Set ℝ := Metric.closedBall (T.z i (T.j i) + T.s i * (msh m / (2 * d))) (msh m / (4 * d))

/-- **`B_i(x) = sup_{l ≥ 0} [H_{m+l}(x) - H_m(z_i) - α l log 2]_+`**, (3.3) -/
def lexc (α : ℝ) (m : ℕ) (c : Space d) (f : Fld d) (x : Space d) : ℝ≥0∞ := ⨆ l : ℕ, ENNReal.ofReal (f (m + l) x - f m c - α * (l * Real.log 2))

/-- `min(m, inf_{x ∈ A ∩ W_i, x_{j_i} = s} B_i(x))`; an empty section gives `m` -/
def secPen (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) (s : ℝ) : ℝ≥0∞ := min (m : ℝ≥0∞) (⨅ (x : Space d) (_ : x ∈ A ∩ T.W m i ∧ x (T.j i) = s), lexc α m (T.z i) f x)

/-- **`U_i`**, (3.4), the average over `J_i` -/
def pen (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) : ℝ≥0∞ := (∫⁻ s in T.J m i, secPen α m T i f A s) / volume (T.J m i)

theorem msh_div_pos [NeZero d] (m : ℕ) {c : ℝ} (hc : 0 < c) : 0 < msh m / (c * d) := div_pos (msh_pos m) (mul_pos hc (Nat.cast_pos.2 (NeZero.pos d)))

theorem volume_J [NeZero d] (T : Tgt d) (m : ℕ) (i : Fin 2) : volume (T.J m i) ≠ 0 ∧ volume (T.J m i) ≠ ∞ :=
  ⟨(Metric.measure_closedBall_pos _ _ (msh_div_pos m (by norm_num))).ne', measure_closedBall_lt_top.ne⟩

/-- `U_i ≤ m` -/
theorem pen_le [NeZero d] (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) : pen α m T i f A ≤ m := by
  obtain ⟨h0, h1⟩ := volume_J T m i
  refine ENNReal.div_le_of_le_mul ((lintegral_mono fun s => min_le_left _ _).trans ?_)
  rw [setLIntegral_const]

/-- extreme case: an empty set pays the full penalty -/
theorem pen_empty [NeZero d] (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) : pen α m T i f ∅ = m := by
  obtain ⟨h0, h1⟩ := volume_J T m i
  simp only [pen, secPen, empty_inter, mem_empty_iff_false, false_and, iInf_false, iInf_top, min_top_right, setLIntegral_const]
  exact ENNReal.mul_div_cancel_right h0 h1

/-! ### The functional -/

/-- the state space: the distribution `X` and the levels `(H_j)_{j ≥ 0}` -/
abbrev St (d : ℕ) : Type := Distr d × Fld d

/-- **the parameters of the functional**: `t`, the assignment `D = D_t`, the weight, `α`, `λ`, `m`, the targets -/
structure Par (d : ℕ) where
  t : ℝ
  D : Distr d → LSCMetric (Space d)
  w : Space d → ℝ
  al : ℝ
  lam : ℝ
  m : ℕ
  T : Tgt d

namespace Par
variable (Q : Par d)

/-- the metric `D_t^X` -/
def E (x : St d) : ExtMetric (Space d) := (Q.D x.1).toExtMetric

/-- **the objective** `𝓜(G) + e^{λU_1(G)} + e^{λU_2(G)}` -/
def obj (x : St d) (G : Gr d) : ℝ≥0∞ := G.mass (Q.E x) Q.w univ + ∑ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal))

/-- **`F`**; `∞` if there is no competitor -/
def F (x : St d) : ℝ≥0∞ := ⨅ (G : Gr d) (_ : IsGr (Q.E x) (V3 d) G), Q.obj x G

/-- `λm/2` -/
def cap : ℝ := Q.lam * Q.m / 2

/-- **`g = min(log F, λm/2)`** -/
def g (x : St d) : ℝ := Real.log (min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap))).toReal

theorem two_le_F (hl : 0 ≤ Q.lam) (x : St d) : 2 ≤ Q.F x := by
  refine le_iInf₂ fun G _ => le_trans ?_ (le_add_of_nonneg_left (zero_le (a := G.mass (Q.E x) Q.w univ)))
  have h : ∀ i : Fin 2, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal)) := fun i =>
    ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hl ENNReal.toReal_nonneg))
  rw [Fin.sum_univ_two, ← one_add_one_eq_two]
  exact add_le_add (h 0) (h 1)

theorem g_le_cap (hl : 0 ≤ Q.lam) (x : St d) : Q.g x ≤ Q.cap := by
  have h0 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ 0 := (lt_min (two_pos.trans_le (Q.two_le_F hl x)) (ENNReal.ofReal_pos.2 (Real.exp_pos _))).ne'
  have h1 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  rw [g, Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 h1)]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (min_le_right _ _)

/-- `log 2 ≤ g`, as soon as `log 2 ≤ λm/2` -/
theorem log_two_le_g (hl : 0 ≤ Q.lam) (h : Real.log 2 ≤ Q.cap) (x : St d) : Real.log 2 ≤ Q.g x := by
  have h1 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  refine Real.log_le_log two_pos ?_
  have h2 : (2 : ℝ≥0∞) ≤ min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) := by
    refine le_min (Q.two_le_F hl x) ?_
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp two_pos).1 h)
  simpa using ENNReal.toReal_mono h1 h2

/-- `g < λm/2` is `F < e^{λm/2}` -/
theorem lt_exp_of_g_lt {x : St d} {s : ℝ} (hs : s ≤ Q.cap) (h : Q.g x < s) : Q.F x < ENNReal.ofReal (Real.exp s) := by
  by_contra h2
  have h1 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have h3 : ENNReal.ofReal (Real.exp s) ≤ min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) := le_min (not_lt.1 h2) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hs))
  have h4 := ENNReal.toReal_mono h1 h3
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
  exact absurd ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h4)).2 h4) (not_le.2 h)

/-- **`ν` is a weak limit of `ν_{G_n} = mass(G_n)/obj(G_n)` along competitors with `obj(G_n) → F`** -/
def IsLim (x : St d) (ν : Measure (Space d)) : Prop :=
  ∃ G : ℕ → Gr d, (∀ n, IsGr (Q.E x) (V3 d) (G n)) ∧ Tendsto (fun n => Q.obj x (G n)) atTop (𝓝 (Q.F x)) ∧
    LBMHigherDim.IsVagueLimitSeq (fun n => (Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) ν
end Par

/-! ### The noise -/

section Noise
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the state `(X, (H_j)_j)` of a noise -/
def stX (S : Setup K P) (ω : Ω) : St d := (S.Hfine ω, lev S ω)

theorem measurable_stX (S : Setup K P) : Measurable (stX S) := S.fine.measurable.prodMk (NonposCharge.Proofs.Mean.measurable_lev S)
end Noise

/-- the state seen from `v`: `X(· + v)`, `H_j(· + v)` -/
def shSt (v : Space d) (x : St d) : St d := (affineComp 1 v x.1, sh v x.2)

variable (d) in
/-- the uniform distribution of the translations, on the ball of radius `2^{-m}/(100 d)` -/
def tru (m : ℕ) : Measure (Space d) := (volume : Measure (Space d))[|Metric.closedBall 0 (msh m / (100 * d))]

instance [NeZero d] (m : ℕ) : IsProbabilityMeasure (tru d m) :=
  cond_isProbabilityMeasure_of_finite (Metric.measure_closedBall_pos _ _ (msh_div_pos m (by norm_num))).ne' measure_closedBall_lt_top.ne

/-- **`ḡ`**, the average of `g` over the translations -/
def Par.gbar (Q : Par d) (x : St d) : ℝ := ∫ v, Q.g (shSt v x) ∂(tru d Q.m)

/-- **`v ∈ 𝓗_L`**: `v` does not charge the scales in `(0, 2^{-L}]`. (The scales outside `(0,1)` do not act on `X` and `H_j`.) -/
def BandL (L : ℕ) (v : WhiteNoiseIndex d) : Prop := ∀ᵐ q : ℝ × Space d, 0 < q.1 → q.1 ≤ msh L → (v : ℝ × Space d → ℝ) q = 0

/-- **the state after the shift of the noise by `v ∈ 𝓗_L`**: `X + v_X`, `H_j + v_j`, `v_j(x) = ⟨v, k_{0,j,x}⟩`, `v_X = v_L` -/
def addSt (K : NoiseKernel d) (v : WhiteNoiseIndex d) (L : ℕ) (x : St d) : St d := (addF x.1 (kf K v L), x.2 + kf K v)

/-- **the mass part of the gradient** at the noise coordinate `q = (scale, y)`: `t ∫ k_{0,L,y+v}(q) ν(dy)` -/
def Mden (K : NoiseKernel d) (t : ℝ) (L : ℕ) (v : Space d) (ν : Measure (Space d)) (q : ℝ × Space d) : ℝ := t * ∫ y, bk K L (y + v) q ∂ν

/-! ### Punctured weighted distances -/

/-- `C_X(x,z)`, the covariance of the scales below `2^{-k}`. (At `x = z` it is infinite; Lean's value there is never used.) -/
def covX (K : NoiseKernel d) (k : ℕ) (x z : Space d) : ℝ := covInt K (x - z) 0 (msh k)

/-- **`W_β(x) = exp(-tβ(C_X(x,z) + C_{X_{k'}}(x,z')))`** -/
def Wb (K : NoiseKernel d) (t β : ℝ) (k' : ℕ) (z z' x : Space d) : ℝ := Real.exp (-(t * β * (covX K 0 x z + covX K k' x z')))

/-- **the `w`-weighted distance of `B̄(z,a')` and `B̄(z',a')` in `F ∖ (B(z,a'/2) ∪ B(z',a'/2))`** -/
def punD (D : ExtMetric (Space d)) (w : Space d → ℝ) (F : Set (Space d)) (z z' : Space d) (a' : ℝ) : ℝ≥0∞ :=
  ⨅ (x ∈ Metric.closedBall z a') (y ∈ Metric.closedBall z' a'), wdist D w (F \ (Metric.ball z (a' / 2) ∪ Metric.ball z' (a' / 2))) x y

/-- extreme case: if the holes cover `F`, there is no path and the distance is `∞`. So a bound "for every `a' > 0`" would be false. -/
theorem punD_eq_top {D : ExtMetric (Space d)} {w : Space d → ℝ} {F : Set (Space d)} {z z' : Space d} {a' : ℝ} (h : F ⊆ Metric.ball z (a' / 2)) : punD D w F z z' a' = ∞ := by
  have h1 : F \ (Metric.ball z (a' / 2) ∪ Metric.ball z' (a' / 2)) = ∅ := Set.sdiff_eq_empty.2 (h.trans subset_union_left)
  simp only [punD, wdist, h1, iInf_eq_top]
  exact fun x _ y _ P u v hP hm _ _ => absurd (hm (left_mem_Icc.2 hP.curve.1)) (notMem_empty _)

/-! ### The standing data of Section 3 -/

/-- **(3.1)** for one exponent `b₁`, on `V̄`, uniformly in `t ∈ I`: off probability `Ce^{-cn}`, `D_t^X(x,y) ≥ e^{-Cn}(|x-y| ∧ 1)^{b₁}`. This is `StB2`(b) for `T = {t}`, `θ = 1`. -/
def HolderLow [NeZero d] (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (I : Set ℝ) (b₁ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ I, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ),
    Off P (C * Real.exp (-(c * n))) fun ω => ∀ x ∈ V3c d, ∀ y ∈ V3c d, ENNReal.ofReal (Real.exp (-(C * n)) * min ‖x - y‖ 1 ^ b₁) ≤ D t (S.Hfine ω) (x, y)

/-- **what is chosen once**: the family, `I = [a,b]`, `β`, the numbers `p₀`, `p₁`, then `δ₀`, the exponent `b₁` of (3.1), the exponent `pw > b₁` of the weight, the weight `w` -/
structure Dat (d : ℕ) where
  χ : ℝ → ℝ
  D : ℝ → Distr d → LSCMetric (Space d)
  a : ℝ
  b : ℝ
  β : ℝ
  p₀ : ℝ
  p₁ : ℝ
  δ₀ : ℝ
  b₁ : ℝ
  pw : ℝ
  w : Space d → ℝ

/-- the hypotheses on these data. "Fixed constant" in Section 3 = depends on `K` and on `Y : Dat d` only. -/
structure Dat.Ok [NeZero d] (K : NoiseKernel d) (Y : Dat d) : Prop where
  a_pos : 0 < Y.a
  a_le : Y.a ≤ Y.b
  p₀_pos : 0 < Y.p₀
  p₁_pos : 0 < Y.p₁
  fam : IsFam K Y.χ Y.D
  unit : IsUnit2 K Y.D (Icc Y.a Y.b) Y.p₀
  beta_pos : 0 < Y.β
  beta_lt : Y.β < √(2 * d)
  del_pos : 0 < Y.δ₀
  del_le : Y.b * Y.δ₀ ≤ 1 / 2
  /-- `inf_I (α + β) > 0`, (3.2) -/
  marg : ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc Y.a Y.b, κ ≤ chg Y.χ t - Y.δ₀ + Y.β
  b₁_pos : 0 < Y.b₁
  low : HolderLow K Y.D (Icc Y.a Y.b) Y.b₁
  lt_pw : Y.b₁ < Y.pw
  weight : IsBdyWeight (V3 d) Y.w Y.pw (Pl3 d)

/-- the functional at `t`, with `α = q(t) - δ₀` -/
def Dat.par (Y : Dat d) (t lam : ℝ) (m : ℕ) (T : Tgt d) : Par d := ⟨t, Y.D t, Y.w, chg Y.χ t - Y.δ₀, lam, m, T⟩

end ChargeContinuity.Skel.Sec3
