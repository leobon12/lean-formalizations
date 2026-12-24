import ChargeContinuity.SkelQJoin

/-!
# From `StQ1`–`StQ9` to `StQ10`, the main theorem

`q10u_of`. The functions of `x = 1/v`: `Λ`, `T`, `W_m`, `1/λ`, `1/λ'`, `1/h`, `X₅ = T + 1/h`, `1/w₀ = Φ_b(X₅)`, `B`, `X₆`, `1/ι = Φ_c(X₆)`, `R`, `X`, `M`, `X'`, `Y`, in this order; every one is in `𝒯` because it is made of the earlier ones and the functions of the steps.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Skel
open A1 (InT)

theorem Off.and3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Ω → Prop} (hp : 0 ≤ p) (h1 : Off P (p / 8) A₁) (h2 : Off P (p / 8) A₂) (h3 : Off P (p / 8) A₃) (h4 : Off P (p / 8) A₄)
    (h5 : Off P (p / 8) A₅) (h6 : Off P (p / 8) A₆) (h7 : Off P (p / 8) A₇) (h8 : Off P (p / 8) A₈) : Off P p fun ω => ((A₁ ω ∧ A₂ ω) ∧ A₃ ω ∧ A₄ ω) ∧ (A₅ ω ∧ A₆ ω) ∧ A₇ ω ∧ A₈ ω := by
  have h0 : 0 ≤ p / 8 := by positivity
  refine (((h1.and h2 h0 h0).and (h3.and h4 h0 h0) (by positivity) (by positivity)).and ((h5.and h6 h0 h0).and (h7.and h8 h0 h0) (by positivity) (by positivity)) (by positivity) (by positivity)).le (le_of_eq (by ring))

/-- the bound of `|t - s|` splits -/
theorem inv_le_of {Y Z τ : ℝ} (hZ : 0 < Z) (h : Z ≤ Y) (hτ : τ ≤ Y⁻¹) : τ ≤ Z⁻¹ := hτ.trans (inv_anti₀ hZ h)

/-- the values of all functions at one `x = 1/v` -/
structure QV where
  (x Λ T W il il' ih X5 Fb Ya Fa B X6 Fc R X F6 Z L X' N E F8 F9 Y : ℝ)

/-- the recursion for the numbers; all of them are `≥ 1` -/
structure QV.Rec (V : QV) (a b A₀ a₀ C₀ ρ Λ₀ C₇ : ℝ) : Prop where
  il : V.il = 200 * (C₀ / a₀) * (V.W * V.Λ)
  il' : V.il' = 400 * (V.x * (V.il * (V.Λ * (1 + 2 * V.T))))
  ih : V.ih = 16000 * (C₀ / a₀) * (V.x * (V.il * V.Λ))
  X5 : V.X5 = V.T + V.ih
  Ya : V.Ya = V.Fb + 40 * V.Λ + 40 * ρ⁻¹
  B : V.B = 3 * A₀ * V.Fa + 3
  X6 : V.X6 = A₀ + V.Fb + 2 * V.il' + 2 * V.B + 2 * (V.B * V.ih)
  R : V.R = Λ₀ + V.Λ + V.T + V.Fb + V.Fc
  X : V.X = V.R + V.W + V.il' + V.ih + V.B + V.x + A₀ + a₀⁻¹ + ρ⁻¹
  Z : V.Z = (a⁻¹ + 1) * V.F6
  L : V.L = C₇ * V.Z
  X' : V.X' = V.X + V.L
  E : V.E = Real.exp ((1 + b) * V.L)
  Y : V.Y = V.N + V.L + V.E + (V.R + V.F8 + V.F9) + 100 * (V.L * V.x) + 2 * (V.il * V.Λ)
  one : 1 ≤ V.x ∧ 1 ≤ V.Λ ∧ 1 ≤ V.T ∧ 1 ≤ V.W ∧ 1 ≤ V.il ∧ 1 ≤ V.il' ∧ 1 ≤ V.ih
  one₂ : 1 ≤ V.X5 ∧ 1 ≤ V.Fb ∧ 1 ≤ V.Ya ∧ 1 ≤ V.Fa ∧ 1 ≤ V.B ∧ 1 ≤ V.X6 ∧ 1 ≤ V.Fc
  one₃ : 1 ≤ V.R ∧ 1 ≤ V.X ∧ 1 ≤ V.F6 ∧ 1 ≤ V.Z ∧ 1 ≤ V.L ∧ 1 ≤ V.X' ∧ 1 ≤ V.N ∧ 1 ≤ V.E
  one₄ : 1 ≤ V.F8 ∧ 1 ≤ V.F9 ∧ 1 ≤ V.L * V.x ∧ 1 ≤ V.B * V.ih ∧ 1 ≤ V.il * V.Λ

/-- **All numbers together are one function of the class `𝒯`** of `x = 1/v`. -/
theorem exists_QV {a b A₀ a₀ C₀ ρ Λ₀ C₇ : ℝ} (ha : 0 < a) (hb : 0 < b) (hA₀ : 1 ≤ A₀) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (hC04 : 4 ≤ C₀) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (hΛ₀ : 1 ≤ Λ₀) (hC₇ : 1 ≤ C₇)
    {Φ₂ Ψ Φ₄ Φa Φb Φc Φ₆ Φ₇ Φ₈ Φ₉ : ℝ → ℝ} (i2 : InT Φ₂) (iΨ : InT Ψ) (i4 : InT Φ₄) (ia : InT Φa) (ib : InT Φb) (ic : InT Φc) (i6 : InT Φ₆) (i7 : InT Φ₇) (i8 : InT Φ₈) (i9 : InT Φ₉) :
    ∃ Y : ℝ → ℝ, InT Y ∧ ∀ x, 1 ≤ x → ∃ V : QV, V.Y = Y x ∧ V.x = x ∧ V.Λ = Φ₂ x ∧ V.T = Φ₄ V.Λ ∧ V.W = Ψ x ∧ V.Fb = Φb V.X5 ∧ V.Fa = Φa V.Ya ∧ V.Fc = Φc V.X6 ∧ V.F6 = Φ₆ V.X ∧
      V.N = Φ₇ (V.Z + 100 * (1 + b) * V.x) ∧ V.F8 = Φ₈ V.X' ∧ V.F9 = Φ₉ V.X' ∧ V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇ := by
  have hc : 4 ≤ C₀ / a₀ := by rw [le_div_iff₀ ha₀]; linarith
  have iT : InT fun x => Φ₄ (Φ₂ x) := i4.comp i2
  obtain ⟨il, eil, iil⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = 200 * (C₀ / a₀) * (Ψ x * Φ₂ x)) ∧ InT f := ⟨_, fun _ => rfl, (iΨ.mul i2).const_mul (by linarith)⟩
  obtain ⟨il', eil', iil'⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = 400 * (x * (il x * (Φ₂ x * (1 + 2 * Φ₄ (Φ₂ x)))))) ∧ InT f :=
    ⟨_, fun _ => rfl, (InT.id.mul (iil.mul (i2.mul ((InT.const le_rfl).add (iT.const_mul (by norm_num)))))).const_mul (by norm_num)⟩
  obtain ⟨ih, eih, iih⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = 16000 * (C₀ / a₀) * (x * (il x * Φ₂ x))) ∧ InT f := ⟨_, fun _ => rfl, (InT.id.mul (iil.mul i2)).const_mul (by linarith)⟩
  obtain ⟨X5, eX5, iX5⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Φ₄ (Φ₂ x) + ih x) ∧ InT f := ⟨_, fun _ => rfl, iT.add iih⟩
  obtain ⟨Fb, eFb, iFb⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Φb (X5 x)) ∧ InT f := ⟨_, fun _ => rfl, ib.comp iX5⟩
  obtain ⟨Ya, eYa, iYa⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Fb x + 40 * Φ₂ x + 40 * ρ⁻¹) ∧ InT f :=
    ⟨_, fun _ => rfl, (iFb.add (i2.const_mul (by norm_num))).add (InT.const (by linarith [(one_le_inv₀ hρ).2 (by linarith : ρ ≤ 1)]))⟩
  obtain ⟨B, eB, iB⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = 3 * A₀ * Φa (Ya x) + 3) ∧ InT f := ⟨_, fun _ => rfl, ((ia.comp iYa).const_mul (by linarith)).add (InT.const (by norm_num))⟩
  obtain ⟨X6, eX6, iX6⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = A₀ + Fb x + 2 * il' x + 2 * B x + 2 * (B x * ih x)) ∧ InT f :=
    ⟨_, fun _ => rfl, ((((InT.const hA₀).add iFb).add (iil'.const_mul (by norm_num))).add (iB.const_mul (by norm_num))).add ((iB.mul iih).const_mul (by norm_num))⟩
  obtain ⟨Fc, eFc, iFc⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Φc (X6 x)) ∧ InT f := ⟨_, fun _ => rfl, ic.comp iX6⟩
  obtain ⟨R, eR, iR⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Λ₀ + Φ₂ x + Φ₄ (Φ₂ x) + Fb x + Fc x) ∧ InT f := ⟨_, fun _ => rfl, ((((InT.const hΛ₀).add i2).add iT).add iFb).add iFc⟩
  obtain ⟨X, eX, iX⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = R x + Ψ x + il' x + ih x + B x + x + A₀ + a₀⁻¹ + ρ⁻¹) ∧ InT f :=
    ⟨_, fun _ => rfl, (((((((iR.add iΨ).add iil').add iih).add iB).add InT.id).add (InT.const hA₀)).add (InT.const ((one_le_inv₀ ha₀).2 ha₀1))).add (InT.const ((one_le_inv₀ hρ).2 (by linarith)))⟩
  obtain ⟨Z, eZ, iZ⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = (a⁻¹ + 1) * Φ₆ (X x)) ∧ InT f := ⟨_, fun _ => rfl, (i6.comp iX).const_mul (by linarith [inv_pos.2 ha])⟩
  obtain ⟨L, eL, iL⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = C₇ * Z x) ∧ InT f := ⟨_, fun _ => rfl, iZ.const_mul hC₇⟩
  obtain ⟨X', eX', iX'⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = X x + L x) ∧ InT f := ⟨_, fun _ => rfl, iX.add iL⟩
  obtain ⟨N, eN, iN⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Φ₇ (Z x + 100 * (1 + b) * x)) ∧ InT f := ⟨_, fun _ => rfl, i7.comp (iZ.add (InT.id.const_mul (by linarith)))⟩
  obtain ⟨E, eE, iE⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = Real.exp ((1 + b) * L x)) ∧ InT f := ⟨_, fun _ => rfl, (iL.const_mul (by linarith)).exp⟩
  obtain ⟨Y, eY, iY⟩ : ∃ f : ℝ → ℝ, (∀ x, f x = N x + L x + E x + (R x + Φ₈ (X' x) + Φ₉ (X' x)) + 100 * (L x * x) + 2 * (il x * Φ₂ x)) ∧ InT f :=
    ⟨_, fun _ => rfl, ((((iN.add iL).add iE).add ((iR.add (i8.comp iX')).add (i9.comp iX'))).add ((iL.mul InT.id).const_mul (by norm_num))).add ((iil.mul i2).const_mul (by norm_num))⟩
  refine ⟨Y, iY, fun x hx => ⟨⟨x, Φ₂ x, Φ₄ (Φ₂ x), Ψ x, il x, il' x, ih x, X5 x, Fb x, Ya x, Φa (Ya x), B x, X6 x, Fc x, R x, X x, Φ₆ (X x), Z x, L x, X' x, N x, E x, Φ₈ (X' x), Φ₉ (X' x), Y x⟩,
    rfl, rfl, rfl, rfl, rfl, eFb x, rfl, eFc x, rfl, eN x, rfl, rfl,
    { il := eil x, il' := eil' x, ih := eih x, X5 := eX5 x, Ya := eYa x, B := eB x, X6 := eX6 x, R := eR x, X := eX x, Z := eZ x, L := eL x, X' := eX' x, E := eE x, Y := eY x
      one := ⟨hx, i2.one_le x hx, iT.one_le x hx, iΨ.one_le x hx, iil.one_le x hx, iil'.one_le x hx, iih.one_le x hx⟩
      one₂ := ⟨iX5.one_le x hx, iFb.one_le x hx, iYa.one_le x hx, (ia.comp iYa).one_le x hx, iB.one_le x hx, iX6.one_le x hx, iFc.one_le x hx⟩
      one₃ := ⟨iR.one_le x hx, iX.one_le x hx, (i6.comp iX).one_le x hx, iZ.one_le x hx, iL.one_le x hx, iX'.one_le x hx, iN.one_le x hx, iE.one_le x hx⟩
      one₄ := ⟨(i8.comp iX').one_le x hx, (i9.comp iX').one_le x hx, (iL.mul InT.id).one_le x hx, (iB.mul iih).one_le x hx, (iil.mul i2).one_le x hx⟩ }⟩⟩

/-- the numbers of Section 6 made of the values -/
def QV.num (V : QV) (v A₀ a₀ a₁ C₀ ρ : ℝ) : QNum := ⟨v, A₀, a₀, a₁, C₀, ρ, V.Λ, V.W, V.T, V.il⁻¹, V.il'⁻¹, V.ih⁻¹, V.Fb⁻¹, V.B, V.Fc⁻¹, V.R⟩

section Rec
variable {V : QV} {a b A₀ a₀ a₁ C₀ ρ Λ₀ C₇ v : ℝ}

theorem QV.Rec.ok (h : V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇) (hv : 0 < v) (hv1 : v < 1 / 100) (hx : V.x = v⁻¹) (hA₀ : 1 ≤ A₀) (ha₀ : 0 < a₀) (ha₀1 : a₀ ≤ 1) (ha₁ : 0 < a₁) (hC04 : 4 ≤ C₀) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 100)
    (hΛ : 100 ≤ V.Λ) (hb6 : 100 / ρ ≤ V.Fb) (hc6 : 10 * V.X6 ≤ V.Fc) : (V.num v A₀ a₀ a₁ C₀ ρ).Ok := by
  obtain ⟨-, -, oT, oW, -, oil', -⟩ := h.one
  obtain ⟨-, -, -, oa, oB, -⟩ := h.one₂
  obtain ⟨-, -, -, oBh, -⟩ := h.one₄
  have hB : 2 < V.B := by
    rw [h.B]
    have : 0 < A₀ * V.Fa := by positivity
    linarith
  exact num_ok hv hv1 hA₀ ha₀ ha₀1 ha₁ hC04 hρ hρ1 hΛ oW oT h.il (hx ▸ h.il') (hx ▸ h.ih) hb6 hB (by linarith [h.X6]) hc6 h.one₃.1

theorem QV.Rec.bdd (h : V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇) (hv : 0 < v) (hx : V.x = v⁻¹) (hA₀ : 1 ≤ A₀) (ha₀ : 0 < a₀) (hρ : 0 < ρ) (hΛ₀ : 1 ≤ Λ₀) {X₁ : ℝ} (hX₁ : V.X ≤ X₁) : (V.num v A₀ a₀ a₁ C₀ ρ).Bdd X₁ := by
  obtain ⟨-, oΛ, oT, oW, -, oil', oih⟩ := h.one
  obtain ⟨-, ob, -, -, oB, -, oc⟩ := h.one₂
  have e10 := h.R
  have e11 := h.X
  rw [hx] at e11
  have q1 : 0 < v⁻¹ := inv_pos.2 hv
  have q2 : 0 < a₀⁻¹ := inv_pos.2 ha₀
  have q3 : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hi : ∀ y : ℝ, 0 < y → y ≤ X₁ → X₁⁻¹ ≤ y⁻¹ := fun y h0 h1 => inv_anti₀ h0 h1
  unfold QV.num
  exact { Λ_le := by dsimp only; linarith, Wm_le := by dsimp only; linarith, T_le := by dsimp only; linarith, lam'_ge := hi _ (by linarith) (by linarith), h_ge := hi _ (by linarith) (by linarith)
          w₀_ge := hi _ (by linarith) (by linarith), B_le := by dsimp only; linarith, ι_ge := hi _ (by linarith) (by linarith), R_le := by dsimp only; linarith
          v_ge := by simpa using hi _ q1 (by linarith), A₀_le := by dsimp only; linarith
          a₀_ge := by simpa using hi _ q2 (by linarith), ρ_ge := by simpa using hi _ q3 (by linarith) }

/-- the inequalities between the bounds which the package needs -/
theorem QV.Rec.ineq (h : V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇) (hA₀ : 1 ≤ A₀) (hρ : 0 < ρ) :
    V.X5⁻¹ ≤ V.ih⁻¹ ∧ V.X6⁻¹ ≤ V.il'⁻¹ / 2 ∧ V.X6⁻¹ ≤ V.ih⁻¹ / (2 * V.B) ∧ V.Ya⁻¹ ≤ min V.Fb⁻¹ (Q3.width V.Λ⁻¹ V.Λ⁻¹ ρ) ∧ V.Y⁻¹ ≤ V.il⁻¹ * V.Λ⁻¹ / 2 := by
  obtain ⟨-, oΛ, oT, oW, oil, oil', oih⟩ := h.one
  obtain ⟨-, ob, oYa, -, oB, -, oc⟩ := h.one₂
  obtain ⟨oR, -, -, -, oL, -, oN, oE⟩ := h.one₃
  obtain ⟨o8, o9, oLx, oBh, oil2⟩ := h.one₄
  have e4 := h.X5
  have e6 := h.Ya
  have e8 := h.X6
  have e17 := h.Y
  have q3 : 0 < ρ⁻¹ := inv_pos.2 hρ
  refine ⟨inv_anti₀ (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
  · calc V.X6⁻¹ ≤ (2 * V.il')⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = _ := by rw [mul_inv]; ring
  · calc V.X6⁻¹ ≤ (2 * (V.B * V.ih))⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = _ := by rw [mul_inv, mul_inv]; field_simp
  · have hw40 : Q3.width V.Λ⁻¹ V.Λ⁻¹ ρ = min V.Λ⁻¹ ρ / 40 := by unfold Q3.width; rw [← min_assoc, min_self]
    refine le_min (inv_anti₀ (by linarith) (by linarith)) ?_
    rw [hw40, le_div_iff₀ (by norm_num)]
    have k1 : ∀ y : ℝ, 0 < y → 40 * y ≤ V.Ya → V.Ya⁻¹ * 40 ≤ y⁻¹ := fun y h0 h1 => by
      calc V.Ya⁻¹ * 40 ≤ (40 * y)⁻¹ * 40 := mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h1) (by norm_num)
        _ = y⁻¹ := by field_simp
    exact le_min (k1 _ (by linarith) (by linarith)) (by simpa using k1 ρ⁻¹ q3 (by linarith))
  · calc V.Y⁻¹ ≤ (2 * (V.il * V.Λ))⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = V.il⁻¹ * V.Λ⁻¹ / 2 := by rw [mul_inv, mul_inv]; ring

/-- `|t-s| ≤ 1/Y` is enough for every step -/
theorem QV.Rec.tau (h : V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇) (hΛ₀ : 1 ≤ Λ₀) {τ : ℝ} (hτ : τ ≤ V.Y⁻¹) :
    (τ ≤ Λ₀⁻¹ ∧ τ ≤ V.Λ⁻¹ ∧ τ ≤ V.T⁻¹) ∧ (τ ≤ V.Fb⁻¹ ∧ τ ≤ V.Fc⁻¹) ∧ τ ≤ V.F8⁻¹ ∧ τ ≤ V.F9⁻¹ ∧ τ ≤ (100 * (V.L * V.x))⁻¹ := by
  obtain ⟨-, oΛ, oT, -⟩ := h.one
  obtain ⟨-, ob, -, -, -, -, oc⟩ := h.one₂
  obtain ⟨oR, -, -, -, oL, -, oN, oE⟩ := h.one₃
  obtain ⟨o8, o9, oLx, -, oil2⟩ := h.one₄
  have e10 := h.R
  have e17 := h.Y
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> exact inv_le_of (by linarith) (by linarith) hτ

/-- the list is as in Proposition 6.1 -/
theorem QV.Rec.list (h : V.Rec a b A₀ a₀ C₀ ρ Λ₀ C₇) (ha : 0 < a) (hab : a ≤ b) {d : ℕ} {𝓛 : Finset (Space d → ℝ)} (hcard : (𝓛.card : ℝ) ≤ V.N) (hsh : ∀ f ∈ 𝓛, IsShift f V.L) : IsQList a b V.Y 𝓛 := by
  obtain ⟨-⟩ := h.one
  obtain ⟨oR, -, -, -, oL, -, oN, oE⟩ := h.one₃
  obtain ⟨o8, o9, oLx, -, oil2⟩ := h.one₄
  have e17 := h.Y
  have hYL : V.L ≤ V.Y := by linarith
  refine ⟨by linarith, fun f hf => ⟨(hsh f hf).smooth, (hsh f hf).supp, fun j hj z => ((hsh f hf).deriv j hj z).trans hYL, (hsh f hf).cm.mono hYL⟩, fun f hf t ht z => ?_⟩
  have h0 : |f z| ≤ V.L := by simpa using (hsh f hf).deriv 0 (Nat.zero_le _) z
  have h1 : |t * f z| ≤ (1 + b) * V.L := by
    rw [abs_mul, abs_of_pos (ha.trans_le ht.1)]
    exact mul_le_mul (by linarith [ht.2]) h0 (abs_nonneg _) (by linarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hE : V.E ≤ V.Y := by linarith
  refine ⟨(inv_anti₀ (by linarith) hE).trans ?_, le_trans ?_ hE⟩
  · rw [h.E, ← Real.exp_neg]; exact Real.exp_le_exp.2 h2
  · rw [h.E]; exact Real.exp_le_exp.2 h3

end Rec

/-- **The deterministic end**: package, `StQ6`, `StQ7` and the conclusions of `StQ8`, `StQ9` give the two alternatives for the path `P`. -/
theorem end_of {d : ℕ} {M N : ExtMetric (Space d)} {wB : Space d → ℝ} {n : QNum} {G : QGeo d} {t s a b Z L X X' Y : ℝ} {𝓛 : Finset (Space d → ℝ)} {P : ℝ → Space d} {p q : ℝ}
    (ok : n.Ok) (ha : 0 < a) (ht : t ∈ Icc a b) (hXX : n.Bdd X') (hLX : L ≤ X') (hY : Y⁻¹ ≤ n.lam * n.Λ⁻¹ / 2) (hτ : |t - s| * L ≤ n.v / 100) 
    (hGx : G.x = P (fstV P p q (Metric.closedBall 0 1))) (hGy : G.y = P (lstV P p q (Metric.closedBall 0 1))) (hlen : n.a₀ ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1))
    (hm : ∃ m : Space d → ℝ, IsMult wB n G m ∧ ∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j (fun y => Real.log (m y)) z‖ ≤ X) (hZ : a⁻¹ * X ≤ Z) (hsh : ∀ f ∈ 𝓛, IsShift f L)
    (h7 : ∀ f₀ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → (∀ z, ‖z‖ ≤ 3 / 50 ∨ 1 - n.ρ ≤ ‖z‖ → f₀ z = 0) → (∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j f₀ z‖ ≤ Z) → ∃ f ∈ 𝓛, ∀ z, f₀ z ≤ f z ∧ f z ≤ f₀ z + 2 * (100 * (1 + b) * n.v⁻¹)⁻¹)
    (E8 : ∀ (m f : Space d → ℝ), n.Bdd X' → IsMult wB n G m → IsShift f X' → IsNear t s n.v m f → wdist M (ew t f) (inspC 0 1) G.x G.y ≤ ENNReal.ofReal (n.a₀ / 2))
    (E9 : ∀ (m f : Space d → ℝ), n.Bdd X' → IsMult wB n G m → IsShift f X' → IsNear t s n.v m f → ∀ (Q : ℝ → Space d) (p q : ℝ), IsVis M (ew t f) 0 1 Q p q → SpanLe Q p q 0 1 n.A₀ →
      QActive N s f 0 1 1 1 (n.lam * n.Λ⁻¹ / 2) n.v Q p q ∨ QSkip M f 0 1 (n.a₀ / 32) Q p q) :
    ∃ f ∈ 𝓛, wdist M (ew t (mvf f 0 1)) (inspC 0 1) (P (fstV P p q (Metric.closedBall 0 1))) (P (lstV P p q (Metric.closedBall 0 1))) ≤
        ENNReal.ofReal (lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) - 2 * (n.a₀ / 8) * 1) ∧
      2 * (n.a₀ / 8) * 1 ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) ∧
      ∀ (Q : ℝ → Space d) (p' q' : ℝ), IsVis M (ew t (mvf f 0 1)) 0 1 Q p' q' → SpanLe Q p' q' 0 1 (n.A₀ * 1) → QActive N s f 0 1 1 1 Y⁻¹ n.v Q p' q' ∨ QSkip M f 0 1 (n.a₀ / 8 / 4 * 1) Q p' q' := by
  obtain ⟨m, hm, hmb⟩ := hm
  have hm0 : ∀ z, 0 < m z := fun z => ok.lam'_pos.trans_le (hm.range z).1
  have ha₀ := ok.a₀_pos
  obtain ⟨g1, g2⟩ := ideal_shift ha ht.1 hm.smooth hm0 hmb
  obtain ⟨f, hf, hff⟩ := h7 (fun z => t⁻¹ * Real.log (m z)) g1 (fun z hz => by simp [hm.one z hz]) (fun j hj z => (g2 j hj z).trans hZ)
  have near : IsNear t s n.v m f := near_of ok.v_pos ok.v_lt (ha.trans_le ht.1) ht.2 hm0 hff (fun z => by simpa using (hsh f hf).deriv 0 (Nat.zero_le _) z) hτ
  have hfX : IsShift f X' := ⟨(hsh f hf).smooth, (hsh f hf).supp, fun j hj z => ((hsh f hf).deriv j hj z).trans hLX, (hsh f hf).cm.mono hLX⟩
  have r8 := E8 m f hXX hm hfX near
  refine ⟨f, hf, ?_, by linarith, fun Q p₂ q₂ hQ hsQ => ?_⟩
  · rw [mvf_unit, ← hGx, ← hGy]
    exact r8.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [mvf_unit] at hQ
    rw [mul_one] at hsQ
    refine (E9 m f hXX hm hfX near Q p₂ q₂ hQ hsQ).imp (fun h => h.mono zero_le_one hY) fun h => ?_
    rwa [show n.a₀ / 8 / 4 * 1 = n.a₀ / 32 by ring]

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **`StQ10` from `StQ1`–`StQ9` (unit scale)** -/
theorem q10u_of (h1 : StQ1 K) (h2a : StQ2a d) (h2b : StQ2b K) (h4 : StQ4 K) (h5a : StQ5a K) (h5b : StQ5b K) (h5c : StQ5c K) (h6 : StQ6 d) (h7 : StQ7 d) (h8 : StQ8 K) (h9 : StQ9 K) : StQ10u K := by
  refine QNode.to' ((QNode.and (QNode.and h1 (QNode.and h2b h4)) (QNode.and h5a (QNode.and h5b h5c))).and (QNode.and h8 h9)) ?_
  rintro χ D a b wB φ pw ha hab hpw hwB ⟨⟨⟨h1, h2b, h4⟩, h5a, h5b, h5c⟩, ⟨C₁, hC₁, h8⟩, C₁', hC₁', h9⟩ p' hp'
  have hp : 0 < p' / 8 := by positivity
  obtain ⟨a₀, ha₀, ha₀1, h1⟩ := h1 _ hp
  refine ⟨a₀ / 8, by positivity, fun A₀ hA₀ => ?_⟩
  obtain ⟨a₁, Λ₀, ha₁, hΛ₀, h1⟩ := h1 A₀ hA₀
  obtain ⟨𝓕, hF, hF'⟩ := h2a a₁ ha₁
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max C₁ C₁' := ⟨_, rfl⟩
  have hC01 : C₁ ≤ C₀ := hC₀ ▸ le_max_left _ _
  have hC02 : C₁' ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hC04 : 4 ≤ C₀ := hC₁.trans hC01
  have hC00 : 0 < C₀ := by linarith
  obtain ⟨Φ₂, Ψ, i2, iΨ, hΦ₂, h2b⟩ := h2b 𝓕 hF _ hp
  obtain ⟨ρ, Φ₄, hρ, hρ1, hρa, i4, h4⟩ := h4 _ a₁ Λ₀ (a₀ / (200 * C₀)) hp ha₁ hΛ₀ (by positivity)
  obtain ⟨Φa, ia, h5a⟩ := h5a _ hp
  obtain ⟨Φb, ib, hΦb, h5b⟩ := h5b _ ρ hp hρ hρ1
  obtain ⟨Φc, ic, hΦc, h5c⟩ := h5c _ ρ hp hρ hρ1
  obtain ⟨Φ₆, i6, h6⟩ := h6 wB pw hpw hwB
  obtain ⟨C₇, Φ₇, hC₇, i7, h7⟩ := h7 ρ hρ hρ1
  obtain ⟨Φ₈, i8, h8⟩ := h8 _ hp
  obtain ⟨Φ₉, i9, h9⟩ := h9 _ hp
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨Y, iY, hV⟩ := exists_QV ha hb hA₀ ha₀ ha₀1 hC04 hρ hρ1 hΛ₀ hC₇ i2 iΨ i4 ia ib ic i6 i7 i8 i9
  refine ⟨Y, iY, fun v hv hv1 => ?_⟩
  have hx1 : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 (by linarith)
  have h2b := h2b v hv hv1
  have hΛ := hΦ₂ _ hx1
  obtain ⟨V, eY, ex, e2, eT, eW, eb, ea, ec, e6, e7, e8, e9, rec⟩ := hV v⁻¹ hx1
  rw [← eY]
  rw [← e2] at hΛ
  rw [← e2, ← eW] at h2b
  obtain ⟨-, oΛ, oT, -⟩ := rec.one
  obtain ⟨o5, ob, oYa, oa, oB, o6, oc⟩ := rec.one₂
  obtain ⟨oR, oX, oF6, oZ, oL, oX', -⟩ := rec.one₃
  have h4 := h4 V.Λ oΛ
  have h5b := h5b V.X5 o5
  have h5c := h5c V.X6 o6
  have h8 := h8 V.X' oX'
  have h9 := h9 V.X' oX'
  have hb6 := hΦb V.X5 o5
  have hc6 := hΦc V.X6 o6
  rw [← eT] at h4
  rw [← eb] at h5b hb6
  rw [← ec] at h5c hc6
  rw [← e8] at h8
  rw [← e9] at h9
  have hκ1 : 1 ≤ 100 * (1 + b) * v⁻¹ := by nlinarith
  obtain ⟨𝓛, hcard, hsh, h7⟩ := h7 V.Z (100 * (1 + b) * v⁻¹)⁻¹ oZ (by positivity) (inv_le_one_of_one_le₀ hκ1)
  rw [inv_inv, ← ex, ← e7] at hcard
  rw [← rec.L] at hsh
  refine ⟨𝓛, rec.list ha hab hcard hsh, fun t ht s hs hts Ω _ μ S => ?_⟩
  obtain ⟨⟨τ1, τ2, τ3⟩, ⟨τb, τc⟩, τ8, τ9, τL⟩ := rec.tau hΛ₀ hts
  have ok := rec.ok (a₁ := a₁) hv hv1 ex hA₀ ha₀ ha₀1 ha₁ hC04 hρ hρ1 hΛ hb6 hc6
  have bdd : ∀ {X₁ : ℝ}, V.X ≤ X₁ → (V.num v A₀ a₀ a₁ C₀ ρ).Bdd X₁ := fun h => rec.bdd hv ex hA₀ ha₀ hρ hΛ₀ h
  obtain ⟨q5, q6, q7, qa, qY⟩ := rec.ineq hA₀ hρ
  have eR := rec.R
  have eX5 := rec.X5
  have eX6 := rec.X6
  have eX' := rec.X'
  have oih := rec.one.2.2.2.2.2.2
  have oil' := rec.one.2.2.2.2.2.1
  have oBh := rec.one₄.2.2.2.1
  refine (Off.and3 hp'.le (h1 t ht s hs τ1 S) (h2b t ht s hs τ2 S) (h4 t ht s hs τ3 S) (h5a t ht S) (h5b t ht s hs τb S) (h5c t ht s hs τc S) (h8 t ht s hs τ8 S) (h9 t ht s hs τ9 S)).mono ?_
  rintro ω ⟨⟨⟨E1, E2⟩, E4, E5a⟩, ⟨E5b, E5c⟩, E8, E9⟩ P p q hP hsp hhit
  rw [mul_one] at hsp
  obtain ⟨hlen, hxy⟩ := E1 P p q hP hsp hhit
  have hbarr : Barr (D t (gA S ω)).toExtMetric A₀ V.B (min V.Fb⁻¹ (Q3.width V.Λ⁻¹ V.Λ⁻¹ ρ)) :=
    barr_of qa (by linarith) (by linarith) (by linarith [rec.B]) fun π α β k1 k2 k3 => ea ▸ E5a V.Ya oYa π α β k1 k2 k3
  obtain ⟨G, hGx, hGy, pkg⟩ := pkg_of (rg := fun l => Reg2 φ (gA S ω) χ t s l) (n := V.num v A₀ a₀ a₁ C₀ ρ) (Λ₀ := Λ₀) (X5 := V.X5) (X6 := V.X6) (Fb := V.Fb) (Fc := V.Fc) (wB := wB)
    (fun h0 h1 h2 => h2.mono (by linarith) h1) ok hF hF' hρa hΛ₀ (show Λ₀ ≤ V.R by linarith) (show V.Λ ≤ V.R by linarith) (show V.T ≤ V.R by linarith) (show V.Fb ≤ V.R by linarith) (show V.Fc ≤ V.R by linarith)
    (show V.T ≤ V.X5 by linarith) q5 ob rfl (by linarith) (show A₀ ≤ V.X6 by linarith) q6 (show 2 * V.B ≤ V.X6 by linarith) q7 oc rfl E2 E4 hbarr E5b E5c hxy
  refine end_of (n := V.num v A₀ a₀ a₁ C₀ ρ) (X := V.F6) (X' := V.X') (Z := V.Z) (L := V.L) ok ha ht (bdd (by linarith)) (by linarith) qY ?_ hGx hGy hlen ?_ (by rw [rec.Z]; linarith) hsh h7 (fun m f k1 k2 => E8 _ G m f ok k1 hC01 pkg k2) (fun m f k1 k2 => E9 _ G m f ok k1 hC02 pkg k2)
  · calc |t - s| * V.L ≤ (100 * (V.L * V.x))⁻¹ * V.L := mul_le_mul_of_nonneg_right τL (by linarith)
      _ = v / 100 := by
        have : V.L ≠ 0 := by linarith
        rw [ex]; field_simp
  · rw [e6]; exact h6 _ _ _ _ G V.X ok oX (bdd le_rfl) pkg

end ChargeContinuity.Skel
