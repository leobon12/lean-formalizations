import LFPPSmallDisorder.Lower.J2

/-!
# LD (certificate half) — SD (3.13), recertified: `0.78966 ≤ J₂(3/20)`

Packet P-LS-LD of `planning/PACKETS-LS.md` (SD l. 719–746; LS-PROOFS-23 PF3-J5–J7 and §4; ruling LS5).

The scheme (all quantities are upper bounds of nonnegative reals, so only upward rounding is used):
* grid `v_i = −6 + i/256` (`δ = 1/256`, `i ≤ 3072`), midpoints `w_i = v_i + 1/512`, `z = 3/20`;
* `P_i ≥ p(v_i)`: start `p(−6) ≤ Φ(−5.85) ≤ e^{−5.85²/2}` (Gaussian tail), then the one-sided midpoint rule
  `p(v_{i+1}) ≤ p(v_i) + δ q(w_i) + δ³/72` (`p′ = q`, `q″ ≤ 1/3`) — this replaces SD's Hermite expansion (3.12)
  for `p(0)` (LS-PROOFS-23 PF3-J5, SIMPLER-3);
* `q(w) = Φ(3z) φ(w+z) + (2π)⁻¹ e^{−((w+4z)/2)²} E((w−2z)/2)` is bounded through upper bounds of `e^{−x}` at rational
  `x` (`expNegUp`), of `Φ(9/20)` (midpoint rule on `[0, 9/20]`, `Φ(0) = 1/2`), of `E` (midpoint rule from a
  Mills-ratio start) and of `1/(2π)`, `1/√(2π)` (`Real.pi_gt_d20`);
* `S ≤ ∫₀^{v_i} (1 − p²) + (#steps) δ³ (4/5)/12`: one-sided trapezoid rule (`(1−p²)″ ≤ 4/5`);
* the whole computation is a structurally recursive loop on `ℕ` with denominator `2¹⁰⁰`, checked by
  `decide +kernel` (kernel reduction only, no compiled evaluation).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Real

namespace LFPPSmallDisorder.LD

/-! ## 1. Fixed-point arithmetic (denominator `2¹⁰⁰`) and its soundness -/

/-- The fixed-point denominator. -/
def fxD : ℕ := 2 ^ 100

/-- `⌈a b / D⌉`. -/
def mulUp (a b : ℕ) : ℕ := (a * b + (fxD - 1)) / fxD

/-- `⌈a / n⌉`. -/
def divUp (a n : ℕ) : ℕ := (a + (n - 1)) / n

/-- `m`-fold upward squaring (through the generic `Nat.iterate`, whose equation lemmas carry no numerals). -/
def sqIter (m r : ℕ) : ℕ := (fun x => mulUp x x)^[m] r

/-- An upper bound (times `D`) for `e^{−num/den}`: `e^{−t} ≤ 1 − t + t²` at `t = num/(den 2³⁰)` (clamped to
`t ≤ 1/2`), then `30` squarings. -/
def expNegUp (num den : ℕ) : ℕ :=
  sqIter 30 (fxD - min (num * 2 ^ 70 / den) (fxD / 2) +
    divUp (min (num * 2 ^ 70 / den) (fxD / 2) * min (num * 2 ^ 70 / den) (fxD / 2)) fxD)

/-- `a²` as a natural number. -/
def isq (a : ℤ) : ℕ := (a * a).toNat

/-- The real value of a fixed-point number. -/
noncomputable def rv (n : ℕ) : ℝ := (n : ℝ) / (fxD : ℝ)

lemma fxD_pos : (0 : ℝ) < fxD := by unfold fxD; positivity

lemma rv_nonneg (n : ℕ) : 0 ≤ rv n := div_nonneg (Nat.cast_nonneg _) fxD_pos.le

lemma rv_add (a b : ℕ) : rv (a + b) = rv a + rv b := by unfold rv; push_cast; ring

lemma rv_fxD : rv fxD = 1 := div_self fxD_pos.ne'

lemma rv_mul_fxD (k : ℕ) : rv (k * fxD) = k := by
  unfold rv; rw [Nat.cast_mul, mul_div_assoc, div_self fxD_pos.ne', mul_one]

lemma rv_fxD_mul (k : ℕ) : rv (fxD * k) = k := by rw [mul_comm]; exact rv_mul_fxD k

lemma nat_le_divUp_mul (a n : ℕ) (hn : 0 < n) : a ≤ divUp a n * n := by
  unfold divUp
  have h := Nat.lt_div_mul_add (a := a + (n - 1)) hn
  generalize (a + (n - 1)) / n * n = m at h
  omega

lemma rv_divUp (a n : ℕ) (hn : 0 < n) : rv a / n ≤ rv (divUp a n) := by
  have h := nat_le_divUp_mul a n hn
  have h' : (a : ℝ) ≤ (divUp a n : ℝ) * n := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rv
  rw [div_div, div_le_div_iff₀ (mul_pos fxD_pos hn') fxD_pos]
  nlinarith [fxD_pos]

lemma rv_div_le (a n : ℕ) (hn : 0 < n) : rv (a / n) ≤ rv a / n := by
  have h : (a / n) * n ≤ a := Nat.div_mul_le_self a n
  have h' : ((a / n : ℕ) : ℝ) * n ≤ a := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rv
  rw [div_div, le_div_iff₀ (mul_pos fxD_pos hn')]
  rw [div_mul_eq_mul_div, div_le_iff₀ fxD_pos]
  nlinarith [fxD_pos]

lemma rv_mulUp (a b : ℕ) : rv a * rv b ≤ rv (mulUp a b) := by
  have hD : 0 < fxD := by unfold fxD; positivity
  have h := nat_le_divUp_mul (a * b) fxD hD
  have h' : ((a * b : ℕ) : ℝ) ≤ (mulUp a b : ℝ) * fxD := by
    have : mulUp a b = divUp (a * b) fxD := rfl
    rw [this]; exact_mod_cast h
  push_cast at h'
  unfold rv
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos fxD_pos fxD_pos) fxD_pos]
  nlinarith [fxD_pos]

lemma rv_tsub_ge (a b : ℕ) : rv a - rv b ≤ rv (a - b) := by
  unfold rv
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ fxD_pos.le
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, sub_nonpos]; exact_mod_cast h

lemma rv_tsub_le {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : rv a - rv b ≤ c) : rv (a - b) ≤ c := by
  rcases le_total b a with hab | hab
  · unfold rv at h ⊢; rw [Nat.cast_sub hab, sub_div]; exact h
  · rw [Nat.sub_eq_zero_of_le hab]; unfold rv; simpa using hc

lemma sqIter_sound (m : ℕ) : ∀ (r : ℕ) (y : ℝ), Real.exp (-y) ≤ rv r →
    Real.exp (-(y * 2 ^ m)) ≤ rv (sqIter m r) := by
  induction m with
  | zero => intro r y h; rw [pow_zero, mul_one]; unfold sqIter; rw [Function.iterate_zero_apply]; exact h
  | succ m ih =>
    intro r y h
    have h2 : Real.exp (-(2 * y)) ≤ rv (mulUp r r) := by
      have e : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      exact (mul_le_mul h h (Real.exp_pos _).le (rv_nonneg r)).trans (rv_mulUp r r)
    have e : y * 2 ^ (m + 1) = 2 * y * 2 ^ m := by ring
    rw [e]
    unfold sqIter; rw [Function.iterate_succ_apply]
    exact ih (mulUp r r) (2 * y) h2

lemma rv_le_half_of_le (T : ℕ) (hT : T ≤ fxD / 2) : rv T ≤ 1 / 2 := by
  have : (T : ℝ) ≤ (fxD : ℝ) / 2 := by
    have h2 : fxD / 2 * 2 = fxD := by unfold fxD; norm_num
    have : (T : ℝ) * 2 ≤ fxD := by exact_mod_cast (by omega : T * 2 ≤ fxD)
    linarith
  unfold rv; rw [div_le_iff₀ fxD_pos]; linarith

/-- **Soundness of `expNegUp`.** -/
theorem exp_le_expNegUp (num den : ℕ) (hden : 0 < den) :
    Real.exp (-((num : ℝ) / den)) ≤ rv (expNegUp num den) := by
  set T := min (num * 2 ^ 70 / den) (fxD / 2) with hT
  set s := rv T with hs
  have hs0 : 0 ≤ s := rv_nonneg T
  have hs1 : s ≤ 1 / 2 := rv_le_half_of_le T (min_le_right _ _)
  have hsx : s * 2 ^ 30 ≤ (num : ℝ) / den := by
    have h1 : T * den ≤ num * 2 ^ 70 :=
      le_trans (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.div_mul_le_self _ _)
    have h3 : (T : ℝ) * den ≤ (num : ℝ) * 2 ^ 70 := by exact_mod_cast h1
    have hden' : (0 : ℝ) < den := by exact_mod_cast hden
    have e : s * 2 ^ 30 = (T : ℝ) / 2 ^ 70 := by
      rw [hs]; unfold rv fxD; push_cast; ring
    rw [e, div_le_div_iff₀ (by positivity) hden']
    linarith
  -- the base
  have hbase : Real.exp (-s) ≤ rv (fxD - T + divUp (T * T) fxD) := by
    have hb := Real.exp_bound (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; linarith) (n := 2)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, pow_one,
      abs_neg, abs_of_nonneg hs0] at hb
    norm_num at hb
    have hb' : Real.exp (-s) ≤ 1 - s + s ^ 2 := by
      have := (abs_le.1 hb).2; nlinarith
    have hD : 0 < fxD := by unfold fxD; positivity
    have h1 : 1 - s ≤ rv (fxD - T) := by rw [← rv_fxD]; exact rv_tsub_ge _ _
    have h2 : s ^ 2 ≤ rv (divUp (T * T) fxD) := by
      have := rv_divUp (T * T) fxD hD
      have e : rv (T * T) / (fxD : ℝ) = s * s := by simp only [hs, rv]; push_cast; ring
      rw [e] at this; nlinarith
    rw [rv_add]; linarith
  have := sqIter_sound 30 _ s hbase
  calc Real.exp (-((num : ℝ) / den)) ≤ Real.exp (-(s * 2 ^ 30)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ rv (expNegUp num den) := this

lemma isq_cast (a : ℤ) : (isq a : ℝ) = (a : ℝ) ^ 2 := by
  unfold isq
  rw [show ((a * a).toNat : ℝ) = ((a * a : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg (mul_self_nonneg a)]
  push_cast; ring

/-! ## 2. Constants -/

def inv2pi : ℕ := 201752859139730814931901852681
def invSqrt2pi : ℕ := 505719421207294732938141075870

lemma inv_two_pi_le_rv : (2 * π)⁻¹ ≤ rv inv2pi := by
  have hp := Real.pi_gt_d20
  have : (2 * π)⁻¹ ≤ (2 * 3.14159265358979323846 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  refine this.trans ?_
  simp only [rv, inv2pi, fxD]; norm_num

lemma inv_sqrt_two_pi_le_rv : (Real.sqrt (2 * π))⁻¹ ≤ rv invSqrt2pi := by
  have hp := Real.pi_gt_d20
  have hr : 0 < rv invSqrt2pi := by simp only [rv, invSqrt2pi, fxD]; norm_num
  have hsq : (2 * 3.14159265358979323846 : ℝ)⁻¹ ≤ rv invSqrt2pi ^ 2 := by
    simp only [rv, invSqrt2pi, fxD]; norm_num
  have h2 : (2 * π)⁻¹ ≤ rv invSqrt2pi ^ 2 :=
    (inv_anti₀ (by norm_num) (by linarith)).trans hsq
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [inv_le_iff_one_le_mul₀ hs]
  have : 1 ≤ (rv invSqrt2pi * Real.sqrt (2 * π)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h2
    linarith
  nlinarith [mul_pos hr hs]

/-- `Σ_{j<n} f j` on `ℕ` (generic, so that its equation lemmas carry no numerals). -/
def natSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natSum f n + f n

/-- `Σ_{j<n} e^{−((j+½)·3/2000)²/2}` (upper bounds), for `Φ(9/20)`. -/
def sumPhi (n : ℕ) : ℕ := natSum (fun j => expNegUp (9 * (2 * j + 1) ^ 2) 32000000) n

def cPhi : ℕ := divUp (81 * fxD) (20 * 2000 ^ 2 * 24 * 5)

/-- Upper bound for `Φ(9/20)`. -/
def phi3U : ℕ := fxD / 2 + mulUp invSqrt2pi (divUp (3 * sumPhi 300) 2000) + cPhi

lemma sumPhi_sound (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-((((j : ℝ) + 1 / 2) * (3 / 2000)) ^ 2 / 2)) ≤ rv (sumPhi n) := by
  induction n with
  | zero => unfold sumPhi; rw [natSum]; simp [rv]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    unfold sumPhi at ih ⊢
    rw [natSum, rv_add]
    have h := exp_le_expNegUp (9 * (2 * n + 1) ^ 2) 32000000 (by norm_num)
    have e : (((n : ℝ) + 1 / 2) * (3 / 2000)) ^ 2 / 2 = ((9 * (2 * n + 1) ^ 2 : ℕ) : ℝ) / (32000000 : ℕ) := by
      push_cast; ring
    rw [e]; linarith

lemma nCdf_le_phi3U : nCdf (3 * (3 / 20)) ≤ rv phi3U := by
  have hq := integral_le_midpoint_sum (g := nPhi) (g1 := fun x => -x * nPhi x)
    (g2 := fun x => (x ^ 2 - 1) * nPhi x) (M := 1 / 5) (a := 0) (h := 3 / 2000) (by norm_num)
    hasDerivAt_nPhi hasDerivAt_nPhi1 nPhi2_le 300
  have hsub := nCdf_sub 0 (3 * (3 / 20))
  rw [nCdf_zero] at hsub
  have e300 : (0 : ℝ) + ((300 : ℕ) : ℝ) * (3 / 2000) = 3 * (3 / 20) := by norm_num
  rw [e300, ← hsub] at hq
  -- the sum
  have hsum : ∑ j ∈ Finset.range 300, 3 / 2000 * nPhi (0 + ((j : ℝ) + 1 / 2) * (3 / 2000))
      = (Real.sqrt (2 * π))⁻¹ * (3 / 2000 * ∑ j ∈ Finset.range 300,
          Real.exp (-((((j : ℝ) + 1 / 2) * (3 / 2000)) ^ 2 / 2))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [nPhi, zero_add]; ring_nf
  rw [hsum] at hq
  have hS := sumPhi_sound 300
  have h1 := inv_sqrt_two_pi_le_rv
  have hpos : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
  have hS0 : 0 ≤ ∑ j ∈ Finset.range 300, Real.exp (-((((j : ℝ) + 1 / 2) * (3 / 2000)) ^ 2 / 2)) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hdiv : 3 * rv (sumPhi 300) / 2000 ≤ rv (divUp (3 * sumPhi 300) 2000) := by
    have := rv_divUp (3 * sumPhi 300) 2000 (by norm_num)
    have e : rv (3 * sumPhi 300) = 3 * rv (sumPhi 300) := by unfold rv; push_cast; ring
    rw [e] at this; push_cast at this; exact this
  have hm := rv_mulUp invSqrt2pi (divUp (3 * sumPhi 300) 2000)
  have hc : (300 : ℕ) * ((1 / 5 : ℝ) * (3 / 2000) ^ 3 / 24) ≤ rv cPhi := by
    have := rv_divUp (81 * fxD) (20 * 2000 ^ 2 * 24 * 5) (by norm_num)
    rw [rv_mul_fxD] at this
    refine le_trans ?_ this
    norm_num
  have hhalf : rv (fxD / 2) = 1 / 2 := by
    unfold rv fxD; norm_num
  have hprod : (Real.sqrt (2 * π))⁻¹ * (3 / 2000 * ∑ j ∈ Finset.range 300,
      Real.exp (-((((j : ℝ) + 1 / 2) * (3 / 2000)) ^ 2 / 2)))
      ≤ rv invSqrt2pi * rv (divUp (3 * sumPhi 300) 2000) := by
    apply mul_le_mul h1 _ (by positivity) (rv_nonneg _)
    linarith
  rw [phi3U, rv_add, rv_add, hhalf]
  linarith

/-! ## 3. The main loop -/

/-- `Φ(3z)/√(2π)` (upper bound). -/
def k1 : ℕ := mulUp phi3U invSqrt2pi
/-- `δ³ (1/3)/24` with `δ = 1/256` (upper bound). -/
def c3 : ℕ := divUp fxD (256 ^ 3 * 72)
/-- `(δ/2)³ · 1/24` (upper bound). -/
def cg : ℕ := divUp fxD (512 ^ 3 * 24)

/-- The loop state: `P ≥ p(v_i)`, `E ≥ E((w_i − 2z)/2)`, `S` (trapezoid sum), `F ≤ 1 − p(v_i)²`. -/
structure St where
  P : ℕ
  E : ℕ
  S : ℕ
  F : ℕ

def a1 (i : ℕ) : ℕ := expNegUp (isq (40 * (i : ℤ) - 59884)) 209715200
def a2 (i : ℕ) : ℕ := expNegUp (isq (40 * (i : ℤ) - 55276)) 419430400
def a3 (i : ℕ) : ℕ := expNegUp (isq (40 * (i : ℤ) - 64472)) 419430400

def qU (i E : ℕ) : ℕ := mulUp k1 (a1 i) + mulUp inv2pi (mulUp (a2 i) E)
def stepP (i : ℕ) (s : St) : ℕ := s.P + divUp (qU i s.E) 256 + c3
def stepE (i : ℕ) (s : St) : ℕ := s.E + divUp (a3 i) 512 + cg
def stepF (i : ℕ) (s : St) : ℕ := fxD - mulUp (stepP i s) (stepP i s)

def step (i : ℕ) (s : St) : St :=
  ⟨stepP i s, stepE i s, if i + 1 ≤ 1536 then 0 else s.S + (s.F + stepF i s) / 512,
    if i + 1 < 1536 then 0 else stepF i s⟩

/-- `loop st n i s` runs the steps `st i, st (i+1), …, st (i+n−1)` (generic in `st`, so that its equation
lemmas carry no numerals). -/
def loop (st : ℕ → St → St) : ℕ → ℕ → St → St
  | 0, _, s => s
  | n + 1, i, s => loop st n (i + 1) (st i s)

def s0 : St :=
  ⟨expNegUp 13689 800, mulUp (expNegUp (64492 ^ 2) (20480 ^ 2)) (divUp (10240 * fxD) 64492), 0, 0⟩

/-- `⌈D (0.78966 + (2/5)/65536)⌉`. -/
def target : ℕ := divUp (fxD * (78966 * 65536 * 5 + 2 * 100000)) (100000 * 65536 * 5)

set_option maxRecDepth 100000 in
/-- **The certificate**: the kernel runs the `3072` steps and compares with the target. -/
theorem certCheck_eq_true : Nat.ble target (loop step 3072 0 s0).S = true := by decide +kernel

/-! ## 4. Soundness of the loop -/

noncomputable def vN (i : ℕ) : ℝ := -6 + (i : ℝ) / 256
noncomputable def yN (i : ℕ) : ℝ := ((vN i + 1 / 512) - 2 * (3 / 20)) / 2

/-- One trapezoid error. -/
noncomputable def trapErr : ℝ := 4 / 5 * (1 / 256 : ℝ) ^ 3 / 12

def Inv (i : ℕ) (s : St) : Prop :=
  pJ (3 / 20) (vN i) ≤ rv s.P ∧ gInt (yN i) ≤ rv s.E ∧
    (1536 ≤ i → rv s.S ≤ (∫ v in (0 : ℝ)..vN i, fJ (3 / 20) v) + ((i : ℝ) - 1536) * trapErr ∧
      rv s.F ≤ fJ (3 / 20) (vN i))

lemma continuous_qJ (z : ℝ) : Continuous (qJ z) := continuous_of_hasDerivAt (hasDerivAt_qJ z)
lemma continuous_fJ (z : ℝ) : Continuous (fJ z) := continuous_of_hasDerivAt (hasDerivAt_fJ z)

lemma k1_sound : nCdf (3 * (3 / 20)) * (Real.sqrt (2 * π))⁻¹ ≤ rv k1 :=
  (mul_le_mul nCdf_le_phi3U inv_sqrt_two_pi_le_rv (by positivity) (rv_nonneg _)).trans
    (rv_mulUp _ _)

lemma qJ_le_qU (i E : ℕ) (hE : gInt (yN i) ≤ rv E) :
    qJ (3 / 20) (vN i + 1 / 512) ≤ rv (qU i E) := by
  generalize hw : vN i + 1 / 512 = w
  have ha1 : Real.exp (-(w + 3 / 20) ^ 2 / 2) ≤ rv (a1 i) := by
    have h := exp_le_expNegUp (isq (40 * (i : ℤ) - 59884)) 209715200 (by norm_num)
    rw [isq_cast] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [← hw]; unfold vN; push_cast; ring
  have ha2 : gG ((w + 4 * (3 / 20)) / 2) ≤ rv (a2 i) := by
    have h := exp_le_expNegUp (isq (40 * (i : ℤ) - 55276)) 419430400 (by norm_num)
    rw [isq_cast] at h
    unfold gG
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [← hw]; unfold vN; push_cast; ring
  have hy : (w - 2 * (3 / 20)) / 2 = yN i := by rw [← hw]; rfl
  have hnphi : nCdf (3 * (3 / 20)) * nPhi (w + 3 / 20)
      = nCdf (3 * (3 / 20)) * (Real.sqrt (2 * π))⁻¹ * Real.exp (-(w + 3 / 20) ^ 2 / 2) := by
    simp only [nPhi]; ring
  have hP0 := nCdf_nonneg (3 * (3 / 20))
  have t1 : nCdf (3 * (3 / 20)) * nPhi (w + 3 / 20) ≤ rv (mulUp k1 (a1 i)) := by
    rw [hnphi]
    exact (mul_le_mul k1_sound ha1 (Real.exp_pos _).le (rv_nonneg _)).trans (rv_mulUp _ _)
  have t2 : (2 * π)⁻¹ * (gG ((w + 4 * (3 / 20)) / 2) * gInt ((w - 2 * (3 / 20)) / 2))
      ≤ rv (mulUp inv2pi (mulUp (a2 i) E)) := by
    rw [hy]
    have h1 : gG ((w + 4 * (3 / 20)) / 2) * gInt (yN i) ≤ rv (mulUp (a2 i) E) :=
      (mul_le_mul ha2 hE (gInt_nonneg _) (rv_nonneg _)).trans (rv_mulUp _ _)
    exact (mul_le_mul inv_two_pi_le_rv h1 (mul_nonneg (gG_pos _).le (gInt_nonneg _))
      (rv_nonneg _)).trans (rv_mulUp _ _)
  unfold qJ qU
  rw [rv_add]
  linarith

lemma vN_succ (i : ℕ) : vN (i + 1) = vN i + 1 / 256 := by simp only [vN]; push_cast; ring

lemma stepP_sound (i : ℕ) (s : St) (hP : pJ (3 / 20) (vN i) ≤ rv s.P)
    (hE : gInt (yN i) ≤ rv s.E) : pJ (3 / 20) (vN (i + 1)) ≤ rv (stepP i s) := by
  have hftc : pJ (3 / 20) (vN i + 1 / 256) - pJ (3 / 20) (vN i)
      = ∫ v in vN i..vN i + 1 / 256, qJ (3 / 20) v :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_pJ _ x)
      ((continuous_qJ _).intervalIntegrable _ _)).symm
  have hmid := integral_le_midpoint (a := vN i) (h := 1 / 256) (M := 1 / 3) (by norm_num)
    (hasDerivAt_qJ (3 / 20)) (hasDerivAt_qJ1 (3 / 20)) (qJ2_le (3 / 20))
  have e : vN i + 1 / 256 / 2 = vN i + 1 / 512 := by ring
  rw [e] at hmid
  have hq := qJ_le_qU i s.E hE
  have hd := rv_divUp (qU i s.E) 256 (by norm_num)
  have hc : (1 / 3 : ℝ) * (1 / 256) ^ 3 / 24 ≤ rv c3 := by
    have := rv_divUp fxD (256 ^ 3 * 72) (by norm_num)
    rw [rv_fxD] at this
    refine le_trans ?_ this; norm_num
  rw [vN_succ, stepP, rv_add, rv_add]
  push_cast at hd
  nlinarith

lemma stepE_sound (i : ℕ) (s : St) (hE : gInt (yN i) ≤ rv s.E) :
    gInt (yN (i + 1)) ≤ rv (stepE i s) := by
  have hy : yN (i + 1) = yN i + 1 / 512 := by simp only [yN, vN]; push_cast; ring
  have hftc := gInt_sub (yN i) (yN i + 1 / 512)
  have hmid := integral_le_midpoint (a := yN i) (h := 1 / 512) (M := 1) (by norm_num)
    hasDerivAt_gG hasDerivAt_gG1 gG2_le
  have ha3 : gG (yN i + 1 / 512 / 2) ≤ rv (a3 i) := by
    have h := exp_le_expNegUp (isq (40 * (i : ℤ) - 64472)) 419430400 (by norm_num)
    rw [isq_cast] at h
    unfold gG
    refine le_trans (le_of_eq ?_) h
    congr 1
    unfold yN vN; push_cast; ring
  have hd := rv_divUp (a3 i) 512 (by norm_num)
  have hc : (1 : ℝ) * (1 / 512) ^ 3 / 24 ≤ rv cg := by
    have := rv_divUp fxD (512 ^ 3 * 24) (by norm_num)
    rw [rv_fxD] at this
    refine le_trans ?_ this; norm_num
  rw [hy, stepE, rv_add, rv_add]
  push_cast at hd
  linarith

lemma stepF_sound (i : ℕ) (s : St) (hP : pJ (3 / 20) (vN (i + 1)) ≤ rv (stepP i s)) :
    rv (stepF i s) ≤ fJ (3 / 20) (vN (i + 1)) := by
  have hp0 := pJ_nonneg (3 / 20) (vN (i + 1))
  have hp1 := pJ_le_one (3 / 20) (vN (i + 1))
  have hm : rv (stepP i s) * rv (stepP i s) ≤ rv (mulUp (stepP i s) (stepP i s)) := rv_mulUp _ _
  refine rv_tsub_le (by simp only [fJ]; nlinarith) ?_
  rw [rv_fxD]; simp only [fJ]
  nlinarith

lemma step_sound (i : ℕ) (s : St) (h : Inv i s) : Inv (i + 1) (step i s) := by
  obtain ⟨hP, hE, hSF⟩ := h
  have hP' := stepP_sound i s hP hE
  have hF' := stepF_sound i s hP'
  refine ⟨hP', stepE_sound i s hE, fun hi => ?_⟩
  simp only [step]
  rcases Nat.lt_or_ge (i + 1) 1536 with h1 | h1
  · omega
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · -- i + 1 = 1536: the trapezoid sum starts at `v = 0`
    have hv : vN (i + 1) = 0 := by rw [← h2]; unfold vN; norm_num
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    refine ⟨?_, hF'⟩
    rw [hv, ← h2]; simp [rv]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨hS, hF⟩ := hSF (by omega)
    refine ⟨?_, hF'⟩
    have htrap := trapezoid_le_integral (a := vN i) (h := 1 / 256) (M := 4 / 5) (by norm_num)
      (hasDerivAt_fJ (3 / 20)) (hasDerivAt_fJ1 (3 / 20)) (fJ2_le (3 / 20))
    have hadd : (∫ v in (0 : ℝ)..vN i, fJ (3 / 20) v) + ∫ v in vN i..vN i + 1 / 256, fJ (3 / 20) v
        = ∫ v in (0 : ℝ)..vN (i + 1), fJ (3 / 20) v := by
      rw [vN_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((continuous_fJ _).intervalIntegrable _ _) ((continuous_fJ _).intervalIntegrable _ _)
    have hdiv := rv_div_le (s.F + stepF i s) 512 (by norm_num)
    rw [rv_add] at hdiv
    rw [rv_add, ← hadd, ← vN_succ]
    rw [← vN_succ] at htrap
    push_cast
    have : trapErr = 4 / 5 * (1 / 256 : ℝ) ^ 3 / 12 := rfl
    push_cast at hdiv
    linarith

lemma loop_sound (n : ℕ) : ∀ (i : ℕ) (s : St), Inv i s → Inv (i + n) (loop step n i s) := by
  induction n with
  | zero => intro i s h; rw [loop, Nat.add_zero]; exact h
  | succ n ih =>
    intro i s h
    rw [loop, show i + (n + 1) = i + 1 + n by omega]
    exact ih (i + 1) (step i s) (step_sound i s h)

lemma s0_sound : Inv 0 s0 := by
  refine ⟨?_, ?_, fun h => absurd h (by norm_num)⟩
  · -- `p(−6) ≤ Φ(−5.85) ≤ e^{−5.85²/2}`
    have h1 := pJ_le_nCdf (3 / 20) (vN 0)
    have hv : vN 0 + 3 / 20 = -(117 / 20) := by simp [vN]; norm_num
    rw [hv] at h1
    have h2 := nCdf_neg_le (a := 117 / 20) (by norm_num)
    have h3 := exp_le_expNegUp 13689 800 (by norm_num)
    have e : -(117 / 20 : ℝ) ^ 2 / 2 = -((13689 : ℕ) / (800 : ℕ) : ℝ) := by push_cast; norm_num
    rw [e] at h2
    simp only [s0]; linarith
  · -- Mills ratio
    have hy : yN 0 = -(64492 / 20480) := by simp [yN, vN]; norm_num
    have h1 := gInt_le_mills (y := yN 0) (by rw [hy]; norm_num)
    have h2 := exp_le_expNegUp (64492 ^ 2) (20480 ^ 2) (by norm_num)
    have e : gG (yN 0) = Real.exp (-(((64492 ^ 2 : ℕ) : ℝ) / (20480 ^ 2 : ℕ))) := by
      rw [hy]; simp only [gG]; push_cast; ring_nf
    have hd := rv_divUp (10240 * fxD) 64492 (by norm_num)
    rw [rv_mul_fxD] at hd
    have hm := rv_mulUp (expNegUp (64492 ^ 2) (20480 ^ 2)) (divUp (10240 * fxD) 64492)
    have e3 : gG (yN 0) / (2 * -yN 0) = gG (yN 0) * (10240 / 64492) := by rw [hy]; ring
    rw [e3, e] at h1
    simp only [s0]
    calc gInt (yN 0) ≤ _ := h1
      _ ≤ rv (expNegUp (64492 ^ 2) (20480 ^ 2)) * rv (divUp (10240 * fxD) 64492) := by
          apply mul_le_mul h2 (by push_cast at hd; linarith) (by norm_num) (rv_nonneg _)
      _ ≤ _ := hm

/-! ## 5. The headline -/

/-- The analytic end of the certificate: any state satisfying the invariant at `v = 6` whose trapezoid sum
clears the target certifies the headline. -/
theorem J2_ge_of_inv (s : St) (h : Inv 3072 s) (hc : target ≤ s.S) :
    (0.78966 : ℝ) ≤ J2 (3 / 20) := by
  obtain ⟨-, -, hSF⟩ := h
  obtain ⟨hS, -⟩ := hSF (by norm_num)
  have hv : vN 3072 = 6 := by unfold vN; norm_num
  rw [hv] at hS
  have hJ := J2_ge_intervalIntegral (3 / 20) 6 (by norm_num)
  have ht : rv target ≤ rv s.S := by
    unfold rv; exact div_le_div_of_nonneg_right (by exact_mod_cast hc) fxD_pos.le
  have htarget : (0.78966 : ℝ) + (3072 - 1536) * trapErr ≤ rv target := by
    have := rv_divUp (fxD * (78966 * 65536 * 5 + 2 * 100000)) (100000 * 65536 * 5) (by norm_num)
    rw [rv_fxD_mul] at this
    refine le_trans ?_ this
    unfold trapErr; norm_num
  push_cast at hS
  linarith

/-- **LD** (SD (3.9)–(3.13), k₂-bound numerics, recertified per LS5; no Hermite expansion). -/
theorem P_LD_J2_cert : (0.78966 : ℝ) ≤ J2 (3 / 20) :=
  J2_ge_of_inv (loop step 3072 0 s0) (loop_sound 3072 0 s0 s0_sound)
    (Nat.le_of_ble_eq_true certCheck_eq_true)

end LFPPSmallDisorder.LD
