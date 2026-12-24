import ThickPoints.QoPart
import ThickPoints.QoScale
import ThickPoints.QoGain

/-!
# Step M17, part 4: the states (finitely many signs) and the two fields

`Sys` is the inner part of M16 (for fixed `n`, `R`). `State n J₀` is the finite type of the signs at the steps `l < n` and the lattice points in the finite set `J₀`; `dec` makes a sign function out of a state; `sig ω` are the signs of `ξ(g_{δj})(ω_l)` at the reveals; `trunc l` forgets the signs from step `l` on (reveals `l`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT8
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qo

variable {m : ℕ}

/-- The inner part of `StM16`. -/
structure Sys (χ : Space m → ℝ) (S δ ε θ lam R : ℝ) (K g n : ℕ) (X : Signs m → Space m → Space (m + 1)) (T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1))
    (ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1)) (q : ℕ → Signs m → Space m → ℝ) (x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ) : Prop where
  X_bound : ∀ s v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖X s v - pt v 0‖ ≤ 1 / 10 ∧ ‖X s v - X s v'‖ ≤ 2 ^ n * ‖v - v'‖
  reveal : ∀ l < n, IsReveal K g l → (∀ s s' : Signs m, (∀ l' < l, s.1 l' = s'.1 l') → T l s = T l s' ∧ ρ l s = ρ l s') ∧ ∀ s v, ‖v‖ ≤ R →
    T l s (RT8.kVec S (S ^ l • X s v)) = RT8.pVec S lam (lam ^ l • v) + q l s (lam ^ l • v) • RT8.gVec S (lam ^ l • v) + ρ l s (lam ^ l • v) (x l s (lam ^ l • v)) ∧
    |q l s (lam ^ l • v) - θ * ySign χ δ s l (lam ^ l • v)| ≤ θ / 8 ∧ (∀ i, |x l s (lam ^ l • v) i| ≤ 1) ∧
    ∀ y y' : Fin (m + 1) → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
      ‖ρ l s (lam ^ l • v) y‖ ≤ ε * θ ∧ ‖ρ l s (lam ^ l • v) y - ρ l s (lam ^ l • v) y'‖ ^ 2 ≤ ε ^ 2 * θ ^ 2 * ‖y - y'‖
  other : ∀ l < n, ¬ IsReveal K g l → (∀ s s' : Signs m, (∀ l' < n, IsReveal K g l' → s.1 l' = s'.1 l') → T l s = T l s') ∧
    ∀ s v, ‖v‖ ≤ R → ‖T l s (RT8.kVec S (S ^ l • X s v)) - RT8.pVec S lam (lam ^ l • v)‖ ≤ ε * θ

variable {n : ℕ} {J₀ : Finset (Fin m → ℤ)}

/-- The finite type of the states. -/
abbrev State (n : ℕ) (J₀ : Finset (Fin m → ℤ)) : Type := Fin n → J₀ → Bool

/-- The sign function of a state; `+1` outside. -/
def dec (q : State n J₀) : Signs m :=
  ⟨fun l j => if h : l < n ∧ j ∈ J₀ then (if q ⟨l, h.1⟩ ⟨j, h.2⟩ then 1 else -1) else 1, fun l j => by
    beta_reduce
    split_ifs <;> simp⟩

theorem dec_congr {q q' : State n J₀} {l : ℕ} (h : ∀ hl : l < n, q ⟨l, hl⟩ = q' ⟨l, hl⟩) : (dec q).1 l = (dec q').1 l := by
  funext j
  simp only [dec]
  by_cases hj : l < n ∧ j ∈ J₀
  · rw [dite_eq_left hj, dite_eq_left hj, h hj.1]
  · rw [dite_eq_right hj, dite_eq_right hj]

/-- The state known before step `l`: at a reveal the signs of the earlier steps, at the other steps all signs. -/
def trunc (K g : ℕ) (l : Fin n) (q : State n J₀) : State n J₀ := if IsReveal K g l then fun l' j => if l' < l then q l' j else true else q

/-- The order of the steps: first the reveals. -/
def rank (K g : ℕ) (l : Fin n) : ℕ := if IsReveal K g l then l else n + l

theorem rank_injective (K g : ℕ) : Function.Injective (rank (n := n) K g) := by
  intro a b h
  have ha := a.2; have hb := b.2
  unfold rank at h
  split_ifs at h <;> exact Fin.ext (by omega)

section Fields

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (ξ : WhiteNoiseIndex (m + 1) → Ω₀ → ℝ) (S δ : ℝ) (K g : ℕ)

variable (n J₀) in
/-- The signs of the odd noise at the lattice points, at the reveals. -/
def sig (ω : Fin n → Ω₀) : State n J₀ := fun l j => if IsReveal K g l then decide (0 ≤ ξ (RT8.gVec S (δ • intPt j.1)) (ω l)) else true

variable {ξ S δ K g}

theorem measurable_sig (hξ : Qd.Isonormal P₀ ξ) : Measurable (sig n J₀ ξ S δ K g) := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun j => ?_
  unfold sig
  split_ifs
  · have hs : MeasurableSet {ω : Fin n → Ω₀ | 0 ≤ ξ (RT8.gVec S (δ • intPt j.1)) (ω l)} := measurableSet_le measurable_const ((hξ.measurable _).comp (measurable_pi_apply l))
    refine measurable_to_bool ?_
    convert hs using 1
    ext ω; simp
  · exact measurable_const

omit [MeasurableSpace Ω₀] in
theorem sig_congr {ω ω' : Fin n → Ω₀} {l : Fin n} (h : IsReveal K g l → ω l = ω' l) : sig n J₀ ξ S δ K g ω l = sig n J₀ ξ S δ K g ω' l := by
  funext j
  unfold sig
  split_ifs with hl
  · rw [h hl]
  · rfl

omit [MeasurableSpace Ω₀] in
/-- The state known before step `l` depends only on the noise of the steps before `l` in the order `rank`. -/
theorem trunc_adapted (l : Fin n) (ω ω' : Fin n → Ω₀) (h : ∀ i, rank K g i < rank K g l → ω i = ω' i) :
    trunc K g l (sig n J₀ ξ S δ K g ω) = trunc K g l (sig n J₀ ξ S δ K g ω') := by
  unfold trunc
  split_ifs with hl
  · funext l' j
    split_ifs with h'
    · refine congrFun (sig_congr fun hr => h l' ?_) j
      simp only [rank, ite_eq_left hl, ite_eq_left hr]; exact h'
    · rfl
  · funext l'
    refine sig_congr fun hr => h l' ?_
    simp only [rank, ite_eq_right hl, ite_eq_left hr]
    have := l'.2; omega

omit [MeasurableSpace Ω₀] in
theorem dec_sig {ω : Fin n → Ω₀} {l : Fin n} (hl : IsReveal K g l) {j : Fin m → ℤ} (hj : j ∈ J₀) :
    (dec (sig n J₀ ξ S δ K g ω)).1 l j = if 0 ≤ ξ (RT8.gVec S (δ • intPt j)) (ω l) then 1 else -1 := by
  simp only [dec, sig, dite_eq_left (show (l : ℕ) < n ∧ j ∈ J₀ from ⟨l.2, hj⟩), Fin.eta, ite_eq_left hl, decide_eq_true_eq]

end Fields

section Use

variable {χ : Space m → ℝ} {S δ ε θ lam R : ℝ} {K g : ℕ} {X : Signs m → Space m → Space (m + 1)} {T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)}
  {ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1)} {q : ℕ → Signs m → Space m → ℝ} {x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ}

theorem Sys.T_trunc (h : Sys χ S δ ε θ lam R K g n X T ρ q x) (l : Fin n) (s : State n J₀) : T l (dec (trunc K g l s)) = T l (dec s) := by
  by_cases hl : IsReveal K g l
  · refine (((h.reveal l l.2 hl).1 _ _ fun l' hl' => dec_congr fun h' => ?_)).1
    funext j; simp only [trunc, ite_eq_left hl]; exact ite_eq_left hl'
  · rw [trunc, ite_eq_right hl]

theorem Sys.ρ_trunc (h : Sys χ S δ ε θ lam R K g n X T ρ q x) {l : Fin n} (hl : IsReveal K g l) (s : State n J₀) : ρ l (dec (trunc K g l s)) = ρ l (dec s) := by
  refine (((h.reveal l l.2 hl).1 _ _ fun l' hl' => dec_congr fun h' => ?_)).2
  funext j; simp only [trunc, ite_eq_left hl]; exact ite_eq_left hl'

variable (S lam K g X T ρ x) in
/-- The vectors of the errors at the material point `v`: state `s` known before the step, `s'` the full state. -/
def errVec (v : Space m) (l : Fin n) (s s' : State n J₀) : WhiteNoiseIndex (m + 1) :=
  if IsReveal K g l then ρ l (dec s) (lam ^ (l : ℕ) • v) (x l (dec s') (lam ^ (l : ℕ) • v))
  else T l (dec s) (RT8.kVec S (S ^ (l : ℕ) • X (dec s) v)) - RT8.pVec S lam (lam ^ (l : ℕ) • v)

/-- The decomposition of the evaluation vector at every step. -/
theorem Sys.vec_eq (h : Sys χ S δ ε θ lam R K g n X T ρ q x) {v : Space m} (hv : ‖v‖ ≤ R) (l : Fin n) (s : State n J₀) :
    T l (dec s) (RT8.kVec S (S ^ (l : ℕ) • X (dec s) v)) = RT8.pVec S lam (lam ^ (l : ℕ) • v) + (if IsReveal K g l then q l (dec s) (lam ^ (l : ℕ) • v) else 0) • RT8.gVec S (lam ^ (l : ℕ) • v)
      + errVec S lam K g X T ρ x v l (trunc K g l s) s := by
  by_cases hl : IsReveal K g l
  · rw [errVec, ite_eq_left hl, ite_eq_left hl, h.ρ_trunc hl]; exact ((h.reveal l l.2 hl).2 _ v hv).1
  · rw [errVec, ite_eq_right hl, ite_eq_right hl, trunc, ite_eq_right hl, zero_smul, add_zero, add_sub_cancel]

/-- The exponential moment of the errors of one step, for a fixed past. -/
theorem Sys.lintegral_err (h : Sys χ S δ ε θ lam R K g n X T ρ q x) {β : ℝ} (hθ : 0 < θ)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {ξ : WhiteNoiseIndex (m + 1) → Ω₀ → ℝ}
    (hM6 : ∀ {I : Type} [Finite I] (ρ : I → WhiteNoiseIndex (m + 1)) (x : I → EuclideanSpace ℝ (Fin (m + 1))) (θ : ℝ), 0 < θ → (∀ i k, |x i k| ≤ 1) → (∀ i, ‖ρ i‖ ≤ ε * θ) →
      (∀ i j, ‖ρ i - ρ j‖ ^ 2 ≤ ε ^ 2 * θ ^ 2 * ‖x i - x j‖) → ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |ξ (ρ i) ω| / θ)) ∂P₀ ≤ 2)
    {v : Space m} (hv : ‖v‖ ≤ R) (l : Fin n) (s : State n J₀) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (β * ⨆ s', |ξ (errVec S lam K g X T ρ x v l s s') w| / θ)) ∂P₀ ≤ 2 := by
  by_cases hl : IsReveal K g l
  · have hr := (h.reveal l l.2 hl).2
    have hx : ∀ s' : State n J₀, ∀ i, |x l (dec s') (lam ^ (l : ℕ) • v) i| ≤ 1 := fun s' => (hr (dec s') v hv).2.2.1
    refine hM6 (errVec S lam K g X T ρ x v l s) (fun s' => WithLp.toLp 2 (x l (dec s') (lam ^ (l : ℕ) • v))) θ hθ (fun s' i => hx s' i) (fun s' => ?_) fun s' s'' => ?_
    · rw [errVec, ite_eq_left hl]; exact ((hr (dec s) v hv).2.2.2 _ _ (hx s') (hx s')).1
    · rw [errVec, errVec, ite_eq_left hl, ite_eq_left hl]
      refine ((hr (dec s) v hv).2.2.2 _ _ (hx s') (hx s'')).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← WithLp.toLp_sub]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      exact PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (x l (dec s') (lam ^ (l : ℕ) • v) - x l (dec s'') (lam ^ (l : ℕ) • v))) i
  · refine hM6 (errVec S lam K g X T ρ x v l s) (fun _ => 0) θ hθ (fun s' i => by simp) (fun s' => ?_) fun s' s'' => ?_
    · rw [errVec, ite_eq_right hl]; exact (h.other l l.2 hl).2 _ v hv
    · rw [errVec, errVec, ite_eq_right hl, ite_eq_right hl, sub_self, sub_self, norm_zero, norm_zero]; simp

end Use

end ThickPoints.Qo
