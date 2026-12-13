import LFPPSmallDisorder.Hess.AscentEvent

/-!
# H7a, part 3 — nets and the induction (`HESS:def-Gm#nets`, `HESS:propA4#induction`, `HESS:propA4`)

Packet P-LS-H7a (ruling LS18).
* `exists_site_net`: a net of the sphere `{|x|² = pm}` of `ℝ^m` with `|x − y| ≤ η|x|` and at most `(1 + 2/η)^m`
  points (H3b's `tensor_exists_sphere_net_radius`; `{0}` when `pm = 0`). The product nets are
  `Fintype.piFinset (fun _ => N)`.
* `ascent_of_nets` (**Proposition A4**): on `Γ`, if at every net point `û` of every level `k < N_s` the restricted
  Hessian lies in `goodMat û t (thr k) β₁`, the ascent from `u = 0` reaches `sphereProd m M q` with
  `F(u*) ≥ F(0) + (mM/2) Σ_k Δ (thr k − 2(β₁ + η² + 2η)Λ_Q − Λ₃η√q) − (MΛ₃/6) N_s Δ^{3/2} m`
  (induction on the level, `ascent_step` at each level; no measurable selection: the statement is pathwise).
* `hessXi2_ge`: `ξ_K''(p) ≥ 2c₂` for `p ≥ 0`; `pow_mul_exp_le`: `b^{mM} e^{−c m²} ≤ e^{−m}` eventually.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP (Rd)

namespace LFPPSmallDisorder

namespace H7a

/-- **`HESS:def-Gm#nets`** (one site): a net of `{|x|² = pm}` with relative mesh `η` and `≤ (1 + 2/η)^m` points. -/
theorem exists_site_net (m : ℕ) {p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η) :
    ∃ N : Finset (Rd m), (∀ y ∈ N, ‖y‖ ^ 2 = p * m) ∧
      (∀ x : Rd m, ‖x‖ ^ 2 = p * m → ∃ y ∈ N, ‖x - y‖ ≤ η * ‖x‖) ∧ (N.card : ℝ) ≤ (1 + 2 / η) ^ m := by
  rcases (mul_nonneg hp (Nat.cast_nonneg m : (0 : ℝ) ≤ m)).lt_or_eq with hpm | hpm
  · have hR : 0 < Real.sqrt (p * m) := Real.sqrt_pos.2 hpm
    obtain ⟨N, hN1, hN2, hN3⟩ := tensor_exists_sphere_net_radius m (R := Real.sqrt (p * m))
      (η := η * Real.sqrt (p * m)) (Real.sqrt_nonneg _) (by positivity)
    refine ⟨N, fun y hy => by rw [hN1 y hy, Real.sq_sqrt hpm.le], fun x hx => ?_, ?_⟩
    · have hxR : ‖x‖ = Real.sqrt (p * m) := by rw [← hx, Real.sqrt_sq (norm_nonneg _)]
      obtain ⟨y, hy, hxy⟩ := hN2 x hxR
      exact ⟨y, hy, by rw [hxR]; exact hxy.le⟩
    · have e : 1 + 2 * Real.sqrt (p * m) / (η * Real.sqrt (p * m)) = 1 + 2 / η := by field_simp
      rw [← e]; exact hN3
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro y hy; rw [Finset.mem_singleton.1 hy, ← hpm]; simp
    · intro x hx
      refine ⟨0, Finset.mem_singleton_self _, ?_⟩
      have : x = 0 := by
        rw [← hpm] at hx; exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)
      simp [this]
    · simp only [Finset.card_singleton, Nat.cast_one]
      have h2 : (0 : ℝ) ≤ 2 / η := by positivity
      exact one_le_pow₀ (by linarith)

/-- `ξ_K''(p) ≥ 2c₂` for `p ≥ 0` (`K ≥ 2`, `c ≥ 0`). -/
theorem hessXi2_ge {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 0 ≤ p) :
    2 * c 2 ≤ hessXi2 c K p := by
  unfold hessXi2
  have hterm : ∀ k ∈ Finset.range (K + 1), 0 ≤ c k * k * (k - 1) * p ^ (k - 2) := fun k _ => by
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | k
      · simp
      · have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; nlinarith
    have := hc k
    have := pow_nonneg hp (k - 2)
    calc (0 : ℝ) ≤ c k * ((k : ℝ) * ((k : ℝ) - 1)) * p ^ (k - 2) := by positivity
      _ = _ := by ring
  have h2 := Finset.single_le_sum hterm (Finset.mem_range.2 (by omega : 2 < K + 1))
  norm_num at h2
  linarith

/-- `b^{mM} e^{−c m²} ≤ e^{−m}` for all large `m` (`b > 0`, `c > 0`). -/
theorem pow_mul_exp_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (M : ℕ) :
    ∀ᶠ m : ℕ in atTop, b ^ (m * M) * Real.exp (-c * m ^ 2) ≤ Real.exp (-m) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((M * Real.log b + 1) / c)
  filter_upwards [eventually_ge_atTop n₀] with m hm
  have hb' : b ^ (m * M) = Real.exp ((m * M : ℕ) * Real.log b) := by
    rw [Real.exp_nat_mul, Real.exp_log hb]
  rw [hb', ← Real.exp_add, Real.exp_le_exp]
  have hmr : ((M * Real.log b + 1) / c) ≤ m := hn₀.trans (by exact_mod_cast hm)
  have h1 : M * Real.log b + 1 ≤ c * m := by rw [div_le_iff₀ hc] at hmr; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith

variable {m M : ℕ}

/-- **`HESS:propA4`** (with **`HESS:propA4#induction`**): the pathwise ascent on the net events. -/
theorem ascent_of_nets (hm : 1 ≤ m) (hM : 1 ≤ M) {K : ℕ} {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {q : ℝ} (hq : 0 < q)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) (hJ : J ∈ goodTensorEvent m M K) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) {Ns : ℕ} (hNs : 1 ≤ Ns) {η β₁ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hβ : 0 ≤ β₁)
    (hβ1 : β₁ ≤ 1 / 2) (thr : ℕ → ℝ) (N : ℕ → Finset (Rd m))
    (hN1 : ∀ k : ℕ, ∀ y ∈ N k, ‖y‖ ^ 2 = (k * (q / Ns)) * m)
    (hN2 : ∀ k : ℕ, ∀ x : Rd m, ‖x‖ ^ 2 = (k * (q / Ns)) * m → ∃ y ∈ N k, ‖x - y‖ ≤ η * ‖x‖)
    (hgood : ∀ k < Ns, ∀ û ∈ Fintype.piFinset (fun _ : Fin M => N k),
      restrHessMat m M K c û J ∈ goodMat û (a / h) (thr k) β₁) :
    ∃ u ∈ sphereProd m M q,
      polyEnergy m M K c a h J 0
          + (m * M / 2 : ℝ) * ∑ k ∈ Finset.range Ns, q / Ns *
              (thr k - 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h))
                - polyLam c K 3 q * η * Real.sqrt q)
          - M * polyLam c K 3 q / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) * m
        ≤ polyEnergy m M K c a h J u := by
  have hNs0 : (0 : ℝ) < Ns := by exact_mod_cast hNs
  have hΔ : 0 < q / Ns := div_pos hq hNs0
  set E := 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * η * Real.sqrt q
    with hE
  have key : ∀ n : ℕ, n ≤ Ns → ∃ u : Fin M → Rd m, (∀ j, ‖u j‖ ^ 2 = (n * (q / Ns)) * m) ∧
      polyEnergy m M K c a h J 0
          + (m * M / 2 : ℝ) * ∑ k ∈ Finset.range n, q / Ns * (thr k - E)
          - M * polyLam c K 3 q / 6 * n * (q / Ns * Real.sqrt (q / Ns)) * m
        ≤ polyEnergy m M K c a h J u := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, hu, hF⟩ := ih (by omega)
      have hnk : n < Ns := by omega
      choose û hûN hûclose using fun j => hN2 n (u j) (hu j)
      have hûmem : û ∈ Fintype.piFinset (fun _ : Fin M => N n) := Fintype.mem_piFinset.2 hûN
      obtain ⟨x, hxperp, hxpos, hxbal, hxQ⟩ := exists_dir_of_goodMat (hgood n hnk û hûmem)
      have hpq : (n : ℝ) * (q / Ns) + q / Ns ≤ q := by
        have : ((n : ℝ) + 1) ≤ Ns := by exact_mod_cast hnk
        calc (n : ℝ) * (q / Ns) + q / Ns = ((n : ℝ) + 1) * (q / Ns) := by ring
          _ ≤ Ns * (q / Ns) := by gcongr
          _ = q := by field_simp
      obtain ⟨w, hwperp, hwn, hFw⟩ := ascent_step hm hM hc hq.le J hJ ha hh
        (p := n * (q / Ns)) (Δ := q / Ns) (by positivity) hΔ hpq hη hη1 hβ hβ1 (u' := u) (û := û) (x := x)
        hu (fun j => hN1 n (û j) (hûN j)) hûclose hxperp hxpos hxbal hxQ
      refine ⟨u + w, fun j => ?_, ?_⟩
      · rw [Pi.add_apply, norm_add_sq_real, hwperp j, hu j, hwn j]; push_cast; ring
      · rw [Finset.sum_range_succ]
        push_cast
        have : (m * M / 2 : ℝ) * (q / Ns * (thr n - E))
            = 1 / 2 * (thr n - 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h))
              - polyLam c K 3 q * η * Real.sqrt q) * (q / Ns * m * M) := by rw [hE]; ring
        nlinarith
  obtain ⟨u, hu, hF⟩ := key Ns le_rfl
  refine ⟨u, fun j => by rw [hu j]; field_simp, ?_⟩
  have e : ∀ k, thr k - 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h))
      - polyLam c K 3 q * η * Real.sqrt q = thr k - E := fun k => by rw [hE]; ring
  simp only [e]
  exact hF

end H7a

end LFPPSmallDisorder
