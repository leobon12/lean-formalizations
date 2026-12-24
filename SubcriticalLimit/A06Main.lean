import SubcriticalLimit.A06Chain
import SubcriticalLimit.A05Node

/-!
# The link chain (deterministic)

Chains of good edges between the representatives of neighbouring points and scales. They take the place of the chains of separators and crossings in the proof of Theorem A.

* `half`: inside one configuration, from a cluster vertex of the level `λ(k) + j` to a cluster vertex of the level `λ(k) + j + t`, one level at a time (`A04.skel_route`).
* `link`: two configurations; the coarser one goes down to the level of the finer one, where both have a common vertex (`StA05`).
* `main_of`: the statement `StA06` from `StA05`; `main`: `StA06`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt cbox obox isOpen_obox convex_obox)
open HigherDimLFPP.Perc (Zd LAdj)
open HigherDimLQGMetric.DGZ
open SubcriticalLimit.Skel SubcriticalLimit.A04

namespace SubcriticalLimit.A06

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An edge with two good ends in the box of radius `R` around `x`, of a level between `a` and `b`. This is symmetric in the two ends. -/
def Nice (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (ω : Ω) (x : Space d) (R : ℝ) (a b : ℕ) (e : Edge d) : Prop :=
  LAdj e.v e.v' ∧ ω ∈ Gd S D Λ A e.l e.v ∧ ω ∈ Gd S D Λ A e.l e.v' ∧ a ≤ e.l ∧ e.l ≤ b ∧ e.src ∈ cbox x R ∧ e.tgt ∈ cbox x R

variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ} {ω : Ω}

theorem Nice.rev {x : Space d} {R : ℝ} {a b : ℕ} {e : Edge d} (h : Nice S D Λ A ω x R a b e) : Nice S D Λ A ω x R a b (rev e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, h3, h2, h4, h5, h7, h6⟩
  rw [LAdj] at h1 ⊢
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

theorem Nice.mono {x : Space d} {R : ℝ} {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') {e : Edge d} (h : Nice S D Λ A ω x R a b e) : Nice S D Λ A ω x R a' b' e :=
  ⟨h.1, h.2.1, h.2.2.1, ha.trans h.2.2.2.1, h.2.2.2.2.1.trans hb, h.2.2.2.2.2⟩

/-- A route of one level, near the box of radius `1.2 M`, as a chain of nice edges, with its length. -/
theorem nice_of_route {l : ℕ} {x : Space d} {M δ κ : ℝ} (hM : 0 < M) (hδ : δ ≤ M / 10) (hκ : 2.6 * M + msh l ≤ κ) {γ : List (Zd d)} (hn : γ.Nodup) (hc : γ.IsChain LAdj)
    {a b : Zd d} (ha : γ.head? = some a) (hb : γ.getLast? = some b)
    (hγ : ∀ y ∈ γ, (latPt (msh l) y ∈ cbox x (1.3 * M) → ω ∈ Gd S D Λ A l y) ∧ ∃ q ∈ obox x (1.2 * M), latPt (msh l) y ∈ obox q δ) :
    ∃ L : List (Edge d), IsChainFrom L (latPt (msh l) a) (latPt (msh l) b) ∧ (L.length : ℝ) ≤ (κ / msh l) ^ d ∧ ∀ e ∈ L, Nice S D Λ A ω x (1.3 * M) l l e := by
  have hbox : ∀ y ∈ γ, latPt (msh l) y ∈ cbox x (1.3 * M) := fun y hy i => by
    obtain ⟨-, q, hq, hyq⟩ := hγ y hy
    have h1 := hyq i
    have h2 := hq i
    have h3 := abs_sub_le (latPt (msh l) y i) (q i) (x i)
    linarith
  obtain ⟨L, h1, h2, h3⟩ := chain_of_route l hc ha hb
  have hs := msh_pos l
  refine ⟨L, h1, ?_, fun e he => ?_⟩
  · have h4 := length_le_of_box hn hs (by positivity) hbox
    have h5 : 2 * (1.3 * M) / msh l + 1 ≤ κ / msh l := by
      rw [div_add_one hs.ne']
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    calc (L.length : ℝ) ≤ γ.length := by exact_mod_cast h2
      _ ≤ _ := h4
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h5 d
  · obtain ⟨g1, g2, g3, g4⟩ := h3 e he
    obtain ⟨l', v, v'⟩ := e
    obtain rfl : l' = l := g1
    exact ⟨g2, (hγ v g3).1 (hbox v g3), (hγ v' g4).1 (hbox v' g4), le_rfl, le_rfl, hbox v g3, hbox v' g4⟩

/-- **Going down in one configuration.** -/
theorem half (hd : 3 ≤ d) {k j : ℕ} {z x : Space d} {M κ : ℝ} (hj : Jok S D Λ A k z j ω) (hM : 0 < M) (hk : Real.exp (-k) ≤ 2.72 * M)
    (hz : cbox x (1.3 * M) ⊆ cbox z (5 * Real.exp (-k))) (hκ : 2.6 * M + Real.exp (-k) ≤ κ) {v : Zd d} (hv : v ∈ infCluster (Tp S D Λ A k z (lam k + j) ω))
    (hvx : latPt (msh (lam k + j)) v ∈ obox x (1.2 * M)) (t : ℕ) :
    ∀ w ∈ infCluster (Tp S D Λ A k z (lam k + j + t) ω), latPt (msh (lam k + j + t)) w ∈ obox x (1.2 * M) →
      ∃ L : List (Edge d), IsChainFrom L (latPt (msh (lam k + j)) v) (latPt (msh (lam k + j + t)) w) ∧ (L.length : ℝ) ≤ 2 * (κ / msh (lam k + j + t)) ^ d ∧
        ∀ e ∈ L, Nice S D Λ A ω x (1.3 * M) (lam k + j) (lam k + j + t) e := by
  have hE := Real.exp_pos (-(k : ℝ))
  have hκ0 : 0 < κ := by linarith
  have hholes : ∀ t : ℕ, SmallHoles (Tp S D Λ A k z (lam k + j + t) ω) (2 ^ (j + t) / 1000) := fun t => by
    rw [add_assoc]; exact hj.2 _ (Nat.le_add_right _ _)
  have hδ : ∀ t : ℕ, (2 ^ (j + t) / 1000 + 2) * msh (lam k + j + t) ≤ M / 10 := fun t => by
    have h1 := msh_add (lam k) (j + t)
    have h2 := msh_le_exp k
    have h3 : (2 : ℝ) ^ 10 ≤ 2 ^ (j + t) := pow_le_pow_right₀ one_le_two (hj.1.trans (Nat.le_add_right _ _))
    have h4 := mul_le_mul_of_nonneg_right h3 (msh_pos (lam k + (j + t))).le
    rw [add_assoc (lam k)]
    norm_num at h4
    linarith
  have hsm : ∀ t : ℕ, msh (lam k + j + t) ≤ Real.exp (-k) := fun t => by
    have h1 := msh_add (lam k) (j + t)
    have h3 : (1 : ℝ) ≤ 2 ^ (j + t) := one_le_pow₀ one_le_two
    have h4 := mul_le_mul_of_nonneg_right h3 (msh_pos (lam k + (j + t))).le
    rw [add_assoc (lam k)]
    linarith [msh_le_exp k]
  have hsub : ∀ l : ℕ, cbox x (1.3 * M) ⊆ cfgBox k z l := fun l p hp i => (hz hp i).trans (by linarith [msh_pos l])
  have hjoin : ∀ p ∈ obox x (1.2 * M), ∀ q ∈ obox x (1.2 * M), JoinedIn (obox x (1.2 * M)) p q := fun p hp q hq =>
    ((convex_obox x (1.2 * M)).isPathConnected ⟨p, hp⟩).joinedIn p hp q hq
  induction t with
  | zero =>
    intro w hw hwx
    have hf := Tp_compl_finite S D Λ A k z (lam k + j) ω
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := good_route_near hd hf (smallClusters_floor_of_bad_diameter hf (by positivity) (hholes 0)) (msh_pos _) (isOpen_obox x (1.2 * M)) hv hw
      (hjoin _ hvx _ hwx)
    have hfl : ((⌊(2 : ℝ) ^ (j + 0) / 1000⌋₊ : ℝ) + 2) * msh (lam k + j) ≤ M / 10 :=
      (mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 ^ (j + 0) / 1000 by positivity)]) (msh_pos _).le).trans (hδ 0)
    obtain ⟨L, g1, g2, g3⟩ := nice_of_route (S := S) (D := D) (Λ := Λ) (A := A) (ω := ω) hM hfl ((add_le_add_right (hsm 0) _).trans hκ) h1 h2 h3 h4
      fun y hy => ⟨fun hb => ((h5 y hy).1 (hsub _ hb)).1, (h5 y hy).2⟩
    refine ⟨L, g1, g2.trans ?_, g3⟩
    have : 0 ≤ (κ / msh (lam k + j + 0)) ^ d := pow_nonneg (div_nonneg hκ0.le (msh_pos _).le) d
    change (κ / msh (lam k + j + 0)) ^ d ≤ _
    linarith
  | succ t ih =>
    intro w hw hwx
    -- a cluster vertex of the level before, near `x`
    have hf := Tp_compl_finite S D Λ A k z (lam k + j + t) ω
    obtain ⟨u, hu, hux⟩ := exists_infCluster_near_point hd hf (smallClusters_floor_of_bad_diameter hf (by positivity) (hholes t)) (msh_pos _) x
    have hfl : ((⌊(2 : ℝ) ^ (j + t) / 1000⌋₊ : ℝ) + 2) * msh (lam k + j + t) ≤ M / 10 :=
      (mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 ^ (j + t) / 1000 by positivity)]) (msh_pos _).le).trans (hδ t)
    have hux' : latPt (msh (lam k + j + t)) u ∈ obox x (1.2 * M) := fun i => (hux i).trans_le (hfl.trans (by linarith))
    obtain ⟨L, g1, g2, g3⟩ := ih u hu hux'
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := skel_route S D Λ A k z (lam k + j + t) ω hd (by positivity) (hholes (t + 1)) (isOpen_obox x (1.2 * M)) hu hw (hjoin _ hux' _ hwx)
    obtain ⟨L', g1', g2', g3'⟩ := nice_of_route (S := S) (D := D) (Λ := Λ) (A := A) (ω := ω) hM (hδ (t + 1)) ((add_le_add_right (hsm (t + 1)) _).trans hκ) h1 h2 h3 h4
      fun y hy => ⟨fun hb => (h5 y hy).1 (hsub _ hb), (h5 y hy).2⟩
    have hsame : latPt (msh (lam k + j + (t + 1))) (2 • u) = latPt (msh (lam k + j + t)) u := latPt_two_smul (msh_eq_two_mul _) u
    rw [hsame] at g1'
    refine ⟨L ++ L', chain_append g1 g1', ?_, fun e he => ?_⟩
    · rw [List.length_append, Nat.cast_add]
      have hq : 0 ≤ (κ / msh (lam k + j + t)) ^ d := pow_nonneg (div_nonneg hκ0.le (msh_pos _).le) d
      have h6 : κ / msh (lam k + j + (t + 1)) = 2 * (κ / msh (lam k + j + t)) := by
        rw [← add_assoc, msh_succ]; field_simp
      have h7 : (2 : ℝ) ≤ 2 ^ d := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ d by omega)
      have h8 := mul_le_mul_of_nonneg_right h7 hq
      have h9 : (L'.length : ℝ) ≤ (κ / msh (lam k + j + (t + 1))) ^ d := g2'
      rw [h6, mul_pow] at h9 ⊢
      linarith
    · rcases List.mem_append.1 he with he | he
      · exact (g3 e he).mono le_rfl (by omega)
      · exact (g3' e he).mono (by omega) (by omega)

/-- **Two configurations**, the first one with the lower level: down to the level of the second one, there through the common vertex `w`. -/
theorem link (hd : 3 ≤ d) {k k' j j' : ℕ} {z z' x : Space d} {M κ : ℝ} (hj : Jok S D Λ A k z j ω) (hj' : Jok S D Λ A k' z' j' ω) (hM : 0 < M)
    (hk : Real.exp (-k) ≤ 2.72 * M) (hk' : Real.exp (-k') ≤ 2.72 * M) (hz : cbox x (1.3 * M) ⊆ cbox z (5 * Real.exp (-k))) (hz' : cbox x (1.3 * M) ⊆ cbox z' (5 * Real.exp (-k')))
    (hκ : 2.6 * M + Real.exp (-k) ≤ κ) (hκ' : 2.6 * M + Real.exp (-k') ≤ κ) (hl : lam k + j ≤ lam k' + j')
    {v v' w : Zd d} (hv : v ∈ infCluster (Tp S D Λ A k z (lam k + j) ω)) (hvx : latPt (msh (lam k + j)) v ∈ obox x (1.2 * M))
    (hv' : v' ∈ infCluster (Tp S D Λ A k' z' (lam k' + j') ω)) (hvx' : latPt (msh (lam k' + j')) v' ∈ obox x (1.2 * M))
    (hw : w ∈ infCluster (Tp S D Λ A k z (lam k' + j') ω) ∩ infCluster (Tp S D Λ A k' z' (lam k' + j') ω)) (hwx : latPt (msh (lam k' + j')) w ∈ obox x (1.2 * M)) :
    ∃ L : List (Edge d), IsChainFrom L (latPt (msh (lam k + j)) v) (latPt (msh (lam k' + j')) v') ∧ (L.length : ℝ) ≤ 4 * (κ / msh (lam k' + j')) ^ d ∧
      ∀ e ∈ L, Nice S D Λ A ω x (1.3 * M) (lam k + j) (lam k' + j') e := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hl
  rw [ht] at hw hwx
  obtain ⟨L, h1, h2, h3⟩ := half hd hj hM hk hz hκ hv hvx t w hw.1 hwx
  rw [← ht] at h1 h2 h3 hw hwx
  obtain ⟨L', h1', h2', h3'⟩ := half hd hj' hM hk' hz' hκ' hv' hvx' 0 w hw.2 hwx
  refine ⟨L ++ L'.reverse.map rev, chain_append h1 (chain_reverse h1'), ?_, fun e he => ?_⟩
  · rw [List.length_append, List.length_map, List.length_reverse, Nat.cast_add]
    change (L'.length : ℝ) ≤ 2 * (κ / msh (lam k' + j')) ^ d at h2'
    linarith
  · rcases List.mem_append.1 he with he | he
    · exact h3 e he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (h3' e' (List.mem_reverse.1 he')).rev.mono hl le_rfl

omit [NeZero d] in
/-- The count in the form of `StA06`: `J` is the index of the paying configuration `m`. -/
theorem count_le {m J N : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (hκ : κ ≤ 5.5 * Real.exp (-m)) (h : (N : ℝ) ≤ 4 * (κ / msh (lam m + J)) ^ d) :
    (N : ℝ) ≤ 4 * 11 ^ d * (2 ^ d) ^ J := by
  have hs := msh_pos (lam m + J)
  have h1 : κ / msh (lam m + J) ≤ 11 * 2 ^ J := by
    rw [div_le_iff₀ hs, mul_assoc, msh_add]
    linarith [exp_le_two_msh m]
  have h2 := pow_le_pow_left₀ (div_nonneg h0 hs.le) h1 d
  rw [mul_pow, ← pow_mul, mul_comm J d, pow_mul] at h2
  linarith

/-- **`StA06`**, from the statement of `StA05`. -/
theorem main_of (hd : 3 ≤ d) (h5 : StA05 d) : StA06 d := by
  refine ⟨4 * 11 ^ d, by positivity, ?_⟩
  intro K Ω _ P S D Λ A ω n n' x x' p p' hl hJ hJ' hp hp'
  have hj := jok_jd hJ
  have hj' := jok_jd hJ'
  obtain ⟨v, hv, rfl, hvx⟩ := hp
  obtain ⟨v', hv', rfl, hvx'⟩ := hp'
  have hM := Real.exp_pos (-(n' : ℝ))
  -- the numbers of the two links
  obtain ⟨hnn, hnn', hk, hxx, hlam, hlam'⟩ : n ≤ n' ∧ n' ≤ n + 1 ∧ Real.exp (-(n : ℝ)) ≤ 2.72 * Real.exp (-(n' : ℝ)) ∧ x' ∈ cbox x (Real.exp (-n')) ∧
      lam n ≤ lam n' ∧ lam n' ≤ lam n + 2 := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
    · exact ⟨Nat.le_succ n, le_rfl, exp_le_succ n, fun i => by rw [sub_self, abs_zero]; exact hM.le, lam_mono (Nat.le_succ n), lam_succ_le n⟩
    · exact ⟨le_rfl, Nat.le_succ _, by linarith, hx, le_rfl, by omega⟩
  have hnE : Real.exp (-(n' : ℝ)) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hnn))
  have hx1 : ∀ i, |x i - near n x i| ≤ Real.exp (-n) / 2 := fun i => by rw [abs_sub_comm]; exact abs_near_sub_le n x i
  have hx2 : ∀ i, |x i - near n' x' i| ≤ 1.5 * Real.exp (-n') := fun i => by
    have h1 := abs_near_sub_le n' x' i
    have h2 := hxx i
    have h3 := abs_sub_le (x i) (x' i) (near n' x' i)
    rw [abs_sub_comm] at h1 h2
    linarith
  have hz : cbox x (1.3 * Real.exp (-(n' : ℝ))) ⊆ cbox (near n x) (5 * Real.exp (-n)) := fun q hq i => by
    linarith [hq i, hx1 i, abs_sub_le (q i) (x i) (near n x i)]
  have hz' : cbox x (1.3 * Real.exp (-(n' : ℝ))) ⊆ cbox (near n' x') (5 * Real.exp (-n')) := fun q hq i => by
    linarith [hq i, hx2 i, abs_sub_le (q i) (x i) (near n' x' i)]
  have hv1 : latPt (msh (lam n + Jd S D Λ A n (near n x) ω)) v ∈ obox x (1.2 * Real.exp (-(n' : ℝ))) := fun i => (hvx i).trans_lt (by linarith)
  have hv2 : latPt (msh (lam n' + Jd S D Λ A n' (near n' x') ω)) v' ∈ obox x (1.2 * Real.exp (-(n' : ℝ))) := fun i => by
    linarith [hvx' i, hxx i, abs_sub_le (latPt (msh (lam n' + Jd S D Λ A n' (near n' x') ω)) v' i) (x' i) (x i)]
  have hmeet := fun l => h5 S D Λ A ω n n' (near n x) (near n' x') x _ _ l hnn hnn' (fun i => (hx1 i).trans (by linarith)) (fun i => (hx2 i).trans (by linarith)) hj hj'
  have hκ0 : (0 : ℝ) ≤ 2.6 * Real.exp (-(n' : ℝ)) + Real.exp (-n) := by positivity
  have h10 := hj.1
  have h10' := hj'.1
  rcases le_total (lam n + Jd S D Λ A n (near n x) ω) (lam n' + Jd S D Λ A n' (near n' x') ω) with h | h
  · -- the second configuration pays
    obtain ⟨w, hw, hwx⟩ := hmeet _ h le_rfl
    obtain ⟨L, g1, g2, g3⟩ := link hd hj hj' hM hk (by linarith) hz hz' le_rfl (by linarith) h hv hv1 hv' hv2 hw (fun i => (hwx i).trans_lt (by linarith))
    refine ⟨n', x', Or.inr ⟨rfl, rfl⟩, L, g1, count_le hκ0 (by linarith) g2, fun e he => ?_⟩
    obtain ⟨f1, f2, -, f4, f5, f6, -⟩ := g3 e he
    exact ⟨f1, f2, by omega, f5, hz' f6, fun i => (f6 i).trans (by linarith)⟩
  · -- the first configuration pays
    obtain ⟨w, hw, hwx⟩ := hmeet _ le_rfl h
    obtain ⟨L, g1, g2, g3⟩ := link hd hj' hj hM (by linarith) hk hz' hz (by linarith) le_rfl h hv' hv2 hv hv1 hw.symm (fun i => (hwx i).trans_lt (by linarith))
    refine ⟨n, x, Or.inl ⟨rfl, rfl⟩, L.reverse.map rev, chain_reverse g1, ?_, fun e he => ?_⟩
    · rw [List.length_map, List.length_reverse]
      exact count_le hκ0 (by linarith) g2
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨f1, f2, -, f4, f5, f6, -⟩ := (g3 e' (List.mem_reverse.1 he')).rev
      exact ⟨f1, f2, by omega, f5, hz f6, fun i => (f6 i).trans (by linarith)⟩

/-- **`StA06` Link chain.** -/
theorem main (hd : 3 ≤ d) : StA06 d := main_of hd (A05.node d hd)

end SubcriticalLimit.A06
