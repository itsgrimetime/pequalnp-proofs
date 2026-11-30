import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_112744__k11
theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
def pk (n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, d i * 32 ^ i
theorem pk_succ (n : ℕ) (d : ℕ → ℕ) : pk (n + 1) d = 2 ^ (5 * n) * d n + pk n d := by
  unfold pk
  rw [Finset.sum_range_succ, pow_mul]
  norm_num
  ring
theorem pk_lt (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) : pk n d < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ]
    have h1 := ih (fun i hi => hd i (by omega))
    have h2 : d n < 32 := hd n (by omega)
    have h3 : 2 ^ (5 * (n + 1)) = 2 ^ (5 * n) * 32 := by rw [Nat.mul_succ, pow_add]; norm_num
    rw [h3]
    have h4 : 2 ^ (5 * n) * d n + 2 ^ (5 * n) ≤ 2 ^ (5 * n) * 32 := by
      have : d n + 1 ≤ 32 := h2
      calc 2 ^ (5 * n) * d n + 2 ^ (5 * n) = 2 ^ (5 * n) * (d n + 1) := by ring
        _ ≤ 2 ^ (5 * n) * 32 := Nat.mul_le_mul_left _ this
    omega
theorem tb_small (x j : ℕ) (hx : x < 32) (hj : 5 ≤ j) : Nat.testBit x j = false := by
  apply Nat.testBit_eq_false_of_lt
  calc x < 32 := hx
    _ = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
theorem tb_pk (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) (j : ℕ) :
    Nat.testBit (pk n d) j = (decide (j < 5 * n) && Nat.testBit (d (j / 5)) (j % 5)) := by
  induction n generalizing j with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, Nat.testBit_two_pow_mul_add _ (pk_lt n d (fun i hi => hd i (by omega)))]
    by_cases h : j < 5 * n
    · rw [if_pos h, ih (fun i hi => hd i (by omega)) j]
      simp [h, show j < 5 * (n + 1) by omega]
    · rw [if_neg h]
      by_cases h' : j < 5 * (n + 1)
      · have e1 : j / 5 = n := by omega
        have e2 : j % 5 = j - 5 * n := by omega
        simp [h', e1, e2]
      · have e : Nat.testBit (d n) (j - 5 * n) = false := tb_small _ _ (hd n (by omega)) (by omega)
        simp [h', e]
theorem pk_add (n : ℕ) (d e : ℕ → ℕ) : pk n d + pk n e = pk n (fun i => d i + e i) := by
  unfold pk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem pk_sub (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, e i ≤ d i) :
    pk n d - pk n e = pk n (fun i => d i - e i) := by
  have : pk n (fun i => d i - e i) + pk n e = pk n d := by
    rw [pk_add]
    unfold pk
    apply Finset.sum_congr rfl
    intro i hi
    have := h i (Finset.mem_range.mp hi)
    show (d i - e i + e i) * 32 ^ i = d i * 32 ^ i
    rw [Nat.sub_add_cancel this]
  omega
theorem pk_congr (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, d i = e i) : pk n d = pk n e := by
  unfold pk
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
theorem pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by simp [pk]
def sprd (n c : ℕ) : Prop := ∀ j, Nat.testBit c j = true → j % 5 = 0 ∧ j < 5 * n
theorem tb_toNat (b : Bool) (r : ℕ) : Nat.testBit b.toNat r = (b && decide (r = 0)) := by
  cases b
  · simp
  · rcases r with _ | r
    · decide
    · simp [Nat.testBit_succ]
theorem sprd_pk (n c : ℕ) (h : sprd n c) : c = pk n (fun i => (Nat.testBit c (5 * i)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [tb_pk n _ (fun i _ => by cases Nat.testBit c (5 * i) <;> simp) j, tb_toNat]
  cases hc : Nat.testBit c j
  · by_cases h1 : j < 5 * n
    · by_cases h2 : j % 5 = 0
      · have e : 5 * (j / 5) = j := by omega
        simp [e, hc]
      · simp [h2]
    · simp [h1]
  · obtain ⟨h1, h2⟩ := h j hc
    have e : 5 * (j / 5) = j := by omega
    simp [e, hc, h1, h2]
theorem sprd_lor (n a b : ℕ) (ha : sprd n a) (hb : sprd n b) : sprd n (Nat.lor a b) := by
  intro j hj
  rw [lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with h | h
  · exact ha j h
  · exact hb j h
theorem sprd_land (n a b : ℕ) (ha : sprd n a) : sprd n (Nat.land a b) := by
  intro j hj
  rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
  exact ha j hj.1
theorem sprd_zero (n : ℕ) : sprd n 0 := by
  intro j hj; simp at hj
theorem tb4 : ∀ y, y < 32 → 16 ≤ y → Nat.testBit y 4 = true := by decide
theorem tb16 : ∀ r, r < 5 → Nat.testBit 16 r = true → r = 4 := by decide
def chk (LIM GD X : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub LIM X) GD) GD
theorem chk_ok (n : ℕ) (κ x : ℕ → ℕ) (hκ : ∀ i < n, κ i ≤ 15) (hx : ∀ i < n, x i ≤ κ i) :
    chk (pk n (fun i => κ i + 16)) (pk n (fun _ => 16)) (pk n x) = true := by
  unfold chk
  rw [Nat.beq_eq]
  have e1 : Nat.sub (pk n (fun i => κ i + 16)) (pk n x) = pk n (fun i => κ i + 16 - x i) :=
    pk_sub n _ _ (fun i hi => by have := hx i hi; omega)
  rw [e1, land_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  have hy : ∀ i < n, κ i + 16 - x i < 32 := fun i hi => by have := hκ i hi; omega
  rw [Nat.testBit_and, tb_pk n _ hy j, tb_pk n _ (fun _ _ => by norm_num) j]
  by_cases h1 : j < 5 * n
  · simp only [h1, decide_true, Bool.true_and]
    cases h2 : Nat.testBit 16 (j % 5)
    · simp
    · have e : j % 5 = 4 := tb16 _ (Nat.mod_lt _ (by norm_num)) h2
      have hi : j / 5 < n := by omega
      rw [e, tb4 _ (hy _ hi) (by have := hx _ hi; omega)]
      simp
  · simp [h1]
abbrev Rec := ℕ × ℕ × ℕ
def cvr (r : Rec) : ℕ := Nat.lor r.2.1 r.2.2
def dt (i : ℕ) (r : Rec) : Bool := Nat.testBit (cvr r) (5 * i)
def kl (a b : Rec) (i : ℕ) : ℕ := (dt i a || dt i b).toNat
def rAnd (a b : Rec) : Rec := (Nat.land a.1 b.1, Nat.lor a.2.1 b.2.1, Nat.land a.2.2 b.2.2)
def rOr (a b : Rec) : Rec := (Nat.lor a.1 b.1, Nat.land a.2.1 b.2.1, Nat.lor a.2.2 b.2.2)
def rAn (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land a.1 (Nat.xor M b.1), Nat.lor a.2.1 b.2.2, Nat.land a.2.2 b.2.1)
def rNa (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land (Nat.xor M a.1) b.1, Nat.lor a.2.2 b.2.1, Nat.land a.2.1 b.2.2)
def ops3 (M : ℕ) (a b : Rec) : List Rec := [rAnd a b, rOr a b, rAn M a b, rNa M a b]
def VR (M n : ℕ) (es : ℕ → ℕ) (r : Rec) : Prop :=
  Nat.land r.1 M = r.1 ∧ sprd n r.2.1 ∧ sprd n r.2.2 ∧
  (∀ i < n, Nat.testBit r.2.1 (5 * i) = true → Nat.land r.1 (es i) = 0) ∧
  (∀ i < n, Nat.testBit r.2.2 (5 * i) = true → Nat.land r.1 (es i) = es i)
theorem land_zero_iff (v E : ℕ) : Nat.land v E = 0 ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = false := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]
theorem land_self_iff (v E : ℕ) : Nat.land v E = E ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = true := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]
theorem sub_mask (M E : ℕ) (h : Nat.land E M = E) : ∀ j, Nat.testBit E j = true → Nat.testBit M j = true := by
  intro j hj
  have := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at this
  exact this
theorem VR_ops (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) : ∀ z ∈ ops3 M a b, VR M n es z := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hm : ∀ v, Nat.land v M = v ↔ ∀ j, Nat.testBit v j = true → Nat.testBit M j = true := by
    intro v
    constructor
    · intro h j hj
      have := congrArg (fun t => Nat.testBit t j) h
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, hj] at this
      simpa using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      rw [land_eq, Nat.testBit_and]
      cases hv : Nat.testBit v j
      · simp
      · simp [h j hv]
  rw [hm] at ha1 hb1
  intro z hz
  simp only [rAnd, rOr, rAn, rNa, ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb2, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
  · refine ⟨?_, sprd_land _ _ _ ha2, sprd_lor _ _ _ ha3 hb3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact ha1 j h
      · exact hb1 j h
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨(land_zero_iff _ _).mp (ha4 i hi h.1) j hj, (land_zero_iff _ _).mp (hb4 i hi h.2) j hj⟩
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl ((land_self_iff _ _).mp (ha5 i hi h) j hj)
      · exact Or.inr ((land_self_iff _ _).mp (hb5 i hi h) j hj)
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb3, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · right; rw [(land_self_iff _ _).mp (hb5 i hi h) j hj]; rfl
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, ?_⟩
      rw [(land_zero_iff _ _).mp (hb4 i hi h.2) j hj]; rfl
  · refine ⟨?_, sprd_lor _ _ _ ha3 hb2, sprd_land _ _ _ ha2, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact hb1 j hj.2
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · left; rw [(land_self_iff _ _).mp (ha5 i hi h) j hj]; rfl
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨?_, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
      rw [(land_zero_iff _ _).mp (ha4 i hi h.1) j hj]; rfl
theorem dt_both (M : ℕ) (a b z : Rec) (i : ℕ) (hz : z ∈ ops3 M a b)
    (ha : dt i a = true) (hb : dt i b = true) : dt i z = true := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at ha hb ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or,
      Bool.and_eq_true, Bool.or_eq_true] <;> tauto
theorem dt_sound (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) (i : ℕ) (hi : i < n)
    (hd : dt i r = true) : Nat.land r.1 (es i) = 0 ∨ Nat.land r.1 (es i) = es i := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · exact Or.inl (h.2.2.2.1 i hi hd)
  · exact Or.inr (h.2.2.2.2 i hi hd)
theorem cvr_pk (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) :
    cvr r = pk n (fun i => (dt i r).toNat) := sprd_pk n _ (sprd_lor _ _ _ h.2.1 h.2.2.1)
theorem kl_pk (M n : ℕ) (es : ℕ → ℕ) (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) :
    Nat.lor (cvr a) (cvr b) = pk n (kl a b) := by
  have hs : sprd n (Nat.lor (cvr a) (cvr b)) :=
    sprd_lor _ _ _ (sprd_lor _ _ _ ha.2.1 ha.2.2.1) (sprd_lor _ _ _ hb.2.1 hb.2.2.1)
  rw [sprd_pk n _ hs]
  apply pk_congr
  intro i _
  simp [kl, dt, lor_eq, Nat.testBit_or]
def fresh (M : ℕ) (z : Rec) (A : Finset Rec) : Prop :=
  z.1 ≠ 0 ∧ z.1 ≠ M ∧ ∀ w ∈ A, w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1
def fwd (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, A, _ => ∃ r ∈ A, G r
  | k + 1, A, κ => fwd M n G k A κ ∨ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z A ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ fwd M n G k (insert z A) (fun i => κ i - kl a b i)
def lv (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, S, _ => ∃ g, S = {g} ∧ G g
  | k + 1, S, κ => lv M n G k S κ ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z S ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i)
theorem fresh_sub {M : ℕ} {z : Rec} {A B : Finset Rec} (h : fresh M z A) (hs : B ⊆ A) : fresh M z B :=
  ⟨h.1, h.2.1, fun w hw => h.2.2 w (hs hw)⟩
theorem fresh_not_mem {M : ℕ} {z : Rec} {A : Finset Rec} (h : fresh M z A) : z ∉ A :=
  fun hz => (h.2.2 z hz).1 rfl
theorem lv_mono {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ κ' : ℕ → ℕ),
    lv M n G k S κ → (∀ i < n, κ i ≤ κ' i) → lv M n G k S κ' := by
  induction k with
  | zero => intro S κ κ' h _; exact h
  | succ k ih =>
    intro S κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
    · exact Or.inl (ih S κ κ' h hle)
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi), R, hS, ?_⟩
      exact ih _ _ _ hl (fun i hi => Nat.sub_le_sub_right (hle i hi) _)
theorem fwd_lv {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ : ℕ → ℕ),
    fwd M n G k A κ → ∃ S ⊆ A, lv M n G k S κ := by
  induction k with
  | zero =>
    intro A κ h
    obtain ⟨r, hr, hg⟩ := h
    exact ⟨{r}, Finset.singleton_subset_iff.mpr hr, r, rfl, hg⟩
  | succ k ih =>
    intro A κ h
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · obtain ⟨S, hS, hl⟩ := ih A κ h
      exact ⟨S, hS, Or.inl hl⟩
    · obtain ⟨T, hT, hl⟩ := ih _ _ h
      by_cases hsub : T ⊆ A
      · exact ⟨T, hsub, Or.inl (lv_mono k T _ κ hl (fun i _ => Nat.sub_le _ _))⟩
      · have hzA : z ∉ A := fresh_not_mem hf
        have hzT : z ∈ T := by
          by_contra hn
          apply hsub
          intro u hu
          rcases Finset.mem_insert.mp (hT hu) with e | e
          · exact absurd (e ▸ hu) hn
          · exact e
        have hS : insert a (insert b (T.erase z)) ⊆ A := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ha
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hb
          obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hT hu)).resolve_left hne
        refine ⟨_, hS, Or.inr ⟨a, Finset.mem_insert_self _ _, b,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hab, z, hz, fresh_sub hf hS, hk,
          T.erase z, rfl, ?_⟩⟩
        rwa [Finset.insert_erase hzT]
theorem lv_card {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G k S κ → S.card ≤ k + 1 := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, _⟩ := h; simp
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, -, b, -, -, z, -, hf, -, R, rfl, h⟩
    · exact (ih S κ h).trans (Nat.le_succ _)
    · have h1 := ih _ _ h
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzR] at h1
      have h2 := Finset.card_insert_le a (insert b R)
      have h3 := Finset.card_insert_le b R
      omega
theorem lv_cut {M n : ℕ} {G : Rec → Prop} (D : Rec → Prop) (hg : ∀ g, G g → D g)
    (hD : ∀ a b z, z ∈ ops3 M a b → D z → D a ∨ D b) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ → ∃ w ∈ S, D w := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, hg'⟩ := h; exact ⟨g, by simp, hg g hg'⟩
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, -, -, R, rfl, h⟩
    · exact ih S κ h
    · obtain ⟨w, hw, hDw⟩ := ih _ _ h
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hD a b w hz hDw with h' | h'
        · exact ⟨a, ha, h'⟩
        · exact ⟨b, hb, h'⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), hDw⟩
theorem card_filter_insert_le (p : Rec → Bool) (a : Rec) (X : Finset Rec) :
    ((insert a X).filter (fun w => p w = true)).card ≤ (p a).toNat + (X.filter (fun w => p w = true)).card := by
  rw [Finset.filter_insert]
  cases h : p a
  · simp
  · simp only [if_true, Bool.toNat_true]
    have := Finset.card_insert_le a (X.filter (fun w => p w = true))
    omega
theorem lv_token {M n : ℕ} {G : Rec → Prop} (hG : ∀ g, G g → ∀ i < n, dt i g = false) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ →
      ∀ i < n, (S.filter (fun w => dt i w = true)).card ≤ κ i := by
  induction k with
  | zero =>
    intro S κ h i hi
    obtain ⟨g, rfl, hg⟩ := h
    have := hG g hg i hi
    simp [Finset.filter_singleton, this]
  | succ k ih =>
    intro S κ h i hi
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, hf, hk, R, rfl, h⟩
    · exact ih S κ h i hi
    · have h1 := ih _ _ h i hi
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have e1 : ((insert z R).filter (fun w => dt i w = true)).card =
          (dt i z).toNat + (R.filter (fun w => dt i w = true)).card := by
        rw [Finset.filter_insert]
        cases h : dt i z
        · simp
        · simp only [if_true, Bool.toNat_true]
          rw [Finset.card_insert_of_notMem (by simp [hzR])]
          omega
      have h2 := card_filter_insert_le (dt i) a (insert b R)
      have h3 := card_filter_insert_le (dt i) b R
      have hk' := hk i hi
      unfold kl at hk' h1
      cases hA : dt i a <;> cases hB : dt i b <;> simp only [hA, hB, Bool.toNat_true, Bool.toNat_false,
        Bool.or_true, Bool.or_false, Bool.false_or] at h1 h2 h3 hk' e1 ⊢
      · omega
      · omega
      · omega
      · have := dt_both M a b z i hz hA hB
        rw [this] at e1
        simp at e1
        omega
def sepN (Q PA v : ℕ) : ℕ := Nat.land (Nat.xor v (Nat.shiftRight v Q)) PA
def coverN (Q PA : ℕ) (l : List Rec) : ℕ := l.foldr (fun w c => Nat.lor (sepN Q PA w.1) c) 0
def cntN (l : List Rec) : ℕ := l.foldr (fun w c => cvr w + c) 0
def finN (Tg Tn : ℕ) : List Rec → Bool
  | [w] => Nat.beq w.1 Tg || Nat.beq w.1 Tn
  | _ => false
def frN (M : ℕ) (z : Rec) (S : List Rec) : Bool :=
  !(Nat.beq z.1 0) && (!(Nat.beq z.1 M) &&
    S.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))))
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map (fun q => (q.1, a :: q.2))
def duo {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: l => (picks l).map (fun q => (a, q.1, q.2)) ++
      (duo l).map (fun q => (q.1, q.2.1, a :: q.2.2))
def keepN (Q PA LIM GD k n : ℕ) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  cond (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      chk LIM GD (ks + (cvr z + cr)))) [(z :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + cr))))) [(z :: a :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr b + cr))))) [(z :: b :: r, ks)] [] ++
  cond (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))))) [(z :: a :: b :: r, ks)] []))
def optsN (Q M PA LIM GD k : ℕ) (l : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  (ops3 M a b).flatMap (fun z => cond (frN M z l) (keepN Q PA LIM GD k r.length a b z r c0 cr ks) [])
def kidsN (Q M PA LIM GD k : ℕ) (l : List Rec) (ks : ℕ) : List (List Rec × ℕ) :=
  (duo l).flatMap (fun q => optsN Q M PA LIM GD k l q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
    (ks + Nat.lor (cvr q.1) (cvr q.2.1)))
def goN (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || (kidsN Q M PA LIM GD k l ks).any (fun c => goN Q M PA Tg Tn LIM GD k c.1 c.2)
theorem picks_mem {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ r, (a, r) ∈ picks l ∧ l.Perm (a :: r)
  | [], h => by simp at h
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨l, by simp [picks], List.Perm.refl _⟩
    · obtain ⟨r, hm, hp⟩ := picks_mem h
      refine ⟨x :: r, ?_, ?_⟩
      · simp only [picks, List.mem_cons, List.mem_map]
        exact Or.inr ⟨(a, r), hm, rfl⟩
      · exact (hp.cons x).trans (List.Perm.swap a x r)
theorem duo_mem {α : Type} {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l →
    ∃ r, ((a, b, r) ∈ duo l ∨ (b, a, r) ∈ duo l) ∧ l.Perm (a :: b :: r)
  | [], h, _ => by simp at h
  | x :: l, ha, hb => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨r, hm, hp⟩ := picks_mem hb'
      refine ⟨r, Or.inl ?_, hp.cons a⟩
      simp only [duo, List.mem_append, List.mem_map]
      exact Or.inl ⟨(b, r), hm, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨r, hm, hp⟩ := picks_mem ha'
        refine ⟨r, Or.inr ?_, (hp.cons b).trans (List.Perm.swap a b r)⟩
        simp only [duo, List.mem_append, List.mem_map]
        exact Or.inl ⟨(a, r), hm, rfl⟩
      · obtain ⟨r, hm, hp⟩ := duo_mem hab ha' hb'
        refine ⟨x :: r, ?_, ?_⟩
        · simp only [duo, List.mem_append, List.mem_map]
          rcases hm with hm | hm
          · exact Or.inl (Or.inr ⟨(a, b, r), hm, rfl⟩)
          · exact Or.inr (Or.inr ⟨(b, a, r), hm, rfl⟩)
        · exact (hp.cons x).trans ((List.Perm.swap a x (b :: r)).trans
            ((List.Perm.swap b x r).cons a))
theorem keep_pick {p q : Rec} {r l : List Rec} {R : Finset Rec} (hp : l.Perm (p :: q :: r))
    (hn : l.Nodup) (hs : l.toFinset = insert p (insert q R)) :
    ∃ κ ∈ [r, p :: r, q :: r, p :: q :: r], κ.Nodup ∧ κ.toFinset = R := by
  have hnd : (p :: q :: r).Nodup := hp.nodup_iff.mp hn
  have hpq : p ≠ q := by
    intro e; subst e; simp at hnd
  have hpr : p ∉ r := by
    intro hm; simp [hm] at hnd
  have hqr : q ∉ r := by
    intro hm; simp [hm] at hnd
  have hr : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have key : ∀ v, v ∈ r ↔ (v ∈ R ∧ v ≠ p ∧ v ≠ q) := by
    intro v
    have e : v ∈ l.toFinset ↔ v ∈ insert p (insert q R) := by rw [hs]
    simp only [List.mem_toFinset, hp.mem_iff, List.mem_cons, Finset.mem_insert] at e
    constructor
    · intro hv
      refine ⟨?_, fun h => hpr (h ▸ hv), fun h => hqr (h ▸ hv)⟩
      have := e.mp (Or.inr (Or.inr hv))
      rcases this with rfl | rfl | h
      · exact absurd hv hpr
      · exact absurd hv hqr
      · exact h
    · rintro ⟨h1, h2, h3⟩
      rcases e.mpr (Or.inr (Or.inr h1)) with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact h
  by_cases hpR : p ∈ R <;> by_cases hqR : q ∈ R
  · refine ⟨p :: q :: r, by simp, hnd, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      by_cases e2 : v = q; · exact Or.inr (Or.inl e2)
      exact Or.inr (Or.inr ⟨h, e1, e2⟩)
  · refine ⟨p :: r, by simp, List.nodup_cons.mpr ⟨hpr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      have e2 : v ≠ q := fun e => hqR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨q :: r, by simp, List.nodup_cons.mpr ⟨hqr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e2 : v = q; · exact Or.inl e2
      have e1 : v ≠ p := fun e => hpR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨r, by simp, hr, ?_⟩
    ext v; simp only [List.mem_toFinset, key]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h
      exact ⟨h, fun e => hpR (e ▸ h), fun e => hqR (e ▸ h)⟩
theorem single_of {g : Rec} {l : List Rec} (hn : l.Nodup) (h : l.toFinset = {g}) : l = [g] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [h, Finset.card_singleton] at hc
  match l, hc with
  | [x], _ =>
    have : x ∈ ({g} : Finset Rec) := by rw [← h]; simp
    rw [Finset.mem_singleton.mp this]
theorem lv_first {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G (k + 1) S κ → (∃ g, S = {g} ∧ G g) ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b,
      fresh M z S ∧ (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i) := by
  induction k with
  | zero => intro S κ h; exact h
  | succ k ih =>
    intro S κ h
    rcases h with h | h
    · rcases ih S κ h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, Or.inl hl⟩
    · exact Or.inr h
theorem ops3_comm (M : ℕ) (a b z : Rec) (h : z ∈ ops3 M a b) : z ∈ ops3 M b a := by
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left; simp only [rAnd, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; left; simp only [rOr, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; right; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; left; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
theorem kl_comm (a b : Rec) : kl b a = kl a b := by
  funext i; simp [kl, Bool.or_comm]
theorem sepN_le (Q PA v j : ℕ) (h : Nat.testBit (sepN Q PA v) j = true) : Nat.testBit PA j = true := by
  simp only [sepN, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2
theorem coverN_bit (Q PA : ℕ) (l : List Rec) (j : ℕ) :
    Nat.testBit (coverN Q PA l) j = true ↔ ∃ w ∈ l, Nat.testBit (sepN Q PA w.1) j = true := by
  induction l with
  | nil => simp [coverN]
  | cons a l ih =>
    change Nat.testBit (Nat.lor (sepN Q PA a.1) (coverN Q PA l)) j = true ↔ _
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, ih]
    simp
theorem sep_ops (Q M PA : ℕ) (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (a b z : Rec) (hz : z ∈ ops3 M a b) (p : ℕ) (hd : Nat.testBit (sepN Q PA z.1) p = true) :
    Nat.testBit (sepN Q PA a.1) p = true ∨ Nat.testBit (sepN Q PA b.1) p = true := by
  have hp := sepN_le _ _ _ _ hd
  obtain ⟨h1, h2⟩ := hPA p hp
  simp only [sepN, land_eq, xor_eq, shr_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hp,
    Bool.and_true] at hd ⊢
  rw [Nat.add_comm Q p] at hd ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_xor, h1, h2] at hd <;>
    revert hd <;> cases Nat.testBit a.1 p <;> cases Nat.testBit a.1 (p + Q) <;>
    cases Nat.testBit b.1 p <;> cases Nat.testBit b.1 (p + Q) <;> decide
theorem cover_full (Q M n PA : ℕ) {G : Rec → Prop}
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hG : ∀ g, G g → sepN Q PA g.1 = PA) (k : ℕ) (l : List Rec) (κ : ℕ → ℕ)
    (h : lv M n G k l.toFinset κ) : coverN Q PA l = PA := by
  apply Nat.eq_of_testBit_eq
  intro p
  cases hp : Nat.testBit PA p
  · cases hc : Nat.testBit (coverN Q PA l) p
    · rfl
    · obtain ⟨w, -, hw⟩ := (coverN_bit Q PA l p).mp hc
      rw [sepN_le _ _ _ _ hw] at hp; exact absurd hp (by decide)
  · obtain ⟨w, hw, hd⟩ := lv_cut (fun w => Nat.testBit (sepN Q PA w.1) p = true)
      (fun g hg => by rw [hG g hg]; exact hp)
      (fun a b z hz hd => sep_ops Q M PA hPA a b z hz p hd) k _ κ h
    exact (coverN_bit Q PA l p).mpr ⟨w, List.mem_toFinset.mp hw, hd⟩
theorem cntN_pk (M n : ℕ) (es : ℕ → ℕ) (l : List Rec) (hl : ∀ w ∈ l, VR M n es w) :
    cntN l = pk n (fun i => l.countP (dt i)) := by
  induction l with
  | nil => simp [cntN, pk]
  | cons a l ih =>
    change cvr a + cntN l = _
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), cvr_pk M n es a (hl a (List.mem_cons_self ..)),
      pk_add]
    apply pk_congr
    intro i _
    rw [List.countP_cons]
    rcases Bool.eq_false_or_eq_true (dt i a) with h | h <;> simp [h, Nat.add_comm]
theorem countP_card (l : List Rec) (hn : l.Nodup) (p : Rec → Bool) :
    (l.toFinset.filter (fun w => p w = true)).card = l.countP p := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter _), List.countP_eq_length_filter]
theorem frN_ok (M : ℕ) (z : Rec) (l : List Rec) (h : fresh M z l.toFinset) : frN M z l = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have nb : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := by
    intro x y hxy
    cases e : Nat.beq x y
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) hxy
  have e3 : l.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))) = true := by
    rw [List.all_eq_true]
    intro w hw
    obtain ⟨h4, h5⟩ := h3 w (List.mem_toFinset.mpr hw)
    rw [nb _ _ h4, nb _ _ h5]
    rfl
  unfold frN
  rw [nb _ _ h1, nb _ _ h2, e3]
  rfl
section complete
variable (Q M PA Tg Tn n : ℕ) (es κ0 : ℕ → ℕ)
def GG (r : Rec) : Prop := (r.1 = Tg ∨ r.1 = Tn) ∧ ∀ i < n, dt i r = false
theorem ok_child (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (k : ℕ) (c : List Rec) (κ d : ℕ → ℕ) (hn : c.Nodup) (hv : ∀ w ∈ c, VR M n es w)
    (hl : lv M n (GG Tg Tn n) k c.toFinset κ) (hd : ∀ i < n, d i + κ i = κ0 i) :
    Nat.ble c.length (k + 1) = true ∧ Nat.beq (coverN Q PA c) PA = true ∧
      chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (pk n d + cntN c) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have := lv_card k _ κ hl
    rw [List.toFinset_card_of_nodup hn] at this
    exact Nat.ble_eq.mpr this
  · rw [cover_full Q M n PA hPA (fun g hg => by rcases hg.1 with h | h <;> rw [h] <;> assumption) k c κ hl]
    exact Nat.beq_refl _
  · rw [cntN_pk M n es c hv, pk_add]
    apply chk_ok n κ0 _ hκ0
    intro i hi
    have ht := lv_token (fun g hg => hg.2) k _ κ hl i hi
    rw [countP_card c hn] at ht
    have := hd i hi
    omega
theorem go_complete (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15) (k : ℕ) :
    ∀ (l : List Rec) (κ d : ℕ → ℕ), l.Nodup → (∀ w ∈ l, VR M n es w) →
      lv M n (GG Tg Tn n) k l.toFinset κ → (∀ i < n, d i + κ i = κ0 i) →
      goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) = true := by
  induction k with
  | zero =>
    intro l κ d hn hv hl hd
    obtain ⟨g, hg, hG⟩ := hl
    rw [single_of hn hg]
    rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
  | succ k ih =>
    intro l κ d hn hv hl hd
    rcases lv_first k _ κ hl with ⟨g, hg, hG⟩ | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl'⟩
    · rw [single_of hn hg]
      rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
    · obtain ⟨r, hm, hp⟩ := duo_mem hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      have main : ∀ p q : Rec, (p, q, r) ∈ duo l → l.Perm (p :: q :: r) →
          l.toFinset = insert p (insert q R) → z ∈ ops3 M p q → kl p q = kl a b →
          goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (k + 1) l (pk n d) = true := by
        intro p q hm hp hs hz hkl
        obtain ⟨κl, hκl, hκn, hκs⟩ := keep_pick hp hn hs
        have hzκ : z ∉ κl := by
          intro hm'
          apply fresh_not_mem hf
          rw [hS]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hκs ▸ List.mem_toFinset.mpr hm'))
        have hpl : p ∈ l := hp.mem_iff.mpr (by simp)
        have hql : q ∈ l := hp.mem_iff.mpr (by simp)
        have hrl : ∀ w ∈ r, w ∈ l := fun w hw => hp.mem_iff.mpr (by simp [hw])
        have hvz : VR M n es z := VR_ops M n es hes p q (hv p hpl) (hv q hql) z hz
        have hcn : (z :: κl).Nodup := List.nodup_cons.mpr ⟨hzκ, hκn⟩
        have hcv : ∀ w ∈ z :: κl, VR M n es w := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hvz
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
            rcases hκl with h | h | h | h <;> subst κl <;> (try simp only [List.mem_cons] at hw)
            · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hpl
              · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hql
              · exact hv w (hrl w hw)
            · rcases hw with rfl | rfl | hw
              · exact hv _ hpl
              · exact hv _ hql
              · exact hv w (hrl w hw)
        have hcl : lv M n (GG Tg Tn n) k (z :: κl).toFinset (fun i => κ i - kl a b i) := by
          rw [List.toFinset_cons, hκs]; exact hl'
        have hd' : ∀ i < n, (d i + kl a b i) + (κ i - kl a b i) = κ0 i := by
          intro i hi; have := hk i hi; have := hd i hi; omega
        have hks : pk n d + Nat.lor (cvr p) (cvr q) = pk n (fun i => d i + kl a b i) := by
          rw [kl_pk M n es p q (hv p hpl) (hv q hql), hkl, pk_add]
        have hgo := ih (z :: κl) _ _ hcn hcv hcl hd'
        obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 k (z :: κl) _ _ hcn hcv hcl hd'
        have hfr : frN M z l = true := frN_ok M z l (by rw [hS] at hf ⊢; exact hf)
        have hmem : (z :: κl, pk n (fun i => d i + kl a b i)) ∈
            kidsN Q M PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) := by
          refine List.mem_flatMap.mpr ⟨(p, q, r), hm, ?_⟩
          simp only
          rw [hks]
          refine List.mem_flatMap.mpr ⟨z, hz, ?_⟩
          rw [hfr]
          simp only [Bool.cond_true]
          unfold keepN
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
          rcases hκl with h | h | h | h <;> subst κl
          · have e : (Nat.ble (r.length + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (coverN Q PA r)) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + cntN r)))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA q.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr q + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (Nat.lor (sepN Q PA q.1) (coverN Q PA r)))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + (cvr q + cntN r)))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
        simp only [goN, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, hmem, hgo⟩
      rcases hm with hm | hm
      · exact main a b hm hp hS hz rfl
      · exact main b a hm (hp.trans (List.Perm.swap b a r))
          (by rw [hS, Finset.insert_comm]) (ops3_comm M a b z hz) (kl_comm a b)
end complete
def pkL : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 32 * pkL l
theorem pk_shift (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = f 0 + 32 * pk n (fun i => f (i + 1)) := by
  unfold pk
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem pkL_eq (l : List ℕ) : pkL l = pk l.length (fun i => l.getD i 0) := by
  induction l with
  | nil => simp [pkL, pk]
  | cons d l ih => rw [List.length_cons, pk_shift]; simp [pkL, ih]
theorem getD_rep (n x i : ℕ) : (List.replicate n x).getD i 0 = if i < n then x else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp
theorem sprd_of (n c : ℕ) (h : Nat.land c (pkL (List.replicate n 1)) = c) : sprd n c := by
  intro j hj
  have e := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at e
  rw [pkL_eq, List.length_replicate, tb_pk n _ (fun i hi => by rw [getD_rep]; simp [hi])] at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨h1, h2⟩ := e
  rw [getD_rep, if_pos (by omega)] at h2
  refine ⟨?_, h1⟩
  by_contra hne
  have : Nat.testBit 1 (j % 5) = false := by
    rcases hr : j % 5 with _ | r
    · exact absurd hr hne
    · simp [Nat.testBit_succ]
  rw [this] at h2; exact absurd h2 (by decide)
def vrB (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) : Bool :=
  Nat.beq (Nat.land r.1 M) r.1 && (Nat.beq (Nat.land r.2.1 (pkL (List.replicate EL.length 1))) r.2.1 &&
  (Nat.beq (Nat.land r.2.2 (pkL (List.replicate EL.length 1))) r.2.2 &&
  (List.range EL.length).all (fun i => (!(Nat.testBit r.2.1 (5 * i)) ||
      Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) 0) &&
    (!(Nat.testBit r.2.2 (5 * i)) || Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) (EL.getD i (0, 0)).1))))
theorem vrB_sound (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) (h : vrB M EL r = true) :
    VR M EL.length (fun i => (EL.getD i (0, 0)).1) r := by
  simp only [vrB, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, sprd_of _ _ h2, sprd_of _ _ h3, ?_, ?_⟩
  · intro i hi hb
    rcases (h4 i hi).1 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h
  · intro i hi hb
    rcases (h4 i hi).2 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h
def okS (Q PA LIM GD K : ℕ) (l : List Rec) : Bool :=
  Nat.ble l.length (K + 1) && (Nat.beq (coverN Q PA l) PA && chk LIM GD (0 + cntN l))
def startsN (Q PA LIM GD K : ℕ) (A0 : List Rec) : List (List Rec) :=
  A0.sublists.filter (okS Q PA LIM GD K)
theorem no_fwd (Q M PA Tg Tn n K : ℕ) (es κ0 : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (A0 : List Rec) (hn : A0.Nodup) (hv : ∀ w ∈ A0, VR M n es w)
    (h : (startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0).all
      (fun l => !goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K l 0) = true) :
    ¬ fwd M n (GG Tg Tn n) K A0.toFinset κ0 := by
  classical
  intro hf
  obtain ⟨S, hS, hl⟩ := fwd_lv K _ _ hf
  let l := A0.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext w
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hS hw)
  have hnd : l.Nodup := hn.filter _
  have hvl : ∀ w ∈ l, VR M n es w := fun w hw => hv w (List.mem_filter.mp hw).1
  have hl' : lv M n (GG Tg Tn n) K l.toFinset κ0 := hlS ▸ hl
  have hd0 : ∀ i < n, (fun _ => 0) i + κ0 i = κ0 i := fun i _ => by simp
  obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at o3
  have hmem : l ∈ startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0 := by
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩
    simp only [okS, Bool.and_eq_true]
    exact ⟨o1, o2, o3⟩
  have hg := go_complete Q M PA Tg Tn n es κ0 hes hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at hg
  have := List.all_eq_true.mp h l hmem
  rw [hg] at this
  exact absurd this (by decide)
open PEqualNP.CircuitLowerBounds
def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def rdN (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0
def actN (FU : ℕ) (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map (rdN w)).foldr Nat.land FU
  | .or => (g.inputs.map (rdN w)).foldr Nat.lor 0
  | .not => Nat.xor FU ((g.inputs.map (rdN w)).headD 0)
  | _ => 0
def stepN (FU : ℕ) (w : List ℕ) (g : Gate) : List ℕ := w ++ [actN FU w g]
def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | .and, [_, _] => true
  | .or, [_, _] => true
  | _, _ => false
def opv (w : List ℕ) (g : Gate) : ℕ × ℕ := (rdN w (g.inputs.getD 0 0), rdN w (g.inputs.getD 1 0))
def opl (FU : ℕ) : List Gate → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | g :: gs, w => (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)
def ncst (X u : ℕ) : Bool := !(Nat.beq (Nat.land u X) 0) && !(Nat.beq (Nat.land u X) X)
def nk (X : ℕ) (p : ℕ × ℕ) : Bool := ncst X p.1 && ncst X p.2
def LB (FU GOAL : ℕ) (cols : List ℕ) (X B : ℕ) : Prop :=
  ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) → rdN (gs.foldl (stepN FU) cols) o = GOAL →
    B ≤ (opl FU gs cols).countP (nk X)
def hm (M : ℕ) (A : Finset Rec) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ ∃ a ∈ A, x = a.1 ∨ x = Nat.xor M a.1
theorem hm_ins {M : ℕ} {A : Finset Rec} {x : ℕ} (y : Rec) (h : hm M A x) : hm M (insert y A) x := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, Finset.mem_insert_of_mem ha, h⟩)
theorem xx (M a : ℕ) : Nat.xor M (Nat.xor M a) = a := by
  rw [xor_eq, xor_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem hm_not {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) : hm M A (Nat.xor M x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · right; left; rw [xor_eq, Nat.xor_zero]
  · left; rw [xor_eq, Nat.xor_self]
  · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, Or.inl (xx M a.1)⟩)
theorem tbs {x M : ℕ} (h : Nat.land x M = x) (j : ℕ) : Nat.testBit x j = (Nat.testBit x j && Nat.testBit M j) := by
  conv => lhs; rw [← h]
  rw [land_eq, Nat.testBit_and]
theorem mask_land (u M : ℕ) : Nat.land (Nat.land u M) M = Nat.land u M := by
  rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]
theorem bits_eq {x y : ℕ} (h : ∀ j, Nat.testBit x j = Nat.testBit y j) : x = y := Nat.eq_of_testBit_eq h
theorem ncst_ff (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = false) : x = 0 ∨ x = M := by
  unfold ncst at h
  rw [hx] at h
  cases e1 : Nat.beq x 0
  · cases e2 : Nat.beq x M
    · rw [e1, e2] at h; exact absurd h (by decide)
    · exact Or.inr (Nat.eq_of_beq_eq_true e2)
  · exact Or.inl (Nat.eq_of_beq_eq_true e1)
theorem ncst_tt (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = true) : x ≠ 0 ∧ x ≠ M := by
  unfold ncst at h
  rw [hx] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  constructor
  · intro e; rw [e] at h; exact absurd h.1 (by decide)
  · intro e; rw [e, Nat.beq_refl] at h; exact absurd h.2 (by decide)
theorem ncst_mask (X M u : ℕ) (h : Nat.land X M = X) : ncst X (Nat.land u M) = ncst X u := by
  unfold ncst
  have : Nat.land (Nat.land u M) X = Nat.land u X := by
    apply bits_eq; intro j
    simp only [land_eq, Nat.testBit_and]
    rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit X j <;> cases Nat.testBit M j <;> rfl
  rw [this]
def pm (M x a : ℕ) : Prop := x = a ∨ x = Nat.xor M a
theorem hm_pm {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) (h0 : x ≠ 0) (h1 : x ≠ M) :
    ∃ a ∈ A, pm M x a.1 := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact absurd h h0
  · exact absurd h h1
  · exact ⟨a, ha, h⟩
theorem bin_val (M : ℕ) (isA : Bool) (x y a b : ℕ) (ha : Nat.land a M = a) (hb : Nat.land b M = b)
    (hx : pm M x a) (hy : pm M y b) :
    ∃ z ∈ [Nat.land a b, Nat.lor a b, Nat.land a (Nat.xor M b), Nat.land (Nat.xor M a) b],
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) z := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have keyb : ∀ j, Nat.testBit b j = (Nat.testBit b j && Nat.testBit M j) := tbs hb
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact ⟨_, by simp, Or.inl rfl⟩
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land (Nat.xor M a) b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a (Nat.xor M b), by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · refine ⟨Nat.lor a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
theorem bin_same (M : ℕ) (isA : Bool) (x y a : ℕ) (ha : Nat.land a M = a) (hx : pm M x a) (hy : pm M y a) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) a := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have e1 : Nat.lor a (Nat.xor M a) = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e2 : Nat.lor (Nat.xor M a) a = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e3 : Nat.land a (Nat.xor M a) = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e4 : Nat.land (Nat.xor M a) a = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA
  · exact Or.inr (Or.inr (Or.inl (Nat.or_self a)))
  · exact Or.inr (Or.inr (Or.inl (Nat.and_self a)))
  · exact Or.inr (Or.inl e1)
  · exact Or.inl e3
  · exact Or.inr (Or.inl e2)
  · exact Or.inl e4
  · exact Or.inr (Or.inr (Or.inr (Nat.or_self _)))
  · exact Or.inr (Or.inr (Or.inr (Nat.and_self _)))
theorem bin_const (M : ℕ) (isA : Bool) (x y : ℕ) (hx : Nat.land x M = x) (hy : Nat.land y M = y)
    (h : x = 0 ∨ x = M ∨ y = 0 ∨ y = M) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      cond isA (Nat.land x y) (Nat.lor x y) = x ∨ cond isA (Nat.land x y) (Nat.lor x y) = y := by
  have kx := tbs hx
  have ky := tbs hy
  rcases h with h | h | h | h <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · right; right; right; rw [h]; exact Nat.zero_or y
  · left; rw [h]; exact Nat.zero_and y
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; right; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; exact Nat.or_zero x
  · left; rw [h]; exact Nat.and_zero x
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
theorem fwd_mono_κ {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ κ' : ℕ → ℕ),
    fwd M n G k A κ → (∀ i < n, κ i ≤ κ' i) → fwd M n G k A κ' := by
  induction k with
  | zero => intro A κ κ' h _; exact h
  | succ k ih =>
    intro A κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · exact Or.inl (ih A κ κ' h hle)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi),
        ih _ _ _ h (fun i hi => Nat.sub_le_sub_right (hle i hi) _)⟩
theorem fwd_le {M n : ℕ} {G : Rec → Prop} {A : Finset Rec} {κ : ℕ → ℕ} {k : ℕ}
    (h : fwd M n G k A κ) {k' : ℕ} (hk : k ≤ k') : fwd M n G k' A κ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem ncst_of (E x : ℕ) (h : Nat.land x E = 0 ∨ Nat.land x E = E) : ncst E x = false := by
  unfold ncst
  rcases h with h | h <;> rw [h] <;> simp [Nat.beq_refl]
theorem beq_xor0 (E t : ℕ) : Nat.beq (Nat.xor E t) 0 = Nat.beq t E := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_zero] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_self]
theorem beq_xorE (E t : ℕ) : Nat.beq (Nat.xor E t) E = Nat.beq t 0 := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_self] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_zero]
theorem ncst_xor (E M a : ℕ) (h : Nat.land E M = E) : ncst E (Nat.xor M a) = ncst E a := by
  have e : Nat.land (Nat.xor M a) E = Nat.xor E (Nat.land a E) := by
    apply bits_eq; intro j
    simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
    rw [tbs h j]; cases Nat.testBit a j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
  unfold ncst
  rw [e, beq_xor0, beq_xorE, Bool.and_comm]
theorem hm_rd {M : ℕ} {A : Finset Rec} {w : List ℕ} (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (i : ℕ) :
    hm M A (Nat.land (rdN w i) M) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => left; simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)
theorem rd_sub {FU : ℕ} {w : List ℕ} (hw : ∀ u ∈ w, Nat.land u FU = u) (i : ℕ) :
    Nat.land (rdN w i) FU = rdN w i := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)
theorem mFU {M FU u : ℕ} (h : Nat.land M FU = M) : Nat.land (Nat.land u FU) M = Nat.land u M := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl
theorem land_distr (u v M : ℕ) : Nat.land (Nat.land u v) M = Nat.land (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl
theorem lor_distr (u v M : ℕ) : Nat.land (Nat.lor u v) M = Nat.lor (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl
theorem xor_distr (u FU M : ℕ) (h : Nat.land M FU = M) :
    Nat.land (Nat.xor FU u) M = Nat.xor M (Nat.land u M) := by
  apply bits_eq; intro j
  simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl
theorem gate_free (FU M : ℕ) (A : Finset Rec) (hFU : Nat.land M FU = M) (w : List ℕ)
    (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (g : Gate) (hg : legal g) (hb : isBin g = false) :
    hm M A (Nat.land (actN FU w g) M) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · right; left; show Nat.land FU M = M; rw [land_eq, Nat.and_comm]; exact hFU
    · left; show Nat.land 0 M = 0; simp [land_eq]
    · right; left; show Nat.land (Nat.xor FU 0) M = M
      rw [xor_eq, Nat.xor_zero, land_eq, Nat.and_comm]; exact hFU
  · rcases hop with rfl | rfl | rfl
    · show hm M A (Nat.land (Nat.land (rdN w i) FU) M)
      rw [mFU hFU]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.lor (rdN w i) 0) M)
      rw [lor_eq, Nat.or_zero]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · rcases hop with rfl | rfl | rfl
    · simp [isBin] at hb
    · simp [isBin] at hb
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · simp at hl
theorem gate_bin (FU M : ℕ) (hFU : Nat.land M FU = M) (w : List ℕ) (g : Gate) (hb : isBin g = true) :
    ∃ isA : Bool, Nat.land (actN FU w g) M =
      cond isA (Nat.land (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M))
        (Nat.lor (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M)) := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at hb
  · refine ⟨true, ?_⟩
    show Nat.land (Nat.land (rdN w i) (Nat.land (rdN w j) FU)) M = _
    rw [land_distr, mFU hFU]; rfl
  · refine ⟨false, ?_⟩
    show Nat.land (Nat.lor (rdN w i) (Nat.lor (rdN w j) 0)) M = _
    rw [lor_eq (rdN w j) 0, Nat.or_zero, lor_distr]; rfl
theorem ops3_val (M : ℕ) (a b : Rec) (z' : ℕ)
    (h : z' ∈ [Nat.land a.1 b.1, Nat.lor a.1 b.1, Nat.land a.1 (Nat.xor M b.1), Nat.land (Nat.xor M a.1) b.1]) :
    ∃ z ∈ ops3 M a b, z.1 = z' := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨rAnd a b, by simp [ops3], h.symm⟩
  · exact ⟨rOr a b, by simp [ops3], h.symm⟩
  · exact ⟨rAn M a b, by simp [ops3], h.symm⟩
  · exact ⟨rNa M a b, by simp [ops3], h.symm⟩
theorem hm_of_pm {M : ℕ} {A : Finset Rec} {x : ℕ} {a : Rec} (ha : a ∈ A) (h : pm M x a.1) : hm M A x :=
  Or.inr (Or.inr ⟨a, ha, h⟩)
theorem hm_stale {M : ℕ} {A : Finset Rec} {x : ℕ} {z : Rec} (hx : pm M x z.1) (hf : ¬ fresh M z A) : hm M A x := by
  unfold fresh at hf
  by_cases h0 : z.1 = 0
  · rcases hx with hx | hx
    · left; rw [hx, h0]
    · right; left; rw [hx, h0, xor_eq, Nat.xor_zero]
  by_cases h1 : z.1 = M
  · rcases hx with hx | hx
    · right; left; rw [hx, h1]
    · left; rw [hx, h1, xor_eq, Nat.xor_self]
  have : ∃ w ∈ A, ¬ (w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1) := by
    by_contra hn
    push_neg at hn
    exact hf ⟨h0, h1, hn⟩
  obtain ⟨w, hw, hn⟩ := this
  have hn' : w.1 = z.1 ∨ w.1 = Nat.xor M z.1 := by tauto
  right; right; refine ⟨w, hw, ?_⟩
  rcases hx with hx | hx <;> rcases hn' with hn' | hn'
  · left; rw [hx, hn']
  · right; rw [hx, hn', xx]
  · right; rw [hx, hn']
  · left; rw [hx, hn']
theorem kl_le (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i) (a b : Rec)
    (ha : VR M n es a) (hb : VR M n es b) (u v : ℕ) (hu : pm M (Nat.land u M) a.1) (hv : pm M (Nat.land v M) b.1)
    (i : ℕ) (hi : i < n) (hk : kl a b i = 1) : nk (es i) (u, v) = false := by
  unfold kl at hk
  have key : ∀ (x : ℕ) (r : Rec), VR M n es r → pm M (Nat.land x M) r.1 → dt i r = true → ncst (es i) x = false := by
    intro x r hr hx hd
    rw [← ncst_mask (es i) M x (hes i hi)]
    have hc := ncst_of _ _ (dt_sound M n es r hr i hi hd)
    rcases hx with hx | hx
    · rw [hx]; exact hc
    · rw [hx, ncst_xor _ _ _ (hes i hi)]; exact hc
  unfold nk
  cases hA : dt i a
  · cases hB : dt i b
    · rw [hA, hB] at hk; exact absurd hk (by decide)
    · simp [key v b hb hv hB]
  · simp [key u a ha hu hA]
theorem simM (FU M n : ℕ) (es : ℕ → ℕ) (Tg Tn GOAL : ℕ) (hFU : Nat.land M FU = M)
    (hes : ∀ i < n, Nat.land (es i) M = es i) (hT : Nat.land GOAL M = Tg) (hTn : Tn = Nat.xor M Tg)
    (hT0 : Tg ≠ 0) (hTM : Tg ≠ M) (hTe : ∀ i < n, ncst (es i) Tg = true ∧ ncst (es i) Tn = true) (o : ℕ) :
    ∀ (gs : List Gate), (∀ g ∈ gs, legal g) → ∀ (w : List ℕ) (A : Finset Rec), (∀ a ∈ A, VR M n es a) →
    (∀ u ∈ w, hm M A (Nat.land u M)) → rdN (gs.foldl (stepN FU) w) o = GOAL →
    fwd M n (GG Tg Tn n) ((opl FU gs w).countP (nk M)) A
      (fun i => (opl FU gs w).countP (fun p => nk M p && !nk (es i) p)) := by
  intro gs
  induction gs with
  | nil =>
    intro _ w A hA hw he
    change rdN w o = GOAL at he
    have h1 := hm_rd hw o
    rw [he, hT] at h1
    obtain ⟨a, ha, hpa⟩ := hm_pm h1 hT0 hTM
    have hv : a.1 = Tg ∨ a.1 = Tn := by
      rcases hpa with h | h
      · exact Or.inl h.symm
      · right; rw [hTn, h, xx]
    refine ⟨a, ha, hv, ?_⟩
    intro i hi
    cases hd : dt i a
    · rfl
    · have hc := ncst_of _ _ (dt_sound M n es a (hA a ha) i hi hd)
      rcases hv with hv | hv <;> rw [hv] at hc
      · rw [(hTe i hi).1] at hc; exact absurd hc (by decide)
      · rw [(hTe i hi).2] at hc; exact absurd hc (by decide)
  | cons g gs ih =>
    intro hgs w A hA hw he
    have hg := hgs g (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    have hfold : (g :: gs).foldl (stepN FU) w = gs.foldl (stepN FU) (stepN FU w g) := rfl
    rw [hfold] at he
    have hext : ∀ (B : Finset Rec), (∀ u ∈ w, hm M B (Nat.land u M)) → hm M B (Nat.land (actN FU w g) M) →
        ∀ u ∈ stepN FU w g, hm M B (Nat.land u M) := by
      intro B h1 h2 u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact h1 u hu
      · rw [List.mem_singleton.mp hu]; exact h2
    have hopl : opl FU (g :: gs) w = (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g) := rfl
    rw [hopl]
    cases hb : isBin g
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      exact ih' _ A hA (hext A hw (gate_free FU M A hFU w hw g hg hb)) he
    · simp only [if_true, List.singleton_append, List.countP_cons]
      obtain ⟨isA, hy⟩ := gate_bin FU M hFU w g hb
      set u := (opv w g).1
      set v := (opv w g).2
      have hu : hm M A (Nat.land u M) := hm_rd hw _
      have hv : hm M A (Nat.land v M) := hm_rd hw _
      have hsubA : ∀ a ∈ A, Nat.land a.1 M = a.1 := fun a ha => (hA a ha).1
      have hum : Nat.land (Nat.land u M) M = Nat.land u M := mask_land u M
      have hvm : Nat.land (Nat.land v M) M = Nat.land v M := mask_land v M
      have free : hm M A (Nat.land (actN FU w g) M) →
          fwd M n (GG Tg Tn n) ((opl FU gs (stepN FU w g)).countP (nk M) + if nk M (opv w g) = true then 1 else 0) A
            (fun i => (opl FU gs (stepN FU w g)).countP (fun p => nk M p && !nk (es i) p) +
              if (nk M (opv w g) && !nk (es i) (opv w g)) = true then 1 else 0) := by
        intro hy'
        have h := ih' _ A hA (hext A hw hy') he
        exact fwd_le (fwd_mono_κ _ _ _ _ h (fun i _ => Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      cases hnk : nk M (opv w g)
      · rw [hnk] at free
        apply free
        rw [hy]
        have hc : Nat.land u M = 0 ∨ Nat.land u M = M ∨ Nat.land v M = 0 ∨ Nat.land v M = M := by
          unfold nk at hnk
          cases h1 : ncst M u
          · rw [← ncst_mask M M u (by rw [land_eq, Nat.and_self])] at h1
            rcases ncst_ff M _ hum h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rw [h1, Bool.true_and] at hnk
            rw [← ncst_mask M M v (by rw [land_eq, Nat.and_self])] at hnk
            rcases ncst_ff M _ hvm hnk with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rcases bin_const M isA _ _ hum hvm hc with h | h | h | h <;> rw [h]
        · left; rfl
        · right; left; rfl
        · exact hu
        · exact hv
      · rw [hnk] at free
        have hnu : ncst M (Nat.land u M) = true := by
          unfold nk at hnk; rw [ncst_mask M M u (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.1
        have hnv : ncst M (Nat.land v M) = true := by
          unfold nk at hnk; rw [ncst_mask M M v (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.2
        obtain ⟨hu0, hu1⟩ := ncst_tt M _ hum hnu
        obtain ⟨hv0, hv1⟩ := ncst_tt M _ hvm hnv
        obtain ⟨a, ha, hpa⟩ := hm_pm hu hu0 hu1
        obtain ⟨b, hb', hpb⟩ := hm_pm hv hv0 hv1
        by_cases hab : a = b
        · subst hab
          apply free
          rw [hy]
          rcases bin_same M isA _ _ _ (hsubA a ha) hpa hpb with h | h | h
          · left; exact h
          · right; left; exact h
          · exact hm_of_pm ha h
        · obtain ⟨z', hz'm, hz'⟩ := bin_val M isA _ _ _ _ (hsubA a ha) (hsubA b hb') hpa hpb
          obtain ⟨z, hz, hzv⟩ := ops3_val M a b z' hz'm
          rw [← hzv] at hz'
          rw [← hy] at hz'
          by_cases hf : fresh M z A
          · have hVz := VR_ops M n es hes a b (hA a ha) (hA b hb') z hz
            have hA' : ∀ x ∈ insert z A, VR M n es x := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hVz
              · exact hA x hx
            have hw' : ∀ u ∈ stepN FU w g, hm M (insert z A) (Nat.land u M) :=
              hext _ (fun u hu => hm_ins z (hw u hu)) (hm_of_pm (Finset.mem_insert_self z A) hz')
            have h := ih' _ _ hA' hw' he
            simp only [if_true]
            have hkle : ∀ i < n, kl a b i ≤ (if (true && !nk (es i) (opv w g)) = true then 1 else 0) := by
              intro i hi
              have hk01 : kl a b i = 0 ∨ kl a b i = 1 := by unfold kl; cases (dt i a || dt i b) <;> simp
              rcases hk01 with hk | hk
              · rw [hk]; exact Nat.zero_le _
              · have := kl_le M n es hes a b (hA a ha) (hA b hb') u v hpa hpb i hi hk
                have hp : (u, v) = opv w g := rfl
                rw [hp] at this
                rw [hk]; simp [this]
            refine Or.inr ⟨a, ha, b, hb', hab, z, hz, hf, fun i hi => (hkle i hi).trans (Nat.le_add_left _ _), ?_⟩
            refine fwd_mono_κ _ _ _ _ h ?_
            intro i hi
            have := hkle i hi
            dsimp only
            omega
          · apply free
            exact hm_stale hz' hf
def LBall (FU GOAL : ℕ) (cols : List ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | e :: l => LB FU GOAL cols e.1 e.2 ∧ LBall FU GOAL cols l
theorem LBall_get (FU GOAL : ℕ) (cols : List ℕ) : ∀ (EL : List (ℕ × ℕ)), LBall FU GOAL cols EL →
    ∀ i < EL.length, LB FU GOAL cols (EL.getD i (0, 0)).1 (EL.getD i (0, 0)).2
  | [], _, i, hi => by simp at hi
  | e :: l, h, i, hi => by
    rcases i with _ | i
    · exact h.1
    · exact LBall_get FU GOAL cols l h.2 i (by simpa using hi)
theorem LB_zero (FU GOAL : ℕ) (cols : List ℕ) (X : ℕ) : LB FU GOAL cols X 0 :=
  fun _ _ _ _ => Nat.zero_le _
theorem ncst_sub (E M u : ℕ) (hE : Nat.land E M = E) (h : ncst E u = true) : ncst M u = true := by
  cases hm : ncst M u
  · have : Nat.land u M = 0 ∨ Nat.land u M = M := by
      unfold ncst at hm
      cases e1 : Nat.beq (Nat.land u M) 0
      · cases e2 : Nat.beq (Nat.land u M) M
        · rw [e1, e2] at hm; exact absurd hm (by decide)
        · exact Or.inr (Nat.eq_of_beq_eq_true e2)
      · exact Or.inl (Nat.eq_of_beq_eq_true e1)
    have e : Nat.land u E = Nat.land (Nat.land u M) E := by
      apply bits_eq; intro j
      simp only [land_eq, Nat.testBit_and]
      rw [tbs hE j]; cases Nat.testBit u j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
    have : ncst E u = false := by
      apply ncst_of
      rw [e]
      rcases this with h0 | h0 <;> rw [h0]
      · left; simp [land_eq]
      · right; rw [land_eq, Nat.and_comm]; exact hE
    rw [this] at h; exact absurd h (by decide)
  · rfl
theorem LB_inh (FU GOAL : ℕ) (cols : List ℕ) (E M B : ℕ) (hE : Nat.land E M = E)
    (h : LB FU GOAL cols E B) : LB FU GOAL cols M B := by
  intro gs o hg he
  refine (h gs o hg he).trans (List.countP_mono_left ?_)
  intro p _ hp
  unfold nk at hp ⊢
  simp only [Bool.and_eq_true] at hp ⊢
  exact ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩
theorem countP_split (E M : ℕ) (hE : Nat.land E M = E) (L : List (ℕ × ℕ)) :
    L.countP (fun p => nk M p && !nk E p) + L.countP (nk E) ≤ L.countP (nk M) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.countP_cons]
    have h : nk E p = true → nk M p = true := by
      unfold nk; simp only [Bool.and_eq_true]
      exact fun hp => ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩
    cases h1 : nk E p <;> cases h2 : nk M p <;> simp only [h1, h2, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and] at h ⊢ <;> simp at h ⊢ <;> omega
def hmB (M : ℕ) (A0 : List Rec) (x : ℕ) : Bool :=
  Nat.beq x 0 || (Nat.beq x M || A0.any (fun a => Nat.beq x a.1 || Nat.beq x (Nat.xor M a.1)))
theorem hmB_sound (M : ℕ) (A0 : List Rec) (x : ℕ) (h : hmB M A0 x = true) : hm M A0.toFinset x := by
  simp only [hmB, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at h
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, List.mem_toFinset.mpr ha, h⟩)
def datOK (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ)) (A0 : List Rec) : Bool :=
  Nat.beq (Nat.land M FU) M &&
  (EL.all (fun e => Nat.beq (Nat.land e.1 M) e.1 && (Nat.ble (K - e.2) 15 && (ncst e.1 Tg && ncst e.1 Tn))) &&
  (Nat.beq (Nat.land PA M) PA && (Nat.beq (Nat.land (Nat.shiftLeft PA Q) M) (Nat.shiftLeft PA Q) &&
  (Nat.beq (sepN Q PA Tg) PA && (Nat.beq (sepN Q PA Tn) PA &&
  (Nat.beq (Nat.land GOAL M) Tg && (Nat.beq Tn (Nat.xor M Tg) && (!(Nat.beq Tg 0) && (!(Nat.beq Tg M) &&
  (Nat.beq LIM (pkL (EL.map (fun e => K - e.2 + 16))) && (Nat.beq GD (pkL (EL.map (fun _ => 16))) &&
  (A0.all (vrB M EL) && cols.all (fun u => hmB M A0 (Nat.land u M))))))))))))))
theorem nbeq {x y : ℕ} (h : (!(Nat.beq x y)) = true) : x ≠ y := by
  intro e; rw [e, Nat.beq_refl] at h; exact absurd h (by decide)
theorem getD_mem {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
theorem entry (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ))
    (A0 : List Rec) (hsub : LBall FU GOAL cols EL)
    (hd : datOK FU GOAL cols Q M PA Tg Tn LIM GD K EL A0 = true) (hnd : A0.Nodup)
    (hs : (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true) :
    LB FU GOAL cols M (K + 1) := by
  intro gs o hg he
  by_contra hlt
  have hle : (opl FU gs cols).countP (nk M) ≤ K := by omega
  simp only [datOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hd
  obtain ⟨hFU, hEL, hPA1, hPA2, hTg, hTn, hT, hTn', hT0, hTM, hLIM, hGD, hA0, hcols⟩ := hd
  set n := EL.length
  set es : ℕ → ℕ := fun i => (EL.getD i (0, 0)).1
  set B : ℕ → ℕ := fun i => (EL.getD i (0, 0)).2
  have hEi : ∀ i < n, Nat.land (es i) M = es i ∧ K - B i ≤ 15 ∧ ncst (es i) Tg = true ∧ ncst (es i) Tn = true := by
    intro i hi
    have := hEL _ (getD_mem EL (0, 0) i hi)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hes : ∀ i < n, Nat.land (es i) M = es i := fun i hi => (hEi i hi).1
  have hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true := by
    intro p hp
    constructor
    · have := congrArg (fun t => Nat.testBit t p) hPA1
      simp only [land_eq, Nat.testBit_and, hp, Bool.true_and] at this; exact this
    · have := congrArg (fun t => Nat.testBit t (p + Q)) hPA2
      simp only [land_eq, Nat.shiftLeft_eq', Nat.testBit_and] at this
      have e : Nat.testBit (Nat.shiftLeft PA Q) (p + Q) = true := by
        rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft]; simp [hp]
      rw [Nat.shiftLeft_eq'] at e
      rw [e, Bool.true_and] at this; exact this
  have hv : ∀ w ∈ A0, VR M n es w := fun w hw => vrB_sound M EL w (hA0 w hw)
  have hw : ∀ u ∈ cols, hm M A0.toFinset (Nat.land u M) := fun u hu => hmB_sound M A0 _ (hcols u hu)
  have hsim := simM FU M n es Tg Tn GOAL hFU hes hT hTn' (nbeq hT0) (nbeq hTM)
    (fun i hi => ⟨(hEi i hi).2.2.1, (hEi i hi).2.2.2⟩) o gs hg cols A0.toFinset
    (fun a ha => hv a (List.mem_toFinset.mp ha)) hw he
  have hf : fwd M n (GG Tg Tn n) K A0.toFinset (fun i => K - B i) := by
    refine fwd_le (fwd_mono_κ _ _ _ _ hsim ?_) hle
    intro i hi
    have h1 := countP_split (es i) M (hes i hi) (opl FU gs cols)
    have h2 := LBall_get FU GOAL cols EL hsub i hi gs o hg he
    show _ ≤ K - B i
    have h3 : B i ≤ (opl FU gs cols).countP (nk (es i)) := h2
    omega
  have hLIM' : LIM = pk n (fun i => (K - B i) + 16) := by
    rw [hLIM, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp only [B]
    rw [List.getD_eq_getElem _ _ hi]
  have hGD' : GD = pk n (fun _ => 16) := by
    rw [hGD, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rw [hLIM', hGD'] at hs
  exact no_fwd Q M PA Tg Tn n K es (fun i => K - B i) hes hPA hTg hTn (fun i hi => (hEi i hi).2.1)
    A0 hnd hv hs hf
open PEqualNP.MetaComplexity
def bin (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
theorem isBin_bin (g : Gate) (h : isBin g = true) : bin g = true := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at h <;> rfl
theorem opl_le (FU : ℕ) (p : ℕ × ℕ → Bool) : ∀ (gs : List Gate) (w : List ℕ),
    (opl FU gs w).countP p ≤ (gs.filter bin).length
  | [], _ => by simp [opl]
  | g :: gs, w => by
    have ih := opl_le FU p gs (stepN FU w g)
    show ((if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)).countP p ≤ _
    rw [List.countP_append, List.filter_cons]
    cases hb : isBin g
    · rw [if_neg (by decide), List.countP_nil, Nat.zero_add]
      split
      · simp only [List.length_cons]; omega
      · exact ih
    · rw [if_pos rfl, if_pos (isBin_bin g hb), List.length_cons]
      have : ([opv w g]).countP p ≤ 1 := by
        rw [List.countP_cons, List.countP_nil]; split <;> simp
      omega
def bk (k : ℕ) (z : ℕ) : Bool := Nat.testBit z k
theorem rd_bit (w : List ℕ) (i k : ℕ) : (w.map (bk k)).getD i false = bk k (rdN w i) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [bk]
theorem foldr_and_bit (FU : ℕ) (l : List ℕ) (k : ℕ) (hk : Nat.testBit FU k = true) :
    bk k (l.foldr Nat.land FU) = (l.map (bk k)).all id := by
  induction l with
  | nil => exact hk
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.all_cons, ← ih]
    simp [bk, land_eq]
theorem foldr_or_bit (l : List ℕ) (k : ℕ) : bk k (l.foldr Nat.lor 0) = (l.map (bk k)).any id := by
  induction l with
  | nil => simp [bk]
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.any_cons, ← ih]
    simp [bk, lor_eq]
theorem act_bit (FU : ℕ) (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    g.op.eval (g.inputs.map fun i => (w.map (bk k)).getD i false) = bk k (actN FU w g) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only at hop
  simp only [rd_bit]
  rcases hop with rfl | rfl | rfl
  · simp only [GateOp.eval, actN, foldr_and_bit FU _ k hk, List.map_map]; rfl
  · simp only [GateOp.eval, actN, foldr_or_bit, List.map_map]; rfl
  · simp only [GateOp.eval, actN]
    cases ins with
    | nil => simp [bk, xor_eq, Nat.testBit_xor, hk]
    | cons i t => simp [bk, xor_eq, Nat.testBit_xor, hk]
theorem fold_bit (FU : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    ∀ w : List ℕ, gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)])
      (w.map (bk k)) = (gs.foldl (stepN FU) w).map (bk k) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons]
    rw [← ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (stepN FU w g)]
    congr 1
    simp only [stepN, List.map_append, List.map_cons, List.map_nil]
    rw [act_bit FU w g (hg g (List.mem_cons_self ..)) k hk]
theorem act_sub (FU : ℕ) (w : List ℕ) (hw : ∀ u ∈ w, Nat.land u FU = u) (g : Gate) :
    Nat.land (actN FU w g) FU = actN FU w g := by
  have hs : ∀ x, Nat.land x FU = x ↔ ∀ j, Nat.testBit x j = true → Nat.testBit FU j = true := by
    intro x; constructor
    · intro h j hj; rw [tbs h j] at hj; simp only [Bool.and_eq_true] at hj; exact hj.2
    · intro h; apply bits_eq; intro j; rw [land_eq, Nat.testBit_and]
      cases e : Nat.testBit x j
      · rfl
      · rw [h j e]; rfl
  have hrd : ∀ i, ∀ j, Nat.testBit (rdN w i) j = true → Nat.testBit FU j = true :=
    fun i => (hs _).mp (rd_sub hw i)
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.land FU) FU = (ins.map (rdN w)).foldr Nat.land FU
    rw [hs]
    intro j hj
    induction ins with
    | nil => exact hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ih hj.2
  | or =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.lor 0) FU = (ins.map (rdN w)).foldr Nat.lor 0
    rw [hs]
    intro j hj
    induction ins with
    | nil => simp at hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hrd i j h
      · exact ih h
  | not =>
    show Nat.land (Nat.xor FU ((ins.map (rdN w)).headD 0)) FU = Nat.xor FU ((ins.map (rdN w)).headD 0)
    rw [hs]
    intro j hj
    simp only [xor_eq, Nat.testBit_xor] at hj
    cases e : Nat.testBit FU j
    · rw [e] at hj
      simp only [Bool.false_bne] at hj
      exfalso
      cases ins with
      | nil => simp at hj
      | cons i t => simp only [List.map_cons, List.headD_cons] at hj; rw [hrd i j hj] at e; exact absurd e (by decide)
    · rfl
  | mod m => show Nat.land 0 FU = 0; simp [land_eq]
  | maj => show Nat.land 0 FU = 0; simp [land_eq]
theorem fold_sub (FU : ℕ) (gs : List Gate) : ∀ w : List ℕ, (∀ u ∈ w, Nat.land u FU = u) →
    ∀ u ∈ gs.foldl (stepN FU) w, Nat.land u FU = u := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact act_sub FU w hw g
def pt (cols : List ℕ) (k : ℕ) : Fin 7 → Bool := fun i => Nat.testBit (cols.getD i.val 0) k
theorem lowerN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    m ≤ (gs.filter bin).length := by
  have hcs' : ∀ u ∈ cols, Nat.land u FU = u := by
    intro u hu
    have := List.all_eq_true.mp hcs u hu
    exact Nat.eq_of_beq_eq_true this
  have hout : rdN (gs.foldl (stepN FU) cols) o = GOAL := by
    apply bits_eq
    intro k
    by_cases hk : k < Q2
    · have hk' : Nat.testBit FU k = true := by rw [hFU]; simp [hk]
      have e1 : List.ofFn (pt cols k) = cols.map (bk k) := by
        apply List.ext_getElem
        · simp [h7]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_map, pt, bk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
          rfl
      have e2 := he (pt cols k)
      rw [e1] at e2
      unfold Circuit.eval Circuit.wires at e2
      simp only at e2
      rw [fold_bit FU gs hg k hk' cols, rd_bit] at e2
      rw [← hs k hk]
      exact e2
    · have hk' : Nat.testBit FU k = false := by rw [hFU]; simp [hk]
      have h1 := rd_sub (fold_sub FU gs cols hcs') o
      rw [← h1, ← hG, land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, hk']
      simp
  have := hroot gs o hg hout
  exact this.trans (opl_le FU _ gs cols)
theorem lowerVal7_mono (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (s : ℕ) (h : HasCircuitSize 7 target s) : m ≤ s := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  have hb := lowerN FU GOAL Q2 m cols target hFU h7 hs hcs hG hroot gs o hg computes
  have hle : (gs.filter bin).length ≤ gs.length := List.length_filter_le bin gs
  change gs.length ≤ s at size
  omega
theorem lowerVal7_nonmono (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU (m - 1))
    (hmust : ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) →
      (∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) → ∃ g ∈ gs, g.op = GateOp.not)
    (s : ℕ) (h : HasCircuitSize 7 target s) : m ≤ s := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  obtain ⟨g, hmem, hop⟩ := hmust gs o hg computes
  have hlt : (gs.filter bin).length < gs.length :=
    (List.length_filter_lt_length_iff_exists (p := bin)).mpr ⟨g, hmem, by simp [bin, hop]⟩
  have hb := lowerN FU GOAL Q2 (m - 1) cols target hFU h7 hs hcs hG hroot gs o hg computes
  change gs.length ≤ s at size
  omega
def Below (x y : List Bool) : Prop := List.Forall₂ (fun a b => a = true → b = true) x y

theorem readBelow {x y : List Bool} (h : Below x y) (i : Nat) :
    x.getD i false = true → y.getD i false = true := by
  unfold Below at h
  induction h generalizing i with
  | nil => simp
  | cons hh ht ih => cases i with
    | zero => exact hh
    | succ i => exact ih i

def gateResult (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

theorem gateBelow {x y : List Bool} (h : Below x y) (g : Gate)
    (op : g.op = .and ∨ g.op = .or) : gateResult x g = true → gateResult y g = true := by
  unfold gateResult
  rcases op with op | op
  · rw [op]
    intro hx
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact readBelow h i (List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · rw [op]
    intro hx
    obtain ⟨b, hb, ht⟩ := List.any_eq_true.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, readBelow h i ht⟩

theorem belowPush {x y : List Bool} {a b : Bool} (h : Below x y)
    (hv : a = true → b = true) : Below (x ++ [a]) (y ++ [b]) := by
  unfold Below at h ⊢
  induction h with
  | nil => exact .cons hv .nil
  | cons hh ht ih => exact .cons hh ih

theorem wiresBelow (gs : List Gate) (fit : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (x y : List Bool) (h : Below x y) :
    Below (gs.foldl (fun w g => w ++ [gateResult w g]) x)
      (gs.foldl (fun w g => w ++ [gateResult w g]) y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun k hk => fit k (List.mem_cons_of_mem _ hk)) _ _
      (belowPush h (gateBelow h g (fit g List.mem_cons_self)))
theorem LB_weak (FU GOAL : ℕ) (cols : List ℕ) (X B B' : ℕ) (hb : B ≤ B') (h : LB FU GOAL cols X B') :
    LB FU GOAL cols X B := fun gs o hg he => hb.trans (h gs o hg he)
theorem fu_bits (Q2 : ℕ) : ∀ k, Nat.testBit (2 ^ Q2 - 1) k = decide (k < Q2) :=
  fun k => Nat.testBit_two_pow_sub_one Q2 k
theorem goN_succ_false (Q M PA Tg Tn LIM GD k : ℕ) (l : List Rec) (ks : ℕ) (h1 : finN Tg Tn l = false)
    (h2 : (kidsN Q M PA LIM GD k l ks).all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    goN Q M PA Tg Tn LIM GD (k + 1) l ks = false := by
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
  simp only [goN, h1, Bool.false_or]
  rw [List.any_eq_false]
  intro c hc
  simp [h2 c hc]
theorem downN (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ))
    (h1 : X.all (fun c => !finN Tg Tn c.1) = true)
    (h2 : (X.flatMap (fun c => kidsN Q M PA LIM GD k c.1 c.2)).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  rw [List.all_eq_true] at h1 ⊢
  intro c hc
  rw [List.all_flatMap, List.all_eq_true] at h2
  have := goN_succ_false Q M PA Tg Tn LIM GD k c.1 c.2 (by simpa using h1 c hc) (h2 c hc)
  simp [this]
theorem all_step {α : Type} (X : List α) (p : α → Bool) (a c : ℕ)
    (h1 : ((X.drop a).take c).all p = true) (h2 : (X.drop (a + c)).all p = true) :
    (X.drop a).all p = true := by
  rw [← List.take_append_drop c (X.drop a), List.all_append, h1, List.drop_drop, h2]
  rfl
theorem starts_of (Q M PA Tg Tn LIM GD K : ℕ) (A0 : List Rec)
    (h : ((startsN Q PA LIM GD K A0).map (fun l => (l, 0))).all
      (fun c => !goN Q M PA Tg Tn LIM GD K c.1 c.2) = true) :
    (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true := by
  rw [List.all_map] at h
  exact h
theorem seg1 {α : Type} (X : List α) (p : α → Bool) (j : ℕ) (d : α) (h : p (X.getD j d) = true) :
    ((X.drop j).take 1).all p = true := by
  induction X generalizing j with
  | nil => simp
  | cons x X ih =>
    rcases j with _ | j
    · simpa using h
    · exact ih j (by simpa using h)
theorem split1 (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ)) (j : ℕ)
    (h1 : finN Tg Tn (X.getD j ([], 0)).1 = false)
    (h2 : (kidsN Q M PA LIM GD k (X.getD j ([], 0)).1 (X.getD j ([], 0)).2).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    ((X.drop j).take 1).all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  apply seg1 X _ j ([], 0)
  rw [goN_succ_false Q M PA Tg Tn LIM GD k _ _ h1 h2]
  rfl
def keepF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      (chk LIM GD (ks + (cvr z + cr)) && (frN M z S && g (z :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + cr))) && (frN M z S && g (z :: a :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr b + cr))) && (frN M z S && g (z :: b :: r) ks)))) ||
  (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))) && (frN M z S && g (z :: a :: b :: r) ks))))))
def pairF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  keepF g Q M PA LIM GD k r.length S a b (rAnd a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rOr a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rAn M a b) r c0 cr ks ||
   keepF g Q M PA LIM GD k r.length S a b (rNa M a b) r c0 cr ks))
def pairsF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    List (Rec × Rec × List Rec) → Bool
  | [] => false
  | q :: qs => pairF g Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
      (ks + Nat.lor (cvr q.1) (cvr q.2.1)) || pairsF g Q M PA LIM GD k S ks qs
def goF (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || pairsF (goF Q M PA Tg Tn LIM GD k) Q M PA LIM GD k l ks (duo l)
theorem cond_any {α : Type} (c : Bool) (x : α) (f : α → Bool) : (cond c [x] ([] : List α)).any f = (c && f x) := by
  cases c <;> simp
theorem keepF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec)
    (c0 cr ks : ℕ) :
    keepF g Q M PA LIM GD k n S a b z r c0 cr ks =
      (cond (frN M z S) (keepN Q PA LIM GD k n a b z r c0 cr ks) []).any (fun c => g c.1 c.2) := by
  cases hf : frN M z S
  · simp [keepF, hf]
  · simp only [Bool.cond_true, keepN, List.any_append, cond_any, keepF, hf, Bool.true_and, Bool.and_assoc]
theorem pairsF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    ∀ D : List (Rec × Rec × List Rec), pairsF g Q M PA LIM GD k S ks D =
      (D.flatMap (fun q => optsN Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
        (ks + Nat.lor (cvr q.1) (cvr q.2.1)))).any (fun c => g c.1 c.2) := by
  intro D
  induction D with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.any_append, ← ih]
    simp only [pairsF, pairF, optsN, ops3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.any_append, keepF_eq]
theorem goF_eq (Q M PA Tg Tn LIM GD : ℕ) (k : ℕ) :
    ∀ l ks, goF Q M PA Tg Tn LIM GD k l ks = goN Q M PA Tg Tn LIM GD k l ks := by
  induction k with
  | zero => intro l ks; rfl
  | succ k ih =>
    intro l ks
    have e : goF Q M PA Tg Tn LIM GD k = goN Q M PA Tg Tn LIM GD k := by funext l ks; exact ih l ks
    simp only [goF, goN, e]
    rw [pairsF_eq]
    rfl
theorem allF {X : List (List Rec × ℕ)} (Q M PA Tg Tn LIM GD k : ℕ)
    (h : X.all (fun c => !goF Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true := by
  simpa [goF_eq] using h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Q : ℕ := 96
def Q2 : ℕ := 192
def FU : ℕ := 2 ^ Q2 - 1
def GOAL : ℕ := 0xffffffffffffffffffffffff
def M_2116 : ℕ := 0x800080040020800800000400800080040020000a00000080
def M_2125 : ℕ := 0xc000800c0824801a20008c00c000800c0024001a00000880
def M_2008 : ℕ := 0x800080000000800900001400800000000000800300001680
def M_2017 : ℕ := 0xc00080080810800b20009e408000000008008003200056c1
def M_1774 : ℕ := 0x400000000810000a00008e00800000000800000200005680
def M_1936 : ℕ := 0x400000000810000a00008e00c00100100830001a00005e80
def M_2179 : ℕ := 0xc401c01c0834801b20009e40c401c01c0834801b20005ec1
def M_1289 : ℕ := 0xc9009009880088423820c1838000000088008843340040c1
def M_2009 : ℕ := 0x8000900080008809442014a88000000080008843140016ac
def M_2018 : ℕ := 0xc90090098811884b7c20dfff8000000088008843340056ed
def M_2153 : ℕ := 0x5816812001100411c00526705816812881188413400566d
def M_2117 : ℕ := 0x80009004c022880840200488800090044022000a40000080
def M_1208 : ℕ := 0x48000000880000420820c180c80000008800004200004080
def M_2180 : ℕ := 0xcd81f81fc837c85bfc20dfffcd81f81fc837c85bf4005efd
def M_2020 : ℕ := 0x102002001080148003d00000100000000080048002d08000
def M_1780 : ℕ := 0x400000001810100a01c08e00900000000800000202c0d680
def M_2023 : ℕ := 0xd02082081890948b23d09e40900000000880848322d0d6c1
def M_1277 : ℕ := 0x5b000249080000c63800c10312000000080000842810e143
def M_1295 : ℕ := 0xdb249249888888c63820c1839200000088888ce73c30e1c3
def M_1781 : ℕ := 0x480000009911114a49e7cf9c92000000880000420aebd7ac
def M_2010 : ℕ := 0x4000000080120000a00000000000000080020002b0000
def M_2013 : ℕ := 0x4100080080920442a00a80000000080080860142b002c
def M_2015 : ℕ := 0x8024900080889d2946aa14a88000000080888c6316eb16ac
def M_1997 : ℕ := 0x1000000111104611e5972670000000088888ce53edb766f
def M_1970 : ℕ := 0xda2492498888998e61a68d98920000000000000200208180
def M_2024 : ℕ := 0xdb24924999999def7fffffff9200000088888ce73efbf7ef
def M_2109 : ℕ := 0x20000400040020400040000020000400040020000040100
def M_2163 : ℕ := 0x20200c00140020400052000020200c00140020408042102
def M_2112 : ℕ := 0xa00004100404204800401100a0000410040420080040110
def M_2168 : ℕ := 0x5b124edb1d5562d6b955eb575b124edb1d556294a914e953
def M_1457 : ℕ := 0xdb249249888888c63820c183ffb6db6dcccccce73c30e1c3
def M_2019 : ℕ := 0x204004001080124000f20000200000000080024082b2102
def M_2118 : ℕ := 0x400200208010000020000000400200200010000200000
def M_2172 : ℕ := 0x200c002002080120000a0000200c002002080120002b0000
def M_2181 : ℕ := 0x220e00e003480324000f2000220e00e003480324082f2102
def M_2184 : ℕ := 0x2b8e38e3c34b4b64dc2f61bf2b8e38e3c34b4b64dc2f213e
def M_2121 : ℕ := 0x41020c20a090040220088000410204202010040200000
def M_2123 : ℕ := 0x80249124e2aa990840a20488802491246222110a40200080
def M_2177 : ℕ := 0xa4edb124e2aa9d2946aa14a8a4edb124e2aa9d6b56eb16ac
def M_2131 : ℕ := 0xd020830c2ca4b09a21808c00d020830c2424301a01008880
def M_2132 : ℕ := 0xda24936deeeefb9ee1a68d98da24936d6666731ac1248990
def M_1942 : ℕ := 0x400000001810100a01c08e00d04104103830301a03c0de80
def M_1943 : ℕ := 0x480000009911114a49e7cf9cda492492bb33335acbefdfbc
def M_2110 : ℕ := 0x100002000400208001000000100002000400200001008000
def M_2182 : ℕ := 0x107007003480348003d00000107007003480348003d08000
def M_2159 : ℕ := 0x25db6c92111104611e59726725db6c9299998ce53edb766f
def M_1214 : ℕ := 0x48000000880000420820c180da000000880000420820c180
def cols : List ℕ := [0xd471c71c3cb4b49b23d09e40d471c71c3cb4b49b23d0dec1, 0x327e07e037c837a403df2000327e07e037c837a40bffa102, 0xa4edb124e2aa9d2946aa14a8a4edb124e2aa9d6b56eb16ac, 0x25db6c92111104611e59726725db6c9299998ce53edb766f, 0x24db6db666666210800000006dffffff77777318c1040810, 0x480000009911114a49e7cf9cda492492bb33335acbefdfbc, 0xdb249249888888c63820c183ffb6db6dcccccce73c30e1c3]
def target (x : Fin 7 → Bool) : Bool :=
  (340282345133193762614395529949414948864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_2116 : ℕ := 0x800080040020000800000000
def Tg_2116 : ℕ := 0x800080040020000a00000080
def Tn_2116 : ℕ := 0x800080040020800800000400000000000000000000000000
def LIM_2116 : ℕ := 0
def GD_2116 : ℕ := 0
def EL_2116 : List (ℕ × ℕ) := []
def A_2116 : List Rec := [(0x40020000000000000000080040020000800000000, 0, 0), (0x800000400800000000020000a00000080, 0, 0), (0x800080000000800000000000800080040000000200000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2116 : datOK FU GOAL cols Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 EL_2116 A_2116 = true := by
  decide +kernel
theorem n_2116 : A_2116.Nodup := by
  decide +kernel
def X_2116 : List (List Rec × ℕ) := (startsN Q PA_2116 LIM_2116 GD_2116 3 A_2116).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2116_0 : (X_2116.drop 0).all (fun c => !goN Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 c.1 c.2) = true :=
  allF Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 (by decide +kernel)
theorem s_2116 : (startsN Q PA_2116 LIM_2116 GD_2116 3 A_2116).all (fun l => !goN Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 l 0) = true :=
  starts_of Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 A_2116 R_2116_0
theorem e2116 : LB FU GOAL cols M_2116 4 :=
  entry FU GOAL cols Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 EL_2116 A_2116 trivial d_2116 n_2116 s_2116
def PA_2125 : ℕ := 0xc000800c0024001a00000800
def Tg_2125 : ℕ := 0xc000800c0024001a00000880
def Tn_2125 : ℕ := 0xc000800c0824801a20008c00000000000000000000000000
def LIM_2125 : ℕ := 0x10
def GD_2125 : ℕ := 0x10
def EL_2125 : List (ℕ × ℕ) := [(M_2116, 4)]
def A_2125 : List Rec := [(0x800080040020800800000400800080040020000a00000080, 0, 0x1), (0x400240010000000004000800c0024001800000800, 0, 0), (0x400000000800000a00008c00c00000000020001a00000880, 0, 0), (0xc00080080800800220008000c000800c0004000200000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2125 : datOK FU GOAL cols Q M_2125 PA_2125 Tg_2125 Tn_2125 LIM_2125 GD_2125 4 EL_2125 A_2125 = true := by
  decide +kernel
theorem n_2125 : A_2125.Nodup := by
  decide +kernel
def X_2125 : List (List Rec × ℕ) := (startsN Q PA_2125 LIM_2125 GD_2125 4 A_2125).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2125_0 : (X_2125.drop 0).all (fun c => !goN Q M_2125 PA_2125 Tg_2125 Tn_2125 LIM_2125 GD_2125 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2125 : (startsN Q PA_2125 LIM_2125 GD_2125 4 A_2125).all (fun l => !goN Q M_2125 PA_2125 Tg_2125 Tn_2125 LIM_2125 GD_2125 4 l 0) = true :=
  starts_of Q M_2125 PA_2125 Tg_2125 Tn_2125 LIM_2125 GD_2125 4 A_2125 R_2125_0
theorem e2125 : LB FU GOAL cols M_2125 5 :=
  entry FU GOAL cols Q M_2125 PA_2125 Tg_2125 Tn_2125 LIM_2125 GD_2125 4 EL_2125 A_2125 ⟨e2116, trivial⟩ d_2125 n_2125 s_2125
def PA_2008 : ℕ := 0x800000000000800100001400
def Tg_2008 : ℕ := 0x800000000000800300001680
def Tn_2008 : ℕ := 0x800080000000800900001400000000000000000000000000
def LIM_2008 : ℕ := 0
def GD_2008 : ℕ := 0
def EL_2008 : List (ℕ × ℕ) := []
def A_2008 : List Rec := [(0x100001000000000000000800100001600, 0, 0), (0x800000400800000000000000200001680, 0, 0), (0x800080000000800000000000800000000000800300000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2008 : datOK FU GOAL cols Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 EL_2008 A_2008 = true := by
  decide +kernel
theorem n_2008 : A_2008.Nodup := by
  decide +kernel
def X_2008 : List (List Rec × ℕ) := (startsN Q PA_2008 LIM_2008 GD_2008 3 A_2008).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2008_0 : (X_2008.drop 0).all (fun c => !goN Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 c.1 c.2) = true :=
  allF Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 (by decide +kernel)
theorem s_2008 : (startsN Q PA_2008 LIM_2008 GD_2008 3 A_2008).all (fun l => !goN Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 l 0) = true :=
  starts_of Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 A_2008 R_2008_0
theorem e2008 : LB FU GOAL cols M_2008 4 :=
  entry FU GOAL cols Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 EL_2008 A_2008 trivial d_2008 n_2008 s_2008
def PA_2017 : ℕ := 0x800000000800800320001640
def Tg_2017 : ℕ := 0x8000000008008003200056c1
def Tn_2017 : ℕ := 0xc00080080810800b20009e40000000000000000000000000
def LIM_2017 : ℕ := 0x10
def GD_2017 : ℕ := 0x10
def EL_2017 : List (ℕ × ℕ) := [(M_2008, 4)]
def A_2017 : List Rec := [(0x800080000000800900001400800000000000800300001680, 0, 0x1), (0x10000100001240000000000800800120005641, 0, 0), (0x400000000810000a00008e00800000000800000200005680, 0, 0), (0xc000800808008002200080008000000008008003200040c1, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2017 : datOK FU GOAL cols Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 EL_2017 A_2017 = true := by
  decide +kernel
theorem n_2017 : A_2017.Nodup := by
  decide +kernel
def X_2017 : List (List Rec × ℕ) := (startsN Q PA_2017 LIM_2017 GD_2017 4 A_2017).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2017_0 : (X_2017.drop 0).all (fun c => !goN Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2017 : (startsN Q PA_2017 LIM_2017 GD_2017 4 A_2017).all (fun l => !goN Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 l 0) = true :=
  starts_of Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 A_2017 R_2017_0
theorem e2017 : LB FU GOAL cols M_2017 5 :=
  entry FU GOAL cols Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 EL_2017 A_2017 ⟨e2008, trivial⟩ d_2017 n_2017 s_2017
def PA_1774 : ℕ := 0x800000200000600
def Tg_1774 : ℕ := 0x800000000800000200005680
def Tn_1774 : ℕ := 0x400000000810000a00008e00000000000000000000000000
def LIM_1774 : ℕ := 0
def GD_1774 : ℕ := 0
def EL_1774 : List (ℕ × ℕ) := []
def A_1774 : List Rec := [(0x800000400800000000000000200001680, 0, 0), (0x10000000000200000000000800000000005600, 0, 0), (0x400000000800000200008000800000000800000200004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1774 : datOK FU GOAL cols Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 EL_1774 A_1774 = true := by
  decide +kernel
theorem n_1774 : A_1774.Nodup := by
  decide +kernel
def X_1774 : List (List Rec × ℕ) := (startsN Q PA_1774 LIM_1774 GD_1774 3 A_1774).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1774_0 : (X_1774.drop 0).all (fun c => !goN Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 c.1 c.2) = true :=
  allF Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 (by decide +kernel)
theorem s_1774 : (startsN Q PA_1774 LIM_1774 GD_1774 3 A_1774).all (fun l => !goN Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 l 0) = true :=
  starts_of Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 A_1774 R_1774_0
theorem e1774 : LB FU GOAL cols M_1774 4 :=
  entry FU GOAL cols Q M_1774 PA_1774 Tg_1774 Tn_1774 LIM_1774 GD_1774 3 EL_1774 A_1774 trivial d_1774 n_1774 s_1774
def PA_1936 : ℕ := 0x400000000810000a00000e00
def Tg_1936 : ℕ := 0xc00100100830001a00005e80
def Tn_1936 : ℕ := 0x400000000810000a00008e00000000000000000000000000
def LIM_1936 : ℕ := 0x10
def GD_1936 : ℕ := 0x10
def EL_1936 : List (ℕ × ℕ) := [(M_1774, 4)]
def A_1936 : List Rec := [(0x800000400800100000020000a00001680, 0, 0), (0x10000000000200000100100810000000005600, 0, 0), (0x400100100030001800000800, 0x1, 0), (0x400000000800000200008000c00000000800000200004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1936 : datOK FU GOAL cols Q M_1936 PA_1936 Tg_1936 Tn_1936 LIM_1936 GD_1936 4 EL_1936 A_1936 = true := by
  decide +kernel
theorem n_1936 : A_1936.Nodup := by
  decide +kernel
def X_1936 : List (List Rec × ℕ) := (startsN Q PA_1936 LIM_1936 GD_1936 4 A_1936).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1936_0 : (X_1936.drop 0).all (fun c => !goN Q M_1936 PA_1936 Tg_1936 Tn_1936 LIM_1936 GD_1936 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1936 : (startsN Q PA_1936 LIM_1936 GD_1936 4 A_1936).all (fun l => !goN Q M_1936 PA_1936 Tg_1936 Tn_1936 LIM_1936 GD_1936 4 l 0) = true :=
  starts_of Q M_1936 PA_1936 Tg_1936 Tn_1936 LIM_1936 GD_1936 4 A_1936 R_1936_0
theorem e1936 : LB FU GOAL cols M_1936 5 :=
  entry FU GOAL cols Q M_1936 PA_1936 Tg_1936 Tn_1936 LIM_1936 GD_1936 4 EL_1936 A_1936 ⟨e1774, trivial⟩ d_1936 n_1936 s_1936
def PA_2179 : ℕ := 0xc401c01c0834801b20001e40
def Tg_2179 : ℕ := 0xc401c01c0834801b20005ec1
def Tn_2179 : ℕ := 0xc401c01c0834801b20009e40000000000000000000000000
def LIM_2179 : ℕ := 0x4631
def GD_2179 : ℕ := 0x4210
def EL_2179 : List (ℕ × ℕ) := [(M_2125, 5), (M_2017, 5), (M_1936, 5)]
def A_2179 : List Rec := [(0x840180040020800900001400840180040020800b00001680, 0, 0), (0x40140100010000100001240040140100810800120005641, 0x1, 0), (0x401401400240010000000004401c01c0034001800000800, 0x20, 0), (0x400000000810000a00008e00c00100100830001a00005e80, 0, 0x400), (0xc00080080800800220008000c400c00c08048003200040c1, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2179 : datOK FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 EL_2179 A_2179 = true := by
  decide +kernel
theorem n_2179 : A_2179.Nodup := by
  decide +kernel
def X_2179 : List (List Rec × ℕ) := (startsN Q PA_2179 LIM_2179 GD_2179 6 A_2179).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2179_0 : (X_2179.drop 0).all (fun c => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 c.1 c.2) = true :=
  allF Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 (by decide +kernel)
theorem s_2179 : (startsN Q PA_2179 LIM_2179 GD_2179 6 A_2179).all (fun l => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 l 0) = true :=
  starts_of Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 A_2179 R_2179_0
theorem e2179 : LB FU GOAL cols M_2179 7 :=
  entry FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 EL_2179 A_2179 ⟨e2125, e2017, e1936, trivial⟩ d_2179 n_2179 s_2179
def PA_1289 : ℕ := 0x800000008800884230004081
def Tg_1289 : ℕ := 0x8000000088008843340040c1
def Tn_1289 : ℕ := 0xc9009009880088423820c183000000000000000000000000
def LIM_1289 : ℕ := 0
def GD_1289 : ℕ := 0
def EL_1289 : List (ℕ × ℕ) := []
def A_1289 : List Rec := [(0xc000800808008002200080008000000008008003200040c1, 0, 0), (0x800090008000880000200080800000008000884314000080, 0, 0), (0x10000000000004018004003000000008800884134004041, 0, 0), (0x48000000880000420820c180800000008800004200004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1289 : datOK FU GOAL cols Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 EL_1289 A_1289 = true := by
  decide +kernel
theorem n_1289 : A_1289.Nodup := by
  decide +kernel
def X_1289 : List (List Rec × ℕ) := (startsN Q PA_1289 LIM_1289 GD_1289 4 A_1289).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1289_0 : (X_1289.drop 0).all (fun c => !goN Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 c.1 c.2) = true :=
  allF Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 (by decide +kernel)
theorem s_1289 : (startsN Q PA_1289 LIM_1289 GD_1289 4 A_1289).all (fun l => !goN Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 l 0) = true :=
  starts_of Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 A_1289 R_1289_0
theorem e1289 : LB FU GOAL cols M_1289 5 :=
  entry FU GOAL cols Q M_1289 PA_1289 Tg_1289 Tn_1289 LIM_1289 GD_1289 4 EL_1289 A_1289 trivial d_1289 n_1289 s_1289
def PA_2009 : ℕ := 0x8000000080008801040014a8
def Tg_2009 : ℕ := 0x8000000080008843140016ac
def Tn_2009 : ℕ := 0x8000900080008809442014a8000000000000000000000000
def LIM_2009 : ℕ := 0x10
def GD_2009 : ℕ := 0x10
def EL_2009 : List (ℕ × ℕ) := [(M_2008, 4)]
def A_2009 : List Rec := [(0x800080000000800900001400800000000000800300001680, 0, 0x1), (0x10400102000000000800088411400162c, 0, 0), (0x80000008402004888000000080000042000016ac, 0, 0), (0x800090008000880000200080800000008000884314000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2009 : datOK FU GOAL cols Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 EL_2009 A_2009 = true := by
  decide +kernel
theorem n_2009 : A_2009.Nodup := by
  decide +kernel
def X_2009 : List (List Rec × ℕ) := (startsN Q PA_2009 LIM_2009 GD_2009 4 A_2009).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2009_0 : (X_2009.drop 0).all (fun c => !goN Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2009 : (startsN Q PA_2009 LIM_2009 GD_2009 4 A_2009).all (fun l => !goN Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 l 0) = true :=
  starts_of Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 A_2009 R_2009_0
theorem e2009 : LB FU GOAL cols M_2009 5 :=
  entry FU GOAL cols Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 EL_2009 A_2009 ⟨e2008, trivial⟩ d_2009 n_2009 s_2009
def PA_2018 : ℕ := 0x8000000088008843340056ed
def Tg_2018 : ℕ := 0x8000000088008843340056ed
def Tn_2018 : ℕ := 0xc90090098811884b7c20dfff000000000000000000000000
def LIM_2018 : ℕ := 0x4631
def GD_2018 : ℕ := 0x4210
def EL_2018 : List (ℕ × ℕ) := [(M_1289, 5), (M_2017, 5), (M_2009, 5)]
def A_2018 : List Rec := [(0xc00080080810800b20009e408000000008008003200056c1, 0, 0x20), (0x8000900080008809442014a88000000080008843140016ac, 0, 0x400), (0x1000000001100411c00526700000000880088413400566d, 0, 0), (0x480000008811004a4820cf9c8000000088000042000056ac, 0, 0), (0xc9009009880088423820c1838000000088008843340040c1, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2018 : datOK FU GOAL cols Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 EL_2018 A_2018 = true := by
  decide +kernel
theorem n_2018 : A_2018.Nodup := by
  decide +kernel
def X_2018 : List (List Rec × ℕ) := (startsN Q PA_2018 LIM_2018 GD_2018 6 A_2018).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2018_0 : (X_2018.drop 0).all (fun c => !goN Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 c.1 c.2) = true :=
  allF Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 (by decide +kernel)
theorem s_2018 : (startsN Q PA_2018 LIM_2018 GD_2018 6 A_2018).all (fun l => !goN Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 l 0) = true :=
  starts_of Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 A_2018 R_2018_0
theorem e2018 : LB FU GOAL cols M_2018 7 :=
  entry FU GOAL cols Q M_2018 PA_2018 Tg_2018 Tn_2018 LIM_2018 GD_2018 6 EL_2018 A_2018 ⟨e1289, e2017, e2009, trivial⟩ d_2018 n_2018 s_2018
def PA_2153 : ℕ := 0x58168120011004114005265
def Tg_2153 : ℕ := 0x5816812881188413400566d
def Tn_2153 : ℕ := 0x5816812001100411c005267000000000000000000000000
def LIM_2153 : ℕ := 0
def GD_2153 : ℕ := 0
def EL_2153 : List (ℕ × ℕ) := []
def A_2153 : List Rec := [(0x40140100010000100001240040140100810800120005641, 0, 0), (0x4812000000000010400102004812000800088411400162c, 0, 0), (0x48168120000000000000000058168120011000000000000, 0, 0), (0x1100400800420400012012881100400000562c, 0, 0), (0x10000000000004018004003058048008800884134004041, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2153 : datOK FU GOAL cols Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 EL_2153 A_2153 = true := by
  decide +kernel
theorem n_2153 : A_2153.Nodup := by
  decide +kernel
def X_2153 : List (List Rec × ℕ) := (startsN Q PA_2153 LIM_2153 GD_2153 4 A_2153).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2153_0 : (X_2153.drop 0).all (fun c => !goN Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 c.1 c.2) = true :=
  allF Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 (by decide +kernel)
theorem s_2153 : (startsN Q PA_2153 LIM_2153 GD_2153 4 A_2153).all (fun l => !goN Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 l 0) = true :=
  starts_of Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 A_2153 R_2153_0
theorem e2153 : LB FU GOAL cols M_2153 5 :=
  entry FU GOAL cols Q M_2153 PA_2153 Tg_2153 Tn_2153 LIM_2153 GD_2153 4 EL_2153 A_2153 trivial d_2153 n_2153 s_2153
def PA_2117 : ℕ := 0x800090044022000840000080
def Tg_2117 : ℕ := 0x800090044022000a40000080
def Tn_2117 : ℕ := 0x80009004c022880840200488000000000000000000000000
def LIM_2117 : ℕ := 0x10
def GD_2117 : ℕ := 0x10
def EL_2117 : List (ℕ × ℕ) := [(M_2116, 4)]
def A_2117 : List Rec := [(0x800080040020800800000400800080040020000a00000080, 0, 0x1), (0x44022000000000000000090044022000840000000, 0, 0), (0x8000000840200488800000000022000a40000080, 0, 0), (0x800090008000880000200080800090044000000200000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2117 : datOK FU GOAL cols Q M_2117 PA_2117 Tg_2117 Tn_2117 LIM_2117 GD_2117 4 EL_2117 A_2117 = true := by
  decide +kernel
theorem n_2117 : A_2117.Nodup := by
  decide +kernel
def X_2117 : List (List Rec × ℕ) := (startsN Q PA_2117 LIM_2117 GD_2117 4 A_2117).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2117_0 : (X_2117.drop 0).all (fun c => !goN Q M_2117 PA_2117 Tg_2117 Tn_2117 LIM_2117 GD_2117 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2117 : (startsN Q PA_2117 LIM_2117 GD_2117 4 A_2117).all (fun l => !goN Q M_2117 PA_2117 Tg_2117 Tn_2117 LIM_2117 GD_2117 4 l 0) = true :=
  starts_of Q M_2117 PA_2117 Tg_2117 Tn_2117 LIM_2117 GD_2117 4 A_2117 R_2117_0
theorem e2117 : LB FU GOAL cols M_2117 5 :=
  entry FU GOAL cols Q M_2117 PA_2117 Tg_2117 Tn_2117 LIM_2117 GD_2117 4 EL_2117 A_2117 ⟨e2116, trivial⟩ d_2117 n_2117 s_2117
def PA_1208 : ℕ := 0x480000008800004200004080
def Tg_1208 : ℕ := 0xc80000008800004200004080
def Tn_1208 : ℕ := 0x48000000880000420820c180000000000000000000000000
def LIM_1208 : ℕ := 0
def GD_1208 : ℕ := 0
def EL_1208 : List (ℕ × ℕ) := []
def A_1208 : List Rec := [(0x400000000800000200008000c00000000800000200004080, 0, 0), (0x8000000000200080800000008000004200000080, 0, 0), (0x4008004000000000008800004000004000, 0, 0), (0x480000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1208 : datOK FU GOAL cols Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 EL_1208 A_1208 = true := by
  decide +kernel
theorem n_1208 : A_1208.Nodup := by
  decide +kernel
def X_1208 : List (List Rec × ℕ) := (startsN Q PA_1208 LIM_1208 GD_1208 4 A_1208).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1208_0 : (X_1208.drop 0).all (fun c => !goN Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 c.1 c.2) = true :=
  allF Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 (by decide +kernel)
theorem s_1208 : (startsN Q PA_1208 LIM_1208 GD_1208 4 A_1208).all (fun l => !goN Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 l 0) = true :=
  starts_of Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 A_1208 R_1208_0
theorem e1208 : LB FU GOAL cols M_1208 5 :=
  entry FU GOAL cols Q M_1208 PA_1208 Tg_1208 Tn_1208 LIM_1208 GD_1208 4 EL_1208 A_1208 trivial d_1208 n_1208 s_1208
def PA_2180 : ℕ := 0xcd81f81fc837c85bf4005efd
def Tg_2180 : ℕ := 0xcd81f81fc837c85bf4005efd
def Tn_2180 : ℕ := 0xcd81f81fc837c85bfc20dfff000000000000000000000000
def LIM_2180 : ℕ := 0x139ce31
def GD_2180 : ℕ := 0x1084210
def EL_2180 : List (ℕ × ℕ) := [(M_2179, 7), (M_2018, 7), (M_2153, 5), (M_2117, 5), (M_1208, 5)]
def A_2180 : List Rec := [(0xc401c01c0834801b20009e40c401c01c0834801b20005ec1, 0, 0x1), (0x8481b004c0228809442014a88481b004c022884b540016ac, 0, 0x8000), (0x5816812001100411c00526705816812881188413400566d, 0x8000, 0x400), (0x481681640264010800000004d81f81f40374018c0000810, 0x20, 0), (0x480000008811004a4820cf9cc80120128833005ac0005ebc, 0, 0x100000), (0xc9009009880088423820c183cd80d80dc804c843340040c1, 0, 0x100000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2180 : datOK FU GOAL cols Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 EL_2180 A_2180 = true := by
  decide +kernel
theorem n_2180 : A_2180.Nodup := by
  decide +kernel
def X_2180 : List (List Rec × ℕ) := (startsN Q PA_2180 LIM_2180 GD_2180 8 A_2180).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2180_0 : (X_2180.drop 0).all (fun c => !goN Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 c.1 c.2) = true :=
  allF Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 (by decide +kernel)
theorem s_2180 : (startsN Q PA_2180 LIM_2180 GD_2180 8 A_2180).all (fun l => !goN Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 l 0) = true :=
  starts_of Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 A_2180 R_2180_0
theorem e2180 : LB FU GOAL cols M_2180 9 :=
  entry FU GOAL cols Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 8 EL_2180 A_2180 ⟨e2179, e2018, e2153, e2117, e1208, trivial⟩ d_2180 n_2180 s_2180
def PA_2020 : ℕ := 0x100000000080048002d00000
def Tg_2020 : ℕ := 0x100000000080048002d08000
def Tn_2020 : ℕ := 0x102002001080148003d00000000000000000000000000000
def LIM_2020 : ℕ := 0
def GD_2020 : ℕ := 0
def EL_2020 : List (ℕ × ℕ) := []
def A_2020 : List Rec := [(0x2000000080140002800000000000000080040002c00000, 0, 0), (0x1000040002500000000000000080048002d00000, 0, 0), (0x1000100001c00000100000000000000002c08000, 0, 0), (0x102002000080008000000000100000000080048000108000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2020 : datOK FU GOAL cols Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 EL_2020 A_2020 = true := by
  decide +kernel
theorem n_2020 : A_2020.Nodup := by
  decide +kernel
def X_2020 : List (List Rec × ℕ) := (startsN Q PA_2020 LIM_2020 GD_2020 4 A_2020).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2020_0 : (X_2020.drop 0).all (fun c => !goN Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 c.1 c.2) = true :=
  allF Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 (by decide +kernel)
theorem s_2020 : (startsN Q PA_2020 LIM_2020 GD_2020 4 A_2020).all (fun l => !goN Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 l 0) = true :=
  starts_of Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 A_2020 R_2020_0
theorem e2020 : LB FU GOAL cols M_2020 5 :=
  entry FU GOAL cols Q M_2020 PA_2020 Tg_2020 Tn_2020 LIM_2020 GD_2020 4 EL_2020 A_2020 trivial d_2020 n_2020 s_2020
def PA_1780 : ℕ := 0x800000200c08600
def Tg_1780 : ℕ := 0x900000000800000202c0d680
def Tn_1780 : ℕ := 0x400000001810100a01c08e00000000000000000000000000
def LIM_1780 : ℕ := 0x10
def GD_1780 : ℕ := 0x10
def EL_1780 : List (ℕ × ℕ) := [(M_1774, 4)]
def A_1780 : List Rec := [(0x1000100001c00000100000000000000002c08000, 0x1, 0), (0x100800800400800000000000000202c01680, 0, 0), (0x1010000000400200000000000800000002c05600, 0, 0), (0x40000000080000020000800090000000080000020000c080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1780 : datOK FU GOAL cols Q M_1780 PA_1780 Tg_1780 Tn_1780 LIM_1780 GD_1780 4 EL_1780 A_1780 = true := by
  decide +kernel
theorem n_1780 : A_1780.Nodup := by
  decide +kernel
def X_1780 : List (List Rec × ℕ) := (startsN Q PA_1780 LIM_1780 GD_1780 4 A_1780).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1780_0 : (X_1780.drop 0).all (fun c => !goN Q M_1780 PA_1780 Tg_1780 Tn_1780 LIM_1780 GD_1780 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1780 : (startsN Q PA_1780 LIM_1780 GD_1780 4 A_1780).all (fun l => !goN Q M_1780 PA_1780 Tg_1780 Tn_1780 LIM_1780 GD_1780 4 l 0) = true :=
  starts_of Q M_1780 PA_1780 Tg_1780 Tn_1780 LIM_1780 GD_1780 4 A_1780 R_1780_0
theorem e1780 : LB FU GOAL cols M_1780 5 :=
  entry FU GOAL cols Q M_1780 PA_1780 Tg_1780 Tn_1780 LIM_1780 GD_1780 4 EL_1780 A_1780 ⟨e1774, trivial⟩ d_1780 n_1780 s_1780
def PA_2023 : ℕ := 0x900000000880848322d09640
def Tg_2023 : ℕ := 0x900000000880848322d0d6c1
def Tn_2023 : ℕ := 0xd02082081890948b23d09e40000000000000000000000000
def LIM_2023 : ℕ := 0x4a31
def GD_2023 : ℕ := 0x4210
def EL_2023 : List (ℕ × ℕ) := [(M_2020, 5), (M_1780, 5), (M_2008, 4)]
def A_2023 : List Rec := [(0x102002001080148003d00000100000000080048002d08000, 0x400, 0x1), (0x802080000080940902801400800000000080840302c01680, 0, 0x400), (0x1010040102501240000000000880848122d05641, 0, 0), (0x400000001810100a01c08e00900000000800000202c0d680, 0, 0x20), (0xd0208208088080822000800090000000088084832010c0c1, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2023 : datOK FU GOAL cols Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 EL_2023 A_2023 = true := by
  decide +kernel
theorem n_2023 : A_2023.Nodup := by
  decide +kernel
def X_2023 : List (List Rec × ℕ) := (startsN Q PA_2023 LIM_2023 GD_2023 6 A_2023).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2023_0 : (X_2023.drop 0).all (fun c => !goN Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 c.1 c.2) = true :=
  allF Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 (by decide +kernel)
theorem s_2023 : (startsN Q PA_2023 LIM_2023 GD_2023 6 A_2023).all (fun l => !goN Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 l 0) = true :=
  starts_of Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 A_2023 R_2023_0
theorem e2023 : LB FU GOAL cols M_2023 7 :=
  entry FU GOAL cols Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 6 EL_2023 A_2023 ⟨e2020, e1780, e2008, trivial⟩ d_2023 n_2023 s_2023
def PA_1277 : ℕ := 0x12000000080000842800c103
def Tg_1277 : ℕ := 0x12000000080000842810e143
def Tn_1277 : ℕ := 0x5b000249080000c63800c103000000000000000000000000
def LIM_1277 : ℕ := 0
def GD_1277 : ℕ := 0
def EL_1277 : List (ℕ × ℕ) := []
def A_1277 : List Rec := [(0x50000208080000822000800010000000080000802010c041, 0, 0), (0x12000240000000840000000012000000000000840810a102, 0, 0), (0x10000000000004018004003000000000800008428106043, 0, 0), (0x48000000080000420800c10012000000080000000800c100, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1277 : datOK FU GOAL cols Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 EL_1277 A_1277 = true := by
  decide +kernel
theorem n_1277 : A_1277.Nodup := by
  decide +kernel
def X_1277 : List (List Rec × ℕ) := (startsN Q PA_1277 LIM_1277 GD_1277 3 A_1277).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1277_0 : (X_1277.drop 0).all (fun c => !goN Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 c.1 c.2) = true :=
  allF Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 (by decide +kernel)
theorem s_1277 : (startsN Q PA_1277 LIM_1277 GD_1277 3 A_1277).all (fun l => !goN Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 l 0) = true :=
  starts_of Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 A_1277 R_1277_0
theorem e1277 : LB FU GOAL cols M_1277 4 :=
  entry FU GOAL cols Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 3 EL_1277 A_1277 trivial d_1277 n_1277 s_1277
def PA_1295 : ℕ := 0x92000000888888c63820c183
def Tg_1295 : ℕ := 0x9200000088888ce73c30e1c3
def Tn_1295 : ℕ := 0xdb249249888888c63820c183000000000000000000000000
def LIM_1295 : ℕ := 0x251
def GD_1295 : ℕ := 0x210
def EL_1295 : List (ℕ × ℕ) := [(M_1289, 5), (M_1277, 4)]
def A_1295 : List Rec := [(0xd0208208088080822000800090000000088084832010c0c1, 0, 0), (0x12240240008800840000000012000000008804a40830a102, 0x1, 0), (0x8024900080888800002000808000000080888c6314200080, 0x20, 0), (0x100000000000040180040030000000088888ce53c106043, 0, 0), (0x48000000880000420820c18092000000880000420820c180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1295 : datOK FU GOAL cols Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 EL_1295 A_1295 = true := by
  decide +kernel
theorem n_1295 : A_1295.Nodup := by
  decide +kernel
def X_1295 : List (List Rec × ℕ) := (startsN Q PA_1295 LIM_1295 GD_1295 6 A_1295).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1295_0 : (X_1295.drop 0).all (fun c => !goN Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 c.1 c.2) = true :=
  allF Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 (by decide +kernel)
theorem s_1295 : (startsN Q PA_1295 LIM_1295 GD_1295 6 A_1295).all (fun l => !goN Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 l 0) = true :=
  starts_of Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 A_1295 R_1295_0
theorem e1295 : LB FU GOAL cols M_1295 7 :=
  entry FU GOAL cols Q M_1295 PA_1295 Tg_1295 Tn_1295 LIM_1295 GD_1295 6 EL_1295 A_1295 ⟨e1289, e1277, trivial⟩ d_1295 n_1295 s_1295
def PA_1781 : ℕ := 0x8800004208e3c78c
def Tg_1781 : ℕ := 0x92000000880000420aebd7ac
def Tn_1781 : ℕ := 0x480000009911114a49e7cf9c000000000000000000000000
def LIM_1781 : ℕ := 0x10
def GD_1781 : ℕ := 0x10
def EL_1781 : List (ℕ × ℕ) := [(M_1780, 5)]
def A_1781 : List Rec := [(0x400000001810100a01c08e00900000000800000202c0d680, 0, 0x1), (0x1100110001c7000012000000000000000aeb8100, 0, 0), (0x8000110840a20488800000008000004202eb16ac, 0, 0), (0x111100400841420400000000880000400acb562c, 0, 0), (0x48000000880000420820c18092000000880000420820c180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1781 : datOK FU GOAL cols Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 5 EL_1781 A_1781 = true := by
  decide +kernel
theorem n_1781 : A_1781.Nodup := by
  decide +kernel
def X_1781 : List (List Rec × ℕ) := (startsN Q PA_1781 LIM_1781 GD_1781 5 A_1781).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1781_0 : (X_1781.drop 0).all (fun c => !goN Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1781 : (startsN Q PA_1781 LIM_1781 GD_1781 5 A_1781).all (fun l => !goN Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 5 l 0) = true :=
  starts_of Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 5 A_1781 R_1781_0
theorem e1781 : LB FU GOAL cols M_1781 6 :=
  entry FU GOAL cols Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 5 EL_1781 A_1781 ⟨e1780, trivial⟩ d_1781 n_1781 s_1781
def PA_2010 : ℕ := 0x80020000a0000
def Tg_2010 : ℕ := 0x80020002b0000
def Tn_2010 : ℕ := 0x4000000080120000a0000000000000000000000000000
def LIM_2010 : ℕ := 0
def GD_2010 : ℕ := 0
def EL_2010 : List (ℕ × ℕ) := []
def A_2010 : List Rec := [(0x20000800000000000000080020000b0000, 0, 0), (0x100000200000000000000000000002b0000, 0, 0), (0x400000008000000000000000000000008002000200000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2010 : datOK FU GOAL cols Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 EL_2010 A_2010 = true := by
  decide +kernel
theorem n_2010 : A_2010.Nodup := by
  decide +kernel
def X_2010 : List (List Rec × ℕ) := (startsN Q PA_2010 LIM_2010 GD_2010 3 A_2010).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2010_0 : (X_2010.drop 0).all (fun c => !goN Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 c.1 c.2) = true :=
  allF Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 (by decide +kernel)
theorem s_2010 : (startsN Q PA_2010 LIM_2010 GD_2010 3 A_2010).all (fun l => !goN Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 l 0) = true :=
  starts_of Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 A_2010 R_2010_0
theorem e2010 : LB FU GOAL cols M_2010 4 :=
  entry FU GOAL cols Q M_2010 PA_2010 Tg_2010 Tn_2010 LIM_2010 GD_2010 3 EL_2010 A_2010 trivial d_2010 n_2010 s_2010
def PA_2013 : ℕ := 0x80080820042a0028
def Tg_2013 : ℕ := 0x80080860142b002c
def Tn_2013 : ℕ := 0x4100080080920442a00a8000000000000000000000000
def LIM_2013 : ℕ := 0x10
def GD_2013 : ℕ := 0x10
def EL_2013 : List (ℕ × ℕ) := [(M_2010, 4)]
def A_2013 : List Rec := [(0x4000000080120000a00000000000000080020002b0000, 0, 0x1), (0x20040800200000000080080860140b002c, 0, 0), (0x80000100402200880000000080000040002b002c, 0, 0), (0x410008008080000200080000000008008086014200000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2013 : datOK FU GOAL cols Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 4 EL_2013 A_2013 = true := by
  decide +kernel
theorem n_2013 : A_2013.Nodup := by
  decide +kernel
def X_2013 : List (List Rec × ℕ) := (startsN Q PA_2013 LIM_2013 GD_2013 4 A_2013).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2013_0 : (X_2013.drop 0).all (fun c => !goN Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2013 : (startsN Q PA_2013 LIM_2013 GD_2013 4 A_2013).all (fun l => !goN Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 4 l 0) = true :=
  starts_of Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 4 A_2013 R_2013_0
theorem e2013 : LB FU GOAL cols M_2013 5 :=
  entry FU GOAL cols Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 4 EL_2013 A_2013 ⟨e2010, trivial⟩ d_2013 n_2013 s_2013
def PA_2015 : ℕ := 0x8000000080888c2106aa14a8
def Tg_2015 : ℕ := 0x8000000080888c6316eb16ac
def Tn_2015 : ℕ := 0x8024900080889d2946aa14a8000000000000000000000000
def LIM_2015 : ℕ := 0x10
def GD_2015 : ℕ := 0x10
def EL_2015 : List (ℕ × ℕ) := [(M_2013, 5)]
def A_2015 : List Rec := [(0x802080000080940902801400800000000080840302c01680, 0x1, 0), (0x24000000881520028a0000000000000088042002eb0000, 0, 0), (0x421060810200000000080888c6116cb162c, 0, 0), (0x8000110840a20488800000008000004202eb16ac, 0, 0), (0x8024900080888800002000808000000080888c6314200080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2015 : datOK FU GOAL cols Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 5 EL_2015 A_2015 = true := by
  decide +kernel
theorem n_2015 : A_2015.Nodup := by
  decide +kernel
def X_2015 : List (List Rec × ℕ) := (startsN Q PA_2015 LIM_2015 GD_2015 5 A_2015).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2015_0 : (X_2015.drop 0).all (fun c => !goN Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2015 : (startsN Q PA_2015 LIM_2015 GD_2015 5 A_2015).all (fun l => !goN Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 5 l 0) = true :=
  starts_of Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 5 A_2015 R_2015_0
theorem e2015 : LB FU GOAL cols M_2015 6 :=
  entry FU GOAL cols Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 5 EL_2015 A_2015 ⟨e2013, trivial⟩ d_2015 n_2015 s_2015
def PA_1997 : ℕ := 0x4611e597267
def Tg_1997 : ℕ := 0x88888ce53edb766f
def Tn_1997 : ℕ := 0x1000000111104611e597267000000000000000000000000
def LIM_1997 : ℕ := 0
def GD_1997 : ℕ := 0
def EL_1997 : List (ℕ × ℕ) := []
def A_1997 : List Rec := [(0x1010040102501240000000000880848122d05641, 0, 0), (0x110004200259200000000000008804a40adb2002, 0, 0), (0x421060810200000000080888c6116cb162c, 0, 0), (0x111100400841420400000000880000400acb562c, 0, 0), (0x100000000000040180040030000000088888ce53c106043, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1997 : datOK FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 EL_1997 A_1997 = true := by
  decide +kernel
theorem n_1997 : A_1997.Nodup := by
  decide +kernel
def X_1997 : List (List Rec × ℕ) := (startsN Q PA_1997 LIM_1997 GD_1997 4 A_1997).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1997_0 : (X_1997.drop 0).all (fun c => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 c.1 c.2) = true :=
  allF Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 (by decide +kernel)
theorem s_1997 : (startsN Q PA_1997 LIM_1997 GD_1997 4 A_1997).all (fun l => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 l 0) = true :=
  starts_of Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 A_1997 R_1997_0
theorem e1997 : LB FU GOAL cols M_1997 5 :=
  entry FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 4 EL_1997 A_1997 trivial d_1997 n_1997 s_1997
def PA_1970 : ℕ := 0x920000000000000200208180
def Tg_1970 : ℕ := 0x920000000000000200208180
def Tn_1970 : ℕ := 0xda2492498888998e61a68d98000000000000000000000000
def LIM_1970 : ℕ := 0
def GD_1970 : ℕ := 0
def EL_1970 : List (ℕ × ℕ) := []
def A_1970 : List Rec := [(0xd02082080880908a21808c00900000000000000200008080, 0, 0), (0x122402400088118401860000120000000000000000208100, 0, 0), (0x802490008088990840a20488800000000000000200200080, 0, 0), (0x480000008800110a41a68d98920000000000000200208180, 0, 0), (0xda2492498888888620208180920000000000000200208180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1970 : datOK FU GOAL cols Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 EL_1970 A_1970 = true := by
  decide +kernel
theorem n_1970 : A_1970.Nodup := by
  decide +kernel
def X_1970 : List (List Rec × ℕ) := (startsN Q PA_1970 LIM_1970 GD_1970 3 A_1970).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1970_0 : (X_1970.drop 0).all (fun c => !goN Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 c.1 c.2) = true :=
  allF Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 (by decide +kernel)
theorem s_1970 : (startsN Q PA_1970 LIM_1970 GD_1970 3 A_1970).all (fun l => !goN Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 l 0) = true :=
  starts_of Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 A_1970 R_1970_0
theorem e1970 : LB FU GOAL cols M_1970 4 :=
  entry FU GOAL cols Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 3 EL_1970 A_1970 trivial d_1970 n_1970 s_1970
def PA_2024 : ℕ := 0x9200000088888ce73efbf7ef
def Tg_2024 : ℕ := 0x9200000088888ce73efbf7ef
def Tn_2024 : ℕ := 0xdb24924999999def7fffffff000000000000000000000000
def LIM_2024 : ℕ := 0x527294631
def GD_2024 : ℕ := 0x421084210
def EL_2024 : List (ℕ × ℕ) := [(M_2023, 7), (M_2018, 7), (M_1295, 7), (M_1781, 6), (M_2015, 6), (M_1997, 5), (M_1970, 4)]
def A_2024 : List Rec := [(0xd02082081890948b23d09e40900000000880848322d0d6c1, 0, 0x1), (0x12240240118815a403df200012000000008804a40afba102, 0x20, 0), (0x8024900080889d2946aa14a88000000080888c6316eb16ac, 0, 0x100000), (0x1000000111104611e5972670000000088888ce53edb766f, 0x40000000, 0x2000000), (0x480000009911114a49e7cf9c92000000880000420aebd7ac, 0, 0x8000), (0xdb249249888888c63820c1839200000088888ce73c30e1c3, 0, 0x400)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2024 : datOK FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 EL_2024 A_2024 = true := by
  decide +kernel
theorem n_2024 : A_2024.Nodup := by
  decide +kernel
def X_2024 : List (List Rec × ℕ) := (startsN Q PA_2024 LIM_2024 GD_2024 8 A_2024).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2024_0 : (X_2024.drop 0).all (fun c => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 c.1 c.2) = true :=
  allF Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 (by decide +kernel)
theorem s_2024 : (startsN Q PA_2024 LIM_2024 GD_2024 8 A_2024).all (fun l => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 l 0) = true :=
  starts_of Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 A_2024 R_2024_0
theorem e2024 : LB FU GOAL cols M_2024 9 :=
  entry FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 8 EL_2024 A_2024 ⟨e2023, e2018, e1295, e1781, e2015, e1997, e1970, trivial⟩ d_2024 n_2024 s_2024
def PA_2109 : ℕ := 0x20000400040020000040000
def Tg_2109 : ℕ := 0x20000400040020000040100
def Tn_2109 : ℕ := 0x20000400040020400040000000000000000000000000000
def LIM_2109 : ℕ := 0
def GD_2109 : ℕ := 0
def EL_2109 : List (ℕ × ℕ) := []
def A_2109 : List Rec := [(0x40020000000000000000400040020000040000, 0, 0), (0x40000020000000000020000040100, 0, 0), (0x20000400000000400000000020000400040000000000100, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2109 : datOK FU GOAL cols Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 EL_2109 A_2109 = true := by
  decide +kernel
theorem n_2109 : A_2109.Nodup := by
  decide +kernel
def X_2109 : List (List Rec × ℕ) := (startsN Q PA_2109 LIM_2109 GD_2109 3 A_2109).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2109_0 : (X_2109.drop 0).all (fun c => !goN Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 c.1 c.2) = true :=
  allF Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 (by decide +kernel)
theorem s_2109 : (startsN Q PA_2109 LIM_2109 GD_2109 3 A_2109).all (fun l => !goN Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 l 0) = true :=
  starts_of Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 A_2109 R_2109_0
theorem e2109 : LB FU GOAL cols M_2109 4 :=
  entry FU GOAL cols Q M_2109 PA_2109 Tg_2109 Tn_2109 LIM_2109 GD_2109 3 EL_2109 A_2109 trivial d_2109 n_2109 s_2109
def PA_2163 : ℕ := 0x20200c00140020400042000
def Tg_2163 : ℕ := 0x20200c00140020408042102
def Tn_2163 : ℕ := 0x20200c00140020400052000000000000000000000000000
def LIM_2163 : ℕ := 0x10
def GD_2163 : ℕ := 0x10
def EL_2163 : List (ℕ × ℕ) := [(M_2109, 4)]
def A_2163 : List Rec := [(0x200800100000000012000000200800100000408002002, 0x1, 0), (0x200800040020000000000000200c00140020000040000, 0, 0), (0x100000000050000020000800100020008040100, 0, 0), (0x20000400000000400000000020200400040000408002102, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2163 : datOK FU GOAL cols Q M_2163 PA_2163 Tg_2163 Tn_2163 LIM_2163 GD_2163 4 EL_2163 A_2163 = true := by
  decide +kernel
theorem n_2163 : A_2163.Nodup := by
  decide +kernel
def X_2163 : List (List Rec × ℕ) := (startsN Q PA_2163 LIM_2163 GD_2163 4 A_2163).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2163_0 : (X_2163.drop 0).all (fun c => !goN Q M_2163 PA_2163 Tg_2163 Tn_2163 LIM_2163 GD_2163 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2163 : (startsN Q PA_2163 LIM_2163 GD_2163 4 A_2163).all (fun l => !goN Q M_2163 PA_2163 Tg_2163 Tn_2163 LIM_2163 GD_2163 4 l 0) = true :=
  starts_of Q M_2163 PA_2163 Tg_2163 Tn_2163 LIM_2163 GD_2163 4 A_2163 R_2163_0
theorem e2163 : LB FU GOAL cols M_2163 5 :=
  entry FU GOAL cols Q M_2163 PA_2163 Tg_2163 Tn_2163 LIM_2163 GD_2163 4 EL_2163 A_2163 ⟨e2109, trivial⟩ d_2163 n_2163 s_2163
def PA_2112 : ℕ := 0xa0000410040420080040110
def Tg_2112 : ℕ := 0xa0000410040420080040110
def Tn_2112 : ℕ := 0xa0000410040420480040110000000000000000000000000
def LIM_2112 : ℕ := 0x10
def GD_2112 : ℕ := 0x10
def EL_2112 : List (ℕ × ℕ) := [(M_2109, 4)]
def A_2112 : List Rec := [(0x20000400040020400040000020000400040020000040100, 0, 0x1), (0x40420080000000080000410040420080040010, 0, 0), (0x800000000000000000401100a0000000000020080040110, 0, 0), (0xa00004100000004000001000a0000410040400000000100, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2112 : datOK FU GOAL cols Q M_2112 PA_2112 Tg_2112 Tn_2112 LIM_2112 GD_2112 4 EL_2112 A_2112 = true := by
  decide +kernel
theorem n_2112 : A_2112.Nodup := by
  decide +kernel
def X_2112 : List (List Rec × ℕ) := (startsN Q PA_2112 LIM_2112 GD_2112 4 A_2112).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2112_0 : (X_2112.drop 0).all (fun c => !goN Q M_2112 PA_2112 Tg_2112 Tn_2112 LIM_2112 GD_2112 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2112 : (startsN Q PA_2112 LIM_2112 GD_2112 4 A_2112).all (fun l => !goN Q M_2112 PA_2112 Tg_2112 Tn_2112 LIM_2112 GD_2112 4 l 0) = true :=
  starts_of Q M_2112 PA_2112 Tg_2112 Tn_2112 LIM_2112 GD_2112 4 A_2112 R_2112_0
theorem e2112 : LB FU GOAL cols M_2112 5 :=
  entry FU GOAL cols Q M_2112 PA_2112 Tg_2112 Tn_2112 LIM_2112 GD_2112 4 EL_2112 A_2112 ⟨e2109, trivial⟩ d_2112 n_2112 s_2112
def PA_2168 : ℕ := 0x5b124edb1d556294a914e953
def Tg_2168 : ℕ := 0x5b124edb1d556294a914e953
def Tn_2168 : ℕ := 0x5b124edb1d5562d6b955eb57000000000000000000000000
def LIM_2168 : ℕ := 0x4e52
def GD_2168 : ℕ := 0x4210
def EL_2168 : List (ℕ × ℕ) := [(M_2163, 5), (M_2112, 5), (M_1277, 4)]
def A_2168 : List Rec := [(0x501046181c14209221508a40501046181c1420902110c841, 0x21, 0), (0x121206c01540228401552000121206c0154022840914a102, 0, 0x1), (0x1124c92111100401851624701124c921911008428106043, 0x20, 0), (0x124c92044462108000000049124edb1555621081040810, 0x400, 0), (0x48000000191100420945cb145a000492191122108904c910, 0, 0), (0x5b000249080000c63800c1035b124a490c4440842810e143, 0, 0x400)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2168 : datOK FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 EL_2168 A_2168 = true := by
  decide +kernel
theorem n_2168 : A_2168.Nodup := by
  decide +kernel
def X_2168 : List (List Rec × ℕ) := (startsN Q PA_2168 LIM_2168 GD_2168 7 A_2168).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2168_0 : (X_2168.drop 0).all (fun c => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 c.1 c.2) = true :=
  allF Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 (by decide +kernel)
theorem s_2168 : (startsN Q PA_2168 LIM_2168 GD_2168 7 A_2168).all (fun l => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 l 0) = true :=
  starts_of Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 A_2168 R_2168_0
theorem e2168 : LB FU GOAL cols M_2168 8 :=
  entry FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 EL_2168 A_2168 ⟨e2163, e2112, e1277, trivial⟩ d_2168 n_2168 s_2168
def PA_1457 : ℕ := 0xdb249249888888c63820c183
def Tg_1457 : ℕ := 0xffb6db6dcccccce73c30e1c3
def Tn_1457 : ℕ := 0xdb249249888888c63820c183000000000000000000000000
def LIM_1457 : ℕ := 0x10
def GD_1457 : ℕ := 0x10
def EL_1457 : List (ℕ × ℕ) := [(M_1295, 7)]
def A_1457 : List Rec := [(0xd02082080880808220008000d430c30c0c8484832010c0c1, 0, 0), (0x1224024000880084000000003236036004c804a40830a102, 0, 0), (0x802490008088880000200080a4a49124c0888c6314200080, 0, 0), (0x100000000000040180040032592480088888ce53c106043, 0, 0), (0x6db6db6d4444400000000000, 0x1, 0), (0x48000000880000420820c180da000000880000420820c180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1457 : datOK FU GOAL cols Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 EL_1457 A_1457 = true := by
  decide +kernel
theorem n_1457 : A_1457.Nodup := by
  decide +kernel
def X_1457 : List (List Rec × ℕ) := (startsN Q PA_1457 LIM_1457 GD_1457 7 A_1457).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1457_0 : (X_1457.drop 0).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true := by
  decide +kernel
theorem s_1457 : (startsN Q PA_1457 LIM_1457 GD_1457 7 A_1457).all (fun l => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 l 0) = true :=
  starts_of Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 A_1457 R_1457_0
theorem e1457 : LB FU GOAL cols M_1457 8 :=
  entry FU GOAL cols Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 EL_1457 A_1457 ⟨e1295, trivial⟩ d_1457 n_1457 s_1457
def PA_2019 : ℕ := 0x200000000080024000b2000
def Tg_2019 : ℕ := 0x200000000080024082b2102
def Tn_2019 : ℕ := 0x204004001080124000f2000000000000000000000000000
def LIM_2019 : ℕ := 0x10
def GD_2019 : ℕ := 0x10
def EL_2019 : List (ℕ × ℕ) := [(M_2010, 4)]
def A_2019 : List Rec := [(0x4000000080120000a00000000000000080020002b0000, 0, 0x1), (0x1000020000920000000000000080024080b2002, 0, 0), (0x1000100000700000200000000000000082b0100, 0, 0), (0x20400400008000400000000020000000008002408202102, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2019 : datOK FU GOAL cols Q M_2019 PA_2019 Tg_2019 Tn_2019 LIM_2019 GD_2019 4 EL_2019 A_2019 = true := by
  decide +kernel
theorem n_2019 : A_2019.Nodup := by
  decide +kernel
def X_2019 : List (List Rec × ℕ) := (startsN Q PA_2019 LIM_2019 GD_2019 4 A_2019).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2019_0 : (X_2019.drop 0).all (fun c => !goN Q M_2019 PA_2019 Tg_2019 Tn_2019 LIM_2019 GD_2019 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2019 : (startsN Q PA_2019 LIM_2019 GD_2019 4 A_2019).all (fun l => !goN Q M_2019 PA_2019 Tg_2019 Tn_2019 LIM_2019 GD_2019 4 l 0) = true :=
  starts_of Q M_2019 PA_2019 Tg_2019 Tn_2019 LIM_2019 GD_2019 4 A_2019 R_2019_0
theorem e2019 : LB FU GOAL cols M_2019 5 :=
  entry FU GOAL cols Q M_2019 PA_2019 Tg_2019 Tn_2019 LIM_2019 GD_2019 4 EL_2019 A_2019 ⟨e2010, trivial⟩ d_2019 n_2019 s_2019
def PA_2118 : ℕ := 0x400200200010000000000
def Tg_2118 : ℕ := 0x400200200010000200000
def Tn_2118 : ℕ := 0x400200208010000020000000000000000000000000000
def LIM_2118 : ℕ := 0
def GD_2118 : ℕ := 0
def EL_2118 : List (ℕ × ℕ) := []
def A_2118 : List Rec := [(0x200200000000000000000400200200010000000000, 0, 0), (0x10000020000000000000200010000200000, 0, 0), (0x400000008000000000000000400200000000000200000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2118 : datOK FU GOAL cols Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 EL_2118 A_2118 = true := by
  decide +kernel
theorem n_2118 : A_2118.Nodup := by
  decide +kernel
def X_2118 : List (List Rec × ℕ) := (startsN Q PA_2118 LIM_2118 GD_2118 3 A_2118).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2118_0 : (X_2118.drop 0).all (fun c => !goN Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 c.1 c.2) = true :=
  allF Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 (by decide +kernel)
theorem s_2118 : (startsN Q PA_2118 LIM_2118 GD_2118 3 A_2118).all (fun l => !goN Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 l 0) = true :=
  starts_of Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 A_2118 R_2118_0
theorem e2118 : LB FU GOAL cols M_2118 4 :=
  entry FU GOAL cols Q M_2118 PA_2118 Tg_2118 Tn_2118 LIM_2118 GD_2118 3 EL_2118 A_2118 trivial d_2118 n_2118 s_2118
def PA_2172 : ℕ := 0x200c002002080120000a0000
def Tg_2172 : ℕ := 0x200c002002080120002b0000
def Tn_2172 : ℕ := 0x200c002002080120000a0000000000000000000000000000
def LIM_2172 : ℕ := 0x10
def GD_2172 : ℕ := 0x10
def EL_2172 : List (ℕ × ℕ) := [(M_2118, 4)]
def A_2172 : List Rec := [(0x2008000000000020000800002008000000080020000b0000, 0x1, 0), (0x200800200200000000000000200c00200200010000000000, 0, 0), (0x100000200000008000002000100002b0000, 0, 0), (0x400000008000000000000200400200008002000200000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2172 : datOK FU GOAL cols Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 EL_2172 A_2172 = true := by
  decide +kernel
theorem n_2172 : A_2172.Nodup := by
  decide +kernel
def X_2172 : List (List Rec × ℕ) := (startsN Q PA_2172 LIM_2172 GD_2172 4 A_2172).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2172_0 : (X_2172.drop 0).all (fun c => !goN Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2172 : (startsN Q PA_2172 LIM_2172 GD_2172 4 A_2172).all (fun l => !goN Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 l 0) = true :=
  starts_of Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 A_2172 R_2172_0
theorem e2172 : LB FU GOAL cols M_2172 5 :=
  entry FU GOAL cols Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 EL_2172 A_2172 ⟨e2118, trivial⟩ d_2172 n_2172 s_2172
def PA_2181 : ℕ := 0x220e00e003480324000f2000
def Tg_2181 : ℕ := 0x220e00e003480324082f2102
def Tn_2181 : ℕ := 0x220e00e003480324000f2000000000000000000000000000
def LIM_2181 : ℕ := 0x4a31
def GD_2181 : ℕ := 0x4210
def EL_2181 : List (ℕ × ℕ) := [(M_2019, 5), (M_2172, 5), (M_2109, 4)]
def A_2181 : List Rec := [(0x200c002002080120000a0000200c002002080120002b0000, 0x400, 0x20), (0x200a00800100002000092000200a008001080024080b2002, 0x400, 0), (0x200a00a00240020000000000200e00e00340030000040000, 0x1, 0), (0x1000100000700000208008003000300082f0100, 0, 0), (0x20400400008000400000000220600600048002408202102, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2181 : datOK FU GOAL cols Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 EL_2181 A_2181 = true := by
  decide +kernel
theorem n_2181 : A_2181.Nodup := by
  decide +kernel
def X_2181 : List (List Rec × ℕ) := (startsN Q PA_2181 LIM_2181 GD_2181 6 A_2181).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2181_0 : (X_2181.drop 0).all (fun c => !goN Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 c.1 c.2) = true :=
  allF Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 (by decide +kernel)
theorem s_2181 : (startsN Q PA_2181 LIM_2181 GD_2181 6 A_2181).all (fun l => !goN Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 l 0) = true :=
  starts_of Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 A_2181 R_2181_0
theorem e2181 : LB FU GOAL cols M_2181 7 :=
  entry FU GOAL cols Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 EL_2181 A_2181 ⟨e2019, e2172, e2109, trivial⟩ d_2181 n_2181 s_2181
def PA_2184 : ℕ := 0x2b8e38e3c34b4b64dc2f213e
def Tg_2184 : ℕ := 0x2b8e38e3c34b4b64dc2f213e
def Tn_2184 : ℕ := 0x2b8e38e3c34b4b64dc2f61bf000000000000000000000000
def LIM_2184 : ℕ := 0x10
def GD_2184 : ℕ := 0x10
def EL_2184 : List (ℕ × ℕ) := [(M_2181, 7)]
def A_2184 : List Rec := [(0x220e00e003480324000f2000220e00e003480324082f2102, 0, 0x1), (0x208c3020c20a0920442a00a8208c3020c20a0960542b002c, 0, 0), (0x218a2882010100601c096027218a2882810908641c0b202e, 0, 0), (0x208a28a24242420080000000298e38e343434300c0040010, 0, 0), (0x8000000810101404827419c0a08208283030340c82f013c, 0, 0), (0xb04104180080844182041832b861861c04848641c202102, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2184 : datOK FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 EL_2184 A_2184 = true := by
  decide +kernel
theorem n_2184 : A_2184.Nodup := by
  decide +kernel
def X_2184 : List (List Rec × ℕ) := (startsN Q PA_2184 LIM_2184 GD_2184 7 A_2184).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2184_0 : (X_2184.drop 0).all (fun c => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2184 : (startsN Q PA_2184 LIM_2184 GD_2184 7 A_2184).all (fun l => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 l 0) = true :=
  starts_of Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 A_2184 R_2184_0
theorem e2184 : LB FU GOAL cols M_2184 8 :=
  entry FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 EL_2184 A_2184 ⟨e2181, trivial⟩ d_2184 n_2184 s_2184
def PA_2121 : ℕ := 0x410204202010040200000
def Tg_2121 : ℕ := 0x410204202010040200000
def Tn_2121 : ℕ := 0x41020c20a090040220088000000000000000000000000
def LIM_2121 : ℕ := 0x10
def GD_2121 : ℕ := 0x10
def EL_2121 : List (ℕ × ℕ) := [(M_2118, 4)]
def A_2121 : List Rec := [(0x400200208010000020000000400200200010000200000, 0, 0x1), (0x204202000000000000000410204202010040000000, 0, 0), (0x8000010040220088000000000202010040200000, 0, 0), (0x410008008080000200080000410204000000000200000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2121 : datOK FU GOAL cols Q M_2121 PA_2121 Tg_2121 Tn_2121 LIM_2121 GD_2121 4 EL_2121 A_2121 = true := by
  decide +kernel
theorem n_2121 : A_2121.Nodup := by
  decide +kernel
def X_2121 : List (List Rec × ℕ) := (startsN Q PA_2121 LIM_2121 GD_2121 4 A_2121).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2121_0 : (X_2121.drop 0).all (fun c => !goN Q M_2121 PA_2121 Tg_2121 Tn_2121 LIM_2121 GD_2121 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2121 : (startsN Q PA_2121 LIM_2121 GD_2121 4 A_2121).all (fun l => !goN Q M_2121 PA_2121 Tg_2121 Tn_2121 LIM_2121 GD_2121 4 l 0) = true :=
  starts_of Q M_2121 PA_2121 Tg_2121 Tn_2121 LIM_2121 GD_2121 4 A_2121 R_2121_0
theorem e2121 : LB FU GOAL cols M_2121 5 :=
  entry FU GOAL cols Q M_2121 PA_2121 Tg_2121 Tn_2121 LIM_2121 GD_2121 4 EL_2121 A_2121 ⟨e2118, trivial⟩ d_2121 n_2121 s_2121
def PA_2123 : ℕ := 0x802491246222110840200080
def Tg_2123 : ℕ := 0x802491246222110a40200080
def Tn_2123 : ℕ := 0x80249124e2aa990840a20488000000000000000000000000
def LIM_2123 : ℕ := 0x10
def GD_2123 : ℕ := 0x10
def EL_2123 : List (ℕ × ℕ) := [(M_2121, 5)]
def A_2123 : List Rec := [(0x8020810420a0900800800400802081042020100a00000080, 0x1, 0), (0x2401202288110000820000002401202200110000200000, 0, 0), (0x1246222000000000000002491246222110840000000, 0, 0), (0x8000110840a20488800000002222110a40200080, 0, 0), (0x802490008088880000200080802491244000000200200080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2123 : datOK FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 = true := by
  decide +kernel
theorem n_2123 : A_2123.Nodup := by
  decide +kernel
def X_2123 : List (List Rec × ℕ) := (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2123_0 : (X_2123.drop 0).all (fun c => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2123 : (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).all (fun l => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 l 0) = true :=
  starts_of Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 A_2123 R_2123_0
theorem e2123 : LB FU GOAL cols M_2123 6 :=
  entry FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 ⟨e2121, trivial⟩ d_2123 n_2123 s_2123
def PA_2177 : ℕ := 0xa4edb124e2aa9d2946aa14a8
def Tg_2177 : ℕ := 0xa4edb124e2aa9d6b56eb16ac
def Tn_2177 : ℕ := 0xa4edb124e2aa9d2946aa14a8000000000000000000000000
def LIM_2177 : ℕ := 0x10
def GD_2177 : ℕ := 0x10
def EL_2177 : List (ℕ × ℕ) := [(M_2123, 6)]
def A_2177 : List Rec := [(0x8461810420a09409028014008461810420a0940b02c01680, 0, 0), (0x206c012022881520028a0000206c01202288152002eb0000, 0, 0), (0x24c92000000004210608102024c9200080888c6116cb162c, 0x1, 0), (0x24c92124622200000000000024edb1246222110840000000, 0, 0), (0x8000110840a2048880492000a222114a42eb16ac, 0, 0), (0x802490008088880000200080a4a49124c0888c6314200080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2177 : datOK FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 6 EL_2177 A_2177 = true := by
  decide +kernel
theorem n_2177 : A_2177.Nodup := by
  decide +kernel
def X_2177 : List (List Rec × ℕ) := (startsN Q PA_2177 LIM_2177 GD_2177 6 A_2177).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2177_0 : (X_2177.drop 0).all (fun c => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 6 c.1 c.2) = true := by
  decide +kernel
theorem s_2177 : (startsN Q PA_2177 LIM_2177 GD_2177 6 A_2177).all (fun l => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 6 l 0) = true :=
  starts_of Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 6 A_2177 R_2177_0
theorem e2177 : LB FU GOAL cols M_2177 7 :=
  entry FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 6 EL_2177 A_2177 ⟨e2123, trivial⟩ d_2177 n_2177 s_2177
def PA_2131 : ℕ := 0xd020830c2424301a01008800
def Tg_2131 : ℕ := 0xd020830c2424301a01008880
def Tn_2131 : ℕ := 0xd020830c2ca4b09a21808c00000000000000000000000000
def LIM_2131 : ℕ := 0x10
def GD_2131 : ℕ := 0x10
def EL_2131 : List (ℕ × ℕ) := [(M_2125, 5)]
def A_2131 : List Rec := [(0x102003002480308001800000102003002400300001008000, 0x1, 0), (0x8020810420a0900800800400802081042020100a00000080, 0, 0), (0x10424242010000000004020830c2424301801000800, 0, 0), (0x400000000800100a01808c00d00000002020301a01008880, 0, 0), (0xd02082080880808220008000d020830c0404000200008080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2131 : datOK FU GOAL cols Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 EL_2131 A_2131 = true := by
  decide +kernel
theorem n_2131 : A_2131.Nodup := by
  decide +kernel
def X_2131 : List (List Rec × ℕ) := (startsN Q PA_2131 LIM_2131 GD_2131 5 A_2131).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2131_0 : (X_2131.drop 0).all (fun c => !goN Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2131 : (startsN Q PA_2131 LIM_2131 GD_2131 5 A_2131).all (fun l => !goN Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 l 0) = true :=
  starts_of Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 A_2131 R_2131_0
theorem e2131 : LB FU GOAL cols M_2131 6 :=
  entry FU GOAL cols Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 EL_2131 A_2131 ⟨e2125, trivial⟩ d_2131 n_2131 s_2131
def PA_2132 : ℕ := 0xda24936d6666731ac1248990
def Tg_2132 : ℕ := 0xda24936d6666731ac1248990
def Tn_2132 : ℕ := 0xda24936deeeefb9ee1a68d98000000000000000000000000
def LIM_2132 : ℕ := 0x10
def GD_2132 : ℕ := 0x10
def EL_2132 : List (ℕ × ℕ) := [(M_2131, 6)]
def A_2132 : List Rec := [(0xd020830c2ca4b09a21808c00d020830c2424301a01008880, 0, 0x1), (0x1224036026c8338401860000122403602640330001248100, 0, 0), (0x80249124e2aa990840a20488802491246222110a40200080, 0, 0), (0x12466666210800000004824936d66667318c1040810, 0, 0), (0x480000008800110a41a68d98da0000002222331ac1248990, 0, 0), (0xda2492498888888620208180da24936d4444400200208180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2132 : datOK FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 EL_2132 A_2132 = true := by
  decide +kernel
theorem n_2132 : A_2132.Nodup := by
  decide +kernel
def X_2132 : List (List Rec × ℕ) := (startsN Q PA_2132 LIM_2132 GD_2132 6 A_2132).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2132_0 : (X_2132.drop 0).all (fun c => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 c.1 c.2) = true := by
  decide +kernel
theorem s_2132 : (startsN Q PA_2132 LIM_2132 GD_2132 6 A_2132).all (fun l => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 l 0) = true :=
  starts_of Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 A_2132 R_2132_0
theorem e2132 : LB FU GOAL cols M_2132 7 :=
  entry FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 EL_2132 A_2132 ⟨e2131, trivial⟩ d_2132 n_2132 s_2132
def PA_1942 : ℕ := 0x400000001810100a01c08e00
def Tg_1942 : ℕ := 0xd04104103830301a03c0de80
def Tn_1942 : ℕ := 0x400000001810100a01c08e00000000000000000000000000
def LIM_1942 : ℕ := 0x10
def GD_1942 : ℕ := 0x10
def EL_1942 : List (ℕ × ℕ) := [(M_1936, 5)]
def A_1942 : List Rec := [(0x1000100001c00000104004003000300003c08000, 0x1, 0), (0x100800800400804100002020100a02c01680, 0, 0), (0x1010000000400200004104101810000002c05600, 0, 0), (0x404104103030301801000800, 0, 0), (0x400000000800000200008000d0000000080000020000c080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1942 : datOK FU GOAL cols Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 5 EL_1942 A_1942 = true := by
  decide +kernel
theorem n_1942 : A_1942.Nodup := by
  decide +kernel
def X_1942 : List (List Rec × ℕ) := (startsN Q PA_1942 LIM_1942 GD_1942 5 A_1942).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1942_0 : (X_1942.drop 0).all (fun c => !goN Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1942 : (startsN Q PA_1942 LIM_1942 GD_1942 5 A_1942).all (fun l => !goN Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 5 l 0) = true :=
  starts_of Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 5 A_1942 R_1942_0
theorem e1942 : LB FU GOAL cols M_1942 6 :=
  entry FU GOAL cols Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 5 EL_1942 A_1942 ⟨e1936, trivial⟩ d_1942 n_1942 s_1942
def PA_1943 : ℕ := 0x480000009911114a49e7cf9c
def Tg_1943 : ℕ := 0xda492492bb33335acbefdfbc
def Tn_1943 : ℕ := 0x480000009911114a49e7cf9c000000000000000000000000
def LIM_1943 : ℕ := 0x10
def GD_1943 : ℕ := 0x10
def EL_1943 : List (ℕ × ℕ) := [(M_1942, 6)]
def A_1943 : List Rec := [(0x400000001810100a01c08e00d04104103830301a03c0de80, 0, 0x1), (0x1100110001c7000012480480330033000bef8100, 0, 0), (0x8000110840a2048880492000a222114a42eb16ac, 0, 0), (0x111100400841420400492492991100400acb562c, 0, 0), (0x4849249233333318c1040810, 0, 0), (0x48000000880000420820c180da000000880000420820c180, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1943 : datOK FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 EL_1943 A_1943 = true := by
  decide +kernel
theorem n_1943 : A_1943.Nodup := by
  decide +kernel
def X_1943 : List (List Rec × ℕ) := (startsN Q PA_1943 LIM_1943 GD_1943 6 A_1943).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1943_0 : (X_1943.drop 0).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 c.1 c.2) = true := by
  decide +kernel
theorem s_1943 : (startsN Q PA_1943 LIM_1943 GD_1943 6 A_1943).all (fun l => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 l 0) = true :=
  starts_of Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 A_1943 R_1943_0
theorem e1943 : LB FU GOAL cols M_1943 7 :=
  entry FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 EL_1943 A_1943 ⟨e1942, trivial⟩ d_1943 n_1943 s_1943
def PA_2110 : ℕ := 0x100002000400200001000000
def Tg_2110 : ℕ := 0x100002000400200001008000
def Tn_2110 : ℕ := 0x100002000400208001000000000000000000000000000000
def LIM_2110 : ℕ := 0
def GD_2110 : ℕ := 0
def EL_2110 : List (ℕ × ℕ) := []
def A_2110 : List Rec := [(0x400200000000000000002000400200001000000, 0, 0), (0x1000000100000000000200001008000, 0, 0), (0x100002000000008000000000100002000400000000008000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2110 : datOK FU GOAL cols Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 EL_2110 A_2110 = true := by
  decide +kernel
theorem n_2110 : A_2110.Nodup := by
  decide +kernel
def X_2110 : List (List Rec × ℕ) := (startsN Q PA_2110 LIM_2110 GD_2110 3 A_2110).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2110_0 : (X_2110.drop 0).all (fun c => !goN Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 c.1 c.2) = true :=
  allF Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 (by decide +kernel)
theorem s_2110 : (startsN Q PA_2110 LIM_2110 GD_2110 3 A_2110).all (fun l => !goN Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 l 0) = true :=
  starts_of Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 A_2110 R_2110_0
theorem e2110 : LB FU GOAL cols M_2110 4 :=
  entry FU GOAL cols Q M_2110 PA_2110 Tg_2110 Tn_2110 LIM_2110 GD_2110 3 EL_2110 A_2110 trivial d_2110 n_2110 s_2110
def PA_2182 : ℕ := 0x107007003480348003d00000
def Tg_2182 : ℕ := 0x107007003480348003d08000
def Tn_2182 : ℕ := 0x107007003480348003d00000000000000000000000000000
def LIM_2182 : ℕ := 0x251
def GD_2182 : ℕ := 0x210
def EL_2182 : List (ℕ × ℕ) := [(M_2020, 5), (M_2110, 4)]
def A_2182 : List Rec := [(0x6001002080140002800000006001002080140002c00000, 0x20, 0), (0x5004001000040002500000005004001080048002d00000, 0x20, 0), (0x5005002400200000000000007007003400300001000000, 0x1, 0), (0x1000100001c00000104004003000300003c08000, 0, 0), (0x102002000080008000000000103003000480048000108000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2182 : datOK FU GOAL cols Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 EL_2182 A_2182 = true := by
  decide +kernel
theorem n_2182 : A_2182.Nodup := by
  decide +kernel
def X_2182 : List (List Rec × ℕ) := (startsN Q PA_2182 LIM_2182 GD_2182 6 A_2182).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2182_0 : (X_2182.drop 0).all (fun c => !goN Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 c.1 c.2) = true :=
  allF Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 (by decide +kernel)
theorem s_2182 : (startsN Q PA_2182 LIM_2182 GD_2182 6 A_2182).all (fun l => !goN Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 l 0) = true :=
  starts_of Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 A_2182 R_2182_0
theorem e2182 : LB FU GOAL cols M_2182 7 :=
  entry FU GOAL cols Q M_2182 PA_2182 Tg_2182 Tn_2182 LIM_2182 GD_2182 6 EL_2182 A_2182 ⟨e2020, e2110, trivial⟩ d_2182 n_2182 s_2182
def PA_2159 : ℕ := 0x25db6c92111104611e597267
def Tg_2159 : ℕ := 0x25db6c9299998ce53edb766f
def Tn_2159 : ℕ := 0x25db6c92111104611e597267000000000000000000000000
def LIM_2159 : ℕ := 0x10
def GD_2159 : ℕ := 0x10
def EL_2159 : List (ℕ × ℕ) := [(M_2153, 5)]
def A_2159 : List Rec := [(0x45144101010040102501240045144101890848122d05641, 0, 0), (0x205a04801100042002592000205a0480118804a40adb2002, 0x1, 0), (0x24c92000000004210608102024c9200080888c6116cb162c, 0, 0), (0x24db6c92000000000000000025db6c921111000000000000, 0, 0), (0x111100400841420400492492991100400acb562c, 0, 0), (0x100000000000040180040032592480088888ce53c106043, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2159 : datOK FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 EL_2159 A_2159 = true := by
  decide +kernel
theorem n_2159 : A_2159.Nodup := by
  decide +kernel
def X_2159 : List (List Rec × ℕ) := (startsN Q PA_2159 LIM_2159 GD_2159 5 A_2159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2159_0 : (X_2159.drop 0).all (fun c => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2159 : (startsN Q PA_2159 LIM_2159 GD_2159 5 A_2159).all (fun l => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 l 0) = true :=
  starts_of Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 A_2159 R_2159_0
theorem e2159 : LB FU GOAL cols M_2159 6 :=
  entry FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 EL_2159 A_2159 ⟨e2153, trivial⟩ d_2159 n_2159 s_2159
def PA_1214 : ℕ := 0x48000000880000420820c180
def Tg_1214 : ℕ := 0xda000000880000420820c180
def Tn_1214 : ℕ := 0x48000000880000420820c180000000000000000000000000
def LIM_1214 : ℕ := 0x10
def GD_1214 : ℕ := 0x10
def EL_1214 : List (ℕ × ℕ) := [(M_1208, 5)]
def A_1214 : List Rec := [(0x400000000800000200008000d0000000080000020000c080, 0, 0), (0x120000000000000008208100, 0x1, 0), (0x8000000000200080800000008000004200200080, 0, 0), (0x4008004000000000008800004008004000, 0, 0), (0x480000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1214 : datOK FU GOAL cols Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 5 EL_1214 A_1214 = true := by
  decide +kernel
theorem n_1214 : A_1214.Nodup := by
  decide +kernel
def X_1214 : List (List Rec × ℕ) := (startsN Q PA_1214 LIM_1214 GD_1214 5 A_1214).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1214_0 : (X_1214.drop 0).all (fun c => !goN Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1214 : (startsN Q PA_1214 LIM_1214 GD_1214 5 A_1214).all (fun l => !goN Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 5 l 0) = true :=
  starts_of Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 5 A_1214 R_1214_0
theorem e1214 : LB FU GOAL cols M_1214 6 :=
  entry FU GOAL cols Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 5 EL_1214 A_1214 ⟨e1208, trivial⟩ d_1214 n_1214 s_1214
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0x52939ce7294a31
def GD_top : ℕ := 0x42108421084210
def EL_top : List (ℕ × ℕ) := [(M_2180, 9), (M_2024, 9), (M_2168, 8), (M_1457, 8), (M_2184, 8), (M_2177, 7), (M_2132, 7), (M_1943, 7), (M_2182, 7), (M_2159, 6), (M_1214, 6)]
def A_top : List Rec := [(0xd471c71c3cb4b49b23d09e40d471c71c3cb4b49b23d0dec1, 0x100000, 0x10000000000), (0x327e07e037c837a403df2000327e07e037c837a40bffa102, 0x1, 0x10000000000), (0xa4edb124e2aa9d2946aa14a8a4edb124e2aa9d6b56eb16ac, 0x400, 0x2000000), (0x25db6c92111104611e59726725db6c9299998ce53edb766f, 0x40000000, 0x200000000000), (0x24db6db666666210800000006dffffff77777318c1040810, 0x20, 0), (0x480000009911114a49e7cf9cda492492bb33335acbefdfbc, 0, 0x4000800000000), (0xdb249249888888c63820c183ffb6db6dcccccce73c30e1c3, 0, 0x4000000008000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel
theorem n_top : A_top.Nodup := by
  decide +kernel
def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))
def X_top_s0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 9 (X_top.getD 0 ([], 0)).1 (X_top.getD 0 ([], 0)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_s0_4 : (X_top_s0.drop 18).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_3 : ((X_top_s0.drop 13).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_3 : (X_top_s0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 13 5 C_top_s0_3 R_top_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_2 : ((X_top_s0.drop 11).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_2 : (X_top_s0.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 11 2 C_top_s0_2 R_top_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_1 : ((X_top_s0.drop 6).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_1 : (X_top_s0.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 6 5 C_top_s0_1 R_top_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_0 : ((X_top_s0.drop 0).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_0 : (X_top_s0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 0 6 C_top_s0_0 R_top_s0_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_1 : (X_top.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0 : finN Tg_top Tn_top (X_top.getD 0 ([], 0)).1 = false := by
  decide +kernel
theorem C_top_0 : ((X_top.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 X_top 0 F_top_0 R_top_s0_0
theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  all_step X_top _ 0 1 C_top_0 R_top_1
theorem s_top : (startsN Q PA_top LIM_top GD_top 10 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 A_top R_top_0
theorem etop : LB FU GOAL cols FU 11 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e2180, e2024, e2168, e1457, e2184, e2177, e2132, e1943, e2182, e2159, e1214, trivial⟩ d_top n_top s_top
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 13]⟩], 17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 7 target 11 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem samp : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k := by
  decide +kernel
theorem lower (s : ℕ) (h : HasCircuitSize 7 target s) : 11 ≤ s :=
  lowerVal7_mono FU GOAL Q2 11 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop s h
end PEqualNP.Outside.V_meta_112744__k11
theorem PEqualNP.Outside.V_meta_112744__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345133193762614395529949414948864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345133193762614395529949414948864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112744__k11.upper, PEqualNP.Outside.V_meta_112744__k11.lower⟩
