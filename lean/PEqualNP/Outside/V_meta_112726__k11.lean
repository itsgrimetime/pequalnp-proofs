import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_112726__k11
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
def M_1776 : ℕ := 0x400004000040000000844480800004000040040200800500
def M_1778 : ℕ := 0x40004400084000000084468880004400084105020088578a
def M_2021 : ℕ := 0xc00044c618c82102089c76c88000444218c1051228d8f7ca
def M_1920 : ℕ := 0x400004000040000080844000400004080000040080040000
def M_1922 : ℕ := 0x4000440008400060808442084000450800010440800c400a
def M_1938 : ℕ := 0x400004000044000880844480c00804080044040280840500
def M_482 : ℕ := 0x4006880844688004801080014016a808c578a
def M_1940 : ℕ := 0x400044000844006880844688c04845080855056a808c578a
def M_2010 : ℕ := 0x800000060000000200100480800000020040000220900500
def M_2172 : ℕ := 0x800800160004000a00100480800800160044000220900500
def M_2019 : ℕ := 0xc000040600c02002009444c08000040200c0040220908540
def M_2181 : ℕ := 0xc018041e00c4a00a809444c0c018041e00c4a402a0948540
def M_2165 : ℕ := 0x4090450818e8a060808c62484090450810a9a440804ce04a
def M_2174 : ℕ := 0x804802d60014010a08101480804802d60854013a28901780
def M_725 : ℕ := 0xd803180034816a889c76c8004801080014016a808c578a
def M_2183 : ℕ := 0xc0d847de18fca16a889c76c8c0d847de18fda57aa8dcf7ca
def M_2142 : ℕ := 0x40410000000000022200100040410010000100002000000
def M_2148 : ℕ := 0x40c10000000000222300100040c10030004100222900500
def M_2175 : ℕ := 0x860c10160504100a32300581860c10170544180222900500
def M_1995 : ℕ := 0x408010000040222b4c150000004030080040220908540
def M_1752 : ℕ := 0x10000040002a44110000004010000040200800500
def M_1914 : ℕ := 0x10000040002a44110000814090204140282860510
def M_2157 : ℕ := 0x41c38090200040222b4c150041c3c0b02841402a2968550
def M_1923 : ℕ := 0x4100040100400c0080864010410004080200040080060010
def M_1779 : ℕ := 0x4100040100400c0002a445918200040100400c0200800500
def M_1941 : ℕ := 0x4100040100441c0892a64591c308140902441c0282860510
def M_2022 : ℕ := 0xc3040c0701c02c0322b4c5d18200040300c00c0220908540
def M_2184 : ℕ := 0xc71c3c1f07c4bc0fb2b6c5d1c71c3c1f07c4bc07a2968550
def M_1754 : ℕ := 0x210001040002a54912000044210001050204a9450a
def M_1997 : ℕ := 0x248821000105122efde95200004463108105122cf9e54a
def M_458 : ℕ := 0x2a54912004911084204114287af4d1a
def M_2144 : ℕ := 0x242510000000001026200100242510210000100006210000
def M_2159 : ℕ := 0x24ffb929420105122efde95224fffd6b52851552afffed5a
def M_1925 : ℕ := 0x4900442108430c60c1874a1e4900450842010440810e481a
def M_1942 : ℕ := 0x80040200803006041010a0e184141204813416855295aaf
def M_323 : ℕ := 0x2a54f9f000000000000010204a957af
def M_1934 : ℕ := 0x4100812200581924910210856592a56a117a5
def M_1883 : ℕ := 0x900000000021800510200051b0000000002480050000025
def M_1943 : ℕ := 0x4900442108471c68d3a74f9fdb4955294a575d6ad7af5fbf
def M_2177 : ℕ := 0xb66d12d6a514511a3e3015a1b66d12f7ad56593a7eb117a5
def M_2185 : ℕ := 0x38e3c3e0f83b43f04d493a2e38e3c3e0f83b43f85d697aaf
def M_2168 : ℕ := 0x4992ed295aebaee5c1cfea5e4992ed0852a9a6c5814ee85a
def M_728 : ℕ := 0x24db3318c634d36edfbf7fff004911084214516ad7af5fbf
def cols : List ℕ := [0x38e3c3e0f83b43f04d493a2e38e3c3e0f83b43f85d697aaf, 0xc0d847de18fca16a889c76c8c0d847de18fda57aa8dcf7ca, 0xb66d12d6a514511a3e3015a1b66d12f7ad56593a7eb117a5, 0x24ffb929420105122efde95224fffd6b52851552afffed5a, 0x24db3318c634d26cd10200006dffbb9ce73cf2edd3060810, 0x4900442108471c68d3a74f9fdb4955294a575d6ad7af5fbf, 0xdb24cce739cb2c9120408000ffb6eef7bdebae952850a040]
def target (x : Fin 7 → Bool) : Bool :=
  (340282304885286969249761140715141726208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_1776 : ℕ := 0x4000040000000800400
def Tg_1776 : ℕ := 0x800004000040040200800500
def Tn_1776 : ℕ := 0x400004000040000000844480000000000000000000000000
def LIM_1776 : ℕ := 0
def GD_1776 : ℕ := 0
def EL_1776 : List (ℕ × ℕ) := []
def A_1776 : List Rec := [(0x480800000000040000200800500, 0, 0), (0x844000000004000000040200800500, 0, 0), (0x400004000040000000000000800004000040040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1776 : datOK FU GOAL cols Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 EL_1776 A_1776 = true := by
  decide +kernel
theorem n_1776 : A_1776.Nodup := by
  decide +kernel
def X_1776 : List (List Rec × ℕ) := (startsN Q PA_1776 LIM_1776 GD_1776 3 A_1776).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1776_0 : (X_1776.drop 0).all (fun c => !goN Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 c.1 c.2) = true :=
  allF Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 (by decide +kernel)
theorem s_1776 : (startsN Q PA_1776 LIM_1776 GD_1776 3 A_1776).all (fun l => !goN Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 l 0) = true :=
  starts_of Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 A_1776 R_1776_0
theorem e1776 : LB FU GOAL cols M_1776 4 :=
  entry FU GOAL cols Q M_1776 PA_1776 Tg_1776 Tn_1776 LIM_1776 GD_1776 3 EL_1776 A_1776 trivial d_1776 n_1776 s_1776
def PA_1778 : ℕ := 0x44000840000000804688
def Tg_1778 : ℕ := 0x80004400084105020088578a
def Tn_1778 : ℕ := 0x400044000840000000844688000000000000000000000000
def LIM_1778 : ℕ := 0x10
def GD_1778 : ℕ := 0x10
def EL_1778 : List (ℕ × ℕ) := [(M_1776, 4)]
def A_1778 : List Rec := [(0x4000080000000000020800004000080101000008528a, 0x1, 0), (0x480800000000840010200801780, 0, 0), (0x84400000004400000105020088450a, 0, 0), (0x400044000840000000000000800044000841040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1778 : datOK FU GOAL cols Q M_1778 PA_1778 Tg_1778 Tn_1778 LIM_1778 GD_1778 4 EL_1778 A_1778 = true := by
  decide +kernel
theorem n_1778 : A_1778.Nodup := by
  decide +kernel
def X_1778 : List (List Rec × ℕ) := (startsN Q PA_1778 LIM_1778 GD_1778 4 A_1778).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1778_0 : (X_1778.drop 0).all (fun c => !goN Q M_1778 PA_1778 Tg_1778 Tn_1778 LIM_1778 GD_1778 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1778 : (startsN Q PA_1778 LIM_1778 GD_1778 4 A_1778).all (fun l => !goN Q M_1778 PA_1778 Tg_1778 Tn_1778 LIM_1778 GD_1778 4 l 0) = true :=
  starts_of Q M_1778 PA_1778 Tg_1778 Tn_1778 LIM_1778 GD_1778 4 A_1778 R_1778_0
theorem e1778 : LB FU GOAL cols M_1778 5 :=
  entry FU GOAL cols Q M_1778 PA_1778 Tg_1778 Tn_1778 LIM_1778 GD_1778 4 EL_1778 A_1778 ⟨e1776, trivial⟩ d_1778 n_1778 s_1778
def PA_2021 : ℕ := 0x8000444218c00102089876c8
def Tg_2021 : ℕ := 0x8000444218c1051228d8f7ca
def Tn_2021 : ℕ := 0xc00044c618c82102089c76c8000000000000000000000000
def LIM_2021 : ℕ := 0x11
def GD_2021 : ℕ := 0x10
def EL_2021 : List (ℕ × ℕ) := [(M_1778, 5)]
def A_2021 : List Rec := [(0x40c0180801000808320800004040180101100848728a, 0, 0), (0x800000c60000010208101480800000420840011228901780, 0, 0), (0x102089c6040000044421081051228d8e54a, 0, 0), (0x40004400084000000084468880004400084105020088578a, 0, 0x1), (0xc00044c618c82000000000008000444218c104102850a040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2021 : datOK FU GOAL cols Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 EL_2021 A_2021 = true := by
  decide +kernel
theorem n_2021 : A_2021.Nodup := by
  decide +kernel
def X_2021 : List (List Rec × ℕ) := (startsN Q PA_2021 LIM_2021 GD_2021 6 A_2021).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2021_0 : (X_2021.drop 0).all (fun c => !goN Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 c.1 c.2) = true :=
  allF Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 (by decide +kernel)
theorem s_2021 : (startsN Q PA_2021 LIM_2021 GD_2021 6 A_2021).all (fun l => !goN Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 l 0) = true :=
  starts_of Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 A_2021 R_2021_0
theorem e2021 : LB FU GOAL cols M_2021 7 :=
  entry FU GOAL cols Q M_2021 PA_2021 Tg_2021 Tn_2021 LIM_2021 GD_2021 6 EL_2021 A_2021 ⟨e1778, trivial⟩ d_2021 n_2021 s_2021
def PA_1920 : ℕ := 0x400004000000000080040000
def Tg_1920 : ℕ := 0x400004080000040080040000
def Tn_1920 : ℕ := 0x400004000040000080844000000000000000000000000000
def LIM_1920 : ℕ := 0
def GD_1920 : ℕ := 0
def EL_1920 : List (ℕ × ℕ) := []
def A_1920 : List Rec := [(0x844000000004080000040080040000, 0, 0), (0x80000000400000080000000080040000, 0, 0), (0x400004000040000000000000400004000000040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1920 : datOK FU GOAL cols Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 EL_1920 A_1920 = true := by
  decide +kernel
theorem n_1920 : A_1920.Nodup := by
  decide +kernel
def X_1920 : List (List Rec × ℕ) := (startsN Q PA_1920 LIM_1920 GD_1920 3 A_1920).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1920_0 : (X_1920.drop 0).all (fun c => !goN Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 c.1 c.2) = true :=
  allF Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 (by decide +kernel)
theorem s_1920 : (startsN Q PA_1920 LIM_1920 GD_1920 3 A_1920).all (fun l => !goN Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 l 0) = true :=
  starts_of Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 A_1920 R_1920_0
theorem e1920 : LB FU GOAL cols M_1920 4 :=
  entry FU GOAL cols Q M_1920 PA_1920 Tg_1920 Tn_1920 LIM_1920 GD_1920 3 EL_1920 A_1920 trivial d_1920 n_1920 s_1920
def PA_1922 : ℕ := 0x400044000000004080044008
def Tg_1922 : ℕ := 0x4000450800010440800c400a
def Tn_1922 : ℕ := 0x400044000840006080844208000000000000000000000000
def LIM_1922 : ℕ := 0x10
def GD_1922 : ℕ := 0x10
def EL_1922 : List (ℕ × ℕ) := [(M_1920, 4)]
def A_1922 : List Rec := [(0x4000080000600000020800004100000100400008400a, 0x1, 0), (0x8440000000450800010440800c400a, 0, 0), (0x6080000000400001080000004080040000, 0, 0), (0x400044000840000000000000400044000001040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1922 : datOK FU GOAL cols Q M_1922 PA_1922 Tg_1922 Tn_1922 LIM_1922 GD_1922 4 EL_1922 A_1922 = true := by
  decide +kernel
theorem n_1922 : A_1922.Nodup := by
  decide +kernel
def X_1922 : List (List Rec × ℕ) := (startsN Q PA_1922 LIM_1922 GD_1922 4 A_1922).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1922_0 : (X_1922.drop 0).all (fun c => !goN Q M_1922 PA_1922 Tg_1922 Tn_1922 LIM_1922 GD_1922 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1922 : (startsN Q PA_1922 LIM_1922 GD_1922 4 A_1922).all (fun l => !goN Q M_1922 PA_1922 Tg_1922 Tn_1922 LIM_1922 GD_1922 4 l 0) = true :=
  starts_of Q M_1922 PA_1922 Tg_1922 Tn_1922 LIM_1922 GD_1922 4 A_1922 R_1922_0
theorem e1922 : LB FU GOAL cols M_1922 5 :=
  entry FU GOAL cols Q M_1922 PA_1922 Tg_1922 Tn_1922 LIM_1922 GD_1922 4 EL_1922 A_1922 ⟨e1920, trivial⟩ d_1922 n_1922 s_1922
def PA_1938 : ℕ := 0x400004000044000080840400
def Tg_1938 : ℕ := 0xc00804080044040280840500
def Tn_1938 : ℕ := 0x400004000044000880844480000000000000000000000000
def LIM_1938 : ℕ := 0x10
def GD_1938 : ℕ := 0x10
def EL_1938 : List (ℕ × ℕ) := [(M_1920, 4)]
def A_1938 : List Rec := [(0x4000800000480800800000044000200800500, 0x1, 0), (0x844000000804080004040280840500, 0, 0), (0x4000880000000400800080004000080040000, 0, 0), (0x400004000040000000000000c00004000040040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1938 : datOK FU GOAL cols Q M_1938 PA_1938 Tg_1938 Tn_1938 LIM_1938 GD_1938 4 EL_1938 A_1938 = true := by
  decide +kernel
theorem n_1938 : A_1938.Nodup := by
  decide +kernel
def X_1938 : List (List Rec × ℕ) := (startsN Q PA_1938 LIM_1938 GD_1938 4 A_1938).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1938_0 : (X_1938.drop 0).all (fun c => !goN Q M_1938 PA_1938 Tg_1938 Tn_1938 LIM_1938 GD_1938 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1938 : (startsN Q PA_1938 LIM_1938 GD_1938 4 A_1938).all (fun l => !goN Q M_1938 PA_1938 Tg_1938 Tn_1938 LIM_1938 GD_1938 4 l 0) = true :=
  starts_of Q M_1938 PA_1938 Tg_1938 Tn_1938 LIM_1938 GD_1938 4 A_1938 R_1938_0
theorem e1938 : LB FU GOAL cols M_1938 5 :=
  entry FU GOAL cols Q M_1938 PA_1938 Tg_1938 Tn_1938 LIM_1938 GD_1938 4 EL_1938 A_1938 ⟨e1920, trivial⟩ d_1938 n_1938 s_1938
def PA_482 : ℕ := 0x4006880844688
def Tg_482 : ℕ := 0x4801080014016a808c578a
def Tn_482 : ℕ := 0x4006880844688000000000000000000000000
def LIM_482 : ℕ := 0
def GD_482 : ℕ := 0
def EL_482 : List (ℕ × ℕ) := []
def A_482 : List Rec := [(0x600000020800400100001001680008528a, 0, 0), (0x4000800000480004800000014012a00801780, 0, 0), (0x8440000048010800040142808c450a, 0, 0), (0x4006880000000004801080014006880040000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_482 : datOK FU GOAL cols Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 EL_482 A_482 = true := by
  decide +kernel
theorem n_482 : A_482.Nodup := by
  decide +kernel
def X_482 : List (List Rec × ℕ) := (startsN Q PA_482 LIM_482 GD_482 4 A_482).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_482_0 : (X_482.drop 0).all (fun c => !goN Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 c.1 c.2) = true :=
  allF Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 (by decide +kernel)
theorem s_482 : (startsN Q PA_482 LIM_482 GD_482 4 A_482).all (fun l => !goN Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 l 0) = true :=
  starts_of Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 A_482 R_482_0
theorem e482 : LB FU GOAL cols M_482 5 :=
  entry FU GOAL cols Q M_482 PA_482 Tg_482 Tn_482 LIM_482 GD_482 4 EL_482 A_482 trivial d_482 n_482 s_482
def PA_1940 : ℕ := 0x400044000844006880844688
def Tg_1940 : ℕ := 0xc04845080855056a808c578a
def Tn_1940 : ℕ := 0x400044000844006880844688000000000000000000000000
def LIM_1940 : ℕ := 0x8c631
def GD_1940 : ℕ := 0x84210
def EL_1940 : List (ℕ × ℕ) := [(M_1778, 5), (M_1922, 5), (M_1938, 5), (M_482, 5)]
def A_1940 : List Rec := [(0x4000080000600000020800404100081101680008528a, 0x400, 0), (0x4000800000480804800000854012a00801780, 0x20, 0), (0x8440000048450800050542808c450a, 0, 0), (0x4006880000000404801080014006880040000, 0x1, 0), (0x400044000840000000000000c00044000841040000000000, 0x8000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1940 : datOK FU GOAL cols Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 EL_1940 A_1940 = true := by
  decide +kernel
theorem n_1940 : A_1940.Nodup := by
  decide +kernel
def X_1940 : List (List Rec × ℕ) := (startsN Q PA_1940 LIM_1940 GD_1940 6 A_1940).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1940_0 : (X_1940.drop 0).all (fun c => !goN Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 c.1 c.2) = true :=
  allF Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 (by decide +kernel)
theorem s_1940 : (startsN Q PA_1940 LIM_1940 GD_1940 6 A_1940).all (fun l => !goN Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 l 0) = true :=
  starts_of Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 A_1940 R_1940_0
theorem e1940 : LB FU GOAL cols M_1940 7 :=
  entry FU GOAL cols Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 6 EL_1940 A_1940 ⟨e1778, e1922, e1938, e482, trivial⟩ d_1940 n_1940 s_1940
def PA_2010 : ℕ := 0x800000020000000200100400
def Tg_2010 : ℕ := 0x800000020040000220900500
def Tn_2010 : ℕ := 0x800000060000000200100480000000000000000000000000
def LIM_2010 : ℕ := 0
def GD_2010 : ℕ := 0
def EL_2010 : List (ℕ × ℕ) := []
def A_2010 : List Rec := [(0x200100000000000020000000220900500, 0, 0), (0x480800000000040000200800500, 0, 0), (0x800000060000000000000000800000020040000020100000, 0, 0)]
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
def PA_2172 : ℕ := 0x800800160004000200100400
def Tg_2172 : ℕ := 0x800800160044000220900500
def Tn_2172 : ℕ := 0x800800160004000a00100480000000000000000000000000
def LIM_2172 : ℕ := 0x10
def GD_2172 : ℕ := 0x10
def EL_2172 : List (ℕ × ℕ) := [(M_2010, 4)]
def A_2172 : List Rec := [(0x800000000000200100000000800020004000220900500, 0, 0), (0x800100004000800000000000800140004000000000000, 0x1, 0), (0x4000800000480800800000044000200800500, 0, 0), (0x800000060000000000000000800000160040000020100000, 0, 0)]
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
  entry FU GOAL cols Q M_2172 PA_2172 Tg_2172 Tn_2172 LIM_2172 GD_2172 4 EL_2172 A_2172 ⟨e2010, trivial⟩ d_2172 n_2172 s_2172
def PA_2019 : ℕ := 0x8000040200c0000200900440
def Tg_2019 : ℕ := 0x8000040200c0040220908540
def Tn_2019 : ℕ := 0xc000040600c02002009444c0000000000000000000000000
def LIM_2019 : ℕ := 0x10
def GD_2019 : ℕ := 0x10
def EL_2019 : List (ℕ × ℕ) := [(M_2010, 4)]
def A_2019 : List Rec := [(0x800000060000000200100480800000020040000220900500, 0, 0x1), (0x200944040000004020080040220908540, 0, 0), (0x400004000040000000844480800004000040040200800500, 0, 0), (0xc000040600c02000000000008000040200c0040020108040, 0, 0)]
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
def PA_2181 : ℕ := 0xc018041e00c4a00280940440
def Tg_2181 : ℕ := 0xc018041e00c4a402a0948540
def Tn_2181 : ℕ := 0xc018041e00c4a00a809444c0000000000000000000000000
def LIM_2181 : ℕ := 0x4631
def GD_2181 : ℕ := 0x4210
def EL_2181 : List (ℕ × ℕ) := [(M_2172, 5), (M_2019, 5), (M_1938, 5)]
def A_2181 : List Rec := [(0x800800160004000a00100480800800160044000220900500, 0, 0x1), (0x18000800000002009440400018040a00840402a0948540, 0, 0), (0x18001800048008800000004018001c0004a00080040000, 0x20, 0), (0x400004000044000880844480c00804080044040280840500, 0, 0x400), (0xc000040600c0200000000000c010041600c0a40020108040, 0, 0)]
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
  entry FU GOAL cols Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 6 EL_2181 A_2181 ⟨e2172, e2019, e1938, trivial⟩ d_2181 n_2181 s_2181
def PA_2165 : ℕ := 0x4090450810a8a040800c6048
def Tg_2165 : ℕ := 0x4090450810a9a440804ce04a
def Tn_2165 : ℕ := 0x4090450818e8a060808c6248000000000000000000000000
def LIM_2165 : ℕ := 0
def GD_2165 : ℕ := 0
def EL_2165 : List (ℕ × ℕ) := []
def A_2165 : List Rec := [(0x804100182800600008220800804100102900400048600a, 0, 0), (0x90010800000000008c60400090450810810440804ce04a, 0, 0), (0x9001080020806080000000409001080028a04080040000, 0, 0), (0x4000440008400060808442084000450800010440800c400a, 0, 0), (0x4000440018c82000000000004090440010a9a4000040a040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2165 : datOK FU GOAL cols Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 EL_2165 A_2165 = true := by
  decide +kernel
theorem n_2165 : A_2165.Nodup := by
  decide +kernel
def X_2165 : List (List Rec × ℕ) := (startsN Q PA_2165 LIM_2165 GD_2165 5 A_2165).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2165_0 : (X_2165.drop 0).all (fun c => !goN Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 c.1 c.2) = true :=
  allF Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 (by decide +kernel)
theorem s_2165 : (startsN Q PA_2165 LIM_2165 GD_2165 5 A_2165).all (fun l => !goN Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 l 0) = true :=
  starts_of Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 A_2165 R_2165_0
theorem e2165 : LB FU GOAL cols M_2165 6 :=
  entry FU GOAL cols Q M_2165 PA_2165 Tg_2165 Tn_2165 LIM_2165 GD_2165 5 EL_2165 A_2165 trivial d_2165 n_2165 s_2165
def PA_2174 : ℕ := 0x804802d60014010a08101480
def Tg_2174 : ℕ := 0x804802d60854013a28901780
def Tn_2174 : ℕ := 0x804802d60014010a08101480000000000000000000000000
def LIM_2174 : ℕ := 0x10
def GD_2174 : ℕ := 0x10
def EL_2174 : List (ℕ × ℕ) := [(M_2172, 5)]
def A_2174 : List Rec := [(0x4002c00010010008001000004002c00810013808001280, 0x1, 0), (0x4800000000010208100000004800420004011228900500, 0, 0), (0x4802100014000800000000004802940014002800000000, 0, 0), (0x4000800000480804800000854012a00801780, 0, 0), (0x800000c60000000000000000800002d60840001028100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2174 : datOK FU GOAL cols Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 5 EL_2174 A_2174 = true := by
  decide +kernel
theorem n_2174 : A_2174.Nodup := by
  decide +kernel
def X_2174 : List (List Rec × ℕ) := (startsN Q PA_2174 LIM_2174 GD_2174 5 A_2174).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2174_0 : (X_2174.drop 0).all (fun c => !goN Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2174 : (startsN Q PA_2174 LIM_2174 GD_2174 5 A_2174).all (fun l => !goN Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 5 l 0) = true :=
  starts_of Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 5 A_2174 R_2174_0
theorem e2174 : LB FU GOAL cols M_2174 6 :=
  entry FU GOAL cols Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 5 EL_2174 A_2174 ⟨e2172, trivial⟩ d_2174 n_2174 s_2174
def PA_725 : ℕ := 0x4801080014016a808c5688
def Tg_725 : ℕ := 0x4801080014016a808c578a
def Tn_725 : ℕ := 0xd803180034816a889c76c8000000000000000000000000
def LIM_725 : ℕ := 0x10
def GD_725 : ℕ := 0x10
def EL_725 : List (ℕ × ℕ) := [(M_482, 5)]
def A_725 : List Rec := [(0xc00300003001600808320800400100001001680008528a, 0, 0), (0x4802100014010a08101480004800000014012a00801780, 0, 0), (0xd8010800000102089c60400048010800040142808c450a, 0, 0), (0xd803180034806880000000004801080014006880040000, 0, 0), (0x4006880844688004801080014016a808c578a, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_725 : datOK FU GOAL cols Q M_725 PA_725 Tg_725 Tn_725 LIM_725 GD_725 5 EL_725 A_725 = true := by
  decide +kernel
theorem n_725 : A_725.Nodup := by
  decide +kernel
def X_725 : List (List Rec × ℕ) := (startsN Q PA_725 LIM_725 GD_725 5 A_725).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_725_0 : (X_725.drop 0).all (fun c => !goN Q M_725 PA_725 Tg_725 Tn_725 LIM_725 GD_725 5 c.1 c.2) = true := by
  decide +kernel
theorem s_725 : (startsN Q PA_725 LIM_725 GD_725 5 A_725).all (fun l => !goN Q M_725 PA_725 Tg_725 Tn_725 LIM_725 GD_725 5 l 0) = true :=
  starts_of Q M_725 PA_725 Tg_725 Tn_725 LIM_725 GD_725 5 A_725 R_725_0
theorem e725 : LB FU GOAL cols M_725 6 :=
  entry FU GOAL cols Q M_725 PA_725 Tg_725 Tn_725 LIM_725 GD_725 5 EL_725 A_725 ⟨e482, trivial⟩ d_725 n_725 s_725
def PA_2183 : ℕ := 0xc0d847de18fca16a889c76c8
def Tg_2183 : ℕ := 0xc0d847de18fda57aa8dcf7ca
def Tn_2183 : ℕ := 0xc0d847de18fca16a889c76c8000000000000000000000000
def LIM_2183 : ℕ := 0x25294631
def GD_2183 : ℕ := 0x21084210
def EL_2183 : List (ℕ × ℕ) := [(M_2021, 7), (M_1940, 7), (M_2181, 7), (M_2165, 6), (M_2174, 6), (M_725, 6)]
def A_2183 : List Rec := [(0xc043c0183801600808320800c043c0183901780848728a, 0x400, 0), (0x804802d60014010a08101480804802d60854013a28901780, 0x8000, 0x100000), (0xd8010800000102089c604000d8454a10850552a8dce54a, 0, 0), (0xd80318003480688000000040d8039c003ca06880040000, 0x1, 0), (0x400044000844006880844688c04845080855056a808c578a, 0, 0x20), (0xc00044c618c8200000000000c09046d618e9a4102850a040, 0x2000000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2183 : datOK FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 EL_2183 A_2183 = true := by
  decide +kernel
theorem n_2183 : A_2183.Nodup := by
  decide +kernel
def X_2183 : List (List Rec × ℕ) := (startsN Q PA_2183 LIM_2183 GD_2183 8 A_2183).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2183_0 : (X_2183.drop 0).all (fun c => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 c.1 c.2) = true :=
  allF Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 (by decide +kernel)
theorem s_2183 : (startsN Q PA_2183 LIM_2183 GD_2183 8 A_2183).all (fun l => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 l 0) = true :=
  starts_of Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 A_2183 R_2183_0
theorem e2183 : LB FU GOAL cols M_2183 9 :=
  entry FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 8 EL_2183 A_2183 ⟨e2021, e1940, e2181, e2165, e2174, e725, trivial⟩ d_2183 n_2183 s_2183
def PA_2142 : ℕ := 0x40410000000000002000000
def Tg_2142 : ℕ := 0x40410010000100002000000
def Tn_2142 : ℕ := 0x40410000000000022200100000000000000000000000000
def LIM_2142 : ℕ := 0
def GD_2142 : ℕ := 0
def EL_2142 : List (ℕ × ℕ) := []
def A_2142 : List Rec := [(0x40010000000000000000000040410000000100002000000, 0, 0), (0x2200100000010010000100002000000, 0, 0), (0x400000000000020000000040400010000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2142 : datOK FU GOAL cols Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 EL_2142 A_2142 = true := by
  decide +kernel
theorem n_2142 : A_2142.Nodup := by
  decide +kernel
def X_2142 : List (List Rec × ℕ) := (startsN Q PA_2142 LIM_2142 GD_2142 3 A_2142).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2142_0 : (X_2142.drop 0).all (fun c => !goN Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 c.1 c.2) = true :=
  allF Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 (by decide +kernel)
theorem s_2142 : (startsN Q PA_2142 LIM_2142 GD_2142 3 A_2142).all (fun l => !goN Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 l 0) = true :=
  starts_of Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 A_2142 R_2142_0
theorem e2142 : LB FU GOAL cols M_2142 4 :=
  entry FU GOAL cols Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 EL_2142 A_2142 trivial d_2142 n_2142 s_2142
def PA_2148 : ℕ := 0x40c10000000000222100100
def Tg_2148 : ℕ := 0x40c10030004100222900500
def Tn_2148 : ℕ := 0x40c10000000000222300100000000000000000000000000
def LIM_2148 : ℕ := 0x10
def GD_2148 : ℕ := 0x10
def EL_2148 : List (ℕ × ℕ) := [(M_2142, 4)]
def A_2148 : List Rec := [(0x800000000000200100000000800020004000220900500, 0x1, 0), (0x40810000000000000000000040c10000004100002000000, 0, 0), (0x2200100000810010004100202800500, 0, 0), (0x400000000000020000000040400030000000020100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2148 : datOK FU GOAL cols Q M_2148 PA_2148 Tg_2148 Tn_2148 LIM_2148 GD_2148 4 EL_2148 A_2148 = true := by
  decide +kernel
theorem n_2148 : A_2148.Nodup := by
  decide +kernel
def X_2148 : List (List Rec × ℕ) := (startsN Q PA_2148 LIM_2148 GD_2148 4 A_2148).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2148_0 : (X_2148.drop 0).all (fun c => !goN Q M_2148 PA_2148 Tg_2148 Tn_2148 LIM_2148 GD_2148 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2148 : (startsN Q PA_2148 LIM_2148 GD_2148 4 A_2148).all (fun l => !goN Q M_2148 PA_2148 Tg_2148 Tn_2148 LIM_2148 GD_2148 4 l 0) = true :=
  starts_of Q M_2148 PA_2148 Tg_2148 Tn_2148 LIM_2148 GD_2148 4 A_2148 R_2148_0
theorem e2148 : LB FU GOAL cols M_2148 5 :=
  entry FU GOAL cols Q M_2148 PA_2148 Tg_2148 Tn_2148 LIM_2148 GD_2148 4 EL_2148 A_2148 ⟨e2142, trivial⟩ d_2148 n_2148 s_2148
def PA_2175 : ℕ := 0x860c10160504100222100500
def Tg_2175 : ℕ := 0x860c10170544180222900500
def Tn_2175 : ℕ := 0x860c10160504100a32300581000000000000000000000000
def LIM_2175 : ℕ := 0x231
def GD_2175 : ℕ := 0x210
def EL_2175 : List (ℕ × ℕ) := [(M_2172, 5), (M_2148, 5)]
def A_2175 : List Rec := [(0x800800160004000a00100480800800160044000220900500, 0, 0x1), (0x40c10000000000222300100040c10030004100222900500, 0, 0x20), (0x40810100404100810000000040c10140504100002000000, 0, 0), (0x4100812200581820810010044180202800500, 0, 0), (0x820400060100000020000000860400170540080020100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2175 : datOK FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 EL_2175 A_2175 = true := by
  decide +kernel
theorem n_2175 : A_2175.Nodup := by
  decide +kernel
def X_2175 : List (List Rec × ℕ) := (startsN Q PA_2175 LIM_2175 GD_2175 6 A_2175).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2175_0 : (X_2175.drop 0).all (fun c => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 c.1 c.2) = true :=
  allF Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 (by decide +kernel)
theorem s_2175 : (startsN Q PA_2175 LIM_2175 GD_2175 6 A_2175).all (fun l => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 l 0) = true :=
  starts_of Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 A_2175 R_2175_0
theorem e2175 : LB FU GOAL cols M_2175 7 :=
  entry FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 EL_2175 A_2175 ⟨e2172, e2148, trivial⟩ d_2175 n_2175 s_2175
def PA_1995 : ℕ := 0x10000040220908140
def Tg_1995 : ℕ := 0x4030080040220908540
def Tn_1995 : ℕ := 0x408010000040222b4c150000000000000000000000000
def LIM_1995 : ℕ := 0
def GD_1995 : ℕ := 0
def EL_1995 : List (ℕ × ℕ) := []
def A_1995 : List Rec := [(0x200944040000004020080040220908540, 0, 0), (0x400000000000222300100000000030000000220900500, 0, 0), (0x10000040002a44110000004010000040200800500, 0, 0), (0x408010000040020008000000004030080040020108040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1995 : datOK FU GOAL cols Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 EL_1995 A_1995 = true := by
  decide +kernel
theorem n_1995 : A_1995.Nodup := by
  decide +kernel
def X_1995 : List (List Rec × ℕ) := (startsN Q PA_1995 LIM_1995 GD_1995 4 A_1995).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1995_0 : (X_1995.drop 0).all (fun c => !goN Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 c.1 c.2) = true :=
  allF Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 (by decide +kernel)
theorem s_1995 : (startsN Q PA_1995 LIM_1995 GD_1995 4 A_1995).all (fun l => !goN Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 l 0) = true :=
  starts_of Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 A_1995 R_1995_0
theorem e1995 : LB FU GOAL cols M_1995 5 :=
  entry FU GOAL cols Q M_1995 PA_1995 Tg_1995 Tn_1995 LIM_1995 GD_1995 4 EL_1995 A_1995 trivial d_1995 n_1995 s_1995
def PA_1752 : ℕ := 0x10000040000800100
def Tg_1752 : ℕ := 0x4010000040200800500
def Tn_1752 : ℕ := 0x10000040002a44110000000000000000000000000
def LIM_1752 : ℕ := 0
def GD_1752 : ℕ := 0
def EL_1752 : List (ℕ × ℕ) := []
def A_1752 : List Rec := [(0x844000000004000000040200800500, 0, 0), (0x2200100000000010000000200800500, 0, 0), (0x10000040000000000000004010000040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1752 : datOK FU GOAL cols Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 EL_1752 A_1752 = true := by
  decide +kernel
theorem n_1752 : A_1752.Nodup := by
  decide +kernel
def X_1752 : List (List Rec × ℕ) := (startsN Q PA_1752 LIM_1752 GD_1752 3 A_1752).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1752_0 : (X_1752.drop 0).all (fun c => !goN Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 c.1 c.2) = true :=
  allF Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 (by decide +kernel)
theorem s_1752 : (startsN Q PA_1752 LIM_1752 GD_1752 3 A_1752).all (fun l => !goN Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 l 0) = true :=
  starts_of Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 A_1752 R_1752_0
theorem e1752 : LB FU GOAL cols M_1752 4 :=
  entry FU GOAL cols Q M_1752 PA_1752 Tg_1752 Tn_1752 LIM_1752 GD_1752 3 EL_1752 A_1752 trivial d_1752 n_1752 s_1752
def PA_1914 : ℕ := 0x10000040002840110
def Tg_1914 : ℕ := 0x814090204140282860510
def Tn_1914 : ℕ := 0x10000040002a44110000000000000000000000000
def LIM_1914 : ℕ := 0x10
def GD_1914 : ℕ := 0x10
def EL_1914 : List (ℕ × ℕ) := [(M_1752, 4)]
def A_1914 : List Rec := [(0x844000000804080004040280840500, 0, 0), (0x2200100000810010004100202800500, 0, 0), (0x810080204100082060010, 0x1, 0), (0x10000040000000000000004010000040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1914 : datOK FU GOAL cols Q M_1914 PA_1914 Tg_1914 Tn_1914 LIM_1914 GD_1914 4 EL_1914 A_1914 = true := by
  decide +kernel
theorem n_1914 : A_1914.Nodup := by
  decide +kernel
def X_1914 : List (List Rec × ℕ) := (startsN Q PA_1914 LIM_1914 GD_1914 4 A_1914).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1914_0 : (X_1914.drop 0).all (fun c => !goN Q M_1914 PA_1914 Tg_1914 Tn_1914 LIM_1914 GD_1914 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1914 : (startsN Q PA_1914 LIM_1914 GD_1914 4 A_1914).all (fun l => !goN Q M_1914 PA_1914 Tg_1914 Tn_1914 LIM_1914 GD_1914 4 l 0) = true :=
  starts_of Q M_1914 PA_1914 Tg_1914 Tn_1914 LIM_1914 GD_1914 4 A_1914 R_1914_0
theorem e1914 : LB FU GOAL cols M_1914 5 :=
  entry FU GOAL cols Q M_1914 PA_1914 Tg_1914 Tn_1914 LIM_1914 GD_1914 4 EL_1914 A_1914 ⟨e1752, trivial⟩ d_1914 n_1914 s_1914
def PA_2157 : ℕ := 0x41c38090200040222948150
def Tg_2157 : ℕ := 0x41c3c0b02841402a2968550
def Tn_2157 : ℕ := 0x41c38090200040222b4c150000000000000000000000000
def LIM_2157 : ℕ := 0x4631
def GD_2157 : ℕ := 0x4210
def EL_2157 : List (ℕ × ℕ) := [(M_2148, 5), (M_1995, 5), (M_1914, 5)]
def A_2157 : List Rec := [(0x18000800000002009440400018040a00840402a0948540, 0, 0), (0x40c10000000000222300100040c10030004100222900500, 0, 0x1), (0x41830080200000000000000041c38080204100082060010, 0x20, 0), (0x10000040002a44110000814090204140282860510, 0, 0x400), (0x40801000004002000800004142c030080040020108040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2157 : datOK FU GOAL cols Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 EL_2157 A_2157 = true := by
  decide +kernel
theorem n_2157 : A_2157.Nodup := by
  decide +kernel
def X_2157 : List (List Rec × ℕ) := (startsN Q PA_2157 LIM_2157 GD_2157 6 A_2157).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2157_0 : (X_2157.drop 0).all (fun c => !goN Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 c.1 c.2) = true :=
  allF Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 (by decide +kernel)
theorem s_2157 : (startsN Q PA_2157 LIM_2157 GD_2157 6 A_2157).all (fun l => !goN Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 l 0) = true :=
  starts_of Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 A_2157 R_2157_0
theorem e2157 : LB FU GOAL cols M_2157 7 :=
  entry FU GOAL cols Q M_2157 PA_2157 Tg_2157 Tn_2157 LIM_2157 GD_2157 6 EL_2157 A_2157 ⟨e2148, e1995, e1914, trivial⟩ d_2157 n_2157 s_2157
def PA_1923 : ℕ := 0x410004000000040080060010
def Tg_1923 : ℕ := 0x410004080200040080060010
def Tn_1923 : ℕ := 0x4100040100400c0080864010000000000000000000000000
def LIM_1923 : ℕ := 0x10
def GD_1923 : ℕ := 0x10
def EL_1923 : List (ℕ × ℕ) := [(M_1920, 4)]
def A_1923 : List Rec := [(0x400004000040000080844000400004080000040080040000, 0, 0x1), (0x10000040000844010000004080200040080060010, 0, 0), (0x80020000410000080200000080060010, 0, 0), (0x4100040100400c0000000000410004000000040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1923 : datOK FU GOAL cols Q M_1923 PA_1923 Tg_1923 Tn_1923 LIM_1923 GD_1923 4 EL_1923 A_1923 = true := by
  decide +kernel
theorem n_1923 : A_1923.Nodup := by
  decide +kernel
def X_1923 : List (List Rec × ℕ) := (startsN Q PA_1923 LIM_1923 GD_1923 4 A_1923).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1923_0 : (X_1923.drop 0).all (fun c => !goN Q M_1923 PA_1923 Tg_1923 Tn_1923 LIM_1923 GD_1923 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1923 : (startsN Q PA_1923 LIM_1923 GD_1923 4 A_1923).all (fun l => !goN Q M_1923 PA_1923 Tg_1923 Tn_1923 LIM_1923 GD_1923 4 l 0) = true :=
  starts_of Q M_1923 PA_1923 Tg_1923 Tn_1923 LIM_1923 GD_1923 4 A_1923 R_1923_0
theorem e1923 : LB FU GOAL cols M_1923 5 :=
  entry FU GOAL cols Q M_1923 PA_1923 Tg_1923 Tn_1923 LIM_1923 GD_1923 4 EL_1923 A_1923 ⟨e1920, trivial⟩ d_1923 n_1923 s_1923
def PA_1779 : ℕ := 0x40100400c0000800500
def Tg_1779 : ℕ := 0x8200040100400c0200800500
def Tn_1779 : ℕ := 0x4100040100400c0002a44591000000000000000000000000
def LIM_1779 : ℕ := 0x10
def GD_1779 : ℕ := 0x10
def EL_1779 : List (ℕ × ℕ) := [(M_1776, 4)]
def A_1779 : List Rec := [(0x400004000040000000844480800004000040040200800500, 0, 0x1), (0x2200581820000010040080200800500, 0, 0), (0x10000040002a44110000004010000040200800500, 0, 0), (0x4100040100400c00000000008200040100400c0000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1779 : datOK FU GOAL cols Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 4 EL_1779 A_1779 = true := by
  decide +kernel
theorem n_1779 : A_1779.Nodup := by
  decide +kernel
def X_1779 : List (List Rec × ℕ) := (startsN Q PA_1779 LIM_1779 GD_1779 4 A_1779).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1779_0 : (X_1779.drop 0).all (fun c => !goN Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1779 : (startsN Q PA_1779 LIM_1779 GD_1779 4 A_1779).all (fun l => !goN Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 4 l 0) = true :=
  starts_of Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 4 A_1779 R_1779_0
theorem e1779 : LB FU GOAL cols M_1779 5 :=
  entry FU GOAL cols Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 4 EL_1779 A_1779 ⟨e1776, trivial⟩ d_1779 n_1779 s_1779
def PA_1941 : ℕ := 0x4100040100441c0082860510
def Tg_1941 : ℕ := 0xc308140902441c0282860510
def Tn_1941 : ℕ := 0x4100040100441c0892a64591000000000000000000000000
def LIM_1941 : ℕ := 0x8c631
def GD_1941 : ℕ := 0x84210
def EL_1941 : List (ℕ × ℕ) := [(M_1938, 5), (M_1923, 5), (M_1914, 5), (M_1779, 5)]
def A_1941 : List Rec := [(0x400004000044000880844480c00804080044040280840500, 0, 0x1), (0x4100812200581820810010044180202800500, 0x20, 0), (0x10000040002a44110000814090204140282860510, 0, 0x400), (0x4100890020000410810080204100082060010, 0x8000, 0), (0x4100040100400c0000000000c300040100400c0000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1941 : datOK FU GOAL cols Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 EL_1941 A_1941 = true := by
  decide +kernel
theorem n_1941 : A_1941.Nodup := by
  decide +kernel
def X_1941 : List (List Rec × ℕ) := (startsN Q PA_1941 LIM_1941 GD_1941 6 A_1941).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1941_0 : (X_1941.drop 0).all (fun c => !goN Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 c.1 c.2) = true :=
  allF Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 (by decide +kernel)
theorem s_1941 : (startsN Q PA_1941 LIM_1941 GD_1941 6 A_1941).all (fun l => !goN Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 l 0) = true :=
  starts_of Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 A_1941 R_1941_0
theorem e1941 : LB FU GOAL cols M_1941 7 :=
  entry FU GOAL cols Q M_1941 PA_1941 Tg_1941 Tn_1941 LIM_1941 GD_1941 6 EL_1941 A_1941 ⟨e1938, e1923, e1914, e1779, trivial⟩ d_1941 n_1941 s_1941
def PA_2022 : ℕ := 0x8200040300c00c0220908540
def Tg_2022 : ℕ := 0x8200040300c00c0220908540
def Tn_2022 : ℕ := 0xc3040c0701c02c0322b4c5d1000000000000000000000000
def LIM_2022 : ℕ := 0x10
def GD_2022 : ℕ := 0x10
def EL_2022 : List (ℕ × ℕ) := [(M_2019, 5)]
def A_2022 : List Rec := [(0xc000040600c02002009444c08000040200c0040220908540, 0, 0x1), (0x820400060100000222300581820000030040080220900500, 0, 0), (0x408010000040222b4c150000004030080040220908540, 0, 0), (0x4100040100400c0002a445918200040100400c0200800500, 0, 0), (0xc3040c0701c02c01200080008200040300c00c0020108040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2022 : datOK FU GOAL cols Q M_2022 PA_2022 Tg_2022 Tn_2022 LIM_2022 GD_2022 5 EL_2022 A_2022 = true := by
  decide +kernel
theorem n_2022 : A_2022.Nodup := by
  decide +kernel
def X_2022 : List (List Rec × ℕ) := (startsN Q PA_2022 LIM_2022 GD_2022 5 A_2022).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2022_0 : (X_2022.drop 0).all (fun c => !goN Q M_2022 PA_2022 Tg_2022 Tn_2022 LIM_2022 GD_2022 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2022 : (startsN Q PA_2022 LIM_2022 GD_2022 5 A_2022).all (fun l => !goN Q M_2022 PA_2022 Tg_2022 Tn_2022 LIM_2022 GD_2022 5 l 0) = true :=
  starts_of Q M_2022 PA_2022 Tg_2022 Tn_2022 LIM_2022 GD_2022 5 A_2022 R_2022_0
theorem e2022 : LB FU GOAL cols M_2022 6 :=
  entry FU GOAL cols Q M_2022 PA_2022 Tg_2022 Tn_2022 LIM_2022 GD_2022 5 EL_2022 A_2022 ⟨e2019, trivial⟩ d_2022 n_2022 s_2022
def PA_2184 : ℕ := 0xc71c3c1f07c4bc07a2968550
def Tg_2184 : ℕ := 0xc71c3c1f07c4bc07a2968550
def Tn_2184 : ℕ := 0xc71c3c1f07c4bc0fb2b6c5d1000000000000000000000000
def LIM_2184 : ℕ := 0x128c631
def GD_2184 : ℕ := 0x1084210
def EL_2184 : List (ℕ × ℕ) := [(M_2181, 7), (M_2175, 7), (M_2157, 7), (M_1941, 7), (M_2022, 6)]
def A_2184 : List Rec := [(0xc018041e00c4a00a809444c0c018041e00c4a402a0948540, 0, 0x1), (0x860c10160504100a32300581860c10170544180222900500, 0, 0x20), (0x41c38090200040222b4c150041c3c0b02841402a2968550, 0, 0x400), (0x41830180604900c90020000451c381c0704b00582060010, 0x100000, 0), (0x4100040100441c0892a64591c308140902441c0282860510, 0, 0x8000), (0xc3040c0701c02c0120008000c7142c1705c0ac0520108040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2184 : datOK FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 EL_2184 A_2184 = true := by
  decide +kernel
theorem n_2184 : A_2184.Nodup := by
  decide +kernel
def X_2184 : List (List Rec × ℕ) := (startsN Q PA_2184 LIM_2184 GD_2184 8 A_2184).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2184_0 : (X_2184.drop 0).all (fun c => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 c.1 c.2) = true :=
  allF Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 (by decide +kernel)
theorem s_2184 : (startsN Q PA_2184 LIM_2184 GD_2184 8 A_2184).all (fun l => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 l 0) = true :=
  starts_of Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 A_2184 R_2184_0
theorem e2184 : LB FU GOAL cols M_2184 9 :=
  entry FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 EL_2184 A_2184 ⟨e2181, e2175, e2157, e1941, e2022, trivial⟩ d_2184 n_2184 s_2184
def PA_1754 : ℕ := 0x210001040000a14102
def Tg_1754 : ℕ := 0x44210001050204a9450a
def Tn_1754 : ℕ := 0x210001040002a54912000000000000000000000000
def LIM_1754 : ℕ := 0x10
def GD_1754 : ℕ := 0x10
def EL_1754 : List (ℕ × ℕ) := [(M_1752, 4)]
def A_1754 : List Rec := [(0x20000100000001080200004020000101000429400a, 0x1, 0), (0x84400000004400000105020088450a, 0, 0), (0x2200100000000210000010204a10500, 0, 0), (0x210001040000000000000044210001040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1754 : datOK FU GOAL cols Q M_1754 PA_1754 Tg_1754 Tn_1754 LIM_1754 GD_1754 4 EL_1754 A_1754 = true := by
  decide +kernel
theorem n_1754 : A_1754.Nodup := by
  decide +kernel
def X_1754 : List (List Rec × ℕ) := (startsN Q PA_1754 LIM_1754 GD_1754 4 A_1754).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1754_0 : (X_1754.drop 0).all (fun c => !goN Q M_1754 PA_1754 Tg_1754 Tn_1754 LIM_1754 GD_1754 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1754 : (startsN Q PA_1754 LIM_1754 GD_1754 4 A_1754).all (fun l => !goN Q M_1754 PA_1754 Tg_1754 Tn_1754 LIM_1754 GD_1754 4 l 0) = true :=
  starts_of Q M_1754 PA_1754 Tg_1754 Tn_1754 LIM_1754 GD_1754 4 A_1754 R_1754_0
theorem e1754 : LB FU GOAL cols M_1754 5 :=
  entry FU GOAL cols Q M_1754 PA_1754 Tg_1754 Tn_1754 LIM_1754 GD_1754 4 EL_1754 A_1754 ⟨e1752, trivial⟩ d_1754 n_1754 s_1754
def PA_1997 : ℕ := 0x21000105122cf9e142
def Tg_1997 : ℕ := 0x4463108105122cf9e54a
def Tn_1997 : ℕ := 0x248821000105122efde952000000000000000000000000
def LIM_1997 : ℕ := 0x231
def GD_1997 : ℕ := 0x210
def EL_1997 : List (ℕ × ℕ) := [(M_1995, 5), (M_1754, 5)]
def A_1997 : List Rec := [(0x208020000101100c49280200004060100101100c69600a, 0x1, 0), (0x102089c6040000044421081051228d8e54a, 0, 0), (0x240000000001122e30010000000063000001122cb10500, 0, 0), (0x210001040002a54912000044210001050204a9450a, 0, 0x20), (0x248821000104102040800000004463108104102850a040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1997 : datOK FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 EL_1997 A_1997 = true := by
  decide +kernel
theorem n_1997 : A_1997.Nodup := by
  decide +kernel
def X_1997 : List (List Rec × ℕ) := (startsN Q PA_1997 LIM_1997 GD_1997 6 A_1997).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1997_0 : (X_1997.drop 0).all (fun c => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 c.1 c.2) = true :=
  allF Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 (by decide +kernel)
theorem s_1997 : (startsN Q PA_1997 LIM_1997 GD_1997 6 A_1997).all (fun l => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 l 0) = true :=
  starts_of Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 A_1997 R_1997_0
theorem e1997 : LB FU GOAL cols M_1997 7 :=
  entry FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 6 EL_1997 A_1997 ⟨e1995, e1754, trivial⟩ d_1997 n_1997 s_1997
def PA_458 : ℕ := 0x2a54912
def Tg_458 : ℕ := 0x4911084204114287af4d1a
def Tn_458 : ℕ := 0x2a54912000000000000000000000000
def LIM_458 : ℕ := 0
def GD_458 : ℕ := 0
def EL_458 : List (ℕ × ℕ) := []
def A_458 : List Rec := [(0x1080200410100400001400529480a, 0, 0), (0x8440000048010800040142808c450a, 0, 0), (0x2200100004910000004110206a10500, 0, 0), (0x4911084204104083060810, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_458 : datOK FU GOAL cols Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 EL_458 A_458 = true := by
  decide +kernel
theorem n_458 : A_458.Nodup := by
  decide +kernel
def X_458 : List (List Rec × ℕ) := (startsN Q PA_458 LIM_458 GD_458 4 A_458).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_458_0 : (X_458.drop 0).all (fun c => !goN Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 c.1 c.2) = true :=
  allF Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 (by decide +kernel)
theorem s_458 : (startsN Q PA_458 LIM_458 GD_458 4 A_458).all (fun l => !goN Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 l 0) = true :=
  starts_of Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 A_458 R_458_0
theorem e458 : LB FU GOAL cols M_458 5 :=
  entry FU GOAL cols Q M_458 PA_458 Tg_458 Tn_458 LIM_458 GD_458 4 EL_458 A_458 trivial d_458 n_458 s_458
def PA_2144 : ℕ := 0x242510000000000006200000
def Tg_2144 : ℕ := 0x242510210000100006210000
def Tn_2144 : ℕ := 0x242510000000001026200100000000000000000000000000
def LIM_2144 : ℕ := 0x10
def GD_2144 : ℕ := 0x10
def EL_2144 : List (ℕ × ℕ) := [(M_2142, 4)]
def A_2144 : List Rec := [(0x202100000000001004000000202100200000000004210000, 0x1, 0), (0x240110000000000000000000242510000000100002000000, 0, 0), (0x2200100000110210000100006210000, 0, 0), (0x2400000000001020000000242400210000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2144 : datOK FU GOAL cols Q M_2144 PA_2144 Tg_2144 Tn_2144 LIM_2144 GD_2144 4 EL_2144 A_2144 = true := by
  decide +kernel
theorem n_2144 : A_2144.Nodup := by
  decide +kernel
def X_2144 : List (List Rec × ℕ) := (startsN Q PA_2144 LIM_2144 GD_2144 4 A_2144).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2144_0 : (X_2144.drop 0).all (fun c => !goN Q M_2144 PA_2144 Tg_2144 Tn_2144 LIM_2144 GD_2144 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2144 : (startsN Q PA_2144 LIM_2144 GD_2144 4 A_2144).all (fun l => !goN Q M_2144 PA_2144 Tg_2144 Tn_2144 LIM_2144 GD_2144 4 l 0) = true :=
  starts_of Q M_2144 PA_2144 Tg_2144 Tn_2144 LIM_2144 GD_2144 4 A_2144 R_2144_0
theorem e2144 : LB FU GOAL cols M_2144 5 :=
  entry FU GOAL cols Q M_2144 PA_2144 Tg_2144 Tn_2144 LIM_2144 GD_2144 4 EL_2144 A_2144 ⟨e2142, trivial⟩ d_2144 n_2144 s_2144
def PA_2159 : ℕ := 0x24ffb929420105122efde952
def Tg_2159 : ℕ := 0x24fffd6b52851552afffed5a
def Tn_2159 : ℕ := 0x24ffb929420105122efde952000000000000000000000000
def LIM_2159 : ℕ := 0x139ce31
def GD_2159 : ℕ := 0x1084210
def EL_2159 : List (ℕ × ℕ) := [(M_2157, 7), (M_1997, 7), (M_458, 5), (M_1914, 5), (M_2144, 5)]
def A_2159 : List Rec := [(0x20e38120400101100c49280220e3c160500101500d69680a, 0x8001, 0), (0xd8010800000102089c604000d8454a10850552a8dce54a, 0x100000, 0), (0x246d1000000001122e300100246d1063000411122eb10500, 0, 0x100000), (0x24db3108420000000000000024ffb9084204104083060810, 0x20, 0), (0x210001040002a54912004955294205154287af4d1a, 0, 0x8400), (0x248821000104102040800024b6ec63108104102850a040, 0x400, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2159 : datOK FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 EL_2159 A_2159 = true := by
  decide +kernel
theorem n_2159 : A_2159.Nodup := by
  decide +kernel
def X_2159 : List (List Rec × ℕ) := (startsN Q PA_2159 LIM_2159 GD_2159 8 A_2159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2159_0 : (X_2159.drop 0).all (fun c => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 c.1 c.2) = true :=
  allF Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 (by decide +kernel)
theorem s_2159 : (startsN Q PA_2159 LIM_2159 GD_2159 8 A_2159).all (fun l => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 l 0) = true :=
  starts_of Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 A_2159 R_2159_0
theorem e2159 : LB FU GOAL cols M_2159 9 :=
  entry FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 EL_2159 A_2159 ⟨e2157, e1997, e458, e1914, e2144, trivial⟩ d_2159 n_2159 s_2159
def PA_1925 : ℕ := 0x49004400000104408106481a
def Tg_1925 : ℕ := 0x4900450842010440810e481a
def Tn_1925 : ℕ := 0x4900442108430c60c1874a1e000000000000000000000000
def LIM_1925 : ℕ := 0x10
def GD_1925 : ℕ := 0x10
def EL_1925 : List (ℕ × ℕ) := [(M_1923, 5)]
def A_1925 : List Rec := [(0x80040200803006041010a0e08004100400100400108480a, 0x1, 0), (0x4000440008400060808442084000450800010440800c400a, 0, 0), (0x2100010400008548120000450842010440810e481a, 0, 0), (0x60c1020000490001084200004081060810, 0, 0), (0x4900442108430c0000000000490044000001040000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1925 : datOK FU GOAL cols Q M_1925 PA_1925 Tg_1925 Tn_1925 LIM_1925 GD_1925 5 EL_1925 A_1925 = true := by
  decide +kernel
theorem n_1925 : A_1925.Nodup := by
  decide +kernel
def X_1925 : List (List Rec × ℕ) := (startsN Q PA_1925 LIM_1925 GD_1925 5 A_1925).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1925_0 : (X_1925.drop 0).all (fun c => !goN Q M_1925 PA_1925 Tg_1925 Tn_1925 LIM_1925 GD_1925 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1925 : (startsN Q PA_1925 LIM_1925 GD_1925 5 A_1925).all (fun l => !goN Q M_1925 PA_1925 Tg_1925 Tn_1925 LIM_1925 GD_1925 5 l 0) = true :=
  starts_of Q M_1925 PA_1925 Tg_1925 Tn_1925 LIM_1925 GD_1925 5 A_1925 R_1925_0
theorem e1925 : LB FU GOAL cols M_1925 6 :=
  entry FU GOAL cols Q M_1925 PA_1925 Tg_1925 Tn_1925 LIM_1925 GD_1925 5 EL_1925 A_1925 ⟨e1923, trivial⟩ d_1925 n_1925 s_1925
def PA_1942 : ℕ := 0x80040200803006041010a0e
def Tg_1942 : ℕ := 0x184141204813416855295aaf
def Tn_1942 : ℕ := 0x80040200803006041010a0e000000000000000000000000
def LIM_1942 : ℕ := 0
def GD_1942 : ℕ := 0
def EL_1942 : List (ℕ × ℕ) := []
def A_1942 : List Rec := [(0x4000080000600000020800404100081101680008528a, 0, 0), (0x1041002008124128542112a5, 0, 0), (0x20000100000001080200414120400101400529480a, 0, 0), (0x6041000000084101004010406851000800, 0, 0), (0x80040200803000000000000180040200803000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1942 : datOK FU GOAL cols Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 EL_1942 A_1942 = true := by
  decide +kernel
theorem n_1942 : A_1942.Nodup := by
  decide +kernel
def X_1942 : List (List Rec × ℕ) := (startsN Q PA_1942 LIM_1942 GD_1942 4 A_1942).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1942_0 : (X_1942.drop 0).all (fun c => !goN Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 c.1 c.2) = true :=
  allF Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 (by decide +kernel)
theorem s_1942 : (startsN Q PA_1942 LIM_1942 GD_1942 4 A_1942).all (fun l => !goN Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 l 0) = true :=
  starts_of Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 A_1942 R_1942_0
theorem e1942 : LB FU GOAL cols M_1942 5 :=
  entry FU GOAL cols Q M_1942 PA_1942 Tg_1942 Tn_1942 LIM_1942 GD_1942 4 EL_1942 A_1942 trivial d_1942 n_1942 s_1942
def PA_323 : ℕ := 0xa1478f
def Tg_323 : ℕ := 0x10204a957af
def Tn_323 : ℕ := 0x2a54f9f000000000000000000000000
def LIM_323 : ℕ := 0
def GD_323 : ℕ := 0
def EL_323 : List (ℕ × ℕ) := []
def A_323 : List Rec := [(0x10a0e0000000000000100042952af, 0, 0), (0x84468800000000000001020088578a, 0, 0), (0x2200581000000000000010204a117a5, 0, 0), (0x2a54912000000000000010204a9450a, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_323 : datOK FU GOAL cols Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 EL_323 A_323 = true := by
  decide +kernel
theorem n_323 : A_323.Nodup := by
  decide +kernel
def X_323 : List (List Rec × ℕ) := (startsN Q PA_323 LIM_323 GD_323 4 A_323).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_323_0 : (X_323.drop 0).all (fun c => !goN Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 c.1 c.2) = true :=
  allF Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 (by decide +kernel)
theorem s_323 : (startsN Q PA_323 LIM_323 GD_323 4 A_323).all (fun l => !goN Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 l 0) = true :=
  starts_of Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 A_323 R_323_0
theorem e323 : LB FU GOAL cols M_323 5 :=
  entry FU GOAL cols Q M_323 PA_323 Tg_323 Tn_323 LIM_323 GD_323 4 EL_323 A_323 trivial d_323 n_323 s_323
def PA_1934 : ℕ := 0x4100812200581
def Tg_1934 : ℕ := 0x924910210856592a56a117a5
def Tn_1934 : ℕ := 0x4100812200581000000000000000000000000
def LIM_1934 : ℕ := 0
def GD_1934 : ℕ := 0
def EL_1934 : List (ℕ × ℕ) := []
def A_1934 : List Rec := [(0x1041002008124128542112a5, 0, 0), (0x4000800000480804800000854012a00801780, 0, 0), (0x2200100004910210004110206a10500, 0, 0), (0x4100810000000004910000014502852000000, 0, 0), (0x920000210842080000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1934 : datOK FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 EL_1934 A_1934 = true := by
  decide +kernel
theorem n_1934 : A_1934.Nodup := by
  decide +kernel
def X_1934 : List (List Rec × ℕ) := (startsN Q PA_1934 LIM_1934 GD_1934 3 A_1934).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1934_0 : (X_1934.drop 0).all (fun c => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 c.1 c.2) = true :=
  allF Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 (by decide +kernel)
theorem s_1934 : (startsN Q PA_1934 LIM_1934 GD_1934 3 A_1934).all (fun l => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 l 0) = true :=
  starts_of Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 A_1934 R_1934_0
theorem e1934 : LB FU GOAL cols M_1934 4 :=
  entry FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 3 EL_1934 A_1934 trivial d_1934 n_1934 s_1934
def PA_1883 : ℕ := 0x90000000002080050000005
def Tg_1883 : ℕ := 0x1b0000000002480050000025
def Tn_1883 : ℕ := 0x90000000002180051020005000000000000000000000000
def LIM_1883 : ℕ := 0
def GD_1883 : ℕ := 0
def EL_1883 : List (ℕ × ℕ) := []
def A_1883 : List Rec := [(0x80000000002000041000004180000000002400050000025, 0, 0), (0x100010000001120000000002480050000025, 0, 0), (0x100051020000090000000000400050000000, 0, 0), (0x900000000020800000000001b0000000002080000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1883 : datOK FU GOAL cols Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 EL_1883 A_1883 = true := by
  decide +kernel
theorem n_1883 : A_1883.Nodup := by
  decide +kernel
def X_1883 : List (List Rec × ℕ) := (startsN Q PA_1883 LIM_1883 GD_1883 3 A_1883).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1883_0 : (X_1883.drop 0).all (fun c => !goN Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 c.1 c.2) = true :=
  allF Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 (by decide +kernel)
theorem s_1883 : (startsN Q PA_1883 LIM_1883 GD_1883 3 A_1883).all (fun l => !goN Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 l 0) = true :=
  starts_of Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 A_1883 R_1883_0
theorem e1883 : LB FU GOAL cols M_1883 4 :=
  entry FU GOAL cols Q M_1883 PA_1883 Tg_1883 Tn_1883 LIM_1883 GD_1883 3 EL_1883 A_1883 trivial d_1883 n_1883 s_1883
def PA_1943 : ℕ := 0x4900442108471c68d3a74f9f
def Tg_1943 : ℕ := 0xdb4955294a575d6ad7af5fbf
def Tn_1943 : ℕ := 0x4900442108471c68d3a74f9f000000000000000000000000
def LIM_1943 : ℕ := 0x2949ce739ca31
def GD_1943 : ℕ := 0x2108421084210
def EL_1943 : List (ℕ × ℕ) := [(M_1940, 7), (M_1941, 7), (M_1925, 6), (M_1942, 5), (M_1778, 5), (M_323, 5), (M_458, 5), (M_1754, 5), (M_1934, 4), (M_1883, 4)]
def A_1943 : List Rec := [(0x80040200803006041010a0e184141204813416855295aaf, 0x20, 0x8000), (0x400044000844006880844688c04845080855056a808c578a, 0x200000000000, 0x100001), (0x4100812200581924910210856592a56a117a5, 0x400, 0x10000000000), (0x210001040002a54912004955294205154287af4d1a, 0x200000000000, 0x840000000), (0x41068d10200004949110842145068d3060810, 0x802100000, 0), (0x4900442108430c0000000000db00442108430c0000000000, 0x42000000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1943 : datOK FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 EL_1943 A_1943 = true := by
  decide +kernel
theorem n_1943 : A_1943.Nodup := by
  decide +kernel
def X_1943 : List (List Rec × ℕ) := (startsN Q PA_1943 LIM_1943 GD_1943 8 A_1943).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1943_0 : (X_1943.drop 0).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 c.1 c.2) = true :=
  allF Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 (by decide +kernel)
theorem s_1943 : (startsN Q PA_1943 LIM_1943 GD_1943 8 A_1943).all (fun l => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 l 0) = true :=
  starts_of Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 A_1943 R_1943_0
theorem e1943 : LB FU GOAL cols M_1943 9 :=
  entry FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 EL_1943 A_1943 ⟨e1940, e1941, e1925, e1942, e1778, e323, e458, e1754, e1934, e1883, trivial⟩ d_1943 n_1943 s_1943
def PA_2177 : ℕ := 0xb66d12d6a514511a3e3015a1
def Tg_2177 : ℕ := 0xb66d12f7ad56593a7eb117a5
def Tn_2177 : ℕ := 0xb66d12d6a514511a3e3015a1000000000000000000000000
def LIM_2177 : ℕ := 0x10
def GD_2177 : ℕ := 0x10
def EL_2177 : List (ℕ × ℕ) := [(M_2175, 7)]
def A_2177 : List Rec := [(0x306102c0a01041100c001020306102e0a81241385c2112a5, 0x1, 0), (0x804802d60014010a08101480804802d60854013a28901780, 0, 0), (0x246d1000000001122e300100246d1063000411122eb10500, 0, 0), (0x244912108414500810000000246d1294a514502852000000, 0, 0), (0x4100812200581924910210856592a56a117a5, 0, 0), (0x922400c62100001020000000b62402f7ad42081028100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2177 : datOK FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 7 EL_2177 A_2177 = true := by
  decide +kernel
theorem n_2177 : A_2177.Nodup := by
  decide +kernel
def X_2177 : List (List Rec × ℕ) := (startsN Q PA_2177 LIM_2177 GD_2177 7 A_2177).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2177_0 : (X_2177.drop 0).all (fun c => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2177 : (startsN Q PA_2177 LIM_2177 GD_2177 7 A_2177).all (fun l => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 7 l 0) = true :=
  starts_of Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 7 A_2177 R_2177_0
theorem e2177 : LB FU GOAL cols M_2177 8 :=
  entry FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 7 EL_2177 A_2177 ⟨e2175, trivial⟩ d_2177 n_2177 s_2177
def PA_2185 : ℕ := 0x38e3c3e0f83b43f04d493a2e
def Tg_2185 : ℕ := 0x38e3c3e0f83b43f85d697aaf
def Tn_2185 : ℕ := 0x38e3c3e0f83b43f04d493a2e000000000000000000000000
def LIM_2185 : ℕ := 0
def GD_2185 : ℕ := 0
def EL_2185 : List (ℕ × ℕ) := []
def A_2185 : List Rec := [(0xc043c0183801600808320800c043c0183901780848728a, 0, 0), (0x306102c0a01041100c001020306102e0a81241385c2112a5, 0, 0), (0x20e38120400101100c49280220e3c160500101500d69680a, 0, 0), (0x20c30300c03042604100000028e38380e03842e851000800, 0, 0), (0x80040200803006041010a0e184141204813416855295aaf, 0, 0), (0x1820c0e0380b00900040000038a2c2e0b82b029008402000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2185 : datOK FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 EL_2185 A_2185 = true := by
  decide +kernel
theorem n_2185 : A_2185.Nodup := by
  decide +kernel
def X_2185 : List (List Rec × ℕ) := (startsN Q PA_2185 LIM_2185 GD_2185 6 A_2185).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2185_0 : (X_2185.drop 0).all (fun c => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 c.1 c.2) = true :=
  allF Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 (by decide +kernel)
theorem s_2185 : (startsN Q PA_2185 LIM_2185 GD_2185 6 A_2185).all (fun l => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 l 0) = true :=
  starts_of Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 A_2185 R_2185_0
theorem e2185 : LB FU GOAL cols M_2185 7 :=
  entry FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 EL_2185 A_2185 trivial d_2185 n_2185 s_2185
def PA_2168 : ℕ := 0x4992ed0852a9a6c5814ee85a
def Tg_2168 : ℕ := 0x4992ed0852a9a6c5814ee85a
def Tn_2168 : ℕ := 0x4992ed295aebaee5c1cfea5e000000000000000000000000
def LIM_2168 : ℕ := 0x10
def GD_2168 : ℕ := 0x10
def EL_2168 : List (ℕ × ℕ) := [(M_2165, 6)]
def A_2168 : List Rec := [(0x882c120582b02e041492a0e0882c100502902c00148680a, 0, 0), (0x4090450818e8a060808c62484090450810a9a440804ce04a, 0, 0x1), (0x92a9294201040000cde8520092ed0852810440814ee85a, 0, 0), (0x92210842208264c10200004992a9084228a2c581060810, 0, 0), (0x4900442108430c60c1874a1e4900450842010440810e481a, 0, 0), (0x4900cc2118cb2c81004080004992ec0010a9a6850040a040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2168 : datOK FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 EL_2168 A_2168 = true := by
  decide +kernel
theorem n_2168 : A_2168.Nodup := by
  decide +kernel
def X_2168 : List (List Rec × ℕ) := (startsN Q PA_2168 LIM_2168 GD_2168 6 A_2168).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2168_0 : (X_2168.drop 0).all (fun c => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 c.1 c.2) = true := by
  decide +kernel
theorem s_2168 : (startsN Q PA_2168 LIM_2168 GD_2168 6 A_2168).all (fun l => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 l 0) = true :=
  starts_of Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 A_2168 R_2168_0
theorem e2168 : LB FU GOAL cols M_2168 7 :=
  entry FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 EL_2168 A_2168 ⟨e2165, trivial⟩ d_2168 n_2168 s_2168
def PA_728 : ℕ := 0x4911084214516ad7af5fbf
def Tg_728 : ℕ := 0x4911084214516ad7af5fbf
def Tn_728 : ℕ := 0x24db3318c634d36edfbf7fff000000000000000000000000
def LIM_728 : ℕ := 0x10
def GD_728 : ℕ := 0x10
def EL_728 : List (ℕ × ℕ) := [(M_725, 6)]
def A_728 : List Rec := [(0x20c30300c03043604d093a2e004101004010416855295aaf, 0, 0), (0xd803180034816a889c76c8004801080014016a808c578a, 0, 0x1), (0x244912108414510a1e3015a1004910000014512a56a117a5, 0, 0), (0x24db3108420001020ebd6952004911084204114287af4d1a, 0, 0), (0x24db3318c634d26cd10200000049110842145068d3060810, 0, 0), (0x41068d3a74f9f004911084214516ad7af5fbf, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_728 : datOK FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 6 EL_728 A_728 = true := by
  decide +kernel
theorem n_728 : A_728.Nodup := by
  decide +kernel
def X_728 : List (List Rec × ℕ) := (startsN Q PA_728 LIM_728 GD_728 6 A_728).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_728_0 : (X_728.drop 0).all (fun c => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 6 c.1 c.2) = true := by
  decide +kernel
theorem s_728 : (startsN Q PA_728 LIM_728 GD_728 6 A_728).all (fun l => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 6 l 0) = true :=
  starts_of Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 6 A_728 R_728_0
theorem e728 : LB FU GOAL cols M_728 7 :=
  entry FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 6 EL_728 A_728 ⟨e725, trivial⟩ d_728 n_728 s_728
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0x139ce728c631
def GD_top : ℕ := 0x108421084210
def EL_top : List (ℕ × ℕ) := [(M_2183, 9), (M_2184, 9), (M_2159, 9), (M_1943, 9), (M_2177, 8), (M_2185, 7), (M_2168, 7), (M_728, 7), (M_2021, 7)]
def A_top : List Rec := [(0x38e3c3e0f83b43f04d493a2e38e3c3e0f83b43f85d697aaf, 0x20, 0x2000000), (0xc0d847de18fca16a889c76c8c0d847de18fda57aa8dcf7ca, 0, 0x10000000001), (0xb66d12d6a514511a3e3015a1b66d12f7ad56593a7eb117a5, 0x40000000, 0x100000), (0x24ffb929420105122efde95224fffd6b52851552afffed5a, 0, 0x400), (0x24db3318c634d26cd10200006dffbb9ce73cf2edd3060810, 0x10000000000, 0), (0x4900442108471c68d3a74f9fdb4955294a575d6ad7af5fbf, 0, 0x8000), (0xdb24cce739cb2c9120408000ffb6eef7bdebae952850a040, 0x800000000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel
theorem n_top : A_top.Nodup := by
  decide +kernel
def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 (by decide +kernel)
theorem s_top : (startsN Q PA_top LIM_top GD_top 10 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 A_top R_top_0
theorem etop : LB FU GOAL cols FU 11 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e2183, e2184, e2159, e1943, e2177, e2185, e2168, e728, e2021, trivial⟩ d_top n_top s_top
def wit : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [16, 12]⟩], 17⟩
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
end PEqualNP.Outside.V_meta_112726__k11
theorem PEqualNP.Outside.V_meta_112726__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885286969249761140715141726208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885286969249761140715141726208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112726__k11.upper, PEqualNP.Outside.V_meta_112726__k11.lower⟩
