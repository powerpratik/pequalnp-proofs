import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30743_aux

inductive Cert where
  | leaf (P Q : List ℕ) (i j : ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.pow 2 u)

def bit (T l : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div T (Nat.pow 2 l)) 2) 1

theorem bit_eq_testBit (T l : ℕ) : bit T l = T.testBit l := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| 2 ^ u).testBit l = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if Nat.beq x a then true else memNat x as

theorem memNat_true {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    unfold memNat at h
    cases hq : Nat.beq x a
    · rw [hq] at h; exact List.mem_cons_of_mem a (memNat_true h)
    · exact (Nat.eq_of_beq_eq_true hq) ▸ List.mem_cons_self

theorem sub_of_land {R G : ℕ} (h : Nat.beq (Nat.land R G) R = true) :
    ∀ l, R.testBit l = true → G.testBit l = true := by
  intro l hl
  have heq : Nat.land R G = R := Nat.eq_of_beq_eq_true h
  have htb : (R &&& G).testBit l = R.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

def chainCodes : List ℕ → List ℕ
  | x :: y :: r => (32 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (32 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 32 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (32 * v + w)) X && chk n N a b no G (setBit X (32 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (32 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (32 * z + y)) ∨ lastD P = z
  | [], _, z, hz => by cases hz
  | [x], _, z, hz => by
    right
    simp only [List.mem_singleton] at hz
    rw [hz]; rfl
  | x :: y :: r, h, z, hz => by
    simp only [chainCodes, List.mem_cons, forall_eq_or_imp] at h
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact Or.inl ⟨y, by simp, h.1⟩
    · rcases chain_closed C (y :: r) h.2 z hz2 with ⟨y2, hy2, ha⟩ | hl
      · exact Or.inl ⟨y2, List.mem_cons_of_mem _ hy2, ha⟩
      · right
        simpa only [lastD] using hl

theorem lasso_closed (n a : ℕ) (C : ℕ → Prop)
    (P : List ℕ) (i : ℕ) (h : lassoOK n a P i = true) (hC : ∀ c ∈ lassoCodes P i, C c) :
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (32 * z + y) := by
  simp only [lassoOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hh, hi⟩, hr⟩ := h
  have hi2 : i < P.length := Nat.le_of_ble_eq_true hi
  simp only [lassoCodes, List.mem_cons, forall_eq_or_imp] at hC
  refine ⟨?_, fun z hz => Nat.le_of_ble_eq_true (hr z hz), ?_⟩
  · cases P with
    | nil => exact Bool.noConfusion hh
    | cons x r =>
      have hx : x = a := Nat.eq_of_beq_eq_true hh
      rw [← hx]; exact List.mem_cons_self
  · intro z hz
    rcases chain_closed C P hC.2 z hz with h1 | h2
    · exact h1
    · refine ⟨P.getD i 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        exact List.getElem_mem hi2
      · rw [← h2]; exact hC.1

theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hcl : ∀ z ∈ S, ∃ y ∈ S, y ∈ M.getD z []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ t, p t ∈ S ∧ p (t + 1) ∈ M.getD (p t) [] := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ S then Classical.choose (hcl x h) else x
  have hf : ∀ x, x ∈ S → f x ∈ S ∧ f x ∈ M.getD x [] := by
    intro x hx
    have hs := Classical.choose_spec (hcl x hx)
    simp only [f]
    split
    · exact hs
    · next h2 => exact absurd hx h2
  have hin : ∀ t, f^[t] a ∈ S := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun t => f^[t] a, rfl, fun t => ⟨hin t, ?_⟩⟩
  show f^[t + 1] a ∈ M.getD (f^[t] a) []
  rw [Function.iterate_succ_apply']; exact (hf _ (hin t)).2

theorem mask_mem : ∀ (P : List ℕ) (acc x : ℕ),
    (acc.testBit x = true ∨ x ∈ P) → (P.foldl setBit acc).testBit x = true
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: r, acc, x, h => by
    rw [List.foldl_cons]
    apply mask_mem r
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · left; rw [setBit_testBit]; simp
      · right; exact h

theorem mask_disj (P Q : List ℕ) (h : Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0 = true) :
    ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := by
  intro x hx y hy he
  subst he
  have h0 : maskOf P &&& maskOf Q = 0 := Nat.eq_of_beq_eq_true h
  have hp : (maskOf P).testBit x = true := mask_mem P 0 x (Or.inr hx)
  have hq : (maskOf Q).testBit x = true := mask_mem Q 0 x (Or.inr hy)
  have h1 : (maskOf P &&& maskOf Q).testBit x = true := by
    rw [Nat.testBit_and, hp, hq]; rfl
  rw [h0] at h1
  simp at h1

theorem mask_bit (P : List ℕ) (x : ℕ) (hx : x ∈ P) : (maskOf P).testBit x = true :=
  mask_mem P 0 x (Or.inr hx)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 32)
    (h : chkTop n N a b L c = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let Goal := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  rw [chkTop, Bool.and_eq_true] at h
  obtain ⟨hadj, h⟩ := h
  suffices aux : ∀ (d : Cert) (G X : ℕ),
      (∀ u x, u < n → x < n → G.testBit (32 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (32 * u + x) = true → x ∉ M.getD u []) →
      chk n N a b d G X = true → Goal by
    refine aux c (maskOf L) 0 ?_ ?_ h
    · intro u x hu hx hb
      simp only [adjB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        bit_eq_testBit] at hadj
      rcases hadj u hu x hx with h1 | h1
      · rw [h1] at hb; exact Bool.noConfusion hb
      · exact (hM u hu).1 _ (memNat_true h1)
    · intro u x _ _ hb
      simp at hb
  intro d
  induction d with
  | leaf Pl Ql i j =>
    intro G X hG _ hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hp, hq⟩, hs⟩, hd⟩ := hc
    have hC : ∀ k ∈ lassoCodes Pl i ++ lassoCodes Ql j, G.testBit k = true :=
      fun k hk => sub_of_land hs k (mask_bit _ k hk)
    obtain ⟨haP, hrP, hclP⟩ := lasso_closed n a (fun k => G.testBit k = true) Pl i hp
      (fun k hk => hC k (List.mem_append_left _ hk))
    obtain ⟨hbQ, hrQ, hclQ⟩ := lasso_closed n b (fun k => G.testBit k = true) Ql j hq
      (fun k hk => hC k (List.mem_append_right _ hk))
    obtain ⟨p, hp0, hpw⟩ := walk_of_closed M Pl a haP
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclP z hz
        exact ⟨y, hy, hG z y (hrP z hz) (hrP y hy) hk⟩)
    obtain ⟨q, hq0, hqw⟩ := walk_of_closed M Ql b hbQ
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclQ z hz
        exact ⟨y, hy, hG z y (hrQ z hz) (hrQ y hy) hk⟩)
    exact ⟨p, q, hp0, hq0, fun t => ⟨(hpw t).2, (hqw t).2⟩,
      fun s t => mask_disj Pl Ql hd _ (hpw s).1 _ (hqw t).1⟩
  | dead v =>
    intro G X _ hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hv2, hlen2⟩, hs⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hlen : (N.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      by_contra hnot
      have hnm : memNat w (N.getD v []) = false := by
        cases hq : memNat w (N.getD v []) with
        | false => rfl
        | true => exact (hnot (List.mem_toFinset.mpr (memNat_true hq))).elim
      have hnv : Nat.beq w v = false := by
        cases hq : Nat.beq w v with
        | false => rfl
        | true => exact (hne (Nat.eq_of_beq_eq_true hq)).elim
      have hin : 32 * v + w ∈ deadCodes n N v := by
        unfold deadCodes
        refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [hnv, hnm]; rfl
      exact hX v w hv hlt (sub_of_land hs _ (mask_bit _ _ hin)) hm
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro G X hG hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv2, hw2⟩, hy⟩, hno⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hw : w < n := Nat.le_of_ble_eq_true hw2
    by_cases hm : w ∈ M.getD v []
    · apply iy (setBit G (32 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (32 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 13], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 14], [8, 15], [16, 17, 19], [10, 18], [11, 12], [0, 12], [0, 1], [1, 2], [7, 8], [8, 9], [9, 10, 17], [9, 10], [10, 11], [9, 10, 17]]

def arcs : List ℕ := [1,13,34,35,67,68,100,101,133,134,166,167,199,206,232,239,272,273,275,298,306,331,332,352,364,384,385,417,418,455,456,488,489,521,522,529,553,554,586,587,617,618,625]

noncomputable def c0 : Cert := (.leaf [0,13,2,4,6,14,8,16,10] [5,7,15,9,18,11,12,1,3] 0 0)
noncomputable def c1 : Cert := (.leaf [0,13,2,4,6,14,8,16,10] [5,7,15,9,18,11,12,1,3] 2 0)
noncomputable def c2 : Cert := (.leaf [0,13,2,4,6,14,8,16,10] [5,7,15,9,18,11,12,1,3] 3 0)
noncomputable def c3 : Cert := (.leaf [0,13,2,4,6,14,8,16,10] [5,7,15,9,18,11,12,1,3] 1 0)
noncomputable def c4 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,3] 2 0)
noncomputable def c5 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,4] 2 0)
noncomputable def c6 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 0)
noncomputable def c7 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 1)
noncomputable def c8 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 2)
noncomputable def c9 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 3)
noncomputable def c10 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 5)
noncomputable def c11 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 6)
noncomputable def c12 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 7)
noncomputable def c13 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,14] 2 2)
noncomputable def c14 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,15] 2 3)
noncomputable def c15 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12] 2 4)
noncomputable def c16 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,17] 2 5)
noncomputable def c17 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,18] 2 6)
noncomputable def c18 : Cert := (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,12,19] 2 5)
noncomputable def c19 : Cert := (.leaf [0,1,3] [5,6,7,8,16,9,10,11,12,2,4] 0 0)
noncomputable def c20 : Cert := (.leaf [0,1,3] [5,6,7,8,16,9,10,11,12,2,4] 1 0)
noncomputable def c21 : Cert := (.leaf [0,1,3,8,16,10] [5,6,7,15,9,18,11,12,2,4] 1 0)
noncomputable def c22 : Cert := (.leaf [0,1,3,9,18,11] [5,6,7,8,16,10,12,2,4] 0 0)
noncomputable def c23 : Cert := (.leaf [0,1,3,10] [5,6,7,8,16,9,18,11,12,2,4] 1 0)
noncomputable def c24 : Cert := (.leaf [0,1,3,11] [5,6,7,8,16,9,10,12,2,4] 0 0)
noncomputable def c25 : Cert := (.leaf [0,1,3,13] [5,6,7,8,16,9,10,11,12,2,4] 1 0)
noncomputable def c26 : Cert := (.leaf [0,1,3,15,9,18,11] [5,6,7,8,16,10,12,2,4] 0 0)
noncomputable def c27 : Cert := (.leaf [0,1,3,16,9,18,11] [5,6,7,8,17,10,12,2,4] 0 0)
noncomputable def c28 : Cert := (.leaf [0,1,3,17] [5,6,7,8,16,9,10,11,12,2,4] 1 0)
noncomputable def c29 : Cert := (.leaf [0,1,3,18,11] [5,6,7,8,16,9,10,12,2,4] 0 0)
noncomputable def c30 : Cert := (.leaf [0,1,3,19,9,18,11] [5,6,7,8,16,10,12,2,4] 0 0)
noncomputable def c31 : Cert := (.leaf [0,13,1] [5,6,7,8,16,9,10,11,12,2,3] 0 9)
noncomputable def c32 : Cert := (.leaf [0,1,4] [5,6,7,8,16,9,10,11,12,2,3] 1 9)
noncomputable def c33 : Cert := (.leaf [0,1,11] [5,6,7,8,16,9,10,12,2,3] 0 8)
noncomputable def c34 : Cert := (.leaf [0,1,13] [5,6,7,8,16,9,10,11,12,2,3] 1 9)
noncomputable def c35 : Cert := (.leaf [0,1,15,9,18,11] [5,6,7,8,16,10,12,2,3] 0 7)
noncomputable def c36 : Cert := (.dead 1)
noncomputable def c37 : Cert := (.split 1 17 (.leaf [0,1,17] [5,6,7,8,16,9,10,11,12,2,3] 1 9) (.split 1 18 (.leaf [0,1,18,11] [5,6,7,8,16,9,10,12,2,3] 0 8) (.split 1 19 (.leaf [0,1,19,9,18,11] [5,6,7,8,16,10,12,2,3] 0 7) c36)))
noncomputable def c38 : Cert := (.split 1 0 c31 (.split 1 4 c32 (.split 1 5 (.leaf [0,13,2,3] [5,6,1] 2 0) (.split 1 6 (.leaf [0,13,2,3] [5,6,1] 2 1) (.split 1 7 (.leaf [0,1,7,15,9,18,11] [5,6,14,8,16,10,12,2,3] 0 7) (.split 1 8 (.leaf [0,1,8,16,10] [5,6,7,15,9,18,11,12,2,3] 1 8) (.split 1 9 (.leaf [0,1,9,18,11] [5,6,7,8,16,10,12,2,3] 0 7) (.split 1 10 (.leaf [0,1,10] [5,6,7,8,16,9,18,11,12,2,3] 1 9) (.split 1 11 c33 (.split 1 12 (.leaf [0,13,2,3] [5,6,1,12] 2 2) (.split 1 13 c34 (.split 1 14 (.leaf [0,1,14,8,16,10] [5,6,7,15,9,18,11,12,2,3] 1 8) (.split 1 15 c35 (.split 1 16 (.leaf [0,1,16,9,18,11] [5,6,7,8,17,10,12,2,3] 0 7) c37))))))))))))))
noncomputable def c39 : Cert := (.leaf [0,13,2,4,6,14,8,16,10,12] [5,7,15,9,18,11,1,3] 0 0)
noncomputable def c40 : Cert := (.dead 11)
noncomputable def c41 : Cert := (.split 11 2 (.leaf [0,1,3,12] [5,6,7,8,16,9,10,11,2,4] 0 0) (.split 11 3 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,3] 2 0) (.split 11 4 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,4] 2 0) (.split 11 5 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 0) (.split 11 6 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 1) (.split 11 7 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 2) (.split 11 8 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 3) (.split 11 9 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 5) (.split 11 10 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 6) (.split 11 13 (.leaf [0,1,3,12] [5,6,7,8,16,9,10,11,13,2,4] 0 0) (.split 11 14 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,14] 2 2) (.split 11 15 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,15] 2 3) (.split 11 16 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11] 2 4) (.split 11 17 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,17] 2 5) (.split 11 18 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,18] 2 6) (.split 11 19 (.leaf [0,13,1,2] [5,6,7,8,16,9,10,11,19] 2 5) c40))))))))))))))))
noncomputable def c42 : Cert := (.split 11 1 c39 c41)
noncomputable def c43 : Cert := (.dead 3)
noncomputable def c44 : Cert := (.split 3 0 c19 (.split 3 1 c20 (.split 3 6 (.leaf [0,1,3,6] [5,7,8,16,9,10,11,12,2,4] 1 0) (.split 3 7 (.leaf [0,1,3,7,15,9,18,11] [5,6,14,8,16,10,12,2,4] 0 0) (.split 3 8 c21 (.split 3 9 c22 (.split 3 10 c23 (.split 3 11 c24 (.split 3 13 c25 (.split 3 14 (.leaf [0,1,3,14,8,16,10] [5,6,7,15,9,18,11,12,2,4] 1 0) (.split 3 15 c26 (.split 3 16 c27 (.split 3 17 c28 (.split 3 18 c29 (.split 3 19 c30 (.split 3 2 c38 (.split 3 12 c42 c43)))))))))))))))))
noncomputable def c45 : Cert := (.dead 13)
noncomputable def c46 : Cert := (.split 13 3 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,3] 1 0) (.split 13 4 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,4] 1 0) (.split 13 5 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 0) (.split 13 6 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 1) (.split 13 7 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 2) (.split 13 8 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 3) (.split 13 9 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 5) (.split 13 10 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 6) (.split 13 11 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 7) (.split 13 12 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 8) (.split 13 14 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,14] 1 2) (.split 13 15 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,15] 1 3) (.split 13 16 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13] 1 4) (.split 13 17 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,17] 1 5) (.split 13 18 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,18] 1 6) (.split 13 19 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,12,13,19] 1 5) c45))))))))))))))))
noncomputable def c47 : Cert := (.split 13 0 (.leaf [0,13] [5,6,1,2] 0 2) c46)
noncomputable def c48 : Cert := (.dead 12)
noncomputable def c49 : Cert := (.split 12 3 c4 (.split 12 4 c5 (.split 12 5 c6 (.split 12 6 c7 (.split 12 7 c8 (.split 12 8 c9 (.split 12 9 c10 (.split 12 10 c11 (.split 12 11 c12 (.split 12 14 c13 (.split 12 15 c14 (.split 12 16 c15 (.split 12 17 c16 (.split 12 18 c17 (.split 12 19 c18 (.split 12 2 c44 (.split 12 13 c47 c48)))))))))))))))))
noncomputable def c50 : Cert := (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,2] 1 0)
noncomputable def c51 : Cert := (.leaf [0,1,2,4] [5,6,7,8,16,9,10,11,3] 1 0)
noncomputable def c52 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 0)
noncomputable def c53 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 1)
noncomputable def c54 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 2)
noncomputable def c55 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 3)
noncomputable def c56 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 5)
noncomputable def c57 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 6)
noncomputable def c58 : Cert := (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 1 0)
noncomputable def c59 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,14] 2 2)
noncomputable def c60 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,15] 2 3)
noncomputable def c61 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 2 4)
noncomputable def c62 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,17] 2 5)
noncomputable def c63 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,18] 2 6)
noncomputable def c64 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,19] 2 5)
noncomputable def c65 : Cert := (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,12,2] 1 0)
noncomputable def c66 : Cert := (.leaf [0,1,2,4] [5,6,7,8,16,9,10,11,12,3] 1 0)
noncomputable def c67 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 0)
noncomputable def c68 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 1)
noncomputable def c69 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 2)
noncomputable def c70 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 3)
noncomputable def c71 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 5)
noncomputable def c72 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 6)
noncomputable def c73 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 7)
noncomputable def c74 : Cert := (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,12,13,2] 1 0)
noncomputable def c75 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12,14] 2 2)
noncomputable def c76 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12,15] 2 3)
noncomputable def c77 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12] 2 4)
noncomputable def c78 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12,17] 2 5)
noncomputable def c79 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12,18] 2 6)
noncomputable def c80 : Cert := (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,12,19] 2 5)
noncomputable def c81 : Cert := (.leaf [0,13,1,2,3] [5,6,7,8,16,9,10,11,4] 0 0)
noncomputable def c82 : Cert := (.leaf [0,13,1,2,3] [5,6,7,8,16,9,10,11,4] 2 0)
noncomputable def c83 : Cert := (.leaf [0,13,1,2,3] [5,6,7,8,16,9,10,11,4] 3 0)
noncomputable def c84 : Cert := (.leaf [0,1,2,3,8,16,10] [5,6,7,15,9,18,11,4] 1 0)
noncomputable def c85 : Cert := (.leaf [0,1,2,3,9,18,11] [5,6,7,8,16,10,12,4] 0 0)
noncomputable def c86 : Cert := (.leaf [0,1,2,3,10] [5,6,7,8,16,9,18,11,4] 1 0)
noncomputable def c87 : Cert := (.leaf [0,1,2,3,11] [5,6,7,8,16,9,10,12,4] 0 0)
noncomputable def c88 : Cert := (.leaf [0,1,2,3,12] [5,6,7,8,16,9,10,11,4] 0 0)
noncomputable def c89 : Cert := (.leaf [0,1,2,3,13] [5,6,7,8,16,9,10,11,4] 1 0)
noncomputable def c90 : Cert := (.split 3 15 (.leaf [0,1,2,3,15,9,18,11] [5,6,7,8,16,10,12,4] 0 0) (.split 3 16 (.leaf [0,1,2,3,16,9,18,11] [5,6,7,8,17,10,12,4] 0 0) (.split 3 17 (.leaf [0,1,2,3,17] [5,6,7,8,16,9,10,11,4] 1 0) (.split 3 18 (.leaf [0,1,2,3,18,11] [5,6,7,8,16,9,10,12,4] 0 0) (.split 3 19 (.leaf [0,1,2,3,19,9,18,11] [5,6,7,8,16,10,12,4] 0 0) c43)))))
noncomputable def c91 : Cert := (.split 3 0 c81 (.split 3 1 c82 (.split 3 2 c83 (.split 3 6 (.leaf [0,1,2,3,6] [5,7,8,16,9,10,11,4] 1 0) (.split 3 7 (.leaf [0,1,2,3,7,15,9,18,11] [5,6,14,8,16,10,12,4] 0 0) (.split 3 8 c84 (.split 3 9 c85 (.split 3 10 c86 (.split 3 11 c87 (.split 3 12 c88 (.split 3 13 c89 (.split 3 14 (.leaf [0,1,2,3,14,8,16,10] [5,6,7,15,9,18,11,4] 1 0) c90))))))))))))
noncomputable def c92 : Cert := (.split 12 2 c65 (.split 12 3 c66 (.split 12 5 c67 (.split 12 6 c68 (.split 12 7 c69 (.split 12 8 c70 (.split 12 9 c71 (.split 12 10 c72 (.split 12 11 c73 (.split 12 13 c74 (.split 12 14 c75 (.split 12 15 c76 (.split 12 16 c77 (.split 12 17 c78 (.split 12 18 c79 (.split 12 19 c80 (.split 12 4 c91 c48)))))))))))))))))
noncomputable def c93 : Cert := (.split 11 1 c39 (.split 11 2 c50 (.split 11 3 c51 (.split 11 5 c52 (.split 11 6 c53 (.split 11 7 c54 (.split 11 8 c55 (.split 11 9 c56 (.split 11 10 c57 (.split 11 13 c58 (.split 11 14 c59 (.split 11 15 c60 (.split 11 16 c61 (.split 11 17 c62 (.split 11 18 c63 (.split 11 19 c64 (.split 11 4 c92 c40)))))))))))))))))
noncomputable def c94 : Cert := (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,2] 1 1)
noncomputable def c95 : Cert := (.split 11 14 c59 (.split 11 15 c60 (.split 11 16 c61 (.split 11 17 c62 (.split 11 18 c63 (.split 11 19 c64 c40))))))
noncomputable def c96 : Cert := (.split 11 5 c52 (.split 11 6 c53 (.split 11 7 c54 (.split 11 8 c55 (.split 11 9 c56 (.split 11 10 c57 (.split 11 13 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 1 1) c95)))))))
noncomputable def c97 : Cert := (.split 11 1 c39 (.split 11 2 c94 (.split 11 3 c51 (.split 11 4 (.leaf [0,1,2,6] [5,7,8,16,9,10,11,4] 1 0) c96))))
noncomputable def c98 : Cert := (.dead 2)
noncomputable def c99 : Cert := (.split 2 0 (.leaf [0,13,2] [5,6,1,3] 0 0) (.split 2 7 (.leaf [0,13,2,7,8,16,9,10,11] [5,6,1,3] 0 0) (.split 2 8 (.leaf [0,13,2,8,16,9,10,11] [5,6,1,3] 0 0) (.split 2 9 (.leaf [0,13,2,9,10,11] [5,6,1,3] 0 0) (.split 2 10 (.leaf [0,13,2,10,11] [5,6,1,3] 0 0) (.split 2 11 (.leaf [0,13,2,11] [5,6,1,3] 0 0) (.split 2 12 (.leaf [0,13,2,12] [5,6,1,3] 0 0) (.split 2 13 (.leaf [0,13,2] [5,6,1,3] 1 0) (.split 2 14 (.leaf [0,13,2,14,7,8,16,9,10,11] [5,6,1,3] 0 0) (.split 2 15 (.leaf [0,13,2,15,8,16,9,10,11] [5,6,1,3] 0 0) (.split 2 16 (.leaf [0,13,2,16,9,10,11] [5,6,1,3] 0 0) (.split 2 17 (.leaf [0,13,2,17,9,10,11] [5,6,1,3] 0 0) (.split 2 18 (.leaf [0,13,2,18,10,11] [5,6,1,3] 0 0) (.split 2 19 (.leaf [0,13,2,19,9,10,11] [5,6,1,3] 0 0) (.split 2 1 c49 (.split 2 5 c93 (.split 2 6 c97 c98)))))))))))))))))
noncomputable def c100 : Cert := (.leaf [0,13,2] [5,6,7,8,16,9,10,1,3] 0 0)
noncomputable def c101 : Cert := (.leaf [0,13,2,12] [5,6,7,8,16,9,10,1,3] 0 0)
noncomputable def c102 : Cert := (.split 1 0 c31 (.split 1 4 c32 (.split 1 5 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 0) (.split 1 6 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 1) (.split 1 7 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 2) (.split 1 8 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 3) (.split 1 9 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 5) (.split 1 10 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 6) (.split 1 11 c33 (.split 1 12 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1,12] 2 7) (.split 1 13 c34 (.split 1 14 (.leaf [0,1,14,7,15,9,18,11] [5,6,8,16,10,12,2,3] 0 6) (.split 1 15 c35 (.split 1 16 (.leaf [0,13,2,3] [5,6,7,8,16,9,10,1] 2 4) c37))))))))))))))
noncomputable def c103 : Cert := (.leaf [0,13,2,4,6,8,16,10,12] [5,7,15,9,18,11,1,3] 0 0)
noncomputable def c104 : Cert := (.split 11 1 c103 c41)
noncomputable def c105 : Cert := (.split 3 0 c19 (.split 3 1 c20 (.split 3 6 (.leaf [0,1,3,6,8,16,10] [5,7,15,9,18,11,12,2,4] 1 0) (.split 3 7 (.leaf [0,1,3,7,15,9,18,11] [5,6,8,16,10,12,2,4] 0 0) (.split 3 8 c21 (.split 3 9 c22 (.split 3 10 c23 (.split 3 11 c24 (.split 3 13 c25 (.split 3 14 (.leaf [0,1,3,14,7,15,9,18,11] [5,6,8,16,10,12,2,4] 0 0) (.split 3 15 c26 (.split 3 16 c27 (.split 3 17 c28 (.split 3 18 c29 (.split 3 19 c30 (.split 3 2 c102 (.split 3 12 c104 c43)))))))))))))))))
noncomputable def c106 : Cert := (.leaf [0,13] [5,6,7,8,16,9,10,1,2] 0 7)
noncomputable def c107 : Cert := (.split 13 0 c106 c46)
noncomputable def c108 : Cert := (.split 12 3 c4 (.split 12 4 c5 (.split 12 5 c6 (.split 12 6 c7 (.split 12 7 c8 (.split 12 8 c9 (.split 12 9 c10 (.split 12 10 c11 (.split 12 11 c12 (.split 12 14 c13 (.split 12 15 c14 (.split 12 16 c15 (.split 12 17 c16 (.split 12 18 c17 (.split 12 19 c18 (.split 12 2 c105 (.split 12 13 c107 c48)))))))))))))))))
noncomputable def c109 : Cert := (.split 3 0 c81 (.split 3 1 c82 (.split 3 2 c83 (.split 3 6 (.leaf [0,1,2,3,6,8,16,10] [5,7,15,9,18,11,4] 1 0) (.split 3 7 (.leaf [0,1,2,3,7,15,9,18,11] [5,6,8,16,10,12,4] 0 0) (.split 3 8 c84 (.split 3 9 c85 (.split 3 10 c86 (.split 3 11 c87 (.split 3 12 c88 (.split 3 13 c89 (.split 3 14 (.leaf [0,1,2,3,14,7,15,9,18,11] [5,6,8,16,10,12,4] 0 0) c90))))))))))))
noncomputable def c110 : Cert := (.split 12 2 c65 (.split 12 3 c66 (.split 12 5 c67 (.split 12 6 c68 (.split 12 7 c69 (.split 12 8 c70 (.split 12 9 c71 (.split 12 10 c72 (.split 12 11 c73 (.split 12 13 c74 (.split 12 14 c75 (.split 12 15 c76 (.split 12 16 c77 (.split 12 17 c78 (.split 12 18 c79 (.split 12 19 c80 (.split 12 4 c109 c48)))))))))))))))))
noncomputable def c111 : Cert := (.split 11 1 c103 (.split 11 2 c50 (.split 11 3 c51 (.split 11 5 c52 (.split 11 6 c53 (.split 11 7 c54 (.split 11 8 c55 (.split 11 9 c56 (.split 11 10 c57 (.split 11 13 c58 (.split 11 14 c59 (.split 11 15 c60 (.split 11 16 c61 (.split 11 17 c62 (.split 11 18 c63 (.split 11 19 c64 (.split 11 4 c110 c40)))))))))))))))))
noncomputable def c112 : Cert := (.split 11 1 c103 (.split 11 2 c94 (.split 11 3 c51 (.split 11 4 (.leaf [0,1,2,6,8,16,10] [5,7,15,9,18,11,4] 1 0) c96))))
noncomputable def c113 : Cert := (.split 11 1 c103 (.split 11 2 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,2] 1 3) (.split 11 3 c51 (.split 11 4 (.leaf [0,1,2,8,16,10] [5,6,7,15,9,18,11,4] 1 0) (.split 11 5 c52 (.split 11 6 c53 (.split 11 7 c54 (.split 11 8 c55 (.split 11 9 c56 (.split 11 10 c57 (.split 11 13 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 1 3) c95)))))))))))
noncomputable def c114 : Cert := (.split 2 0 c100 (.split 2 7 (.leaf [0,13,2,7,15,9,10,11] [5,6,8,16,17,1,3] 0 0) (.split 2 9 (.leaf [0,13,2,9,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 2 10 (.leaf [0,13,2,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 2 11 (.leaf [0,13,2,11] [5,6,7,8,16,9,10,1,3] 0 0) (.split 2 12 c101 (.split 2 13 (.leaf [0,13,2] [5,6,7,8,16,9,10,1,3] 1 0) (.split 2 14 (.leaf [0,13,2,14,7,15,9,10,11] [5,6,8,16,17,1,3] 0 0) (.split 2 15 (.leaf [0,13,2,15,9,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 2 16 (.leaf [0,13,2,16,9,10,11] [5,6,7,8,17,1,3] 0 0) (.split 2 17 (.leaf [0,13,2,17,9,18,11] [5,6,7,8,16,10,1,3] 0 0) (.split 2 18 (.leaf [0,13,2,18,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 2 19 (.leaf [0,13,2,19,9,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 2 1 c108 (.split 2 5 c111 (.split 2 6 c112 (.split 2 8 c113 c98)))))))))))))))))
noncomputable def c115 : Cert := (.dead 6)
noncomputable def c116 : Cert := (.split 6 0 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,1,3] 0 0) (.split 6 2 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,1,3] 2 0) (.split 6 3 (.leaf [0,1,2,4] [5,6,3] 1 0) (.split 6 4 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,1,3] 3 0) (.split 6 5 (.leaf [0,13,1,2,3,4] [5,6] 2 0) (.split 6 9 (.leaf [0,13,2,4,6,9,10,11] [5,7,8,16,17,1,3] 0 0) (.split 6 10 (.leaf [0,13,2,4,6,10,11] [5,7,8,16,17,1,3] 0 0) (.split 6 11 (.leaf [0,13,2,4,6,11] [5,7,8,16,9,10,1,3] 0 0) (.split 6 12 (.leaf [0,13,2,4,6,12] [5,7,8,16,9,10,1,3] 0 0) (.split 6 13 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,1,3] 1 0) (.split 6 15 (.leaf [0,13,2,4,6,15,9,10,11] [5,7,8,16,17,1,3] 0 0) (.split 6 16 (.leaf [0,13,2,4,6,16,9,10,11] [5,7,8,17,1,3] 0 0) (.split 6 17 (.leaf [0,13,2,4,6,17,9,18,11] [5,7,8,16,10,1,3] 0 0) (.split 6 18 (.leaf [0,13,2,4,6,18,10,11] [5,7,8,16,17,1,3] 0 0) (.split 6 19 (.leaf [0,13,2,4,6,19,9,10,11] [5,7,8,16,17,1,3] 0 0) (.split 6 1 c99 (.split 6 8 c114 c115)))))))))))))))))
noncomputable def c117 : Cert := (.dead 17)
noncomputable def c118 : Cert := (.split 17 0 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,1,3] 0 0) (.split 17 2 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,1,3] 2 0) (.split 17 3 (.leaf [0,1,2,4] [5,6,7,8,16,17,3] 1 0) (.split 17 4 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,1,3] 3 0) (.split 17 5 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17] 2 0) (.split 17 6 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17] 2 1) (.split 17 7 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17] 2 2) (.split 17 8 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17] 2 3) (.split 17 11 (.leaf [0,13,2,4,6,14,8,16,17,11] [5,7,15,9,10,1,3] 0 0) (.split 17 12 (.leaf [0,13,2,4,6,14,8,16,17,12] [5,7,15,9,10,1,3] 0 0) (.split 17 13 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,1,3] 1 0) (.split 17 14 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17,14] 2 2) (.split 17 15 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17,15] 2 3) (.split 17 16 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17] 2 4) (.split 17 18 (.leaf [0,13,2,4,6,14,8,16,17,18,11] [5,7,15,9,10,1,3] 0 0) (.split 17 19 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,17,19] 2 5) (.split 17 1 c116 c117)))))))))))))))))
noncomputable def c119 : Cert := (.dead 10)
noncomputable def c120 : Cert := (.split 10 0 c0 (.split 10 2 c1 (.split 10 3 (.leaf [0,1,2,4] [5,6,7,8,16,9,10,3] 1 0) (.split 10 4 c2 (.split 10 5 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 0) (.split 10 6 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 1) (.split 10 7 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 2) (.split 10 8 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 3) (.split 10 9 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 5) (.split 10 13 c3 (.split 10 14 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,14] 2 2) (.split 10 15 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,15] 2 3) (.split 10 16 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10] 2 4) (.split 10 17 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,17] 2 5) (.split 10 18 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,18] 2 6) (.split 10 19 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,19] 2 5) (.split 10 1 c118 c119)))))))))))))))))
noncomputable def c121 : Cert := (.split 11 1 c39 (.split 11 2 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,2,3] 0 0) (.split 11 3 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,3] 0 0) (.split 11 4 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,4] 0 0) (.split 11 5 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 0) (.split 11 6 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 1) (.split 11 7 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 2) (.split 11 8 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 3) (.split 11 9 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 5) (.split 11 10 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 6) (.split 11 13 (.leaf [0,1] [5,6,7,8,16,9,10,11,13,2,3] 0 0) (.split 11 14 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,14] 0 2) (.split 11 15 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,15] 0 3) (.split 11 16 (.leaf [0,13,1] [5,6,7,8,16,9,10,11] 0 4) (.split 11 17 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,17] 0 5) (.split 11 18 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,18] 0 6) (.split 11 19 (.leaf [0,13,1] [5,6,7,8,16,9,10,11,19] 0 5) c40)))))))))))))))))
noncomputable def c122 : Cert := (.split 3 0 c81 (.split 3 1 c82 (.split 3 2 c83 (.split 3 6 (.leaf [0,1,2,3,6,14,8,16,10,12] [5,7,15,9,18,11,4] 0 0) (.split 3 7 (.leaf [0,13,2,3,7,15,9,18,11] [5,6,14,8,16,10,12,1,4] 0 0) (.split 3 8 (.leaf [0,1,2,3,8,16,10,12] [5,6,7,15,9,18,11,4] 0 0) (.split 3 9 (.leaf [0,13,2,3,9,18,11] [5,6,7,8,16,10,12,1,4] 0 0) (.split 3 10 (.leaf [0,1,2,3,10,12] [5,6,7,8,16,9,18,11,4] 0 0) (.split 3 11 (.leaf [0,13,2,3,11] [5,6,7,8,16,9,10,12,1,4] 0 0) (.split 3 12 c88 (.split 3 13 c89 (.split 3 14 (.leaf [0,1,2,3,14,8,16,10,12] [5,6,7,15,9,18,11,4] 0 0) (.split 3 15 (.leaf [0,13,2,3,15,9,18,11] [5,6,7,8,16,10,12,1,4] 0 0) (.split 3 16 (.leaf [0,1,2,3,16,10,12] [5,6,7,8,17,9,18,11,4] 0 0) (.split 3 17 (.leaf [0,1,2,3,17,10,12] [5,6,7,8,16,9,18,11,4] 0 0) (.split 3 18 (.leaf [0,13,2,3,18,11] [5,6,7,8,16,9,10,12,1,4] 0 0) (.split 3 19 (.leaf [0,1,2,3,19,10,12] [5,6,7,8,16,9,18,11,4] 0 0) c43)))))))))))))))))
noncomputable def c123 : Cert := (.split 11 1 c39 (.split 11 2 (.leaf [0,1,4,6,14,8,16,10,12] [5,7,15,9,18,11,2,3] 0 0) (.split 11 3 (.leaf [0,1,2,4,6,14,8,16,10,12] [5,7,15,9,18,11,3] 0 0) (.split 11 5 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 0) (.split 11 6 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 1) (.split 11 7 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 2) (.split 11 8 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 3) (.split 11 9 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 5) (.split 11 10 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 6) (.split 11 13 (.leaf [0,1,4,6,14,8,16,10,12] [5,7,15,9,18,11,13,2,3] 0 0) (.split 11 14 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,14] 4 2) (.split 11 15 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,15] 4 3) (.split 11 16 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11] 4 4) (.split 11 17 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,17] 4 5) (.split 11 18 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,18] 4 6) (.split 11 19 (.leaf [0,13,1,2,3,4] [5,6,7,8,16,9,10,11,19] 4 5) (.split 11 4 c122 c40)))))))))))))))))
noncomputable def c124 : Cert := (.split 13 0 c106 (.split 13 3 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,3] 1 0) (.split 13 4 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,4] 1 0) (.split 13 5 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 0) (.split 13 6 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 1) (.split 13 7 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 2) (.split 13 8 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 3) (.split 13 9 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 5) (.split 13 10 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 6) (.split 13 11 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 7) (.split 13 12 (.leaf [0,13,12] [5,6,7,8,16,9,10,1,2] 0 7) (.split 13 14 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,14] 1 2) (.split 13 15 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,15] 1 3) (.split 13 16 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13] 1 4) (.split 13 17 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,17] 1 5) (.split 13 18 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,18] 1 6) (.split 13 19 (.leaf [0,1,2] [5,6,7,8,16,9,10,11,13,19] 1 5) c45)))))))))))))))))
noncomputable def c125 : Cert := (.split 2 0 c100 (.split 2 5 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 0) (.split 2 6 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 1) (.split 2 7 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 2) (.split 2 8 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 3) (.split 2 9 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 5) (.split 2 10 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 6) (.split 2 11 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 7) (.split 2 12 c101 (.split 2 13 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 8) (.split 2 14 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2,14] 2 2) (.split 2 15 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2,15] 2 3) (.split 2 16 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2] 2 4) (.split 2 17 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2,17] 2 5) (.split 2 18 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2,18] 2 6) (.split 2 19 (.leaf [0,1,3,4] [5,6,7,8,16,9,10,11,13,2,19] 2 5) (.split 2 1 c124 c98)))))))))))))))))
noncomputable def c126 : Cert := (.split 11 1 c39 (.split 11 2 (.leaf [0,1,13] [5,6,7,8,16,9,10,11,2,3] 1 0) (.split 11 3 (.leaf [0,1,2,4,6,14,8,16,10] [5,7,15,9,18,11,3] 1 0) (.split 11 4 (.leaf [0,1,13] [5,6,7,8,16,9,10,11,4] 1 0) (.split 11 5 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 0) (.split 11 6 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 1) (.split 11 7 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 2) (.split 11 8 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 3) (.split 11 9 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 5) (.split 11 10 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 6) (.split 11 14 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11,14] 3 2) (.split 11 15 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11,15] 3 3) (.split 11 16 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11] 3 4) (.split 11 17 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11,17] 3 5) (.split 11 18 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11,18] 3 6) (.split 11 19 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,11,19] 3 5) (.split 11 13 c125 c40)))))))))))))))))
noncomputable def c127 : Cert := (.split 10 0 c0 (.split 10 2 (.leaf [0,1,13] [5,6,7,8,16,9,10,2,3] 1 0) (.split 10 3 (.leaf [0,1,13] [5,6,7,8,16,9,10,3] 1 0) (.split 10 4 (.leaf [0,1,13] [5,6,7,8,16,9,10,4] 1 0) (.split 10 5 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 0) (.split 10 6 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 1) (.split 10 7 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 2) (.split 10 8 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 3) (.split 10 9 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 5) (.split 10 13 c3 (.split 10 14 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,14] 3 2) (.split 10 15 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,15] 3 3) (.split 10 16 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10] 3 4) (.split 10 17 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,17] 3 5) (.split 10 18 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,18] 3 6) (.split 10 19 (.leaf [0,1,2,3,4] [5,6,7,8,16,9,10,19] 3 5) (.split 10 1 c126 c119)))))))))))))))))
noncomputable def c128 : Cert := (.split 1 5 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 0) (.split 1 6 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 1) (.split 1 7 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 2) (.split 1 8 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 3) (.split 1 9 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 5) (.split 1 10 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 6) (.split 1 11 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 7) (.split 1 12 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 8) (.split 1 14 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1,14] 3 2) (.split 1 15 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1,15] 3 3) (.split 1 16 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1] 3 4) (.split 1 17 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1,17] 3 5) (.split 1 18 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1,18] 3 6) (.split 1 19 (.leaf [0,13,2,3,4] [5,6,7,8,16,9,10,11,12,1,19] 3 5) (.split 1 0 c121 (.split 1 4 c123 (.split 1 13 c127 c36)))))))))))))))))
noncomputable def c129 : Cert := (.split 14 0 (.leaf [0,13,2,4,6,14] [5,7,8,16,9,10,11,12,1,3] 0 0) (.split 14 1 (.leaf [0,13,2,4,8,16,9,10,11] [5,6,14,1,3] 0 0) (.split 14 2 (.leaf [0,13,2,4,6,14] [5,7,8,16,9,10,11,12,1,3] 2 0) (.split 14 3 (.leaf [0,1,2,4,8,16,9,10,11] [5,6,14,3] 0 0) (.split 14 4 (.leaf [0,13,2,4,6,14] [5,7,8,16,9,10,11,12,1,3] 3 0) (.split 14 5 (.leaf [0,1,2,3,4,8,16,9,10,11] [5,6,14] 0 0) (.split 14 6 (.leaf [0,1,2,3,4,8,16,9,10,11] [5,6,14] 0 1) (.split 14 9 (.leaf [0,13,2,4,6,14,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 14 10 (.leaf [0,13,2,4,8,16,9,18,11] [5,6,14,10,12,1,3] 0 0) (.split 14 11 (.leaf [0,13,2,4,6,14,11] [5,7,8,16,9,10,12,1,3] 0 0) (.split 14 12 (.leaf [0,13,2,4,8,16,9,10,11] [5,6,14,12,1,3] 0 0) (.split 14 13 (.leaf [0,13,2,4,6,14] [5,7,8,16,9,10,11,12,1,3] 1 0) (.split 14 15 (.leaf [0,13,2,4,6,14,15,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 14 16 (.leaf [0,13,2,4,6,14,16,9,18,11] [5,7,8,17,10,12,1,3] 0 0) (.split 14 17 (.leaf [0,13,2,4,6,14,17,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 14 18 (.leaf [0,13,2,4,6,14,18,11] [5,7,8,16,9,10,12,1,3] 0 0) (.split 14 19 (.leaf [0,13,2,4,6,14,19,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.dead 14))))))))))))))))))
noncomputable def c130 : Cert := (.split 17 0 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,11,12,1,3] 0 0) (.split 17 1 (.leaf [0,13,2,4,10,11] [5,6,7,8,16,17,1,3] 0 0) (.split 17 2 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,11,12,1,3] 2 0) (.split 17 3 (.leaf [0,1,2,4,10,11] [5,6,7,8,16,17,3] 0 0) (.split 17 4 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,11,12,1,3] 3 0) (.split 17 5 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17] 0 0) (.split 17 6 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17] 0 1) (.split 17 7 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17] 0 2) (.split 17 8 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17] 0 3) (.split 17 11 (.leaf [0,13,2,4,6,14,8,16,17,11] [5,7,15,9,10,12,1,3] 0 0) (.split 17 12 (.leaf [0,13,2,4,10,11] [5,6,7,8,16,17,12,1,3] 0 0) (.split 17 13 (.leaf [0,13,2,4,6,14,8,16,17] [5,7,15,9,10,11,12,1,3] 1 0) (.split 17 14 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17,14] 0 2) (.split 17 15 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17,15] 0 3) (.split 17 16 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17] 0 4) (.split 17 18 (.leaf [0,13,2,4,6,14,8,16,17,18,11] [5,7,15,9,10,12,1,3] 0 0) (.split 17 19 (.leaf [0,1,2,3,4,10,11] [5,6,7,8,16,17,19] 0 5) c117)))))))))))))))))
noncomputable def c131 : Cert := (.split 10 0 c0 (.split 10 1 (.leaf [0,13,2,4,12] [5,6,7,8,16,9,10,1,3] 0 0) (.split 10 2 c1 (.split 10 3 (.leaf [0,1,2,4,12] [5,6,7,8,16,9,10,3] 0 0) (.split 10 4 c2 (.split 10 5 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 0) (.split 10 6 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 1) (.split 10 7 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 2) (.split 10 8 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 3) (.split 10 9 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 5) (.split 10 13 c3 (.split 10 14 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10,14] 0 2) (.split 10 15 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10,15] 0 3) (.split 10 16 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10] 0 4) (.split 10 17 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10,17] 0 5) (.split 10 18 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10,18] 0 6) (.split 10 19 (.leaf [0,1,2,3,4,12] [5,6,7,8,16,9,10,19] 0 5) c119)))))))))))))))))
noncomputable def c132 : Cert := (.split 6 0 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,11,12,1,3] 0 0) (.split 6 1 (.leaf [0,13,2,4,14,7,8,16,9,10,11] [5,6,1,3] 0 0) (.split 6 2 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,11,12,1,3] 2 0) (.split 6 3 (.leaf [0,1,2,4,14,7,8,16,9,10,11] [5,6,3] 0 0) (.split 6 4 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,11,12,1,3] 3 0) (.split 6 5 (.leaf [0,1,2,3,4,14,7,8,16,9,10,11] [5,6] 0 0) (.split 6 8 (.leaf [0,13,2,4,14,7,15,9,18,11] [5,6,8,16,10,12,1,3] 0 0) (.split 6 9 (.leaf [0,13,2,4,6,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 6 10 (.leaf [0,13,2,4,14,7,8,16,9,18,11] [5,6,10,12,1,3] 0 0) (.split 6 11 (.leaf [0,13,2,4,6,11] [5,7,8,16,9,10,12,1,3] 0 0) (.split 6 12 (.leaf [0,13,2,4,14,7,8,16,9,10,11] [5,6,12,1,3] 0 0) (.split 6 13 (.leaf [0,13,2,4,6] [5,7,8,16,9,10,11,12,1,3] 1 0) (.split 6 15 (.leaf [0,13,2,4,6,15,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 6 16 (.leaf [0,13,2,4,6,16,9,18,11] [5,7,8,17,10,12,1,3] 0 0) (.split 6 17 (.leaf [0,13,2,4,6,17,9,18,11] [5,7,8,16,10,12,1,3] 0 0) (.split 6 18 (.leaf [0,13,2,4,6,18,11] [5,7,8,16,9,10,12,1,3] 0 0) (.split 6 19 (.leaf [0,13,2,4,6,19,9,18,11] [5,7,8,16,10,12,1,3] 0 0) c115)))))))))))))))))
noncomputable def c133 : Cert := (.split 4 0 (.leaf [0,13,2,4] [5,6,7,8,16,9,10,11,12,1,3] 0 0) (.split 4 2 (.leaf [0,13,2,4] [5,6,7,8,16,9,10,11,12,1,3] 2 0) (.split 4 7 (.leaf [0,13,2,4,7,15,9,18,11] [5,6,14,8,16,10,12,1,3] 0 0) (.split 4 9 (.leaf [0,13,2,4,9,18,11] [5,6,7,8,16,10,12,1,3] 0 0) (.split 4 11 (.leaf [0,13,2,4,11] [5,6,7,8,16,9,10,12,1,3] 0 0) (.split 4 13 (.leaf [0,13,2,4] [5,6,7,8,16,9,10,11,12,1,3] 1 0) (.split 4 15 (.leaf [0,13,2,4,15,9,18,11] [5,6,7,8,16,10,12,1,3] 0 0) (.split 4 16 (.leaf [0,13,2,4,16,9,18,11] [5,6,7,8,17,10,12,1,3] 0 0) (.split 4 17 (.leaf [0,13,2,4,17,9,18,11] [5,6,7,8,16,10,12,1,3] 0 0) (.split 4 18 (.leaf [0,13,2,4,18,11] [5,6,7,8,16,9,10,12,1,3] 0 0) (.split 4 19 (.leaf [0,13,2,4,19,9,18,11] [5,6,7,8,16,10,12,1,3] 0 0) (.split 4 1 c120 (.split 4 3 c128 (.split 4 8 c129 (.split 4 10 c130 (.split 4 12 c131 (.split 4 14 c132 (.dead 4))))))))))))))))))
noncomputable def cert : Cert := c133

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem ok : chkTop 20 NN 0 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30743_aux

theorem PEqualNP.Outside.L_lib_30743 : (
let N : List (List ℕ) := [[1, 13], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 14], [8, 15], [16, 17, 19], [10, 18], [11, 12], [0, 12], [0, 1], [1, 2], [7, 8], [8, 9], [9, 10, 17], [9, 10], [10, 11], [9, 10, 17]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N
  exact PEqualNP.Outside.L_lib_30743_aux.sound 20 PEqualNP.Outside.L_lib_30743_aux.NN 0 5 PEqualNP.Outside.L_lib_30743_aux.arcs PEqualNP.Outside.L_lib_30743_aux.cert (by decide) PEqualNP.Outside.L_lib_30743_aux.ok
