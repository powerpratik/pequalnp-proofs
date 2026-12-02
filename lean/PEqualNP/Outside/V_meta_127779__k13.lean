import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127779__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xeeeeeeeeeeeeeeee
def w4 : Nat := 0xfafafafafafafafa
def w5 : Nat := 0x4444444444444444
def w6 : Nat := 0x5050505050505050
def w7 : Nat := 0xe0e0e0e0e0e0e0e0
def w8 : Nat := 0xbabababababababa
def w9 : Nat := 0xc0c0c0c0c0c0c0c0
def w10 : Nat := 0x3030303030303030
def w11 : Nat := 0xdcdcdcdcdcdcdcdc
def w12 : Nat := 0xfcfcfcfcfcfcfcfc
def w13 : Nat := 0x2222222222222222
def w14 : Nat := 0x8888888888888888
def w15 : Nat := 0xc0c0c0c0c0c0c0c
def w16 : Nat := 0xf4f4f4f4f4f4f4f4
def w17 : Nat := 0xaeaeaeaeaeaeaeae
def w18 : Nat := 0xe0e0e0e0e0e0e0e
def w19 : Nat := 0x5454545454545454
def w20 : Nat := 0xd0d0d0d0d0d0d0d0
def w21 : Nat := 0x8a8a8a8a8a8a8a8a
def w22 : Nat := 0xff00ff00ff00ff00
def w23 : Nat := 0xf000f000f000f000
def w24 : Nat := 0xaa00aa00aa00aa
def w25 : Nat := 0xa0a0a0a0a0a0a0a0
def w26 : Nat := 0xffc0ffc0ffc0ffc0
def w27 : Nat := 0xf000f000f000f0
def w28 : Nat := 0xfaaafaaafaaafaaa
def w29 : Nat := 0xee00ee00ee00ee00
def w30 : Nat := 0xa0f0a0f0a0f0a0f0
def w31 : Nat := 0xbbaabbaabbaabbaa
def w32 : Nat := 0xc0f0c0f0c0f0c0f0
def w33 : Nat := 0xfcccfcccfcccfccc
def w34 : Nat := 0x5500550055005500
def w35 : Nat := 0x3300330033003300
def w36 : Nat := 0xaaeeaaeeaaeeaaee
def w37 : Nat := 0xcc00cc00cc00cc00
def w38 : Nat := 0xffccffccffccffcc
def w39 : Nat := 0xcc00cc00cc00cc
def w40 : Nat := 0xf0a0f0a0f0a0f0a0
def w41 : Nat := 0xcceecceecceeccee
def w42 : Nat := 0xffaaffaaffaaffaa
def w43 : Nat := 0x88aa88aa88aa88aa
def w44 : Nat := 0xcc44cc44cc44cc44
def w45 : Nat := 0xdd00dd00dd00dd00
def w46 : Nat := 0xffff4444ffff4444
def w47 : Nat := 0xaaaa0000aaaa
def w48 : Nat := 0xffff0000ffff0000
def w49 : Nat := 0xf000f000f000f00
def w50 : Nat := 0xcccc4444cccc4444
def w51 : Nat := 0xf0000000f000
def w52 : Nat := 0xdcccdcccdcccdccc
def w53 : Nat := 0xeeaaeeaaeeaaeeaa
def w54 : Nat := 0xfcccccccfccccccc
def w55 : Nat := 0xeeaaffaaeeaaffaa
def w56 : Nat := 0xbaaabaaabaaabaaa
def w57 : Nat := 0x1000f0001000f000
def w58 : Nat := 0xf00ff000f00ff00
def w59 : Nat := 0xfaaaaaaafaaaaaaa
def w60 : Nat := 0xafaaffaaafaaffaa
def w61 : Nat := 0xf0000000f0000000
def w62 : Nat := 0x5000500050005000
def w63 : Nat := 0xf000e000f000e000
def w64 : Nat := 0xe000e000e000e000
def w65 : Nat := 0x1000100010001000
def w66 : Nat := 0xccccfcccccccfccc
def w67 : Nat := 0xbbbbaaaabbbbaaaa
def w68 : Nat := 0xcc00ff00cc00ff00
def w69 : Nat := 0xf0f00000f0f00000
def w70 : Nat := 0xf0f00000f0f0
def w71 : Nat := 0x10f010f010f010f0
def w72 : Nat := 0xff000f00ff000f00
def w73 : Nat := 0xf0f0f000f0f0f0
def w74 : Nat := 0x3000300030003000
def w75 : Nat := 0xef00ef00ef00ef00
def w76 : Nat := 0x11aa11aa11aa11aa
def w77 : Nat := 0x1010f0f01010f0f0
def w78 : Nat := 0x1100ff001100ff00
def w79 : Nat := 0xeeee0000eeee0000
def w80 : Nat := 0xee00ff00ee00ff00
def w81 : Nat := 0x1111000011110000
def w82 : Nat := 0xff000000ff000000
def w83 : Nat := 0xef000f00ef000f00
def w84 : Nat := 0xefee0f00efee0f00
def w85 : Nat := 0xffaaaaaaffaaaaaa
def w86 : Nat := 0xf0f000f0f0f000f0
def w87 : Nat := 0x4400550044005500
def w88 : Nat := 0xffffaaaaffffaaaa
def w89 : Nat := 0xcc00dd00cc00dd00
def w90 : Nat := 0x5555000055550000
def w91 : Nat := 0x1050f0f01050f0f0
def w92 : Nat := 0xeeaa0000eeaa0000
def w93 : Nat := 0xffffeeaaffffeeaa
def w94 : Nat := 0xf0f0e0a0f0f0e0a0
def w95 : Nat := 0xff00ee00ff00ee00
def w96 : Nat := 0xeeaa0000eeaa
def w97 : Nat := 0x1155000011550000
def w98 : Nat := 0xfc00cc00fc00cc00
def w99 : Nat := 0xcc00fc00cc00fc00
def w100 : Nat := 0xff00cc00ff00cc00
def w101 : Nat := 0x30f000f030f000f0
def w102 : Nat := 0xf0a0a0a0f0a0a0a0
def w103 : Nat := 0xf0c0c0c0f0c0c0c0
def w104 : Nat := 0x3030f0f03030f0f0
def w105 : Nat := 0x3333000033330000
def w106 : Nat := 0xff000000ff00
def w107 : Nat := 0x33ff22aa33ff22aa
def w108 : Nat := 0xff00aa00ff00aa00
def w109 : Nat := 0x3333222233332222
def w110 : Nat := 0xf000a000f000a000
def w111 : Nat := 0xffffccccffffcccc
def w112 : Nat := 0xf000c000f000c000
def w113 : Nat := 0xb0b0a0a0b0b0a0a0
def w114 : Nat := 0x4040505040405050
def w115 : Nat := 0xbb00aa00bb00aa00
def w116 : Nat := 0xc000f000c000f000
def w117 : Nat := 0x50505000505050
def w118 : Nat := 0x5544444455444444
def w119 : Nat := 0xffccccccffcccccc
def w120 : Nat := 0xcccc0000cccc0000
def w121 : Nat := 0x1100110011001100
def w122 : Nat := 0xbbbb0000bbbb0000
def w123 : Nat := 0xffaa0000ffaa0000
def w124 : Nat := 0xffaa0000ffaa
def w125 : Nat := 0x5544554455445544
def w126 : Nat := 0xf0c0f0c0f0c0f0c0
def w127 : Nat := 0xffcc0000ffcc0000
def w128 : Nat := 0xffcc0000ffcc
def w129 : Nat := 0xf030f030f030f030
def w130 : Nat := 0xffff00ccffff00cc
def w131 : Nat := 0xff330000ff330000
def w132 : Nat := 0xeeeeaaaaeeeeaaaa
def w133 : Nat := 0xf0f0f000f0f0f000
def w134 : Nat := 0xccccffccccccffcc
def w135 : Nat := 0xf000f0f0f000f0f0
def w136 : Nat := 0xcccc0000cccc
def w137 : Nat := 0xffffff00ffffff00
def w138 : Nat := 0xff000000ff0000
def w139 : Nat := 0xfbfbaaaafbfbaaaa
def w140 : Nat := 0xfff0fff0fff0fff0
def w141 : Nat := 0x1110fff01110fff0
def w142 : Nat := 0xf3f30000f3f30000
def w143 : Nat := 0xbb00aa00bb00aa
def w144 : Nat := 0xe0e0eeeee0e0eeee
def w145 : Nat := 0xf1f10000f1f10000
def w146 : Nat := 0xf1f0fff0f1f0fff0
def w147 : Nat := 0xc8c8fafac8c8fafa
def w148 : Nat := 0xf3f3a2a2f3f3a2a2
def w149 : Nat := 0xfff0aaa0fff0aaa0
def w150 : Nat := 0xfbf0faf0fbf0faf0
def w151 : Nat := 0xbbb0aaa0bbb0aaa0
def w152 : Nat := 0xf0f00000f0f0000
def w153 : Nat := 0xfefe0000fefe0000
def w154 : Nat := 0xffeeff00ffeeff00
def w155 : Nat := 0xfafa0000fafa0000
def w156 : Nat := 0xafafaaaaafafaaaa
def w157 : Nat := 0x4545444445454444
def w158 : Nat := 0xfefefefefefefefe
def w159 : Nat := 0xff44ff44ff44ff44
def w160 : Nat := 0x3232323232323232
def w161 : Nat := 0xf0f0a0a0f0f0a0a
def w162 : Nat := 0x3333303033333030
def w163 : Nat := 0xcfcfcccccfcfcccc
def w164 : Nat := 0xfffff0f0fffff0f0
def w165 : Nat := 0xeaeaeaeaeaeaeaea
def w166 : Nat := 0xffc0eac0ffc0eac0
def w167 : Nat := 0xaafafafaaafafafa
def w168 : Nat := 0xf0f01010f0f01010
def w169 : Nat := 0xeeee0000eeee
def w170 : Nat := 0xaaaafafaaaaafafa
def w171 : Nat := 0xff00af00ff00af00
def w172 : Nat := 0xaaaaffaaaaaaffaa
def w173 : Nat := 0xf050f000f050f0
def w174 : Nat := 0x3f002a003f002a00
def w175 : Nat := 0xf0f0a0a0f0f0a0a0
def w176 : Nat := 0xff00aa00ff00aa
def w177 : Nat := 0xff00ee44ff00ee44
def w178 : Nat := 0xf0f0b0b0f0f0b0b0
def w179 : Nat := 0xff44ee44ff44ee44
def w180 : Nat := 0xf0f0c0c0f0f0c0c0
def w181 : Nat := 0xffffe0e0ffffe0e0
def w182 : Nat := 0xe0e00000e0e0
def w183 : Nat := 0xffff1010ffff1010
def w184 : Nat := 0xe0f0e0f0e0f0e0f0
def w185 : Nat := 0xf0f0e0e0f0f0e0e0
def w186 : Nat := 0xfafaaaaafafaaaaa
def w187 : Nat := 0xe0eeeee0e0eeeee
def w188 : Nat := 0xeeee0e0eeeee0e0e
def w189 : Nat := 0xecec0000ecec
def w190 : Nat := 0xb3b3a0a0b3b3a0a0
def w191 : Nat := 0x505000005050
def w192 : Nat := 0xff00ff50ff00ff50
def w193 : Nat := 0xc0c0f0f0c0c0f0f0
def w194 : Nat := 0x5050005050500050
def w195 : Nat := 0xeecc0000eecc
def w196 : Nat := 0xeecceecceecceecc
def w197 : Nat := 0xf0f0a0f0f0f0a0f0
def w198 : Nat := 0x550000005500
def w199 : Nat := 0xffffeeeeffffeeee
def w200 : Nat := 0xc0c0d0d0c0c0d0d0
def w201 : Nat := 0xcccc8888cccc8888
def w202 : Nat := 0x444400004444
def w203 : Nat := 0x50f000f050f000f0
def w204 : Nat := 0xaa00ff00aa00ff00
def w205 : Nat := 0xaaaababaaaaababa
def w206 : Nat := 0x5555444455554444
def w207 : Nat := 0xffff3000ffff3000
def w208 : Nat := 0xbabaaaaababaaaaa
def w209 : Nat := 0xaaaabbaaaaaabbaa
def w210 : Nat := 0xf0f0c0f0f0f0c0f0
def w211 : Nat := 0xa0a0b0b0a0a0b0b0
def w212 : Nat := 0xfafaeaeafafaeaea
def w213 : Nat := 0xffaaeeaaffaaeeaa
def w214 : Nat := 0xf030f000f030f0
def w215 : Nat := 0xeaeafafaeaeafafa
def w216 : Nat := 0x303000003030
def w217 : Nat := 0xaaaafaaaaaaafaaa
def w218 : Nat := 0xfa00aa00fa00aa00
def w219 : Nat := 0xfa00aa00fa00aa
def w220 : Nat := 0x4444545444445454
def w221 : Nat := 0xffaaafaaffaaafaa
def w222 : Nat := 0xa0a0f0a0a0a0f0a0
def w223 : Nat := 0x4444554444445544
def w224 : Nat := 0xc0c0f0c0c0c0f0c0
def w225 : Nat := 0xfafaaafafafaaafa
def w226 : Nat := 0x1010101010101010
def w227 : Nat := 0xffff2222ffff2222
def w228 : Nat := 0xecececececececec
def w229 : Nat := 0xffffa0a0ffffa0a0
def w230 : Nat := 0x50f050f050f050f0
def w231 : Nat := 0xffffaa00ffffaa00
def w232 : Nat := 0xaa00aa00aa00aa00
def w233 : Nat := 0xeeeecccceeeecccc
def w234 : Nat := 0x5050f0f05050f0f0
def w235 : Nat := 0x5500ff005500ff00
def w236 : Nat := 0xcccceeeecccceeee
def w237 : Nat := 0xddddccccddddcccc
def w238 : Nat := 0xa0a0f0f0a0a0f0f0
def w239 : Nat := 0x3030000030300000
def w240 : Nat := 0x330000003300
def w241 : Nat := 0xfcfcccccfcfccccc
def w242 : Nat := 0xccccfcfcccccfcfc
def w243 : Nat := 0xaaaa0000aaaa0000
def w244 : Nat := 0x8080808080808080
def w245 : Nat := 0xaa8a0a0aaa8a0a0a
def w246 : Nat := 0xffc00000ffc00000
def w247 : Nat := 0xff808080ff808080
def w248 : Nat := 0x7070707070707070
def w249 : Nat := 0xc0c00000c0c00000
def w250 : Nat := 0x2a2a2a2a2a2a2a2a
def w251 : Nat := 0xff888888ff888888
def w252 : Nat := 0xffc0c0c0ffc0c0c0
def w253 : Nat := 0xffe0a0a0ffe0a0a0
def w254 : Nat := 0x2aaaaa002aaaaa
def w255 : Nat := 0xf0f03030f0f03030
def w256 : Nat := 0x30f0f00030f0f0
def w257 : Nat := 0xd5d50000d5d50000
def w258 : Nat := 0x5070f0f05070f0f0
def w259 : Nat := 0x8080aaaa8080aaaa
def w260 : Nat := 0xcacacacacacacaca
def w261 : Nat := 0xff88ff88ff88ff88
def w262 : Nat := 0x7700770077007700
def w263 : Nat := 0x3f003f003f003f00
def w264 : Nat := 0x3f3f00003f3f0000
def w265 : Nat := 0x7777000077770000
def w266 : Nat := 0xff880000ff880000
def w267 : Nat := 0x88ff000088ff0000
def w268 : Nat := 0x4444cccc4444cccc
def w269 : Nat := 0x7070f0f07070f0f0
def w270 : Nat := 0xa0aaaaa0a0aaaaa
def w271 : Nat := 0xc0ff0000c0ff0000
def w272 : Nat := 0x2a2aaaaa2a2aaaaa
def w273 : Nat := 0xc0ffc0c0c0ffc0c0
def w274 : Nat := 0xc0ccccc0c0ccccc
def w275 : Nat := 0x8c8c8c8c8c8c8c8c
def w276 : Nat := 0xb0b03030b0b03030
def w277 : Nat := 0xeaeac0c0eaeac0c0
def w278 : Nat := 0x4040c0c04040c0c0
def w279 : Nat := 0xffc03300ffc03300
def w280 : Nat := 0xccc00000ccc00000
def w281 : Nat := 0xccccc000ccccc
def w282 : Nat := 0xff80ff80ff80ff80
def w283 : Nat := 0x7f007f007f007f00
def w284 : Nat := 0xffc05540ffc05540
def w285 : Nat := 0xffffc0c0ffffc0c0
def w286 : Nat := 0xffc03f00ffc03f00
def w287 : Nat := 0xc0c00000c0c0
def w288 : Nat := 0xaa800000aa800000
def w289 : Nat := 0xa0a0a0a0a0a0a0a
def w290 : Nat := 0xa0a00000a0a00000
def w291 : Nat := 0x8080000080800000
def w292 : Nat := 0x7f7f00007f7f0000
def w293 : Nat := 0x7070000070700000
def w294 : Nat := 0x8f8f00008f8f0000
def w295 : Nat := 0x8888000088880000
def w296 : Nat := 0xff88ff00ff88ff00
def w297 : Nat := 0x7700ff007700ff00
def w298 : Nat := 0x8080f0f08080f0f0
def w299 : Nat := 0x7700000077000000
def w300 : Nat := 0x77000000770000
def w301 : Nat := 0x88ff888888ff8888
def w302 : Nat := 0x4c4ccccc4c4ccccc
def w303 : Nat := 0x8c8c00008c8c0000
def w304 : Nat := 0x7373000073730000
def w305 : Nat := 0x4040cccc4040cccc
def w306 : Nat := 0x8c8c0c0c8c8c0c0c
def w307 : Nat := 0x2a2a00002a2a0000
def w308 : Nat := 0x7700330077003300
def w309 : Nat := 0x8888cccc8888cccc
def w310 : Nat := 0xffc0ff00ffc0ff00
def w311 : Nat := 0x3f00ff003f00ff00
def w312 : Nat := 0x3f0000003f000000
def w313 : Nat := 0x3f0000003f0000
def w314 : Nat := 0xc4c44444c4c44444
def w315 : Nat := 0xa2a22222a2a22222
def w316 : Nat := 0xafaf0000afaf0000
def w317 : Nat := 0xccc0ccc0ccc0ccc
def w318 : Nat := 0xfffff000aaaaa000
def w319 : Nat := 0xffffffff00000000
def w320 : Nat := 0xffffffffaaaaaaaa
def w321 : Nat := 0xafff0000aaaa0000
def w322 : Nat := 0xafffafffaaaaaaaa
def w323 : Nat := 0xfffff000fffff000
def w324 : Nat := 0x5555555500000000
def w325 : Nat := 0xfff0fff00000000
def w326 : Nat := 0xfffffffff000f000
def w327 : Nat := 0xf0f0f0f0f000f000
def w328 : Nat := 0xf000f000f0f0f0f0
def w329 : Nat := 0xff00ff0000000000
def w330 : Nat := 0xffffffffff00ff00
def w331 : Nat := 0xff00ff00
def w332 : Nat := 0xff00ff00000000

def s0_T : Nat := 0xe4e4e4e4e4e4e4e4
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x20,0x40,0x80]
def s0_QM : List Nat := [0x1,0x2,0x8,0x10]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x3a3a3a3a3a3a3a3a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x8,0x10,0x20]
def s1_QM : List Nat := [0x1,0x4,0x40,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x4e4e4e4e4e4e4e4e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x40]
def s2_QM : List Nat := [0x1,0x10,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x1414141414141414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x4,0x10]
def s3_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w3,w4],[w5,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w3,w2],[w5,w0,w2],[w0,w1,w4],[w6,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x1010]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x4a4a4a4a4a4a4a4a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x8,0x40]
def s4_QM : List Nat := [0x1,0x4,0x10,0x20,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w7],[w8,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w3,w2],[w5,w0,w2],[w0,w9,w2],[w10,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x7474747474747474
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x4,0x10,0x20,0x40]
def s5_QM : List Nat := [0x1,0x2,0x8,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x7676767676767676
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s6_QM : List Nat := [0x1,0x8,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w11],[w8,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w1,w4],[w6,w0,w1],[w0,w1,w12],[w10,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x1e1e1e1e1e1e1e1e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x4,0x8,0x10]
def s7_QM : List Nat := [0x1,0x20,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w3,w2],[w1,w3,w2],[w3,w2],[w13,w1,w2],[w5,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0x0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x43210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x4848484848484848
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x8,0x40]
def s8_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w14,w9],[w15,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w14,w1,w2],[w5,w1,w2],[w0,w9,w1],[w15,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xe2e2e2e2e2e2e2e2
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x20,0x40,0x80]
def s9_QM : List Nat := [0x1,0x4,0x8,0x10]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x6a6a6a6a6a6a6a6a
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x8,0x20,0x40]
def s10_QM : List Nat := [0x1,0x4,0x10,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w0,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w9,w1],[w0,w9,w2],[w0,w9],[w15,w0,w1],[w10,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0x0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x5e5e5e5e5e5e5e5e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s11_QM : List Nat := [0x1,0x20,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w0,w16],[w17,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w3,w2],[w5,w0,w2],[w0,w2,w12],[w15,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x7878787878787878
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x8,0x10,0x20,0x40]
def s12_QM : List Nat := [0x1,0x2,0x4,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_1 : List (List Nat) := [[w14,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w14,w0,w2],[w14,w1,w2],[w14,w2],[w13,w0,w2],[w5,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 2 [0x0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 5 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 5) (nx := s12_x_2) (decHints s12_P 5 [0x43210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xa4a4a4a4a4a4a4a4
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,5,7],[0,1,3,4,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x4,0x20,0x80]
def s13_QM : List Nat := [0x1,0x2,0x8,0x10,0x40]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w18,w0],[w19,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w3,w2],[w5,w0,w2],[w0,w2,w12],[w15,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [0x10]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [0x3210]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x7a7a7a7a7a7a7a7a
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s14_QM : List Nat := [0x1,0x4,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w0,w20],[w21,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w14,w0,w2],[w13,w0,w2],[w0,w9,w2],[w10,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [0x10]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [0x3210]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x8484848484848484
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,7],[0,1,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x80]
def s15_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[w15,w14],[w5,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w14,w1,w2],[w5,w1,w2],[w0,w9,w1],[w15,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 4 [0x110]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [0x3210]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0xe044e044e044e044
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,6,13,14,15],[0,1,3,4,5,7,8,9,10,11,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x4,0x40,0x2000,0x4000,0x8000]
def s16_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,3,0]]
def s16_d_3 : List (List Nat) := [[w5,w0,w2,w22],[w0,w1,w23,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [0x3210]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 0xeae0eae0eae0eae0
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,6,7,9,11,13,14,15],[0,1,2,3,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x400,0x1000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0xae04ae04ae04ae04
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,9,10,11,13,15],[0,1,3,4,5,6,7,8,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x200,0x400,0x800,0x2000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x1000,0x4000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0xeee4eee4eee4eee4
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,5,6,7,9,10,11,13,14,15],[0,1,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x4,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x8,0x10,0x100,0x1000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0x103a103a103a103a
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,12],[0,2,6,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x2,0x8,0x10,0x20,0x1000]
def s20_QM : List Nat := [0x1,0x4,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,1,3]]
def s20_d_3 : List (List Nat) := [[w24,w0,w1,w2],[w10,w0,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x3210]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x1044104410441044
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,6,12],[0,1,3,4,5,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x40,0x1000]
def s21_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x7e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x1514151415141514
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,8,10,12],[0,1,3,5,6,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x10,0x100,0x400,0x1000]
def s22_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x7e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x7f4a7f4a7f4a7f4a
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,8,9,10,11,12,13,14],[0,2,4,5,7,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s23_QM : List Nat := [0x1,0x4,0x10,0x20,0x80,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,4,5,3,6]]
def s23_d_3 : List (List Nat) := [[w25,w0,w9,w22],[w0,w9,w2,w26]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w25,w0,w1,w2,w22],[w6,w0,w1,w2,w22],[w0,w9,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 9 [0x525411233]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 14 [0x1e1611e042231e1,0x5e]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 0x10e010e010e010e0
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,12],[0,1,2,3,4,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x20,0x40,0x80,0x1000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x8e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x14e414e414e414e4
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],true),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(1,0,1)]),(2,[(0,0,1)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(0,[(1,0,1)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(1,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,5,6,7,10,12],[0,1,3,4,8,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x20,0x40,0x80,0x400,0x1000]
def s25_QM : List Nat := [0x1,0x2,0x8,0x10,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 18 18 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,0,2,3,6,4,5,11,8,12,13,19,9,10,18,23],[20,21,15,24,22,25,26,27,7,14,16,17,28,29,30,31],[32,33,34,35,36,37]]
def s25_d_2 : List (List Nat) := [[w5,w7,w23],[w27,w3,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x44]) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 2 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w0,w1,w7,w23],[w0,w7,w3,w23],[w3,w2,w28,w22],[w3,w23,w2,w28],[w27,w5,w6,w22],[w27,w5,w6],[w27,w5,w6,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 2) (nx := s25_x_2) (decHints s25_P 6 [0x40b0b3b43b]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 7 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w0,w1,w7,w2,w22],[w0,w1,w3,w23,w2],[w27,w0,w1,w3,w2],[w0,w7,w3,w2,w22],[w0,w29,w3,w2,w22],[w0,w3,w23,w2,w22],[w0,w3,w23,w2],[w27,w0,w3,w2],[w5,w6,w2,w22],[w5,w0,w23,w2,w22],[w5,w0,w23,w2],[w27,w5,w0,w2],[w27,w6,w0,w1],[w30,w0,w1,w2,w22],[w0,w8,w1,w2,w22],[w0,w31,w1,w2,w22],[w0,w32,w1,w2,w22],[w0,w1,w2,w28,w22],[w0,w1,w23,w2,w28],[w0,w1,w23,w2,w33]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 7) (nx := s25_x_3) (decHints s25_P 94 [0x3241b03b483b32db,0x76b882b435b0b4db,0xb40e2b42b40b1e47,0xea33eba5a91e41b1,0xa1e788487b74b9b0,0x4ba0e941b87b1b7b,0x614b8b0e9009fb69,0xc76b00c15b612525,0x10]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 20 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w1,w3,w2,w22],[w0,w3,w2,w22],[w5,w0,w2,w22],[w6,w0,w1,w2,w22],[w34,w0,w1,w2,w22],[w10,w0,w1,w2,w22],[w35,w0,w1,w2,w22],[w0,w1,w23,w2,w22],[w0,w1,w23,w2],[w27,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 20) (nx := s25_x_4) (decHints s25_P 199 [0x52525232342e2322,0x25b0b51165003b52,0x59b5456b4e34330e,0x3224ab2b48b4b52b,0xa1ccb1e3bb2e35e2,0x11603255200a2c7b,0x3cfb3e03bbeb0e36,0xe3134c006255211,0x150200355c3160e1,0x511356c32e022561,0x4b160e1225127c00,0x252611607638c3cb,0xb0b803e101161165,0x61e070679c61c878,0xb5b1b0ae11e068ac,0x1e03c2e02c1b9a]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 10 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 10) (nx := s25_x_5) (decHints s25_P 28 [0x136b0035b230b3b2,0xbab8b1124b0029b1,0xcb11b]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 0x4080408040804080
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[7,14],[0,1,2,3,4,5,6,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x80,0x4000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 16383 2 14 16384 16385 268435455 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0xae0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0xfa3afa3afa3afa3a
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,9,11,12,13,14,15],[0,2,6,7,8,10])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x8,0x10,0x20,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_QM : List Nat := [0x1,0x4,0x40,0x80,0x100,0x400]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0x0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0x4a8a4a8a4a8a4a8a
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,7,9,11,14],[0,2,4,5,6,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x2,0x8,0x80,0x200,0x800,0x4000]
def s28_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2]]
def s28_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 15 [0xe0203e11e01e11e2,0x1e012]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 0x15ea15ea15ea15ea
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,6,7,8,10,12],[0,2,4,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x100,0x400,0x1000]
def s29_QM : List Nat := [0x1,0x4,0x10,0x200,0x800,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x6e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0x55ae55ae55ae55ae
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,7,8,10,12,14],[0,4,6,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x4,0x8,0x20,0x80,0x100,0x400,0x1000,0x4000]
def s30_QM : List Nat := [0x1,0x10,0x40,0x200,0x800,0x2000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0xae0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 0x15ee15ee15ee15ee
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
def s31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(2,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,8,10,12],[0,4,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x400,0x1000]
def s31_QM : List Nat := [0x1,0x10,0x200,0x800,0x2000,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,2,1,6,4,3,5,7,8,9]]
def s31_d_2 : List (List Nat) := [[w36,w9,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x4]) s31_cfg (LevelN_nil true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 1 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w36,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 1) (nx := s31_x_2) (decHints s31_P 1 [0x3]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w0,w37,w1,w2,w22],[w0,w1,w2,w22,w38],[w39,w0,w1,w2,w22],[w35,w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 1) (nx := s31_x_3) (decHints s31_P 12 [0x26021320520]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 4 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 4) (nx := s31_x_4) (decHints s31_P 20 [0x21e01e10e02003e1,0x22e098730]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 0xea10ea10ea10ea10
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,9,11,13,14,15],[0,1,2,3,5,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x10,0x200,0x800,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x400,0x1000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2]]
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 15 [0x13e02e22e00e1211,0x1e01e]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0x7f8a7f8a7f8a7f8a
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s33_B s15_B s15_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,7,8,9,10,11,12,13,14],[0,2,4,5,6,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s33_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2]]
def s33_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 16 [0x3e01e21e0201e121,0x1e01e1]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 0x54e454e454e454e4
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
def s34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,5,6,7,10,12,14],[0,1,3,4,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x4,0x20,0x40,0x80,0x400,0x1000,0x4000]
def s34_QM : List Nat := [0x1,0x2,0x8,0x10,0x100,0x200,0x800,0x2000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s34_d_3 : List (List Nat) := [[w0,w1,w40,w22],[w0,w41,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 2 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w0,w3,w2,w22],[w0,w1,w2,w22,w42],[w24,w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 2) (nx := s34_x_3) (decHints s34_P 8 [0x14032211]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 3 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 3) (nx := s34_x_4) (decHints s34_P 17 [0x1e056451e00e1311,0x3e01e1]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 0x54a854a854a854a8
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s35_B s8_B s8_L (by decide +kernel)
def s35_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,7,10,12,14],[0,1,2,4,6,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x8,0x20,0x80,0x400,0x1000,0x4000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x100,0x200,0x800,0x2000,0x8000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x2e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0x10ec10ec10ec10ec
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s36_B s4_B s4_L (by decide +kernel)
def s36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,5,6,7,12],[0,1,4,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x4,0x8,0x20,0x40,0x80,0x1000]
def s36_QM : List Nat := [0x1,0x2,0x10,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,2]]
def s36_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 12 [0x2e12e01e23e03e1,0x1e]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 0x7488748874887488
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s37_B s5_B s5_L (by decide +kernel)
def s37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(0,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,7,10,12,13,14],[0,1,2,4,5,6,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x8,0x80,0x400,0x1000,0x2000,0x4000]
def s37_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x800,0x8000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,2,4,7,1,5,8,9,3,6]]
def s37_d_2 : List (List Nat) := [[w14,w37,w23]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_2 : LevelN true s37_T 2 s37_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0x2]) s37_cfg (LevelN_nil true s37_T 1) rfl rfl (by decide +kernel)
def s37_x_2 := toC16 s37_d_2
theorem s37_n_2 : 1 = s37_d_2.length := rfl
def s37_d_3 : List (List Nat) := [[w14,w37,w2,w22],[w35,w14,w2,w22],[w43,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 1) (nx := s37_x_2) (decHints s37_P 3 [0x232]) s37_cfg s37_l_2 s37_n_2 rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 3 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w14,w1,w2,w22],[w0,w37,w1,w2,w22],[w35,w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 20 [0x9043256351e25211,0x64071]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 3 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 3) (nx := s37_x_4) (decHints s37_P 20 [0xe04001e11e01e131,0x42e078860]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 0xae4eae4eae4eae4e
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (0xcccccccccccccccc,4,[0,2,3],true) := mkSlice (w := 2) s38_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s38_B s2_B s2_L (by decide +kernel)
def s38_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],true),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,0,1)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,6,9,10,11,13,15],[0,4,5,7,8,12,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x4,0x8,0x40,0x200,0x400,0x800,0x2000,0x8000]
def s38_QM : List Nat := [0x1,0x10,0x20,0x80,0x100,0x1000,0x4000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s38_d_3 : List (List Nat) := [[w0,w1,w40,w22],[w0,w44,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 2 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w5,w0,w2,w22],[w0,w1,w2,w22,w42],[w24,w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 2) (nx := s38_x_3) (decHints s38_P 8 [0x41032211]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 3 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 3) (nx := s38_x_4) (decHints s38_P 15 [0xe11e056451e032e1,0x3e01]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 0xee02ee02ee02ee02
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,9,10,11,13,14,15],[0,2,3,4,5,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s39_QM : List Nat := [0x1,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x1000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 0x76aa76aa76aa76aa
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s40_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s40_B s14_B s14_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(1,[(0,1,2)]),(2,[(2,0,1)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,3,5,7,9,10,12,13,14],[0,2,4,6,8,11,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s40_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x800,0x8000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s40_d_2 : List (List Nat) := [[w0,w45,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_2 : LevelN true s40_T 2 s40_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [0x4]) s40_cfg (LevelN_nil true s40_T 1) rfl rfl (by decide +kernel)
def s40_x_2 := toC16 s40_d_2
theorem s40_n_2 : 1 = s40_d_2.length := rfl
def s40_d_3 : List (List Nat) := [[w0,w1,w45,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 1) (nx := s40_x_2) (decHints s40_P 1 [0x3]) s40_cfg s40_l_2 s40_n_2 rfl (by decide +kernel)
def s40_x_3 := toC16 s40_d_3
theorem s40_n_3 : 1 = s40_d_3.length := rfl
def s40_d_4 : List (List Nat) := [[w14,w0,w1,w2,w22],[w0,w1,w3,w2,w22],[w13,w0,w1,w2,w22],[w5,w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 1) (nx := s40_x_3) (decHints s40_P 12 [0x126301212512]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 4 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 4) (nx := s40_x_4) (decHints s40_P 18 [0x2111e00e12119873,0x9e00e1]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x8c448c448c448c44
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s41_B s15_B s15_L (by decide +kernel)
def s41_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,6,10,11,15],[0,1,3,4,5,7,8,9,12,13,14])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x4,0x40,0x400,0x800,0x8000]
def s41_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x1000,0x2000,0x4000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w0,w1,w2,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x7e0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 0xeaeee044eaeee044
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s42_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xcccccccccccccccc,5,[0,2,3,4],true) := mkSlice (w := 2) s42_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s42_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s42_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s42_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0xcccc0000cccc,3,[0,2,3],true) := mkSlice (w := 2) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],true) := mkSlice (w := 2) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0xf0f00000f0f0,3,[0,1,3],false) := mkSlice (w := 4) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0xf000f000f000f,3,[0,1,4],false) := mkSlice (w := 0) s42_B s0_B s0_L (by decide +kernel)
def s42_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false),(0xcccccccccccccccc,5,[0,2,3,4],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xcccc0000cccc,3,[0,2,3],true),(0xc0c0c0c0c0c0c0c,3,[0,3,4],true),(0xf0f00000f0f0,3,[0,1,3],false),(0xf000f000f000f,3,[0,1,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(3,0,1)]),(1,[(2,0,3)]),(0,[(0,2,3)]),(1,[(3,1,2)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,6,13,14,15,17,18,19,21,22,23,25,27,29,30,31],[0,1,3,4,5,7,8,9,10,11,12,16,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x4,0x40,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s42_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x10000,0x100000,0x1000000,0x4000000,0x10000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0,1,2,3,4,8,14,15,16,13,9,10,18,19,6,7],[5,17,11,12]]
def s42_d_4 : List (List Nat) := [[w5,w0,w2,w22,w46],[w47,w5,w0,w2,w22],[w5,w0,w23,w22,w48],[w49,w5,w0,w22,w48],[w47,w0,w50,w2,w22],[w47,w0,w1,w23,w22],[w47,w49,w0,w1,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 1 [0x5b]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 7 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w5,w0,w2,w22,w48],[w47,w0,w1,w2,w22],[w0,w1,w23,w22,w48],[w49,w0,w1,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 7) (nx := s42_x_4) (decHints s42_P 40 [0xb6b0b00876aa911,0x3b1b7b5473b2b1b6,0x4b4588b223322324,0x4b42b]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 4 = s42_d_5.length := rfl
def s42_d_6 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 4) (nx := s42_x_5) (decHints s42_P 27 [0x61e05445233292e1,0x5e08323721e05e10]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 7 := lowSearch s42_B s42_l_6 (by decide +kernel)

def s43_T : Nat := 0x1555104415551044
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s43_B s23_B s23_L (by decide +kernel)
def s43_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,6,12,16,18,20,22,24,26,28],[0,1,3,4,5,7,8,9,10,11,13,14,15,17,19,21,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x4,0x40,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s43_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_6 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x20fe0]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 0x1044e0441044e044
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false) := mkSlice (w := 4) s44_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s44_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s44_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s44_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s44_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s44_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s44_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s44_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SliceProp true s44_R s44_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s44_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_9 : SliceProp true s44_R s44_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_10 : SliceProp true s44_R s44_T (0xf0f00000f0f00000,4,[0,1,3],false) := mkSlice (w := 20) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_11 : SliceProp true s44_R s44_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s44_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_12 : SliceProp true s44_R s44_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s44_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_13 : SliceProp true s44_R s44_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s44_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_14 : SliceProp true s44_R s44_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],true) := mkSlice (w := 6) s44_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_15 : SliceProp true s44_R s44_T (0xcccc0000cccc,3,[0,2,3],true) := mkSlice (w := 2) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_16 : SliceProp true s44_R s44_T (0xf0f00000f0f0,3,[0,1,3],false) := mkSlice (w := 4) s44_B s0_B s0_L (by decide +kernel)
def s44_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x3333333333333333,5,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0x5555000055550000,4,[1,2,3],false),(0x3030303030303030,4,[0,3,4],false),(0x5050505050505050,4,[1,3,4],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xf000f000f000f000,4,[0,1,4],false),(0x3300330033003300,4,[0,2,4],false),(0x5500550055005500,4,[1,2,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],true),(0xcccc0000cccc,3,[0,2,3],true),(0xf0f00000f0f0,3,[0,1,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_16
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(1,0,1)]),(11,[(1,0,1)]),(8,[(0,0,1)]),(12,[(0,1,2)]),(12,[(2,1,2)]),(7,[(0,1,2)]),(12,[(0,0,1)]),(12,[(0,0,1),(0,1,2)]),(12,[(3,0,1)]),(12,[(2,1,2),(3,0,1)]),(3,[(0,2,3)]),(0,[(1,0,1),(2,2,3)]),(0,[(1,0,1),(0,2,3)]),(7,[(3,0,1)]),(13,[(0,1,2)]),(0,[(3,0,1)]),(0,[(3,0,1),(3,0,2)]),(7,[(3,1,2)]),(11,[(3,0,1)]),(9,[(2,1,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,0,2)]),(0,[(3,0,2),(2,2,3)]),(0,[(3,0,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(8,[(2,1,2)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(9,[(0,1,2)])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,6,13,14,15,18,22,28],[0,1,3,4,5,7,8,9,10,11,12,16,17,19,20,21,23,24,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x4,0x40,0x2000,0x4000,0x8000,0x40000,0x400000,0x10000000]
def s44_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 48 48 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[2,12,7,3,8,11,4,1,13,5,10,6,18,9,0,22],[15,21,20,27,14,48,19,49,17,46,51,31,66,35,50,26],[52,53,55,61,64,25,28,38,54,56,57,58,62,65,29,70],[30,59,63,100,123,124,129,45,68,71,83,94,95,101,103,110],[60,67,69,72,86,89,90,93,96,98,104,105,106,108,117,118],[127,32,39,73,74,75,76,77,79,80,87,91,92,99,102,107],[109,111,114,119,125,126,128,145,33,160,42,43,36,78,81,82],[84,97,37,113,115,116,120,122,130,131,136,142,147,149,150,153],[16,85,88,112,121,132,133,134,135,137,138,139,140,141,143,144],[146,151,152,41,24,23,148,40,34,44,47,154,155,156,157,158],[159,161,162,163,164,165,166,167,168,169,170,171]]
def s44_d_2 : List (List Nat) := [[w51,w52,w53],[w51,w53,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_2 : LevelN true s44_T 2 s44_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 1 [0x1b]) s44_cfg (LevelN_nil true s44_T 1) rfl rfl (by decide +kernel)
def s44_x_2 := toC16 s44_d_2
theorem s44_n_2 : 2 = s44_d_2.length := rfl
def s44_d_3 : List (List Nat) := [[w55,w3,w23,w48],[w51,w56,w3,w22],[w57,w3,w42,w48],[w58,w3,w23,w59],[w60,w3,w61,w23],[w51,w34,w56,w1],[w52,w53,w23,w48],[w51,w62,w1,w53],[w57,w1,w53,w48],[w1,w53,w63,w48],[w1,w64,w53,w61],[w51,w65,w1,w53],[w53,w23,w54,w48],[w51,w1,w53,w61],[w53,w61,w23,w54],[w66,w53,w23,w48],[w51,w66,w53,w23],[w51,w0,w37,w52],[w51,w0,w37,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_3 : LevelN true s44_T 3 s44_d_3 := levelStep_fast (nl := 2) (nx := s44_x_2) (decHints s44_P 14 [0xcb1bab1babab0e1b,0xcb1b5ab1b0e]) s44_cfg s44_l_2 s44_n_2 rfl (by decide +kernel)
def s44_x_3 := toC16 s44_d_3
theorem s44_n_3 : 19 = s44_d_3.length := rfl
def s44_d_4_0 : List (List Nat) := [[w53,w3,w23,w48],[w0,w37,w3,w61,w23],[w51,w0,w37,w3,w23],[w67,w3,w23,w22,w48],[w55,w3,w2,w22,w48],[w0,w68,w3,w23,w48],[w0,w1,w64,w69,w22],[w70,w71,w0,w1,w22],[w0,w1,w29,w23,w69],[w70,w0,w1,w29,w23],[w0,w1,w29,w61,w23],[w51,w0,w1,w29,w23],[w0,w1,w29,w2,w72],[w73,w0,w1,w29,w2],[w56,w3,w23,w22,w48],[w51,w74,w0,w3,w22],[w0,w1,w64,w61,w22],[w0,w1,w75,w23,w48],[w51,w65,w0,w1,w22],[w76,w29,w3,w2,w48],[w77,w3,w22,w42,w48],[w78,w3,w2,w42,w48],[w79,w3,w23,w42,w48],[w80,w3,w2,w42,w48],[w81,w3,w23,w42,w48],[w29,w53,w3,w23,w48],[w29,w53,w3,w2,w82],[w0,w64,w3,w69,w22],[w70,w71,w0,w3,w22],[w0,w29,w3,w23,w69],[w70,w0,w29,w3,w23],[w0,w29,w3,w61,w23],[w51,w0,w29,w3,w23],[w0,w29,w3,w2,w72],[w73,w0,w29,w3,w2],[w57,w0,w3,w22,w48],[w0,w3,w83,w22,w48],[w0,w3,w84,w22,w48],[w0,w80,w3,w23,w48],[w0,w64,w3,w61,w22],[w0,w3,w75,w23,w48],[w51,w65,w0,w3,w22],[w3,w23,w59,w22,w48],[w3,w61,w23,w59,w22],[w58,w0,w3,w61,w23],[w73,w3,w2,w22,w85],[w5,w34,w61,w23,w48],[w5,w34,w61,w23],[w51,w5,w34,w23],[w5,w34,w86,w2],[w51,w5,w62,w22],[w58,w5,w0,w61,w23],[w87,w0,w1,w23,w48],[w34,w67,w1,w23,w48],[w34,w56,w1,w23,w48],[w51,w74,w34,w0,w1],[w34,w1,w23,w59,w48],[w34,w1,w61,w23,w59],[w1,w53,w23,w48,w88],[w0,w89,w1,w23,w48],[w90,w1,w53,w23,w48],[w62,w1,w53,w23,w48],[w0,w1,w53,w61,w23],[w51,w0,w1,w53,w23],[w91,w1,w53,w22,w48],[w78,w1,w53,w2,w48],[w1,w92,w53,w23,w48],[w1,w53,w23,w48,w93],[w1,w53,w94,w22,w48],[w1,w53,w2,w95,w48],[w96,w1,w53,w23,w48],[w97,w1,w53,w23,w48],[w1,w64,w53,w23,w48],[w65,w1,w53,w23,w48],[w1,w53,w61,w23,w48],[w1,w53,w61,w23],[w51,w1,w53,w23,w48],[w51,w1,w53,w23],[w0,w37,w52,w23,w48],[w51,w62,w0,w37,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4_0 : LevelN true s44_T 4 s44_d_4_0 := levelStep_fast (nl := 19) (nx := s44_x_3) (decHints s44_P 179 [0x50e1b52e1b2b2b44,0xb3b4bb40ebbabab1,0x2b6b6ba1b1b6b1b7,0xbb1b1b95f51bcbcb,0x1b23c5d3c1b1b4c4,0xbbb1bbb1e1ab123c,0x1b7b1b41bbb4bb41,0xb3c6b6b20e1b6b1b,0xb4ccb4bb1b1b95fa,0xb5c1bfb4b2b4b1b1,0xb6b7b4b6b4b4b0cf,0x3f2e4c4b22d5f4b6,0xb6b6b6c6c2b2b4c1,0xb57b1b7c3b4dc4b4,0x48ecec51b7c1b6b1,0x4848fcfc1bfcec1b,0x8c450f6d1bdc0d1b,0x1b0d1b1b7b1d1b1b,0xc6b9c8c1b47d1b8c,0x1b5dc6d1b6b4e1b8,0x4c7c2d13f2d]) s44_cfg s44_l_3 s44_n_3 rfl (by decide +kernel)
def s44_d_4_1 : List (List Nat) := [[w0,w37,w23,w54,w48],[w51,w0,w37,w1,w61],[w0,w1,w61,w23,w98],[w0,w37,w61,w23,w54],[w0,w99,w1,w23,w48],[w0,w37,w66,w23,w48],[w51,w0,w99,w1,w23],[w51,w0,w37,w66,w23],[w0,w1,w61,w23,w100],[w0,w1,w55,w23,w48],[w70,w101,w0,w1,w22],[w70,w0,w68,w1,w23],[w51,w0,w68,w1,w23],[w51,w0,w1,w52,w22],[w51,w0,w56,w1,w22],[w51,w74,w0,w66,w22],[w51,w74,w0,w1,w72],[w51,w0,w1,w54,w22],[w58,w0,w1,w23,w59],[w58,w0,w1,w23,w54],[w0,w60,w1,w61,w23],[w0,w1,w66,w23,w72],[w73,w6,w1,w22,w85],[w73,w0,w1,w102,w22],[w73,w0,w1,w103,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4_1 : LevelN true s44_T 4 s44_d_4_1 := levelStep_fast (nl := 19) (nx := s44_x_3) (decHints s44_P 30 [0xd1c1da1ca8c1c50f,0xb13f2d4c5ab59ca7,0xfba1c6b54f52c6cc,0xe55c5]) s44_cfg s44_l_3 s44_n_3 rfl (by decide +kernel)
def s44_d_4 : List (List Nat) := (s44_d_4_0 ++ s44_d_4_1)
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := (LevelN_append s44_l_4_0 s44_l_4_1)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 105 = s44_d_4.length := by decide +kernel
def s44_d_5_0 : List (List Nat) := [[w53,w3,w2,w22,w48],[w0,w37,w3,w23,w48],[w104,w0,w3,w22,w48],[w67,w3,w2,w22,w48],[w0,w68,w3,w2,w22,w48],[w105,w0,w3,w23,w22,w48],[w0,w1,w29,w3,w23,w48],[w0,w1,w64,w2,w22,w48],[w71,w0,w1,w2,w22,w48],[w0,w1,w29,w23,w2,w48],[w0,w1,w29,w23,w48],[w0,w1,w29,w69,w2,w22],[w70,w0,w1,w29,w2,w22],[w0,w1,w29,w2,w82],[w74,w0,w3,w23,w22,w48],[w0,w1,w64,w23,w22,w48],[w65,w0,w1,w23,w22,w48],[w0,w1,w3,w61,w23,w22],[w51,w0,w1,w3,w23,w22],[w29,w3,w2,w42,w48],[w79,w3,w2,w22,w42,w48],[w81,w3,w2,w22,w42,w48],[w3,w23,w42,w48],[w106,w3,w2,w42],[w29,w53,w3,w2,w22,w48],[w0,w64,w3,w2,w22,w48],[w71,w0,w3,w2,w22,w48],[w0,w29,w3,w23,w2,w48],[w0,w29,w3,w23,w48],[w0,w29,w3,w69,w2,w22],[w70,w0,w29,w3,w2,w22],[w0,w29,w3,w2,w82],[w77,w0,w3,w2,w22,w48],[w77,w0,w3,w22,w48],[w78,w0,w3,w2,w22,w48],[w0,w79,w3,w23,w22,w48],[w49,w0,w79,w3,w22,w48],[w0,w80,w3,w2,w22,w48],[w81,w0,w3,w23,w22,w48],[w0,w64,w3,w23,w22,w48],[w65,w0,w3,w23,w22,w48],[w0,w3,w61,w23,w22,w48],[w0,w3,w61,w23,w22],[w51,w0,w3,w23,w22],[w3,w2,w22,w85,w48],[w3,w2,w82,w22,w85],[w5,w34,w23,w48],[w106,w5,w34,w2],[w5,w62,w23,w22,w48],[w5,w0,w61,w23,w22,w48],[w5,w0,w61,w23,w22],[w51,w5,w0,w23,w22],[w87,w0,w1,w2,w22,w48],[w34,w67,w1,w2,w22,w48],[w34,w0,w68,w1,w2,w48],[w105,w34,w0,w1,w23,w48],[w74,w34,w0,w1,w23,w48],[w34,w0,w1,w61,w23,w48],[w34,w0,w1,w61,w23],[w51,w34,w0,w1,w23],[w1,w53,w2,w22,w48,w88],[w107,w0,w1,w2,w22,w48],[w0,w37,w1,w23,w48,w88],[w0,w37,w1,w2,w108,w48],[w0,w89,w1,w2,w22,w48],[w109,w0,w1,w23,w22,w48],[w0,w1,w61,w23,w22,w88],[w0,w1,w110,w23,w22,w48],[w90,w1,w53,w2,w22,w48],[w90,w0,w37,w1,w23,w48],[w0,w1,w53,w23,w48],[w1,w92,w53,w2,w22,w48],[w1,w53,w2,w22,w48,w93],[w96,w1,w53,w2,w22,w48],[w97,w1,w53,w2,w22,w48],[w1,w53,w23,w48],[w62,w0,w37,w1,w23,w48],[w0,w37,w1,w61,w23,w48],[w0,w37,w1,w61,w23],[w51,w0,w37,w1,w23,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5_0 : LevelN true s44_T 5 s44_d_5_0 := levelStep_fast (nl := 105) (nx := s44_x_4) (decHints s44_P 669 [0x8111e4ab14117766,0x5542b8481b1e4ab4,0x1771e1660e413ccb,0xc25b29b9bfb0b0b1,0x16c12bfb5b6c2175,0x7cbbdc76bb044141,0xe181fcec5b3b3b41,0x11b108081b414140,0x3bdc24bb6d0d3b3b,0xc7c3b24bb50fec5b,0x9915b1885b2e181f,0xf7d5142b2b1d8c5b,0xc2d9c9b1b2b1b4a5,0xc1bcb1b7b1c1b1ba,0xd0e1b6b3dbc50d59,0xb1b1156d1c51b3c7,0xb111b1b1122160f1,0x5c1ed124d70f1dd2,0xd1411ab11e1b280f,0x3e1b0e2b80f4b4b4,0x11e1b1221b6e23e1,0xbb7691f81f0e177e,0x1b14b1f1bbba1f1b,0xb81f823fc1f5b40b,0x1b42b1181b0e141a,0x1f1bbb24e1fd1f1b,0x1bbb2433fc1f5b4a,0x85b1e191f23fb1f4,0x5d5b243f0e5b2211,0xddd5b5d5d9b53ffd,0xd715d5b9b9b5b5d5,0x4ffd1b4d5b70f24f,0x1fb5b90f2ed75c46,0x1b1ba5f2b180f90f,0x1bac74f1df1f1b9b,0x4bbc1b2bb0fa0f1b,0xf0c3e1b0c02f7b7b,0x12f1b4b1bd1f1bf1,0x4b1b0e4b1b1bbc1b,0x1b4b1e1b6b6b3d1b,0xe1be1fa0f1b4b1e,0x87725b8825b6685b,0xf5b1180e5b281e2,0xb2b889e1212e288c,0xf4b4b10f00f1e82,0xc1e85e163fae22cd,0x4b2c4b2c4e2b82ea,0xb7b4b73f00f88e0f,0xb0c7b7b2c0c7b7b1,0x73f7b22f6b4b10f7,0x6bcc6b4b7b4b7b2c,0xbe0f2c0e4b1e6b1b,0x8d6b2cd0f6b4b6b6,0xb20f8d8017220f70,0x2b30f142b32f4412,0xb7b554b2bf0f00fa,0xf7b0c0c7ba5a0c7,0x52e4b54b550c01f1,0xb4b6ba5a4b6b6b0e,0x330f54b1e5d0f6b4,0x2f042f7911f7111f,0x48421f21f6aa5aa4,0x11f852f81b83e4ab,0xf2b2b41b408021f8,0xf83f184f46862f40,0xf68131f4a3f93f72,0xe41b2e4ab4482f41,0x3f72f94f1b1bb3f4,0xad1b9dc3f82f41f9,0xc52f4a2f42b1b92f,0xfbd4b2f4ac3f51fa,0x557bcb7b7b9d7b40,0x5bd557be3fa5ad3f,0xbd5aad4b4f4a4f]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5_1 : List (List Nat) := [[w51,w0,w37,w1,w23],[w0,w1,w61,w23,w22,w111],[w0,w1,w112,w23,w22,w48],[w0,w1,w23,w100,w48],[w6,w67,w1,w2,w22,w48],[w0,w113,w1,w2,w22,w48],[w114,w0,w1,w2,w22,w48],[w0,w115,w1,w2,w22,w48],[w0,w67,w1,w23,w22,w48],[w49,w0,w67,w1,w22,w48],[w0,w1,w55,w2,w22,w48],[w0,w116,w1,w2,w22,w48],[w101,w0,w1,w2,w22,w48],[w0,w68,w1,w23,w2,w48],[w0,w68,w1,w23,w48],[w70,w0,w68,w1,w2,w22],[w0,w116,w1,w23,w22,w48],[w51,w105,w0,w1,w23,w22],[w0,w1,w52,w23,w22,w48],[w51,w62,w0,w1,w22],[w0,w56,w1,w23,w22,w48],[w51,w74,w0,w1,w22,w48],[w51,w74,w0,w1,w22],[w0,w1,w23,w59,w22,w48],[w0,w1,w23,w54,w22,w48],[w51,w0,w1,w61,w22],[w0,w1,w61,w23,w59,w22],[w0,w1,w61,w23,w54,w22],[w58,w0,w1,w61,w23],[w0,w1,w66,w23,w22,w48],[w51,w0,w1,w66,w23,w22],[w51,w0,w1,w23,w72],[w106,w0,w1,w23,w82],[w6,w1,w2,w22,w85,w48],[w0,w1,w102,w2,w22,w48],[w117,w0,w1,w2,w22,w48],[w118,w0,w1,w2,w22,w48],[w6,w1,w2,w82,w22,w85],[w73,w0,w1,w2,w22,w85],[w0,w1,w102,w2,w82,w22],[w117,w0,w1,w2,w82,w22],[w118,w0,w1,w2,w82,w22],[w73,w0,w1,w2,w22,w119],[w0,w1,w103,w2,w82,w22]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5_1 : LevelN true s44_T 5 s44_d_5_1 := levelStep_fast (nl := 105) (nx := s44_x_4) (decHints s44_P 279 [0x62f5bd6bd4f6bc4f,0x1f56b3c6b6b92f6b,0xfa6b1e56b0ea0e55,0x1004b4b14ba5a5f3,0x7273ba1af3f3b3ba,0xc49b8d0420ffb75d,0x3b3bf4f08b9e4f05,0x16c8de4f05f8b3,0x54f915f8b1e13b3b,0x8b54f8ba9b05ff4f,0x25f02ba2fac515f5,0x513f1c25f0e52e4b,0x1f4b1e5e0f4c0e4b,0x404f2c40432f1d55,0x545f6b35f8b6b58b,0x56b7d5e5f551c04f,0x4bf0fb0f1e56b30f,0x5a5a50ac2fb2f5a0,0xa5bd8bc2f4b51e4b,0x3fa555f4b01f02fa,0xaab5f5d3f14fc2fe,0x8b22f12faa5a5a7b,0x8b7b14f7b8b0c55f,0x35f24fa0a4fb4faa,0x4ba4ba5c4f8b5d4f,0x54b4b5a5a6ba24fa,0x81ea6b6b45f50e4b,0xbaa11881800a51aa,0xf3f5f0b7094b3223,0x5f365f34fc0f2234,0x75f375f5ba5b2906]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5 : List (List Nat) := (s44_d_5_0 ++ s44_d_5_1)
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := (LevelN_append s44_l_5_0 s44_l_5_1)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 124 = s44_d_5.length := by decide +kernel
def s44_d_6_0 : List (List Nat) := [[w5,w3,w2,w22,w48],[w0,w37,w3,w2,w22,w48],[w35,w0,w3,w2,w22,w48],[w0,w120,w3,w2,w22,w48],[w105,w0,w3,w2,w22,w48],[w0,w1,w29,w3,w2,w22,w48],[w0,w1,w29,w2,w22,w48],[w121,w0,w1,w2,w22,w48],[w0,w1,w3,w23,w22,w48],[w0,w1,w3,w2,w82,w22],[w106,w0,w1,w3,w2,w22],[w3,w2,w22,w42,w48],[w0,w29,w3,w2,w22,w48],[w121,w0,w3,w2,w22,w48],[w0,w79,w3,w2,w22,w48],[w81,w0,w3,w2,w22,w48],[w0,w3,w23,w22,w48],[w0,w3,w2,w82,w22,w48],[w0,w3,w2,w82,w22],[w106,w0,w3,w2,w22],[w105,w5,w0,w2,w22,w48],[w5,w0,w122,w2,w22,w48],[w5,w34,w2,w22,w48],[w5,w0,w23,w22,w48],[w5,w0,w2,w82,w22,w48],[w5,w0,w2,w82,w22],[w106,w5,w0,w2,w22],[w0,w1,w23,w42,w48],[w0,w1,w40,w22,w48],[w106,w0,w1,w2,w42],[w0,w1,w2,w22,w123],[w124,w0,w1,w2,w22],[w105,w34,w0,w1,w2,w22,w48],[w34,w0,w1,w23,w48],[w106,w34,w0,w1,w2],[w0,w37,w1,w2,w22,w48,w88],[w35,w0,w1,w2,w22,w48,w88],[w109,w0,w1,w2,w22,w48],[w0,w1,w23,w22,w48,w88],[w0,w1,w2,w82,w22,w88],[w0,w1,w2,w108,w22,w48],[w90,w0,w37,w1,w2,w22,w48],[w90,w0,w1,w23,w22,w48],[w0,w1,w53,w2,w22,w48],[w1,w53,w2,w22,w48],[w0,w37,w1,w23,w48],[w125,w1,w2,w22,w48],[w0,w1,w126,w22,w48],[w0,w1,w2,w22,w127],[w128,w0,w1,w2,w22],[w0,w1,w129,w22,w48],[w0,w1,w2,w22,w130],[w0,w1,w2,w22,w131],[w39,w0,w1,w23,w48],[w0,w1,w132,w2,w22,w48],[w104,w0,w1,w22,w48],[w0,w1,w23,w22,w48,w111],[w0,w1,w2,w82,w22,w111],[w0,w1,w2,w100,w22,w48],[w0,w67,w1,w2,w22,w48],[w0,w68,w1,w2,w22,w48],[w105,w0,w1,w23,w22,w48],[w106,w105,w0,w1,w2,w22],[w62,w0,w1,w23,w22,w48],[w74,w0,w1,w23,w22,w48],[w0,w1,w61,w23,w22,w48],[w0,w1,w61,w23,w22],[w51,w0,w1,w23,w22,w48],[w51,w0,w1,w23,w22],[w0,w1,w23,w82,w22,w48],[w0,w1,w23,w82,w22],[w106,w0,w1,w23,w22,w48],[w106,w0,w1,w23,w22],[w0,w1,w2,w22,w85,w48],[w0,w1,w2,w22,w119,w48],[w106,w0,w1,w2,w82,w22],[w106,w0,w1,w2,w82],[w0,w1,w2,w82,w22,w85],[w0,w1,w2,w82,w22,w119],[w0,w1,w133,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6_0 : LevelN true s44_T 6 s44_d_6_0 := levelStep_fast (nl := 124) (nx := s44_x_5) (decHints s44_P 2518 [0xb40b444e613e60e7,0xb20b5b10b10b1140,0x11221144223e4140,0x686110e6767ab687,0xb14005b6260b6464,0x70b0b110b7111e4c,0x10b40b7700b0b00e,0xb00b116610b20b66,0xe6727119b9b1100,0x163c4662b4662621,0xb7212441990b616,0x790b0b9770b0bfb2,0x65c0b10b9b0b40b7,0x9b9b6c90b90b211e,0xb0b76761176125b2,0x70e1815bdc0b0b00,0x10787080e1617616,0xbec3b3b7c0b110b7,0x6d110d1fc39930b0,0xe0b10b118c5b150f,0xb399310b9b3b3b0,0xb9b0e10b0e10b10b,0x81b441412b42b119,0x141d11b12b2b81e1,0x57d6c14b118141cb,0xa8b100100d1dc9c5,0xe1212111c2d448ba,0xb15b15b1221185b2,0x5b35baa3d1e15b15,0xd5b100108c15b35b,0x212bc229295e2113,0x11b11e211212111e,0xe1001bcaabc1e1bc,0x2e160f11b2b2b1b0,0x1b170f22dd1611ab,0xb12b0e12b112b4d1,0x10e72b1b221b1b12,0x711220e1ed210e21,0xf180e16717ab80f8,0xb91f4481f118160,0x1f0b110b5b225b0b,0x5b823fc1f88b1f8a,0xb40e0b110b88d1f,0x10b15b0b20b80b9b,0x7889b9b8810e0b0e,0x45b5b2e2dd5b2672,0xf115b33fe1f5b42b,0xb53ffd0b220e0b43,0xb40e0bfb20b25b25,0xb220b64f0b10b9b0,0xb9b90f20e0b270f0,0x82b1b82b0e125b29,0x82b8812b4d1812b8,0x1f874f1b1bf1f82b,0x2b90f4b4bfd8811b,0xb02f4b1bb0fa0f0e,0x12f5b27121881881,0xb5b0b5b2e212727,0x843d45b5b225b85b,0x1e13e21225b225b8,0x2112882c0f828282,0xd1f82e5b1b5b3d81,0x5b3d3d1b3d5b8811,0x822bc00fe2881188,0x1bbc1e2ed14e2122,0x6288110e8118bc1b,0x90b0e61e11e47227,0x6262621244112426,0x1e42212422727662,0x2b4e1212441661e1,0x2b2bd2f81225e12b,0xf1d2f182280e788,0x22d2fd2f12b112b0,0x110f210e2112bd2f,0x414144144141480e,0xe12bd0f82b882b1,0xe482b82b00f1812b,0x2c22f4b4be0f63f0,0x7cc21221161624e1,0x114cc4cc1e212272,0x80e13e21222c22cc,0x128282cc828829e1,0x2ccccc2ccccc1121,0x121212273fde23e1,0x110f14e273f2e25e,0x2b0e12b4d1812b3e,0x582b82b080552b55,0xe502b01e11e0401e,0xb52b112b812b3e03,0xe01e582b82b1e052,0x3e53b0e03b01e11,0x2ed10e20205ae23e,0x28127e01e502056e,0x1e51e31e0525211,0x3e0351e33e01e31e,0xa1e07e23e0aae903,0xf0720f8d3837e01e,0x4188410e0230f132,0x12b1e82b3b2b3b58,0x2b552b00f1812b88,0xb1f0f55182b82b85,0x2f4b511f01f30f14,0x10e0c5fce232e254,0xe210f14e28558188,0x2f696721fc5f5511,0x3371990b062f40f5,0x4f000ba3b3b0b997,0x9aa83f9920b37738,0xfa8a2ba2b1e895b,0xa72f2b2b83f4a484,0x2b2b0a08a85aa93f,0xaa8a35b991337722,0x7372209089393a99,0xa862f0b60b690e23,0x70080e92ea83ba3b,0xf7a3f63231e98079,0x4b558b48b4b4aa31,0x2ba2b1e82b2b8008,0x6884b8b2b2b831fa,0x1f81e11e43e6ab68,0xb4617607870a3f82,0xf1439930b77143b3,0x616e6ab66111e441,0x4fb3f82f1e11e44e,0x43e18e49d144c3f9,0x80e4cb3e49d441f4,0x40e031f840f8ad55,0x92f4e454e43b43b4,0xb0b115b2f51f5a2f,0xb551e81e01e5180,0x3e00b10b13e050b5,0xe5140b80b43e03e5,0x400b40b41e81e01,0x3b0e03b00b40b41e,0xe5110b80b13e03e5,0x1e00b50b51e31e01,0xe93e0351e33e01e3,0xe03e20b20b23e0aa,0xe68667e00ba0ba1,0x61e01e61e81e01e4,0x3e03e43b0e03b01e,0x61e91e01e20e6266,0x1e9493e01e61e01e,0x31e01e40e68663e0,0xe33e01e31e01e61e,0xe050042e085e0341,0x2e41e81e50e48443,0x21330e6263e51e45,0x3b3b433766727633,0x4232341377310014,0x6341e31e4141e61e,0x31e61e31e10e63c6,0xa2b4b114b314e363,0xbd44a1a4a0e44b2b,0xa0e3fa1a15aad3fa,0xe3632990e2440a0,0x209019393a99aa1a,0x10b0b30300e27272,0x90eae3f1a3ba3ba9,0x2331e9106960010e,0x320f2a4f220bfb0b,0xf3b3bb4f77299273,0xf0e37738d00d4fc4,0x8d7f4f72323e4ff3,0x3b05f099032f115c,0xb0b300101e315f3b,0x35f31104f125f130,0xaa2b8bf3f2b310e3,0xf18b0e01145f558b,0x4a0e430f116c4404,0xa9663911c2f8b44a,0x1003a3a3932320e3,0x2b49c55f455a11e2,0xd0fac0e88baa8b2e,0x2b2b5ad82e52b52b,0xcb5f2b5514f4b0e5,0x1d8baa8b2e4552b9,0x44554545454f0f51,0x3fa0f5534f24f0e5,0x8b01f58b2b65f2b6,0x2f8b475f48b0c72f,0xa552ea8b7bbd7b59,0xf2d7b2e544fa5a5a,0xc06f8be0f7b0cb0,0xb7b16f7b11f6e58b,0xf5544f2e5a2f2e58,0x42ba4b2b0e5cd526,0xb4baaeb5a5a4a36f,0x4f54baa4b4b54b54,0xa5aac2faa6b551f2,0x4ba4ba5aa5a5a44f,0x56f5544f56ba46fa,0x2f6b4b02f1c6beb5,0x2e542f2e514f2e52,0xb180ea1e5b2f534f,0x10114142e8082b82,0xe0a1e50a3ba3b51e,0x81e50e18110e2fa3,0xe0101e11e582e01e,0xa82b0e2f00503e51,0xe0a53b3ba4a142b,0xa1aa1018aa88018,0x8a8a0e0e2fa05aa5,0x10e2f055a55a1a1a,0x1e582e01e50e181,0xf0e212f5b20a2e01,0x80b60b6321e38266,0x979233b86f3b76f8,0x10b0727003232337,0x1e30b10b196f70b7,0x9b33b0b3b9b1130b,0x29030b3003130909,0x322322a9a9191929,0x3aa3100131132002,0xe09e9a0a00e2f0a,0x85e31ea0e32337e2,0x83233a6f0e8c0f5b,0xf88b6f35b15b1338,0x90823223ad6fac6,0x1335b1e6f25b215b,0xba07f11f6f0e3113,0x2e07e209011313a5,0x3b01e91e01ea1e92,0x3e01e9a93b0e0]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6_1 : List (List Nat) := [[w0,w1,w134,w2,w22,w48],[w106,w0,w1,w134,w2,w22],[w0,w1,w135,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6_1 : LevelN true s44_T 6 s44_d_6_1 := levelStep_fast (nl := 124) (nx := s44_x_5) (decHints s44_P 88 [0xb10ba99270b720b,0x30030b3b3ba0e90b,0x1e919aa13009030b,0x11aa995e219a9191,0x50e1811a130011ea,0xe31e01e51e31e01e,0xe0351e33b0e03b01,0x3]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6 : List (List Nat) := (s44_d_6_0 ++ s44_d_6_1)
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := (LevelN_append s44_l_6_0 s44_l_6_1)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 83 = s44_d_6.length := by decide +kernel
def s44_d_7 : List (List Nat) := [[w0,w1,w3,w2,w22,w48],[w0,w3,w2,w22,w48],[w5,w0,w1,w2,w22,w48],[w5,w0,w2,w22,w48],[w0,w1,w2,w22,w42,w48],[w34,w0,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w88],[w90,w0,w1,w2,w22,w48],[w0,w37,w1,w2,w22,w48],[w0,w1,w2,w22,w38,w48],[w39,w0,w1,w2,w22,w48],[w35,w0,w1,w2,w22,w48],[w0,w120,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w111],[w136,w0,w1,w2,w22,w48],[w105,w0,w1,w2,w22,w48],[w0,w1,w23,w22,w48],[w0,w1,w2,w82,w22,w48],[w0,w1,w2,w82,w22],[w0,w1,w2,w22,w48,w137],[w106,w0,w1,w2,w22,w48],[w106,w0,w1,w2,w22],[w138,w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 83) (nx := s44_x_6) (decHints s44_P 1392 [0x7e713e7677ab64e7,0xb6db0b2b62b0bdb6,0x20bfb63c0b8680bc,0xb43b0bdb9b5c0b26,0xb0100bdc6cdb0b3,0xcdb30b9290b35b7c,0xb4db22db5bdb414e,0xd3e7ab7710d22fc5,0x850fdb2b2bdb4e76,0x82b9cdb7d221d8c8,0x1c2d2bdb220edb2b,0x3b0e61e767860f22,0x636160600e6463b6,0x745e7ab61e730e69,0xe640e640e61e712e,0x4dd0e620e610e610,0xb711221144223e41,0x70f626161646467a,0x1f1e74d2e761f2e7,0x61f220e61f414ed6,0xe7191f2281f80f4,0xe707703e756e76d1,0x112e062e052b2b51,0x1f053e0a1f050122,0x22553b03b0e03b0b,0xe0c1f23e00e72b5,0x70700d1f91e023f3,0xb2b71f8617c0e861,0x9292380e7883b2b3,0x14e704e74d14e738,0x1f221100171f2b2b,0xf82b80033f871f5e,0x20882b71f2271f71,0x377302fe7043f282,0x99353f88fda2b2ba,0xb90fa64f960e9693,0x3b9a930e9a3a2ba2,0x4f930e9f1f33b0e9,0x20e3731e700e9097,0xe3233b33b0e360e3,0xf0e7302fe7230300,0x35b88a0f5b2b2b85,0x85f2b82bb0f85f1e,0x602f676322e321e3,0x40e6cb1e6767612f,0xe0a0f8fd810011e,0x636166463b63b0e6,0x3e60e0601e630e69,0x110116e400c0f144,0x2e05445160b80b60,0x1e800f08070e0707,0x6013e06050b60b56,0x3b010f054e00b60b,0xe04554553b03b0e0,0x70e063f91e0d0f38,0x3b3b1e060070e080,0x22f94e0e0f4003b0,0x1e40e68668d31e0,0xe6062e042e61e81e,0x3e03e42e020f0401,0xb0e0717c0b1170b,0xb0e6113b0b3b4f2f,0xb3c0b63190b9130,0x53f81001f2f44816,0x60e0660b60b65b8,0x2f5b1400150b60b6,0x30110114f2ff2f4f,0xe6fb66337332f37,0xb1e363e312124242,0xe330f4333b33b3,0x42e3635e60e31303,0xb6312e341e31e41,0xe97939936e260b2,0x30b60b60b60b6297,0x3a4a4f0fa2e36636,0x33b0e93b9a930e9a,0xe90911f930e901f,0xe60e370e62671e60,0x160600e6463b63b0,0x39935e20e6266966,0x31e41436366335e6,0x2f37330e91330e94,0x3b33b0e393370e34,0xe321f30300e303f3,0x3f242dd60b5c0b60,0xb60b61e3e1f2120,0x2f03f362e30b60b6,0x2e303f1e303f4145,0x558ed189cec1340f,0xf833f80a1f0862f,0xc0f184f551b0f89,0xe3b52f1f0f1120f0,0xf5a3f93f572f83f0,0x5b20b3f82f041f31,0xf373eb2a280f122d,0xf1f0e38002337394,0x3c3f0e35baa13383,0x31301f0e31001336,0x31f53b3eb33b2e,0xe091e3eb350e3eba,0x81cfc100ad39d332,0x83892f3eb55881f1,0x131a2f3eb551800,0x41f53ebeb5eb310,0x2e07e2cdad9deb50,0x1ea2070e07039932,0x3e012e06039931e0,0x3b051f0a030e9a3,0xd095e03003b03b0e,0x9b2f96970e92979c,0xe3a93b93b0e960e,0x1e923220208e20e0,0xf31e91310011ea23,0x31e9a3aa0082fa40,0x9292931e0ad39d3a,0xad9dcda9acd919bd,0x2a291f1260f0d2eb,0xdaa143f80c1f02cd,0x70cda00b3f51001c,0xe060e010e070e080,0xe0d3f5003b03b3b1,0xe052a2112812eb32,0xe01e31e05aa51e31,0x33e0351e33]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7 := toC16 s44_d_7
theorem s44_n_7 : 23 = s44_d_7.length := rfl
def s44_d_8 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_8 : LevelN true s44_T 8 s44_d_8 := levelStep_fast (nl := 23) (nx := s44_x_7) (decHints s44_P 36 [0xc71e3bfb3c7cbab7,0xec1e3b7c7dc76c75,0xb7d1d8c50f6d0dfc,0xdd60f1c2d7e3b9c3,0x4d70f]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 9 := lowSearch s44_B s44_l_8 (by decide +kernel)

def s45_T : Nat := 0x1555eaee1555eaee
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s45_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (0xcccccccccccccccc,6,[0,2,3,4],true) := mkSlice (w := 2) s45_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s45_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s45_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s45_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_5 : SliceProp true s45_R s45_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s45_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_6 : SliceProp true s45_R s45_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],true) := mkSlice (w := 2) s45_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_7 : SliceProp true s45_R s45_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s45_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_8 : SliceProp true s45_R s45_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s45_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_9 : SliceProp true s45_R s45_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s45_B s12_B s12_L (by decide +kernel)
def s45_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],true),(0x5555555555555555,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf000f000f000f,4,[0,1,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],true),(0x5050505050505050,4,[1,3,4],false),(0xf000f000f000f000,4,[0,1,4],false),(0x5500550055005500,4,[1,2,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_9
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,16,18,20,22,24,26,28],[0,4,8,10,12,17,19,21,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s45_QM : List Nat := [0x1,0x10,0x100,0x400,0x1000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 10 10 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0,4,1,3,2,6,5,9,7,8,10]]
def s45_d_6 : List (List Nat) := [[w0,w1,w23,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 33 [0x7862e10e393372e5,0x1e51e161351e378,0x161e11e30e]) s45_cfg (LevelN_nil true s45_T 5) rfl rfl (by decide +kernel)
def s45_x_6 := toC16 s45_d_6
theorem s45_n_6 : 1 = s45_d_6.length := rfl
def s45_d_7 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 1) (nx := s45_x_6) (decHints s45_P 21 [0x21e0208e42e042e2,0x16165e0a07e]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 8 := lowSearch s45_B s45_l_7 (by decide +kernel)

def s46_T : Nat := 0x1510eae01510eae0
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s46_B s36_B s36_L (by decide +kernel)
def s46_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[5,6,7,9,11,13,14,15,20,24,26,28],[0,1,2,3,4,8,10,12,16,17,18,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x100000,0x1000000,0x4000000,0x10000000]
def s46_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0]]
def s46_d_6 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 2 [0x1cfe0]) s46_cfg (LevelN_nil true s46_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 7 := lowSearch s46_B s46_l_6 (by decide +kernel)

def s47_T : Nat := 0x5504ae045504ae04
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s47_B s34_B s34_L (by decide +kernel)
def s47_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[2,9,10,11,13,15,18,24,26,28,30],[0,1,3,4,5,6,7,8,12,14,16,17,19,20,21,22,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x4,0x200,0x400,0x800,0x2000,0x8000,0x40000,0x1000000,0x4000000,0x10000000,0x40000000]
def s47_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x1000,0x4000,0x10000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x21fe0]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def s48_T : Nat := 0x1514eee41514eee4
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s48_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s48_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_2 : SliceProp true s48_R s48_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s48_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_3 : SliceProp true s48_R s48_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s48_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_4 : SliceProp true s48_R s48_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s48_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_5 : SliceProp true s48_R s48_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s48_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_6 : SliceProp true s48_R s48_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s48_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_7 : SliceProp true s48_R s48_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s48_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_8 : SliceProp true s48_R s48_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s48_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_9 : SliceProp true s48_R s48_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s48_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_10 : SliceProp true s48_R s48_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s48_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_11 : SliceProp true s48_R s48_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s48_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_12 : SliceProp true s48_R s48_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s48_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_13 : SliceProp true s48_R s48_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s48_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_14 : SliceProp true s48_R s48_T (0x33003300330033,4,[0,2,4],false) := mkSlice (w := 0) s48_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_15 : SliceProp true s48_R s48_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s48_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_16 : SliceProp true s48_R s48_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s48_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_17 : SliceProp true s48_R s48_T (0xcc00cc00cc00cc,3,[0,2,4],true) := mkSlice (w := 2) s48_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_18 : SliceProp true s48_R s48_T (0xff000000ff,3,[0,1,2],false) := mkSlice (w := 0) s48_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_19 : SliceProp true s48_R s48_T (0xf0f00000f0f,3,[0,1,3],false) := mkSlice (w := 0) s48_B s0_B s0_L (by decide +kernel)
def s48_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xffff0000ffff,4,[0,1,2,3],false),(0xf000f000f000f00,4,[0,1,4],false),(0xf000f000f000f000,4,[0,1,4],false),(0x5500550055005500,4,[1,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0x303030303030303,4,[0,3,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0x33003300330033,4,[0,2,4],false),(0x55005500550055,4,[1,2,4],false),(0x5555000055550000,4,[1,2,3],false),(0xcc00cc00cc00cc,3,[0,2,4],true),(0xff000000ff,3,[0,1,2],false),(0xf0f00000f0f,3,[0,1,3],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_19
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(2,[(1,0,1)]),(9,[(1,0,1)]),(16,[(1,1,2)]),(3,[(0,0,1)]),(3,[(1,1,2),(0,0,1)]),(0,[(1,0,1)]),(8,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,2,3),(3,0,1)]),(2,[(1,0,3)]),(0,[(3,0,3)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(2,0,1),(1,1,2)]),(0,[(3,1,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(15,[(3,1,2)])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[2,5,6,7,9,10,11,13,14,15,18,20,24,26,28],[0,1,3,4,8,12,16,17,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [0x4,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s48_QM : List Nat := [0x1,0x2,0x8,0x10,0x100,0x1000,0x10000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 38 38 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[4,12,10,2,3,9,5,6,16,0,1,11,7,20,8,21],[14,22,15,18,38,19,39,17,42,40,43,44,50,41,45,46],[49,47,48,51,52,53,55,56,61,34,54,58,59,63,64,66],[67,69,70,73,28,57,62,13,65,29,68,72,36,74,76,77],[78,79,60,71,33,35,75,25,27,31,32,82,83,24,26,37],[23,30,80,81,84,85,86]]
def s48_d_3 : List (List Nat) := [[w3,w139,w140,w48],[w141,w3,w4,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_3 : LevelN true s48_T 3 s48_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 0 []) s48_cfg (LevelN_nil true s48_T 2) rfl rfl (by decide +kernel)
def s48_x_3 := toC16 s48_d_3
theorem s48_n_3 : 2 = s48_d_3.length := rfl
def s48_d_4 : List (List Nat) := [[w105,w3,w4,w140,w48],[w3,w2,w139,w22,w48],[w0,w3,w142,w140,w48],[w143,w67,w3,w2,w48],[w67,w3,w2,w140,w48],[w0,w1,w144,w140,w48],[w79,w3,w4,w140,w48],[w81,w3,w4,w140,w48],[w0,w3,w145,w140,w48],[w0,w79,w3,w146,w48],[w141,w0,w3,w2,w48],[w0,w144,w3,w140,w48],[w0,w147,w1,w140,w48],[w0,w1,w148,w140,w48],[w15,w0,w1,w149,w48],[w0,w9,w1,w149,w48],[w0,w1,w139,w140,w48],[w47,w0,w1,w142,w140],[w0,w67,w1,w150,w48],[w0,w151,w1,w2,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := levelStep_fast (nl := 2) (nx := s48_x_3) (decHints s48_P 18 [0x9b14bbb24b9b9b4b,0x95bcb150b9bbb5b]) s48_cfg s48_l_3 s48_n_3 rfl (by decide +kernel)
def s48_x_4 := toC16 s48_d_4
theorem s48_n_4 : 20 = s48_d_4.length := rfl
def s48_d_5 : List (List Nat) := [[w5,w79,w3,w2,w22,w48],[w105,w3,w2,w4,w22,w48],[w1,w3,w4,w140,w48],[w0,w3,w2,w142,w22,w48],[w15,w0,w3,w140,w48],[w67,w3,w2,w22,w48],[w105,w0,w3,w2,w140,w48],[w18,w0,w1,w3,w140,w48],[w152,w0,w1,w3,w140,w48],[w0,w1,w144,w2,w22,w48],[w79,w3,w2,w4,w22,w48],[w81,w3,w2,w4,w22,w48],[w3,w4,w140,w48],[w0,w3,w2,w153,w22,w48],[w0,w3,w2,w145,w22,w48],[w18,w0,w3,w140,w48],[w0,w79,w3,w2,w154,w48],[w78,w0,w79,w3,w2,w48],[w0,w79,w3,w2,w140,w48],[w49,w0,w79,w3,w2,w48],[w81,w0,w3,w2,w140,w48],[w152,w0,w3,w140,w48],[w0,w144,w3,w2,w22,w48],[w152,w5,w0,w140,w48],[w0,w147,w1,w2,w22,w48],[w105,w0,w1,w4,w140,w48],[w0,w1,w155,w140,w48],[w0,w1,w2,w148,w22,w48],[w15,w0,w1,w140,w48,w88],[w109,w0,w1,w2,w140,w48],[w0,w1,w2,w149,w48],[w15,w90,w0,w1,w140,w48],[w0,w17,w1,w140,w48],[w0,w1,w2,w139,w22,w48],[w47,w0,w1,w2,w142,w22],[w0,w1,w142,w140,w48],[w0,w115,w67,w1,w2,w48],[w143,w0,w67,w1,w2,w48],[w0,w67,w1,w2,w140,w48],[w49,w0,w67,w1,w2,w48],[w0,w156,w1,w140,w48],[w157,w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := levelStep_fast (nl := 20) (nx := s48_x_4) (decHints s48_P 261 [0xb11229b4b14b75b2,0x19b16b11e24b0e12,0xe12b1ebbb1e23133,0x1e4b11eb17b121f1,0xcbdb772ccb4b4b44,0x50e130e19b14b2db,0x4b0c7b214bfb41fb,0x1e20e10e2b3c14b1,0x21e4b1e23c6b6b0c,0x2e12b2b4c4bb5b4e,0x5b1e4b114c4b7b5b,0x5b31f7c24b10c6c2,0xb5c4b4b6b3c14bdb,0x6b115c4b4b1e17b5,0xd6b112b0e15b5b6b,0x6b8b9b1c51c6b9d9,0x558b6b118b6b336b,0x53b9c8c58c32e58b,0xe0b990b9cac3e23,0x2b30e12b1558b522,0xfc3bb1e58b8b5531,0xc8b8bfc1ebbc00a9,0x95bccacb3e51133b,0xcb3b9aad352db22c,0x41f118b8b6b6b552,0x7455330e5]) s48_cfg s48_l_4 s48_n_4 rfl (by decide +kernel)
def s48_x_5 := toC16 s48_d_5
theorem s48_n_5 : 42 = s48_d_5.length := by decide +kernel
def s48_d_6 : List (List Nat) := [[w5,w3,w2,w22,w48],[w1,w3,w2,w4,w22,w48],[w0,w3,w2,w12,w22,w48],[w15,w0,w3,w2,w22,w48],[w0,w120,w3,w2,w22,w48],[w105,w0,w3,w2,w22,w48],[w18,w0,w1,w3,w2,w22,w48],[w0,w1,w79,w3,w2,w22,w48],[w0,w1,w79,w2,w22,w48],[w81,w0,w1,w2,w22,w48],[w0,w1,w3,w2,w140,w48],[w152,w0,w1,w3,w2,w22,w48],[w3,w2,w4,w22,w48],[w0,w3,w2,w158,w22,w48],[w18,w0,w3,w2,w22,w48],[w0,w79,w3,w2,w22,w48],[w81,w0,w3,w2,w22,w48],[w0,w3,w2,w140,w48],[w152,w0,w3,w2,w22,w48],[w0,w122,w1,w2,w22,w48],[w105,w5,w0,w2,w22,w48],[w5,w0,w2,w159,w48],[w5,w0,w122,w2,w22,w48],[w5,w0,w2,w140,w48],[w152,w5,w0,w2,w22,w48],[w160,w0,w1,w2,w22,w48],[w105,w0,w1,w2,w4,w22,w48],[w0,w1,w4,w140,w48],[w0,w1,w2,w155,w22,w48],[w0,w1,w2,w12,w22,w48,w88],[w15,w0,w1,w2,w22,w48,w88],[w109,w0,w1,w2,w22,w48],[w0,w1,w2,w140,w48,w88],[w161,w0,w1,w22,w48],[w90,w0,w1,w2,w12,w22,w48],[w15,w90,w0,w1,w2,w22,w48],[w90,w0,w1,w2,w140,w48],[w0,w17,w1,w2,w22,w48],[w0,w1,w2,w142,w22,w48],[w15,w0,w1,w140,w48],[w0,w1,w132,w2,w22,w48],[w0,w1,w2,w140,w48,w111],[w105,w0,w67,w1,w2,w22,w48],[w0,w67,w1,w2,w22,w48],[w105,w0,w1,w2,w140,w48],[w152,w0,w1,w140,w48],[w162,w0,w1,w2,w22,w48],[w0,w156,w1,w2,w22,w48],[w0,w1,w163,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_6 : LevelN true s48_T 6 s48_d_6 := levelStep_fast (nl := 42) (nx := s48_x_5) (decHints s48_P 1294 [0x75b7171ae01000e4,0x5b3e121217879b72,0x102b101e14425b2,0x4b31bb1817b2214b,0x1812eb2144303303,0x4373717147741100,0x717270e100374733,0x7051f040e02b4071,0x3311002c0805b020,0x110e048411db5b1,0x7b5b00220010108,0x764477fb87411667,0xe05b727174b74467,0x4004cb0c67678bb1,0x409b3c1e74b1304,0x8040488775b26774,0x1b1b741b041b401b,0x991b0ea1b931b537,0xa9375377878bab77,0xe2cbab1b7871b79a,0x2b111e2eb1212111,0x10c16b11e21db0e1,0xbab2aa23553c533,0xb0770224c121ab0b,0xe2b14c53816c771,0x7b227b1010e2b14b,0x1c22b210e45c887c,0x27b2b818812b7b22,0x127b27b4b884b7b2,0x72b1e7171712b2b7,0x2b7878c7275bcb2b,0x225b771140012b44,0x4b2b4b119c884b5b,0x2bac4b2b17712b2b,0x2e87c9b804844b0e,0xbbc0e2fc5b14b4b1,0xb87adcc7880e77b5,0x8875b727174b0e7f,0x2122cb0d80e785c7,0xac0e2b19e21c2b0e,0x27b20d6b6bcc1e21,0x8843e21d2b12b2b1,0x5b225b8870f774b4,0xb2b4b2b0e82b81e1,0x8748481812b2b1d4,0x1b53440e01b41b80,0x1b11001b0e09aa93,0x5b225b1e14884081,0x3e020011060070e0,0x801e22e1ee21e02,0x1e10e84840080e08,0xe12121e1005b225b,0xc2e121ee22e12e23,0x5b18488401103e2d,0xc9d182e180e15b22,0x4437743341180e1d,0x1e57171b6679aa93,0xe261b2dbbbd7573,0x3b3b550e31e21ceb,0x153b3b2e5151e255,0x3d5953b3b952d16b,0x43450e83b553b3e5,0x41b431b870701b83,0x90e1b0e53d5541b3,0x5350e1b991b0ea1b,0x34ddd0603bcd7661,0x937536647843bcd5,0x20b5d668704409aa,0xb0b14ded0b20b4e,0x53530b30b0b20b5d,0x2a2a2afd0b0e250b,0x1e61e53e81e6be52,0x1b0801771b5e61e5,0x5338b1ab6b120b6d,0xb220b5e2aa23558b,0xb0e0228b8b20b6da,0x73300e42b3550e02,0xe501b661b9aa935,0x1b1b480f402c557d,0xd5573530e030300f,0xe51b009aa91b0e58,0x53b3b950e30e57d0,0x3b50e1db118d2e59,0xb556d90f4d90f53b,0x3b553b551e1553b3,0x48401b1b112e080,0x441b9aa935530840,0x16b20b216b16b117,0x530b32e0b10e0b0e,0xbaa0f0ba0f50b53,0xf0b06784770b0ba,0x6841b1b87fb78771,0xfa9920f35534486,0x40f30f8804409aab,0xe5ab30b0b2ab30f2,0x10c1110faaab3310,0xb8b10e0b10b1e12d,0xb9515e550f5510fa,0x16b1d4c10e3953b3,0x8b0b0b8b53b3b5dc,0xb558b0b0b153b3b5,0x937536647843b553,0xb5566571703309aa,0x7701b1b0e50e81b1,0xaa5a99cd36656380,0x1780e550f5534439,0x371b5750e760f474,0x5530039aa9366]) s48_cfg s48_l_5 s48_n_5 rfl (by decide +kernel)
def s48_x_6 := toC16 s48_d_6
theorem s48_n_6 : 49 = s48_d_6.length := by decide +kernel
def s48_d_7 : List (List Nat) := [[w0,w1,w3,w2,w22,w48],[w0,w3,w2,w22,w48],[w5,w0,w1,w2,w22,w48],[w5,w0,w2,w22,w48],[w0,w1,w2,w4,w22,w48],[w0,w1,w2,w22,w48,w88],[w90,w0,w1,w2,w22,w48],[w0,w1,w2,w12,w22,w48],[w15,w0,w1,w2,w22,w48],[w0,w120,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w111],[w136,w0,w1,w2,w22,w48],[w105,w0,w1,w2,w22,w48],[w0,w1,w2,w140,w48],[w0,w1,w2,w22,w48,w164],[w152,w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_7 : LevelN true s48_T 7 s48_d_7 := levelStep_fast (nl := 49) (nx := s48_x_6) (decHints s48_P 895 [0xbe4bb440449b04e4,0x77b02b72c0eb72b0,0xfb78087db07b7202,0xa2a795b3750c5731,0xc216c768674c3c97,0xb25b5c181c0f5b27,0xc2b8e41c449b4425,0xc88ac7b227b2b9c8,0x882bc0f7b2bc27bf,0x301e40427b27bcc,0x900a0aa009030e05,0x9b01e4ad0e060e09,0x20e010e010e0ce4,0x1210d0e080e05b0e,0x1049b425b25b3e12,0xf080d0f5b01d2010,0x1d0f5b2dc219e470,0xcbb0e425b25bbd18,0xe35e42e341e31e41,0x53b3b52d500e5051,0xe3dd50e34333d181,0x595a3ba3b950e353,0xe43b53b0e565654d,0xbedfd5ded644602f,0x6d600e602e60b220,0x3632e60b0b27d20b,0x9692e680f65630e6,0x1b461e4a6a696a6,0x51b5831b086c1b88,0xfe490ba1ba291b38,0xbab8d00fab0e4602,0xf20b1b661b0b220,0x61b1b661b61f0b22,0x7451e3107eb701b6,0x5de0f53b3b515475,0x702e301e300fe0f,0xba7957e303370707,0x53b55765671597a3,0x1e340e0b0f0403b,0xe060e090a0a0903,0x3b51e30e02c0030f,0xe38df0ffdf0f53b,0xe340f50e35e00e30,0x4050f0403b53b55,0x5b5b0b1e10e0db1e,0xe05031e01b661b0b,0x9900a0aa009030,0xb0e10b1e067e0ec,0x8701b661b1b661b1,0x642e61e0b1881807,0x600707070708640e,0xb60f0b0b6ec0e600,0x2e65630e632e60e0,0xe08041e0a696a69,0xa09030e05031e04,0xb1e10e080060090a,0xb10b0b6be01e61e0,0xc781f71f475e60e0,0x731575ab370e6486,0x7fb71e090ba7acb9,0xb0b8ec0b183d10d0,0x600707070701b661,0xec0b101fec0b6006,0xc7c21b661b1b661b,0x21ea0e3dd33dc12b,0x1ea340f1e320f27d,0x1f2e30e901f160f1,0xe3533810e813ea1,0x8640e642e653b3b5,0xe602e653b3b51e3,0x693e63369e391f60,0xba1f541b0e3a696a,0x551bb1f501b4551,0xe395a1ba3b91b363,0x5351e3bd18cc5c10,0xb51e31b661b53b3b,0x1f50e31b661b53b3,0x1b661b0e364e31]) s48_cfg s48_l_6 s48_n_6 rfl (by decide +kernel)
def s48_x_7 := toC16 s48_d_7
theorem s48_n_7 : 16 = s48_d_7.length := rfl
def s48_d_8 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_8 : LevelN true s48_T 8 s48_d_8 := levelStep_fast (nl := 16) (nx := s48_x_7) (decHints s48_P 37 [0x934db32ceb4bb9b4,0xe934c3c30c4fb41e,0xe98c991c5c7c6c1,0x1e9ac39c3]) s48_cfg s48_l_7 s48_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 9 := lowSearch s48_B s48_l_8 (by decide +kernel)

def s49_T : Nat := 0xeafa103aeafa103a
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s49_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_1 : SliceProp true s49_R s49_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true) := mkSlice (w := 4) s49_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_2 : SliceProp true s49_R s49_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s49_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_3 : SliceProp true s49_R s49_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s49_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_4 : SliceProp true s49_R s49_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s49_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_5 : SliceProp true s49_R s49_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s49_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_6 : SliceProp true s49_R s49_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s49_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_7 : SliceProp true s49_R s49_T (0x5050505050505050,4,[1,3,4],true) := mkSlice (w := 4) s49_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_8 : SliceProp true s49_R s49_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s49_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_9 : SliceProp true s49_R s49_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s49_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_10 : SliceProp true s49_R s49_T (0xf000f000f000f000,4,[0,1,4],true) := mkSlice (w := 12) s49_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_11 : SliceProp true s49_R s49_T (0x3030303030303030,4,[0,3,4],true) := mkSlice (w := 4) s49_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_12 : SliceProp true s49_R s49_T (0xcc00cc00cc00cc,3,[0,2,4],false) := mkSlice (w := 2) s49_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_13 : SliceProp true s49_R s49_T (0x333300003333,3,[0,2,3],false) := mkSlice (w := 0) s49_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_14 : SliceProp true s49_R s49_T (0xff000000ff,3,[0,1,2],false) := mkSlice (w := 0) s49_B s1_B s1_L (by decide +kernel)
def s49_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true),(0x3333333333333333,6,[0,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x5050505050505050,4,[1,3,4],true),(0x3300330033003300,4,[0,2,4],false),(0x5500550055005500,4,[1,2,4],false),(0xf000f000f000f000,4,[0,1,4],true),(0x3030303030303030,4,[0,3,4],true),(0xcc00cc00cc00cc,3,[0,2,4],false),(0x333300003333,3,[0,2,3],false),(0xff000000ff,3,[0,1,2],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_14
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(3,1,2)]),(9,[(0,0,1)]),(2,[(3,0,1)]),(10,[(1,0,1)]),(8,[(3,0,1)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(7,[(0,1,2)]),(9,[(3,0,1)]),(9,[(2,1,2)]),(3,[(2,0,3)]),(8,[(2,1,2)])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[1,3,4,5,12,17,19,20,21,22,23,25,27,29,30,31],[0,2,6,7,8,9,10,11,13,14,15,16,18,24,26,28])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [0x2,0x8,0x10,0x20,0x1000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s49_QM : List Nat := [0x1,0x4,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x10000000]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 27 27 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[3,7,5,1,4,0,2,6,8,9,10,12,11,13,14,22],[21,17,27,28,29,30,31,41,15,32,33,37,49,69,103,34],[35,38,39,40,47,20,50,42,43,45,46,48,54,55,61,62],[63,64,71,72,74,114,115,117,125,36,44,56,57,60,65,66],[73,75,76,80,81,85,89,90,93,97,102,104,116,129,149,18],[19,26,51,52,53,58,59,67,77,78,79,82,83,84,87,91],[92,94,95,96,98,99,100,101,105,106,107,108,109,110,111,112],[113,119,123,124,126,128,130,140,141,142,150,16,68,70,86,88],[25,118,120,121,122,127,131,132,133,134,135,136,137,138,139,143],[144,145,146,147,148,152,23,24,151,153,154,155,156,157,158]]
def s49_d_3 : List (List Nat) := [[w165,w2,w166,w48],[w167,w9,w108,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_3 : LevelN true s49_T 3 s49_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 0 []) s49_cfg (LevelN_nil true s49_T 2) rfl rfl (by decide +kernel)
def s49_x_3 := toC16 s49_d_3
theorem s49_n_3 : 2 = s49_d_3.length := rfl
def s49_d_4 : List (List Nat) := [[w0,w9,w2,w95,w48],[w0,w9,w168,w22,w48],[w169,w170,w1,w2,w22],[w170,w1,w2,w171,w48],[w117,w0,w9,w22,w48],[w6,w172,w9,w22,w48],[w173,w0,w9,w22,w48],[w9,w165,w2,w108,w48],[w0,w9,w2,w166,w48],[w174,w0,w9,w2,w48],[w173,w0,w9,w108,w48],[w10,w0,w175,w108,w48],[w176,w10,w0,w175,w48],[w0,w1,w2,w177,w48],[w170,w1,w2,w108,w48],[w0,w1,w178,w108,w48],[w0,w1,w2,w179,w48],[w1,w165,w2,w108,w48],[w0,w1,w2,w166,w48],[w167,w1,w2,w108,w48],[w0,w167,w9,w22,w48],[w0,w115,w9,w2,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_4 : LevelN true s49_T 4 s49_d_4 := levelStep_fast (nl := 2) (nx := s49_x_3) (decHints s49_P 5 [0x4b8b8b7b7b]) s49_cfg s49_l_3 s49_n_3 rfl (by decide +kernel)
def s49_x_4 := toC16 s49_d_4
theorem s49_n_4 : 22 = s49_d_4.length := rfl
def s49_d_5_0 : List (List Nat) := [[w169,w0,w1,w2,w22,w88],[w169,w90,w0,w1,w2,w22],[w10,w0,w7,w22,w48],[w169,w10,w0,w2,w22,w48],[w0,w7,w2,w22,w48,w111],[w0,w3,w180,w2,w22,w48],[w0,w1,w2,w22,w48,w181],[w182,w0,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w183],[w71,w0,w1,w2,w22,w48],[w0,w1,w184,w2,w22,w48],[w0,w1,w185,w2,w22,w48],[w0,w1,w2,w95,w48],[w0,w1,w168,w2,w22,w48],[w169,w0,w1,w69,w2,w22],[w169,w70,w0,w1,w2,w22],[w1,w3,w2,w186,w22,w48],[w187,w0,w1,w2,w22,w48],[w170,w1,w3,w2,w22,w48],[w0,w1,w188,w2,w22,w48],[w189,w0,w1,w2,w22,w48],[w0,w190,w1,w2,w22,w48],[w191,w170,w1,w2,w22,w48],[w191,w0,w1,w175,w22,w48],[w191,w0,w1,w2,w192,w48],[w191,w0,w1,w2,w171,w48],[w0,w1,w2,w171,w48],[w6,w0,w9,w82,w22,w48],[w106,w6,w0,w9,w22,w48],[w6,w0,w1,w180,w22,w48],[w114,w0,w1,w2,w22,w48],[w6,w0,w193,w1,w22,w48],[w70,w6,w170,w1,w22,w48],[w70,w6,w0,w1,w82,w22],[w70,w106,w6,w0,w1,w22],[w117,w0,w1,w2,w22,w48],[w73,w6,w0,w1,w22,w48],[w194,w0,w1,w2,w22,w48],[w6,w172,w1,w2,w22,w48],[w6,w0,w1,w86,w22,w48],[w195,w0,w1,w2,w22,w48],[w195,w0,w196,w2,w22,w48],[w0,w1,w2,w108,w48],[w0,w1,w197,w2,w22,w48],[w198,w0,w9,w2,w22,w48],[w106,w34,w0,w9,w2,w48],[w34,w170,w1,w2,w22,w48],[w70,w106,w34,w0,w1,w2],[w0,w9,w2,w108,w22,w48],[w0,w9,w2,w108,w48,w88],[w0,w9,w2,w108,w48],[w176,w0,w9,w2,w48,w88],[w10,w0,w1,w175,w22,w48],[w10,w0,w175,w22,w48,w88],[w10,w0,w175,w22,w48],[w10,w0,w2,w108,w48,w88],[w10,w0,w2,w108,w48],[w176,w10,w0,w2,w48,w88],[w176,w0,w1,w2,w48,w199],[w0,w1,w2,w95,w48,w88],[w176,w109,w0,w1,w2,w48],[w0,w200,w1,w2,w22,w48],[w170,w1,w2,w22,w48,w88],[w70,w0,w1,w175,w22,w48],[w70,w0,w1,w2,w108,w48],[w0,w1,w175,w2,w108,w48],[w176,w0,w1,w175,w2,w48],[w0,w1,w2,w171,w48,w88],[w191,w0,w1,w2,w108,w48],[w191,w176,w0,w1,w2,w48],[w172,w1,w2,w22,w48,w88],[w173,w0,w1,w2,w22,w48],[w0,w201,w1,w2,w108,w48],[w202,w0,w1,w2,w108,w48],[w5,w0,w1,w2,w108,w48],[w0,w1,w2,w108,w85,w48],[w0,w1,w2,w108,w48,w88],[w0,w9,w1,w2,w108,w48],[w136,w0,w1,w2,w108,w48],[w173,w0,w1,w2,w108,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_5_0 : LevelN true s49_T 5 s49_d_5_0 := levelStep_fast (nl := 22) (nx := s49_x_4) (decHints s49_P 144 [0x1b41611b33220b25,0x323851f41f256321,0x549b6069b38b27b2,0xebbb10b4b5ab75ab,0xb30bb71330753421,0x5a14b0b0b4b2244e,0xb0b0e4b4c8fb3a0,0xc6c3664b0c4bed5c,0xb4b0b84b6c116617,0xcb527536578ca7c0,0x54bacb577c6c9cb5,0xfd57dc8ccc4bfb75,0xc9fc0b7ec9]) s49_cfg s49_l_4 s49_n_4 rfl (by decide +kernel)
def s49_d_5_1 : List (List Nat) := [[w203,w0,w1,w2,w22,w48],[w204,w0,w9,w2,w22,w48],[w0,w9,w2,w22,w85,w48],[w73,w0,w9,w22,w48],[w0,w172,w9,w2,w22,w48],[w0,w56,w1,w2,w22,w48],[w0,w205,w1,w2,w22,w48],[w10,w206,w0,w2,w22,w48],[w10,w0,w180,w22,w48],[w10,w0,w67,w2,w22,w48],[w10,w0,w193,w22,w48],[w10,w0,w2,w22,w48,w183],[w10,w0,w56,w2,w22,w48],[w10,w0,w2,w22,w48,w207],[w10,w0,w208,w2,w22,w48],[w10,w0,w205,w2,w22,w48],[w10,w0,w2,w22,w85,w48],[w10,w0,w172,w2,w22,w48],[w10,w0,w86,w22,w48],[w0,w209,w1,w2,w22,w48],[w0,w1,w210,w2,w22,w48],[w35,w0,w180,w2,w22,w48],[w70,w106,w35,w0,w1,w2],[w211,w0,w1,w2,w22,w48],[w0,w1,w2,w212,w22,w48],[w0,w1,w2,w22,w213,w48],[w214,w0,w1,w2,w22,w48],[w0,w113,w1,w2,w22,w48],[w0,w115,w67,w1,w2,w48],[w0,w115,w1,w2,w48],[w143,w0,w67,w1,w2,w48],[w0,w1,w215,w2,w22,w48],[w216,w0,w193,w2,w22,w48],[w0,w1,w55,w2,w22,w48],[w101,w0,w1,w2,w22,w48],[w0,w217,w1,w2,w22,w48],[w0,w1,w2,w218,w186,w48],[w0,w1,w2,w218,w48],[w219,w0,w1,w2,w186,w48],[w0,w60,w1,w2,w22,w48],[w70,w0,w1,w2,w171,w48],[w220,w0,w1,w2,w22,w48],[w70,w0,w1,w86,w22,w48],[w70,w106,w0,w1,w2,w72],[w0,w1,w2,w22,w221,w48],[w70,w106,w0,w1,w86,w22],[w0,w1,w102,w2,w22,w48],[w0,w167,w1,w2,w22,w48],[w222,w0,w1,w2,w22,w48],[w223,w0,w1,w2,w22,w48],[w0,w224,w1,w2,w22,w48],[w0,w1,w2,w225,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_5_1 : LevelN true s49_T 5 s49_d_5_1 := levelStep_fast (nl := 22) (nx := s49_x_4) (decHints s49_P 88 [0xb22bbb9c4bbb30b5,0xb7eb2ba2baa4b2b2,0xb1b223380b223321,0x8558230b0b660b80,0xd1e752b2357361f,0xb3b52b0e373b0b0b,0xb75754baba0e70b4,0x357253759c354]) s49_cfg s49_l_4 s49_n_4 rfl (by decide +kernel)
def s49_d_5 : List (List Nat) := (s49_d_5_0 ++ s49_d_5_1)
theorem s49_l_5 : LevelN true s49_T 5 s49_d_5 := (LevelN_append s49_l_5_0 s49_l_5_1)
def s49_x_5 := toC16 s49_d_5
theorem s49_n_5 : 132 = s49_d_5.length := by decide +kernel
def s49_d_6_0 : List (List Nat) := [[w0,w1,w3,w2,w22,w48,w88],[w90,w0,w1,w3,w2,w22,w48],[w10,w0,w3,w2,w22,w48],[w0,w3,w2,w22,w48,w111],[w0,w1,w7,w3,w2,w22,w48],[w0,w1,w7,w2,w22,w48],[w226,w0,w1,w2,w22,w48],[w0,w1,w29,w2,w22,w48],[w121,w0,w1,w2,w22,w48],[w0,w1,w79,w3,w2,w22,w48],[w0,w1,w2,w22,w48,w199],[w169,w0,w1,w3,w2,w22,w48],[w169,w0,w1,w2,w22,w48],[w0,w1,w3,w69,w2,w22,w48],[w70,w0,w1,w3,w2,w22,w48],[w0,w1,w20,w22,w48],[w0,w1,w2,w22,w48,w227],[w0,w1,w228,w2,w22,w48],[w0,w1,w2,w22,w48,w229],[w25,w0,w1,w2,w22,w48,w111],[w105,w25,w0,w1,w2,w22,w48],[w62,w0,w1,w2,w22,w48],[w191,w0,w1,w2,w22,w48],[w6,w0,w9,w22,w48],[w35,w6,w0,w1,w2,w22,w48],[w6,w0,w1,w2,w22,w48,w111],[w105,w6,w0,w1,w2,w22,w48],[w70,w6,w0,w1,w22,w48],[w6,w0,w1,w2,w82,w22,w48],[w106,w6,w0,w1,w2,w22,w48],[w0,w1,w196,w2,w22,w48],[w0,w196,w2,w22,w48],[w230,w0,w1,w22,w48],[w0,w1,w2,w22,w48,w231],[w35,w232,w0,w1,w2,w48],[w232,w0,w1,w2,w82,w48],[w198,w0,w1,w2,w22,w48],[w34,w0,w9,w2,w22,w48],[w10,w34,w0,w2,w22,w48],[w70,w34,w0,w1,w2,w22,w48],[w106,w34,w0,w1,w2,w48],[w0,w1,w233,w2,w22,w48],[w0,w233,w2,w22,w48],[w234,w0,w1,w22,w48],[w235,w0,w1,w2,w48],[w0,w9,w2,w22,w48,w88],[w10,w0,w1,w2,w22,w48,w88],[w10,w0,w2,w22,w48,w88],[w35,w0,w1,w2,w22,w48,w88],[w0,w1,w2,w22,w48,w88,w111],[w0,w1,w2,w22,w48,w88,w199],[w109,w0,w1,w2,w22,w48,w88],[w109,w0,w1,w2,w22,w48],[w0,w1,w23,w2,w22,w48,w88],[w70,w0,w1,w2,w22,w48,w88],[w0,w1,w175,w2,w22,w48,w88],[w0,w1,w175,w2,w22,w48],[w191,w0,w1,w2,w22,w48,w88],[w106,w0,w1,w2,w22,w48,w88],[w0,w1,w2,w108,w22,w48,w88],[w0,w1,w2,w108,w22,w48],[w0,w1,w2,w108,w48,w88],[w0,w1,w2,w108,w48],[w198,w0,w1,w2,w22,w48,w88],[w176,w0,w1,w2,w48,w88],[w0,w1,w236,w2,w22,w48],[w0,w1,w2,w22,w48,w88],[w47,w0,w1,w2,w22,w48,w111],[w0,w1,w237,w2,w22,w48],[w238,w0,w1,w2,w22,w48],[w204,w0,w1,w2,w22,w48],[w90,w0,w9,w2,w22,w48],[w10,w90,w0,w1,w2,w22,w48],[w10,w90,w0,w2,w22,w48],[w0,w9,w2,w82,w22,w48],[w106,w0,w9,w2,w22,w48],[w74,w0,w1,w2,w22,w48],[w216,w0,w1,w2,w22,w48],[w10,w35,w0,w2,w22,w48],[w10,w0,w2,w22,w48,w111]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_6_0 : LevelN true s49_T 6 s49_d_6_0 := levelStep_fast (nl := 132) (nx := s49_x_5) (decHints s49_P 1605 [0x266280b06267b026,0x343234242248b060,0x39b12116621b2866,0x662ab2db2820b232,0x220b2bb24241b1b,0x40e6822eb0400402,0x61b631122321461b,0x22114343131e1613,0x57221bbb1b04f9b1,0x5210e21204cfb075,0x26b121121025c075,0x8941f65651b21b0e,0xb27720b847547457,0x87073b022ed33780,0x3b0720c330e28287,0x7882722887941f02,0x25b22b020b8ac264,0x525257c273236c0e,0x44606600e20462ac,0xb7b2275578c334c6,0xc0b0bcccb22abac8,0x64eccb00fd20624d,0x15e4cc01bfc224c2,0x21b29291212118e4,0x6061e41e95e121b,0x5799313126262211,0x2210e4163631e457,0x9c20255723311b29,0xe126261103031e40,0xb424624457573130,0x7717622617400d02,0xc79770e1711073b0,0xe571f71bc622611,0x1e10e33e191f781f,0xa6ba1b8e16b8e16b,0xda1d6b1b6b1b6b6b,0x696b7551f38212a2,0xf010300f6b1222b2,0x1f4040406ba1f310,0x1101e3991b1b41b,0x1d7504d103d20f11,0x3430f6d71720f5d3,0x5651e43d92d5740f,0x828282721210e416,0x40c1f20255723312,0x28271212118e413e,0x871e17117214f23b,0x171173e10e414487,0x51f0b3b79979e41e,0x91105051e497970b,0x73b73130e126263b,0x76764495752c3b79,0x7765587875577876,0xb0b89a73b771ba76,0x773b0e72c3e75580,0x78870b0b4b0e799a,0x37622697554b3b4b,0x180b7d972c7724f3,0xd04f2b0e13316886,0x181180e1a0e182b7,0x1810b1b21b28d0e8,0xb0bb5f0b0e133118,0xf79970ba1180e1d,0x74040409da0c5f45,0xd9a077097791e547,0x6462e49d3b880b8,0x23311e0292921210,0x111e09e406602557,0xe01e11e029291212,0x1e05e41e07e11e45,0x71797971e45e01e9,0x5e03e11e05e41e01,0xb15b2b12b3e15b01,0x60f31315b65b65b5,0x118e1f87d8d1f70f,0x3f1f26265b1b21b2,0xb0e11b21b215b80b,0x3131390f80f1db1d,0xa22f80b812f02f0b,0x80b262b457828211,0x4fa0f0b25b2b6426,0x632f0b5b2667b93,0x46755244f330e260,0x7a7a75b225b5b264,0x42f3c0f31344b0f5,0x1d0f52fbc1380f1a,0xf1f1126261e10303,0x1344375571bc90f1,0xf1bc3162f9b0fc0f,0x5757544e0f182f72,0xb60f799705059795,0x7392f37799726260,0x3b9979754450e799,0xba2f02f70f0e3b9,0x94b72f4b52f0bb2f,0xb94b9c2f90b0e959,0x1f3b93c979f0f74,0xb0b712f0b4b0bd1f,0x2f4b70bd2f0b3b70,0x973b73b42f4b3b7e,0xe92c3c997593ce0f,0xf822fe1f54f954f0,0x99a82fad0f32f8a0,0x1ac2922144606044,0x4006ac262557233,0xc3c731312626110e,0xb464266240595752,0xb22b002b6262b22,0x66025572332b002,0x3075570062263113,0x265795000e101103,0x790550e0f2f33762,0xb612b0097790b03f,0x103f882b133162b2,0xb2b12b112b1e12b1,0x21b22b6226021b02,0x880b13311db12b1b,0xf11da8811db0e10b,0x2e8686a884b2b113,0x82baa323f2ba3a3a,0x688617d33f182b2e,0x88d82da2e82ba33a,0x3f40e82baa8a1e8a,0x87023b07280e2424,0x4253f47878827228,0xb1b21b275521b0e2,0x6352553221b21b21,0x3322128221b25526,0xb8a880b828266882,0x30202201b26621b0,0x23bd21bad2213032,0x668220b23]) s49_cfg s49_l_5 s49_n_5 rfl (by decide +kernel)
def s49_d_6_1 : List (List Nat) := [[w10,w105,w0,w2,w22,w48],[w226,w10,w0,w2,w22,w48],[w74,w10,w0,w2,w22,w48],[w239,w10,w0,w2,w22,w48],[w216,w10,w0,w2,w22,w48],[w10,w0,w2,w82,w22,w48],[w106,w10,w0,w2,w22,w48],[w240,w0,w1,w2,w22,w48],[w35,w0,w2,w22,w48,w111],[w70,w35,w0,w1,w2,w22,w48],[w106,w35,w0,w1,w2,w48],[w206,w0,w1,w2,w22,w48],[w70,w0,w1,w2,w22,w48,w111],[w0,w1,w180,w2,w22,w48],[w0,w1,w2,w100,w22,w48],[w0,w67,w1,w2,w22,w48],[w0,w193,w1,w2,w22,w48],[w0,w68,w1,w2,w22,w48],[w51,w0,w1,w2,w22,w48],[w106,w0,w1,w23,w2,w48],[w0,w1,w2,w186,w22,w48],[w0,w1,w2,w241,w22,w48],[w58,w0,w1,w2,w22,w48],[w106,w0,w1,w69,w2,w22],[w70,w0,w170,w1,w2,w22,w48],[w0,w170,w1,w2,w22,w48],[w191,w70,w0,w1,w2,w22,w48],[w70,w0,w1,w242,w2,w22,w48],[w0,w1,w242,w2,w22,w48],[w216,w70,w0,w1,w2,w22,w48],[w51,w70,w0,w1,w2,w22,w48],[w70,w0,w1,w2,w72,w22,w48],[w0,w1,w2,w72,w22,w48],[w70,w0,w1,w2,w82,w22],[w70,w106,w0,w1,w2,w22,w48],[w70,w106,w0,w1,w2,w22],[w0,w1,w2,w22,w85,w48],[w0,w1,w2,w22,w119,w48],[w73,w0,w1,w2,w22,w48],[w106,w0,w172,w1,w2,w22,w48],[w0,w172,w1,w2,w22,w48],[w0,w1,w134,w2,w22,w48],[w106,w0,w1,w86,w2,w22,w48],[w0,w1,w86,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_6_1 : LevelN true s49_T 6 s49_d_6_1 := levelStep_fast (nl := 132) (nx := s49_x_5) (decHints s49_P 982 [0xf0e21b2663223232,0x282cd1b233221211,0xb2829b1210e2660b,0x6b1210e2db264f20,0x1263f0e21121b21b,0x8282db274f2a2882,0xf0e20b1ea0b21b22,0xb20b282cd1b21284,0x21294f2e21b21b21,0x221b1b20b282bd1b,0x21b2881b0e21b21b,0xa0b0b173f10b0b1b,0x80ba0e8a0baa3a3a,0x3aa10b83f121b1b2,0xa0b1e8a0bdda0b0e,0x4a880b1ea0ba0b0b,0x272a4f330e24293f,0x2206682280e288,0xb82a3f1b880b5055,0x3752628826625520,0x7769700e6021f61f,0x80770875578557a6,0x62221f3b0e80b80b,0x607557b3f332b600,0x323662ad0e2b2206,0x1b2b4b4f41beb32b,0x221b2b03031b300f,0x7222b1ba3f1bbd1b,0x4c4f42b1b3663755,0x37882205050b8877,0x2200785665223d4f,0x4f10f33e4f622600,0x600675515f505f7f,0xb10f425f40011f5b,0x3235f2331ba1f1,0xcd1b221b63367557,0x874c3f40061f1b00,0x55600d3f33752257,0xf400870800220b86,0xea0e7a7622647e3,0xa7a55733700e3017,0x1dcaa07705588aa7,0x6261101003b1000e,0xf555f745f0031312,0x41b2301033075565,0x1b0021b0021b2b42,0x775f436632557323,0xa355300a55762264,0x330a1100a770ea7,0x50a03b0ea803ba0,0x130031b1f41c1aa5,0x11b0f150f1e1ec1c,0x1301755703306226,0x1c185fac0f411033,0x21b2295f424621b1,0x66336255703301b2,0x757aa31f51b21b2b,0xea774d5f4f3f30a,0x3577a750507a2626,0x20fa550a00887a53,0x53557a0330ea4b10,0x8830e530e031f37,0xa5f33a11f3f55a0,0x9aa21f0ea9da3da0,0x262673f13f1e0797,0x5752cf0f734d3e5f,0xb42480b825005009,0x73232b021e027282,0xf5f45626550e0525,0x335755700622644d,0x7aa23fa2ba4b5da5,0x990b770574771e07,0x6f62269e0f7730f,0xf33f055005506d33,0x27282216f4248283,0x562055023326f81e,0x5f750500b7736552,0x262640fa6d436f4a,0x553055077dda0baa,0x31fa773]) s49_cfg s49_l_5 s49_n_5 rfl (by decide +kernel)
def s49_d_6 : List (List Nat) := (s49_d_6_0 ++ s49_d_6_1)
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := (LevelN_append s49_l_6_0 s49_l_6_1)
def s49_x_6 := toC16 s49_d_6
theorem s49_n_6 : 124 = s49_d_6.length := by decide +kernel
def s49_d_7 : List (List Nat) := [[w0,w1,w3,w2,w22,w48],[w13,w0,w1,w2,w22,w48],[w25,w0,w1,w2,w22,w48],[w6,w0,w1,w2,w22,w48],[w232,w0,w1,w2,w22,w48],[w34,w0,w1,w2,w22,w48],[w243,w0,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w88],[w47,w0,w1,w2,w22,w48],[w90,w0,w1,w2,w22,w48],[w0,w9,w2,w22,w48],[w10,w0,w1,w2,w22,w48],[w10,w0,w2,w22,w48],[w35,w0,w1,w2,w22,w48],[w0,w1,w2,w22,w48,w111],[w105,w0,w1,w2,w22,w48],[w0,w1,w23,w2,w22,w48],[w0,w1,w69,w2,w22,w48],[w70,w0,w1,w2,w22,w48],[w0,w1,w2,w82,w22,w48],[w106,w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_7 : LevelN true s49_T 7 s49_d_7 := levelStep_fast (nl := 124) (nx := s49_x_6) (decHints s49_P 1216 [0x411b41b142e641e6,0xb2e64668b47b4948,0xebbb0e6ab2e69669,0x258524c0bfb23132,0xb027c6c0c20ed5c,0x680b80b1cb18c181,0xcc14434331e4641e,0xe4dc404945450e4,0xe68e41440e640e60,0x40e389895e15e612,0x450e434360e4fd46,0x31e400e4ec404945,0xbfc1b1e93e36e43e,0xe1610e31e95e39c1,0x151510d134361fb0,0x431414011c0e100e,0xc36b3141414142e3,0x81f1b71f991b2e3b,0xd31d2e391e391f1b,0x10f44640e5900f92,0x434331e4661e4a1f,0xe420f404545b1f14,0x12e43e50e413e400,0x5150b80b83d2e53e,0x799674e54d51e11e,0x5459937310d7685c,0xa148494095d79907,0x16d894942e545194,0x50b80b81e530f0b1,0x5c1f1e5140f13b1e,0x61e02c14f0060400,0xe024f10030331e06,0x9e40e07d90050551,0xe11e01e93e12e040,0x145b47b42e011e01,0x5b2e044040949414,0x60f995b9d50f118d,0xb0cd1f65b05b70f0,0x1019180ff1fe1f65,0xc22f3112f02f090f,0xf32f34f0a0f90311,0x2f595dc0f59b0f44,0xe452f4640e00e454,0x5450e4143430e460,0x4044009e4d0f4494,0xe10ac62f01e93e10,0xd0f0e099001e101,0x3030e060e072f06,0xe0e0f05050e082f,0xe0949414142b48b4,0xb2fa2f1192f2b042,0xe01913b1e03b992b,0xd16d181bc2e33e65,0x2f5e37e636392f18,0x1fb21b1b428f0f8c,0xb1b52583c2361e34,0xe601b01f21b1b021,0x10b1811e366169b0,0xe62e36363a2f150f,0xe6e2f0e6d2f0e6a0,0x1b180b80b5e3f2f0,0x3f1baa13f363103f,0xf1a11e31b33f1b2,0xfa43f5e3b2f19d13,0x20e5485c28842a53,0x288025658832383c,0x3d571f9a91e608ad,0xd2f2e63b960f91e5,0xb2e50e6bd662e565,0x665cd1e5a11fa3b1,0xb81f1b1bfc0e6ab,0x242b062f70f00b88,0x6e2f2e664f2b420c,0xb880b06603e6bd2e,0x23274f2b063f1b01,0x84f0b00b8031b01f,0x94f0e00e658ad252,0x3f03030e060640e0,0x9c4e683f05050e07,0x1e00b880b91f1b1b,0x80b0e604e6f2f2e6,0x1aa47810b15e01b8,0x80f11e5151e30d74,0x53e33c768aa673b1,0xa07531e50b80b81e,0xf1e52e33e50add7a,0xa4f0e01b18c1593,0x11e03b1a11e3004,0xa1b3e30060a3f060,0x5050e03031e03ba,0xb3f1e03308e321f,0xb411cd4fc4fb4f41,0x1b01f05ff4fe4f61,0x25f5a5add15f3036,0xd2e31b1cb10e335f,0x301190f1040f1a11,0x1b63f011faa1b3e,0xfd3fac3f02e302e3,0xe02d9a9890b80e3,0x1e01e54d5004045f,0x5f06043f0b8ac2f8,0x31e081e01e500605,0xc3f1e01e53065f0,0x85f75f475505e505,0x8ad795f0b67495d7,0x5f3f31f373add76,0xe500f9a9890b81e5,0x8af0f809a0f0c1f2,0x880b80cd2e553f0b,0xd3fab3f01e593f50,0x2e5050e3f]) s49_cfg s49_l_6 s49_n_6 rfl (by decide +kernel)
def s49_x_7 := toC16 s49_d_7
theorem s49_n_7 : 21 = s49_d_7.length := rfl
def s49_d_8 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_8 : LevelN true s49_T 8 s49_d_8 := levelStep_fast (nl := 21) (nx := s49_x_7) (decHints s49_P 42 [0x55bbab339b68b7b6,0xc330c6ed5c4cfbeb,0xdccc6cb68c5567c6,0x59c5fc3ec3fd355]) s49_cfg s49_l_7 s49_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 9 := lowSearch s49_B s49_l_8 (by decide +kernel)

def s50_T : Nat := 0x7f4a8a8a7f4a8a8a
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,16,24),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s50_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_1 : SliceProp true s50_R s50_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s50_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_2 : SliceProp true s50_R s50_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s50_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_3 : SliceProp true s50_R s50_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s50_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_4 : SliceProp true s50_R s50_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s50_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_5 : SliceProp true s50_R s50_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],true) := mkSlice (w := 1) s50_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_6 : SliceProp true s50_R s50_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s50_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_7 : SliceProp true s50_R s50_T (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkSlice (w := 10) s50_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_8 : SliceProp true s50_R s50_T (0xaa00aa00aa00aa00,4,[1,2,4],true) := mkSlice (w := 9) s50_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_9 : SliceProp true s50_R s50_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s50_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_10 : SliceProp true s50_R s50_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s50_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_11 : SliceProp true s50_R s50_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s50_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_12 : SliceProp true s50_R s50_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s50_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_13 : SliceProp true s50_R s50_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s50_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_14 : SliceProp true s50_R s50_T (0xf0f00000f0f00000,3,[0,1,3],false) := mkSlice (w := 20) s50_B s5_B s5_L (by decide +kernel)
def s50_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],true),(0xf000f000f000f000,4,[0,1,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],true),(0xff000000ff0000,4,[0,1,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  unfold s50_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_14
  exact absurd hs (by simp)
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(4,[(2,0,1)]),(4,[(0,0,1)]),(6,[(0,0,1)]),(3,[(0,0,1)]),(4,[(3,0,1)]),(13,[(1,0,2)]),(9,[(3,0,1)]),(11,[(0,0,1)]),(10,[(3,0,1)]),(8,[(0,0,1)]),(3,[(0,0,1),(0,1,3)]),(11,[(0,0,1),(0,1,2)]),(3,[(3,1,3),(0,0,1)]),(9,[(0,1,2)]),(10,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,1,2)]),(4,[(1,1,2),(0,0,1)]),(7,[(0,0,1)]),(7,[(3,1,2)]),(13,[(1,1,2)]),(10,[(3,1,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(4,[(2,0,1),(1,1,2)]),(7,[(2,0,1)]),(11,[(0,1,2)]),(12,[(3,1,2)]),(4,[(3,1,2),(0,1,3)]),(13,[(3,1,2)]),(3,[(0,1,3)]),(3,[(3,1,3)]),(8,[(2,1,2),(0,0,1)]),(3,[(2,0,1),(1,1,2)]),(6,[(2,0,1)]),(11,[(2,1,2)])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[1,3,7,9,11,15,17,19,22,24,25,26,27,28,29,30],[0,2,4,5,6,8,10,12,13,14,16,18,20,21,23,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := [0x2,0x8,0x80,0x200,0x800,0x8000,0x20000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s50_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x200000,0x800000,0x80000000]
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 51 51 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[6,13,10,0,11,3,7,4,5,2,1,12,8,24,17,9],[14,38,35,41,51,57,60,61,29,53,22,58,54,59,28,23],[55,64,66,72,30,52,63,67,20,56,62,65,68,69,70,18],[88,99,16,37,71,80,83,84,110,34,73,74,75,78,81,96],[101,107,116,118,120,15,42,21,79,82,86,87,89,93,94,97],[98,100,102,103,105,108,112,113,114,117,134,138,141,19,31,85],[95,104,106,109,111,44,124,125,126,127,129,135,140,153,45,46],[26,25,76,77,90,91,92,115,121,122,123,128,131,132,137,142],[143,145,147,148,150,166,171,180,213,47,33,40,32,39,119,130],[133,139,146,149,151,152,176,221,49,27,43,136,144,50,154,155],[156,157,158,163,164,165,167,172,185,186,187,188,189,190,191,193],[194,195,196,197,198,199,201,204,208,209,214,220,222,224,226,48],[36,159,160,161,162,168,169,170,173,174,175,177,178,179,181,182],[183,184,192,200,202,203,205,206,207,210,211,212,215,216,217,218],[219,223,225]]
def s50_d_2 : List (List Nat) := [[w244,w245,w246]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_2 : LevelN true s50_T 2 s50_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 1 [0x3b]) s50_cfg (LevelN_nil true s50_T 1) rfl rfl (by decide +kernel)
def s50_x_2 := toC16 s50_d_2
theorem s50_n_2 : 1 = s50_d_2.length := rfl
def s50_d_3 : List (List Nat) := [[w0,w120,w2,w247],[w248,w0,w9,w246],[w248,w0,w249,w82],[w250,w14,w2,w246],[w0,w249,w2,w251],[w250,w25,w1,w246],[w250,w25,w9,w246],[w250,w25,w246,w48],[w250,w25,w246],[w250,w25,w249,w82],[w250,w25,w252,w48],[w0,w9,w246,w253],[w254,w25,w9,w246],[w0,w9,w255,w246],[w0,w9,w255,w252],[w250,w244,w2,w246],[w248,w244,w0,w246],[w254,w244,w2,w246],[w256,w244,w0,w246],[w0,w249,w2,w247],[w0,w257,w2,w252],[w256,w250,w0,w246],[w258,w0,w9,w246],[w245,w0,w9,w246],[w259,w260,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_3 : LevelN true s50_T 3 s50_d_3 := levelStep_fast (nl := 1) (nx := s50_x_2) (decHints s50_P 12 [0x9b0e3bed2b2b1b16,0x9b0e4f]) s50_cfg s50_l_2 s50_n_2 rfl (by decide +kernel)
def s50_x_3 := toC16 s50_d_3
theorem s50_n_3 : 25 = s50_d_3.length := rfl
def s50_d_4_0 : List (List Nat) := [[w244,w0,w120,w2,w82],[w0,w1,w2,w247,w48],[w248,w0,w9,w261,w48],[w248,w262,w0,w9,w48],[w250,w248,w9,w22,w48],[w248,w0,w9,w26,w48],[w263,w248,w0,w9,w48],[w248,w0,w249,w22,w48],[w264,w248,w0,w22,w48],[w248,w0,w9,w82,w48],[w138,w248,w0,w9,w48],[w248,w0,w120,w2,w82],[w248,w0,w1,w69,w82],[w265,w0,w1,w2,w266],[w14,w0,w120,w2,w266],[w265,w267,w0,w1,w2],[w268,w265,w0,w2,w22],[w269,w0,w9,w22,w48],[w270,w265,w1,w2,w22],[w250,w14,w2,w26,w48],[w14,w0,w9,w2,w246],[w14,w0,w249,w2,w82],[w0,w9,w2,w251,w48],[w14,w0,w2,w252,w48],[w14,w0,w120,w2,w251],[w0,w120,w2,w251],[w0,w1,w69,w2,w251],[w250,w25,w1,w26,w48],[w25,w0,w9,w1,w246],[w25,w0,w249,w1,w82],[w25,w0,w9,w120,w82],[w25,w0,w1,w252,w48],[w250,w25,w9,w26,w48],[w250,w25,w26,w48],[w250,w263,w25,w9,w48],[w250,w25,w249,w22,w48],[w250,w264,w25,w22,w48],[w250,w25,w9,w82,w48],[w138,w250,w25,w9,w48],[w25,w0,w9,w246,w48],[w25,w0,w9,w246],[w25,w0,w9,w271,w48],[w272,w25,w9,w22,w48],[w25,w0,w249,w9,w82],[w25,w0,w9,w252,w48],[w25,w0,w9,w273,w48],[w274,w25,w0,w1,w82],[w275,w0,w120,w2,w82],[w0,w276,w9,w22,w48],[w263,w0,w277,w2,w48],[w263,w278,w0,w2,w48],[w243,w0,w9,w2,w246],[w244,w0,w1,w2,w246],[w250,w0,w1,w2,w246],[w0,w1,w257,w2,w82],[w250,w0,w120,w2,w82],[w0,w249,w1,w2,w246],[w264,w0,w1,w2,w246],[w0,w9,w120,w2,w246],[w0,w9,w255,w26,w48],[w0,w9,w2,w279,w48],[w136,w0,w9,w2,w246],[w0,w1,w2,w246,w252],[w0,w9,w280,w2,w246],[w281,w0,w9,w2,w246],[w264,w0,w271,w1,w2],[w0,w249,w1,w2,w252],[w0,w9,w120,w2,w252],[w136,w0,w9,w2,w252],[w250,w244,w2,w26,w48],[w248,w0,w9,w282,w48],[w248,w283,w0,w9,w48],[w248,w244,w0,w26,w48],[w244,w0,w9,w2,w246],[w244,w0,w2,w246,w48],[w244,w0,w2,w246],[w244,w0,w249,w2,w82],[w0,w9,w2,w247,w48],[w244,w0,w2,w252,w48],[w0,w9,w257,w2,w82]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_4_0 : LevelN true s50_T 4 s50_d_4_0 := levelStep_fast (nl := 25) (nx := s50_x_3) (decHints s50_P 137 [0xb61eb16ac0e69b9b,0xc1b0b1beb01eb66e,0x5ceb3b1c1bac03b1,0xc5cdc5c6fb5c653f,0xc2bab001ec66ecd,0x2bbbcb2bbb1e2b2c,0xb7bfc6f4f62b000c,0xb0bb1bc2b2cab0e2,0xc1c006f4f3b2b60c,0x6c7b0ed07b05fe,0xb4bb0f6c07b0e06c,0xccc3b0b67c3b00d7,0x2b7c3bf4f3b7c2ba,0x3b1d2b1e3b2b3bcc,0xbfb3d3b53f3deb2d,0x19d3]) s50_cfg s50_l_3 s50_n_3 rfl (by decide +kernel)
def s50_d_4_1 : List (List Nat) := [[w250,w0,w9,w2,w246],[w250,w0,w2,w246,w48],[w250,w0,w2,w246],[w250,w0,w249,w2,w82],[w250,w0,w2,w252,w48],[w0,w9,w2,w284,w48],[w47,w0,w9,w2,w246],[w0,w249,w9,w2,w246],[w0,w9,w2,w246,w285],[w0,w9,w2,w286,w48],[w287,w0,w9,w2,w246],[w264,w0,w9,w2,w246],[w288,w0,w9,w2,w246],[w254,w0,w9,w2,w246],[w0,w9,w2,w246,w252],[w256,w0,w9,w246],[w264,w0,w9,w271,w2],[w0,w249,w9,w2,w252],[w289,w259,w9,w22,w48],[w264,w0,w2,w252,w48],[w0,w249,w2,w252,w48],[w287,w0,w9,w2,w252],[w10,w290,w0,w69,w82]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_4_1 : LevelN true s50_T 4 s50_d_4_1 := levelStep_fast (nl := 25) (nx := s50_x_3) (decHints s50_P 59 [0xf3b7c0c05fab7c06,0xb2b2cd5f2b62b605,0xbcb9d2bbb18cd5f2,0x7bfd0ed6c07b7b02,0x6600f7b607bbc1d0,0x8b7be4fe4f8c2d00,0x5b00d10f3c7bb0f]) s50_cfg s50_l_3 s50_n_3 rfl (by decide +kernel)
def s50_d_4 : List (List Nat) := (s50_d_4_0 ++ s50_d_4_1)
theorem s50_l_4 : LevelN true s50_T 4 s50_d_4 := (LevelN_append s50_l_4_0 s50_l_4_1)
def s50_x_4 := toC16 s50_d_4
theorem s50_n_4 : 103 = s50_d_4.length := by decide +kernel
def s50_d_5_0 : List (List Nat) := [[w248,w244,w0,w1,w22,w48],[w244,w0,w1,w2,w261,w48],[w262,w244,w0,w1,w2,w48],[w250,w244,w1,w2,w22,w48],[w244,w0,w1,w2,w282,w48],[w283,w244,w0,w1,w2,w48],[w291,w0,w1,w2,w22,w48],[w292,w0,w1,w2,w22,w48],[w244,w0,w120,w2,w22,w48],[w244,w0,w1,w2,w82,w48],[w138,w244,w0,w1,w2,w48],[w248,w0,w1,w2,w261,w48],[w248,w262,w0,w1,w2,w48],[w248,w14,w0,w9,w22,w48],[w293,w0,w1,w2,w22,w48],[w294,w0,w1,w2,w22,w48],[w248,w0,w9,w22,w48],[w248,w0,w120,w2,w22,w48],[w248,w0,w1,w69,w22,w48],[w248,w0,w1,w2,w82,w48],[w138,w248,w0,w1,w2,w48],[w295,w0,w1,w2,w261,w48],[w265,w0,w1,w2,w261,w48],[w14,w0,w9,w2,w261,w48],[w14,w0,w120,w2,w261,w48],[w14,w0,w1,w2,w266,w48],[w14,w267,w0,w1,w2,w48],[w262,w295,w0,w1,w2,w48],[w262,w265,w0,w1,w2,w48],[w262,w14,w0,w9,w2,w48],[w262,w14,w0,w120,w2,w48],[w268,w14,w0,w2,w22,w48],[w265,w295,w0,w1,w2,w22],[w268,w295,w0,w2,w22,w48],[w269,w0,w1,w2,w22,w48],[w295,w0,w1,w2,w296,w48],[w297,w295,w0,w1,w2,w48],[w295,w0,w9,w2,w22,w48],[w265,w14,w0,w120,w2,w22],[w298,w0,w1,w2,w22,w48],[w299,w265,w0,w1,w2,w48],[w300,w265,w0,w1,w2,w48],[w265,w243,w0,w1,w2,w22],[w265,w0,w9,w2,w22,w48],[w265,w0,w1,w69,w2,w22],[w250,w14,w9,w2,w22,w48],[w14,w0,w9,w2,w26,w48],[w263,w14,w0,w9,w2,w48],[w14,w0,w249,w2,w22,w48],[w264,w14,w0,w2,w22,w48],[w14,w0,w9,w2,w82,w48],[w138,w14,w0,w9,w2,w48],[w14,w0,w120,w2,w82],[w270,w14,w1,w2,w22,w48],[w14,w0,w1,w69,w2,w82],[w14,w0,w1,w2,w251,w48],[w0,w1,w2,w251,w48],[w14,w301,w0,w1,w2,w48],[w302,w0,w1,w2,w22,w48],[w234,w290,w0,w1,w22,w48],[w250,w25,w9,w1,w22,w48],[w25,w0,w9,w1,w26,w48],[w263,w25,w0,w9,w1,w48],[w25,w0,w249,w1,w22,w48],[w264,w25,w0,w1,w22,w48],[w25,w0,w9,w120,w22,w48],[w25,w0,w9,w1,w82,w48],[w138,w25,w0,w9,w1,w48],[w250,w25,w9,w22,w48],[w25,w0,w9,w26,w48],[w263,w25,w0,w9,w48],[w25,w0,w249,w9,w22,w48],[w264,w25,w0,w9,w22,w48],[w25,w0,w9,w82,w48],[w138,w25,w0,w9,w48],[w25,w0,w120,w1,w2,w82],[w274,w25,w0,w1,w22,w48],[w25,w0,w1,w69,w82],[w303,w0,w1,w2,w22,w48],[w304,w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_5_0 : LevelN true s50_T 5 s50_d_5_0 := levelStep_fast (nl := 103) (nx := s50_x_4) (decHints s50_P 335 [0xaac9b39aa99a3043,0xeb71c66eb0694b9b,0xc5c255774d27571c,0xc0c27cbbb2c0cabe,0xbcfcbb06bc0c351f,0x3b4eb06c9a4bcb06,0xd6cdca0b0ddc1b6,0x7c9ac0fdc7c4b96,0xc0f31b0bfb1c1b3b,0x9a1d5ccc0f3cc3cc,0xa7c9a90b401d5c0f,0xc2512d4b504cc36c,0xb3d1b4c0ec03b3d5,0xf0c8fbab0602b9d3,0xfdbb0e5f2c68c663,0xbcb0603c8c00ffb4,0x3f0b10ffc9b33663,0xb0b53f53f110b0b7,0x83fbc02d761b18c0,0xb0bfd10fa18cfb4b,0x9dc83f0b0b73fdc0,0xd0f20f6620f31b0e,0x30f1105ad0818660,0x66032f30fade0f66,0x42f2bcd2bbd1e255,0x62b0011f5d01ff0f,0xf004cdbd0e2b615f,0xb00b3f41e0a3f93,0xf0f21f211242f4c6,0x60b0001f10431f40,0xf31f452f445ddb44,0x2b660040040f0032,0x41f30fad69b11f,0x1fad445b5b443311,0x1b4]) s50_cfg s50_l_4 s50_n_4 rfl (by decide +kernel)
def s50_d_5_1 : List (List Nat) := [[w275,w0,w120,w2,w22,w48],[w275,w0,w1,w2,w82,w48],[w305,w0,w1,w2,w22,w48],[w6,w0,w120,w1,w2,w82],[w278,w0,w1,w2,w22,w48],[w0,w276,w1,w2,w22,w48],[w268,w0,w9,w2,w22,w48],[w306,w0,w1,w2,w22,w48],[w0,w1,w277,w2,w22,w48],[w307,w0,w1,w2,w22,w48],[w291,w0,w9,w2,w22,w48],[w0,w9,w277,w2,w22,w48],[w307,w0,w9,w2,w22,w48],[w278,w0,w9,w2,w22,w48],[w243,w0,w9,w2,w26,w48],[w263,w243,w0,w9,w2,w48],[w308,w309,w0,w1,w2,w48],[w244,w0,w1,w2,w26,w48],[w263,w244,w0,w1,w2,w48],[w250,w0,w1,w2,w26,w48],[w250,w263,w0,w1,w2,w48],[w0,w1,w257,w2,w22,w48],[w250,w0,w120,w2,w22,w48],[w250,w0,w1,w2,w82,w48],[w138,w250,w0,w1,w2,w48],[w0,w249,w1,w2,w26,w48],[w264,w0,w1,w2,w26,w48],[w0,w9,w120,w2,w26,w48],[w136,w0,w9,w2,w26,w48],[w0,w9,w1,w2,w246,w48],[w0,w9,w1,w2,w246],[w0,w9,w271,w1,w2,w48],[w263,w0,w249,w1,w2,w48],[w263,w264,w0,w1,w2,w48],[w263,w0,w9,w120,w2,w48],[w264,w0,w249,w1,w2,w22],[w0,w249,w9,w1,w2,w82],[w272,w0,w1,w2,w22,w48],[w0,w249,w1,w2,w310,w48],[w311,w0,w249,w1,w2,w48],[w0,w249,w1,w2,w82],[w264,w0,w9,w120,w2,w22],[w259,w0,w1,w2,w22,w48],[w312,w264,w0,w1,w2,w48],[w313,w264,w0,w1,w2,w48],[w0,w9,w120,w2,w82],[w0,w9,w1,w2,w252,w48],[w0,w1,w2,w252,w48],[w0,w9,w273,w1,w2,w48],[w250,w244,w9,w2,w22,w48],[w248,w244,w0,w9,w22,w48],[w244,w0,w9,w2,w282,w48],[w283,w244,w0,w9,w2,w48],[w292,w0,w9,w2,w22,w48],[w244,w0,w9,w2,w26,w48],[w244,w0,w2,w26,w48],[w263,w244,w0,w9,w2,w48],[w244,w0,w249,w2,w22,w48],[w264,w244,w0,w2,w22,w48],[w244,w0,w9,w2,w82,w48],[w138,w244,w0,w9,w2,w48],[w0,w9,w257,w2,w22,w48],[w250,w0,w9,w2,w26,w48],[w250,w0,w2,w26,w48],[w250,w263,w0,w9,w2,w48],[w250,w0,w249,w2,w22,w48],[w250,w264,w0,w2,w22,w48],[w250,w0,w9,w2,w82,w48],[w138,w250,w0,w9,w2,w48],[w47,w0,w9,w2,w26,w48],[w0,w249,w9,w2,w26,w48],[w0,w9,w2,w26,w48,w285],[w287,w0,w9,w2,w26,w48],[w264,w0,w9,w2,w26,w48],[w0,w9,w2,w246,w48],[w0,w9,w2,w246],[w0,w9,w271,w2,w48],[w263,w0,w249,w9,w2,w48],[w263,w264,w0,w9,w2,w48],[w272,w0,w9,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_5_1 : LevelN true s50_T 5 s50_d_5_1 := levelStep_fast (nl := 103) (nx := s50_x_4) (decHints s50_P 410 [0xa951f6a9351f51f3,0x401d55c0f6d56d57,0x61f71f50f406d61f,0x1b81f15f3b4c950f,0xf062f25f20f3d006,0x4b072f91f3072f91,0x7b0a1fed9a060f7b,0xfa4b1f92f0dd082f,0x1f682f6a1f7b7b60,0x669d1b62f1b81f6b,0xc1f60f060e0d0f2b,0x3f6d1f6060e08b7b,0x7b0b70f4b907b06c,0xbb0f070f9af5f8b,0x1f1015b318b3a2f0,0xa2f8b960f7ba18be,0x960f0e15b8bad18c,0xb50e8b2e16b8b0e,0xfab0f8b470f9a911,0xb8b30f72f9bed0a1,0x16b0e0b80f663136,0xb7be1fa0b0b001e,0x4e0f0b00f035f80f,0x9c1f440b0b7b0b2e,0x7d590f5c256997b9,0xb4d3ff3fe3fd3f5c,0xcec04fbe3f3b03b3,0xfb2f15f3b90f2b4,0x3b2b3b4c3bf3f2b9,0x3b2b3b3bd2fc2f2e,0xbe2f3b63f0c2fbab,0x2ffb404fbbe5f2c3,0xf153bcb3b03ce2ff,0xf14f25fbd90f0645,0xf2b4462b625f3b90,0x2b55f24f2e2bcd48,0xf2bf0f142f2b062b,0x45f10601f2b112f1,0x11f062bf1f03f5d,0xf02f7b3c7b34f06f,0xed0412f13fdd0465,0x71f093f24fc2f44f,0x5f02f44062b34f2b,0xb2f3e07b044f12f6,0x3f02b55f14f2bd2f,0x602b16f2b54f1e0a,0xf1e08b12f64f02f0,0x4f3c40b004b3f075,0x4f5fa2f8b13f447,0x21f51b0f74f]) s50_cfg s50_l_4 s50_n_4 rfl (by decide +kernel)
def s50_d_5_2 : List (List Nat) := [[w0,w249,w9,w2,w310,w48],[w311,w0,w249,w9,w2,w48],[w264,w0,w249,w9,w2,w22],[w0,w249,w9,w2,w82],[w259,w0,w9,w2,w22,w48],[w312,w264,w0,w9,w2,w48],[w313,w264,w0,w9,w2,w48],[w0,w9,w2,w252,w48],[w0,w9,w273,w2,w48],[w10,w290,w0,w69,w22,w48],[w10,w0,w69,w82],[w290,w0,w1,w69,w2,w82],[w0,w314,w1,w2,w22,w48],[w0,w249,w1,w69,w2,w82],[w315,w0,w1,w2,w22,w48],[w274,w0,w1,w2,w82]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_5_2 : LevelN true s50_T 5 s50_d_5_2 := levelStep_fast (nl := 103) (nx := s50_x_4) (decHints s50_P 109 [0x2fa2f8b002f7b47b,0xb31ff1fe2f118b5a,0xf0e18b0e002f2e18,0xf94f085f402e8b84,0xfed44f3c4b0f8b74,0x4f0e40b452f03ff2,0xf440b494fa5f95f8,0x40f2b2b0a5f0064,0x123f22443c3c060e,0xe4db5b5b23f1e49e,0x5b4b0123f5b8d003,0x5b41f663311315b1,0x26f5b0e15b]) s50_cfg s50_l_4 s50_n_4 rfl (by decide +kernel)
def s50_d_5 : List (List Nat) := ((s50_d_5_0 ++ s50_d_5_1) ++ s50_d_5_2)
theorem s50_l_5 : LevelN true s50_T 5 s50_d_5 := (LevelN_append (LevelN_append s50_l_5_0 s50_l_5_1) s50_l_5_2)
def s50_x_5 := toC16 s50_d_5
theorem s50_n_5 : 176 = s50_d_5.length := by decide +kernel
def s50_d_6 : List (List Nat) := [[w244,w14,w0,w1,w2,w22,w48],[w244,w0,w1,w2,w22,w48],[w248,w14,w0,w1,w2,w22,w48],[w248,w0,w1,w2,w22,w48],[w14,w0,w1,w2,w261,w48],[w262,w14,w0,w1,w2,w48],[w295,w14,w0,w1,w2,w22,w48],[w295,w0,w1,w2,w22,w48],[w265,w14,w0,w1,w2,w22,w48],[w265,w0,w1,w2,w22,w48],[w14,w243,w0,w1,w2,w22,w48],[w14,w0,w9,w2,w22,w48],[w14,w0,w120,w2,w22,w48],[w14,w0,w1,w69,w2,w22,w48],[w14,w0,w1,w2,w82,w48],[w138,w14,w0,w1,w2,w48],[w0,w122,w1,w2,w22,w48],[w5,w0,w1,w2,w82,w48],[w290,w0,w1,w2,w22,w48],[w25,w0,w9,w1,w22,w48],[w25,w0,w9,w22,w48],[w25,w0,w120,w1,w2,w22,w48],[w25,w0,w1,w69,w22,w48],[w25,w0,w1,w2,w82,w48],[w138,w25,w0,w1,w2,w48],[w275,w0,w1,w2,w22,w48],[w0,w316,w1,w2,w22,w48],[w6,w0,w120,w1,w2,w22,w48],[w6,w0,w1,w2,w82,w48],[w295,w243,w0,w1,w2,w22,w48],[w268,w243,w0,w1,w2,w22,w48],[w268,w0,w1,w2,w22,w48],[w290,w243,w0,w1,w2,w22,w48],[w234,w243,w0,w1,w2,w22,w48],[w234,w0,w1,w2,w22,w48],[w243,w0,w9,w1,w2,w22,w48],[w243,w0,w9,w2,w22,w48],[w10,w243,w0,w2,w22,w48],[w309,w0,w1,w2,w22,w48],[w244,w0,w9,w1,w2,w22,w48],[w250,w0,w9,w1,w2,w22,w48],[w250,w0,w1,w2,w22,w48],[w0,w9,w1,w2,w26,w48],[w263,w0,w9,w1,w2,w48],[w0,w249,w9,w1,w2,w22,w48],[w0,w249,w1,w2,w22,w48],[w264,w0,w9,w1,w2,w22,w48],[w264,w0,w1,w2,w22,w48],[w0,w9,w120,w2,w22,w48],[w0,w9,w1,w2,w82,w48],[w138,w0,w9,w1,w2,w48],[w244,w0,w9,w2,w22,w48],[w250,w0,w9,w2,w22,w48],[w0,w9,w2,w26,w48],[w263,w0,w9,w2,w48],[w0,w249,w9,w2,w22,w48],[w264,w0,w9,w2,w22,w48],[w0,w9,w2,w82,w48],[w138,w0,w9,w2,w48],[w10,w0,w69,w22,w48],[w10,w0,w2,w82,w48],[w138,w10,w0,w2,w48],[w0,w120,w1,w2,w82],[w290,w0,w1,w69,w2,w22,w48],[w270,w0,w1,w2,w22,w48],[w0,w249,w1,w69,w2,w22,w48],[w274,w0,w1,w2,w22,w48],[w0,w1,w69,w2,w82]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_6 : LevelN true s50_T 6 s50_d_6 := levelStep_fast (nl := 176) (nx := s50_x_5) (decHints s50_P 1755 [0xebac9b220b62a0f5,0xec0e95ca29b0e21c,0xc3b7d3e20c33abaa,0x29b278785cbbb7d2,0x774d55276c4dbcfc,0xda99a29b8552582,0xb22cc222f3e27c33,0x69d3d22d22f1d3b3,0x8ca60bfc00ac61b6,0xf3b1b1b0e6fddcdc,0x90e673f610f0e600,0xb1b1b6683f0b0b1b,0xbd0f4b4b20fbc44e,0x30f0badfbfb1b661,0x120f8c0b6e0f130b,0xfa42f55ab1cd11bd,0x15d1bdaa01f0e9f0,0x1bdd0ffd60b7830e,0xf550d8338733711f,0xbda99b3f9aaa3f93,0xe152f0e131f121f1,0xe0f721f34b1b7331,0x26c550e280e58277,0x15d44ad0e000f4cc,0x74d1e2840f2831f1,0x61f6d51f61b641f7,0xd2c80e387771f50f,0x11811f33130f10f1,0xb776616d63f63f8,0x50d5b5bab10b81f1,0xd4d62f852f34b02d,0xbb1b1b6691f176,0xa0b0b60f0b72fa3d,0xbfbfb1b661b1331a,0xb81f11e0b50f0b0,0x94ba1f6966191f0b,0xcb61b660b1e696,0xf3b1b1b0e613319d,0x13311e8737361671,0xb0e12288a99a2552,0xbadb001b0b1b661,0x1b61b61b1331ba1b,0x61db0e0bdb0b1bdb,0x9a2dd82f77ab25b6,0x80e78559c9c3e2a9,0x1e2892f282772722,0xfd1fc1f01b0b1f55,0x7d32f7d70f4004c3,0x22727220e580fe1f,0x42e2002235f6e200,0xf32fe3fd3f4090f0,0xbc2f040b2f4f3f32,0x2f70f5d1f72c212a,0x28233280e381255d,0x45500e2fd1f2285b,0xdb66bb009c404f9c,0x1bdb339ca44a1b1b,0xf44b2f4e1f441b00,0x4404f9c0e49cd2,0x58f66cb0041e0909,0xf1b0e09c339c01b,0x88755709c00c2f08,0x45f33f2fa99a2552,0x22f14f1b1b0e22e8,0x7f2f1e853531b24f,0xe288a99a233255f7,0xf14f7f2f8181b8d1,0x4a41b24f661b00f1,0xb01b01b8d331ba1b,0xb1700448df1f0e41,0x7731cd7cd121f4b1,0xa99a06f5503f1cd3,0x1c0f134f1e0f8338,0x322dd52dd225b52e,0x9a2dd02f7703f355,0x8d8d28d3e28338a9,0xf775d03f13f65fab,0xf44f12f2114b1b34,0x3e24004255216f54,0x176b6b75f64f2121,0x4004255221211217,0x28873371121211e2,0x31aa74f0e91ba255,0x81b0e11b1b228813,0x5f84f4d1c24022f2,0x40f21c57577587d8,0x21ca0f95f94f92f2,0xfa99a75575527725,0xa0f4e2a0fa5f3313,0x4f46f36fa0f23f2b,0xf2b6641f1b94f1b8,0xb7b56fa04060e0b1,0x76f1e06060e066f7,0x91e088f78f0668f6,0x95f4c85f98f0e400,0x4c1f4c0b0b51f4c,0x696f4b4b86f660,0x5b30b3c0ba6f0b46,0xf1a4f186f56f1401,0xfd1f16d8a8f8abb6,0x8f0e9b8fa0e15b33,0xf18b3e16b1a4faac,0xf66f1045775311b4,0x813f6bc6f11a4f96,0x7337556b3315d8f8,0x1a4fa99f8f9aae8f,0xf5e16b43fc3f161f,0xf2125d23f2c0e143,0xf775313356b33f70,0x5516bc6f331a6f76,0xbb5f10b7740040e1,0xb50f1b36f1bbb10,0x9fa66004e1fdb0b,0x3b4f1b6faa4419f4,0xb1e40b460061331,0x1e40b6b10b0bb5f1,0x43e09094b29f0900,0x2b6671f1b46f1bcb,0x60e01331060e080f,0x239f0e2c4f616160,0x2f4459f0e049f4cc,0x4d2e2c4f2269f111,0xf6f3be6f3bd6f27d,0x2c4f37f27f17f07f,0x40047552577a0f0e,0x5f2e2c4f79f1154f,0xb57f2b47f2a0f223,0xa7f97f87f77f67f2,0x2b57f47f2be6fd6f,0xb89f2b64f5e090f0,0xa9f99fb7f0400602,0x42e0c9fb9f7e0c7f,0x6fd9f3e40040e01e,0x4400d3f44c67f4cf,0xd7f40b44c3c4c75f,0xf212f0404e7f3c3c,0x133fe3f77f07f2e9,0x4f440af0e0f9f42e,0x116bd7fb7f0e16bd,0x4f6b6bf7f6b8bd4f,0x42af7557111af225,0x17f6bd4f4003af04,0xfc7f0e143ff3f87f,0xe6b43f16b1d4fe7,0xb2f4db97fdb27f,0xf0e40b4db116b3e4,0x6b6b11f7f6b0e44a,0xaf7e04404400e404,0x2ba7f2b37f46e05,0xb0602b116b1e0c2f,0x45e121211e06b116,0x425b208f3e1400,0x440e540042212212,0xb60b0b610440c5f1,0xb0b6464640b40b0,0x41e12e40040b0b6,0xee040440c5f14404,0x1e11e01e60603e64,0xb6681f0b1e11e010,0xb4bf1f8b8bd2f0b0,0xb1e1b4f10e34b0b0,0x60b6b5f0b69690b4,0xb0b4b60e0b64b0b,0xb18f08f5b228d84b,0x5ba35536af775b25,0x2f5523325aa5b0e9,0x175b5b2e25b0e26,0x885b28f15b143f4b,0x99a331551315b7af,0xf2e15b5be2f5335a,0xfdb1191f1138f126,0x440004f4db5b5b18,0xf5b1b4f28f4b444b,0x4bc5f41404044138,0x4b090944b0e34b44,0xe40]) s50_cfg s50_l_5 s50_n_5 rfl (by decide +kernel)
def s50_x_6 := toC16 s50_d_6
theorem s50_n_6 : 68 = s50_d_6.length := by decide +kernel
def s50_d_7 : List (List Nat) := [[w14,w0,w1,w2,w22,w48],[w5,w0,w1,w2,w22,w48],[w25,w0,w1,w2,w22,w48],[w6,w0,w1,w2,w22,w48],[w243,w0,w1,w2,w22,w48],[w90,w0,w1,w2,w22,w48],[w0,w9,w1,w2,w22,w48],[w0,w9,w2,w22,w48],[w10,w0,w2,w22,w48],[w0,w120,w1,w2,w22,w48],[w0,w1,w69,w2,w22,w48],[w0,w1,w2,w82,w48],[w138,w0,w1,w2,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_7 : LevelN true s50_T 7 s50_d_7 := levelStep_fast (nl := 68) (nx := s50_x_6) (decHints s50_P 670 [0xceb5252ac9b781e7,0xaec0b96995c6a0b1,0x3e7bb2c31310caba,0xcb8681b84d24d828,0x7bc771b5e7fc7818,0xd0b2126c2660b1e,0x850e8781e77c60b6,0x830e8a89898a8285,0x6e821e82e787cc83,0x1b1e21b661b9e727,0x72ac20e51b61b61d,0x2a29090a25852272,0x83e58280e232322d,0x59d53d582828081b,0xe57d9c7d8c40042e,0x4000f41e5fd551b1,0x3f87870e80e510f0,0x30e8a89898a85857,0xe82e5851e883f838,0x22f20f1b001b3e55,0x1b0d0f1b5e522f8d,0xf71710cad0e31b0,0x2fcd52522dbde0f3,0x383a4b91b91ba4b4,0x381b81b8282818cb,0x4b5d12201ff0f83e,0xb1b1b4b1e34b1b1b,0xe811f87870e8ae34,0x83a89898a8285850,0x1e1b3e22e3839e83,0xc93f7e3231e1b1e3,0xe7fc782b3fa3f82a,0x2f0f20041e53d522,0x9921f0a4571e521,0x13140f52faa31f49,0x7477573e551f41f3,0x5776b0e76d0e700e,0x271f50f04061f45e,0x1f20041e59d5281f,0xf4062f0457526b20,0x45e560f6b6b72f91,0x75753e782f040a1f,0xe52125d20041e55e,0xb1f04092f41e5dd2,0xc1e7bc780e1810c1,0x4b664b20f33f33f8,0xa4b11515140f14e3,0x5e76d7373a4b9696,0x30b2e34b664b73e3,0x2dd1f2126c2e3c1f,0xb1e5fd582c3f5b82,0x140f70f22e34b004,0xbdd513e571e1f5b7,0xb9090a4b4e34b004,0xf34353e31e5353a4,0xf1d0b0b0d2e380,0x1f61f1e31ead0f44,0x3c1f31ea92f0b44a,0xe93a2e380f31ea1e,0xb0010f1b667c3a39,0xb1f60082f50f1e31,0x5e3]) s50_cfg s50_l_6 s50_n_6 rfl (by decide +kernel)
def s50_x_7 := toC16 s50_d_7
theorem s50_n_7 : 13 = s50_d_7.length := rfl
def s50_d_8 : List (List Nat) := [[w0,w1,w2,w22,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_8 : LevelN true s50_T 8 s50_d_8 := levelStep_fast (nl := 13) (nx := s50_x_7) (decHints s50_P 44 [0xa99a1c55ebac779b,0xa2c7550cabec335c,0x33cba99a733bba99,0xbc933fca5]) s50_cfg s50_l_7 s50_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 9 := lowSearch s50_B s50_l_8 (by decide +kernel)

def stop_T : Nat := 0x15551044eaeee044
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,2,10),(4,1,17),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffff0000ffff,9,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xcccccccccccccccc,9,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xffffffff,7,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xf0f00000f0f0,7,[0,1,3,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xf000f000f000f0,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[0,2,4,5],false) := mkSlice (w := 10) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x5500550055005500,6,[1,2,4,5],false) := mkSlice (w := 8) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x5555555500000000,6,[1,2,3,4],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,6,[0,3,4,5],true) := mkSlice (w := 2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,6,[0,1,3,5],false) := mkSlice (w := 20) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x5050505050505050,6,[1,3,4,5],false) := mkSlice (w := 4) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf000f000f000f,6,[0,1,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff000000ff00,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x3030303030303030,5,[0,3,4,5],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[0,1,3,4],false) := mkSlice (w := 36) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xff000000ff000000,5,[0,1,2,5],false) := mkSlice (w := 24) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x3000300030003,4,[0,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x330000003300,4,[0,2,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x550000005500,4,[1,2,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,4,5],false) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xf0000000f0000,4,[0,1,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xf0000000f0000000,4,[0,1,5],false) := mkSlice (w := 28) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xcc000000cc000000,4,[0,2,5],false) := mkSlice (w := 26) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x5500000055000000,4,[1,2,5],false) := mkSlice (w := 24) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xf0f000000000,4,[0,1,3],false) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffff0000ffff,9,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0xcccccccccccccccc,9,[0,2,3,4,5],true),(0x5555555555555555,9,[1,2,3,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xffffffff,7,[0,1,2,3,4],false),(0xffffffff00000000,7,[0,1,2,3,4],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xf0f00000f0f0,7,[0,1,3,5],false),(0xf000f000f000f0,6,[0,1,4,5],false),(0xcc00cc00cc00cc00,6,[0,2,4,5],false),(0x5500550055005500,6,[1,2,4,5],false),(0x5555555500000000,6,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c,6,[0,3,4,5],true),(0xf0f00000f0f00000,6,[0,1,3,5],false),(0x5050505050505050,6,[1,3,4,5],false),(0xf000f000f000f,6,[0,1,4,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0xffff,5,[0,1,2,3],false),(0xff000000ff00,5,[0,1,2,5],false),(0xffff00000000,5,[0,1,2,3],false),(0x3030303030303030,5,[0,3,4,5],false),(0xf0f0f0f000000000,5,[0,1,3,4],false),(0xff000000ff000000,5,[0,1,2,5],false),(0xff00ff00,4,[0,1,2,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0x3000300030003,4,[0,4,5],false),(0x330000003300,4,[0,2,5],false),(0x550000005500,4,[1,2,5],false),(0x300030003000300,4,[0,4,5],false),(0xc000c000c000c00,4,[0,4,5],false),(0xf0000000f0000,4,[0,1,5],false),(0xf0000000f0000000,4,[0,1,5],false),(0xcc000000cc000000,4,[0,2,5],false),(0x5500000055000000,4,[1,2,5],false),(0xf0f000000000,4,[0,1,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(2,[(0,1,2)]),(3,[(0,1,2)]),(0,[(0,2,3)]),(5,[(1,0,4)]),(14,[(1,0,3)]),(5,[(1,0,4),(0,5,3)]),(14,[(3,0,3)]),(4,[(0,2,3)]),(13,[(0,1,2)]),(2,[(0,2,4)]),(3,[(0,2,4)]),(0,[(0,3,4)]),(2,[(2,2,4)]),(0,[(2,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,6,13,14,15,17,18,19,21,22,23,25,27,29,30,31,34,38,44,48,50,52,54,56,58,60],[0,1,3,4,5,7,8,9,10,11,12,16,20,24,26,28,32,33,35,36,37,39,40,41,42,43,45,46,47,49,51,53,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x4,0x40,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000,0x400000000,0x4000000000,0x100000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x100000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 51 51 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,5,6,14,8,7,11,35,27,12,33,1,0,9,26,24],[2,29,15,18,3,20,25,45,4,51,23,37,38,13,30,52],[34,28,41,22,53,44,39,17,36,54,55,40,43,16,46,47],[19,42,31,56,57,32,48,49,21,50]]
def stop_d_4 : List (List Nat) := [[w317,w0,w37,w318,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w317,w0,w1,w22,w318,w319],[w0,w37,w1,w23,w318,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 2 [0xebeb]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 2 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w0,w1,w23,w22,w318,w319,w320],[w0,w1,w23,w22,w318,w319],[w0,w321,w322,w1,w23,w22,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 17 [0xb7dc74ceb6d6e77b,0xa7b77dc72b2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 3 = stop_d_6.length := rfl
def stop_d_7 : List (List Nat) := [[w5,w0,w23,w22,w323,w319],[w0,w1,w28,w22,w323,w319],[w0,w1,w23,w42,w323,w319],[w0,w1,w23,w22,w323,w319,w320],[w324,w0,w1,w23,w22,w323,w319],[w0,w322,w1,w23,w22,w48,w319],[w325,w5,w0,w23,w22,w48,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 3) (nx := stop_x_6) (decHints stop_P 289 [0x880e3733be8384e3,0x6b776b5c76b0e83c,0xe81e36c3383376b7,0xe175e35c775c775,0xaa8b8ba6b2e0a0e0,0xe3031e03e376b76b,0x8b2ba2b0e0a02b05,0x8baa5e01ea2b6b8b,0x3c86b7d3c88baa,0xe076b76b3e4b3e0a,0x83e4babab84b06c1,0x1e0ab004b003c83c,0xab4bab4bab4bab4b,0xe3b6b3b6b3e73e4b,0xb7dc383877c7c0d0,0xe7ab0ab0a1a16b6,0x6b6b7b77b77b4ceb,0xb013b3b18333b73b,0x73b3b77b7b3b0aba,0x3b3b6b3b3b773b0e,0xb73b6b3b73b71d1d,0xbbbbcb0eacb7cbbb,0xc04401afb18c668c,0x912b7b7ba7b2b2b9,0x98c888c0d3ea7c19,0x6c2d662d3cb9cbcb,0x8383c881e36c5c5c,0x8833cb0e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 7 = stop_d_7.length := rfl
def stop_d_8 : List (List Nat) := [[w0,w1,w23,w22,w323,w319],[w0,w1,w23,w22,w48,w319,w326],[w325,w0,w1,w23,w22,w48,w319],[w0,w1,w327,w22,w48,w319],[w0,w1,w328,w22,w48,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 7) (nx := stop_x_7) (decHints stop_P 260 [0x9c000e14c11eb2e3,0x1fc7ec777b7b70e0,0x2b115e3031e0131e,0x1e02b2b001e12b11,0xb2e37bacac7bacac,0x8ba0e0a000e1a11c,0xfb93b3bfbfb3ba8b,0x31e01e1cb3b9fba,0x1a9e101160e368e3,0x3b400b0400b8e0a1,0xfb7b8b2b3b8bfb8b,0xb8da9bb0e17b8b2b,0x1a1336360e39aab,0xb8b2bbb0b040400b,0x9d2e30e12ba7b8b7,0xba8b8ba0e0a001e1,0x3031e01e1bbcbcbb,0xb7e00e1a6e10115e,0x2e41e192e68ba8bb,0x51e61e41e11e52e9,0x1e45e10b0e10b11e,0x1e91e41e192e65e5,0x11e21e61e41e11e2,0x5e21e45e10b0e10b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 5 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w23,w22,w48,w319],[w0,w1,w2,w329,w22,w48,w319],[w0,w1,w2,w22,w48,w319,w330],[w331,w0,w1,w2,w22,w48,w319],[w332,w0,w1,w2,w22,w48,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 5) (nx := stop_x_8) (decHints stop_P 402 [0x40191c11c0c60c69,0x1c92b91c2b1c041c,0xb00c440c013611c9,0xe0b60c60c2b0c62,0x9c14c1bc2b1ebbc1,0xc2bbc2b40404042b,0x29b21e04d863d69b,0xd9ad90440229b24d,0x23d25b0e21e01e25,0x212e26865d04405b,0xe23e044000b2120b,0xe21b2db2db21b253,0x2e62bd6e24240400,0x525522e92e490099,0x1e46006959b0e59b,0xb0e55b56525521e6,0x1525520cc0cc3e45,0xe40b50b5150b5ec5,0x51b52553e2552421,0x2c59b1e5db51b5db,0xcd55b55b0e59b0e5,0x1b50e2150b50b515,0x2c690e51b5db5db5,0xc90042c42e02c2c6,0xdd0442e025522c92,0x523e044002552686,0xed22425522404025,0xe29b0e2929b220e5,0xb0b2212625b25b0,0xb21b2522fc1220b2,0x992e60e21b2db2d,0x460061e21e91e490,0xcc0cc3e41e21e61e,0x2e242e21e41e20]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 5 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w22,w48,w319]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 5) (nx := stop_x_9) (decHints stop_P 35 [0x1b1e9b1e0b9b2e5b,0x1b1e5b1e0b1e9b1e,0x1b1e0beb0b1e5b1e,0xec9c4c1e1b1e0b1e,0x1e1bfc]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xeaaaefbb15111fbb
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127779__k13

theorem PEqualNP.Outside.V_meta_127779__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909591337707315131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909591337707315131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127779__k13.upper, PEqualNP.Outside.V_meta_127779__k13.lower⟩
