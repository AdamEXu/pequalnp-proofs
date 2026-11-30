import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_89618
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩ 
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
def graph : Sig := 0xeaaac880e8888000eaaac880e8888000eaaac880e8888000eaaac880e8888000eaaac880e8888000eaaac880e8888000eaaac880e8888000eaaac880e8888000
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && ((x 1 && ((x 2 && (x 3 || x 5)) || ((x 3 && x 5) || x 4))) || (x 4 && ((x 2 && x 3) || x 5)))) || (x 1 && (x 2 && (x 3 && (x 4 || x 5))))
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def varsX (m : Nat) : List Sig := vars m
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else if m.testBit (j+11) then one else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& ((x 1 &&& ((x 2 &&& (x 3 ||| x 5)) ||| ((x 3 &&& x 5) ||| x 4))) ||| (x 4 &&& ((x 2 &&& x 3) ||| x 5)))) ||| (x 1 &&& (x 2 &&& (x 3 &&& (x 4 ||| x 5))))
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 1 => 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 2 => 0x100000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 3 => 0x10000000000000000000000000000000000000000000000000000000000000001
  | 4 => 0x1000000000000000100000000000000010000000000000001
  | 5 => 0x100000000000000000000000000000001
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := (mask >>> (9*(i+1))) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := (hints >>> (9*i)) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (_c : ColumnInfo) : Nat := m
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free (q ||| (q >>> 11)) 0) ((q >>> 11) &&& free)) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else if m.testBit (j+11) then BitVec.allOnes 152 else 0
  (x 0 &&& ((x 1 &&& ((x 2 &&& (x 3 ||| x 5)) ||| ((x 3 &&& x 5) ||| x 4))) ||| (x 4 &&& ((x 2 &&& x 3) ||| x 5)))) ||| (x 1 &&& (x 2 &&& (x 3 &&& (x 4 ||| x 5))))
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else if m.testBit (j.val+11) then BitVec.allOnes 152 else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · by_cases ho : m.testBit (j.val+11) = true
    · have h1 : vertex m j.val = one := by simp [vertex,hh,ho]
      rw [h1,bit_one,if_neg hh,if_pos ho,BitVec.getLsbD_allOnes]
      simp [i.isLt]
    · simp [vertex,hh,ho,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else if m.testBit (j+11) then BitVec.allOnes 152 else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  (n*(n+971)) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)

abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693951
  (n*(n+971)) % 2305843009213693951
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]

noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)

theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv

def sixInputs : List Sig := vars 63
def sampleSix (r : Row) (i : Fin 6) : Bool := bit r (sixInputs.getD i.val zero)
def sixEdge (x : Fin 6 → Bool) := (x 0 && ((x 1 && ((x 2 && (x 3 || x 5)) || ((x 3 && x 5) || x 4))) || (x 4 && ((x 2 && x 3) || x 5)))) || (x 1 && (x 2 && (x 3 && (x 4 || x 5))))

theorem sixTable : ∀ r : Row, bit r graph = sixEdge (sampleSix r) := by decide +kernel
theorem sixList : List.ofFn (fun i : Fin 6 => sixInputs.getD i.val zero) = sixInputs := rfl
theorem sixSampled (r : Row) : List.ofFn (sampleSix r) = sixInputs.map (bit r) := by
  rw [← sixList, List.map_ofFn]
  rfl

theorem sixEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sixInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSix r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sixSampled]
  rfl
def neighborRow (i : Fin 6) : Nat := [14, 13, 11, 7, 3, 7].getD i.val 0
def absentRowRow (i : Fin 6) : Row := Fin.ofNat 512 (neighborRow i)
def presentRowRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| neighborRow i)

set_option maxHeartbeats 1000000 in
theorem requiredInputs :
    (∀ i : Fin 6, bit (absentRowRow i) graph ≠ bit (presentRowRow i) graph) ∧
    (∀ i j : Fin 6, i ≠ j →
      bit (absentRowRow i) (sixInputs.getD j.val zero) =
      bit (presentRowRow i) (sixInputs.getD j.val zero)) := by decide +kernel

theorem binaryLower (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 6 C = sixEdge)
    (no : ∀ k, k ≤ 11 → ¬Live true graph k sixInputs.toFinset) :
    12 ≤ C.gates.countP (fun g => !isNot g) := by
  have goalEq : (execute C.gates sixInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sixEval C legal C.output r).trans ((congrFun computes (sampleSix r)).trans (sixTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sixInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates sixInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sixInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sixInputs) : ∃ i : Fin 6, sixInputs.getD i.val zero = a := by
    rw [←sixList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sixInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sixInputs (sixInputs.getD i.val zero) sub (absentRowRow i) (presentRowRow i)
        (requiredInputs.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply requiredInputs.2 i j
      rintro rfl
      exact hn rfl
  by_contra! small
  exact no k (by omega) (eq ▸ run)

def g6188Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x0,0x0),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g6188C : List ColumnInfo := []
def g6188A : List (List Nat) := [[]]
def g6188D3 (j : Nat) : Nat := 0x7
def g6188L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g6188D3)
  | _ => emptyPacking
def g6188I (_ _ : Nat) : Option (Nat × Nat) := none
def g6188 : Forest := ⟨6188,3,fun i => g6188Y[i]?.getD (0,0),g6188C,g6188A,g6188L,g6188I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6188P3_0 : block g6188 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g6188B3 : block g6188 3 0 1=true := g6188P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6188T : checkedTables g6188 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g6188 0 0 0 = true)
  · exact (rfl : block g6188 1 0 0 = true)
  · exact (rfl : block g6188 2 0 0 = true)
  · exact g6188B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6188G : graphValid g6188 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low6188 : Lower true (varsX 6188) (graphGoal 6188) 4 := lower_forest (g:=g6188) (i:=0) (hints:=140738027323392) (before_sound [] baseKnown) g6188G g6188T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K6188 := extendKnown [] 4 [(6188,[]),(10266,[84,33]),(10290,[67,33]),(12313,[84,32]),(12329,[32]),(18454,[84,49,33]),(18482,[67,33]),(20501,[84,48,32]),(20517,[48,32]),(24595,[84,49,32]),(40971,[81,49,32]),(49159,[16,80,49,32]),(69645,[80,48,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V6188 : Known true K6188 := extend_ok (m:=6188) baseKnown low6188 (by decide +kernel)
def g4141Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0xf5e,0x3d16),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4141C : List ColumnInfo := [(0,8,20517,0,4),(0,4,12329,0,4),(0,32,69645,0,4),(0,1,6188,0,4)]
def g4141A : List (List Nat) := [[],[83],[50],[82],[32],[48],[80],[32,83],[48,82]]
def g4141D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g4141D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g4141H4 (j : Nat) : Nat := 0xd08000000000000180
def g4141D5 (j : Nat) : Nat := 0x83227c10
def g4141H5 (j : Nat) : Nat := 0x3040000000e7000000d00000090800d1800a1400000000000000000d10000000000000
def g4141D6 (j : Nat) : Nat := 0x3904f
def g4141H6 (j : Nat) : Nat := 0x5b00010a50004c00206100000
def g4141L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g4141D3)
  | 4 => (3,2,2,0,0,5,0,g4141D4)
  | 5 => (1,1,2,0,0,0,0,g4141D5)
  | 6 => (1,0,2,0,0,0,0,g4141D6)
  | _ => emptyPacking
def g4141I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g4141H4
  | 5 => lookupWord 1 39 0 10 2 4 g4141H5
  | 6 => lookupWord 1 13 0 9 1 4 g4141H6
  | _ => fun _ => none
def g4141 : Forest := ⟨4141,6,fun i => g4141Y[i]?.getD (0,0),g4141C,g4141A,g4141L,g4141I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141P3_0 : block g4141 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4141B3 : block g4141 3 0 2=true := g4141P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141P4_0 : block g4141 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4141B4 : block g4141 4 0 3=true := g4141P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141P5_0 : block g4141 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4141B5 : block g4141 5 0 1=true := g4141P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141P6_0 : block g4141 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4141B6 : block g4141 6 0 1=true := g4141P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141T : checkedTables g4141 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4141 0 0 0 = true)
  · exact (rfl : block g4141 1 0 0 = true)
  · exact (rfl : block g4141 2 0 0 = true)
  · exact g4141B3
  · exact g4141B4
  · exact g4141B5
  · exact g4141B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4141G : graphValid g4141 (boundsBefore K6188) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4141 : Lower true (varsX 4141) (graphGoal 4141) 7 := lower_forest (g:=g4141) (i:=0) (hints:=175922533892108) (before_sound K6188 V6188) g4141G g4141T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4141 := extendKnown K6188 7 [(4141,[]),(8219,[84,33]),(16407,[84,49,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4141 : Known true K4141 := extend_ok (m:=4141) V6188 low4141 (by decide +kernel)
def g73755Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffff8cd,0xfffffffffffffffffffffffffffffffffe1841),(0xfffffffffffffffffffffffffffffffffd0ff7,0x142b4),(0x0,0x0),(0x20f3a,0x28d4a),(0x3f02a,0x1e6aa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g73755C : List ColumnInfo := []
def g73755A : List (List Nat) := [[]]
def g73755D3 (j : Nat) : Nat := 0xf
def g73755L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g73755D3)
  | _ => emptyPacking
def g73755I (_ _ : Nat) : Option (Nat × Nat) := none
def g73755 : Forest := ⟨73755,3,fun i => g73755Y[i]?.getD (0,0),g73755C,g73755A,g73755L,g73755I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73755P3_0 : block g73755 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g73755B3 : block g73755 3 0 1=true := g73755P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73755T : checkedTables g73755 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g73755 0 0 0 = true)
  · exact (rfl : block g73755 1 0 0 = true)
  · exact (rfl : block g73755 2 0 0 = true)
  · exact g73755B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73755G : graphValid g73755 (boundsBefore K4141) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low73755 : Lower true (varsX 73755) (graphGoal 73755) 4 := lower_forest (g:=g73755) (i:=0) (hints:=68987912706) (before_sound K4141 V4141) g73755G g73755T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K73755 := extendKnown K4141 4 [(73755,[]),(81943,[50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V73755 : Known true K73755 := extend_ok (m:=73755) V4141 low73755 (by decide +kernel)
def g2110Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffffff03dfacf87,0xfffffffffffffffffffffffffffff089220e83),(0xfffffffffffffffffffffffffffff326955ae7,0xfffffffffffffffffffffffffffffb369558a5),(0xfffffffffffffffffffffffffffffc3b1cf563,0xe7f1cf142),(0xfc3ef31f8,0x40c92170),(0xffc0bbe1c,0xfb416960c),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2110C : List ColumnInfo := [(32,8,18454,0,4),(16,2,6188,0,4),(32,4,10266,0,4),(4,8,18482,0,4),(8,4,10290,0,4)]
def g2110A : List (List Nat) := [[]]
def g2110D6 (j : Nat) : Nat := 0x8043fd43fe40
def g2110D7 (j : Nat) : Nat := 0x38409f
def g2110H7 (j : Nat) : Nat := 0xd00011
def g2110L : Nat → Packing
  | 6 => (2,1,3,0,0,0,0,g2110D6)
  | 7 => (1,0,3,0,0,0,0,g2110D7)
  | _ => emptyPacking
def g2110I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 11 0 6 1 1 g2110H7
  | _ => fun _ => none
def g2110 : Forest := ⟨2110,7,fun i => g2110Y[i]?.getD (0,0),g2110C,g2110A,g2110L,g2110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_0 : block g2110 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B6 : block g2110 6 0 2=true := g2110P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P7_0 : block g2110 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B7 : block g2110 7 0 1=true := g2110P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110T : checkedTables g2110 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2110 0 0 0 = true)
  · exact (rfl : block g2110 1 0 0 = true)
  · exact (rfl : block g2110 2 0 0 = true)
  · exact (rfl : block g2110 3 0 0 = true)
  · exact (rfl : block g2110 4 0 0 = true)
  · exact (rfl : block g2110 5 0 0 = true)
  · exact g2110B6
  · exact g2110B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110G : graphValid g2110 (boundsBefore K73755) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2110 : Lower true (varsX 2110) (graphGoal 2110) 8 := lower_forest (g:=g2110) (i:=0) (hints:=211244479420416) (before_sound K73755 V73755) g2110G g2110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2110 := extendKnown K73755 8 [(2110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2110 : Known true K2110 := extend_ok (m:=2110) V73755 low2110 (by decide +kernel)
def g8251Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffdfa3e33ffc5,0xffffffffffffffffffffffffff94d00311d5c1),(0x663dd7dedeba,0x2226548a9e1a),(0x0,0x0),(0x3ddefcd673a,0x5dd9ab65622a),(0xfffffffffffffffffffffffffffbefaca731dd,0xffffffffffffffffffffffffffeb2bdce62195),(0xfffffffffffffffffffffffffffc0ef579e877,0x77bff5796874),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g8251C : List ColumnInfo := [(8,1,10290,0,4),(16,2,12329,0,4),(32,16,40971,0,4),(32,8,24595,0,4),(32,0,8219,0,7),(0,32,73755,0,4),(32,1,10266,0,4)]
def g8251A : List (List Nat) := [[],[16,67]]
def g8251D4 (j : Nat) : Nat := 0x32bb1cc628a414ddd16314520a6ae8318a29055675cc6314838baa66318a418ed50604c520ce0a2302629051e73185540828eb98c2aa041c5553318c420878ecaa26210639541813108339288c0988410fdd9540c420
def g8251D5 (j : Nat) : Nat := 0x1420030810830020411430030420850821410050420c304204004f0f0f0f0f0f0f25a5800f030f22aa2e9caa10909c8f0f258f228313939c801813908f0906030027e61141329f596218c27d65cc720f58c731c83d7318c620ddd8c51483766314520dd58c514837463145209f997314833f54cc520dd147314833f548c520dd14631483d7318c5209f195314833f544c520be181314833f6355020cf18d540833f6155020cf185540827d65cc420cf553310833d548c420dd94631083d7318c4209fd9531082bf644c420cf5513108376514c420be181310827d650c420cf550310827f654c8109f19532042f8604c810bd986300432d5488420
def g8251H5 (j : Nat) : Nat := 0x3da00d2801a2000000000000041dd200000000000000000000002a000c40000000000000000000038504000000000000000000e3f58980000000000000000039400c60008
def g8251D6 (j : Nat) : Nat := 0x4620080104318820103c006308042082104400c6010441078010410184e04401061007c080318021002018228020802b28008040a83de6d367bcda42402041dee307132060ae4a1e8ca500000080300000040100000001fe218c3fe63907fcc620ff18c41ff31483fc62907f4c520ff98841fe31083fa62107f0c420ffa9021fd52043fa64087f8c010bf28c657c504cafca3185f14530bf28e417c51482fca2107b88420bf284213d540ca7aa9984fd5120afa9a415c53482eea2905d145209eaa0413f54442dea4885b14910
def g8251H6 (j : Nat) : Nat := 0x3858000012240000081584dc2b1fd8400000188000003439a20000000000000000000000f00e5400000d1c23cab00000000010a9d001a300078671a003629d50000000000018fa7acb8000010980b1a300180f5274ad820015000000166dcc48400100400000000000000000010944a00073286a0e0000016480038200000288800000440000000908e1018
def g8251D7 (j : Nat) : Nat := 0x30043310210480332c01148418430090840c521c010f0044c100ccb0405b0c21ad8c2b096807258422c1a00fe32fd32fc32ff30fe30fd30fc30ff20fe20fd20fc20fe10fd10fc10
def g8251H7 (j : Nat) : Nat := 0x1e4cad8005426574b0000000000000000023c000007242420c000000002cd8000000008e000000000000000000000018313e00000000000000004090000000000000000000000dbdc14000000000000000000000000522001446900d63322212000da02f6943800000000000000000008591d00000000000000000000005ae0026900040d2100000000000000017001628804020000000000000000370000b82000007140000000015db3c00007459ba800000000000000000003340004600000000000000000002660000000000011d81e6
def g8251D8 (j : Nat) : Nat := 0x203f
def g8251H8 (j : Nat) : Nat := 0x1a98368000829800000000000000000000000000000000000075db0014e00005980144000000078828011b390000001379e8000000000000000000000000000000000d10000000a4f0c00000000000007d2480000458022674a40
def g8251L : Nat → Packing
  | 4 => (14,4,3,0,0,0,0,g8251D4)
  | 5 => (39,3,3,0,0,8,0,g8251D5)
  | 6 => (35,2,3,0,0,9,0,g8251D6)
  | 7 => (14,1,3,0,0,8,0,g8251D7)
  | 8 => (1,0,3,0,0,0,0,g8251D8)
  | _ => emptyPacking
def g8251I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 67 2 9 4 1 g8251H5
  | 6 => lookupWord 9 99 4 11 6 1 g8251H6
  | 7 => lookupWord 9 151 3 11 6 1 g8251H7
  | 8 => lookupWord 4 79 3 9 4 1 g8251H8
  | _ => fun _ => none
def g8251 : Forest := ⟨8251,8,fun i => g8251Y[i]?.getD (0,0),g8251C,g8251A,g8251L,g8251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P4_0 : block g8251 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B4 : block g8251 4 0 14=true := g8251P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P5_0 : block g8251 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P5_1 : block g8251 5 1 38=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B5 : block g8251 5 0 39=true := (@block_merge g8251 5 0 1 38 g8251P5_0 g8251P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P6_0 : block g8251 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P6_11 : block g8251 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P6_20 : block g8251 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B6 : block g8251 6 0 35=true := (@block_merge g8251 6 0 11 24 g8251P6_0 (@block_merge g8251 6 11 9 15 g8251P6_11 g8251P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P7_0 : block g8251 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B7 : block g8251 7 0 14=true := g8251P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P8_0 : block g8251 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B8 : block g8251 8 0 1=true := g8251P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251T : checkedTables g8251 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g8251 0 0 0 = true)
  · exact (rfl : block g8251 1 0 0 = true)
  · exact (rfl : block g8251 2 0 0 = true)
  · exact (rfl : block g8251 3 0 0 = true)
  · exact g8251B4
  · exact g8251B5
  · exact g8251B6
  · exact g8251B7
  · exact g8251B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251G : graphValid g8251 (boundsBefore K2110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low8251 : Lower true (varsX 8251) (graphGoal 8251) 9 := lower_forest (g:=g8251) (i:=0) (hints:=105759677354506) (before_sound K2110 V2110) g8251G g8251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K8251 := extendKnown K2110 9 [(8251,[]),(16439,[50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V8251 : Known true K8251 := extend_ok (m:=8251) V2110 low8251 (by decide +kernel)
def g65567Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffc0fff1f,0xffffffffffffffffffffffffffff8c6c061517),(0xffffffffffffffffffffffffffffc217ff76f3,0x6211b972d2),(0xffffffffffffffffffffffffffff83e7f30bf1,0xffffffffffffffffffffffffffff8be6d68b61),(0x7c07fdade2,0x7d5f6fada0),(0x7ff801d9ec,0x739389c8e8),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65567C : List ColumnInfo := [(0,8,81943,0,4),(16,2,69645,0,4),(0,4,73755,0,4)]
def g65567A : List (List Nat) := [[],[50]]
def g65567D4 (j : Nat) : Nat := 0x27aa9905794c20
def g65567D5 (j : Nat) : Nat := 0x2419090fc32ff20fc20be40
def g65567H5 (j : Nat) : Nat := 0x1d
def g65567D6 (j : Nat) : Nat := 0x1087f
def g65567H6 (j : Nat) : Nat := 0xf200000000003d00b80000000032b6000000000000
def g65567L : Nat → Packing
  | 4 => (2,2,2,0,0,0,0,g65567D4)
  | 5 => (4,1,2,0,0,4,0,g65567D5)
  | 6 => (1,0,2,0,0,0,0,g65567D6)
  | _ => emptyPacking
def g65567I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g65567H5
  | 6 => lookupWord 1 25 0 7 2 1 g65567H6
  | _ => fun _ => none
def g65567 : Forest := ⟨65567,6,fun i => g65567Y[i]?.getD (0,0),g65567C,g65567A,g65567L,g65567I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P4_0 : block g65567 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B4 : block g65567 4 0 2=true := g65567P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_0 : block g65567 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_1 : block g65567 5 1 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B5 : block g65567 5 0 4=true := (@block_merge g65567 5 0 1 3 g65567P5_0 g65567P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_0 : block g65567 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B6 : block g65567 6 0 1=true := g65567P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567T : checkedTables g65567 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65567 0 0 0 = true)
  · exact (rfl : block g65567 1 0 0 = true)
  · exact (rfl : block g65567 2 0 0 = true)
  · exact (rfl : block g65567 3 0 0 = true)
  · exact g65567B4
  · exact g65567B5
  · exact g65567B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567G : graphValid g65567 (boundsBefore K8251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65567 : Lower true (varsX 65567) (graphGoal 65567) 7 := lower_forest (g:=g65567) (i:=0) (hints:=69122918918) (before_sound K8251 V8251) g65567G g65567T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65567 := extendKnown K8251 7 [(65567,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65567 : Known true K65567 := extend_ok (m:=65567) V8251 low65567 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0xfffffffffe7fffe79fefffc7fb7dfdafdf7f0f,0xfffffffffc0421c280c10a03baecb9a7973707),(0xffffffffff99183feff0d97df4f66afef6eef1,0xfffffffffce8982d65f8906c4412e8ee72cad1),(0x3e1e03bf031f6bd57ce4f77e9f3f0,0x237e6b2da01fef15ded4f75c9e1e0),(0xfffffffffffe003dfe3e673f97eb375e7db9f1,0x35f355faf7e619fb3eb371a7d38f0),(0x3ffffc1ffdf7fdeff1fff810b9dbe,0x3fbde7d5f0cfdfced175601089d3a),(0xfffffffffffffffe001f87e71fa3d4f9b5426f,0xfffffffffffdffbffdbfa7ff56ebc4d8a5422d),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(4,9,18482,0,4),(16,34,69645,0,4),(32,24,49159,0,4),(16,2,4141,0,7),(8,5,10290,0,4),(16,3,6188,0,4),(32,8,16407,0,7),(32,4,8219,0,7),(32,20,40971,0,4),(0,32,65567,0,7),(32,12,24595,0,4),(32,9,18454,0,4),(32,6,12313,0,4),(32,5,10266,0,4),(0,8,16439,0,9),(32,10,20501,0,4),(16,6,12329,0,4),(0,1,2110,0,8),(0,4,8251,0,9),(0,36,73755,0,4),(16,10,20517,0,4),(0,40,81943,0,4)]
def g63A : List (List Nat) := [[],[50]]
def g63D5 (j : Nat) : Nat := 0x2010040813040000000000000000000000000000000180017017a0000000000001700000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000083eea580200715905283eea5802007159032a39285862087055032c1b65692a02760c941c33a4e92a02760c94183e2a6865c0700c941c1ee63655c0700c9418bca8697a1c321814183eea58721c3218141c8e6559421c3218141c9a6569221c3218141cb2a4e9221c3218141c9ca569121c3218141c9c6569121c3218141cac6529121c3218141c1b65692201760c841c33a4e92201760c841a1ea8387e01650c841c1be1e92e01650c84191d28597201650c841c1b65c82201650c84191e2a5655c0700c841c1ee61655c0700c841d0de9490590715502192dea564e007155021b2c28164e007155021b2c281642007155021d2959292200715502183bea5862087055021a3328d86208705502183dea5862047055021a3528d862047055021e0d5d5742055418c21978a8091552700c82193c285960c87050650a4d281742055408650a5c28554a007308650a3ca8765a007308640a6c28554a007308640c1be1a9220d751072095aa829220d7510720a5aa88832017510720d1624c905d66310720d0be52945d67218c20b19e85945d67218c20b19285945d67218c20b1a281945d67218c20d19e46915d67218c20b0be91915d67218c20b0b291915d67218c20b1a281915d67218c2081f2a5756127118c20c1e5d4906127118c20a7828597201540c820aac28194a046390420c1be5492a1c6350420c3324c92a1c6350420a0f29d856106350420a1b29d85a086350420a1bea375a086350420a1da9e85a046350420a1d29d85a046350420c2da5f94a046350420b32a888398c7050420d0e6559418c7050420d1a6569218c7050420d1ca569118c7050420d1c6569118c7050420d2c6529118c7050420d2ce929118c7050420c17a61932197510420d1364e922197510420c1be1a922017510420a5aa8c822017510420d1a248905d6631042081faa4985d46310420a1ba88985d46310420d1a248905d46310420a1be9d85a086310420a1b6a175a086310420c5ae63905d43210420c5a260905d43210420d5224c905d4321042095a2a5756003210420a7228d972015408420c7865c91201540842087a6a0905507308420a87a8c966144190020cca24890614419002088fea58518c4190020e13e16639c9410c020e3298e72201410c020e13616639c8410c020e0d5d5742055418810e0e5d574201541881082faa0965d16414810c0f65594219740c810c1b65692219740c810c33a4e92219740c81082faa0965d1640c810a7428d972015408410c7865c922015408410ab16a36518c32084109f0a829690c3208410
def g63D6 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0x520433e523404ed210211f6912017590810cdc483083b0640863da44865d4320423ed22402ea190219f291201750c810a5eca0edb28640843fa62765943204297b283b2ca190211fa90a1b740c810c7d4850dba0640843f66365dd0320421ff30b2ee8190218fb65a03740c810c7cb2d01ba0640847ea40865d0320428fb2a432e81902187e95219740c810c3eca90cba0640862f650865d0320431dd24432e8190218f691219740c81087f4810cba0640863ea40865d0320421fd31b2ae8190210fc98595740c810cf948102ba0640867c640815d0320433e103c02e8190211f691201740c810cf840900ba0640867ca44805d0320423f521c3ec8190214fa901db640c81087f4c4ecb20640843fa6076590320429f5203b2c8190214bc965d1640c810ada48ae8b20640856e24174590320421fd2dc3aa8190211f691e1d540c81087f4c0ecaa0640863d1d881550320431f0ec402a8190214ed97d94620c810d66c20c631064084bbe6154188320429df2eaa0c4190216e491550620c810b74482a831064084faa42869083204359d0c31c8419021bc863a02420c81087fcc2cb388640847ee61809c4320431f6cb400e6108218f965a007308410f623186528842087b1d94320c421043d8aca1906210821dc8630ca700841097b4c6cab2042084fca4286550210431ed2e432a810821ae6922195408410d73c3104aa042086b921882550210433e70fc02a8108219f3872015408410cf843900aa042086f820880550210433e52e402a8108219f1972015408410df049100aa0420853de59549cc210429e92caa4e6108215f09055273084108fbcc2a8398420853de59541cc210429e92caa0e6108215f09055073084109f94850d21842084f9663650c8210427cf30b2064108213e7985503208410af3cbaa819042085b9e59540c821042dc92caa064108217e0905503208410f63b28c619042087b1594630c821042f8b2831864108217c69690c32084108fa48b09394a00849fe615418a50042ce922aa0c528021374916105294010c7b48d0dbac800867ca4680dd64004376102402a9200214f691dd46290010a7d486ea31480084afe615418a40042d6922aa0c5200210fe96a1c52900108fb48d0e294800847ea428714a4004276922c20a5200210fe96a1c32900108fb48d0e194800847ea42870ca400429ed2dba843200215f290dd4219001087fcc2c8398400863dd92811cc200431eac9408e6100219f290a0473080109f3cc2a810840085b92595408420042fc120aa04210021a3b756105218141a5a482c838aa810cb32418690c32086a7328290e0a0ca1935742055408650a79488c63828210517a4c865d4410832d104402ea2084107f985d46310420ae4482e819062104f8241850c821042f852031864108217c29090c3208410 else 0xd43210420eb4482ea19082107535d6630c841083ad2eb4006420841d69756003210420a7d480c7380821067aa48805d03108279f30aa064188415cf97550320c420be248aa819062105f2241540c8310835cf0c40aa810841ae48620554084209f348102aa0421067ae1f80550210837c103c02a8108419eb872015408420cf443900aa042106f820480550210833d52e402a8108419e9972015408420df048900aa04210579245549cc21082bd120aa4e6108411ef985507308420af248aa8398421057a241541cc210829df2eaa4c6108416e4915526308420b74482a931842104bbe615418c210829df2eaa0c6108416e4915506308420b74482a831842107b118e510c4210824ff30aa0c7280411ed989cb41940208f74c4e4a0ca01067a9c88050650082ec922aa043280419ea92a037590020a7d486ea31c80104afe615418e40082bd521ba865200410fd9818e7190020b5b488c720c801068fe5985106400834792cc288320041b2c926144190020d9c4830a20c801068f616631064008257b303188320041a3d8518c4190020d96c286420c8010579a477508640082bd521ba843200417a491550219002095fcc2a831880104f3e61540c830082f9120aa064180413ce980c9510c020de419100a88601073398e72d043008279b301968218041cce639ca410c020cb7c2ce4a08601073398e725043008279d301928218041b4f850c9410c020cf539100a0860106f20c880504300832db0b3908218041cce639c8410c020da6c286420860107e255032100300829f32c410e0aa621ae8822015498b10d7549100aa4c58863e658805d052c431f32c402e8196210fd96e1d540cb1087f4c6ecaa0658863edd88055032c429df2eaa4c4196216e890552620cb10c7ccb501388658847e241849cb650433e523404ecaa0214de932087655010a7b489043b2a80853ea40821d9540429ed25408ecaa0211fa90a187255010af94810438aa80857ca44821c154042be525408e0aa021af0812015498810a7a48aa939cc40853e241549ce620421fd31b2ae8310212fa90a195418810c5e432e8aa0c40866d5d08155062043372e8402a8310210fe9821d5418810a6f4990eaa0c40870f5d574550620435c90440aa831021a75752055418810d5aba102aa0c4086bc20780550620435d104402a831021af0812015418810d3cba900aa0c4086ae5d080550620429e922aa4e6310214f89055273188108fd4810cba0a408537a4c865d0520431bd26432e8290218ee922197414810c7b4890cba0a40843fa40865d0520431f520432e8290219f2902057414810cf8c8102ba0a40867c207805d0520423ed22402e8290219f0812017414810cf948900ba0a40847ea4387d90520421fd313b2c8290214bc965d16414810ada48ae8b20a40856e24174590) else (if j<3 then 0xae1c80550320833d10e402a819041bc883201540c820cf54b900aa0641067a65c805503208379126402a8190413e890612710c820af448309388641047be61549c432082bd120aa4e219041ae882201549842087fcc2a939cc21053e241549ce610825df30aa065308414ef975503298420b74482a8194c21061f61d8518e510830ff2b438c6a884187e876146354420af549106382a21071e654631c151083b9106190e0a884187d87a1463d0420c3ec3b0a31e821068f6158418f410834db0b410c7a08414bd9418e70d0420cf549501bac821053ea437598e410830fd0ec28c7208410fd98dd46390420a7d486ea31c821069b6168218e410834ed0b408c720841a7585a046390420d5aca50231c821057aa43750ca410822f92ec28c6a084197b75a006350420c3fcad0e31a821061f2568718d410831d925438c6a08418f890a1c6350420a3f4bd0a31a821061fa1e8518d410828f92ec28c6a084187e876146350420a3fcc6ea31a821051f6637518d4108347b0ac20c6a08418ee87a086350420d36c2d0431a821071bdd68218d410834ed0b408c6a0841a7585a046350420d5ac250231a821063da5e8118d4108356f29408c6a084187f75a006350420c7d43d0031a821071edd68018d4108339d0f31864a0841d4f7598c3250420eb5bad00192821057a25d800c941083ad6eac0064a08414f69118c7050420a7d480c6382821057aa4b851c141082bd524418e0a0841cd88398c7050420abcca8c6382821057ca44631c1410829f530318e0a0841c7a9518c7050420e3cca8c6382821072e650631c1410839d524318e0a0841cf29118c7050420e6d31ca6382821077220c321c141083b94c6190e0a08419ea922017510420a3f49f0cba88210557a4c865d4410830fd30432ea2084147e932197510420e2f4990cba8821071764c865d4410838dd24432ea2084196f862097510420ab749904ba8821061fe18805d441082add24402ea2084196c822017510420cbdc3100ba8821065e20c805d441083ad524402ea208414f8905d66310420c3fcc2eb318821061f2617598c410838d924bacc620841c7b905d66310420e3c482eb318821045fe5d8518c410822ff30ba8c62084197975a006310420c3f4ab0e318821061f6558718c410828fb2f428c62084187d87a146310420a3fcbb0a318821061f61d8518c410821ff30ba8c6208414f8905d46310420a3fcc2ea318821061fe617518c410828fb30ba8c62084187c985d46310420e36492ea318821071ee417518c410838f120ba8c6208418ed87a086310420d36c2d04318821071b5d68218c410830faeb400c6208418f987a006310420e3cbad00318821057a241750c8410832df30ba8642084196c985d43210420e37cb2ea190821071b259750c841083a9926ba86420841d6b905 else 0xaa14fa931887050550a7d4b06438282a853e258321c1415439d0c4190e0a0aa10fd972183210550cdb408e2382a92076ca04711c1549021fd23404ec294818bd962057414a40a3ecad0d388652043f663659c43290237f30aa4e2194810fc9061c5298640e6739ce4194c32054fa4c825d441902a7d20412ea20c8153e922017510640c9e41100ba8832064fe61751884190327aeb400a420c8193f985d43210640c9e4c2ea190832074b249750c84190327aeb4006420c814f691d967308640ada48aa9398432043f663651cc219029ed23b28e610c815b4915507308640c7db2d00398432063e596801cc21903372a9400e610c816e691d943208640bd248aa8190432053da47659c021902b6922aa4e010c8133c91610529424099ecc0a420ca1205cd24554086509021f92cc386528a818ed871883294540add4810eaa064205ce241755503210371906412a819081b3954a003294040a7b48f0c38aa99053e658831c154c829f32c408e0aa641ad8832015498f20d6d49900aa4c79063da448755261c835e102402a930e41af2912015498720a7d486eb31c839051fa4f865d441c830ff0c41aea20e4156e9220d7510720cbc41900ba8839070f24d7559041c829f120bacc620e4187f985d66310720c3e4c2eb318839071724d7598c41c838f120bacc620e410fd96e1d540c72087f4c6ecaa0639063ddd88155031c831f6ec402a818e414df97552630c720b6a48aa931863905b62415498c31c825e930aa4c218e414f797552610c720b78482a9308639043fa4787597640821f930b2ce3b20414f49159671d9020a7b48f0c38aa810537a4c861c5540829ed22430e2aa0415ea9220c7055020af549d04382a81057aa46821c154082bd524408e0aa041ae8822015498c2087fcc2a938cc61053d245549c6630829f120aa4e331841a3f84a117518c20b3bc8b08ba8c61059d245845d463082cf120c22ea31841a7781a057518c20b1fca302ba8c61058f251815d463082cf120c0aea31841c3f945d57418c20e1e4a2eaba0c61049f654815d0630830faea40ae83184187d952057418c20c3ec3aeb2a0c61058fe5175950630821fd23c3aa8318412f49161d5418c2087f4c10eaa0c61061fe1d755506308359906412a831841ae8822015418c20d3cba900aa0c61071be51759c8630838dd28bace431841c6d945d67218c20e364a2eb390c61071be45759c8630838dd22bace431841c6d915d67218c20e3648aeb390c61071de45759c4630838e922bace23184127f956127118c20c3ebab09388c6104be241849c4630829ed23c2ce2318414f691e127118c20a3fcab09388c61053e241849c4630821ff30aa4e2318410fc985527118c20a7c482a9388c6106b324e81d90320823dd23c3aa819041acc8620d540c820cf5c3f00aa0641067)) else (if j<6 then (if j<5 then 0xb286420e1f21c80594321074d904402ca19083a3d65613700c841d36b2d05b806420d3e65b709c0321078f2cbb84e01908387f98596700c841c3e4c2cb3806420f1b249659c0321061fb2d404e01908387d65a02700c84193e4c2cab806420e8f597845c0321074eaca40ae01908327f96614700c84193fcc2ca3806420e9b596821c0321063f730b80e0190838f9865c0700c841e3cb2ae03806420d3ea43751ca601065f521438a53008367a90dd4529804197d4850e194c020cbea40870ca60107998e639065300836f0916003298041d1fca900b22a810d79a48831c55408796ac9c00e2aa0435e692e007155021e5ab210038aa810d79a48801c5540869f521bb6e0aa0438ef76a0b7055021c7bbb503b82a810e3da1871dc1540873cd0438ee0aa0438f6861c47055021a7d4870c382a810d3724d861c1540869bd26430e0aa0434fa902187055021c76c3104382a810e3d618811c1540873c904408e0aa043ae4822055498c2197b48102aa4c610d3d245549c2630869f120aa4e1318430fe90e1d5418c2197c4830eaa0c610c3fa6087550630869f52043aa831843c3d755d15418c21d6641904aa0c610eb920881550630874eaea40aa831843ab5742055418c2197b48102aa0c610c3f65c80550630861f930aa4e0318434f4915527018c21a7c482cb3848610eb3a4c80590320863dd21c3aa8190432ee90e19540c821d67c3106aa06410eb321883550320873cf0e40aa8190439e487205540c821de241902aa06410ed95d481550320877892640aa8190433e690205540c821a77cb2a93806410d79245549c032087e8b2a194a2188437c6900ca510c421cf339102aa6c010e7a9c880553600863e930aa4e3b00435f09055271d8021d7241102aa4c010e3d20670552600861ff30aa4e7300434f4915527398021977cc2a8194c010db9245540ca600870fb2c40ae8294a187d76205540ca50b6748cc721065286b398e81908329422ff30aa4e2194a12fa90e10329865097a48b08194c3284dea43840ca519430fb0cba06528ca193f9761052d065087ecbf0c196832843fe5d860cb419429db2f31065a0ca153d9414a70d065097a48b0c194832843fa5f860c9419421f92ec3064a0ca12f4916183250650a774bcc4192832854f650521c1419429f527310e0a0ca1ce8829887050650a7dcb064382832853e658321c1419439d4c4190e0a0ca10fd97e18321065087fcbb0c190832853b65e620c841942a7920ba2a810ca1574915527308650aba48aa8398432863e592801cc219432f2a9400e610ca1764915503208650b6748cc6190432853ea407398421942af52039ca210ca1f44329443108650aba48aa9380432843fa44865d0325421fd2c40ae8192a10fc97610321855097a48b08190c2a843f65c860cb415421fd2e43064a0 else 0x22b2ce3b00650fc9859271d8032a7a48ac938ec0194be24184987600cb59906412a9300652fa90205549803287fcc2a938cc01953d245549c6600caa7b2b40ee8b0065577956107158032abaca90838ac01961f5d481590600cb0ff0eb2aa8300654f4915967118032a7a48ac9388c01961f5d584984600cb0fb2a402ec194a317f985d7740ca518bfcc2ebb806528d3e241649c0329461fb2fc2065304a30ff97610329825197c48308194c128e1f656809d8325461fd2d404e0192a32fa90a1c321815197d4810e190c0a8f331cc720c860546dd525c0064302a32fa90a003218151a5f4870cba0a5a0e2fe18805d052d061fb2d404e0196831fb985c0700cb41c5fcbb08294c1a0e2f25d8414a60d0757720c20a530683ab890610529834197d4850e194c1a0cbea40870ca60d07998e639065306831f691a02700ca418fdcc2e03806520eb3a40835d4625075992041aea3128387d95a02760c941c77495013b064a0e9bd9682dc0325069f52db84e019283c7b65dc2700c94187f4b50138064a0e1fd96809c0325063ed23404e019283a7765205700c94193e4b30a38064a0e9bd96821c0325063f730b80e0192834f8965c0700c941c7d432e038064a0f1ed95701c03250747eeac20a4302832fa90a1c321814197d4810e190c0a0f331cc720c860506dd525c0064302832fa90a003218141b3dcab00190c0a0d9e654800c860506dd52440064302832fa93a0b751814197d49904ba8c0a0dbaa4b751c8605069f52e418e4302836799520c7218141b7948906390c0a0dbaa48731c860506dd52439ca4302836ea92e1c3218141c7dc3d0e190c0a0cbea5e870c860506cf72ac3864302836f09161c3218141c7cc390e190c0a0d9e654870c860506dd52443864302836f29121c3218141c7d4b90e190c0a0e9ea54870c8605074f32a4386430283ab99421c3218141d754910e190c0a0ebca44870c8605065f531ba864302832f998dd43218141b75496ea190c0a0cbee61750c8605065f130ba864302836e8925d43218141e75438e4190c0a0f3a61c720c860507d95263906430283ec8731c83218141a6f49904382ca20c9fa42831c9651068fd2e418e4b288347e97e007259441b3749700392ca20c9fa4e801c9651064fd21400e4b288347e972007259441b2f49900392ca20d9ba48801c9651064fd27416e0b288327e93a087059441b2f49904382ca20d1fa4c721c1651078dd04390e0b28834de932017614841a7749100bb0a420e37a4c805d8521071dd24402ec29083a6e922016514841c3eca900bb06420e3ba48805d8321068fd21c3aca1908387e9821d650c841a3f4810eb286420e9be1c8259432106cdd20412ca1908347e97e01650c841a3ecbf00b286420e1fe1f8059432106cdd25c02ca1908347e97201650c841a3ecb900) else (if j<7 then 0x2d0b341802f0aec36c2d05f4acc81c2d05045045f45f45f42a42d02d036c36c2a42a42a42a42d02d02d02d0a982a42a4a502f0a1c2d016036c89836c2a49fc2a42d02a436c2a42d02642a42d02d09c85a02a45a09a89a82a42a42a49a89342a42d02d036c9742f03e02f00c42d02d02a42a42a42d02d02d02a42a42d02a42a42d09542a45a093436c9142a42a436c2a42a42d02a42a46d82642a42a42d02a42a42a42a42d02a42a42642642a42a42842a42a42a42a42a42a42d02d02d047c36c2a42d02d02a42a42d02d02a42a42d02a436c2d02d02a42d02d036c2a42a42a42a42a42842a42842a42a42a42d08cc3e08982d08982d028485081c2a42d02a42a42a436c36c2d02a42a42a42d02a47fc5f42d02a42d02d02a42a42a42a42a436c2f07c87945a02a42a45f42f02a476036c36c2f02d07602a42a42d02a472c6f82d02a42d02d02d02f02d01802a42d036c2a46d82a42a42d036c2d02d02a45042d02a42d02d02a42a45042a42d02a46902f06486142d02a42d02a42d02a458036c2d036c2a42d02d036c2d02a42a42a42a45f43e05f436c2f02a45c036c36c36c36c5a05805382d02d05042a44e44b047c4342a42a42642a42a42642a42a44002d02a42d02d02a42a42a42a42a43e02a42a43e02a42a42a42d02a42a43c028438c2a436c2d036c2f02d02a42d036c2f02d036c3242d02d02f02f02d02d02642a42a42d02b02a42842642301801e81b41801801601400e40c407c0340000016b594a047018554e5aca4e2308c0aa53da4a71184605529ed22414e2302a98fb80a007159052a6e49b0038ac829537a4c801c56414a9dd24400e2b20a58f9802007159052c7b408e3b82c82953ea4071dc16414b1ed02388e0b20a54de932047059052a7d48102382c82953ea43859c26190a9f52041ce130c854f8905d5709864287f48f0eb2ec81943f261659c7640ca9e922b2ce3b20658fb80a007159032a3fcab0038ac81951f654801c5640ca9dd24400e2b20658f9802007159032c7b408e3b82c81953ea4071dc1640cb1ed02388e0b206547d952047059032a7d48102382c81961f654805da540ca1fd2140eecaa06587d95a03765503287f48d01bb2a81953da47861c5540ca9ed22430e2aa0654fa902187155032ce64190438aa81953ea4376dc1540cb1deed416e0aa0654fa90e187055032a7a48b0c382a81953ea40861c1540cb1db0c410e0aa0659cc832087055032ae649b0b38c8419579245659c6420cab9d27404e3210659ce93a02719083287f4870eaa4c2196b320c82552610ca1fb2e402a93086547d95e127098432a7d48709384c21943fe61549c2610ca1f930aa4e1308654f8905527098432a7c482e8b84c21969d59481550610ca1fd23c3acbb006547f9759554d8032af4482a9396c01943f261659c7600ca9e9 else (if j<8 then 0x6401002200bd705d702020141020330400810101805002000807804148601002040805002102001040000410160081e18080a040244c000602020001e008606802100800002181a0584058021018080400b46181a05802181a0ddc00840100391860124613dc0e4602845482d1802148e0edc082a08000201618100104b18204306020161706082000040600a100a0105a1a4c1003930407820400201060000801060000210000b8604040282080202800080602000144e081e050407802100a00018181000840502938202b061004080800814180400840082618200160810081805850181001060102010020104918391839180ae905225460d46020101ccc00002180a00042f02f02a50d42a54754405f42a50d42a50d42a50d50d50d42a42a50d50d42a42a42a42a42a50d42a50d42a50d436c2a436c2a436d0d414140c2a42a50d43e10d53d889836c2a436c36c2a50d42d02a436d0d42a50d42a53902a45042a50d50d535d0d42a50d45f42a436c36d33d33c2a4bd10d50d4b9c36c2a42a436c36c2a50d436c36d0d50d53082a50d42a42a42a42a42a42a42a42a50d50d53082d02a42a52d43e10d50d45f42a42f12a0504fd0fd10d52582a42a42a436c2f10d489836c2f093493436c2a42a42d02d12382a42d036c36c2a42f09349342a493436c9342d11f02f11bc2d119c2a42d036c2a42f036c2a42a436c89917c2a50d50d50d42a436d0d42a50d42a49fc2a42a50d515c2a51290f42a43e10d42a50a10802d036c2a42d03e036cfd10245a02a436c36c2a42a42a42a42d02f02d0ff036cfd0fd0fd036cf9c2a42a42d02d02a42d02d0f6893436c2a41802a4f342a42a42a42a436c2a436c2f0b7c2a42d02642d04002a42a42a42d05f42a42a42a45042f02f02a436c2a4ed82a436ccc836c2a436c2f01802f02f0180ea4e482a42a42d06d8e142a42a42d02a42f036c2a436c2a436c2842d0580de02a42a42d06d82d02a42a42a436c2a42d02d02d03e036c36c2a42d02a42d036c2a42d036cdac2a436c2a45042f02642a46d8d6436c2a42a42f02d02a42d02a42a42f036c2d02d02d02a42a42a42a42a4d308982a42a42a42642a42a42a42a42f02a42a42a42a42d036c5042a45042a42f02a436c2a42a436c36c2a42a4ce82f050436c2a42a42d02a42d02d02a42a42a436c2a42a42a42a42a42a42d02a42a42a436c2f02a42a42a436c2a42a42a42d02d036c1402d02a42a42a42a42a42a4cc82d036c36c36c36c6d836c6d83e02d02a42d0c8036c36c2f05f42f036cbd02d02d0c4c2a42a481c2a481c2a481c2a4c042d02f0c0436c2d05f42a436c2a42d02a436c28436c2a42a436c36c2a42642642a42a42a42a42d02a42a42a436c2a46d836cbd02a4b9cb7c2a4aec50481c2a42a42a42a436c2d02a40c42d02d02a49342d02f01802d else 0x28161646c30400b0c10080404a301e010609804179c081807840100010040984020000507770201003c1860130613060e120f640805a18409e4c1026082a0985a18202f))))
def g63H6 (j : Nat) : Nat := 0x51704300023398d8000006b1db0000582800527800686adb4833a18001da80070139780000000000000025c8000006dc00000000000072d8000000004d66cb800627000000000740000798eca000726840f1200000000069280035d0d901300041a70c00000000000000000079d8000000001851c88000002df80048ce720003a9000000000000000000493a9e00060900000018e4140004328005ab8000077ae78f00010580000000004d76ed067a4ccb7b311fc1e8002308000005a46d826c29b00019a80000028e826000156d9f000000000280c250dba8380021c80032b0006634962020ca8000b200000018780000000069c00042a800681800000384b1d00061580000000000002a4a380039100000000000000000000000058d74ddb15a320a0004f2890d880000e9800000000622a0b80000050f8006a80000000000000005900004a8e948000000000005215002a04190000000007a08d32ad2aefcc02580000000068a80050880005d8150005ac11680000042254c80009b8000006840918000002ac8007df00000035e22f409800000000000299e298000002afd9800b4ea80000000010850a080200221d0c13806318401008a2
def g63D7 (j : Nat) : Nat := (if j<10 then (if j<5 then (if j<2 then (if j<1 then 0x8805d4410831fe197510420c7c865d4410835b2097510420d7b805d4410835e2017510420c7d7598c410823f61c6310420c7d7518c410835b5d432104209f8805d031083735d0320c420ecf640c831082bb20d65084209ef8755021082bbe195408420be48155021082fa20154084209ee811cc21083b398e5308420ecc630c4210827ba0672940209fa80dd640082af2056490020a7d8518e40082cf61441900208fd8718c40082af61063100209ed870c840082f3a04320c020fc832100300823fa047259710af88055262c423fe197414b10c7d655d052c427e2017414b10c7d659c452c423fe19750cb109f8805d432c423fe19740cb109f8805d032c433b98a710cb109fa809c432c423fe197508710af6811d6608423fa1c52982108fd869ca508429f61852942109f6811cc20842bb6183208210df2719c3650431f61f65994108fe87d95640427ea027655010cf6811d9540437c1c770550109f6811c1540437c1c47055010df2811c1540423fe1d5498810af48155262042be2015498810df2719c0620423fe1d5418810af48155062042be20154188108fc865d0520427d20574148109f8805d0520427ea0276908108fe809da420423fa1b75908109f681dd6420427ea0375908108fe809d8320425f614760c8109bd841d8320423fa04760c8108fc865d4320427d205750c8109f8805d4320423fa1b740c8109fa80dd0320423f219740c8109f4815d0320427e201740c810ecc6318832042bba1a420c810ecc6390832042faa02420c8109fa809c4320427d61c63c84109fa801cc21043b318c3208410fc4320c4210437a0ca7008410bf0805d0210427de1d5408410af78655021042bd2195408410bf08055021042fca006308410bf28090c21042f96166208410be5850c821043f118c3208410fc6430c821042fce197008410b748155250042dd20554140108fe86dd6400427da0775900109fa80dd640042ed20554900109f681dd0200425f61473080109f6811cc20043795d421080108fb875806090b339ce72d90328bf87590640ca3de1d61184328fb87580600cb4ddd35158251a3f845c3655071bdd67518941acc835d462506ab6107518941a6f855c0625069b2157018941aaf845c062506b320d7018941ab9849d460506ae6105218141cad641c9540872d5907155021cd6739c463086b361a430c8218fb8758060086ab2097159350c3f7559141d432b5907250750cb9641c141d430f5d56410750c6d76948219423b2097418550cf2611c1411421fe1d6519640c3d7559041c827aa027210720cea729c3640822fe1d6419020c6d759c863082b361a430c8208f78758461083335d8320c420a6d8518c210833398e720c020c6f759d462442b320d751891087f87594650433a98a70908108bd841d8320433998a7108010 else 0x15d8529425f2057414a5097d849c4529423fa077690a508fe81dd8329423f205760ca509fa80dd0329431f5d9540ca50aee8198832943b398e420ca5097d849ca519429f61832946508fd8798b419425f61c52d0650b3d8414b419425fa1c52906508fe8798941943371ce625065097e8714941942cf6105250650d5c73149419433e9887050650d78521c1419423f61e621065097d87148419423f61e63c8650d3d7455021942dd20554086509fa801cc21943b398c32086508fc815d0625423fa0476909508fe869c6425432fd9271909508fe811d8325423f219740c9508fe869c4325433b18a710c950af681908615433e18870505508fc865d021542bda077498450cf6611c1411423fa047259640db871dc1549036e1c470552408fe819d8529023fa027614a409bc815d0529026fa077590a408fe819d8329026fa07740ca40bae8190832902bea0365986408fd8714a619023fa027614640d3c825d4419034f20175106409bd87d9441902eea0365106409bd87194419034f5d465106409bd87188419034f5d462106409bd87148419034f5d45210640d3d750c8419023fa027608640af681d9421902ed20554086409fa801cc21903e390c32086409bc815d250902cf2055494240b3d8414a50902cf61051942409bc815d050902cf20554142409bd8710450902cf61441142408fe819cb655031fd967114940cec629c4525023fa04760c9408fc865d4325023fa1a710c940cec629c432502bda0475185408fe87148615023f2197508540a7d8614a50102cf61052940408fe811cd65c823fa077655320cbd641c554c823f2057498f20af88055263c823fa077690f208fd869c643c832f5927190f208ff865d443c823f21d5498720af48155261c82be2015498720cfa631c151c823f61b75907209fa80dd641c831fdd66350720cfa631c141c823fe1975107209f8805d441c831fe197510720d78805d441c832f5d56410720c7d7598c41c823fe19750c7208ff865d031c827e201740c7208fe811cd650823fe1d65d90208fe81dd9540823fa0476550209ee811c9540837a1c87055020dea821c1540823f2057498c20af880552630831f9d67418c20c7d755d0630823f2057418c208ff8755063082be2015418c20c7e759c4630831f5d67118c20ade8198e530823fa077690c208fe811da43082bba07640c820aec81590320827be1d540c820be88055032082f3a06430c8208ff8755261082bb2095498420af880552610823fa1c63544209ee870c9510833e98c7054420cf8631c1510837a0c870544208fd8718f41082af61063d04209ed870cb410827ea037590420af68118e410831fdd663504208fe8718d410831fdd46350420af68118d410827ba1c3250420d6f750c9410833e98c7050420cf8631c1410837a0c870504209f) else (if j<3 then 0x5240043ed2055490010fb880552400433fdd46290010ebd5418a400427fa1c5290010afe8614a40042ef6105290010bbd8590a40043afd9642900109fe870ca40042bfa183290010df6529c6400437d14a7190010df4329c6400437ddd42190010fb554086400433fd977408010afc8655020042fd2055408010bf880550200433fd927308010cfd649cc200427fa187308010cff651cc200433f59473080109fd841cc200433fd907308010cfd641cc200427fa047308010eef650c820043bb5943208010eef640c820043bb5903208010bee810c820043bbd942108010fe65108420043f9d942108010fe554084200423fa027118954cf671187605533d9c461181548fe819c8605523fa0071590528fe811c16414abda0774984528fc805d26114abda077098452afa80dd26014a3f2057498052afa80dc66014a3fa0473596428fe811c16590abba0b6598642abf845c26190abb20970986428fd879876090b2f5d261d8242cee729876090a3fa0673982428fe811c1650ca3fe1d65d90328fe809c7640ca3fa0071590328fe811c1640ca3f20176950328fe81dd9540ca3fa0376550328fe811d9540cb731cc72550329ee811c9540ca7be1d65908329ee809c6420cb7390e70908328fc805d2610ca3fe1d5498432aec82552610cabb20970984328ff87597600cb3b9ca61d80328fc815d2600ca3f61e6418032c7d75590600cb1f5d661180328ff87584600ca3f2017498a518fc805da429463f201760ca51ece63908329463fa02760c951cbf865d052d063f201760cb418fe8714a60d06af61052983418fe809d8529063fa02760ca41a7e809cb65506bba027518941aec835d462506bb2017518941c7f659c0525073718e70149418fe809d8325071fd96700c9418fe8714860506af6105218141afa8014860506bea003218141afa82dd460506be2097518141afa839c860506bea0c7218141afa87148605079edd45218141afa870c860506be21c3218141ee8720c8605069fa0c7259441a7e801c9651069fa0b7059441a7e821c1651071f1c870594418fc805d8521069f2016514841c7d659c0521063f201760c841c7f87594321071f21d650c841e6c82594321071f596700c841afa80dd6601063fa1c5298041afa800ca601063fa037655021abc8059154087791c871550219f6801c554086bd2055498c218fc805d0630863fe1d5418c21af481550630863f2017690c219f681dd6430867b201750c821bcc8359432086bb201640c8219ef8755032086bbe19540c821bcc8355032086f9205540c821f8d7490c32086f3a02430c821fc6439c432087f1a04320c421bce800c831087f10ca510c4218ff87597600863fe1d64d8021af48155260087b390c3298021ecc320c6600865fa0472552508fc815d2629425fe117614a5097c8 else (if j<4 then 0x520437e20174148109ff87d90520433f9db64148109ff87590520433f9d96414810b7f85590520436f5d164148109fe86dd6420427f21975908109fc805d6420433f9db6590810cfc76d96420433fd967390810cfd659ce420433f5d66390810cfe7618e420433f5d46390810cfe7694e420433f5da5390810cff659c2420437ed967090810df8639c2420437e94e70908109fd849d8320437ea02760c8109fd841d8320427fa1b750c810aff865d432042bf219750c810bf4815d432042fe201750c8109fc865d4320427f201750c8109fd87d94320433f9db650c810cfc76d94320427fe1d650c810cfe76594320433f1d9650c8109fe86dd0320433fd97740c810cfd65dd032042bfe19740c810afc865d032042fd205740c810bf8805d0320433fe19740c8109fc865d0320433f219740c810cff655d0320433f595740c810df4815d0320437ee01740c8109fc805d0320437e201740c8109ff87d90320433f9db640c810cfc76d90320427fe1d640c810cfe76590320433f1d9640c810dbd74590320427fe1d540c810aff8655032042bf219540c810cfc7655032042fd205540c810bf88055032043bbd94620c810eed6518832042fb610620c810eef6418832043bb590620c810fcc6318832043bb550620c810bee8690832043bbd96420c810eed6590832043f318e420c810bfa809c4320433f61a710c810cff659c4320433f596710c8109fe809c4320437ea02710c810df9809c4320433fd96700c810cfd659c0320433fd92700c810cfd649c032042bfa0e6294410e7d8518a51042bfa0c6294410afc860ca51043bb1883294410df7659cf21043bdd9463c8410cff651cc210433f5947308410cfd7598c210433f5d46308410eef650c821043bb5943208410fcc630c8210437d1ce5108410ef66394421043bd18e5108410fe432944210437d5d43108410ef7650c421043bd5943108410df8639c021042fd6136508410fe682d9421043bdd976408410bf78559021043bdd956408410df787550210437d21d5408410ef78655021042fda195408410bf48655021043bd2195408410fe48255021043fce015408410bf48055021043fc2015408410df7659cc210437d5967308410df7649cc210437d5927308410df5549cc210437dd947308410df5651cc210437dd907308410df5641cc210437d5507308410bf58598c21043bdd966308410bf58518c21043bdd946308410ef56518c21042fd6106308410bf68690c21042fd6164308410fe76494821043f95925208410fe7650c821043f95943208410fe7640c821043f95903208410fe5540c8210427f6127294010e7d5418a50042df6105294010b7e8114a50042bfa1a4294010bfa8090a500439f18a5194010f765108650043dd5502194010f7481550500437de127114010ebc865 else 0x839f18e5194020f6c32946500837b9cb4194020dee72906500837b9c94194020bf880506500837b9c84194020f6d5408650083db94421940209fe81dd640082ef2055490020cff7518e400833f5d46390020ebe5418e40083af5506390020afe8118e400837bdd43290020ded750ca40083eb9503290020fad540ca40082fba043290020cfe639c6400833f18e7190020dec329c640083af98e4190020ebc6390640083eb0ca4190020bbd8510640083af98c4190020ebc6310640083eb0c84190020def7508640083eb5502190020fac82550400833f5d46310020ebd5418c400837b5d43210020fad540c840082fe201540c020fce540c830083f3550320c020fcc3294430083f30c9510c020bf880544300837b9cb410c020fcc32d04300837b9ca410c020fcc3290430082dfe15410c020dee7250430083f30c9410c020bf88050430082df614410c020dee7210430083f30c8410c020fb95410030082bfa0b7655310cfe82dd954c433f20b7655310cff761c954c437e1c87055310dfa821c154c437e2087055310cfc8755262c43bb2095498b10ef88055262c433fe197414b10df8805d052c433fe19740cb10cfd655d032c437e201740cb109ff8755032c42bfe19540cb10cff7655032c42fe201540cb10eed5498832c433f61a710cb10cfd659c432c437ea02710cb10aff860ca51c43bb9883294710aff865d432842fd205750ca10cfd659c0328433fdd47298210afe8714a60843bddd42198210bfa800ca508433f5947308210eed650c8208427f61272d9410afe82d9764042bfa0b6559010cff651c964042bfa0b7655010df6811d954042bfa087655010ef6811d9540433fa087655010cfc821d9540433fdd87255010cfc761c9540427fa187255010df4721c5540437d2087155010df4801c554042fda047055010df4711c1540437da047055010df8721c154043fca047055010dfa821c1540437e2087055010cff659ce620433fe1d5498810ef48155262043be2015498810cfd549ce620439f5d76518810afd84d9462043bba0b6518810cff655d062043af5d36418810aff85590620427fe1d5418810afe8655062042bf2195418810dbd7455062042fd2055418810bf880550620433fd967318810cfd659cc620433fd927318810cfd649cc62042bf6166318810cfd7598c620433f5d46318810cfd7418c620437d5d27118810ef7649c462043bd5927118810aff845d462042bfe157418810cfd755d062042bfe1d5418810cff8755062042bf61d5418810cfc87550620439f5d55418810ebd7455062043bb2095418810ef48155062043bee015418810afc8055062043be2015418810cfd549cc620427f6127614810cfd849d8520433fe1974148109fc865d0520433f2197414810df4815d0520437ee0174148109fc805d0))) else (if j<7 then (if j<6 then 0x3bb5503298420aff84594610827fe1d5418420bf48155061082fe20154184209fc805d2510833f5d26394420afe8198e510833fa1c6394420cfd8718e510839f6146394420cfd7418e51082bfa046394420f6d850ca510837b5d03294420fce430ca51082fba043294420afe8398651083bb0ca6194420cff649c2510833f18e7094420dec329c2510827fa1c6354420cfe8718d510839f6146354420cfc631c1510837b0c87054420df8831c1510837e18c70544209ff8759741082fd20565d0420cfd7598f410827f61c63d0420b7d8518f41082ef61063d0420bfa8018f410833f61c63d0420e7e8518f410839f61463d0420cfd7518f41083af61063d0420eee8218f41082bfa0063d0420efa8018f41083b798e53d0420ded750cb41083f398c32d0420fea800cb41083fa60032d0420cfe639c3410833f18e70d0420dec329c3410827fa037590420cff7598e41082df6146390420bf68118e41082fea006390420cfe8718e410839fa146390420e7d8518e410833fdd46390420eee8218e41083bda046390420afe8018e41083bea006390420ede6394e410837bdd43290420fce630ca41083faa003290420fe9800ca410827f21d6550420d7f7598d410833fdd663504209fe8718d41082df6146350420d7f7518d41082fda046350420bfa8018d410833fa1c6350420e7e8518d410839f6146350420cff7518d41083af6106350420eee8218d41083bda046350420afe8018d41083bea006350420ede6394d410837bdd43250420fce630c941083faa003250420fe9800c9410833f98c7050420cfc631c1410837b0c87050420dfb851c1410837ed947050420df9651c1410837e20c7050420dfa631c1410837e18c7050420dfa531c1410827f2017510420d7f865d4410835f2197510420d7c835d4410835f20175104209ff8759441082efe116510420bf481594410835f5d66310420cfd7598c410827f61c6310420b7d8518c410835f5d46310420bfa8018c410833f61c6310420e7e8518c410839f6146310420cfd7518c41083bba086310420afe8018c41083bea006310420ede6394c410837b5d43210420fce630c841083faa003210420fe9800c8410833f98e7010420cfc639c0410837b0ca70104209ff8755031082fd205540c420bf88055031083f3550320c420fcc3294431082fbe116508420bec81594210837be1d5408420dec8755021083bbe195408420eec8655021083f92055408420feb8055021082fb2015408420fe880550210837b5527308420ded541cc21083bb5526308420eed5418c21082fb6164308420dec7394421083bb98e5108420eec6394421082fb6143108420fe6510c421082bfa076494020b7c81552500839f5506394020afe8118e50083db5503294020bee810ca50082df6125194020e7f6494650 else 0xf5d5540c840fac82550321033f596700c840dbd549c032103cf5503294040bfa800ca50102bfa0f7655320afe81dd954c833fa0f7655320cfc83dd954c833fa077655320cfc81dd954c833fdd87355320cff761c554c833fe187155320df8731c154c837e1c47055320dfa831c154c837e20c7055320dfa811c154c837e2047055320cfc8755263c83b720d5498f20afc8155263c83be2015498f20cfd869c643c833f21d5498720ef48155261c83be2015498720afd851ce61c833fdd47398720afd8590e61c833f5d26394720cfd7598f41c833f5da53d0720cff7598e41c833fdd66350720cff7694d41c837e94c7050720d7c835d441c833f5d66310720cfd7694c41c827fe1d540c720aff8655031c833fdd9540c720bf48155031c82fe201540c720edd5498c31c833f5d6610c720ef78598431c83bd552610c720cff7694431c83b798e510c720ef66194431c827fa077459420afc81597640833f59671d9020cff859c7640833f61671d9020cfe839c7640833f20e71d9020cff851c5640833f6147159020afe83dd954082bfa077655020afe831d954083bba087655020afe811d9540833f1d87355020dec731c9540833fdd87155020cfc761c5540837b1c87155020cff861c5540833f2187155020dec821c5540827fa007155020df871dc154082fba087055020dec721c1540837ba0870550209fe811c1540837e1cc7055020fea821c1540837e1c47055020dfa831c1540837e20c7055020dfa811c1540837e2047055020cff8755263083bb2095498c20afc8155263083be2015498c20cfd549c6630827f2057518c20d7f845d4630835f2117518c20d7f815d4630835f2057518c209fc815d0630827fe1d5418c20bf88055063082bfe117518c20afc815d4630839fe117518c20e7e845d4630839f6117518c20e7c845d4630839fe057518c20e7e815d4630839f6057518c20e7c815d463082bf6167418c20aff855d0630833f5d57418c20afc815d063082bf61e5418c20e7d7595063082bfa025418c20aff87550630833fe1d5418c20afd87550630833f21d5418c20e7d7555063083bb2095418c20afc8155063083bee015418c20afc8055063083be2015418c20afd859c4630833f5d67118c20afd849c4630833f5d27118c20cff859c4630833f6167118c20cff849c4630833f6127118c20cfd549c4630833fa027118c20cfc809c463082bfe157118c20cfe869c643082fbe11750c820bec815d432082fb205740c820bee80950320837be1d540c820dec8755032083bbe19540c820eec8655032083db5d5540c820fcc8355032082fb205540c820feb8055032082fb201540c820fe88055032082fb612710c820ded849c4320837b552710c820dee809c4320833fe1d5498420eec8255261083be2015498420cfd549ce6108) else (if j<8 then 0x103294650b7d840ca519435f5d03294650f6e420ca51942dfa043294650b7e800ca51942bfa0e62d0650aff860cb41942bf61832d0650eee620cb419433f98a70d0650d7c529c341942bfa0e6290650aff860ca41942bf6183290650eee620ca41942bfa0e6250650aff860c941942bf6183250650eee620c9419433f9887050650d7c521c1419437e2087050650df8321c141942bfa0e6210650aff860c841942bf6183210650eee620c8419433f98a7010650d7c529c0419427f2017408650cfd649cc219435f5527308650cfd641cc219435f5507308650afe8198c21943bb5903208650f6d540c821943f390c3208650cfc7398421943bb0ca6108650d7c7394421943db0ca5108650fcc320c421943dd9443108650d7d549c0219433fa1a71909509fc815d032542bfa07640c950cff649c432542bfa1c3218550afd840c861542bfa043218550afe8318b41542bfa1832d0550afc860cb415433f9d832d0550eec620cb41543bd0c861d0550afe8318a41542bfa183290550afc860ca41543bb1883290550afe8318941542bfa183250550afc860c9415433f1d83250550eec620c9415437e0c87050550afe8318841542bfa183210550afc860c8415433f9d83210550ebf640c841543bb1883210550ef432184415436f2087155240dbc801c554902efa047055240dbc711c154903eea047055240fb8811c1549027fa027114a40dbd859c6429036fa0e7190a40dbe809c642902bfe19750ca409fc805d432902bfa07650ca40afe80d9432903cf5d5540ca40bbc8155032902bf61a710ca40cfe869c4329033f61a710ca40cff659c4329033f596710ca40dbd849c4329036f552710ca409fe809c4329033fd96700ca40cfd659c0329036f952700ca40dbd549c0329027f61c3298640afc825d6619033f5d67298640afe839ca619033f9ce7298640afd8714a619039f5d45298640afe8014a61902bfe1c3298640afd870ca61903bb9c83298640afe800ca619027f61c3294640dbd849c2519036f90a7094640bbe800ca41902efa005210640dbd760c8419036f5d43210640bbe800c8419027f2017508640afe80d94219033fd967308640cfd659cc219036f5527308640cff651cc219033f5947308640dbd541cc219033f5d66308640eef650c821903bb5943208640fad540c8219033fd967008640dbd549c0219027fa067294240b7e8114a50902efa064294240f3d540ca509033f9ca6194240e7c5298650903cf90a5194240dbe7210650903cf1484194240f3d54086509033fa1a710c940cff659c4325033fdd47218540afe8714861502bfa1c3218540eee7218a515027f61c3294540afc860ca51503bb1883294540ef785184215036f1cc7255040aff865d432102efe11750c840bf8805d4321036fe1d540c840dbc8755032103c else (if j<9 then 0x7259441e7f801c9651079f2007259441e7e821c1651079f2087059441cff805d8521073f2017614841aff865d432106efe11750c841bf4815d432106bf201650c841e7f87594321079f21d650c841e7f80594321079f201650c841afd86dc0321079f597700c841bbd84dc032106fba0b700c841e7d659c0321077edc2700c841cfd659c0321067fa02700c841aff865c032106dfe15700c841e7d655c032106efe11700c841bf4815c032106bf618700c841b7d851c0321079f594700c841bee821c0321077e5c0700c841afe82dd6601073fdd47298041afe831ca601073f1cc7298041afe8714a601079fdd45298041afe8014a60106bfa1c3298041afc870ca60107bb1c83298041afe800ca60107bea003298041ef9800ca601073fe107059421cfd841c1650873fa0c7059421cfc831c1650873fe147059021cfd851c1640873fa0c7059021cfc831c164086bfa0f7655021afe80dd954086bfa0c7655021afe801d9540873fdd87355021cfc761cd540877b1cc7255021df4731c5540877d20c7155021df7801c5540877d2007155021afe86dc1540873fddb7055021bee82dc154086fda077055021df471dc154086bfa187055021cff761c1540873f1d87055021dec721c1540877d1c47055021cff861c1540873fa187055021cfd861c1540873f2187055021dec821c1540877d2047055021cff8755263087bb2095498c21ef48155263086bf2015498c21cfd549c2630867fe1d5418c21bf48155063086bfe117518c21aff855d0630873f5d57418c21aff87550630873fe1d5418c21afd87550630873f21d5418c21e7d7555063087af5d15418c21eec8255063087bd2055418c21afc80550630873f5527018c21afc80596430873f5967090c21bef845d4320877be1d540c821dec8755032087bbe19540c821eec8655032087db5d5540c821fcc8355032087f9205540c821bec8055032087f35d6430c821ded549c0320879f6146394421afe8018e51087db6143294421bee800ca51086bf201650c421fcd850c8310867fe1d54d8021dee7255360086fd20554d8021bf880553600877de1671d8021df5549c7600873fe1d5498021eec8255260087bd2055498021afc80552600873f9c15498021cfd549ce60086bf6164398021eed540ca600867fe1d5418021bf48155060086fe2015418021afc815d2629433f6127198a50cfe839c6629435f2057414a50d7c805d052942bfa066390a50cfd869c6429433f98e7190a509fe809c6429435f5527090a509fe81dd0329427f205740ca509fc805d032942bf205640ca50b7c8155032942fba06420ca50cfd649c4329435f552710ca509fe809c4329435f552700ca50afe8390a61942bfe103298650afd840ca61943bb9083298650afe810ca61942dfa0e4294650b7e8090a51942dfe else 0xd8032cfd659c7600cb3f59271d8032afd84987600cb3f5d261d8032afe80952600cb3fe1d5498032eec82552600cabf2055498032afc80552600cb3f5527198032cfe549c2600cb3f55270980329fe81dd1600cb6fa077458032dbd81dd1600cb7de107158032df6841c5600cb7d6107158032df4841c5600ca7f2057518032d7f845d4600cb5f2117518032d7f815d4600cb5f2057518032aff84594600cabf20565180329fc815d0600cabf20564180329ff87550600cb9f5955418032bf880550600cb3f5967118032cfd649c4600cabf6126118032cfd74984600ca7f2017498a519fe839c242946df201750ca51d7d75dd0329467fa03740ca519fc805d0329479f5d5640ca51afc8059032947db5d6420ca51bee80908329467fa02710ca51d7d751c4329475f5d7700ca51bee82dc0329473f592700ca519fe819c0329467fa02700ca51d7d751c032946bfa0e4298251afe8090a60946bfe103298251afd840ca60947bb9083298251afe800ca60946bfa1b700c951bee82dc0325467fa02700c951afe861c032546bfa0c7218151cfc731c860546bfa1c3218151afc870c860547bb1c83218151efb800c860546bfa003218151ef8800c8605476fe017414b41dbc805d052d06bfe19750cb41bf4815d432d06bf61b700cb41bee82dc032d077edc2700cb41cfd659c032d067fa02700cb41aff865c032d06dfe15700cb41bbf845c032d06fd205700cb41afd861c032d06df614700cb41bbd841c032d06fba08700cb41df9701c032d06bfa0b7598341cff751ca60d06bfa0c7298341cfc731ca60d06bfa1c5298341afe8014a60d06bfa1c3298341afc870ca60d07bb1c83298341afe800ca60d073fa0a70d9641cfc829c365906bfa03650ca41bee82dc0329077edc2700ca41cff659c0329067fa02700ca41b7f855c032906fd205700ca41b7d851c032906fba08700ca41bf6811c0329077e5c0700ca41afc865d432506bfa1b700c941e7f65dc032506fba0b700c941e7f659c0325077edc2700c941cff659c0325067fa02700c941afc865c032506dfe15700c941e7f655c032506fd205700c941afe861c032506df614700c941e7f651c032506fba08700c941bf6811c0325077e5c0700c941afe82dd4605073fdd47218141afe831c8605073f1cc7218141afe87148605079fdd45218141afe8014860506bfa1c3218141afc870c860507bb1c83218141efb800c860506bfa003218141efa800c860507be6003218141ef8800c860507bee147218141ef9851c860507bedd47218141efa831c860507be20c7218141ef8731c860507be9ce5218141ef87394860507bee1c3218141efa870c860507be61c3218141ef8870c860507bee143218141ef9850c860507bedd43218141ef9750c8605073fa087059441cfc821c1651079f20c)))) else (if j<15 then (if j<12 then (if j<11 then 0xd00b70075c0b100a8c07bc02c4006000600a2c075c061807bc09840924087c081c07bc075c07bc075c06d802040678061805b8051000c0006003a804b0042c03a8032402c40264020401a4012000c000600002bfa0c7218554cfc731c861552bfa007218554afe82dc061552bfa087018554cfc721c061553bda047018554cfe72187605527fa0e72181549fe819c8605533f9cc6218154eee72188605536f61271181549fe829c4605533f18a7118154cfe7218460553bd9c46118154afe839c8605533f9ce7218154afe819c860552bfa0c7218154cfe731c8605533f1cc7218154eee721c860552bfa047218154afe829c4605533f9ca7118154cfc729c4605533fa0a7118154cfc829c460552bfa087118154cfe721c4605533f1c87118154ef6711c460552bfa007159052cff801c56414b3fa007159052cfd801c56414b3f2007159052afe81dc16414b3f1c77059052afe811c16414b3f1c47059052cfe811c16414b3f2047059052afe80dd26114abfa0774980529fc805d66190abf20d7598642afc805d66190b3f5d67398642afe809ce6190b3f5d67098642afe839c26190b3f9ce7098642cff859c26190b3f6167098642cfe839c26190b3f20e7098642cfe539c26190b3f5d57098642cfe831c16510b3f20c70594429fe81dd1650ca7fa0374594329fe801c5650ca7fa047059432cff841c1650cb3f6107059432cfe811c1650cb3f2047059432afc81597640cb3f59671d9032cff859c7640cb3f61671d9032cfe809c7640cb3f20271d90329fe801c5640ca7fa047059032afe801c5640cb3fe147159032cfd851c5640cb3fe007159032cfe801c5640cb3f6007159032cfc801c5640cabfa077059032cfc71dc1640cabfa047059032cfc711c1640cb3fe147059032cfd851c1640cb3fa047059032cfc811c1640cabfa077655032afe80dd9540cabfa047655032afe801d9540cadf2016555032cff761c5540cb3f1d87155032dec721c5540cb3fe187155032cfc861c5540cb5f5947155032dec821c5540ca7fa007155032afe86dc1540cb3fddb7055032bee82dc1540cabfa187055032cff761c1540cb3f1d87055032dec721c1540cb3fe187055032cfe861c1540cb3f6187055032cfc861c1540cb7b20870550329fe811c1540cafb2056590832ded859c6420cb7b5967190832dee809c6420ca7f2017498432afc805d2610cb3fe1d5498432eec82552610cabf2015498432afd849c2610cb3f5d27098432cff859c2610cb3f6167098432cff849c2610cb3f6127098432cfd549c2610cabfe117098432cfd745c2610cabfe1165184329ff87550610cb9f5955418432bf481550610cabfe1165d8032afc81597600ca7f20574d8032afc81593600ca7fe1d54d8032e7d65553600cafe20154d8032dee549cb600cb7b55272 else 0x74deccde00dd7cdbfcd998dcf8dc98dc38dbfcdb9c94f8db3cdadc94f8da7c02c4d9d4d998d65cd8f0d890d80cd788d6bcd65c8ae4d620081c081c00c0d554d4f4d494d3ecd344d2c0ccd83318d284ccd8d200d1a094f8d140d140d098d014cf6ccec4ce1ccd987704cd14ccd8690ccc78cc188ae4cb70caecca8c2c400ff02c40c9e47704c87cc87cc960690cc8dcc87cc87cc840c804c780c6fcc678c5d0081cc504c480c420c39c0de0c2d0c228c1c8690cc144c0e4c060bfdcbf58bed43024be74be38bdd8bd0cbc880f48bc04bb80bafcba54b9ac0b70b928b8c8669cb8445250b7c0006007bcb73c594007bc006021c0b694b5ecb544b478b3acaf44b328b2a45a84b220b178b0f4b04cafc8af44aec0ae3c3024ad70302407bcab54aca4abb4ab54936caaf4aa4ca9a4a944a8c0a860a7dca77c936c936ca5240b10a6f8a674a5240b1090a8a5a8a5240b106ce4a45880407b0ca3b0a2e46ce47f98a218a14ca0a49ffc9f789ed09e289d5c9c909bc49b4090a89a749960989497ec978c9708968495dc955894f8947493f0936c92c491b0180c3a3802c48958912c90a890008f348e208dc08d3c09248cb88c108b44081c8ae48a6089dc89580678827488f888f8885087cc669c21c087240060867c85d4852c8274848483dc837c82f8827481cc3a3881487dc480c480407f987ef07e4802047dc47d407ce07c143a3859400678594021c07b9021c0067806787b0c7aac7a040618594066fc79387890780c77887704768007bc75d8755474d0744c7338729071e8711c66fc707405b86fcc6f246e586d446ce46c846bdc1af46b586ad40f486a5066fc66fc66fc66fc69cc37bc37bc696c21c0690c21c007bc688837bc081c6804337867802b9866fc669c661865346594653464b06408636062dc627c61d45c9436b436b4610860605fb85f105e685dc05cf45c945c103a385b8c5b085a84067859dc59a0594058bc5838579056e8561c5508546053b85334375c07bc52b0525051cc5124507c4fd44f504ecc4e244da04cf84c2c4b603df84adc4a7c49f8497448a83df847dc475846d4462c4560447043a442fc4254418840bc40143f6c3ec43df83d503ca83c243ba03af806783a983a38394838a030240924381c067837bc375c02c436b43630363035ac354c3480067833fc31ec33782160306033183318327031ec30242160081c316830e4067830600de030242fa02ef82e500ff02dcc0f482d242c7c2c402b982b1416e000c02a4829582844279c26f4264c25ec25440678067806782478067823f4234c224422c8224421c0216020941fec1f441e781df41d041c5c1bb41b541af41a4c19381890180c176416e0165c15d81554155414d01428135c1290081c105011c410f810500ff00f480ec40e400de00d38006007bc0cb40c300b) else (if j<13 then 0x71326d8511848d8409326c94f9838459a002058300020582580a2d818d80e5803d7f957f117e8d60e06ad4224422450a657e097d617c950a657c1022457b4565797a9d79f567e9794c690d632178c977d8690d6255775576880e414f7175e174f17425735972f96579657972f9722d718409240925657859a1326d4221710069cc3025707d023d701c65356f996ecd02c16e016da1422102c16d1c3024020401a401a415556cbd33756c396b916aa059416a1c0205699967e968cd684967e9676566e1663965d965796518fca8fca9647163ed63216254e581618920c160e0be3859a0fca960815ffc30255d5d5f795ead539cfca95e052aece6295d5d5cd920c04f504a7c4a7d5c78e5815bd15b4c00015aa400c0c804690d5a206ad5539cc80559c0690cc8055985316558dc4a7c4a7c6c854965587d57b15709568502c155dd55355445539c690d52f52aed5270e62951c9512150c04f514221422150194f714ec86c846c846c854e694de54d3c75554c954c114b8d4b2d4a854a2549c459a1496548bd4839476d470d259546ad46046ad5455d44d80bd1445543f5432942a542214220e629417940ad40280b1002053f5d3ed8c804c8043024d80d3d353e793e3c1b553d953d353cb13c093b853adcc8053a5939f939753914d620fca9389133d4fca9320cccd859a137e93765320c3318c80536986c8535f0cc78be38d80d3549347c690c690d33d5337532cd326d326d320c2c4102c06ad5316459a130e0653530392ffc690c52512f792ef52e70c2292da4bfdd2d212b712c7923f12bf523f12b712aed2a44c80529c1296128b927ed278d27092595261923f12594cc78cc78cc786c840205257c59a002040204ccd9251c3024331807bd2390e2152474ccd923f0302433192391230d228920c12204fca8a67521a48ae52120fca920c1203d1fb91f111eb11e2c0ff11dcc2c411d491ca0d65c081c30240a8d1bd4978cd4942dcd1b9894f8d4951b151a91144830240ff00ff11a0d19ace49cd1411904075d10ad185d17b5170d1665157514a902c1144902c0bed513c51341129911cd116c2c41110cc1c910ad10050f5d06a50ed87aac21c10e550d890ce10c150b6d0aa0c39cc1c8c1c90a6509bd091508b4f445083107acf444f384f384f3840ff1072802c4c804c80506a506a400c10621057904f504706ad46ad503ed032000c102c0c1c83024c1c802c5023d01dd0135008d002cff84feb8fe10fd68fd08fca8e6e83024fc00fb58fab0f9e4f93cf894f834f768f69cf5acf5287aac05b8f4a4912cf444f384690cf3e4f384f300f27cf1f8f12cf060ef94eea4ee20e400ed9cecf4ec4ceba4eafcea541b54e988e8e0e814e76c3024c2d0e6e830240924e6ace628e580c1c8e4fce49ce460e400e37ce31ce2bcdbfce214e148e0a0dff8df else (if j<14 then 0x2214ca1422139e12f43024e6ea127123919f8211c8690cc80520c0dc3a112131640bd0fcaa107a0fd1ed8dc3a5ed8e0f29ed8da5be0ea5257c8ae4a675a1f20dfcdbfcdbfc3024e6ea0d799f80594059420cae0c29257d347c690ded8ded8ded8e0c2a0b81257dfd41f2260b220a79f074e628690e09ae08bcf9e607f1ed8e0726065a05b2050a0484e628594104720401a149598405b959843025a066037e031d9f820252018600b86c846c846c860059ffd5ff7598f1fef14965fe6dfdc5fdc47555fd407554b7c1fcbdfbf1fb6dfae9fa65f9e1f95df8d9f831f7adf729f6a5f591f50df465f399f2f1f225f1a1a5bdf0f9f07404b1efa94f71eedcf9e5ee35c3a5ed8decc0f9e5ec3deb94e6291eb1eb11a1f1ea695985ea08dc983025e985e9019f81e859e7b1e72c690d02c1e6847aac7aac5251e6018b346ad4e400c9e501dde57de4f87555e475c579e3f10c15e349e2c5e2c5e241e150d2c1e085dfdddf343025de45dd79dcf5dc71dc10be38cc19dbb1d629db2ce6e9da3cc1c96579d995d8edd2a5d86888f95e055e05d79dd6d1d629d55dd491d431d3acf4a5d329d2a5d221d155d0add0059975cf5dce90e2bdcde9cd65cce101dcc06002c5cc5dcbd8be38cc79cb54cc18cc19caf4d80dca4dc980690dc8d93891c7e9c71dc6bc690c04b08275c65d03ecc805c5d9c579c4f43319c44c7aadc3a5c2fdc278690dc1d1c171c0ec331888f83319c08c331800c000c1bfe5bf187555be95b391376404b03319be11bd8cbe382c40690c690dbce5326dbc3db955bb71baa4594005b86c847555ba21b955b889b7bdb739b6d87aac690c30259b0db60ccc787555b541b4bc88f9b439b3908041b2e921a4db9c3025b199b21c690c3025b19830240000e6297185b0cd3165b024690c690c690c7555af7daed5ade5ad19ac4cb7c1abc9ab45aa9da9d1a905a839a791a6e80ff00ff0cd14075c0ff0f3853e3d3e3c3025326da641347ce215a5bda4f1a449a3a15985a2d4690da2515e04f384e628690c30255e04c87c59410471a1f1a149598405b9a0e9a06430259fe19f819ed91b999e543024ccd99dad9ce0302592559c5c8ae4690c30259b919b0d9a405251997598f198488ae400c0f834075c88f997a0b8c8837c02059740ccd996bc3024690d0471598430246c85965d9591950c5940525194ad9405008cf3e488f99381002d4f715e0592d804b19128075c04b004b02c402c4004b02c402c407aad9254696d257c669c2c40ccd888f991ac88f8ccd82c400ff00ff088f99128690d90a4fca98ed004b0690cb7c0b7c18ffd8f558ed121a4e2bd8e058d5cccd864b0ccd804b064b088f921a58cfd8c9d8c618bb87aac7aac525052507aac7aad8b358ab0e40059a18a5101dc653589f13e79896d88e9886587e1878186d98511863185f585 else 0x518604050405918203b7001461f4810a951db85e95b80401518a040028c306a8c1418154608b708017700ba52317a4ee050040523181405043ba462c8c0a29a389eee948c5220a427d22348c50848c0a13148a13e90a40a201647d214896e54a8fa425b816010528c5e95b802a3100a1051db8491820081a8c08080d460f010004020302008102838301a2300840691830020d10032300060206840d01040200f480a202146020d460a0006e30004100221ac60014034306860b008343058042a18080200100543000600078143c183c2618041e0d0c00083016010c0a27130044020001405110605008683020000a220f4c05008805040800010144938040a1d0c20040149c50283418430149c602834040c93d0c0238100143930802004988620080126a18805080402008002026b804010002856180800180802c30009260000430049802180802000e86000b5c000080a862eb804002189ae0000a86270c4e2602000593800201d0c200f040000830164e100009ae0500286201400160c00103c1983020866008144c04818007028401800101800080605008102020224e050e060193860c9381430080008183000050c0a27000044028030627020a0533001060414860193c980a28140800050045020000a011002050808000081442181400181000010d8600084e0f0080041180014188c080a0c000a08100f081e08080008008608000403008200420280010080010060800080402000402028446448143008002060082028082012a7a40510080b080414068623068003050501a18000210001610041a103402109c4c050c2000080002081a000a56ee5622557a54f6547253c82dce532246c252780a2e51f6517251100a2e508cbc064fe64d8e4f3e4eba4e364d8e4d524cf24c4a45ba4bc64b664b6645ba4b064a80c804690e486649b648ea486533762e6e2e6e2e6d33758ab2480647a64720525246c2463c0a2e45b902c102c2455a455902c102c244b19b0d02c2440a313231324362142242b9a06546ad46ad8c6241ec7aac7aac302430264146409e403c7aac7aacccda3fba3f123e8d33756081608159c07aac7aad33763de58ab06ad63d8544561b9589f23d023c5988ea3bb23b0a3a623995247638ed23f23822379e36d236283026355e3491a066340e336632e2328231d9caf6313000c1c17146ae306533758ab1c171c1722f9933762ef133762e6d33762dc62cd62c08690c331a2b622b262a7e29b123920c29422228e572fa1d4572f972f9c17146ae27f544562705a06614ca2639c3a5c3a6241e241e241e241e25b624c6241e23522260690e21ba20ee206a1fc21ef61e2974261dca1d4572fa1ce61c3e1b9400c21aee1a4452520cadbe9619c217ece2be1919d86a1871c17217ee17205250fcaa16c2161920c0fcaa157142))) else (if j<17 then (if j<16 then 0x8602218400010300220040a0f0c2000068602c184f204020811dc000c1000060601000143000201e01100b270010c1a2c9c1a050c01b209860400060407804000a14000a3300440130c200809861829861010140f0c000433060504008361812dc182c1810301060342218144e00068b430400030110c0218068e000f0f23c306000161946208c1e130108050583030980020082c18182004010c161000078605828022010020800080200c8c00248f9c010403c5e702c0202518a0b5182830100414182052020d4601040004010002018430f230008020800030448c04182e460a0c040a00060401028020014084600800142f388c0a0081000318c1410401e102804010788100600808250c14110c040c0c15430b061307860f0604000403c300004181ec80208d730c5078082618040008b760c501006e40512e401043bb062dc80208b760c5b95b80202c18a050460edc2015dd83098802c184c37900a120513dd097960c4008142783790a040004e872616860102c9a4e289986130c0bb2d71268628542605d96b893431c2610a19275c280765ae618805008466c184c3b700306181002020608000600830400420661c0218064c100c114301060ba3d0e4c251c180f0510c05261e8600010601a182830400a4c0c12860c00820082840040a0083087261c1004080414020683000283078070600101401818301e280018100418100ccc100006100003030082c20102e0c0110160107860a01004162028024905881301000162040040d00080a00a2416201004010608130784000083c305804041810040104080209820300810101808020c0c0a0101030402028021310161323004400004041c1c18010e8c0008100c0141c082804000a0c04080286010104010408c04202c102901004561820020210020001060021808301000021b0c10020c86100000840400404180426020c100b00870314bc80405040047040085205101002008144488200429028a0104014042040020501080b00dc804220c0a2900808501006e4050420edc380818100410100c2001040883040103000080218041a020c10050106080584020084050680830082c1a18041a0b0c100202860b0405470402c301004081808081014080b0c0802a38144008128e05101147028787028404040080a20a40802a38145098a40b47105202e90144098a7a405100200548084b7007a405100002008a41628141010080a080c02080006025181030128c001a1c162904080d0400080a4c020686a60058c30209802001010013180840558e8e01930b470682c1402930047b18094c00104c010200040680800198c00020c0802081a08050726050201a2050c608020804000081a20081a000c032306860b0549946228c080a0d4c0f9183440682816a6918aa6028281b23141002 else 0x302f485220068e10a41a1016dc10358e0054882906db8306db80029008a29b7040a0085a3050040020118e0100080005804300028021ca4cc10001447021985010001a1800080a0d8c0005004402318000a028a0d0003c3518001e08020a2607830306c8c2080323060001a248c00101018000d460405800451834001a8c08010008660583033303c2330041e1a1c02103400010c000f0084040780416180052010202c5000a4020d100a0d000044020080200050a0400004162009461010000205080801040406840a0200800200405230c1a00010044020201000303060001a191c00080c08660002c022998080d0dc6080102c40603c161c981a0b0c020405860c0203c00258c10020c11ae0800010202c4020201a02000bd2d70463086b83b184000044302c6000041a1800b01040406804002000080b0c160a08160a00860c058283060281e182c1e10101a000c180f0804019386100019c301004000c1000670802005386005385830029c35300306a712060553020022a0c153806121c2402080c0a0400060f0004100000410250c1a0c008802000064e2040000193880c010000a210c1a0c930040a30341926008145021982000054e181002660c000200a9c40a01000c3040a00218443028401538410010054e2034020006080c00010301014001d0c1800010045938082001100a0d000080228300002008943938000401164c0810040fa188050000414210c04102c05430c17430106020083c3000064e181020020c1e020081040204000180002080c0010040605068014e0f14080008080093060493044993828002498080a00092600840405000022000164907828500004092610000400c98400498207804205804080010200b010044026b801431009ae248001428335c0a0009ae0202800204004150c000f010045028100010010a040003c2001010c0f0100430000a861d0c04100286100a86150c04010c2000010649028283024980200050a049350c000a1686040100400290c0a0400c980034980a490c08085306050130c00201408000108c3020435c209808000288c302000042010200a078005020401e02102943028400028135c0a00080f0500430502040002830003c14011000026186019384270408a608040193060c9304040784040580014219814010002c502034020b10000b00a9c40202816182008013309830283e640014140c0786010603c300998207828207820c00042706041053840806040c0002002249c1008300005100b2708180000860d00800381c9c1800068a0093846604cc0f0200016299816120c0a1015060400088305010002030000b0d4e080008830c000408180108cc0f0200040219802181000830288050200106220c0801000801010303010040a182c10003420083020280416001086050) else (if j<18 then 0x1008180000880401030000114080200030402834101000830602820020d060a130084020584040a82c300e1c2000081a1840040b008804010001420120c000089070102c30202c020010020a08080a00060d0584100082c002040160f000045020401e1a2414010c080ba3060a44808022002120405880444800020a1414890200816280016130c0089008101628100089008285020291200a30a100031c302b182020081601000a0405804040014180b06860f0680430602c020f10020b0203c4020040400050a10010043020041e00050a04008001e2012120d000804448001420100489050040030001401020085052240946000b0900034344800141800148900880400d18000a140889008080028011201025185020058c00120605008204050085201100802000643020000401175c080150c402810000a10080001004142800200a0c08ee080800043b8407e0c2050080218200b6e0c018308148902808408008161814080200080400020020214160006060405804180014160200860400814040014080a0600800280810010c080100008402004160010520008200c000602050404078041000141e0401061093040a040040420104c000c08010002c4010a4021814080b0088040082c30280802181420010a88040102c0225b804010c0a020202c02283c100200880c05840f3184a304000800c8c4008114c180004a30c1aa30801230811230086000148c306c8c041c8c10010c0187080008148044438a41a08110e080018080d0e0d0810290086a6044243148070e198c08000cc60d008004d70001429008bae130000226b852040009ae000280220a41a000c160a04060202000393098000110080f0089800283c08000c1aa60580414298c040153080005008c62034020b0008000158c33183404010582860500002198c0404000045a3c981601101aa605804c60a18c6000202c022810000a0118c50118c2022980400318a020200002203c080a0c000a01060d93040a010103318280802000b2600028080b164c0b08140400066602040c000a4302820180d12460506020520d19460400072607804351834020b000aa301004300c982518101e1a8c10020c1a0807830405030200a98206298205810140f10162905060d93004160a141a010202c002a98000a0202c505828520d1016a30adc0400060d05a8c3010074604000a0401004002010000105080d0051c307f482020001e0a100a0004060db700002200405a30c00a308040834000204080254856e058a4140816dc29020004040a6dc1804080005080d0082c14201004010568c00300808010008040128c00201146000c08010002849480008661004080808027774840002804011008d277014401748202829dc1829dc08918805000a68e201410290c26ee1486100a852 else (if j<19 then 0x100011430e478605808022814100b01004505c8f0c183c26104cc6104001470c014708080101060000b1c300b1c2020000202102a04040004066181e0a101402848044000040802918a0ce703c1420379c0b5188029184100580830a02c20021016100106040000946202946102805230c052304004491828040510092343000491820038610098602800142808520b05080202000160114000a05860a010a40a00141429000204058280204000a00068280401140008c30604c3000142008200a0d0e020828100521c408008000a1008000082c142810000a0128c502000140110160251860ca303c5220108c0f01004003030054607828502008006310c6081016001488040580802001400050202c02298c08020500400318c0802000280230400429000285008128c18139c02148001430139c00050804e70a4000a1409cea3004000a181747000044020085200050a050118c306d18160210080d0082c0028368c290582850298c205808c6183e8610101e0200880483000142000040f008800078080220101e020c0a0405800405b0c040110140f00860d07805860b141e020816020083c40202c00c310080a00800406e18160a10080c630604000318c201419460c1b46058284026b800c3100802000044066b81e0a101bae05b0c4058135c1810000c770805065b83028100400050a04050083020435c00100bae08080a010004020280400008a05d70209202050c05d71242002141bae2482c0428135c4905000502eb804491014020202c4026b800181010ee0c116e02876e05040502022dc0014096e00040042814216e05008502bb82083b8101821dc100802080c0a08b70605b704004200410020c00a78486135300212a7142a137706270084c302bb826181402f20c26ee7906130150c3d902c0413124e01930602248283931241418164e0424c98000a1c11ae24861509eb89226b802101301450284003ae100a04d700186281421ae0c080006eb84028235c18100002050045086b89200050a0524eb82020135c0005080dd7124160a140bae24860b0101014200002670c0800083b8402998233028021842dc050c0a04b7000402042dc001005090086150229800201000020c02049306010200830140f0e1c0c10010c100b0083040283400183010010f07870000816011818000400416283000010408830602002260f0e0c0002c0230001a0c0100450600404180306080f0e0108021008180400060f050202001060c10010054c2030020f050804078283a18001402008b4793008200114080b060004618100401000a0400004280214280408020805060a0150c3000064c183003260c080f05008002d0c14010109260100420203028100508c3020280200164c00078044050101e183c020a0c1a0c000608008303028300018082 else 0x60c08086308040000420c6170600040044028018e1e0c00c70c000102b1c4848340001100a0000d1c400424101b1804010c1b430a1205008604010028e230c0001a388040431830002810181000086308080410c3098e000450c4060001018018e103286)))))
def g63H7 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0x869a000000000000000000000000000001e4d1c09c8e0f4bb675000000000000000303d80000000000000019e6000000026540000000000000000000000000000000000d29042b4000000025120000000000000000000000000000000000000000016200000000516e6314c73400036e5000000000000000000000000005f390000acb8000118f000104080000000000000009307257918501bacb58301e43dd3d00002e430000f6540000000617000000000000863200000000000000000000000886000080280000000562a00038eb00000001e05000061c0000000000006c3da5bc4b18000000044f600000000000c9da000000000000000000000000000000000000000000000e46000000000000000000000000000000000000000000b0a00000000000000000001a980000000000000000000c15812c80000001736e9b01af50000cbc400072df000000000000000000000000000000000000000000000b13d2730000000000000000000000000000000000000000000000000000000000000000700800000000000634a000066355a8a1bd812c00000006ac70001563ac83a83ce2980000000000000000000000000000012b5400000000000000000063210000000386901c2000000009af8000000100bc0004b35a50982b0000000000000001c889a36753e0002950e8fb000109de9a7f9ca145c00000002140860000000000000000000000004901d168ad2c00000000000000000018bf00000000000000000000000000000045760002cab0000459800000000000000000000000000000000005250000640468e9f9e90b513c202400000000000000000005b39000000000007b2a000000000000000000000000000000000000000004877000000000000000000000000001b5000000001e6390490000000399f5094000000000000000000166cc9ad800039720003e4e49d5000000000b600000000000000000000000e9a800000000000000000000007572000395e0000622530c80000000000000000000000f00048ecf45000082b8e564000092500000000000000000000000000369d0000e3344c9800000000000000000000000000000000000000000000000046b985380000000000000000000000000000000000000000049c0000000000000000000000000000000000000000000001e8c000000000000000380f00000000c5800000000f1c40000000a5e6000000000000000000000000000000000262a0000300010110150115000020102504020202006101410101001010010008000000060000210132000203130000100500010001203103011050012000601010031000042110010002000000006017003011010000178101102500020000000101100401200100110000 else 0x522000000000000000000000000000000000000000000000106c4000000040bc000000000000001c17c00000000000000000032a400000003d7b8000000021080000000000000000006d8b14bc000000000000000e958000413ee2c000000000000000000000000000000000034cc8000840e00000007c1d0000000000000000000000000051270000000259910e400000000000117955b00001012a9f50000000000000000000000000000000000000000000000000000000000000000000000000000001e8340003a057a1a64800000000655c00000000000000000000000000000000018990000000000000000000000000000000000000000000000000000000000000000a4a7a088000000000000000000000000000000000000000000001f6c00000000c2f40000000000000000000000000000000000000c5f7e1a000000000000000000000000000000000000000000000000000000001c16212a80000001e19eefc000010c710a8000000000000000000000000000001c66000000000000000000000000000000000081b000022c4800014420000000000000000000000011430160000c028000000000000000000000000000000000000183c395880000000000000000000000000000000000001a3a8000000081e40001151000004b9a1f0000431f0000000000000000000000000000000000000112d800000000003d650000000000000000000000000000000000e56de0a000060c30000000000000000001cd6800000000000000258a000000000000000000005340001198000004080002041000000000000000000094380000000000000000000000000000000003cac00000000249800071b6300800000000000905600000000000000000000000000000000000000000c258000000000000000000014e8000e5e0000000000000001d580000000033e20003d998aad000000000000aead20600000001727000000000000000d48c00000000000000000000000000484055e400000000000a23c00000000000000000045f000000000000487d00000000000000000018d7800051f60000000000000000000000000000000000000000045530000000380f000000000000000000000016a14000000000000000000000000000000000000016900000000000000000000000000000000000000000000000000000000000000000c9ab359257000001a6000000000000000407154320002590000000000000000000000000c199ab80000000e3bc00025690000000000000000000000000000000000000000000000001ac1fcf78000000000000000000000089480000000000000000000000b3450b5c0000000000000000000000000000000000000000000000000000b23a00000000000000000010c180000001446e91580000000) else (if j<3 then 0x4000000000000001a5040000da600000000000608800000000000000000000001cd00000ddec7278000000000000000000000000000000000000000000000000000063f80000000000000000003901800000000000c470000000145f400000000000000000000000000000000000000000000000041470000000213775420000000000000000000000000064ee0000625ed8b0000000000000000000000153b0000000000014b406888000000000000000000000000000000000000000004358000f0e698200000000f6ac6b1104e8000758400009910000000000000000000000000000000000a140e55c0000000000061c38af80000001a52e8268000000183440000000c66c0000000000098b0000000000000001cce0000000046aa00000000000000000000000000000000000000000000000000001b0f63d600000000000000000039080000b68023d77b14a8a15a600000007137f69c00000000000cdee00000000000b962000050c00000000000000000000000000000000000000000000000000000c78d741000040220000000000000000000da48000000000000000512000087480002144000106fd83d00000000000216c8000b11800000000000000000000000000686000000005d9300014d8fa01518c728400000000cb8000199500000000000000000000000000000000000000541800030240000d1f4000000000000001eba00000000000020c800058f7000005d062bb0a3b61b88b1946313f2528000000000000001b634000494a0000000000000000000a1c800074cb0000000242e2b1322de00dc000000000000000000000000000000d36800072e60000000000059ae000000000000000000000000000000000000000000000b3ac00000000000000000000000000000000000000000000000000000000000000071ea857f67f4000000000000000000000000000000000000000000001f5080000000031b9218000412aa26c00000000000850c000000054f0000000000000000000000000000000000120f8000308a00000000000000000004e300000000000000000000000d7dc0002cac21e26adc0000000000000000000000000000000000ad6c40ca3840000000e1260000000112b000000000000000000161d40000000e612000000000000001d57c00000000000000000000000000000000039e0000000000000000921400020b500000000000000020410000000000000000000000381200000000000000000000000000000075510000000000000000000000000000000000000000000000000b5f71046a800000000000040a4000000000000000000000000000000000000034c0000000000002cfd8000000000000000000000000000000000000000000003146000000000005e07000000008eee8f300000000000 else 0x7520000000061d1f02e0000000000000000000000000000000000000006d000000000000000907a00015310000000000000000000000000000005855cd1c0000000000000000000000000000000000000000000000000000291e00000000000000000000000000000000000000000000000000000000000000000000000000000010a78cfc0000000000000000000754653c8000000000014a64000000052f8000000000000000000000009d0000000000000000000000000000000000046f0000000000000002cd7000000016b2c00000000000000000000006386000000000000000c1e40000000e06a00000002303a36e0000000306f00000000000000021c6a10e0740000000000000000923000000000000000000000000000000000000024da80000000000000000000000000000000000000000000000009132000000000000000d4580000000a21fc7e80001b0b000000000006aeb000000000000000f3480000000000000008c69ed2f9870001601952200007464e0f8000000000004588000024900000000000000094220000000312a24620000000000074140000000000022120001907c21d0000ead000000000000000000000000000000000009a6000000000000000000105425820000d68c00000000000c8520000000000065580002127800000000000000000000000000000582600003a5800000000000aa040000000000000011000000419d145c00010d60000000000000000000000000000003d4c000000000000001ebfc0000000000067e40000a83000000000000000ad5400000000000a0020000000299cc10a000000000000000872c00056da0000000000000000000000000000000000000000000000000000000000000000000000000000001e3880000000000000000000000000000000000000000084b818b800000000000000290c00010c8d0d5800000000000000727494d8000293d0000000000019720000000000000002029000000000000000000000000000000000005fc0004149000000024508000f2b400000000000d47c000000030ba000000000005293000000000006991000000019100000000000000000000c4c7829d04c00000000000000000000000000000000004adc1628000000000000000000000000000000000000031f87536594e58f50a3941400000000000000345480000000c3d8000627d3636000000072e2000000034f10000000121a8cb880000000100c000000000000001d4400000000c1915604c4b438800000000000000000000000000000000000007984e85a00000001b2dfb4800000000000000000014dc06150001274cd270000000000000000000000000000000869d11200000000000000000000000000000000000003adb000000000000000000000000000000267)) else (if j<6 then (if j<5 then 0x4250000000000000000000182700000000000242c8000749a000000078c700000000000000000000000000413cb054000000000000000000085b68500000000000010a50000000000000000000a039c1c800000000000000000000000000000000000000000a171081000000000000000000000000007c33000150c488d00004b1800000000000000000039a200000000000000000000001259400000000000000000000000000000000000000001e1b00000000000000000000000000000000000000000000000000000000000000000000ad8490b2eef86e1f391c0c00000000000000018010000000000008330000529a000112a000000000003d3e4a9bc4c80000000000000ca0000000000000008c28000000031b6000000011b00001c5b400000000001a66c00000000000000383100000000000000068ab0000000000000000000000000010df000049a4000000000000000a00f2ba000000000000000000104024a9000000000000000000000000002d4b00000000c9c4000000000000000000000000000003c4f80000000f6a74758000000000000000000d54c000311500000000000000000000000000000000000000000192280000000a2f80004de00001f38400000bca35a7890559000000000000000000000000000000554500000000000000063318a3800052c9000000000000000000000000000000000000000000000000000014ce800082100000000044721abc7dc00000000001a82c000000013dc0000000000055dae8dc0000000000000000000000000000000000000907e00014f2d8270000c1e00000000719000000000000ea1c88480000000d0a40002498f84a00000000065000000000000000000000000000000000031fe00015378000000000000000000000000000000000195a0001ce280000001ea18000000079e60000000000000000003e880000000000000000000000000000000000000000000000000437c000000000000000000000000000000000000000000000000000000000000000188b493ab012804207c0000000000000000000000000000005b1100000003468000073b726bed61901821bc000205539a5000000000000000000000000000000000000000004ae000000003212800000000002c85e0070000000000061d7000027f80000000924906e80000000000000035438000000128e40000000220c000090fd09a000000000004658e5cf63140001a6700000000000000000000002dac000000012c3312080000000ab3c00000000000000000079ffd1a800034998000b33ee6780004a790001a21cc8e00000000e68608b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x2b8a51000049dad736da30000000000000000001eaf54698000221a000000000000000000000000008cae00000000000000000000000000000000000000000a684e73800000000000000000000000000e764000000000000003098000000019424000000000000002930a292000000000000ab000018574000421605d20000000000000000003cc76a290000000297180000001f40c00000000000000102e80000000000000023450000000000038fe000000000000000000000000bd8000000000000000000000000000000000d3340000000000000017418000000000000000000000000000000000000000000000000000000000000000000000000000000108d0001ea340000000044b03b400000000000000000008daf067b05400000000000000000002ab0000000000000008232000000000000000b0ae06c80000000000286200000000000000000000001eaa4000000000000000000000034ff83a45110000fa18076000000000000000000000007182000000001b900000000000565a4428000000000000001ab7400000000000e85400000000000000184e0448000000000000000000000000006ae5000040d800000000000000000000000000e92cd0d4daa7b2200000000000000000000002b5300000000000000000000002daa0000000000000000000c5f880840000000000000000004aa50001ccd000061de00008b14000000000000000000000000000000000012f0001065c00000000000000000000004069473c000000000000000000000000000000966f05a000108fc0000000b08e0002ce4800000000003157800000000000000000000000002459800000000003579000000000000000000000000002a81000000000001c530000000000000000000000000000002e23000000000000000000000001708166a320000000000000000000000000000000000000000000000a2ecd6d00000000c1fc00000000000c0b514e431c0001e8d40004b3c0000000042d80000000000000000000000000000000000000000000071880000000000000000000a2c80007aa0000000000000000000000000000000000000000000000344f2804000000000000002a990000000000000000000000000000000000000000000000000000000009340000630d864800000000000000000039a9000000000000000000184db92808fd00000000000000000000000000000065a2000000000000000000036c800000000000c96843fb54fe44c000000000000001b848000e2e000000007aef00000000000514500000000000215400000000000000041dc485c87600c0000000000007182000000000000000000000000000000000000000000000e0340000000000000000001a2a800066a46770000000000000000000000000000000000000000) else (if j<7 then 0x180b14ad8000e27000000000000000000000000000000106d00000000a5b80000ea900000000000000000000000000000000000000000000000000001c244000000000000001ca78000000000017330000b6820000000000000000002f01698900000000000000000002d74000031d0001a58c0000000000067b1ed632d47ddc00000000000365fad8800000000000a249c424a33000000039098000e34f62c7882534394be077c0000000000000000004b4700000000964000000000002d9b8000000000000000000332c5420000000000000000000000000000003569000055e80000000000000000000000188a145f68926d40000000000028fa3175867a0001cb40000000000034090000000000000000000000160e80000000000000000004678000044e400000000000000200ab445000000000000000000000000000000000000000000000947a0000000000000000000000000000000000000000084cc0003d1e0000000086c999d80000000000382a0000000000000000000000000028d600001abc00000000000c0c3603741c00000000000000000000000000000049f0000000000000000000160800000000465000034d18000000000000007969c3da000094a8000019e00028c08000e658000000000000000b4100000000000005d800069530000000000032fe00000003c400000401800000002d0b00000000000210e0000000393900000000000000040e781920000000429700017948000000000000c9895a80000000000000000000000000352d00000000000152600000000000000000000001e71c000000000000003025a985000000000000000000000034bd000075820000000000034e6000000050e50001213d89e80000000000311400000000000000000000000d97400000000000e20c0000258000000000000000000000000000000000117c80000000c09949ac00000000000000301d8000000000000000000d0370aa8000000000000000000630e00000003d92000000000003ad3ab121d9600000000000000000014dd8000000000000006ab300012414000000000000003982ea0e0001291c0000000000002a000000000000000040b000040fce2e4000000000000003b6180000000000000000000000737400000000000000000000000000000000032ec0001ebe80004853000000000002a7500000000000122600000000000000000000000000212293540000000000031e800000000000000186540f380000000000000000000000000000000000000000000044460000645400000000000c921f2c80000000000298f0000000000000000000000000000002abe1412000119896c7d5040000000000000000000948800000000000000000000012c9c000000000000000000000010e8aa2f0 else 0x38ed000000000000000000000000000001d0d7000000000000000000000000000000000147040007a300000c08d17b0000000018b4147c594000000000000000a47183e474d80000000000000000000000000106e00000001e2dc8458000f242000173d0000000000010b966d10000000000001675caa0000000374d0000000000020600001c28800000000000fa200000000000000000000000000000000000000b03e00035670000000000000000000000000000000000661000000000000000000000000000000000000003af9000000000000000245bf46dac90000e4840001db080000000ebe0000000000000000000000053280000000000000000000000393b000000000000000000000000000019000000000003aeea4fc00000000000000000000000000000000000000000808870500000000000002be88f995100006790000000000000001ec8000000000000000000030ec00000000000000000034bb8000000000000000000000000000000000000000000000000000000000000000000000029810000000000000000000b2c8000000000000001a9024d4000000000003b2b00000000000000019f292c200000000000000000000000000000000000007929000000000003b3f000000000000000000000000000000463000000000000c64a914c000000000000000000000000012070000118b00000000000000000000000000000000000000000023405fa00004af000000000000000332bb43727cc000000000000002b62301d00000000000000096c80001ae40000000007a400000000000000000029550000000000000009afe0000000000000000000000000082fc5314000000011cc0002817784055500003c570000000000000000000000040c400000000000c7a0e0000000000000000000000000000000000000001888c00030cb000061180000000000000012b90000000000000000000c1ba000000000000000000000000000001a5e0000000000000003d3280000)))
def g63D8 (j : Nat) : Nat := (if j<9 then (if j<4 then (if j<2 then (if j<1 then 0x33eba8c6104fd7418c20ddce4318413f9c4630827f380c6106fa7018c20dbcc7298413fdda430827f3b486104fd7690c209f8ed218413f9d8430827ebb086106ef640c820ddac819041f398c32083e721864105ee710c820fd4e019041fa5c032082fd386c2106f761984209fae9308413f9ce6108376194c2105dc7358420deac2308417e9c0610827f3b4a2104fd76944209feeca88413f1d951082f6392a2105f870544209fceda08413f5db41082f739682104ff76904209feeca08413f1d941082bfbaa82105dc7350420bd8e4a08417e1c1410827f3b082104fd7610420afaea208413f9db310827ebb662105ee72cc4209feec188413f9d8310827ebb062107cc320c420ddeca10841bb59421082f739842105ec7308420ddcc610841bb18c21083f330842107e56108420fd4e010841fa5c021082f7394a0106bd6490020bdce5200413f9d8400835eb2080105ee7210020bdce418041f30c8300827fba2cb884fc72597109f8e4b26213f5db54c433eb2ea9885fa70d53109feecaa621af59154c42fc382a9884fd7498b109fce7316213f5d852c433eb28a5884ff7690b109faed21621af59242c42fd38485884ff760cb109faec19621bb98832c42fd384a38867d6514710bf4e028e21bb98821c42fd38043884fc72596109fce731421bb98a528427ebb0a5084ff760ca109faec19421bb988328437abb043085f67308610be8e610c21f994821843f219043084fe7298210de843304217d9c6508433eb28a1085f671142109feec10421bb98820842fb38841087e421082109fce5b2a219f9cb654427f398c4886ef7518910ddcea31221bb5d462443763a8c4886ee7318910dd8e631221afd92524435e324a4886dc6394910dd8c5292213f9d8524433fb28a4886bf6414910d78c829221b718c5244376310a4884fe760c9109f8ec192219fd94324435fb2064886bc640c910dd8c4192213f5d3650427f396ca084fe71d94109fce1b28219fd96650427fba2ca084fc7259410cfaca328213f9cb640437b38ec8086bf74590109f8e4b20213f9db540427ebb6a80867d65d5010bf4e1aa0213fdd9540427e3b2a8085f47155010bf0e0aa0213f5d2620427f39cc4084fd74188109fce631021bb9c8620427f388c4086f671188109fce031021be9c0620427f3b0a4084fd76148109feed210213f9da420427ebb484084fc7690810ddcc5210217e9c2420427fbb064084fe760c8109faec190213f1d8320437631064085fa7094410cfaca288217e9c051042fabb642085f673c8410ddcc4108217e9c021042fb39842085f47308410fccc410821f994821043f219042087f27008410fe2e0108217d9c6500433eb28a0085f67114010d7ac9200217d9c6400437731040085f67108010fc842100215d5db519469eba8832047d7518c20 else 0xdd8c410aa1bd184215427e38ac82867f7655050af8e2aa0a13f5d2611433ebb4a22857d74944509faeda08a15f5d7411427fbb4822857f7590450decc3208a13fdd941142bfbaa82285ec7250450decc2a08a17e1c1411427ebb0822857d75104509f8e4b2e819f1c965d027f39cc5a04fd7614b40cfaca296813fdd832d027ebb065a067d650cb40ddcc4196813f9cb659027f38ecb2067f65996409f8e4b2c813f1c5659033eb28cb2067d65d5240bf4e1aa4816f5da54902df394a9205f87055240e7ccaaa481cf59554902de392a9205bc7155240f76e0aa481ee1c1549027f39cc5204fe7198a409fcec294813f5d852902deba0a5206ee6290a40bf4e1214816fdd642902debac85205be7390a40f5cc5214816f9c642903dd38485207b97090a40b7aec214816f5d442902df39885204ff760ca409fcec194813f5d832902dfba065207ae420ca409fce530c813f9da519027ebb4a3204fe76146409faec28c819f59451902deba0a3205bf7590640f6cc320c816f5d841902deba883205be72106409feec10c813f9d8219027ebb043205bf7408640ddcc410c816f5d2509039eaa4a12067d6514240b7ae828481cf550509027f396caa04fe71d95409fcedaa2819fd9754502fd386a8a05f870551409fce6312813f9c4625027f3b0a4a067f6514940dd8c429281bb18a42502fd38484a04fe760c9409f8ec19281bb188325027f390c2a04fe76945409fcec28a819fd94515037a308a2a04fe76085409f8ec10a81bb188215037a30842a04fc7259440d7eecaa0816f1c9541027f39cc4206ee62948409faec290816f5d0521035ebb484205bf7590840b7aeb210816f9ce421027fbb064204fd760c840b7ee819081bb98832103d721064206bd54980409fce530081af90a60102deba4a02073d54940409faec280819f59450102deba0a02073d54140409fee8b2e413f1cd65c827e38acb904fc73593209f8e2b26413f5da54c835eb24a9904ff7655320d7ac8aa6417e1c154c827eba4c7904fe7198f209feed21e413f5da43c835eb2487904fd7610f20d7ac821e413f5d261c827f39cc3904fd76947209feeca8e417e1c151c827ebb683904ff7690720d7ac920e413fdd941c82bfbaa83905dc7350720bd8e4a0e417e1c141c827ebb0839057d7510720d7ac820e417b9c841c827ebb663906f661cc7209feec18e413f5d831c836f31863906f6610c7209fae9b28413f9cf650827f38eca104ff74594209f8e6b28413f1c565082fd386c8104fe73d9020ddce5b20413f9c7640827f386c8106fa70d90209faed32041afd92640835fba2c8104fc73590209f8e2b2041af59064082fd380c8104fe76950209faed2a0413fdd9540827e3b2a8105ec7255020bf0e0aa0413f5d2630827f38cc61057d7518c20bf4e0318419f9d46308) else (if j<3 then 0x67f39cc5a0cfe7098b41ddcc5296833f5d852d06deba0a5a0cff760cb419faec19683bb98832d067f394c1a0cfe72d96419fce1b2c833f9d8529067f3b06520cfe72d95419fce1b2a839f9cb655073f386caa0e7d70d95419fce6312833f9c06250777ba8c4a0eee7518941ddaea31283bb1d46250777398c4a0eec7318941ddee031283bb9c06250776b80c4a0eec7018941db8c729283bb18a525067f3b0a4a0e7f6514941b7ae829283b718c5250776310a4a0cfe760c9419f8ec192839fd94325077631064a0efa52d8141df0a5b0283be0cb605067f390c0a0efb7518141df4ea30283be5d4605077c3a8c0a0efa7218141df0e430283be948605077c290c0a0ef832181419f8e4b28833f1c1651073e392ca20e7f7059441cf8e0b28833f9ce621067f384c420cfd7614841cfaca290833fdd8321067ebb06420e7d650c841ddcc4190833f9ca601067e39acb90cfc70597219fce131e43b798e53c867f39cc190cfd74d94219fce7b28433f9c3650867fba2ca10cfc73594219f8e0b28437d9c7640867f39ec810ef671d90219fce1b2043afdd1640867e39ac810cfc70590219feecaa0433f1d9540875eb22a810dec7255021be8e2aa0433f5d2630867f384c610df67118c219fae831843bb9c8630867f388c610ef67118c219fce0318433fdda430867f3b48610cfd7690c219f8ed218437b9ca43087b6b2ca410def750c821bdaea19043bbd903208776b206410fce630c821f9c8619043f99c432087f2b886410dee700c821bdce5288437b9c831087e61906210df671d8021df6c1300433f5d2600867f39cc010eec3298021afeeab00436fdd160086ee39ac010df67118021df2c0300433f1c564d435fb8ac9a86be7159350d7ae2b26a1af1c564d427eba4c3a84fd76d0750d7ac9a0ea13fdda41d435eb2483a84ff7650750afeeaa0ea1af59141d42f639283a85f870507509faec20ea15f5d441d435eb2083a84fc72592509f8e2b24a15f5db54942bf38ea92857c7255250af8e2aa4a13f5d2629427f39cc5284fe7198a50afaec294a15f5d052942bf388a5284ff7690a509faed214a13f5d8429427fbb065284fd760ca50ddcc4194a13f5d2619427f394c3285ec7258650afae928ca15f9ca51942bebb0a32857d74146509faeda0ca13fdda419427fbb283285ec7250650bf0e0a0ca13f5d8419427ebb643284ff76086509faec10ca1db948219427f396c8a84fe71d91509fae8312a13f9cc625427f388c4a84fe76909509f8ed212a1afd92425427f3b084a86bf6410950dd8c4212a13f9d8325427e3b064a86ec620c9509fae830aa13f9c8615427f3b682a86f461d05509f8ed20aa1afd92415427e3b282a85ec7250550bf0e0a0aa13f9d8415435fb2082a86f461105509fced90aa1bd187215427f3b042a84fc760855 else 0x10dfacb210217f9ce420437f31c84086fc6390810bfce1210217f9d832042fe3b064085ff750c810bfaea19021bfd94320437eb2864085ff740c810bfae819021bfd90320437eb2064087ec620c810fdc84190217f9c432042ff38064085fe7294410dfcc528821bf18a51042ff384a2085fe7014410feecb90821fd18f21043fb29e42085ff7508410bfaea10821bfd94210437eb2842085fe7308410bf8e610821bf98c210437e31842087ee5208410fd86410821fd94421043fa18842085fe7008410feaea10821fdd9421043fab2842087f57408410feec810821fd59021043faaa042087f66308410fe8c610821fd94c21043fb21842085fd7494010dfec928021bf59250043bfaa4a00877d5494010bfce528021bf98a500437e314a00877e5294010ef8a5280217f9c650043bf28ca00877c5194010fee4328021fd08650042ff3b0a0085fd7414010efaa8280217f9c450043bf288a0085ff7590010dfecb20021ef552400437e31480087be4290010fe843200217fdd420042feba840086ff6508010dfaca100217fdd020042feba040086ff6408010dfac8100217f9cc20042fe39840087ec3208010bfce210021fb084200427f384c3aa4fe71983549fce7314a93f9c2629527f394c12a4fe73189549fce2312a93f9c0625527f390c2aa4fe70185549fce4302a93f9c4605527e38ac8294fc70590529fae9308a53f9c26114a7eba4c0294fe71980529fce7b2c853f9c76590a7f386cb214fc73596429f8e2b2c853f1c16590af6392a9214fe7198e429fce131c856f5d06390af739487214fe73986429fce130c856f5d06190adeba6c1216fb60982429fce7304853f9c66090abfbaac1215bd7418242df2c0304853f1cd6510a7e382ca214fe7098c429fce7300853f5d3650ca7f38eca194fe70d94329fee8b28653f1c5650ca7e382ca195ee72d9032ddce5b20653f9c7640ca7f386c8194fd7699032d7ec932065afdd1640ca7e38ac8194fc70590329fcec320655f5d4640cb5eb20c8195ee72190329fced2a0653f5da540caf7394a8194ff76550329f8ecaa0657b1c9540cbd732484197ad6490832f9ce721065f390e420caf738c84195ee7090832afaebb08657b9cb610cb7bb0cc2194fd74984329fce3308653f9c2610caf7390c2196f56118432bdce5b0065bed82600ca7eba4c0194fe71980329fce1300655fdd5600cadfba2c0195bc7458032beee2b00657d1c5600cabeba8c0195ee7218032df2c0300653f1c9649467e382c928cfd7498a519fce7314a33f9c2629467fbb48528cfd7690a519feec194a33f5d832947773106528f7751982519fae9304a33f9ca60946dfba2c128f7751582519fce6312a33f9c0625467f3b064a8cfc760c951dd8c4192a33f9c8605467e382c828cfd74980519f8e4b2e833f1c165d)) else (if j<6 then (if j<5 then 0xc837eb2063906fe610c720bfee8b28417f1c565082febaec8106fd65d9020bfce3b2041bf9c764082fe38ac8106fc7159020bfaea320417f9c2540837fbb2a8106fc7655020fd8e4aa0417f1c554083fdb82a8105fc7055020ff0e0aa041bf952630837eaa4c6105fd7518c20bfae8318417f9c4630837eba8c6106fe7418c20dfae831841bf950630837eaa0c6106fe7118c20dfae2318417f5d6430837fb2c86105fe7190c20bfaea21841fb5d432083f73a064107ed740c820fdca819041fb55032083f738864107ed710c820bfaebb08417f5d2610837fb24c2106fd7498420dfaa9308417f5d4610837eb28c2105fd7418420dfac8308417f5d2510837fb24a2106fd6494420dfcc728841bf18e51083f6194a2106fe6194420bfce128841bf98d510837e31aa2107ec3254420bf8e0a88417f5d7410837f31e82106fc63d0420fd865a08417f9c341082ffbac82106fe6390420df8c720841fb0ca41082ffbaa82106fe6350420df8c6a0841fb0c941082fe38282105fd7510420dfcc620841bf18c41083f619082105fe7010420bfaeb988417f5d4310837fb2862105fd740c420dfec818841fb5d421083f6b2842107ed7408420fdac810841fb55021083f729842107ee4308420fdcc210841fb94421083f618842106ff6494020efaa928041bf18e50083f6194a01077e5194020fd843280417fdd640082febac80106ff6590020dfacb20041ef95240083deaa480106fe6390020df8c720041fb0ca40082ff38c80106fe6190020f7c8320041ef10640083f610c80105fd7510020f7aa820041bf98c400837e31880107ec3210020ff08018041bfdd954c43fc382a9886fd5498b10bfae8296217f9c452c42febac85886fd6590b10bfaea19621bf59432c42feba065886fd640cb10bfce219621bf98a51c42feba843886fd6508710dfcc7294217f9c0528437eb2865085fe700ca10feca610c21bf1d6608437e394c1086fe5298210df8a530421bf0ca60842ff394a1086fe6294210ef8a528421fd086508437eb2841085fe7308210bf8e610421fb0c8208437fb2864885fd74d9410bfce5b2821fd9c765043fd386ca085fc7259410bfae832821bfd9764042ffbaac8086ff6559010bf8e4b20217f9db54042ff386a8086ff7655010bfcecaa0217f1d9540437e3b2a8085fc7255010fe8e2aa021fedc154042fe382a8087f87055010bfaeb31021bfd9662042ff39cc4086fd7598810dfaa9310217f5d4620437fb28c4086fd6518810bfae831021bfd90620437eb20c4085fe7318810dfcc631021bf18c62043fb388c4087fa7018810dfaea31021bf5d0620437eaa0c4086fe7118810bf8ed29021bf98e520437e31ca4085fe7614810bfae8290217f9c452042ff380a4085fe7690810bf8ed210217fdd642042febac84086ff65908 else 0xa50dfce9314a1bf5d2629437f38cc5286fd7198a50efaa9214a17f9ce429437f31c852877e5390a50bfce3214a17f9c242942ff39885286fe6310a50bfce0214a17fdd032942feba065286fd640ca50efaa8194a1fb90832942ff38865285fe700ca50dfc8530ca1bf0ca61943bf214a32877c3294650bfce5a0ca1bf98b41943be29683285fe70d0650dfcc520ca1df14a41942fe39283286fe6250650ef8a4a0ca17f1c141942ff39083286fe6210650ef8a420ca17f9c041942ff39e43286fe63c8650bfce190ca17fdd021942feba043286fd6408650efaa810ca17f9cc21942fe39843286fe6308650efca610ca1fb0c8219437f308432877e5108650bfce010ca17f9c642542feba064a86ff640c950bfce2192a1bf1c8615437f210c2a86fc3218550df8c5a0aa1bf18a415437e31282a86fc6210550bfae810aa1bfd90215437e30842a86fc7159050df8e0b20a1df1c554143be382a8286ff7498450df8e1308a17f9c341142fe38282285fe7010450dfaca196817f9c765902ff388cb205fe70d5240bf8e0aa481ef1c554903de382a9205fe7118a40dfcc7294817f9c452902ff380a5205fe7090a40f7ce321481ef94c42902ffba865205fd750ca40dfeca19481bf59432903df2a065207bd540ca40bfce2194817f9c032902febacc3206ff6598640df8cb30c81ef55261902ff394c3206fc6298640f7c8530c81bf9d6619037ebacc3206fe7298640dfca530c81bf14a619037e194c3205fe7294640dfcc528c81ef90a51902ff384a3205fe7014640f786520c81efd9441903de32883207bc6210640f7ca420c81ef14841903de19083205ff7508640bfaea10c81bfd94219037eb2843207bd5408640bfce610c817f1cc219037f31843207be4308640fdca410c81fb0c821902ff380432077f5494240efaa9284817f9ca509037f314a12077e5294240ef8a528481ef90a50903de214a1205fe7194240dfcc328481df94650903be28ca1207be4194240f7883284817f9c4509037f308a12077e5114240f7882284817f9c452502feba864a06ff650c940bfce219281bfdd4615037e3a8c2a06fc7218540dfca430a81bf148615037e190c2a06fc6294540bfaea10a81bfd9421503de392a8207bc7055040dfcc7290817f9c052103df29c84206fd650c840f7aa8190817f9c0321037e194c0205fe7294040dfcc528081df14a50103df214a0206ff7655320bf8e2aa641fe1c154c837f2a4c7906fd5498f20bfaeb21e41bf59643c82ff38c87905fd7510f20dfeeb30e41bf55261c837e39cc3906fe5398720dfc8730e417f5d251c837eb24a3906fe6394720dfcc328e41bf98d51c82febae83906fe63d0720bfeeb20e41bf98e41c82ffbaa83906fe6350720bfaea20e41bf98c41c82febae63905fd750c720dfaca18e417f5d031) else (if j<7 then 0x5537e30ec0aa5fe7218154df8c4302a97f9c4605537e308c0aa6fe7218154df8e4302a9bf9c4605537e388c0aa6fc7159052dfee0b20a5bf1c16414b7fba4c2296ff7098452df8e1308a5bfdd26014b7e3a4c0296ff7198052df8e3300a57f9c76590afe382a9215fe7118e42bfaeb30c85bfd966190aff39cc3216fc6398642bfce130c85bf5d66190b7f39cc3216fe5398642dfce130c85bf5c26190aff38ec1216fe61d8242dfaa930485bf94e6090b7f21cc1215ff7558242bfce230485bf9846090b7f29cc0215ff7459432bf8e2b28657f1c1650cafebaec8196fd65d9032bfce3b2065bf9c7640caff384c8195fc7159032bf8e0b2065bf1c5640cb7fb82c8196fc7059032bfaea320657f9c2540cb7fbb2a8196fc7655032efacaaa065fb1c9540cafe38aa8195fc7055032fdacb21065fb9c6420cafebaec2195fd7498432dfec930865fb90a610caff384c2196fd7498432dfaa930865bf9c2610cb7eb84c2195fc7058432bfaea30865bf594610cafeba0c2196fd6418432bfaebb0065bf597600cafeba6c0196fd64d8032bfce3b0065bf987600cb7f2a4c0196fd5498032bfee8b00657f1c5600cafeba8c0196fd6518032bfae830065bf990600cb7eb20c0195fe7118032dfcc230065bf584600cafeba4c528dfe7098a51dfae9314a37f9ce429477f31c8528dfe7090a51efaea194a37fdd032946feba06528efd640ca51fdc84194a37f9c432946ff3806528dfd7498251dfae9304a3bf90a609477e194c128dff7458251bfce0192a3bf1c8605477e190c0a8eff7059051df8e0b20a3bf98e52d06ff380a5a0efd650cb41bfce019683bfdd660d077e3acc1a0efc7298341dfca530683bf14a60d077e194c1a0dfe7014a41dfeca194837f9c0329077e31ca4a0dfe7014941dfeca192837f9c0325077fba8c0a0efc7518141df8e430283bf948605077e290c0a0efc3218141dfcc7290837f9c0521077eb286420dfe700c841dfeeb30083bf1d6601077e394c020efe5298041df8a530083bf0ca601077fbacc190efe5398321bf8e6b28437f1c165086fe39ac810dfc7059021dfee0b2043bf1c1640877fbb2a810efc7655021bf8e6aa043fb1c954087fa38aa810dfc7055021dfaa9318437f5d4630877eb28c610dfd7418c21dfac8318437f9c4630877eba8c610efd7418c21dfaa831843bf9c463086ffbac8610dfd7590c21dfecb21843bf59643086ff3848610fee4394821fdaea19043fb59432087f6ba06410fed640c821fdaa819043fb9c4320877e31ca210fec3294421dfeca18843bf59431087f72906210ff6510c421bfaebb0043bf59760086feba6c010efd64d8021bfce3b0043bf552600877f29cc010efe4398021df863300437f5d4600877eb28c010dfd7418021dfac8300437f9c460086feba4c5285fe7198 else (if j<8 then 0x8020081f900d501eb81dc01ca81bb01b581ac01a4819b00398193818c0186817f016f8168016081530145813e0138812d01238118010c80fd00ef80e600de80d500cf80c400bc80b100a7809e00988091008780800076806d00658058004e80410039803000248019000d80003ff390c0aa7fc7218154ffce2302a9ff1c460553fe3b2a8197fc7155032ffee0aa065ff1c1540cbfeaa0c2197fe54d8032ffaa9b0065ff950600cbfeaa0c0197ff740ca51ff8e2194a3ffdc032947fe3806528fff700c951ff8e0192a3ffdd432d07feba865a0fff700cb41ffce019683ff5c032d07fe38065a0fff750ca41ffaea19483ffdc032907ff3806520ffd700ca41ff8e019483ffdd432507feba864a0fff700c941ffce019283ff5c032507fe38064a0fff750c841ffaea19083ffdc032107ff3806420ffd700c841ff8e019083ff1d954087fe39aa810fff7055021ff8e0aa043ff55063087feaa6c010ffd5418021ffce3214a1ff0cb41943fe19483287fc3250650ff86420ca1ff90c21943fe18843287fc32d0550ff86520aa1ff0c941543fe19082a87fd760ca40ffaea19481ff9c432903fe194c3207fe7294640ff86528c81ff9c251903ff29843207fc3294240ff84328481ff9ca51503fe194a2a07fd750c840ff86528081ff1cd54c83fe38aa9907fe4394720ffca7a0e41ff94e41c83ff29a83907fe5310720ffaa818e41ff94431c83fe3b2a8107fc7355020ff8e2aa041ff1c154083ff2a0c6107fd5418c20ffaa830841ffd9251083fe31ca2107fe4394420ff8c328841ff18d51083ffb2e82107fd65d0420ffcc7a0841ff18f41083ff29e82107ff6590420ffacb20841ff98e41083fe31c82107fe5390420ffecaa0841ff59541083ff31a82107fc6350420ffca6a0841ffd9441083feb2882107fe6310420ff8c620841ff94c41083feaa062107fe510c420ffe8328041ff90650083fea0ca0107fc4194020ffca320041ff95030083feaa060107fe510c020ffaa218041ffd0430083ff20860107fd410c020ff88218041ff1c954c43feaa065887fc3294710ffaea19421ff0ca50843ff396ca087fe70d9410ff8ecaa021ff1c954043fe382a8087fd7518810ffeca31021ff5d062043feaa0c4087fc6318810ffce231021ffd9252043feb24a4087fe6394810ff8c729021ffd9052043feb20a4087ff6590810ff8c721021ff94e42043ff3b064087fd760c810ffaea19021ffd9432043feb2864087fd740c810ffec819021ff59032043feaa064087fe710c810ff8c528821ff0ca51043ffb2842087fc6308410ffca610821ff18a50043ff214a0087fc3294010ff84328021ff94a40043fe29480087fc3290010ffeca10021ff55020043ff28840086fc6318954df8c430aa9bf1c8615537fb80c2aa6fc7018554bfce5b02a97f9c76 else 0x1f03690e608e5701238db78e4d84a10e4601238e3e8186818682608e350e25864c8e200e1883b889ed05850e0b0e018dfa0a6a881d0dec83c78de30dcc8ddb8dd403690dcc8dbf0db788300db00da880bc82bd8da1047f0d978d8a0d828d750d6f8d680d5e80bc80bc8d4f0d45835083c78d380d2a835083508350818c03508d210d19873a8d100d088cff0cf78cf0073a8ae80ce68cdd0cb7043d0cd38cca0cbe8cb707f58ca78ca00c948bff8c870c7d8c760c668c5f0c538c4608818c3e86768c350c298c200c1687f583870c090bff8bf80bea8387025188158be30bd78bd00676840f8bc682fd82260bb70bad8ba80b9c83c78a0583cd022602260b9505b98b878b7e0b6e8b048b610b53823502170b4407f58b3a8b2b0b1b8b0c0b0482fd8350822b8afb03cd0aef8ae80ada8ad10acb8ac00ab68aad0aa58a9a0a8e8a830a7b8a720a6a8a5f0a538a48030a830a83b88a408a39031f0a318a240a1a88908a0d02350a0582350235021709fe09f489ed09e3873a873a821189d2076409c8889081b589bf01b589b5813889ae09a6899b099382350980097888658971096588908123895c010c8954894f08300945893c0934873a8260892b091f821e8912090088f508eb88e408d883be08cf044488bd873a88b608ac88818251825188a5089f8896089088890881887c0874886b0865839f8858084c812388430251838708398350883008300824881d081580bc83b8880e080487fb03c787f587e803b8831f0369031207dc87d507cb822603be038707be07b487ab079f8790025187868251873a877b073a873a876d876407588606074d074587400576073a8735072b86a987200716871107038235021e86f606ea86e104cc86d586c806bc86b3054c86a980cf869e0698868d06838676867c06768260866d0663864c85850039865403b8864c84fa84518645058506358451854c843d04fa862e0626861b060d860605fa85f105b005e385da05d0842485c105b985b005aa85a3059d8596058a858504fa857d8576056e8565055985520552054c845185430535852804b20451817f051e851504b2050d842e050204cc84b2042e04fa84b204cc84ed04e384cc84d604cc84b204c104b984b2042e04a684a1049784900488847f0475846c046284570451845183508350844c04448039843d0435842e042484190251840f8226038703870387040203f883ed03e583de03d483cd013e03c783be03b883a9039f8394038c8387038700bc8350837f818683780370831f0369035d83560350813882fd83470123833b825183320328831f031203198312030a82e9030302fd82f802f082e902e182d402cc82cc82c502bd82b6029f82ae82a7029f8298028e827382738281027382680260825702518246023a8235022b82008226021e8217021182)))) else (if j<14 then (if j<11 then (if j<10 then 0x2f2025a01a2010a0091ffb9ff01fe69fdb1fd39fc81fbc9fb11fa99f9c1f909f871f7d9f701f649f571f4d9f309f401f309f271f199f121f0a9f031ef79eee1ee29ed91ecf9ec61ebc84b21eb51ead9a449ea01e909e851e739e681e569e491e3f9e341e269e1d1e119e021df69deb1dd99dc41dba9dad1da39d9a1d8a9d811d511d5a9d5a9d739d641d5a9d511d479d3c1d309d251d179d0c1cfe9cf71ced9ce01cd09cc51cb79ca21c8e9c811c719c681c569c491c3d9bc39c2e1c1c9bcd1c0b1bfb9bec1bdc9bcd1bc39bb21ba09b8f1b7d9b6e1b5c9b4b1b399b2a1b209b111b099b001af498f79aed1ae59ab79ad61acc9ac11ab79aaa1a9e9a951a879a7a1a709a651a5b9a4e1a449a3d1a339a2a1a1c9a151a0599f819e699dd19d399c819be99b119a3999c198e99811975996a195e9953194999421938987c12c4992d19219918190c98ff18f798f018e898e118d5950b18ce18c498b918af98a61892988b0be31883987c187083de18631855984a183c80911833182798201814980917fb97f217e4932a14d917d917cb97be17b097a5179b9792178097731763975601ac174e974317399728171a970916f996e616dc96d316c796be16b496ab16a1968e16829679166d96621658964d0fa3964381459638163096231613960615fc95f115e195d815cc95bd15b195a6158e957b156f9560155295431535952a1518950b14ff94f414e080e614d914cb94c214b894b114a59498148c948314759468145a9365144d143f94340080142a941b140f940413f693e713d793ce13c493b913ad935213a6139c934a938f1383937a136c9365135993520b53934a93431337932a131e931e93170d19930992fa12ec92e112d792cc12c492bb12a9929e12928030128b127d83de126c125e803012530fad02518e2003c7822602119249889082fd923c123492251219920e120491f9088191ef899391e611de8745886591d3081d03c785850645013891c991ba11b289a6886591a903c783c7864503c791a19196059d81239190919091870260917d9170116891611155914c1144913f064511319126111e91110d6f9109843d1086110010f490e910dd90d610d090c910bf90b210a69099108f8552108604cc9078906f055210678d6f8606105c104c902e104110379037902e102090190d6f87f58a0d0ddb90119008037f90008ff70feb8fe2024601a483508fd88fcf0186835083690fc78fc78fc00fb68251837f8fad0186818683780fa38f9c031f0369035d812382118f8c8f830369013e0a7b8f3b0a7b8cdd0f7b8f7407f58f6c8f63016088908f0588eb82118f5788300f4e02bd8f448f3b0a6a8f338a408f2a02810f1a82680f1302ae8f0588300efc0cd38b3a8ef08ee50ed78ece0cd38ebe881d0eaf0ea18e960e8a83b88e830e778e6c03 else 0xeb33dfb3d233c8b3bf33afb3a230fa3398b3913381b378336eb35f334fb33e3332b329331db3123306b2f932a832e9b2dc32ceb2c132b5b2a8329eb295326d3289b27e3276b276b26d3261b258324ab23d31fdb22fb2223216b20931fdb1f231e4b1d531c7b1bc31b0b1a33197b18c317eb167b1733167b15e3154b1493139b1323120b1133107b0fa30f0b0e530ddb0d030c4b0bb30adb0a43094b08b307fb0763076306eb065305bb0503042b0351accb029b0203012afff2fefafe22fd4afc72fb5afaa2f9eaf8f2f83af782f6caf612f57af4a2f3eaf332f29af1c2f10af032ef9aeec2edeaecf2ec1aeb62ea8ae9d2e8fae822e74ae652e59ae4e2e4e2e44ae392cef2e2fae262e1aae112e05adf4adfc2df4ade92879addfa3b2add62dceaabdadc52dbbadb02da4ad9b2d91ad91a3b2ad8a2d80ad772d6d83c7a3b2ad64245e2d5aad4d2d3fad342d28ad1b2d11abe7ad042cf6acef2ce7acde2cd0acc32cb5aca62c94ac872c73ac602c54ac4d2c41ac362c2aac212c13ac082bfaabf32bf32be7abd82bc8abc12bb9abae2b9eab932495ab81ab7a2b72ab652b59ab4c2b3cab2b2b1fab142b06aaf52ae7aadc2ad2aac5271d2abdaab42aa4aa952a85aa782a68aa5b2a4baa3e2a36aa2d2a1baa0a1fa9aa00a9f729e7a294a9de18e8a9d2a9c729b5a9ac18c4a9a0a995298ba974296ca95b294ba9442936a92d291ba30820f322fca2f1291228faa3a1a8ef28dda8ce17f228c4a8b728aba8a02888a881245e287998f7a8722872286aa8612851a846283aa82f2823a812280491dea7fd26d727f3a6c627ea27e2a7cb27bfa7b627aea7a52799a79021e42780a779276fa7662754a74b273ba72e14b12724a71d271591de82e1a6d7270e270e2702a6f926efa6e811dea6dea6d726cda6c6250ca6bea6b526a426aba6a42698a68f2683a67c266ea663265ba652245e2646a639262ba6162608a5fb25efa52725de25d0a5bf25b7a5aa25a0a5912589a5800be3256ca55b138f248e254ba53e252e9b09a527245e251da514250ca4fd008024eda4e002fda4cea4c524bba4b2248e24aaa49f249592c4a48e247ea4732221a465a465a45e11dea456a44d0aa5a441a436242ca4212417a0f3240e240293a613a623fb23f1a3e423d8928b23cf23c1a3ba23b2a3a923a1a398238ca37d23738f8323642352a345233ba33021362324a1a7231b2311a0f3230822fca2f122e5a2ce22c4a2bb22ada29c2294a28b227fa1362276226aa261224da2442236a2292221a2102208a1fb21ed8f7421e421d4a1cb21c1a1b821aea1a7219da194218aa18114d92171a164215ca151213f93a62136212c9fa9a1210be32113a10820fca0f320e9a0e020d6a0c320b598f791dea0aa209e98e8a09518ce2083a0722064a05b20518be3188b187c2048203aa0) else (if j<12 then 0x8a4201450201050410074bb8201450401d2eec705180fb8a7481450402d2051008041014402010b0504143c10203010b050416b82c1410401000d0c04342026e0104100a1c10044d20401100200231c24400030902000c4007480810348c7a387040e8e1c00309a329080015443698228e1c60102000c0804358c005ae29040010103c08251c0060426010010018c200840a0201a66304001c100028304090a00109834201020d0c105020d14040c1824040008504020818000830602040c18340032663080412b8018c28105040a000c8c00210082302100805b99a8c1060002666ea304180804003c402010d0f121c8c0030d05a62387148c08103d2ee290508231808048c104d201ee0508231808048c00405ee29d22314108c0030d23040c000a8eb8345040f08440c5034426a3040c0c040030f070001101040300041166a3001004368c004030187a300143400207000824340832300020c108c3430123000c24102c0040706042600140800042c40400510d0b8318200d44084010d510b83150c08103c3000d0c0b0c9c2c40901000c40002031100021000402060204090bc3001c130c00284060b04c300160d443c30b010a0c003c306000c0d0c9c3c30b430a0c3004190c005030c000c300020c0183001031c80c140050143270f1244310c3c402014300110c1020143000c260c2c300830d0c04002100b09b810043830c0b0c00403430c6e010f83001ac800043b201000c180400300430b0c3c202c343000f0d0c302c30f43000eb8010c284ae08010243001832b8043d0c00606012743001420080430227010010042c20201050c0f142c3c9c981450502083408040040805080c081430902050c200020f272601109c981430d26010c1000069e9814604000501a7a6831c2410029c0e9814048510905a701a6831c142026604050010210c0836604c30010350c103090d000c00302090c000c4c083c2f0c989c72627050c0a0c003030401a700101810069c00144068300020e0c00203a700051014080400144ae0200c30a14441c182814503060209a6c3001c1008189f0c006510c050f109c980430b2726011014102040f03050014060c0030900050c10141198400041166830010140020127000c149e0c004100c000c0c4000304430d050b1000981434302270c052618202408144040009f2ee05182414003430d0504110c449c14005030f07060117cbb8a40c145d2ae090400011b754374ab73f3735b728371ab70b36fbb6e836dab6cb36b9b6aa3698b68d367fb66e3662b6533645b6363628b55bb6193609b60035f2b597b55bb5e33597b5d3b5c435b6b55bb5a73597b5883576b569355bb54c353cb5313523b5163506b4f534e9b4da34ceb4bd34b1b4a0348eb4833479b46c3462b4533443b43c3430b4233415b40c33f6b3 else (if j<13 then 0xc50172ee080515c807b814220c67202080110201405b9c80a0c7040005a7a609831c144fb825ca0c603f2ee09051417cbb8260c50310000c4c2c9d0c9850527094326141526cab90c52706430010060c3c30406040f0c04083030a020104103408241000061c70210080c08403040100d20283181298403048783000c403298040e1c610040c0010010c083090f000c24280030a0201a6c3001a0c103030b140c0e0c080030300010c190c00084060a0800430218183000310140c0800431828002430a000c042b0c0040604010c000f831f4830140040a0201100c001818280840300060987860510303c14311878605121e181430308050f1031181430c050f0c0d1c143c403090c02100c14203c409474605100c251d181454746050c1018003c342c047070b010c000c3418045040087058601182c061c084040b000c4c103008042e1c7010d0b0c2c182004005130f0d06010018242c4030201000b10082404282c50206000b100c200804404000805020118241c04004000b010c440c0034180460800010c1820140804506010b0c0c24402c4040600080201051c240408104000d08000804103450900050c100824061c00601048600100c1820241c0814704000c0f0105181030003c04146040003080205011c200814044c7060004c601051c100020240804147c7040009c601051c04001430d0901001008061e188c50602050c2404161e188c60103080f103c142011103080f1404308c3c40105470f10208c0830b010823021404208c300850501030c0214243008300010c02101830083090105080f1414051d188c50b0947234614090c0030943000c010c2830dae010b43001834190c0040400050802011804000830602010c0c20081440300020c24220c084290400080103020521460c200840bc30802109d0c000840910020c44080030029010208141008003b202030429100508002444400830408050c10a4000c20500c3020a1044000830002082404203c4110c050f1020980430b27030210a444200c0850400290802051813b803c80c0814a4829720803001408041400403020c0c44100814305030100051010000422440814a480891020c142244084090b010c080420108830210002020008040c04202c3080b0824202c3110283001040082060904c30200181b0c1008005010c830f10241434084020183001042c820140050983000c0c2c0430600010c08990c9c4020026431000042110402010010189c04190c0052743000c200e44084040d000b910118049d0c98409274326102c089c990c5050b01279126431c082c043440401d20205154410202c161c605085102102c2144161c50402050b00140410203140408081420204080f4808144020105870f14100a1c14487050810074bb8301460401ee08d205180b4 else 0x60001100205259b0c001040a660005109f0c981000505430d00101440300040dc3270010169d0c004050d01040c020043272414310c340050d0c0100100804129c0050201a70004170c30009840508002643140b0c9800401a710050014140400305040201001018103040002c9c047040f1002270518100800404100166000514403c04220c0010705a7100010069b0c1000505260a01a6c3001c1410280004527050026011410402c3c082800149c9924b0410020a0005272649240416990c0050f0105ae0800431c002814210c08604050a00b243021c9810170c9c006260527430016c8280416b8310c0080f01040ac30018349a0c003c50401a60c0514149c10040834020c3090d010b0c10343c149c046010f05041000043c104010c000c102c009c4050427000b0c011810303c9c145040c0010102804159a0c006040f010a0005183c04320c001062601052783001810000c9c14306272603040014349c004040b0401000c05271c1030009c14505270c0010140c10419ac81460410030c00b2051c30100c0040149c704660005109e0c00104270166000414149c0c001050805020c2c2008044040008020105183020049c2c501000d05109c084004340062700010c140804002c50d0b010c342c14300010d0c149d0c003450b0f0127260518050c9c9814527050f0c1000342c0414604000f0d0205011c201000042c146a601020500144008001447210a600051434000430f270104109c102014003d2434804270b0d0514043440140050205080d0c08100020146260a01050466c3002098159b0c00106430127000514110c00204040005c7c6011b0d1c00305040001c7c6431c082e1e188c50b02a38786142c0c203c40b02a30c0f14098c002c48704000110080400300090102081408060c104d2040110c700831c0c002030110020010260c103040100838714042820401000a102e1e18044028709000186191c500030914000c041008008c501a30200102c8c283000a082c074b38288c60100a30402148c0800304ce01462300191c8c00306230002102c200a8c2850904a3870014268c221800523000a0c080020610000c18008c0841410ce8700231a1c1840080050cce010f230018051c8c0040b0823021008073a8c0028604060f0010111c00302010a63001418082410042800704ce08000a1738008c284ce04000a13391804a41000606040b0c103c00302c38700102c403c30203000f102c0b0c283c50206000f100432243c409430d0f12190c0034700050c061e1a0c401830c0f102d0c9c3c4020c0f0c14100004200a0c70b08430211b8002030308000c00300836e02000110c9ba0c00205b2040801102ec83008405090c02101030083ae0b430a102016b926c8090c77200010db820040a0c00605080201100c1404203))) else (if j<16 then (if j<15 then 0x80d10221d8c103450d290800100a8c3400429082300101440080040d23020c8c340030400a6a30d081a8c021ca4343c207a329000d0814a414080410021c8c80405000d0815461c129800228c34851a6a3870d081808998c344022600630d14201040a4340060c0408001040a42010005040d0b016347001c0a98058c0050204a66300143408042c2800998c80d000b010a47026304262a998c100040a0f010463001804a4201040d08010010500400a4208c107002923041010002834998c6000d0a630804261d8c001028463000a0410048c3000410002308041414408c3400505100d230414041000088c3461008290d00151c3c228c340062308000c148c3400405020400230c188c203c040040087230f01020d14083c049a8c346870d0b020f0aa3000126281030083e8c00283498904a601230c0d18103c228c00343072600a30d103404002c28109a8c804000a0d26a31810029834145d20108000d6ea31f49b8283c0410028c8d204290f01000c0520a4140810008c2070001d20d086ea31f49b82804000a8c70a000504476ea31c1408a430404d20108000d6ea32349b898041008028c8260a000547046ea3234810a407b80020148050204002347291c100008074835ba8c8d246266e01c700a32098280014111dba8c804290a01c6d2051c048c30104080200a32629041c3c1004300230804108c3c1008005100d000c14003031004070d0c00231c05980010414230c00041400348c104040d0023050c19983c8c0010510010d021010000804a434602a30001040b1a8c1000344040f01290d14044000344040205000d0818340820144000d010c1420041040802050d101000081420346a3000d0c041028168c08007020a05a300041b48a40804100020148020d0504100008201440104d202051698040014404470b29230d180010091c8c34600a30d0d1810059a8c00605664600a3041842198c100050d0b0a51011434082d44045040200430d1408990c344430f0d0c040800404010049040b143c04090c0050a430402103c04290c00504010b0c830d1804004030801000c2010043c30f000c2c310d243c50001040c04303c1440d010c050015c83004004050f83001015b83c062428120c00900010b0c042c3030b01000c3d0c35243050a0f0104c3001814283c030c106000143040f142010000814046050d0b01114414303c0452700050c090c9c981450f6702010514002011980414667660501120dc8059c00146a7a60a0105142008100014046a7a6040001051a9e9a0c28140460508278300169e98140440400050111469c020c10069814851a7a68305011810002c3c049c1470d0c0466270519980014304000227051410009c0440001040d0c66052720103431989c146020401a74300b2052010419806c80814743b2046 else 0x10443000c0c2c30004041008000c081400304430c000c2c043430201130b1020044c2c401130b0c402c00040851004020010400804340050001020c40102e1c000460102100d00142c100430800010d10402c040800510000b01020a18003c2804202c6040a0210070805000649281c34402c000860200010b630a18030c28102c510000a0289010d0b2010401c2c00046040a830705000689202c000431304020b010c1b451804304040c000f0a05011c080420305460108104c10340024082c04209050d0009010b0f08204c102408011c0470509470d4601181043180028140470f010d0c2c0004084080b020110080434304100c0b0700011c2808042e8d1800708020110000d181c2c0804368d180080c0f0d0110002c043040d100c00118c080030f0401080014098c280041001000c28400810051c007020400470514240810011c1460200010c300014301082302108c142008045010508230214048c30084050b870f01140430143c401c7c6051000050c102c508010b0e0c201408486290508010218a60c214408502040800104c3c150c08206c30b080c0840003051000081020041030a02000110a4149c08045040f0a050027021c142124084042943050800021ec80416b82820010c801040a02c30018a420081440f0802050114a404200814508100502104020081440802010511c807b8201457204020801142414220c0850402890172050a00086e832c160c002040402080511440ca4149c0868304000f0d02290520202c0430508830210a41420080451008050211c810a420045d108830211c81005b81400200a0c90c0801001010a4140020406040c000b83081808201430410290c0b030008202840003010a050283001810200408001460c010008102004149c0a0c00705c6100010a4040814408010205104004202c40008050c34000420405010b081040a43408408290d011010003c200814047040c000f29051804081430b290802011410002c2008a41404801080502110c200814413430c020d1400042124102c602010a4300142000100814501080205100420001447200010d120c14202c4056e010a89020483002404103c020c34627000b080114082c9c980450200c30b10102c28009d0c992480401270b08004326201008042b0c0060a830402102000042c40b51050810a41298061c146050b29510814091c2c144040205470b1404a4202c40b01040c0450a4208c106010229040514102d1c144040b024705142c141036e02010b041450042c1410504a6010805142008143020f0105870b1810042c3014504870b051008a4301440201040bd205181198042014504010b02d2051808a42014404016647290518000804102f481470b290c0510200a8c10a42c60f01040eb8142030502040eb8042c1014563040) else (if j<17 then 0x3080218140824002004683000508c647011c201001181404683c7c6050114100814002034604000a0105141000221814046c30f8900470818242d1f0c00206c7c602050a43011c0b1c2d0c04500c6c30847171f18050c405c7c6014314148c00084a30b8702102c088c4c3c50201130f1008042c4c3c563021300118c4c00363020f130014360e1c084000102101030040036e14000810080400404004702011015b80400084056e00010210071c004040010020d1c0008404010402001010000840410050008118c102808487020463860a1a1808401028006040a29080014128c2820005ce29020423001850400800414ce1000230a1b38083c10280060023020e8c0008308a300021118051c8c28006000a0508230218002ca68c28086a3000a052908021c1018200a8c00a4288a30a002908021800a41428061c108e1890408510a00a302878624401c08280050200100c051c8c103c5100002230a1450408c280050823000a133840081028006141000230a142c0800048c286a3000a0f38108c2800510460204290a001c103c0a8d1c280072304020c8c28003000a29040b140814000410282c7050023040217382c28a4098c10008630a000c018c28304010200630a18003c2810085ce100204000a1808401028a51c0070d0263040b01000a218c108c20005000163040a141410098c28006cec60a29026304002017398c102800601040a6300142c040830487020f01130c180008403100c0204121c3c10040008407430406c300490a1c2c003c050e1c0870b000f01430a18290c140004203c70c0a000f43021830002c050c3c287020f0100c30a1820043c3010c430f110c1004403c0814308100289000a050c0f2010030c2840cc6470510102800151e0d1870b870201104c2f0c3c305050c43490f14002806ca9c12bb0c80c010f0511c807b8301457204020c011414320c3c4040c89010f05000a726e832c0b0c20304050a492700430220002806c822bb0c70204010c4c34002c3c20605490c0210000806c82812bb0c80905080f101022240428000815c9ba0cb130b2627c314101428009d0d24988b20108000aaec31c059d98144721001ee670519c810099c0450905678366159c12240598002815c9ba0cb0f01000c044000308000c0c00083038300020c1298002c2008043070c000b08011430020c98105830c000801169a1c40042055104010c0b008387202c049840003062610000c5040300040ac3260012990c0030c000f0a020b01470426432c303d0c28005000c0104102c205030c010800105098002040502041400104098081c3c280072600100c310c002841410000c104008042830010c9880c00430a10002c2804320c3c701000a830c0f1898003c40401000f0c0c303c3000c050c100840003050466000c11980040 else (if j<18 then 0x62923000a24102c4008002862304020b29000a1c103518082ca400288040d460b29000a1c50103c4009240028800490c0f0a14103c2d2400286040d0f860b49000a20102d2428005040d860b49000a1c10200400283c60449010c000a0f1c1412b83c280060504ae10000f0a1c141042b83c280070108c30210292404230c0860504ae000a10021c10212404002808704490108000a021c1412b808280060504ae1000020a1c1412b84008280070408490126000a1c1124049c002b0c9880504ae100a0018141022b8002860504ae2600100a1c141042b89828007870008010c160c10283004086050c000d080119460e1c003020047040f08100a01000c202040040030505080d1001000c1c34004008045040b0c0089010a0f202e242004085040b088900010a022010291c003624051880b0d0c0001142c103c044040c0a01000f182040040840408890a0100021c102a2450051c0070804020d0d242810085ae43020a04001810020c2014086050f29081014103e0c002a24200408a0f0229010514319820100050a0189080d001830043400413010c0810003e240410280874904100a270018a4042c0840801050c50303ca42c042076e04016610a598042040008290204010b1db80008a411980470f0805040229010b2030a4043c2c58700080d1034282010085870d08012315461ca4342050b080a29000d18143020a48c00347050c1029000d18302c28a400346140c0f290108181400a430345040b0a290d001804340030401000d0c104031b8100056e0001046614068c203056e0d00103401b8228c5100801021010a404340020604290100080d181041b8203400608290001046618a4051c00345002901470da3181411b83400547106e0d001435b800a4059860d29230f0008041c34a43c04983060100290d0c142ca40414205040129000d08180004a4361c50d00010805149820098c342c62604000d0b14983400102c50cae040012b820098c40b08ae0400158eb800102c504070d08010c01250c280410082c80c0a89010b0f19240028103c50a0104890d00183034049c4050b510f01160c0414383050c00080119443e0c140450d0c00271000041434309c600051043110c3430009c0414727260400110c1432c8005b202a701129c100030f04a7001008150e98400020543a71434403000041461483051004001816b82810005ae0a0400110d2410289c00627000b0f4901050426249c0124041014987ae02430a04001810090ec800146040205b200431814110c9d240400288ae010a0400149c340414305050c260a89010f1c9c340014305830f0c04001430000598105270c05010d14140004344010a04890d00189c0434003057202000d011408142e0c46e0205048300189c301400345434927000d05180414343040b0900c else 0xd894708111c3624204c602054301150f1814044040008290a021a1e1828048c08623000a04290b021d461c2e1828a4087040c0f024)))))
def g63H8 (j : Nat) : Nat := (if j<9 then (if j<4 then (if j<2 then (if j<1 then 0xd264e5be0a7e00000000000000000000000000000000000000016a86000000000000000090800000fd0c46f7a3a60000000000000000000000000001fb020000000000000000000000018232000000000000000000008c1e000000004312459a0000000000006a12000000000000920c000000000000000000000000000000000001ec3a0000000000000000000000000001cdec0000000000000000000000000000a3ee00000001485c0844000000000000000000008645273d036800000000000048ea00000000000000000000000000000001a0f2000000000000000000000001458e4a220000edf46909ec2e4d5b169e00000000000000018d4e00000000000000000000000000000000000120b80000000000000000422800000000000000002d10000000000000000000000001b9a544e40001e60bdaf8000000000000000000000001d74c000000008afc0000000000018a04000000000000000007ce00016376000126280000000000000000000000000000000000000001a538000124ae00000001c8820000000000000000000000000000000000000000000000000000000000000001c8880000000000000000ede606660000000000000000000147c600000000000002bcc9c40000000000000000000000000c5d5d260000fb9a00000000000061c4000000000000000082b400000000000083640000000000000000000000000000b21000000000000000000000000000000000000000000000000128c9261a0000edc200000001d594000000000000000000000000000000000000000000000000ea7741a80000000000000000000000000001222e000157d60000000000000000bb6000000000000000000000000000000000ecc80000e0e00000000000014586000000000000000000000000e215e0d3c60000000000000000004bde00000001b6f600000001c6f000000001a54800000001abac0000000000000000000000000001427a286a00000000000000016de200000000018420000400002000001000210880200420200230840110020000200041308080000020000018005080000100100420088411002000040100000006008000018201006000000000000006700c2810c0300c00000420006020000000412002000020080200800000000080420004100405000000802000001004000002100060100a010c200882100020008020042100005208010004300021108001044008c0000c010042000021180201046310041000030002021c00008a0000202100118000200800800001860080020800000440084020000310401080000048028862008000000008440088450080018463000000000000020080001002400002100001844000001010821842210401084000000000c020a021 else 0x21ab63990484000000000000000000000000000000000000000000000000000000000000c0bf61be00000000000000000000000000000000000126d8000066a4000000004532000000000000333c0000000000000000ad8000000000000035320000a113ca7b2da1745c000000000000000000000000000000000000e4de0000c9aee25c000000000d45828000000000c3220000000000000001bdf1a36a00000000000000000000a49c000066bbc10fcbc00000000000000001232c000000000000000000000000000000000000000000000000000000000001b7460000000000000000a24e000000000001da10832400000000000122c72d12000000000001b62e0001632e00000000000000000000000000000000000000000000000000000000000000000000c4900000000000000000000000012dae00000000000000000a30000027e8000000000000000022700000ed5200000001c2d20000000000000000410000000000000000000001401c0000000000000001069a88ff11140000000000000000000000000000000000000001dafa0000000156b5c3820000000051480000000000010b44000000000000cb343c1cc0760000000060980001041e00000000000004880000000000000001f91e0000000193920000000000018c80445c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b134f27c000066d2000000000b7a000000000000000000000000000000000000000000000000000000000000f1640000000000008c3200000000f95800000001078a000000000001800a00000000000069ca00000000000000000000471400000000000000003968d398000000000001278600000000000000000000000000000000b1a40001ea1c0000000000000000000000000000000000000001a73a000000000000000000000001c3d60000000000000c3cd3b400000000000000000000674c0001036c0000000000000000000000000000000000000001c3872c48000000000001e04a000000000000000000000000c4c8000000001bcca6461339437a0000000000008d9a8b9c000041a200000000000061440001c918e423310e0000000000000000000162be0000000000003a2800000000000000000000000000004a380000000135fa000000000000396a07118ca306e8142c315dadc66cf2000000000001f01691ae0000000000000000000000000001e6cc0000000000000000000000000000000000014582948c2092000177c7eaba6be400000000892e00000000000000016c9c00000000e7e00000000049b6219a000000000000000000000000000000000000000000000001299f302d22612b2fe7d7e6a20000000109fa00000000c6c00001e570) else (if j<3 then 0x183dcc5b5e91c0001e78c00000000f686ea260001d9a8000018cf4c2000000000000000000d40244c00000000000000014890000000012b2800000000a90e405402e400000000000042ce676e00000000000042344dac0000000000000000000000000000633600000001cb500000000000000001b7320000000060060000000000000000a4f2000000018dcc0000a26e0000000000000001c70400000000000000000000000000000000000000000000000147400000000000000000000000000000000000016b240000000000000a008531826200000000000168660000000000000000024800000001c75e000142c200000000753042b6894cc69720b400000000000000000000000184e000000000d142ab72000000000000000000000000000000000000000000000000000000000000c9780000000000000000000005000000000000000001e93200000001412060d400000000000000000000000000000000000000000001aa2be4054a60aaffe1ca000000000000000000012bd0000000000000000000000000000000000000000000000000000000000000000000000000000069b904b60000000000000000000166c4f397e57a65a04dc0000000000000c1820000000164340000000000000000000101b545b0000000000000000000000000ba1e00000000000000000000ec0c00016ab2000000000000000000000000c71c00000001a65e0001ecf4000005e6000000000001085000000000000181fa000000000000000000000000000092592870000000012bba0000000000000000bbc40c8e000000000000000000004cb400000000aaaa00004746000017c0000000000000000000000000a2aa00000000000000000000000000002a8800002158000000006d07578c000000000288000000000000000000000000000000000000270a0001a8980000000000000000000000000000000000000000000000000000000000000000f3c50a6e00000000000000018a16000000000000000000000a82ac6f2378000000000000000000000000a72cacac0000000000000000000000000000000000000000000000000000000000018154000000000001c966e1480001e6b40001245e00010ba200000000000000000000000000000000d43f2684000000000000c15ac5afc52a0000a1e8000023ae0000239200000000000000018b0c0000000000000001c8ccd26c000000009484000000000000000000000001c8a4c1b6000000000000000000000000000000010050000000000000000141340000000048560000000040620000a83a294a00011ae80991f8d20001242000000001816541620000000000000000000000011438000000000000000086820000000000000000e0a40000000000000000000000000000000000000001433b else 0xe3f000000000d79176e361980000000000000000000000000000000000000000000000000001aaf2000000000000000000008090bdc400000000000000012da600000000000000010a3a000000000000000000000001263000000000eca449a60000000000000000e7be088e0001abd400000001a9ec00000000000000000000000000000000c4500001e3e4000000000000a1fc4b58000000000000413c00000000a1d760c4b5ce00000000000132440000000000000000c904000400000001a580000000011845095150c4585cc8c40000c8d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000889400000000e3ea000000000000000105360000000000000000000000000000000181d80000d3ea0000660c15840000a306f53600000000000000000000000129e0000000000000bbfe00000000e142e43c000000000000000000000000000000000001d2bbcc300001c91400000001cb7e0000a02e0000000000000001eb05868600018d6f0d500000c06ff7bc0000000000000000000000011ab4e4d80000a46bcc92000000000000000000000001ad84000000000000000000000000000000000000c02400000000865520a800000001e7800001826a33fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042938cfc9d1e0000000189380000c7b2000182ae00000000000026b6000000000000000000002be7269c0000000000000000000000000000000000002a08000091e20000000000000000000000000000000000004cf600006366000000000000000195e800000001ea3200000000000000000001a21a0000000000012ad046020001c456aa5686500001359a0000000082380000000000000000000000000000000000000000000000000000000148c29b3000000001abe09631893decc00000000000000001242ecb8a57be0000c59e000000000000a11ca50c289ac12c00000000000169160000000000000a94000000000000000000000000000000018cd200000000000000002ce40000000024120001eb42aa8da6ac000000000001839785c7c55a000000000000000000000000000029820000000000000000a2020000000000000000e96a000123e9077600000000000000000000000000000000000000000000000000000001a31a00000000000000000000007e000000004b200000e504a3b000000000000000000000000000000000000000000000000000000001cd48000000000000000000000000000000000001a41600000000000100ae8dd506aa00000000a7c06556000000010802000000000000000000013850000000000000)) else (if j<6 then (if j<5 then 0xc00f677e000000000000000000000000000000000000038c00012d0e000000000000000000000000a82e00000001c17779f000000000000008f800000000000000000000000036d8495302360000000000002000000000000000000036400aa6000000000000e94000000000000000000000000000000001e5e40000000000000000c4d000010bec0000000000000000000080d00000000000000001a1ce77bac276000000000001466d46ea00000000000000000001a5c20001c7060000000145340001ddefe24a00006bb600b6000000000000000000000000000000000000000000000001ec8c0001e0c6000000013534000000000001277200000000000000002c5a00000001d0c60000448c000000000001f24000013a12000000000000000000000000000000000000000000000001ad6a0000000000000000000146da00014c9e00000001c56c00000000000120d80000000000000000000000000000000000000001c32600000000000000000001f2b200000000000000000000000000016790c462eba4000000000000000162240000000000000000000185a200000000000000000000000000000000000000000000a7cc000000000000000000000000000000000000000160560001ac0e00000000000000000000000000000000000148b400000000665a63400000000000000001a17000002d4aab120000000000000001003600000000000000018bea00000000000000014956000000000000a03a0000000000000001007400000000000000000000000000000001e29e0000000000000000000000000000000000000000000000013608000127ad44b04410000000000000045a4576000001c600000000000000000000000000000000000000000000000000000000357600000000000043020000000000000000000000000000000000000000000000000000008200000000d9e8043f317600000000000000000000297e00000000edd8000000006204c73600000000000000008984000000011aaecb02000000018c440000000000000000000000002a4e0000000000000000000000000000000000000000a2df488087bd53de00014b90000000000000000000000000b66dcc240000000000000000000000000000bb870c560000000000000001943000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a92000000000000000000000c5d800000000000000000000a9e20001cac6ca840000000015ae000000000001e424000000000000000000000000000000000000fcfa0000000183180000000000000000000000000000000000000000000000000001fb0e0000 else 0x19b0800000000000000000000000000000000000000000001acdaa9bc0001e35e00000000000000000000000000000000000000000001a590000000000001ede000000000000000000000000000002ce60001c541c9b2000000000000e156000107b40000680a0000000000000001a7c200000000000000000000000000000000000000000000000000000000000000000000000000016865cd738d600000000000000000000038600000000000000000000000012be3cc8645ce0000000000000000000000004b706ae0000000000001617c000000000000000000000001d552e3a200000ddc00000000000000000000000123aa000053f63898f66600000000000000000000000000010ba800000000000000000000000000000000000000000001dc52000027f2a0fdc846000000000000000000000a4929d400000000000000000000000000000000000124ca000068f00000000000000000d7d40000000000000001cdba0001a7b00000000060da00000000740200000000000000000001e28400000000000000000000000000008df8000000000000839f75a40000000000000000000000000000000182dc00018d940000000000000000000000000001d16a0000000000000000000000000000000000000000000000000000c640000000000001c10800002aec00010981ea4200000000000000000001c6e6000104780001287c0000000187620001e2b80000000188b8000000000000000000000000000107ba00000000000000000000000000000000000000000000831e000000010014000000000000000084a000000001e3c20000000000000000000000000000000000000000000000000001c66474480000000026d0844e307a0000000000000000000000000000000000000000000142ec000000000000000126e4000000000000000000000000000000000000000000019b9cc05e0000000098d400000000000000000000000000000000000000000001c98a000000000000000045cb43ba5cce0000eb0a0000000117c32c16e96800000000000000000000000082740000000000000000886e0000004c00000432000000000000000186c80000000000000000cb0600000001acfa000000000000000000000000000000000001c77400000000609a000000000000000001ae00000000000000000001e75a0000c9c333ae00000001670e000000005b7e0000000000000000000000000000e7a200000000672e0000000005d7a29a0000cb860000000000000000c20ee8e00001d33e0000000000000000000000000000000000000000000000000000000122da000000000000000000000001e22c64000000000000009918000000000000000000010d9e00000000000000000000a552000000000000) else (if j<7 then 0x627c000000000000000005f600000000000000000000000080d600004409c13ec15fe35941f6000000000000000000000001ac660001879200000001e173a7dccdbe00000000000005080000000000000000000041800000000000000000000000000000000075580000000000006d2a000000000000000000000000000000000000e4f6000184c0000000000000a5fe00000000000000000000000000000000149200000001c8540000000000000001513c000000000000000000004361ba26000000000001907d235cecde000000004d8e000000004669c7c542c80000add0000000000000000000016a66000000000001883600000000d7280001a3f9c0080000000000007c19c01b05fd191c40bc0000272b8b0800000000cb79eae80000b3266d0a000182f161adeb542a21460e8625a47f6c14a9f3a8c6000168302720caa800000000816e000000000000b89a0000000000000000000069880000000000000000000000000000000000000000a89fc63bc4da000000018190000052620000000000000000000000000000000000000000b66a00000000000174360000000000001460000000000000ba360000c01f41bd27660000000000000000000000000000000017860001a57c00017aac000000000001025be96e0000cb804a2e000087684cf800000000000000000000000000000000000000000000a6d6a4a8c4ee00000000000000000000000126380000000000000000000156b000004b46000000000000000000000000000000010a5ea38a00000000000000012a3600000000000000000000000000000000ad580000faa2000000000000280e000000000000000000000000000000014d9c000000000000000000000000000000000000000000000000000000004220000000000000000000000000000000000000315e000000000000000000000001e77d4110f79396500000000000000000000167d50c34c9d000000000000000000000000000000000000125cc00000000000000013ddb619cc54e000000000000e08400000001d9c000000001cad20001c0ca6466833e0000439c0000000001f800000000000000010713ebb8000000000001e527e41800000000a92600000000000000004c7c0000e78400000000000000002a1b89a0616a000000000000e5dc0000000000000000000137c4000000000000000000000000000000000000000000016692000000000000000000000000000000000000000000000000000010f4000000000000000000000000000000000000000000000000000000000001a6780000e443a9340001b3b00000000000000000000000000000e4aa00000000000000000000000009920000000080a00000bddeacb0000000000000000000018dbd428c00000000000001ef08a6 else (if j<8 then 0xb4060000c222000000000000000000000000000000000000075c0250000000000000000110760001e946000000000000000085bc000000009a16000140ec00000001bc160000c2402474000109f600000000000000000000e2a400000001865c00000000000000000000000000000000000068f40001e3c000000000000107d800000000008a000000001cbe000000000000000000000000000000000000000000000000000000000000000020e8000189de00010bce00000000000000000000c34200000000000000000000000000000000000000000000000000004bee0000000000000000000000005266000000000001e8ee89540001e69e0000b84a00000001b42a000000000000000000000000421e000000000001a2ac000085840000000000000000c334e6b200000000000000000000000000000000084e0000000000000000000000008700000000000000000000004621c88c53fccc22000000000001298e0001c6140001ab8c0000000000000000c7ede7088bb183fc0000000000007c6ba5c8000000000000000000006c900000000000000000c346a15200000000000142ba491a80cc00000000000000000001115000000000000000000000003800000000edd60000b34400002d040000000149f40000395000010a4081a744e8000012078d1a0001e9d8450f83d9d2a800000001d6420000000000000000000000014b10000000000001765a0000000000000000000000012c400000257ed92e00000000a3b2000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8140000000005e800004ca000000000000000000000000000000000cd7fa9a5dc5800000000000000000001672953b60000000000000001699800000000000000000001a42800000000c32800000000000000006ad800018db40000000000000000000041380000000000012a96000000000001492800000000000000000000000000000000dde4000000000000000148ae0001a0a2ea1400000000000000000000000077d8000000000000fc0800004c580000000000000000000000000000000000000001466a0000f3ef25b80000000000000000000000000000000000000000000000000000000000000000000000000000a0700000000000000000000000000117ecc20000000000000000000000000000000000000000000000000001c594000000000000000000004bf800000000000000000000e2fc00010adc00000000000000000000000000000000ea9e00960000d57dc907e6b1cb660000000002a200000b160000000000000794000000010af000000000000000000000c5e200000000000171320000000000000000000000000000000000000000000000000000000188ce0ac400003902 else 0x230a0000b3b89db80000000000000000000000000000a673e0e4000000012296000000000000000000000000000000000000000004060001455f2ab000000000000000008013495918a1a9fdbab2fc0200000001cade0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed780000000000000000000000010c54000000000000000004ce000029ea00018bda0000000000000000ea9c00000000000000000000a09ecc040000000000000000ecea0000000000000000000000000000000000000000235400000000000000000000000000000000000000000000000000000001ecb6e1960000000000000000000000000000000000000001c4b20001c2faaa7c000000000001c2a000000000086800000000000144646a9a000175f040680000d846d5e2000000000000000000000000000000000001b75a0000000165ee000172aa000000008dde00000000022a000000000000000000000000000000000000000000000001708c0000000000000001476a042c000000010d0c0000000000000000000000000000000000000000000000000000000000000000000000000001db0c000000000001c648000006d400000001cb2c000124fa00000000000000000000000100ce0000000000000000000000000000000000000000000000000000c546000000000000c32000000000000000000000000000000000000000000000000000000000000000000001d7ca0000000000000001205c00000000d682539a00000000000000000000298c000000018bd6000000000000000000006ccc000080800000000000000000000000008067c8840001a20800000001848600000000f4fc0000e226000000000000000000002c60000000000001e53a000150e4000000000000000000000000044400000000ea50000000000001970600000000c03400000001e626ba2be26600000000000000000000000000000000000000000000000000000000000000000001a660000000000000000127188798faf40000000000000000000000000001c4a600000000000000010824000061f00000000000000000fddc0001a150a216000000000000000000000000b86c0000000000000000408e00000000000000000000000000000c08000000000000000000000000e8160000000000000000000000000001497502f26643b0cda0f0000000000000e2cc6848000000000001f7a3e3ec0000000000000001c8dc0219a107a0f4db40000000000001ec0000000000e67400000000000000000000000000000000082a0000000000000000000081940000000000000000484c0000a756348e03be0000000000000000000000000001557e0000)))) else (if j<13 then (if j<11 then (if j<10 then 0x1c930000000000000000000000001ebf600000000000000000001c62bbaaa00014c121b4602b000000001a8be0000000000000001a1f2000000000000d13e0000a2c400000000000000000001a1eb210c000000002b9ec362000000003a04000000018d8a0000c90082582a4600004a62000000000001f7fc000144b80001ebbe000000014b3e000000000000000000000000000000000000bae40000a30c00000000000000000000000000011602d6fc0001c0b26b6000000000000000004bc600000000e5f306f40000f90400000001a344000049a800000000cb8e000000000001c61e00000000adf163fe0000000156690268000049fe0000000000004bf0000157246ab60000000063f40000416c0000c3cb0c0600000000000000000000000000000001b106314ec2e80000a70c000000000000000000008df362e0000046ae000000000000000000000000000000000000000000000000000085da000175540000000066f3abbc00000000000000000000000000000000a28a0000000000000000000000000000000000000000000000000000000000000001c5d400000000000000010aa5c102000000000000000000000001f53f8618000000000000000000000000000000000000000000000000000000000000ab5ba300e838a79b8c7a00000001c876000136a02b944d210ce96d7a000000000000000088e40001a0260000000000006447077b04394d0200000000000000000000000000004186000000000000000000000000000000004043e5e0000000000c840000000138d0000000012a80bc3228d000000000000000016818000002d400000000000000000000000000000001b12e0000f0240000000000000000000089b40000000000016a280000000000000000000000000000000000000000000000000000000008d400008ada4b140000000000000000000000000000246e00000001656a0000000182d80000000000000000000000016af6000000000000000103bd556a0000000000000001e50a000163560000000129100001b78e4ba00001e5280d1c00000001a52c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c82c0000000000000001c9c60001e047c8096c51a6e2000000018a5260e202640000000000004cc60000000000000000000000000000a4e20000000000002c720001944a0000000000000000000000000000000000000000000000000000000000000000ebb427a80000000000000000000000009be40001e11e000000000001c5f800003932000063c60001b6ae0000000000000001cafae39a30ce0000000128bc000000000000000000000000ccbe00000000000000000000000000000000000000000000 else 0x81c20001584c000002ee00000000e726000068260000000000000000000000000000000000018a7800000000000000000000000000000000000000000000000000000000000083f200000000000000000000000000000000c9ce445200000001d5ea00000000000000000000000000000000000000000000000000000001843067590752000000000001509682ea000000000000000000000000e67c0000000052fc000000000000000000000000c030ed26000000000000000000000000000000000000000000000000000000000000000077760000000000000000000175f2000000000000e8b2000000000000000000000000000000000001caea000000000000000000000000000000000000679e0000000000000000000000000000000008de00000000000000000000000000000000e25e0000467a623000000000000000000000e52400000000000000000001c33800016c8a0000c5aa00000000ab6e000000007afd480600000000000000006925a2448acc000000008563a87e2ac9259800010c1a0000daec000000000000e09d67e54c7e00000001b1b2894875628cd40000000000000000000000000000000000000000000000016246a9ba00000000000000000000000000000000000000000000000000000000000000000001427847020000000000011ba4000067718dc5b6a8068d09e40000446dc1b0000000000001edd2000168a800000000000000000000000175b200000000000108600001e20bc4920000000000000001e212000000000000000166fc00000000000000000000000000000001b3b2000000000000000000000000000000000000000000000000000000000001cdce00014a8a000133f00001c20000000000000000000000000000000001e7240000eace00016cba0000000148ac000000008c980000000000000000000000002daa000000000000000000000000c14e000000014d4c000000000001ad34000000000001483388e260f6000000000000b0300000000000000001f9ec0000ebc800000000000000000000000000011451a414a8f67752acf000000000000000000000000183700000000000000000a1b8000000000001c46000000000000000018094000000000000000000000000000000000000000127ae0000000000000000c2a600000001eb380001360c00000001f8f34d6c00000000607800000000000000000000000000000001e073264e00000000000000000001655c98a6662c00000000000000000000000122720000e37e000000000000000000000000000000000000000001c0a515ea0c00000000000169d60000000000000000b5a800000000000000000000c7600000000000000000000000000000000000000000000000000001c78e00000001085a000040ea000121a00000) else (if j<12 then 0x1ac1829360001848a00000000000000000001a5d200000001641c00000000000000000000000000000001cc2600000001b67200002c69e04e8c0200000000000000000000000000000000000044d60000000000000001874a0000000000014ccb4c6c000000000000000000000000000055e6000032b80000000000000000000000000001e05a000000000000000000000000000000000000000000000000000000000ba600000000000000000000000000000000000000016086000000000000000065a80001e506000000012d760000a1e102f6ac3600000000000000000000000007b800000000000112c6c81c00000001e7da0000e7480000000000000000024c440c0000000162fe0000000000000000000126ceea0200000000214c00000000000000000000000000000000000000000001b9b762c000000001eb3b43de00000000c2cb64ffe48e0000000000000000000102e6b67ee088000004c683100000000000000000000000000000097c000000000001088b4976000000016d540000fdf20000000000000000000000000001404800000000813a0000000000000000000000000000000000016d7400000001056486be00000001814a0000c1697d08c2f40000000000000000000000000000f564000000000000000000000000000000006bd20001cdee0000000000000000000000000000000183da000000000000000000000000000000000000000000000000000000000000000000000001ec82000000000000000000000000f6a20000000000000001e136000165220000000000002aee46e17bb40000000089dded080000000000000000000021660001cb1c468a000000000001100e0d660000a512000000012b4a64732d98000000000000000000000000000000000000000000000000000003a40001251600000000000000000000a8f2000000000000000000010a3e000000000001666e0000000000002b005aa6000000000000000000000000ad320b3c48e600000000000141d20000000000000000000000000000000000000000000000000001a4680001e94e00000000000000005586000043e7029800012cd60000000000000000000000019dead423484000000000000000000000000000000000000182d600000000a0dc00000000b9f600000001018c00000000000000000000000000000000000046a977b8000000000000000000002b2a0000000000000000000000000000000000000000000005b2000000000000000000000000000055ee00000c640000000000000000000000000000000000000000882800000000cce00000000000014d7c000000000000a7fc0000000000000000000000018a0600000000c9620000000092ae0000000000000000 else 0xaf80000000000000001c5f4000173dc185a00000000000000000000000000000000000000000000000000000000472200000000a02a49c800000000000000000000000000003dce000000000001cb4c0000000065de0000000000000000000000000000000000000000000000000000000183a800004c2c000000000000000151ba000000010566000000000000000076620000a9ac0dda034a00000000ec0a0000651a00000000000189702d19a4be00010028a38400000000000000000000ccddfb0a4b2600000000000000000000e11ae1220000000000000000223a00000000444800000000000041f40000000129420000000061da2bb347d00000000000000000000000000000000000017d160000000125ece16000018aa000012315a2100000000000000000a4cd440a00000000000000000000000000000001637c00000000000105ac6d8c85b600000000c3ac0001f40400000000289c000000000000c4dc0000000000008b640000000000000000000000012d240000000000000000000000000000000000000000000000000000000000000000cc4200000000000000000001ab4f2d1eed3b4da200016174000000000000000000000000aa8f6d5e000183040000000000000000000000015434000000002bdc0001da44847a000046ec0000606c00000000f48223a00000000000000001a0aa0000000103e20000000000014caa000075c4a7ea0000275400000000000000000000000000000001a34c0000000000000001029000002a2c0000000008000000230e0000000000000000000000000000000000000001e6df85a600000000000121240000000000000000000000004a448944000000002dca0000a3e00000000164820000000080f880200000000186a600000000000176a40000000147f693e189dbc606c688000000000001b72200000000000000000000c282000000006852000000000000000121d40000a65600000000c6910b9200000001a1d00000000000000000000147aa00000001c4b400000000000000000001467e0000000000000000000000000000000000004cc40000000000000000000000000000000129600000000000000000ca6400000000833081ecf2e400000000c93e000000000000000000000000000000000001c316000000016b8400005122000000000001a06000000000000000000001ad86000000014aca0a4c00017b7c06fe00000000b7d14b98000000000000000000000000000000000001099a2c5e0a19a4e6000000000000000002d1e118207c000000016ae2cd56000020de45fb55a000000000000000000000000000000000000000011420ac78000000000000000006957dbe28120000000000000000000000000001d9cbab5c0000000000000000000000000000000000000000)) else (if j<15 then (if j<14 then 0xbb380000000000000000000000000000000000000496000025960000000055f4000144d3d63c0001661600002677d6366bc400000000000000000000000007960000000199f400000000000000000000000000000000000000000000000000000000000000002d1600000000000000000001248000000000000000000001949400000000000166c200000000000000000000a9e600000000000000000000000000005dc20000000000000001a97a0000635b037200000000000000000000000000000000000000000000000000000000217800000000000017b6000048bb2be80000000000000001ca720000834800000000000000000000ea5b0b6800000001855000000000000000000000000000000000890a8b96000000000000000000008cd84c10000000000000603e000000000000000000000001e7440001c394000148a0c81143fa000000000000000185d197820001c002e00d281b006a00000000000000000000000000000000d43d05200000000108da000000000000000000000001c35000010010000000000001410a00000001db040000000000000001a71e0000000000000000000000000000000000000001893a0000000000000000218e0000000000000001c3b4000000012c8800000000000000000001c6bc00000000000000000001e578000000000000043a32e065a400000000000000000000000000002a4a0000000000014380000145032a91066200000000000000000000000000007bbc0000000000000000000123d20000000000000000000089950716a558000000000000ad22000000009a6960e600004d017c454b300000847c0000000000000000473e663400ee000000000000000000000000000000000000e49a0001c044283c000000000001068e0000000028b000000001ea258b1e5920000000000000000000000001a1260001967600000000000000000000000000005ac200000001614692ee00000000000000000000000000018a100001aa9200000000c76c00000000000000000000000000000001142e0001a6ee0001ab36000000000000000000000001c6321bf000015916000000000000e51c000000016256000187f400000001eb560000000000000000000000002bca00000001e922000000000000889200000000000000000001917800000000000000000001a8d8000192e600000001054acb0e000000000000000000000001841a000000000000000000000000000000000000000000000001d3bc000000000000000000000000eb89f07e00006bfe00000000f9f20b18e1280000000000011aa8000133958b7c000049c000000000000000000000e788000000000000000000000001a58a00000000000000004402483400000001eb8200000000000000000000000000010db8e1de0001 else 0x853c000000000000000000000000000000006c4c0000000000000000000000000206000080b000000000e3c80000860506c7c9d2000000000000eaf5ed42000000000000000000000001d454000000000000ad700000000000002a0b0b6c840e000000000000849800000000000000000000000000000000000000000000ed5c66dc00000000000000000000000041e200000001c730000000000001664a0000000000014b7400000000000000000000000000000000fb4200004388000143b60000000000000000000000000000000000000000000000000000000149ee0000000000000000000000014a5c00000000645800000000c56e000167de0000000005920000000058d787e6000065ba00000000476400000000b56e000000000000000000000000000000000000000000000000000000000cce0000a9b0aa7140222bfa00002d64000000000000000000000000000000000000626c0000ccfe086c00000000031d0843c32b21dc00000000000000012bf2000000000000000121b2aab54c2b67ee0000000000016df6000000000da800000001eb41a9bf7b880001d6a788b6000000000000663c00000000663600000000000000000000aaae55ac000000000001e0a6000000000000000000018d8200010d380000000000012698000000000000000000008db6000000000001d2e80001a4f80000000000000000000000000000000000000000000000000001c81fa20c000000010ac20000000000011075acae05c4a03c00000000000000000000000000000000000029020000000000000001e8ec000000008d92000000000000000000000001019200000000a7b60001e33c0000000000000000000024c4e6100000000156e1a3d40000000000000000000000000000000000014805887400000000000000000000000000000000000000000000000000000000000000000000a85800000000000000000000407b8a1e00000001695df08200015400000000000000000000002782000000000000000000004ad6000188720001021c5204000061880001a542000000000000000160fba59c00016575c4d5d2960000000000000000000000010d28000000000001a1e400000000c53e0000744400000000a12e000000000001eda400004d14000000000000000000000001023e000000000000000000000000000000000000000027f000000001e670000000000000000000007bc60000000000000000000000000000000000000000a17e00000001f2ac00000000a02c8cbcc252a7a0000000000000000000000000000000000001aa540000000000000000000000000000000000000000000000000000000000018d47d4240000000000000001818400016436265200000000000000000000000000000000000000000000000000000000) else (if j<16 then 0x1a3c400000000000000000000000167a6000000000000c5600001bdc60000000000000000000182e2000000000000000000000001c032000000000000000000000000836e000000000000000000010568000000000001a2540001c1300000000000000000692b28a200000000000000000000f5680000b446000000000000a58d0abdabf400000000000000000000000000000000000000000000000000000000000027e20001daa429aa00000000000000000000000156da00000000000000000000000000000001aabf84fc000000000000000000000001c6f8000000000000000000000001861c000000000000000000000000000000000001ec28000000000000000000000000000000000000000098a80000eb6200000001a7c9ccb8c28eede400000000000000000001ab9a0000000000000000000000000001e8e800000000000000000000000000000000000182b2000000000000000000000000000000000000000000000000a84a0000000000000001d6e837da680d313000018c380000000000000001a1040000000000000c94ed900001015c0001ecec000000000001e34e0000000000000000012a0000000000000000000124f4000000000000000000000000a3ce000000000001217a0000000038cdba0200000000000000007dbc00000000000000000000000093ce00004c1d574e0000000000000000000000000000000000000000000000010cd00000958a000000000000000000000001e0ba000000000000000000000000000000000000000129720000000000000000000000000000000000000000806400000964000000000000619e218a944fcbd80000000000000000000000000000000000000000000000000001ccee0001001992f40000000000004608000000003488000069e8000000000000000000000001cc4e000000000000000000000000000000000000000000000000000000000000c5117853abfc80c800000000000000000000000000000000000000000000000000000000000000000000e4a2000000000000000000000000000000000000000000000000000000000000000000000001029c0000000000000000000000000000000047f8bb06000000013a9c049f75120000000000000001a42a00000000000000000000000000010bc336f98dc815ec000000002bcc0001091e698764ac00000000f61c0000000000018c532bae0000000000000000000000000001f84800000000000000000000000000000000638e000000000b22000000004d2c000117c8000000000000000000000000827eba9a0000001600000000000000012ca60000e7a4000000000001cde80000000000000000000000000000000000000000e29400000000000000018b5e0000000000000001e9a20000 else (if j<17 then 0x96780000000045180000cdb1ac3e0000000000000000c99d26ca00000000aa3400000001b778000000000000000068d20000000000000000000000000000000000000000a680a622cc7600000000000000004a740000c4ba00000001eab8c1ba000168c0000000000000000000000000000000000000000000000000000000000000000100ac8b6a000000000001ac4600000000a742000000000000d2d60000a0c200000000000000000000f91a0000000000000000000000000001c7320000000000000000a05800000000000000000000000000018140000000000000000000019175e3f600000000000000000000000000000001054c8c96000000000000e750000000010c4a0000000000000000000000000000e5880000000105f0000000008dea00000000000000000001c95f41c8073400000000000000000000000000000000959c0000000000009a0600000000000000000000f7440000823c00014db277d2000000000000c04000000000f2558659063e920000003506000000000000000000000000e4760000000000000000490c0000000000000000000000000000c3320000000000014d300000000000000000000000000000ead5e1fe00000000000000000000000000000000000124a40000000000000000000000000000000006a000004390000000000000000000019a14000000000000000000000000a79cddba0000000000009d2e0000000000000000e8ca0000000000000000000000000001e2a80000000000000001444000000001445400000000e85ec053aa680000000000004d3de89792a60000000000000000000114080000a3b886b8000064ec0000c6fa0001159608aa000000000001c8fa00009cccb07200001930000000000000000000014d97296c00000001a470000000010996000000000000000000000000000000000000000000000000000000004a0e0000000000000000000000000000000000000001861200000000000000000000000000000000000071460000000000000000000000002c6200000001083e4a6a00000000000000000001ea98000000000000000000000000b6ee000000000000000000000000000000000000000000000000000064c200000000862e0000000000000001140a00000000000000000000000153be000000000000000000000000d86600000000000000000000000000000000bab6000000000001413200000000e4ea0001e554b3f40001e74e00000000000089f0000000000000000067fa0000000000000000000000000000000000000001e11400006886000000000001e7ca00000000000000006ae600000001ea58b911f961d59e000000000000000000000000000000000000000192fe0000000000000000000000000000763e00000000000000000001408c0000 else 0x12572000000000000000000000000000000000000000000000000000000000000000074800000000000000000000000014d2e0000e0fe00000000000000010d63830800000000000000000000000000000000000000016821d6440001eb520000000047780000000000000000000049f98879a95a0000000120c06ac10aac00000000000000000000000000000000000000000000854523cc0000486200000000000000000000eca94b32000000000000000000000000000000000000000000000001449400000000e286000000000001851e00000001c92c0001a8fc000083740000000123520000a5ea00000000000000011c7557ce000101a40001064c8aa2000076280001652eac70000000000000000000000000000000000001a9cd0d360000000000000000000000000000000000000000000000000000000000005dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019428000000016d6800018cb20000000000018c7400002426d3f2000161cc000000009452000000000000000000000000000000000000aae40000000107d2ece36a6c00009c0400000001c9120000000000000000c4bc000145c0761a000175aa00000000000000000242000000000000c8220000000000000000000000000000000000000000000000000001ac9a00000000000000000000000000016b76000000000000000000000000000000000000000044f00000000000010d3e287a000000010baaca3c00016738000003d00000000000000000000000000000000116f000000000671a00000000000000000001f3d0a44a00000001786a000000000000000000000000967a4d880000000000000000000022f800000000000000000000ab1a00000000faf02c6a000000000000000000000000000196bc0000000000016b4800000000000000000000000081e60000a7fe0001321f3652)))))
def g63D9 (j : Nat) : Nat := (if j<2 then (if j<1 then 0x750ff50750ff10750ff99250ff59250ff98a50ff90a50ff10a50ff0ca50ff98650ff58650ffd0650ff90650ff50650ff10650ffc8650ff08650ff90950ff10950ff0c950ffd0550ff90550ff50550ff10550ffc8550ff08550ffd0450ff90450ff50450ff10450ff94b40ff14b40ff0cb40ffd9640ff99640ff59640ff19640ffd5240ff55240ff98a40ff18a40ff94a40ff14a40ff90a40ff0ca40ff98640ff18640ff94640ff14640ff08640ff94240ff14240ffd5140ff55140ff94940ff14940ff90940ff0c940ff94540ff14540ff08540ff94840ff14840ff0c840ff94040ff14040ff95320ff55320ff94f20ff90f20ff10f20ff94720ff54720ffd0720ff90720ff50720ff10720ffcc720ff0c720ffd9420ff59420ffd9020ff99020ff59020ff19020ff95020ff55020ff98c20ff18c20ff94c20ff90c20ff10c20ffd8420ff98420ff58420ff18420ff94420ff54420ffd0420ff90420ff50420ff10420ffcc420ff0c420ff94020ff90020ff10020ff0c020ffd5310ff55310ff94b10ff14b10ff90b10ff0cb10ff94710ff14710ff08710ff94a10ff14a10ff0ca10ff94210ff14210ff08210ff94910ff14910ff0c910ffd9410ff99410ff59410ff19410ffd9010ff59010ffd5010ff55010ff98810ff18810ff94810ff14810ff90810ff0c810ff94410ff14410ff08410ff94010ff14010ff90010ff08010bf98754bf98354bf59654bf98a54bf98254bf18954bf18554bf18154bf98054bf59052bf98452bf98052bfd9642bf59642bf98e42bf98642bf98242bf59442bf98c42bf98042bfd9432bf59432bfd9032bf59032fb90832bf98432bf98032bf98351bf59251bf98a51bf98251bf18951bf18151bf59051bf98451bf98051bf59741bf98b41bf98341bfd9641bfd9541bf18941bf18141bf59441bf98841bf98041bf59721bf98f21bf98321bfd9421bf59421bfd9021bf59021bf98c21bf18c21fb94821fb0c821bf98021bf59350bf98750bf59250dfd5250df55250bf98a50df94a50df14a50bf98650df94650df14650bfd9150bf18950bf18550bf59050df55050bf98450df94450bf98050bf59740bf98b40bfd9640bf59640ef95240ef55240bf98a40ef90a40ef10a40bf98640ef90640ef10640bfd9540bf18940bf18540bf59440ef55040bf98840ef90840bf98040bf59720bf59320bf98f20bf98720bfd9420bf59420bfd9020bf59020bf98c20bf18c20fb0c820bf98420fb08420bf59710bf59310bf98b10bf59610bf98a10fd08610bf98210bfd9510bf18910bfd9410bf59410bfd9010bf59010bf98810bf18810fdc8410fd08410cfd5254bb98b51ddd46519fd95419f19541bb18941bed8141be181419f994419f59441af99350af593509f997409f597409fd95109f19510afd9110af19110bb18910 else 0xd4918d1c1910e8c00a9d343222450e24308220818e259040c446c3004514e984831460612c9380063916430003143090bcb711063f2dc441891770908188b2000c8a29d34312291069d305123071214308040c722184834e0190520309649e180188b20a9c003188a706c800a241870c26e06172dc0c3e5b8483103910c1f2dc24883143830c1f2dc44189b88830fefefb3be89f92fe22f803dd0f6bbd8cf557d25f3d74d5f223cd3f2abc88d50bc58f087bf1e9fbbbaee0fb53ec3bad7eabba7ee93ba17e79f9b0e5e7950e49f8dbe23f85fe0bf7ffdf3f7a6dd87731dc3f6cada4f65cd8435e0d6df56bd50b520d3c34d5d2cf46ed13341ccf7b399cd8b324ca532fbcb13294c9cb250c8831fec757100c6cf175c093129c4030d0c153054c22f054c092fe6bedaf8dbd5af1fbb86e95b942e2eb816ddcb6ced75b532d23b422cd8b286c71b106c11afa2bb8ae5ab6daca2affab76a98a986a46a8069dfa686955a495d51a3d68c5a272873a0f27f09f1e7979d827379bca6bb9a6666998ae5f49712594955a52693a24e89272457909e3f78f563ac8e0e3688cfe1d48c222bc8a6a26a88ea21887da1d48692174852e0ff8306083820e0307fadfbb7e49f5b7c59ed87abdd5179a9e3a7845def76e1d737545d2873e1cd67245c5a70e1bfa6f29ba86de1b486c99b266bbdabf6afda8f6929a2167c59b3660d94564018b461f583f5fe97bc5e317475c5d0f45bb919f5af9687595d62749b55fe57555b355f154c541d4d0526547050e54024f2d39b4d7531f4bd92bf4a2126d48d91ff472119f45d914d44910f4432d08d205506440ecffd3f34fa43d988153cf4eff3b3ce9f39d8e383820dca364cd71353cd1f33d8cf632e0b763220c5f30f4c142f74ba62dd8b3f2c3cadf2abcaaf29fca4f287c9f626fc98f256092823a88a521d484520547f31f2879a1d702cd0d907331bf06cc0f2c695197862017a45b9162455914884eb12d048b115042b10083cb0e343640cb43040b342a4099823d08341d6075819805a0138043c03d00f40ed027003d036401b02f803d027003d020403d016005800f401b006c000ff18954ff18554ffd8154ff18154ffd9642ff59642ff55242ff98e42ff18e42ff94e42ff90e42ff98642ff18642ffd8242ff98242ff58242ff18242ff94c42ffd9432ff59432ffd9032ff99032ff59032ff19032ff95032ff55032ffd8432ff98432ff58432ff18432ffd8032ff98032ff58032ff18032ff59251ff98a51ff90a51ff0ca51ff98251ff58251ff0c951ff94b41ff14b41ff0cb41ff94a41ff14a41ff0ca41ff94941ff14941ff0c941ff94841ff14841ff0c841ff94f21ffd9421ff59421ffd9021ff59021ff55021ff98c21ff18c21ff94c21ff90c21ff94421ff0c421ffd8021ff98021ff58021ff18021ffd0750ff9) else (if j<3 then 0xdd48292457014c8c20c0c8ae4c8c20c2438d0020946043841690d108c00a351840c002463420a100051a983a31c8d108004a61a21187288ae003440eb91a6080065c084814c1064c21184100a646104031d18010887008c684188875c351841a9471a8c00b4420012314a61a8c394442000a3530746400080696ea31d190443ae00100d2dd463a32c380080696ea31d1921d7014c8c20c1d72646105128c087089868e0c10da48c0080a1098c04011a51c223203524c1000a1820012053a60744964204814e006220a1a7162a7220c0081c8ae4c121801c0840c004a71e0e89245383162114ec8180159090e0008c1a8c34e3c41e2828164b938086483181c4a622047230d38f123011e44032090c86418487000460c9e18b1008c641a180184d14e15301184a74c14412085c34e1530e98103e5b828c445854e0d30c44351129c0854c0c9229f7320a2b24d0d385003324c14409010d390141514f0d30c459262015380064034c282b25c9e180248d14c184854e047832828916453834c3a7229828c64001900c6a60c2538516049120c143229c2a621302e5b81851818d4c021a76414212447810e1818c44386120c50c144c7040c61244308860038e444c7031818c198c7130e30c441230c1c5223d1860e2831618388443020f0c0091c886050c487188830c004d204b881244490a5ba3831c309071e900203914c1c48314884134a380063880c26947000c7220c386020048e441810e2430d388d2131d184044110c241529c8c5101d1ce0008522184d29c8c50e18483a53800a1c386061910c26381040c71e24886860038e30331130e38f1c886000c38a163898c0c52204386062910e241861448b061c086188a74c2418a3088612c9380064114e98189148f2dc0c48a20889dc9d90006406121796e06311e5b84831481164184a7000c822984830e28f23484ae8e00190184d28e0018c44307860048c45343121c5a444302131c003208890d48103188d2121e1805c30823484ae8f0c00e321800e2075d0c00824343a40060c0c8870a1851a18103131c08b20887a21918918486062c38a240010e211121858714686062638116391061e8864624713441870218606184c7044408e18191080038c0c4c78c4408c26887462030c26887463030c243d1463030c0c8810e2430dcb711120c56424304220018e1a8a7050c48c443034e082891c8a90a9c1031830852468a706088220030907b84320a49101441b2043110ac80080630613cb7050635110081884796e0a0c50c9c143222460824332010c888213d1029818a40309649c0031d910229c00318311062c0890e3851219191a40875c18483084690b201898fb88d20a386061c080123034c104810e309a4191800430412191d2043470c241d200b868e1a90906ba3801c8840eb800a18484d else 0x310e004c68620762263838c04606103008e0a189624838c198c7050c4902618704005121c11012880120c382181ae0440486b81001058600261870438400181d204347dc0c00220311a4008084418700405230c002103890818500184a30e04006143ce14111820030710027024628709383018c8c00e1400a0e1918c0a88900283a31018919383018c8c00e1e700462850a003ce462869d18504460062339185091800e443849c0050c45184a41800a1c8ce0c8c24600389180c78115881121c78ac400f1230090040c3943d889002a487863031419881182478c18185182478c1400a0e1a18cc80094c9c08c145a7863c5182828002b9926864b20e08488023054f0c1082840500057324d0c96418026129c08e1438b06186021c30a10140015cc9343299004c253811828b4f0d30a9c30a0a000ae649a1942c4874c045121c600101a612003901819000182000c608428890004626061c906b86001062ea49a1801860b04240430e98820b86042948400064d1002530706307181290f011d70320883a43000a4482e0e0c6001c8d2191e180181c70a3c4071c105103830d44602181c78c1440c3448116281121c58834482202c0800e40b130e48702286800c5030c2408b146860e2408b188830e184d18f180920c309a31e3011c18b1200381186901230580021c8042418702006120c0070a28686100890e00708001c78d4408e10009071e3010a4030818009101e351025040c004c707180852448302004120c38100281a28e38f142818e8c10a14381220c30c04401a31d1c615907120008a9e18b0c08d641a1801a88612042880439106253820a31106184820a30b130c2a704309229c182143092220182188b210144010c2b2042830ac8107130c008241d1869c10a4590304203101452e650c202248f2dc0c4020a3830a0830d4448f4e15482064854e0c108401321814400064031a094890e144011650f120c8a70430612201d104332021c48800311861c40b14883640010a45906090c1001c30f08004814e981d128886063410ac81110e0c00c0d90812013811c1514f0d30a9850502c9727010c9069c3894c4408e453c34c21108981870a3030825308461e890b81010c2420b1c1911621184188814c0c2051822918253230f44808253110e1462210083a5ba3852018708b80918fba9052888708041c7))
def g63H9 (j : Nat) : Nat := (if j<13 then (if j<6 then (if j<3 then (if j<1 then 0x1d1c000025ad00000000000000000000907000000000000000000000000000000000000000000000000000000000885ad58d0000000000002bc8000000000000000000000000000000000000f3ce0000000000000000000086110000000000001439000000000000000000000000000000000000000000000000000040b100000000928584a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0c200000000921e00000000000051ff000094eb000000000000000000000000000000000000bcd7000000000000000000000000a2a1000000000000000000000000a5aa0000b1c6000000000000000000002cad00000000000000000000000000000000000000000000000000000000000000006c68000000000000000000000000000000000000a5fb00000000605a0000000000000000609600000000000000000000cb980000000000000000000000000000000000003c0c0000000000000000000075930000000000000000fb510000000000000000000000000000000000000000840f8e23000000000000000000000000000000000000000000000000901e000000000000000000000000000000000000000000000000000000000000000000000000e3ba000000000000e3c400001559581952aa00009af7a5f80000884c00000000000000000000d642232a00000515421042f90000000000000000000044304b8b000056300000000000000000d58e4292000000000000000000000000ab523dc60000000063d80000000000000000d53c000000001cc20000000003ff0000000000000000000000000000000000000000000000000000000000002dbb000000000000344e0000000000000000000040100000d016e3a80000500500000000000000000000000000000000000000000000a0af00000000000000000000d03e000000000000f1720000000000000000000000000000000000000000000000000000000000000000a071000000000000000000000000ebe100000000000000000000000000000000000000000000000000000000000000000000000000000000756b000000000000000000000000000000004100100001000114021300003111000303001010121001020102000002201010000001300300013000130200100000204200001010000022001031000001000002120010041000020000100000011041005002000020120030040002111010000000000030012000001000431220000002100002000002100010120000103010020001000010100000016100001100000000121100000000001123200000000102101101001000000033011001002001020112060113000100202411021208111000001005100101001010000100001101010100001320 else (if j<2 then 0x450901ea0000000000000000000000000000000000000000359a000000000000000000000000000020d10000661010efda1600000000039e0000f23896520000000000000000000000003493000095f30000ee3200000000259433400000a11d000000000000000000000000000000000000fafda41e000000000000e0c624e40000d9600000000000000000000000000000c2ea0000000000000000b43b83310000000000000000000000000000916b00000000339700000000000000000000000000006cd2c65d00000000000000000000000000000000000000000000000000000000000000000000000000005c5d00000000550a0000000000000000000000000000000001f1000000000000000000000000000000000000000091ac000000000000000000000000000000000000948a000000000000000000000000000000000000000000000000615f0000000000000000000000000000000000000000000000000669000000000000d2570000000000000000000000008dff0000000000000000000000000000000000000000000000000000000000000000c3360000000000000000000000000000000000000000e32900000000000000000000000000000000c3e90000000000000000000000000000759d000000003267205d935f000000000000000000000000000000000000000011a000000000000000000000000000000000000000000000709e0000000000003ba70000ea6c00000000c3e400000000000000000000000000000000000000000000000000000000000000000000fde6000094370000c1d40000000000000000000000000000000000000000000000000000000000000000d28b00000000000000000000d3f70000ebf5000000000000000000000000d01bbdc70000000000000000000000000000000000000000000000000000851600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d528843175eff04c00005218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a900000000000000000000000000000000000000003092fd4000000000000000000000000053c20000000000000000000000000000000051b1000000000000456584b0b20700000000e316000000000000000000000000000000000000000000000000000000000000e23f0000000000000000c4250000000000000000f3dc00000000c44f0000000000004457000000b400009c3155040000000000000000000000000000000090030000000000000000d62a000000009ccd00000000f4dc000080470000000000000000000000000000000000009381e864414c2417000000000000000000 else 0x5e00000000000000000000000000003c210000000000000000ccd30000e379d1f60000000000000000404600000000000000000000000000000000000000000000000000000000000000000000452a1a5200000000e00100009d29000000000000000000000000000000000000000000000000158504d0000000003613c5c2000000000000000000000000000000000000000000000000354b0000000000000000915200000000000000006a4200000000000080f10000000000000000000000000000000000000000000000000000000000000000000000000000a0e100000000000000000000000000000000000000000000000000000000000000000000000000000000000024ae762000002e100000000000000000bc2a71ce000000003115000000000000000000006310000000000000dc4a00000000000000000000000052e0000000000000000000003536000000000000000092fdab2500000000000000000000000000000000000000000000109a00000000a480000031660000000000007bf045b2000000000000000000000000000000000000718100000000000000000000000093e1000000001356cbdb54c30000000000000000000000000000000000000000000000000648820fd33e0000b1ae0000000000000000fabc0000dde300000000a9b2000000009ba0000000000000000000000000000000000000b59882260000000000000000f0435b2600000000fb16000000000000000000000000e01f0000000000000000000000000000000000000000000000000000000000000000000000003b3800000000000000000000000000000000000005d123620000515b0000000000000000000000000000201d000000000000456f000031e000000000000054c102c700000000000000000000c55c000000008de400000000000000000000000000000000000048a90000000000000000240a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062f0000aa0c000000000000000000000000000000000000000000000000000023fb0000f255000000006b2c0000000000000000000000000000000000000000000000000000000081e800000000000054f4000000000000000000000000000045fc13f80000000000000000000000000000000000000000000000000000000000000000b138000000000000000000000000000000000000000072f400000000000000000000000000000000000000001da90000808500009cc90000f0e2000000000000a0610000000000000000000000000000e26e0000f63a00000000000000000000000085ae915e83d40000000000000000957a0000000040403086000000008e0000000000000000000000000053da00000000000000)) else (if j<4 then 0xc07f0000435b00000000000000000000000000000000000000007bae00000000000000000000db7e000000000000230a000000000000000000000000000000000000ad030000000000000000000045db0000000000000000000000000000b45accb8000000000000000000007405000000000000000000000000000000000000000028a300000000000000000000000000006006000000000000000000000000f5320000000000000000000000000000d088f83c00000000f456000014780000003900000000000000000000000000000000aa0a8cb2b1580000fcfe722b0000000000000000000000000000c0cadc73834a00000c360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000867445f200000000000093f58251000000000000000000005de1000000000000000000000000000000000000000045cb00000000000000000000000000000000000000000000b1020000000000000000529f933d000000000000000000000000000000000000000000005432142f0000000000000112000000000000bbc500000000000000007bf7a441000000000000c2b300000496000000000000000051aa35d5000021cb00000000d004000000000000000000000000000000000000000000000000000000000000211f00000000000000004bcda1d5f2d100000000000000000000152121820000a3570000000000000000444a000093840000e57500000000000000000000000000000000e027000000000000f3bf00000000000000000000000000003c3900000000742e0000000000000000c6210000319f0000000000000000000010223573000000000000a2e500000000000000000000947a0000065a0000f1000000a11b000000000000000000000000e28300000000d65300000000000000000000000000000000000000000000000000002bad000000000000000000000000000000000000000000000000000000000000000000000000c57e000000000000000000000000000000000000000000000000039c000000000000000000000000000000000000000000000000000000000000000000000000000082fb9321000000000000000000009108c2d904cf00000000000000006c1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a7b0000000000000000000044c400000000000000000000000000000000000000000000000000000000619a0000bc7b00000000000013bc000000000000000000000000000000000000000000000000000000000000000000000000000042ba00000000000000000000000000000000000000000bb823e0000062 else (if j<5 then 0xd0dc09e40000000000000000000000000000000053bb000030600000000000000000000000000000000000000000000023f0000031c5000000005030000000000000762700000000000000000000a49d00000000000000000000c32b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a0000000000000000000000000000000000000f2af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b07eca8900000000000014bc0000863700000000000000000000000000000000fbd500002553000000008c7e000000000000000000000000000000000000000032bb00000000000000000000000000000000000000000000000000000000000000000000000000000000026000000000000000000000000000000000000000004074000000000000000000000000000032e40000502800000000000000000000000000000000821f00008dd0347700000000000000000000000000004344000000000000000000000000000030fa00000000c406000040b03b32000000001c1f0000000052dace03000033180000000000004c4300000000000000000000f5ea00000000000000000000637100000000000000000000000000001820a0ea00000000b5da000000000000000073b40000000000000000c5e1000000000000d664000000000000000000000000c447f08c00000000000035920000000000002a4d0000000000000000000000006c3300000000e4240000000000000000000000000000000000000000000000000000746c0000d55100000000d051000000000000000000000000000000000000000000000000000000006b4a0000000000000000000000000000de1c0000000000000000000000000000bd076d3301f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c21100000000000000000000000000000000000000000000555b00000000000000000000000000000000000000000000000000000000b18800000000000000000000256e000000000000000000000000000000000000219d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b12e00000000000000000000020c000000004403d236b4ffa4700000252600000000000000000000000000000000000000000000005800000000ed0900000000d4940000000000 else 0xa1800000000000000000000021f70000d5b400000000000000000000000044f10000000013ef000000008af000000000000000000000000000000000000000000000000000000000000000000000000000008ba40000000000000000658b00000000000000000000000000000000000044c2000000000000763e00000000c13b00000000bc7a0000000000000000c60d000000000000000000000000c322000000000000000000000000000000000605000090b5166500000000000000000000000000002141000000000000000000000000000000000000000000000000000065b8c6770000000000000000000000001a8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db78000000000000000000000000f5cc000000000000e51405030000000000000000c5490000000000006534e16a0000000000000000000000000000000000000000000000000000000000000000000000002b87bbdf519e000000000000000000001aa90000356600000000000055c134b500000000122d000000005a0600000000000060d40000000000000000000000000000000000000000514d0000000000000000d62501bd00000000000000009d3f00009837856d000000000000000075d90000332700000000000000000000000000000000000000000000000088fc000000000000000000000000000000000000000063680000d2cd00001b2ea33c000000000000f47e0000000000000000000000002a33000000000000e555c0a6424e0000000000000000000000000000000000000000d5b9a65000000000000000000000000000000000d8230000000000000000000000000000000085ec40a11bc900000000000000000000000000000000000000000000000000000000c3200000000000000000000000000000000000000000000000000000901ad33200000000000000000000000000000000000000000000000000000000be05f34c0000000000000000000000008c5f0000000000000000000000008369000000000000000000000000000080e30000e524000000000000edc300000000000000000000000003fc0000000000000000000000000000000014e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1420000833300000000000000000000864300000000000000000000000080f000000000854200000000000000000000000000000000000000000000000000000000000000009b6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000352200000000000000000000000000000000000000))) else (if j<9 then (if j<7 then 0x959100000000000000000000000000000000000000000000e00800000000000000000000000000002234000000000000000000000000e94971290290000000000000000000000000e2d80000310100000000000000000000000000000000d20d0000000000000000f2281e29000000000000000000000000000060ec00000000000000000000000000000000000000000000791f00000000000000000000000000000000000000008139000000000000000000000000000000000000000000000000000000000000000000000000000000000000e02900000000938f00000000c3d3e01c0000a5f10000000000000000c579c9210000000000000000a1c38025364f00000000c04800000000f1cd0000f57c000000000000000000000000519468be4130000000000000c57000000000000000000000000000003131000000009021000000004cfd000000000000e5a10000000000000000000015580000000000000000000000000000622443b80000000000000000000000000000000000000000b675000000000000000000002bf80000716e000000000000000000004530843e0000000000000000000000007e2e000000000000000000000000000004d50000a87000000000000000000000000000000000d55a00000000000000000000000000000000000000000000000000000000100b00000000000000009bb700003359331f0000f40db26100000000000000000000000000000000000000000000000000000000000025df000000000000000000000000000000000000000000001dd30000451200000000000000000000000000000000000000000000000000000000248c00000000938700009488000000000000000000000000000000000000000014f0fb4b0000000000000000000098c4000033a600002b5d0000000014a700000000000000000000000000005a6e0000000000000000d5cf000000000000000000000000000000000000105000004433000000000000c88b00000000000000000000000000000000837e00000000000000000000000000002ccb0000000000000000000000000000000000000000000000000000000091b782ee000000000000000000000000000000000000000000000000000000000000000000000000ab34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828a0000b0f3000000000000000000002b8f0000c34900000000000000000000000000000000000000000000000000000000000000000000d88700000000c0a5000000006cba0000000000000000000089a2150711e1000000000000e2e1000000000000000000000000d05ef45f000000000000000000000000000000000000000000 else (if j<8 then 0x8a2000000000000000000000000f109000000000000b9400000034f0000000000000000d06f000000000000000000000000000000000000000000000000000000000000897900000000000000000000000081a700000000000000000000e662000000000000000000000000000000000000000000000000000000000000000000005bd70000000000000000000000000000c4ba000000000b44d1860000000000000000000000000000000000000000000000000000000000000000e5830000f53bc07a000000000000000000000000000000000000000000000000000000000000000000000000432600000000000000000000219b000000000000bdb8957175170000000000000000000000000000000000000000000000000057000000000000000000000000000000000000000091ab0000c3c90000000000000000000000000000000000000000000000000000bb4500000000b31a00000000000000000000000000000000d5caedcf00000000000000000000000000000000000000000000c015c64600000000000000000000000000000000000000000000f2c4000000000000a1be00000000000000000000000000000000d14f0000000000000000000000000000e4bf00000000000000000000000000000000000000000000bb0c000000000000000000000000fcac0000000000000000000000000000ade20000000000000000000000000000f13e00000000000000000000000000000000000000000000000000000000624c00007b73000000000000000000000000000021bb0000000000000e3300000000000000000000000000000000000000000000f0f2000000000000000000000000b206640e00000000000000001d82000000000000000000000000000000000000000000000000000000000000000000000000403c000000000000e2b933000000000020dd000000000000000000000000429a0000000000000000000000000000000000000000000075f70000000090790000000000000000000000000000000000000000000000000000c06b0000a4f200000000000000000000b1fa00000000000000000000c13400007341b5d3000000000000000000000000193a0000000000000000000000000000d3fa00000000000000000000c2d4000000000000000024ec0000596e00004438000000000000000022b50000000062f5000000000000511e00000000c35d1bf40000000000008c3b00000000000000000000000000000000000020440000000000000000000000000000000000000000000000000000ecff000000000000d0730000000000000000748d000000000000a35200000000000000000000015100000000000000000000000000000000000072a5c03794cb0000000000 else 0xb16d0000c564560100000000000000000000000085e4000000000000000030520000000000000000000000003007a3730000000000000000000000000000be4b4064000000001a41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440200000000d2810000000000000000000000000000000000000000000041350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4b9e27631b2000000000000000000000000aa490000152500000000d1e50000000000000000e8c60000000000002140000042c6b54d000036490000023900000000d1b8d36700000000000000000000000000000000fbc6000000000000c2ef0000000000000000000000000000c342000000000000000000000000000000006350b39000000000c2d300008678a09cf09da66be1050000000000000000000000000000000000000000000000000000b3fd000000000000000000008d190000000000004b820000000000000000166c000000000000000000000000000000000000000000000000f2e30000638a55ba00000000000000000000000000007b2d000000000000000000000000000000000000cbd1615a000000000000f0940000443d000000000000000000000000000000000000c45500000000a22500000000000028b20000000000000000000000000000000000000000000091f00000000000003b190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e62e00000000000000000000f315000051f800000000b1de0000000000000000ec370000000000006275000000000000000000000000000000005176000000000000000000009161000000000000d5ee98dc0000f85f00000000000000000000c3930000000000000000000000003574000000000000000032f042ae000000000000920200004be615e2000000000000000000000000000000000000000000000000000062cb0000c42c0000000000000000a5400000000000000000e3e700000000416400001ba300000000000000000000000000000000000061b5000000000000000000000000000000000000000000000000000000000000f3d600000000cccf0000a4010000000055a5000000000000761e0000000090cd000010bc0000000000009483589c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c250000a4e1000000000000000000000000000000000000000000000000c38c000000000000b2a200)) else (if j<11 then (if j<10 then 0x3caf509000000000000059390000000000000000000000000000000000000000000000000000000000004a3200000000000000006dc54a7a000000000000000000000000000000000000000000000000000080d0e4580000000000000000151bfbfa0000000034be00000000000000000000000014ab000000000000f5b5000000000000000000000000000000007af300000000000000000000000000000000000000000000000066380000000000000000000000000000826f00008c720000000000000000000000000000000000000000000000000000b4fda46700000000000000000000b5fad21b000000000000000000000000000000000000000000000000eddf435400000000d9c80000f0910000000000000000000000000000000000000000000000000000e00f0000000000000000016200000000000000000000000000000000904e0000000000000000000000000000000082410000000000000000517f000081670000000089c4791e7a6600000000000000000000000000000000000000000a6d0000806300000000000000000000000060e8000094db0000213f03640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8410000000000000000000000006622000086390000000000000000000000001d7fc3f40000052cd9d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c6000000000000ca90000092480000bc1d000000005c4c00000000000000000000000000000000000000000000bb1e0000000000000000000000008c85000000000000460f00000000000000000000000000000000000000000000000000000000000000000000000076240000b87c0000000000000000000000005e269c070000000003fe00000000000000000000000000000000000023780000000076610000000000000000150b0000000000000000000000000000a2b800000000000000000000e2230000000000000000459900000000f02a00000000000000000000000000000000b394000000000000000000000000e50d00000000f21a0000c37d00000000000000000000000000000000000000000000b495a27400000000000000000000000061550000000000000000729b0000905f000000000000000000000000000000000000000000002cd568430000000000000000000000000000bc0800000000000032fc00000000000010be0000000000000000000000000000000000008440000000 else 0xe54a000000000000000000000000738930d7a5130000000000000000000000000000000000000000000000000000000000000000e06600000000135e0000740000000000000000000000000000000000000000000000e43a000000000000000000000000000012b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e020000000000000000000000000000000000000000000054d60000f17100000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c6600000000000000000000365e73b6061a00000000000000004d023a070000000000000000337063ac0000000000000000000000005629000000000000000000000000000044226396000011ad728d00000000000000000000000000000000000000000000000000000000d98f000000000000000000000000000000000000000000000000000040360000315900000000b56a0000000000000000000000000000000000007a05b4b2bc83000010c50000000055af0000000000000000fb06000000000000060c0000f47200000000000000000000000000000000090200000000000000000000f0f70000000000000000000074a5000000000000000000000000000000004ae3000071cf000000000000000000000000000000000000000038500000000000000000a93000000000000000000000d1060000000000001922000000000000411ca51a00000000000000000000000000000000000000000000717cd0e500000000000000000000000000007b1d00000000000000000000000025c8000000000000c93300000000ea040000d5d4c33700000000000000000000000000000000000000000000000000007be5c1540000349f000000000000000000000000000000000000000000000000000000000000000000000000429d0000e87a0000f0e4000000000000a22281140000000000000000000000000000000000000000000000000000000074180000000000000000000000000000d02e000035f5000000000000000000000000958a0000fb9c00000000d0b8a41400000000b24a000000000000db8900000000000000000000841200000000000000000000000003d7732e00000000000000000000000000007b5e7c3a00000000000000000000944800000000000000000000000000000000000000003c4600000000d65400000000514900000000000044d3000000000000000055385e4200000518a10e0000000000000000000000000000000052b2f4870000818f00000000000000000000000000000000000000000000000000000000abcc0000000000000000000000000000000073350000000000000000000000) else (if j<12 then 0x11fb0000b1d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000d25f00000000f4ca0294d865454300000000000000000000000000000000000000000000d25000000000000003de000051e700000000000000000000e34e0000000002d000000000e4620000fcbc000000000000000000000000000000000000000000000000000000000000a533000000000000e1f900000000558f000000000000000000000000000000009253000000000000000000004317d1d80000000000000000000000000000955d00000000000089e90000e404000092b00000000000000000000032a300000000000000000000000000000000000000000000b2db00000000b88803d00000e25b0000000000000000000000008045523300000000000000000000c52b00000000f3c000000000907bb37ae0800000e577000000000000000000000000000025e7000000000000000000000000000000000000000000000000000000000000e60b0000000000004d3e9035c5370000c391000000000000000000000000bb83000000000000000000000000000000000000000000000000000000000000000000000000c1b600000000000041435afc0000425d00000000826600000000000000000000000000000000000000000000000094760000000000008bb10000000061280000000000000000000000000000031b00000000000088fa46570000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000278140c00000000000000000000000000000000000000000000621d000000003ab0e4529b7b00000000000000000000000000004aa800000000000000000000000000004189c2564554000000000000e0c30000000083c30000000000000000000000000000000000000000000000000000000000000000000026470000143f000000000000000000000000000000000000000000000000000000000000535a0000000000000000000000000000ccda0000000011ef0000000000000000000000000000000000000000000001070000000000007ca9000000000000fc480000f5670000000000000000000000000000000000000000000000000000000000000000000000000000000071f300f40000000000009db70000000000000000000000000000844b000000000000f0d80000f9e0000000006bb20000833b0000b3770000000092ab000000000000000000000000ecc00b5b00000000000000000000000070b6000000000000e0a20000000000000000000000000000000000000000e284000000000000000000000000000000000000000050c88304000018a800000000000000 else 0xeb63000000000000000000000000000000000000000000000000f01300000000000000000000000073390000900e0000000000000000317800000000000000000000000000000000e64c0000000000000000000000000000885ba42700000000000000000000000000000000000000000000349740b9000000000000000000000000000000000000000000000000000000000000000084cc0000000000000000b1e3000000000000000000000000000000000000c4e8792e4dde0000c3990000000000000000a1eb0000951c000000000000000000008ba9000000000000000091160000000000000000dd46000000000000000000000000000000000000000030ee0000339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030540000519200000000000000000000000080ada2c800000000000000000000000000000000803100000000605b000000000000463d0000000000000000000000000000000000009608000000000000000016660000000068aa00000000b2ffcb2a000000000000266fea0e000000000000000000000000eb810000000000000000f46672ca0000000023726631c411d46db60e000055960000000000003434a5020000000000000000000000000000000000000000000000000000000055820000213700000000a22fc1d6000000000000951f0000000000000000000000000000000070990000000000000000000000000000000000000000b0e70000897d000000000000000000000000e8b5000000000000000000000000a4adae0b0000000000000000000000000000d20500000000000000000000000000000000000000000000832c0000b53e34bb000000000000000000000000000000000000238300007263000000000000b3430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092c5000000000000000000000000000000000000000000000000000000000000a61d000000000000000009ce00000000000000000000000000000000000073460000930900000000000000000000000000000000000000000000000000000000000000000000639d000000000000b46e420400000000000000000000000000000000765f91c100000000b580000074fa00000000000000000000d3020000f33000000000e0cc0000000000000000000009a605e50000000000000e2400000000000000000000000000000000602400000000163c00000000d2b700006069000000004928c5dc000044906d280000000000000000000000000000a2820000828000000000000000000000000000000000000000)))) else (if j<19 then (if j<16 then (if j<14 then 0x42000000000000000000000000000000000000000000000000626b020eb3e50000000000000000000000000000000000000000000000000000000000000000000026450000000000000000880d00007a440000000028d90000000090ba000000000000000000006b66e1ba000060cf0000000000000000d449000000007c0a00000000125ab4b10000714b0000000020530000a12700000000000000000000000000000000000000000000000000000000a1cc000000000000a4d9000054df14090000000000000000000000c10000000000000000e1a80000000000000000b8a50000000000000000000000000000000064c7000000000000000000000000000000000000000000000000000073530000000000000000a0fe00000000000000000000000000000000000030650000000000000000000000000000000000000000000034604cbb00000000000000000000caf4000000000000000000008b290c1a000000000000000000000000ee280000b3ee000000000000000000005523ea770000000000000000a26a0000000000000000000000000000247c000000006b0bc45300000000d469000000000000000000000000000000000000000000000000abda000000000000000000000000327f00000000000000000000000000000000000000000000000000000000000044ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd000000962d0000000000000000000000000000000000000000000000000000a3e300000000000000000000000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041130000000000000000000000000000000000000000e0b7000000000000000000000000fd1b000000000000000000000000000082d57670ca9d00000000b160000000000000000000000000000000000000000024aa0000812300000000000000000000000000000000000000000000843500000000000000000000000000000000000035e800000000000000000000000072f80000f156000000000000000000000000000000000000a52d00000000000000000000347f74c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d200000000000000001b5300000000000000000000000000000000000000000000fcc7000000 else (if j<15 then 0xd5f60000d63600000000c0a8000000000000000000000000000000000000967300000000000000000000b09f0000150800000000000000000000000000000000000000000000000061170000000000000000000000000000000000000000000000000000000000000000000000004bc7408d0000000000009b84000000000000000000000000000000000000000055d600000000000000000000000000000000f1dd00000000000000000000c986000000000000000000000000000000000000000000000000000000000000000000001a1100000000000000000000000000000000ee0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f000000000000000000000227c0000b5c0000080ceb104000000000000000000000000000000000000000000000000000000000000000042620000000000000000039b000000000000000000000000000000000000c3c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000646b848e000000008d3200000000000000000000000000000000000000000000000000000000000000000000636e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000add1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065bf000000000000a626403b00000000000000000000000000000000000000000000000000000000227e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d30b000000000000000000000000000000000000b3510000000081e600000000000000000000000000000000e4e000000000262300000000000000000000000000000000000000000000000000000a1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000465c000000000000000032f700000000648f00000000a15c00000000f3c5e3b000000000bbd20000000000000000000000005187000000000000000000000000000000000000000000000000000000000000000000000000d5c6000000000000000000000000000000000000388e0000000000000000000000000000124d000000000000000030fc000000000000000000000000000000000000000000000000000038c0000000000000000000000000d38800000000000000000000000000000000000000000000000000000000000024640000000000000000000061da000000000000a4 else 0x958900000000cbb40000b0ae000002200000000000000000c124000000000000a17b000000000000000000000000000065720000000000000000000000000000000000000000358c0000000000000000ad7a000019c192a6624f55e600000000000000000000000000000000d590000000000000000000000000000000000000847d00000000000000000000000000000000418c000000000000000000000000000000000000a50600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a068000000000000000000000000000020d300000000895fedcb0000000000000000000000000000000048762600000000000000e00d0000e12a00000000000000000000000000000000000000000000000000000000000000000000000000004bb000000000e38d0000000000000000000000000000000000000000000000000000000000000000000000000000000053a200000000000000000000000000000000000000000000000000000000550f00000000000000000000000000000000000000000000000000000000d65b000000000000000000000000000000000000528c0000000000000000000000000000927b0000000000000000b41c00000000000000000000000000000000000000003cd10000000000000000000000000000000000000000000000000000000000000000000009d30000a3ab00000000000000000000000000000000d42b555f000000000000e38e000000000000000000000000000000000000e4f6000002640000000000000000000000000000000084a200003b2f00000000000000000000000034a60000000000000000000000000000000000000000d0a40000000000000000000000007cf3501800000000000000003604a2de000025ff0000000000000000000000000000000000000000000000000000000000002afb400900000000000000000000000000000000621900000000d4b4034800000000000000000000000091f5000000000000000000000000000000000000000002990000000000000000f083e3031197000000000000000000000000561f0000000000000000350000000000f019f475000000000000000042c20000d3a7000000000000000000000288000000000000ab0e0000000000000000000000000000000050fd000000000000864020930000b17e0000325c0000c2930000d6170000685100000000000000007c848087000000000000000000000000923a0000000000000000616c00000000000000000000000055c7000000000000d4e3000001835325000000000000000000000000000000000000000000000000000000000000000000)) else (if j<17 then 0xd1680000c3ad003a000000000000000018a600000000d31cf2a97581000000000000000000000000210c00000000000000000000000000000000000035d0000000000000000000000000000000000000000000000000000050f5536b0000000000000000000055bb000000000000000000000000000000000000c1a50000b41900000000000000000000000000000000252e0000000000000000000000000000000000006157000000000000000000000000000000000000ac62000000002386000000009489000000000000000000000000000050420000000000000000000081a155760000b22a0000c33a000000000000000000000000d43c000000002d99857800000000000000000000000000000000000000b3514600000000000000000000000065c40000cc8000000000000000000000000000000000344d000000000000e42d00000000fbf300000000000009830000000000000000a54400004232000030f800000000000000000000000000007b07f1030000c2d200000000000000000000344c000043dd000000000000000031e4000000000000000000000000c0d6000000000000000000000000000000000000000000000000000000000000000000000000e84a000000000000851d0000000000000000e4590000000000000000000032a4000000000000000000000000537563d200000000000000000000000000000000000000000000000000000000000000000000e5950000000000000000000000000aa2000000000000000000001c6ce4ef000000000000000043cf0000000000006abb000000000000000043c60000000000000000000000000000000009ba00000000000000000000345400000000112be0c0d468bbf6dcb142960000000000000000000000000000c17a00000000000000000000000000000000000028cf0000000000009cae3dc2c3470000000000000000000000000000000000000000195000000000000000000000f12c0000a3be00000000000021b000000000000063db000000000000fa3d75a20000000000000000a4d1000000000000000000000000d587000000000000000000000000000095e300000000000000000000000000000000000065b300000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac00000000000000000000000005ab000000000000000000000000a1df2e2b00000000000000000000000000000000000000000000000000000000000015f9000000000000000000000000000000000000aae90000045d160a98b000000000000000000000000000000000000000000000000000000000b44500000000000000000000000000000000abf2e0a91af6b2bc00000000000000000000000000000000000000 else (if j<18 then 0xa898000000000000000000000000e13c0000000000000000000000009954000030330132000000000000f4137b150000000000000000000000000000000000006b22000005fd0000c39f41d90000b57d00000000000000007cc4d06e000092120000000000008ba60000000000000000f173000000000000a26c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b600000000000000008395302d0000000000004ccc00000000000000000000a04d0000000035be0000000000003a43000000002b480000501100004ad100000000667914bd708e00000000000000000000000000000000e5a7000000000000000000000000000000000000000000000000000065a0000000000000c49e84de000000000000000000000000000000000000000000000000000000000000000046320000000013ae000000000000a13300000000000000000000e461000000000000000000000000000000000000000000000000000000000000000000000000000001a6000000000000000000000000b1b9000000000000000071ed00000000a4b700000000000000000000000000000000c0a300000000000000000000000000000000a08b0000000080db49a4541000000000000000000000a16f000000000423d1470000000000000000000000000000000000002628000000000000000000003145000075b100000000d5dd0000000000000000000000000000000000000000000000000000934d00000000000053af000000000000000000000000000000000000000000000000000000000000c66d349801910000000000001148006c00cb0000000000000000000000000000000000000000000000000000000000000000000000000000d60735110000000000000000000000000000c242000000000000504900000000000000000000000000001557000072080000226570ed00000000000000000000021490d200000000000000000000000000000000000099ace27a0000000000000000000000000000000000000000000085ed3041000035ac000000000000000000000000724600000000b03800000000000000000000000000000000e3cd0000212d000000000000000000000000000000000000e5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042df00000000000052be0000d3380000000000000000410d00000000000000000000000000000000000000000000000000009380e3740000000014b89dee00005ce5000000000000000020de0000384d000000000000f90e54f9000000000000000000 else 0xa3f30000118b000000000000000000000000f1e201a900000000000000000000000000000000000000000000000000000000000000000000000076600000bc0e000000000000000000000000000000004c920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852700000000000000000000ace4000000000000000000000000000000000000eb47449100009012000000000000000000000000000000000000000000000000000000000000d2470000000000000000000000000000000000000000000000009d59d9310000000000009479000000006119e4fb0000e3eb0000000000000000502f0000000000000000000094920000000000000000000000000000000000000000b4840000000000000000956363f6337c000000000000000000000000000000000000c1bc00000000a5d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004163000000000000000050a00000000000000000000000000000d87d55fe00003d534279e39ae8af00000000561900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d48b000000000000000000000000f055000000000000000000000000000000000000000000000000d3cb000000000000000000000000000000000000000000000000000000000000000063b3000000000000000000000000000000000000000000000000000000006548000025cd00dfb23d23ed000093d56dca0000000000000000000000000000000000000000b60600000000000000000000000002bf0000000000000000000000000000000000000000000053f200009bf900000000000075470000000000000000000000000000000000000000000000000000000023120000000000000000000000000000000051dc00000000000000000000000000000000d20000000000a53a00005144000000000000000000000000000000000000000034731651a98b0000286a000000000000000000000000fa4c0000000066030000000000000000000000008539000000000000012f138500000000000000006bb50000000000000000000000000000000000000000000000000000000031740000000000000000000000000000000000001d27a121000000000000000000000000000000008324cae5e3e2000000000000000000000000000000000000000000000000000000000000d14a000000000000000060e90000000000000000000000000000166e0000000000000000000000008a9bf2c00000000000000000000000000000000000000000000000))) else (if j<22 then (if j<20 then 0x662b00000000d2cc000000000000512600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102695d800000000f3ea0000000000000000000000000000000000002451000000000000d17d000000000000259f000000000000000000000000000000000000000000000000000016160000000000000000000032c1000000000000000000000000000000000000000000000000000000000000750c000000000000000000000000f4a800000000000000000000e0da0000000000000000000000005b1a0000000065f4000000000000000000000000b4c92b9200000000be79c2d7000000000000136500000000000000000000c852000000004bd60000507c000000000000c0c7000000000000000000000de0000000000000000000000000000052f6000000000000000019b80000746300008cbf00000000000000000000000000000000000000000000000054c8000023a4000000000000062c0000000000008541e209000000000000623500000000000000000000000000000000000000003249000000000000000000000000000000000000f64e00000000000000000000d8bf000000000000e42900000000000000000000f0bbd06d000000000000000000003a540000000000000000f4e5000000000000000000000000a1980000922c0000000000000000000000000000c1c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b314000000000000000000000000000000000000000000000000000000000000000053f90000000090ff000000000000000000007258000000000000407d6545000000000000fe38000000000000110a000053df00000000000000000000000000008609000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852f1136000000000000000000000000000000000000000082520000000000000000d1a200000000e56200000000000000000000000091ca00000000000000009bc4000000000000324574ac7e06000000007c70502b000000000000000000000000000000000000000000000000000000000000137b00000000000000007a680000000000000000000000000000000000000000000000000000c4d40000000000007b230000000000000000000000000000000000000000000000004122000042f2000000000000000000000000b5b60000000000000000000000000000000000000000000000000000000063e80000000000 else (if j<21 then 0x8471000000000000000000003c61000090140000000000000000000051af00000000000013d90000000000000000000000000000000000000000000000000000000000000000000000000000000000004dcd9056b2eca2ce93050000000000000000000000000000000000000000000000000000332f0000436300000000d323000033764cb99bc3f615345c12bd000000000000000000000000000000000000000000000000000000000000563b0000e41dfbb900000000000000000000f57fe02300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a08a5b90e5690000000000000000000000009a0b0000000000000000000000005663000000000000000000000000000000000000000000000000000000000000000000000000311aad0d0000206a000000000000000000000000000000003d3100000000000000000aaa00000000000000000000000000000000000000000000000000000000000000000000000000000000459e000000000000b668000000000000000000000000000056330000664100000000000000000000000000000000a07200002c4100000000000000000000c4260000000000000000000000000000000052eb64eaf5bc00000000000000000000ae010000000000005485000000000000961c13b500000000000000000000000000000000000000000000000000000000000000000000755e00009529000000000000000000000000000000000000000000000000000031100000000c0000b658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c420000000000000233f000000000000000093a10000627700000000000000000000000000000000ee2d00000000000000005098000000000000000000000000000000000000000081d1000000007c9700000000000000000000000000006ce00000fb55508900000000a0340d0500000000000000000000a2540000000000000000000000000000000060b2b29100000000000034f5000000000000000000000000000000007c7400000000208f000000000000000033b700000000c30f00000000000000000000000000000000000000000000a3ec0000a0aa0000000000000000756c000000000000000000000000000000000000000000000000000000000000b5460000000000000000000000000000000000000000000000000000956874990000124000000000000000000000e078000000000000000000008597000000000000000000000000000000000000000000000000000000000000f53f0000000000000000000000000000b13a00000000000000 else 0xa22100000000000000001361000000000000000000000000000000000000000000000000000000000000e3e60000000000000000000000000000000003340000804b0000000000000000000075b70000000000000000000000000000b1a30000000054a0b3a31c4b0000164d75a60000a29700000000000000000000000000007a1b00000000f67600000000d11180bf000000000000d46fe4fe0000cd0b9cce000061fd000000000000000042e20000f65901c90000000000000000000000000000f358c366c61800000000000000000000d37f8237000000000000b196000000000000000000004150000000001a85000000000000d5199382000000000000000015c3000000000000000073c700000000000000000000548200009c3c000028630000d15300009510000000000000000000000000000000000000000000000000000000000000000000000000b4afbe15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e800008319000000000000336a0000f03d0000c36c0000000022c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5bd00000000000000000000000000000000000000000000000000000000000000000000000071e900000000000000000000000000000000e63ff28e00000000000000000000000000000000000000003612e54e2d08000000000000523e0000000000000000a531000000000000000000000000000000000000749c000060f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082a7000000000000000000000000000064b30000000010bd95a30000000000000000d4210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145e0000000000000000000000000000000000000000000000000000000000004201000000000000000000000000345b00000000000062ad00000000000000000000109712dc810f0000000000000000b0027b610000000000000000000000000000000015520000184b00000000000000000000000000000000000000000000000000000000a0200000000000000000b535000000000000000000000000000000000000c1c0f3bd000000000000226900000000000000000000000000000000000000000000b5de0000335c00000000000093550000000000000000a271542a00000000000000000000000000000000000000000000000000001a37be228268000091fe0000000000)) else (if j<24 then (if j<23 then 0x75e9000000000000c118340700000000000000000000000000000000000000000000000000000000000000000000000000000000f54c4328000000000000000000000000000000000000000000005286000000000000000000000000000000009baa000000000000000000009de5012038c14bf1000000000000000000000000000000000000000000000000b41f000000000000000000000000000000000000000000000000000000000000000000000000000000000000453d0000000000000000601700000000000000000000e4fc0000000000000000000000000000000000000000000000000000000000005408000022a800000000652000000000000000000dbf00000000000000000000322900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1ee06340000000014f8000000000000000000005076a4da00000000000000000000e9530000000004ce00000000000000000000000000000000000000000000000000000000000094b600000000000000000000000000000000000088d7000000000000a18a0000000000000000c2fa2345000000000000f20b0000000000000000031e1b330000000074ed4dbc000000000000228900000000623c000000008e2a000000000000000041b300000000000000000000446a000000000000000000000000bb0d00000000f50e0000000000000000000000000000000050ab000000000000d59b71d0000000000000454f00000000000000000000000000004d2f000000000000657b0000c2950000000042b400000000000000000000000003110000000000000000b64a000000002c69000000000000000000000000000000000000b170c4e781d20000000000000000229cc2e600000000000000008175000000000000000000000000000000000000e4f3d465123100000000a14e000000003b6000000000000054d85994000000000000000000000000000000000000000000000000000000000000000063d100000000359c00000000000000000000000000000000dde900000000949bad180000000000000000000000000000000000000000000000000000000068c9000000000000000074cd00000000000073070000000000000000000000000000000073135a5700000000000000000000000094d20000000000000000000000000000566a000000000000000000000000000000000000064ba436a8fd00000000000000000000000065050000000000005075b5867062c3c1642819d00000b1990000000000000000000000000000130c00 else 0x32000000000000000000000000000000002afa00000000000000000000000000000000000000000000000000000000000000000000000000000000000061b4000000000d4e00000000000000000000e1f40000000000000000000000000000a16500000000000000000000000000000000c656000000000000000000000000c04aa10bcc7f0000f5eb000000eb0000000000003213000000003bce00000000d0c400000000000000000000541600000000b47450e00000000000000000448600000000000030e6000020fb000000000000000000000000000000000000000000000000e1840000000082f10000000000003c5e000000000000000000000000000000000000430600000000000000009df600000000000000000000000043cc0000921c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e41b20d500000000000000000000d9b4000000000000000000000000000005c500000000000000000000000000000000000000000000a1db00000000806700000000a6440000000000000000000095a4000052d600000000000088f800000000000000000000000000000000c31d0000ab1b0000a2ed000012f300000000000000000000000000000000000084d70000c227000000000000000070820000000000000000000000000000000000000000000000000000956000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4f70000000000000000939800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000551e00000000000000000000000064dd0000000000000000736f0000000000000000000000000000000000000000000000000000000000000000dc30000000000000000000000000ba0284460000719500000000000000000000000000000000000000000000000000000000000000000000000040f9e6359415000000000000000000000000a29e0000530d00000000000000000000000013ca000000000000000000000000d2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3b993a50000db85000000000000000000000000000000009e78000000000000000022c30000bc7c000074a30000d20af40b0000000000005deb00000000000000000000000000009584000000000000000000000000000000000000000000000000000000000000834bed0cd3600000030e00000000000000000000000000000000f19c0000000000000000000000) else (if j<25 then 0x547b904f64440000000000000000000000000000156100000000000000000000000000000000000000000000d2150000c1690000000000000000515d0000349a0000000000000000000000000000b614000000000000000000000000441a00000000000000009193000000000000a02c00000000c3080000607700000000000000000000e5a900000000000000000000000000000000018d00000000000000000000298700006b8800001550ece703b200000000000051900d3900000000032d7c4500000000000000000000000000000000000000000000000000000000e2fe00000000f25940ac00000000000000000000000000000000000000000244000000000000000000000000000000000000130100000000b0a700000000caf8861b000000000000000000d90000000000000000000000000000429800008b170000909b3084000000000000000000000000000000000000000000000000000000007c6d089e000000000000836d00000000000000000000000041c400000000000000000000000000000000000092e700000000000000000000000000000000a27d000000000000e18efe3500001cc894e28273000000000000000000000000c602628f000000000000000085a800000000000000000000000000000000d28700000000000000000000000000000000000000000000000000003b18000000000000000000009d4a00000000000000001dc9422e000000000000cc60000000000000000000000000b17954e621775c2374a100000000000000000000000000000000000000000000000000000000238b0000000000000000000000000000000010c941d36671000000000000000000000000000000000000c4a90000000072e971a400000000000000000000000000000000000000009dce000041ec000000000000000000000000000000000000d05c0000000000000000000000000000000000000000000000008272000000000000aa4b00000000000015b01df1000042167443db370000000000005c6e0000000034c029bb0000000000000000000000000000000000001a3f00000000000000000000000000000000000000000000721700000000000000000000d481000000000000000000000000000000000000000000000000000000000000e1c2a2300000000000000000f89600000000000000000000000000000000000000000000183a0000000000000000b672c1850000000000000000000000000000a9d10000000000000000000000000000000000000000d20300000000000000000000000000000000000000000000000000000000000000000000000000003bdc200a0000000000003e2c0000000000000000000000000000000020 else 0xb58800005081000000000000000000000000000000000000c1c700000000000000000000b1bf0000000056670000000000000000000000000000000000000000000000000000000000000000000000006c090000000000000000000000000000000000000000000000000000000000000000000000000000813d72433450000000000000000000000000000000000000ccaa00000000000000000000000000000000000000000000000081250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe4d56550000000085c900000000000000000000000000000000000000000000000043aa23b100000000000000000000903f0000000000002270f3f100000000398e000000000000000000000aad0000000000000000000000000000000000008b0f00000000000000000000000035ce000000008a82805900000000000000000000226d00000000000000000000850100000000000000000000000000000000000000000000000042cf509500000000000000000000000000000000000000000000000000000000f556124b0000000000000000000042dd8e4c00000000000000001e27000000)))))
def g63D10 (j : Nat) : Nat := 0x2238c1888a418c38a88638c22295c18e28c88690e70c8a470e3063223923062a248e3062a23863088a470d95c18e88d95c18a8a570e18a88f70690a18e89230a19238c88a1a238c20695c3a228695c88e28d95c1a228c8e57062a470d95c88638d95c8862bcd02451835c562540b74ed26451023ccc9324db324b72947224c811c8000003c0a8601383c0a812001ff54ff2a7f553f8a9fe52fe297f90bf885fc32ffa8ff947faa3fc51ffa0ff907fa83fc41ff90ff087fea1fe50fea87f143fe81fe40fea07f103fe41fc20ff887f843fa21fc10
def g63H10 (j : Nat) : Nat := (if j<1 then 0x2561d02e00039d6000292270fac8626a31c40000001b1e8001c6ce06ba146848000021ee70118a0149ab1b9f00e921b89760000000e95d022a20800102a00000000000615557f470800000000009959d18243390fea7809e23aa83c831143c0000000899c46e00031b68661225eac8001c0780000003295e0f800000072580000000a17800104d8000e941a105608001a51d5c4000000000000000004ce9c3d95b3e5a800000078d0000000122380010062a2671992c200022439a31c97d7080000007d37854800001624d1e8d823967800004555a14964bd3cab2066a850800000000000001a5d05ed5b6000304ad5ab8ba000062a000000000010af8af42440003c65c2500008168000000000017db0b80003d940004988c3d000165d1a88030f99200000000000a7180e000067f000000040800000248004580f64c800000000000000000a76508440331900000a2c00000000000000000091a0000194459ad7781fe0994224a7c00044d8000409672c800000028fc0000000000000000000000001a01893b95000000000000000000000128c20340000000000000000000000000000000229d496e01305280000000d5e43280000000001a85800000000000000000000755010a000168ee8575858001a980000000000173cbdc0000000000079a0000626f434c09c000742359800000000e24000686200055ce000507d226f02a00022640000000000000089e8001e506e0c83b800000035540000000000723c0000001f5e800079b80010b1c0b4000000000031714538000589de7b87d8000a1b00000138000ea169d064a01ed8b50000c1a00000000001f5d16c95740000633ed8800000000005aad6752a520000000000714d8790000c248000000000000061d324d0000660547d6679909844accaa7bd0e0e42e197e9b00007108000a9a8169086042a00000000000000e49800000028d5c3c80000007455e670000000083200022d0000786057600000000000000413ae9e0000000502c6aa00000000000a3780016610000805695e000000000009ae00000014393229e11d1b8e7d0000796800025c800000010be000557c0000001a560000aae31180000000000000000040cc000000000000000001e280000000a2c2458c73800000000000000001d7d56b248d11b00004a0c000000000072b40000000000000000000001005ec2c7200000000001e31dca2000000158e800029a16779132a1dd6e3ca554e8000000092d81151b4639984105870a600000000000001c80f52d652622187e5e3d05708b6000213d4410000638800000000012b12d6000030b2e838001e4c51f000000006018cf3c0c0010251ac4108127500a000005b400d08460310000900311c2029c22110032800302d601b5230102608000004640aca028c002946116022 else 0x4e820000000000000043f8000b6c0001e4b80000000001d678296a592826073358000000000001886e5e755c0007213ea9b162b8f80000002d3468280006a194265676293b6d6ddc000022a00000000006070000000000001de000000102b0000000656800000000000000000758400022ce0000000f730000c400001a23000000000012447dbce00800158280000000000000000000000000000001b471125456c2aa00000000000001232000000000000a380000000000000000061ca2460007aba000511f03b341aaa60001a7f8a8a000384c000120656f800106930a3e37000043e19ca000000000008bde2aea7761d0000000000000000002a400000000000c820001c6300000000000278e24a0000000000002800000000000001a8b80013a3c0d800039f348148a40000001601505c0000001a1e2a83c450000000000000000000000000266ca62000000000000000000000000000000030fa0005d9686899aca8cb9a60000000000425f2198001c900d3800000019301ad346f000043c0001277000001edd78000000140000000001ce486e800047ec56c00008a0000213f247423faa6a97c0007186000381709d000045580000000000000000165beaca00000000000000000000000059be0000000000000156b000000044a0000352400000002b3000000076580000000e0c02800007e74000000000021ab671988a0000000809317e000000000000016480001463c5ba0000001a419890000000057e800000078420000001ea30001f2f70d781d8000000000000079e7c60a1dafa00001a45800009335f900d800000028060000001979800000700006a93ab6e88da73c3032c04368001c0e80000000000000000000050653b5000000069ea15480000005dda0000000ea88000e080000f860001c7a3aa0000000000000000000001b0d80000007aae000000800000000001a7e000000000000000006938b6b800097c800000000000000000251647885b000000000000006c2cb9c421a2068001c0280000000001a4aad0a00022bec9551)
def g63D11 (j : Nat) : Nat := 0x24e0bf
def g63H11 (j : Nat) : Nat := 0xb7000793c0581fcb000000000000000000000000048a00000000c2e00000000000a300041132a0000000081a0010d000000c40000000000000000000000000000131a2400000000568acd8f00000000000001b6c0000080c22c00000000000000000000000f00053a000000030000000000000000000000000002490000000000000000180000000f140000078500053c820c4000003440000000014d800000000000000000008a0000000028080000000000000000c7f4e00000000000000001e6400000f40000007ce0000000000000000000000000000000000000000008e000000000000000000000028008e
def g63L : Nat → Packing
  | 5 => (104,6,5,0,0,6,0,g63D5)
  | 6 => (869,5,5,0,0,12,0,g63D6)
  | 7 => (1789,4,5,0,0,16,0,g63D7)
  | 8 => (1658,3,5,0,0,16,0,g63D8)
  | 9 => (363,2,5,0,0,14,0,g63D9)
  | 10 => (33,1,5,0,0,10,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 27 283 5 12 7 1 g63H6
  | 7 => lookupWord 207 4159 4 15 10 1 g63H7
  | 8 => lookupWord 445 8923 5 16 11 1 g63H8
  | 9 => lookupWord 430 12925 4 16 11 1 g63H9
  | 10 => lookupWord 97 981 5 14 9 1 g63H10
  | 11 => lookupWord 8 171 3 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_48 : block g63 5 48 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_96 : block g63 5 96 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 104=true := (@block_merge g63 5 0 48 56 g63P5_0 (@block_merge g63 5 48 48 8 g63P5_48 g63P5_96))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_13 : block g63 6 13 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_61 : block g63 6 61 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_109 : block g63 6 109 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_157 : block g63 6 157 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_205 : block g63 6 205 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_253 : block g63 6 253 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_301 : block g63 6 301 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_349 : block g63 6 349 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_397 : block g63 6 397 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_445 : block g63 6 445 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_493 : block g63 6 493 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_541 : block g63 6 541 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_589 : block g63 6 589 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_637 : block g63 6 637 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_685 : block g63 6 685 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_733 : block g63 6 733 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_781 : block g63 6 781 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_829 : block g63 6 829 40=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 869=true := (@block_merge g63 6 0 397 472 (@block_merge g63 6 0 157 240 (@block_merge g63 6 0 61 96 (@block_merge g63 6 0 13 48 g63P6_0 g63P6_13) (@block_merge g63 6 61 48 48 g63P6_61 g63P6_109)) (@block_merge g63 6 157 96 144 (@block_merge g63 6 157 48 48 g63P6_157 g63P6_205) (@block_merge g63 6 253 48 96 g63P6_253 (@block_merge g63 6 301 48 48 g63P6_301 g63P6_349)))) (@block_merge g63 6 397 240 232 (@block_merge g63 6 397 96 144 (@block_merge g63 6 397 48 48 g63P6_397 g63P6_445) (@block_merge g63 6 493 48 96 g63P6_493 (@block_merge g63 6 541 48 48 g63P6_541 g63P6_589))) (@block_merge g63 6 637 96 136 (@block_merge g63 6 637 48 48 g63P6_637 g63P6_685) (@block_merge g63 6 733 48 88 g63P6_733 (@block_merge g63 6 781 48 40 g63P6_781 g63P6_829)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 46=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_46 : block g63 7 46 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_94 : block g63 7 94 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_142 : block g63 7 142 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_190 : block g63 7 190 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_238 : block g63 7 238 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_286 : block g63 7 286 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_334 : block g63 7 334 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_382 : block g63 7 382 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_430 : block g63 7 430 23=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_453 : block g63 7 453 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_501 : block g63 7 501 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_549 : block g63 7 549 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_597 : block g63 7 597 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_645 : block g63 7 645 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_693 : block g63 7 693 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_741 : block g63 7 741 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_789 : block g63 7 789 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_837 : block g63 7 837 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_885 : block g63 7 885 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_933 : block g63 7 933 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_981 : block g63 7 981 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1029 : block g63 7 1029 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1077 : block g63 7 1077 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1125 : block g63 7 1125 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1173 : block g63 7 1173 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1221 : block g63 7 1221 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1269 : block g63 7 1269 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1317 : block g63 7 1317 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1365 : block g63 7 1365 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1413 : block g63 7 1413 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1461 : block g63 7 1461 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1509 : block g63 7 1509 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1557 : block g63 7 1557 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1605 : block g63 7 1605 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1653 : block g63 7 1653 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1701 : block g63 7 1701 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1749 : block g63 7 1749 40=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 1789=true := (@block_merge g63 7 0 885 904 (@block_merge g63 7 0 430 455 (@block_merge g63 7 0 190 240 (@block_merge g63 7 0 94 96 (@block_merge g63 7 0 46 48 g63P7_0 g63P7_46) (@block_merge g63 7 94 48 48 g63P7_94 g63P7_142)) (@block_merge g63 7 190 96 144 (@block_merge g63 7 190 48 48 g63P7_190 g63P7_238) (@block_merge g63 7 286 48 96 g63P7_286 (@block_merge g63 7 334 48 48 g63P7_334 g63P7_382)))) (@block_merge g63 7 430 215 240 (@block_merge g63 7 430 71 144 (@block_merge g63 7 430 23 48 g63P7_430 g63P7_453) (@block_merge g63 7 501 48 96 g63P7_501 (@block_merge g63 7 549 48 48 g63P7_549 g63P7_597))) (@block_merge g63 7 645 96 144 (@block_merge g63 7 645 48 48 g63P7_645 g63P7_693) (@block_merge g63 7 741 48 96 g63P7_741 (@block_merge g63 7 789 48 48 g63P7_789 g63P7_837))))) (@block_merge g63 7 885 432 472 (@block_merge g63 7 885 192 240 (@block_merge g63 7 885 96 96 (@block_merge g63 7 885 48 48 g63P7_885 g63P7_933) (@block_merge g63 7 981 48 48 g63P7_981 g63P7_1029)) (@block_merge g63 7 1077 96 144 (@block_merge g63 7 1077 48 48 g63P7_1077 g63P7_1125) (@block_merge g63 7 1173 48 96 g63P7_1173 (@block_merge g63 7 1221 48 48 g63P7_1221 g63P7_1269)))) (@block_merge g63 7 1317 240 232 (@block_merge g63 7 1317 96 144 (@block_merge g63 7 1317 48 48 g63P7_1317 g63P7_1365) (@block_merge g63 7 1413 48 96 g63P7_1413 (@block_merge g63 7 1461 48 48 g63P7_1461 g63P7_1509))) (@block_merge g63 7 1557 96 136 (@block_merge g63 7 1557 48 48 g63P7_1557 g63P7_1605) (@block_merge g63 7 1653 48 88 g63P7_1653 (@block_merge g63 7 1701 48 40 g63P7_1701 g63P7_1749))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3 : block g63 8 3 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_51 : block g63 8 51 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_99 : block g63 8 99 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_147 : block g63 8 147 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_195 : block g63 8 195 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_243 : block g63 8 243 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_291 : block g63 8 291 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_339 : block g63 8 339 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_387 : block g63 8 387 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_435 : block g63 8 435 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_483 : block g63 8 483 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_531 : block g63 8 531 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_579 : block g63 8 579 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_627 : block g63 8 627 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_675 : block g63 8 675 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_723 : block g63 8 723 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_750 : block g63 8 750 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_798 : block g63 8 798 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_846 : block g63 8 846 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_894 : block g63 8 894 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_942 : block g63 8 942 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_990 : block g63 8 990 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1038 : block g63 8 1038 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1086 : block g63 8 1086 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1134 : block g63 8 1134 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1182 : block g63 8 1182 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1230 : block g63 8 1230 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1278 : block g63 8 1278 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1326 : block g63 8 1326 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1374 : block g63 8 1374 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1422 : block g63 8 1422 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1470 : block g63 8 1470 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1477 : block g63 8 1477 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1525 : block g63 8 1525 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1573 : block g63 8 1573 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1621 : block g63 8 1621 37=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1658=true := (@block_merge g63 8 0 798 860 (@block_merge g63 8 0 387 411 (@block_merge g63 8 0 147 240 (@block_merge g63 8 0 51 96 (@block_merge g63 8 0 3 48 g63P8_0 g63P8_3) (@block_merge g63 8 51 48 48 g63P8_51 g63P8_99)) (@block_merge g63 8 147 96 144 (@block_merge g63 8 147 48 48 g63P8_147 g63P8_195) (@block_merge g63 8 243 48 96 g63P8_243 (@block_merge g63 8 291 48 48 g63P8_291 g63P8_339)))) (@block_merge g63 8 387 192 219 (@block_merge g63 8 387 96 96 (@block_merge g63 8 387 48 48 g63P8_387 g63P8_435) (@block_merge g63 8 483 48 48 g63P8_483 g63P8_531)) (@block_merge g63 8 579 96 123 (@block_merge g63 8 579 48 48 g63P8_579 g63P8_627) (@block_merge g63 8 675 48 75 g63P8_675 (@block_merge g63 8 723 27 48 g63P8_723 g63P8_750))))) (@block_merge g63 8 798 432 428 (@block_merge g63 8 798 192 240 (@block_merge g63 8 798 96 96 (@block_merge g63 8 798 48 48 g63P8_798 g63P8_846) (@block_merge g63 8 894 48 48 g63P8_894 g63P8_942)) (@block_merge g63 8 990 96 144 (@block_merge g63 8 990 48 48 g63P8_990 g63P8_1038) (@block_merge g63 8 1086 48 96 g63P8_1086 (@block_merge g63 8 1134 48 48 g63P8_1134 g63P8_1182)))) (@block_merge g63 8 1230 240 188 (@block_merge g63 8 1230 96 144 (@block_merge g63 8 1230 48 48 g63P8_1230 g63P8_1278) (@block_merge g63 8 1326 48 96 g63P8_1326 (@block_merge g63 8 1374 48 48 g63P8_1374 g63P8_1422))) (@block_merge g63 8 1470 55 133 (@block_merge g63 8 1470 7 48 g63P8_1470 g63P8_1477) (@block_merge g63 8 1525 48 85 g63P8_1525 (@block_merge g63 8 1573 48 37 g63P8_1573 g63P8_1621))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_19 : block g63 9 19 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_67 : block g63 9 67 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_115 : block g63 9 115 31=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_146 : block g63 9 146 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_194 : block g63 9 194 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_242 : block g63 9 242 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_290 : block g63 9 290 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_338 : block g63 9 338 25=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 363=true := (@block_merge g63 9 0 146 217 (@block_merge g63 9 0 67 79 (@block_merge g63 9 0 19 48 g63P9_0 g63P9_19) (@block_merge g63 9 67 48 31 g63P9_67 g63P9_115)) (@block_merge g63 9 146 96 121 (@block_merge g63 9 146 48 48 g63P9_146 g63P9_194) (@block_merge g63 9 242 48 73 g63P9_242 (@block_merge g63 9 290 48 25 g63P9_290 g63P9_338))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 33=true := g63P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P11_0 : block g63 11 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B11 : block g63 11 0 1=true := g63P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
  · exact g63B10
  · exact g63B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K65567) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63R : Impossible true graph 11 sixInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=11) (i:=0) (before_sound K65567 V65567) g63G g63T (by decide) (by decide +kernel)

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (3937060992 * 2 ^ 32 + 3901259776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

theorem monoWitnessBasis : PEqualNP.MetaComplexity.Monotone2 monoWitness := by
  intro g hg
  simp only [monoWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem monoWitnessCorrect : ∀ x : Fin 6 → Bool,
    monoWitness.eval (List.ofFn x) = flatValue x := by
  decide +kernel

theorem lower_with_not (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (hnot : ∃ g ∈ C.gates, g.op = GateOp.not)
    (comp : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = flatValue x) :
    13 ≤ C.gates.length := by
  have low := binaryLower C legal
    (funext fun x => (comp x).trans (flat_correct x).symm) g63R
  obtain ⟨g, hg, ho⟩ := hnot
  have lt : C.gates.countP (fun g => !isNot g) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun g => !isNot g)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot, ho] at eq
  omega

end PEqualNP.Outside.L_meta_89618

open PEqualNP.Outside.L_meta_89618 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_89618 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937060992 * 2 ^ 32 + 3901259776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937060992 * 2 ^ 32 + 3901259776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨C, legal, size, computes⟩ := hs
  by_cases hnot : ∃ g ∈ C.gates, g.op = GateOp.not
  · have large := lower_with_not C legal hnot computes
    have hw : monoWitness.size = 13 := rfl
    have hc : C.gates.length ≤ s := size
    exact ⟨monoWitness, monoWitnessBasis, by omega, monoWitnessCorrect⟩
  · refine ⟨C, ?_, size, computes⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := legal g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at ops
    exact ⟨ops.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hnot ⟨g, hg, eq⟩).elim)), hlen⟩
