import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_86775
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
def graph : Sig := 0xeee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000eee8e8a8eca0c000
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && ((x 2 && (x 4 || x 5)) || (x 5 && (x 1 || (x 3 && x 4))))) || (x 1 && ((x 2 && (x 3 || (x 4 && x 5))) || (x 3 && x 4)))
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
  (x 0 &&& ((x 2 &&& (x 4 ||| x 5)) ||| (x 5 &&& (x 1 ||| (x 3 &&& x 4))))) ||| (x 1 &&& ((x 2 &&& (x 3 ||| (x 4 &&& x 5))) ||| (x 3 &&& x 4)))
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
  (x 0 &&& ((x 2 &&& (x 4 ||| x 5)) ||| (x 5 &&& (x 1 ||| (x 3 &&& x 4))))) ||| (x 1 &&& ((x 2 &&& (x 3 ||| (x 4 &&& x 5))) ||| (x 3 &&& x 4)))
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
def sixEdge (x : Fin 6 → Bool) := (x 0 && ((x 2 && (x 4 || x 5)) || (x 5 && (x 1 || (x 3 && x 4))))) || (x 1 && ((x 2 && (x 3 || (x 4 && x 5))) || (x 3 && x 4)))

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
def neighborRow (i : Fin 6) : Nat := [20, 12, 10, 6, 5, 3].getD i.val 0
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

def g6172Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g6172C : List ColumnInfo := []
def g6172A : List (List Nat) := [[]]
def g6172D3 (j : Nat) : Nat := 0x7
def g6172L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g6172D3)
  | _ => emptyPacking
def g6172I (_ _ : Nat) : Option (Nat × Nat) := none
def g6172 : Forest := ⟨6172,3,fun i => g6172Y[i]?.getD (0,0),g6172C,g6172A,g6172L,g6172I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6172P3_0 : block g6172 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g6172B3 : block g6172 3 0 1=true := g6172P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6172T : checkedTables g6172 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g6172 0 0 0 = true)
  · exact (rfl : block g6172 1 0 0 = true)
  · exact (rfl : block g6172 2 0 0 = true)
  · exact g6172B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6172G : graphValid g6172 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low6172 : Lower true (varsX 6172) (graphGoal 6172) 4 := lower_forest (g:=g6172) (i:=0) (hints:=275416875008) (before_sound [] baseKnown) g6172G g6172T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K6172 := extendKnown [] 4 [(6172,[]),(12337,[67,83,32]),(18454,[49,33]),(18470,[84,49,33]),(18482,[67,83,33]),(18484,[67,83]),(34858,[84,33]),(36901,[84,48,32]),(69660,[]),(81927,[16,64,49,32]),(81939,[49,32]),(98311,[16,64,49,32]),(98315,[65,49,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V6172 : Known true K6172 := extend_ok (m:=6172) baseKnown low6172 (by decide +kernel)
def g2102Y : Array (Bits × Bits) := #[(0x0,0x0),(0x1cccc,0xd4e4),(0xfffffffffffffffffffffffffffffffffe7773,0xfffffffffffffffffffffffffffffffffc5051),(0x0,0x0),(0xffffffffffffffffffffffffffffffffff8663,0x3aea2),(0x3f99c,0x32b08),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2102C : List ColumnInfo := []
def g2102A : List (List Nat) := [[]]
def g2102D3 (j : Nat) : Nat := 0xf
def g2102L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2102D3)
  | _ => emptyPacking
def g2102I (_ _ : Nat) : Option (Nat × Nat) := none
def g2102 : Forest := ⟨2102,3,fun i => g2102Y[i]?.getD (0,0),g2102C,g2102A,g2102L,g2102I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2102P3_0 : block g2102 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2102B3 : block g2102 3 0 1=true := g2102P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2102T : checkedTables g2102 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2102 0 0 0 = true)
  · exact (rfl : block g2102 1 0 0 = true)
  · exact (rfl : block g2102 2 0 0 = true)
  · exact g2102B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2102G : graphValid g2102 (boundsBefore K6172) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2102 : Lower true (varsX 2102) (graphGoal 2102) 4 := lower_forest (g:=g2102) (i:=0) (hints:=70643626295296) (before_sound K6172 V6172) g2102G g2102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2102 := extendKnown K6172 4 [(2102,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2102 : Known true K2102 := extend_ok (m:=2102) V6172 low2102 (by decide +kernel)
def g18486Y : Array (Bits × Bits) := #[(0x0,0x0),(0xffffffffffffffffffffffffffffffffff7437,0xffffffffffffffffffffffffffffffffff0013),(0xbb86,0x304),(0x0,0x0),(0xc2f8,0x30a8),(0xffffffffffffffffffffffffffffffffffed49,0xcc40),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g18486C : List ColumnInfo := [(16,0,18470,0,4),(4,0,18482,0,4),(32,0,18454,0,4),(2,0,18484,0,4)]
def g18486A : List (List Nat) := [[],[84],[66],[82],[33],[65],[81],[33,84],[65,82]]
def g18486D3 (j : Nat) : Nat := 0x8028023ea6a1221e12148110
def g18486D4 (j : Nat) : Nat := 0x4088058702fd0910bd42443e48110
def g18486H4 (j : Nat) : Nat := 0x68000000000000a1
def g18486D5 (j : Nat) : Nat := 0x83227d10
def g18486H5 (j : Nat) : Nat := 0x2c50028100284002c000000002d00000000000000022700000206000000000000000000000000000000
def g18486D6 (j : Nat) : Nat := 0x3904f
def g18486H6 (j : Nat) : Nat := 0xe06600000000000000c6d800000000000294000000001e4
def g18486L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g18486D3)
  | 4 => (3,2,2,0,0,5,0,g18486D4)
  | 5 => (1,1,2,0,0,0,0,g18486D5)
  | 6 => (1,0,2,0,0,0,0,g18486D6)
  | _ => emptyPacking
def g18486I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g18486H4
  | 5 => lookupWord 1 39 0 10 2 4 g18486H5
  | 6 => lookupWord 1 25 0 9 1 4 g18486H6
  | _ => fun _ => none
def g18486 : Forest := ⟨18486,6,fun i => g18486Y[i]?.getD (0,0),g18486C,g18486A,g18486L,g18486I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486P3_0 : block g18486 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g18486B3 : block g18486 3 0 2=true := g18486P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486P4_0 : block g18486 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g18486B4 : block g18486 4 0 3=true := g18486P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486P5_0 : block g18486 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g18486B5 : block g18486 5 0 1=true := g18486P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486P6_0 : block g18486 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g18486B6 : block g18486 6 0 1=true := g18486P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486T : checkedTables g18486 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g18486 0 0 0 = true)
  · exact (rfl : block g18486 1 0 0 = true)
  · exact (rfl : block g18486 2 0 0 = true)
  · exact g18486B3
  · exact g18486B4
  · exact g18486B5
  · exact g18486B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g18486G : graphValid g18486 (boundsBefore K2102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low18486 : Lower true (varsX 18486) (graphGoal 18486) 7 := lower_forest (g:=g18486) (i:=0) (hints:=70506183657472) (before_sound K2102 V2102) g18486G g18486T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K18486 := extendKnown K2102 7 [(18486,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V18486 : Known true K18486 := extend_ok (m:=18486) V2102 low18486 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffc3f,0xffffffffffffffffffffffffffffffd6aedc33),(0xf87c3f8,0xb8bc358),(0xfffffffffffffffffffffffffffffff1f9ffc7,0xffffffffffffffffffffffffffffffe1d965c5),(0x0,0x0),(0xfffffffffffffffffffffffffffffffe01f3c7,0x3e67b2c6),(0x3ffe0ff8,0x3d743ba8),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,48,98311,0,4),(0,6,12337,0,4)]
def g55A : List (List Nat) := [[]]
def g55D6 (j : Nat) : Nat := 0x105f
def g55L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g55D6)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,6,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 1=true := g55P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact (rfl : block g55 4 0 0 = true)
  · exact (rfl : block g55 5 0 0 = true)
  · exact g55B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K18486) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 7 := lower_forest (g:=g55) (i:=0) (hints:=105896718123540) (before_sound K18486 V18486) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K18486 7 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V18486 low55 (by decide +kernel)
def g2110Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffff684729db7a1,0xfffffffffffffffffffffffffff200245d2701),(0xfffffffffffffffffffffffffff9fb9d7a623d,0xfffffffffffffffffffffffffff9280850202d),(0xfffffffffffffffffffffffffff11c0a07de63,0xd7e0a06de60),(0x1fc97195dd6,0x2d0d7295992),(0xe1f7ae6a9da,0x48751a280d2),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2110C : List ColumnInfo := [(32,2,6172,0,4),(4,16,34858,0,4),(2,8,18484,0,4),(16,8,18470,0,4),(0,8,18486,0,7),(8,0,2102,0,4),(32,8,18454,0,4)]
def g2110A : List (List Nat) := [[],[65,82]]
def g2110D4 (j : Nat) : Nat := 0x2a7b9ac229281531cd6114940e88a598c62a046e76149315032bb1cc6a8881591c96354440acce431aa22065565cc631103a329663188811b5d4624c440c6ec8a8a622066462545311031ab22a21888199989510c440
def g2110D5 (j : Nat) : Nat := 0x50430420411430431420850c00c50800c20021400830c1002040046060633331506062b861087a13306061090862b800607aea12ba5a1109b151086060a8786030027d658c740f5cc631d03d7318c640db98c525036d6314940db984525036d6114940db14b315037751cc5409f996315036c528c540f5cc6315027c654c540db14931503776354440dd98d51103756354440dd18d511036e52cc440dd547311027d658c440db94a3110375518c440f5cc6311027f654c440afd9131102ec624c440db9493110375514c4409f594311036e520c440dd544311027f64544309fd95410c27d6550430dd545410c27d6590e10cf55141842e86250210
def g2110H5 (j : Nat) : Nat := 0x220000000000000000000000000009478e18000000000000000000000029c017000000002600003cb0b001000000000000000002240000320020200001a80000000031a00
def g2110D6 (j : Nat) : Nat := 0x21840207800c6108030863104020c2010811804270200c61e004e046010610184008218c2200820803280218021002018208020042180c02030185ab1f7ab5556773b90c1c60f26c2f94860479d4c0600804020502004060101004001fe50507f8a0a0ff8c740ff98c81fe31903fe62a07f8c540fe98a81ff31103fc62207f4c440fe18881fd410c3fc87087f50610beaa4837d51d02fea2a05f54440beaa4617d510c2faa9087e50210beaa0216e52106f4a020de54041b6292815e53102baa6205b94840bb288817551102d8a4985b94b10
def g2110H6 (j : Nat) : Nat := 0x61a809a6800000720000263480000000054a16400000000c7c00000a120031000000000385699d0803800000944c160039302c70e80800001a2d0309200000211800f2e0018a000000333c780020e000a3e9d0000030f000000000ce210c4200000088000a300009500000341800000000c8800000000000000000018d59b00000000718000304c2578800
def g2110D7 (j : Nat) : Nat := 0xb004431061080231c0110c4085c100cc048432c10140843a8124292846e5400422c422c1200fe41fd41fc41ff40fe40fd40fc40fe30fd30fc30ff10fe10fd10fc10
def g2110H7 (j : Nat) : Nat := 0x30420e0000059300000000000000f66cc98ff2a00000000d1022cce99033140000294e19787048000000004700000000000000e3c0036c000e9000000000f2c0000000000000000000001325aeba20000000008200000000000000000000000000021008500135000000000000000001340002e0000000000000000000000000000e48004e20000038e59700000327000b22000000008420010f80063600385000000000000000000000000000000000000c1bd6800000000607af0000000000060300000383020c02a
def g2110D8 (j : Nat) : Nat := 0x203f
def g2110H8 (j : Nat) : Nat := 0x1f000000000072918000000b4988000000000000000002fa00000000000000022e0036802220000001820000000c847957140000d980098004400001ba000000000000000000000000000f3003c1365c800006b000c000000a
def g2110L : Nat → Packing
  | 4 => (14,4,3,0,0,0,0,g2110D4)
  | 5 => (39,3,3,0,0,8,0,g2110D5)
  | 6 => (35,2,3,0,0,9,0,g2110D6)
  | 7 => (14,1,3,0,0,8,0,g2110D7)
  | 8 => (1,0,3,0,0,0,0,g2110D8)
  | _ => emptyPacking
def g2110I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 67 0 9 4 1 g2110H5
  | 6 => lookupWord 9 97 5 11 6 1 g2110H6
  | 7 => lookupWord 9 148 3 11 6 1 g2110H7
  | 8 => lookupWord 4 79 2 9 4 1 g2110H8
  | _ => fun _ => none
def g2110 : Forest := ⟨2110,8,fun i => g2110Y[i]?.getD (0,0),g2110C,g2110A,g2110L,g2110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P4_0 : block g2110 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B4 : block g2110 4 0 14=true := g2110P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_0 : block g2110 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_1 : block g2110 5 1 38=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B5 : block g2110 5 0 39=true := (@block_merge g2110 5 0 1 38 g2110P5_0 g2110P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_0 : block g2110 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_11 : block g2110 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_20 : block g2110 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B6 : block g2110 6 0 35=true := (@block_merge g2110 6 0 11 24 g2110P6_0 (@block_merge g2110 6 11 9 15 g2110P6_11 g2110P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P7_0 : block g2110 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B7 : block g2110 7 0 14=true := g2110P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P8_0 : block g2110 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B8 : block g2110 8 0 1=true := g2110P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110T : checkedTables g2110 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2110 0 0 0 = true)
  · exact (rfl : block g2110 1 0 0 = true)
  · exact (rfl : block g2110 2 0 0 = true)
  · exact (rfl : block g2110 3 0 0 = true)
  · exact g2110B4
  · exact g2110B5
  · exact g2110B6
  · exact g2110B7
  · exact g2110B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110G : graphValid g2110 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2110 : Lower true (varsX 2110) (graphGoal 2110) 9 := lower_forest (g:=g2110) (i:=0) (hints:=70644430018560) (before_sound K55 V55) g2110G g2110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2110 := extendKnown K55 9 [(2110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2110 : Known true K2110 := extend_ok (m:=2110) V55 low2110 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0x6fe1970e,0x24219708),(0x0,0x0),(0xffffffffffffffffffffffffffffff9c02af53,0xfffffffffffffffffffffffffffffe9c800d13),(0xfffffffffffffffffffffffffffffe103ffce5,0x10bf0c4),(0x1e03d4bb2,0x162340a32),(0x1ffc0703c,0x1dbda6024),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(1,32,69660,0,4),(8,16,36901,0,4),(8,4,12337,0,4),(32,1,6172,0,4)]
def g4157A : List (List Nat) := [[]]
def g4157D6 (j : Nat) : Nat := 0x13044fc31
def g4157D7 (j : Nat) : Nat := 0x5a09f
def g4157H7 (j : Nat) : Nat := 0x1c000
def g4157L : Nat → Packing
  | 6 => (1,1,2,0,0,0,0,g4157D6)
  | 7 => (1,0,2,0,0,0,0,g4157D7)
  | _ => emptyPacking
def g4157I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 8 0 6 1 1 g4157H7
  | _ => fun _ => none
def g4157 : Forest := ⟨4157,7,fun i => g4157Y[i]?.getD (0,0),g4157C,g4157A,g4157L,g4157I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_0 : block g4157 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B6 : block g4157 6 0 1=true := g4157P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P7_0 : block g4157 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B7 : block g4157 7 0 1=true := g4157P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157T : checkedTables g4157 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4157 0 0 0 = true)
  · exact (rfl : block g4157 1 0 0 = true)
  · exact (rfl : block g4157 2 0 0 = true)
  · exact (rfl : block g4157 3 0 0 = true)
  · exact (rfl : block g4157 4 0 0 = true)
  · exact (rfl : block g4157 5 0 0 = true)
  · exact g4157B6
  · exact g4157B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157G : graphValid g4157 (boundsBefore K2110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 8 := lower_forest (g:=g4157) (i:=0) (hints:=35528508440596) (before_sound K2110 V2110) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K2110 8 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V2110 low4157 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffdcb1c3df7bd1,0xffffffffffffffffffffffffff840041ab49c1),(0x6f4e7c239f2e,0xc039a2a),(0xfffffffffffffffffffffffffff07f83dd543b,0x7aff2254141a),(0xffffffffffffffffffffffffffff8ffc62a0d7,0xffffffffffffffffffffffffffffebf2282055),(0x0,0x0),(0x7ff00040efe8,0x7bfdbb50e7a0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(4,1,34858,0,4),(8,32,98311,0,4),(8,2,36901,0,4),(4,32,98315,0,4)]
def g32815A : List (List Nat) := [[],[16,50]]
def g32815D4 (j : Nat) : Nat := 0x26d6215010
def g32815D5 (j : Nat) : Nat := 0x80200402751c0bf28881bc41102fca8085f15010
def g32815H5 (j : Nat) : Nat := 0x4d80000000000
def g32815D6 (j : Nat) : Nat := 0x220340b108419403c1e3c0fd32fc40fe30fc10
def g32815H6 (j : Nat) : Nat := 0x3580010000000000000000000018a480
def g32815D7 (j : Nat) : Nat := 0x7209f
def g32815H7 (j : Nat) : Nat := 0x12001d012fd190000000fc00000
def g32815L : Nat → Packing
  | 4 => (1,3,2,0,0,0,0,g32815D4)
  | 5 => (4,2,2,0,0,5,0,g32815D5)
  | 6 => (4,1,2,0,0,6,0,g32815D6)
  | 7 => (1,0,2,0,0,0,0,g32815D7)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g32815H5
  | 6 => lookupWord 1 19 0 7 2 1 g32815H6
  | 7 => lookupWord 1 19 0 7 2 1 g32815H7
  | _ => fun _ => none
def g32815 : Forest := ⟨32815,7,fun i => g32815Y[i]?.getD (0,0),g32815C,g32815A,g32815L,g32815I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P4_0 : block g32815 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B4 : block g32815 4 0 1=true := g32815P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_0 : block g32815 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 4=true := g32815P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P6_0 : block g32815 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B6 : block g32815 6 0 4=true := g32815P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P7_0 : block g32815 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B7 : block g32815 7 0 1=true := g32815P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815T : checkedTables g32815 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g32815 0 0 0 = true)
  · exact (rfl : block g32815 1 0 0 = true)
  · exact (rfl : block g32815 2 0 0 = true)
  · exact (rfl : block g32815 3 0 0 = true)
  · exact g32815B4
  · exact g32815B5
  · exact g32815B6
  · exact g32815B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815G : graphValid g32815 (boundsBefore K4157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 8 := lower_forest (g:=g32815) (i:=0) (hints:=105553384968196) (before_sound K4157 V4157) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K4157 8 [(32815,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V4157 low32815 (by decide +kernel)
def g65567Y : Array (Bits × Bits) := #[(0x277f671dc,0x1d0614c),(0xfffffffffffffffffffffffffffffd993b8fa3,0xfffffffffffffffffffffffffffff090220e83),(0xfffffffffffffffffffffffffffff9eecaf273,0xfffffffffffffffffffffffffffffd6e069033),(0xfffffffffffffffffffffffffffffe0f0d5ead,0xf4f4d56a4),(0xff00dbd0e,0xffc8db908),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65567C : List ColumnInfo := [(4,16,98315,0,4),(1,2,69660,0,4),(4,8,81939,0,4),(8,16,98311,0,4),(16,8,81927,0,4)]
def g65567A : List (List Nat) := [[]]
def g65567D6 (j : Nat) : Nat := 0x8043fe21fd20
def g65567D7 (j : Nat) : Nat := 0x38409f
def g65567H7 (j : Nat) : Nat := 0x740000
def g65567L : Nat → Packing
  | 6 => (2,1,3,0,0,0,0,g65567D6)
  | 7 => (1,0,3,0,0,0,0,g65567D7)
  | _ => emptyPacking
def g65567I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 9 0 6 1 1 g65567H7
  | _ => fun _ => none
def g65567 : Forest := ⟨65567,7,fun i => g65567Y[i]?.getD (0,0),g65567C,g65567A,g65567L,g65567I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_0 : block g65567 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B6 : block g65567 6 0 2=true := g65567P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P7_0 : block g65567 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B7 : block g65567 7 0 1=true := g65567P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567T : checkedTables g65567 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65567 0 0 0 = true)
  · exact (rfl : block g65567 1 0 0 = true)
  · exact (rfl : block g65567 2 0 0 = true)
  · exact (rfl : block g65567 3 0 0 = true)
  · exact (rfl : block g65567 4 0 0 = true)
  · exact (rfl : block g65567 5 0 0 = true)
  · exact g65567B6
  · exact g65567B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567G : graphValid g65567 (boundsBefore K32815) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65567 : Lower true (varsX 65567) (graphGoal 65567) 8 := lower_forest (g:=g65567) (i:=0) (hints:=413122429442) (before_sound K32815 V32815) g65567G g65567T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65567 := extendKnown K32815 8 [(65567,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65567 : Known true K65567 := extend_ok (m:=65567) V32815 low65567 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0xffffffff7c3ff1e19f7641bc27ae7cfff877e1,0x5e0228711008c04a674fd9877c0),(0xb3c07e7e6199bfe3fad3ebbdcf8b3e,0x104082044011b7f13283c99cc6893a),(0xffffffffc7ff9f81fe27ae5e7dfe557645f89f,0xffffffffeebb9991fae6af12e99a046641b01f),(0xfffffffffbe01ffe7fc9de41d871cfa7badd47,0xffffffff773d3fdbb6cd4843dc714fa33a5d05),(0xfffffffffc001fffbfce721f975b9698ffe659,0xffffffffaff05d7f3dfe1c3e875c9218fdc251),(0xffffe0003ff063a23aedbb4b3517fa,0xfffe6ffd79e043677b6dbb032506ea),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(1,34,69660,0,4),(4,48,98315,0,4),(8,6,12337,0,4),(16,40,81927,0,4),(8,48,98311,0,4),(2,9,18484,0,4),(32,9,18454,0,4),(4,17,34858,0,4),(8,18,36901,0,4),(4,40,81939,0,4),(32,3,6172,0,4),(0,9,18486,0,7),(0,16,32815,0,8),(0,32,65567,0,8),(16,9,18470,0,4),(0,2,4157,0,8),(8,0,55,0,7),(0,1,2110,0,9),(4,9,18482,0,4),(8,1,2102,0,4)]
def g63A : List (List Nat) := [[]]
def g63D3 (j : Nat) : Nat := 0x230132d7668843108510c450
def g63D4 (j : Nat) : Nat := 0x5058b8684905957319442a89764d0920b2ae632885416ae0a1241655cc6510aa24d9142482cab98ca21620d962959220d4210850c5132c5032441a84210a1a225d8a064883508421424465a34441904bb06228448cba5d99210c420c450982968d1126bb0a2188a11152e9766484314431143302cb3442188428862286c057668843108510c450a82d69d4aed990a2188a11236e87624d4210921142846dc0ec49a842124228664196688431443114020
def g63H4 (j : Nat) : Nat := 0x0
def g63D5 (j : Nat) : Nat := (if j<1 then 0x94812017610850aa9a84966084310850e0b5d8956084310850e235da636084310850e2a5d8906084310850a2769e9620d4210850e075da9520d4210850aa32999220d4210850ca36599220d4210850e235d99220d4210850ac32959220d4210850ae22819220d4210850e235d883d89421085083dea581205760c850a2769e6420d42d8450a27291981ce6258450c27a5e6420d4258450a2b68a742096418450b2328d849917218450a2728d989d26218450c2765e6420d4218450e23990835c9421845093569c935096118450c35e1c935096118450a2769e6420d42d4450c8b6199210c4214450c87618935084214450a95e999220d6114450ac52919220d6114450c956a4839896114450c9565883d096114450c9565883109611445082faa6646087350450927aa66460873504509272919220d760c450c27a5083209760c450a3368883209760c45083bea582209760c450a2b29182209760c4508372a576608430c450ca36199210c420c450d235d99210c420c450a27a93985db320c450b15688935d8510c450d1524e925d8510c450b0d291925d8510c450b0da90925d8510c450d1524c925d8510c450d15ea57610c510c450f05a917610c510c450d155d99210c510c450d8565843108510c450f055d843108510c450bc168843108510c450d15ea576cc8510c450a27a8f84a11768845082fea5842117688450a2769a7420d4288450a2769e6420d4288450d159d49350a6188450b3428d4298670884508376a47620d4248450a27a9e6420d4248450e071d66420d4248450a2b6a0765084248450ca3618935084248450d231d8935084248450d431d4935084248450ba128d4210a614845093ae999210c7048450d2a9919210c7048450d26990935087048450b6228d421087048450a27e9d98992420c63082fea584211760c420cb16199210c510c420c9a6199210c5114020d94658431443114020bd0688431443114020a1e295762017510a10c2724e8260a741941093328d929d27219410b2328d929d27219410b2328d849d27219410b2328d989d27219410b2328d929d17219410b2328d989d17219410b3128d945ca7119410a3329d836086550810c35618916147350810b15285859947350810917ea5651947350810c17661651947350810c17662951947350810c27a62941947350810c27662941947350810c33a62921947350810c33662921947350810d23a52921947350810c33661921947350810d23a51921947350810c35662911947350810d15a56911947350810d3164a911947350810c36662901947350810d34a46901947350810a1e2957620175108108abaa4656084310810a2b69c65608431081082fea78719542108108a76a46520d4210810a2769c6520d42108108376a67620d4294410d169949350a7014410 else 0xc0084004040401c1008000200008060402020041010080500610030400000060006000000d1d1000600d10000000044000000000000004400000000000000000000000000000000000006000000005500b54455000055004400005500000000000044a4a4000055005500000000000000000000007700000088777766006600550000550000000000000000443300000000330000001700000000000000000000000000000000000000000000000000000000000600000000000000a3569c902057518d42a1e69f912016519442a1ee9d912016519442a9ae89912016519442a1e69c912016519442a9a688912016519442d16e84905957319442d16a84905957319442d16684905957319442d16284905957319442c1eaa0905967119442c1e6a0905967119442d1ca84905967119442d1c684905967119442963a80956087350842963a94906087350842e1c9d6912016598442e1c9d5912016598442aa6a86932017519132a2ee9d912017519132aaae89912017519132aaa688912017519132d2a191922047055132ab8688912015418532ab4a869020d4298051a1ee9d962015214841d2669890614744c831aa3a806520d4210921a6369c95211320c921aa3a9895211320c921d239d493508421812183bea5822097610c5083dea5812057610c5083dea581205769085083dea5812077650850c2766294a187350850d54a80916147350850b45285859907350850b2368a919907350850935a84966087350850c17618956087350850927aa6646087350850c3661890608735085083dea5812057610850a3528d812057610850a1e2)
def g63H5 (j : Nat) : Nat := 0x1060002700000202c2800000000000000000000000000000000a58000000102000002004451ba18000028f84800000000000000000850000000000000007a0000000000000001a361e00000000000000000004000000e
def g63D6 (j : Nat) : Nat := (if j<5 then (if j<2 then (if j<1 then 0x420431dd0f410caa1021aae84a086550810d6741d0432a840863ba1d821954204355d08c10caa1021acd836086550810d3b42d0232a84086b960a81195420435e503400caa10210fd981947350810a6f4ad0c39a8408637e61861cd420429b92ac30e6a10214df966147350810a6e4b30a39a8408637619851cd42042ba922c28e6a10215d691d947350810e2fb2cca39a8408537e62651cd420429bb31328e6a1021c5e859947350810e2ec2cca39a8408477660651cd420438baca328e6a102159e941947350810aeb488ca39a8408537e60651cd420431bd30328e6a10214dd981947350810c6ecc0ca39a8408537a54651cd420438bd2a328e6a1021c9e941947350810e67490ca39a8408733648651cd420429bd22328e6a1021cd6911947350810e6d480ca39a840851f255765d4420431f2ec402ea21021678905d6651081093fcc2ca328840861f61d651944204317d28c38ca2102187d87a146510810c5ec3d08328840862f61d84194420431bd0f418ca210218dd87a0c6510810d4f42506328840863761d831944204353b08c18ca210218ed87a086510810d574250432884086b3a0e82194420431dd0ec10ca210218ed876086510810d574230432884086ab611821944204359b06c10ca210212ef976086510810c7ac3d02328840869da1681194420435cb05408ca210218f987a006510810d7940d00328840843f65e8694c4204297b2e32c86210212bd981944310810a5ecb8ca21884086ab9958210c42043558cac1086210214bd971974210810c5fc3ccaa1084084afa60655084204297b2e32a84210218bf871954210810d4f32906a1084086a719483508420431f2ed404e2210210fd9819474cc810c6f49b0e328640843f660651d0320425bb3032886190214dd97194430c810a6ecb8cb99064085a7a5065cc8320421fb313b485288210fe989d94294410c6f3b106a14a2086979948350a510421fb313b085288215d89350a7094410d2f32906a10a20871e997429c0510438f4cb214e028821c7a6550a7014410aec49a85380a20871e994429c05104399ccb3966418821479962107054852a3c482cb388ca21563255821cd4210ab1920c10e6a108598d981cc5250842c3d3a900b2cc2216a6a4c805d4644ca93b2c428e89906559890614744c831a4ecb10a3a26418e661d080551320c6f0b2421884288638af879d94210921d473b106a108490ea31948350842486d1926a108430243554916147350850c56bb30421884286275d883508421434a907312c2288a1c54935d8510c450e2abb08628862287155db321443114351b2c41a842104198e7420d428842093ccb10a208a01059c658510c45008293926c14e8328210dd981947350810a4f4a0ca39a8408516241655cc6510a51930b1a8421643a2a64a0a5414020 else 0x84314020dd53a304218a0106f29cd8210c50082dd32d422e4280413ea9810d72140209f4cc086b90a01069e6184314450082ed324218a228041a7a956183114020d3cc350a188a01047e65c840c4500825f32c42062280413e9922103114020d3cc30a8188a0105f2648430c450083ea086288622804176a94a1621140209f4cc087108a01052fa5075dd1628428f92abb2ea214218f9762017510a10b3c482eb328850856724d829d0650425b926c14e83282169c9360a7419410e4e49b053a0ca0862fa09829d06504297b25c3ae8328218bf87e097419410c5fc3904ba0ca08537a4a749cc6504393f253a4e632821c9e929d27319410e4ec94e9398ca0872724a749cc650429bf24ba2e632821c9f925d17319410e4e492e8b98ca0853b64a749c86504395d253a4e432821cad929d27219410c6f424e7390ca0863b61f849c8650431db0ec24e4328216cc936127219410e57424e9390ca0872b612749c86504395f313a4e432821cae989d27219410e56cc4e9390ca0872b262749c86504399f0939ce432821cce849ce7219410e66c24e7390ca08733212739c8650429dd253a2e432821cae929d17219410e56c94e8b90ca0862f211745c8650429d924ba2e432821caf925d17219410e56492e8b90ca0853ba53875c865042d9926c22e4328218ef872117219410e57c24e8b90ca0872b212745c86504395f313a2e432821cae989d17219410e56cc4e8b90ca0872b262745c86504395908ba2e432821caf985d17219410e564c2e8b90ca08733e11735c86504399d08b9ae432821ccd845cd7219410e66422e6b90ca08739e51729c4650439cd28b94e232821ce5945ca7119410e724a2e5388ca0862fe4b875906404317b25c3ac8320210fe981957210c10c774a70eb10c40863b25387588620431daecc1087290210ff985d8431481093fcc2ca32e840862f61e841974204317d0ec20cba10218dd87a0c65d0810d4f4250632e840863761d831974204353b08c18cba10218ee87a0865d0810d574250432e84086b3a0e82197420431db0ec10cba1021aae8460865d0810d56c230432e84086b360d82197420434ed0b408cba1021ae582a0465d0810d7940d0032e840849fe6165196420431dd24c38cb210218bd87a106590810c6ec3d0632c84086a7a1283196420431bb0ec18cb210218ed87a086590810d574250432c84086b3a0e82196420431db0ec10cb21021aae846086590810d66c1b0432c840863d61e81196420434ed0b408cb21021ae582a046590810d7940d0032c84084af6606510e4204297b2e32887210214bd97197429081093fcc2ca32a840851f25d65195420431bf27438caa10218dc93a1c6550810c77c950e32a840862fa1e84195420431bd0f418caa1021a9e84a0c6550810a6e4bb0632a8408637a1d83195) else (if j<3 then 0xde5d6498621142dcf24b24c3108a16e4925926188450e3b3ae8530c422871d9d64298621143d4e85214c3108a1c767550a6188450b6a49a8530c422871d9d442986211431ef0ebb2c3108a14f597991618845097acc2ed90c422863d61d76c8621142af5293ace1108a14f9969d27088450a7dcb2e9384422855e65c549c2211429f32c21ce1108a14f99690a7088450aec49a85384422853e658429c2211429f32c194e1108a1cf3429867088450e79214c3384422873c50a619c2211439e08530ce1108a10fc9761a4348450a5f4bcc921a422843f25d8610d211421ff31bb086908a14be979904348450c77bb50421a42284bbe598210d211431deecc1086908a1aae646084348450976cc087312422853ba5c439892114297d2f32684908a1c3c75993424845087fcc6ed212422843f66076909211430fb0c3ac84908a10fe97e19424845087e4c6eca12422843fa6076509211430ff0c3aa84908a14be979914248450e1e3acc8a124228637dd883509211431b8ec41a84908a195c7520d4248450cce3a106a1242286a799083509211431e8ec40a84908a197475205424845087ecb50e212422843fe6376109211421fb303b084908a187d861d44248450d56c3284212422872b1d94210921143a58eaa1084908a178c935084248450a7b4b88730a42285b9a484398521142dcb2421cc2908a14f69790a6148450b6a49a8530a422853da5c4298521143d4a84214c2908a14f99690c7048450e5d32486382422872e990431c121142bd524218e0908a15e99210c7048450e5d32684382422853e65a421c1211429f72ca10e0908a1cba645087048450aec49a84382422857c245421c1211429f32c210e0908a1da9421087048450a7ccb064382422843fe598710c2114317b0f32086108a18f596e1d2108450a3f4a90cb90622043fa60655c8311025bb3021cc4188818ef985ca620c44087fcbb0c290622043f65e84196211026f3302906228081a7986a162114040c76c14e538cc91863be0a725c6648c21fb2f40cc8294610fe989d54298630c6f3a906a14c31843fa62645cb518c2da926a14c228c614df9760a640c630e4f3a4c939063184b766264148318c353b313248418c618dd875d8420c630d4ec3cc8210631843f66275992218821ff30bb086288418ed766084314420c5fc2508bb0621051fa54845d83108317b08422ec188410fd98194740c420c7732b043a0621063b195821d0310835ad22c3086188412dd98194430c420a6ecb8ca218621053de5d6498431082dab2c21cc2188417c59210e610c420a7acbea930862105b565843144310835ab0c218a2188417c59210c510c420d56c3cc9214421072b5da74592210823df30bb087108418ed865d843884209f4c970e218a0106daa158210c500827d72ec108628041b68956 else (if j<4 then 0x8a1374985096114450b3bcb284b08a2285d524d4258451142ceb2c212c2288a1b54831096114450bac49a85380a22859e658429c0511421ff2ec3665a08a10ff9761832d045087ecc2ec196822862f5d88458a4114297b2543cc8a08a10ff966087350450c5f3230439a8228727662641cd4114393b25320e6a08a14df966087350450c6ec330439a8228727991821cd4114317d31326e4a08a1cad929937250450cbc42900b90822853b64b76988411429df24bb4c4208a18ef985ca621045087fcb30e190822843fa62645cb311421fb313b085988a187d869d442cc450b3acb08428e6228537648835d8311431b907412ec188a18ef82a09760c450a5e4a304bb0622852fa50825d8311431b906412ec188a18ed82209760c45087fcb3043a0622863be59821d0311431d92cc10e8188a196c95608740c450cf4483043a06228637e617610c3114393d28bb086188a1c9d76990430c450c6ebb30421862286a79918210c311430ff0d3aae4188a187f865d5720c450a5f4a10cb90622843fa62645c8311422fd312a2e4188a197885201720c450a76c96ed310622853be4976988311421fb303a4c4188a14ed921d2620c45096ecc08731062285b364843988311431df30b94c4188a197a9061c520c4508becc0e8290622851f6587414831142adb243a0a4188a135d9810c520c45087fcbb0da10622861f61a75d08311421ff2cc3884188a10ff97618420c45087ecc4ec210622843fe6176108311421fb30bb084188a187d869d4420c450d4ec308621062287275d84310831142f1b2421884188a18df985db320c450e3b4a2ec288622871d25176144311438ef24bb0a2188a1c76925d8510c450e3ac92ec288622871d2497614431142eab24218a2188a1c7576d08510c450b3acb084288622871d5d84214431143e2886210a2188a14fb965ca700c450abccb8a5380622853e65b429c0311429f32c214e0188a10ff9761843c845087ecc2ec21e422862f61e6410f211425df2cc1087908a18ed7660843c8450d573230421e4228537a4f845da2114317f09422ed108a18bd842117688450c3ec34eb3a4422852fa52765d22114297928bb2e9108a187f869d57488450a9f4a4eaba4422863b5db82592211431deec412c9108a18ed76209648845087fcb30439c422843fe5d8690e2114297b2f32487108a10ff97618438845087fcc2ec21c422843f6617610e2114297b2f32087108a18bd879904388450a5ecbcc9a14422843f6627690a211430fb0d3ac85108a1cad76d0a428845087f4c4eca14422843f2617650a2114297b2d3a285108a18bf869d14288450a5ecbcc8a1442286379d88350a211431baec41a85108a195e7520d4288450ccf3a106a1442286a79908350a211430fb0d3a885108a10fd985d83288450a7acbcc930c422853 else 0xa14c2284bd66242d8661142da926a16c3308a12f59810b6198450c6f4b906a14c22863765c8350a611435ad2241a85308a1ad59120d4298450b56c9086214c2284afe614210a61142d3926a1085308a167695a044298450b7948502214c22843fa5e82991611429bd25320e6b08a14df966087358450ace4a30439ac22862fa1e6410d611421fb3039cc4b08a18dd981ce6258450c6f420e7312c22863ba1372989611431bb0c39e84b08a1c9e641cf4258450c76c36e5a12c22872b99372d096114317b0c3a484b08a18bc8799142584508ef4b906a12c2286a799083509611431bf0c39884b08a18dd861cc4258450c77c36e4212c22863b61b7210961142b3926c14e8308a14bd929d16418450c5f3a704b20c22862f9d082590611429bd25324e6308a14ee929917218450a76492c8b90c22857324d845c8611429dd31322e4308a1cae849917218450e56c24c8b90c22853b261645c86114395d08b22e4308a18bd989d26218450c6f424e7310c22863ba11729886114317d313a2c4308a10fd97e1b4218450a5fcbac9a10c22863761a73d086114393cc939e84308a18ed865cb4218450e57322e5a10c22872b59172d086114317b0d3a484308a18ed865ca4218450c5fc34e8a10c22862fe1e64508611423bb2e41a84308a195e7520d4218450ccf3a106a10c2286a799083508611431df0cb9284308a1cae645c94218450ce641ae4a10c22843f65f86108611421ff2ec3084308a187d869d44218450c6fc34e6210c22863761a73108611431df0cb9084308a18ed865c84218450c7bc3e84b08c22853d65e42584611431ef0f212c2308a12f4985096118450c7bc3a84b08c2285b524d42584611429eb2e212c2308a18f787109611845087f4c4c8b96a22843fe5d8690b511421fb2fc3285a88a14bd9799142d4450ccf3a106a16a2286a79908350b511421ff2ec3085a88a14f59790a61d4450b6a49a8530ea22853d65c42987511429f72ca14e1a88a15d89350a70d4450af848a85386a22861f6197610e511424ff2cc1087288a195d7620d4294450d8f32106a14a22861f6197610a511430fb0cbb065288a147f9650a7194450aae49a8538ca2286a79908350851142da926a14c2288a15d89350a7014450a7ccb085380a22849fe598210c5114347908b22c4288a166c925916214450d3bc8f0ca10a22869d24786508511432bd2e41a84288a195d9720d4214450d8f32106a10a22849f66286108511430ff2ec3084288a1a78906184214450d1ec3486210a22868f6184310851142e5b2421884288a1a3d86d08421445099fcc284210a22868f6194210851142e3926a1084288a127d962103214450b3bcb285308a2285d524d4298451142ceb2c214c2288a1b569220d6114450daac9106b08a22859d65b42584511436a907a12c228))) else (if j<7 then (if j<6 then 0x2040aec218a187f869d57210c50c3fc32eab90862863e5d8805c8431432f4ea402e4218a14f6912197210c50a5f4c4c8b908628727992635c8431432f10a402e4218a10ff9660a7110c50c77cbb05324c4284bb64a81992621425db25c3087310a12ef926184398850c5ec3cc821cc42863761e6310e6214355cc8c1087310a1ace636084398850c77cbb0421cc4284bb64a8110e6214237f30ba0e8b10a159c935d07458850ada48ae83a2c4284bba5e82991621421fd2f40cc8b10a12ee972096458850c5e3a102b22c42862fa1e6410d6214317d0eb2086b10a1aae646084358850d56b230421ac42853b249641c5621431dd29c3ac4310a18ec94e1d6218850a76cbd08b10c42863be1e84588621431df0e422c4310a117d985d84394850c3ec32ec21ca42865be5d8210e521432daecc1087290a1b68906084394850ab6cbd08b10a42878b2126458852142ed528402c4290a1e6a642016214850c7bc0d02bb4842863d604815da421429db2540eeca10a18f781a077650850a3e4ab03bb2842853e24181dd9421431eb0240eeca10a18be8760a6450850c5f43d0332284285ab64a819914214393d29430e6a10a14de91a187350850c6fcc30c39a8428537245861cd421432bb0d428e6a10a155c916147350850e4f434c839a842872761a641cd42143a3d0b320e6a10a1d1d859907350850e4ecc4c839a842872764a641cd4214393d23320e6a10a1c9d919907350850a6fcb30439a8428537259821cd421431bb0cc10e6a10a155c956087350850e4f3230439a8428576241821cd421431bd0d408e6a10a195e85a047350850e4f3250239a8428537e59811cd421429b92cc08e6a10a18dd866047350850aae4ab0239a8428727991811cd4214333d0839ec4a10a1c9e641cf6250850c5fbb108b128428667210735894214393cc839ac4a10a147e95e057610850c7bc0d02bb0842853724d815d8421428f92a40aec210a18f5812057610850c7d40900bb0842863e204805d84214393d26bb086210a1c9d7698c4310850d57cb30421884286ab2598210c4214335aecc1086210a1b2c956084310850dc731b0421884286ea2418210c4214353d2c41a84210a1a9d9620d4210850ccebb106a1084286c7a54835084214371b2441a84210a1cad76d894210850dc641ec4a10842861f5da859c4421431f2ed404e2210a14f4915d97110850c3ebb10ab88842863e5d8805c4421421ff2cc10e9990a18f781a05760c850a5f4a102bb0642863d604815d8321429f52040aec190a1c9e945d8430c850e4ebb4c82186428727990439c4321429dd25322e5b08a14ed929d262d845087fcbb0d216c22843f65f8650b611430ff0d3aa85b08a14bd9799142d8450caf3a906a16c2286679d08350b6114353cc841a85b08a187d869d442d8450d4f32106 else 0x2d78c8900b2cc22163ea5c8054a6110b5e522402a530885abb912017519132d5d48900ba8c8996ae644805d4644cb57122402ea322654fa962047055132e5c32102382a89957a648811c1544ca1fb2f408c8292654bd97a046414932c5ec3d02320a4996bc24480550614cb53d2a4226530865a9c95211329843287f4bd09a9ac5a8e2fa13741c162d468fd2a402ec216a34dc9350a7098651c5fc970eb20c828e2f64b87590641471dd29c3ac4310a38ec94e1d6218851a6f4850c39a8428e37e61861cd421469b920c30e6a10a35d691a007350851c3fc34ecba88428e5e9d8805d4421476e522402ea210a3b71912017510851c3ebb50b3888428d5e241759c44214753b2c42264190a38de9720d4298051c6ecb906a14c028eb6a408350a60146d5b2421885300a32bf985084298051b4e49a84214c028d6724d829d0601463bb2e41a84300a399e7420d42180518ee4c2e6a10c028f1e255861c1521074f32c402a4290834ee902157219031a774a900b90c818d3ee59821c1540c78f4cac10e0aa0635f0916087055031d74c9100aa2c418e2fa13741c1620c69db24324e0290638ef872016290831c6fc32ecb988418d67658851d1320c733b303a0a4990633d59810e7214431be2c9087390a218d1f65f659d265886cf521b2ce932c4387e94e1d6519621c3e4a70eb28cb10c5fe61751d664886af120ba8eb32443678905d66599221c5ec3cebb24c910caf66075d926488717b0e3aec932443a9e75a0f6499221d4e3ad07b24c910e2fa5e849956488717d2bc3ac8324438bc95e1d6419221c3ebb50b324a910e2f61a741536388753d2b426c731c43a9c95a136398e21d4f420a9b1cc710c3f65f86150638871bf0e2a2c631c430fd96a127094e2187ecc4ed2a08710e1f61a75950438870fd0f424caa9443c79989947054a21e3d4a4ca382a510d3e65a841c1528878f4cb420e0a94434de909947350a21a5ecb10a3a26510f27a547498d328879392a3a4c6994434ed96951720c621c6f3a906a14c110d37a40651cd424869ed20328e2a12436ae901954210921c5f4350a3a26490d2fa58851d13248717d0c428e8992434be961d0544c921e4f4a8e831a6490f272547418d3248771d2a4226419243b8c95211320c921c6f3a906a10c090e3d9d4815086048795ceaa10843024327c985d94214650d2ebb106a10a32849fe61761085194257f24c3ec9320a12bd98d917299050a5ecbec8b94c8285a7a4f645ca64142d5b25b22e5320a18ed829ca7199050c77c14e4b8cc82853da46725c66414317f25c3ac8320a18bd92e1d6419050cbc4830d390a82843fe59829c6431431df05412ec218a14f7916097610c50a7a48b04bb0862863b608825d8431431ef0340aec218a14ee922057610c50a76c9102bb0862863d604815d8431429f5) else (if j<8 then 0xa719719719719719702719719719a19a1971971822a709f18203702719a1973ab1971971971971972520271971971971970271972b419719719719719a2b419719719739919703703738c1971971972e00370372e019719719a19718f1971c619737f18f18f18f2a736d2f53603533292f519a34618f0271973312f530f1971972e01971971971971971971973293392b419718f18f2f52f52b42f519719719a19719719733119a1971970371971971971971972a719719a19732919719719732919719731c19719719730f1972fd1970270271971972f51971d319719702719719719719a19a1972e819a19a1971972e01822e019719719a19a19a03719a19702719719719719a0271972ce19a03703707802718f18f1971971d319718f1971971d30371d318f1972830590271d31971971d31971971971d319718f19727118f18f19a1970272bc18f19718f19719725f19719719719719719725f19719719725f1971972b41c619719719719719718f19718f18f18f19719702719718f18f19a18f19719719719718f18f18f19718f18f03718f18f19719718f1971971971971970271a21971c62a70271d31c61d32901c61d31d31d328327125f25225f25202f19724523319a23319719a19a19719719a19a19719719719719a23322619721919719a19a05920719719a19a03719a02719719719a19718f18f19718f18f18f19718f18f19a19718f18f19719718f18f1971971971971971971fa1d31971ed19a05919a1971db05905919718f1d318f02f19703703718f1c61af19a18f19a19a1971971a219a19719718f1821751681561491251371251131010ef0270dd00d0d00be0ac09f09208508507806605904c03f03702f02701a00d00063b60a729c664d4f1df05392e3326a74ee90e197210e52c764bb0421cc1296ba2418210e6094a5f523c3a86302a52f997205431815297c4c287388c0a94bee61431c46054ade122a18e2302a54be911d16458c5287fcc2c838ac62955e245861c15214aaf523420e0a90a5579962047054852cbd4b900a94c2296dca448054a6114a1fd2e422c6b08a54f9962047054a42c7d4b900a94c3214b7a40815d46350b5ad2040aea31a85ad4902057518d4296f48900ba8c6a14b7a40855c86350a5bd2a402e431a852de902157118d4296f4a900b88c6a14b7a46859c06350a9bb2e42ce031a852de95a067018d42a6ecb903380c6a1637a16719c06350a9f32dc08e0b28854fb966047059442af5c9302382ca2153e658811c16510abd324408e0b2885a7b912016519442d3d48900b28ca2169e644805946510b4f122402ca328855ae902157210c42ad74a900b90862153e658811c15210ab3d2b400e6a108587e989d56598442c3f3a900b2cc22163e65c805966110b4f4ea402cb30885af291201659844 else (if j<9 then 0x80602040480602358200402840280003060280c00060000c1026040401006008601008165802040165800860100c1004018401804008603020200c10040180202080000a1008080000201802100201040380410080100e181c04840280203060080602060300201860381202060180402060080e04060381017a204002180807006180e0084020001000020403008100e0100218040084008001012000401839602008200812101000840000211971971970371973ee5f51971971d319719a18f19718f19702719718f19719a4221af19719719719719719719a2a75ed19719a59518f18f18f5e05d85c15af19719718f3531975a259519a18f18234618f2a72a756757e2a756719a1971972f50370275551971971971970273ee0273ee19719a54d19a02702719719a19702719719a19719a19719705919754519719703747a19719707807803719a1971971971971971972f51d31971971970271971820371970271971970271971970271971971971971971971971971971971971970591970591972a71972e819719719719719719a2a72f51971972e81972f519719719719719a19719a2b419a0272b41971971971972b419a19719719719719719719719719719719a1971971971d302703732919703719719719719a0370270370371971974f74f719719719753819719752b51908502702702709f2b419719719719a19719719719a19a1971972e019719718f19719718f19719a1975111af19a0d019a19719a1971970271821972a736050909f03719a3392f51971971af1972f519719a0270374f74ea0001974dd4d019734618f1971972e830f40832903719a0590594412e817519a09f0272b41970272b419719719719719719719719719719718f4be19704c19a19a19718f1971971973ab19719719a1972a719705919719719738c19719a1972a719a1971971971d319719719719a2f534619738c19718f19a08519718f18f18f4a94b118f1d33ab4a91970371971971970271971971d31971d319719719719719a4a119a19a48f48247a46d18f19718f1970781973ab3ab18f3ab32925232918f3ab19718f45b04c36003718f19719a3ab18f2f52f519719719a19719a1971972b419719a19a1d319719719719a1972b419a2b434600044e2b42b42b42b42b42b44412b419719718f3ab42f19742f42219a42218f3ab2b42b403703719a32934619719a1970272a741003719719732919719703719719719a19a19a3ab19719732919733919719a1972fd40819a18f18f1d33ee18219719719703719732919719719a19733133119a1974084084081971971971971971971973fb19a1973ee2a70780780850850783dc3ca3ab3b80370781d31971971971d302718f19719719a19a19a19719702719719702719719719719a1971971971972 else 0x1008050609835880215620d620200600880200600860280e100e00040080803006200c008080188028100086f883d88201000100c0184000120186a58325820100e00860200e101400040080610060200018047604760336020400202060280410140804b604008080186003a21002038403008000604008101525800181c081c020403002100003008180c0000818000200c180c00040500a0006028001008018401006040604006101c008403808100a0404048201020280610020404028060406040200808100a080401808180476002180e0))))
def g63H6 (j : Nat) : Nat := (if j<1 then 0xa72000000000000000000000000003080003084000000000000000000000000006330003a60000000000000000000000000000000000000000000000b0c800000000000000000000000000000000000000000084600000000000000000000000000000000000000000054c800000169d0000000000000127800000000000050c8000000000000000000000000000000000000000000000000000000000092b800000148a61a80000000000000000000000000000000127e8318000000000000000000000000000000000000000000000c0800000008ac0003428000000000000000000000000000000000000000000000000000000000000000000010d200000000000000006078000000000f4780000000000002848000000913b0f8000000000000000000000000000000000000000000000000000000000000000000000000000000000a2200008ab4b4e0200000000000000000000000000000000000000000000000000000001824128000000000207148900000000000000000000000000000311000000000000000000000000114001e4800000000000000000000000000f0e8000000000000000000000000000000000000007a680000000000000000000000000000000000000000000000000001ca0000000500c0000000000003c380000000000000000000000000000000000024780000000000000000c05800308c0000001a30000000000000000000000000000014620004a7000000013d800000000000000000000000000000000a79000000000000000000004940000000003cce0000000002c620000000000000000000000000000000000000000001480000000000b258000000000000000183000000000000000000000000001407000000000000000011bb86966c000000000000031f80000df214000000000000044a80000000000000000000000000000000000000000000000000006198000000000000000000021bd80400000063f80004ea00000000000000000000000000000000093605e000000000000000000000000000000000000000000000000000025900000000000000000002c4800000079cf4da000000000000000000000000000000000000000a86000000000000000000000000818218003076000000000000000020f000000142e00019d8000000e4f48e400000000010f74c8000508800144c00000000000000000000000001e5400000000000004458000000000000000000000000000034b0000a3b800000144c000000000000020f98b400000000000034e20008208000000000000000000000000000000000000000000000000000120000000003a00000000000000000000000000000000000040500000a10000400602f6 else 0x1200f35d11c00000000000000000000000a38000000000000100c0000000000000000000000000000000000a745121a00000000000000000000000255000000000065c00000000000000000001056000a02800000000000000000000000000000000000000000000000000000000000000000000000000a3e304ecd400000000024be0000000000000000e34698401c000000000142a000000000144200000000008080000000003d26000229000000000000000000000000000000000000746800000149700000005080000000000001a4e000000000000000058d800182c000000000083a00000000000000000000000000000000000000000000000000000004248000000828800000000000000000000000000000000000d4400000000000002a09cfa0000000000000000000000006000000000000000000000000000000000000000000000000005070530000000000000000000000000000000005360000000000000000000000000045e7100000000000000000012c00000018344f400000031e00000008300000000649000000044a0000000000001870000000000000000000000000000000000000000e488000000000000000141921b000000000000000000000000000000000000000000000000000074380030800000000000000817000000000000000000024cbe16000000000000000000000000000000000000000000596c000000000000000000052e800000000000)
def g63D7 (j : Nat) : Nat := (if j<14 then (if j<7 then (if j<3 then (if j<1 then 0xc7498d328872b9917210621cac645c843486792057210d21c78651c152487271907350921b8c8350842487271d0634c9219cf874c832486e3211320c92187f87594650862fe1d64190218fa801d85408637e1d6318c21c76651c5530871d9967114821cb6649c44208637a1c634c821c9c7418d320871b9967214421ce776d092108739dd84248421ce776cc92108739dd8324842187d861d442942a7a0f64990508bf87590641423be1d6218850ce5625c4621430f9d664d0850c9e641cd421422fa1276cc8508f78758461143395c96118450b548358451142ada0664d0450c9e641cd411422fa1276cc450c7576144311431d9d66188450cf2619c2211422fa10764845087f87594651031e99670150408ef87588621029ba0a65d4840c7a651c1521023de1d6118440b3a84948501029e6185114040cba641c1548c2ab60a6410a3087f8759465882a7a0f64992208bf87590648827aa087055220cae645c8438831e99670d4a2087e87995528831e9947054a20c9e641cd42882e320d4210a208f787584618827aa0a700c620ce5769c4218821fe1d6519420c3d655d0650830f9d57419420c9e749cc65083275d27319420c9e745cc65083275d17319420cb6749c4650832d5d27119420cd6739c465083355ce7119420cb6745c4650832d5d17119420cd6735c465083355cd7119420ce6725c4650833a9ca70194208bf87590640830f5d56419020c3d759d064083179d67319020c5d759cc64083179d57319020c5d755cc640832b9d27219020c76759c4640831d5d67119020cd6739c464083355ce7119020c76755c4640831d5d57119020cd6735c464083355cd7119020cea729c0640832b9927295020cba649c2540823da047655020c7a651c1540832e99070550208f6811d8540823da067694c208f6819da430822fa127694820c7a659c0520821fa167690820b8c8350842082b5a0f61984208f787584610829da166194420cd47398551082ada126190420cd47398541083359ce61c8420ae5869c4210838e9925414020b6a82950500823ee197214020d6972148500829e6185114020ae986886200827ca067094e109f2819c0438427ca06700ca1087f8759465043279d27319410c9d749cc65043279d17319410c9d745cc650432b9d27219410cad749c865043339ce7219410ccd739c8650432b9d17219410cad745c865043339cd7219410ccd735c8650431d9d67119410ce5729c4650433c9c670194108bf87590640432d9d27119010cba641c1540423ba0876150108ed821d8540433c9c670d8810ae681dc9620423be1d6218810ce6729c4620422fa1076d4810cea621c1520422fa1076148108f6811d8520421fa1476108108f6811d8420422fa1276944108ee829da510423b60a7694410c7a659c0510433a98a7008410 else (if j<2 then 0x758c63d0a6ba0a7414f42c3e659d352d0b1e9947054b428f78758461d0a6ba127214e42ad7815d46350ab52057518d42cd463dc55350b3518c7154d42c9e7418f5250b271d06354942c78651c15250b36d8c7054942cd8631c15250a1fe1d6519442a78805946510b175957319442c5e755cc6510b279d17319442ccd739c86510a37e1d6318c42c5d7558c6310a6b60a74d4c42c76651c55310b3598c7154c429af865c84310b2be197210c42d8d821cd4210b2bddb5250842d8c73d494210b2bdd85250842d8c731494210a3de1d6118442c7a651c152cca2fa1e6450b32b8d8210c428cae320d4210a32bc88054b328cb639d142cca32bc880553328cb335d971cca32ab8805d4644caab6087519132cb7719c4644caab6087119132cb8641c1544cb271927315132cac649c8544cb2719273d4932c9c641cd524cb1e1947054932cbb641c1524cb2e1907054932c9c649cf424cb271907350932aac86508424cb1e9947055032cba641c1540ca37e197210c32b8d8210c420caa72113298432976819d443d47279907350b51c9c7498d32d465da06750cb51b578350b51946d520d42d4651f47328cb51946cde1132d4651b34844cb519462f2117218d51a9f845c863546a72117218d518de86dcd4254637a1873509518de87d8d4254637a1c6350951c9f7418d32547271d0634c9518bf875906414637e1d6318c518ef87588621469ba0a65d4b41c7a651c152d066da04744cb41c9c7498d32d066da06740cb419b6841c553907c5d4e53d0641bb08054b41907e1cca32d06418f8805c8655073518c7154d41cdb631c1525073618c7054941c9c7418d325061f215721814187f87594651072d9d27119441c76659c45410637e1d6318c41c76651c5531063be1d6218841ce6629c6321072b1d2624c841cac7458932106736087510e31acd8210e628c62fa137614a3187e85dd8428c6e36084310a31e8c43988428c63e2017219531c78651c1544c72e1907055131aad82190424c71e9947055031acd82d0e620c6b36084398831c7a651c1520c6aba0a64d0831aae8498a420c7a310e6290831ce6629c6420c6e36084310831ccd8798b320c7271d2624c831b568510f510c6e521132d4431b5685d0c510c6d52153214431b94844c8510c71e9947055321cba641c154c86b52055498f21ad88055263c86b62015458f21cd6631c553c8679a067210f21e4e63d4a52c873598e7194b21cda631c152c873658c7054b21cd6639c642c8637a1e6350b218dc8758d42c86e320d4210b21e8d6350842c8771cca718cb21c9f7498d32c87271d2634cb219cf874c832c86e3211320cb21a7a80d96658861fe1d6519621a9e83d92648862fe1d6419221a9e84d8e6388637e1d6318e21c76659c7528871e9947054a21cb6649c742887279907350a21c9 else 0xd3320827b60874cc820adc8350a610823f6187350420cdd861cd410833d1ce61504208fd861d4410823f61e760c4208fd861d4310823f61c650c420abe84194310823f618740c42097e851d0310827b608740c4208fd87190310829fa14640c420add8614c31082b7618430c420bcd8210c31083b598e610c420ed45398431083b510e610c420ed73298431082bd61b510c420af586144310823f61875884208fd8719621082afa1065884208fd861d2210823f61c6488420a7e85192210823f6187388420eae6490a210836b9d14288420bcc8350a210827b61c43884209ed8710c21083ce9d05414020b7a8510c50082fa6084314020f68545c850083da5c85214020b7a81148500839e9905114020b788510450082be6183114020b7a850c450083dc1443114020b7a8588450083da14a2114020f6a8588450083da15221140208fe87951628423f21d5458a10aec8255162842be2015458a108fd8798c528423fe1d6290a10cde651cd428423f61e6310a10cbe829d0650432f60a7419410cbf875d065043379d27319410cdd745cc650432f9d27219410cde739c8650433b9d27219410cbe745c8650432f5d17219410cdd735c8650433be1d7219410cee745c8650433b5d17219410cef845c8650433b2117219410cf5729c4650423f61e6418c108fd8719443042bba086510c108fd8718e620423f61c4398810aed8210e620423fa1f64588108fe87951620431f1d654588108fc8755162042be20154588108fd87990620423fe1d62188108fd8710c620423f61c64148108fd8718c520423f61f621481097f8754852042de20152148108fd8719642042afa106590810aed82196420423fa1c6550810abe841954204337a187350810cdd861cd42043379947350810cdc651cd420433d99471508108fd8719442042b7a0c6510810aed82194420423f61c6310810bad8210c420423f61f62108108ff87588420426fe1d4210810b9c8350842042afa1065cc8108fd8719432042afa10650c8108fd87990320423f61c640c8108ff8758a410423f61e640c4108fd8798831043739cb320c410ceb729c860552b6a0c7218154ad9831c860552bca047218154af1811c860552b6e0d7118154ad8835c460552bae097118154ae8825c46055237e1d6318c54ccd635c8631523be1d6218854ccd73588621523de1d6118454cb7749d06154ea7a0f64993528bf8759064d4aa7a136398f528df8758c63d4a5ba0a7510f52c3e7599043d4a3de1d611875296e859c84394b2b1917210d52a7a8510c6054abaa084318152ae98210c6054aaee117118152ab8845c46054ab6e0d7118152ad8835c46054abae097118152ae9821c46054a2fe1d6419052c9d645cc6414a37e1d6318c52c9d7458c6314a3de1d6118452a7a80d9665d0a1fe1d65197428df8)) else (if j<5 then (if j<4 then 0x61143379ce6218450ced72988611423fe1d6218450cbe74588611432f5d16218450cee72588611423f61e64d44508fd8798b511433d5ca61d4450a7f8650a51142d720d4294450a7d8610a511429fe194214450b5c83508511429f6184214450e7662584511423fe1972d0450cbe645cb411423f61e62d04508fd869ca411423fe1d6290450abc8458a411433b9c96290450cbe87991411423f6187350450cbe641cd41143376187350450cbe64dc9411423f61a72104508ff865c8411433b5ca6210450cee72588411423fe1972cc4508fd879d8311433720d760c4508fd861d0311427ba08740c4509ed821d0311423f61e640c45097d87950311425f61c540c450cdd7610c31143a7990430c4508ff865c8311423f61e620c450ced72988311425f61e520c45097d8714831143375db320c450dce72cc831143d510c510c450f5732144311435e9d6700c450d78549c0311435e14a700c4508fd87993211433799273c84508fd869d2211423f61874884508fd87992211425f61e548845097d87152211423f6187388450af586c86211435e9d67088450d78549c2211435e14a70884508fe87991211431f1d664484508fd861cd211433ba1e6248450cfa641c1211423f61874084508fd861cc211426fa1073084508fd869c4211427de1d21084508fd8798c529023f61e62d46408fd87988319023fa1e6248640cbe745c8651023f61c63988408fd8710e621023fa1f6558840abe84195621023fa1e54588408fd87194321023fe1d62184408fd8798b511023f61e62d0440abd86148411026f61c32104408fd87194311023f61e620c440ced72988311023f61c6588440b7a8115050102be61e6214040b788558850102be6185214040f3a7414850103da5c85214040b7a8114850102dea173214040b7a850c8501039e9885114040f385210450102be6183114040b7a850c450103dc1443114040af98688450102dea1621140408ff865c8548c23f61e6414a30cbd87992428c3379947350a30adc8350a618c23f61e64d4630cde649cf518c23fe1972d46308fd8798b518c33d5ca61d46308ff865cb418c23f61e62d06308ff865c8418c2b761e640c630e9e74990318c3a75d2640c630add86d50318c2b7211620c630add86148318c2b761a420c630e9e64908318c277e1d420c630adf86508318c2b7618420c630e9e64108318c3b5993510c630ed664144318c3b5588510c6308fd87993218c33799273c86308fd87992218c23fa1e6448630cde641cd218c23f61c64148308fd87194420c23f61c6590a208fd87194428823fe1d64186208fd87993518823f61c65906208fd87990318823fa1e6448620cfa641c1218823f61e7610c208fd861d4430827b6087510c208fd8719443082bda046510c20cdd861cd420837360873508208fd861 else 0xc6f521132144318fd869ca410c63fe1d6290431ade849c263c863f61a74d4f21cf5869c442c872f618744cb21cdc7498d32c86bb6084398321a7d87d96658873799673d9221abd87d9264886afa126559221cbe7459363886b7a136398e218fd87990638863f61a74d4e218fd869c2538863f61a72d0e218fd87994438871fa1e6554a21c7e651c1528873e6187054a218fd87190528863f61c6314a218fd8719642887ab9974290a21cbe8799142887379947350a21cf6651c5428863f61c6510a218fd8718c428872f618744ca21cdc7498d32887375db430ca218fd869c8418863f61e640c621cf576997218873d5da64c8621de57614b21887795d842c8621af586c8660886b720d42982218fd87994608863fa1a72d51218fe869ca544863fa1872551218fe869c8544863fa1a74d4d218fe869d3524871f19674d4921c7c651d152487371947350921cf4651c542486ebe1d4210921eae7650842487ab19542109218fe861d1324872fa18744c921cdc7418d32486bba084318121aed8210c60486b720d4218121af48150860487ab50842181218fd87194430863f61e54984218ff8755261086bb2095498421af880552610863f61e4298421cf685dd9210873da137648421cf680dd9210863f61c4398a5097d8710c52942b720d4298650b5c83508519423f61e620c65097d8714831942af61f6499050abd82d92641432f59172190508fd869cb541423f61a7215050cbe645c8541425f61a7215050b78805c8541423f61e6418c508fd879d843143a79926310c508ff865c8431432f9917210c50aed82992621423f61c6398850aed87d8a621423f61c4398850aed8210e621423fa1f6458850aee82991621432f1d16458850aec82591621425fa1e5458850b6e82951621438f59054588508fd87990621433799273188508ff87588621432f9d16218850cbd74588621433be1d6218850cf6649c4621433d58a7118850cf6645c4621425f61c4394850b6d8210e521423f61e641485097d8710c521439b9916214850f6880588521432f5d84390850cbd76d0a421432fa1e64508508fd861cd421432f9907350850cde861cd42143376187350850d5e851cd42143576147350850d9e641cd421423f61e7610850cf8805d8421432f5da4310850cbd7610c42142eb6084310850cbd76d08421426fe1d4210850cbd7650842142e720d42108508fd869c4421423f61874cc850d78549c3321423f61e760c8508fd861d0321423f61e640c85097d87950321425f61c540c850cdd7610c32143a7990430c850cdd76cc832142bd60b6198450adc8350a61142bda066458450cde641cd61143371ce6258450cef7298961142bda0662584508ff87590611432f9d16418450cde649cc611433b9927218450cee645c8611433b5917218450cbe74988) else (if j<6 then 0xb67214744c832d9e811d1320cb67204744c832adc844ca610ca3f61a72d53518fd869c854d463f61a74d4f518fd869cb53d463f6187250f518fc8750d62d46bd2054358b518fd869d352d463f61a7290b518ff8758a42d463f618744cb51cbd861d132d47371d2634cb51adc8350a60d46bd20542983518fd8710e62946bb6084398a51adc8350a61946b720d4298251adc83508605463f61e6418c518fd8710e62146bb60843988518fe87d91621463fa1f63588518fc8750d62146bb2094358851af48150d621463f61e64188518ff87588621463f61e64148518ff875885214737a187350851cdd861cd42146de2017510851bad8210c421466fe1d4210851b9c83508421477361f328c851dd4439c63214775cca718c851cbd861d1321463f61e640c8519df874c832146e7211320c851adc8350a601463f61a72953418fd869c854d063f61a72d4f418fd861c953d063fa1e5458b418fc8754d62d06bd2055358b418fd869c2539063fe197214e419bc845c8539063f6187054a41cf9861c1529063f61a70cca418ff865c8519063f61c6314941cdd8718c525063fa1f65588418fe87951621063f21d5358841af48154d621063fe1d6218841cf9861c1521065fe1d5214841b7880548521063fe1d6210841dd7329c6321063f61c650c8419df874c832106e7211320c8418fd87988601063fa1e5458b318fc8755162cc6bb2095458b31af88055162cc63fe1d6290b318fd87990528c67761c4314a31cdc651cd424c73b2157219031cec805c8640c63f61a72d50318fd869ca540c63f6187255031c7e651c1540c6772117214c31c7c75595620c6bb2096558831cbc74591620c6bb20964588318fe87951620c6bba0a54588318fc87551620c6be20154588318fd869d3520c63f6187054831c7e651c1520c73e61870548318fd879d8520c63f61c6414831aed82190520c6bea006414831d9e74d0c520c67761c4314831cef8758a420c63f61e76108318fd861d4420c63f61c6510831b9e84d4c420c67761c5310831cdd76d0c420c7375d84310831bcd8210c420c7a75d843108319de849c3320c677a10754c8319dc87595320c7571d5654c831d9f861d1320c767618744c831d9f851d1320c767a14744c831d9d851d1320c767214744c831d9e651d1320c767594744c8319dc87991320c737dda644c831d9c74991320c67721d644c831d9c74591320c677a1f544c831d9c74d51320c677a1e544c831d9c74951320c67721d544c831d9c74551320c6f6201544c831d9c74151320c677a1e524c831d9c74949320c7671d0524c8319de87909320c7671d2424c831d9c74109320c6f521132d44318fd869ca510c63f61a74144318fd869c8510c7b398b3214431bd4845cc510c6f5e097314431bd58214c510c6f56084314431f944310851 else 0x7994430c810edc6510c32043b7997320c810edc65cc8320433f9db4294410e7e65d0a510433f9da4294410e7e6590a510433f9d94294410e7e6550a51042f720d4294410cfe7610a510439f9944294410dfb429c2510437e90a7094410df9429c2510437e10a7094410e7e65d08510439f9964214410e7e6550851042f720d4214410e7e65108510437ed0a7014410dfa429c0510437e50a7014410df8429c0510433f9967290410cfe655ca410433f9967210410cfe655c8410433f996740c410ede6510c310433f996720c410cfe655c8310433f991720c410cfe74988310427f61c420c410ede65cc8310437e10a700c410cfe659d2210427f61e4288410dfa429c2210437e10a7088410cfe659d021042be2057318154af9821cc60552bea067218154af8815c860552be60b7118154af9821c4605523fe1d62184548fd8798860152bd60a7418553af5821d06154f3b20172194438fd869ca5410f1f1d56558843aec825956210e3fa1e54588438ff8759061d4b3be197210e52aed8210e6094a3f61c4318152a7e8510c6054abba084318152aed8210c6054abea067418152af8815d06054abe2057318152afb8750c6054abe2054318152af98710c6054b2f1d16458c52adc835916314a3f61a74d4c528fd869c74314b2f99271d0c52cbe641c54314a3f61e7610c52c7c81dd95214b1f2037654852d7b861c15214b5e6187054852d7a841c15214b5e2107054852d7a811c15214b5e2047054852a7f8654a6114ade2015298452cdc7358d6114abd20563584528fd869c25390b2f5da7010e42bae8114b4290abe2015298642abe8414a6190ab72057518d42adc805d46350ab72157218d42adc805c86350b379d67118d42adc855c46350ab72017118d42ade859c06350ab7a067018d42cde719c06350a3fa1a7094d42cdc631c55350b3718e7194942c7c651c15250b3718c7054942cfa861c15250b3761c6314942cdc639c45250a9fa076599442c7d659c46510b1f9967195042ade81d8e6310a3f61a7094c42c7e651c55310b3798c7154c42b9c8158c4310b6be197210c42dac855c84310b6b2017210c42c7e659c65210b2f2077650842d9d861cd4210b67a147350842d9e801cd4210b1f9d56598442af8805966110ab7a0c6598442a7e8518e6110a9f6146398442bad8210e6110aafe194298442b9c8350a6110abd61f61984428fd8710e6110abe2015298442abe8414a6110a3fa1f6358442cdc7358d6110abd2056358442c7e759846010b1f5d66118042cde739846010a3f61c6414b32ecc845db328ca3f61e54986328ff87552618cabe20154986328fd8790a618cab7a133298632cfa861c1524cb2f61c6414932cdc651cd424cabe20154185328fd869c4420cb37213764c832d9f861d1320cb67618744c832d9e851d1320c))) else (if j<10 then (if j<8 then 0x843988109fd8710e520433f5d84394810bed8210e520427f61c4314810cfd7610c52042fda0765d0810e7f65997420439f59465d0810bf681197420433fa1c65d0810cfd87197420439fa1465d0810ebe8419742043af61065d0810ede8319742043b760c65d0810eee8219742043bb60865d0810afe8119742043bda0465d0810efa80197420433f99673d0810cfc659cf42042fda076590810e7f65996420427fe1d65908109fd87196420439f5946590810bbe8419642042fb6086590810bf681196420433f61c6590810afe85196420439fa146590810ebe8419642043b7a0c6590810edd8319642043bba086590810eed8219642042bfa046590810ef68119642043bea006590810cfe659ce420433f1967390810ebe6510e42043af1944390810afe85d8a42042bf2156290810aff8654a42042bf2195290810bf88054a42043af9974290810ebc65d0a42042fda076550810e7f65995420427f21d65508109fe87195420439f5946550810bbe8419542042fda046550810cfe8719542042bfa146550810e7e8519542043afa106550810ede8319542043b760c6550810eee8219542043bb6086550810afe8119542043bda046550810efa80195420433f9947350810cfc651cd4204377a187350810ddd861cd4204377a147350810ddd851cd4204377d947350810dde651cd42043775947350810ddc651cd42042bfa167610810efa809d8420433fe1d7610810afc855d8420433f9da7510810aff865d442042bf2197510810cfd765d442042fe2017510810bf681d94420439fd966510810aff8799442042bf61e6510810e7e75994420439f5d665108109ff87594420427f61c6510810e7d6519442042f7a0c6510810bed8219442042fda046510810aff87194420433fa1c6510810afd87194420433f61c6510810afe85194420439fa146510810ebe8419442043af6106510810ede8319442043b760c6510810eee8219442043bb6086510810afe8119442043bda046510810efa80194420433f9967410810cfe659cc420433f19673108109fd8718c42042bfa1a5310810afd8694c420427f61c5310810ebe6590c42043af1964310810ebe6510c42043af19443108109fd87d8842042bfa1762108109ff8758842042bf21562108109fd87d48420427fe1d5210810aff8654842042bf2195210810bf88054842043af9974210810ebc65d0842043af9954210810ebc65508420433f5da7110810bfa809c4420433f99674cc810cfc659d3320433f99474cc810cfc651d332042bf61a54cc810cfe769d432042bfe19750c810cfd765d432042bf61e650c810e7d75994320427fe1d650c810afd87194320433f996740c810cfc659d0320433f994740c810cfc651d0320427f61e640c8109fd8795032042bf61a540c8109fd8715032043b else (if j<9 then 0x4398420cfe641cd610837b21172d4420afd8610c510833f5d84314420bed8210c510833f9967310420cfc659cc410833f99172cc420cfe855d8310833f215760c420cff845d8310833fa11760c420cfd845d8310833f211760c420cfd769d431082bf61c650c420cfe769d0310833f5da740c4209fd869d0310833f996740c420cfc659d031082bfe19740c420cfd765d0310827f618740c420cfe651d0310833f194740c420cff76990310833f5da640c420afd8799031083af5d2640c4209ff87590310833f5d9640c420dbe7459031082bf61c640c4209fd87d50310833f5db540c420cfd7615031083b7992630c420bdd8610c31083b7994430c420edc6510c310833f991720c420ede64cc831083bd992610c420ef56498431083f510e610c420ef75498431083bd152610c420ef66458431083f510c510c420afc845da21082bf61c6588420cfd769d221083af9d26488420afd87192210833f9927388420cfe641ce21082fb61e4288420eed7690a21082fb61c4288420eed7610a21082fb2117688420bee849d6210837b5da7488420eed7699221083eb9d26488420bef8759221083bb5d96488420fae7459221082fb61f5488420bed8610e210837b5d84388420cfe641cd21082fea0e7414020bfb8710c50082fe61c4314020f7a8510c50083ee9d04314020fda7310c50083fa6084314020bfa8110c50083faa117214020fe8845c850083faa0d7214020fe8835c850083fa10d7214020f784314450082fea0c4114020ef9860c450083dea143114020bfa840c450082fe2103114020f78540c450083f610c3114020f7a8588450083faa122114020fe84388450082bfa137558a10afe841d5628433f1d77458a10cfc751d162842bfa1f5458a10afe8795162842bf21d5458a10afe87151628433f9967290a10afc8558a42842bf2157610a10cfd769d442842bfe197510a10cfd765d442842fe2017510a10aff8799442842bf61e6510a10e7e75994428439f5d66510a10afc85588428436fa0a7419410dbd829d0650437be117219410dec845c865042bfa0a7419410afd829d065043afe0a7419410ebe829d065043af60a7419410ebc829d065042bfe097419410afc825d065043afe097419410ebc825d065042bfa127219410cfe749c865043bbe127219410eee849c865043bb6127219410eec849c865042bf2117219410cfe745c8650433f5d17219410cfe725c865043bbe117219410eee845c865043bb6117219410eec845c8650433f9917218c10cfe659ca430433f1967290c10cfe655ca430433f1957290c10cfe769d443042bfe197510c10cfd765d443042bf61e6510c10e7d75994430427fe1d6510c10afd87194430433f9967210c10cfc659c8430433f9957210c10cfc655c843042bfa1063988109fd8710e62042fb6 else 0x48450afd86909211433fdda4248450cfc76909211435f1d642484509fc8750921142bfe194248450cff76509211433f1d94248450d7c75509211436f1d14248450ebe6450921142f720d4248450bf481509211427fa1c4248450afd86109211433fdd84248450cfc76109211435f1d44248450fad42109211433fddb3248450afd860c9211433fdd83248450ef64398521143bd10e6148450ef74298521143bd90a6148450ef54298521143bd10a6148450ef73298521143bd0ca6148450dfa431c1211437e10c7048450dfb421c1211437e9087048450df9421c1211437e1087048450dfb321c1211437e0c870484509fd861d0211427f61e6408450cfd76990211433f61e64084509fd861cc211427f61c4308450afd8610c21143af9904308450df576884211433fe1972d4640cff865c8319036f211720c640afd869d6219033f5da7588640afe8110e621033f1507158840cfe659c7321033f19671cc840cfc659c4321033fe1972d4440afd860c8511027f608750c440bdd8210c311033f9da720c440aff865c8311033f9d9720c440cfd765c8311033fe19720c440cfc865c8311033f995720c440cfc655c8311036fe11720c440dbc845c8311027f61e620c440ded7298831102bf61e620c440edc4398831103bb5ca620c4409ff87588311037b5c9620c4409fd8714831102bf618520c440cfd769d621102bf61c6588440afe84196211027f6087388440cfd7614e211027f61c4388440f78545c850102fe61f3214040bfa81cc850102fe61c3214040bfa810c850103decc85114040f783214450102fe6083114040f78520c450103be61a2114040f7a8588450103de1522114040edc835ca648c2bf60a7199230cfe729c6648c33f5ca7199230aff825c6648c33f9c97199230afe81993528c2bfa066414a30ebe81992428c33fa177650a30cfe81dd9428c33f9d54298630cfe645cb518c2bfe194214630cff76508518c33f5d94214630bdc83508518c3bd50a6114630cfe655ca418c33f5db5290630ede82990318c3b760a640c630dde749c8318c3b7992720c630ede655c8318c3b7991720c630edf54588318c3b7151620c630ede64d48318c2f761c520c630ede64148318c2f761c420c630edd76108318c33f61e64c8630cfd87992218c2bf61b5488630cff76d52218c33f5db5488630cff76152218c33f5d85488630ef754986218c3bd1526188630cfe87991218c33f61e6408630afd8690851882bf6184214620cfe659d0318827f61f540c620cfe75992218837b9d64288620bee849d6218837b9d57488620bed87d5221882fb61c5488620cfe855d8430833f2157610c20cfe815d8430833f2057610c20cfd769d443082bf61c6510c20dee755c8430837b2157210c20cfe659c4430833f1967110c20afd8610e61082fb608)) else (if j<12 then (if j<11 then 0x450d7c855c8311433f991720c450d7e545c8311435f151720c450df8805c8311427f61e620c450cff76988311433f5da620c450ded7298831142bf61e620c450cfe74988311433f1d2620c450edc4398831143bb5ca620c4509ff87588311427f61d620c450cfd76588311437b9c9620c450ded7258831142df61c520c450d7e74148311435f1d0520c450f5c4314831142bf61b420c450cfe76d08311433f5db420c450d7e75d08311427f61c420c450afd86108311433f9d8420c450cfd76108311435f9d4420c450f9c4310831143775db320c450f774214431143dd108510c450dfa729c0311437e5ca700c450f78529c0311437ed0a700c450df8429c0311433f61e64c84509fd8710f21142bf61843c8450cfd7610f21143af99043c8450bed8210f21142bfa127688450afc845da211433fe117688450cfe845da211433f6117688450cfc845da211433fa0d7688450cfc835da211433fe097688450b7e849d621142df2117588450afd869d2211433f9da7488450cfd769d2211435f9d674884509fd869d221142bfe197488450cfe765d2211433f5d97488450d7e755d2211427f61874884509fd87992211433fdda6488450cfd7699221142bfe1e6488450cfe8799221142bf61e6488450cfd8799221143af9d26488450ebd74992211427fe1d6488450cff76592211433f5d96488450dbe7459221142fbe096488450bec8259221142df61e5488450b7d87152211427f61873884509fd821ce211433f5da6388450afd8690e211433f5da4388450ebe6490e211427f61c4388450afd8610e211433f5d84388450ebe6410e211433fdda6288450cfd7698a211433f5d96288450cfe76d0a211433f5db4288450d7e75d0a21143af9934288450afd8690a211433f9da4288450cfd7690a211435f9d64288450faf4290a21142bfe194288450cfe7650a211433f5d94288450d7e7550a211436f9d14288450ebe6450a21142f720d4288450afd8610a211433f9d84288450cfd7610a211435f9d44288450cfd76cca211427f61c3288450afd860ca211433f5d83288450ef66498621143bd5926188450ef66298621143bd58a6188450ef74298621143bd90a6188450ef54298621143bd10a6188450bf78758621143bd5d96188450ef66458621143bd9896188450bf587c8621143bd5db2188450dfa749c2211437e5d27088450f78549c221143de14a7088450dfa439c2211437e10e7088450dfb429c2211437e90a7088450df9429c2211437e10a7088450dfb329c2211437e0ca7088450cfe8799121142bf61a4348450cff7690d21143af99243484509fe8710d21142bf6184348450cff7610d21143af9904348450bee8210d21142fb6084348450eec43989211433fddb4248450cfc76d09211435f1d74248450ebe64d09211427fa1e42 else 0xb7d8610a511435f5d84294450d7d76cca51142df6183294450d7d760ca511435f90a7194450d7d429c651142bf61a4214450aff8650851143af9914214450bdc8350851142bf6184214450ef74298451143bd90a6114450ef54298451143bd10a6114450dfb429c0511437e90a7014450df9429c0511437e10a7014450b7e8299051142df60a6414450b7f8259051142df2096414450b7e8290c51142df60a4314450d7d8710c51142dfa084314450b7d8210c51142dfa126214450e7e6498851142df2116214450e7d64588511439f9896214450b7f86d0851142df61b4214450f3e64d0851143cf5934214450b7e83d0851142df61a4214450b7e8390851143cf10e4214450b7e8290851143cfd0a4214450b7f8650851143cf9914214450b7c8350851142dfe184214450e7e8610851142df6184214450e7d8610851142dfa104214450b7e8310851143cf90c4214450f3c4310851143cfd084214450f3d4210851142dfa133214450b7c84cc8511435f61c3214450b7e840c851142df2103214450f5c430c851143d7cc83214450f774298451143dd90a6114450f754298451143dd10a6114450f774258451143dd9096114450f754258451143dd1096114450f7b429c051143de90a7014450f79429c051143de10a7014450cff865cb411433f9ce62d0450afd86ccb411433f5db32d04509fd870cb41142bf61832d0450cfd760cb411427fe097690450cff825da411433f60976904509fd869ca411427fe1d62904509fd8758a411433f5d96290450bbc8458a411437b9c96290450ded7258a41143af60a64504509fd821cd411437760873504509fd82dd8411427fe097610450afd869c8411427f61a7210450aff865c8411427fe197210450cff865c8411433f2197210450d7f855c8411435f2157210450df8805c8411427f61e6210450cff76988411433f5da6210450ded72988411433f9ce6210450eed72988411427fe1d62104509fd87588411433fdd96210450cfd76588411437b9c96210450ded7258841143bb9c96210450d7e7314841142bf61b32104509fd870c841142bf6183210450cfe645cb311433f9d262cc450afd86d0b311433f9db42cc450cfd76d0b311435f9d742cc450afd8610b311433f9d842cc450cfd7610b311435f9d442cc450f774214731143dd10851cc4509fd82dd8311427fe09760c450cfe845d8311433f211760c450cff825d8311433fa09760c450cfd825d8311433f209760c4509fd861d0311427f608740c4509fd87990311433f5da640c450ddd7610c31143e7990430c450bdd8210c311433f9da720c450cfd769c8311435f9d6720c4509fd869c831142bfe19720c450cfe765c8311433f5d9720c450d7e755c8311435f5d5720c4509ff865c8311433fe19720c450cfc865c8311435fe15720c) else (if j<13 then 0xff8650a61143af9914298450bdc8350a61142bfe184298450afd8610a61142bfe1b3298450afd86cca61143b798f3298450aff860ca61142bf6183298450ef742d8661143bd90b6198450ef542d8661143bd10b6198450afe8290e61142bf60a4398450cfd8710e61142bfa084398450afd8210e61143bd6044398450afe83d0a61142bfa0e4298450ebc4390a61143afd0a4298450afc8350a611433fa1c4298450cfd8710a61142bfa0c4298450ebe4310a61143af10c4298450ebf4210a61143af5084298450ef68110a61143bd6044298450afe84cca61142bf2133298450cfd870ca61142bfa103298450afc840ca61143b710c3298450edf320ca61143bd60432984509fd821d161142bfa0a6458450ef681991611427f6087358450dde821cd61143776087358450afd8690d61143af99243584509fe8710d61142bf6184358450ebe6410d61142fda044358450cfe64dc961142bfa126258450cfc74989611433f1ce6258450cff7298961143bda066258450afd86d0961143af9934258450ddc73d09611437bdcb42584509fe8790961142bf61a4258450dbc7490961142fda0642584509fc8750961142bfe194258450ebe6450961142f720d42584509fe8710961142bfe184258450afd8610961143771cc4258450def7210961142fda044258450afd86cc9611427fa1c3258450afd860c961142fda0432584509fd829d0611436fa0a7418450dbd829d0611433f61e6418450afe8299061142bf60a6418450aff8259061142bf2096418450cfe645c8611433f5917218450def845c8611437ba117218450ded845c8611437b2117218450cfd8798861142bfa126218450cfe74988611433f5ca6218450cff8758861142bf2116218450cfe7458861142bfe1b4218450afd86d08611435f9d74218450ebe64d0861143af5934218450dde73d08611437b5cb42184509fd8790861142bf61a4218450d7e75908611436f9d24218450ded72908611427fe1d4218450aff86508611435f9d54218450dbe7450861143af9914218450bdc83508611437b5c942184509fd8710861142bfe184218450afd86108611435f9d44218450dde73108611437b5c84218450ef74258461143bd9096118450ef54258461143bd10961184509fd829d3511433fe1972d4450cfe645cb511427f61e42d4450afd8690b511427fe1d42d4450aff8650b511436f9d142d4450ebe6450b51142f720d42d4450bf48150b511427f61c42d4450afd8610b51143bdd0a61d4450ef64298751143bd50a61d4450ef442987511437ed0a70d4450dfa429c3511437e50a70d4450df8429c351142df60a6494450d7d7690e51142df6184394450d7d7610e51142df6084394450d7d76d0a51142df61a4294450d7d7690a51142dfe194294450d7d7650a51143cf991429445 else 0x8710c52142dfa044314850f788058852143dba116214850f6c84588521433f5da63d0850cfd7618f42143af99362d0850ebe6458b421427f61a71d0850cff815da421433fa057690850cfd815da421433f2057690850dbd7610e421433f5db6290850cfd7658a421436f5db4290850fad62d0a421427f61a7190850cff82dd9421433f60b7650850cff81dd9421433fa077650850cfd81dd9421433f2077650850dbe8799142143af60a6450850ebe8199142143af60664508509fd861cd421436f9907350850dde861cd42143776187350850ddd821cd4214377a047350850ddd811cd421427fa1f6250850cff76d8942142efa136250850ebe64d8942143771cf6250850cff7658942142ef2116250850ebe6458942143771cd62508509fd861c5421427f61e7610850afe819d8421437e2017610850cff875d842142bf2057610850cfe835d8421433f20d7610850cff815d8421433fa057610850cfd815d8421433f2057610850cfd7698c421427f61c6310850cfd7618c421436f5da4310850dbd7610c42143e798c43108509fd87d88421433f5db62108509ff87588421433f5d96210850dbd76d08421436f5d94210850faf6250842142bfa1a7110850afd869c4421433f9da7110850cfd769c442142dfa167110850bfa809c4421427f61a7110850aff865c442142bf2197110850cfd765c442142df2157110850bf8805c4421427f61874cc8509fd821d3321433f5da64cc8509fd869c7321433f99271cc850d7c549c7321433fa11760c850cfc845d8321433fe05760c850cfe815d8321433f605760c850cfc815d8321427f618740c8509fd87990321433f5da640c850d7d7695032143775d8430c850f9e6410c32143775db320c850cfe769c4321433f5da710c850d7e759c4321435f5d6710c8509fd869c4321433f992710c850d7e549c4321435f152710c850ddc439c43214377cca710c850aff865c4321433f5d9710c8509fd829d3611433f61e64d8450afe82993611433f99172d8450cfd8798b61142bfa1262d8450cfe7498b611433f5ca62d8450afd86d0b611435f9d742d8450ebe64d0b611427f61e42d8450afd8690b611435f9d642d84509ff8750b61142bfe1942d8450d7e7550b611436f9d142d8450ebe6450b61142f720d42d8450bf48150b611427f61c42d8450aff8610b61142bf61842d8450d7e7510b61142bfa0e6498450afe8299261142bf60a6498450ef68199261142bf20d6498450aff8259261142bf2096498450afd8690e61143af9924398450aff8610e61142bf6184398450ebe6410e61143af5904398450ede6310e61142bfa126298450afe8398a61143bda066298450afc8458a61142bf20d6298450ef48158a61142bfe1b4298450afd86d0a61143af9934298450ebd64d0a61142bf61a4298450a)))) else (if j<21 then (if j<17 then (if j<15 then 0xd5060886bf6185418221cfe869d353486bfa0065d0921afe8019642486bfa006550921cfe859d8424873f2167610921cfe809d8424873f2027610921afe80194424873fa18744c921dbe851d1324876f214744c921dbc74151324877d150714c921cfe75d08604873f9d64218121cfe75508604873f9d44218121cfd869d353086bfa127598421cfe759d261086bf61f5498421afd8795261086bfe1d54984219fe849d4310877b151720c421cff865c8439435f2157210e509fd829c443942bfa044398a50b7e8110c52942bf6084398650b7d8210c519439f5db4214650e7d76908519439f5d94214650e7d76108519433fe197210650d7c855c8419433fe19720c650d7c855c831942bf2117688650b7e849d6219433f5da7488650d7e759d2219427f61c43886509fe8710d21942fb6084348650ebf645ca641435fe1572990509fd829c664142bfa067299050afc815ca64142bf60a7199050cfe729c6641433f5ca7199050aff825c6641433f9c971990509fd821cd641427f6087159050cfe645c8631427fe097690c509fd869ca431427f61a7190c509fd829c6431427f60b7610c509ff825d8431433fe097610c50cfe825d8431433f6097610c50cfc825d8431433fe057610c50cfe815d8431433f6057610c50cfc815d8431433f9da7210c50cfd769c8431435f9d67210c509fd869c843142bfe197210c50cfe765c8431433f5d97210c50d7e755c8431435f5d57210c50bf8805c8431427fe197210c50cff865c8431433f2197210c50d7f855c8431435f2157210c50dbe645c8431436f5917210c50dde635c8431437e2017210c50cfe769c4431433f5da7110c50d7e759c4431435f5d67110c509fd869c4431427f60a7110c50aff865c4431433f5d97110c50bed8299262142bfa0e6498850eed8299262142bfa066498850afe8418e621427f61c4398850aff8610e62142bf6184398850ebe6410e62143b798c4398850bed8210e621433f9927198850cfd8710e62143bb6084398850afe8110e621436fdd27458850bdc835d162142fd2057458850dbd741d162142bfa1f6458850bee8299162142fb60a6458850ebf7499162143af1d26458850eee8299162143bb60a6458850afe81991621436f1d16458850bef8259162142fb2096458850ebc7459162142bf2056458850afe8419162142dfa1e5458850afd8690d62143af99243588509fe8710d621427f61c4358850afd8610d62143af9904358850ebd6410d62142fba084358850bed8210d62142bfa066258850cfe641c5621433f5907158850cfe621c562142fea107058850efa641c162143de1507058850afe87d5162143bea107058850cfd87990621433fe1d6218850eee8458862143bb2116218850b7d8610e521435f5d84394850b7e8110e52143bb2116214850d7d else (if j<16 then 0x1620c73f1d47058831afe841c1620c73fdd07058831cfc741c1620c73f99270d4831cfe845d8520c73f2117614831cfc815d8520c73fa017614831cfc805d8520c73f5da7414831afd87190520c7775d97314831bdc845cc520c6f761c4314831cfe74588520c73f9927014831cfc649c0520c77710e7014831eec8058a420c73fa157610831cfc855d8420c73f2057610831cfe805d8420c73f2017610831afe80194420c6f7e197310831ddd765cc420c73f5da7110831ddd861d1320c7771d0524c831cfe649c8510c73f9d16214431afd86108510c79f9944214431fd4439c8510c6bf6185210431afd8614a600c6bf6184298031cff545ca600c73f1517298031cfe75d0a600c73f9d44298031cfd869d353c879fd967499621afc845ca658873f9d172996219fe841c1658873f61e65d9221d7f759d664886fe2017599221d7d751d664886efa126599221e7e75996648879f5d66599221ebe8499664887af6126599221afe80996648875f9d56599221bbc8459664887af9d76499221ebc75d9264886efa126559221ebe8499564886bfa026559221cfe845da548873f2117695221cfe835da548873f20d7695221cfd7699254886dfa166495221cfd7619254886dfa1464952219fd869c2548876fa1674d8e21dbc859d3638873f9d564d8e219fd87d53638876f9d354d8e21afd86153638876f9d054d8e21afe8499663886bfa166498e21afd8695263886bfe185498e21edc54d8e63886bf6185458e219fe849d463886bfa126518e21cfe659d0638873f61e6418e21afe85990638873f9d66418e219fd8795063886bf61a5418e21aff8615063887b71516318e21cfd869d3538867fa127094e21afd86950438873f9da5410e21cfd76950438875f9d65410e21cfe76150438873f5d85410e219fc845da528873f5da6494a21dbe74992528879fa126554a219fe841c1528877ea107054a219fc845d8528873f5da6414a21dbe7499052886bfa0265d0a21cfd7699642886bfa026590a21afe80196428873fa1e6550a21afe80995428867f6187510a21cfd7699442886bfa026510a21afe8019442886fb6185210a21ded76148428867fa1275cca219fe849c3328876fa14744ca21dbc851d1328867fa1f544ca21dbc74d51328876f1d0544ca21df7541c5328877d150714ca21afd86908518879f9964214621e7e6510851886bf61a5410621bbe84148418867fa12750c621cfe659d0318867f61e540c621afd86950318877b951720c621dec545c831886bfa126598221efa8099260886bf61b5498221afd8615260886bf61a4298221afd8610a60886bfa105398221afe84d4a608873f9d74298221cfe7590a608873f9d54298221cfe7510a60886bfa126518221cfe659d0608873f9d66418221cfe75590608867f61f5418221afd86 else 0x110b9f9d56598442afc805966110abf61c6598442afd8718e6110a7fa167098442cfe659c26110abf61e5498442afd8794a6110abf2015298442afd8714a6110a7fa0075584429fe851c16110abfa166198042efa809866010b3f61e6118042afd87952618cabfe1d5498632df8811c1544cabfa046414932ebe81190524cbafa046490932dde811d1320cabf2016598432afe80952610cabfa1f5458b51afe84d4d62d46bfa107058b51cff741c162d473f1d07058b51eec8458852d46bf2016290b51afc805d842d473fa157610b51cfc855d842d473fa017610b51cfc805d842d46bfa026310b51afc8058842d473f5da7010b51afe8290a60d473fa1c4298351cfd8710a60d473f90a7098651cfd429c261946bf6084398251cfd645cb631473f9917218c51afc805d843146bfa1063988519fd8710e62146fb6084398851afe84d8d62146bfa135358851afc8058a4214777a187350851ddd861cd4214777a0073508519fe87d8d42147771cf63508519fc8758d42147771cd6350851e7e859d842146bfa027610851cff875d842146bf2017610851d7d769d442146dfe197510851d7e765d442146df2017510851afe8098c421467f61c63108519fd87d88421467fe1d6210851afc80588421473f5da7110851b7e859c4421475f9d67110851d7d759c4421473f9da7010851d7e759c042146bf201760c8519fd8799032146f720d4298051afe8290e60146bf60a4398051cfe8710e60146bfa084398051afd8210e60147bea004398051afe83d0a60146bfa0e4298051ebc4390a60146bfa0a4298051ebf4290a60146bf20d4298051cfe8710a601473f61c4298051afe8410a60146bfa0c4298051ebe4310a60147af10c4298051ebf4210a60147af5084298051efa8010a60146bfa133298051afc84cca601473fa1c3298051afe840ca60146bf2103298051edc430ca60147b7cc83298051efa800ca601476fa0a7418051dbd829d0601477be117218051dec845c8601467f61e4218051dbe74908601477b5ca42180519ff87508601476f9d14218051bdc8350860147775cd42180519fd8710860147779cc4218051ded7210860146bfa1e5458b41afd8214e60906bfa037558841afe801d562106bfa147058841cfc751c1621073f98e7014841afe841d562cc73f1d47458b31afe87d5162cc6bfa1e5458b31afc8755162cc73f9d16214b31cfe75d0a60cc73f9d442983319fd8714a418c77e6087055031afc80595620c6bf2016458831cfe641c1620c73f5907058831afe80dd5620c6bfa107558831afe801d5620c6bfa037458831afe851d1620c73f1d47458831afe801d1620c6bfa1f5458831ebc74d51620c6bfa035458831afe87951620c6bfa025458831afc87551620c6bf2015458831afc87151620c7af1d05458831afe851c)) else (if j<19 then (if j<18 then 0x5f405f411401140114019f805f40594114019f819f82e7419f82df00594268805940594059411402d6c2d0c2cac2cac2cac11400dec09d811a02c4c20e81f802ba40594059406b42b200dec1f802148199805942a9c1938193818542a3c09d80c0009d8299409d8291027a809d809d8059409d809d8288c09d8193819381140199828082748141027a8274823341f801fe0233409d809d8268826e8268819f819f82688268826040e4c255c24d8000009d80c0009d824781adc03481f80247800001adc00001f8023f423940c001adc23340c0022b00c00114020e820e81d70222c19f819f809d821a809d82148214820e820401fe019981f8019f819f8193819f81ed81e541dd01d701d101cb01c081b3c000000000348034800001adc199800001adc02e800001938193819f81a5819f81998193818b41854120017ac1728172817281554168005f415d807141410155414f409d814940ce41410138c13081284120006b406b4000010e011a005f4114010e010e0000008b810800ffc0f7805f40ed00e4c0e4c0ce40dec0d440a3800600ce40c600c000b580a380af80a9803a80120012003480120000009780a38020402040a3809d8097802040204085809d8000009780978091808b80204085807f80000034800000000034800000000000000000000000000000000000000000000000000000348000000000348000000000000000000000000000000000000000000000000065400000000000000000000000000000000000000000774000006540654000007140000000006b40000065405f4059404ec046804080408040803a8006003480120026400600000006002e80060026400c0006000600060006001800120012000000120020400c0018000000120000000000000000000000120000000c000600002bf60a7199353cfe729c664d4f3f5ca7199353aff825c664d4f3f9c97199353afc805956210f3f9947058843afe80dd56210ebfa007558843afe879516210ebfa065458843cfe541c56210f3f1507158843afe851c16210f3f1d47058843afc805966110ebfa0a5498443dec805c84394abfa044398252afd8710c6054bbed0e7118152ef9439c46054bbed0c7118152ef9431c46054a7fa047458c52cfd641c56314a7f2057610c52afc805d84314b3fa057610c52cfc815d84314b3fa017610c52cfc805d84314b3f5da7010c529fe8710e6114abf6184398452afc8458d6114b3fa1c4398052afe8110e6014a7fa047054a42dfa811c15290b7e2047054a42afc8054a6190bb72167018d42edc819c06350b3fa1870549429fe801c56510a7fa047059442dfb811c16510b7ea047059442df9811c16510b7e20470594429fe819c25310a7fa047054842dfa811c15210b7e20470548429fe809d66110abf61f6598442e7e759966 else 0xac4da1cd998d8f0d824d7a0d6b0d608d584d4dcd410d368d2e4d23cd1b8d1342748d08c40f8d008645c63d82334cf60ceb8ce34cdb0cd2c02e81854085818b4cca809d8cc2410e0cba0aa7ccad4ca2cc66c37ec6b942d0c1d10c9cc3f90c9242cacc8c4c7980774c8401dd05760c798c714c66cc5e82478138c1410c5641dd057c01dd0c4e0c45cc3b406b4085806b40858c330c2d0c2d00ce41a5819f8c24c0f7819f8c180c0d8c030bee0bf64bee0be80be80be2040f8bd9cbd18bc942d0cbc102b20bb8cbac0ba18b994b8c82334b844b7c070ecae9cb73cb73cb6b8b63405f4b568b4c0b418b34cb280000040f8b1fcb154b0ac40f857c07404b028afa40978af20ad7080e8ae9c5250ae9cadf498a05250ad70acc8ac447680abc0ab3c0e4caadcaa7ca9f8a950a8a8a800a758a6b0a608a560a008a4b81140a458a3b01140a32c06b40774a284a1dca158a0b0a0089f609edc9e589dd49d2c9ca800609bdc9b3499241adc9af862709a2c99a8992498a047a097f897500c6096cc40f849749648525095a040f80060034894f894501adc938492dc925840f80a3840f891b00594199842cc912c90608fdc8f348eb08e088d608cdc42cc40f88c108b8c8ae457608a6075d867f805f4899488c888207554877886f4867085c8852023348454838882e08214816c80e8801c7f747ecc7e487dc47d1c7c987bf07b487ac47a4047a079bc065400c057605760576040f8791408b8040835700858012078b4780c54a80a38778876e02cac40f82cac76802cac75d87554748840f87404735c72d8717040740204725471d0717056dc407470ec70446f9c6f186e701f806dec6d686ce46c3c450065046b9440f80a380a380a3814f46b106a8c69c0696068dc687c67f8677466f0666c660c65886504645c63d8637802e862f4627061c8020420e84350435061080ce400c0616861080ce419984cf860845fdc43b007745f5843501dd007740000000010e000605eb05eb05e085b8c5d3c5cb85c105b8c5b8c26e85ae45a3c5994435058c8435043505844576057c056dc576006b456dc563406b455b01dd0552c1dd054a8542453584cf852d4525051cc514850c44ff84f504ea84e004d584cf840f804081adc04080af833c04c7435704bf04bf04b4847a04aa049744a1c0e4c4974026448cc482447a046f8465045a800604500443443b040f8435042cc40f840f84224417c417c40f83ff0199840740c603ff03f903f303e403d743ccc3c003b343a8c39e43918387037ec36fc367835d0357034ec346833c0333c333c32dc32340c0014f414f431d4312c30842fdc08580348000000002478012003482f7c00002f1c274811a00af82f1c034805f405f427a805f405f409d805f405f41f801f8005941f80000009d802e81f800ce40ce405f4085805f40) else (if j<20 then 0xf743f303f3157f9570956cd562555580715176154b1542d542c740553a9527cbd9d52dd527d51f9517551149af9506d50314f4000c11f4005952c3d1e814e98233423342335275023352af94e3805952c3d4d494c351ee14bd54b514a8549dc27483f302f1d2115302d302d2115495854a92114a9f933c948b13279480947840715211521151ee075d92115302d47240409302c3f303f311d3d46c52af921154641459944cd31d1442403a80349211543c5431d302d429800612eb91d3d41cd412405952c3d407d3e492af93ff803a93f75206d3ecd3e49206d3d7d3c8d3b793a8939993915206d206d386d2559380d37d13771377121152115211536c800611e451e453620233498a123182f1d359d1d3c3f309af82334000005f498a002049af83f303f311d3d351807153470065400600348a9f933c93321327931d1314c03a80348034807151ee075d8ee512cc130c93045302d262527512f851e4400611e452eb91d3d2d692d692ded2d689af92cc005952c3d1e452c011ee075d8006125592b7c233423342335275023352af80af91ee075d800612a091e45296128951d3d2859278d275126a926252115255921152445206d23c12319229521b11d3d21ed21b121152115206d21504a1d21152115206d1d3c0060059498a11fe91ee11e8000611e811f411ee0ee511e811d3c00611e451dc11d3c07142cac1adc08591c9404091c9423342f1c0a3857605cb91bc91b451a9c9f61005026891a1826881f80333c1f81197118ed186917e517601f8116dc0775167c0af811a02cad15f91550b1fcb1fcbd9d14cc51cd1425142408590980dd1d13c419f8138c06b5131c0859129912141dd0c45c2688fa5d119110e86c3d104026890fbd0f38333c05940594333c2b202cac11410eb411410e0d0d882c4c61690a28f8ac34ec2d0c077407750ce0c45d0c5d0bb42cac2cac11410b310aac2b202cad0a2909802cac2cac141109202cac2cac2cad089d0818f12d07b81a582d0cf8ad07350668eca0d60806b505e505e5053d04b90411036902c1023c05f40af901940af9013500b100b10050ffa8c798ff2427a8fea0fdf8fd74fcf0c45cfc6cfbe819f8d08cbe20fb64006040f805f422b057600060fae00a380e4cfa5cf9d8f930f8acf8040774f780f6fcf678f5d0ee501728f528f45c2cacf3fcf3fc2cacf12cf12c0a38f378e97cf2d0f24c8eb0020403a8f1ecf1ecf18cf12c0c000c000f78f084efdcef34eeb01494ee501494149420e81adc2f7c2f7c2f7cedccbe20ed24eca0e61c5c102c4cc8c4cdb0ebf8b6b8e748ea24eb500ffceaa8ea24e97ce8d435708b8ce850e7cce748e6a0e61c8b8ce598e514e49035700af8e3e8e31ce29820e820e8e214e1906504e10c9ca8e0ac1410e004d824df80de90dda0dd1cdc98dc141f806a8cdb6cd else 0x7891e44071523c074057365c6e1b679b54dc65c0715c5d847a11ee0071405f43571c4e9c3d411a1af04dc99c39814f5c2f17f71788d1ee15de1c26c0715ad91c1e933c88cdc8fdc00600121c165c0bd6d34ce35c015bf6dbea1bdb03571bce42334ce340af9ab75bc197e45bb714299815dbaedba45b955b8adb8adb82867f9b7a5b6fdb679b5d03ff0b6b9b54db4c9b445b37847a0aadd1ee1b2d179956b49a85c3571b1bc05f5b1152751b0b5b0301141afadaf05ae15ad900061acc40001abf88fdd6d35ab75aaf1aa6da9e9a941a8e1a85da7d89af9a731a665a5e18055a539646454a9a1911ee1a4911ee01cb01cb09af878b58925a3e807140715a3640deda2bc98a19bf1a2140ded2af835711ee1302d1ee156cda1901cb032dda0e9a01d99f96db8059419f99fbc4cf819399f141cb1788d1ee164659e499da12961791002049af99d1c07159c99815c2cad359cad719bf19b48091972399aa199f9992c07140a380775988419f820e9359d9801975852d596b13e49962cad71391521b121b04d5921b195cc06556e18000195249af9939994a15c9d944193998624f3fd229521ed931592b586249af9923191897b4591041998e299905c19998f90000007158f0c19982cad8d398e8922958dbd8d398c918be98b1d8a50925989a9892407756ba8925988a00001231917602479881d875186a9302c9af921b1302d862521b15b596e19857d84f80919847583cd834982c5821d81bd815c2cac0714193980b56a05805521b121152114357121b005f57fd11ee00ded7f717f7156cc00617ec80ded7e4543c57d9d7cf57c717bc97b457a9c09d81f817a1826e8aadd79956b496b4979100decac4400600655788d77e51ee16e180714193823342cac1cb17719764d75800dec9af89af974fc2a3d51f88cdd740cdc988cdc05f5736556cd6d3566bce29972bd723971b4687d710d7064059405f56fbd646550316f3900516f3956cd56cd6eb55c9d64656e5431d521b16e196db96d351ee11ee11ee121b121b09af91e44006000611ee16d356cb09af83f909af91e455c9c05f56c2d6a656ba805f5527d21156b4805f56ac56a656a055bf521b00061695c57611ee166bd68d9005058451ee11ee168316741005002e91ee11ee156cc05f566bd1ee1661565b4ae9d64c40714071564651ee163bd631407140121629161c51ee00715503011a1611d6050aadd5fcd5f481998435071715ec423355e4000012c3c071400015de0071457615d5d37d15cd8576121b15a5121b121b15c9c7dc521b15c9c31d55a515bf4ee510f390f38aa7c0af80af8aa7c1cb005f405f513c55bb805f498a0ee515b58aadcee515ad4717027495a5071707dc51ee08fdd2af959a9211521149af956cc006047a15924233498a158a1359c9af82334000005f400603f313))) else (if j<24 then (if j<22 then 0x5958f0d815e2fee2efe2e322d8a2c741addb82a2baa2b022a11b67a29462832276626e226397f7225b57f716e19975a250e2465c1651ee212ea23bd1ee222f0f3fe226d5ad4e74a217e20d4071543c57fd121b1c165c165c16405f4ad7104ba202e1f8426e80dee1eb8357005f4097a1d8e1e121d8c097a1ce42cae1c1a1b961aca1a461a4405f619546f1a188a179803a8114216f00715815e16f09af9359dc16408b92115fdd16e191e45527d6e1a166c00000978ee5156cc05f615e91e4403a803aa15408cdd43c5359d9315211521b16e1974fc0716149a13ce134803a8233612e851cc9af98056126611e0193a113a03d203d1c16521b098a098a1c165c165c165ce3dc16610b4f3fc03aa1055815d5f4a0fd0ee520f2a0e820db60d0cee516eb4ee511e45c3996db9815dd4c1815dd4c11e4581bd815c19fa0c8a0be02fde0b5d93141cb08cdd231a0ab55cda0a30193a09651ee2088208be08811ee02cac03a803aa07da070d1e44ac451ee11e45211606ad21157f717f717f717f716e1a06056e196e197f717f7186aa055cebf89af800012c3c9af807155e409af9302c98a1275204b5302c4a1e043003a972380c609afa03d01495dc65302c006098a11ee003a803aa034d99f9ff4602a403a89af995cc03a840f840fa0244071543c4ad72019c85c803a803a803a95c9c9af803aa00f40062007003a9ffec03a803a8e85195cc03a8006000613e48006003a995cc1cb1ff45fe555de11ee143c51ee0059599f9fdd16e191ee1302dfd709af80594000057611ee1fcc96e191ee13915fc696e195de1fbc1fb180121fa944225f9edf920ee51f855f1adab75f12926242cac14f4d5849af80000780df7d04225f74df6c9f6200409f129f579f4d03571f44c9edc780df3a400609af93e49f2d9f255f1adf129f081e751efd89af87405ef0dee89edbdecf1ec25eb7c47a1eab047a09af80715ea509af800612625e9cde901262498a1e859c26c422447a00c61e7d44a1de751e6a9e601e4ed206de469e379e2d1e204ad700715e15c98a0006047a047a047a047a047a1e0909af914cddfc52151df1dde75c2f00a3923c01495ddcddd6ddd0c0c61206c0c61dc658d389259dc64717156cc2f1ddb15db9921b02f1d22942f1d407c3f31815c000100502f1ddb15da900181d335d9e80061d965d8e121152af9206c4a1c98a04a1d206c98a1d85dd7b5815dd70d815dd6ac233581bdd605815dd5c80dec02040205d33521500205d545c3992150c8c4f3fdd4c1d239d43c0205d3952151815dd335359d815dd2b11e45d275d23981bdd1b5d10d2751d0add029cfc9cf8c0060006003a800618d39cee5cee40061ce3dcdb8c4e1cdb89af91ee17911cd35cc8dcbc1caf5c1640595c165815d815d815dca7121b005f405f521b1c9a5c8b5c165c80dc else (if j<23 then 0x30806010200040201820281820180020180820001c20380820101c20481c20381420380802180c02104802100400101802100802100c120100080a0100030400020280020001020002427601800181c00101c0a000c0003080400080c000800010a71697fd2707a6fd26f066e166d6e6ca26bf91ee26b2e6a8657d2493269ddc7897fd12114020521151ee0034a693668696f3935196ba877896a656ba809787788097937d16a6467f91e440206134a67e663dc3f326761380d211498a08cdc000266de6636658e64e48cde648663dd2af921b005f41cb2631121b121b00062626921152116619d21152af8006260f4097921b121b121b2604e5fca4678c5e91191c78a4a8121165f225e9e5e1a5d7121b244225cec05f405f644225c465bc24422538098a1275003492af93e4a5ad043524739ab751ee01f825a4c75da598258da03d13772585657d2574d1ee0233521b2442121b25680000255fc19fa557a54ad6eb419f921b253e121b01d70000019fa53800205ab752116532005951e8127500596523023351ee143c5302c0060059651892750034807151ee1302d27509af8059405f51ee0006127511ee00061d5c92750233400613e4800600060006000600061206d3e4a50e13e4a505c0060006121164fda4f32442000624e891ee11ee16d352115211521151ee00714006014f64dbe4d164cb51ee24bea4b411ee24ae24b4023356d364ae121151ee00ded21164a81211649d943c51ee000624931fa9648ae47e11ee11ee0ce363ff51e81ab751ee026895c9e2fec26891ee11ee1d0289af9302c23356d3556cc78b5a7d800612114199826e964651ee11ee247396eb5ad900ce641811e8078b56d351ee0006000623ff5302e3a915e4246fd6e19302c07140714071612e96db811a06961815c05f40715302d21b007140af800611ee00714aadcaadc071521b121b246789af96db80c016db8214814f521140c015de143c4aadd43c5302c14f645d007151ee16e1805f6452a3ff556cd302d302d6e19788d9801a1908a611ee11ee11ee15e40071407140596448114cd5e40071407151ee005f40062442150313e48000005f52afa442000009afa435642ad6dba422821491ee241812115211521b1910640fd21b0071640311ee23ff4aadd5de12115359c0dec09783f90097809791ee003a807163cd13e48006007163f4c006000611e455c9d5c9d5c9d1ee00060006005f405f4097809792af950316dba3ea63db63d3007163cd000600060071407163a912115211400016a05211564656eb63a0d7fd16e1a3be23b152115211572380c61211419f9211423340714071407163a923a0e398a39051e45c166383a37b6370e36423599ef0d2c3c065634f234263359c165815dc3998c9232b1c0bc05940596320a313c03a803aa07da30712c3c0 else 0x140404000602008140820080a040c14050002408282402040000c5018100a01100a040002440001024180c24060c0a00048104040140e09100c09000100a28080c09000105030040004100a0e0184800280c0801000801000103070140007018a08008140620000a030409d10180030501402180802040288000500430500800051006120002840281c14180806000c054b020602048280220001c101400030388000181c302800020410060a0804010181040701012181412040184850000c021e4412000088030501c30181c001804060a0c14010808000386090080008202406040008050380030000c020a100a0004862c0002430282426180c08130108030204c00200814040c04040186020480c26041406060808020486130304000481030001012180b16040c26040106130184020900c3010200618080803028803048143048002050040a181402000c12020001040900c200048200838141814000704884b008083018101200100604000244010180604028a020702830100c08051000120186030081804242c1c03010802008141220280c010280850300012180024010c0a01081201000603020141220081c010c1405010603000043020041418380a04858045000040c182414010c06010006090082830182400180c1c040480050280c1200111a000300440502400011014010280040082820474404181400030cd80103000404819d80010080600066c018180025b006060008ec008180020080c000c040676000403001d80211d8060000840100c0200100406d60040a28040a090c04090800010106020201800200c08070008030200030380c0018480e000c000a081400080a00008100cac180405002b006281801ac010805000080cac140205002b006284c06040109d101810042008032c027445e8804052c100404028605036b00803000dd1010103020180002101c0408080e01060a0204830300c0812100802038603028405018100c20280a10080203040809018100a201c020802880004040a020408f881002201056010d62010486070484030384120204040380404200404070c04040486090184080380c12201006120c064b0106012580830300820202820100c20101020181412180c08060008010001830082021580c0418180e101808101402060c160101060b0400c304820201820204024000410100908080208080e0180840400424181c02020c0c080804060808050812040181440100c0806028a04000407040043040042008082038102090240418202410280401028802008143010201205100c00008084010240a18200610200a103806020c0e01040604158083008ac04180456080c0206081c01080205080212082409040601038203018040c001002060006070184030274402200004101808000c0a0)) else (if j<26 then (if j<25 then 0xc02200c040e0c100903860e018203050000401100612080e02048604040383c580420180812180c0a08030245008081c180c0202038803030043028080206100c01010144018040405100205038602008100c20200c10200c010c0c09080e000080840302006181806080f62030200840101410180824010c0e020207b10200430081c04180412000c0e040107f1010103038000203100e030106070400412202408050c020601060900814301004060510040300814400808d804d88a0403840109800300004060810020400060a03840e0404010704022580c0020080e01018802000040620041c080c080e0824040106060200012212c06020c0406000104070100408100e000481040284808181c00040408070002410201000060c0802000604030243038000404101c020206010701030000808180808080c0e00018104010100a12018a000181030103808183808020c080a018609028406018140420040c030e1602018100a09180a030202404061804040306020280c30000c04180c0a0401080301014082004040602080101820307000080310080202838122a2c10090c048b018141009180e0004024400818081848000404880501848040914080601024400024041814240204880e0102430000c1018080204000801040143030000802100c080481040181808184808080c0805040607048203008081418040a020c04060181410280812050408020504030200814201024100c1c020c0e000082440900812181808050108050200830082804181c00050c0807010603020080a2014080a0c1409081007048608030125602140c049580840101056081256050400c0428100e080c0e08080412080009008600040043000240e180414090c0400038604028000e0914080503824400f44081f4410010381050303812180414030c1406008600070103020140e180c0401020005028040404100009020184020140c08c58a2c070040003141200008605000042420200007048800038243018000e180c14010c00060086010300014201802000c0a040181c40380c0818140c070c0c000386040484040084040000c30280a96041002000200c40992c040413a201010104038200204100813040044160100e011000d1018044070242020380403101012008600018040a20080a00020804070003028000801100a0007004402800080e100e05008605030043028100218b0060102080402824301004d804e88a02018140020001360080206000a6c0500c30100008181800010c04ec00018436018060012d806000606050043010040003100e04040044018001c0110080836007a228040003e8880803000302800240110020300074b0100400041400040186020080008201002000c0a00048044028101c09100a00008602030040800 else 0x40500e9604000a02018181000141408018004000380218040e000e960902074b02800020614140502000405014001828100001880a0002030502000192c14080008000101c32584804182896000108010384070084090101802252c08101410010c0a08080e090180840200802181004090188020481006202406040c0a070202440301c06182408020188030381030081012182408030c0a040186020481c06201c12040900c5033300e00018a06038240604140e03008602040240605000c050400c0220040802018804028003098000c18200813018805030000620080a080188030101030301006182806101410300c20300c08180c02060c0c0e008605008083008102018141018140410080a10000601020809018043018100409100400018100a09180a030406090100c0220081c101400060180410301006162c06010408020483808202806040c04060480c0828140601040809018040a041404090086020280430402402182006010c0a040800010286080000430502090180408222c10282420201802182804010c0c000400c4040100c18200a040cd800018044028080c0336000601826c01804002014d80303000504810000110000400866c018043028240206000a090084020000c3011b0061809d810080001760802040405760040c001a5802018044d6018201016580103000602cb00601010180038380410080a000c1402000040828280e000208010100c30000c0802100400048044008080018195812b000100006ac0c0400018104d60000604048a02000075820240810080609020802048103050080003020a0a010000220280806000800040143000280a18140cac0008050300030280d5806000a020280c0806000c050480c09ac0300070101412010300060101403ac030006030140018180003020813040408041004080407020204010180604100e00008602018103d600004041000030200440100c08001000090200c40102400011004010006080001830500006180060080806200c0406000105050080003008a0a0000430000c04011006020086d1041c0902060600010301018020001810605000060410140e96000082cb01014b00601020a060404060481040100c02180800010181050101402030301000382009d10c00020180440202800182808050008010409d108080814080600092c038043040082403100604080006080e082800020c1400020603020000e20100a000181c5020180418200e040488080204830100406001008000086030002430000408180004010c0604090609050402038243038000401100401018603008080020240c102800040089f10200830401002180c08020c02020204c40982256021056080086070200430001c0618000a13008803008283038040404100a0e0486070) else (if j<27 then 0x100c070086050081c00200010070c0002030040628201204018812040a00030104028000206020a2c02040504010062018080500080604000d82018006c0c0808080c0300066c00814002014141014000300880502000d821b011d10fa20500060500008022018d8020481400301c00040c08cb080605000104360142038201c04100a03038004018129618080c0400080503000080e1696050302006281806070c0408000607028103028480004100a06040104c58140004100e08020605070000220140c00020485038141218100a060008050201830000c080610d800018184028000602008b8b010043360240800008a03000040c0214000301019d82809d80600080202bb00c0014d803080c6c018606000080601141006018044040240819b00c000c056c030004360000806131605040000204360e00360183030200601000106360200204100405b60180028180003008802030040e00140c080201c002818080700080500013a220181007000801e88406c684060400002201c00040502450501000181801d10c0a040074440274410180003d10c0dd1000605360000e201cd80800894b00846c038140021b01038200018000e010c0a00e8860600038082003a210100e030d960f441038100618180800a588030704060380033601c2258208020180020180e000088070300030182408181806080008050300c080814152c0181000280808070e96060101c00292c0001010280830080e03008805040003e881800021010060186080181c39600004050080c60101402000502006383810302006001008030086010280030101c0218080e01020800008100420080c01020800008080c04140405030040004181c04030080028080001020185028100202131609020602030240020140809010180030080c000908020262c302824101e2c0c00010806020083048080803100e00010602030103030100218080006008105000100c01131605000040806010e060481000203806103800070c080e008606018040020080006018040830000c040c0001070100a28080c03020045000100c1800098b0c0806018604010483010180009100d0b080c01020600020383048180401100a010301004282812040c0409020204018100a00101c03050044028001c181c06000088030081400201406040c0c080000c401000140e020bd1000409010180020181005000085018140c04100a0a000603008203018280800100e01030004018140001100a000181040380c0205000a070401402201412040c0a060100040500c0004100a000506000284000080814202800050c01510814050000c4000100e18142410000c030c1403020004030000418100c00018802a58140608140601010607020003010180600040a06040003030080e00100a0702 else 0x4030401040100c02040282060100c0a041008050000c02281c00030101802301c00060208020000c02cb141c000232c4010240800028a020282008201808000708060080c0820180200018105a880008184c56040c0e0100060407000022010000300880802800022544001008000300880a040140007140006038044050200a07000a07000040c201c00080188040400c3018040802100608b88604005c430000c037111e200008608003c402204c00010c0a00020280409180405030602018041004140604003c440401026182006040c10000206f1010000601141004000601003c43098000604008a020181000f11401710811b1080405360040c00180c005581040100762041362060006070000c30700400f1100c0000dc442581c0009020a02038180020380e1008240e0000450282400cb1000cb081c0008040903800403000094b100800a58602018100005140602048044b88205018043018040a041006010301040501406011000f1080a00018040828280a07018803048083048100601100c00040605018041004141208180e03008806048200620080c090200c0230080c090c01b1080405000101409180a000202812281806010c0a0602074b030103a58140618140c02000045028040618080a030088020300c0001140a000080c401804094b100a060101c00280c0802048045020080e01100401030104010180203020a05030000604140601020600020080c03008c030102408061404030301040101c000101818083e2c00030081050300c0208131606000040403180c2c02000062e2c00090180408061c0400018100c280116020c06040282040302008182800050208060281000200a58000088020301c1204140404008602030240200018c0504004062008060403880e018100420081d2c000045010200a011004030386020181c02200a9606008105000100a180c04060081050481808180a96060080006302006050000450000c0405020286a88080601111a000086030081c3028002404100a00658104658140001020a050001030080c20303808184c96040c9601010104040100a1b440e10101c030c14050080040280003d1101405000380228000605008803040043028181)))))
def g63H7 (j : Nat) : Nat := (if j<2 then (if j<1 then 0xa3961700000875600021cf0000000000000001a10c55ea3cc000000000016088d0500000001660c00000000000000000013c4f4fac0040000000a631255981c825093ac000308d8000a07800038dd0000f0d7c96701f0abad0a4000000071fa00000000000000000010e7c1a2e968540c000000069d05502000346cba3ba4876ae1567b96551b90a5400030e400000000000286e000000038bb8000d3fa000388e2a5d000000000000000000048c8000000000000002db4f2b4000087b800000000000000000071b190c60000000794b0000c49dc5e0000f71200000125141404c0f4d9318000000000000000000000000015ed00000000000000000009036217000000000000257f812800000004b5c0001b03848a01ead088000457d0c64000000000000000000000000002cc800000000000c4f4942a814c70aeb18c36115d369a4e820a8113113b32314000000000010700000502d000104740000000000000000000000000000000e28000000128dc00000000000000086d8000631600039de800043940000000000000016d77cc2a393c324660400000000000000380480000000000387b00000000000399d63b346418a2c0000000e27f853ac63838f00000001dee22ac00000003560f2a1000000000000000000169c185e8000b62e0001cf1f305f4ec00008f43891b4680000000000000000003191800002260000d790000e4880003d610000c4b400030ee7b5643936bae0860000701c0000000000000012d20000105146d6000000059b8a6596c6cdd75b7d0000c5c98878000e02f0e2800053af000000018a88000000000000005a3896f40000000414c01bfe2380000000c4a8000213440d8b6d000000000000000064e0118d8be000000025b93b5517af4c47544199ae2b0c0e14228000000000030fc000000006f43db2000000000000000082fd683a05b48a0000d36629a800000000000000218150c9000000000000000e5920002d38aaad0001acb80005b37000000000000000000085bc000000041b52bff59460d6a06b62b400000000001875000000000000a9580000000000063b78f9a30c95660002929787bf0a02e499390000000000009a4fbaa0001ac9e50b236791ab408c0000000000141f84e880000000000205080000000000000072460000000000070a465640000000000000000003c6580000001ce8d58e0000000047d5cdfa9cc0800c11850026001010c21820400000c308410328004a5473050031c20400c00840120c030a040180a8018108818000000828010000e00130f2001000007841003830493450862410c334021b1431060010010443082082800462c60ca0030840453021010021071c65c30111c31810031020013c50c00460010423c00c70c104100308e0011440820410056c00431000012010d5 else 0x1b39434fa2340006ac8000000000000000a6710e6800000000000c73400049d891362268000435800014ddb88f2294e08e000000031a49440caff02f0000e5d3e16ec0fe974b56d4eee070491ad5e80000000000080f8000000073040001621400049110000634800041e900008b431a03bc093520000000714a000120a91bd800000002cf000000000001c5e80000000000045f00000000b2a6a73805700006498c318000625e000000000000000c41600030bdd0b781e485f400010f7177c00010fa38cd00000002c99185f0000280d864711790820000000084c16e3aadf49d0000670986710b5f12e4490000000078ea625a61e605980000001e8481af208f639f00d2924c2a4903c000000043cbc4d6602f5ad71ad0000cb1082bdbb52144a449c07d054008ca30c0003a36000000031e61b24000000000000000b06c6aa5808800000012d67cd3331563c200030918000d3540001d2c00002698ca7910153dd0000ca0b10dda4ff4a600021c30000536985a400000000001cd4c50e00000000000002000003430000389ab29a00002cd00000000000000000000000000129440000000000000000000000947ec1994d971d721c34991980bb460000000354e13b10001699400051f755a40000000000021d2a8a1034b07212866075dc600000000000000071d50000000344e527b7004a1fdc6249050000000000048a5000000000003a7505cc00000000000000000000000000000000000000000000000000000000000062558746222000142d000002240000a4100ac8000000000035720000000000000000000a6d40000000000066c20001085f2990000000000000000000000088c80000000000000022e150ec000000072da57b60000000189200000000000000000012b34000000000000001571b3980000000000009b0000000000000000f578ec000000000d2a42e458250000000000000000000079e00000000000000000000000000328a0000000000020b200000000000c3f20000000000000000000000000000006a2458e800000000003d1480000000000000000000000000294e80000000a6a1dadb3c5e40200000005b62908800000006aa20001ab33873a1f1750000000788b3f00010a4a0815b7813ec000307d000052cc000000000000000000315700fd047c00018c8800064c20000000000005b000034fe7bb74686a0a00007bc90000a583c53e80600016c2c000120d000125358d04adec41fadf8000000000000000000000086a3ca4e095015726b86b3a0e30000556a000381011ef17ac0000000000072e600000004a2334b7e9085715107b6a44b965ce80000000000000000000000000201633d12506e6740000000633600025d9000044be8cb40d67bba0001468e54f81cb37a90bf8000000031f0000000000000001) else (if j<3 then 0x3de92aea068e000000000009185ed9400000000000000000000000001069400000000000000000000003092000315d800000014e575760000e4c40000000000000016e2c000785600000000000583d00000000000000000000000000000000000003143b0210001acf80001399000000000000000000000000000000000000000000000000100fe05d4b2200006b0fdc691e504fd6483cf5f1fb323e85b9516a0fc000000008665071529e00000000a4a0000000000003ce00002b6c00000000000000298f800000000000000683a73ce00025be0948000000004ae690000006d3a04060a600000000102397f20c200000000000102a0000000212b55d0000000059da000022c400042a0000128f6892321400000000176a0a9612f8c6a95c8000000000004b5512800000002445bb7300000000000000000000002d46000036844826cc403c600000000da780000000000357e220e0000000000000000000000000028b215f147f94b0e8b0066c00028e9000073be0000000000000018c2400062a7000000035606a7700010e7258421af762c00000004886000100300006a3a0000000000000000001693400000000000000000000000000000000009abf259e3500000000f43200000000000e4f5e5880002a08f4560000000727f80c000035e0920700000000183000026cce6ec00000000000000000000000000000190980000000459c0000000000103b110ecb12610ecdb55de786ff0b46c3c000706700002eb40000bbf816a0000000000005e60001958800000010c3800012780001e62b93000000000c4d00000000a21c245456a000081a78dc05d48000f72000000000000e0bac65400071ffc6f2e374d1af221c01ae6dc51c8000000000000000000b743a042c3100000000c37800070d70000000000000000000e3c00005a7911d6000103a50d016fe00115ab818df44f8bba5c0f1db758badbb0320000500e000000030bf11fe8cc41d6000000000000000000000000000000219f00000000000000000016cc000000000000c3e4dec8000a70eee98000000000000002595000043182a620c7800000000000000409000000001c7a0000000000015450000b13a8ea0dc70000a3212790948512f609e0000000522fe09c46380003975000047214f9400a00000003868a9290001c00c0000000b61400015a50000770000005a8495e00002cec000000015f7e39896b03130000000000000000000000191700009230000005c4297000020b8000218900000437c77a070000102e400069ea06d8433c000000000004e08000128e3039201400033290001aee00004979c063ab1c578eb1e0001c64c00039b5678e00020a3000022a90b540007ba231060001c3b8000a027a49bc55817eb108ced3155eb887154ca1bc19303bc51f465d8f6 else 0xf2e20000000000015df012cd9988ee000047790cf000000000001c4a417873a60000000131434daeb2b5ec0000a4e600011e400000000000000002a80001a23000000000000000183280000000000389db10933e144840000000000121d407100000000214c000000035ea00020a4eadd000120200560000d5fa00000004a55000000000000000000000000000000000000010d0b9860000000290bd16424ae0000d3e439b000166bb9128000e2da0000000690655f58cac5ba0a47932dc42357cb1840000a1e28de3aaa0000a0afca3e881b288209c00008a8d5a20001499926662032cbc0ee8000000000000000000611000000000000000162600000000145400035cb9ad3b0618903cad2b77d5be0f5400000000001ef340001b960000042807f50af0000000007ad32583c5cbc00004a74676dea8f441000042800002de14a9b000188300000000a74e000104f000000018d1000030b60000456ed5800000001810c000000082ec0000000000000000000000004200000000419913e000068ce8db708a0001c89800000006112000000049705180000000000000001a4c00002103000000000000000c59600000000000837c000000061a2c5b20000000026e717688f00000000e6be00000001bb0000163380000000000160dc00000000000000109e0000000186f40000000d52227b7920a9c1000123ec000000074000002537badca001c6000006310e64c21f40000000874bcb9c00028a390d42a940000000b43c000148b6096803400001b00000000000031ca0000430e000143980000001a50800000000000c0480001b210497e24cce10000252dce9000000000000000091678480001a869071800016de00000000000026e8cf40002a4ed330000000000000001e58c0000000a6c6c4880006058418265b000058ca0001aaf40000000f09a2855986ea5c0000299f89cc354b26d8dd50e1d3354305e782dc1a8180000806697b7910000189b05e50000f1320002cccd12583cd4c1f9ef0994638f0554d7bc205000000000002bb980aa0a12436d269d43e0000cdc923000014a34000000000000001d53409ff0d00000de1d82901418710000000000000003da58000000))
def g63D8 (j : Nat) : Nat := (if j<26 then (if j<13 then (if j<6 then (if j<3 then (if j<1 then 0x27f394c7084fd7298e109faed29c217e9c2538427ebb0a7084fd7690e109faec21c217e9c0438427f3acc5084fe7498a109f8eab14213f1d1628427fbb6a5084fd76d4a109faed294213fdd952842fc382a5084ff7614a109faec294213fddb428427ebb685084fd7690a109feeca1421771cd42842fa38a85084ff7610a109faec214213f5db328427ebb065085fa700ca10bece3b28219fd96650427f3a4ca084fe72994109fae5328219f59465042df3a0ca085bd7419410bbce6328217b9c865042f6b90ca085f671194109fcea328219f9d4650427f3a0ca086be7419410d7ae832821b79cc650436eb98ca084fe7219410ddce4328213f5c86504376b90ca084fe7119410dece232821be9c065042fb38ec8086bf64990109fceb320213f9ca640427eb94c8086bd6419010bece2320213f9d4640427f3a0c8086be74190109fce4320213f5c8640427f388c8086f67119010df4e0320213f9db540427ebb6a8084fe76950109faed2a021af992540427fbb2a8084fc7655010d7cc8aa0217e1c1540427fbb0a8084fe76150109faec2a0213f1d8540427f3acc6084fe7498c109fce5318213f5ca630427f3a8c6084fe7418c109fce4318213f5c8630427f3b4a6084fd7694c109fcec298213f5d8530427f3b486084fd7690c109fcec218213f5d843042fb38ec4084fe75d88109fce9b10213f9c7620437b38ec4086fa70d88109faed31021bbd8a620427f3acc4084fe74988109f8eab10213f1d16204377b92c4086ed6218810bece2310213f9d4620427f3a0c4084fe7218810ddce4310213f9c4620437b388c4086fa70188109feeda90213f9db520427ebb6a4084fc76d48109fced290213f5da5204377314a4086ed62948109feeca90213f1d95204377312a4086ed6254810bf0e0a90213fdd8520427f3b0a4084fd76148109f8ec290213fddb420427f3b684084fd76d08109f8eda10213f9da420427ebb484084ff76508109f8eca1021771cd42042fa38a84085f870508109feec210213f9d8420427ebb084084fc76108109fced990213f5db320427f3b064084fd760c8109fced288219f99651042fd384a20867e6514410bf4e0288213f9da410435f32482085fa7090410d7cc8208217e9c041042fd38062084fe7688410ddcc510821bb58a21042fd38442084fe7608410ddcc410821bb58821042fd38042084ee72194439dae4328871fdd95214abc382a4294de7319442b5ae4218852fdd94210ace39a84216cd76cca3297ce8328651f9d4640ca6fbb2641959c744c8328fcea320633b9c8640c676b90c818cfa7019031d9cc599063671d1320c63f3a8c610cbe7418c219f4e0318433ddd9210865f3a0ca104de73194209ece2328411f9d4640826f398c8104f6711902097ce832821379cc6504277390ca084ed7219410 else (if j<2 then 0xfd4e110c41bd98521882fc38243104fd7608620bdaec10c41bb5d821882f738843107e67108620bdce5b28419fd96650827f3a4ca104fe7199420cfaca328416f9d065082deba0ca105de7319420bdce4328417d9c465082fab88ca104fe7519420cfcea328413f9d0650835f3a0ca106bd7419420dbce632841b75cc650827f390ca106ee72194209fce232841bd9c4650837ab88ca106fa7019420bdce5b2041afd92640827f3acc8104fe7199020afcea320415f5d4640835eb20c8105de7319020bdce4320417d9c464082fab88c8104fe7519020cfcea320419f5d4640827f3a0c8106be7419020dbce632041b75cc640827f390c8106ee72190209fce232041bd9c4640837ab88c8106fa70190209fcedaa0413f5db540833f32ea8104fe76950209faed2a041af99254082f7394a8105ed7295020bf4e12a0413fdd9540827e3b2a81067e6555020d7cc8aa0417e1c1540827fbb0a8104fe76150209faec2a0413f1d8540827f3acc6104fe7498c209fce3318413f9d4630827f3a0c6104fe7118c209fced298413f5da53082fd384a6104fe7614c209faec298413f9da430827ebb486104fe7610c209faec218417b9c843082f6b9086104fd76d48209fced290419f99652083b7a94a4105fa70948209feeca90419f99452082fd380a4104fd76d08209fced21041af99242082fd38484104ff7650820bb8e6a1041af99042083d6a1084105fa7010820bf4e019041779cf61082f7396c2106f761984209fceb308413f9d261082f7390c2106f561184209fceda88413f5db51082f7396a2105ed72d44209fced288413f5da510837b30ca2107775194420bf4e1288413fdd9510827e3b2a2105dc7354420bdee4a88417b1c9510837b30aa2105f870544209feec288413f9d8510827ebb0a2104fe76d04209faeda08417b9cb41082f6b9682104fe76904209faed20841bd98641083dba0c82104ff76504209f8eca0841771cd41082f7b9282105ec7250420decc2a08417e1c1410827fbb082104fe76104209faec208413f9db310827ebb662105ee72cc420bdae598841bd987310827f3b062104fd760c420decc218841779cf210837b30e42105fa70c84209faed108417b5da2108376bb442105ee71884209feec90841bd98421082fd38042105ee7108420fcce210841f998421083f2b0842107ea7008420bf2ec28041de99450083bcb28a0106fa6414020df0c828041de95050083bc2a0a0107ea7214020bf2e428041fa5c850083bd290a0107785214020ef4a228041de14450083f5108a0107e82114020bf4eb100417e1d620083f510c40107e821880209fce932c213f9ca658427eb94cb084fe75992109fce5324213f5ca648427ebb6a9084fd76952109feecaa4217e1c1548427fbb0a9084fd76152109fceb31c213f9d26384 else 0xc2fc382a9184ff76152309faec2a4613f9d6628c27f3a4c5184fe7198a309f8eab14613f1d1628c27e38ac5184ff76d4a309faeda94613f5da528c27fbb2a5185f87054a309feec294613f5d8528c27fbb685184fd76d0a309faed21461af992428c27fbb285185dc7350a309feec214613f5d8428c35f32085184fe75986309fce930c613f9ca618c27eb94c3184fd76d4630bbce7a8c61bd987518c27ebb4a3187775194630bf4e128c613fdd9518c2ee39aa3184ff76146309faec28c61bd984518c27ebb683185de73d06309faed20c61edd06418c27fbb283185dc73506309feec20c613f5d8418c2fd38083186dd760c630dbcca18c61b7990318c36eb1063187d7510c630fa8a218c613f5db218c2ef39e43184ff76886309faed10c61bd986218c27fbb243185dc7348630decc290c613fdd8218c27ebb043185fa70086309fce8328613f9c8650c27eb90ca184fe71194309fcea320613f9c8640c27eb90c8184fe7119030bf0e0aa0617e1c1520c3bba8ca2187b74190430faea218861f5144310c2fc38242185ed72d9620cfecb32c413f9d2658827f38ccb1067d6519620bdae432c413f9d4658833f3a8cb104fe74196209fae432c41bb5c8658827f388cb106fa7019620bbce7b24417b5cb648835fb24c9104fe75992209fce332441af59064882f6b90c9104fe75192209fce832441af9d0648827eb90c9106ed72192209fce232441be9c0648827f3b6a9104fd76d52209fced2a4413f5da54882f7394a9105ed72952209feecaa4413f1d954882fc382a9104ff76152209fcec2a4413f5d8548827e3b0a9104fe7598e209fce931c413f9c6638827f3a8c7104fe7418e209fce231c413f9da538827ebb4a7104fe7614e209faec29c413f9da438827ebb487106be6490e209fcec21c413f5d8438835f32087105ee7210e20bdae421c419f99752882fd386a5104fd7694a20cf8cb29441dbd4a528827e3b2a51067e6554a20bf0e0a94413f5d8528833e328a5106be64d0a20bf4e1a14413f5da428827e3b285106be6450a20bb8e6a14417e1c1428827ebb085107ad4210a20bf4e1994417b5cb618837bb0cc3104fe75986209fce930c41771cd61882f6b90c3106f561186209fceda8c413f5db51882f7396a3105ed72d46209fced28c413f5da51883bba8ca3104ff76546209f8eca8c41771cd51882f7b92a3105ec72546209feec28c413f9d8518827ebb0a3104fe76d06209faeda0c417b9cb41882f6b9683104fe76906209faed20c41edd06418827fbb283104fc7650620bb8e6a0c417bdc941882f639283104ff76106209fcec20c413f5d8418827f3b663104fd76cc620bdce598c417b5cb318827f3b063104fd760c620bf4e018c413f5db21882ef39e43106f66188620bf4e110c417b9c621883f330c43107e5618862)) else (if j<4 then 0x50bf4e1108a13fdd9211427e3b2422857c7548450ddcc4908a1bb589211437b30a42285f870484509feec108a13f9d8211427ebb0422857c75084509fce532c813f5ca659027f38ccb204fe7598e409fce531c813f5ca639027f38cc7204fd7694e409faec29c813f9d6629027f38cc5204fc7558a409f8e2b14813fddb529027ebb6a5204fd7694a40b7ce9294813fdd952902fc382a5204ff7614a409faec294813f5db329027ebb065205be740ca409fceb30c813f9ca619027eb94c3204fd76d4640b7ce9a8c813f5da51903bba8ca3204ff7654640b78e8a8c81771cd519027fbb0a3204fd7614640d7aec20c813f5db31902df3a663204fd760c640bf4e018c813f5db21902df3a643205de73c86409feed10c813f5da219027fbb243205bc74486409feec10c813f5d821902df3a6ca2067f65994409fce5328813f5ca651027f38cca2067d6519440b7ce8328813f9d4651033f3a8ca204fe7419440d7ce8328813f9c8651027eb90ca204fe7119440df4e0328813f9da541033f32ca8205fa7095040cfcca2a0817e9c0541027f3acc6204fe7298c409fae5318813f9c6631027f3b4a6204fd7694c40bf4e1298813f9d8531027ebb0a6205fa7010c40b7ce9b1081bbd8a621027f3acc4204fe71988409f8eab10813f1c562102bf3a8c42057d7518840b7ce831081779cc6210376b10c4205f67118840beae2310813fddb521027f3b6a4204fd76d4840cfccba90813f9da521027ebb4a4205be7494840bf4e1290813fdd9521027e3b2a42067e6554840bf0e0a90813fdd8521027f3b0a4204fd7614840ddcc5a1081bb58b42102fd38684206ee6210840ddac4210817e9c0421027f3b664204fd76cc8409fcec190813f5d832102df3a064205be74d8440deec3308813f9d6611027f394c2204fd7298440bb8e6b08816f9d0611037ab08c2204fe76d44409faeda88816f9d3511027f3b4a2204fd7694440eeea3288817e9c2511027fbb2a2204fc7654440b78e8a8881771cd51102fc382a2204ff76144409fcec288813f5d8511037b30e82205fa70d0440b7aed208816f9c6411037b30882205fa7010440f6cc220881ed58441103dd38082204fe76cc4409faed988816f9d3311027f3b062204fd760c4409fced908813f5db21102df3a642205de73c84409feed108813f9da211027ebb442206f661884409feec908813f1d921102de3a242206f66148440bf0e0908813fdd8211027f3b042204fd7608440ef4ca28081de59450103dd3a0a0207b97414040ef4a828081de150501037d310a02077a5214040ef0a428081de94450103bc288a0207ba4114040f7082280813f9d2658c27f394cb184fd72996309fce332c613f9d6648c27f394c9184fd72992309fce3324613f5db548c27ebb4a9186be64952309feecaa461af991548 else (if j<5 then 0x942bf388a5284ff76d0a509faeda14a15f9d7429427ebb4852857e7590a509feeca14a15f1d542942ee39a85284ff7610a509faec214a15f1d4429427ebb6652857e75cca509faec194a15f9d4329427f3a4c3284fe72986509fae530ca19f5d851942bf3a0a32857e72146509faeda0ca15f9d7419427ebb4832857e7590650f6e8320ca13fdd941942be3aa83285dc73506509feec20ca13f5d841942be3a883284fd76cc650afceb98ca1bd98731943ba28e63284fd760c650afcea18ca1bd98431943ba28863284fd76c8650afceb90ca1779cf219427fbb443284fd7688650afceb10ca13fdd921942be3aa43284ff76086509faec10ca15f1d421942bf3aec8285de73d9050d7ec9320a13f9ca641427eb94c8284fe7199050afcea320a1af590641435f326a8285fa70d5050afaed2a0a15f9d254142bf394a82857e7195050d7cc82a0a17e9c0541439f320a82873d6415050afce42a0a15f9c454143bd380a8284fe7498c509fce5318a13f5ca631427f38cc6285fa7014c509fced218a13f5da43142bf3ac86286be6490c50bf4e1218a13f9d8431427ebb0862857e7510c50d7cc8218a15f9d76214377b14c4284fe74988509fce3310a13f1d1621427e38ac4286f87058850afcea310a16f9d062142deba0c4285de7318850ddac4310a17d9c462142fab88c4286ee62d4850ddac5a90a17e9c352142bebb4a42857e7494850afce5290a19f58a52142bf38ca4286ee6214850ddac4290a17e9c052142bf3a0a42876e6214850cfac4290a1db58852142bf388a42877a70148509feeda10a13f9db421427ebb6842857e75d0850d7cc9a10a17e9c3421427f3b484284fd7690850afceb210a17e9c2421427fbb284284fc7650850af8eaa10a1af99142142ee39a84285f870508509feec210a13f9d8421427ebb0842857c75108509fced990a13f5db32142bf3ae64285fa70cc8509fcec190a13f5d832142bf3a8642857e75d8450deec3308a13f9d2611427f394c2284fd7298450bb8e6b08a15f9d461142df3a0c2285bd7418450bbce6308a17b9c861142f6b90c2286f56118450decc3a88a17e9c351142bebb4a22857e7494450afce5288a15f9c6511437b308a2285fa7014450afce8288a15f9c851143bb308a2287756114450ef4e0288a13f9db411427ebb6822857e75d0450d7cc9a08a13f9da411427ebb4822857e7590450f6e83208a17e9c2411427fbb282284fc7650450af8eaa08a1af99141142ee39a82285f870504509feec208a13f9d8411427ebb0822857c75104509fced988a13f5db31142bf3ae622877451cc4509fcec188a13f5d831142bf3a86228774510c450bf4e0188a13f9db211427ebb6422857e75c8450bbce7908a1bb98b2114376b1642284ff76884509fced108a13f5da21142bf3ac42286f661884 else 0xd21db8c7a9a433f9da534873e32ca690f5f5394d219f8eca9a437d1c5534867f3b0a690e7c6514d219fceda1a43b718f434867f3b48690ebc6490d219f8eca1a437bdc943486f63928690df47150d219fcec21a43af19043486f73908690ded7210d21cf8cba92437d9c7524867f3b4a490f6f52949219f8eca92439f19552486fa38aa490df870549219fcec29243af19342486fb38e8490cfe76909219f8eca1243af19142486efb9a8490ddc7350921be8e2a12433f9d842487d6a108490df671cc9219fced19243f3cca324867e3b26490dbf744c921b78e899243b718d32486fa38a6490cfe760c921f9a64192433f9d4604867f3a0c090e7f65994219fce9328433f9c2650873eb28ca10cfe7519421cfcea328433f9d0650867f390ca10eee72194219fce232843bd9c4650867f380ca10ebf64990219fceb320433f9c264086efb9ac810ddc7359021d7ac8320433f9d4640867f3a0c810ebe74190219fce432043bb9c8640867f388c810ef671190219fce0320433f9db540867ebb6a810cfe76950219faed2a0433fdd9540867e3b2a810def7255021bd8e4aa0437d1c554086fc382a810cff76150219fcec2a0433f5d8540867e3b0a810edf6398c219fceb318433f9d2630867f384c610d7e7518c21afaea318436f9d063086deba0c610edd6318c21bf4e0318433f9d4630867f3a0c610cfe7218c219fce2318433f9c0630867f3b6a610cfd76d4c21cfccba98433f9da530867ebb4a610f5f5394c219feeca98433f1d9530873f32aa610df47154c219fcec298433f5d8530867f3b68610cfd76d0c21d7cc9a1843b718f430867f3b48610cfd7690c219feeca18433f1d9430875f3228610cfe7610c219faec218433f5db520873f32ca410df671948219feeca90437e1c1520873f328a410df671148219faeda1043af99242087d7a148410df671908219feeca104377dcd42086ee39a8410ebe6410821bece2210433f5db320876f31c6410fcf328c821bece3190433fdd932086dfba26410dbc744c821db8c6990437d9c4320867f3acc210cfe74984219fce1308433f5da510873f32ca210dee7294421bdae5288433fdd8510867e3b0a210e7e6514421bdce4288437b5c8510867ebb48210ebe6490421bdce5208437b5ca410867fbb08210cfc7610421d7cc8208437b9c841086f6b908210cfd768c421dbcc7188437b9ca31086f6b946210dee720c421bdae4188437ddd921086fbb924210fe74248421fc88490843f9cc921087f21924210cfe75980219fce9300433f9ca649427eb94c9284fe7199250cfaec2a4a15f9c854942bf388a9284fe7498e509fce531ca13f5ca639427f38cc7284fd7690e50afceb21ca13f5d843942bf3a887284fe7498a509fce3314a13f1d1629427e38ac52867d7614a50afce8294a19f58852))) else (if j<9 then (if j<7 then 0x4c867fbb2a990e7e6555321d7cc8aa6437d1c554c86fc382a990cff76153219faec2a6433f9d663c867f3a4c790cfe7098f21dbceb31e43b75d663c876f3a4c790edd7498f21dbea931e43b795263c876eaa4c790edc5498f21dbce531e43b79c263c876faa2c790ede5458f21dbaa8b1e43b715163c867ebb6a790ede63d4f219faed29e43d7d4e53c867fbb2a790ede6354f21be8e2a9e433f5d853c867ebb68790ede63d0f219faed21e433fdd943c876f31a8790def7250f21bd8e4a1e433f5d843c86f73908790ded7210f21dbcc7a9643b758f52c873f32ca590ede6394b21dbac729643dbd4a52c86fb38ca590ede6354b21dbac6a96437e1c152c873f328a590ede6314b21dbac6296437d9c452c876f31e8590edd63d0b21d7cc921643b798e42c876eb1c8590df67190b21bbee6a1643771cd42c876f31a8590edd6350b21d7cc821643b798c42c876eb188590fad4210b21bece221643b798e32c87e79946590df6718cb21b7ee8996436f1d132c876f31a6590fcd320cb21bece2196433f9d660c867f3a4c190dfa70d9621cfecb32c433f9d2658867f384cb10e7d6519621cfcea32c433f9d06588776b90cb10ef671196219fce032c43779cf64886eeb9ec910ebf64992219fceb324433f9c2648875eb20c910cfe7519221d7ce832443bb5c8648877b388c910cfe70192219fcedaa4433f5db548867f3b4a910cfd76952219feecaa4433f1d954886f7b92a910dec7255221bf0e0aa4433fdd8548867f3b0a910cfd76152219f8ec2a4436f9d363886deba6c710edf6398e219fceb31c433f9d2638867f384c710edd6318e219fcea31c433f9d0638867f380c710cfe76d4e219faeda9c433f9da538867ebb4a710f5f5394e219feeca9c433f1d953886fa38aa710cfe7614e219faec29c433f9db438867ebb68710ede63d0e219fced21c433f5da438875f3248710cff7650e219f8eca1c437d1c5438867f3b08710cfd7610e21d7cc821c439f99752886fb38ea510e7e6554a21be8e2a94437e1c1528875f3268510df671d0a21f5e8521443af99142886efb9a8510ddc7350a21be8e2a14437d9c732887e79946510dbf744ca21b78e899443b798d32886fa38a6510cfe7098621cfccb28c437b9ca51886f6b94a310e7e6514621bdce428c437b5c8518875f3248310dee7290621bdae520c43af99041886f73908310ded7210621dbcc718c437b9ca31886f6b946310dee720c621bdae418c437d5db21887f3a964310fe452c8621fce8590c43f910b21887f39964310fe432c86219fceb304433f9d2608867f3a0ca90cfe70195219fcea322433f9c0644867f3b6a890ebc64d51219fced2a2439f196544867e3b2a890df870551219fcec2a2433f1d8544873e328a890ebc64151219fcea31a433f9d0634867f380c690cfe76d4 else (if j<8 then 0x52319faec2a463b75d8538c6ef3a0a718ddd7214e31dbaec21c63779d4438c6ee3a88718ddd7210e319fceb314633f9d2628c76e21cc518cfc7558a319f8e8b14633fddb528c67ebb6a518cfd7694a31bbce7294633fdd9528c6ee39aa518df87054a319feec294633f5d8528c6ef398a518cff76d0a319faeda1463bb98b428c776b168518cfd7690a31d7cc921463779ce428c7ce21c8518cff7650a31bb8e6a14633fdd8428c67ebb08518ebe6410a31bbce621463e710c428c7773108518eed6210a31dbaed99463779d7328c6ee3ae6518dde74cca31bb8e999463b798b328c73f32ca318dde7394631cfcca28c63779cc518c75f3248318dde7390631d7cc820c63779cc418c67f3a0ca98cfe72195319fae432a633f9d4644c67f390c898cfd72191319fcedaa2639f197544c67f3b4a898ebc64951319f8ecaa2639f195544c75e322a898df870551319fcec2a2633f1d8544c67f3aec498cfe74d89319fcea312633f9d0624c67f3b6a498cfc76d49319fced292639f196524c67e3b2a498df870549319fcec292633f1d8524c73e328a498cfe76d09319f8eda12633f9da424c75e3248498cfc7650931bb8e6a12633f9d8424c67e3b08498ebc64109319fce9328633f9ca650c67eb94ca18cfe70994319fcea328633f9d0650c67f390ca18cfd72194319fce2328633f9c0650c67f3acc818cfe72990319fae5320633f9c2640c67f3a8c818cfe74190319fce4320633f5c8640c67f388c818cfe70190319faedaa0639f997540c67ebb4a818df671950319feecaa0639f995540c6fa38aa818df870550319feec2a0633f5d8540c6eebb6a618dde74d4c31bbae5a9863779d0530c6eeb90a618dde7014c31bbaeda1863779d7430c6eeb968618dde7510c31bbae421863779c0430c67f3acc418cfe7498831dbe8731063b710e620c67f384c418cfc75588319f8e8b10633f1c1620c67fbb6a418cfd76d4831cfccba90633f5da520c6fb38ca418cff7654831cfccaa90637d1c5520c6fc382a418cff76148319faec290633fddb420c67ebb68418ebe64d08319faed21063e710e420c7773148418eed6290831bece3210633fdd9420c75f3228418eee6250831ddac4a10633fdd8420c67ebb08418f9c4310831bbceb99063779d3320c76f3166418dde70cc831bbeec99063771d5320c6ee3a26418ede624c831beaeda8863f5d4f510c7ea29ea218fd743d4431fa887a8863f5ccb510c7ea996a218e7e6594431bece3288639f994510c7bb328a218f756514431face628863f55cc510c7eba98a218fd45314431fae8628863f510c510c7eb990a218fd53214431d7cc920863af990410c67f3acc018cfe74980319fce5300633f5ca600c67f3a4cb90cfe70997219fceb326433f9c264c867ebb6a990e7e65d53219faed2a643af9925 else 0x609067f394c120cfd72982419fce432a833f5c8655067f380caa0cfe7518d419fce431a833f5c8635067f380c6a0ede7518d41dbaea31a83b79c8635076eb90c6a0ede7018d419fceda9a83b718f535067f3b4a6a0f5f5394d419f8eca9a83b718d53506fa38aa6a0cfe7614d419fcebb12833f9c3625067f3a8c4a0cfe70189419fceda92833f1db525076fb1ea4a0edc63d4941ddec5a9283bb18b525067f3b4a4a0e7c6594941dbec729283b718e525067e3b2a4a0edf6354941db8c6a92837e1c1525067f3b0a4a0cfc7614941cf8ca29283b7d8c525076e318a4a0eef6214941dd8c4292833f9db325067f3b464a0edc638c941f9e65192833f1d932506de3a264a0edc634c9419fcec192836f9d0325067f3a8c0a0cfe72181419fae4302839fd96651067f394ca20cfd72994419fce1328839f594651067f3a8ca20e7e75194419fce832883af9d0651067f390ca20cfd72194419fce232883bd9c4651067f380ca20e7e6595041bece32a0839f99454106fb388a820edf6398c419fceb318833f9ca631067eb94c620cfe7098c41afcea318835f5d4631076eb18c620dee7218c41bdae4318837e9c0631067f3b6a620cfd76d4c41cfccba98836f9d3531067f3b4a620cfd7694c41ebea7298833fdd9531067e3b2a620e7e6554c41be8e2a98833f9d8531067ebb0a620ede63d0c41bece3a18837d9c44310777b14c420cfe75988419fce1310833f1d5621067e382c420eed62188419feeda90833f9db521067ebb6a420cfe76948419faed290833fdd9521067e3b2a420dbc7454841be8e2a90837e1c1521067fbb0a420cfe76148419faec290836f9d052107773168420eed62d0841bece3a1083bb9884210776b108420df671108419fced990833f5db321067f3b46420cfd768c841ddcc519083bb58a32107e79946420df6718c8419feec990833f1d932106de3a26420eee624c841ddac4990833f9d8321067ebb06420e7e6594441b7ce9288833f1d8511073f328a220dbe74144419fceb300833f9ca601067eb94c020cfe74997319fce532e633f5ca65cc67f384cb98cfe75993319fce5326633f5ca64cc67f384c998cfd76d53319faed2a6637d9c654cc67fbb2a998df47155331bf0e0aa6633fdd854cc67ebb0a998cfe7598b319fce9316633f9c262cc67e3aac598cfc7458b319f8e0b16633fddb52cc67ebb6a598cfd7694b31bece3296633fdd952cc6fa38aa598df87054b319feec296633f5d852cc67fbb68598cfd76d0b319faed216637d9c642cc67fbb28598cff7610b319faec21663bd5d851cc67f3acc198cfe74983319fce5306633f5ca60cc67f3a4cb18cfe72996319fae532c633f9d6648c67f394c918cfd72992319faedaa463779cf548c67ebb4a918dde73952319feecaa463771cd548c6fc382a918cff761)) else (if j<11 then (if j<10 then 0x509519fcec212a33f1d8425475e32084a8edf6310951db8c6212a3bbd88425477631084a8cfe76cc9519fced192a3b718e32547e799464a8cfc764c951b7ee8992a36f1d1325476e31a64a8cfe760c951afcea192a33f9d0605467f390c0a8cfd7218151d7ec9320a33f9ca641467eb94c828cfe7099051d7ac8320a3af99354146fb38ea828ebe6415051bece22a0a3b7d8e631467f3a4c628cfe7298c519fae5318a33f9c2631476eb18c628ede63d4c51bece3a98a37d9c4531467f3b68628cfd76d0c51afceba18a37d9c7431467f3b48628cfd7690c519feeca18a33f1d943146fa38a8628cfe7610c519faec218a3bbd8a621467f3a4c428cfe70988519f8e8b10a33f1c16214776b10c428eee62d4851ddac5a90a37d9c75214777310a428eed6214851bece2290a33fddb421467f3b68428cfd76d08519fced210a33f5da421467fbb28428cfc7650851af8eaa10a377dcd42146ee39a8428df471508519feec210a33f9d8421467ebb08428d7e75108519fced990a33f5db321467f3b46428cfd768c851f9e65190a37d9c6321467fbb26428cfc764c851af8ea990a36fdd132146de3a26428df4714c8519fcec190a33f5d8321467f3a4c028cfe72980519fae5300a36f9d060146deba0c028dde7318051bbae6300a37b9c860146f6b90c028cfe72997419fae532e833f9c265d073f32ca9a0df67195341cfcca2a6837d9c454d067f3acc7a0cfe7298f419fae531e833f9c263d067ebb6a7a0ede63d4f419faed29e839f99653d07afa9ca7a0cff7654f41be8e2a9e833f5d853d073f328a7a0ede63d0f41bece3a1e837d9c443d067f3acc5a0cfe7098b419f8eab16833f1c162d067fbb6a5a0cfd76d4b41cfccba96833f5da52d067fbb2a5a0e7e6554b41be8e2a96837e1c152d067fbb0a5a0cfd7614b41ddcc5a1683bb58b42d06fb38e85a0eee6210b41ddac4216837d9c442d067ebb665a0cfd768cb41f9e65196837d9c632d067fbb265a0dbc744cb41dbcc6996833f5d832d06df3a065a0cfe75983419fce5306833f5ca60d067f394cb20cfd72996419fce132c833f9d6639067f394c720cfd7298e419fce131c833f5db53906df3a6a720cfd7694e41ebea729c833fdd953906fa38aa720cfd7614e419fceb314833f9c2629067e3aac520cfc7058a419feeda94833f5db529067ebb4a520cff7654a41b78e8a94837e1c1529067fbb0a520cfd7614a41b7ce8294833f5db32907773166520eed62cca419faed19483b798e32907e79946520cff764ca41b78e8994833f5d832907773106520eed620ca419fce130c839f99651906df3a4a320e7e6514641b7ce828c83edd4f41907db29e8320fb553d0641f68a7a0c83edd4b41907db2968320fb552d0641f68a5a0c83edccb41907db1968320fb532d0641f6865a0c833f9d6 else 0x8424cb5e32084997ad42109329fcea30a653f9d0614ca7f3a4ca194fe71994329fce1328653f9d4650ca7f3a0ca194fe72194329fce2328653f9c0650ca7f3acc8194fe71990329fce1320653f9d4640ca7f3a0c8194fe72190329fce2320653f9c0640ca7ebb6a81967e65d50329faed2a065af992540ca7fbb2a81967e6555032d7cc8aa0657bdc9540caf6392a8195f870550329feec2a0653f5d8540ca7f3acc6194fe7498c32bbaeda1865775cb430caeeb9086194fd76d4832cfccb29065dbd4a520ca7fbb2a4195f87054832cfcca290653f5db420cb5f324841979c4390832f5e85210653fdd9420cb5f320841979c4310832bbce99906577dd9320caee3a264194fe75984329fce930865b7d0e610cb6e21cc2196df3298432dba65308653f9c2610ca7f3acc0194fe74980329fce3300653f9ca64d467eb94c9a8cfe7099351d7cc9aa6a37d9c754d475f320a9a8df671153519fce931ea33f9ca63d467eb94c7a8cfe7098f51dbcc7a9ea37d9c753d46fb388a7a8cfd76d0f51dbcc7a1ea37d9c743d467ebb487a8ebe6490f519feeca1ea37d1c543d467ebb087a8d7e7510f51d7cc821ea33f9d262d467f384c5a8cfc7458b519f8e0b16a3bb98b52d4776b16a5a8df671d4b51ddcc4296a3bb58852d46fb388a5a8cff76d0b519faeda16a3af99342d467ebb485a8cff7650b51d7cc8a16a377dcd42d46ee39a85a8df47150b519feec216a33f5d842d467ebb665a8cfd768cb51f9e65196a37d9c632d467fbb265a8dbf744cb51b78e8996a3b798d32d46fa38a65a8cfd760cb51afcea196a33f9d260d467f394c1a8cfd72983519fce5324a33f5ca649467f384c928cfe7498e519fce531ca33f5ca639467f384c728cfd76d0e51afceba1ca33f5da439467fbb28728cfd7610e519fce9314a33f9c2629467e3a2c528cfc7058a519feeda14a33f5db429467ebb48528cff7650a51af8eaa14a377dcd42946ee39a8528cff7610a519faec214a35f9d4429467ebb66528cfd768ca51f9e65194a33fdd932946be3aa6528dbf744ca51b78e8994a33f5d8329467f384c328f7743d4651eec87a8ca3dd50f51947ba21ea328f7742d4651eec85a8ca3dd50b51947ba216a328f7732d4651eec65a8ca3dd4cb51947ba196a328cfe74982519fce5304a33f5ca609467f390c8a8cfd72191519fce0322a33f9d0635467f390c6a8cfd7218d519fce031aa3b79d0635476eba0c6a8ede7218d51dbae431aa3b79c0635467f3b686a8edc63d0d519fced21aa33f1d9435476e31a86a8cfe7610d51afcea21aa33f9d3625467f386c4a8cfe74189519fce0312a33f9db425467e3b684a8edf63d0951db8c7a12a3bbd8b425477631684a8cfe7690951d78c9212a3b7d8e425476e31c84a8cfc7650951bbee6a12a3771cd425476fb1a84a8edc63) else (if j<12 then 0x215042bdae42a085b7d8e6310a7f3acc6214fe7198c429fce1318855f9d46310abeba8c6216dd6318c429fceda98853f5db5310b3f32ea6215be74d4c429fced298853f5da5310bafa9ca6214ff7654c429f8eca98859f9955310ade3a2a6216de6354c42bdee4a98857b1c95310afbb8aa6215f47154c429fcec298853f5d85310b6f31e86215ee72d0c42bdae5a18856f5da4310adf39c86215bd7290c42bdce4218857b5c84310bcf318862179d6310c42f5ce4218856f5c84310bd6b9086214fd76d4842cfccb290856f9d25210bb7a94a4214ff7654842bf0e0a90853f1d85210b3f328a4215be7414842b7ce7a10856fdd94210ade39a84215bf7250842f5ea4a1085eb1494210abf3aec22157d75d8442bbce7b0885775cf6110b7bb0cc2214fe75984429fce130885bd5846110a7f3acc0214fe7198042afcea300855f5d46010aef398c0215dd7318042bece2300857d5c46010a7f3a4cb994fe71997329fce132e653f9d065cca7f388cb994fe70197329fceb326653f9c664cca7f384c9994fe75193329fce2326653f9c064cca7ebb6a9994fd76953329feecaa6657bdc954ccaf6392a9995f870553329feec2a6653f5d854ccb3f32ea59976f5294b32cfccaa96657e1c152ccb5f32685996bc6490b32f5e8521665af99142ccb5e32085994fe75987329fce930e653f9c261cca7f3acc1994fe74983329fce3306653f9d2658ca7f38ccb194fe75992329fce3324653f5db548caef39ea9194fd76952329feecaa465771cd548cafc382a9194ff76152329faec2a4657b9c8548caf6b90a9196dd7610e32bbae421c659f996528caef39ca5195f87054a32cfcca29465779cc528cb5f32485195de7390a32f388721465771cd428cb5f32085195de7310a32f388621465eb508428cb6ebb665195de74cca32bb8e999465f3d4b328cbe729665197cd52cca32f98a599465f3d0b328cbe721665197cd42cca32f988599465f39d7328cbe6bae65197ce74cca32f9ae999465f3d53328cbe72a665197cd54cca32f98a999465f39c7328cbe6b8e65194fe75986329fce930c65b710e618cb6f994c3194fe74195329fce232a653f9d4644ca7f388c8996bf7519132d7cea32265af5d4644cb5e3a8c8996bf7219132d7ae432265afdc4644cb5f388c8996bd7119132d78e2322653f9db544cb5e326a8994fe7695132d78c92a2653f1d9544cb5e322a8995f870551329fcec2a2653f1d8544cb5e320a8995de7315132bdce42a2657b5c8544cb3e32ea4996bf64d4932d78c9a9265779cf524ca7f3b4a4996bf6494932d78c9292653f1d9524cb3e32aa4996bf6454932d78c8a9265771cd524cafc382a4994fe7614932d7ec829265af190524cb5e32684995de73d09329fced21265af192424ca7e3b284996bc6450932bb8e6a12653f9d else 0xc66414a7f384c8296bd6419052bbce6320a5775cc6414b5f326a8295ee72d5052bdae5aa0a5af9905414af7390a8295ed7215052dbec7318a53f9d26314a7f38cc6294fe7098c52b7ce8318a56f5d06314b6eb18c6296de63d4c52bdce5a98a57b5cb5314af7390a6295ed7214c529fceda18a53f5db4314b5f32686294fe7690c529faed218a53fdd94314a7e3b286296be6450c52dbcc6a18a57bdc94314af639286294fe7610c529faec218a55f9c35214abfbb2a42957f7254852af8e0a90a56f9d36114adeba6c2295de73d8452bbae7b08a5bdd866114a7f3a4c2294fe7098452deac2308a53f9d26014a7f38cc0295be7418052b7ae8300a5779cc6014aeeb98c0295f67118052beae2300a57e9c365d0b3fb2ccba14fe71997429fce132e859f59465d0b3f3a8cba16be7419742ddae432e853f9c465d0a7f380cba167e6595342bdce52a6857b5ca54d0b3f328a9a15ee7215342bdae42a685b7d8e63d0a7f3acc7a14fe7198f429fce131e85b758c63d0a7f3b6a7a14fd76d4f429fced29e853f5da53d0bafa9ca7a14ff7654f429f8eca9e857bdc953d0af6392a7a15f77154f42be8e2a9e853f9d853d0a7ebb0a7a15be7414f42dbcc7a1e857b9cb43d0af6b9687a15ee7210f42bdae421e859f99752d0adf3a6a5a176f5294b42cfccaa96856f1d152d0afc382a5a16f761987429fceb30e853f9c261d0aefb9ac3a15dc7358742deac230e853f9d660d0a7f38cc1a14fe71996429fce132c853f9d66390a7f38cc7214fe7098e429faeda9c856f9d35390a7ebb4a72175f5394e429feeca9c856f1d15390afbb8aa7215f47154e429faec29c857b9c85390af6b90a7216bd7610e42b7ae421c853f9c26290b3f32ca5215be7494a42bf0e0a94859f9945290adf3a0a5216bd76d0a42b7ce7a1485ebd4b4290bd629685214fe75986429fce130c853f9d66090a7f38cc1214fe71195429fce032a853f9d46350a7f388c6a14fe7018d42dbcea31a85b75d46350b6eb90c6a16de7118d42dbae231a85b79c06350a7f3b6a6a16dc63d4d429fced29a85d7d4e5350a7e3b2a6a16dc6354d42beee2a9a857d1c55350a7f3b0a6a15be7414d42bdce429a857b5c85350b3e32ea4a15be74d4942dbec7a9285b718f5250a7f3b4a4a16df6394942db8c7292853f1d95250b3e32aa4a15bc7454942dbec6a9285b718d5250afc382a4a14fe7614942dbec629285b718c5250a7f3a8c2a14fe70185429fcea302853f9c46050b3fb2cca214fe71994429fce1328857e1c16510b3eb28ca215de7319442bbae6328853f9d46510b3f3a8ca214fe7419442d7ce832885b79cc6510b6eb98ca214fe7219442ddce4328853f9c46510a7f380ca214fe75990429fce1320853f5da5410b3f32ca8215ee7295042bdae52a0853fdd85410b3f328a8215ee7)))) else (if j<19 then (if j<16 then (if j<14 then 0x72982539fce3304a73f9c86454e7eb90c8a9cfe71191539fce9b12a73f9c76254e7f3a0c4a9cfe71189539fce830aa73f9c86154e7eb90c2a9ef77418553dece830aa7bd5d06154f7a3a0c2a9ef77218553dece430aa7bd5c86154f7a390c2a9cfe72990539fae5320a73f9c66414e7f384c829ebe64d5053d7cc82a0a73f9d26214e7f38cc429cfe70988539f8e8b10a73f1c56214e7e382c429cfe74984539fce5308a73f5ca6114e7f384c229cfe74980539fce5300a73f5ca6014e7f38cc029cfe72997439fae532e873f9c665d0f3f32ca9a1dde7395343cfcca2a687779cc54d0e7f3acc5a1cfe7198b439f8eab16873f1c562d0e7f3acc3a1cfe72987439fae530e873f9ca6590e7eb94cb21cfe71996439fce132c873f9d66290e7f38cc521cfe7098a439f8eab14873f1c56290e7e382c521cfe75986439fce530c873f5ca6190e7f384c321cfe75982439fce5304873f5ca6090e7f38cc121cfe72195439fae432a873f9c46550e7f3aec4a1cfe71d89439fcea312873f9c46250e7f3a8c2a1cfe72185439fae430a873f9ca6510e7eb94ca21cfe71994439fce1328873f9d46510e7f3a0ca21cfe72194439fae4328873f9c46510e7f380ca21e7e6595043cfcca2a0873f9d66210e7f38cc421cfe70988439f8eab10873f1c56210e7e382c421cfe75984439fce5308873f5ca6110e7f384c221cfe75980439fce5300873f5ca6010e7f38cc021dde73d9352bbae7b26a5afd9264d4a7f38cc9a94fe7099352d7ac8326a5af99354d4af7396a9a95ed72d5352d7cc82a6a57b9c854d4af6b90a9a95be74d8f52b7ae9b1ea5b7d8e63d4a7f3a4c7a94fe7198f529fce131ea5b758c63d4b6f31ea7a95ee72d4f52bdae5a9ea57b9c853d4af6b90a7a94fe76d0f529faeda1ea5b798f43d4a7f3b487a94fd7690f52d7cc921ea53fdd943d4a7e3b287a95ef7250f52bd8e4a1ea53f9d843d4a7ebb087a957e7510f52d7cc821ea5bdd8661d4a7f3a4c3a94fe7098752bbee6b0ea5771cd61d4b7ab08c3a94fe74983529fce3306a53f9c66494a7f384c9294fe7498e529fce331ca53f9c26394a7ebb687294fd7690e529feeca1ca53f5d84394af739087295ed7210e529fce1314a59f5db5294abf386a5294fe74986529fce130ca53f9d26094a7f38cc1294fe71191529fce0322a53f9d06354a7f388c6a94fe7018d529fceda1aa5b718f4354a7f3b486a96bc6490d529f8eca1aa53f9d84354abf3a886a96bc6410d52bdce421aa57b5c84354a7f3a0c2a94fe70185529fce8302a53f9c46054b7dba0c0a96fa7418152df2e8302a5be1d06054b7db98c0a96fa7318152df2e6302a5be1cc6054b7da18c0a96fa4318152df286302a5be10c6054b7db90c0a96fb7118152df4e2302a5be5c46054b7c388c0a94fe7099452d7ec9320a53f9 else (if j<15 then 0x9ce620437e31cc4086ff6298810df887310217f1d1620437fb22c4086fc6458810bf8e6b1021bfdd1620437e3a2c4086fe5458810dfaa8b10217f9d0620437f320c4086fd6218810df886310217f9d3520437e326a4085fe73d4810bfce9290217f9ce520437eb14a40877f5294810bf8e8a90217f1cd52042ff3a0a4086fc6414810bfce629021bf18c520437fb10a40877d5214810dfccba1021bf19742042ff39e84086fe6590810df8cb210217f9ce42043de21c84085fe7290810dfec521021bf58a42043dfa1484086fe6550810df8caa10217f1cd420437f3b084086fd7610810dfcca21021bf19442042ff3a084085fe7310810dfcc621021bf18c42043df21884087bc4310810dfec421021bf58842043dfa1084087bd4210810dfccb99021bf19732042ff3a664085fc74cc810dfcc999021bf193320437f3b064086fd760c810dfcca19021bf19432042ff3a064085fc740c810dfcc819021bf19032043ee21864087df320c810dfccb208217f9ca41042feb9482086fd6290410dfcca208217f9c841042feb9082086fe6210410dfac420821bf99431042ff3a062086fe640c410fb886188217f9c831042feb9062086fe620c410fbe6418821bf99621042ff3a442086fe6488410dfcc510821bf99421042ff3a042086fe64084109fce531ea93f5ca63d527f38cc7aa4fe7098f549fce3316a93f9c262d527e38ac5aa4fc7058b549fce530ea93f5ca61d527f384c3aa4fe72983549fae5306a93f9c660d527f384c92a4fe7298e549fae531ca93f9c6639527f384c72a4fe7198a549fce1314a93f1c5629527e382c52a4fe72986549fae530ca93f9c2619527f394c12a4fd72982549fce3304a93f9c8635527eb90c6aa4fe7118d549fce031aa93f9c7625527f386c4aa4fe71189549fce0312a93f9c8615527eb90c2aa4fe70185549fce4302a93f5c8605527f388c0aa6fb7318154df4e6302a9be5cc605537c398c0aa6fb7218154df4e4302a9be5c8605537c390c0aa6fb7118154df4e2302a9be5c4605537c388c0aa6df6398c549fce5318a93f5ca631527f38cc62a4fe7098c54dbac6318a97b9c863152f6b90c62a6ef62988549fce3310a93f9c2621527e38ac42a4fc7058854bbce6310a9775cc6215376b10c42a6f761984549fce5308a93f5ca611527f384c22a5df7358454bb8e6b08a9bd584611527f394c02a4fd72980549fce3300a93f9ca64d4e7eb94c9a9cfe7199353d7cc9aa6a7779cf54d4f5f320a9a9dde73153539fce9316a73f9c662d4e7e3a2c5a9cfc7158b539fce930ea73f9ca61d4e7eb94c3a9cfe72992539fae5324a73f9c66494e7f384c929cfe7498a539fce3314a73f9c26294e7e3a2c529cfc7158a539f8e0b14a73f9d26194e7f394c329cfd72986539fce130ca73f9d26094e7f394c129cfd else 0xe64cc820fde85990417f9c4320837f324c2106fd6498420dfcc730841bfd52610837e2a4c2106fc5398420dfc8730841bf10e610837fa94c2106fc5298420dfe8530841bf90a610837ea14c2106fc4298420dfe6530841bf0ca61082fe3a2c2106fe6458420bf8e6b08417f9d3510837f326a2105fe73d4420bfae5a8841bf990510837f318a2105fe73d0420bfae5a08417f9ce41082ff38c82105fc7350420bfeec208417f5d841082ff3a882105fc7510420dfcca20841bf19441082ff39882105fd7210420bfce998841bf99331082feb9662105ff760c420dfcec188417f5d8310837ebb062105fe750c420bf8ea18841bf994310837e32862105fe740c420bf8e818841bf990310837e32062107de630c420fb8a618841f710c31082feb9062107df320c420fecc218841fd58431083fba8862107f4510c420bfaed10841bf5da21082ff3ac42105fc7588420dfccb10841bf19621082ff3a442105fc7488420dfcc910841bf19221082ff39c42105fc7388420fdea510841fb14a21083f7a1442107ee4288420fda8510841fb10a21083f799442107ec3288420fdaed10841fb9d621083f73a442107ed7488420fdcc910841fb59221083f7aa442107ec5488420fdcc710841fb14e21083f721c42107ec4388420bf8e890841bf99121082fe39a42105fe7108420fd88610841fe9d050083fd398a0107f84314020ff2e428041fe10450083fc188a0107fa2114020ff083100417f9cb54842ff394a9085fc7255210bfce42a421bf996438437f32887086ff7558a10df8eab1421bfdd1628437e3a2c5086ff5458a10dfca8b1421bf551628437e2a2c5085fe74d4a10dfcc9a94217f9d2528437eb14a5085fc7454a10bfce829421bf990528437f318a5086fd6214a10dfccba1421bf99642842ff39485086fd6290a10dfccaa1421bf5d8428437f32885086fe6310a10dfac421421bf997328437f32865085fc7459410bf8e6b28217fdc965042fe392ca085fe7419410bfce4328217f5c8650437f3a0ca086fd7419410dfce432821bf5c865042ff396c8085fd72d9010bfce7320217f9ca64042feb94c8086fe7299010dfae5320217f1cd64042ffb92c8085fc7259010bfce4320217f5c8640437f390c8086fd7219010bfce7aa0217f9cb54042feb96a8085fe7395010bfce52a0217f5ca54042fe39aa8085ff7255010bf8e4aa0217f9cc54042ff390a8085fd7215010bfce831821bf99063042ff390c6085fd7218c10bfce9298217f9ca53042feb94a6085fe7414c10bfce4298217f5c8530437f32c86086fc6590c10bfce5218217f5ca430437f3b086086fd7610c10dfcca21821bf19443042ff39086085fd7210c10bfce9b1021bf993620437eb26c4086fe74d8810dfae9b1021bfd53620437e2a6c4085fe7498810df8c9310217f)) else (if j<17 then 0xf5c841103df31082207bd6210440f7ea420881ef14841103df99082207bc3210440bfae598881bf98b311037f3b062206fd760c440bfcea188817f1d4311037f32862206fc650c440fb8a618881f710c31102feb9062206fe620c440fbe6418881fdd4431103fa28862205fe73c8440dfced10881bf5da21102ff3ac42205fc7588440dfccb10881bf19621102ff39c42205fc7388440dfcc5108817f1cd211037f31242205fe7508440df8ca108817f9cc21102ff38842207fa7314040ff4e428081fe5c850103fd310a0207f96214040ff6a428081fe14850103fd990a0207f83214040ff06228081fe88450103fc108a0206fe7299230dfae532461bf9c6648c37eb8cc9185fd7215230dfce331461bf5c6628c37faa2c5186fc5458a30dfcc9a9461bf990528c37f32a85186ff5498630df8a930c61bfd4a618c37e294c3186ff4298630dfc8530c61bf50a618c37e214c3186fe64d4630bfae5a8c61bf98b518c37f320a3186fe6214630dfac428c617f5cb418c37f31683186fe6590630bfae520c61bf58a418c2ffb9283185fd7210630dfcc420c61bf588418c3ef3a863187de740c630fbae818c61f7d50318c3ee2a063187de720c630fbae418c61f7d48318c3ee29063187df420c630fbc8418c61f7508318c3ee21063186fe64c8630dfccb10c61bf992218c37f31443186fe6448630dfcc490c61bf990218c37e320a4186fc6510830fb8a418861f7108310c2ff3a6cb105fe7419620dfce832c41bf5d065882ff3acc9106fc6599220bfce332441bf9c6648837eb8cc9105fc7559220df8cab24417f1c564882ff38ea9105fe7495220bfce22a4417f9d663882ff3a4a7105fe7414e20bfceb21c417f9d4438837f32887105fe74d4a20dfcc9a94417f1d152882ff388a5105fe7590a20df8cb21441fbd4a42882ff38c85105fc7550a20bfcea21441bf19442882ff38885105fe750ca20bfce9b0c41bf993618837e2a4c3105fe7418620dfcc830c41bf59061882ff3a6a3106fe64d4620bfce928c417f1d1518837f320a3106fe6314620bfceb20c41bf19641882ff38c83105fe7510620bf8ea20c41bf994418837e32883105fe74cc620dfcc998c417f9d4318837f32863105fe740c620dfcc818c41fd14431882ff3ac43106fe6588620bfce910c41bf99221883f629443107ee4288620fd88510c41fb9d621883f73a443107ed7488620fdcc910c41fb59221883f7aa443107ec5488620bf8e890c41bf99121883f62a043105fc7359020bf8e2b20417f9cf54082ff38ea8106fe6498c20bfce3218417fdd8430837f3b086105fd7610c20dfaec218417f9d443082fe3a886106fe6510c20df8ca21841fb9c843082feb9086107ed7210c20bfce2218417f9c452082ff38c84105fc7350820bf8e2a10417f9c442082fe3a664106f else (if j<18 then 0x7e6494450efac9288a1df98e51143bf21ca22877c4394450efcc5288a1df58a51143bfa14a22877e4294450efa85288a1df10a51143bf994a22877c3294450dfcc8288a1bf988511437eb10a22877e6414450efac8288a1df90c51143be218a22877e6214450efac4288a1dfd0851143bf210a22877d4214450ef884288a1dfcc851143be190a2285fe73d0450bfce5a08a17f5cb411437f31682285fd7690450bfce7208a17f9ca41142feb9482286fd6290450bfce3208a17f1cd41142ffb9282285fc7250450bfeec208a17f5d841142ff39882285fe7210450bfae4208a1bf988411437eb10822877e5210450ef8a4208a17f9d3311437f32662285fe72cc450bfae5988a1bf98b31142ffbb062286fe760c450bfaec188a1bf5d831143bf3a8622877d750c450bfce8188a17f1d0311437f320622877e540c450ef8a8188a1f710c31142ff39062285fd720c450dfcc4188a1df94831143be29062287df320c450ff4e0188a17f9d3211437f32642285fe73c8450bfeed108a1bf9da21142febb442286fd7688450efceb108a1df5d621142ff3a442285fc7488450dfcc9108a1df95221143be2a442285fe7388450bf8e7108a1bf98a21143bf294422877c5288450bfce3108a1fd98621143fab0c42287f72188450ff4e1108a17f1d1211437f32242285fc7348450dfcc4908a17fdd821142febb042285fe7408450bf8e8108a1bf99021143bf2a0422877c5408450bfce6108a17f1cc21142ff38842287f62108450fea42108a17f5c8539037f38cc5206fd7198a40dfcc6294817f9c4529037fa94c3206fc5298640bfae5a8c81bf98b519037f318a3206fe6214640dfac428c81efd4841903de29083205fd72cc640dfcc598c817f5c8319037f31063206fd7688640bfceb10c817f1d6219037f32c43206fe6288640dfcc490c817f9c421902feb96ca205fd7219440dfce432881bf5c865102feb94a8205fd7215040bfce22a0817f5c863102feb94a6205fd7210c40bfce2218817f9d6621037e32cc4205fe7398840df8c7310817f9c6621037e21cc4206fe7198840dfae3310817f1d5621037fb2ac4206fc6558840bf8e6b10817f1c5621037fbaac4206fc7558840dfca8b1081bf15162102ff39ea4205fe71d4840bfcea290817f9cc52102ff388a4205fe7110840bfceb990817f1d7321037f32e64206fc65cc840bfce3990817f9d4321037e32864205fe710c840bfae5b0881bf98b611037e2a4c2206fc5398440df88730881bfd4a611037f994c2205fc7358440bfae430881bf988611037eb10c2205fe73d4440bfae5a8881bf98b51102feb94a2206fd6294440bfee4a8881bf98c511037f310a2206fd6214440bfae5a0881bf98b41103de29c82207bf5290440f7e65208817f5c8411037f31082206fd6210440f7ce420881e else 0xdf90c51943be218a32877f4214650efc8428ca1df50851943be210a32877f3214650ef86428ca17f5cb41942feb9083286fe6210650dfac420ca1df14841942feb9663285fd720c650dfcc418ca1df148319437ebb4432877e7588650dfcc910ca1df152219437f314432877c5288650bfce210ca17f9cb64142feb96c8285fe7399050bfce5320a17f5ca64142ff38cc8286fe7299050dfae5320a1bf9c6641437eb8cc8285fc7359050bfee4b20a17f1c964142fe38ac8285fe7419050bfce4320a17f5c864142ff396a8285fd72d5050bfce42a0a17f5c854143bf390a82877d7215050dfcc9318a1df95263142ff3a0c6286fe6418c50bfce4318a17f5c863142ff3a0a6285fe7214c50bfae4298a17f5da43143df32486285fe7290c50bfae5218a17f9c643142ffbb086286fe7610c50bfaec218a1bf5d843143bf3a8862877d7510c50f7cc8218a1ef59043143ef31886285fe7210c50bfae4218a17f9c443142ff3a6c4286fe64d8850dfac9b10a17f5da62142ff3a4c4286fe6498850df8c9310a1df95262143be2a4c4285fe7398850dfcc7310a1bf18e621437fb14c4285fe7198850df887310a1bf9c6621437eb8cc4285fc7458850dfec8b10a1bf991621437eb22c4286fc6458850efca8b10a1df15162142fe39ac4286fe6258850bf8e2b10a1fe1c1621437fba2c4286fc7458850dfea8b10a1bf15162142ff3a0c4286fe6418850bfce4310a1bf58862142ff3a6a4286fe64d4850efcc9290a1df98e52143be21ca42877d6294850bfce8290a1bf990521437eb10a42877e6414850ef886290a1df58852142ffbb684285fd76d0850f7cc9a10a1ef59342142ff39e84285fe71d0850bfaed210a17f9ce42143de21c84285fe7290850dfac5210a1efd0a42142ff38c84285ff7650850f7cc8a10a17f1cd42142fe38a84285ff7610850dfcec210a17f5d8421437ebb084285fe7410850bfce6210a1bf98c42143df21884287bc4310850dfac4210a1efd0842143dea1084285fe7110850bfeed990a17f5db32142ff3a664285fc74cc850dfcc9990a1df95332143be2a664287de63cc850bfce3990a17fdd8321437f3b064285fd760c850dfaec190a1df9d432143beba864285fe740c850bf8e8190a1bf99032143bf2a0642877c540c850fb886190a1f7cc832142ff38864285fe74d8450dfcc9b08a17f9cb61142feb96c2286fe62d8450dfcc9308a1bf592611437f31cc2286fe6298450dfac5308a1bf90e611437e21cc2286ff4298450dfc85308a1bf50a611437e214c2286ff3298450df865308a17f1d1611437f322c2285fc7358450bfee4b08a17f1c9611437f312c2285fe7418450dfcc8308a1bf59061142ff390c2285fd7218450dfcc4308a1bf58861142ff3a6a2286fe64d4450bfce5a88a17f5cb511437f316a2287))) else (if j<22 then (if j<20 then 0xdfc7255221bf8e0aa4437fdd854886febb0a910dfe7215221bfce02a4437f9d763886ff3a6c710efd64d8e21dfccb31c43bf992638877eb22c710dfe7518e21dfcca31c437f9d0638877f320c710dfe74d4e21bfce5a9c437f9d253886ff384a710dfc7454e21bf8e4a9c437f9d053886ff380a710dfe75d0e21bfce5a1c437f9d6438877f32c8710dfe7090e21bf8eaa1c437f1c943886ff3a88710efe6510e21bfce021c437f9d3528877f326a510dfe70d4a21bfaed294437f9d252886ff384a510dfc7454a21bf8e0a94437f5d8528877ebb0a510dfe7414a21dfcc829443bf190528877f318a510efc6314a21bfce0294437f9d7428877f32e8510fec52d0a21bfce1a14437f5da42886ff3ac8510efe6590a21df8cb214437f9c242886fe3aa8510efe6550a21bf8e0a14437f5d8428877ebb08510dfe7510a21bf8ea21443bf994428877e3288510efe6310a21df8c621443fbd4842887f62908510dfe7010a21bfceb99443bf99732886ff3a66510efe64cca21bfce1994437f1d532886fe3a26510dfe750ca21dfcca194437f9d0328877f3206510fdf430ca21bfce0194437f9d251886ff394a310dfe7414621dfcc828c437f9c851886ff3ac8310efe6590621bfce520c437f9d4418877f3288310dfe7210621bfcea18c43bf99431886ff3a06310efe640c621feccb90c43fd993218877f32cc110efe6498221dfac930443fdc86608877faa4c110efc5498221df8a730443bf90e608877e21cc110eff5298221df8a530443bfd0a608877f214c110efd4298221df88530443bfcca608877e194c110dfe7518221dfcca304437f9d0608877f320c110efd6418221bfce5aa2437f9ca54486fe392a890dfe7215121bfce9a9a437f9cb53486fe3a2a690dfc7254d21df8cb21a437f1c9434877e3288690dfe74d4921df8c9a92437f9d252486fe3a2a490dfe7414921df8c829243bf18c524877e32e8490efc6590921bfce521243bf195424877f3b08490efc6510921df8c621243bf19732486fe3a26490efc650c921dfc8630243bf10c604877fa10c090efe4218121dfa8430243bf108604877f990c090efc3218121bf8e0b28437f9c254086fe3a2c610dfe74d4c21bfce1298437f9d4430877e3288610dfe7010c21bf8e0a90437f1d1320877f3acc210efd7598421dfce930843bf5d2610877faa4c210efe5498421dfaa930843bf152610877f294c210efc5298421dfc8530843bf10a61086ff3a0a210efe6414421bfcea20843bf99441086ff3a86210dfe740c421bfceb108437f9d221087fb3ac4210ff67488421df8a9300437f5c843942ff38887286fc4398a50ef886294a17f9c642942fe38a85285fe7110a50bfce2194a1bf90e619437e21cc3286ff4298650dfc8530ca1bf50a619437e214c3286ff3298650df86530ca1 else (if j<21 then 0x37f5c8601077f310c020efd6218041bfce5aa6637f9ca54cc6fe392a998eff7558b31df8eab1663bfdd162cc77e3a2c598eff5458b31dfca8b1663bf55162cc77e2a2c598dfe74d4b31dfcc9a9663bf58a52cc6ff3a0a598efe6414b31dfac429663bf99742cc6ff3948598efd6290b31dfaec21663bf99442cc77eb108598ff74214731fe88428e63bfd0a60cc77f214c198efd4298331df88530663bf151628c77f320a518fdc4314a31fb8a999463bf990518c7ee218a318efe6214631dfac428c63f7cc8518c77faa6c498efc54d8931df8c9a9263bf190524c77e32a8498dfc7259431bf8e0b28637f1c9640c6fe382c818dfe72d5031bfce1aa0637f9ca540c6ff384a818dfc7255031bf8e0aa063bf996620c77f324c418fdf5398831fbe87310637f1d5620c77f32ac418efd6558831bf8e8b1063bf991620c77eb22c418fdf5358831fbe86b10637f1c1620c77fbaac418efc7558831dfee8b1063bf1d1620c77faa2c418efe5458831dfaa8b1063bf151620c77e382c418dfe74d4831dfcc9a9063f7d0f520c6ff386a418dfe7294831dfac5290637f9c2520c6fe382a418dff7614831dfcec290637f5d8520c77ebb0a418dfe7414831dfcc829063bf190520c7ef398a418fdd7314831fbe8629063f710c520c77eb10a418dfe7014831bfceba1063bf997420c7efa9e8418fdf43d0831bfce1a10637f9ca420c77eb148418dfe7090831bf8e0a10637fdd8420c77f3b08418dfd7610831dfaec210637f9d4420c6fe3a88418efe6510831df8ca21063f79cc420c7eeb988418fdf5310831fb8a621063f7d0c420c7ee2188418efd6210831bfce021063f714b320c7ee2166418fde654c831fbaca99063f7991320c7eeb226418fdf544c831fbca899063f7551320c7ee2a26418fde524c831fb8a499063f7909320c7ee2126418ff442d4431bfce528863bf58a510c6ff3a0a218efe6414431fb886288637f9c8510c77f310a218efd6214431fbe6428863fd9d0510c7fb390a218ff57214431fecc428863fd588510c7fba10a218ff44214431bfce520863bf58a410c77f3288218efe6210431dfac420863bf996600c77f324c018efd6498031dfcc530063bf58a600c7fba8cc018eff5498031df8a930063bfd4a600c77e294c018eff4298031dfc8530063bf50a600c77e214c018dfe74d4f21dfcca21e437f1d132c877e21cc190dfe74d9621bfce932c437f9c2658877f3a4cb10efd7499621dfae532c437f1d165886fe382cb10dfe7419621dfce832c43bf5d065886ff3aec910efe65d9221bfceb32443bf996648877e32cc910dfe7099221dfae532443bf9c664886fe3aac910efe6559221df8cab24437f1c164886ff3a8c910efe6519221bfaedaa4437f9cb54886ff386a910dfd7695221bfce52a4437f9c254886ffbb2a910 else 0x8dfd7218c51bfce9a98a37f9cb53146feb96a628dfe7414c51bfce4298a37f5c853146ff3968628dfd72d0c51bfce7218a37f9ca43146feb948628dff7250c51bf8e4a18a3bf9d8431477ebb08628dfe7210c51bfae4218a37f9d3621477f326c428efd64d8851bfce9310a3bf19262146ff39cc428efc6398851dfec5310a3bf10e62146fe3a2c428eff6458851df8c8b10a37f1cd621477fb1ac428eff7458851df8e8b10a3bfd51621477e2a2c428eff5358851dfe86b10a3bf50d62146ff3a0c428efe6418851dfac4310a37f9d3521477f326a428dfe7414851dfcc8290a3bf58852146ff39e8428dfe7390851f7887210a37f9ca421477eb148428fbf4290851bf8e6a10a3bf9d8421477ebb08428f7e7510851efaea210a37f9d042146ff3988428efe6310851f7c86210a3ef10c421477eb108428fbf4210851f7a84210a37f9d332146fe3a66428efe64cc851bfce9190a3f710e32146ff3946428fdf328c851bf8e8990a3bf9d8321477ebb06428dfe740c851bf8e8190a3bf99032146ff3986428fdf430c851fb886190a3f7cc832147ee9906428efe4398051df887300a3bfd0a601477f214c028efd4298051df885300a3bfcca601477e194c028dfe7418051bfce4300a37f5c860146ff394a9a0dfe7215341bfce5a9e837f1c953d077fbaac5a0efc7558b41dfca8b1683bf15162d077fa9ac5a0efd5358b41dfe86b1683bf1c162d077eb14a5a0efe6314b41dfac429683bf58842d077f32e65a0efe650cb41dfe6530683bf0ca60d06ff384a720dfd7214e41bfce029c83bf9c6629077fa9ac520dfc7054a41dfcc6294837f9c332906fe3aa6520dfd7214641dfcc428c83bf588519077e29cc120eff5298241dfe6530483bfd4f625077e318a4a0eff3218141bfce5b28837f5cb65106ffb92ca20dfc7259441bf8e0b28837f9c865106feb90ca20efe7219441dfae4328837f9ca54106feb94a820dfe7215041bfae42a0837fdc963106fe392c620dfe7218c41bfae4318837f9cb53106feb96a620dfe7294c41bfae5298837f9c253106ffb92a620dfc7254c41bfce4218837f5c843106ff3acc420efc6598841dfec5310837f9c262106fe3aac420eff6558841df8cab10837f1c1621077fbaac420efc7558841dfca8b1083bf151621077fa9ac420efd5358841df8e0b1083bf58862106ff386a420dfe7294841dfac529083dfd4a52106ff384a420dfc7054841dfcec29083bf5d852106ff3a8a420fbe7414841f7ae829083bf98c521077eb10a420f7f5214841efaa4290837f9c0521077eb108420dfe75cc841df8cb990837f9c332107ef9946420dfe750c841df8ca19083f74c832106ff3806420dfe7294441bfae528883bf58a51106ff390a220dfd7214441dfcc428883bf588511077fa94c020efc5298041bfce43008)) else (if j<24 then (if j<23 then 0x85bf1486150b7e298c0a16ff5218142bfce3b28857f1c56510afe382ca215fe7119442bfce32a0857f9c76310afe38ac6215fe7118c42bfce3a98857f9c65310aff384a6215fc7154c42bfce3a18857f5c84310aff38886215fe7194842bf8e2a90857f1c15210aff388a4215fe7598442dfecb30885bf9966110b7eb2cc2216fc6598442bfce730885bf98e6110b7e31cc2217be4398442f788730885efd0a6110bdea14c2215fe7098442dfceb30885bf5d66110b7f2a4c2216fc5498442dfca730885bf14e6110b7e21cc2216ff5298442dfca530885bf54a6110b7e294c2216ff4298442bf8eab08857f1cd6110b7fb1ac2216fd6358442bf8e0b08857f9c46110b7f32cc0216fe6198042df8a730085bfd4a6010aff388c0216fe6118042bf8e2b2e657f9c354ccaff38ca9995fe7095332bf8e0aa6657f9c652ccafe382a5995fe7414b32df8c8296657f9c452ccaff3ae85996fe65d0b32fd8a5a16657f9c342ccafe38285995fe7110b32df8a930e657f9d260ccaff38cc1996fe7498332dfae930665bfd5260ccb7e2a4c1996ff4298332dfa8530665bf9d6618cb7ebacc3196fe7498632dfae930c65bfd52618cb7f2a4c3196fd5498632df8a930c65bf94a618cb7e294c3196fe4298632df88530c65bf5c8644cb7f388c8996fd7119132df8c9a9265bf190524cb7e32a84996ff5418532dfca830a65bf550614cb7e2a0c2996fe5218532df8a430a65bf908614cb7e210c2995fc7159432bf8e0b28657f9c6540caff384a8195fe7194832bf8e0a90657f9c4520caff38884196fe6598432dfacb30865bf952610cb7e2a4c2196fe5298432df8a530865bf10a610cafe3aac2195fc7058432dfccb30065bf986600cb7e2a4c0196ff5298032bfce5aa6a37f9c854d46ff3a6a7a8dfe72d4f51bf8e4a1ea3bfdd162d477e3a2c5a8eff5458b51df8a8b16a3bfd4d62d477fa1ac5a8efd4358b51df8e0b16a37f9d352d477f326a5a8dfe7414b51dfcc8296a3bf58852d46ff39485a8efd6290b51dfaec216a3bf98c42d477eb1085a8dfc744cb51dfc87306a3bf10e60d477fa14c1a8efe4298351dfa85306a3bf10a60d477f994c1a8efc3298351bfae421ca3bf10e629477f21cc328efe4298651dfa8530ca3bf90e609477e21cc128eff4298251dfc85304a3bf50a609477e214c128eff3298251df865304a3bf90c605477e218c0a8eff4218151dfc84302a3bf508605477e210c0a8eff3218151df864302a37f9cb64146feb96c828dfe7399051bfce5320a37f5ca641477f394c828efd7299051bf8e6b20a37fdc964146fe392c828dfe7219051bfae4320a37f9cb54146feb96a828dfe7215051bfae42a0a37f9d3631477eb26c628dfe72d8c51bfae5b18a37f1d163146ffb92c628dfc7258c51bfce8318a3bf99063146ff390c62 else 0x87ff6290810ffac521021ffd4a42043fea9484087ff6550810ffccaa1021ff59542043fe32a84087fe7610810ffaec21021ff9d442043feba884087ff6510810ffcca21021ff59442043fe32884087fe6310810ff8c621021ff94c42043fe29884087ff6210810ffac421021ffd4842043fea9084087fe7110810ffccb99021ff59732043ff32664087fe54cc810ff8a999021ff5d832043ff3a864087fd750c810ffcca19021ff59432043ff32064087fe540c810ff8a819021ffd0a51043ff214a2087fd4294410ff88528821ffd0851043ff210a2087fd4214410ff88428821ff10831043ff21442087fc4288410dfce3316a9bf5c662d537f38cc52a6fd7198a54dfce2312a9bf5c462552fe38ac62a5fd7218c54bfce3310a97f9c2621537f38cc42a6fd7198854bf8e2b10a97f1c1621537e382c42a5fd72d8454dfcc5b08a97f5c8611537f310c22a6fd6218454bfae4300a9bf988601537eb10c02a6fe7299353dfae5326a7bf9c664d4f7eb8cc9a9efe7198b53dfae3316a7bf9d26094f7eba4c129efe7298253dfae5304a7bf9c46254f7eb88c4a9dfc7059053bf8e0b10a7bf1c16214f7f394c3a1efd7298743dfce231287bf5c46250efe392ca21dfc7159443bf8e0b28877f9ca5410eff38ca821efe6598843bf8eab1087bf9956210f7eb2ac421dfc7058843dfeeab1087bf1d56210f7f2a2c421efc5458843df8e0b1087bf9966110f7eb2cc221efe5498443df8a9308877f1d56110efe382c221efe6598043dfcc530087bf58a6010f7f30cc021dfe7199352bfce1326a5bf9c664d4b7eb8cc9a95fc7159352bf8e0b26a57f9d363d4aff3a6a7a95fe71d0f52bfce121ea57f1c543d4aff38087a95fe74d8752dfcc9b0ea57f9d061d4b7f320c3a96fd6418752df887306a57f9d060d4b7f320c1a96fd6418352bf8e2a1ca57f5c84394aff38887296fe4398652df88730ca5bf10e6094afe38a86a96fe7418152dfae8302a5bf9cc6054b7f218c0a96fc4318152bf8e6b20a57f1c56414b7f324c6295fc7458c52dfac8b18a57f1c56314aff3a6a6295fe71d0c52bfce7218a57f9c64314afe38a86295ff7610c52dfcec218a57f5d84314b7ebb086295fd7210c52bfce2218a57f9c04314b7f324c2296fd6498452dfcc7308a5df54a6114b7f21cc2296fc4398452bf8e8b08a5bf9916114afe39ac2296fd6358452df887300a57f1c565d0aff38ca9a15fe71d4f42bfce129e857f1c553d0aff38e87a15fe7194b42bf8e0a96857f9c452d0b7e29cc1a15fe7094e42bf8e2a9c85ef9c04390b7eb8cc5215fe7194a42bf8e2a94857f1c15290aff388a5216ff5298642dfca530c85bf54a6190b7e294c3216fc5398242dfea5304857f9c25350afe38aa6a15fe7014d42bfce3292857f1c15250b7e318a4a15fe7114942dfca430a) else (if j<25 then 0x243ff15031087ff3a443287fc4388650ff88690ca1ff9ca64143feb94c8287fe7199050ffaec218a1ff9c843143feb9086287fe7110c50ffae2218a1ff99262143fe21cc4287fe7198850ffee8b10a1ff9d162143feba2c4287fc7458850ffcc8b10a1ff59162143ff39ac4287fc7358850ffc86b10a1ff10d62143ff312c4287fe7158850ff8e2b10a1ff98f42143fe31e84287ff62d0850ffac5a10a1ffd8a42143feb1484287ff6250850ffac4a10a1ff9d842143febb084287fe6310850ff8c6210a1ffd8842143feb1084287fe7110850ffae2210a1ff99332143feb1664287ff42cc850ffaec190a1ff99032143feb1064287fe710c850ffae2190a1ffd0b61143ff216c2287fd42d8450ff885b08a1ff90e61143fe21cc2287ff4298450ffc85308a1ff50a61143fe214c2287ff3298450ff865308a1ff90d61143fe21ac2287ff4258450ffc84b08a1ff50961143fe212c2287ff3258450ff864b08a1ffd0861143ff210c2287fd4218450ff884308a1ffd0b51143ff216a2287fd42d4450ff885a88a1ffd0851143ff210a2287fd4214450ff884288a1ffccb41143fe19682287fd6290450ffaec208a1ff98c41143ff39082287fd7210450ffcc4208a1ff58841143ff99082287fc3210450ffe85988a1ff10b31143febb062287fe640c450ffce4188a1ff5c831143ff31062287fd620c450ffe84188a1ff10831143fe21e42287fd7688450ffce9108a1ff5d221143ff32442287fd6488450ffcc7108a1ff90e21143fe21c42287fe6288450ffac5108a1ffd0a21143ff21442287fd4288450ff885108a1ffcca21143fe19442287fe4348450ff886908a1ffd0921143ff21242287fd4248450ff884908a1ffcc921143fe19242287fd7608450ffcc8108a1ff98c21143fe21842287fd6208450ffceb10c81ffd4b32103ff990a2207fc3214440ffaec18881ff9c831103feb9062207fe620c440ffac418881ffd4831103fe29062207fe7588440ffce910881ff15221103fe29c42207fc4388440ffea510881ffcca21103fe29842207fd4214630ffea520c61ffd52218c3fe2a443187fc4214430ff8a420861ff152210c3fe2a042187fc54cca20ffc8428c41ff10851883ff3a883107ff540c620ff8a818c41ff15221883febb086107fe7510c20ff88730841ff10c51083febb082107fe7510420ffcc620841ff14c41083feb9082107ff3210420ffaec18841ff9d431083ff3a062107fd740c420ffcc818841ff59031083ffaa062107fc540c420ffaed10841ff9d621083ff3a442107fe7510a10ffaea21421ff99643043feb2c86087fd7610c10ffcea21821ff5d443043ff32886087fd6510c10ff88731021ff10e52043fe218a4087ff65d0810ffccba1021ff59742043fe32e84087ff6590810ffccb21021ff59642043fe32c84 else 0x51903298191e0c7c0632828c818a40c3f0618030940bec051e02948290414640a1b060b0301c17e0073005ee82f2816ee0bb703de01e6817500b9903b482e2816ee0b6c05b60298c16ba0b5205a902cec16480b0d013c02bf815d60a1b03de02b70159a0278055d0298c154e0a9803de029f414e40a63052a00be0123a0a4105190286c123a0a0804f88277809c209cb01838270005f009a904cd0261c12e00959047d8252812660928048e80be005f0090e031e81cc011f608af015c01a600e6008e8046c82318115e06a7034c022800e60070e0442821c81072085b0422020e41044080b03cd01ff00fc207d203e381ef00f4a079a03c581e000ed2074e039d81cc00e4202d6038701bcc0db00698036481ac80d4e0698032601a140c7a061f030a019b80cb6064c031e818a80c3e06140302817d80bce05d802e4816d804f005a702c600f0c0af2052902b10152c0a680529028f0140c09e804e10265012cc0948027802488120808d60454021e81098081603f801f480f68078603ac01c880df806d60354019e80c6805d20307017c00ba405ac02c7015c00aa4052c0283013c009b404bc024f011e008b40444020f00bf007e0038601e500bf00758038601b000ca805f802fc016b00ae0051401860132008d8040001e200da0061802540158007e004a8004c00fc00670028000f4004c001300003febb086297fe7010c52ff887308a5ff9d66110bfe3acc2217fe7398442ff8e730885ff9c26110bfe384c2217fe7010b51ffaec218a3ff9c043147fe21cc428fff6290851ffac5210a3ffd8d42147feb1a8428ffe7610851ffaec210a3ff98c42147fe3188428fff6210851ffac4210a3ff9c442147ff3808428ffe64cc851ffaec190a3ff99032147ff3806428fff4298051ffc85300a3ff50a60147fe214c028fff4218051ffc84300a3ff50860147fe210c028ffd7614841ffce629083ff58852107fe2966420fff5298041ff8a530083ff14a418c7febb0a418ffe7414831ffaec21063ff9c4420c7fe210a218ffc5210431ff8a530063ff10a600c7ff3a4cb10ffd7499621ffeeb32443ff9d664887febacc910ffc7599221ffccb32443ff59664887ff384c910ffc7099221ffccab2443ff99254887fe324a910ffe6415221ff8c82a443ffd5363887fe2a6c710ffe5498e21ff8a931c43ffd5163887fe2a2c710ffe5418e21ff8a831c43ff15343887ff2a08710ffc5410e21ffcc929443ff5d852887ff320a510ffe6590a21ffaec21443ff99442887ff3208510ffe7110a21ff8a999443ffd5132887fe2a26510ffe4214621ff88428c43ff95041887fe2a08310ffe5210621ff8a420c43ff10841887fe2a46310ffe540c621ff8a818c43ffd5260887fe2a4c110ffc5298221ffc8530443ff10a60887ffaa0c110ffc5418221ff8a899))))) else (if j<39 then (if j<32 then (if j<29 then (if j<27 then 0x291005f607b6854bc29101d7a0eb38514c3aa01d41046c84ab03a540e98095604ab011b212ac016b04ab038d80a410956029043a2e1453016b0745c14821d170353829043a081cf5046c84ab039cc1488046c86dd028a61b74052084ab039cc02d60e658514c0d4e13730956072e014821ca10e4b04ab038fe1c6c0353871443884128e0ad904ab037b608390e158705037fa1bea0ded86f00375a1b960dbf86dd036ca1b560c9101cc0368e08fb0d9806c54360419130d7786a042a921adc0474045b80c3e06140d6486ad8354616f80d4a0187c32261a810d370697c34881a35030a06888341e19f00ce88567c337c19af0ccc02904330a023c0cb70656c329019130c89864d4324419130c80063b431ac02d60c63862b0313218820c3786150159a18450c190606c2ff017e50be705eec2f4817950bbd05de82ebe17440b9685c682e0e16f80b7482ea00f0016d2087305a740f0016bb087305ab0049e169d09aa85a480f8e16830b3a05370255804e10a6e04b180d4e16330b2e859082c6616240b0a858082bde141a0398057600d4e14790a9785714291015b20a4401a9c291014530acf84f840d4e12ac09d401a60251c06980ac80457c2afa156e03cd043d414c615630ab18556027c206a70aa482db02a740b6c0a97854702834150d0a0d053d829ce0ec207a784ab0251c13e10a6e05304294c14970a44051e428bc14530a0d0510026e614250a0d0501c27e8138209f084ab0260412c60956008f0255812ac096304f84255813ca035384f84279413a8095601a9c047813bb011e04ab0255813a8095604e44270406a7094704e0826e612ac09b204d542684023c095604ab02666023c099204c440d4e1302097984b18255812e4094704b54255812c6095b84ab0044412990947017d8184a127f013c0309414640a320519017d814640a32030f83e2c0c28126c092e84938247608fb02fb0179c2450121907c583d3c0a52120a073b028c814640c25051903d3c14640a32030f847dc215a061407c5847a023aa08fb07c58179c238410ad07c5842b42366061f0618030c0184a05f6061283e2c18f8119006128309422f2116e08af84520225a111e0887844100f3410f508730433c0c3e10bc0856842682106061406180419020a21032080d83ff01fe20fe207c583f4c1fa605f607e003e941f340f8b030a03df01eda0f5e07a7834041ab80d23051903ce0148205f60519030c01e420ec2078703a6014640a32051903bec18600e3d06ae014a41a460c3002fb0252814640ee4061803b441d840eaf074c03a141cec0e630728038f41c5405290691830941a460e130702037b41bbc0dbc06e7824741b780da906c5035bc1ab80a3202fb035141a64026d06918179c1a200d01048e809e019e40c300612830c014640a32066f8333014640cb5 else (if j<28 then 0x4050a734501412ac013c054bc0c28141a0a0d072580c3e0b5202ec0301c5e062ef0169584ab058e407800e2101e000f00027805a90bb840bb02ed205a90aef85d7e2ea805a901f1c14e4037e0a0d050682834141a05a9050680f3410f505cc8ba6425582e8603e38b9dc5cd82e5d17270b8ec5c502e1d170702db05bf62de816ec8b7285b760b6c05a9050685b500b6c03de0b6241860208416bd01e000f002d6b06880b5505a920780169581e002834141a169d0b4ac5a202d0103c009ed859e4141a166f82d482c2a2cc8059202bf804f02cb9011681ef00b6c1c421655017d8593e027816480b240392c2c8116390b18c58a82c4905390afe858742bfa16158b0602834161505a90b02457f42bef035384d9057b82bcd03cd0187c577c079a053902db0575e0b6c03cd01e680f342b18030a078e03546027807f8818501fa629cd15d0048282414061f030f8ac600c3e2b8d027a03f4c56f42b1815b58187c0f340a410519008f005f01b56093f81cc00e602b18158c0abac0c3e061f15758ad5056822b2e0b4e87cd456461f66158c01e6856122afa030f8187c55d62ad4155e8aa884a2e25171549858545526090e11bc8a23c11f62a7c153083d3c54a40730150a83d3c4dc02a3b15120a8541fa62a0614f98a770539a061f14e102e640b6c29b30c910a670530a26e014b90a56c52782919147d0a39c1e9e2517030a06b2451a028bd145109f70511e2539143e0945c4a2e287c030f8a1b41fa62852141f89d0050582819140509fbc4fb827c50ef289ed84f462794102789e044ed4275313a009ca44e2c0f38137b89b804d9a26aa1349899e04cb2263e13118759c1e7026001051097a44b9c25b712d203ce04b0a256e017c0270014820e98011e0956c05f0254c129c894984a2e06c9036480be04a1024f512710934c2ce802f8017c09300495a09c0124f0923c48d82451121b06dd04836240011f488f28475e239011bc88d9846a62338118e82edc3f782302117588b20457222a6114b889f044aa22361111888101e7021ed10ed086fc0a5214dc10ce03ce042fa216210a7884e0423220f2106f828c829b805e710640710827c220b5105107cd4401e079a10498821040da0a9808af881780c3e1ac9102785068408820311011014a4401e1ffc0f3807fb414e41fde0fe787ef03f5a1f9e0f8007c003e001f3508af814a43e6a1f930fc007dc43e001f660fab87d100c2805290f9a87c883e1613550f8007bc4283408d90a29849fc3bac07300956023642a5e1dd60f6b07b1c11f61eb00f4e87a3805ac152f0e8b877583cfe1e700f30854e83cac02d60a29847dc3c8e159f046c83d3c2a5e061f0f1c078943c2412ac095601a602558152f095604ab03c06125d0ef80779428a6152f034c01a603bac1dbf0a298769034be12ac0ec681850 else 0x6d8418d20bf0e38471860a7220b782ea00e60416020a68187c0c2837bb0d5b029c8812838e105b6029c816d80b6c209f1049c14e40a720d1a8e29482304109204a029c881280a7220791037c81900b6c205c82db068b437ac20571027c2b20409405390fe4c810a407605b61019c1714405405319010417503fe60dab0ff98805c0c07200990020368e3ff91ff30ff5c2a9215491fe001e6811d01ab61fd882d4816a4061f0d4a0644c7f443f930f2380dac34be3f80030a068d47ee23f621fa58fce07e52377f1f948fc287de62ebf03cd01e680f1607801f6e02db04a4c0c1616f40ef1826aa079a05d401e007d8a0a630f800fac87d3e3e881f3c8f9787c863c971f14079c07c123dfa1ef18f5d47b983db51ecf0f64c7b083d7503cd0f5687a7e0b521e980f48416a4128e1e830f3ac79a005b61e108f2f479543c97175f8f23078f23c661e298f0c003ac3c2116e50f02877fe36fb1df60ef64778c3bb31b7d8eecc77403b811db50ac6076a607801da00ecb40d0a3b0e1d7f8ebd056123ae10b490eb48757e2e6c1d560abe8752a3a8a03e381f1c2f762afa158481f1c74ee3a601d268e8d874463a141cfe8e7b873a639c0030f8e6b40c28390e1ccf030c019e40a320612830947326397c08b701e68223c396d1cab04478728e0a721bb807f783e6a3930158c02e64723a390e093f8e3fc22dc38f0158c0e38424ba389607150e348718638b405390e294712c37701c438e21c70d838591c1f0bc480c3e06a71c15849fc1fc438201c068dff8186037ef0d2f8697c6fc80b520a29838106faa37c61bdd8dcfc6eba2de81bd60de746f1c377f1bb803fc4194c375d1ba70dcfc6e5837191b850dbec0d4e15901a868dba06da209c01b5f0d12c6d4e344b0b0a81b246d283381179b81cc03e0032e103980cfdc67ee16150f800b2046cfa35241b2f0d8fc6a48362c1b088d7d863a035e71ae80d7046b4c3381160c01f1c0f8e358b1aba01e681750355d1aa701f1c0b6c2e6c1a9d8d4346a48350d1a7f0c47469d634dc1a6e0d32416d8311d1a5b0ce04693e34801a348d168689616151a1c0d074680c33f70b0a8cf90346a338119e88cf08675e339819c08cd985d32334f09470ccf004da332d198d0b27c05d2330319780cb84659c2c49195d8cab06542329219418c9c064ba0b52192702d48647e2bfa07be0b27c64580a4104e00305826aa073003980c84463f431e70fd68ac6063a031b518d101e680f16318703cd0ac601714169218b80c5c062b20b6c18a30c4dc62500b6c188e8c41861e62f8b17c58c370619230b6184f8b2a816a40f211848008f029b83090050d8351460fa0b5218310c11c60582f8b180a8c0085fc60c0715fd0bf305f722fa217c58bdc05eba2f46179b8bca0138008e8178e86a8c5e242e1d05a90b2e42a5e0a321)) else (if j<30 then 0x8c91888a21c2b18013c143fc801050f403de14394563009c005390c47491b450d205a9142eca1505091204a0187ca104506f05db81ef0a0a81fde281c8457ca0541e61280786a0414e44ffc05cc93fa432264fda053903db49f8e4fb827d293e487f620c3005a904a380f000b52030a13e0c5a74078027b613d749e9c4f372790139789e1a4efe277393b406efe379d1f9493ae49d442ee127478b4e80f004e8027369397892f44e4f271e138a411d006052707024a09bf64de426ea937188010454d22a6914502f7607c7173601e949b4e4d940f3f8abe89b0a4d720b4e9358c56124d50269e8945c56a84d2e2689933f0593e152f267693368997e092802948d12c5014280a0494132b0318e4c9d07319322898e64c5c15aa1312456a84c32260f9303097ea4bde25e386ad8976805b625d292e4896f64b6425a492cc856a84b1f258212bc495b44ac315498ab509568094a25508640012944a921ce0129480e604a83253a0c6888d541e700f309298405ac1e70158c1294894a404820edf842b416d840b905d4128fc947e0b52094712780945805b603c012864940c18c71fc982db093e61a5f24f0054bc58c649d124e1126bc93300a7205b6068d49312497a24bd0fe4c92be494c0fc9924f4925c2bdc175f81e680f8e07bc2489923e00f8e48e9246d0d79c5c1c2e0e204a0187c2558204f0728045b8918648b0244e922281ca0486f242e1212414e44094241d009e004f0482b240a11fe43f9e2dbb1bdd84d548a2846aa23f111f4c8f900e040f9a91ee416a41f3523d311e4c8ef8061423b68301c0d4e07bc23ad07cd48e86061f239802e648e2246fa104991b9c173246cc235c91aa85630469708af91a001c54465e23388813c1ca00b52094701e0016a4061f05a90b4e80f001f35035387cd43e6a0fe2232f0e0341fc4464b0d2f918f034be462d23110dfbc8c1e460003c0117c48bb445c322d6116648b0c06a70302915bc8862159f22ae01cc088620c162138829048a9a453a229181e688a281f002282913b8542a44df05d401f1c16d844cc016b112b8897a0ba8225e912b8895c449305d41121088e229c222310b20488a6443c22189107814e4440b05d410ff0744642e3030f84ab087d243d6162483058878e43b421d090e4886fe189921b410d5405ac4342070990c9c8628399319fb852205e0640ae2180829c87ee242ee05b60dbec85c642d8216090ab88536428016248b728159a3047213880aa456a84067046c87e4c3de21f22212f07cd42d3a3d93060b07f78848e135520040f7e856463dfa1ec98457c0f8e2b1805a902d48251c4230210c908180f4a02781efd0f64c7bf43d931eba81ef083de41e0013c0d3707b2641d103de106e8835622970474018140d0a0a7205b60aebc0e60141a0d981067082de0b6c05b602db01 else (if j<31 then 0xea152f030a0185003ac07800f3081850bc50483a030a178541fa60f6d03c003df01eda2d3a05a902d48251c145305a902d4840881f9303cd0187c2ac60a722f030558cbbee48da27a7177902ac64f4e2ef2029c8b0f25dd51e46177080d4e0f9a2edb97680bb225d8605a90e64c0f000f9a295114c9c0d4e06a703cd01e68412640542eb997570ba925d362e9197440b9da5cd22e5d972a09cbc5c912e3f13978b8ce5c542e228dbecb88a0fd303c00187c8c00157d2ad5120ac5d7e07801dff93bf8b8643c660a97955d4b8464160299381a9c0d4e152f013c17050b7fa585f2dbe16fa80c3e5bd70a9796f5cb7885bb115ee03f4c539a12ac0a9781850354620440a440185022dc0fd307b6818500c285b9e05b616e2cb6f85b69163916d48b23e5b3b2d9416c44b6045aef101896b5022dc5ac52c8f8185029105ab62d4d8567cb50040942d3a902b84108345a29db96988b496311d2d2002db0b46201d62d0b054bc29105a072cf616754b37c59ab0a440185041082d4907b681e00b33859452ca296514b28a152f2cc2965c8b2c606a7035396550b2a859540acf8567cb28a592a03cd1647c14e40a721789102509ae458c5158c0298c3e000a720ab1829c890744094204a04478b21858fd2c77163b8b1b62dca1e4616340abbe345a204a068d4b18a58b62c4d836f0354602780a97809e00f00078003c002db00f0058881d7f8187cb0f20b6c2c3514e44b0be0ca603c016140194c2d49065302d480f00584506530b4040f00409f1c5282d4816a455aa2c1b155d416a437c62c13960502ac6580108878df1821ea57ee2bef8ea28220857d0166415ee4af4c57930d5181cc0368e57742a5d15d94ae9c57330d1a95c70ae1a56f62b6f92c7cad9056b52b4f15a1cace8565d2b21158ccac3855fd05a9157b8abbe2d6b030f95730ab7a15c52ad51565cab10554f277f1553c623a49f30ab1955d4aabc554f05a9154e0aa3a55062a7795370a99a54ba0d1a9462c346a549f10498187c0f3410f505b6152402558547d2a350457c0f3410f503c014d600d4e10f52a2b94feca8801fde0fef07f7877fe542d2a0b045b8a7f61563053910460810a2d0103c0120ac649c061f29f414f54a78c37c616dd8ddc0a76e53a429c88e64ca6fc536720b0068d4a6b0534529a294cd8a64e06a70ae294c60a60a52ea09aa81cc0a58031a215848a708173205b6296791450561252c00b4905a48a56a0b6c188e94a882d24515a29478c32416a4128e210c949e0a21c344b29348a028a4a4523f00eb01e00a45852112908947d882c051e328e80de38a35a0a7228b6946786b82518b20b0145e0a2da2e6c28ad1451c101604f4156a0af705d7e079a03e382db083c00730200401f1c40882b18158c054bc25581aa32311144382a5e2b18158c0ac600f78513428 else 0xf1b11cd8686c252caa1b058d80e13bb35fe1af64d76c6ba335c21ad84d4b46a5a35a11a874d40469f335919abf0d5c26ac635579aa30d4d269f3352d1a91c9e9c69f3351a1a874d40466c934f99a740d36269a234c59a5d0d2ba693e34919a410d1ca68d2345d9a2a0b6f8689534411a0e8d0d6685834249a0e8d03e680433f899f68cf8667ac33c899de8cec66744339499c48cd6c66f3336e19b24cd6c66a333480b9b0ccfa29c2333306b240d4e027807281995c8f725327027a199100d4e079a05b61298416d815490f1c04ab004f00c300519008f0cc6261c6330f07e4c16d8660705b60552404f00c300d6484ab03f5a65f4299399774cb940f4f32db99680cb226567095606fa8caec397c32b381a9cca98653503cd07984ca440b6c016b1944c22dc2093030f994000d4e2e993276845b822dc061f039819358a21c05e708b70ac60563004f415d0025289bf664bb3250100208a28649130b5854bcc8fc55ee32378ac60c8b806850fef0ef186bce115f05a918e84251c1aa3013c0187cc0ea644905c505a48c85c4dfb320b9900057b863ed1af386a8cc7bc152f0d6498008330a0a1b03de06d58c79663b831d098e48c6f6636816f4185349ae4135531ac985ac7a60339809470f3acc694632f319018c34812853270474013d0c5fc19480acf8aebc0e6062ef3177985ac91b4061f29ac0558c14e42b18316e01da457b82ebf03cd01e6816a462ba0947054bc04f00614060b187c0608e13550a97823ec2b6406a715ee18b340f341a5f29e30187cc57452a2315398a407de62ebf104981e6856300a7203c0189e4c4d41f0031298824cbe00623c094718894c424620320b0187c0c3b253270fc9987183e4461b72ec88187c0c3e61a00fc98187c0c3e061f07e983f4c0c3e0fd32ae60187cc322116e14e1185e85e24616b1789185700c3e2d6b30a69236891b4613e03c0018500c3e116e07e98187cc2560780308c0d16816a40b5230330187c5e240b5208b702528c212115f053902db02a920a720a978af70c1dc60db306404ab016a40c25052082bf82b8a06a71af38457c14e40b6c0aa490250812860b91e4618298c1263c8c304201e00abbe607530331811cc0680fe2016b18064c0041e472ff397f5075a45fc52fdb17e8cbf2013e109f097d88beea5f62030f97d101cec5f530d2f8697c34be120a07e98187c1fa60fd3030f97d10221e0a721cab0697cbe625f222f87961405e245f0015b597bb481285ede2f65854bc9bf65eb4102207f78bd4a373f0d2f97a180c3e5e7707e99799034be1a5f0d2f8697c6fc85e512cb914438bc8406a70d2f8697c34be1a5f0d2f8697c1eda061403980514c0c280fd307e983f4c04f0061f0a97854bc1eda0fd3030a03db416a4204405b60514c16a45e330a97845b80f004f830a9782d48b4))) else (if j<35 then (if j<33 then 0xc6dac0a97a26591306897044a89a6891284892b448c06f6cb2a86591001ea241511e488d7095606f6d118888b543c3a225824ba88704441a21c110ba884a441986f6d05404008288707f3cb6f8824024d7a20901750881532c890020cb220ba8440321fad0fa887b943cf21e1d0ee0875d43a121cad0e2086ed436721abd0d308698095621a050cdc8653431c218950c1485f742ee023ed0b820c3042d92166d0b106dac42b8a15690a6e59544292214450a0484eb426a212f5093c848b423a211550884842320ce21050c7bc1b0241fca0f99079683b041cea0e0906de8350419ca0c8906061aa3417420b55055e82be415785eec318e82a041469a16104dc6fab4129a0901045a821640ffa07b103b281ca40dda0691032a817a0d1aa058d02a0813d40952044d01e080dd405f202ad0120808140392017d00987eaf3e4aa00f500547fe6400ba0020cb227ff53ff31ff4cff886dac3fda9ef5c3c067eaf3fd11fe4cfef87f6136621fd48fcf47f433f9a1b5dc1ef87f1d3f3d0697cdaee7f062e119f254fdee7ee43e4a9fb44f90c7ebe1fc99fabcfd5e7e980b4e9fa24fcf47e6b079c1f950fc827e2a3f099f800fbc27dce3edb9f690fb1a7d763eb39f540fa6a5c233e8f1f41cf9f07cdd3e651f2ecf97675783e521f254f90c510e3e399e874f8c87a1d3e289e8741ef86d773e1f1f0ac8c960605090c9f040daee7bfd3df30d4ecf7ae7a1d3de21e874f75a6d773dcd1ee2cef547b743dac9ed18f65604913d8c1ec24f5d476683d6b83df03ace7ac00eb39eaa4ebdc7a963d3f9d418ea707a70293c1e97424fe7a4e3d1f9e8b0f43a75383d051d4e0f3e6288f03de0169cf3b0353b3ce29e6b8f32e79783cb09e518f25e79143c7a9e368f18e78ac3c489e1b8f09e78343c0e9e028efde77d03bde9dea8ef1e77783bb29dd38ee767728013c1dc54edf476df0f789db00ed4a76923b3b9d9a0eca25c233b1d1d88cec1875fd3af71d75ceb8875b13ad11d62ceaf0756528871d558ea960e761b741d4e0ea4275063a799b5dce9c074c13a571d25ce90074653a271d0ece85074153a011cfbce7b873c939d51ce4ce6f0735d39a31cc9ce62072f1396f023a0d91672cb395c1b094e54a7292393f9c980e48a722a39079c7d0e3c271be38d59c630e2ea515a38af1c038e28e6ffb3898015e4e232710638759c340e172706d37d59c038dff670a238479c200e01c6f2d37fd9c1b4e0b47047381c1b268dff66f2d361a015e4e0426c3437d5815e4e01c6ffb37f21bf44df746fab37ca1be04dee46f53379e1bcb4de246ef7376e1bb34dd6c6e97373e1b964dc7469f3370b9b810dbd26dac36699b758db766cfd36129b6b0db3a6d8609dd9b5dcdac804e136a49b4e8da4e6d18367e9b388d91604e136699b310d95a070e364d1b22cd8f86c6d362 else (if j<34 then 0xab3b9599eacb0564cab20953ccac485633ab121585aac12341d2afed57c0abc555d50ddc014644f5d0d2faae2d56caab7855b2aa8bd56ac73c930c8aad0d5650ab15557d2985555ce6d7755680df195572aaa65545aa9d154caaa425517aa85153eaa9e6345daa72d5360a99954bd1b5dd52ce6d7754aa02d49528a7f52549b01e01524ea91454828dba13df0a8ee546daa3108c9688833364aa2d4b028a8a25449991f8a920a8805434aa169508ea8345410aa0394fdea7dc53e0a9ea94f2e7a1d53c229dc54ebca747539c045214e3aa706537ba99594dd0a6d5536129a9d4d10a6692474a99594c86a628530a80f6858e4a60652f5a97514b82a5ae52d71192c8c96a59b52cda96312484a57552af2950d4a30a4f952712931d4968a49d523f2916d4880a429520b259401e70a40351f628f75478c651351d9a8e614702a36a51a7a59414660a31d518328bad45a8a2c1515528a4d44e8a259511d2886d4400a1e550df2869d4308a16d50ab2849d4210992d4c8b20abc511ea0f9506f1fa251862a0cb505a2824540f412195031a8130649ca039500f2801d3fc09fc14fd327e1d3ec89f45192727ca93e169ef84f70a7b28ff6a9eb74f502640d3d129e724f2fa45a93c989e354f112783d3bf89de94ee9276ed3b409d814eb52753d3a689bc345eaa74653a149cf74e701b311371c9cc14e4f271fd38b89c411018a702d383c9c0b4dfc26f9537a49bc34dd81fd49373a9b8e4db3a6d3136629b1e4d7da6b7135829aaa4d49a69d134ba9a5d4d1f2689d342099f14cef2670d33489989090ca65c932be99444c96a6459320698e84c6aa62e9313698884c36a6139306698104bf6a5f392f5e978c4bb4a5d292e5e97104b7aa5b592d8696ac4b4ca59f92cc696504b1ca58792c068cd34af6249092ba295c24ad7a56712b0a95724aab9dc552a80952d4a87253bd29a894c13deba52a84a2e94974a42251b528a494334a102503527dc93cf49d624e3526dc934f499c24909263293064975a4b51257a92a22e11a4a2d24e092554921248ad242091fd48f1246dd2338917d48b52455d228091214887243bd21a890b948512421d20e09059481d2408d20108fe947e723eed1f388f8547af23d0cb2188f284784a3bc91dc68ec44758a3a591d068e6c472aa39091c468e0046f0a36f91b3e8d8046b4a352811f605794699a2f5413968d184680a33b919a68cb4464c8c93917aa8c7a46319d7b918888c31460d177dd18068be845eaa2f09174e2ed226fda2e50187e049145bea2d981c088b53442522d10a21c8b2d458b1779115f68ae84568a2af9155e0491454e030c115121bdb0ded80b58e0701bdb45392297d01028a4c451ca2898cb228a17440306f6d00108a001927023ed13e2881544ef22019001089cb2e11a22d5137089a93deb86f6d100 else 0xc7dc6382b1f358f5cc6c4366231e4d8ef0c76163a331cad8e30c7056377126258db6c6c4635883df18d3cc687633831984f612a6566329318cceb44c6206304b17c98bb648e903de317209d00328362d6b16298acec5486294b141989cec4c86258a0abd8934127f32899944d0540c487623a128190540c4615846b1149887ec42c5fb2aba2d88320c16620330f9d8788c3b161cd30e0d86e035e761aeb0d290102b4a4619d9d688eb44c3280248b0c540ff8c302617790e858498437f21c930b608742c04d6162b0ac90480c24c451cb0a7d8520c281607c912b91472c26e21c910dfd84b6c24c4120220901750c108607cb03e581d4c108607cb08d5844cc20f60fe112f581f2c1e53fc9b0739100c8bc260dd9708c2834595460d03063582ec03da530ab057d8298ae8b609cb0499822e6d776084217dc26aa5c236084303e45892c0ea530a80f6981aec0c460569d689812cc07b603010e85809a5b7c601d22ba1804e5de4600a2e0fd8002b83f5ff52ff5d7f802b185fd6afe697f0ebf745fb2aeb2d7e9c8ae85d2a8fca57e5eb93e5f8e2ddd17e0abeee5f67afad17d4abe965f4b2fa1d7ce83edc3ad12c6c17cc2be5201b58bc497c7ebe2c5ef1af8455ea4bdf6457421d757bc6bdd045742f6d57b44bd8b5bcf2de797af0bd615ea52f4dd7a40bd0d5bcf2f3e979c6bccc5e532f2d5794cbc875e362f145786cbc235e082eff577dcbbd739492ef20d80ebbb539492ee99771ebb745daeaed29765672925d882ebe575c4bacb5d5e2ea95751401d65d3bae991745eba553603ae909745eb01e5d0c2e81573e4a5d45ce9ae6f17352813d5cc92e5fd72d8b9555c9f2e4bd7238b90d5c7d11db4bc66b8eb5c6c2e2f5714cb8935c32ae1f170ca7fa25c292dd95707eb8245c06adf116fe475a25bebadf110f0eb7ad3ec6ade796f16b7745bba2dd956ea4b73f29ac2dcb16e32b7025b71adb316d6222b95b492d9fd6cc8b6455b152d84d6bf8b5e101b5ad7496b76b5a05ac6ad5b96abeb54c5a9cac3c56a34b4ff5a742d365698cb4b75a522d22568ccb44f58a2ad0f1684ab41259fbaa24d0010adef59f02cf05675c862559c7acdf166bab3425997874116630b2fd59750124565aeb2b8594eaca385d32b27b59322c9255b3cb232590bac81163dab1d2544999b25637e811358d814d616342b18e40042a414f43ab17358ae2c5156254b11358802c3c5619c13bb585bac271611a7e4158332c13d6080b02d580f04eed5d166d7707be1e8b1600605a757be2bda4facea94557f21bead5f92afb60302abe7d5ef8af6957a913d38ecd0af3f3eb3abc915e1aaefe5775abb510226aeb10302aba795d16ae7857349f2195cb466c9572182edd5c60a9050d64ab8755c0cadef013c2b7515b72ad9e56c7ab600daeead6d56a92b4ecfdeead1c5680)) else (if j<37 then (if j<36 then 0x71f9b9e2dcde6e639f329be30df186f1b378d9be02dee66f1b378d9bda6deb86ed2b6eedbd4add776e6f37379bd1cde6b1bf201a9dbcb0de456f1b378d9bc46de0c6efcb7799bb9eddb86ed2b6eedbb1cdd77400437591ba9add366e8fb74206542dc7e6e78b7379b98edcb06e4ab71f8daeedc676e26370d5b844dc0b6dfa36f85b79cdbbb6dd203d79b7222ed226fdb6df89bf6db4d03fe1944c2432db6f6dae36d35b69ac7cd4157b28a009e8070e6514013d19450db3a6d8f964a9b610daed104236b79b58eda9d6d5a36a745da41c4220c6904f88338354e5bcf1e875b51ca9e65be2369cdb4b0da3d6d153686db408d9ed6ceb366edb348d98d6cbd3657db298d9316c8b3640d9214d8e86c68b62f9b146d8886c2b84865b0f2d8666c2b848659e88d8485f4393e0c22dcd8316330b24758cc2d81e648eb603d923ad7fc6bf4956a8fea4d5623d84adf11af9cd7b76bd035e25aeecd7676baa1b311ae72d7263ffab5c2dade007fc45742ef21608055755de42ef21adbad6ca6b5bb5a71ad12d66e6b29816d8649cd6406b14a9855ac1cbba66afdb5781ab28d5d16add01e000c28d5a36aca1708cb8465fb66abc97790d4b4c1bb0eb3b5589a6f0b2046aa7956a9aa685575102f0c939aa32d5026a73b5351a97ad4aa6a49b0d2956ca885d03c018719a8f8d4656a29350eda850d4156a0134fad8ddcd3d02d77b4ee5a74cb9a90eb3b4e3da6f0d36169a334cbda628d2f969712e6a5a3ea8806440333b65a59e599c695c34a85520ad28a102229631a4f6634a4ef4b4991a492d22e690fb481003ac880668fab4769100cd1c768d634675a31c159f68bbb2ad5a2c8b79e68a6b44f9956ad127688a2ef21a1fad0ee5de408211a1bec315685534331a17ad0aa684db4231a0f2d06636623413da078d029680b2d635a006cff03e1f081119fb2cfc267d5b3e619f0acf6e67abb3d119e52cf166783952e9714cceec676cb3af99d4ece94532b339f54cacce626727b38f19c520e76670b337fd9bd0cdd166df2ad959b4ecd9466baa657d9ac482af66a9b28a0ca26cd3c648eb34b59a2cccff66741fed599a2ccc25a6cb32bcc322c6616330a98559938cc896362331c98ddccc5766221cf719862cc1265fbb2f81977acbaa65cbb2df153cca75e65b0b2d19966ecb1c6586b2bd995b6cac4655aa9959954cca9303c03293994f8ca612740329389914c91d442ea2129946e0a410dab221751688884a26452d3192b5eca28650ab285593f4c9e3264532741057c17bb4157b26f5934cc91d64c7b25e192caa6f715b5b25599286a6562474b24289312c92c648e932299214c8f7647232315915cc8693fda849fcff6a7a4e644ba0abcfea4c8806408b21a42d3ac8524015200f590762517503d3209169b2c6616408a0abd8ffc03da633080f698fde else 0x30105000c34140430d00120c0c1008184090a010c402c0c30081860a1207001008481c280050dcb0a0200140c040814005010008080020d03014b02001828041830a050700100c08481c285100b0c050114080c28303040a011008000c3022c120800141c004820285020307080a14080c1c2000504d12c020708181c08b0144022c000c040c2830203050700144808381c285100b0d010003180c10002440304090a10080c1e2c0050003078b0a1440082c300c04001880a0d05001034180030d05000c0804000c40c050a0c14b00030d0a0e0c340020144100208001014042050a0834281434b02000c0c10080040d0a070c281420d0007051040080c281050d0901021038080c30712020110301c04084100809020b0418080c284810509020b0110082c0430603020504140c0814104020300050414401c2008481060b02050c141c28481050305021204141fc44808045080200120414240c0018045030200120414240c001404500050a0310081800141050900050110140818004f5077a7c2a515e9d246227a6d02db1e99606a77a5c3d2a5e92cc4873d2ebd025e8f6f4647a2abd109e85ef41c7a04bd025e7f4de4579f185a49e798f3bd79c9bce4de74cf39379bc3cd75e67cf327798c3cc15e5ecf2e3530abcb31e57258d079533ca5de510f26d79293c8fde458f219783b3c54de40cf1eb78a9bc751e382f1ae78cfbc631e2eaf16278a9bc4f1c35af12577b7bc449e1fef0ec77b7bc355e184efed7857bc2711688f089783b3c19de0a8f0451cc9bc0c9c35af0174055bc001dfdaefda77dfbbe91df22ef7e77b7bbd51de8aef45779d3bcadde30ef0577773bb3ddd687bd7774cbb9f9dcc6ee4c771abb889dc16edf476eebb6f9db4eed9076c0bb599da9eed34768cbb409d9deecdc7662bb2c9d926ec84031eb93d5d8e2ec5660933b10dd858ec1575ff3af8dd7b0ebc975db3ae8dd720eb9075bebad99d68eeb30758abac19d5e6eae47568baad9d536ea88753aa6355d4bcea4774fd3a8b1d422e9fa74f1ba741d36ae99a74bfba5a1d2a2e93a748dba411d15ee8e974633a2bdd128e87d74333a13dd068e81d740139fadcfa0e7b973d507c01cf26e77c73aeb9d19ce56e70c737ab9b79cd96e6b8734eb9a19cccee64c7316b9859cc06e5e85aafb9715cb4ce58b72ba39575ca7ce51f7286393d5c9c4e4cb725839275c904e4677226390a5c82ce3fb71f0277a5c78ae3a6095638e3dc6f0e36137d59ef5dc69ce333718c07d99c602e2ea7169b8af1c542e28e713db89a1c4aae2427115b8861c40ae1ee70e9b86f1c35ae19a70c3b85d1c2c2e16170a7384ddc240e10d707b3837dc190e0b97055202adc12e06147042381c5c0acc0f97021a06edc058e0156ffd37f8dbf90dfad6fcd2a289bf0edf746fb0b7d39b9bcdf2f1950b) else (if j<38 then 0x71018081c0c14505000312101810081c405000703100c284830500040710040c083041208004820900030c301c0c30307082c30080040b0e020c101c3a2c0850d06070c000820b03040d0200182c140418081c60b06070c340c1c30b00070c14181c080448607030b44301c08405060207011218081c2100b0900103c2c140040304000213440c10080051207000c0c2c08004060402050717441c0030b07000c140c4830e00080c18101c2040b00050c3c081c31004020013441c0830d07050c3c000830b00020c2c080030a02070c1c0020f0b0002101c0820301000c3004002440100090d2c0004310090001103c00180440006010c0c180430d010003112c0400310030100103c04000c40003010c403c2c303424000480c0d09010014041820100040c14000744105100f0b0100031840104831008090c204820307040c1420003100f090001140440002440100030c140a2c0c4100f010003143814182408062c705088b01102414103808062c70d05d1020114403c2c30240004709070810000430d06010c141c08044100f0d4b000318480420d00010c1c080430d0e010c20480430d00070c080c04180050903020100140418080040d030100100c082404005020e0100102c0400301020e0010402c2404005040005011004141c303040100100c10000440f090001103c1004004080305010e140004203060301d108142c140430f09000c0824140040f008b0110180c101408262c70b0601020905183c2404004090302010a142404280040f01000c3404141c40d09000c3c000430700030110340c00044060d8b0001142c08043918b060100143424000440b0d000901141804240040a0105001024000430001080c182030701080c18100b442050e080500103414200040201030510380c2031002010c18200030d01080010080c21008000c04082040603020a1408001e3c0c50304020605141c140030d050200101c281430803050c081c1420404d108021008201430604020e070518202420205080c4008003020103001024040030d0304020014142838004060a07080014280820004020a050010180020201050003143000183016c000610082c10180051009030600140400183030406000214001820500083438003050012011008040c2840d03000c0014480440604d10302143400383020105ac0e001ab02838004cb080a2c0014080414b0005030008052c20b00050201030a0614041028310020b0100031840101430405080414206030204051428102080e040c0804206038b04021440040c08200060208060010280c209030a0c0804280c402010e088b0018080438222c2860206000c10140b440c5000708341c0030304020a100c1028081850e020703103408003050a000c34141c0040601083804209010a0c340400 else 0xc00091414000c10482460e100a1206140c40002440507000306018b1c382c2804185020a0400100c180032c010600100810180040106000c3c180030d0a0600101c043828406070a0c1f4438004d10b07001020180030b00060c40082c06b00c180080e0102ac030018082eb00c180060206030104001808b01004140060701062c0a14081c103804b0007070405012c00180b2c1c0c100400702012c0600140418b0004010403001008281004b000607044b012c00180804280f44206070b050e06144008300c0400101480405000c4010180040406000c080c0418100060f02060301050a048b24082c381c10281870d0406051008340c0414100070302120100142c041800402010a040900182c340c10280008148020103040a05001c082c38001828601000a051008340d2c0050503010a04cb001c403c082c300c0418009020f0600103c08292c0050301d10210142c181c410040a0c081c243060c048b021400241030a06070c0438205000e011000101c30d01000410341004004010e070c201c1030407080c0804002040108000c3820003000e080804380040c0a050c10002040e080c0840100040104000c18100838406004c010e143800205010e0c0815301c000c60d00030c10180f44085cc0305001034040c30d04000c10283831002030c083820300090c28041430702030a101c00081440602070c140024044060708341c0c3020d01000314081c04340c00605040a030714400c002440500070910141820101c50b07030c08181c0c0050d010300100c101c0040c03070c2c0c0030f0608050307181810141c4060400050714141c20f0201000314082c0c004020c4b0708001814241c3048b074c00141c34040c00507014c0003141c00240440307000c2c18040c001c60701030010181f300c0050405074c0014000c20309000c040c0030b0a030c18300e2c0850206010803051800240c1840b0900031030240c004030a0105100c102848405000e091024180830d09000310340c240040a09070c14001c0c241860e03020c152c2024408031209104c1418b008252c7052c070902044b1c1400243840b12030c0810240c0050f8b0100100804200c0050902060010200c001840d0103051034240c0040903000c240c00184090306001034240c180050203000c08180c1c10146020105031008052cb00052c02070010400804140c3861003050c08101428409030a0400144c0c08281410380080a12000210280c100800503040005103c0c10240050409000c180c1008241460b060002090518240c08212c0060a0904020014140824004100509071024084831009050c180c122c08506048b0302152c100030604000c182024b08000c2c1800305020700031418340c07440860d00020c14080030d01020f44301c0040b0c0)))) else (if j<45 then (if j<42 then (if j<40 then 0x60105040c140004281050302060c2c180c082414603021200040518200c240814502120405001408141030304020510b4000c0414500032d01051424140c3020c05041010142030c0805031028b00414406082c0105142c18300c20081470600080502142c0c0830d020a0c000418084050d03010002180c0400b40850d03020c041cb008407012c02113c041430d12090210180c14040850608030105142c180c2408146060d090205143404142840d0a020c3408182840c0203010514b02004144052c020c080e3c3840d05080210241420305080820ac0830201050c402014084050701021000480430807090c20040c14405030809010018081804200050501080010080c280418502004f010806180834280c4120302042b0018140c04ac00505032b010014082c18204082b040c10ac203030208141804ac205062b2c02101802ac082050b00030210081c042041004ab0802140c000830d000203101800081c0420606000307010818281c0004200860c07010208141c04082040106004f0709021c180c04ac08506042b0810180cac1008505062b01081418200c24ac0860a042b0210182420ac0850105020cac20083021208282420d08010c193c041440f12010c00241c3070002041040142c041850405020c40141c1041005090c081820106090c0414243050d0112101434241c40509083404143070003021040201c1042b04020c400c0830c01080c3014241c4060c00030701021d3c044830d0a090c402c1c2004502090834080430d05070c3c240c48040860b01020cac240830b090212100c1024082850d05090c340818300050830141c30805030c141c0c30d020e0c34201c30805082c201c31005070c2024081448f01120c202408308070814001c104d102040c141c1038b02030c340418308d10401102c1404184040a090c080c14041850d030608100c1404184000408102820d06040c3410183d10a040c340c10081854d0306010a1419340c04242860501060f441c38040850201ac0a030518b0180030501001207142c3ab0140050d0a030c2838183010a2c0610142810181c501050a0c201821008060c083004000c505020e07031438b01c0c4070d0100031408300438122c00703050102060e048b2040081c100e2c28700098b0310141038080c50a00020511440c00053408603010600100804180040d06020c383744481c00604000e07102c34081c40b0705001034042830200018d060a18340418004d1010a0e071434081c300070a06101c142830dd1020310402c18000450508030701142c14181c42c000e070314383400044d10502042c12011c1c0428b018501122c00100744140b2cb01c1080201062c001408000418b0286010ad1042c07031c1c0810b3440460207044b2c001834140c480b44043881003 else (if j<41 then 0x20c183010ac0850506032b02142810ad300850c07080110401c04204060c0d0207141c00080c40d030a0c0014241c400010306021434102830e08030c143404003850d040e0c30100c14401080e0c0c2038310020105040e1840140c30b0903051018200c32d080e0c0814b40438505030804340c1440700090810ac0c2030302010610082038004050e090c1c00200440805010e101c200c30201080310340408000c5020d0503103c041c2040700030a0108183c28043840d01050e104008140c4080308203820c0301050e1430200c1440110030510082c240c143860d05030c080410004000b02040814240c081028502040e8f0314084814004020904050a14100c1430c05040c180c24101450f03060c18080c30908030c0c180830002030c081820306038b02100c082430b0c010708142c200430c03080c1830252c20506044b02102c34201c0c50b02030c0c2020b09020c242020b01080c340c1430d08060c3008142040d030e08102c0c18204060c03098b08180c28209000e0c2c240c0040009080c303424000c58f0e090c0c004830003020c2c20282441209080c002024306044b2c0214212c100844f12030c400814042038107100500070414000c101808506000e040214180c2010402100a0410083824001050d05040c08232c2400106020600090804181c203424001060f0a05000806011c14100030205080b0414002024081050003040a02142824084000505040808282030002040c28022c2c100860e040b021000184038043054b010c28240c10081861005040e0203180c1008492c00610040206100008481040d0105041010082020d0504103400081040f0a09071014000c282408101880f02010c200008481050204080848102040c01050410002c081041004020810143c1c0c4050600040e09021c2c10380c0850800120204142440080040a04050210280414100c2c0871001020c24102020d060410001008300020408100834101441002048f0614101820002060410002408181050304060510083010142050d0e03081010001431002010503144014043060304000205183c0c040040f030801103c28043080108303424000450f08090c0c11c4002458f04120dc43c040010571040009100c20043008b010c3c102830b06010c00ac0430b030a0c3c242030b0e010c3cac0432b01080c2c00181c040860710010210401c1004200860f0104001024002b101000410012c0430d0a010c281c24f07040c1c20243010808212c0430f0e010d3c1c2434f07030c1c20043100708011008ac043082b010c0cac2408409120402102c1c0831008010c2804140840a08010e0314b4000414400010205031420b004144000a2c0703140c13c424b4040072d0708092c00011cb000040842c092d08070018b420b0241c00 else 0x382431004020c2c24180840601090c1420101c402050312112c080c305080907101424080c4854b03020c142c24204850503020812091818b0112c0850609034b0214112cb00840c08090c081438244100500010e0418200414310030704104020101c4081007041040200438105080c0704103034201c10505000708010419440008044081006011030081c30c0e010c2034380440b0c0102102c04081c408030201071404142030704080210052c0830500080c40001c30f0701081008180038042060301020400061834180c306040808041820402100608100c1018080050d06090c080004182850d09020a103c00080c4f10006020108183818001020086f1042c021008140420403060001f14f090220201808303040602102c0c180840602080008182041001060813c42010044100b0d04030a18042820405090c241420309050c1800100840600010804141800042040600018f0314240c18306000204102c000e3404146100d000b02041834202430c070d00020318ac00200442b0002031034242030f012b0410ac20043000b0402104008282040102030c1c00053c1050008010c20481032b000801041440002c2004510070402112c08103102b000204141c000d3c0452b004f010314013c0c080450d09040210ac202430d2b030210ac081032b02030c002c20044100a0108102c340c100828605000907101804000c085710e000c1800283710301020004051c0c10001840d03060c0804141040b06080c0804283840201000e1014b01830601030204051808040c100057107000c1038080c4030471060200183418042840306070c001404184062c09040014080c04100052c02040a1007c4b0081050d020105103c040c00400030501061424080c040050f030a0106140c10240040602000c240c201840d030105061408240c18005090201030506182c08240c14502090305101434240c0818603020105100c0824100050201030506140c001830204000610080018302000e0c300c0030c0e02031018000c30c0e0308101c08380040f0302061004080c0040d0003021004080c2840c01020c3c0c1c30803020e10200e30043850702030cac0c08306000704020818403804204010a0e0c00283830b06048c010518080c001c101460904050c041810305000a090114000c101c40e000104100c0400104100b0c0a0907180c28101c4040a0307102c100830804070c18102c0414506090203010518183404102850c05000c10382030a080dc400040c403040a0710000c1c102050205030c18101c1440b0c01000414423c101840b060007048c021c0804ae300050f0400011028001c12300868c0207001030102830c01000410303404001050c030a0c2c04001040304010a103028043040a070c280420c0904021030080430704)) else (if j<43 then 0x4050d001201142e34081c40c09000310c43420101c50003070cc4100026341c60100080c3034c420001c60709088c00143004080c4010a040c200004144020e040010402c2404285060c03048b0218080428200c1460b040a0c0c20041440205090c3c24042840b0108001008140c00043860d03018b0214083420140050c8b02041014044830b0104001004163438400038d0105162c0400305038b010014341404484030a040c0c14083020904034b00180c280830b010a081034242830809040c143e2c0448b02040c2a30041440f8b0108101418062c2050003060402141428203020108040e14400c2804145100203040a14402008144074b000c2c1c04204060005020814140004384100e000c18000c04145010a090c080c04ac0050d0a040c2c282430c09080c30043830b0c020a100c40180840304070c14000c081c10610081201101c0c081040302040c1408ac104070004021034100830302000c140008302050d0100b1031c340814004310d03000401180834040c005310d000304021810000c2440204090c0c0804300020401103400100840d0304310002180c0408004710e010c2818043100a09071014180430d040a091040180431004070810402438310040a0e102c3028241c50801060c1400240c08180470209070c0024081c40204030a10281c1830e04020c381020e0d03021230002430504120c1400481040803040c2c3024084070409440008102450c06010c044820e8c2b001043c40408105f1040801101c1230084f104080213c420100841013718c020407082014302408ac1060509022b0414301808104050c002b01142010ac0440500012b0414300c081041002040c32c4100840102070dc418043070d000103142814043840a0d0307102c0c042841003010a104024101847109000310201c0c31000070310401400043850310010a06142c142438410050001061404180c305001203102c143400043860d010e0cbc480c30b050d0012031814003820240c62b0108204038044048c020e0314480c20c09020c0814001c102460007090c0814001c04246510002010914402c28041850a0d06011020241c3020306010a15c41c140042f03070c001c0c32f07030c0814200410386120408140010484100a090c48102430d02040910240821208081824003020500098b0318001c0c0441007040c1c0c083070908341c2434b010a2c10083088b040c14201c24405080412101420382448b08090c48202430002050703142c0c1c08410010b0210082c1804200c1470906030c08140e2c2450b05020903061818240e2c0858b03020c1824080c1450506038b02142c2004180c508010306101400252c0c5020b05090e1414212c2440205034b0914300024201c0c60c01060c2c10400c2850509020b03010e1c10 else (if j<44 then 0x140430a0201050014040014284020a01051000041430a02050100140814001c402050a07100824143090a082004380040809030100143804112c080060a000501100e2c000440301040b0609001c10002c044069109000114380e2c000450b03040100091a342824000450e0102001014281c204051207001014001c20405120a0710100c18084000806021018200c1008001470804020a051428000c101c146030a00080205181c0c08202850a0207050308001c141c08200051200070203040a1c1428380840a070200101000380840708030a1014081018406000207102018000c074408701020600d10818141800101c2060a0004020708181418000b4420607044f0e101744200c0018040880504020e102820000c1008487020609080514081c00382850e0800020a14081c28380050e080a0200140db000184030401006c06180825b0040018602016c00061400381c082850207030a101c0c2830212070010381c0800402070003101c000c308010e0200140c08202840012070a10381c0008285020e08001008481c380050207000c3804200800502010806101c08183020e08030100061c0804382028502070a0c380c00200828602000105ac06180408140eb018604020e0cb020101c3850a0600030405021c2814181038086020301ac0405000620040ab00c1810147052c0a0e04008b0220081c380040a0302070500180c1c0800402120403070018141c00308120a0c380410480050701020c081c382840a020305070018142028303070a02101c28083021203040a001808132c1c280060702000c1c082430007020e0a140008202840e07000c20480030002070c481c2830801020e00140c08200040e070a0c48202830012040c002820502ac06000301d1234416b00818000c04808040e0710140818002746b07d1050406020009ac2014201028001c3870502060900d1ac1f452c041424081802b09030a00044b0218281400101c386000a04070e14140ab00c180007448d10502ac060300012010482030502040e101410380840a000407021428000c10084860402070c080eb0001448101880302ac060904051c1020483040a000e02140838240c205020e0908031428181c0004142070a050604070818080eb01400041870903ac020501061c1c0438204040a00070814b01c0c2042c0407021014101c08400040a07051410081c14405070a0c280014307000a0105081808002804142060801050a10080c1c28145ac04000a05140810382014502070903080a181028201408505000402071438001028200814703010405020a181020281408506000102070e051c080c1c142850001020712b02800144050107021008141c2840b8c02061008041a30005010a080c34081c1840ecc0500102e34083840d000b0302143408200 else 0x81c240c141060207094b040018181c0030402cb0100140c10201c4090b060403141c122c000458b078d049103010020041c000c407030a01100c00043090012040315301c000c04509010b0004141e3414100c04007048b000710081400480c5022c050e0012031c0024140c402052c080900031c000448305030004090618000c18244052c00090306181420292c24106010003061008240c040018603040906102010140c24001870e0500030214481400202458b0608000503021c08b024200c18603080200100818240c0050001060c0004383090a030510281810240c08147100200070308181420043840902030510080028101850a0203040514240810144040003061028101830509020c180c10140850902060c28240c100018605008b080914140a2c1040508120310100c0024403040a09051418b02808200c24148050001121014b008240c20007050002011008100c14244860407000c382420305000406101420103840100020c0c0400084000107021014001c3050003071018001c3030107021000141c306010a0c10380824401020e0c041038180850600030102121804084830502070c24281c3060105020714180408141c50700020c0848001c40807001210200838004010e000c0804180c0050601000c041c0830700050c08381c001450209000710200c0400085030204000514140c004840e0003010406021c0408004840601040e0214140c08484030402050014381c04180851200070c1804381c0850a080301021218281c00084850a00010212141c082838f0a0700d1021828001c0840200120c08041400285070e000c1c004834b01020710180804300090e0110140a2c044060e01021014000c201c2460e070209122c1004380850a05010c252c080444f0a01050714000c1c2440102090c08240c0004502090405010018001408244020304050001180c04282440305010c28180c00041408705090007101c00140804503040205091420003804408090300011400040c306000201102410003020e000c3800080440805010d2c040800408020e01001414240c20040060e07020110080410380050104090300142838041000082470e0104020014080c0420142460e0102090014180c1024081460e0903010406001c380c041024286010a0906100c1404200024606010405020e18181c001008380414805090008018b031c10140020480c601040b0209140c10082440a0301040b0218143800101c0824705040209102004142440508018b020918180c100824503040509100800242804502010a051134041800400090a011130081400480460800054c0e0118282014000f440474d020500120118100814244020e010405091800080430a4d090007142000141c245070500010214201400044850e09020c00))) else (if j<48 then (if j<46 then 0xc18507030201060018042400300010a0310001028044120900040614380c1404407030a09050418100c04280050807030110281c201410000470a0708040500011c141c200c00046120504091008040c18005030406001039b01800407086c06001404001c15b01860700036c0e05061db01c180048b6c06001021b00c1400074470408050009d16c1c38102014040345b0808016c050003d11c3801b02448141870e00016c0705061c0800100c2858c0102040a0e001c132c040042c05040a0700181c0804141050800051201141c10000814046020807000e1408181d2c100060200cb040a01180848280440a08010e001420041028380060205040e101810200014046d107030406050002010e281420240c281c6050a080301d1021c38000c1c4090e0a071028080010145020509010403001c080004144090302040a05001c140c04102400602010600040a180824180010503010604000a1808240014105020005060414084818062c0010705020e04031404081800141062c090102050e041c1448062c00106050106041028042c08140010700020512011424000c48142808122c90304070500091838000414481860a0902050012041c081814001050e01000cb01020240c000470900041210080c10281400602010005100c1014280050a0201000514080028144d10203040a00051c1930040814001c0c8070206010005031cb0102808140c1c0080ad112040e01001d300048100c042871202090504144808182400141070500120a071408042014280060002090a0114081800144020800010a031838102408040c00702004b09040a1804080c1028480070708050e0114b01008140c281c707090001101c0c10280452c06000501140c08281c140060200050110082428044000e01080304183810081c403040500071438040820005060204001008040030a080e0007140838241014509020e8b040818142048104004c0a0105143804180040e01050d3000480440e010500101400101c0c507010503101c04000c405080703100820140c401000e0c140020380450300070c1c040038406010207101c00043840806010c10480c2840209030a1000100c1c4050702000904031c280c1c30508000703141020141c40008030710200c001c40a06090308071808001c0c407000e0c181c24080c200070a010200101c0c0400403020400101824040040601030200141c0c2030703000c200c1c30209030705001817300c24005020709030004181c08240c1410602090604001408241c0c285010600041008240400100c6020009080314081c200038106060907050302048b201400040c222c247030200120708041c08240c1000502030705001428001c14402070301060018081c0c0400146030400071014100c0804006020904051 else (if j<47 then 0x98b041800142410185058b0409113404281444d0012011018140430200060a0114000810180c505062c001201180c141344b01c28083804aac2c03010a05001c08b0001c0c5022c00010e031ab01c000c40205010003141400092c0418107050703040002cb012014b02000480462c0807050014b01c38004000a06011000280c18045070a040c1c00042810507010a04101424083810186120406000e14081810380050209010403001808180c48122c00700040a091008002818045020700090a0318140004180c52c01060310140008380452c07080e01141c000c08140438705010200060418140004080c181070e8b05010003061c14180408381060a00020306041a2c14181c000408103890009040306162c2000240c0410188000302040614140008480458c2c050e00090a0702038b2c04083828200c147070e010c1024b0380004607060a0110200018102450509030104001206200c041024005030a070500141400201c2450509000110142804081c0c6024b060a01140410b3440c08181c0094d04d102cb00011c08000c181c286d10607040301001d2c3400040c181c288050800094b06041c0c1028081400602514b040301001c0c1c040840306d10102152c0c18042850600070310b00c18040058b02000601141c002818045030a01061018001048405000403071418481c004000a070310b0280c1c40007020110043818281c5050e000607162c340028181c6050100d10207031c14100038045062c01000703181c1020003804605010004122c1820104830708040910142000380450207080a2c01051c0c141c00132c04b08060704000e012c1c14181c0800252c1080607022c0105180c141c1344000438800080e01101c20380440804120310101808384080e010c18083824400020e011008480434f030207000a0e0105241408002418106050300040609182038102440507060102000e042014b0000824381070512070e0904180004481810502000904061420240c1814104870508000601141e2c140c0004187050608120114282000180458b0506080012011c0c2038044050608000e011814b020000438107052c07000e0118b01c201004506080709100c1c2808041460200010a03140c0804180050209070010200c040818006080106001004280c101400600030104056c0a1db01400184090a6c0105001825b008042814007020001066c05180805b00c18001014806026c05000301d120180814002745b070a02050900d16c1c1809b00c14000744802036c000612040520080db01800041470a0201080e001804101808b0380070201064b04001b2c200c10082800702120001100418204800501000a0310b020040c001868b0401006c06180800180440301020600140825b004180068b6c010206001808040 else 0x40500120e1804180834c032b090814281800041c0860305010210b40014080c280470a05000c0818042840306010a10282010143800047037102010500180c0828041450102060c0c04081842d01050c180c041442c090203010a18b000b4180c1404088030601050214100c380840801032c0e1418102804400062d02050118180c0804145000903082c0a011cb020480440a08f1092d01001cb400241c4090471020e01001cb02024b41c0062d0012011024080c04285080005040a01181428241c4030a090510182808200c2414706030402080518100814306030502100820042814506010409020518040810201450203040a090518281404484070600010214180c0804001460602080910242014302010a0c0c0418084050301040a0218b40c101808502070e0005142000041c0824607000301021400280804401020a0c28201014000c041c8030700010214280dc404080060102000c2000241028140c041c905082c030714081c0c30805041210084810307002c0a01021828000c1c18040870a000701080218081c2024402050a0112140814001cb4280424800f1010210141048240852d02120110240c041008486030409060214242048309030e021028382000145064c0a08090302052008b4180440301020710b004380841201020c140428302030105001428141c2440801020710081804142050302010a05140c0820042814601040305020a1828040c14200860503020c0428083070a000510280c081c001460a04000705140848100c1c0028702120304000a181c14000840a0600040305021c28180c10001408707030100021414481c002850a04050007021828081014001c4870603040512021828181000141c60701000a0514281c0c0008146010a0007b10218283800101c0860502030904080a1c0c2004004050102071014ac043030a0102102024100c0400603000102102010240c04286022b0412101c180020245070600080114093c1c244074f060001091808ac48202450906080c193028080c24ac20808000601101828000c1c0862b06040a0008021c101c0832b040a00070818123c28001c4862b060412081428181c1000ac2070e090001100810041440a01020c001c0830902070c2808041440601050c140c04201c50509010010081404200050201120c0814040040301050c2820140840a010805021404081438f010207113414040848f070102101024280440402050a8b01031c0408141040508000704091814001c1024508010504113c181404408040509100c041410402000905041744040c306050001d10418140007440c50904060c04140c3000905041023440c04408050001d104181823440414001070508060001d1031c000414104d1030a011018234404140c60801030a1028101430205060)) else (if j<50 then (if j<49 then 0x1052c08010e0414b01c10084020301056c0618080c05b0001018148056c0306000201b1201418000826c5b070502090600b16c1c15b00c08180006c4802036c090406051c080db00004141870201030006140c1008001850600010210040c280840403020a100c38203070e0200102804081c40807010210200c181040a020603090e081c2819301c0004382080601040010000eac0810502090a0004140004141c44b040700101410081c40501000c0414002040904070810ac10081c40004070810080438002050205010610140c04184080e0203100c20143010e080c2408140c402010308100804383020301080e1420380030600f1010817c404082040302040e081400080dc4205050803071008201dc40c006080a0307102010280c1c5080903010a1438080c10403020a0110081c0c0440907000c280c20308010e0c001c2030a010508102004140040203010005140818042014502080103000a18200c1038001c60103020e10081c140c405090400101824101440302040510240c082820509020400101424081000505040a09100428100840a0204001004100c28403040a0c18001c1008507004f090a04031c1800080c40a00010e021428001048205100a00050204081c0028123c4838609080e0c0c084830906040c100c081440408090510180c2030809030a10192c242040205094b0004180814241c0010600051204100438001040207094b0004181c24081040e07040208141408281041200060204152c00140810505020e041048381008205050402081010241420403044b00021418032c1008503cb040208172c10083090200cb0304081c14032c08241064b0200cb0908181448080038106004b0402101438082440e0304021010082430601020a091408104834b02000410081018305000602041428040c08101860005010e041408140c1040600010e0702041c0c2810040818605084b0409140004380810509030402121404480030502030a04141c001808100c601020e04101408380041204020c1c08001040502120410140038081050208120310182428104050700090a04031c1c140024105050e02031014292c100c506000803102008481040b01020e04140c104824085120e000c1048082441202090c2808101840504020c062c200c4020804050e091808162c202450a010406100c1018082450504120209140018080c40a0204051008240414100060208030405140c041014080060603010402051800101408409030405001424141038b09050410200018100c50512040c101408204010205081028101420405000a041014081038205120100020405081c401410480850e0600040205180848180c040010701000a0410380c0410000860e0305120400061c18140004083860805001204144000140810506 else 0x4201c00184860e01030c040838100c502010e0803141c0c043130600081204181c00140810507000201101c00201408106131000060204181400ac081051000060809041800141c1040e4b00020414ac24081c4010a050207141c1400040c5087100010e1414280c1c40500010e031420141c0c408050e0910140408384050a041203144c140020480c6020512080314104804084070005020314092c001c245058d0a011214bc141c28040c60a05080307141810142038046002f03050e01182000140c1c5024c0307101014001c3850a0203010514282014043850509080c2820140c1c5002f070502011814200130241c64c03070c1cbc1800040c603020e0c10bc28001c3860a000e011004142000381c61200030c48000430a2f050e01140c201c10405080e0409141c242034b1202040914040c104840304050212140c081c30e02010c4810202440308090c1424204840400090c38002430300080910100038244100e070809140c0408144020601051010380c08402050703100814380440a0501020714140004081c505018b020814222c080442c0e030210200408140c5052c0e02031424180408405012c02031218192c0c0840803060c1408240c10186050203121014200c10081860502091208141408382440508004b011416302000380460005070910012c080440a05090710181c2024407000504021414001c202450003070801141408104840205070809140004182040a070604004b081c10141c0840700090c08040c281050601080c000fc4040850e00060102140c040820285030408020a141820243070102001000180408400f10203100bc4053c0c50800f10102091930180c08408000602102018000ec40408701020600b1081818000ac4205b18f0803000607022008241820402000608101c0028100824607080500010418141c1800081060501030c080c002414106b103010c1402c4041050a0500b10104181402c4040c50504090c200c0430a00040210ac2800200450a8f00ab02011828002004406030102001404280c300010a0410081424040c186020901040a140c240818402030806100824040c28503010402061408002410145050001061008280c300090a0310b01c20040c50201060c00101808400060402101c0408244052c07000603021c1408040c185030104090a142008040c0050203010006140c041008285030601000a140c1024081450006010a100004282440001020c1c200c0440702040c141c201800040c7f106004b020418281403c4040c60600f1010314001c2028040c60608f1000103181c20040c407080904101c0018080c5060702031003c404082450007020310101c20244070600040214082024103850301060c08140434c0009020103051c0008141040708010304141c180008) else (if j<51 then 0x810080460a020e4c0304000520281c200c0014047052c01030a00181420102800508040600051428200c1800140470a0300060408051c0804280040501020a00140c1c08044070a02000114281c081400046000207011014481810082460a080500060118280c0818000460a024b0300060408201c380804402070a01000818281d2c08000464b120604020918292c140018040870a2c0300071408181000485040a1202011418101c0c407000903060418193000101c0c60703020904141404080c105020304070014240c101c00507090104000a181c180c1040207050010000c1c144000301071014240c20407000308051418041c00403081207100c1024080450508000a040318240408100c50903080c041024284000e0604102018381040a01060410241004184060001020714041800081c503080e001008481c18005070104000a1408001c042858b0e010c1810043040006011020280c0440802090e1018240c20380460208090e101410180824501050403021438041410240860204090e01162c0c082420046080302040906180c0410284014d0a001029300804400cf0701101b3c1c044050e06080304001c281400081c50e0703010014102808381c0060a080400102820104802b060a0002011028201014005024b070405080a002028001c0440600070110102800307040a00101028381c0050a05080e102810003840a00060e0814281c00200c50a02000710281c00080450a02070001141000281441206080a051428480038205051209080e14482410182050506080004141014280040608050a001428b000382050a052c00080e1828200018105000a07ad081420101744280068f00d10aad1744081c044d10a0007041414134428005d10a0001102814083840a00020710280820001c505081201123400241c40a07040c14281c104040a010c041c280c402050804010e180004141038502050108040e18141c24302030113001408044c004060301130014162c043050200094b0418142000100c1c6020003090504181c10040840406020c1c10180c085000e030102141800052c0850600cb0103021810181c0c085044b08010e142010380440e0700044b02183818081040600050204081808041410203860801040e10281810012c0860e010206041438101c084061000040e02184010081438206020e010c1408380440a02010c04242830104030002142004282440602090c001c040840e070102101420000c101c605082b020414081ec40c0052b03040700140810ac0040203010cac0010084030405080a071824100c1c40503040a06011808100c14241860402011210241c100840401021210001014280c0860e06070010080c1024281c602040509010a180c04141c4030a010502142010240c281c603010a12101 else 0x20901041038101c30a2f010c14200c3af05070c181f3c0440806040c0038101840508000a0304181400280c1050600010c18200004400030604100018100c40206000110140004306000903041418b0000c1050700060c1422c41800508b1060012c40818000c0460604b100096c18081406c41018007b1030601001420040c3080904031004200c309040803100038200c285090403021024040c1040403020c14080c305000406020318142420040c1060005040a10001438084052d0a011028140c0440a0203052c0118b028b4140450a052c011000381c1440007050c2814b40440a2c03050114200c140440a03010cb020280c0450a08030105140c1020144020903081010080c1440a010904051424200c044040a030110280cb0044002c0201102808b40440201080c28b4080440801020c0c04202440209040a0301180820280004503050801100c20280440a0205080301180814000c20046032c0801100c10242040508090c281004140c20605000a0ec40020002b10c1c000ac440a05000710141c0004285020609040a03011c280410240c20603050a060904192c0c10182804606032c000e01183800b01c0c5ac032c0a00162c181038403020609041404080c18105000308050414281420000c18107002c0306011408104818045010a000c080c181c0004602d100030114080c1c1800046020e0600030118b00c0418005030600071000104818402094b040614000c180444b0003010204061c041c0030006040e1038000418100c60203070110081c1800045020607000114081c001804502030700060118041c20001070c0c10183840e0604031008001c0444f0007011014001c20045062c0903000e041c001008241851207030209011a2c181c32c060304122c04183000408051028141800201060206080301001810182000408066c0010200db00018508040005061419b02344140060608d16c05001818234414005080500040614201400184050308000406192c142000101860206080e010018481820100058b0608040014201838040054b0509080004061c142000101856c08060904001a2c1420041019b0008080603010014182003440c046060800d10414201b4400105060700af0114081803440c04604d10806001414134420180068f06d1000114002428180c1062c0a060304140028043080306040e14382820040c50a02030108000e1c0818381c005052c010a0e001828240c100020387060a080403140004180c10505060403101800102842c000603040a18140824104858b0601040200051c08001810242860205090600040a1c000418103850603040e1024281))))))
def g63H8 (j : Nat) : Nat := (if j<12 then (if j<6 then (if j<3 then (if j<1 then 0x84e9c0d4c000189b70000084d789460000000000000000000000000000000000000000000000000000000516b69af40000e614000018017c39a000000000000000000000e2cc00002d016000000000000000000000000000003c519e8220000000000000840a0000000000001a85a000000000000000000000518740000000092aa0000000014adb0000000000000000000000241000000000000078c3d108000000000000000000000000000000000000000d1b3000008bca23d3000070e0ecd300000618300002c99d2a1f000000000000045df0000000000001008c0000000015240ca400000000000000000000000000000000000000000001084600000000000000000000000000000000000000f07c00000000082d0000000000000000000000000000000000000000000000000000000000000000000000000000000000e50dc2287297555c6000000000000000014375b12300000000000000000000039430000000000000000004823000000000000000000000000000000e30383cb000000000e429a078800000ab280730000709c00000000034ad80000000000001142800000000000063ec800000001e508000000000000027510000408f00000000022ba800000001402f0000006b400000000000068838000000000000386b80000e76085388000000000000103f00000cde60000000000000000000000000000000000000000003879c000000000000000000000000000000000000000000e3e30000000000000000000000000000000000000000000000000000000000000000000072ad8000168c400001824c0001e714000000000000000000000000000000000000000896c0000000000000000000e40000000000000000148eb0000000000000000000000000000000000000000000000061e90000000038d2e0000000020f3000000000000058fe00000000000000000000000000000000000000000000000000000001e8b50000791b800000000000000003477c00000000000000000000010100502003016000000230370a0e01000200210002100210001001000400001010000000243112010010000312001102100020002002011a20000000002010102122033101013000020310131003250000044010203001000010001314300010100302230103011030151100211210111100102000041000401031104100100510000040002000030072300110000001612011200042010020210203000107400111002110231521133000110112100020031160000110010000001000020011403230200210100000211100220003025514103030030301000100000012000023133004313010323011000291000000014020001000100210101101101130113010102031020042304101001001501011120050351111025000000 else (if j<2 then 0x40000a54700000000388f600000000000010a3a00006445225f80000000000001010c0001884500000000000000000000000000000000000000000000000000075150000385c4000000000000000002a0d0000000031506a3340000000000000a8c500003ac3e8fea00000000000000000000000000000000000000b1e28000000000000004700000000000000000000000000000000005158400014a820000000000000c44d00000000000000000000000000000185e8000000000000149a20000000000000000000000000000000000000000002c93800000000000000000000000000000000000000e566000000000000000000000140d6000000000000305e469408011911d34f9c00000000000000000000000000000000012a490000000000000815b0000000000000000000000000000000000000078a7800000000e42e00000000000000000000011426000000000000102300000000000001c56600000000418ac000000000000305b0000000000000604a4000000000000000000001ca4100001a2a4000000008109800000001018200000000000000000000000000000187220000000000000000000000000000000000750d80000000000009373800014f46000012d90000000000000a3be0000000000000000000000000000000000488d800000000507e8000000000000000000000000000000000000000000000000000000293e1c98d007f000020a0000000000000000000000000004a5b40000000032b7000000000000000000000000000000d099800000000000000003a05c0000000000006a2900000000000007a0014b7e0000204900000000088840000000000000000000005281c0138278c00000000000012a5100002a8640001e8a0a14a884b111de21cc0000000000000000000006225800000000000000000000000003241800000001e832000000000000046bb00000000000000000000000000000000000000714f40000000000003a96c0000000002b53a4dc000000000000000010da40000a3948000000000000000008bd800000000000000000c95800004477000018cee0000602380001d0988af0e4c50000000016aed00000000000000000000000000878e00000000000034a720000000000002d33a000033488000000000000000000000000000000000000000001ea24f1bf30efc000000000000000014911a170c38c8000000000000456910d1000000000c034800000000264b45590000000000000027e0000000000000000000000000000000000000020f440000000000000000000000000000000001a60d0000000000000000074e648de8000149a90000000000000000000000000000000000a41b000031032e035000001b6800000000238e8000253de00003367800000000000051fa800000000000 else 0x1119a000000000000000000000d1d90000000000000c10100003c812c8f862e28000212720000e09100000000000000000000000001232d54d280000000000000000000010d5e8a8f00003866c00000000807e3862c00000000000031eed5086000000004905400000000000000001d0820000000059a1b0a140000c0da8000000000000000000000000000000000611180000669a0000000021054000000000000000000000000000003c51000000000000000001e6a880748000000000000b16f8000205dc000000000000000000000000000000000000000000000004be8cafb0000000000000819700000a3fb13060000000000000000000001191000004f6c000000000290c00000000000000000000000000000000000000000000005a7f800000000000000000000000000000000020e2200000000000000000000000000000000000000000000003c9dc06a5f2c68000000000000000000000000000000000000000000000000005003a4a860000108980000000000003059000000000688f000059704000022c6000000000000000000000000028b59a13d000000002c0a6000000000000000000000e2f30000000000000000000001d29e00000000000000001203b000000000000000000000000000000000072c78000000000000b17af173c00000000000000000000000000000000038bb600000000000000000000000000000000000000000000001465c0000000000000000000000000521ac00000000f39280000000000001298a0d740000000000000000000000000000000001c9b60000c1d680000000000000000000000001841e00000000000000000b2d38000000000000f3e4000000000000000000000000000000d496000000000000000000000000012b090000000014e75c18800000000000000000000000000000188e7000000000954a0000000000000000000000000195740000896700003820c00000000831180000000121d400000000000000000000012c380000819c000000000000106fd9257800000000e5bb000041cc800000000000030c7c00000000000038afa8c5c00002531800000000000000000000042500000000000000d5a800000365000000000603a000068ab80000000010b04160c000084bb000000000000000000000000000000000000000047750b6000000000000000000000000000000000187d70000000000000c9ae000000000000000003288800000000000000000000000000000000000001853a0000e41fda747c8d141ebc48a0000000000000000000000000000000000597ec00000000000039829d41200000000000014ccc64cd231a00000000000000000000000000000000000000000000000000000000000000009103800000001e3100000000020ab00000000030c0)) else (if j<4 then 0xa8a26e8000001754499f405e74f2800000000000000003965c00000000f341800029528415c0000000000000a872816af89f0000000000000326d40000000000000000000000000000000000000101e4c5088000000000000000059aac00000000000038234000000003499000000000000000000000000000000348ff99c0000167a1326f581d4000000000100a27b6cb8400007038000000000000000000000000000000000020ce4000000000000000000000000000001179251bee4c300000000000000000e08681b2c00000000357e00000000000000000000018948000000000000000000000000000003cafe0000000000000000000000000000000000837d0000593200000000000004834c00000000000000000000000000000000000000000000000000000000000536139740000004fd000000000d4160000723e6249907bc0000000000000cde40000000000001c3d00000000000000000000000000000000000000000000000000000000a2e40000000000000000000002495c0000100d000020acb24bca3771944c00000000000020344000000000000000000000000034e500000000165d3000042bdc000000000000000000000000000000000000000000000052680000000000000000000000000011c4000000000000000000000293ac00000000000000000000001321949bd008000000000000000000000000000000000185100000000000000000000000000000000000000000000000000000000000000000000000006a3780000000060bb0000255ce000000000000014da0000849680000000000000000000000000000000000000000000233000000000000000003412800030dd2227d64ae00000000000000000000000000000000003952800000000f39a000000000000000005220c00000000000000000807c000024618a7c400000000000000000000000000000000000000000000003a0900000000000003248400000000000000000000009860000000000000000000000000000000000448580000000000000000000038870000000000000214c80000c151000000000000000000000000000000b1fe8000000006863000030e9809d325d22058f1b300000458900000000000000000422400002c0380000000028ef0000082ad000000000cf5060c9000071d981517c5f600000000000000000000071354000000000000000000000000000005a31a06e0000000000000000000000000000000000108d700000000000000000000009a2c000000000000000000000048f84fa800000000000000000000000000000000062a7c00004222000000000000067f9e433000019594000000000000203f5c68474d78000000004466a582c1f980e06000000000000000000000d44d8000000004a0500000000087ae0000 else (if j<5 then 0x6a7000000000000000000000050064000000003056800000000000000000000000000000e4db0000000000000000039bbc00000000000000000000060c8000000000000000000000000000001e20435138000000000000621e80001011400000000390c94ab7aacd00000000000000398000062a8c00000000000000000000000000000000000000000000000000094d00000000009a2400da0000e1ac000000000000000000000000000000000000000c6a80000000000000000000000000000000000278f0000095780000000091cb800000000000000000000000000000000000000913c000080de184900000000000002177400000000549a3a01c000000000000000000000000000000000253e6000000000000000000000a4d8800000000000000000000000000000756c00000000002548542000000000000000000000000000000846b10fd000000000000000000000000000000207880000278200000000000000158f284d03098c020000e45d380880000000000000000281d4000000006136251620000d3a2000000000000000000000387de00009353f9dfc00000000304280000000000000000382600000000000000000000000000000000002c03600002375800030c3c226fc1828000191e40000000000000000000000000000014d6400000000000000000a5ae82c7000000000000000000000000008797000000000000000009276000034564000000000000000008a86000000003c55127880000000000001436ce41d800000000682d000000000c5b60000000000000000000007429000000000640f0000000000000069b000018b9000000000000048a458433e62000000894000000000000000000000020f92315000000000a55300003911400000000000050054000000000000000000000a7ed0000000000000000003e2800000000000000000000000000000055980000000080c50000000000001a76d000000000000000000000000000000000000000000000000000000029f4800000000336a91c8400000000642f297c80000491700809a88800000000000000000000000000000000000000000000000000000002216000031ca000000000000000000000000000000000000000000000004276c000000000000000000000000000000000000000000000000002854b491e000000000000000000000000000000000034ff8000000002a0323f08000000000000000000000000000000000000000000000000007ac0b86f20000000000001d28400000000000000000000000000000288fc0000000048ec400000000c1ed320bb132a000000000000000000000000000000000128ad0000000000000886df2ff3280b957400000000000000000e105000000cf00000000000000000000000000000000001 else 0x42000001c9800024cb0e020000000000000125990000000000000c4e60000000000000c26c848a80000000000000000000000000000000000000000000000c0bc80001482000000000000030b920000529faa232cc7000000000000000001038d00004a1180000000010a11aa2000000000000000000000000000000000000001e1bb0000000000000000000000000000000000000000000000000006264c24080000000000000000000000000618c000000000281f318a81c4800000000339700000000000000000000000000000000000000000000000000000000470104f200000000340af604cb06a8000000000443000000000000000000000000000000c319225cd8ca400000000c14d90420000101a40000000000000000000004a9800000000000000000000000000000000003505200000000000000000000000000000000000000830b800000b5f202d000000001cdad67c2000078fc800000000000078425c07a0000b3ae000000000000023f60000000000000000000000000000000000000038e0400000000000000001428f0000000000e960000b3cfe20040000234c0000000000000000000005a4ac0000000000000000000000000000000000000000008398000000000000000000000000000000000000003127c000070078000112c80000000000001d60c000023a80000000000000000000000000000000000000000000000000000000000008716228d00000000067f200000000000000000000000000000000000000000000000000000000000000000000000000002020e0000000000000000000000000000008e77e293000000003d4c20000000000000000101f0244c000000000000000007135281442168000000000000144b203da609a0000000000000000000000ea4600000000283a4000020a4800000000000034e28000292a60000000000000000000000000000000000000000000000000000000b1940000000000000d0f880000000167d300000000000000000000000000000065a000000000000000000000000000000063f300000000202ce000000005a894000000000000115700000000064c7000000000617c904d80003937861c6000022028000000000000607140001aaf3000000000000189c30000000038c040000000000002023800000000000000000000000000000389d40ae9000000000000000000000000000000000073670000000000000023e800000000e43a0000301400000ca53000000000000000000000613580000000000b2487b4000000000000687829466e45600000000000000000916700000000000000000000028c8bc64c11f6000000000033132b4000018c640000000000001c62800000000000000000293b73ff800000000000022b200002439104c0000000000000000000))) else (if j<9 then (if j<7 then 0x605b855fe00000000000000001a2c90000000024893e90000000000000000549000000000000181d000000000000000000e001ca1fa4934e8d44508000000000000082068000351e80000000000002479a000044fc800014fb600000000000000000000000000000344a60000000000000000129a600000000000000000000000000000006aa0000000000000000000000000015fc00000000512dc00000000000000000000000000000022d0000000006245000000001c2c800005190c0000000000000000000000000000000000000000000000000000000446d000000002097400000000688f80b9bc1a923af800000000000000000000000000000a14c800000001a659000000000000000000000000000001092700003001800000000000021f5800006803000000000000000000000000000000000000003188800000000000000000000000000000000000000c3ed00000000000000000b1414039a063400000000209380000000000000000000000000401bfa691900c000000000000000000000000041ae40001c1c30000000000000870000000000000000000000000000000000000000285e00000000000000000000000000a02a80000000000000000000000000e2e19032800000000000000000000000000000000060e75ca66000000000000303660000908f00000000149dd0000000000000000000000000000000000000018454000000000069000000bb4000000000000183ac000000000000242e80000218880000000000000000102a9cd6e00000000000000000e855d0bd80000000000000000000000001c586000000000000000000000000000001e4d7121c800000001c90394580000109f000000000000000000000000000000248ca0000000000001d4a80000000000003412d269d000000000000149b400000000000012ab4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007272c000000000000000010572e177a0ed80001487d4a0f14ec80001c2420000000000003cd860000000050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492ff01d80000653d8000000000000000019c8000000000000000000000000000000000000000000000000000000000000000038f7c0000a8e3000000003c1160000000000001848ae668000000003433200000000000000000000000000000000000000000001d94000000000000000000000c02500000000000000000000000ee74ed60000000000000000000000000000000000000000000000000000000909780001c66e0000c23780000c1dc00000000000000 else (if j<8 then 0xec000000000000310c200005304000000000000054560000000000000000078ff00000000000000000000000000000061fdc000003e3a2598000000000000f110000000000000000000000386560000653d000000001a19f00000000000000000000070eb000004102000000000000000000000000000000204f5153b909c0001a851000000000000000000000516c400000000000000001ccba000000000000000000000000000000000000000000000000000000003b1800000000000000000000009f709ad41a500000126c257b00000000000000000b2624132ccb200000000000000000000000000000000000000000000000000000000a1030000000000000000000000000000000000000000000000084c58a0d40000c4f300000000000016372000000000000000000000000000000000093d9207b80000000000000000000000000000000000000000000000000000000000013cef1b6c000000000000000000000000043be80003c17600000000000000000000000000000000000000153f00000cce8000000000000000000000000079ab40001a2400000000000000000000000933000000000000000000000000000000617500000637700000000210de000000000000000000000000000000000000000000000000000c61a000000003d544000000001993c0000000000000000000000000315d800000000000000000000152aa024d74d0b26e54e9d215600005124c00000000000000000000000009035000000000000000003114800010ad70000000034f0600000000000000001a3e452155aa2b0e12000000000000000000000000000000000000000000000000000000000000000345f800000000000000001814f000000000000000006402d002c00000000b28a800000000000000000007f85a60000521200000000000000000000000001a82000000000000000000000041d2800000000000001540000000002062000000000000000000000083eee3d400000000000000000000000003519800000000000000000000000000000000010959230378dbc000000000000000000000000000000000000000000000000000000000000000000010f260000000049e14000000000000000000001453804c100000000000000000000000000234d0000000000000000000002069c0000000003dc800000001a8bf00000000000000000000000000000000000000000000000000000000000293200000b1b1000000000000000000000000000000000000003139c000083850000000000000000058d2400000000924280000cf1c00000000000000000000000000000247ddead600000000000000000906e0000000000000a2d580000000000000000000018ffc000000000000000000000652780002121e00000000000008058c19a00 else 0x320bc464600000000197649462893800000000141d0a4a633a68000180ce6713000000003866c0000000002ab40000626300000000000000000000059ddb81ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166c70000399940001a200000000000000000000000000000000000000004a15ac81c000000000000000000000f535800000001c68a00000000000002087b4b0000000000000000006a78c00000000000000000c92c0000000071c92d2c32b1530aa80003ca460000000000000000000000000723540000a897820c420d000000000000012b54000000000000000000000000000002aa2400000000920300000000000000000000000000000000001248c0000000000000000000000000045f000000000000000000000000000000e127fa7f6cb420627000000000000127c400000000000000000000000000000000000000000018d1c0000000000000000065320000000000000c2120000000000000000000000000000000000000049b84000124f5000000000000000001141e86980000000000007a31c000000000000797b7907de3330000111ac0000c30bf489800000001464e0000000000000000032a60000000000000000000000402c000000000000000000000a09000000000000000000000030dea00000000000004d5c00000000286d183200000000070fac00000000000000000000109930000000000000e2cc00000000000000000c3ea000000000000084e200001446800000000000000000000060eef09b4028de9491176d0010000044e300000000000000000d350000000000000000006a71c904e0000d1d18000055ea000064c7883340000000052bb80000000025ea440e80000000000000000000000000000040f78000000000000b13d80000000000000000000000000632ac26980000000000000000314f80000ab180000000000000000000000000000000000f28d800000000064800006239400000000000000000110400000000000000000000000007a6e800000000000000000cb180000000000000000000000000000000000000000000000000000000000000000000187c10000306f400000000000000000000000000000000000000000053bf4ac6800000000000038290000000000000000000000000000000000000000000000000000041e00000000000000000000000000000000000000000000000ca8821bf000038e07149169094059800000000000000000000000000000000000000000000000000000029126000000000000000000000000000000000080f700000000395)) else (if j<10 then 0x200009290800028ed80000000000000000000000000000000c79a43f000041a1c000000000000000000000c23271e000001c0d800000000420c00000000000000000000000000000000000000000000000000000000000080ef00000000000000000481740001886800000000289c200007498000000000000020ef81a4800018869051600001511c0000e21e00000000000000000000000000000000000000000018951000000000000000000000000000001e22b000000000000040300000000000001e89200002960800016136909180000553c0000d1348000000000000000000003c3960000000019b35058a0000000070bdc0001c9fc000048d400000000000000a53400000000000000000000108890000000014380000000000000000004abf000060bd000000000000000000000000000000000020121011a000000001c4c4000022dca2bf40000000000000000000004877000000000898e28750000696100000000071f3683d607c000001185186c40000000000000000000000000d1d9ea1f0000000000000798e400000000c5190000000000000000000000000061ea0000000024fe000005073800000000000000006ab18000000000000000000000000000000000000000000000000000000107a0b10d49fd0000000000000000000000000000006873800000000000000001d408000060080000000000000000000002d3d40000c54680000000000000000000028b6b26690000000000000000000003ab9400000000000000000000000000000000010e7a000000000000000000000f5398000000000000824a0000000000000000009e6c000000000000000000000000010aa00000000000000000000000000000054bb00000c0ee000000002a7ac000000003558000000000000004f48000000000731000000000000184370000000000000000000000000000000000832500000000000000000000000000000000000000000000000b0ea8000000000000b29a80000000000000000504ec1390000065710000000000000d52c000000000000074a90000285fa00000000000000000000000a08000000014a4700000000000000000a248e816d4d4c000000000000000000000b1060000186c00000000000000000000000000000000000000000000000000012162e47b9918246c6696b000000000000000000000000008c420000330880000000000000000711900000aaac000000000000000000000000001392604b00000000000000000b27100000000000000000686300000000000004024400000000f380800000001e38f548900000000162cb000078e18000000000000000000000000012a7129bc000000000000308780000a570000000000000000000000000000000a7b3000070a1000000000000000003ca52c127000 else (if j<11 then 0x29a700000000082f0000024b3740320000110aec774000052d480000000000000000000020bb121b8f1ca0000000000000000019213cf800000000031c4000000000a404b181ec5e008ea00000000011b264a70000000000001c46200000000254d3a9a8000000000000000000000000000001ea29a06a00003c4f40000000000001cc60000061c391f800001403f0000000018cd4000000000000000000000000000000000000000000014b8d2e5c92f0000000000000892500000000000000000a45cf83040001e77b60c88970d4f5e86c9000000000000000000000509d4cbee64790000000000000e64400000000395f308db000000000142a0000c13880001438400000000000000001497b000000000000183b400000000000000000d2920000000000000000010d1c00000000151a800014e9e0000b3ba8000343fbea4500006a9dc000000000000000000001222f000000003895a0000b588000000000024b000000000000000000000000000001c35700000000000000000000000002154e00000000000000000000044d9800000000c416f0fa0000011464971000000000000000000000688340000000000007065400000000000000000000000000000482f8000160a90000012940000c7fc00003a4a000000000a28c8000000000000000000000c77a00000000000000001a1500000000000000000000000000000000000000001a7cc9fc00000000000000000000000000000000000000000000000000000000000603c8000000000000000000000000000000000000000000000038e78000000000000000000000ea5f000000000000000000000000000000000063bc8000000000000414480000000000000000000000000000000000000000000000000000002c80be10f22c44a28b09e80000000000000000000000000000000000000001ae00000000066b800000000000000000858bea7ec0baec6a2f28b800000000000070095206050a8000000000000000000000000020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137f800000001440200000000000000000000000000c31e0000000000000000007920000000000000000051ed80000d0880000000000000000000000000000000000000000000000000000000a3a90000000000000000000000d111c2cfe0441051000000000000000000000000000000000000000e5fd0000686e40000000000000000000000000000000000c3ae000000000000141ca0000457080000000000000000000000000c45400000000193b8a4190000000000001c2f9a421000000000000000000000000014059c47d902870de else 0x3c3460000e506000000001aade0000401c40000248bb01e0a0080000a345000039488000000000000000000000000000000000000000000f32e0000091e00000000000000000000000000000000000000000000000000000000000000000000048ca000072a6c0000000090b9800000001a51c000000000000000000000000034101a910000000000000000000000000004278000000000000000000000000000000000000000000000010df200000145c09124e0a00000000000010cc50a4d000000000000000003177800000001250b000000000000000000000000034ec9e2d80000603cc533e000000000000000000000000000000cc20000000007031c0000000000000000000000000000000000000023e9000002ab94eb0000000000000000000000000000000000147080000000000000000072041232c000000000000000000000487b000000000000000000000000030e468908b45b0000000000000d56e00002d42400000000000000000000062f780000000000000000000014fe60000f5100000180e9213e000038930000000000000000000000000000000000000000000406f01d6e077600000000000000000000000000000000000000000000000000062510000000028e4e000000000000347890103d443d036cd27a06e6000042aa80000000000000000000008a9500000a5f000000000000000000000000000000000000000000000000000000000000000059c3213700000000002af8000000000000129b0022e0000a3c8800000000000000000000000000000000000000c97b857100000000142b5607a000000000000000000000000000000000050300000000014064000000000496a000000005059800000000f324d009800000000d12919ac4000086bc00006a6640000000000000000090100000d1108000306ce0000000000000000000000000000000000000040b480000000000000000000000000000000000000315d40000008b0000000000000000001450000000000000703bc0000000000000000000000000000000002947000000000000024c7e00000000000024cbc00000000000000001e1940000418700000000000003164c0000000075050000000000000000000000000000000000000000001049211bde1cfc000061380000000000000000000000000082c7e7b00000000000000000000000000152e80000000000000000008ab000000000000000000000000000000000000004a7180001891bd2f629ff4000000000000281e4000000000000000000001cb0c00003835991e72119000068d0c0000000000000000300220000d40d800000000aa850000421f400000000612b80002817e0000a3c80000000000000000000000000000000000)))) else (if j<18 then (if j<15 then (if j<13 then 0xd588000050d60000000000000000000000000000000000000000000000000000000000000000000060ffecacfa0ae00000000000008209f1cd000000000000000000015800000000b52f0000000000000000061f7800000000f44e8000210bb6237e48380000000000000000729120a760000000000001ccf6000041480000092f34062e47ae107c00000000f30c0000000000000b50d607f80000c1930000701980000000000000000000000000000000000000000000000192aa816a000000000000000000000000000001152600000000000000000000015770000000000000637b00000000000000000000000000000000005a2e0000000000000000038a5e0000716e800000001465300000000006e800000000000000000000061c7000000000000000005aa4000000000921db22f00001807c00000000000000000c265091e800000000000000000000000000000000000001a1c1c36ef9ef80000889000003957d0d0a000000000000000000000000000000000143fac460095e0000000000000000000000e694420ec2740142e89e674e08000000000000000022aa400000000000042444000000000000000038afa000000003197dcb98000000001152c0000e6a300000000000000000000000000000000000000000000001e5d60000000018d040000000000000000000000000000034df60000e4a400000000000001114800000001035100000000000000000000000000000000000000000000000000044d800000000000000000791b000000000000020fc400000000000000000000089d40000000030b3800000000000000001e39100001aba00000000000000000041c40000000000000000000000000000000000000032e20000000000000000000000000000000000223b0000000000000000000000000092787001c0000000000000000000000000000000000c74a47e20000000000000000000000000000012633f280f06d8000000000000000000000000000000000206f1086a4539707f00001a660000000000000044368407000000001a89100000000000000417f33680000000000000000000004f2a00000000000000000000000000000092f00000d06181718000000000000000000000000053aa00000000000000000404d00000000000000a0a10ede000000000000000000000000000000c16800000000000000001eb0300000000000000000000000001c2b2e80d00000000000000000000061138000000000000000000000000000000000000000000000000000000000000000594ac000000000000209e400000000a25880000000000000000000000000000000000000000010431000028cf9c222000000004a75c000165c00000000000001e4e70000000030b0e4a5a0000396e050a00000840f000000000 else (if j<14 then 0x2eb0000797440000000000000000315d80b12000000000000000000000000020fdee47500000000000000000303e800000000000041aa80000000000000000000000c3f4af87143800000001855291b5000008b5a0000e53b4990000000000000000003c918000000000000000000000000000000000000000000608a000000000000000000000000003216d9288000000000000000000000e885000000001142c0000000000000000000000000000000000e0dd00001a3f40000000000001a58c000148950000000004be0000023cf00001878c000000000000000000000a3c20000000008292000000000916e000000000000292fa000033c3485ac000000000000708700000e3820000000000000000052b499afc000000000000000000000000000000000000000000000000000000000000000000000000000000f3418f88e2b41dc00000000000000000000000000458e000062d27a940c6400000000030eac000000000000000000000872f02b1800000000000000003860c000000000000000000000000034868000201d600000000000019166000000000051c000000000000411dc000000005137000008818238900002009c00004b00000000000159200000000000009532000000000000105880000000000000008d49c2000000001d154000000000000249b200000000000018201266c0000000000001282c30fa80002d400000042f08000000000000c1578000000000000000029f8c000000000000000000000000012bf0000015e200000000000000000000032580000000000000000000002c0f0a681640b0155c0000000041f500002c7440000000048c700000000000001854c000047730000107b00000000014b7800000000e73600000000000000000000041d67063b413700fc8000000000000000071e700000071c80d10000000000000000000000000000000000000000001060f000000000000027a60000000000001833b000000000000000000000000000000000000000000000000000d1c5000000001e5420000000000000000061d3895cc000000000000000000000000000000000047920000000001348000000000000000000000000000000000000000000000000001863c03b500006191c00000000000000000000000000000000000000000000006a0af8f70000091450000000000000000000000000000000000000000000000000000000000000000000000000152400000000421d0812e0000000000003898a00000000000000000000000000000000000000911300000000126ed0000000000000000000000000000018189000000000000000000000000020d1104ff000000003063600000000000000000000000000000000000000000000000000168a1000000002812800000000000000001801e00000 else 0x116320000325f00000000000000000000000000000000000000000000000000058687cd68e6d900000000000000000228191cb40000000000000000000000000b286000034dc800000000000000001a9df00005a1908d4200cb000000000000000000000000038dd586f400000000000000000000048bec0001e143000000001552c000000000000000000000000000000000000000000000000000000000000000000000000000000001047a0000b23180000000000000000786580000000000001aae00000000000000000000000000f0a60000000000000000000000000000000000000000000000060b88000000006ad900000000000000000209880000000000000000000000000000000000949400000000000051ae80000000000000000000000000000011ec40000000070682885c94280000b4ea80003cebce94a00007270000016abd13338000000000000000000000000000000000000011585c6c0c582000000000000000000000000000000000000001ccf20000151f000018782000000000000000000000000058a00000000000000312a400000000d2d800000000149f80000000000000000000006857b860800000000000000000000000000000000000000341c01a5800000000000000000000000000000000000000000000000000000000000000000002466a61526498e124088b6000000a580001cb3c00000000000000000000094338888c00000000e04a800000000000044bf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a8c000000000000000000000c96a12df000000000000000000186e49ca000000000000000000000000000003537e4886000040f21403a0000000041109507a000000000000141c20000000000000000000000000315f000004af200000000000010a7d23f4d88c388b200000000027600000000072788000207520000000000000000068e8000000002cc48c43400000aa630085cabc000000000000000000000000010ed4000000000000000000000000000000000000000000000000001495ac0993a068000000000000000000000000000000000344cac1c700000000000000000000000000cc8d83000000000000b9c00000000000000000000000000000000000000000000002d32200000000200b80000000000004117800000000e095800000000000043468000000000000000000000000000000000000000000000001b28000000000000000000000000000000000000038e30626b000000000000000000000323b647c40000b44d000000000000000000000000012a3a312400003490e00004150000000001a1b0000050b00000000000000000000000000000000000000008)) else (if j<16 then 0x2241400016a7900000000000000000000000000000000000000000030a0a0000000062898000000000000000000000294512878000102720000000051c6c0000000000006a0dc00000000f0875863400000000000000000000000000000000000001e63500002042c00000000912f8000000014249000000003c7e000000000000000001022a000061458000002e6000000000000049e10000000000001a84d411380000000000002408800000000000022fc000008838000000003232400000000000001d540000000000000000000000000000020b080001a5f583eea802755bec5aa000051ca8c93200000000620875094678a4160800000000000041a7200a80000000000000000000000000000062793814dc1ab723880001d3bc00000000000000000000000000000000000000043c00000000000000000000000000000000000000000000000e0ba80000000000000000000014158000031b6b2a6a8bd600000000219c70940e9160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068d64000000000000000000000a184000000000000000000000000000001aa78352600000000000000000000000000000000004023c00000000229bb11e000000000000000000000000000000000000000000000000000310f20000000000001546800000000000000000000000000000000000000000000000000000000000000000000000060f2d88440000000000000000385a400003295000000000ca1c74b120125c6d78a9c000000000000000000000000000001a2e891ea800000000a7d1f20d800000d918218d15d11acc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274700000000000000000000000000000000000000000024b000000000000000c06200000000000000000000000007a9f380dc0000000029bdc000169d2000019eb80000000000007aac400000000000038be8000000000000000000001c6c600000000000000000133f800000000000000000000000000000438d0000000000000000000000000000000000000000001a18100000000000000000000000000000000000000000000000000000000000106800000000000000456305926331803fc00000000d166f0c1c0000000032058000000000000000000000000064c60000000000000a247b189fa490000000007440a2b20000108e1000000003ce700000752500000000000000000000000000000000000000000004975000040a04000123e800000000000016157000000000000001ba00000000000000000000049db8000000000000000008e6600000000000000000000000000000000000000132100 else (if j<17 then 0x12929000000001527e89180000000000000000000000000243b2000020c30000213128919a1330204000000000b0a6a27d00000000000000000000000000000000000000000000000000000000661300001a55800000000000000000000000000000594d80001e4d0000000000c1040000e2b1000000001427300000000000000000e13f092340000000000000895554b200000000000000001423a04dec06f80c6e000063b4800000001832724725096587172992a4698000000000000000039814000000000000000000000a22ec51180000000000000000680d800000000000000000000000000000000000000000000000000000000000000000001cf4a00000000000000000000000000000000018a2f72146abe80000e9430000000000000000092350000000000000000021fa800000000000000000000000000000000000000000070340000090900000431dd936ac6c800000000000000000000000000000000000000000000000000026fe147b00f38000006d7000000000000000000000000000000649e00000000000000000000061efc5518ea3700000000000000000000000000000000000000000000000000000000000000000000b293b110502200000455b80003c354000000001168c00000000000070100000000000000000000000000000000000243e400000000513b400000000333258ea800008346000018dd94bff8084000000000000083fe00000000382360000000000000000000000000496f18d8800000000000000000000000000000146b60000000000001cfec000000000000000000000f24c0000000000000132d8000000000000000000003c82620e4b22e80000000000000000000000000000000000016800000000000000000000000000000000000000000084a600000000000000000000000000000000000000000000000000000000000000000000000010e3c000000000000000000000f19e828ac814b2625a427800038741c966000031614000000000000000000000000000000000000000000000000000000180a7000000000000000000000000000000000000000000000000000000000002c82800000000000030b0200000000000000000000000000000000000000b4700000000000000c1580000000000000000030a5800000000212548adc000000000000000000000004553e68913c000000000000000028b940000000000000000000000000121e800000000000000000000000000000000000001820a03a28980000000000000000000000000000000000000000000000001ab1c045944eb2085716974da92970000078300000000000000313478ca80000a1ab000000000000000000000000000000000000e85c102e76253e6096440001c3a40000112180000000000000a6734d3c00 else 0x3506780000000000000000000030364000000000000000000000000000000000000007548800000000000000000000000000000f36e000034fc800000000000000000000000000000000014172000000000000000000000000000000a52c00000000000000000000061b8000000000000000003d2f4e3690000000038e5848730000495c90f53eab9c585000000000000000000000000000000000000000000000000000000000001c6e30000000000000000000000000000000000000000000000063f60000000014290000073fd00000000000000000000000001c3b05028f912a5096000000000000000000000000039fec0000000000000000003b00000000000000000000000000000000000000000000000000000000000048ad800000000000072c2c503800009372800000000a0ca308a0937740280000f0fda227c0001454d0000000029550000000000000000000000a155800000001a8ce000000000cc080000000000002c7b20000000000000000000000000718e8000000000000000000000000024a3800000001079a000061390000000000000000000000000071ad20c940000000000002965588400000115e0000000000000a25080000000000000000000000000a42200000000000000000000048c20000000000000000000000000000000000000000000000000002057b044c0000000000000aa360000000000000000000000000000000000f3308000000c7e51800000000000012aab627b319d5959e000033ad00000000025fc9244d9b140000eb160000001d80000a3410000000000001e018000072c2000000000000000000000000000000000000000000000000000000000000000000003d2ee000000000000000000000d0ff80000025c000073580000000004737000000000000000000000391540000ab070000000000000e24160bff1518d58a00000000000000000000000000000000012941e3a0112e00000250e000000002c4fe0000e2c5800000000000000000000000000000319600000000000000000000000000000000000000310e20000e24e882ac00000000c50e80000000000000000000000000000000000000000000000000000000000000000000000000001c20593c08000000000000304f0000000000151f2f880000000021f8845300000000000000000000018542000073db800000000000053e78000205ae00000000000000001e594a1650000000000000000000000000000000000000000000000080040000000000000747e00000000000003478a8d2288b4000023a100138000000000000000000000000072f38000300b9a778621600000000000000000109780000000070660000000000000832088a9212ba00000000000004d820000000000000000000000000000000000a3b70000000))) else (if j<21 then (if j<19 then 0xd40c00000000799af884c039c00000000007840000357a00000000106730000000030f58000033f2800000000081500000000000000000000079af80000883a00000000000000000000000000000000000000000000000e0b600000000000000000e55d800000000000000000000000016a6290fb000024648039b00000000090732052e570000000000000000000000000000000000050ebd07092757000000000000024010000000000001e39500004a270000000000000000000001e48e0000000000000000000000000201340000c3b9000000001804800007805c0000013f00003a194000000000000000000000000000000000000000000000000000000188530000000000000000000000000000000000a00600000000183ca000000000000000000000000000000e08984c380000000145de000000000000000000015800010c240000000000000530800000000000031302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0b7800029346000000000000315c8c76700004a30800000000000000002c31c84c10000000000000867ac5108000187a2000091930927c0001c9e700000000000000000000000000000081a00000000000000041100000000000000000000019c380000000000000000000000000a49980000000000000000000000000000043ae80000000028a70000304a8000000000000000000001259d00000000000000000824d80003c80868a800000000184ce000000000000000000000000000000000000003586a27c8d0c58000000010a340000000013520000000000000000000000000000000000015e8000000000000029fc000000000000000000000000053a60000000018180e35600000000000000000000000000000000000847c00000000000030cc000000000000000000000146360000000008ee80000f2980000000000000000000000000000000000000000000000000000000000000000000000002cf860000512d00000000000000000000000000000000005248800000000000000db8000000000000000000000a274405ed1bc000000000000000003c5a9006f00000000000000000000000000000000000000000000000000064c6000030fce000000000000000000000000000000000000000000000038f6a000070aea9e2c0000a00a828f00003c7ee80d7000000000000000000000716f400000000000000000000000000000000000000000000000000212a80000410d8000000008690000000000000000000000000000000000000000000000000000137c1ab380000877700000000000000000000072b040000000081d40000000000000000000000000000000000702740000c5f else (if j<20 then 0x52b0f92780000e19d000000000000000000000000000000000000002056800000000503800000c187a4a700000000082dcf33799bb10f5400000000000000000000000006a7b800000000000000000c1780000f49a8000000000000000061f6800000000000000000000000000000216cc000000000000000020624000000000000000000000000000000030a00000000194b687700000000000000000000000000000000000000000000000000000000000000001ce0c0000930ce8908000000000000000000000000000000000000000000018b725400000000000000000000000000e3a080000424a6a9d000048b4400008a74000000000000000000000000000000000032ba00000000029b20000000000000000000000000000000000000000000473e000072198000000000000d3ec0000000000000000009b41c3c343d60000000014ca0000000000000108ec00000000000028ad60000142480000000000004239800000001230c00000000000000000000000000916580540000000000000000000000000000000000c588800000001a78900000000000000000000000000000000000000000000000000000000000000000000c12b00000000000000000000008e92000000000000000008980c514385a8000162150000000000000000000000000000000000f4fd5180e0088a00d00007a92c000169e002fc90b7800000000000009c3400000000000011e35545d01f3b3b0994f0000000000000725a300c2e165c025000000000000000000000000000000b220000030e0e0000000000000000000000000000000cab028e000000000000142a9000000000000000000000000000001485f000020106d0ae0000b2b32167c00000000000000002c33a000081afa90b8000000000000419fad3c40000e179800018f2808d221e90000000000000000061c7c00000000c4b98000000000000000000000000000000000000010d6a0000000000000000000000000000000000000000000000000000000000000000418c000000000000000000368000030eb8930a00000000000000000000000000000000000000000000002486b0798344000003c9d00000000000000000000000000000000001079900000000105860000414e0000000000000000000000000082e90000000028aaa00008313000030d2a000000002827c00000000000000000000000000000000000001e9650000000000000000033688000000000000e35b0000000000000000079eb400000000000000000000000000000000000000000000000000148c200000000000000000000000000000000000000000000000000000002340000000000000000001144849b942ec0000000004a3e0000d37e2028251cc00000000000004685caaf0000116d80000000000000000 else 0x41c9000000000cf5600003096800024e8600000000000000000000000000000000000000000000000000000000000000000001612600000000000000000c543889600001210600000000000000000000000000000000000000000000000000000000000000000000000000002cf480000d15600f4195a249cf62d1000000000000000000000000000000000031ef400000000d4528000081f5ca8e000000000000107bc000000000000000000000000000000000094680000000000000504cea5780000000000000000000000000000000000000044df0000000028c620000c112800000001e5fa424b800034cac00000000000000000000000000000000000000000000000c531241200000000000000000000000000000000000000000000000000000000000201c6c54092a8e24735411a309a32d6a4a8c2c20000000000000000000000000000000001891df0db800000000000000000000000000000746e000000000000000000000000000000000000003d580000000000000000000000000000000000000000000413de088902600000000000000000000000000000000000000000001c8e083f900000000000000000b1990000104d40000000000000000000000000000000000000000000000000000000829d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000717c000000000000000000000000000000a2c500000000000000000000000000000000000000000000000000009f2980be000000004013400000000000000000000000000000000000000000000000000000000000039ab2030000000000000000004e2e0000000000002828a6b1314e68000244e40000000029f24000000000000596d000000000000030744000045a800000000000000596000000003d1b48495000000000000000000000000000001468c00000000000000000000000000000000000000000000001ca56e2e5800000001c813000000001457e00000000000000000000000000000000000000000000000000000000000000014e0800008354800000001019ed32b80000000000006261000000000000000000000000000000000000000000000000000000000000460c000000000000144b60000596680000000000000000000000000d385800038fd7829a00002115c0000000000001956800002699000059d1800016520000000000000000000000000000000000000000000344280000055a8000000000000000000003d1900a75d5808000000000000000000001c35e000000000000000000000000000000000000000000000000000000000000000000000000000032bbc0000245100000000048d20a660000000000000000000007a9540000000000000000000000000)) else (if j<22 then 0x3932c00000000000000000000000000000000000000000000000000000000000000000000a7ee00000000000000000000000000000000000000218a000000000000000000000000000000000000001e14a0000000000000c9bb0000000000000000000000182c000060ed0000000000000000000000000000000000000000000000002ea000000000000000000000780a000008aa1000000001879fe4250000000000001c2e300000000114b800000000000000000000000005057fd0ec00000000000000c7a00000000000000000000000000000000000000000000003c56a000064370000048ce42f1e43fe03ed47ba000000000000000000000000000000000000000000000018ceda5e3d197f901e81be000000000000009560000000000002061c000000000000000006a9700001828c00000000000000000000000000000000000000000000005a4b800000000000000000000000000000000028da60000000000000000066de000000000000000000000000000000000000007266f89f4000000000000089500000000000000000000f400004a5a4000000003009800008adeea6a0000000000000000000000000000000000000000000000000000000000000000000000000000150e0a5480000795b64a04000000000000092740000000000000000000000000000000000a80f000000002c6a400000000620f000000000314b800008f96000000007a37400006b14b086000028406272692f480000000000000000000000000628600000000147c2000000000000391d2aaa4000000000000000000000000000000a13042390000000000000d3ab0000144ec0000956800001915c8481000000000000006df0000000000001444721bf8a8c00000000000000000000000000a1c932164000141a800000000000000000d3c0000000000000011810000211760000000000000000000000000000000000685800000000000000000915500000000000009307000000000000000000000153ee00004190d1d200000000000000000000000000b500800008e1f6231000000003067128c100000000000000000000000000000000000000000000000607f0000000000000000000000000000000000947ca84100000669300000000000000a81806d000000000000000000000000000000000058970000000000000100080000840084cd0000193b40000951f8000009de00000000715b087ce000000000000000000000000000000000000000000000000000a77a0000000000000000000000000000000000000011f400000000084361194400000000823f80000000000000000000000000000000000000000000000000000000000000000000720480001095f000068b964cfa0000000000000000103dc000068e300001a88d000000000 else (if j<23 then 0x8121e82bcc448064d00000000000000000e27c80000000000000000000000000000000000000000000000246c20c34000142080000000000000000000000000000000000c4578000000000000000000000000000000000181ec00000000000000000000000000000000000000000000000000112d800000000000000000000000000000000000000f0b680a7c00000000000029e9c0000000014fb0000000000000000029dc4000000d90000000038cf00000000000003933c66720000000018ff000000000000029028000043290000207f60000a01c0000000010399000000002132e000000000000182f40000e54000001cb6e00000000000000000662c000000000000124b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000051b88000000000000000000000000027f1000061580c834000000000000000000000c2ee3078e41b00000005400001076c0000000000001531047530000000000000000084b7000000000a5c7000000002145a0000000000002c06989be000000000000180bae089000000000250400000000000000000000041ee8000000000000000000001a8bd000000003c172e60900004a3e800000000000000000000123c30000000000001c361d07819da24797e9a7000000000000000000000000028a5061c4000049dc000000000000050d79ca68000000000000000000000000000000c47e0000000000003d19e000000001100c00000000a4a2000000000000000000000000000000b22e00000000000000000000000000000000000a40400000000000000002109ca8260000000000000000000000000000000000000000000000000000043380e4000000000000284ea82fa00000000000000000000000002252c0000aad3e4d5000000000000020d28000000000000000018f9400000000000000000000000000000000000000000000000000000000000000038b6800000000000068648000000003486000000000000000000000000000000000000000000000000000000000000000000000141c00000000000058df0000000000000000004dc40000000000000000065ba000000001c29c00008487223440000000000001256000000000000000000000000000000000000000000000000000000000000539f0000008a64a674471000000000000000000000000002239000000985467e073c00000000000000000000000000000000000000000000000ca3c00000000102fda54100000000000000aeb000000000000000000000089ddc8960000000021fa000000000000000000000000000000702e000000000000000000000000000000000000000000000000000000000000000000000000000000000019f000000000f1cb00000000000000 else 0x7a7b2d20c618a744a7876800000000530a8000000000000944580000000000000000000000000000000003153c00000000c5290000000000000000000001c6e7684700000000290620000000041be90fb967c700000000000000000915c000028cdc00000000000000000000062bc880cc000000000000000000000c0297565800000000000024f4680900000834f0000000000000000000007265000000000000051a3c000107d5853280000000000000000000000000000000000000000000000000000000000162940000000000000662913c380000000000000000000000000000000000000000000000000000000000000000000588b400000000348d0000388b025a6000000001839e823ba3ef80000000000000000000000001c9460000000000000000000000000000000000456e80002947243d862f11a6ac0000000000000000000000000000000002416e0000000000000000146d800000000000000000000000000000000000000128780000e430000000000000000000000000034720c42f000000000000087390000000000000000074ab8000000000000000000000000000000000329b800000000d17380000000000000000000000000000000002185b45b200000000000000000000072bb000000001eaa0000000bfc00000000a55300000000000000000000000001289900000000000000000000000000000000000000000000001a62fa15300000000000000000608d4000000000000113800000000000000000355b524212241000000000000000000000000000000000000000000000000000000000000000000006a3fc0001e2e00000000000001e25d0000000000000000012ab000000000000000000000000000000000000000000000000000229080001a34b00000000000000a0ed5733295c00000000000000002d47a0000717f0000248be00000000000000000000000000000000000000e4198000213580000f4852033bc4700000b13c00001c43a0000f058000000000000000000000000000000c28300000000000000000000000000000010cc000000000000000000000000000000000000000000000000000000000001c1d3b105800000000e210000000000043e000000001293b90c00000051d800004bdc00000000000000001805800000000000000000d3168000000000000000051cac0000000000000000000000000918bd07280000000000000000000000000000040e14000000006240000000000000000007a6600)))))
def g63D9 (j : Nat) : Nat := (if j<7 then (if j<3 then (if j<1 then 0x8053bf99743bf98b43bf58b43bf98743bf99643bf98e43bf98a43bf58a43bf98643bf98243bf19543bfd8943bf18943bf18543bf99443bf19443bf98843bf58843bf98443bf98043bf99352bf98f52bf98752bf98352bf99252bf98e52bf98a52dfd4a52bf98652bf98252bf19152bf18d52bf18552bf18152bf99452bf99052bf98c52dfd4852df54852bf98452bf98052bf99742bf19742bf98f42bf98742bf98342bf99642bf98e42ef10e42bf98a42efd0a42bf98642bf98242bf19542bf18d42bf18542bf18142bf99442bf19442bf99042bf98c42ef90c42ef10c42efd0842ef50842bf98442bf98042bf99732bf19732bf99332bf19332bf98732bf98332bf99632bf99232f710e32bf98a32f7cca32bf98632bf19532bf19132bf18532bf99432bf19432bf99032bf19032bf98c32f7d0c32f710c32f7cc832f74c832bf98432bf98032bf99351bf98f51bf98b51bf58b51bf98351bf99251bf98e51bf98a51bf58a51bf98651bf98251bf19151bf18d51bfd8951bf18951bf18151bf99051bf98c51bf98851bf58851bf98051bf99741bf98f41bf98b41bf58b41bf98341bf99641bf98e41bf98a41bf58a41bf98641bf98241bf19541bf18d41bfd8941bf18941bf18141bf99441bf19441bf98c41bf98841bf58841bf98041bf99731bf99331bf98b31bf58b31fd14731bf98331bf99631bf99231f714e31f710e31bf98a31bf58a31f7cca31bf98631bf19531bf19131bfd8931bf18931bf99431bf19431bf99031bf19031f7d4c31f714c31f7d0c31f710c31bf98831bf58831f7cc831f74c831fdd4431fd14431bf98031bf99721bf99321bf98f21bf98321bf99621bf19621bf99221bf19221bf98e21bf18e21bf98621fdc8621bf98221bf19521bf19121bf18d21bf18121bf99421bf19421bf99021bf19021bf98c21bf18c21bf98421fd88421fd48421bf98021bf99250df15250bf98e50bf98a50bf58a50df14a50bf98650df14650bf99050df95050df15050bf98c50bf98850bf58850df94850df14850bf98450df94450df14450bf99640bf98e40bf98a40bf58a40bf98640ef10640bf99440bf19440bf98c40bf98840bf58840bf98440ef90440ef10440fe14040bf99630bf99230bf98a30bf58a30bf98630f70c630bf19430bf19030f70c430bf99620bf19620bf99220bf19220bf98e20bf18e20bf98620fb88620fb08620bf99420bf19420bf99020bf19020bf98c20bf18c20bf98420fb88420fb08420fe14020fe88020bf99610bf99210bf98e10bf98a10bf58a10bf99410bf19410bf99010bf19010bf98c10bf18c10bfd8810bf98810bf58810bf18810be18154d7d4e53bdd8553bd18553be18152b7d8d42b718d42f3cca32afd9132af19132ddd4651b7d8d51b718d51edd0641b7d8d41b718d41b798f21b758f21 else (if j<2 then 0xff14e40ffd4a40ff94a40ff54a40ff14a40ffcca40ff0ca40ffd4640ff94640ff54640ff14640ffcc640ff0c640ffc8640ff88640ff48640ff08640ffd9440ff99440ff59440ff19440ff95040ff15040ff98c40ff18c40ff94c40ff14c40ff10c40ffd8840ff98840ff58840ff18840ffd4840ff94840ff54840ff14840ffd0840ff10840ffcc840ff0c840ffd8440ff98440ff58440ff18440ffd4440ff94440ff54440ff14440ffd0440ff10440ffcc440ff0c440ffc8440ff88440ff48440ff08440ffd5230ff95230ff55230ff15230ffd4a30ff94a30ff54a30ff14a30ffd0a30ff90a30ff50a30ff10a30ffd4630ff94630ff54630ff14630ffd0630ff90630ff50630ff10630ffc8630ff88630ff48630ff08630ffd5030ff95030ff55030ff15030ffd4830ff94830ff54830ff14830ffd0830ff90830ff50830ff10830ffd4430ff94430ff54430ff14430ffd0430ff90430ff50430ff10430ffc8430ff88430ff48430ff08430ffd9620ff99620ff59620ff19620ffd9220ff99220ff59220ff19220ffd5220ff95220ff55220ff15220ff98e20ff18e20ff94e20ff14e20ff90e20ff10e20ffd4a20ff94a20ff54a20ff14a20ffd0a20ff90a20ff50a20ff10a20ffcca20ff0ca20ffd8620ff98620ff58620ff18620ffd4620ff94620ff54620ff14620ffd0620ff90620ff50620ff10620ffcc620ff0c620ffc8620ff88620ff48620ff08620ffd9420ff99420ff59420ff19420ffd9020ff99020ff59020ff19020ffd5020ff95020ff55020ff15020ff98c20ff18c20ff94c20ff14c20ff90c20ff10c20ffd4820ff94820ff54820ff14820ffd0820ff90820ff50820ff10820ffcc820ff0c820ffd8420ff98420ff58420ff18420ffd4420ff94420ff54420ff14420ffd0420ff90420ff50420ff10420ffcc420ff0c420ffc8420ff88420ff48420ff08420ffd5210ff95210ff55210ff15210ff94e10ff14e10ff90e10ff10e10ffd4a10ff94a10ff54a10ff14a10ffd0a10ff90a10ff50a10ff10a10ffcca10ff0ca10ffd9410ff99410ff59410ff19410ffd9010ff99010ff59010ff19010ffd5010ff95010ff55010ff15010ff98c10ff18c10ff94c10ff14c10ff90c10ff10c10ffd8810ff98810ff58810ff18810ffd4810ff94810ff54810ff14810ffd0810ff90810ff50810ff10810ffcc810ff0c810ff94410ff14410ff90410ff10410ff0c410ff88410ff08410bf98f54bf98b54bf58b54bf98754bf98354bf99254bf98e54bf98a54bf58a54bf98654bf98254bf18d54bfd8954bf18954bf18554bf18154bf98c54bf98854bf58854bf98454bf98054bf99353bf98b53bf58b53bf98753bf99253bf98e53bf98a53bf58a53bf98653bf98253bf19153bfd8953bf18953bf18553bf99053bf98853bf58853bf98453bf9 else 0xc941ffd9441ff99441ff59441ff19441ff95041ff15041ffd8c41ff98c41ff58c41ff18c41ffd4c41ff94c41ff54c41ff14c41ffd0c41ff10c41ffd8841ff98841ff58841ff18841ffd4841ff94841ff54841ff14841ffd0841ff10841ffcc841ff8c841ff4c841ff0c841ff94441ff14441ff98041ff18041ffd5331ff95331ff55331ff15331ffd4b31ff94b31ff54b31ff14b31ffd0b31ff90b31ff50b31ff10b31ffd5231ff95231ff55231ff15231ffd4a31ff94a31ff54a31ff14a31ffd0a31ff90a31ff50a31ff10a31ff94631ff14631ff90631ff10631ffd5131ff95131ff55131ff15131ffd4931ff94931ff54931ff14931ffd0931ff90931ff50931ff10931ff99431ff59431ff99031ff59031ffd5031ff95031ff55031ff15031ff98831ff58831ffd4831ff94831ff54831ff14831ffd0831ff90831ff50831ff10831ff94431ff14431ff90431ff10431ff98031ffd5321ff95321ff55321ff15321ffd4f21ff94f21ff54f21ff14f21ffd0f21ff90f21ff50f21ff10f21ffd4b21ff94b21ff54b21ff14b21ffd0b21ff90b21ff50b21ff10b21ffccb21ff8cb21ff4cb21ff0cb21ffd9621ff99621ff59621ff19621ffd9221ff99221ff59221ff19221ffd5221ff95221ff55221ff15221ffd8e21ff98e21ff58e21ff18e21ffd4e21ff94e21ff54e21ff14e21ffd0e21ff90e21ff50e21ff10e21ffd4a21ff94a21ff54a21ff14a21ffd0a21ff90a21ff50a21ff10a21ffcca21ff8ca21ff4ca21ff0ca21ff94621ff14621ff90621ff10621ff8c621ff0c621ff98221ff18221ffd5121ff95121ff55121ff15121ffd4d21ff94d21ff54d21ff14d21ffd0d21ff90d21ff50d21ff10d21ffd4921ff94921ff54921ff14921ffd0921ff90921ff50921ff10921ffcc921ff8c921ff4c921ff0c921ffd9421ff99421ff59421ff19421ffd9021ff99021ff59021ff19021ffd5021ff95021ff55021ff15021ffd8c21ff98c21ff58c21ff18c21ffd4c21ff94c21ff54c21ff14c21ffd0c21ff90c21ff50c21ff10c21ffd4821ff94821ff54821ff14821ffd0821ff90821ff50821ff10821ffcc821ff8c821ff4c821ff0c821ff94421ff14421ff90421ff10421ff8c421ff0c421ff88421ff98021ff18021ff90e50ff10e50ffd0a50ff90a50ff50a50ff10a50ffcca50ff0ca50ffd0650ff90650ff50650ff10650ffcc650ff0c650ffc8650ff88650ff48650ff08650ffd9050ff99050ff59050ff19050ffd5050ff15050ff98c50ff18c50ff14c50ff90c50ff10c50ffd8850ff98850ff58850ff18850ffd4850ff14850ffd0850ff90850ff50850ff10850ffcc850ff0c850ffd8450ff98450ff58450ff18450ffd4450ff14450ffd0450ff90450ff50450ff10450ffcc450ff0c450ffc8450ff88450ff48450ff08450ff94e4)) else (if j<5 then (if j<4 then 0x52ff18f52ffd4f52ff14f52ffd0f52ff90f52ff50f52ff10f52ffd8752ff98752ff58752ff18752ff98352ff18352ffd0e52ff90e52ff50e52ff10e52ffd0d52ff90d52ff50d52ff10d52ffd9052ff99052ff59052ff19052ffd5052ff15052ffd8c52ff98c52ff58c52ff18c52ffd4c52ff14c52ffd0c52ff90c52ff50c52ff10c52ffd4852ffd8452ff98452ff58452ff18452ff98052ff18052ffd9742ff99742ff59742ff19742ff95342ff15342ffd8f42ff98f42ff58f42ff18f42ffd4f42ff94f42ff54f42ff14f42ffd0f42ff10f42ffd4b42ff94b42ff54b42ff14b42ffd8742ff98742ff58742ff18742ff98342ff18342ffd4e42ff94e42ff54e42ff14e42ffd4a42ff94a42ff54a42ff14a42ffd4d42ff94d42ff54d42ff14d42ffd4942ff94942ff54942ff14942ffd9442ff99442ff59442ff19442ff95042ff15042ffd8c42ff98c42ff58c42ff18c42ffd4c42ff94c42ff54c42ff14c42ffd0c42ff10c42ffd4842ff94842ff54842ff14842ffd0842ffd8442ff98442ff58442ff18442ff98042ff18042ff99732ff59732ff99332ff59332ffd5332ff95332ff55332ff15332ffd4b32ff94b32ff54b32ff14b32ffd0b32ff90b32ff50b32ff10b32ff98732ff58732ff98332ffd5232ff95232ff55232ff15232ffd4a32ff94a32ff54a32ff14a32ffd0a32ff90a32ff50a32ff10a32ffd5132ff95132ff55132ff15132ffd4932ff94932ff54932ff14932ffd0932ff90932ff50932ff10932ff99432ff59432ff99032ff59032ffd5032ff95032ff55032ff15032ffd4832ff94832ff54832ff14832ffd0832ff90832ff50832ff10832ff98432ff58432ff98032ffd5351ff15351ffd4f51ff14f51ffd0f51ff90f51ff50f51ff10f51ffd4b51ff14b51ffd0b51ff90b51ff50b51ff10b51ffccb51ff8cb51ff4cb51ff0cb51ffd0e51ff90e51ff50e51ff10e51ffd0a51ff90a51ff50a51ff10a51ffcca51ff8ca51ff4ca51ff0ca51ffd0d51ff90d51ff50d51ff10d51ffd0951ff90951ff50951ff10951ffcc951ff8c951ff4c951ff0c951ffd9051ff99051ff59051ff19051ffd5051ff15051ffd8c51ff98c51ff58c51ff18c51ffd4c51ff14c51ffd0c51ff90c51ff50c51ff10c51ffd8851ff98851ff58851ff18851ffd4851ff14851ffd0851ff90851ff50851ff10851ffcc851ff8c851ff4c851ff0c851ff98051ff18051ff95341ff15341ffd4f41ff94f41ff54f41ff14f41ffd0f41ff10f41ffd4b41ff94b41ff54b41ff14b41ffd0b41ff10b41ffccb41ff8cb41ff4cb41ff0cb41ffd4e41ff94e41ff54e41ff14e41ffd4a41ff94a41ff54a41ff14a41ffcca41ff8ca41ff4ca41ff0ca41ff94641ff14641ffd4d41ff94d41ff54d41ff14d41ffd4941ff94941ff54941ff14941ffcc941ff8c941ff4c941ff else 0xcdc5cdc5cb35c985c6f5c3f5c165bdf5baf5baf5b7f5b4f5b2d5b2d5af65acd5a8f5a665a3d5a1b59eb59c2599259625932590258d958b058805849582757f757c7579e576e573756f956c9568b5654560f55e655a8557f554f551f54d3549c5457542753f753c053825359530d52cf5298525a521551d051845146510850ed50cb50a25079505750354fe3500c4fe34f9e4f6e4f374f074ed74e994e5b4e1d4dd84daf4d864d5d4d344d044cbf4c7a4c4a4c054bc74b744b284adc4a904a604a374a0049bb496f492a48e548ae48693238482b47ed47a8476a472c46e746b74679464245fd45c6458f4551450c44c74482444443f143c143914353431c42de126f42a04262422441fb41d241a20ae94179413b40fd40b8406c40353ff73fc03f7b3f443f0d3ed63e983e5a3e233df33dca3d9a3d713d483d0a3cd33c8e3c503c193be23ba43b5f3b1a3ace3a903a4b3a0d376a39d639913953390e38d038993854380837b5378c376a372536d936943656361835d3358e3550351934f034ab3482344b340633c133833345330732b43276323831ec31c331933171314f310a30be3080303b2fef2fb82f6c2f352ef02eb22e822e442e1b2d6f2ddd2da62d6f2d2a2ce52c992c622c1d2bf42bbd2b862b642b262aef2ab82a8125412a4a2a1329d52990294b290628cf28982861281c27d727922754270f26c32677263925f425bd25862541250a24c524872450241223d423962358231a22e322a52267222221e421ad2168212320e52099205b20241fe61faf1f7f1f4f1f0a1ed31e8e1e5e1e201de21db21d7b1d521d291cf91cd01c991c621c321bfb1bc41b861b4f1b181ad31a9c1a6c1a431a1319e319b3196e192918e41898185a182317de17a71769173216ed16bd167f1648160a15d315951550151914db149d1458141a13e313ba138a133e12f212b4126f122311de11ae11701140111010e010a9106b102d0fef0fbf0f880f4a0f1a0ee30e9e0e670e220ddd0d980d610d230cec0cae0c700c320bf40bc40b9b0b6b0b3b0b120ae90ab90a900a6e0a3009f209c9097d093f090108bc0877082b07df07b60786073a06f506b70672062d05e805aa05880558052f050604c8048a0453040e03d003990362032b02ed02af0271023301ee01b0016b0157014300a90143012f00ec0114010000ec00df00c400a90087006c0051002f00140000ffd8c54ff98c54ff58c54ff18c54ffd8854ff98854ff58854ff18854ffd8454ff98454ff58454ff18454ff98054ff18054ffd5353ff15353ff99053ff59053ffd5053ff15053ff98853ff58853ff98453ff58453ff98053ff95343ff15343ff99443ff59443ff95043ff15043ff98843ff58843ff98443ff58443ff98043ffd9352ff99352ff59352ff19352ffd5352ff15352ffd8f52ff98f52ff58f) else (if j<6 then 0x141c0fcc0c5c080c02dbfefbfb1bf88bf43bf1abef1becfbea6be6fbe3fbe01bdc3bd70bd24bcdfbca1bc55bc10bbeebbccbb95bb5ebb2ebb05bad5919fbaa5ba6eba3eba07b9d7b9a0b977b94eb909b8e7b8beb879b850b819b5ecb7dbb7a4b76db721b6eab6acb683b645b615b5ecb5bcb593b563b53ab50ab4e877e2b4b8b481b4439ddbb40cb3dcb3bab398b36fb34db316b2d8b2afb286b264b234b204b1dbb1b2b189b152b122b0f9b0d0b0aeb085b04eb01eafd2af9baf64af2daef6aeb8ae81ae51ae21adeaadc1ada6ad76ad46ad0facedacc4ac8dac5dac26abefabb8ab81ab3cab1aaae3aabaaa75aa5aaa23aa01a9c3a73ea71ca993a963a933a8e7a8a2a86ba83b6ea3a80ba7dba7b96de3a790a759a73ea71ca6e5a6c3a67ea639a602a5cba586a53aa4eea4b0a480a457a419a3d4a396a351a31aa2dca2aca267a229a1e4a1a6a16fa13fa10fa0dfa0a8a07fa048a0189ff69fc69fa49f749ddb9f289f0d9ee49ec29ea09e859e5c9e419e1f9df69ddb9dab9d7b9d449d149ccf9ca69c7d9c469c0f9be69ba19b559b109ad29a8d9a5d9a2699e899a3996c992e98f098ab98829844980697c89783973e970796c2968b965b961695d195a89555952594ee94b094809449940b93c6938f935f551f930c92d59282923d921491d6919f916f913890f390a7907790328ff48fbd8f788f488f0a8ebe8e798e498dfd8dcd8d6e8db28d908d6e8d0f8d538d318d0f8cd88ca18c6a8c338c1189138be18bb18b7a8b588b2f8b068ac88aa68a848a4689b78a1689fb89cb89b78987896c893c891388ea88c18891886f8838880f87df87b6877887568734871986e986b286898652861485e485b4857d854d850f84d884a88478843383fc83b0836b833b831282db828f826d823d820681cf81988153811580c980a78070803280097fd27fa27f4f7f0a7eb77e6b7e1f7dda7daa7d7a7d357d0c7cce7c9e7c597c0d7bc87b7c7b3e7af97ab47a617a1c79d079a07962792b790278d2789b7864783b780b77e277b277897759772276f276a67676763f761675ed75bd759b756b752d750b74db74a4746d742f741b73f973d073ae73697339730272d972be72957250721971f0605871c771a57167713770f970d07099706270246fe66fbd6f786f336f036ed36ea36e7a6e3c6e0c6de36c4d6d9e6d606d306ceb6cb46c766c4d6c4d6c166be66baf6b7f6b5d6b266ad36a8e6a5e6a2769f067c469c769976967693e68f268c268926869681d67f467c4670b6794676b6734670b66db66b26674664b661b65e465c2659965706540651064e064be6479642d63fd63b163886366632f62f162c8628a6253622a61f361bc619a6163613360fc60cc60aa607a605860285fff5fcf5f8a5f4c5f1c5eec5ea75e775e325e025dd25da95d725d425d275d055 else 0x51858f1a168800c3901e2c20a194408e2478d1808210163901e2c689194408e2480f1634602a204712405851a2288c003891e1688c103800e3480f162a8830e4101e2e651140c71e1c683084010b206101e2c689a2048184078d9744107206101a168cb001c8a23c28c0e00618157d10628c1a2e6000630f18245031630f1ab018b1478c1a0458a3c60d042458c30685002c51e1400b1078c042c406004081e3410b083801020290041058a486901e2c606a2003944288f1630006044101e2c6aca20c9114480f16340020e0c91e3040d0e088041648f182068216109002050f0a4060da20a5800e50f0544280147d1041438018689203c58c001a8812a889203c58c00180923080f16341d102410a22478b1a003832478c103448208405923c10c1034580024091e4058c1b44280207d10a0041e257d10a046123458002287002c1011480b183c35100148202c68f07444052060d0a082101639016306821f440852480b18347d1041481a4058ca21800f4480b18140061c80b1ab2883143d1202d60d0a001902860d0a088041640c1a085840a008114480b18341050040f202c60d134408a2479018365d104288a24058c1a240050248d1810d161311a110e2303202c2182c2160f11e3431e345864388f1a2711e3031e305864388f18210e23c31e2c2ef8ae8acef61ef38ef24ef02eed9eebeee95ee7aee58ee2fee0dede4edb4ed84d57eed62ed32ed02ece7ecc5ec9cec73ec51ec1aebdceba5eb6eeb22eae4eaa6ea6fea38e9fae9cae9a8e97fe956e93be919e8f7e8cee8ace047e88ae85ae82a6e0ce808e7e6e7a1e778de6fe756e734e719e6f7e6c7e69ee667e629e5f9e5c9e592e554e4cbe524e4ede4cbe4a2e480e45ee427e3e9e3c0e382e352e30de2d6e29fe25ae238e21de1ede1b6e194e172e150e127e10ce0eae0cfdfb7e0ade08be069e047e01edfd98b58dfb7df8edf50df20defedee3debade8ade2bde6fde4dde2bde10ddf5ddc5dd8edd57dd2edd05dcd5dc9edc6edc30ab81dbf9dbc2db99db77db40db10dae7dab7da80da57da27d9fed9ced997d960d930d8f2d8b4d876d846d808d7cad7a1d771d73ad70ad6e8d6cdd696d65fd63dd60dd5e4d5c2d5a0d57ed55cd51ed4eed4c5d480d449d42ed3fed3ced390d36ed337d300d2d7d2aed28cd263d22cd1fcd1da89b7d1a3d0ffd165d14ad11ad0ffd0c1d091d053d01ccfd0cf99cf70aa01cf32cf09ced9cea9ce79ce42ce12cde2cdb9cd82cd44cd0dccddccc2cc8bcc62cc2bcc02cbd2cba9cb72cb42cb0bcadbcaa4ca6dca28c9f1c9c8c991c961c915c8e5c8bcc877c839c7fbc7bdc77fc74fc718c6d3c6aac673c651c60cc5e3c5a5c567c530c4f9c4d7c4aec470c44ec41ec3fcc3c58b58c395c365c335c30c9ddbc2eac2b3c291c26fc246c21dc1edc1b6c17fc))) else (if j<11 then (if j<9 then (if j<8 then 0x3031e30682022c9200c78c1a0808b2080c060808b187821834410022c82024101162901e30689140c5904060f1ab018b1c80f18342821638b1e30681212c50424782162060714048121c78c1a2009016382143c58d04380901c78c1034482201059240608022c50e2060b040480e1c41016089041c802022c41e30682202c2882080f18343801639016378881e0c71808586083c80e4058ce3347821c831182c7860039018045831a105103048b060840d144090e4078c1648681144901e3048b043408a2480c1a2c7800c390163188d0a007024058d1c3c20e08609061388f1a409e240609163c6820248720305921e3410124831183558f14008064388f1a2d60e004f11e3068216203002050121c460f163448700510163078de2080103c69016302b10c00920005cc1e2818e3410b1c107901c39018345921e080924058de3307821c831163454c1e3801240681161860a0840d161010518407124068b9e309012080f163788c04048202c68ce23c403208051ac558c0e008201800b1e305042068209c478c203900e3458f18080904068b243c6020241062286ab1e1c6002480f182c68a0620820285cc0a0c30e3c60d062c10508409024068f163038910490163478ce2084103c61016146801cc44141861016007840a40d064058f08147181c68b203c0852060d202c7820a38d16007860830c1a3c50016310041860d062440b2480c1ab018216390041868f062440b2480f580c10b188021e30688022c8203c10c1a2440b2080f042440b1860d04107901638c120c78b14688063c58a30682123c58c3068f022c51630690962820e2c60804105101c690173c7041858d0608284203901e3428a082c71e2058d04105102080f18144041638f103058208407161c60d1e425820248b1e3069096087103c58208406203c2821628b1a08786083051e2c686083101834280163092030680163c30124390182068b1e38093c460d042c9041e409244060d622958f0e00a1a4060f16b45062080c0a2d6820c38f184068b593c7032482c1a2c2820638f18345820a108102c60d04142101c390183410b1e140921f88f044808c3c80b183588500410183458f0c007202c60de2207832060d04ac20f20390183558a1ec40102880f182c686020892030585142438e4078d1630701044109e3448b0a1c1903c60d1614112084090e2c60d04140902080c1a2c7820a387043c281143f1243c10118780202c60d0a1d882285101e2c1841b440862850c161288d023881e0860d062480816489203c58c14368810c5101e2c60d054408626889152c6871880b18146d100188a23c58d00146203c5aca20c6174560d00386163470a594430e3c6080c082101640d203c58c13440903480f192e6d104412a32c6800e31216345510c1c71a4058c15442802058fa234 else 0x42c40514310580840b0032c0604110102c010b0483200840b144000828385042d610400041439605042c914b0105002ac0a4838a165ac0a0850a296070a00558000cb04286141560308349070048a16b018d032c100242ac004838a1a88114b02800e08713445040a004125840f1614504a2003cb04b0b254408a58002cf0e38a20b00041408292102ca20b00040428385102ca1e3688a0a0061b445000a28f1604500581471e3018a1d4402c0a490581010f100050b0a50f98b2682a2280052412c023c551001c2923f8cd04186101c9101e3448b181c1924028d162060a064101e2c50c0ec4190407841a2858c021891e245821c20690203901e3058d24048203c58c13c4682024901730685003101e2d8cc1a380103c4ab04306901c3901e2458c1a080924078b18349011c808163428c003901eac68762300103c60d062c106024090e407811630692084901e2c08c1bc4104248011630685141081c306901e2c0010cc42164078d061058c4078c1a0458c4078c1a2410416410183428a082c7063c5881a400862078c202c38d041881e305821a4008620602202c00d101881e306801628f063408b1478c043408b18605003458a2c78d06425881240f183480b0e081902c78c1a2484b040c9162460d102884b040ca203c609140c58e4030f1a0c488164101e30688022c7202078c1a24104164901834288082c71e2c50c200470e3c684184010b1c78d024258c040c81e3480b04303832028d212c6020638f1a303801630f143008b1478d043008b1878d180458a34288182c5163c683212c5042078b040c20a2038b0e3c60d212c1012460f163484c960881834110161440e4078d983800b1c6101e345ac1c2481e3040d16083012048a203c60b1a0828124689203c58c00198812880f182c38d1c1081e0860b064840d204901e3058a24343904078c16342801c9101e318ab1a1c0124078c022c68e0840f182418256206902480f182c10d0a008203c62b1ac400e2880f182c682021890e0c8711e3058d1c04ae23c6081a1858224108162848d041c5123410710690e23c60b9a28292486901e2c606621c0141880f182c68a061c9144078316080862078c1a2c10e024080e4078d16301050248c203c58d00398812480f1a2c48c141081e35582123080e1158c042451c4078d122c607064f1181c1091480f1a2c60510392203c6b156303802480f1a045861828213c478d08ac10c204101e3410b18144104078d62ac6070040921c478c062c68a0c04b203c90316280862080f1a2c6020e0c8e23c60d062c1120840a0eac6021228e182c9020630c041c1881c6021220f184388d16be6052490c203c58d1cc43802878c1a4058a084881e2c608120820a2048b243c60d06425881250f163470208407163c10c1a1484b1024a203c60d120058e40) else (if j<10 then 0x2080050e30b181c4060630b18344830030b182418014505022c0090618806045820c24616344830028a0ab000b0e0c486242ac0024082960c80a2004b582460a1800302084ac964cf0a3000b240c704b048f100e5802068b120c00a3e609160c0051c782122c180185860e2422c0a382120564b00309160c2883d603022c4801c78698b2680062c1090a585582018f042658025603022c48518802164860610390042c90d1c007202c0040c28e084058604310163421200310052c200145051c0480b001090628304202c7021880b181090818110092c40b3c286024058808487140880b0c205044884b08006044058400146044058e00290042c90c08147044258400282202c2080a308202c90014706202c40004148044258800288202c4820a3510e3418400087a2340071288d240038b4438d00085a20860b0e006a23018700486a22020058486a2303801288224206040c0039344909080838d02380154410b1a1c00c28904a2087010c1c0144000b041c5202c90010383082c682003870610806122c1102c00c0e08518002101cb0582203000e340d1043d11a483801438d0612882003d10428680241c719443821288210000872438b1802887043519e080010e487201c48b24086002c1071288f0e20100187d1001c4a23c90b001c6a23c382002d10e2078004351061038d052c0802688b0e0c20d0400899443cb04006a20c7ac04006a24840018101050e4d1042c6070030e2544188041c28024587083c1001838420005821a88b241c00b3268f0e028821c78711441001a8820e18d12040082c689000451634481002ac1200318025870228c10025870230b18044801468c10025870238b18344810030a08025d102310100008b1231016040080c80800045891c400202c08a400091c10101164020144481146d1120400a2c4810020a003689202300960838114608014438918587000a5811a780194438918100100458918808002c08a3c589000451e268cb020061e2c402960400e3c480022081e0a5810030f16344810030b1e24080168cc132c080184091e0808e0038f00246080e140912c20f160400c38483a220085004010808789160071e0009008141091648f122c001168cc9a481010a008100a581002800b447920230f040460a1030f14082811a107080050f042c08d1000704140011e107081448f16341080030f164010a1030f140020b580871e280042020582204011e2810a3c50806106cb041c0143c588061068200408003e5820e287140008f1cb28822078a00106020f444122858c00107d104209022828011443821d3ca1e2800420085882080a0010782162081a282863430a0022c1a2a580145ac1a2828a042ac0020558385082872c0a00502225ac1428a0a300841ab070024581112d60018280021160e143900 else 0x19c41082018114ac002101c4cf2878a160049056084121840302ac10c2834c002478310ac11428001560840c340820c38d020841a14487106010418c0e0410830281242030414608021c7043828d002408ec42801e344871c184041448a02390160838840589020890c4188b020838c34181082c4851c38d040441e342812429220044821410302305890a488180410710605121c4161c18420ac082202801a3c487198820218a0a347890e30202105103078124301041c39e1460f0e246202c082242901e2c10714581042428a3c090160838c3c6810a2020d3078d021471e300850e28206307810a3101624112147880240589041481e04105107b10e0846214086304031a2c08c400021a245841c10da20c08a304001b440841c58c10006d1021089e006d1020c6202068b12106202000d022c20f447811a2818c301af0a340d108451163008d141075e14681a20c6160478d141061e080905e3428b084d11e2c48d140479824202a20c0010b34aa23c1841a24501004af1a268850230b02b0300146d106b030e003860e2068b08065805850358180083458114b030c301d102345061c82c04105800c39004b030416007200960d121018b1448d0e00106022d6103068e200802c0c0c594096060020d59443012400759346cb0544300205ac021800a096511a045061d65102345061860d061960704028811c58d0c20080a21092c245861a1c002a2100cb5858d9e0c90658028811c50d582480200189041650d20b0382001808b247825820006187ac1a2a580187825834588152c0123c5ac001851e096081b440062260f1b440061830c1a3c10a58380122c687101820002156140838d160424b58009a23450610141ac0038a04b068a20105802032c20341051410592b068f1408581240091e3434c59368821400296085ac1a2078a96009a2344ac0c082810048a182c801080062008481181058822882181004b0238d18042001458c1a042001850018125810e39004246041620720305811028f04046001030c1a042001458d1804200180cb093000a3c101181000c0860120205841c78b18200801a8cd02381080e1404c2878202304001870218202810e3871a041801458c1a0c38a2c60d000c38c1c683002071a068830030a0e306800344190405830e210041c583003020e0458d060070e24802002c18e40100182038b0640700109000c3892c100061c5160c3801288d1208001140c3922c60d061c00c0858702341801c009140c38b443830c600a21c18a080101220187082c91840400082c38e3c107000c51e305800e28f0e001880860f0c1c4030040b0e0468300302181c08b1a0c0101c34c060051e08607a20018e3c3855e328831c10c0e3e6031600820081870a1000b2060f161c00b447cd980c1050e009042c6031f2c38800483)) else (if j<13 then (if j<12 then 0x2419004115881c7821004585063880430409160c28e0c802560440c3c08c1a0c28c3078a1b301851c783623840ac42830c78202305041810d023c2001810b1a04780083811e105080420f0428514086811e1000e2c68f040020c1408f042420a1c00f1404704043820a300129e107181c00b200820e045000a08904073c9192c4031028d093c5891c38d132c40314105021048b9e0c3132c1090c28d093c5832438d960818814401062e7890c406180c4cb10305193c5920630f163448506310053048b103418f0c50f0c2410b180c4052480f16301881c38b1a0460a0630c16344800630212041cf0c301162848834589000c51034181133c30f2c1030c64b102440c30184052c40e327920620f142c6cb2008284247cb16241100a002122c602212c4041c5810442588083821630681212c4042478b0a34109212c00428782024058d960040428583020829014108160484b0808616425840428a1a2c09008181103c58d0a40112001091f2c800163410420589201408a04103123058120382021c782182c812101080e4058c04106160484f0a109030448f040480b1a1421130802162868f081491e0809016302842011016301880a38016088040a30f1a303880230f183448100331183c6890004706107811428f060420b122871e2c809000461eac0801078a1640488187ab102441e2c807100461e28580080482b1008a14080863c689020056224080106cf121c40e041063c607102450e0440632787122101648488167ab021cc06055890430f202c38802331580c12d021470cb168a0414659c420304000855a4ac14b410515682580428a396cf06b02821d6870420085583ad06b0105143ad06082880229612b0283080b8890201694c410512b000710b4908b1683041408a2080b0cb1683120829240584100828c4058606241051c80b58b42080414858b418416281090a4ac06115805a0871e0960006b408521603201442d140880cb1683042c4090a4ad02ad602147820c216ac02148163168320b1582202ac5a3c68a02088582420506001075a4b1580c20fe2016822562d0a245020e38558b418f181c08225685e220109583ad1e078ac043075a0e7ac0a48082245ac5a4078812ac1121818104145201a62c5a0c78b12082961562d0e0410c096031eb40851e62c1e3410a5a14804b47ac021465a3018f04b028e40303102c4820a40f58b42101620105247ac5ac41000a3ac5ac40020a30f1409589080c6880200b623c1011a2000e0958c1a0020f062008a2c785100c20212ac5123c6821000504144031e055802078b1a4010a1038f0a184ab1030f14000ab580871408286003c0ab1048f142c604004158804508023c68a0430a5620484060808025888061078d040085620009040450e2018f140060702089042800702206143c001 else 0xc960c10a0828824b048c18184592c10d3c105184818c2869096200841c80096200841858c202038418590101c20a2c60d20203841c80c103404b02108184058d101c20e28808960420c181010c400202c6840e3cb002c10414508202c6890e390161c1011480b18203841880b101c20b3c80b10309011c790092c10818510001258210390001040b0e3021a0478c0c207040c60d033c30e08409160c20d9e1891e3480b041840e2478b0c2051e1c2000cb010e086011e1840c3c60d082c0100c201142008d1e0830c206819e1850c3040f000f8810448f0c08600e2044101800fe232682104711000301040e7903c20b00403021040b06047820c34c100c78b0c087201c6841e003021048b12342051460710342830238c1a042884070d000c0820a109e2341030228518006f19e0421014600e2367810840501c46cf020c7204840d0a2420e2c6850220b1a24185148071034005021081aac4091068b0640401180cf56104560080b1a1010e0388c033c20c300711a0820c30071033c18c34590122051aac18211580202c682083810ab030819603002010c1160014003581430a3408f14b030c0c78c1a045061c80b58241850c3901e0858d08180104078b58344830c009202d602081430e416091e2c1841a1491e0960d124058310283163c689160d6060a405083800104196103c08558185203832c0600105084ac000828615606120400ab03020022c00140861412c1e3408a0c3ac1e3408a0c30559c430002081901420601c44095840f0a36586080388104b0b1a242ac0c038cf020ca204960600241050848f04b018b02143103e62c1a085890618294416070c004820a1091ec43001163100184043008f1a0c00e086011e3450e1c782122c18a1878d040018a086811e0c00c3048f06ac40c3c61016381821c6831f305021878a0404683003b11e3410006308123c10106287183c70206281183a7831478a160021056084123d5820620f18ac1821480a183c00456084122c48c0814518ac680100420e40482180558410409182028a040470a301cf1a1038ec65881a0c28c000421424284193c0871c8020a4860708208182c0850e282161820998042902c610101038c3c60d021450c3c6cc0214618245841428b18400800830f16042001458c20085081850c040446230681001065634484182838e3038016401041040a0c0c22b98087163084f0e106021568e1068e062041a007031028d0a0c708146001e0568e1c78518340cf06388202c1881c29016381881482b0620420c458310386183448b061461a007080628f021568e141101c0c40a4060f160c4051c7901638403181080a0c70a381870220505c4188104010a0c70a2428804045031c4051a1c003198cb183c28d040400328605122050706385023c6021c0c70a3c6019e3818e) else (if j<14 then 0x820e2808413882140420a280860c10106bc30a3c5040c781141041e045030c28c622820805883141851a2c18c08286203458c082860c404091080b18181881880b063020a188020618620081883c590040c5142c8020629016281881440b1a107091c80c102c08d081881434803960820e4000396041041c10c00405881a0420e28508202c681083881630090992c1822060b98425830438f161084b10087142c004212c40220580084010e18602021841c30501122871029609146010c18a1804308346010c210160448a1480b0c044202c48a1080d022c48a1869016184821830c0404404303011060d160c09008181123c401041851e2810110781041846218086058860420b0a206842430c10341871428c10006840e3901c34003041c2101440d561048c34583180808c1440d00055841d58c004058d08088180c509021c61430404120438e305010c20d18283071430c0228420ac5071080b14200890c390142c283022431040589141c52034181082c48a20184202c48a18505182058358249122848b20080871c50b0a206090e3901438206120c1072450d021845e243863c2cd120450c3c400120808a1c78a121c462283071188a121c462341011c28d061c30434187106811c18c1a04708415830421016380884058202210163818214505120420b040c712086811c2061840182148051220082560c8184058e060861834082101030e1b11834101145090608087187820218f0e080883c702062311c043621c18628585181090c3002b1a200841c2881a00604243900c3048814402e20448a2000c1a1090cc410801c40841c5081834092185051824182561080a3040002ac20e1c80b18082081c30c1a0808a200070824b00c460d0410714ac482021c65e340011c2af1437881063315e34071020c75e286811c2af18006811c30a183408e1482f16143831882f1630412063905e2c28c240c720bc5880e0c65e2828c1a2c48e2178b100082b020c85e2c28c003408e2179010ac4831882f0a2060b1c2485e0480b043070321782e20448abc00c1a0490cc578201c40831d78a18340921810c0e0c45e1c1861c4cc0abc08e1c508000808e5e3855e1c188bd880023838cbc0310e0c51a402121041008484184040910812102442008192181c2082084b1a204841880b1a2440a2810b124040196109161084b1a2410e202120c689202c20218501041049218609064058708088184848810607202c104103cf040c608242471e2c8081228b2440409148081624418201cb02282161400d02387041468096046142c08e10105002c6830e390140828b1a243902c1010c10518225811a582021909e0828b181c1902c08c101818c0858518006891c4020a00609960c7141460908085810618a20045891a1810e08280240c514082ac0604486208 else 0x202c20a1080a161808a4058108285021))))
def g63H9 (j : Nat) : Nat := (if j<36 then (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then 0x63adc0000000000000000000000000000000343db4c35000000000644dc00000000000000000314b2000000000000000000000000000d4552cb02000000000000000000000000000000008a7302b880000000000000000000000000000000000008fdb000030076e3b980000000000000000000000647d04a4100000000000000000000000409900000000064e500000000000000148f00000000000000000000000000000000000000000f46c3940f00000000090b6b8a9c000000000000000000000000000000024b9100002d4c2000000000000000000000000000000000000f497800000000000005473cc702000000000000000000000000000000000000f063c000041bec000003c94000000000000000000000083f7b50bb000014dbf0000000003396c0000000000000000000000000000000c19340000000000000844900000000000000000000000000000000000000000000000000000000ba3000000000000028a0c00000000000000000000000000000000000000001c319000000000431740000000000000000000000000000000000000000000000000000000000000000000000000000000000000139ce8888000000000000000000005fc00000000000000000000000000000000000000000000000006108000000000000002000200201110150000150001010103000120100101400000000001011002071001200021000000001001270400100010001001010030001200000000010310110101200011100300012000100040a0300000000010004022310000001200101050000001000000004120000001111000010101000200000010101030031002112000012100101020010100420000000021000000010200012100011111011031000011102090000010000200001200011000031000000110000100000001001001002101021001211011010001200100010000112001000102000010040110000021001000030100001021130100220321140101400000030110006020010100000000000140000000001000000300110000002010222003100000001000000000070101110104030000001220100012003112211000300100120001020002000001110001010114000001010111200020202100003111020100000130101000111103010100111310000030000002210000000021100007100102000000000101002100011120000010000110007100000000101100211001100101100000411031000000000000401001010110001000031100010010000201002001000002002000200200201111000220060000110301003000220011000101311110011010100010000000100006010001204000010100000202324000002002200000000000000000020001071001011001110000030022101111 else 0x9128c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002819700000000081aeb5143000000000000000000000000000000000000000000000000000000000000000045e00000000010120000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c8f00000000000000000000000000000001c1b500000000000000000032a500000234e4000000000000000000000000000000062e2a48ee0000000000000280c8000000000000000000000000000000000000000000000000000000000000000451580000000000000000000000e171c0000010cc000000000000000000000000001d42c00000000000001006e90bc40000000000000000000000000000000e2d04ca95000000000000000000000034fea00000000000000000000000000063a9b00e3c3bc40000000000000314400000c16680000000000000000000000000000000000000000118680000000000000000000000000000000000024d4900000000000000000000000000000000000000000000000000000000000870800001492c000000000000000000000000000000000000000024a2200000000000000000000000000000000000000000000000000000000003440b000000000000000000000000000000000000000000000319c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051eb40000000000000000000000000000000000000000000000000000000000b10fc0000000000000f2ca3093700000000000000000000001878600000000000000000000000000000003c7aeb14c40000000000000000000000000000000e1dbc000000000000000000000000000000000000c4d80000000000000000000000000003420c00000000000000000000000000000000000000000000000002323000000000000000000000000000000000000209cc00000000000000000000000000000000000000000000000000000000003d141000020c1911cf00000000000000000000000000000000000000000000000000a517c0000000001213000000000000000000000000000000000000b51a80000000000000000000000000000000000000000e3e280000000000000000000000000000000000000000000000000000000000000020f2af4d4e0329118380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d295c0000000004a3900000000000000000000000000000000000000000000000000000013ac8000000000000000000000000003547d0000352f0000038f6d1206d0a250000) else (if j<3 then 0x1c8a5c190c000000000087173c80000000000000000000000043b880000000008ffd00000000000000000040db00000000000000000000000000000000843c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004935000000000e0d3c000000000000000000000000000000000000000084a480000000000000000000000000000000000000000b111c0000000000000000000000e52140000000000000000000000000000000000000000000000000351600000000000000000000000000000000940600000534fc0000000000000a0354018b000000000000000000000000000000000000250d8000000000000000000000084f9e494500000d306000000000000000000152e3445c725b4000020348000000000000062a88000014054000000000000000000885800000000000000000000001cdfa0000000000000182c1000000000934f40000000000000000000000000000000000020e6e000000000000000000000000000000000000f4f600000f1ce54d70b02ec000000000000000000000000001cb7901cd80000000000000000000000000000000000000000000000000e261c000000000000000000000000000000000001c0160000153c200000000000000000071a1800000000210770000000000000000000000000004279000000000000000000000000000000002095dd34c000000000000000000000000000000000000000000000000000000000000000000000000000000000b13580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15040000000000000000000000000000000a44b4016600000000000000000000000000032f08000000003126c000020548000000000602180000000000000000000000000000000517c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003044200000000000000000000000000000000c34460c280000000000000000000000d2fa40000002d8000000000000000000000000000000000001923300000000000000000000000ccae000000000000000000000000000000000000000000000000000000000000000b347c000000000000000000000000000000000002c45d000000000f52a00000a514c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024da2000000000000000000000000000000000000000028efc4157c000000000000000000000000000000000000514900000000030f42c8fa00000000000000000000000000000000000000000000 else 0x1826e606a800000000000000000000000000000000000050d20000041339264f8bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2a09887b0000091ed000000000000000000000000000000000000000000000000000000000000000306e4000000000000000000850e000000000000000000000000000000000000000000000000000000000000000000000000000000000f4dd4000000000000000000000000000515a84de40000000000000000000000000000000000000000000000000000000000000000000000000000000018a1f00000000043044000000000000000003103d000000000000000000000000000340680000000000000000000000953525052000000000000000000c3d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d116306d0000000000838080000c37d98c8000000000000000000000000000000000000000000c95b000000000000000000000000000000000000448b00000000000000514cc0000c08480000b37340000000000000f466c000000002d1e200000000000002444b00001522f000000000000000000000000000000039347000000000000000000000000000000000000000000000000000000000000000823e7c9b100003d2e00000000000000000000000154c30000013044408c000000000000000000000000000000000000000000000000000000000000000000000002442b000000000c2a2c0000000000000000000000811a4000000000000000000c65000000000000000000000003046a0000000000000000000000000004378c00000000000002493f94dc0000210e6d370ac44f00000000000000000000000000000000000000000000092eec0000113040000000000000437cc0000000000000000000000000000000000020b03000000000000000000000000000147280000000000000000000000028e80000000000000000000000000000000000000000000000000a34a800000000000000000000000000000000000305350000185ffb4e5800000000000000000394ec00000000013d2c83d7000000000000000000000000000f116400000000000000000000000000000000000000000000244cc20c480000000000000000000000000000000000034347000000000000000000000000000000000000000000000514bc04f800000000000003d22673d91849400000000000001cdba0000000000000000000000000000000189db000000000000000000000000000000000000000000000206740000000000000000000000320fc0000000000000000000000000)) else (if j<6 then (if j<5 then 0x248e700003037e00000000000000000020330000000000000000000000000001525d43a6fce3000000000052c740000000000000000000000000000000a4a200000000000000000000000728664f76d138281c1000000000000004d5c00001d05e000000000000000000000000000000000000000020f1500000000000000000000000023a0000000000000000007483000000000000000000000000000000000000144bb000000000000000000000000000000000000000028eab00003d488904680000f3febc463000000000000000000000034eccd39900000000000000000000000000000000000000000b353800000000000000000103ab0000100000000000000000000000000000000000000001096b4c6e000000000000000000d2b2c000022b98000000000000000000000000000000000000000000000000000000cf5c822480000000000000000000000000000000000000000000008891000000000000000000228c4c271c2a280000000000000000000000000000000c4644000000000000000000000000000000000003064500000000000001d04f000000000000000000000000000000000000136d400000000000000000212f500000000033bb00000000000000000000000000000000000000000000000000837e400000000000000000189e580b3800000000000000000000000000000000000000002311800000000000007479c0000000000000000000000000000000000000000000000000000000000000000000000010ad3044ac0000e001800000000000000000000000000181eb0000000000000000000000000000000000000000000000000354300000000000000000000000248b3000000000000034fec0000000000000000000000000000000000000000000000000283090000000000000000000000000000000000000000000000000000000000054620000291ff0000000000000000000000000000000000000000001a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000386cd00001425c00000000000000000000000000000000000000000000000000000000000000054414000000000000083ae94d8f00000000000000000000000000000000000000000000000000000000d280000000000000000000000000020ef5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4b791447f49e400000000000000000000000000000000000000000000000000009c0000000000000000000000000000000000000000000014e6c000014c87000000000000000000000000000000000000000024b9c000038c3e0000000000000000 else 0x503cc00000000307a301863081600000000000000000093dbc000000000000073dc00000f3e700000000000000c3254000000000000000000000000000000000000000000003ce91000000000000034cc9000000000000000000000025005000000000e014c000000000000000003148b000000000000008a47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528b4000020e6c000000001d41e00000000000000000003b4000000000083c5000000000000000000730769424000004c3f000000000000000000000000000000000000000000000000000000000018f0500000000000000000072c1c0000000000000000000000000000000000000000000000000000000000000018751000000000b23880000000014a2ea1a44000000000000000000000000000000004cb80000025e8cd02000000000000000000a29d0000000000000000000c06b00003ca6b00000000000000000000003d0020000140e800000000000000000000000000000000000000000000000000000000001948d000000000903180000518b80000b222800006266c0000000000000000000000000000000f11c80000230e913f2000000000c3f5410ed00000000000000000000000000000000000010fec000000002849200000000000000000000000000000000000000002cf23000000000000000000000010345000000000000000000b4cd489a700002c89d00000d1290000000000000000000000000000000000000000000003510c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d4a30000000000000000002446800000000000004264811730000000000000000000000000000000000000000000000000000000000000000000000000000111d2000000000000000000000000000000021334000000000000000000000000000000000000000000000000038e07c1e6cc42f000000000000000000106feca28000000000738f00000000000000000000000000000000444100000000010c3b000000000428500000000000000000010d0800000c80600000000000000000000000000000000000000002410c00000000000000000000000000000000c350000004dad000000000000000aed00000000000000000000000000000000000000003460a0000000000000091d400000000000000000000000000023e48000000000000052abf8da433e54000000000000000000000000000000000000000000000000000000000000002c3ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a7fd1ba2ca8100) else (if j<7 then 0x4380000000000000000010c48000000000000000000000000000000000000000034c66000000000000034897000000000d08340000000000000000000000000000000000000000b22f8000000000000000000000000000000000000c410000020a8000000000000000000000000000000000000000000c01d00000000000000000000000000000001453200000000024e240000000000000000000000000000000000000000a1e9c000000000000000000000000000000000000000000000000000000000000003cd0f00000000000000000000000000000000000000000000000000d1d7000000000000000000000000000005940000000000000a10d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b22980000000000000000000000f0c84000000000000000000000000000004d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000932cc00000000000000000000000000000000000000000000346490000000000000247c900000000000000000000000000000000000000000000000000000000000000000000000000000000051c9c000000000000054df80000000000000000000000000000000720f8000000000000000000000000000000000000000000000000012081446e0000000000000000000000107fa00000000000000000000000000000000945ec41c4000000000000000002caa7000000000f45f0000000000000000000000000000000052e080000000034d2500000000000000000000000000000000000000000000000000000000000c46f0000000008425400000000000008115400000000000000000141fe00000000000000000002c6101380000000000000000000000008ea000000000e4e8c000000001535800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c07e00000000020c3585060000000000000000000000112a60000000000000000000000000000000000000106c0000000000000000000000000000000000024c73e1e5c00000000347da00000000000003cd27a209800003519c000052e60000000000000000000000000000000000000000004124000000000000000002c41200000000000000000000000000000000945400000000000001ce0800000000000002d1520000000000000249a2000000000000000000b4f7c000000000000000000000000000000000000000000000000000001cbe100000000000000d06900000cc3de4a640000000000000218200 else (if j<8 then 0xa3f64000000001d209f1660000000000000000000000000000000095014000000000000000002815a00000000000000000000000000000000000000000000000000000032af8000000000000000000000000000509f00000000000002820e70978000000000000000002d073000000000000000000000000000000010c0cc3abc0000000000000000000000f0cc40000000000000000000000000038d8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109d200000000000000000030bc00000e3792104070f86c31d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000c88100000000000000000054bdc000000002489052adc0000000000000000000000000000000000000000f3ce60de2000000000000000000000000000c2ebc000000000000000000000000000000000000000000000000000002d4e7000000000000000000c43a80000502cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c48000094b1c000000000043e914e0875c01d80000000000000000001134e00000000000002912a44b4c0000000000000000010ad100000000000000000000000d3b400000000044e15d2dd817100000000000000a2d440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0fa00000000000000000004fbec45879167000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dc6000000000000000000000000000000000000b2b27cfc6000000000000000000000000000000000000000000000000000000000028ebe000018c22c426c000000000000000000000000000000000000000000000000094cdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000630c4000000000000000000000000000000000000000000000547a0000000000000000000000000000000287c500000000000000000000000000000000000072d1212f9000000000000000000000000000000018e0c00000000000000000000002c97000000000000000000044342112e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b else 0x194d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003077c00000000074f70000000000000000000419f000038e3500000000000002c9ed71b8c000024f040000000000000000000000000000000000000000000000000810dc00000000000005355c893800002c0bc000024a5d000000000000000000000000000000000000346800000040e8000000000000003a18548700003d46100000000000000000000000000000002469f000000000000000000000000000000000000000000000000000000000000000000024143c1c04000000000c80c60b3f527303a9c000000000000000000000000000000000002c180000008651000000000000000000000000000000000000000000000000000000000028c0173272c7db0000000000000000000000000000337c00000000308d1a3de00000000000000000000000000000000f2f9c0000109c00000734b4000000000000000000000000000000000000000000000000023860000000000000000000000000000000083fcc0000000011320000000000000000000000000000b4f40000032ae390c0737745172000000000c3ca550120000000000000345b1000000000000000000000000000c0cc0d08700001112cf40cc000000000000084df4000000000000000000000000000000000000000000000000000000000000000000000002038d00001127d000004b7b0000000000000000007088c498832a480000000000000000000000000000000000038c56000000000000000000000000000e308c0000000000000241e80000000000000f31699029000000ce400001420400003c6bc0000053c400000000000000000000000000060a980000000000000000000000000000000000000000000000000d11b000000000000000000000000000000000000000000000000000000188e9837c24aaab20299268000000000000038d4d00003cd4300000000050fac000023bf400000000000000000000000000000000000000000000140e000000000000000000000000000000001c65900000000000001d18e000019440000000000000000000000000000000000000000000000000000000000000000000000000000029133c41b00000000000000000000000000000000000000000000000000000020657000000000000000000000000000e4b0852be00000000000000000000000000000000000070d340000000000000000000000000000000000000000528d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) else (if j<13 then (if j<11 then (if j<10 then 0xe30a8000074338000000000000000000000000000000000000000000000000000000000000ab4867e12aa00000114080000000000000000000000d3fa00000000000000000010ae5000000000403240000000000000000000000000000000000000000000000000000000000000000000000030b228437c000000000c5dd0000000000000251aa000000d321115c00000000000000000000000000000004505c0000000018b648485800000000000000000102ebc15a0000000000d2d1000000000000000000000000000000000000937b40000000000000000000000000000000000000000000000000000000000000024286000000000000000000f44bc000000000000000000000000000000000000000053068000080450000000000000000000000000000000000000000000000000000000000000000000002a5c0000443f20894000000000b2bd10335000000000000000000000000000b265cc811000000000000000000000000000000000000000000000749bc000000000000040370000000000000000000000000000000000000000000000000000003cbba0000085400000000000000000000000000000000000000000211c4000018d31000000000000000000000000000000000000000000000000000000000000000000024dd2b4770000000003c1a100000000000000000000000000000000000000000000000000000000000000000000000093d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027bc0000c43500000000000000000000000c15e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2b0c000000000000000000000000003c6c2000000000c535c000000000c762000000000741140000000000000000000000244440000a11cc0000000000000000010e5274904000000000000070891887985004000000000000000000000000000000000000000000000000000000000000000000000000c6e70000000000000000000000006cb000000000b23c800000000000000000000000000000000000000005487c000000001c01844e6a4377000000000000000000000000000000000000000000000000000000000000000000000000f4c580000000000000000000000000000000000000000000000000004ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000b22c800000000284950000247ce50360000063d200000000000000000000000000020e10c271c000000000934b000000000738db0148000000000000000000000000000000000000000000000000000000 else 0x2035d00000000000000000000000000000003428900003c5de00000000031dd6c338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020df400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051038cdb8000020dcf00000000000000000000000000000000000000000000000002cc0400000000030488d2bc24be00000000000000000000000000000000000000000000000000000000000000000000c25a4000000001c32a000038c7c11f7c000000000000000000000000000000000000000000000000061c6fc3ba00000000000000000000000524400000000000000000000000000010200000000000000000000000000000000000000000021e480000209940000000000000000024d1af44d800000000000000000000000000289520000000000000000000000109e700000000000002cc41000000000c04ac000000000000000000000000000000000003c5cf000000000000000000000000000000000000000000000000000000000000000c4150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4890000004e7000000000000028da1000000000000000000000000000000000000352ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023606d24900000d081b0a140000000000000000014a0d000000000000000000000038f0f0000000000000211ba000000000f3d4c0000000000000000000000408400000000038bf4000000000000000000000028711000014f0800002c1270000000000000000000000000000000000000000005b30000000000000000000000000000000000000000000000000000004206400000000000000000049e0000000000000000000210a00000c2af4000000000000000000000000000000000000000000000000000000000000000000000000000000003867454e6c0000000000000000024ab3000000000000000000000034a70000000000f21b4000051780000090ccc0000000000000e514703fa0000000000000206ee00000000082060000000001908800000000000000000000000000000000000061dac00000000389ca1121c0000e09bc000000000000000000000000001c644000000000000038703e18af4621000000000000000000000000000000000000c387400000000000000000) else (if j<12 then 0x505d89431000000000b48d0000000000405700000000051f9400000000000000000251e500000000000000000000003c3b900000000000000000083bb5cd7b000000000000000000000000000000000000000000000000038953000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e04d4000000000000000000000000000000000000000000000000000000000000000000000001cf8700000000000000000000000000074c84000000002cc38000000000000000000c0bb800001116c0000000000000000000000000000000000010f0e0000003f8a375c0000000000000000000000c04000000000000000000000000000000000000000000000000000000000000000000000000000000040d00000000000000000000000000030b0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700bc0000000000000000000000000000000000000000000000000000000000113880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e320000207c7000000000000000000000000000000000000000000000000000000e4da8000000000513d000000000000000000000000000000000000000000000f07880000000000000000000000000000000000004fc904d848bdc000000000000000000000000794000000000000000000000000000000000000000000000000000000e40ac000000000000000000000000000000070fce8e0b000000000000000000000000000000000000000000000000000000000030fba000014461000000000804dfc7e70000000000000009c972ad000000000000000000000000000000000000000000000240ed00000000000000000000000000000000000000000000000000000000000000000001439f64ad80000000000000000000000000000000000000000000000000000000000000000000000000000000004b1100000000000000000000002125c000000000000000000000000000000000000000000000000000000000000000c0164000000002c1710000000008309e471c00001829000000000000000000021dbb8dac000000000000000000000000000000000000000000000000011215c1b5c00000000000000233800000000000000000000000000000000000000000000000000000000000000000000000000000000112ed0000000000000000000000000000000000000000000000000207f172e30000000000000000000000000000000000000805a00000000000000000000000000 else 0x38605f054c0000c0e280000000000000000000000b1970000000001c3570000000000000000000000000000000000000000190bf000014a65a44d000000000000000000000000000000000000000008386800000000000000000000000000000000000000000000000000000000004056c0000000000000000024fdf000000000000018479a31478a4d21e740000000000000000000000000038832131a000000000000000000000000000000000000000000000000000000313e100001420b000000000809ac000000000000000000000000000000000002471a000000000000000000000000000e340514a400000000000000000052d600000000000000000000000000000000000000000000000000f49c8000000000000000000000000001137300000000000000000000001cf93000000000000000000000000000e23508dfb000000000000000000000000000000024c98000000000000000000b4e880000000000000d37100000000000000000000000804a0000000000000000000000000000000000002c324000004628743978168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb61267c000000003011c0000000000000000000000380ff000000000000000000000000000000000000000000000000000000000000000637c400000000000006345d40da00000000000000000000000000000000000000000000004c1f845fe51d5d0fb50f6d020f00000000051b1c0000000000000000000000000008152000000000000000000000000000533bcd26ac2cc8000000000000000000104320514000051334000000000000040d7ac83c0000000000000000000000011a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f286c000000000000000000000032180000000000000000000000000000000000000000000000055e000000000000000000711480000000000000000000000000028fc100000000064186cff001e89ce7d000000000c3cec000000000000000000000000000000000000000000000000000000000000001063100002c2ec000000000000000000000000000000000000000000000406dc00000000000000000241bd00000000000003cba70000011b200000000000000000000002450900000000000000000000000000000000000000000000000000000015043496b021a80a7900002c3f642bd88ed80000000000000008e684d6400000000000000000086b3d25f2462200000000000000000000000000000001ce4f000000000000000000000000000000000000000)) else (if j<15 then (if j<14 then 0xc2eac0000000000000000000000000000000000000000634d0000000001921800000000000000000000000000000000000080934000000000000000000000000000000000003d2a0000000000e2ff8000000000000000000000000003013600000000000000000012650000041ea0000000002829c000000000000000000000000000000000000951200000000000000000000000000000000000000000f07e0000000000000000000000000003501b000000000000000000a292400000000000000000386ea0000202f2000000000b3c9c0000000038283000000000000028af90000000000000140680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a2000000000000000000000008ae900000000000000018500000000000000000000000000000000000000000000000000000042ac40000000000000000000000000000000000000000a2be80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210140000000000000000039256414580000000000000000000000000000000000000000000038aa38441c0000000000000000000000000000000000000979c13a00000000038ad0000000000000000000000000000000000000000000000207840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b44fe8dbcc1484000000000000000000000092c4c000000000000000000000000000000000000000000000000000000000000000000041cfc000000000000000000000000001935b000000000000038bd6000000000c488408ac000000000000000000000000000000028c6500000000081a52837c000000000000000000000000000000000000000000000000000000000000000901ec000000002518d000000000000000000000000000000000000000000000000000000152300000000000000000000000000000000000000000000000000000000000000000000a2c480000000000000000000000000000000000000000e212c000000000000000000000000000000000000000000000000000000000000000017c000000000122580000000000000000020ea100000000000000000064c44000000000000000000000000002c78045300000000000000000000000000000000015304000000000000000001c31a000000000000000000427380000000000000000000000000000000000000000d2598000000000000000000000000001885b00000000000000000000000904c0000000000000000000000000000000000006272c000000002823c0000000007442800000000000000000000 else 0x3403a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001808000000000000000000000014b7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010160000000000000000000000249f1000000000000000000e1ad0000000000000000000000000000000000000cb5200000000000000000000000000080e24057c00000d0a8000000000000000000414e4000000000000000000000000000000000000000000000000000000000064648000000002420300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cbb8000028e6b00000000000001902f00000000000000000000000000000000000000000000000000000000000000022e2543ec420340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f67000000000d21b8000000000000000001c745000000000f12100000000000000000000000000000000411c00000000000000000000000000030f1600000931304b640000000000000000000000000000b6100000000000000000000000cb39000000000000000000000000000c10100000000000000000000000000024c6d9296c00000000000000000000000000240d400001416a00001c95e00001ca5400000527500000000000000000000000000000000000000000000000000000000000000000000000000000000000003c012000000000a03f00000b3294000000000000000000000000000000000000000000003c9680000000000000000000000145f600000000000000000000003d246000000000000000000000000000000000000000000000000000000000000000000000000000011341000000000000028710000000000651bccbb400000000000000000000000000000000000000000000000000000000000000000001915194a2c0000000000000000000000000000000c24d0000000003d298000030e4b50e7050ae7176c0000000000000000000000000000000000000000000014fb401e980000c0390000000000000000000000000000000000001c94200000000000000000000002d0e400000000000000000000000000081c100000651900000000000000000000000000000000000000000000000000000000000000018105000000000000000000d16540000000000000000000000000000000000000000000018f8f000000000000000000c0aa8000000) else (if j<16 then 0x1c3ac000000000000000000000000000000000000000000000000029139445dccc2b0000000000000000000000000000000000007389000000000000000000000000000348b500000c4e4000000000000000000000000000829540234f1a259382f2aac0000000000000000000000000000000000000000d007c0000000000000000000000000000000b2770000000000000000000000000000000000000000000002ce45e1854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1cf00000000000000000000000000000000000000000000000000000000000000022b2289cf12d568980d2aa4000000003847e000000000000000000000000000000000000000000000000000000000000000000000000000004fbf000000000000000000e214f478d00000000000000000000000000000000000000000000000000000000000000000000933f6525c000000000000000000000000000000000000000000000000000000000000000000000001c399000000000000000000000000000000000000000000000a4ad40000000000000526e0000000000000000000000094c304803000000000000000000000031059d2c340000000000000000000000f4328000010ad400000000000000000000000000000000000000000000000000000000000000000000000044000000000000000000000000046c8c1824000083250d4bd60d028d73401c8000000000000044ab40000c5310000000000000000001ccd7b4e94000000000000000000000024e780000a1ed000000000102efd2fc0000092b000000000031308000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ddb00000000000000000000000000093ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4fe80000000000000000000000a4b35cfc4000000000000018bf5000000000000000000000000000000000000000000000c2cec0000000000000526d000000000000c200000000000000000000000000000000000000000000030cd00000000000000000000000000010e3d000000000000000000000000000000000000000000000000000000000000a0a00000000000000000000000000000000000000000000020e940000000018df50000009abf2e480000446040000000000000211f400000000000000000000000000000000000152d0000000000000000000000004dd5000000000000000000000000141000000000000000000000000000000000000000000000000000000000000000e131c0 else (if j<17 then 0x92aed10f2000000000000000000000000000000000000110ec0000000000000000000000000000000000000000000010681000000000000000000d43cc00000000000000000380550000000000000000000000000000000000000000000000000000000000000000000000000000094a90000386af000000000000000000432dc000000000000000000000000000000000000000000000000000000000000000000070458000000000000000000000000000d3f5000038f89c047c0000000000000b0770000000000d1f0a0a940000c07b4000000000000000002c039000000000000000000000000000000000000c2198000000000000000000000000000000000000000000003cb2c0000000000000000000000000000000000000000000000000000000000152bb000000000533580000b0ecc000000000000000000000031a5c00000000000000000000000000001e8b13755291a342a40a90000000000000000000000000000000000000000107bdd447dd38a00000912200000000000003476814ab8000003dc80000000000000d451c000000000c54c82411041d00000000032bc00000000000000000000000000000000000000000000000000000000000817080000000000000000000000d1c980000000000000d2c30000000000000000000000000000000000000000000000000000000000000000000000000000012f5c000020794000000002c0f200000000000000000003db80000000000000000000000000000000000000000000000000000000000313f400000000000000000240e9c28bdcbc10000091a500000000000003542e000000000000000000000000000c4fec000000000000000000000000000000000000000000000d2fe4323400000000000000000000000000000000000285ca00000000000000000000000000000000c86900000000000000000042cb80000000000000a208c0000000000000000000000000000301000000000000000000b17cc0000502700000000000000000000000000000000000000000000000000000000000000000000000000000624d80000f3442098e00000000053600000000000000000000000000000000000e8800000000000000000000000000000000000187d100000000000000000000003c6ca00000000000002479900000000000002c27f00002cd6100000000000001109900003cd60000000000000000000000000000000000000000000b6f00000000050dd00000000000000000004bcb000024928000000000000000000102500000000000000a18700000000000000000000000000000000000000000000008c4df05780000c27efc60000002937c0000114d194013d30900000000000000000000000000000000000000000000000000000000000d0f50000000000 else 0x532800000000000000325b9497740490000000000000000e9c0000c1d9c000000000000000000000000000000000000000000000000000002886743034000000000000000003111800000000000000000000000000080ae80000f23f0000000000000000000000000000000000002ce830000000000000389ac0000000000000000000000387f0000000000000000000d24a800000000188f7c0790000000000000000000c228000000000000000000000000000000000000000000000d38000000d4ac80000000009184000000000000000000000000000746e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc2500000000000000000000000000093b7b9406000000000000000000000000000000000000000000000a3cc40000000000000000000000603c4000000000000000000000000000000000000000000000000000000000000001ce2c000000000a08c80000a169180c00089c000000000000000000000000000000000000000000000000000002d35f0000000000000000000000000000000000000000000000000154130000000000000000000000000000000000000000000008315c00000000000003127c00000000000000000000000000000000000000000000000000000000000000083b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083850000053b900000000000000000000000000000000000000000000000000b42f4000000000000000000000000000000000000000000000000000000000000002c9f7846ac000000000000000001d119000000000000000000000000000000000000000000000000000000000000000001d40000000000000000000000000000000000000000000000000000000000000000000000010a8500003074100000000020ace497e0000304d0000000000000008c0a0000000000000000000000000000000000000000000000000011d8000000000000000000000000000634d8000084ee3128100002538600000000000000000004f640000122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e28df86abb033c0000714de0fcf914d00000000000000000000000000000000000000000000028a8700000000000000000011750000040574000000000000000003800500000000000000000000000000000001541f7483c00000000000000000000000000000000000000000000000004162c000000000000000000))))) else (if j<27 then (if j<22 then (if j<20 then (if j<19 then 0x186cf00000000000000000000000000000000000000000000073dac0000000000000000000000000000000000000000000000000000000000000000000b53b4000000000000000000000000000000000000000000000000000000000000002d0f7000000000000000000000000000000000000c1c74000000000000000000000082104c051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b33080000000000000000000000000000000000000000000000000000000000a065000000000000000000000000000000000000000000000000000000000000000000000000000006228400000000000000000000000000380ee000000000000000000c37f80000222a4000000000000000003063f00000000000000000000000000000001506e000000000000000000000000000000000000000000000000000000000010dd100000000000000000042db00000000000000000000000d4b04000000000000000001d2590000000000000000004518c000000ab00000000000000000000000000028052000000000000000000c37640000000000000b1cd0000072d640000000000000000000000000034ebf000000000000000000000000000000000000000000000232780000a4270000000000000000000000000000000000000000000000000000000000000000000000000000000002c6d9c3a62018600001024bf37f2805e00000000024efc000000002d15e00000000000000000000000000000000000000000000000000000000000000094960c58700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ca400000000008284c000000002870c000000000000000000639fc0000000000000e1ad84e670000000000000000000000353180000000000000000000000000000000090da0000000000000084fa000000000e43a4000000000000000000000022f4412280000000000000000000000385c30000000000000246ec000000000000000000000000000000020fef00000000000000000000000000000000000020ef0048973ecc0000153180000000000000000000000000000000f0f100000b08700000000000000000000000a09a94b720000000000000000000000000000000000000523c0000000000000000000000000000000b0d85831400000000000000000000000000000003c9160000000000000000000000000000000009a300002098500000000000000000000000000000001078c000000000 else 0x11bd000000000d418c000000000000042dd000000000241d1000018683000000000000000000000000000000000000000000000a4588000000003882d000000000000000000000000000d34e800000000000000122800000447000000000000000000000000532a010900000000093ed800000000000000000090af000000000000000000000000000000000000241c0000000000000002988000041e240000000000000000025392b226800009388c000000003c2a700000000000000000000000000000000000043a000000000000000000000000000000000000000000000000000000000000d251c0000000000000000034cc600000000000003c29e0000000000000000000000000000000000000000000000000000000000000000000000001211c00000000187c4c10a800000000000000000000000000000000000092630000089cd000000000e12f40000000000000000000000a52d4000000000d44b00000000000000000000000000000000000000000000000000000000001824f00003936622224000000000000000000000000000000000000000000000000000000000000000000000000527400000000000000000000000000000001c53f00000847600002803db103c0000000000000000000000000000000000004e1b00000000000000000000002cca100000000000000000000000000000000000000000000000000000000000809800000000000000000000000000000003c418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a248a834e00000000000000000000001474d000000000c0d70000000002c218000000000000000000000000000000000000000020ba8000000000603dc000000000000081fa400000000000003371c0000000000000000000000000000000000000000000018acf00000000000000000000000000000000000000000000000001cbaa000000000000000000000020a4a000000000000014a60306f80000000000000000000000000000000c4ac4000000000000000000000000000000000000000000000000000000000000000000000000c3a3000000000000000000a2ca4cfaa000000000000000000f3ac0000032b8c0000000000000f49dbc45a00003862a00000000000000000000000000000000000084c095336000000000000024d0700000000000000000000000000031834000000000000093298000071fb3409b0000000000000000000000000000000000000000000000000) else (if j<21 then 0xc0af400000000000000000000000000104ad00000000053960000000000021b000000000000000000000000000000000000000000000000038e0581e580000000000000c18d5000bf21e000000000000000000000000000000000000300dd000000000000000000000000000000004fca825bc0000115f400002178c000000003c1f500000000000000000000000000000000000004fbc00000000000000000252f6000000000000000000000000000000000000000000000000000000000000000735a7508e00000000000000000000000000000000000030e6800000000283ed000000000000000000000000000000000000000000000329d4000000003857f000000000000000000000000000000000000000000000000000000126800000000000000000000000000000000000000000000000000000000000000000000000000000427d00e0d01ed8000072b70000000000000000000000000000000000000000000000000000000000000000000000000000004002c87a000000000000000000000000000000000000c28480000339d40000b3e60000000000000000001cf2f0000000000000386f8000000000000000000000000000000000000000004e4400000000000000000000000000000000000000000000000000000000000000000000000040de0000000000000000000000002cafc10f00000000000000000000000000000000000000000000000000000000000000000003d3f300000000000000000000000000000000000000000000000002431800003c09f000000000713220549a52634d5100000000000001141a00000000000000000000001807400000000000003c1e300000000000000000094438000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001429d00000000000000000000000000073504000034ea4427700003ca18a29a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032180000000000000a2ec80000000000000000000000000000000000000000e05a68c21000000000000000000000000000000008056b3d480000000000000000000000000014e2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820c0cfda00000000000000000000000000000000000000000000000000000000002ce2e00000c2d00000184380000000000000000000000000000000000000000349e6000000000f2e74000034ab0000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x3890b000000000417851189000000000000000000000000000000000000000000000000004d9c000000000000000000000000a6e0000244c2253a80000000000000d05709362000000000c360c00000000193e30000000000000300b1000000000000000000000030971f20e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000331d00000000000000000000000f43ad031610a6cc1c000000000000000000000000000000002004b000000000000000000000000000000019277f1844000000000000000000000000000000000000000000000000000001d4320000000000000000000000000000000000000000000000000000000329c0000321854999b361fcd66c4a900000000034ab5000000000000000000000000000000000000b0be80000000000000e379c0000000000000000000000000000000000000000a4e7c000000000000072bf0000000002cf6900000000000000000000000000024360000000000000000000000000000000000dac000000000000000000000000000000001bd40000000000000000000000b1024000000000000000002c6f3000000000046cc000000000000000000000000000000000000000000000000000000000000000000000000c7cc3267b843ce2b64000000000000000002caa000000000023b6400000431c0000c4a2a012300000000000000000091a3349ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3b3c0000000000000000000000000004e3900000000000000000000000000000000000000000000000000000080688000000000000000000000000000000000000000000000000000f8c000000003147c00000000000000000000000000000000000050910000000000000000000000000000000000000000000003c5fa00000000000003055a0000000000000000000000253c6000004cc3000014d8900000000000000000000000000000000cc89000000000000039280000000000000000000235dc0000000000000a100c0000133df534804564000000000000000000000000000000000000000010d20000070df4000000000000000000000000000000000000000000000000000000000000002820500000000022ab7880800000000000000000000000000000000000000000000000000000000000000080ef80000000000000e34bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001007a00000000000000000000000000000000000000000000062f900000000000000000000000000000000000000000000000000000000000000000000000)) else (if j<24 then (if j<23 then 0x62970000000000000000000000000000000000000000000000000000000000000000000000000000000003535100000000000000411e00000000004a0c000023ebc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e84000000000000000000000000000000000000000000000000000000000000000000000000943c00000000000000000000000000000000000000000000000000000000000000000000000000001d182000000000000000000000000000000000000000000000000000000212600000000000000000000000000000000000000000000000000000000000000000000000014a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000932d000000000000000000000000000000000000000005103000000000000000000000034dfd000000000000000000b486c000000002c90800000000000000000063f4a000800000000000000000000003ce260000000000000241b0000000000000000000000000000000000000d21f4000000000000000003cda0e495000000000000000000000002036747650000000000000385430000000000000000000000000000000000000000245800000000000000000000000000000000000000000000000000284d2f0a880000000000000000030f94c27e3cc0e00000000000000000000000000000000000000003d267000000000000000000000000000109080000000000000000000000000000000000000000000000000000000000f0aa40000000000000000000000000000000000000000000014581750a608fd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000529db3100000000000c391000000000000000000000021170b2657cb4e000000000f271400000000189b900000000000000000000000000000000000000000000000000000013c4bc51b000000000000000000000000000000014f5700000000000000000000000000000000000072c840000000000000000000000000000000b087800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208490000000000000000000000000000000000000000000000000153e60000000000000305fe000000000421340000000000000019800000000000000000000000000000000a2d79842300000000000001c6826167c0000000000000000000000000000000000000000000000000000000000b10b0000000003c1f2000000000000020c20000000000c1fdc00 else 0x391000000000000000000000000000000024854b1c1c00000000347200013a04ee00000000000002932770da4000071d2400000000043e7000000000000000000000028b680000105ea000000000348f40000000000000000000000000000000000000000000018d590000000000000000000000000009196d88a7833200000748bb033c000000000000018724000000000e21d791ef0000311e8000000000000031270000021465000000000000000000000000000000000000000000000000000000000000000000000000000000000248778ba000000000000000000000000000000000000000000000000001149140afc00000000000000000000000000000000000243df000000000000000000000000000921140000000038408000000000f3a940000000000000000000000000000000000000000000000000705ee91879135010a700000000000000000000000000032edc000000000000000000000000001c7dc00000000000000129b000000000324bc000000000000000000000000000000000000000000000000000000000001b880000000019255e39bc000023090000000000000000000000000000000000000cc5b00000000000000000000000000000000000000000907c00000000042a0c0000000000000000000000000000000000000000000000000000000000a076c0000000000000a25d00000000000000000000000000000000000000000c1878000000000000004a34000000000000000001941c4421400000000000000000000005322000000000000000000000000000048b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a44480000000000000000000000000000000208ec000000000000000000000000000000000000000000000000000000000000003c96a00001d18800003493e00001d19d0000000000000349b2c226347630000000000000000000000211eb00000000024a8a474f000000000000000000000000000000000000c2e13119f00000000000000000000000000000000000000000000000404000000000000000000000062fc80000000000000000000000000000000d49400000000034e5400000000000002c7b0000000000000000000129f4000000000000000000000000000000000000000000000000000000000000000000081ddc000000000000000000000000000000051630cb10240f000000000000000000000000000000000000000000000000000000353b0000000000000000000000038ccf00000000000000000000000000000003ccc0000000000000000000000000000000000000000000000000000000d40b40000000000000337400000b39f8000000000000000000000000000000000) else (if j<25 then 0x93ed4000000000c398d1a900000000000000000000000000000000000000000300f80000000000000000000000f227c0000000000000000000000b3a540000022bc0000019600000000000000000000000618c000000000000000000000000000000000000250660000012b8f244c0000000000000000000000000000000000000000000000000f21380000150e000000000000000000000000000000000000000000000000000000000000000000000000000000000112db0000000000000000000000000000000142e60000000008045c00000000000000000000000000000000000000000000000000000203bf000000000000000000000000000000008e2a000000000000020497000000000000000000000000000000000ec50000353f434f340000000000000000034c070000104c000003c6d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038696000000000d53928b3443b7c000000000000000000000000000000000000000000001cfb7000020545000000000945b40000000000000000000000d49a400000000151d500000000000000000000000000012930000000001058800000000000003c5a301fb40000000000000b41680000334a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042454df8000000000000000000000000000000000000b0ae4000000000000000000000000000000000002c18e00000000000000000010a7c00000000000000000000000000181e7d4fe00000d0a040000000000000b525b081c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b01700000000000000000000000000014fa100000000000000000000000000000000000000000000000000000082948000000000000000000000000000000000003c3cd000028f7a00000000000001c1d300000000000000000000000000032fcc000000000044e00000000000001d0ba0000000002275400000000248e300000000000002c9d8f300c000000000000000000000000000000000000000000000946e0000000000000000000000083040000000000000000000000000000000000006306dc4dc00001c5a6c2d97cfa8c1afc8d3550884000000000000000000000000000000020204000000000000000000000000000000000000000013b0b9 else (if j<26 then 0x5370e4c7f00000000021f8c000000001c75443a8c0000000000000000000000b4f28000062041463a000000000000000000000000000000000000000000000000000000000000000a19540000000000000000000000000000000d0a500000a24300000000000000000000000940740000401b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003802b000000000000000000000000000000000000000018fe400000000000d8c000000000000000000000000000000000000000000000d01c000000000000000000000000000000000000000000000830b80000a12180000000000000000000000000000000000000000000018b7c00000000000000066a000000000000000000000000000000000000000000000000018dd4d3f440000000000000000000000000000000000014b150000252ba00000000000000000000000000000002d039000000000000000000000000000000034784000000000748e4000000000000000000000004d780000b159000000000144e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a600000000000000340b00000b4598000052c200000000000000000011048847d40000000000000951d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e010000000000000000000000000000037f8cf500000000000003929e000000000000000000000000000000000000000000000000000000b01e284ab1260c0000000000000000000000000020d2c00000000000000000000000000000000086fd0d91cfd700000000000000000000000000000000000000000000000000000064994000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a10000000000000000000000000000000000000000000000000000000000051ec8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c780000d0710000000000000000000000000000000000002c66c00000000000000000000001cfbdc3818000022ddc000000000000000000000000000000000000000000000000040cac000000003533200000000000000000000000000062cc4000000000000000000000000000000000000000000000000000003547e0000000000000000000000000000000000006031c00000000306c4000000000a03f8000000000000000000000000002ccdba456ed2200000000000000000000000212470 else 0x1540cd1fcc00000000000000000042b4000019411000000000000000000000034b1a00000000000000000000000000000000000000000ce0a000000000000000000000000000623d14bd833368000000000000000001510b00000904a00000000000000000000000000000003045600001532c00003c69200000000000000000000000ca2a00000000000003013000000000000003c4b70000102fc00000000000000000000002d35600000000000000000000000000000000000000003943301cb40000000000000000000000000000000a26300000000000000000000000000000000000000000c0798000000001520400000000000000000000002458900000000000000000081ebc0000000000000000000000b2d899183e3c4400000000000000000000000000000000000000000000000000000000000000000000508e0ed220fd304df00000802e00000000071e284cd2000000000000000000000000000000000000000000000000000000114300000000000000000000000000000000000000000000000000000000000000000000748c28fe9a3648000000000000000000000000000000000000000000000c8d5000000000f1b80000000000000000000000000000000000000000000000000004ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bf603d3800000000309a900000000000000000000000000020a4c0000000000000a1478000000001d3b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004180d51bc127cc0000000000000000000000b3a240000000000000000000000000000000d4c99852d00000000000003ca5a000000000000000000f159b507450928000000000000000000000000002d2a30000000000000000000000000000000000000000000000000386ac000000000f2f7c000023e78000000000000000000000000000000071054000000000000000000000000000000000000000000000000000000000000000000000000000000003890e000000000000000000000000000b0b834f03000000000000000000d11c7075f00000000000000000000000000000000000000000000000000d0460000103af0000000000000000000000286990000214e0635480000000008240a363000000000107d3833640000000000000000000000000000000e00c4000000000000000000000000000000000000000000000000000003096100000000000000100c0000000000000000000000245fc0000000000000000000000181e90000000000000000000000185e8000000000142a5c233c2448)))) else (if j<31 then (if j<29 then (if j<28 then 0x84c740000c27598c000000000000000000000000000000000000000000383b400000000000000000000000000000000000000000000000000ccc744654000000002037a0000000000000000000000000000000000000000213b10000351f3a05bc000000000000000003ce41000000000000000000000000000000038429000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e46a07640000000000000f14f7d41600000000000000000000000000000000000000000000000000000044b68012f0000000007409c000000000000000000000000000000000000000000000000000000000000000000002f78000000000000083c6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e290c0000733fc1229000000000009b4000000000000000000000000003928400000000053be4119000000000000000000000000000000000000000000000000000000000000000000000000000000000060b7d8dea000000000000000000d3c880000000000000c08d8000000003c4a500000000000000000000000000003c240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c38e0000000000000000000000000000000070d4800000000000000000000000000000005447400000000000000000000000000154cb0000000000000354c700001002a0000000000000000008289ace9a000000000000000000000000000000000000000000000000000000702480000910580000000014443613d0000094108000000000000000000000011918000000003135c0000000000000000000000000000000000000000112dc00003036000000000000000000000000000091b70000000000000000000000070f700000000000000034ac0000f458c0000000000000000000000000000000000000000c2ae40000000000000000000000000000000000000000243740000000015185000000000000000000e3ee000000000000000000000000000000000000000000000248d600000000000000000000000000000000000000000000030f940000000000000000000000a04e8000083554435400000000000000000000000000000000000053114000000000000000000000001088000000000000000003459d000000000000000000f3697c82f000000000000000000000000000000000000000000000e43840000624ac0000000000000000000000000000000347e44b420000000000000007eb000000000000000000000000000207240000615b80000000000000 else 0x10a84ccc00000000000000000000000000000000469800000000246530000002f8000000000344c009f0000000000000000000000000000000038322c0ac0000000003c636000008cb2452400000000000000817400000000000000000000000000010e31000000000000000000000031425000000000000000000f353d0ce10000000000000000000000000000000000000000000000000000000000000000000050d500000000000000000000000000040eb807690000000000000000005062000000000000000000000000000000000000000000000000000000101a65169dc9eb00000000000000000000000000000000000000000000000000000000000000000000000043df80000000000000000000000000000000d1f780000000000000f25ec000000000000000002d352a26240000139f0000000000000000000000000000000000000000073613055b000000000b3608000000000000000000000000000000000000000000000000000000000000000934900000000000000000000000000000000000000000000040b2c00000000000000000343f780fd4000000000000000000000000000000093b4e411b0000000000000000000000000000000000000000000000000000000000000000000151f6b1d90000055110000000000000000001d35d951080000000000000000000000000000000616080000000000000000014b7500002d1640000000000000000000000000000000000003004400000000000000000000000000000000000000000000391e300000000000000000011900000044b0000000000000002423c0000000000000204200000000000000000029479000000000000000000000028e59000000000000000000000000000000000000000000000000000000000000000021a25007e41ac0000000029364817640d0d000000000000000000000000000000000000000000000000000000000034fe300000000000000000000000000092f54000000000000000000000000000000000000000000000000000000000000000000000003ca00f025c0000207dc000000000000000000000000000000000000000000000000000000000062ff000000000000000000000000000000000000000000000346340000000000000112450000000000000000000000000000000000000000080c3000000000000000000000000000f39000000000000000000000000b2e140000000000000000000805e10700000b21b0000000000c2d760f80000000000000004a08000000000000014fd800009004c0daa817e000000000000000000000000000000000000000000000000000000000000000000000000000009179400000000) else (if j<30 then 0x28e575263d0c6261140000004acc0000000000000000000000000028f380000000004174504b8000000000000000000d000c000000000c76a000000000733f40000000000000000014684000030fa7000000000000038a8cc342c0000000000000000010738000000000000000000000000000000000000000000000000000000000000000000000000a1850cc28745d90c63f19d40000000000000000000000000014f7400000000000000000000000000000000000000001082b000000000000000000000000000000000000000008023000000000131f80000000000000000000000000000000000000000000000000000000000000000000000000e72800e00000b0f7400000000000000000000000000000000000000000000000006470c000000000000000000000000000000000000000000003cf8cf222c0000000000000a0644000000000000000000000000000000001af40000000028cbf000000000200c8000052fac0000000000000000000000000000000320780000000024d7c952500000000000000000000000000000000a490c000000003cf3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115c80000000000000000000000000000000d13c4000000000000000003827214818000000000000000000000000000000000000000000000000000000000000000000000000008b000000000000000000000000000000000000000024877223cc0000c27a8000000000000010e54000000000000000000000000000000000003cef400000000000000000000000898200000000000000000000000000073cc000001481c11da000000000000000000000008a0300000000000000000000000000000000000000000000041ccc000000000000000000000000000000000000000000000000000000000000000000094d34000000000000032efc0000000000000b2b58000000000000042550000000000000000000000000000000090864000000000000000000000000003caa500000000000000000000000000000000000000000000000002c63d000000000b0608000000000000000000000000000000000000000000000000000000000000001c58f00002ca86000000000000000000000000000000000000000000000031c2850a00000000000000000000000000000000000082d180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c14a40000000000000000000000f37040000815a4000000000000030328000000000000000000000000000000022eb9457600000000024c3c00000000300cd00000000000000000000000000000000000 else 0x354e900000000000000000023a040000320d80000000000000613ac0000000000000000000000000000000000000000000000000000000000000034e4e00000000000000000000000000000000000000000000000000000000001c1f680a540e7900000469a000000000000000000000000000000000000145bc00000000381b8000000000000000000000000000000000000000000000729100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1a1400000000000000000000000000000000000000000000000000000000000378400000000000000000000000000000000000000000000000000000049b000000c00c000000000000000000e45ac00000000000000000000000000000000000000000000000000000000000000191de000000000000000000000000000333400000000000000000000000000000000000000000d09880000000000000000000000000000000000000000000000000000000000000000000000020f1700000000000000000000000000000000000000000c82e00000000000000000042b0a837900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001101000000000000003484a00000000000000000000000000000000000000000000000000000000000000000000000021d0c000000000000000003d158847e144b5000038d5a000024201000000000000019264000000000000024ca30000000000000000000000000000000000000000000007215c00000000000000000000000000000000000000009024c000064378000000001149a00000000000000000000000000000000000000000000054f680000000000000000000000000000000000000000000008a9ba1648000000000000000003921c54a1743a100000000000000000000000000000000000081098000000000000000000000000000000000000000000000000000000000000000000000000c0b20000000000000100300000000000000000000000000000000387cb00002c08400000000000000000031c340000000000000024280000000034d95000000000000000000000000000000000000000000000000000000000000b69000000000000000000816b0000000000cda9000000000000000000000000000000000000301cc000000000000043b440000000000000000000000000000000943fc000000000000000000000000000000000000000000003ce93c4e05109300000000000000000000000000000002c7ef00000000000000000000000000000000000000002cf99000034b7e000000000000000000908c00000000000000000000000000000000000)) else (if j<33 then (if j<32 then 0x23330000000000000000000000000000000041c3c000000000000091cb80000000000000000000000000004e650000000000000343b2810d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003883ba02c0892100000000000000126e000000000d0b94000000000000000000000000000808200000000000000000000000000000000000023f0800000000000000000203da00000000000003cde800000000000000000000000000000000000000000000000000000070f88000000000000000000000000000000000000000000000000000000000000000000000000000014b280000000028930f09180000000000000e19b8000000002d1f2000000000000000000000000000000000000000000000000000000000000000000000785f1718000000000000000000000000001872500000d0a400000000000000000000000000000000d4a2000000000a3e8c0000a4d080000000000000449f00000000000000b3eb0000000003807d000000000000000000e52080000000000000000028313536980000000000000020b0000000002477800000000080268c5170000203c800000d28c000000000000000000000000000000000000000000000000000000000000000504340000000000000f1d7b06378010c0000336ec000000000000000000000000000000000000000000000000000000000000000000000000000013df0000000000812513620000000000000000000000000000000092bf6d05000000000000003438ba527705a8000025131000000000000000000425d40000000000000000000000000000000000005340000000000000000000000000000000000000000000000e40380000000000000000000000000000000000000000000020981000000000650ac000000000000000000000000003d1fe724e80000000000000000000000507280000000000000000000000000000000d3e000000000000000000000000000018ece000000000000000000a1c4c0000000000000338380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000730b0000044b3c00000000000000000081ea000000000000000000000000000000000000952494b2d00000000000000000000001d0d300000d2b4000000000000000000000000000000000000000000000631bc0000000000000000015324000000000000000000000000000000000000000000000d35f40000000000000435758d750000000000000000000000000000000002bb000000000000000000000000000000000000000000000e1e4400000000000000000000 else 0x1023525364000040af0000000000000000000000000000000034ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038eee0000000003058800000000000000000210a100000000090a6483ca00001d10c0000000000000000000000000000000000005348cca3d00000000000001c75200000000000000000000000000000003423d0000000000000000009513c000000000000000000000020b300000000000000000000000e4b10000000000000000000000000000000000000000000000000000000000000000000000000000000001934f000000000000000000000000000e31500000000000000000000000000000000b49980000000000000000000000000000000c4eb4000000000000000000000000000000000000000000000000084d8000000000000000000000000000006de000030f75000000000000000000000000000000000000e52c000000000000000000000000000000000000000000000000000000000000000000000000002220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006302c000000000000000001cb4900003c2c0a294c0000000034ac1000000000000000000520a4000000000000000003cc6700003d31900000000000000000000000c44400000000000001408c000000000000008eb500000000000000000000000000000000000000001943900000000000000000000000000000000000000000d00dc158381c600000d0b3b4a7c0000a500b870b10e900000406900000000014cc40000000000000000000443c0000000000000000000000000000000000000000000000000a48000000000000000000000000529e00000000000000000024e90000000000000000b0a000000000c03398217a1e2f923600000000000000000000000000000000943d0000000000000000000000000000000000000000152b900000000000000c18900000000000002d1e400000000000000000000000000000000000000000000000000000061f88000000001451400000000000002896c40662caac000000000f1bc407730000000000000000000000009d9000000000a1610000000003d3a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1298000000000000000000000041ca00000000000000000000000000018fd4000020ad2000000000a24780000000000000a3c40000000000000000000000000000000000000000000) else (if j<34 then 0x8717000000000d323800000000000000000353a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a8d00000825600000000000000000040563c80941c8c000000000c2110000000000000000000000289550000093d400000000000000067d000000000000000000000000000000000000000000000000000000000000000000000000a18b4000000000000022f9400000000147210000000000000001ce0000000000000345d300000cc0200003534a00000000000001d1cb0000000000000000000000392600000211ce000000000000000000000000000000000000000000000000000000000000000d2335536d000000000000000000000000000e4fb40000c21300000000018bd361b4688a0006700000000004559000000000a4c7c000000000000000000000000000000000000000061036ccb900000000000000000000002cbc70000000000000242d2c1aa80000000000000d0c78000000000000000000000000000000000000000000000000000000000000000000000001c80131b98000000000000000000000033f9c0000000000000000000000000000000106280000529dc0000000000000000000000000000000000000000000000000000000000843080000000000000000000000000000000000000000000000000e3fec0000000008b0500000000000000000062be148b1000000000000000000000000000000000000000000000000000000000000000000004ebb000000000000000000b2f8c0000000008ec000000000000000000000000000000000000000000000020827cc9f00000d23e0000000000000000000000000000000292e153f98000000000000000000000000000000000000000000000000051e680000016e8000000000000000000000000000000000000118f0000000000000000000000000000000000000000000000000380ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042b100000000000000000000000000000002916c051540000000000000000000000000000000c173800000000000000000000006463000000000300cb00002884f00000000000000000000000000000000000000000000000000000000000000074a964731840c00000000000000e43e80000000000000000000000000000000000000000000000000000000000000000000000000000f3a7c0000931dc0000000000000000024b9b000004a8f000000000000000000000000000000000000253340000e23940000000000000000000000000000000000000 else (if j<35 then 0x8874315c4c01000000000000000000010a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045560000045830000000000000000000000000000000000000000000000000000000000285110000000000000000000000000000000000000000389dae4b3000000000149a8616b4000000000000000000000000000000000002424cd2518ccf9000000000000000000104e4000000000000000000000000000000051bd0000000001531a00000000000000000000000000062c3c0000000000000316d40000000000000000000000149440000807fc000000000000000000000000000d30000000000000002541d517600000000000000000000000000020ce300000000000000000000000000000000000000000000000003cc4ef4b5211d9e2f280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f600000000014f32a50340000000000000000000000000008b6a000000000000000000000038f4d000000000000000000000000000d0d2dc28f00002512100003ce3e00000000000000000000000000000000000000cfc0000000000000000000000000000000000000000707c4d1df23d7e116000000000000000000000000000000000000000000000000000000000000000000001d01700000000000000000000000000000000000000000000000000000033c780000000000000000000000000000000000000000000000000206480000000008de5000025032000000000a36b8000000000000000000000000003452213c50000023d82c8ed000000000e3e354a98e14ac0000000000000c4fa00000000000000000025125000000000000000000000000000c199714dd000000000000000000000000000000034f7f000024e4a000021419000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c1400000000000000000000000000000000000000000000000002cc18a1bdf4070000000000000000000f364d88c1e372000000000000000000053cb50780000000003144a000000000532a40000000000000000000000000000000d51cc000000000000000000000000000000000000000010e774af3000000000000000000000000000000000000000000000000028445d3d8c00000000000000000000000000000000000011a10000000000000000000000383cc0000000000000000000000000000000190cf00000000000000000000000000000000ceac00000000000001477d00000000043ac400000 else 0x2d3a00000000000000000000000000000000000000000000000000000000000000007536c000000000000092454000000000000000000000000000000000000836e00000000000001c7530000000000000254090000000000000000000000102310000000000000000000000000001366400000000081c50000000000000000004024000000000002660000000000000000000000000000000000000000000000000348aa000000000000000000000000000000000000000000000a3498000000000000073b8091450000000000000000000135c00000000000000000000000000000000000192ef000028157c4084000000000000000000000000000000062d00000022340000000000000000000000000000000000000000000000000000000000000003cdc5000000000000000000000000000000000000000000000000000000d1bc80000000000000000004fa6000000000000000000000000000000000000000000000000000000000000000000000000000000000f3d440000000000000b3540000000000000000001c2b800000000000003c425102280000000000000000000000e2ce80000c09cc0000c44d58f1d00003cad7000000000000000000000000000412a8000070314000000000000000000000000000000000000000000001d3ab9192c00000000000000000000000000213bd0000000000000000000000000000000000000000000000000010a600000000054a6887d000000000000000000000000000062cc1d04700000c12c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c19068c7100000000000000000000000000000000000000000000061eb000000000043aa000000000000000000000000000000000000000000000717580000000000000b5198000000000000000000000000000000000000000000001107200000000000003063c0000205900000000002298c0000000000000000000000616500000000000000000000000000000000000000000000000000000000000000000000000000000000014382000000000000000000135780827000000000000000000000000000000000000000000000000014c9700000000000000000000001806411b680000000018cad0000000000000000000000000000000240340000000000000000000000000000000000000000000000000043a90000294e8d2e94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081c140000000000000e30980000535600000c0e5c000000000000000000000000000492e415b00000d13de82634025a8efa00002)))))) else (if j<54 then (if j<45 then (if j<40 then (if j<38 then (if j<37 then 0x13e080000000000000020880000b3b240000000000000000000000a39440000000000000945300000000000000000000000214f8000020a1c0000000004ace000000000000000000a26ec06f000000000000000000000000000000000c225213d80000d22f0000000000000000000000000001815600000000000002478800000000000000000000000000000000000000000000000003006fb4cf8000060668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6010000350e800000000000000000000001c131000000000e179c000000000000000000000000000000000000000000000000000000000000000000000000000070534000000000000000000000000000c1c8000000000000000000000000000000000000000000000000000000248440000000000000000030448000000000000000000000000000120680000000014226f1707505f000000000000000000000000000a027400000000000000000000000000101fd00000000000000000000000000024e340000000000000000000000024940000000000000000039064000000000000000000000000000000000000000000000000000000000000000000000000f2b1c00000000000000000000001381185b600000000000000000000000000000000000011ecc0000000024716801840000000000000000000000000000000000000000000000000000000000d0854000000002066600000000000000000000000000000000000000000000000002c593000000000000000000000000000b37fc0000000000ca40000000000000000000000000004199c00000000000000000000000000388db542ca91e900000000000000000000000000000000000000000000021355d0920000000008136e06bbf268690a50000000000000000000000151a7e287bc0f9000000000000000000000000000000000000000000000000000000000014d330000000000000000000000000000000010380000000000000000000000000000000000000000000000000000000000000000000148ba00000000000000000000000000000000000000000000000003c902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3a580000000000000000000000000000000b3170476d00000000000000000000003907b3209000000000086ed00000000000000000000000000000001915d02f300000000000000000000000000000000000000000000000000000000000000000000a1134d008000000000000000000000000000748c4000000000000000000000000002c332000000000000010f41000000000000000000000000000000000000 else 0x93ec000000000000000000000000000000000000d36c4000000000000013bdc0000000000000000000000f42c00000c2b1954450000000000000000000000000000000000000000050e3000000000000000000000000000000000000f1328000000000000000000000000000000001368000000000000000001c883000000000000000000000000000000000000f17bd04b6000000000000000000000000000b10e4000051984000000000000000000000000000000000000000000001949e000000000000000000147e8000000000000013fd0000000001c95f00000000000000000023fe4000000000000000000000000000000000002c6b7000000000000000000000000000727f80000000000000000000000000000000000000000000000000a45100000000000000000000000000000000000000000d4ed5497f333290b87718ec00004201c000010b280000000000000000000000000000000000000000439980000000000000741f80000000000000000000000000018ca200000000031f34000000000000000000000000000000000000000000000ca2c512080000c482e9374000000000b3cf0000043c6b459100000000000002cd04000000000000020cd8000000000d16b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108a3000000000000000000000000000c38bc000000000000000000000000001cbb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf4a000000000000014843c4a1c0000000000000c36e40000b16a80000e482800005400c0000000000000000000000000000000000000000000000000a4b1400000000000000000000000000052b7000000000031ac82d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009af00000000000000000000000000000000000000000000000002d3ba000000000000000000000000000000038bb160e1a911e00000000000000d02aa5330000000000000000000000000001ce63000000000000000000000000000000000000000000000000000000000000000000000000000018349000000000000000000000000000000000000000000000b16f00000000000000e52b00000000000000000034488a1ee400000000000000000081b483e400000000000000000000000000000000000000000000000000f1e78000000000000000000000000000000000000000000000000000000000000000000001d67148ad09d800003258283bb2245c46a300003c79f0000000000000000000000) else (if j<39 then 0xe2a918ae1841380000000024b70f0dc0000000000000000000c8e0000000000000000000000000000000000000d13f0000000000000000000000000000000000003870af077c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc59e0c99d46b71f200000000000000000000000000000000000000000734b80000000000000000000000000000000000000000000000000f1dc80000000000000000000000526340000000000000000000000000000000000000000000000000000000000000000000000000000815c00000000018f0a000000000000000000000000000000020f01000000000000000000000024f040000000007293bcb195018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306c004154000000000000000000000000000000000000000043df40000000020cd3000000000000000000000000cec00000000000000000000000000000000d3c8000000000000000000000000000922dc00006040c0000b3ffc000000002ccb10000001320000000000000000000000000004426b02c300000000072384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9c10000000009202c0000000000000000000000000000000b19300000000000000000000000000000000000030d790000000007197c00000000000000000000000000288f1000000000847f00000000030dc900002093b000000000000000000000000000000000000000000000000000000000000000000018ac5000000000000000000000000000000000000000000000000000000000000000000000000000000000000034b9000000000000000000000000873b000000000000000000000000000000000000000000000442780000e2e644ea20066d8de9235000007000000000000000000043e0000000000000000003876cb16140000000028e74000030c4f000000000000000000c28a400000000000000000181dd000000000000000000000000000e15100000000000000000000000000000000d05f9491b74e400000000000000538cc000074240945a00000000000003cb9a83cd40000545a800000000000000000000000000000000000000000000000000000103ff706640000000000000000000000000000000000000000000000000000000000000000000628d8000000000000000001d0b500000000000000000000000000000003ccea000000000000000000000000000000000000000005408000000000c18414bf8000000e3a00000000000000000 else 0x2c04700000000000003cad50000109c200001490d0000000000000000000000000008359c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000313de000018167000000000000000000000000000000000000d10c40000000000000000000000000000000000000000000000000000000000000000000000000000a2de000000000000000000387b70000000000000000000000111be000000000000000000042080000000000000000000000000000000000030024000000000c285b8b3d000028f9f82e554a7a000000000800ed8390000000000000000000000000000000000000000000000c1aa40000000000000000000000000000000000010278000000000e12934fee7006c000000000000000000000000003d14b812bc0000000000000000000000000034ddf000000000000004735c397c0000f269000000000284ef000000000000000000000000565000018ba9000000000000000000000000000000000000000000000607480000d19380000000000000000000000000000000000000000000000000a2c9000000000041c30000000009466400000000000000000000000000000000000382a300001c297000000000e367d49ddf357c000043ca00000b1188000000000000000000000000002914e00000000000000000000000000000000000042fb4000000000000000000000000000000000000000000000000000000814a000000000000000000000000000000000000000000000000034851000000000000014b5064c280000c3370477000000cc52000000000000000000839e80000000000000000000000000000000000000000000000000a3b180000e23fa03b0000000000000000000000000000000000000000000000000034ce9000000000505b8000000000000000000000000000000070460000043e800000611300000000000000000019084c12780000000000000d19b400007249c0000b3f1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce8a00000000000000000052e7c000000000000000000000000000000000000000000001c6eb000000000e117a50cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0bfc0000000000000000000000c26b8000000000000000000000000000000000000000000000000000000000000000401c000000000b0ee000000000000003433000000000000000000312e6000000000000000000000000000000000000000004fb0000018524000000000000)) else (if j<42 then (if j<41 then 0xaf000000000000006373800000000000000000000000000000000000000000000146cc000000000a49e00000000030c2f0000000000000284c30000303fe000000000000000000000000000911800000000000000000010d6c000000000000000000000000000000000000432a0000000000ce9400000000001b0400000000000000000302060000105a5000000000000000000000005296000000000000000000000000000000000000000000000000004df7000000000000000000000000000000000000719c00000000000000000000000000000000000000000000000000000038f2d000000000e3d10000000001c8ef00000cb7d000000000000000000000000000000000000000000000000000000000000000000000000000000000852f00000000000000005b4000034e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c36a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c33700000ced40000000000000000000000000000000000009283800000000000000000000000000000000000000000000000000000000000000000000000000000000000002351c8f34000000000000000000000000000000000000611e00000000000000000000000000000000000000000000000000000000000000000000000020cd100000000011a800000000000000000000000000000000000000000000000000f29600000000000000a3a900000000000000000000000000000000000000000d2f810c12000000000a234800000000000000000044ba21f0c0000000000000000000000b3cb0000000000000000000000064bf7405d000000000000000000d0f64000000000000000000000080d540000000000000000000000000000000000000000e2c94000000000c04a00000000000000000000000000000000000000000000000c3c0000000038b5a000000000000000000000000000000000000000000000000024f5600000000000000000000000000000000000074ef8000000000000000000000000000000000000000000003453c00000000000000000000000000070cf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073cd8000000000000000000000000001425f0000000000000000000000000006107c0000000000000e27a40000000000000000000000000000000000000000150578bb014d180000f19080000000000000000000000433f000000000000000000000000000000000000000 else 0x97d000024028e13a40000000000000000000000000000000000000000000000000000000000000000000f36bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cbf100001904b00003cbe20000000000000000000000046540000000000000000000000000000000080ad00000000000000000000000000044ea80000f16340c39603d3814fe0768000054ef000000000000000000000000000000008041c0000000000000000000000000004bb3000000000000000000a500c0000000000000000000000601140000000000000000000000000000000647740000000001483000000000000000000000024aba00000000000000000000000000000000000000000000000000000000003cc75000000000000000000000000000000000000000000d9e00000000000000000000000000000001d31b00002109842e500000000000000245ec00fa00000000000000000000000000000000000000003c51f00000000000000000000000000000000000083ab4000000000000080ad8000000000000000000000000000000000000000000000000000000000000000000000002d3d7000000000000000000000000000000000000000000000000000000000000000908808e92000000000000000000000000000000000000000000000000000000000014241000000000953ae87b500000000000000000000000000000000000000000000000000000000000000000000000000000000022a4400000000000008403c00000000312af00000cbbe000000000000000000000038c4361104000000000000000003c7d600001945000000000000000000052d70000000000000041ac0000000002ca24000010ff7000000000000000000000000000000000000000008a1d0000000000000290d9d1c53942600000000000000000000000000054e0c000044e90000000000000000002cee100002c7420000000000000045bb8123c000080d3205550000351080000000000000000000000000000000000000099c881d00000000000003121900000000000000000000000074b000000000c1c88000000000000052f100000d3d1c000031e94000000000000000000000000000000000000000000001c150000014296000000000000000000000000000b3d000000000000000b08680000000000000000000000534600000000000000c4c140000f1b4c00000000000000000389a5000000000e0c9c000000000000000000000000000000000003cbec0000000000000000000000000000000000005488d878f000000000000000000b3516cbac00003938b00000000000000000000000000000003867ba01a50f8300000000000000000000000000000000000000000000000000000000000000063) else (if j<43 then 0x38cf8c2590000000000000043c18000000000000000001cea972e3b82a800000000000000000000000000000000000000000000000000000080a440000000000000000000000000000000d32f00000d40d4000014f480000000000000000000000000000000841d40000000038b01000000000000000000b39ec000000000000051efc0000000000000000000000c2d34000000000000000000000000000000000002c00a000000000000000000e02800000000000000000000000000000000000000000000000000c06bfcf96a32680000d14100000542d8000000000000000000000000000000072b6000000000000000000000000000000000000000000000293c7000000000f1f094b26c2e340000000018ce70000000000000000000000000000000144d192123ccb400000000000000000000000000000000000000000000000000081500000000000000000025218000000000145900000000000001828a00001ca9e00000000000000000000000000000002055300000000000000000000000000004c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130c8000000000000000000000000000c37300000000000000000000000000000000000000000000000000000000003862400003889e000000000000000000000000000000000000000000000000000000000000000000000000000028f650000314b30000000000526c0000c07f0000000000000000000000000000000000000000000000000000003888400000000000000000000000000000000000000000000000000000000000000000000000000002917f00000000000000000000000000000002cc3600000000074288000053ae0000000000000000000000000000000000002428e000000000000000000f3e100000000000000000000000000000000d114c00000000000009228800000000000000000000000288c0000000000000000000000e527c000012bfc0000e448c0000000000000930b400000000000000000144ea00003013c0000000000000000000000000000000000000000081b1000038e47000000000b50e80000000000000000000000000000000000000000000000000000000000000010d96e52d20c4700000000000000000000000000000002c65a00000000000000000000000d4a542c7000000000347d800000000000000000000001cd1c00000000000000000000000000000000000000000d47f22bb80000f43f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031339000014 else (if j<44 then 0xc22e40000000000000000008e5c00b500000816f8000000000d45d00000000010fa4000043650000000000000000000000000000000000003452650adc0000000000000e0cbc0000000000000c189c000000000000000000000021b38000000000000082fa0000000000000000000000000000000000000000000000000000003871800000000000000000000000000000000000000000000000001547200000000000000cb4c00000000000001814e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a564c6a000019113a4dac000012234000000000000000000000062788000000000000000000000000000000023798000000000c7ca81a34000000000000000000000000000000000000000000000000053ad8000000002c88200000000000000000000000000000000000000002cd1b000000000000004db3000000000000000000000000000000000000000000000e4aa4000000000000000000000000000000000000000011f5400000000000000000000000000000000000000000000000000000000000000000000000094d5000000000023d800000000000000000000000000000000000000009232000000000000000000000000000391a400000000000000000000000000000000000000000000000000000000000000000000c6fe00000000000001c026000000000000000000000000000000000000000000000000000000000000000b52a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001448e000000000f38250f8e000000000000000000000000000d0dc8000093d4000000000000000000000000000000000000000000000000000000000000000307ff00000000000000000000000000000000000000001d3fe61384000000000000000000000000000000000002514800002844a80e38000022e3c0000000000000000000000000000000000000000000000000000000000700f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004de000000000000000000000000000354e100001d0b400000000000000000000000000000000000000001054b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004512c4ecc000021c64000000001cda3d126b406a619ac00000000000000000000000000289d0000000000000000000252f800000000000000000000000000049260000000006455c0000041f5d3630000287ba115730cb8c362c000080e1c0000000000000000000000b1fd800000000000000 else 0x1007150b7149c400002c709000000000000000000326f80000000000000000000000000000000000000000000000000000000000e03ec00000000000000000000000000000000000000000000000000000000000000152c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001839e00001878200000000000000000000000000000000000000001828400000000000000000000000000000000000081ff4000030d080000000000000000031290000000000000000000000000000000000000000000000000000000000000000000000000616800000f064c0000000000000e1d400000000000000000000000115500000000000000000000000000000000000000000000000000000000000000000000000000000b137908c0210080000000000000000000000000008371000000000000014a0800000000000000000000000000000000000040b6400000000000000000046800000000000000000000000000000000303ee000000000000000000000000000700cc0000000000000000000000000000000e474c000000001c2d5000000000000000000000000000000000000000000000000000000000000000000000000000000000103b0000000000000000003448c93de682430000000000000342e2352b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d09b4e3c0000000000000000000000e4aac000000000000000000000000000000000000000000000000000000c00f00000000000000000000000000020da0000000000000011589c6e4000000208000000000000000687f503ac4a8000000000000004d9d000000000000031101118a4000000000000000000000000003468ee4dc44d54927e4000000000000000001cc7db40d80000a2ac80000000000000a1275c802e27b392e5000004d29820500000d075c00000000014bfc0c5c0000a3cf80000000000000000000000000000000000000000000000000000000000f0c940000000008730000000000000000000000000000000000000d28400000000000000000000000000000000501940000000000000000000000000038b93000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c38540000531100000a20a00000000000000932440000000000000000000000000000000000000000000000000402b09297000000000000000000b101c0000000000000000018607434ec00000000205e2000000000000000000000000000e1848000000000000000000000000000000000000)))) else (if j<49 then (if j<47 then (if j<46 then 0x24eba4207000000000000000000000000000000000000000000000906ec0000000000000b03440000000000000000000000000000000000000000000000000000034885000000000000000000000000000129580000000000000000000000000000000000000000000000000000000000000000000e253c0000000000000000000000000000000000000000e2fe80000000000000000000000000000000000000000000000000a51c1c27e000000000000004ba4350bc0000000000000000000000000000000000000000000000000000000000000000000e05300000000018f4200002c6170000000000000302a00000000000000000000000290e000003ce8f00000000000001d0e275000000000000000002568000000000000000000000000000000000000000010f180000000000000a292c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e29000000000000000000305ac0000019e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000091cf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d1100000000000001c178000000000c42de4d1600000000000000000000000000053b9c000000000000014f3c000000000000000000000092c7f4a1700000000000000000074f4c00000000384ff00000000000000000063fd40000000000000000000000000000000000000000c084c0000000000000000000000c434400000000000000000000000000000000000000000000000000000000000000289d1c0cf800000000000000000000000000000000000000000000000000000208aec48340000000000000000000000000000000000000000000014dd362b90000000000000000002403500000000073c900000000000000000000000000000000000000000000000000000030ce800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c23f000000000e09d0000000000000000000000000001c5d2028680000000000000f35f80000000000000306340000000000000815a800000000000004277c00000000345b7d35100000000000000000000000228fc00000000000000000000000000251f7000000000000000000000000000705dc00000000000009305e9060 else 0x411ec0000000000000000028ce600000000000000000000000000034ebc000000000000054ba8000000000000000000000000000000000000000000000000093208000000000000000000000000000000045213d2d60000000000000000000000000000000000000000000000000000000000043ef94f440000019d80000000000000000000000000000000517b40000000000000000000000000000000000000000000000000125ceccaf0000000000000304cb00003012e00000000000000000000000c062000020388000000000000000000f314c0000000000000000000000000000000000000000000000000000000000000000000000000f1c0000008ec00003cd3c00000000073c6400000000000000000000000000389c614da50115000000000000000000000000000000000000000014ff10000000000000000000000000000000000000055400000000000000000000000000146c6000010a110000000000000000000000000000000000000000008c91262c00000000000000000310f414bd00000000000000000000000000000000000000000e4e980000000000000000000000715760cde000000000000000000000000000000000000000000000000001271000000000b2ccc0000000000000802840000000000000742f20f91000000000000000000000000000000000000000000000e35180000000000000000028c93000000000000000000000000000c43700000000000000000000000000000000000000000000034ec400000000000000000000001460ca4784000000000000000000000021af9c307000000000939c40000751b0000000000000000000000000000000000000000000000000023ee40381000000000f1d980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029078000000000000000000000000000000000000128f80000306300000000000000b12b8000000000000000000000000000000000000000000000000000000000000000000000003c51900000000000000000000000000000000000063a140000014d80000000000000d0ec74f6c00000000000000000000000000000000000000000000000000000000000000000000000013ba000000000305da000000000000000000000000000000000000000000000000000000000000000000000000a537c0000908e3c68a62a740000000000000000000000813140000000000000000000000000000000000000000000000000000000000000000000000000000701300000000000000000000000a0cb40000000000000000000000000000000000000000000000000b31800000f435800000000000000000000000000000000000000000000000000000000000000000000000) else (if j<48 then 0x11150000000003c6ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d2200000000000001145b000000000000000000000000000000000000000000000a22fd821f000000000000000000000000000000000000000000000000000000000000000933800000e232c0000000018756000000000000000000000000000000000000000000000000000000000000000d4f0d873200000000000003d006000000000000000000000000000000024d2004bc8c22a8144c00000000143940000000000000000000000042d6000018288f303c000081fd4000000000000000000000000000d02242f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000007496c00000000281a3000000000000000000333b80000816fc000000000000000000000000000000000000000000000000000001909600000000000000000000000000000000808d000000000000000000000000000000000000000000000000000000000000000419280000f4a500000000000000000000000a464c0000000000000000000000010500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020afe000000000000000000000030f370000000000000000005366c000000003c5a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9240db0000000000000000000000085cbf4fe4000000000000061cdc000000000000042db40000000000000000000000000000000000000000000000000000000000e35880000000000000000000000000000000000000000000000000000000000d1730000000000000000000000000000000000000000084fb8820081d1800008265994e2c4558905bb2a2400003044400000000000000000000000000000000000000000000000000000000000000000000000000003138c000000000000000000000000000000000000000000000000000000000000000000000002450f423e000000000088df00000000000003cadd613c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000090604000000000000000000000000000000081be40000000000000b3140000000000000000000000000000000000000000000000000001fe0000034f3a0520f3ad00000000014da883ff347480000000000000000000000000000000000000000000000000390ee00000000000000000000000000000000000000000000000000000 else 0x91bb000035014000000000000000000000034e1334b6283de0000144cf00002033900000000082fb9894800003c69e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e08dc0000000000b83000000000b32f7020c000000000b0bee41d5000000000000000000000000000000004ada00000000000003144c00000000000000000000000000000000000022468000000000006c50b14000000002d0ec0000083f0c22f40000132ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002436d000030957a2b6f8b14f3e1509fc000000000000000000000000000000014ac400000000000000000092d28000000000000063cac0000000018619000000000000000000000000000000000000000000000000000000e3a3a50c6000000000000000000000000000000000000000000000000000000000000000908f8000000000000000000000020e000000d0f4c0000a14740000000000000e2f3b94ab0000000000000349b700000000000000000000000000000000000000000000000000000000000000000000000000003873a00001d025000000000000000000000000000000000000000000000000000000e023a02c400003477e614540000000000000000030ef6211270a1500000000000000000000000000000000000034e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d1e013ec0000822300000000000000000000000000000000000000000823740000000034a3300003c310000000000000000000f0c080000f12f8c4343037912e9000000000000000000000000000000038a380000194ba22d2c00000000000000000000000000002c900000000032670000000000000000000000033dcc0000f35eb13dd432740000000000000000000000000028f7b000000000000000000000000000000000000000000000247180000000000000000000000000004dca000000000000000000000000000000000000000000000000000000000000000000000000000038a34f24240000000000000747b00000737c8000000001cb730000000000000000000000000000000000000000000000000000000000000000000000000000000000000385000000000000000000003018c13c000000000000001930b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906a0000000000000000002cf5d000028248000)) else (if j<51 then (if j<50 then 0xa2c0000000000000000000000000000000b0ed40000000000000601000000000000000847f4000000002ce62000000000000000000000000000a00780000000000000000000000000000000000000000436c8000000000000000000000010bd785570000000000000000000000354140000000000000114e6000028d640000241b2000000000000000000000000000000000000e28f000000000000000000341cc000000000000000000000000000000000000000000000000000000000000000430780000000000000000000000000000000000000000000000000000000000000000000000028776000000000702be8b880000000000000000000000000000000007cf00000000000000000000001056d000000000c274c0000c10040000000000000000000000000000000000000000000000000d039800000000000004288000000000000000000000000000209fa000000000000000000a1e72d0b9000030c6c00000000000000000000000000000000000033ffa4a6600000000000000000000000000000000000000000000000000918b00000000000000000000000000000000000000000000000000000000000000000000000000000000000002cced000000000000000000000000000000000000000000000614ec0000000000000000000000747040000000000000000000000000000000000000000000000000f2f48000000000ccf494a180000a2cf00000e440000000000000000000308d800000000031de4000000003c4b000000000000003448194ec80000000014c05000000000000000000000000000f0e4c00000000000000000000000000000000000000000000243c7000000000000000000000000000000000000000000000000000000000000000c0b8c0000000000000000000000000000000000000000000000000000000000120d482be429ec000015148000000000000003968000000000000000000000010ac94f5e000000000000000000000000000f33c4000000000000000000000000003c91d000000000000000000000014e3b2258f417200002c3d500000000000000000000000000044de8000000000000000001cda711e0ec1d80000300140000000000000244170000000000000000000000000009485c000094d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a12000000000000000000000000000000000000000000000000000000000000000000000000000000900b2c0e700000000000000000000000000000000000000000000000000000000001456340ab8000000000000000002cd14000000000000000000000000000000000000f00d8000000000000000001092d00000000000000000022cfc00000000000 else 0x1c3c900000000031dec000000000000000000000000000000000000000000000ce5e644194b09407e4000000000000000000068fc2188c9f5000020a9600000000000001cbc8000034865000000000000000000000000000000000000000000000000000000000000000000000000000024fab000000000000000000106ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038870000000000d0e980000000000000000028d74000000000b05b000000000251b400000000000000000084e3acebd0000000000000000004107a91b791367142200000000000000000000000c6a5000000000313f80000000030d000000101ef00000000000000000000002ceda000000000000000000000000000000030edd00002052e000000000000000000000000000802980000a387b5065000000000000000000000028d380000000000000000000000000000000000000000000000000000000000000000000089f2000000000016a40000000000000000000000000038597b14e80000000000000000000000000000000538840000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2bc80000000000000000034f180000000000000087a100000000000000000000000000000000000000000000000000000000000000051cfb4bcd0000000000000108560000000000000000000000000000000000000000000000000094c5000000000000000000000000000000000000000000000000000000000000000000000000a4c400000000000000000000000833880000f43240000000000000000000000000018e03529f0000000000000000002118600000000000000000000000000000000000000000000000000000001e1c000000000000000000000001e8000006453c0000000034d1d000000000000000000000000000000000000b20840000000000000000000000000000000000000000000000000000000000000000000000000000742f8000000000000000001861f00000c37b000000000000000000000000000000024bbd00000000000001cbb6000000000435b4000074f30000000000000040e30072c00000000000000000000000000000001840c00000000000000000000000000000000000040aac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028fcb000000000000000000000000000000000000b3f380000e24640000000000000000000000c1714000020927518000000000000000000000000000000000000000000000000000000094a38041a0000000000000000000000000000000392f1000038771000000000b0) else (if j<52 then 0x10d03000014261000020fb2c05d4000000000000000000000000002487f0000000000000000000000000002024400000000000000000000000000000008294400000000000000000141c700000000000000000000000000000000000010553829ae289d85860000300b9000000000f182c000000000000000000000000000000000000000000000d2f300000000000000000094804000000000000000000000000000000000000000000000d21000001474a0000000000000000000000000000000000000000000000000000000000000000000000001430c00000000084a10000000000000000000000380f070c6c000000000000063f7400000000000000000000000482000000000310ef012590db000001c7f90000000000000000007175dc525000000000c4c88000000000000000000000000000000074d9c0000000000000000000000000000000c2bb0000000000000000000000000000000000000000041880000000000000071ab4404600000000000000000000000000000000000000000000081d100000000000000000000000000000000f38700000130700000000000000000010c1591a2000000000086d600000000025204000000002136800000000000000000000000928900000000032d5c000000000000000000000000000000054850000000000000000000000000000530d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053558000000000000000000000000000000000001461d00000000000000000000000cbda0297d48f5000000000000000000000000000000000000000000000000000000000000000000000000000034eae000000000000035331000000000000000000000028f4500003d041000000000000000000000000000000018c4c0000000000000000000000000000000000000000000000000000000000000000000305670000000000000000005147000000000000001224c0000653480000000000000000000000000000000000000000000000000000000000000000000000000000f1628000000000000000000000000000000000000000000003442403a200000d0709d4c8000000000000000000000000000000000000000000000000028e9d000000000a253087f20000000000000000000000000000000000003197b41bc00000000000000000000002137f0000112e8e47440000c466800000000051cc0000000000000000000000000000000000000000000000000002f400000000000000000000000000000000000071c0308ad00003416100000000000000000000000000000001931700002cb270000000007186d830500000000030bddc9f600000000000000000000000000082f980000000030b86000000 else (if j<53 then 0x353db0000000000000005e9138fc000000000000000000000000002d330000000000000000000000000000000020d76000000000647400000000000000000000000000000000000000000000000000000000000000000000526cc000000001c24e00000000000000000014edc000000000000000000000000000000000002c1eed4310000063b2aca6a0000000000000000000000000000000188d300000000000000000000000000000000000000000000000000000000000000000001854a000000000516e00000000000000000000000000000000e2c800000a25c80000000000000000000000000000000000000000000000000b3638000000000000000000000000000000000000000000000000000001122200000000000000000000000000000000000000000000084ff4000000000000000000000000000000000000000000000000000003c64700000000000000000000000000000000000000000000000000000000000000003b200000e481400000000107e6a06800000e04b400000000000000000000000000000000000193f01509c0000000000000000000000000000000000000000000000000000000000000000000000004044000034e0ff3614000063d54000000000000000003cc9b00003829800002494b00000000000000000000000000000000000000000000000000000000000000000000000000000464f00000000000000000000002800200000000000000000000003495c00000000000003450d000000000000020943c0cb80000d0215d053000000000000000000000000000423140000e0f04000000000000000002513a0000000000000000000000000008348400000000000000000000006400483f2000000000d0c7d4e2b00000c43d00000000000000000000000000000001cf62000000000000000000000000000000000000000030c5ee1a439019000000000000000000000000000145c4000000000c712000000000000000000000000000000000000a00a4000000000000000000000000000000023108000000002048300000000000000000091ac80000000000000000000000000000000000000000000000000c41a8000033190c2a143888000000000000000000000000000000000000000000000000000000000052170000000000000000000000000000000000001124c0000390e700000000000000000000000000000000000000000000000000000000000000000000802100000000000000000000000000000000000000000000000000000000ef6916e000000000000000000000018950000034d42000000000000000000000000000000000000945340000000000000537b8532f0000000000000000000000000000000000000000151c20000308440000000000000000000 else 0x182390000000000000000000000010ac00000ceeb801dc0000000000000000014f86000030b6300000000000000000000002020a000000000b19a00000000008b5d00001491400000000000000000000000000000001095d0000000000000000000000000000000000000000000000000000000000000000000000007146b01ec000000000000000000000000000000000000000000000000000000000000000000000000d0b74000000000000000000000000000000000000000000000000000000cacc5141c0000000000000000000000000000000000000000000000000a4d0c0000000000000000000000000000000000000000000000000a10180000000000000000000000000000000000010b45249f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341b3000000000000000000000000000232ac0000f3214000000000000000000000000000000000000000000001c366000000000000000000000000000000000000000000000e072e00480000000005428c0000000000000000000000000000000b4fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b2000000000000000000000000000386b9000000000000000000000000000000000000834c000000000000000000000000000000000000000000000000000000000000000347aa3365c0000000000000000000000352d80000844400000000000000000000000000000000000000000000000000000000000c4b3b035b000000000000000000000000000000000000000000000000000000000000000000000000000000000b3fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000e39200000000000000000030bd9a04fc000000000000000000000000000000000000000000000000000000000000000000000002d068d2370000000f000000000004d72000000000000030102000000000000000000000000000e09e40000000000000000000000000000000000000000000000000710b5cb000000000000000000000000310ad00000035663c3480e100000000000000000000000000000002c72f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0ba800000000000000000000000000000000000300efd34480000000000000000000000000000000f221c0000000000000000000000000000000000000000246600000a3530000000000000000000))))) else (if j<63 then (if j<58 then (if j<56 then (if j<55 then 0x8037a24f00000000000000a2ba892a1b24198fc50000000000000351ee0000000000000003cb000000000b18e00000000000000000000000f1100465d0000000000000000000000000000023c000000000000000000000000000000000000000000001936e000000000000038b8bc10e80000000000000215ac0000000000000000000000935b80000000000000000000000000018a6ce01080000408bc00000000000000000000000000000000000391f1000000000000000000000028311000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b2f00003cd19c08b713d60000000003322c000000001050500000000081ae0000060544c3b60000000000000000000000040bd000000000000000000000000000000035418000000000000000000000000000545700000000000000000000a9f000000000000000000000000000000000000000000000000000000000000000000000000b231800000000110560000000000000000000000084b9000000000000000000000000000000000000000000000000000000a3f940000000000000000000000000000000000000000000000000f51dc0000000000000000000000000000000000000000000000000b02fc00000000000000000000000000000000000000000000000000000000000000000000000201f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbf9000038d5300000000000000d0f00000000000000109bf00001822900000ccd5000000000000000000c3438000000000000000000000000002857e0000000000000000000000000008060f514a00002ca69000000000000000000000000000000000000000018fbc000000000000000000000000000000000000000000000000000000000000000000000000005f400000000000000000000000000014a0000000000046bc0000000000000000000000f1b2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280c1000000000e16780000000000000c03d80000000000000000000000000000000000028f6a0000000000000000000000000002179045eb000000000000000000000000000000019252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2e88000000000000074bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3eb40000000000000642a8000000000000000001c54f else 0x9d40000000000000000002231c00004008086dd000000000000000efb0000000000000000000000000000000112570000203ce00000000033a80d4ad0000000000000000000000000003523800000000000000000000000000289e18402c000000000000000000000000001c134000000000000000000000000000000020d7fc15d4000000000000000000000020b34000062bdc0e78001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014fa9000000000000000000000000000000000000000000000000000000000000000000014dd600000000000002c26400000000000000000000000000000000000000000000000002d15f000014dbd000000000000000000000000000000000000000000000000019212000000000000000000000000000000000000000000000000000000000000000052dc0000e1585942182f3c0000000028855000000000c1e6000005445e08fb000000000208740000000018d5b000000000000000000000000000000000000000000000825580000000020c13000000000c45180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e43f4000000000000000000000000003084244a7000000000000000000000000000246fa00000000000000000000000000000000000000000000010e4947e0511d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d16f5441300034000000000000000000000000000000000000000000000000000000000071ee00000000000000209480000000000000000000000000030984000000000000000000000000000000000000e0ca000000000000000000000000000000000000000000000106ff9204cc9fd00000000000000000000000000091339090f00000000000000000000000000000002880f000000000000024f77000000000000000000000000000000000000000000000000000000000000000000000000549380000000000000000000000000000000000000000000000000000000000a2ac00000000000000000000000b3fd80000000000000000000000000010e99b1958000000000000000000d30e000000000000000000000000000000000000000000000000000000f49fc435a00000000000000000000002d02e4333400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if j<57 then 0x9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf8b000000000442800000a4d41caa1e4e71546964d550315000000000b3acd883a000000000841fc0000000000000000000000000000000000000000000000000000000000948a80000000020a6f000000000000038f68000000000000000000600b4000000002922d000038518000000000000000000010668f5b000000000000000000000015179000000000000000000000000000000000000000030d0500003c3d200000000080d4c0000000000000000000000000000000000000000000000000000000000b0e3f4b6b00002cdeb00000000000000000000000000000000000000000000000000000013d840000000028db6116bc000000000000000000000000000000000003c255000000000000000000000000000000000000000000000000000000000000b7ac51ec0000000000000000000000000000000000000000000000000000000000d42500000000000000235c4000000000000000000000000002105c63d6a8e5d000000000000000000000000000000000000000000000000000000000000000627000000000000000000000000000000000000000000000014ec70000000000000000004140c0000b2524000052908000000000000022f74000061028000000000000000001517a00000000000000000000000000091dd0000000000000000000000000000c0c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002447f1513400000000000000000000000000192fbf46b4000000000000000000000000000000000000000000000000000000000000000000000000000000000c35100000000000002c08800000000063bcc000000000000000000000000000000000000000093b0c00000000208340000103d60000283a00000000000000000000000000002148c0000d49e80000000000000000000000535200000000008c37000018fb100001426800001490300000000000000000000000000000000000001d56869d206b8000000000000000001857900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000871500000000000000000000000000000000000000000000000000000021858000000000000000000000033930000000000000000003ce49f3c1c0000000008f0200001ccba00000000054304000000000000000000000000000000000000000020fa800000000183430000000000000000000000000000000284a900001d43400000000000000000000002517d00000000000000000000003060400000000 else 0xe22ed8fd300000000000000000000000000000000000000000000032dfc00000000000000000000000000000000000142c700000ca59000000000000000000000000000000000000b2cdc0000000000000000000000e33740000000000000c3aa000001266a4e7000000000000000000000000000000000000000000000000000000000003422b0000000000000000000000000000000042c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094f880000b39dc00000000253770000000000000000000000000008177c0000000000000000000000000000000f3f331142000000000000000000000000000000000000000000000000000000000000000000000000000008216a12f0000000001c17300000000000000000000000000000003058e000000000000000000f2f14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c303000000000000000000000000000000000000000000000e52e40000000000000000000000f126e501e00001cb6e00000000000000000000000000000000000000000000000000000000003835990d6000000000000000000152620000000000000284c9b12440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c8474dec0000d14a0000000000000000000000000000000000001c095d0d958dec00000059900000000000000000000000000000000000000000000050a3400006052c0000000000000000000000502e800000000000000000387ea0000000000000000000000182db000038626000000000000000000000000000000000000000000000000000000000024f4300000000000000000000000000000000000000000000000000000000002022e00000000000000000000000000000003436f0000000000000000000000000000000145fd000000000000000000000000000000000000000010269000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001301000000000000000000000000000132400000000000000000000000000000000000000000000000000000004fed31d300000e1b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d2aa502b8000000002054664a)) else (if j<60 then (if j<59 then 0x24f2180f4585c0b5028000090278000000000000000000000000000000000000000000000000000000000000000000041eec493d0000000000000000000000205ab000000000000004e87000000000000000000000000000000000000e3314000000000000000003c75b000000000000000000000000000000000000000000000a4c9400000000000000000000000000000000000000004425c00000000105ee000000000000000000b44ec0000000000000b00fc000000000000000000000000000000000000000042002c01900000000000000000000000000000000000000000000021398000000000000000000000012ff58ae7000000000000000000000000000831280000f3d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a9c00000000000002312c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090f9000000000000000000005080000000000000948dc0000000000000000000000715cc0000000000000a480c00000000000000000000001492c00000000000000000000000000000000000000000000000000000000000000000004497c00000000000001218f4d6b00000000000000000000001027a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b24a40000000000000a12340000b244400000000000000000000000000000000000000000000000000000202f9000000000000000000000000000000000000000000000000000000000000000000000000e46d40000000000000000000000000000000000000000000000000000000000000000000025600000000004e16000014bef000000000030c0000000000000092ee40edb000000000000000000416cb913e000000000000000000000000000000000000446a4000000000000000000000000000000000002805000000000000e0c000000000000000000000000000000000001ce43000000000d432f493f000000000000000000000004323a1d0000000000000000000282c200001c79000000000000000000000000000000000000000000000000000419e00003c250c233c0000000000000000008ef2000000000000000000000000000000000000000000000000000000e22a00000000000000000000000550a8000000000000000003011000000000000000000043b54000000000000000000000000000000000000000000003ce1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x11ca9905730501939d95360000000000000000000000001ef8000000000000000000000000000000000000000000000000000000000000000000000000c74e000000000d2b2948b60000088330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008035f442100000000002174000000000000000000000000003c530000000000000000000000000000000038f8100000000000000000042662c0a7b293c000000000000090ff000004077800000000000000000000000000000000000000000000000006358c0000000000000000000000000000000000000000000000000000000000000000000b3bf80000000000000d09b00000000000000e283c000000000000012a1388dad46c5c9e80198c00000000303cf000000000000000000417dc000044e540000000000000000000000000000000000000000000014b04000000000521480000000000000f3b5d04750000000000000000000000288de147ee8eff00000108a000000000a2eb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038d86000000000000000000000000000000008679d02d14306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010dcb000000000000000000000000000000004a71000000000000014cbe00000000000000000000000000004fa40000000000000000000000000000000751700000000000000000000000000000000000000260000000000000000000000000000e33c80000000000000000000000e275c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5395c0f8000000000000000000000028c550000393f700000000000000000000000135a43e698d3700000000000000000000000000053e74000013b340000000008aef0000000000000393b600000000000000000000000000000000000000000000000000000000002000100000000000000000000000000000000000000000000000000000000d7c04ac000000000000000000000000000000000000000000000e33ad8bd484bac000000000000000000000000000000070f5000004332c0000000000000000000000000000000000034a320217c0000000000000000000000000000000903940000000000000000000000000000000000000000000024b0b00000000000000000071fec0000d24800000000038fc8000000000000000000501ffd23b00000000000) else (if j<61 then 0x9534c00000000000000000346db335aa92e2000000000000000000b12cc0000049280000b4c70000000000000000003caf5d40800000000000000000000000000000000f4658000000000000000000000000000000000000000000000000000003059b751e0000052c580000121d8000000000000000000000000000000000000000000002030b00000000012e040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d44e00000000000000744500000212140000000000000000000000c1ec4000000000000000000000000000000000000000000000000000000000000003c8c300000000000002ccc100000000000001c6b1000000000000000000000000000000000000000000000000000000000014b38d51d0000000000000000000000000000000000000000000002c149000000000000038f0b000000000000000000000000000000000000000000000000004a7663b5800009044c00000000000000000000000000000000000044a200000000000003903f000000000000000000000000000000000000000000000000000000b3c7c0000f41e40000000000000000000000000000000000000000000000000b094fc5fb00000463e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e1700001c7ab000000000000000000000000000000000000000000000000000000000000000000000000609f4000000000000000000000000000000000000000000000000000000cc7a00000000000002508000001d4af00000000000000000000000000000000000000000000000000000000000000000000c48b000000000000000000000000000000000000000000000000000000000000000445940000000000000000000000000000000000000000000000000c2870000000000000000000000000000000071b0fc468b4bb0000000003c7fe00000000001ca40000000000000000024b3e000000000000000000000000000128840000d28240000000000000a006b8e68000000000000000000000000000000000000000000000000010a720000142fe44160000000000c30024f140000b3e900000000004dde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b28ac0000000000000000000000000000000000000000000000000000010c5892d580000000000000000000000000000000000000000000000000b38800000000034d9000000000000000000000000000000000000000000000000003822c00002c0d0a272000000000300a5000000000000000 else (if j<62 then 0x38f26000000000000000000000000000919cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388c2000000000000004245000000000000000000000000000000000000000000000302900000b27fc0000000000000117219345000000000000000000000004ae800000000051a88000000000000000000000000000000000000000000000000000002487e000000000000000000522380000000000000e2b78000000000000000000000094e840000000000000c11440000617c00000000000000000000000000000000000000000000000000000000000000018632000000000000000000b142c0000000000000000000000329140000000000000000000000000000000d06d8000000000000000000000000000000084be800005528400000000000000000000000000000000000000001389c0000000000000d46fd5132000000000006400000000000000000000000000000000000000000000000000000000000f41b4000000000000000001890700000000032a98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003126d00001d19400000000031fba0962000000000000034b3523e22d43ef44580000000000000000020652000000000c510400000000000001223c000000000000000003854e0000000000000000000000294e300000000000000000000000000000000000000000000000000000000000000000000000000000000064af4000000000000000000000000000000074afc0000000000000000000000000000000a4b5400000000000000000000000000000000000000000000000000000382d80000000000000000000000000000000000000000245b96446c000000000000000000000000000000065324000000000000000000000000003cfd6000000000f31840000000000000000000fe1000000000000000000000000000000000000000000000000000000000000000000004c490000000000000000000000000000207c0000000000000000000000000024fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4d100000000000000000000000e06e8000000000000000000000000000000000003d19e0000000000000000000000000000000000000000000000000000000000000000000304a734dc00000000034196000000000a0fe40000000000000015080000000000000000000000000000000000000000000008d15033c000002192246930 else 0xb262acf13000000000000038a020000000000000080fd000000000000000000000000000000000000000000000000000000f10c80000000020017000000000000000000000011376000000000809ec0000347a8000000000000000002c94000000000000000000000002c5d500000000064723cafb74700c6c5000000000000000000000000000809500000000000000000000000000000000000000000000000000000000000000000000000000000000008d130000105f200000000000000000000000000000000000000003c662000000000000034bf7000000000326f0000000000000000000000000000000000000000000003c6d5000000000b1bbc00000000000000000000000000000000000209de00000000000000000000000478e74f800000000000000000000000d07cc000000000000000000000000000000000000000000000000095080000000000000000000000000000000000000000000000000033fac000000000000000000000000000000080a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003123f000000000c22d0000000001000e00003524200000000000000000000000000022af0000000002d1d6000000000000000000000000000d07e9c96500000000000003867100000000000000000000001817400000000000000000000000000000000000000003cb36000000000000000000000000000000000000000000000f31e388e4000038a67000000000000000000000028d9a122900000435bc000000000000000000000000000000000000000000001c159000000000000000000000000000000000000000024933000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a42ac000000000000000001c57a000000000000038d65000000000000000000000000000000000000000000000000000000000034195000000000000000000000000000000000000000000000b53394c9900000cd4a000000000000008caa00000d08d0000000000000000009177000000000000000000000000000000000000000000000000000000000000000386b500000000000000000092329c47a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d240000005749022400000000000000000000000302003a800000000000000000000003cb60000000000000000000000000000000000000000000000000000000000000000429b5111500003ca5000000000000000000033a70000000000)))) else (if j<67 then (if j<65 then (if j<64 then 0xc0000c37bc000000002942d00000000004c50000043d300000000000000000000000000000000000000000c2bc40000000000000804f800000000307d400000000000000000000b840000000000000000000000d4e0000000000000000000000000000101ad000028320000000000000034839000000000000000000000000000000000000000000000000000000000000000000000000146880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038859000000000000000000b22af069c73b8c000000000000000000000000000000000000000000000000062ffc0000000000000000000000000000000000000000000000000000038b47000000000000000000000000000e1ff3126191f0248170000000000000000000000000000000000000000000002019c0000000000000000000000000000000000000000116d00000000031150000000000a06b00000c50d7d4b1000000000000000000000000000000000000000000000000000000000000000000000000000000000247980000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4b480000000000000000000000000019028000000000000000000000020147000000000832c0463300000000000000000000000000000003902451e040000000000000000000000000000000000029493e3418000000003095100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b94000000000c1290000048d9000000000000000000000000000000018b1eb44240000d48900000000028c0900000000000003494d000030939000000000000000000000000000000000000000000000812640000000000000000000000c134c0000723a00000000000000b0ba400000000184f3000000000511ac0000f3a5c000000000000000000000000000000000000000000000000000000000031197c49cc04100000000000000544980000000001120000000000000000000e3955820200000000000000000000000000000000104d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a39589086844a0000000000000000000000000000000000000d1b90000000007248c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a7e00000000000000000000000000000000000054dc8000000000480e else 0x3c6f6000000000000000000b18e60dcc00000924800002070e00000000000000000000000000000000000000000000000000000000002c009000000000000000000000000000000030aae00000000000000000000000000000000000000003862f000000000000000000717240000212800000000000000000000000000000000000000000000000000613d4000000000000000000000000000000000000000000002c850000000000000000000000000000000000000000000000822c0000040cec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f900000000000000000000000000000000000000000000005062000000000000000000b30d0000000000000000000000040c380000000034f2e000000000000000000000000000000000000000000000000009412000004d9800003d1ac00000000000000000000000000000002cb54000000000000000000000000000042e00000000000000a0592c77f00000000000000000000000000023d3c0000000000000000000000000000000000000000000000000000000000000000000a0e580000c1e4c0000000000000000000000b0f0c0000000000000000000000000000000000000000000000000000010cce00000000000000472b000000000000000000e0974094e00000000000000000000000903100001856f00000000000000000000003922bc20aa005f0000046d200000000000000000000000000000000000000000000000000000000003c0ab00000000000000000085368000000000000024b5c000000000000000000000000000000023f0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26a80000000000000000000000000000000000000000000000000000000000000000000000000000d11dc00000000000000000000000000000000000000000000000000000000000000100d6d2510000000000000000000cf660000000000000000000000313f1000000000f17d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108b00000000041d1c000000000000000000000034c54000000000000061d840000000001393000000000000000000000024ecb00000000000000000000000000000000000000000000000000000000000000000000000000000000074b8c000000000000000000000012416132303eec00000000000000000000000000000000000000000000140a3000000000418b3c69500000000000000cc72000000000000000000000000000015d) else (if j<66 then 0x300000a51a000000000000000000000000000000000000000000000000000000000000000112a800000000053940000000000000000001918a0000000001404c0000000000000000000000000000000000000000000000000000000000000008e6d000000000000000000000000000f11f00000819900000000000000d31a4000000003c88600000000023c300000000000000000000000000000000000000000000000000c1560000000000000000000000070d180000000000000000000000000000000000034079000000000000000000f0b9c000000003522700000000000000000000000000000000c38400000000000000000034ffc0000000000000000000000000000000f20c400000000000000000000000000000000000000000000088cc00000000000000000000000000000000000001d75c9ba000000000000000000000000000000000000000000000000000000740240000000000000a1fd000000000000000000000000000000000000000000000000000000000000000000000000307d70000000000000000000496800000000283e60000000000000089410000000000000000000000000000000000000000000000000000002235d133af034c000000000000042a64000000000000000000000090a000000b33ec0000533f80000000000000c2b53417a000000000d4cf0000000000000000000000050c700000000000000000000000716580000000000000000000000000000000d24c4000000000000074d94000000000000000001c9a6000000000000000000000000000000000000000000000a23fc000052d9800000000342c600000000073ae400000000000009529c000011bf40000000000000000000000b19dd027cf17b00000000000abf000000000000034a01000000000000000000d0c30000000000000000003025b00000000000000000000000000000000000000000000000001ccb5602dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001232000000000000028a88000000000148d4000000000c89b00002d29300000000062ca8000000000000000000000000003c341000014e42000000000000004901000000000000000000117340000000000000000000000000018e34000000000000000000000000000000000000c4f240000130f00000000000000000000000000000000000000000c2644000000000000000000000000000000000003054d000000000c29840000000000000000000000000000000000000000000000000000000000000000000000000000000000000e21794e11000000000000000000000000000000000000000000000000000000000020c1f000000000000000000c487a0cd431420000000000000 else 0x7506c0000000000000000000000000000000000000000000000000000000000000000000000000000940980000000000000f2d4c0000b1b500000a35e0cdda3435c00000000000000000000000000389b5000000000000000000000020179000000000000000000000000000a28ec0000000000000000000000d0b780000000000000000000000000000000000000000000030ddc000000000000024f9b000000000000000000000000000531ec0000525d80000000000000000000000000000000000000000d3848000000000000000000000000000c85a000000000000000000000000000000038e25000000000000000000000000000d4dbc0000000000000000000000000030bc300000000000000000000003110200000000000000000000000000000000000000000000000000000000000000000002c840242240000000000000c486a12c3000000000000000000000000000000000000000000000e1a840000144368f3f4494cc6060000000000000000000000000000000000000000000000000311550000080e200000000000000000000000000000000000000000000024cac0000517e40000e3bbc000092dc40000000000000000000000000000ab600000000000000000000000000000000000000000000094ca4000000003533b00003539900000000000000000000000000000000000050abc0000000000000000000000e02f80000000000000924400000d0bcc000000000000000000483d0000000000000000000000000000000000001515c0000000000000000000000000000000000000000000000000637000000000000000000000000000000000000000000000000000000000000000030e2800000000000001096700000000000000000000000000000000000000000000000002832c000000000000000000000000000b13b40000000000000000000000000018846000004b97000000000000000000f09d4094a000000000000000000000034e6a4436c000000000000000000000000003c67c000000000000000000000000000d12fc0000416840000750dc0000000000000000000000000015044000000000312d00000000000000000000000000000000000000000b4f9400000000000000000000000000385e6000039238b1f85944e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000041f4000000000000000000000000000000000000000000000d0cd800000000000000000000000000000000000000000000000000000000000000000005021c0000000000000000000000000020918000038a46000000000000000000000000000000000000000000000000000000000000000000000000000000000000024eaa000000000000039471000000000d34)) else (if j<69 then (if j<68 then 0xc13c8000000000000000000000000000000000000c4b100000000000000000000000000000000000000000000000000000000000000000000000020ba047c6000000000000000000000000000000000000000000000000000000951b40000000034de000000000000000000000003d00a000000000b2d9e0ef00000000005069c000093d64000000002501100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084ce000000000000000000000000000000000000000000000000000000000000000000000000000660000211c90000000000000000000000000000000000000000000000000000000000311a3c282d867f00003c55100000000000000000000000000000000000000000000000000000000003c015000000000f013c0000000000000000000000000000000000010ef8000000000000000000000000000000030e61000000000606a40000000000000000034bfb000000000000000000000000000000000000000000000000000000000000000f4314000000000000000000000072010000000000000020e1400000000000000000000000000000000000383fdd4e5f51c5000000000000000000000000000000000000000000000a124fc5f500000000000000000000001908c000000000000000000000000000000010fcd6247c000000000000000000000000000000000000000000000ccfa00003042e00000000000000000000000000000003818700000000050510000000000000000000000000000000000000000000000000000000000000002d46000000000000000000000000000000000000000000000000000000000000000000000000000001512700000000000000000000000000000000000000000000000000000000000000000bd80000b3a08000000000000000002475a00000000004f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000072e98000000001d14000000468b00000000000001460fb24700000b394c0000000000000a50a0000010a3182580000000000000000002527000000000000008109ecc92000000000901240000000039446000000000000000000f31d80000000029357f51240fdc00000475773865c30800000000000000000000000000091c7e0758f2813122500000000000000000002bae101f00000000071ea4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001528f50d9c00000000000000000000000000280418073400000000000000000000000000000 else 0x20582d06f000000000000000000000000000000000000000000000000000000000038b1b00000000000000000000000000000000000000001139800000000000002136c00003437fe04180000836f8000000001059c00000000000002916900000000000000000000003ca06e2c180000f30584c7900000000000003c3f100000000000000000000000000000000000000000000043f600000a21f00000000000000000000000311180000e45f80000b2c5e509dc2400000000000000000000000000000000000000000000000000000000000000000000000003c87300000000000000000000000000000000000000000857b00000000000003ca07f0d88000000000000000000000000000033a0000000000000000000000092e400000000072d6d1480000000259000000000000000000000000000b3ba40000000000000000000000000004db70000000000000314a60000000000000000000000000000000000000000000000000000000000000000000000000000141d400000000000002c8f04188c0000739d8000000000000000000000000000000000000000092814000000000000000000000000000000000000000000000000000003d2ee000000000000000000000000000d4b18000000000000000000000000000000033ccc0000000000000947340000000000000000000000000008bc600003069b916c389ee5249000000000000000000000000000000000000054d6000000000000000000000000000c3e888f3a00000000031b84089900000000000000000000002d40b00000000000000000000000000000000000000000000000001446d904480000000000000e0464549500001ccf6000000000000000000000000000000000000000000000000000000000000000000008a5e62d7c0000641440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000621924ae000000000000000000000000000000000000000000000000000000000000000040f0881630000000000000000000000387c1000000000000000000449ed0251b1c780000000000000225e14f00000000000000000000000000000000000a9381bf00000e3e95923ab3041c6a6307580000000000000000000000000020f97000000000000000000000000000000000000000000000000038170000030126346d8000000000000000000000000000000000000000092254000000000000000002d32a000000000000000000000000000000000000000000000000000000000014edc000028e4d000000000000000000000000000029200000000000000000000000000000000000034c33000000d91000000000000000000000000000000000000f40ed8bc9620dc000000000000000) else (if j<70 then 0x4fa8000064bfc00000000349c3000000000000000000000000000000000000000000000000000000000000000000000000d016c0000000000000000000000000000000221c8000000003138800000000000000000000000000000000000000000000000000000000000000000003926b000000000000000000000000000000000000c03d400000000000000000000000000000000000000000000000000000394de0000000000000000000533c000000000000000000000000000000000000000000000000000000000000002077a00000000000000000000000000000000000000000000073fc800000000189b60000000000000048eb00000000000000000000000000000000000000000000000000000000000000000000000000001418400000000000000000000002c0a8000000000000000000000000000000000000000000000421ac000000000000033d240000f1198000093a334d8d000000000000000000000000000000000000000000000940dc0000000014550000000000000000000245d0000000001d2cb00000000000000000000000000000000000000000000033a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282e400001405800000000000000000000000000000000000000000000000000000004f5400000000048c4000000000000004b48000000000d19e00000e320c000000000000000000000000001014600000000000000000000000000000000c10b000000000a19bec00422fa8000000000000000000000000000000000000000084cf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006149c0000000024dab000030c81c1ba40000000000000000000000000000000000000000000000000d52640000000000000000000000e00940000000000000000000000000000000f465e0375f32b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000090088000053a340000000000000f38dc0000000000000c3982c81200000c9bd0000000000000000000000000000000000006352c00000000000000000000000000000000000000000000000000000381d0000000000000000000634f80000000000000000000000000000000000000000000000000a091c000000001d07600000000000000143f218940000000000000000000000000000000000000000000000000000000000000000000000000000301f0000000000000000001c2d1000000000000000000000000 else (if j<71 then 0x1140714b9c00000000000000000000000000000000000000000000000000000000000000384c6000000000c19a4000000000000000000000000000000001ef25153000000fe2000038c8a00000000000000000000000000091aa0000000000000000001061300000000000001119c00000000000000000000000000000000000092dd800000000000000000000000000140b500a08000000000000000000000000000000000002c552000000000000000000000000000000010c5f000000000000000000000000000e2a40000000000000000001c7a452e030547000000000000000000000000000000020cf3704778a9a000000000000000000000000000000031328000000000000000000000000000937610b4f5119c0000000000000000000000000000000314a80000e299000000000000000000000000000302fd00000000000002d20ee10c000001227000000000000008256610670000000000000287d2b2b7c000000000000000000000000000000000001470600000000000000000000000000000000000074eec0000000000000000000000000035168000000000000000000000000000000000000313e400000000000000000000000000000000000000000000393840000000006476e49e341fa353aca1f64cc96a1242124d000000000000000000000000000000000000000014214000000b9e80485c12a00000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1ae813100a8e00000000022ef0000000000000000000000000000000000000c0b8a20958986c40f80000000000000000000000000000000000000000824cbd43b0000000000000142ed00000000000000000000000000000000000000000000000000000000000000014808000000000000000000000032b3400000000000008057c0000611900000000000000000000000000000000000000000000000000e020c00000000187dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0dd80000000000000642c40000000000000b41740000b26428db400000000000000000000000000031b94000000000cfd0944f00000e471d099d14900000013f800000000000000e3eb8000000000000000000879500000000022c8c0000000038d68000000000000000000000000000000000000000000000000000000b43200000000000000c14b00000000008ce50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ecc3018000000000000000000000000000000000000000002e580000000000000000030f717 else 0x3c4110140400009478000000000000000000000000000000000000000000000184b2000000000000000000d02a8413d0000000000000000000000000000000000000000000000000000000000000000000000ebf45d40000000000000000038ec100000000000000000062f6c00000000041fb000000000000000000000000000000000000d3a7b0b43000000000239a40000000000000000000000930a4000035010000000000000000000)))))))
def g63D10 (j : Nat) : Nat := 0x3cbc4d30544f2f130d18f2f130d14f3102cd14f3502cc14f34c2c43cd3102c544f2ccc4d18f2ccc4d14f2cdc4c14f30d40b14b33134f14b3313cd14b37130f14b3713cc14c3502cf14c34f2c430d3d02c52cc3713c53cc44b3453cc44d2c53cd44b3053cd44c2c53cc34b10f30d44b14c3512cf14c3513cb17a2d5378d506ccc06c8d2eec32eeb2a7c9f2a09f25896258962341b06c8d2107b1ec7b1c8691a469180589624f91a4691a468f6348ae2286c1b04812024003fea9fe54feaa7f153fea7fe53fea9ff14ffe87fe43fea1ff10ffea5fe52fea97f14bfe85fe42fea17f10bfe65fe32fe997f0cbfea3fe51fea8ff147fe83fe41fea0ff107fe63fe31fe98ff0c7fe43fe21fe90ff087fca1fc50ff207f103fc61fc30ff107f083fc21fc10
def g63H10 (j : Nat) : Nat := (if j<5 then (if j<2 then (if j<1 then 0xf09ae0ba54620000000000000000000000008415000054aea3aa00000000000000000000000014a400000000000000000000000000000000e22e00000000d1e7310e0000000000000000d13b00000000000000000000000000000294000034bb0000000000000000000090ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a13a00000000000021960000b04100000000c4930000000000000000a05560885429000021fb0000000024120000000000000000b11d73f4000082d1000090fd845941c35112a351000000000000000000000000000080a100000000000000000000000000000000000000000000a20300000000f2c0000000000000a29100000000000003c674715435000000000000e146419e00000000000000000000000020ff62530000000000000000000000000000726154450000b396c21700000000d36400000000000000000000c3dd0000c4900000000091b6000000000000000000000000227c00000000000000006397000064170000000030794008000000000000408e7495000000000000000000000000000051bd0000d0a300000000749b000052ab0000a27100000000000033b1700100000000e296000000000000000000000000000090221440422f00000000000000000000000062cb0000000052ce0000000000000000d3180000000000000000000000000000000000000000000091ac000000000000000000000000000000000000000000000000000000000000e332507c000000000000535500000000000000000000000000000000b1e1803b81990000215100000000000000000000000000000000000000000000000000000000717a000000000000000000000000000000000000000000002298000000000000f0430000b2ed0000000000005242000000000000a3eb00000000000052c20000000000000000000000000000000000000000000080df0000000000000000000000000000f4108384000000003473b36f00000000923f819b00009024000000000000000000000000000000000000000000000000000000000000b092000000000000000000000000000000000000000000000000000000000000000071b81491000000000000000000000000748cb49d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000230003030020130252020101060012080300112031406201000110121001401020300000300029200101126001240003010034041100001000211000030300601104304300110000602100130040000000105021021000010000000040030012012420013100000001021202100210500010300002033132015 else 0xa27b0000d26f0000a2b700000000e3ec00000000000000000000a3930069440d0000000010900000245200000000d123b48f0000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000000000000000000000000000000007035b099000000000000000000000000000000000000000000000000000000000000b0bf00000000d01a0000d319f17d0000d10700000000000000000000000000000000e082000000000000000000000000000032dda32e00000000000081160000737df1ea00000000000000000000000000a8000082f300000000000000002121000000000000000000000000000000000000000000000000c01bf05f000000000000b3ce000063c10000000000000000339a000000000000b41f720d00000000000000000000000000000000000000000000c476142f00000000d3fe9358000000000000000000000000000000000000000072c7b019604a21f7000000000000000000000000000000000000f478000000000000e0d00000000000000000000000000000c280000000000000045400000000000070c894a170c6000000000000c3d40000847a0000000000000000000000000000039500000000000000000000000014490000000000000000e24dd1ad71f6b0a400000000000023af0000000070893307000000000000000000000000000000000000000000000000000000000000000000000000a2540000000000000000d1f00000e3080000000000e60000f3ae0000000000000000237f000000000000000000000000000000000000000000000000000020fc0000e1b5b33ba3b300000000445600000000000000000000000000000000000000000000326d0000000000000000e014000030ab00000000000000000000412c00000000000000000000000061bf43e400000000000000000000947c0000000000005081c48da32000000000000034b100000000030fe0ca00000000b3df0000000000000000000032f1528e9420a21e000000000000000062cf801c0000000000000000000000000000843800000000346b0000b14d000000000000f22200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000315200000000000000000000a3740000721100000000000000000000000000000000000000005474905bc245a1f800000000000000000000000000000000000000000000000000000000000000000000c24f00000000c2790000000000000000c1db038100000000708b000030f70000000000000000000000000000000090cfe30100000000000000000000000000000000000070b20000000002b30000d0a7c347000) else (if j<3 then 0x81d0e31b0000000060ac0000e2a800005468000000000000000000000000000000000000619500000000000000000000143d00008287000000000000728a000000000000000000000000645d82de000043d100000000000000000000506200000000000000000000000000000000000000000000000000000000000000006325000000000000000084a832b40000307760af03cf3496a41d00000000000000000000000061bab42800000000000000000000516200000000000000000000000000002304000000000000000000000000000000000000000091fd0000000000000259d31f015f0246000042a3000021860000000000000000000000000000000000000000e3adf35040db000000000000000000000000a19d000000000000000032b6000000000000000000000000000000003422709b00000000b023b44400000000000000000000000000000000000063820000000000000000000000000000000000000000000021f280c300000000000000000000000093bb0000000000000000000000000000000081de000000000000000000000000000000000000f0bb00000000000080f87221000000000000947d000000000000000000000000000000000000000000000000419a00000000f1489399000000000000000063d83467000000000000000093b0b21a00000000000033590000e29b00000000c0da000000000000c40c00000000f28300000000527d000003f2d32f00000110942a0000c34d0000000000000000905a000000000000000000000000000000000000000050bed0860000000000000000208c00000000000000000000000000000000000000000000d179000044a6000000000000000083060000a466e421000082b000001264e233140b000000000000819f00000000000000000000000003ea000061ed527f813c0000000030cdf0b700002076e13d9446d065232d000000000000000000000000000000007405000000000000000000000000324c31d5d42c0000000000000000000000000000000082e300000000d1ab0000445c00000000b070a1fe0000000000000000b38a0000000091170000000000000000000071760000036ec418000032e80000000000000000732c0000000061ef91b7b0c733e20000922400000000000000000000a3e700008236c1a1000033020000f2c6b01d0000000000000000d326202b42970000000061e0000000000000409d0000f14a40470000703900000167f06092caf3ab000000000000000000000000e3be0000000000000000000044a900000000000000004111000000000000000000000000000000000000000000000000000000002131000042c51310000000000000335eb17b0000000000000000306d0000100f0000614e000000000000000 else (if j<4 then 0x50de000000000000000000000000000081dca33600000000d18e93a200000000a08300000000000000000000e1a000000000000000000000321000008072b10600000000000000000000149a00000000000000000000f4479401000000000000000000000000000081c600000000000000000000000000000000000000000000d267000023c4000000000000000000000000000000000000e0fb845100000000000000000000000000000000000072f201b382d3000000000000000000000000000000000000d4410000000000000000732200000000000000000000000000000000000000000000034914a261ff107303c800000000c0c00000000002850000349c0000000000000000000000000000c37cb06e00000000515454a50000000000000000c137b251502a6241000000000000a30b0000000000000378828b000000000000000000000000b0d700000000110800000000000000000000534800000000d14c0000000000000000733e0000000063b451c4a49f117cc08a71d1000000000000000000000000000000000000000000000000000000003387531a0000d0e2b342e056110d00000000912f000001a6000043ed000000000000000000000000000072e00000f0a00000a47900000000000004570000000000000000000000000000000000000000000000000000000000000000000000000000f12b00000000000000000000000000000000a489000000000000c407000000000000000000000000a330937900000000416300000000000000000000000000000000000000000000000000009064f0160000000000000000000000000000000000000000d04bf3d5000000000000000000000000000000000000a398000000000000000000000000000000000000e2260000000000000000000051b9000000000000000000000000000000000000000000000000000000000000a0e474bd52352328000000000000000000000000406b000000000000e1920000d0e800000000422c00b8000052cc0000000090f40000c04600000000144d00000000f3d700000000834af16f44b90000000041f90000000000000000000000000000000000000000538cd34e0000a28d0000d1d200000000c1400000000000000000303e0000f09e00000000214f64550402110aa0f100000000000000000000a239826b0000f2b9000000000000000000000000e171a052d4af0000d2e250022244807400000000000000000000000000000000000000000000900c0000000000000000000000000000000000002118000000000000000000002223000000000000b09132f70000e24e000000000000000000000000d16d634c000000000000a16400000000000004040000000000000000000000006323b00d0000000070c50000f39e0000000 else 0xa0000000000000000e07b0000f2b5000053f8f375000000000000000072ea000000000000743c63290000000000000000112000000000000000000000000000000000000000000000c1d600000000000000000000000062f80000722900000000000094230000000000000000000050cb000000000000000050e9b2ad0000000000004169000021ca0000000000003333c2e90000239f0000000000000000000000000000c010116500000000000000000000000000000000622df2727488000051880000f3f5000032ba000000000000e0540000000022d70000404f00000000b23d0000d25b03440000000062fa0000000000000000000000009168000000000000118f0000e01e000000000000000000000000000000005480000000003335a3cc0000e0ee000023a1524a0038d419000000000000000000000133f1580000a29f0000000001e2000000000000607e0000507154640000000000000000000000000000000081f100000000000000000000d2ee000052a40000000000000000000000000000000000008202000072bcf033127e0000000000000000543e000000000000000000000000f46d00000000e3ba00000000000000000000537700000000808d000000000000000000000000000000000000000000000000b28600000000f1d8000000000000000000000000c26841a50000000084850000000000000000000000000000000000000000000000000000433f000000580000e11a000021ee000000000000b20f0000d01ff2eb0000000000000000000000d6c4abd0b10000d2af14000000b2f400000000942d00000000000000000000000000000000000000000000000000000000000000000000000080310000a38e000010b600000000000000000000739b62470000318a00000000c16a603f0000000021bb020e000000000000000000000000000000000000000043410000000063ff00000068000000000000a4b5000072567231000000000000000091930000000061f30000620800000000000022cd000000000000000000000000000000000000000000000000c3f9b3b5000000000000000092817017a250436b00000000d481230a000052990000f362000022a9000000000000a37a00000000000090a600000000000000000000000000000000f15000000000000000000000a36760f2f33d0000405900000000000000000000000000000000000000000000000000000000d21d000000000000114b00000000000000000000f0aa000010050000000000007309923000000000000000000000e38b000000000000f42b0000000000000000000000000000030d01050000d270000000000000433c70490000d48a30fe00000000d2fb0000000000000000000000000000000000000000a135b2c1000000000000000))) else (if j<7 then (if j<6 then 0x174990000000000000000000000000000929c0000d03a223a0000000072d900000000000070e50000d1d9000094b3000000000000821c00000000000022ef00000000000000000000000000000000000000000000a11e0000000000000000a2400000b1e8000072ae00000000000000009363000000000000c1f4a0eb000000000000415a0000000000000000000000000000000000000000101120930000000000000000239100000000000000000000000000000000000000000000348b0000000070f300000000000000000000000000000000f352d10b000000000000000000000000f0dc106a13a7e16e0000000000000000000000000000231d0000509f0000b1c7725f0000000000000000000000000000000000000000c45b0000e0300000000013d9000094b6000000007288000000000000b44f016c000000000000000000000000000000000000b2d47460000000000000000000000000000000000000000000000000443200009166000000000000731c000000000000000000000000000000000000000000000000b1c900000000a12e93c233c9c02d4263000000000000035a000000000000815500000000d31460ae000000000000f29ea187000000000000000000000000000000000000a1270000000000000000d000b3d600000000b2d64004b0f9a2b231130000000000000000e35f000000000000000000000000219100002406000000000000000084340000000000000000000000000000b20a0000000000000000000033cb000000000000d2e6d09400000000713600000000000013fb8157449700000000000000000000c21200000000426c000000000000e43ab0440000000000000000422094b00000000094b4000060ed422590960000000000000000000000000000000000000000000042e7304000000000a29a000000000000a07500000000000083270000000000000000000000000000c403000000000000c0f5000000000007000081440000000021430000000000000000b02900000000000062ec0000000000000000000001c503700000000000000000000072520000a31e639402c900007020348700001018d23b0000c1ec00000000000022fd0000c386d0672494000000000000000041be00000000d0360000000002d00000000000000000000052b8b45f00000000923e0000f205f338000033db00000000000023240000000000000000000000000000000053f6000000000408614900000000000083c500000000000000000000000000000000000000000000436100000000d1530000000050b40000000000000000d3b7000000000000000000000000d30e000000000000000071d700000000000000000000000000000000000000000000000000000000f207000000002227000000000000c3a5f1d else 0xcb12df334000000000000e3a00000000000000000000000000000622a0000000000000000000000000000000000000000941c307853dae3e50000000000000000000000000000000000000000e36800000000400e0000000000000000b1410000000000000000000000000000000000000000000012a7227400000000000000000000000062fe6237000000000000000000000000000000000000c02ff2f00000000000000000000000000000717e000032e100000000000000000000333900000000000000000000000090150000000000000000000000000000000000006343a0ddc37e0000000000000000000090e032bf0000e4add23c0000231600000000935453896128340e000031e40000b470000080c40000000000000000640900000000000000004025e3c3000000000000000042890000000040130000000084ac0000f1e90000000000000000a30000000000000000000000000000000000000000000000b35b000000008498000000000000316b721800000000025c0000000000000000000000000000836d543163a9822840500340d0ef145a00000000000000000000000000000000a0b900000000000000000000000000000000000000000000c32a00000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b383000000000000000000004139025e000000000000f104000081090424000000000000000000000000544b000063110000000000000000f1a7000000000000c47e00000000905cd132027690d30000000000000000434500000000000003f30000000092bb000000000000038d0000000000000000000000000000000040ad0000146c948400000000000000000000000000000000000000000000000051890000000000e10000000000000000f0e30000000000000000000000000000110c000000006313000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226e000000000000000042a2a28f00000000000000000000205100000000000000000000000030c20000000000000000000000000000606ca48600000000000000000000000041ddb43f00000000000000000000a2e40000e05ef262a13f0000a14500000000a465000000000000000000006085000000000000525a00000000000000000000000000000000511b0000308f21810000b03700000000e10f000064b20000000000000000000000000000319400000000138500000000000053ee000000000000e305336a63d38048000000000000000000000000628471cca27a00000000c450000000000000e38f0000000063a8000000000000000020d200000000b028000000000000432) else (if j<8 then 0x200000000e3920000c185e1190000d2d800000000000000000000f48e0000000000000000000000002097d2920000000000000000b172000000000000000000000000911c000000000000e35600000000000054ba00000000000000000000000000000000442e00000000000031b1000000000000a1590000000071c800000000c43900000000000000000000000000000000000080bc509500005126000000000000000000000000000000000000143300000000000000000000000000000000000000000000000072d50000000000000000000031a370f61249000000000000000000000000000000000000f12900000000000002e5000000004448d0c910a2000060340000000000007174000000000000f3ca00000000000000000000000000000000607f0000c1010000000041560000000000000000b1cd0000f426000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072730000000043902353b2da00000000e3bc0000d1ae228c80090000000044a30000000000000000000000000000000000000000000000000000d2f60000000000000000147f0000614200000000000023e300000000145e000000000000b36c00000000000000000000000000000000939d815b00000000118b00000000000000000000000091faf1cf0000000081e300000000000000000000a43000001209000054be0000f2b1141b00000000617ff21400000000000000000000000000005084000073fa000000000000000001eb0000f2dc00000000000000000000000000000000000000000000f372b21992a60000000000000000000000000000000054bc000000000000000091a40000646900000000000002a00000000073cd641a00000000000000000000000000000000a44a000000000000c1610000e02700000000000000000000000000004234f3de000031d400000000000000000000b2060000c414000000000000e2a50000e30cf4b7000000000000000013f70000826a000000000000e2580000000000000000000000000000000000000000000082fc000000000000d35c000042930000000014920000000000000000000000000000000000000000000000000000000300005337000060b0000000000000000043a30000000000000000000041a200000000000000000000734f00000000000000000000000000000000000000000000000000000000000000000000f20b0000000000000000000000000000000000000000000000000000926553fc000000000000000000000000000000000000000000000000000000000000c18022f910cc0000e12200000000000000000000000000000000b45800000000d216b369000000000000000000000000218 else (if j<9 then 0x603200000000000000000000000063b90000005d0000a24b0000000000000000000000000000000000000000f2c3000070d10000226000000000000000000000000001e600007472b380000000000000000000000000000000000000d0b300000000a2c4000000000000e4b800006183000000000000000000000000000024770000647500000000000000000000000000000000000000000000000000000000000093f000000000000000006303000000000000000000000000000000000000000000000000000000000000a0c100000000000000000000a36000000000831500000000b18211b0000023ac0000c25d000000000000a22b00000000000000000000000014434200a44e00000000000000002463e3ef000000000000520c00000000e02e1178000000000000a38800000000b1aad34b00000000000000000000b3fd0000000000000000000000000000000000000000000000000000000043e90000000000000000000011c00000e00a00000000b04d00000000000091250000000000000000000020060000000000000000000070d500000000000000002312000083c0000000005269000000000000000000000000000000000000000000000000000000006066000030a9000000000000000000000000000051030000000000000000e18d00009087000000000000f0bd000000000000000000000000107d00000000900b0000a2bdc243007a000000000000000014160000000000000000c2ff0000246ef0980000000000000000000000000000b4610000000011d30000000000000000000022750000933a0000000063174238804500009295000083a4b49e000000000000000043b6e1c14266000000000000d1f50000000000000000e18400000000000000000000000000000000a03d0000000073b200000000000022d2000000000000000013f1000091c2000000000000e2c8000044a000000000447b703c0000000000000000304c00000000000000000000000000000000000000002026000000000000a3c7000000000000b37600000000000072ac0000000000000000000000000000000000000000000000004213b1600000000000000000143b00000000b24800000000000000000000000000000000000000000000000000000000000054110000000000000000000000005124000032a1c21b0000000000000000000000000000a1474170437b0000000000000000000000000000000000000000000000000000615ed290000000000000000000000000000051b404820000000000000000000000000000a04200000000000000004198d1cb000000005204000070d970120000000070d800000000000000000000541300000000e02c000000008114b3d20000a34600000000441e0000b130b1b else 0xc11f00000000000000006442000000000000f2be0000000093a60000000000000000c061a1750000e277b2df0000746f2357000000000000646a000000000000c1fc00000000000000000000000000000000000000000000000000000000d3e6000022f500000000000010a5625533d000000000f0f000008201e12ab3e0d115f3b80000000000000000000000000000000000000000000000000000e39c13bda13e915d83660000000061af10d4000063e1f4250000f1e500000000b453a1770000000000000000000000000000c197000053710000000000000000000000000000605300000000000000000000000000000000d3e80000635d000000000000c04e60b50000000000000000019000000000000000000000144c00000000000000000000000000000000000013bf213400004437840fb1df80630000000001bc0000000000000000000000000000000011ce00000000000010ce000084aa0000000000000000000000000000d257000000000000000000000000529d00000000621f000000000000000000000000000000000000000000001282d06f548312db740a1365000031a900000000000000000000c331b0fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000302100000000000000000000000042aaf427000000000000000050e70000000000000000e15c000000000000000000000000000092320000f17300000000000081a800000000000000000000909c00000000000000000000000000000000f2780000000000000000d32bc0803373b0ea000000000000000000000000e19c00000000000063dc0000205700000000000000000000000011020000f215b4a7000))))
def g63D11 (j : Nat) : Nat := 0x1107f
def g63H11 (j : Nat) : Nat := 0x61800507000c300019c000000007a182a0030b00000060f9291f0000000000001e0000022d00000000000734eb000401000002c6c26833c894ba88e1200251f0a350a5000000000002d38000014138f000c218000059d001c6c0040b001848000000000020c3910018140000051c000158009630a850000000003c1529001ec1d222f0000000000000000000000000000577134432b11202
def g63L : Nat → Packing
  | 3 => (1,8,5,0,0,0,0,g63D3)
  | 4 => (17,7,5,0,0,0,0,g63D4)
  | 5 => (159,6,5,0,0,8,0,g63D5)
  | 6 => (991,5,5,0,0,12,0,g63D6)
  | 7 => (2843,4,5,0,0,16,0,g63D7)
  | 8 => (5358,3,5,0,0,17,0,g63D8)
  | 9 => (1215,2,5,0,0,16,0,g63D9)
  | 10 => (50,1,5,0,0,10,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 8 0 6 1 1 g63H4
  | 5 => lookupWord 3 75 3 10 5 1 g63H5
  | 6 => lookupWord 31 961 2 13 8 1 g63H6
  | 7 => lookupWord 198 1989 6 15 10 1 g63H7
  | 8 => lookupWord 568 11379 4 17 12 1 g63H8
  | 9 => lookupWord 1071 32155 4 18 13 1 g63H9
  | 10 => lookupWord 243 4867 4 16 11 1 g63H10
  | 11 => lookupWord 10 107 4 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P3_0 : block g63 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B3 : block g63 3 0 1=true := g63P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_0 : block g63 4 0 17=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B4 : block g63 4 0 17=true := g63P4_0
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
theorem g63P5_96 : block g63 5 96 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_144 : block g63 5 144 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 159=true := (@block_merge g63 5 0 96 63 (@block_merge g63 5 0 48 48 g63P5_0 g63P5_48) (@block_merge g63 5 96 48 15 g63P5_96 g63P5_144))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_3 : block g63 6 3 30=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_33 : block g63 6 33 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_81 : block g63 6 81 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_129 : block g63 6 129 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_177 : block g63 6 177 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_225 : block g63 6 225 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_273 : block g63 6 273 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_321 : block g63 6 321 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_369 : block g63 6 369 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_417 : block g63 6 417 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_465 : block g63 6 465 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_513 : block g63 6 513 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_561 : block g63 6 561 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_609 : block g63 6 609 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_657 : block g63 6 657 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_705 : block g63 6 705 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_753 : block g63 6 753 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_801 : block g63 6 801 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_849 : block g63 6 849 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_897 : block g63 6 897 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_945 : block g63 6 945 46=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 991=true := (@block_merge g63 6 0 465 526 (@block_merge g63 6 0 177 288 (@block_merge g63 6 0 33 144 (@block_merge g63 6 0 3 30 g63P6_0 g63P6_3) (@block_merge g63 6 33 48 96 g63P6_33 (@block_merge g63 6 81 48 48 g63P6_81 g63P6_129))) (@block_merge g63 6 177 144 144 (@block_merge g63 6 177 48 96 g63P6_177 (@block_merge g63 6 225 48 48 g63P6_225 g63P6_273)) (@block_merge g63 6 321 48 96 g63P6_321 (@block_merge g63 6 369 48 48 g63P6_369 g63P6_417)))) (@block_merge g63 6 465 240 286 (@block_merge g63 6 465 96 144 (@block_merge g63 6 465 48 48 g63P6_465 g63P6_513) (@block_merge g63 6 561 48 96 g63P6_561 (@block_merge g63 6 609 48 48 g63P6_609 g63P6_657))) (@block_merge g63 6 705 144 142 (@block_merge g63 6 705 48 96 g63P6_705 (@block_merge g63 6 753 48 48 g63P6_753 g63P6_801)) (@block_merge g63 6 849 48 94 g63P6_849 (@block_merge g63 6 897 48 46 g63P6_897 g63P6_945)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_48 : block g63 7 48 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_96 : block g63 7 96 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_144 : block g63 7 144 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_192 : block g63 7 192 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_240 : block g63 7 240 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_288 : block g63 7 288 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_336 : block g63 7 336 32=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_368 : block g63 7 368 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_416 : block g63 7 416 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_464 : block g63 7 464 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_512 : block g63 7 512 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_560 : block g63 7 560 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_608 : block g63 7 608 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_656 : block g63 7 656 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_704 : block g63 7 704 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_752 : block g63 7 752 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_800 : block g63 7 800 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_848 : block g63 7 848 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_896 : block g63 7 896 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_944 : block g63 7 944 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_992 : block g63 7 992 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1040 : block g63 7 1040 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1088 : block g63 7 1088 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1103 : block g63 7 1103 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1151 : block g63 7 1151 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1199 : block g63 7 1199 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1247 : block g63 7 1247 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1295 : block g63 7 1295 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1343 : block g63 7 1343 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1391 : block g63 7 1391 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1439 : block g63 7 1439 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1487 : block g63 7 1487 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1535 : block g63 7 1535 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1583 : block g63 7 1583 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1631 : block g63 7 1631 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1679 : block g63 7 1679 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1727 : block g63 7 1727 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1775 : block g63 7 1775 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1823 : block g63 7 1823 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1871 : block g63 7 1871 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1919 : block g63 7 1919 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1967 : block g63 7 1967 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2015 : block g63 7 2015 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2063 : block g63 7 2063 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2111 : block g63 7 2111 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2159 : block g63 7 2159 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2207 : block g63 7 2207 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2255 : block g63 7 2255 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2303 : block g63 7 2303 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2351 : block g63 7 2351 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2399 : block g63 7 2399 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2447 : block g63 7 2447 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2495 : block g63 7 2495 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2543 : block g63 7 2543 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2591 : block g63 7 2591 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2639 : block g63 7 2639 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2687 : block g63 7 2687 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2735 : block g63 7 2735 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2783 : block g63 7 2783 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2831 : block g63 7 2831 12=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 2843=true := (@block_merge g63 7 0 1391 1452 (@block_merge g63 7 0 704 687 (@block_merge g63 7 0 336 368 (@block_merge g63 7 0 144 192 (@block_merge g63 7 0 48 96 g63P7_0 (@block_merge g63 7 48 48 48 g63P7_48 g63P7_96)) (@block_merge g63 7 144 96 96 (@block_merge g63 7 144 48 48 g63P7_144 g63P7_192) (@block_merge g63 7 240 48 48 g63P7_240 g63P7_288))) (@block_merge g63 7 336 176 192 (@block_merge g63 7 336 80 96 (@block_merge g63 7 336 32 48 g63P7_336 g63P7_368) (@block_merge g63 7 416 48 48 g63P7_416 g63P7_464)) (@block_merge g63 7 512 96 96 (@block_merge g63 7 512 48 48 g63P7_512 g63P7_560) (@block_merge g63 7 608 48 48 g63P7_608 g63P7_656)))) (@block_merge g63 7 704 336 351 (@block_merge g63 7 704 144 192 (@block_merge g63 7 704 48 96 g63P7_704 (@block_merge g63 7 752 48 48 g63P7_752 g63P7_800)) (@block_merge g63 7 848 96 96 (@block_merge g63 7 848 48 48 g63P7_848 g63P7_896) (@block_merge g63 7 944 48 48 g63P7_944 g63P7_992))) (@block_merge g63 7 1040 159 192 (@block_merge g63 7 1040 63 96 (@block_merge g63 7 1040 48 15 g63P7_1040 g63P7_1088) (@block_merge g63 7 1103 48 48 g63P7_1103 g63P7_1151)) (@block_merge g63 7 1199 96 96 (@block_merge g63 7 1199 48 48 g63P7_1199 g63P7_1247) (@block_merge g63 7 1295 48 48 g63P7_1295 g63P7_1343))))) (@block_merge g63 7 1391 720 732 (@block_merge g63 7 1391 336 384 (@block_merge g63 7 1391 144 192 (@block_merge g63 7 1391 48 96 g63P7_1391 (@block_merge g63 7 1439 48 48 g63P7_1439 g63P7_1487)) (@block_merge g63 7 1535 96 96 (@block_merge g63 7 1535 48 48 g63P7_1535 g63P7_1583) (@block_merge g63 7 1631 48 48 g63P7_1631 g63P7_1679))) (@block_merge g63 7 1727 192 192 (@block_merge g63 7 1727 96 96 (@block_merge g63 7 1727 48 48 g63P7_1727 g63P7_1775) (@block_merge g63 7 1823 48 48 g63P7_1823 g63P7_1871)) (@block_merge g63 7 1919 96 96 (@block_merge g63 7 1919 48 48 g63P7_1919 g63P7_1967) (@block_merge g63 7 2015 48 48 g63P7_2015 g63P7_2063)))) (@block_merge g63 7 2111 384 348 (@block_merge g63 7 2111 192 192 (@block_merge g63 7 2111 96 96 (@block_merge g63 7 2111 48 48 g63P7_2111 g63P7_2159) (@block_merge g63 7 2207 48 48 g63P7_2207 g63P7_2255)) (@block_merge g63 7 2303 96 96 (@block_merge g63 7 2303 48 48 g63P7_2303 g63P7_2351) (@block_merge g63 7 2399 48 48 g63P7_2399 g63P7_2447))) (@block_merge g63 7 2495 192 156 (@block_merge g63 7 2495 96 96 (@block_merge g63 7 2495 48 48 g63P7_2495 g63P7_2543) (@block_merge g63 7 2591 48 48 g63P7_2591 g63P7_2639)) (@block_merge g63 7 2687 96 60 (@block_merge g63 7 2687 48 48 g63P7_2687 g63P7_2735) (@block_merge g63 7 2783 48 12 g63P7_2783 g63P7_2831))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 33=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_33 : block g63 8 33 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_81 : block g63 8 81 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_129 : block g63 8 129 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_177 : block g63 8 177 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_225 : block g63 8 225 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_273 : block g63 8 273 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_321 : block g63 8 321 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_369 : block g63 8 369 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_417 : block g63 8 417 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_465 : block g63 8 465 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_513 : block g63 8 513 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_561 : block g63 8 561 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_609 : block g63 8 609 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_657 : block g63 8 657 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_705 : block g63 8 705 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_753 : block g63 8 753 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_801 : block g63 8 801 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_849 : block g63 8 849 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_897 : block g63 8 897 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_945 : block g63 8 945 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_993 : block g63 8 993 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1041 : block g63 8 1041 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1089 : block g63 8 1089 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1137 : block g63 8 1137 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1185 : block g63 8 1185 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1233 : block g63 8 1233 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1281 : block g63 8 1281 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1329 : block g63 8 1329 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1377 : block g63 8 1377 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1425 : block g63 8 1425 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1473 : block g63 8 1473 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1521 : block g63 8 1521 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1569 : block g63 8 1569 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1617 : block g63 8 1617 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1665 : block g63 8 1665 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1713 : block g63 8 1713 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1761 : block g63 8 1761 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1809 : block g63 8 1809 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1857 : block g63 8 1857 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1905 : block g63 8 1905 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1953 : block g63 8 1953 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2001 : block g63 8 2001 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2049 : block g63 8 2049 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2097 : block g63 8 2097 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2145 : block g63 8 2145 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2193 : block g63 8 2193 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2241 : block g63 8 2241 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2289 : block g63 8 2289 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2337 : block g63 8 2337 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2385 : block g63 8 2385 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2433 : block g63 8 2433 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2481 : block g63 8 2481 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2529 : block g63 8 2529 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2577 : block g63 8 2577 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2625 : block g63 8 2625 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2673 : block g63 8 2673 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2721 : block g63 8 2721 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2769 : block g63 8 2769 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2817 : block g63 8 2817 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2865 : block g63 8 2865 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2913 : block g63 8 2913 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2961 : block g63 8 2961 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3009 : block g63 8 3009 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3052 : block g63 8 3052 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3100 : block g63 8 3100 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3148 : block g63 8 3148 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3196 : block g63 8 3196 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3244 : block g63 8 3244 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3292 : block g63 8 3292 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3340 : block g63 8 3340 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3388 : block g63 8 3388 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3436 : block g63 8 3436 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3484 : block g63 8 3484 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3532 : block g63 8 3532 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3580 : block g63 8 3580 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3628 : block g63 8 3628 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3676 : block g63 8 3676 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3724 : block g63 8 3724 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3772 : block g63 8 3772 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3820 : block g63 8 3820 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3868 : block g63 8 3868 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3916 : block g63 8 3916 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_3964 : block g63 8 3964 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4012 : block g63 8 4012 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4060 : block g63 8 4060 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4108 : block g63 8 4108 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4156 : block g63 8 4156 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4204 : block g63 8 4204 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4252 : block g63 8 4252 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4300 : block g63 8 4300 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4348 : block g63 8 4348 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4396 : block g63 8 4396 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4444 : block g63 8 4444 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4492 : block g63 8 4492 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4540 : block g63 8 4540 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4588 : block g63 8 4588 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4636 : block g63 8 4636 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4684 : block g63 8 4684 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4732 : block g63 8 4732 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4780 : block g63 8 4780 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4828 : block g63 8 4828 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4876 : block g63 8 4876 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4924 : block g63 8 4924 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4972 : block g63 8 4972 20=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_4992 : block g63 8 4992 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5040 : block g63 8 5040 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5088 : block g63 8 5088 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5136 : block g63 8 5136 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5184 : block g63 8 5184 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5232 : block g63 8 5232 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5280 : block g63 8 5280 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_5328 : block g63 8 5328 30=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 5358=true := (@block_merge g63 8 0 2673 2685 (@block_merge g63 8 0 1329 1344 (@block_merge g63 8 0 657 672 (@block_merge g63 8 0 321 336 (@block_merge g63 8 0 129 192 (@block_merge g63 8 0 33 96 g63P8_0 (@block_merge g63 8 33 48 48 g63P8_33 g63P8_81)) (@block_merge g63 8 129 96 96 (@block_merge g63 8 129 48 48 g63P8_129 g63P8_177) (@block_merge g63 8 225 48 48 g63P8_225 g63P8_273))) (@block_merge g63 8 321 144 192 (@block_merge g63 8 321 48 96 g63P8_321 (@block_merge g63 8 369 48 48 g63P8_369 g63P8_417)) (@block_merge g63 8 465 96 96 (@block_merge g63 8 465 48 48 g63P8_465 g63P8_513) (@block_merge g63 8 561 48 48 g63P8_561 g63P8_609)))) (@block_merge g63 8 657 336 336 (@block_merge g63 8 657 144 192 (@block_merge g63 8 657 48 96 g63P8_657 (@block_merge g63 8 705 48 48 g63P8_705 g63P8_753)) (@block_merge g63 8 801 96 96 (@block_merge g63 8 801 48 48 g63P8_801 g63P8_849) (@block_merge g63 8 897 48 48 g63P8_897 g63P8_945))) (@block_merge g63 8 993 144 192 (@block_merge g63 8 993 48 96 g63P8_993 (@block_merge g63 8 1041 48 48 g63P8_1041 g63P8_1089)) (@block_merge g63 8 1137 96 96 (@block_merge g63 8 1137 48 48 g63P8_1137 g63P8_1185) (@block_merge g63 8 1233 48 48 g63P8_1233 g63P8_1281))))) (@block_merge g63 8 1329 672 672 (@block_merge g63 8 1329 336 336 (@block_merge g63 8 1329 144 192 (@block_merge g63 8 1329 48 96 g63P8_1329 (@block_merge g63 8 1377 48 48 g63P8_1377 g63P8_1425)) (@block_merge g63 8 1473 96 96 (@block_merge g63 8 1473 48 48 g63P8_1473 g63P8_1521) (@block_merge g63 8 1569 48 48 g63P8_1569 g63P8_1617))) (@block_merge g63 8 1665 144 192 (@block_merge g63 8 1665 48 96 g63P8_1665 (@block_merge g63 8 1713 48 48 g63P8_1713 g63P8_1761)) (@block_merge g63 8 1809 96 96 (@block_merge g63 8 1809 48 48 g63P8_1809 g63P8_1857) (@block_merge g63 8 1905 48 48 g63P8_1905 g63P8_1953)))) (@block_merge g63 8 2001 336 336 (@block_merge g63 8 2001 144 192 (@block_merge g63 8 2001 48 96 g63P8_2001 (@block_merge g63 8 2049 48 48 g63P8_2049 g63P8_2097)) (@block_merge g63 8 2145 96 96 (@block_merge g63 8 2145 48 48 g63P8_2145 g63P8_2193) (@block_merge g63 8 2241 48 48 g63P8_2241 g63P8_2289))) (@block_merge g63 8 2337 144 192 (@block_merge g63 8 2337 48 96 g63P8_2337 (@block_merge g63 8 2385 48 48 g63P8_2385 g63P8_2433)) (@block_merge g63 8 2481 96 96 (@block_merge g63 8 2481 48 48 g63P8_2481 g63P8_2529) (@block_merge g63 8 2577 48 48 g63P8_2577 g63P8_2625)))))) (@block_merge g63 8 2673 1339 1346 (@block_merge g63 8 2673 667 672 (@block_merge g63 8 2673 336 331 (@block_merge g63 8 2673 144 192 (@block_merge g63 8 2673 48 96 g63P8_2673 (@block_merge g63 8 2721 48 48 g63P8_2721 g63P8_2769)) (@block_merge g63 8 2817 96 96 (@block_merge g63 8 2817 48 48 g63P8_2817 g63P8_2865) (@block_merge g63 8 2913 48 48 g63P8_2913 g63P8_2961))) (@block_merge g63 8 3009 139 192 (@block_merge g63 8 3009 43 96 g63P8_3009 (@block_merge g63 8 3052 48 48 g63P8_3052 g63P8_3100)) (@block_merge g63 8 3148 96 96 (@block_merge g63 8 3148 48 48 g63P8_3148 g63P8_3196) (@block_merge g63 8 3244 48 48 g63P8_3244 g63P8_3292)))) (@block_merge g63 8 3340 336 336 (@block_merge g63 8 3340 144 192 (@block_merge g63 8 3340 48 96 g63P8_3340 (@block_merge g63 8 3388 48 48 g63P8_3388 g63P8_3436)) (@block_merge g63 8 3484 96 96 (@block_merge g63 8 3484 48 48 g63P8_3484 g63P8_3532) (@block_merge g63 8 3580 48 48 g63P8_3580 g63P8_3628))) (@block_merge g63 8 3676 144 192 (@block_merge g63 8 3676 48 96 g63P8_3676 (@block_merge g63 8 3724 48 48 g63P8_3724 g63P8_3772)) (@block_merge g63 8 3820 96 96 (@block_merge g63 8 3820 48 48 g63P8_3820 g63P8_3868) (@block_merge g63 8 3916 48 48 g63P8_3916 g63P8_3964))))) (@block_merge g63 8 4012 672 674 (@block_merge g63 8 4012 336 336 (@block_merge g63 8 4012 144 192 (@block_merge g63 8 4012 48 96 g63P8_4012 (@block_merge g63 8 4060 48 48 g63P8_4060 g63P8_4108)) (@block_merge g63 8 4156 96 96 (@block_merge g63 8 4156 48 48 g63P8_4156 g63P8_4204) (@block_merge g63 8 4252 48 48 g63P8_4252 g63P8_4300))) (@block_merge g63 8 4348 144 192 (@block_merge g63 8 4348 48 96 g63P8_4348 (@block_merge g63 8 4396 48 48 g63P8_4396 g63P8_4444)) (@block_merge g63 8 4492 96 96 (@block_merge g63 8 4492 48 48 g63P8_4492 g63P8_4540) (@block_merge g63 8 4588 48 48 g63P8_4588 g63P8_4636)))) (@block_merge g63 8 4684 308 366 (@block_merge g63 8 4684 144 164 (@block_merge g63 8 4684 48 96 g63P8_4684 (@block_merge g63 8 4732 48 48 g63P8_4732 g63P8_4780)) (@block_merge g63 8 4828 96 68 (@block_merge g63 8 4828 48 48 g63P8_4828 g63P8_4876) (@block_merge g63 8 4924 48 20 g63P8_4924 g63P8_4972))) (@block_merge g63 8 4992 192 174 (@block_merge g63 8 4992 96 96 (@block_merge g63 8 4992 48 48 g63P8_4992 g63P8_5040) (@block_merge g63 8 5088 48 48 g63P8_5088 g63P8_5136)) (@block_merge g63 8 5184 96 78 (@block_merge g63 8 5184 48 48 g63P8_5184 g63P8_5232) (@block_merge g63 8 5280 48 30 g63P8_5280 g63P8_5328)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 18=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_18 : block g63 9 18 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_66 : block g63 9 66 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_114 : block g63 9 114 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_162 : block g63 9 162 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_210 : block g63 9 210 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_258 : block g63 9 258 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_306 : block g63 9 306 26=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_332 : block g63 9 332 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_380 : block g63 9 380 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_428 : block g63 9 428 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_476 : block g63 9 476 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_524 : block g63 9 524 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_572 : block g63 9 572 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_620 : block g63 9 620 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_668 : block g63 9 668 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_716 : block g63 9 716 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_764 : block g63 9 764 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_812 : block g63 9 812 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_860 : block g63 9 860 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_908 : block g63 9 908 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_956 : block g63 9 956 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1004 : block g63 9 1004 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1052 : block g63 9 1052 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1100 : block g63 9 1100 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1148 : block g63 9 1148 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1196 : block g63 9 1196 19=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 1215=true := (@block_merge g63 9 0 572 643 (@block_merge g63 9 0 258 314 (@block_merge g63 9 0 114 144 (@block_merge g63 9 0 18 96 g63P9_0 (@block_merge g63 9 18 48 48 g63P9_18 g63P9_66)) (@block_merge g63 9 114 48 96 g63P9_114 (@block_merge g63 9 162 48 48 g63P9_162 g63P9_210))) (@block_merge g63 9 258 122 192 (@block_merge g63 9 258 48 74 g63P9_258 (@block_merge g63 9 306 26 48 g63P9_306 g63P9_332)) (@block_merge g63 9 380 96 96 (@block_merge g63 9 380 48 48 g63P9_380 g63P9_428) (@block_merge g63 9 476 48 48 g63P9_476 g63P9_524)))) (@block_merge g63 9 572 336 307 (@block_merge g63 9 572 144 192 (@block_merge g63 9 572 48 96 g63P9_572 (@block_merge g63 9 620 48 48 g63P9_620 g63P9_668)) (@block_merge g63 9 716 96 96 (@block_merge g63 9 716 48 48 g63P9_716 g63P9_764) (@block_merge g63 9 812 48 48 g63P9_812 g63P9_860))) (@block_merge g63 9 908 144 163 (@block_merge g63 9 908 48 96 g63P9_908 (@block_merge g63 9 956 48 48 g63P9_956 g63P9_1004)) (@block_merge g63 9 1052 96 67 (@block_merge g63 9 1052 48 48 g63P9_1052 g63P9_1100) (@block_merge g63 9 1148 48 19 g63P9_1148 g63P9_1196)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_48 : block g63 10 48 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 50=true := (@block_merge g63 10 0 48 2 g63P10_0 g63P10_48)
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
  · exact g63B3
  · exact g63B4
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

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241320 * 2 ^ 32 + 3969957888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_86775

open PEqualNP.Outside.L_meta_86775 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_86775 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3969957888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3969957888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
