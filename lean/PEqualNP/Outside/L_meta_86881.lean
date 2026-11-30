import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_86881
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
def graph : Sig := 0xeee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880eee8e8e0eac8e880
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && ((x 1 && (x 2 || (x 3 || x 4))) || ((x 2 && (x 3 || x 5)) || (x 3 && x 4)))) || (x 1 && ((x 2 && (x 3 || (x 4 || x 5))) || ((x 3 && x 4) && x 5)))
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
  (x 0 &&& ((x 1 &&& (x 2 ||| (x 3 ||| x 4))) ||| ((x 2 &&& (x 3 ||| x 5)) ||| (x 3 &&& x 4)))) ||| (x 1 &&& ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| ((x 3 &&& x 4) &&& x 5)))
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
  (x 0 &&& ((x 1 &&& (x 2 ||| (x 3 ||| x 4))) ||| ((x 2 &&& (x 3 ||| x 5)) ||| (x 3 &&& x 4)))) ||| (x 1 &&& ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| ((x 3 &&& x 4) &&& x 5)))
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
def sixEdge (x : Fin 6 → Bool) := (x 0 && ((x 1 && (x 2 || (x 3 || x 4))) || ((x 2 && (x 3 || x 5)) || (x 3 && x 4)))) || (x 1 && ((x 2 && (x 3 || (x 4 || x 5))) || ((x 3 && x 4) && x 5)))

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
def neighborRow (i : Fin 6) : Nat := [6, 5, 3, 3, 3, 5].getD i.val 0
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

def g2062Y : Array (Bits × Bits) := #[(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2062C : List ColumnInfo := []
def g2062A : List (List Nat) := [[]]
def g2062D3 (j : Nat) : Nat := 0x7
def g2062L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2062D3)
  | _ => emptyPacking
def g2062I (_ _ : Nat) : Option (Nat × Nat) := none
def g2062 : Forest := ⟨2062,3,fun i => g2062Y[i]?.getD (0,0),g2062C,g2062A,g2062L,g2062I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062P3_0 : block g2062 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2062B3 : block g2062 3 0 1=true := g2062P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062T : checkedTables g2062 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2062 0 0 0 = true)
  · exact (rfl : block g2062 1 0 0 = true)
  · exact (rfl : block g2062 2 0 0 = true)
  · exact g2062B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062G : graphValid g2062 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2062 : Lower true (varsX 2062) (graphGoal 2062) 4 := lower_forest (g:=g2062) (i:=0) (hints:=268961792) (before_sound [] baseKnown) g2062G g2062T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2062 := extendKnown [] 4 [(2062,[]),(2074,[50,66]),(4109,[16]),(4117,[67,16]),(8203,[32,16]),(8227,[83,32,16]),(16391,[48,32,16]),(67610,[50,66]),(69657,[50,66,16]),(81927,[48,32,16]),(81939,[67,32,16]),(98311,[48,32,16]),(98315,[32,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2062 : Known true K2062 := extend_ok (m:=2062) baseKnown low2062 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0xf5e,0x3d16),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,4,8203,0,4),(0,2,4109,0,4),(0,8,16391,0,4),(0,1,2062,0,4)]
def g15A : List (List Nat) := [[],[50],[33],[49],[16],[32],[48],[16,50],[32,49]]
def g15D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g15D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g15H4 (j : Nat) : Nat := 0x1e1000000080
def g15D5 (j : Nat) : Nat := 0x83227c10
def g15H5 (j : Nat) : Nat := 0x1306000000028500310000000000000000000007051c00000d00820000000000
def g15D6 (j : Nat) : Nat := 0x3904f
def g15H6 (j : Nat) : Nat := 0x610000000000000000000000003240000000628000000003c00000000008c000000000
def g15L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g15D3)
  | 4 => (3,2,2,0,0,5,0,g15D4)
  | 5 => (1,1,2,0,0,0,0,g15D5)
  | 6 => (1,0,2,0,0,0,0,g15D6)
  | _ => emptyPacking
def g15I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g15H4
  | 5 => lookupWord 1 31 0 10 2 4 g15H5
  | 6 => lookupWord 1 31 0 9 1 4 g15H6
  | _ => fun _ => none
def g15 : Forest := ⟨15,6,fun i => g15Y[i]?.getD (0,0),g15C,g15A,g15L,g15I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P3_0 : block g15 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B3 : block g15 3 0 2=true := g15P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P4_0 : block g15 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B4 : block g15 4 0 3=true := g15P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P5_0 : block g15 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B5 : block g15 5 0 1=true := g15P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P6_0 : block g15 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B6 : block g15 6 0 1=true := g15P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15T : checkedTables g15 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g15 0 0 0 = true)
  · exact (rfl : block g15 1 0 0 = true)
  · exact (rfl : block g15 2 0 0 = true)
  · exact g15B3
  · exact g15B4
  · exact g15B5
  · exact g15B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15G : graphValid g15 (boundsBefore K2062) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low15 : Lower true (varsX 15) (graphGoal 15) 7 := lower_forest (g:=g15) (i:=0) (hints:=403442182) (before_sound K2062 V2062) g15G g15T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K15 := extendKnown K2062 7 [(15,[]),(65563,[50,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V2062 low15 (by decide +kernel)
def g2102Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffffffffffd0ffd,0xfffffffffffffffffffffffffffffffffd42b1),(0xfffffffffffffffffffffffffffffffffff8c7,0x21844),(0x0,0x0),(0x20f3a,0x28d4a),(0x3f02a,0x1e6aa),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
theorem g2102G : graphValid g2102 (boundsBefore K15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2102 : Lower true (varsX 2102) (graphGoal 2102) 4 := lower_forest (g:=g2102) (i:=0) (hints:=140874927835136) (before_sound K15 V15) g2102G g2102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2102 := extendKnown K15 4 [(2102,[]),(2108,[84,33,49]),(32783,[48,67,80,32,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2102 : Known true K2102 := extend_ok (m:=2102) V15 low2102 (by decide +kernel)
def g4156Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffff775,0xffffffffffffffffffffffffffffffffe00045),(0x18fada,0x8631a),(0x31aae,0x17b2a2),(0xfffffffffffffffffffffffffffffffffc1dab,0x1edda8),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4156C : List ColumnInfo := []
def g4156A : List (List Nat) := [[],[84],[67],[83],[67,83],[83,67]]
def g4156D3 (j : Nat) : Nat := 0x2790e219d43887948421af42442b10910ae42042b50810
def g4156D4 (j : Nat) : Nat := 0x1f887e90fc21fe21f843e887c10
def g4156H4 (j : Nat) : Nat := 0x6100000000002cb000000000000000000000034800000000000000000186003800000000000000000000000000000000000000000c0800000005140000000000ca0038900000000000000000000000c3606
def g4156D5 (j : Nat) : Nat := 0xf
def g4156H5 (j : Nat) : Nat := 0x3e6e680000000002039badc00000000000000034e98000007434c000002780000000000800000023ac40000031b1200081a080086400b34450000056c00003d6244008740016
def g4156L : Nat → Packing
  | 3 => (7,2,1,0,0,0,0,g4156D3)
  | 4 => (7,1,1,0,0,0,0,g4156D4)
  | 5 => (1,0,1,0,0,0,0,g4156D5)
  | _ => emptyPacking
def g4156I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 73 1 10 3 3 g4156H4
  | 5 => lookupWord 4 55 2 10 3 3 g4156H5
  | _ => fun _ => none
def g4156 : Forest := ⟨4156,5,fun i => g4156Y[i]?.getD (0,0),g4156C,g4156A,g4156L,g4156I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156P3_0 : block g4156 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4156B3 : block g4156 3 0 7=true := g4156P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156P4_0 : block g4156 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4156B4 : block g4156 4 0 7=true := g4156P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156P5_0 : block g4156 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4156B5 : block g4156 5 0 1=true := g4156P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156T : checkedTables g4156 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4156 0 0 0 = true)
  · exact (rfl : block g4156 1 0 0 = true)
  · exact (rfl : block g4156 2 0 0 = true)
  · exact g4156B3
  · exact g4156B4
  · exact g4156B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156G : graphValid g4156 (boundsBefore K2102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4156 : Lower true (varsX 4156) (graphGoal 4156) 6 := lower_forest (g:=g4156) (i:=0) (hints:=141012905230336) (before_sound K2102 V2102) g4156G g4156T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4156 := extendKnown K2102 6 [(4156,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4156 : Known true K4156 := extend_ok (m:=4156) V2102 low4156 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffdfa3e33ffc5,0xffffffffffffffffffffffffff94d00311d5c1),(0x663dd7dedeba,0x2226548a9e1a),(0x3ddefcd673a,0x5dd9ab65622a),(0xfffffffffffffffffffffffffffbefaca731dd,0xffffffffffffffffffffffffffeb2bdce62195),(0xfffffffffffffffffffffffffffc0ef579e877,0x77bff5796874),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(4,1,2074,0,4),(8,2,4117,0,4),(16,8,16391,0,4),(16,4,8203,0,4),(16,0,15,0,7),(0,16,32783,0,4),(16,1,2062,0,4)]
def g31A : List (List Nat) := [[],[16,50]]
def g31D4 (j : Nat) : Nat := 0x32bb1cc628a414ddd16314520a6ae8318a29055675cc6314838baa66318a418ed50604c520ce0a2302629051e73185540828eb98c2aa041c5553318c420878ecaa26210639541813108339288c0988410fdd9540c420
def g31D5 (j : Nat) : Nat := 0x1420030810830020411430030420850821410050420c304204004f0f0f0f0f0f0f25a5800f030f22aa2e9caa10909c8f0f258f228313939c801813908f0906030027e61141329f596218c27d65cc720f58c731c83d7318c620ddd8c51483766314520dd58c514837463145209f997314833f54cc520dd147314833f548c520dd14631483d7318c5209f195314833f544c520be181314833f6355020cf18d540833f6155020cf185540827d65cc420cf553310833d548c420dd94631083d7318c4209fd9531082bf644c420cf5513108376514c420be181310827d650c420cf550310827f654c8109f19532042f8604c810bd986300432d5488420
def g31H5 (j : Nat) : Nat := 0x1d6c6850800000d4204e2000073400c4001b38b630041dc58990c
def g31D6 (j : Nat) : Nat := 0x4620080104318820103c006308042082104400c6010441078010410184e04401061007c080318021002018228020802b28008040a83de6d367bcda42402041dee307132060ae4a1e8ca500000080300000040100000001fe218c3fe63907fcc620ff18c41ff31483fc62907f4c520ff98841fe31083fa62107f0c420ffa9021fd52043fa64087f8c010bf28c657c504cafca3185f14530bf28e417c51482fca2107b88420bf284213d540ca7aa9984fd5120afa9a415c53482eea2905d145209eaa0413f54442dea4885b14910
def g31H6 (j : Nat) : Nat := 0x72e000002100000000000000000000000000001ce00000000000000c3dc8c00000000000000000000010c800001a18000000000000000000103400000aaa00000000000000000000010178400000000000000000000000007840000000000000000145000000000000000000031f000000000000000000000081c000000000000000058c0000000000094bc258c000000000000004480000000059400000000000000000000000000000000000000000000000007a60000000000000000000000000000000000000000029a000c44000000000011000000000000000b2c0000000000000000000b820000000000000000000000000000007360000000000000000000000000000000000000000000000000000000000004820000000000000122e91000000003818000000000000000000000000000874400940000010900000000149800000002c7800001e040000000000000000000000000000000000000000000000000000002420000004280000000000000000dada1c0000058e0015080082a0012000
def g31D7 (j : Nat) : Nat := 0x30043310210480332c01148418430090840c521c010f0044c100ccb0405b0c21ad8c2b096807258422c1a00fe32fd32fc32ff30fe30fd30fc30ff20fe20fd20fc20fe10fd10fc10
def g31H7 (j : Nat) : Nat := 0x184becf9f4a40034780000000000000000001888000000000f1c101400000000cc166ba0703d020004e4220000008a000000000000890000000000011196800000c9802f41000000000004863ae00000000001a830999d9b60036b41800115247000001d7400000a43e41c3b0c308001cbc9b91a00000000000001c2b160017780051900000000600000002ca800500813010
def g31D8 (j : Nat) : Nat := 0x203f
def g31H8 (j : Nat) : Nat := 0x95a580000000b1937a568a8000041f4830040061fc000000000000004200000001e40000000012ad30000184001a0024237002177ae600000000094
def g31L : Nat → Packing
  | 4 => (14,4,3,0,0,0,0,g31D4)
  | 5 => (39,3,3,0,0,8,0,g31D5)
  | 6 => (35,2,3,0,0,9,0,g31D6)
  | 7 => (14,1,3,0,0,8,0,g31D7)
  | 8 => (1,0,3,0,0,0,0,g31D8)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 22 4 9 4 1 g31H5
  | 6 => lookupWord 9 283 2 11 6 1 g31H6
  | 7 => lookupWord 9 103 4 11 6 1 g31H7
  | 8 => lookupWord 8 55 1 9 4 1 g31H8
  | _ => fun _ => none
def g31 : Forest := ⟨31,8,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 14=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_1 : block g31 5 1 38=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 39=true := (@block_merge g31 5 0 1 38 g31P5_0 g31P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_11 : block g31 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_20 : block g31 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 35=true := (@block_merge g31 6 0 11 24 g31P6_0 (@block_merge g31 6 11 9 15 g31P6_11 g31P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_0 : block g31 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B7 : block g31 7 0 14=true := g31P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P8_0 : block g31 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B8 : block g31 8 0 1=true := g31P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact g31B4
  · exact g31B5
  · exact g31B6
  · exact g31B7
  · exact g31B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K4156) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 9 := lower_forest (g:=g31) (i:=0) (hints:=206561872390) (before_sound K4156 V4156) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K4156 9 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V4156 low31 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffff8f3cff7cee8f,0xffffffffffffffffffffffffff001c6de9ac87),(0xf7c7fedb7ff2,0xaa4128f26672),(0xfffffffffffffffffffffffffff8ff0fe7f97d,0xffffffffffffffffffffffffff45ae9605d969),(0x0,0x0),(0xff07f31996da,0xfeffd7199298),(0xfffffffffffffffffffffffffffff803a6a5ad,0xfff3ebb6258c),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(16,4,8227,0,4),(32,2,4117,0,4),(0,48,98311,0,4),(0,1,2102,0,4)]
def g55A : List (List Nat) := [[],[33,84]]
def g55D4 (j : Nat) : Nat := 0x8f59642043e02108010
def g55D5 (j : Nat) : Nat := 0x200841210840832044020001154854874a0f101402fca010df94b10df21621bd54042fca4085f14810df21021f421043f640087e08010
def g55H5 (j : Nat) : Nat := 0x5600
def g55D6 (j : Nat) : Nat := 0x6406832234088110c80bfb5b300fc21ff10fc10de31dc31
def g55H6 (j : Nat) : Nat := 0x6480000f4000011114800000000000016600000ee00e18004a000000000010000000000039ce7c40000000000000000003100000000008
def g55D7 (j : Nat) : Nat := 0x1207f
def g55H7 (j : Nat) : Nat := 0xe3004200d100185400c000000000000000000000000000000000000000000000000000006a0000000000006900000000000000006b000000
def g55L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g55D4)
  | 5 => (10,2,2,0,0,7,0,g55D5)
  | 6 => (5,1,2,0,0,6,0,g55D6)
  | 7 => (1,0,2,0,0,0,0,g55D7)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 6 1 1 g55H5
  | 6 => lookupWord 7 49 1 9 4 1 g55H6
  | 7 => lookupWord 1 61 0 8 3 1 g55H7
  | _ => fun _ => none
def g55 : Forest := ⟨55,7,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 2=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 10=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_2 : block g55 6 2 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 5=true := (@block_merge g55 6 0 2 3 g55P6_0 g55P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P7_0 : block g55 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B7 : block g55 7 0 1=true := g55P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
  · exact g55B5
  · exact g55B6
  · exact g55B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 8 := lower_forest (g:=g55) (i:=0) (hints:=176128019663366) (before_sound K31 V31) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K31 8 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V31 low55 (by decide +kernel)
def g2110Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffffffd600e6b1b,0xfffffffffffffffffffffffffffffd2400420b),(0xfffffffffffffffffffffffffffffcbf099ca5,0x1089884),(0x2c0f1e6d8,0xc8512450),(0x300fe11e2,0x211ae11a0),(0x3ff001364,0x3fec56360),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2110C : List ColumnInfo := [(4,32,67610,0,4),(48,0,2062,0,4),(8,0,2102,0,4),(2,0,2108,0,4)]
def g2110A : List (List Nat) := [[]]
def g2110D4 (j : Nat) : Nat := 0x57d4d20
def g2110D5 (j : Nat) : Nat := 0x2043fd20
def g2110H5 (j : Nat) : Nat := 0x10000000
def g2110D6 (j : Nat) : Nat := 0x7209f
def g2110H6 (j : Nat) : Nat := 0x0
def g2110L : Nat → Packing
  | 4 => (1,2,2,0,0,0,0,g2110D4)
  | 5 => (1,1,2,0,0,0,0,g2110D5)
  | 6 => (1,0,2,0,0,0,0,g2110D6)
  | _ => emptyPacking
def g2110I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g2110H5
  | 6 => lookupWord 1 8 0 6 1 1 g2110H6
  | _ => fun _ => none
def g2110 : Forest := ⟨2110,6,fun i => g2110Y[i]?.getD (0,0),g2110C,g2110A,g2110L,g2110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P4_0 : block g2110 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B4 : block g2110 4 0 1=true := g2110P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_0 : block g2110 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B5 : block g2110 5 0 1=true := g2110P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_0 : block g2110 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B6 : block g2110 6 0 1=true := g2110P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110T : checkedTables g2110 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2110 0 0 0 = true)
  · exact (rfl : block g2110 1 0 0 = true)
  · exact (rfl : block g2110 2 0 0 = true)
  · exact (rfl : block g2110 3 0 0 = true)
  · exact g2110B4
  · exact g2110B5
  · exact g2110B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110G : graphValid g2110 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2110 : Lower true (varsX 2110) (graphGoal 2110) 7 := lower_forest (g:=g2110) (i:=0) (hints:=140875196270592) (before_sound K55 V55) g2110G g2110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2110 := extendKnown K55 7 [(2110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2110 : Known true K2110 := extend_ok (m:=2110) V55 low2110 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffff381cf3605,0x12a08b3200),(0x0,0x0),(0xffffffffffffffffffffffffffffec7e33cb93,0xffffffffffffffffffffffffffffe000000183),(0x11803ca8fc,0x50434c83c),(0x1e0fc01d6c,0x84f500c4c),(0x1ff000c66a,0x1ff9aac660),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(48,0,4109,0,4),(4,32,69657,0,4),(1,0,4156,0,6),(40,0,4117,0,4)]
def g4157A : List (List Nat) := [[],[67]]
def g4157D4 (j : Nat) : Nat := 0x27b6054d21
def g4157D5 (j : Nat) : Nat := 0x2100c01e7140bfa8a657f53486faa690fb4c921
def g4157H5 (j : Nat) : Nat := 0x28
def g4157D6 (j : Nat) : Nat := 0xbc040731240fd32fd21
def g4157H6 (j : Nat) : Nat := 0x1e7900e6000000001a00f0000000000000
def g4157D7 (j : Nat) : Nat := 0x6909f
def g4157H7 (j : Nat) : Nat := 0x700280f40000
def g4157L : Nat → Packing
  | 4 => (1,3,2,0,0,0,0,g4157D4)
  | 5 => (4,2,2,0,0,5,0,g4157D5)
  | 6 => (2,1,2,0,0,5,0,g4157D6)
  | 7 => (1,0,2,0,0,0,0,g4157D7)
  | _ => emptyPacking
def g4157I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g4157H5
  | 6 => lookupWord 1 22 0 7 2 1 g4157H6
  | 7 => lookupWord 1 10 0 6 1 1 g4157H7
  | _ => fun _ => none
def g4157 : Forest := ⟨4157,7,fun i => g4157Y[i]?.getD (0,0),g4157C,g4157A,g4157L,g4157I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P4_0 : block g4157 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B4 : block g4157 4 0 1=true := g4157P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P5_0 : block g4157 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B5 : block g4157 5 0 4=true := g4157P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_0 : block g4157 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B6 : block g4157 6 0 2=true := g4157P6_0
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
  · exact g4157B4
  · exact g4157B5
  · exact g4157B6
  · exact g4157B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157G : graphValid g4157 (boundsBefore K2110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 8 := lower_forest (g:=g4157) (i:=0) (hints:=140806342311940) (before_sound K2110 V2110) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K2110 8 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V2110 low4157 (by decide +kernel)
def g16439Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffecf370fefa3,0xfffffffffffffffffffffffffffe0202022283),(0x171ccf7f1dc,0x44d5451c),(0xffffffffffffffffffffffffffff81f8f89a69,0x1e9b8289860),(0x0,0x0),(0x1fe0f008c7e,0x1fdad418c6c),(0x1fff0009394,0x1fffa869b90),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g16439C : List ColumnInfo := [(4,32,81939,0,4),(48,0,16391,0,4)]
def g16439A : List (List Nat) := [[]]
def g16439D4 (j : Nat) : Nat := 0xafa9a216f52442baa6085b54810
def g16439D5 (j : Nat) : Nat := 0x102ff10fe10fd10fc10
def g16439H5 (j : Nat) : Nat := 0x2c000000300000020ea
def g16439D6 (j : Nat) : Nat := 0x105f
def g16439H6 (j : Nat) : Nat := 0x302a00028bb
def g16439L : Nat → Packing
  | 4 => (4,2,1,0,0,0,0,g16439D4)
  | 5 => (4,1,1,0,0,0,0,g16439D5)
  | 6 => (1,0,1,0,0,0,0,g16439D6)
  | _ => emptyPacking
def g16439I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 7 2 1 g16439H5
  | 6 => lookupWord 1 11 0 7 2 1 g16439H6
  | _ => fun _ => none
def g16439 : Forest := ⟨16439,6,fun i => g16439Y[i]?.getD (0,0),g16439C,g16439A,g16439L,g16439I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P4_0 : block g16439 4 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B4 : block g16439 4 0 4=true := g16439P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P5_0 : block g16439 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B5 : block g16439 5 0 4=true := g16439P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P6_0 : block g16439 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B6 : block g16439 6 0 1=true := g16439P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439T : checkedTables g16439 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g16439 0 0 0 = true)
  · exact (rfl : block g16439 1 0 0 = true)
  · exact (rfl : block g16439 2 0 0 = true)
  · exact (rfl : block g16439 3 0 0 = true)
  · exact g16439B4
  · exact g16439B5
  · exact g16439B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439G : graphValid g16439 (boundsBefore K4157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low16439 : Lower true (varsX 16439) (graphGoal 16439) 7 := lower_forest (g:=g16439) (i:=0) (hints:=633387417338370) (before_sound K4157 V4157) g16439G g16439T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K16439 := extendKnown K4157 7 [(16439,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V16439 : Known true K16439 := extend_ok (m:=16439) V4157 low16439 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffe7ef3f1df3de67a5,0xffffffffffffffffffffffc000021940845125),(0x3a73c0face3f9b5a,0x1840020962a821a),(0xfffffffffffffffffffffffc7ff0e62525b0ed,0xfffffffffffffffffffffff67bb8d7284530c5),(0x3f83ff0539d24cde,0x3ecbed861f520cca),(0x0,0x0),(0xfffffffffffffffffffffffffc00062958ed33,0x3f7efee2e958ed30),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(4,32,98315,0,4),(8,32,98311,0,4),(32,0,32783,0,4)]
def g32815A : List (List Nat) := [[],[16,50]]
def g32815D4 (j : Nat) : Nat := 0x25d63947409bd89511029c644ca30b6d81328c26f6254630c7152304c32e5488620d954621882e960886209dd8553482746154d20ab19132482e8604c9209758c51482ac6448520ab992204832f54d4910cb153524434f53d491097d8d524426e6514910cb150524434f5314910d314c524425d63d48109b596520432e5494810d394e520432e5454810cb551520434e5354810d354d520436952840109ed9510043695244010
def g32815D5 (j : Nat) : Nat := 0x48220088403210840210401003062158000900030090180000018348001800001208006c0030091200366c180006c1800650183060c19b280c003000c00d100c0000001bc544cafea0995f14132bf28e817d51d02fca2205f54440bea9461dd328c2fca3185f54630de2a2617f524c2fea2985f14530ef18261be54882fea7105f54e20bf28c417d51883dc43105fd4d20bea9a41ed32482fea2905f14520f690a41ee20482fea7085f54e10bfa94217d52842faa3085f94210fd10421f920843f621086fd5110de2a2217f52443dea4885f54910f629221fa20443f240887d84110df2a021bd54042fea4087b94810bea9021ed52042fca0087e84010fc880213c544ca78a8984f952209e2a2216f524427ca8085b54810
def g32815H5 (j : Nat) : Nat := 0x1880000000000000000000000000001a84006206192246a000000000000000000000000000000000000001a1c0f488000000e680000000280800001e38000000000000048f434949647457c00010cfd7000e28004800000000000000000000000508f304371f00000000000000000000000000000038b000000007c900000000000000000cb0000000000000099c00000000b2e8500000092200000000001e60000000016700000000000246800000003e20000000000000000000000000000000000000000000000002a0000000078c000000000000000000000060800000000b69c1800000000e8c9b001e4c00000f3a002510000000000000090a0000000000000000000000002c900000000000000000001c1a8
def g32815D6 (j : Nat) : Nat := 0x84182110122033e79db6cf3c0000fd32ff40fc40fe30fd30fe20fd20fe10fd10fc10
def g32815H6 (j : Nat) : Nat := 0x63c39b62cda800000000000000000000000000000000000000000000007ac00000000000000000000000000000000000000000b320000028000000000000000001fb000000000000000000000000062a000000000000028300000000000000d2e00000000000000000000000000000000000000000000000d50000000000000000000000000000000a028a0000000000000000000000000000000000000000000000000000000000000007e900000000000000cbc0000064600000000000002110000000005c43400000000000000000000000016da4d00000000000000c7c52800000000000001d5000000000a400000000000d76000000000000000000024e00000000458002c9800000000000000010580000000007000000000003528000000000000000000000000000001ca00084c000000007a200236800f36003908fdb3c000001020000000000000000000000906000000000000000000000000000000000000000000000000000000000000000000000000005a16240068800000000554000000000002634b4004610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e58000000000000000000000000000003180000000000000000000000000f8400000000000000004040000000048c00000000420000000000000000000000000000373d2ea0200000000000000000000000000000000000000000000000c88000006a000000c1a00000000000000000000017f000000000002a4047f6598c00000000d4800000000000000000000018280000114c000000000000050f000000000e6000000000000000000000000000000000000000000000000000000000000000000924000000000000000000000000000000c1c000000000000016cd9076e000000000000000000000000000218b3e000001b90006cc00000001cf614e4c000a7400387000000007c9000000000000000021d00000057c00000000000000000012ac0048022280408
def g32815D7 (j : Nat) : Nat := 0x205f
def g32815H7 (j : Nat) : Nat := 0x1a3000000000000000000000002c0000262880000588000020000ca0000000019400618000000002e600000030ff2aa801d2000025c0000d400000000000000000000001a1000000000000030
def g32815L : Nat → Packing
  | 4 => (35,3,2,0,0,0,0,g32815D4)
  | 5 => (63,2,2,0,0,7,0,g32815D5)
  | 6 => (10,1,2,0,0,6,0,g32815D6)
  | 7 => (1,0,2,0,0,0,0,g32815D7)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 9 203 2 11 6 1 g32815H5
  | 6 => lookupWord 18 547 3 11 6 1 g32815H6
  | 7 => lookupWord 3 75 2 9 4 1 g32815H7
  | _ => fun _ => none
def g32815 : Forest := ⟨32815,7,fun i => g32815Y[i]?.getD (0,0),g32815C,g32815A,g32815L,g32815I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P4_0 : block g32815 4 0 35=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B4 : block g32815 4 0 35=true := g32815P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_0 : block g32815 5 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_7 : block g32815 5 7 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_55 : block g32815 5 55 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 63=true := (@block_merge g32815 5 0 7 56 g32815P5_0 (@block_merge g32815 5 7 48 8 g32815P5_7 g32815P5_55))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P6_0 : block g32815 6 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B6 : block g32815 6 0 10=true := g32815P6_0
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
theorem g32815G : graphValid g32815 (boundsBefore K16439) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 8 := lower_forest (g:=g32815) (i:=0) (hints:=175921995186690) (before_sound K16439 V16439) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K16439 8 [(32815,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V16439 low32815 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0x1f1f39fe70fe2fcecdef2bfdd16ee76,0x4182c304e22c1c981093d4146a36),(0xfffffffe5e1c603ff1fd23b77f6dd8aeedff89,0xfffffffc0004002d516a03b544695c88e8f709),(0x37feff038fe3fbfd3f29f63acd331de,0xdbaaf850aa1194423386232c8310ce),(0xffffffff9ff07fc0ffcdc6e80b747d532c93f5,0xffffffffff3e5c80ff8dc8e02b7e6c432481f1),(0xffffffffe0007fff0011636c77cb8673384ded,0xfffffffffddbff7e3a11774b77eb8633180dc5),(0xffffffffffff8000001e7bb3ef828a12fb62f3,0x3ffff7fbfcdfefbb3ef8288127b62f0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(1,2,4156,0,6),(8,48,98311,0,4),(24,4,8227,0,4),(16,40,81927,0,4),(0,16,32815,0,8),(4,33,67610,0,4),(4,32,65563,0,7),(48,4,8203,0,4),(4,34,69657,0,4),(2,1,2108,0,4),(48,0,15,0,7),(4,40,81939,0,4),(4,48,98315,0,4),(40,2,4117,0,4),(48,1,2062,0,4),(48,2,4109,0,4),(0,8,16439,0,7),(8,0,55,0,8),(48,8,16391,0,4),(32,0,31,0,9),(0,1,2110,0,7),(0,2,4157,0,8),(36,1,2074,0,4),(8,1,2102,0,4),(32,16,32783,0,4)]
def g63A : List (List Nat) := [[]]
def g63D5 (j : Nat) : Nat := 0xc1ee63655c07018532c1ee60655c07018532c3525d8650b315823183eea5802017610c2183dea581204764c940c17a97985cc7318540c27293985cc7318540c27e60945cc7318540927ea5731cf4218540d235cd921cf4218540c3561e969cb318c54083bea582208764c5408b5ea58320c61c854083dea581204765093083bea58220876505308adea58421061c8530c27e93985cc7318520c27e63945cc7318520837ea58320c765091082fea584210764c91083bea5822097610c10c0fe61655d07458810d07594935d07458810c17e61655cc7358810d07594945cc735881089b2a5656084358810837ea58320f7650810837ea58320d761081082fea584213764c810b1569b7598c714c810b156987598c714c810b1929d65588714c810b1a29d6558b704c81082fea584211760c810a17e9975e0d640c810
def g63D6 (j : Nat) : Nat := (if j<2 then (if j<1 then 0x320430f92b438ec9902187d86ddb754c810c3ec36ec3aa640861fa1f76995320430f90fbb2ca9902187d86dd4744c810a3ecb6eab22640851fa5e65591320430f90f32ac8990218de87dda634c810b2ecb6eb31a64085976587598d32042cbd2f32cc699021a5e87996634c810b2e4bacb31a6408697a1d6598d320429b92eb22c6990218ee87dda624c810b374bccb312640869ba1e65989320429dd2f324c4990216ce9798e624c810d6743cc731264087931d66398932042cdb2c3aac49902166c97595624c810a764bac8b1264087935978358932043c9aca41ac4990210fe97e19424c81087f4c6eca12640863ddd881509320423f52fc0284990218fb76e01424c810c7dbb30038a640855d65b751c532042aeb2c3a8e29902157697994714c810aba4baca38a640853d658741c532043aaeeb318e299021d547598c714c810eb23acc438a6408739dd9621c532043aceeab10e299021d6475588714c810f32b2ac438a640875cdd6801c532043ae0eb400e299021d7375600714c810eb83ab0038a640853de59841c5320439aac8b18e299021ce664988714c810e6ab1ac438a6408739591621c5320429ef2ca10e2990218f986ddb704c810abccb6ebb82640865e61b75dc132042af32c3aee099021979861d7704c810abd4bccbb82640855e25d65dc132043cd2cab16e099021cf186dc7704c8108fdcc285b82640853ee5942dc1320429f32c3a0e0990218bf84a11760c810c5ec2108bb0640851fe5975990320428ff2cbaac81902147d97995640c810c3fc3ccab2064086375db83590320432baebc1ac8190212bf9660843904108fc4c264b84820853ee59325c24104347f2bc3284208218bf865cd421041087fcbf0c990820843f65f864c8410423f130992e02082127d96e15428c4108fc4c284b84620853ee59425c2310428fb2c42ae418821c5c8558d720c410cba42902b90620857c640815c8310421fb2fc3284188210fe985d9420c41093ecb70aa1062084b726163508310423f130a12e0188212ef966084388410a5fca306bb042084bbe598210c210429f32d21ae0108210fe985d932d001087f4c2eca16600852fe51835db200431eeecc1486880218f776e094344010c7bbb706a122008437e61731cc6150a1f730b80e030a850bf985d0741853287dcc2e0380c2996355d980993318c71aaecc04c598c6383c75610705883186fcc2e6398c2a043be61721c8615031590eb1264a0081c9b945da64cc230e65c92ed3166118636e197650b308c217f30ba0e830a610ef985c8721853085fcc2e83a0c2906275d1831d0614821bf30b98e630a4189d845cc7318520a1e4bacb322840851ba5e65989420428d92eb2ac4a102145e97996634c810a2e4bacb31a640851ba5e65989320428d92eb2ac499021cc563588714c810 else 0x1d4298210c3e4af0ea14c10862fe1f4350a608421ff2ec1c653042187f952197210d10c3e4370ab908688637e0e831d9424429db25418eca12214ef9260c7650910c6ec19063b2848853da44831d94244317f303b686a1221c3f951db4350910c5fc25083b2648853b64a841d9324429df24c20ec992218bd84210764c910c3f436ea3a2648851f261655ca640428fb2c42ae53182187f862157298c10a3e4c2cab94c60851f65a855da430430ff0d32ae52182147d92dd96550c10c3ec34cbb92860871799663dc9430431df05412ec2182147f956097610c10a3eca904bb0860863b608825d8430428ff24bb2ca2182187f95e197210c10c3fc370ab90860861f21b855c8430422f930b2ae42182187f865957210c10cbbc2902b90860867ce07805c8430432f70a402e4218219f0812017210c10c77cbb05324c40863be5d8298e620434d92ac14c7310212ef9261b4398810977c930d21cc40849f6626590e620434dccac1487310212ed92e194398810c3fc3ccaa1cc4085ab64a6450e620425df24c308731021c3d65dd27458810d36b2b053a2c408697597835d1620434baca41ae8b1021a6d65e0974588108dfcc2e83a2c40852fe59741d16204387acaba0e8b102159c935d07458810e2eb2ee739ac40869b595829cd6204347acbc22e6b1021a3d652117358810d36b2f04b9ac40849fe61651cd6204347acb420e6b1021a3d6561073588108efcc2e639ac408537e59731cd620438bacab98e6b102159c945cc7358810b4eca0e6b1ac4085ab6508258d620434dacac1686b1021aad6460b435881093fcc2cb21ac4087875974390d620434dacac1486b1021acd6360a4358810c3fc3acaa1ac40861f21d6550d620431b90eb1a86b10210ff9661c4358810c3f43aca21ac40861f61d6510d620431bb0db9886b1021a6d656084358810c3fc32cab9e840868fe196550f4204393aed31a87a1021c9d7658d43d0810c3fc34cab9c84087179957398e420428fb2dc2eeca102147d962177650810c6fc1d07bb2840853b64a83dd9420429e922c1eeca10218dd8320f7650810a7cc8103bb2840861f61a65dcd420428fb2dbacc6a102147e979966350810c3f43ccb31a840851f65b7558d4204387f2bbb686a1021c3f765974350810c5fbb503a1a840871b997739894204395cc9b9cc4a10214ee9798e6250810b56cb687312840878b59484589420438dacbb9ac4a10214ec9758d6250810b56cb686b12840878b59743589420429ef2cc18e2a1021c766598c7150810e7331cc438a840873958d621c5420438f4cb31ee0a10218df83a0d7610810c6ec1906bb0840861fe1e65593320430ff0f32ac91902117e98995738c810c3fc34cab9c640862fe1284dd9320429db25426ec990214f491613764c810c5ec2109bb2640861fe56871d9) else (if j<3 then 0x5e4d801c542cc71eb2e40a8530663af1902054298331cea4c2eca166318d7525d42cc5608c75ab0ca1662b046387e95a1b7050931c3ecad0db828498e1fe5787508604c70f92bc3a8430263cd79660c715083187e4c2c4b848218d3da5b801c542486baf26c00e2a12434f696e00714c921adbca30038a6490ebc64081508604875e32040a64302438fb80a017610c21a7b48900bb08610e3e600805d843086bcd22402e421843a6c956083158021c5fcb10ea1263a051fa4776dd53290327eeb408e89948187d86dd4714ca40c3e43f0a994c32068fe14844ca619034ef0a40a6530c81a74852053298640d5a42102994c32063de06811d9325031eb02408ec9928147e911db754c940a3f488ec3aa64a052fa4476d09325029ed223b6e29928187e86dd7714c940c3f436ea38a64a061fa18751c5325031bf30b98e630a81c9c945cc7318540c6eb9b04398c2a063760e739c8615029db2539ce430a810fe98dcd721854087ecc4e6390c2a063760e731c8615031df30b90e430a81c9f739cf4218540e4eb98e7a10c2a05ab64873d0861502d6d2239e8430a81ab742a073218540c3fc3f0a990c2a061f21f854c8615030ff0e42a6430a8187c872153218540c5fc3e84990c2a062f21f424c8615034ef0bc0a6430a81a77852053218540d3a42902990c2a06add08814c8615035a92cc3e6318a819d5879cb318c540b6b4b4e598c62a063be0a821d9315031db04410ec98a818bf981db424c540a7acbf0630e42a06b5e0e83187215029eb2e418c390a81ad58320c61c8540e73cbb0430842a062fe6376cc94010317931bb264a0081cdb945da62cc230cec4c2eca16611863de06811d9424c31eb02408eca12618bd746087418530a76c94e9390c29843fa63745c8614c21fb313a0e430a618ef985c87218530b56c90c8314829863be0a821d9414c31db04410eca0a618bd94219721053095fcc284308829853d65f84187214c356f09420c390a614f59721061c8530d5ac210830e4298739e5d82184214c25b930bb285188618dc98dd9424c030a7748f0cb90879063be18815c843c831df2ec108730e418ec976084398720d73c8b0421cc3906b92458210e61c8355f2cc108720e416ad9210e6190720e364aae530863906ade10815cc614831bf30b98e630a41c9f945cc731852095ecc6e8218c29062f61f7410c6148355ee8c108630a412bd9810c6190520b56c908630c82906b525987cc6314839af2ec18c218a41e979460c610c520c5ecbb0c21c821062f6617690c410831df31bb4869004187f86e157210f10cbdc2900b90878861fe1b855c8438432ef0a40ae421c218f58660c7150a10a3f4bcc1baa650851fa5e601d5328430fb0dba8e899421c7586dd4714ca10e3ac30ea38a650871ddd6601c5328438e8eb300e29942187f95e else (if j<4 then 0x41f40540a8fa5640541001502a0540a81502a0540a815040054c681502a08010015616080e09c10400807d02002a0540aac758e0540a81502ac0c0a92402a0800a8150400801001502a0540a81502a0540a8150400540001802a4917b2f61440540a81502a0540a81802a0600a81802a3e87d2e9248b707d01502a0540a8200400540a81502ab1c8101502a0000a9240401855901502a0540a81502a0540a8150400800a81502a0540a81502a0540a81559e96c0a8fa1343e84d2c758e0540c01502a0800a81502a6349212402a7055d1c157470410015248ac959015030518100155640540a8180303e81002054aa74100fa02aa400a81502a0540a81502a7053d9245069ec4d0151342680a81502a0540a81502a054a701502a055398150400804d01502a2680aa7302a3e81001502a0544d01502a2680a8151f49ac0a81504098c0aa5b4b64900aa4902a0800a81502a0540a8154829040a8151f40540a91c02a0551c81502a0540a81502a0540a81502a8e40a8150400540a81502a0540a81502a8890d01502a0800a9c1040835001f33d63e80a815238054f19e302a0540a8153b60540a81502a0540a8153c65e0ed81529c5589202002a0540a9c928c7047d0fa1f46d09c89a34e654c681502a0540a81502a0540a8151f40540a81502a054c00fa02a3e80a8151f4054bc0152e058ca70200400540a81502a0800a95602a5380a81528c5189c9312480540a91c02a0540a8150300540a81502a054879021da3e8768db1922f0578a21342203d86e0001842c84c0740a0100150100540c01501000187f75a007158843c7b40ee3b82c421d3ea4371dc16210f0feeb408e0b10874bf9460c7158252c6fcc2e6398c2a16b5647835c06150a1fb31398e030a858dd839cc7018542c7ab9d02380c2a143fe61421c560cca1fd2c40ae1a12650fe96a077050932d3bb2d03b80c29969d19681dc0614cb8f6cbb84e030a65c7865dc27018532d1fb2f08b80c29968f197845c0614cb47ecac20e030a65a3c656107018532d3bb2d02380c29969d196811c0614ca3f730b80e030a65c7b655c07018532e3c32ae0380c29943f662741c0614ca8fd2d42ce3b026587e86a1671d8132a3e4b30b38ec09961fa19859c7604ca8fb31b2ce3b026547d9819671d8132cb6c2b0538ec09963d66271d87604cb8ed2b38ec3b0265c75959c761d813297ccbd01b0ec09943fe61429c7604ca5f122c00c8302654f596e00714cb41c7acb902994c1a0ebc640814ca60d0727f0a402e421c8387d86dd7704ca41c3ec36ea3826520e1fe1f854ca609070ff0e42a6530483a3f852113298241d3dc2f00994c120e1fa1b75dc1325061ff2ec1c643028387f87e153218141c3fc390a990c0a0e9ee17804c8605069eb2dc00e2a16638f586e007150b31c7ac330038a8598d7 else 0x580d01430480102c30240000c0d13000412030200c0c080b00c2590020802040700c203c1004030866041600420300f0a2a041606300624056404050040f0f2405a4040d01c128984898100412092600c249a400926054004a40407298120c12040200c201d30080201d300c40040704829001034103412081200c2020102c101c0b0805041200424901015800802004200c108009080b034030c0d00c0b0e4001c2004090816030201c18000100830080b080000420580b080e040e0082fcc090083590090083004103010026900202410540a81502a490810152ac5580a81502a490e0aba02a0540a81502a0541002002a0540a820668491911240407041001502a0547d12)))
def g63H6 (j : Nat) : Nat := 0xc80000160c0000094200000000000000000000000000000000000000000000000000950000000000000000000000000000000000000000000000000000000000a3800000001c600000000000000000000002c580000000000000000000000000000000060100000000293001430000000000000000000000000000000000000000000000039400000000000000000006050000000000000000000000000e080000000000000000b3a003c979000000000000000000000000000000000000000000000000a690400053e0000000000000000000e232180010000000000000000000000000000000000000000000000000000000000000000021b00000000000000000000000000024b8000000000000000047a110000000000000000000000000000000000000000014b40a0010100000000000000000000000c6800000000000000000000000000043c000000000000068700000000389000000000a000000000000000000000000000000000000000000000000001ce000000000020
def g63D7 (j : Nat) : Nat := (if j<10 then (if j<5 then (if j<2 then (if j<1 then 0xd86dd5420425fa1e6550810c7f76995420425f21d6550810c7f76595420438f59664508108fe87d8d420423f21d6350810cbf76d0d420439b9966250810eae64989420439b5956250810ced621c5420435d9947150810d75651c5420436d9907150810de6621c542043795887150810df2801c5420437c60071508109f986dc1420435e9977050810d7965dc1420431f5da65cc810e5e6558f320431f5da658c810e6e6558a320431fe17764c810c7c85dd9320423fa1c764c810c7f76dd5320431f1db754c81097d86dd5320431fdd8754c810c7c761d5320425fa1e654c810c7f76995320425f21d654c810c7f765953204397996634c810e5d6598d320439b996624c810ece63989320439b595624c810ecd63589320435ddd7714c810d7475dc5320433b588714c810d77751c5320435d1d4714c810d76651c5320435d594714c810dd6631c5320437558c714c810de6621c53204379588714c810df2801c5320437c600714c810d7b75dc1320435e1d7704c810df371dc1320437c1c7704c8109f986dc1320435e997704c810d7965dc1320435edd4704c810d78751c1320437c1c4704c810c7e855d8320425fe19750c81097d87994320431f5da650c810d3e655d032042af6184390410abf86508410436e5097010410cdd635c8310423fe197308410ced73588210427d61c3108410df0315c0210432f5d942d00109f4815cf200433ddda4344010cf77650d100427d21d4244010cf776509100433dddb32440109f4874c9100433ddd93244010b37854cb41906cd61432d0641c5d75d8c325061f61b7550b31cd576993318c7355da62cc631b968498b318c6e561262cc631f874290b318c6d5e1542cc631ad586cc5608c62fe1d64192218df8758c638863ee1d601822187d87d964348787d974390d21c5d75d8c32503365da64cc230cd97698b308c3e2d0a42cc230b5b8550b308c21f61b755083087f8759643883875974390e20a5f855d3634429761672d8d10a9e849cb63442a761272d8d1087c865d6434421f61f6590d10c5d75d8e43442a7a1b4390d10c9e76d0e4344387d974390d10a6d85dd3624432b5d074d8910a6d85dcf624429b61673d8910aae849cf62442ab61273d8910a6d8590f62443a3d0e43d8910e8f4390c62442aba1b4290910cae76d0a42443a3d8f4290910e8c63d0a424421fa1b7550910c5f75d8d4244317dd46350910c6f75d89424421fa1b754c910c3f75d91324430fdd4644c910c6f75d89324421f219750c9108be869d0324422f219740c9108bd87d90324430f5d7640c9108bd87190324430f5d4640c910c5d75d8c32443279d3630c910c9d74d8c324431b5d7620c910cae74d88324432b5d3620c91087f865d6430421fe1d6590c10e1d65d0e430421f61b755081087d86dd5320421fe19750c810 else 0x550a610c2b7e0d4298430afb8050a610c23fa1c4298430af68110a610c3add0a6190430f8f4290a310c2b7e19428c430b5f8550a310c2f6e01428c4308ff8750a600c337e13764c030cdd84dd9300c337e0b764c030cdd82dd9300c27721d424c030cdf76509300c23f6187150f209ed821c543c833be197210f20af681dce61c83a7d0e43987208fe8710e61c82bb6084398720abd8610e41c82eb60843907208fc8758d41c833be197210720ced7298441c833be19720c720d6c855c831c833b5ca610c7208fe81dd9438831f5967110e20e9f4390e61882bda044398620f8f4390c218833de107158d20cf5841c5634823fa047650d20cdf639c443483375cc6318520cbf749d0614832f5d07418520ade831d061482b760c7418520af6811d06148337dce7318520abf845cc61482af2117318520abe841cc61482af6107318520cdd731cc61482bda047318520af681d0c61483a7d0e4318520af68190c614823fa1c43185208fd8710c61482bb6084318520af48150861482bd2053218520cf58718741482bd2056390520abe8610e41483a7d8c4390520bad8210e414823f21d6350520af48158d414833b5c86110520eb584184414833d61c61cc520bd587cc6314833b5c8610c520ed583184314823f6187150c208fc815d843083a7d0e4398420af68190e610823fa1c4398420af68110e61082af6184390420cbd7690c41082bb61b7488420ced76dd221082f9a077488420aed861d221082bb61b7388420ced76dce21082f9a077388420aed861ce21083e3d0e4388420aed8610e210833be137648020cef83dd9200833b20f7648020cef7690d200833bdd943480208fe87d8d42c423f21d6350b10c7f76dd532c431fdd8754cb10d7b751c132c435e1d4704cb108ff865c8438427d2057210e10cf5861c5428423fe19738ca109f4815ce328431fddb754ca10c7e60dd5328431fdd8754ca10d77751c5328435d1d4714ca10cf5861c5328423f61e5498210a7d8590e60843a7d0e43982108fd8710e60843abd0a42982108ff8750a608429fe154298210af48150a608423f61c42982108fd870ca608429f6143298210abe840ca60842af6103298210cbd7650b408432fddb42502109f4815cf20842b760a74d8d108fc865c84344337d8d7210d10c7f851d9424431f2147650910cbc76d0d424423f219738c910cbf645ce324431fe14764c910c7c851d9324431f1db754c910c7c761d5324438fdd7644c910e3c75d91324431f5957299010c7d655ca630425fe197590c1097d87996430425fe1d6590c10f1d65d0e430431fdda6550c10c7f7659543043979966350c10c7d651c5430431f5d96510c108ff865c8430427d2057210c10c7d659c443042bb60a6498810cdd7398e62042bb60a6398810c7f85dd9420431f217765081097) else (if j<3 then 0xd9329031fddb754ca40d3f751d1329029fe153298640af4814ca619029f6143298640af6810ca619026fe1d3210640b3f854c841902ed20532106409bd870c841902cf61432106409bf874cb40902afa0763d09408fc865ce325023fa04764c940c7c76dd5325031f1d8754c940cbc76d09325023fa18714c940cdf639c4325029f6177318540a7d859cc6150337dce7318540cdd731cc61502bda047318540af48154c615033bdca7218540a7f855c8615029f6147218540ade831c861502b760c7218540ced721c861502bda047218540af681cc8615023fe1d32185408fc874c8615029fe153218540af4814c8615023fa1c32185408fd870c8615029f6143218540cbe76d0b31502f561f318c540f9742cc6315032f1db424c5408fc865c8315032f9db420c540e9f63d08315033d61c61c85408fe86dce215032f1db42485408fc865cc21502bb6086108540ee582184215023f618714c840af681cca611023f21d3298440a7f854ca61102bee0132984408fe870ca611029f6143298440af6810ca61102af61a3290440ead628ca41102afe193290440b3f854ca41103ab5893290440bbb804ca41102af6183290440b3d850ca411032fe0f7650040cbc83dd9401032fe0b7650040cbf76cc9401026f21d3250040cbf764c940103ab58932500408fd861c542cc29f61474987308fe8795261cc29f6177298730eaf4290a61cc23f21d4298730a7f8550a61cc2bd20542987308fe8710a61cc3375ce6110730cdd7398421cc2bb60a6498a308fe81dd9428c23f21d6350a308fd861c5428c23fa1e5498630eaf4290a618c23f21d4298630a7f8550a618c2bd20542986308fe8710a618c23fe197210630abf86508418c32f5d942106309df8750a318c2b7e19428c630dd9425c2318c27761e540c630f8f42908318c277e1d420c630adf86508318c2d7e15420c630bd481508318c27761c420c6309df8750b308c376e1176cc230dd9845db308c376e0976cc230dd9825db308c2f6a0654cc230bda8194b308c2f6a0742cc230bdb8650b308c3765d942cc230bd88150b308c2f6a0442cc230aed82190624c23fa0476509308fe861c5424c2afa106218530abd84188614c33b5c86218530a7d85dd0614c32fdd27418530cbd741d0614c2bda0474185308fe87950614c23f61e5418530cef729c8614c29fe157218530a7d851c8614c2afa107218530abd841c8614c33b5c87218530af6811c8614c2bda074218530eaf42908614c23fe1d42185308fc87508614c29fe154218530af481508614c23fa1c42185308fd87108614c23f2197210530abc86508414c33d61c61c8530aed82184214c3b96086108530adc8650a304c23f61871508308fe87952610c2bda065498430af68194a610c2bda074298430eaf4290a610c23f21d4298430a7f8 else (if j<4 then 0x60d06bd2053298341a7d850ca60d074fe157210e41c7f76dd5329074fdd4744ca418ff874ca609069fe153298241afb804ca609063f61c3298241a7d850ca60906be60032982418fc874c9609063f2197094d418fc865c2525063fa1b70549418fc865c3325063f219738c9418fc865c2325071f1db754c941c7c761d5325063fa1b704c9418fc865c032506bee015218141af980cc8605063fe1d3218141a7f854c860506bee0132181418fd870c8605069f6143218141c7f751c1621076d610714c841a7f854ca60106bd2053298041a7d850ca601063f21d32580418ff865c254cc63fe197094b318fd86dc152cc63fe1970d0b31cf5861c542cc63f61b7050b318ff865c042cc63f61e5498331add8395260cc7abd0a42983318ff8750a60cc69fe154298331af48150a60cc6bee0142983318fd8710a60cc6b760c4298331dd7845db318c775e0976cc631dd7805db318c6f560264cc631bd580953318c6f560262cc631bd58094b318c6f5e0152cc631bd580d0b318c7755d942cc631bd78050b318c6f560042cc6318fd87952608c7abd0a42982318ff8750a608c69fe154298231afb8050a608c63f61c4298231af98010a608c63f21d42582318fc865c2544c63f2197094931cbf645c2524c63fa1b7054931cbf64dc1524c63f21970d09318fc865c2424c63fa1b70509318fc865c0424c63f61e5418131af980950604c6be6025218131afb80548604c6be6034218131eaf42908604c63fe1d4218131a7f85508604c6bee0142181318fd87108604c63fe197095031c7c751c5620c71fdd47058831c7c751c1620c6af61070588318ff865c2520c63f61b70548318ff865c3420c77560c71508318fd86dc1420c63fe1970108318ff865c2410c63fe1970104318fd87952600c6be6025298031eaf4290a600c63fe1d4298031a7f8550a600c6b7e0d4298031af48150a600c63f61c4298031af98010a600c63f21d4258031e9f4390e60c863fa067610e21bad8210e41887a7d0e43982218fd8710e60886bd20542982218ff874ca60886bd20532982218fe87d91608863fa1f63582218fe8718d608863f21d42582218fc874c9608863fa1c3158221aed820c5608863f21970d0d218fc865c2434863f2197010d218fc865c3424863fa1b70509218fc865c3324863fa1b704c921af980d0c60487a7d0e4318121af98090c604863f61c4318121af48150860486bee0142181218ff874c860486bd2053218121afb804c8604867b6087150c21abd8610e41086eb6084390421d6c855c831087a7d0e43980218fe870c560086bb60831580218fe861c543542bd20543185508fd861c532d029f6147398740a7d85dca61d023f21d3298740a7f854ca61d02bd20532987408fe870ca61d029f61432987409bc8750931d032fdd9424c7408fe81d else 0x42bf61b420c4109fd8790831043ebd0a420c4109ff8750831042bfe19420c410cfd7650831042dfe15420c410bdf8350831043b758d420c4109fd8710831042bf618420c410df9425c031042bf61b4388410afd8690e21043b758e4388410f9f4390e21042bf6184388410bed8210e21042bfe194288410aff864ca210437e90d7088410df9435c2210433f6117608410cfd835d8210427f61f4308410afd86d0c210427f61e4308410afd8690c21043775ce4308410f9f4390c210427fe1d43084109fd8710c21042bf6184308410bed8210c21043ed90c4108410dfa435c0210437e50d70084109fe8790d5004377dce43540109fc8750d50042bfe194354010cfe835db400433f60d76d0010cfd825db400427fe0973d0010dbd7350b400427f61f32d0010afd86ccb400433f5db32d0010ddd73ccb400427fe1d32d0010aff864cb400433f5d932d00109fd82dcd400433f58f7250010dbf73d09400427fa1f3250010afd86cc9400433fddb3250010edd63cc9400427f21d3250010aff864c9400433fdd93250010cfd845db300433f60976cc0109ff8750b30042bfe1942cc010cfd7650b300427f21d424c010aff86509300433fdd9424c010cfd845db200433fa0d76c8010cfd835db200427f61e43c8010afd8690f200433f5da43c8010ddd7390f200427fe1d43c8010cfd7650f200427fa1e4348010afd8690d200433fdda4348010edd6390d200427f21d4348010cff7650d20042bfe194248010ddf73cc920042bfe193248010bf58290f10042fde0943c4010bf78350b10042fd60a4344010bf78250d10042fde0d4244010df4874c910042bda077098654c7d851c560d0f1fa147158243c7d851c56090f1fdd47158843c7f751c16210e9f6177298443af681dca6110ebda077098443a7d851c26110e6fa077050f429bc815c34350b37dce7318542cdd731cc6150abda047318542af681dc06150b3edc27018542adf835c06150ab720d7018542aef825c06150ab7a0c7018542add831c06150abda047018542cf9701c06150b1fa1671d8142c7d859c76050abda0770984428fc8750960ccb1fd967119132c7f659c0644ca3f21970d09328fe86dc1424ca3fa187050932c7f659c3614cb1f19670d8532c7f659c0614cb1f1967018532cbf749d0614cb2f5d07418532af6811d0614cabd2054218532cfb709c0614caafe117018532abc845c0614cabbe097018532abe841c0614caaf6107018532cf9701c0614cb1fd9671d8132c7c659c7604cb3d9c761d8132afa80d87604cb3d9c461d8132afa80187604ca3fe1d42d8132af88050b604cb1fa1671d8132c7d859c7604cabe6006418132c7f659c4604cb1f1967118132cf671184604cabe6006118132afb80508604cabda077098432c7e851c5600cb3d618714cb41a7f854ca))) else (if j<7 then (if j<6 then 0x35f217764c810df481dd9320439fe17764c810e7c85dd9320433fe13764c810cfe84dd9320433f613764c810cfc84dd9320433f60b764c810cfe81dd9320433f207764c8109ff825d932042df61b754c810d7f76dd532042df618754c810d7f761d532042dfa1e654c810e7f7699532042df21d654c810e7f76595320433fddb744c810cfc76dd1320435fdd7744c810d7c75dd132042bf618744c810cff761d1320433f1d8744c810d7f751d1320427fa1e644c810cff76991320435fdd6644c8109fc87591320433fdd9644c810cfd76591320435fdd5644c810e7e6559132042f7a1e634c810edf7698d32043d7dd6634c810f5c7598d32043b7591634c810bee8798932043bbdda624c810f6c7598932043bb992624c810cff7658932043b758d624c810eef7658932043dbdd5624c810f6c7558932043bb591624c810fcf8358932043f320d624c810cff76d0932042bfe19424c810cff7650932042fd205424c810bfb80509320437ddd3714c810cff761c5320435fdd4714c810d7c751c532042fe600714c810df7761c532043dd994714c810f75651c5320437ddd0714c810df4741c532043f598c714c810fe6621c532043f9588714c810ff2801c532043fc600714c810df6841c5320437d610714c810df6641c5320437d590714c810df5621c5320437dd08714c810df5421c532042bf61b704c810cff76dc132042fe61b704c810ef986dc1320437eddb704c810f7a65dc132043de597704c810dfb74dc132043f698f704c810fea62dc132043fa58b704c810df964dc1320437e58b704c810df942dc1320437edd0704c810df8741c1320435fa15760c810cff845d8320433fa11760c810cfd845d8320433f211760c8109fd87990320433f5da640c810d7d75990320427fe1d640c810cfd76590320435f5d5640c810e7e6559032042f7e0d640c810afd8290e61042bfe094398410aff8350a61042bfe1943944109ff825ce41042ef6084390410cfd635ca41042bfe195290410afd86cca41043b758f3290410aff864ca41042dfe153290410afd860ca41042df6143290410dfb325c2410437e4c970904109ff825cc41042ef60a4310410cff865c8410435fe157210410df4815c8410436f5cd42104109fd87cc841042bf61b3210410ddd73cc8410427f61e32104109ff874c841042bfe193210410b7f854c8410427f61c3210410afd860c841042df6143210410dfb325c0410437e4c97010410afd8695231042bf61a528c410aff8654a31042bf61b428c410faf4290a31042bfe19428c410b7f8550a31042bf618428c410df9425c2310433f611760c410cfd825d8310427f61e540c410afd86950310433fe19720c410d7f855c8310435f215720c410df4815c8310427f61e520c410afd8694831042bfe19520c4109fd87d0831 else 0xf5957358810bbf845cd62042ef2117358810bef825cd62042fd2057358810e7d651cd62042efa107358810bbd841cd62043775cc7358810edf7358d62043b71cd6358810eef8258d62043bb20963588109fe87d0d620427f61f4358810afd86d0d620439f5974358810ebd64d0d62042fb60b43588109fe8790d620427f61e4358810afd8690d620439f5964358810edd6390d62043e7d0e4358810bed8290d620427fe1d43588109fc8750d620439f5954358810edd6350d620427fa1c43588109fd8710d62042bf6184358810e7d6510d6204377dcc4358810bed8210d620427fe1d6494810cfd76592520427fe1973948109fd8798e520433f5da6394810ddd7398e520427fe1d6394810cfd7658e520427f61e43948109ff8750e520433fdd964548109fd86dcd520433fdda6354810cff7658d520433fdda4354810cff7650d520437d5907154810df6631c5520437d58c7154810df6431c5520437d50c7154810bbf83593420427fe1973d0810d7d655cf420436f59173d08109fd8798f420433f5da63d0810ddd7398f420427fe1d63d0810cfd7658f42043af59163d0810bbf8650f420436f5d943d0810f3d6550f42043e798d43d0810f9d6350f42042ef20543d0810cfd7658b42043af59162d08109ff865ce420435f99573908109fd8798e420439f9966390810ddd7398e420427fe1d6390810cfd7658e420437be1d6290810ded7358a42043bb58d6290810fae63d0a42043eb58f4290810d7f85dd9420435f2177650810df481dd9420433fe0f7650810cfe83dd9420433f60f7650810cfc83dd9420433f60b7650810cfc81dd942042ef60e64508109fd86dcd420435f9977350810d7d65dcd420436f99373508109fe8798d420433fdda6350810d7f7598d420439f99663508109fc8758d420433fdd96350810d7f7558d42042ef61b4350810dbf76d0d42043cf5974350810bbe81d0d420437bdce6250810eee6398942043ebd0e6250810cff7658942043eb2116250810def7358942043bb58d6250810faf43589420433f58c7150810df6831c5420437d60c7150810df6631c5420437d58c7150810df5621c5420437e98f7050810df963dc1420437e58b7050810cff835d8420433fa0d7610810cfd835d8420433f20d76108109ff865cc420427f61e6310810cfd7698c42043775ce63108109ff8758c420433f5d963108109fd87993320433f5da64cc8109ff87593320433f5d964cc810e7e655933204377e1d63cc810edd6458f320433f5d962cc810bdf8358b32043b758d62cc810bdd83d0b32042bfe1942cc810bdf8350b32042fd20542cc810bfb8050b320427f61e648c8109ff87592320433f5d9648c810e7e65592320427fe19738c810d7e655ce320437be1d628c810eed6458a320437b5cd628c810d7f85dd93204) else (if j<8 then 0xd4298210afd8310a60842bf60e32982109fc8750d508433fdd943542109ff825cf408436f5cd42d02109fd87ccb40843775cf32d02109ff874cb408427f60b7350210cfd63dc9408436fdcf42502109fe87cc9408427f21d32502109ff8750b308427f21d424c2109fd8790f20843775ce43c82109ff8750f208427fa1e43482109fc8750d208433fdd94248210cff76cc92084377dcf3248210cff764c920842fd60a43c4210bf78250f10842fde0d42c4210cfc865c8434435fe157210d109ff8750e524433f1d94354910cff831d9424433fa0c7650910cfd831d9424433f20c7650910bdd83d0b32442bf21942cc910bdf8350b324439fe14764c910e7c851d9324433fe10764c910cfe841d9324433f610764c910cfc841d9324433f1db744c910d7f75dd1324435f1d7744c910afe861d1324433f1d8744c910d7f751d1324433f1db424c910afc86509324433f1d9424c910b7d83dd165042df60c7459410d7c74dcd650427fe097399010d7f855ca640437d2057299010dfb805ca640427f60b7359010cff835da540433f20d76950109ff865ce540427f61e5498c10afd8695263042f760e5498c10d7f855ca630435f2157298c10df4815ca630437ee017298c10b7d85dd163043af1d16458c10aff82591630427fa1e5458c10afd86951630433f5937258c10b7d851c963042efa107258c10bbd841c9630427fe1d6494c10cfd7659253042f7e0d6494c10cff76591530437e5937054c109ff825db430435fe1d65d0c10bbf82593430427fe1972d0c10d7d655cb430436f59172d0c10d7e855da430435f6157690c109ff825da430427fe1d6590c10d7f875964304377e1d6390c109ff865ca430435f9957290c10d7d655ca430437758d7290c109fd82dd9430427f21d6550c10cff76595430435f21d6550c10bbd82991430427f61b7250c10d7e65dc9430435f5977250c10dbe64dc9430437798f7250c10ddd63dc9430427f6087150c109ff825d8430433fe097610c10cfe825d8430433f6097610c10cfc825d8430435fe1d6510c109ff865c8430433fe197210c10cfc865c8430435fe157210c10d7d655c8430437de057210c10df4815c8430437ee017210c10df8805c8430427f61f4398810afd86d0e62042fb60b43988109fd8790e62042bf61a4398810e7e6590e62043e7d0e4398810bed8290e620427fe1d4398810aff8650e620439f9954398810ebe6450e62043b798d43988109fd8710e62042bf6184398810bed8210e620439f5977458810e7d659d1620436fdd27458810bed829d1620439f5957458810bdf835d162042f720d7458810bef825d162042fd2057458810e7d651d1620436f5d07458810ebc7459162042bfe0d6458810e7d65dcd620433f5937358810e7d659cd6204377dce7358810bed829cd620439 else (if j<9 then 0x7158830cfd861c5420c3b75d9428c430cff845d8210c33f6117608430cfd841c563c837be057210f20dec815c843c83af10e6190720ebe4398441c833f611760c720cfd861c5428833f618714ca20cfd841c563483af5d06418520bbf845cc61483b75cf6318520edd7318c61482bf60f7418520aff835d0614833f5d37318520ebf845cc61483af2117318520cff745cc614833f5d17318520ef4815cc61482bf61f4318520ebd74d0c61482bf61e4318520edd7390c61483b75cd4318520afd8710c61483afdd04318520afd87d0861483afdd34218520aff8750861482bf61f3218520aff874c8614833f5cc6190520ebc4318641483afd086190520cff831d9414833f60c7650520cff841d9314833f610764c520cfd849da304833f6107158c20cfe815d8430833f2057610c20cff835d8410833f60d7610420cff845d8310833f611760c4209fd821c543c433fe197210f10d7f855c843c437e2017210f109fd8790e52c427fe1d4394b10bbc8150f42c42efa074350b10bdd83d0b32c42f7e0d42ccb10afe811d932c433fddb744cb10cfc76dd132c435fdd7744cb10d7c75dd132c433fdd8744cb10d7f751d132c435fdd4714cb10d7c751c532c437edd3704cb10dfb741c132c437e1d0704cb109ff825ce41c42ef6084390710cff635ca41c42dfe153290710b7d850ca41c427fe097310710bbd8290c41c435fe157210710dbd7350841c427f61f3210710ddd73cc841c427f61e32107109ff874c841c42dfe1532107109fd870c841c42df6143210710faf4290a31c42dfe15428c710bf58290631c43edd0a418c7109fd8795031c433f219720c710d7f855c831c435f215720c7109fd8794831c427f61f420c7109fd8790831c43ebd0a420c7109ff8750831c42dfe15420c710bdf8350831c427f61c420c710f9f4390e21c42fb60843887109fd87d0c21c427f61e4308710ddd7390c21c43e7d0e43087109ff8750c21c427f61c4308710bed8210c21c433fe197210e10d7f855c8438437d2057210e109ff8750e528433fdd94354a10df5431c5528433fa0f7650a10cfd83dd9428437da0c7150a10df5831c542842f760f42cca10aff8650b32842f7e0d42cca10bf48150b328433fa13764ca10cfd84dd9328439f983754ca10e7e601d5328433fddb744ca10d7f75dd1328435f1d7744ca10afd861d1328433fdd8744ca10d7f751d1328433fddb424ca10aff86509328433fdd9424ca10bf48150932843bd618714ca10df7741c5328437d1d0714ca10ef6601c5328437da10714ca10df5841c5328437dd08714ca10df5421c532842bf61b704ca10efa60dc132842bf60e5498210afd82d0e60842bf60a4398210aff8250e60842bf6084398210afd8394a60842bf60f4298210ebd43d0a60842bf60e4298210aff8350a60843afd else 0x4ca40d7f751c5329035f1d4714ca40dbc741c5329033f618714ca40afd838ca619033f21d3298640e7f854ca619039f2153298640ebc844ca61903bd2053298640afd869ca319036fd0a71cc940afe811d9325033fe04764c940cfe811d9325033f604764c940cfc811d932502bfa1b714c940cfc76dc5325035fdd7714c940afe861c5325033f1d8714c940d7f751c5325035f1d4714c940dbf421c5325033f1d8704c940afd82dcc61502bf61e7318540afd829cc61503af2117318540aff825cc61502bf6087318540afd8794c61502bfe1d5318540afd83dc8615033f5cf7218540afd879c861502bf60e7218540cfe739c8615033f1ce7218540e7f855c8615039f2157218540aff835c8615033fdcd7218540cfd735c861502bf60c7218540cfe731c861502bf61e5218540ebf73d0861503af9cf4218540ebd73d0861503af1cf4218540ebf72d0861503af5cb4218540afd87cc861503b75cf3218540ebf42cc861502bf61e3218540afd838c861502bfe1d3218540cff874c861502bf61d3218540cfc874c8615039fe153218540e7c854c861503b79cd3218540edd734c861503afd093218540ef7814c861503bd2053218540afd870c861502bfa1a728c540cfd7218631503afd08618c540fd672cc6315033fe08764c540cfe821d9315033f608764c540cfc821d9315033f5c8610c540ebf4218431503bde0c61c8540ef68318721503bd60c61c8540ef483187215033f5cc6188540ebf42186215033fe0c7648540cfd831d9215033f5cc6108540ef68318421503bd60c6108540cfd831c5621033f618714c840cff835d8211033f60d7608440ebf74d0a61cc3afd0a6190730cfe81dd9428c33f6187150a30afe81190624c33f1927118930cff811d9424c33fa047650930cfd811d9424c33f2047650930afc8650b614c3af5d06418530afd82190614c3bb5cb6218530eed72188614c27fe1d4218530afc86508614c2bf60b7418530afd829d0614c2bfe097418530afd821d0614c2bf61e5418530cfd74dc8614c33f9d27218530cfc749c8614c39fe157218530e7c855c8614c33fdd17218530cfd745c8614c3bd2057218530cfe741c8614c2bf61e5218530afd87d08614c3af5d34218530afd87908614c2bfe1d4218530ebe74508614c2bf61c4218530bbd82192414c27f2197290530cfe76d8a414c27f61c6290530cfe7618a414c3af1906290530cfd72186414c3afd086190530cff821d9414c33fa087650530cfd821d9414c33f20876505309fe86dc9414c33f1db62505309fe87189414c33f1d86250530def72189414c33f5c86110530ebd42184414c3bde1061c8530ef684187214c3bd61061c8530ef484187214c33f9db6488530cff841d9214c33f6107648530cfc76d91214c3bda106108530ef584184214c33f610)))) else (if j<15 then (if j<12 then (if j<11 then 0x252cfe831c56094b3f60c7158252cfe431c56094b3f50c7158252cfd849c76054b3fa0e71d8152cfd839c76054b3f90e71d8152cfd439c76054b3fa0c7158342cfd831c560d0b3f6087158342cfd831c56090abf61e7318542ebc845cc6150abf60f7018542cfd73dc06150b3f9ce7018542cfd739c06150abfe0d7018542cfd735c06150abf60c7018542cfe731c06150b3f5cc7018542cfe839c76050b3f60e71d8142cfd829c76050b3fa0c7158042cfd831c56010a7f20570d0b32cfd861c542cca7fa077050b32cfd841c560ccb3f6087158332cfd421c560ccb3f61071582329fc815c0644ca7f20570d0932cfe861c5424ca7fa077050932cff649c3614cb3fd9170d8532e7f65dd0614cb9f1977418532e7f655d0614cb9f1957418532ebd74190614cb9fd977018532e7c65dc0614cafda077018532e7f659c0614cb9f1967018532dfb709c0614cb3fd927018532cfc649c0614cb9fd957018532e7c655c0614caefe117018532cff645c0614cb9fd947018532e7c651c0614caef6107018532bf6811c0614cb7e5c07018532afd87d08614cbafdd34218532aff87508614cb3f5d37018532cfe749c0614cb3f5d27018532cfd745c0614cb3f9d07018532cfd741c0614cb3f9d974d8132d7e859c7604cb5f61671d8132cff649c7604cb77a0e71d8132dee829c7604cb7b60a71d8132ef671d87604cb3f61271d8132cfd829c7604cb3f50a71d8132cfe765d0604cb9fd957418132e7c655d0604cbaf5d06418132afe81190604cb3fd927118132cfc649c4604cbbe6006118132cfd841c5600cb7de00714cb41df5801c532d076f2057210e41dbf805c8439076f2017210e41dbf429c7329073fdd8714ca41d7f751c5329075f1d4714ca41dbc741c5329076fd08714ca41afd86dc1329073fddb704ca41d7f75dc132906bf618704ca41cff761c1329075fdd4704ca41d7c751c1329076f1d0704ca41afd838ca609073fe1d3298241e7f854ca609079f2153298241ebc844ca60907bee013298241cfc874c960907be2013258241cff801d9325073f600764c941afe86dc1325073f1db704c941d7f75dc132506bf60e3218141cff874c8605079fe153218141e7c854c860507bee013218141afe81dc1621077de007150b31df5801c542cc73f5897090631dbd425c0418c67f21d4258231fd542cc5608c6bf60a4158231cff801d9424c73f6007650931afd801c5620c6bfa077058831cfd625c2410c73f58d7090621afd83905608877de007150921df5801c5424877de00714c921df5801c5324873fe017610c21cfe805d8430873f6017610c21cfc805d8430877be017210c21dec805c8430873f611760c421cfd861c543943afdcd4298740ebd4298631d027f205738ca40afe81dd932902efa04744ca40afd861c5329033fdd871 else 0xb52cca50b52cb52cb52cc9a8c924c8a0c7f8c72cc660b52cc594b52cb52cb52cc510c420c378c2d0c228c1a4c0fcb52cc054714cbfac9c309bd0bf0497d4be80bdfc81309834bd7874b8bd18bc94bc10bb8cbae4ba609a4491bcb994b8ecb844b79cb73cb694b610b58cb52cb52cb4488a48b58cb52c8b508a48b4a8b448b3c4a5e4b31cb250af98b1ccb124b0a0b01caf98aeb474b8af149b70aeb4ae30add0ad70ad34acd4ac74abf09b70ab90aaa0a9b0a908a8600d08a8000d689a44a7109a440d68a68ca5e4a53c9c90a290a4b89c9024a8a458a3d4a3749c90a3149c909c909c90a290a20ca188a0e0a0809fb49f0c9c909e649c909c909dbc9cf09c909c309bd09b709ac89a449a4499c097d491bc993c98b875188b50983497d4975096cc964895e8958895049438936c92e8924091bc90f0714c9090900c8fac8f4c8ec88e448d9c8d188cb88c348bb08b508aa85fe88a4889c4894074b888bc8838876c86c4864085bc853884b4804c82148214829883c4804c804c831c8298819082148130819081308130813080ac80ac804c7fc8090c7f687ee47e3c7d947d107c8c7c087b607adc7a5879f8797478f0786c77c4774076bc74b8765c75d87578765c246c75d875785fe8751874b873ec7320725471ac714c70a470446f9c6ef46e946e346db04f5065046d085fe86c606bb86b106a8c6a0824a869606174689467c866fc665465886504645c639062c4621c617460cc60485fe85ee05f645ee05df05d005c345b685ae4594c5a18594c588057b456e8566455e01ddc5514546c53c452f8525051a85124507c4fb04f504ecc4e244d584cb04b9c4aac4a28495c48484758468c45e44560449444104368429c42182c643fe441944110408c3fe4246c3f3c246c3eb83e343d8c3ce43c3c3b943ac839d83954386437bc3714362435343468339c32ac31e0313830b4300c2f642ebc2e142d902ce82c642b982aa82a00198c297c28d4285027a8246c2700267c25d4252c24a8246c23e8236422e022142148207c1ff81f501e841ddc1d341cb01c081b601a941a10198c18c0183c17dc1734168c15e41518144c13a412b4057c1254051c057c114c11ac114c10c80d680d08102002f4074402f40fc0096c0f3c0e940dc80d680d080c600bdc016803d8043803d80b5806c00af803d80a7409f0096c02f407a402f402f402f402f402f4090c08ac082807a403d8074406c003d8057c02f40660057c03d802f405dc057c02f4057c051c02f404bc043803d8035402f402f402f4027001ec016800e4006000033fa0c7158254cfd831c5609533f6107158253cfd821c560d0f3f6087158243cfd759c06150ebfa037158843afe801c56210ebfa077058843cff71dc16210faf6107058843afe811c16210f3f1c47058843cfd821c56010f3f6107158) else (if j<13 then 0x9d599c456b859bc19af59a719a119945987997d19729965d95b5950d948994059405935d92b5920d2a392a399099914168e590998ff128658f6d8ee98e658e058d818cd98c318bd0a8018b298a8189fd895588f5884d878186b5863185ad85298439836d827d814580796d957fd17ee17e1574617d6d7ca17bf96d9470457b517a8579b97959795978d5787577cd774976c5766575097460456174017335728d71c171196d9570716fc96efd6ec09c316df56d956d356cd56c096b856add6a11696968e5686167dd675966b16609658412553d64ab9163153be565012a99647d63f9639963155301626d5661564961e9614160995ff15edd5e115d455c9d5bf55b4d5a815949587d467d57f9572d5661564955a1545154d5545153a953015235518d50e5506150014f7d2a394ed54e094cd14be14b5d4ab549e94941489947f14749467d456944c14419434d425d41b5413140893fe13f5d3d64246d3e90765d3dc53d64dc093d053cc93c680d693be53b193a9539c938fd385537ad37053639356c813134c5341d33bd33393291320d316530bd30392fb52f312e052e880d092e052d5d2c912bc52b412a992a3929b528640d08ef1128c5286527bd275d26d9260d2541247523a92349225921d417dd212d20a920011f351e8d1de4c1a51d611cb91c351bd51b2d1acd1a2519a118d518991899189918391838ab911791173116ad1605155d14d91455134cdcc913d1134c8a480af88b50cb948b50650502191280993c8b50993d11d90219021910e9041110890fbd0f150e90cef50de90d650cbd0c1503690b248b510aa08b508b51021909d509508b510951088502190801077d06f906f824a90219062d05a904dd0410dc69036902790219019474b8d08100c90068ffe474b804bcff60fbb8fedcfe58bb8cd18899c0d104d080fdb0f684f684f684fd08fc6002f4fbb8fb10fa68f684f684f9e4e7b4f684f93cf684f684f894f810f78c8b50bd78f6e4f684f684f684f624f5a0f51c02f40744f4bc02f49504f4389a4474b802f402f4f324f258f168f1080d08f060a80004bc0d68ef70993c0d68ef10b1ccee8cb0a0b01caf98ee08ed3cea24ecb8ec34ebb0eb2cea8402f439540660ea24ea24e9a0e940e898e838e7b4e70ce64004bc993ce574e4cce448e3c4e340993ce16ccb94993ce2bce1f0e16c9a44e0e891bc993c91bc75188b50983474b8e01cdfbcdf38de908940de0cddac765cddac02f4765c765cdd28765c02f4dcc8db84114cdc68714cdc68dc08db84090c090cdb24090cdaa074b8da1cd99874b8d914d890d7c4d74078f0d698d5f0d56ccc1886409c909c90d4e89c908b508a489c90d464d3e0d314d290d20cbb8cd188d104d080d020ad70cf9c75187518ab90c0fccef4ce4ccdc8cd441254cc9ccc18b52cb52ccb94cb34cab0 else (if j<14 then 0xf10a6522649e63f66370ef1156495648ef12595e595e58da595e631263113c6a628e61c2595e58d950013d666186614a614a595e60c660425fe017dc75180d688b525f5c0d6a595c0d6a5eda5e7a5df40d69e7f817de5d965d125cb1e7f9e7f9b4f9b4fa5c525c51e7fa5bcde7f9b4f80d6a5b4a595e58da58d950025ac65a4259be59be595e58da5831275e57d257d1d936484d173117315648ad363c11b139b139b139b139b13a572a56a656223ed63ed46e940d0a4cfd3d64ab90ab90dc0a55e65586552654a16ec253fa53764e1cab924e1cab90ab92533a533a4e1e529251c650fa50764ff24f6e4e1e4ea24e1e4dbcab924d5e4cfe4c7a4bf64bba4b364ab24a5249ce4992490e48ae484d1acd3cca47a646fe465645ad56480d080d091898cb36452a443a4349b139b139b13a42e9b13a426641be40ce3fde3f11cfca3ed633acbf063e763df003da3d023c123b212a393be53a963a7a398a3905489a385e37d9935e375520aa3665f26235bcdc09b13a3538246e34905fe93d65b13a343233ae332a328231fccdca317a3119f262302a2fa4246e2ed918391838ab90f4be2e322dae2d2a2c3a2b4a2a362946289e27f529b62796279626ee25fe24ea24659405935d92b623e0f4be2316224a217e20b2202e1f621edd2fb618d21e121d461c9e1bf61b4e1aca152a1a22199e18d2182a178216b6130e1656158a152a145e13b6130e126611be115e10b52a3a0fe9b19a0f1db9c13d660e9a0e160d6e0d0e0cd20c05333a0b81ab2012560ab60a0e0942089a07f1d852074a067d3d6605b204e6041a037202a6016e00e93d653d66001dff51ff15fe6dfde9fd41fc75fba9faddfa35f969f8c1e5d1f83df795f711f669f5c1f519f44df3c9f345f2c1f261f201f111f08defc1dff5b139e1a5eb7deab1e1a5ef19ee709c31edede7f9ed8ded09ec85ec25b138dc09eb7deab1e1a5ea0985ac9c31e961e8dde835e7f9e775e6f1e691e631e5d1e529e480d291e3fde37920a9e2d1e228d2911bd5e1a5e0d93d65e055dff5df71df11de69dd9cd291dd3ddc959a11dc11db8d9a11db09da619a11d9b9d935d8b1d851d7f1d749d6a1d5f9d599d539d491d491d40c81312a39d3add305d25dd1fdd155d0add029cfc9cf21b961cec1ce19cd956b85ccc9cc45cbc1b139cb199a11ca71c9c99a11c921a3adc855c7d1c729c681c5d9c531c489c3e1c2f1c1ddc111c0b1c02d2f31bfcdbf01be59bdb1bd09bc3d8ee9bb95baa5ba216861b9c1b9612e05b8b9b835b7b1b72db6858529b5ddb559b4f9b451b385b27db301b27db1f9b199b1989c31b139b139b091afc5af41aebdae5dadb5ad31ac892fb5ac280d092865aba5ab21aa9daa1919a1a995a8eda82129b518991899a779a719a671a5c9a521a40da3ada329a239a191a0e9a0419f999ef19e6d else 0x202025400c0e0f01d004039000418c010a6028485798340e051800c65301c24091004300486300902c12229816090e60a6038244071000a091010120286080380c1c201c0a032008070182430482160902430280c121a9825400c60075300e8029574c07181005028602426068a0d133003068484d40100a12520981a28364826600880920081e20901b2a0c0f0052014406c91000b10601200a002e280160020d4c0304860e044981609140724028603048405400381a2022c880070864072000a20340b6440038507d900a80068a1606a000a20581b64072000a300c181200060b06880206840b0083430580c000d10180d080a010606140180004205c28030002c5018082058042133000a011280070086083202c30b00420703c0218381e030c1e0c00860f01040f060405040303028200e18200414900a080c2408081a0504060800840d0604030404080182c30400c2042901618081014900a0d0e800c0086c006004302b000e1b004c120c1a160add16dc4adbe89c309c32bd8adb1eda52d986d902d85ad76ad67ad5f53c6ad572d4a6d3fed139275ed332d266d1bed13ad090cb35f08ed00cd292cf886505021acee2ce5ecdb6cceacc42cb9aca85441ac9dc9c32c936c86ac79c057d2e05275ec71ac64e595ec582c4b5e7fac3c59405500150015001500150023e76c366c366c2e2c25ec25e55e6c1fec1fec132c066c0059406bf16be4abde96d35564ab1deb1de5c50246ebd8abd8abcbebc3abb6d5002baa2b9d59406b90ab83eb796b735275c9c32b669500150015002b60ab561b13ab4bab411275ea48eb346b2e56502b23db4f950015001500003dab1deb17eb0d6b052afa86e96af26ae7eadfaad52499292d6ac62abbaab109bd2aa8ea8dea9c2a93ea8dcb52ea812a7b2a70aa63ea5baa4caa48ea3e4dfbea384964aa2baa236a1b2a0e69ff69f069e3a9d929d0d564a9c65564a9be11839183a9af29a2699a298d55001189a9850f10a97aa96de42ea963695b0d292950a94869426937e4cfe92d6922e91aa912690c66c7290407578757a8f50b31e8e868e00f6868da28cf8d2927e7282b63ed67f568a5a8c51b13a8b868add1899234a79784f51f08e8a5a89d4714df08e8950f10a88aa8802877e86d6484e862e85aa85aa85aa618408ad2864cb36852408ae847e841e839a831682b68232818a8104cb3680827ffe7ef51898f10a7f567ef67e727dee7d467c567bae7ae27a5c096c096e79fe79fe797a61840d6a5b4a78d2782a778276fe3e740d6a5b4a769e769e75f6754e74c85fea7422737a728a71be711417de7048dc0a6fea6f8a6ee267e66e5e6db66d311898246e6cae6c714f7e6bee6b466a9d4f7e6a196d963ed417dd189a3118cb36618669713cca6912688e6521286667e667613d653d66667265c93cc8dc08))) else (if j<18 then (if j<16 then 0xf000b0805800b000a0002100700102500010c0b800828020580e0001182e0b0140006011829000102c402c00160210020b082e1200a000602181205010607090301220041a030488020482c33202420482c1c183816102416119016050c12160586090181430382c060910160e08c98000848102804240b04880705804122024180e01080500e001602140605080e05082c0508178008120120008400a0004183100010c0209010666c000433302404180004100400020c0203c0060306804301e00204804201a00021808160e8000450102e000e008b00010143074000405100380010617072000a01141207081c4601060b04840e060471c30383431c41c181c160f060871060383400302230240e183810090c12020b00012301c40101426310002181f00020c19800106e40700832001c0ae4018a120082404201c12030c120b01066407008332024041e50c9f3c002c043007e6020489f30480830483804181c12020c1c020a8c020486020705a40700839200820783804181c0aa40189a403a0006200a00070d480e010600070083000341602100f000106120102430102c2010268c182f000c0c02800607860903012200816090c160c400607040400040083048202c000824000820102e000e060a07064000a0b141d00010142e2a000a0e06080206040901a900a210006100c02c002880300b002c20168015002c1034120f0c060104820460004060810021204300460004060d100a03040607028343008483008100e0f05e001a2a000e0c0683c5018041e08c00a640900500201c06010460050380412180c020f040805018041a0814060106e001028042408c008640682300203c0724028803078143040242008381a180c1c0d0e48030083c0a081a480d090202c0f181c24028041e283406010b02050405802186024080b0345018041a05040a08018042c0d141e0504005602d001c0106ac050b20006185900010c0ea4018368028300601a0080c154918024a80e08202905520a8184011540006e90400900161ac4182a2009310285c112a140e09098c090086a6059aa0021c403001829850083200a6100a085500c02a6920e0e090354caa920d24133003092924c07a00b260283424089529070180654260650069500c1a40520a0c2049006204880030c060952500162890032a0d54400b69049302c80aa520a262069035300412180848090d4c0c0486a603c9012205c0a0e04880707024302804121a9010120688000403424203548120b080d131000e2015e6080080c50c3cc1ca606848609004801dcc0a080084a4c303024016009b1090998024981d7306034063312e60c0680d8030340f260950055201e4d73200a03b98044c0ba00d730083e4c40141000d203440610002183481a40b08b1d21024c269002262009a4131016 else (if j<17 then 0x218082d80018931400486003140a010483c06285816010c1a070600c40900420382c02183c1801038c006303c0210000a09078801070407068143076000405320b2a400480264140a03048340228340416019905068042000140601048346040041c183802080488120100c30383006711000080700c022848100201880e058081820482e030c0e0c01990404838101c9006102c1c0206080200852a03820c820200e0b0e62071802016280410001420b2001a05101e05081e01028607028481220480a0304880501298306a980e1804120f0ccc09008617c205806091424031002440681c258402824607020200824100e058b200280c0e231a40030c1208920144060800e1c8002120409200102c1e201c06017983e40301cc8090f20640b00412280c12020fe6640088012280424050c040b070607018803320241002028a05100083070342405048a12018040a091406016348040380c02f30748061002421000c0a18381a124302452000820400f00182018020e8001010616008243040040605100e4000834400014060c118005018304600141a031018012003840380500181c060e4008010101e80231012020c07800386090400c0a20041010081e110002020c0e4000860107840800e00304800040b0680c023824000b0103450102c02030483460100c2018042e0b101200058340601181a0b082c03048603058243320200601070a400182030400418180c800b0c1001058607018301e203c16120006080d000b0806070583c40583c209005001e000e03040834038042480141a0ea00982428300340038802a001c300900041c9812010e4c0901060706004120f165409010601330243010241001028a0b068402038243070001e021002800386950104050102030102420280820382c2019000e183404120018020c18800386800580830581c121800180f0c1c01000301e2e008c020c0601c302444300600091002090606030481c305a00061a00040f0c120701d101c282006010c0a0c01860140024300e0018183002090c0f800813840106090400c18201c0744048808018303040580e183024010488010482c30100412180412103012010c12050812030601440485818182402050c0e0c008244c06102401040b840081c1809140f840600c1228001e020c000205834060118000b01804400004160f1018090081c401808021814060c00880901b100e200412030288090390006200500030ccd80018603c000830620020280806182308020c1801c0060707a0006201f080e0c1c0c800080628081d00008805014000e2039000500898003840e4001406205900070c040900860102840d07008306824201c00041824100300884009030061714178001861200a002e202c07800c06800486034002c34000c041a000614002c030 else 0x100460204802a60e480306aa841200c20781e48184806310c1aa405860d05900358000101808161200892a090901601141e0103a984012982010c01e01101a0f0949049300c1c0810120d038042416000e071304a4012c03048080eb01300060780c0a081024080703c407100600512801200a9840b5001aa61030030086f3200c024015300c70c3cc80a6018c0023bcc0ea60de60e530c00a283806050c0ea6081e070909980283e4c030282050902016c012e60e040c040781c0340090b73000344c2048114005880006c9830604802181c181200880c038040620381e019808020081e80031680120080c40603c0340101c01078740018043078483018086010001aa60c0403535004068080740100130082c0000c9840b01e800b1000a4058731180200e200010101c4cb020080203ac04d401404075802e802ac148000c0e0b130607930983988c24c12060046934a9000d058b31b9c988012060c800681c492695024024039000501024518048064010054003814100b180e0ea0034162bcd4c401808f30481c80121412a62000c404900043010124003a981628240407204c052a9002048380618c0061100041201880e2000c3012980e1a980612c5e6400781c60a60480c9048380a4010124008120e2001406283810300288090701c80121412052000c40480004301012000382c4048080f30200a0e041207029001c281c0610000610141010601a08018045090040618601a0300880120034252616800109298409090061d0002030c074053060d078043a00340601101e120686040909002180018070c100103860d03804301c90240048021815000f0088050483c3016100e0b100e0306034412014192a13000f330141007060f2a0701ccc0c14040d0382c022820060700880d0580c02200816aa00880f03820240c172a02c25180a070000c8988c02401018a0d010043400141012008b800283406011400481c1e05100e08008480a282002120c040307830402e00240112542440048022817000300880201a000a2014120d0c0203080e1205860f008480a20580e05400045c003ccc05040040e0b202d80230201a07180e660586070400c0222000e030681450b00c1a051024010100c40780c020c1010070082c4c00141012008b4acad180a0200004795090240110120d018044c00141003008b95c00081612008c090680e48203c04030d0003008144048081a05100a0b00860ec003c0e0c14000f4301c1c281c1810201c100810081c20082c0e1a000e0c00838501048181a00040d0183050b8081012060a0ec001c182528160206080e048300e21a81c8003814535038000c038a090402c1c2024100b06080306840801834307008240110600232060f0280c12203d48010488070781430101c161848040b0c0601059c440902c)) else (if j<19 then 0x16070086120103030784816019200c607890060104034607848020501892aa383e4803008201a3008160706080f1202c1a2034101060060c00880d1800c0208078c180680c0a01185547018041e183c03300c100c0380406283460080603c5120201e03068a3004034020f14240300860d09190060114e2030086164001d4805141c07040900a2848480b00881204004302020072a0c092a01804304004606a101a3000860f028200e66141016c001c40b2000e05101c07040c00a28056010340e640600c50c198292020060d350a0f0382c0226001a0101898001048062600240105881253040d09006542034600800ca85038140208950b2a0580431502c021800182a00892404040d040a030383410284806b10c000d0380424284802030608000902c0203142c071202049500c04a411492a018044068084803038a000949002071400120080c18280004010380c50000c040110252400800062d541e02058900a0706100f0601c3038301ca4078a0d03830800f14540ca80e0e04080000ca83950302401101e05040300e2824240c028005048001e08038b2a048200e20241c000281c5950000a0710180135060735000182048e2030c2c240183043504a481610d580038304388000e0b060a0b01190306008c8184811640c0464080564081c07061a80a0f181e0706066a0481c18001700240601c4038901826100003b20607320464009c030180500180a60101d4c05000873018040a081700300581c40000c02081301a6038780010300e201c1069c00e180006070c1070080e7008026a080e24058044038206001100f3000860c0001c309090060c104803038204c00300e18080e2406000503808c8180ec8101c07640c186a080e240283c40681e4808350a1201840903830002020032a0f660393060d185c43068206001100e0306a9841204802180c0e010c032a080216082c0d1829840b00c1aa610112a0084840104822003828a0588126101caa93072a06040009004062000553000880c550430008315422a80430008808062a830680c207cc0180310182a08240c0080c401806541808180f0280c50783080183d48080c00071304845501c100d1004a61800440680c0ea410000203ac04c2ac00ea40e54c0018044600480203101e050449040703c1124101c4002c904094900203101a2401aa94c01195440092980224018eaa0680e48011554a6081c0592060118040792005801214240c018044018040ec0100602a00044950346001520a0009037482500240b0080d4832901a030c022a0a540108160f0081c403832801aa801a40d540705872a038214822901807a008070069030601c20680c0209102eaa04a9802290004010c80019207245301c320004201804207a9006011006012003c102caa4c030d54035306300084aa else (if j<20 then 0xd00300004120f101d80c200c020f1b00010700c4006101c03102c050186050081c0640141c0120060520040700838000b140280081e07c002c40701c0380058a0e0001c3048380a070610062002400103c022400061024000d018045800301e181402400c04050900480283816050081c8030241c050382c8030000e0b00838507804040810c8010786400101c1821000e0b0c000f0282c0e0c1800020281c1828000e0e0e540e0781e8c281406020c1c08008244048380e03200a0c0083988202406400c1a0307004404839881b10121024020007080f01807002610020ec008010780c307e1006180900102407440c120702820240118120f6203002282402080c10c4081203043104078040e0c101e07058300228041e0c04880f0180430b00818181c02160c0e120600440601c24011002090186160652802203c060c00880f018303078301618241e01018803c20409060043028041e183002103c02030c1e020080c40183012180c1e0c0c120f0186020183012203c06103406010c0e0c800607018041621501e0c0384802301c161200880b0083c120c141e0c01860fa2040f0082430100c02091012160645048a024014411880301060c0104090900480201c06080489240782430480c020810120801c904048080a0809004604c901003008a0801824c820201b24018245060242c019020480c1a64100e6405860b0181c18204816090cc80306060b040e030b06070902c06201c16180188640700c30681c020b101e09081e025206070082c12203418030c1c0d038302401180e030600440183004a4100e0101860c09024162034020b0c120e0812080086090000c1a01141808201028040e1b100a070dc80308066401066401808301390201b9004199004159012020ec80208c8070806a40106030600830482c80182404400c180b01060101040b008083078200009100e0e0a80050080c4045000a183680050c000e001c10341c10340a000c1e08000144ca817001c00107014028013000f0381416283b00460401c50401c02183c040c0c100b008795010040b80141005c00795c0040ec0040e00040f0580430680c18181410783b001e54040c0c0a00081e0e00060f04180f03860f03840700840f0400c12209002400488090782002202448400088032002430781402076002c60701c10c00682c60483c204004061820060c008809068901003078c09180201e01068c0906890100f1406082406102480030c120f18020060d18120e0281c064018120e0381480031806010383040483c0a0c0001c60404802184818020188070082c3060040e18000e08048341630000a02008805059c4304814100310167108120801860907190304e000664101c0332060e0119030199020483c10010720060402d0018241c0d02a0050782c02071 else 0x120801e28022b10100104e28500848207820000c038b8a048001e07141c05048300e281c10050d14055301c4c502400010701c604c981c070003c60781c0a1824060d0c1207090040628200e010908090400fa60114120e040042428201c010908010104830780c18091108030106030080836531800091108000486170188012202c40090900451000c02091194c6a500440b800240b00e10063824240101880901e280220258801c500c50483c180b008a0d0382c30580c120d060a050083c06091418010483c1628140209200581634800a10800e030e40054806099005200281c100316400702834062c8320148004050581c0634800a0b0680c5006402000242100301212008a640380c3072401812008a12008242c0d142405008241628240601100345048580e20058a09c80801a20800a1014122007030501a80207c900aa01012000080c40001c12031080076203406281c1e14281e0c03880c01840f6204052000d88201406010c180107b104028068018581e01a0080f00)))))
def g63H7 (j : Nat) : Nat := (if j<1 then 0x400000000000000000000061b40000002d2b0000444f4ff0904658000630589e46fb88b00034d9000000000025a5803e420000000006f4000353f47e02100000000d1855c400000000000003964a32f04200004bfe67c00097258d4363000006fd4df00000000003457000000000000000000dcc0000000c6a000000000000000000a4a95670000000000000000000000000000068c000d01c0000000000f5940000003446000000000010f3000350a0000c3a548fc17906fd2444e400084550d0000151446bcc8825f8000b24e0c783bed92562b40400a284100000000003c5100000000003516353247d40f0000000000000030a1c598000000346f0002dc253d99c870dc00033218530000000a16c0000000000000213e328c000549400052044dd0001d291436d1c00000000002470f669d4563ac00013e8000a0040000000582000000061cdce4b35b41a0000c9b0003cb80002c85c28a8610000000734cdb06262d55215046bd2998b712c000014040000544000000252f13c0000b572d93000350e938c00000000000000000c3940000000000721a5ac00000009294000a3c8000000384700004fe55878b10000000000301800015b10000000c3ec16ac22a89141a101df430c72357c0000002cf400004060000000d290000000000091f1c7b00021c584f011a0000000000000000000000000000000000000000000001882000000000000000000000d6180000000000123cd3a83ab16b3637c3900001974675163c41219cd1171b300000000002c40820000053480000003d7a00009c1000000024dc14400011a900000000002064772c15e0000000000000000001990000000c660000371c00032a4000a1394f70000000000000000005050679106000000066aad28d3b800000021b40000000b6e24af05800000000000000000011400000000000c27741e0000000c1dc000000088c0000000b40b9410000000745c000d40f40000000000003d2122ee4ae00000000000000a19c83e469b00c0001c9f0003dca000000076e400000000000000c1100010960000000f53b0be6444000e5cc000000000000000ff202c83800035203234c1442b40000002849000000000000000000000000000000018ca80d182c000110b0000435762651252d2930d085895000216f00009950000d3b110e953923a0eda6ac1c4e2d800000000004613d831173823e18c000a354000757795256404f1220e50953e6812e51c000000316e0003db50000000968210fb2c851b0000000000151320dbce14098000d1e40000000000000345d14651706550000000317d541ddb6b13f52cc338172e5f34e732248bc0248401c050a420005853940218409480030004110cea080010300682c15080613ac20191010c02800ce4020046803218587140402940019441 else 0x23e25350003430f5b00a00001d9b000000000000aa0000000000000072500000002099d5234b300000000001194c7184f53440000000002b00000000000000000000000000000002da200009b791b000000000000000000000213d000000000004c5a5dc00051e21430000892000152d216a587000000a0000da100000000000000000217f00030e9519bc2900034db00018e015ec000000189c12d400012e5540000193331db94d000000000008e8d04e0620000000000201000000000000000b2680000000000000102200000001362cde947884ce5415880000000000000060b40000000000e51b858000000000000000000000a52bdb20000000835dc7f0000000470e06ea61400095b5802764400ef014000000000040205a700018fd86e80000371c152700936230201915e40c28564cbd000304d000000000000000001c97000207aa164000000253100000009334000000384822a0000409f1570000000933c0000000581000183d0002033000000046ec0000002d5800000002148578363d15b0000016b07e0d1000000000000000000000d17c000c31092e000000000000000003d560002d68e47684ae1c400000000000000000749c000000143b000054275880000000000756800015d000022e8532940000000014e690fed69817946561d00000002455000318ef1aa5490001cfc0000000000000043b00000000000000382400035750002dae000000082ac00000000000001887000000000000000002c320000000d5d8000f4880000000cac0000d08036b83100000000000000515800083300000003c695498d34903582e0003cc9c0bf54b0000000000318bd0a8000109400086008c300011bc138b860812c00024e311f000187500030036070c090001cc6000000076b50a700019a)
def g63D8 (j : Nat) : Nat := (if j<13 then (if j<6 then (if j<3 then (if j<1 then 0x27ebb685084fd7690a10f5e85214213fdd942842bfbaa85085f47150a109faec214217e5c0428427ebb665084fd768ca109feec994215fdd532842fa38a65084fd760ca10afaea194216f9d032842deba065085f9700ca109feeca84213f9da544427eb96c6886dd75d8d10dbce9b1a21b75d3634436f2a6c6886dd54d8d10dbce5b1a21b75cb634436f2a0c6886dd5418d109fced29a21afd92534436fb1ca6884fc7654d10d7ec8a9a213f9db434433fb2e86884fe7690d10afaeb21a219fd96434436fb1c868879f4390d109f8eca1a219fd95434427f3b0868867f6510d10dbec621a217d9c44344377baec4886ed75d8910ddee9b1221bb9d36244376ba6c4886ec74d8910ddca9b1221bb5536244377b9ec4886ee73d8910ddae7b1221bb1cf624437729ec4886ed53d8910dde87b1221bb90f6244376a1ec4886ec43d8910dde8631221bb90c6244376a18c4886ec43189109fced29221afd92524436fb1ca4886dc6394910ddec5292213f1d9524435fb22a4886df6354910db8c6a9221bbd89524427f3b684886df63d0910db8c7a1221bbd8b424427f3b484886df6390910db8c721221bbd8a42443d7a1484884fc7650910afeeaa1221b7d8d424436e31a84886ef62509109fcec21221b7d8c424436e31884886ef62109109fced99221afd93324435e32664886df63cc910ddec5992213f9da324435fb2464886bc648c910ddec5192213f1d932442bfbaa64886bf644c910d78c899221bbd89324427f3b0648857d750c910b7ce8192216f5d0324435fb2064886bc640c910dbec619221bbd8832442fb388648867d6599010cfccab20219f595640427ebb4a8084fd72d8c10cfccb318219f596630433f32ac60867d6558c109fee4b18213f5da530427fbb2a6085fb7054c109faeda18219f597430427ebb4860857d7590c10cfacb21821b758e43043cfa1c86084ff7650c10cfacaa18213f5d8430433eb2886084fd7698810cfccb310219f995620433eb2ac4084fd76948109feeca90217d1c5520427ebb684084fd7690810ddac521021ebd0a420427fbb2840857f7550810ddac4a10217d1c542042fdb8284084fd76108109faed99021b758f320427ebb464086ed628c8109feec990215fdd53204376b1264085f4714c810bf6e0990213f5d832042beba864085be740c810b7ae8190217e5c2510433eb2c82085f97090410cfaca208217e5c0410433eb2c62085f9708c4109faec188219f594310436eb1862085f9700c410ddac5108217e5c2210427ebb042086ed6208410bf2e0108213fdd9500427ebb6800867d65d00109feeca00219f595400427ebb6600867d65cc0109feec980219f595300427ebb640084ff7648010baaed98c632fdd940102ecb8463185d976cc2309beec980613d1c56348277bb240104f77644010 else (if j<2 then 0x9fced90a616f9d3214c2deba642986f461c85309fced10a613f1da214c377b1442984fc7648530afeea90a613f9d8214c377b1042986f46108530bf4e010a613f9da504c27f3b480984fe76101309faed2a061775ce540c27e38ac4184fd76948309feeca906177dcd520c27ebb684184fd7690830ddac521061ebd0a420c27fbb2841857f7550830bbee6a1061bb589420c2fdb8284184fd7610830bbae6210613f5da510c27ebb4821867d6590430decc3208613f5d8410c33eb2882186dd768c4309feed108613f5da210c37b30c42184fd76084309feeca80613f5db400c33eb2e80184ff7650030cfacaa00613f1c563c827ebb687904fd7690f20dbac721e41e7d0e43c827fbb287905f87050f209faec21e417b5c843c827ebb683904fd7690720f6e8320e413fdd941c82fc38283904fd7610720bdae420e413f5db31c827ebb463907d7318c7209feec98e416fdd131c82de3a263905f8704c7209faec18e41b758c31c82f6b90639067d6299620cfacb324419f995648833eb2ac91067e6598e20cfacb31c419f995638833eb2ac7104fc7158e209faeda1c419f597438827ebb4871067d6590e20f3e8721c413fdd9438833eb2a87104fd7610e20cfaca21c417e5c342882fdb8285106dd63cca20bf2e1994417edc1328827ebb4831067d65906209faec20c419f59441882fcb8083104fd768c620cfacb18c413f5d8318833eb2863105f9700c620decc310c417e5c221883f4b84431067d65d0220cfacaa04419f597308833eb2a61104fe71d8d209fee4b1a413f1c5634827f3b686904fe7690d20f3e8721a413f1d9434827f3b086906df6310d20bdae421a417e9c342482fc38284904fe76cc920dbec7992417e9c332482fc38264904fe76d0520de8c3a0a413f9da41483dba0c82904fc76505209fcec20a417b5c8414837a30882905fa70105209fced98a41bd187314827f3b462907d7318c5209f8ec98a416fdd131482de3a262904fe760c520dbec618a417b5c8314837a30862905fa700c520de8c310a417e9c2214837a30a42905f870485209fced202413f9d8404827f3b460904fe760c1209f8e2b18413f5db430827ebb4861079f4390c209feeca18417edc1430827ebb086104fd76904209faec208413f5da310835f32462106bd648c420decc3188413f5d8310835f32062106bd640c420ddaed108413f5db400827fbb280104fd76cc020d7cc998041af593300827fbb260106be644c020d7ac8980413f5cb63c427fb92c78857d7590f10f3e8721e217d9c443c43d7a14858857f7550b10afeea996215f5d432c42df3a065885bd740cb10bece2196213f5da548427fb92c7084fd7694e109feeca9c213f5db438427ebb4870857d7590e10f3e8721c213fdd9438427ebb087084fd7694a109feeca94217d1c55284 else 0x427f3b662a84fe768c550fae6318aa13f1d931542dfba262a84fe760c550dbec618aa13fdc963d027e38ac7a067f7558b409f8e2b1681af58d42d027ebb665a06dd63ccb409faed196813fdd932d02bfbaa65a05f8704cb409faec196815f5d432d027eb94c3a06bd42987409faed98e815f5d731d027ebb463a07d7318c7409feec98e813f5d831d036eb1863a04fd76c87409feed10e813f5da21d0376b1443a04ff7648740afeea90e817e1c121d027ebb043a06ed62087409fee4b1c813f1c5639027ebb4a7204ff7654e409f8e2b14813f5da529027fbb2a5204fd76cca409faed194813fdd932902bfbaa65204fd760ca40afaea194813f5da519035eb1083204fd768c6409faec18c813fdda219027ebb443204fd7608640bf2e010c81af58b409027eb96c6a04fe71d8d409fced29a81b7d8e535027e3b2a6a04fe71d89409fced292813f1d9525035fb1e84a04fe76cc9409fced192813f1d932502bfbaa64a04fe760c940afaea19281b7d8c325027eb90c2a06bf42185409fced28a813f1d9515027f3b662a057d75cc5409fced18a81f5cc6315027e3b262a04fe760c540dbec618a813f9db215037a30e42a04fe76885409f8ed10a81bbd8a215027e3b242a057f75485409fcec10a81bbd88215037a30842a05fa70085409fee4b18813f1c5631027e38ac4204fd76cc8409faed19081bb58a321027fbb2642057f754c840ddac4990817edc1321027ebb0642057d750c840d7ac5208813f5da311037b30c62204fd760c4409feed108813f5da211027ebb042206bd62500409faed2a6619fdd562cc33e3aac5984fc7158b309faed296613fdd952cc27ebb685984fd7690b30f5e85216613fdd942cc2bfbaa85985f87050b309faec216613f5ca61cc27ebb4a3984ff7654730bf0e0a8e613f5db41cc27ebb483987b741907309feeca0e613f5d841cc2eeb9883984fd76c8730b7ce990e616f5d321cc27fbb443984fd7688730ddac510e613fdd921cc2bfbaa43985f870487309faec10e61775cc21cc376b1043984fd76943309faed2a4613f1c5628c27ebb4a5184ff7654a309faeda14613f5da428c3d7a1485184ff7650a30afeeaa14613f5d8428c27ebb4a3184fd76906309faec20c613fdda218c27ebb443184fd7608630bf2e010c613fdd9508c3ecb2e61187da64cc230fb2c998461f6953308c3ecaa661187da62cc230fb2c598461f694b308c3eca9661187db42cc230fb48598461f650b308c3ec21661187da51cc230fb48398461f6107308c3ed10e61187d821cc2309fced2a2613f9c7624c2df3a0c4985bd74189309fced292613f1d9524c27f3b684984fe7690930f5e85212613f1d9424c2bfbaa84984fe76109309fae430a613f9da514c27e3b2a2984fe76d05309fced20a61edd06414c27e3b282984fe761053)) else (if j<4 then 0x51dbac721ca33fdd9439467f3b486a8cfc7650d519fee4b1e833f5db32d067ebb465a0eed628cb419feec996835fdd532d0776b1265a0df4714cb419faec196835f5d432d067eb94c1a0cff7258e419faed29c833fdd953906deb908720cfd7694a419feeca9483af58f429067ebb66520cfd768ca419feec994835fdd5329067ebb06520d7d750ca41f6e65a0c83ed8cb41907da9968320fb432d06419fae5304833fdc9609075fa12c120cfd72d8d419fced29a83b7d8e535067e3b2a6a0cfe76949419f8eca92833f9db325067f3b464a0cfc764c941afeea992833f9d832506beba864a0edf630c9419fae4302833fdc963106deb948620e7f7558841d7ac6a10833f5db321076eb1e6420cfd768c8419feec990835fdd532106fa38a6420cfd760c841afaea190833f5ca601067fb92c020ebd42580419faed2a663775ce54cc67ebb4a598cff7654b319faeda16633f5da42cc776b148598faf4290b319feeca16635fdd542cc776b128598df47150b319faec21663775cc42cc67eb94c198cfd7695231b7ce9314636f5d2628c67ebb4a518cff7654a319faeda14633f5da428c7d7a148518cff7650a31afeeaa14633f5d8428c7eab2e6318fd664cc631faac998c63f5953318c7eaaa66318fd662cc631faac598c63f594b318c7eaa966318fd742cc631fac8598c63f550b318c7ea2166318cfd7298231fae62b04633fdc9608c67f3b4a898cfe7694931d7ec9292633f1d9524c75fb22a498cfe76d09319fced21263ebd0a424c67e3b28498d7f75509319fcec212633f5c8604c67ebb4a818e7f7558831cf8eab10633f5da520c67fbb2a418cfd76d08319faed21063ebd0a420c67fbb28418d7f7550831bbee6a10637d1c5420c67ebb08418ddd7394431bbae720863775cc410c67eb94c018cff72580319faeda1e433f5da43c87cfa1c8790cff7650f21be8e2a1e433f5d843c875fb24c910ebd6419221dbec731c43b758c638867f3b68710cfd76d0e219fced21c433f5da43887cfa1c8710cff7650e219f8eca1c433f9d8438867ebb08710ded7210e21bece3a14437d1c5428876eb1e6510df671cca21be8e2994437b5ca41886f6b908310ded728c621dbac618c437b5c8318877db04c110ef960182219fceda1a439fd97434867f3b48690e7f6590d21f3e8721a433f1d9434873fb2a8690cfe7610d21cfeca21a43b7d8c43486fb38e8490df471509219fced99243b7d8f32486fb38e6490df4714c9219faeda18433f5da430876eb1c8610f9f4390c219feeca18437d1c5430867ebb08610ded7210c21bdae5208437b5c841086f6b946210cfd760c421dbac6188437b5c8310867e38ac7284fd7690e509feeca1ca13f5da419427ebb463284fd760c6509fce3b1aa13f9da435436fb1c86a84fc7650d509fced20aa13f1d9415 else (if j<5 then 0x437eb22c6085ff7258c10bfaed298217f9c653042ffbb2a6085fc7154c10bfaeda1821df59743043deb2686085fd72d0c10bfce3a18217f5da43043bf32c860877d6590c10fbac7218217f5ca43042ff38c86085ff7650c10efccaa1821df59543043df32286087de6350c10fbac6a18217fdc943042fe38a86085fd7610c10efaca218217f5c843042ff38886086fe6498810bfae731021bf98e620437eb22c4085ff7358810dfac6b1021bf1c562042febb4a4085fd7394810bfce3290217fdd952042ffb9aa4085fc7154810bfaeda1021df59742043deb2684085fd73d0810f7a87a10217f9c742042febb4840877e6590810bfae721021fb58a42042ff38c84085ff7650810efccaa1021df59542043df32284085ff7350810dfec6a1021bf58d42043dfa1a84087ee6250810fdac4a10217f1c542042febb084085fd7310810bfce2210217f5db32043bf32e640877d65cc810fbac7990217f9c732042febb4640877e658c810bfae719021fb58a32042ff38c64085ff764c810dfeec990217f5d9320437e3b2640877f754c810ef8ea99021df99532043beb2a64087de634c810fbac699021fb98932043f6b1264087f7714c810bf8e299021fd1c532043fdb8264087f8704c810bfaec19021df99432042ff38864086fe4398410dfa8730821bf50a610437f994c2086fd3298410bfae7288217f5ce410437eb1c82087bc4390410bfae520821bf58a41043dfa1482085fd7310410f7c86208217f5c841043dea1082085fd728c410dfac5188217f5c831042ffb9c42085fd7388410dfac7108217f5cc21043fa20842087f43108410bfee6a80217f5cf40042feb9680087bd42d0010bfee6a0021bf58d40042ffb9280086fd6250010f7e84a00217f5cb30042ffb9260086fd624c010bfae7900217fdcd200437eb1a40087f643c4010fea8788021fd50b10043fb99620087f532c4010fec8688021fd50d10043faa1220087f73244010fea64880213f1c5639527e38ac12a4fc71582539fce3b02a73f1c562d0e7eb94c3a1cfd72983439fee4b06873f1c560d0e7e38ac521cfd72986439fae5304873fdc96090e7e38ac121cfe71d89439fae430a873f5cb6050e7f38ec0a1cfd7218143cfeeab10873f1c56210e7eb94c221cfd72980439fee4b00873f1c56010e7e38ac7294fd7690e529feeca1ca53f1c56094a7f38ec6a94fe7690d529f8eca1aa53f9c76054a7e38ac7a15bc7150f42b7ee0a1e853f1c560d0a7e38ac7214fc71582429fce3b1a856f9c74350adeb8686a14fe71d81429f8e2b18853f1c56010aeeb9e85995df7350b329f8e2b06653f1c5608cb3fb2ec89967c65d9132cfeca322659fd97614cb3e32ec29967f6518532cf8ca30a659fd97604cb3e32ec0994fe71d8132cfeca302659f194604ca7e38ac0194fd7690e else 0x520bfae7b0a41bfd8f614837fb20c2906fc6418520bfae630a41bfd8c614837e318c2906ff7418520dfce830a41bf5d0614837e3a0c2906ff7318520dfce630a41bf5cc614837e398c2906ff4318520dfc8630a41bf50c614837e218c2906ff4218520dfa8430a41bfcc8614837e990c2905fe7690520f78c920a417f5ce414837fb1c82906fd6390520f788720a41efd0a414837e30c82905fc7650520bfee6a0a41bfd8d414837eb1a82906fc6110520bfced18a417f1da31483efb1c62907dc638c520df8c318a417f1d931482ff38862906fc610c520df8c310a41bfd8e40482ff38e86105fe7190c20bf8e2a18417f9c4430837fa1cc2106fe4398420dfa8730841bf10e610837eb1c82107bc4390420f7c8620841fbdd221083f63a442107ef7388420fd8e710841fbd0e21083f721c42107ed4388420fd88710841bf58d40083f721a40107ed4348020bfae72a6217f9c654c42ff38ca7885fc7154f10bfae5a1e217f9c743c42feb9487885fe7190f10bfee4a1e217f1c543c42feb9087885fe7110f10bfae7296217f9c652c42feb9e85887bd43d0b10bfce3a16217f5ce42c42ff38c85885ff7350b10dfec6a1621bf58d42c43dfa1a85885fc7150b10bfae6216217f9c442c42ff38e65885fe718cb10dfeec99621bf1d932c43bfbaa658877c754cb10bf8e299621fedc132c43fc38265885fe710cb10bfae728e217f5ce41c437fb1c83887bc4390710bfae520e21bfd8a41c43dfa1483885fd7310710f7c8620e217f5c841c43dea1083885fd728c710dfec518e21fd90631c42feb9063885ff7388710bfae710e21bfd8e21c43fb18c43885fd7308710bfae72a4217f5cb43842feb9487085ff7250e10bfae421c217f5ce52842ffb9aa5085fd73d0a10f7a87a14217f5ce42842ffb9a85086fd6350a10f7e86a14217f5cc42842feb9c65086ff764ca10efeea99421df1d532843fa38a65086fe5498210dfaa930421bf94e608437ea9cc1086ff4398210dfc8730421bf50e608437e21cc1086fe5298210dfaa530421bfd0a608437f214c1086fd4298210df88530421bfcca608437f194c1086fc3298210bfee6a84217f5cf40842feb9681087bd42d0210bfee6a0421bf58d40842ffb9281086fd6250210f7e84a04217f5cb30842ffb9261086fd624c210bfae7904217fdcd208437eb1a41087f643c4210fea8788421fd50b10843fb99621087f532c4210bfae72a2217f5cb43442feb9486885ff7250d10bfae421a217f5ce52442feb9e84887bd43d0910bfae7212217fdcd424437fb1a84887bf4350910bfae6212217f5ce324437e3b2648877f754c910ef8ea992217fdcd65043bfba2ca0877c7459410efee6b2821df1cd65042feb9cc8085fd7299010bfee6b20217fdc964042febb4a8085fd7395010bfce32a0217f5ca63))) else (if j<9 then (if j<7 then 0x1cc37eaa4c3986ff7298730df8e530e61bf94a61cc37ea94c3986ff4298730dfc8530e61bf50a61cc37e214c3986fd6290730f7e8520e61bf98641cc37eb1283986fe6110730dfcc310e61bf98421cc37eb1481985fd7299230bfce32a461bf992628c37eb22c5185fe7194a30bf8e2a94617f9c7428c2ff38c85185ff7650a30f7cc8a1461bf58d428c2fe38a85185fe7110a30dfca930c61bf552618c37f294c3186fd5298630dfe8530c61bf90a618c37ea14c3186fc4298630dfac720c617f5ca418c37eb1483187bf4290630bfae420c61ef508418c3eea1463187de540c630fbaa818c61f7948318c3eea9063187df420c630fbc8418c61f7508318c3ee21063185fd72d0230f7a85a04617fdc9408c37eb1281187bf4250230fba85984617f5c8644c2ff388c8985fe7195130dfec9b1261bf190624c2ff388c4985fe7194930bfce3a12617f9c6424c2fe3b284985fc7150930bfce221261bfd93614c2feb96c2986ff62d8530dfeca30a61bfd90614c37e320c2985fd7218530dfec430a61bf188614c37fba8c2986fd7518530dfee830a61bf9d0614c37eba0c2986fc7418530dfca830a61bf550614c37fb90c2986fe7218530dfae430a61bf1c8614c37f290c2986fd5218530dfe8430a61bf908614c37ea10c2986fc4218530df8c328a617f5cb414c2ff3b482987bc6490530bfae520a61bfd8a414c3dfa1482986fc6190530bf8eca0a617fdc9414c37fb1282985fd7210530f7a8420a61bf184414c2ff3b442985fc7688530fdec510a61fb18a214c37e30c42985fc7648530bfce210a61bf184214c37fb1480985fd7210130fba85182617f9c6540c37e38ac4185fe7194830bf8e2a90617f9c7420c2fe38a84185fe7110830dfca930861bf552610c37f294c2186fd5298430dfe8530861bf90a610c37ea14c2186fc4298430dfac520861efd0a410c3ef2a462187dd548c430fbca518861f754a310c3efa1462187de428c430fba8518861f710a310c37ea14c0186fd6250030f7e84a0061f7509300c2ff38e87905fe7190f20bf8e2a1e417f9c443c837fba4c3906fc7498720dfee730e41bf1ce61c837fa1cc3906fe4398720dfa8730e41bf10e61c837eb1c83907bc4390720dfcc320e41bf58d41c83df21883906fe6110720dfcc318e41bf98431c837eb1c81905fe71d0e20bfce321c417f9c443882ff38e85105fc7150a20bfce3994417f1c5328837fa1cc3106fe4398620dfa8730c41bf10e618837fa14c3106fd4298620dfe6530c41bf4ca61882feb9c83106fd6390620f788720c41bf58a41883dfa1483107ef4308620fdc8610c41fb50c21883f621843105ff7350220fdc8790441fb50f20882ff388c8905fe7118d20bfce3a1a417f9c643482ff38886905fe71d0920bf8e2a12417f9c732482fe38a64906ff64d8 else (if j<8 then 0x621bfae120c437f5c041886feb846310dfd700c621dfec930443bf19260886feb9cc110eff6398221df8c730443bfd0e608877f21cc110efd4398221df88730443bfd0a608877ea14c110eff3298221dfa6530443bfd9160886ffb9ac110eff6358221df8c6b0443bf90d608877ea1ac110efd4258221dfe64b0443bf4c9608877f20ac110efe3158221df862b04437f5c343486feb848690dfd7010d21bfae1a12437fdc142486feb866490dff704c921dfc87b0243bf50f604877ea16c090eff32d8121dfa65b0243bfd0c604877f218c090efd4318121df88630243bfd08604877ea10c090eff3218121dfa64302437f9c743086ff38c8610dfc7150c21bfce221843bf58e41087de21c8210fbe4310421dfe8730043bf90e600877ea1cc010efc4398021dfc86b0043bf50d600877f20ac010efe3158021df862b00437f1c5439437f21cc3286fd4398650bf8e2a1aa1bfdd0615437fb98c2a86fc7318550dfc8630aa1bf50c615437e30c82a86fc618c550df8c218aa17f9c732d02fe38a65a05fe710cb40dfee730e81bf1ce61d037fb94c3a06fc7298740dfe6530e81bf8ca61d037e994c3a06fc3298740dfac518e81ef50a31d037f30c63a06fd624c740f7a8498e81bf98431d037f30c43a06fe6108740bfce329c817f1c553902ff38ca5205fc7154a40bfce3994817f5ce32902ff38c65206ff764ca40efeea99481df1d532903de3a265205fc714ca40bfce219481bf94e619037ea9cc3206fe5298640dfaa530c81bfcca619037f194c3206fd3298640df86530c81efcc841903df19083207bd3210640f786420c817f5ca319037eb1463205fd720c640bfee710c817f5ce219037eb1c43205fd7308640f7e65a0481ef4cb40902ff38ca6a05fc7154d40bfce329281efd0b32502ff38e64a05fd738c940bfce319281bf1d932503bfbaa64a077c754c940f7e84992817f1c532502ff38864a06ff7518540dfaea30a81bfdcc615037f398c2a06fd7318540df8e630a81bf94c615037ea98c2a06ff7218540dfce430a81bf5c8615037e390c2a06fe5218540dfaa430a81bfcc8615037f190c2a06fd3218540df86430a81bf18651502feb9662a07bf42cc540bfae518a81bfd8a31503dfa1462a06fc618c540bfee498a81bfd8931503dfa1262a05fd720c540f7e8418a817f9c4315037e30862a05fd73c8540bfee710a817f5ce215037fb1c42a07bf4288540df8c310a817fdcd215037fb1a42a07bf4248540bfae610a817f9c4215037e30842a06fc7158840bfce3990817f1c532102ff38864206ff3298440dfc6530881bf4ca611037e194c2207bf3290440f7c6520881ef4ca41103de19482206fd628c440f7e64a0081ef4c940102ff38ca9985fe7194b30bfce3a16617f1c542cc2ff38885986ff7498730df8e930e61bf9526 else 0x610cb7e3a4c2196ff7098432df8e1308657f1c5439477ea1cc128efd4358251dfc87b02a3bf50f605477f218c0a8efd4318151dfe6530683bf8ca60d077e994c1a0efc3298341dfe64b0683bf4c960d06ff38ca720dfd7094e41bf8e2a9c837fdc153906ff38ca520dfd7094a41bf8e2a94837fdc152907dfa166520dfe71cca41bfae1994837f5ce32906ff38c6520dfd708ca41dfeec99483dfdd532907be3aa6520fbc744ca41f7e84994837f1c532906ffb826520dfe710ca41bfae019483bf94e609077ea9cc120efe5298241dfaa530483bfcca609077f194c120efd3298241df86530483bfcc9609077e992c120dfd7094d41bfae1292837fdc152506feb8664a0dfd738c941bfae119283bf1d932507bfbaa64a0f7c754c941bfee0992837f5c0325077f996c0a0efd32d8141dfca630283bf54c605077f290c0a0efd5218141dfe6430283bf8c8605077e990c0a0efc3218141df8e2b1083bfdc1621077e382c420dfe71cc841bf8e2990837f9c4321077f994c020efe3298041dfa6530083bf0ca601077f992c020efd3258041bfae12a6637f5c252cc6ffb82a598dfd70d0b31bfee0a16637f5c042cc77f2a4c198efd5498331dfca530663bf54a60cc77fa14c198efe4298331dfa8530663bf10a60cc77ea12c198dfd7299231bfae1324637f9c6548c6feb84a918dfd7098a31bfce3294637f5c2528c6fe38aa518dff7054a31bfce3a14637f5c3428c6ff38c8518dfd7090a31bf8e2a14637fdc1428c6ff3888518dfd7010a31bfae520c63bf58a418c7dfa148318dfd7090631bfae420c63ef508418c6feb808318dfd7298231dfca930463bf552608c77f294c118efd5298231dfe8530463bf90a608c77ea14c118efc4298231bfee4b0463bf509608c77f20ac118dfd7095131bfae1292637fdc1524c6feb868498dfd7090931bfee0a12637f5c0424c77ea16c098efe5418131dfaa830263bf948604c77ea90c098eff4218131dfc8430263bf508604c77e210c098dfe7195031bfae12a063bf1c5620c77fb82c418efc7058831bfce3290637f5c2520c6fe38aa418dff7054831bfce3a10637f5c3420c6fe38a8418dff7050831bfce2210637f5c0420c77ea14c218efd6290431f7e85208637f5c2410c6feb808218efe5498031dfaa930063bf94a600c77ea94c018eff4298031dfc8530063bf50a600c77e214c018efd4258031dfc82b0063bfd0e60c877f21cc190efd4398321df88730643bf90d60c877ea1ac190dfd70d9221bfae1324437f5c064886feb86c710dfd7098e21bfae031c437f9c743886feb868710dfe7190e21bfae121c437f9c443886feb808710dfe71d0a21bfae1a14437f1c542886ffb828510dfe71cca21bfae1994437f1c532886ffb826510dfd7390621dfec720c43bf58e41887de21c8310fbf429)) else (if j<11 then (if j<10 then 0x58c10ffca8b1821ff55163043ffb92c6087fc7258c10ffac929821ff59153043feb2c86087fd6550c10ffe8731021ff90e62043fea1cc4087fc4398810ffee8b1021ff9d162043feba2c4087fc7458810ffee6b1021ff9cd62043feb9ac4087fc7358810ffe86b1021ff90d62043fea1ac4087fc4358810ffac929021ff98e52043feb1ca4087fe4394810ffa8729021ff59152043ff31aa4087fd6354810ffc86a9021ff50d52043ff31e84087fd63d0810ffac5a1021ff98e42043feb1c84087fe6350810ffac6a1021ff58942043ff31884087fd6310810ffcc999021ff59332043feb1664087ff42cc810ffa8599021ff99232043feb2464087ff764c810ffee899021ff1d132043ff32264087fd644c810ffac499021ffd0932043fea1264087fc714c810ffee099021ff99032043feb2064087fd4394410ffca720821ff54e41043ff29482087fd5290410ffe6520821ff8ca41043fe99482087fc3290410ffe6420821ff8c841043fe99082087fc3210410ffca918821ff55231043ff29462087fd528c410ffe8518821ff90a31043fea1462087fc428c410ffca818821ff55031043ff29062087fd520c410ffe8418821ff90831043fea1062087fc420c410ffe8710821ff90e21043fea1c42087fc4388410ffe8510821ff50a21043ff99442087fd3288410ffe8610821ff90c21043fea1842087fc4308410ffc86a8021ff50d50043ff99680087fd32d0010ffe64a0021ff4c940043fea1660087fd424c010ffc8790021ff50f20043ff21a40087fd4348010ffa8490021ffcc920043fe99240086ff7398654df8e730ca9bfdc2619537e384c32a6fd7518543dfce030a87bf5c06150f7fb8ac421efc7158843dfee0b1087bf1c16210f7fb94c221efc7298443dfee130887bf1c26110efe38a87295fc7050e52dfc8730ca5bf50e6194b7f21cc1296fd4398252dfc86b04a5bf50d6094b7f218c2a96fd4318552dfc87b02a5bf50f6054b7f218c0a96fd4318152dfee630a85bf9cc6150b7eb98c2a16fc7318542dfee030a85bf9c06150b7eb80c2a16fc7018542dfee730885bf1ce6110b7fb84c2216fc7098442bfce3a16657f9c342ccafeb8685995fc7150b32bfee0a16657f1c142ccb7fa14c3996fd4298732dfe8530665bf50a60ccb7ea12c1995fe7119132bfce0322657f5c0644caff38e84995fe70d0932bfae1a12657f1c5424caffb8284995fc7050932dfec9b0a657f9c3614cafeb86c2996ff6418532df8c830a657f9c0614cafeb80c2996ff7418532dfce830a65bf5d0614cb7e3a0c2996ff4218532dfa8430a65bfdc0614cb7f380c2996fd7018532df8e030a65bfd93604caff38ec0996ff61d8132df8c3b0265bf50b604cb7fb20c0996fc6418132bfce230265bf184604cb7fb00c0996ff4218132dfa8430265bfdd2 else 0xda80ebd07570382819b00e8f073e039c41cac0e3f063c831b81c600e1d0705037dc1bd80dd906e5036ac1b200d7d06af0350c1a600d19067f033ac19b00cc5065d0329c191809b7048802b5c18f20c6e062983100122009760620030c4183c0c0705f802b5c17c20bc605d782e60170a0b5f05b902d7c16980b35058f82ca8163e0b10057e82b9815ae0ac0055682a6815160a7c0530828e8143609f804ee821a4138c091b04db826dc1340098904bb0257c1298093d04950246c122008e904610228c110808690425020bc103007fd03f301f4c0f7007a503c901e0c0ec8028503a281cd80e3602850384008f40df206e6036381ac00d2a06860335819500c82062e0307817e00bca05ca02d9816900b12057602b1815100a4a050a027781370078c04bd024b011dc08c0043d020f00ffc07d003d501e300f18072e037401b080cd8062602f4016a80af8054602940142809c804c6024c011e808a8041e020000f480738038601b400cc8061802d60158009e804b802260104007280358017600ac0048801e800be00500000000e400000026000980001ffdd0614cbfeba0c2997ff7018532ffce030a65ff5c0614cbfe380c2997fd74d8132ffce3b0265ff5c7604cbfeba0c0997fc714ca41ffee099483ff1c132907ffb8264a0ffd4298231ffa84b0463ff1c532903ffb8265207fe728c640ffae518c81ffdc532503fe38a64a07fc704c940ffce518a81ff5ca31503fea16c2987fd7418530ffae430a61ff508614c3ffb1482987fc6290530ffec4a0a61ff189414c3ffb2442987ff6448530ffae918c41ff5d061483feb98c2907fd748c520ffc8729621ff50e52c43ff21aa5887fd4354b10ffe8599621ff50b32c43ffba265887fc744cb10ffe8499621ff50932c43fe38a65887fd4394710ffca720e21ff54e41c43ff29483887fd5290710ffe6520e21ff8ca41c43fe99483887fc3290710ffe6420e21ff8c841c43fe99083887fc3210710ffca918e21ff55231c43ff29463887fd528c710ffe8518e21ff90a31c43fea1463887fc428c710ffca818e21ff55031c43ff29063887fd520c710ffe8418e21ff90831c43fea1063887fc420c710ffe8710e21ff90e21c43fea1c43887fc4388710ffe8510e21ff50a21c43ff99443887fd3288710ffe8610e21ff90c21c43fea1843887fc4308710ffa8729421ff50d52843ffa1665087fd42cca10ffee899421ff1d132843ffa1265087fd424ca10ffee099421ff50d50843ff99681087fd32d0210ffe64a0421ff4c940843fea1661087fd424c210ffc8790421ff50f20843ff21a41087fd4348210ffa8490421ffcc920843fe99241087fd4394910ffa86a9221ffd0b32443fea1664887ff744c910ff8e899221ffd0932443fea1264887fe5498c10ffaa931821ffdd563043ffba2c6087fc74) else (if j<12 then 0x6c05b6053460dca14c6035f452f229620b9d0a53c529e294014988a478228c290f0b040a3f051da28de14658a2d0514a2896143b8a16050822822140589fb04f9227b213d189e402e74278513bd09dac4ea82739139109c4c4e0826f5137a89b984dae26c8135c89a984d1e125d133c082c44cba264e092e849744c7626280e730070c4c2a1ce613010979c4bb0253012e0896c84b36258412b6895583f480910129f853104a6001c3128a8940849e6231012720916c31bc24d5058f89318281224ab12480920448cc245b0afc8912036b214090c82090e44872129512130902c3c7c23fc0db408f8447a4207411e188ed0474a238611b988d80469a233a0e6588c8c4042178a11880041045ea22da115f88aa04522227a11378895037ea223d111100410440e21f010ee8606c0df221ce10db87be4434821a410c8885d842be1fbf10a6084c44234210b1080083c429880910106f0833c418020b1095b88258410620740a04849ec40ca205210218070c2e922030101088048400e1ff80ff0868183f9415920fdf85bc82f321f6f0fd2024403f1a1f7e0fb78070c3ea81f390f93078f83d601e6b0f8b8746c3e101ef90f5f87b683d7e1eb00f2487a443cfc14c40c35879ac3cb01e490f1f078bc334e1e1c0f068759c2c101dfa0ef5877703b9a1dba0ed5876703b121d7a0aa90759c39ea1d4c0e7a874e43a541d1b0cad8497439ea1d040e7a8739839960e710097072e039321c820e3587150387a00ac0e170708c38101bf50def06f1c01581bac0dca86e0836e61b680afc86d6436941b330d8c06c1416201af60b9d06b9c35b01ab90d4f06a0c34e01a5d0d2700f1834661a240d0a80a14340c19b60131867ac2988091000e186750338a19b600970669c0208198c0cbe865b832b6194c0c9e85888325419170c82063c431bc18c70c5c062643104186b0c2c061043054181b0c0605ff42fbc17bb0bd405310025c127b093d85e642f14127b093d8554824f606860bb9819042eb017490b9d049ec2e4e127b0b8e0497424f6171c0b8280a14252a0263093d85bc8047a127b0100049ec2dc6127b0b6c004b802081286005605b0424ba16a20b4985a002ce2165e0b25858f02c5a16220b098493824ba160800e1857e42bdc15cf0ade056942b24157f0ab8055942aa4153b0a900543429ec14d30a62052b4292c147f0a320070c289a14420a158070c2830140909f704f7c279013b509d104e1c26e8136509a704cfc26501319011e849b0261c12f709740080025b212c6095b84a90252a1286093d808f424d8125d0927048ec2448120d08fb0477c238811ad08cd0461c22e0115508a3044ec22501115088103c0821ce10d0085a84288211e108f083e0244020c2103e0811840001fca0fd607e1824401f400f8107af03d0c1e500f15078103bcc1 else 0xb43cf42a9b954907936550d2a7b1538ca9a854bd2a530eea8a91654702a2295098a80e53e429e694ed8a736537829ae94cd8a62652f0296c94ad8a52e527c292a948d8a42651f828ea946c8a326517028a6944c83208510f287c14354a164508b283814124a06c501327fa13f149f544f8727b213d049e444f0b277613b549d644e93273c139949ca44e33270a138049bc44dc326d2136446fe84d7a1e950deac9abe4d3c268c933c899a64cb0264693198988e4c1c260092f6897764b9425b892d38964e4b04257292b28954e4a841d2012964946c4a1324fe12764937c498f24b612524925c49172480123a491a448b3244a121a4909c482b240611fb48fa447ab23ca11de48eac4737238e11bf48dbc46b32342119b48cb4462f230a117c48b9c45af22c8115b48a8c4537228c113b489ac44b7224a111f488c44443221410ff487ac43bf21d010e0486b44343219610c1485cc42c72156109e484b4423f210c1080483d441bb20d0105f482c4413f2092103f481bc40c720561023480b4403f20120ffe47f9c3fab1fc20fd747e5c3f0b1f740fb147d4c3e871f340f9347c243deb1ee60f6b47b1c3d731eaa0f5046fe837dd1e950deac7a263cf41e6a8f2e879363c841e328f11878563bf41de68eea877163b581d928ec0875b63ab81d4a8e9e874b63a401d0c8e7f873b639b41cca8e5f872c6393c1c8c8e41871be38b81c4a8e1f870d638541c1c8e068700e37f41bee8df186f5637901bb88dd486e7637201b82857e44c7636e21b638dab05cf2263b1b448d9b86c9636341b0c85310590c35fa14a7857e424f635df1a748d73067b035ad1ac70d5fc6ae035511a9b0d47c2e3835041a748d328695e34981a468d1986896342c1a1085820680433e319ec0cf24676c339b19c40cdb4669c333719920cbe465b432bb194e0ca3464fc0e7119358c970228c290f04880c934646c091b190f8c84063f231ea0afc8a3b44e0831bc18e58c6f04f0a31a518c90b13462e6315c18a68c4d862463114187c8c3882988263b18658c2f0615a309e18478c200163e307104880c1481516303b18140c0545cf2300617f98b2185fc02fcd17dd0be8c5f102f4317ba8bd685e8615f9093d8bca05e2a2f06177982c40589a091015870bb705d7a2eaa0d2e86b605d2e2e88173c8b9a85cd42e5b172609b981afa290f170d0b8c45c342e0b0f068b7e05bca2dd207388b6ec5b582d9916c50b5dc3b9a2d5c1364053105a82263b165c0b4c85a3e1d1b135c8b4405a02091b16710b32c597014c4164e8b21858de2c5c13c28b134587c2c2716060afd457c42bcf15dc0aea4572c2b7f0a62049ec56d80d7d15ae8ad38567e2b28158c8ac64561c2b0e15798244055b0091015608aab855262a7404880a964548c2a3315120a854540429eb14ea0a714122029b20b)))) else (if j<20 then (if j<16 then (if j<14 then 0x3983d0ff307f853fb51fd5cfe887f313f8f1fc1cfde862833f6e9fb08fd5e7e983f429f9a8fc867e283f029f788fb767da43ec89f608fac67d353ea61f4d4fa347cfb3e721f334f96c7c9f3e4019b10f8ac7c693e2b1f0ecf8387c093df31ef3cf7687b993dc11ed9cf16a7b503d9e9ec88f6167af43d6e9eb28f5667a9c3d449e9c8f4ae7a383d0e9e7d8f3b679cc3cdc9e698f32e79803cb49e528f26665162c8b1e480f21a67563c791e36cf18878b52dc89e278f11e787c3c329e128f066781c3c009df98ef9e77b83bd09de18eee677503b9e9dca8ee3676fc3b6c9dac8ed2676783b2e9d8f8ec3e75fc3aec9d6e84f0a759b3abc1d524ea5c751b3a841d3c4e9ac74b73a4e1d1d4e8b474433a121d034e7e473d339d61ce64e704736b39a81ccf4e62c25b2397f9cbb0e5b24e6539590b9e4e5367284393499d58c8e67252391f9c8c0b22c721939011c7ace3b871c938d91c66ce308716538a91c4ece2502012388c9c418e1e670e013c29c32424f670a60f931c22ce0e0705938211c0bce038700537f71bf5cdf786fa937cb1bdfcded86f5537a11bcacde306f0137691badcdd486e95373f1b9acdca06e3d370d1b82cdbd86dd536df1b67cdb006d6d36ab1b50cda606d213687191ccd9fe6ce8366a9b2f8d9566c9c36449b1d8d8c66c4436149b048d7fe6be435e49aec8d72e6b8035b29acf8d64e6b1027329abd4d1de6ae235619aab0d51a6a6a35299a910d43a6a0234ef9a700d3521e3e34c71a5acd2806915347d1a3bcd19868ad34411a1bcd0b8684934191a06ccff867d933dd19e4ccf00676933ab19cfcce5066fd337519b5ccd8866ad3343199cc9cca66482d4c198d4cc3c6603173c997a0cbaa65be32cf99610caea656232a5994e0ca4a65163281993d0c9ba64c6325999290c92a6482323999180c88a642e320999000c7d263d631df98ea0c722637231ab98d00c64a630e317b98b50c56a629e3141989c0c4aa6242311798850c3f261de30e7986e0c33a618230b598550c28261262f829842cc1e860e13069182fcc1a460bf305218234c0ec60633026164f0c06a5916300f1801cbfe858d22fee97f08bf4e5f882fb697d58be6e5b262f8c17c142a1a5eee2f6f97b10bd525e8e2f3597950bc825e1e2eff97790bb8a5d9e2ebd97580ba725d222e83973b0b9825ca22e3d971a0b8aa5c3a2e0f97020b7da5bda2ddb96e90b7225b822db596d30b6265b392d9316c4cb5d85ad90a8696ad8b54e5a982d4096998b4a65a342d1096818b3e659d82ce0966a8b32e59842cb896578b296593c2c9296458b20e58f42c7096348b16e56582c52044a0b10a586e2c23960d0b01257ee2be595ee0af2a55692bb915d4cae8057252ab495be8adc656c42b5095a18acd656582b22955a4ac4c56072af615734ab6455972abe155a4aa else (if j<15 then 0x6aac45554aaa6954feaa6c5528aa8c9542ea9f854ecaa6e95326a97054a6aa4d95246a90c5474aa329514ea890543aaa159507ea828540aa9fe94fbea7c453d4a9e594efea76853a4a9cb94e1ea6f8536ca9ae94d36a678532ea99094c5ea61852fea97994b8ea5b452cea96194ad6a550529aa91354a3ca507527229315493ca4835236291354864a417520028f85477ca3a351c228da5469ca323518028b854584a297513428925445ca21750fe287854394a1b750ce2862542dca14b50942843541eca0d750542823540a0a07a5031a81414052a0064feda7ef13f4a9f8e4fbba7d713e7a9f1e4f79a7b713d729e9a4f3ba79613c8a9e2a4f09a77d13baa9db64ec3a75c13aba9d364e91a740139da9cce4e57a725138fa9c5a4e1da70a1380a9bea4ddfa15b537589b954dbd26d7d36909b254d8526bcd35b09abd4d5526a5d35009a654d1f268ad342099ed4ceb2670d3358998d4cb72656d328899314c8d1634931fe98dc4c5ca627930f698604c1aa60492ffe97ec4be8a5ed92f2e97844bb4a5d292e5e971c4b7ea5b692d8e96a84b46a59b92cb696384b0aa57f92bbe95b44acca56092ade95484a9aa54992a0e94e44a5ea5289290e94644a24a50a927ee93d449daa4e0926ae92b8499624c3525d492cb495c24a6524ec924b49181fe15241a91fa48f3a4741236a919e48c5a45e10680916948ab2450d22600910488ea441921ee90e4486aa3b85218490ab484c241f520d49053481a2407520048fe747ec23f151f548f9347ba23d651e7c8f17477c215b51dc28eca4759a3a711d0a79803cb4a39991c9e8e344704a37e91bce8de746e8236d51b4c8d8b46ba235551a848d3346922343519e48ce34666232e5193c8c8346342314518648c1b460222fc4f9008bde45e59e2d517688b9d45c122d8d16988b35458f22c1d15d88ad5455f22abd15308a8545390244114be8a4c31eb228d5144489294507a27f113d289ce4494a26ed1350899144c116c9912be893c4494a244911ee88dc445ea2279110688644422a1f49106464a4440da2010dca06e3d43f09b82d0fa487ab43c421dc50eb48743439421c550ddc86d7435e21a842276868a433ba19610c72861242fda17910b9a85b642cba16010ada855642a1a14b1060e8515427b2136d099084b14249211ed08c0843d42112104ccac483fc329c19494ca2c83e5327a20f290756839841c0a0da906a683403ec120aec12207b3d415d824410576832d415da0c6905768307415da0bd0f67a82ce415da0b85057682ce415da0a8105128272412d9ccf504787b3d410ca081903de81e040a7a0734b20e5f0540d9183d0be0a819f40c2205c502bc813840a7a04e1025281064077a0381019a80be404fa020100da8047402d2011d0060800a400ea0028ffee7fe83fea9b270ffaa7fc23fd else 0x3950580020719cc1408204050d080c383c081c4730005020d143a01903c0850e0f0b0dcc001814303469505800b0c161830382c3c5b305070812cc20580c4b30816011028141c2040d0f16550514580c21601080058083000e0f0c1002903c140c50e020f0c103809541c500050807101422902c40508010c280820303010a060e08182819000c049039541490a0301060524081ecc340d0059542e908b35505400201180c0400382050502080d000014342c5000d050801140014341c44005030d0b141400341c40008020c0414203040508030c082020630010a4005550d082644400c041ac4c014209b3554044050d0c1c29541d0014200c7b30005025507181800102814c4207030106053108182818c438205d306053124081acc1014200450a05020812ce900c14202c6b30502081018c4142040c00030c341c489a9000a8718030105402a261c2c0008307a4266a000d181c980048480070b0c01009848440000501aa260d1d00203898345070c2a0e40011900042c30a070624400318c414903498503404601102e91000c4070c0f0ec0242a1c9006a9000850540010c101c303900c4a8605034046011498000830d12a46a0016183448001c40301002610000c041499001c700032601aa08161c5022a9009858603010e2a400c189900081c403010805c02a261c2818140c0aa9029890903010805c024261c0291001c08555400502aaa609242050380825009014708030105402a261c500c05002c53103400b1100980830a140706010ef3b130a6402c0c0422c4c0170098800400702115441001fcc52c4c29824a1407b1093040050e202004281500c49870301c031050d261cc41434a8985d33105240d261800983430c00010c9014003c44600030c1c1450a80050b00030c381400344090701120b00191800043a403310b001408c438341400600020838002030903010200261a9008009840b0c140e260018003c9834403090205002a18000c14324030205000f180400303090701310e05001c14000430e010705000d1800140c30309010e0026180c043800205f30b10000d0318381400314f30b0300145008580c40e05060010503814004b3e159e72cefd6758b38d59b72cd6d6678b329598f2cc3d65f0b2e559692cacd6528b225593eac999649eb2385912ac8596406b1ec58eaac7096356b19058bcac53d62c4b14f589e2c4a5622cb10358782c3656184b0ab58482c1d560b4b03f58162c0355fdcafc357d62be555f04a1b757b3abd515e7aaf265787abbd15dc2aeca5753aba315cf2ade3572f2b8355c7eae0d57102b8355becade356e62b6d55b34ad6856bdab5a15a56ad51569f2b4ad5a30acee5682ab3b959aeacc05650ab22958e6ac5c561eab079580eabec55e6aaeb95736ab8055b6aad495686ab30558aaabe955c)) else (if j<18 then (if j<17 then 0x424300a000c503010b00051490002c30b050a0004142c0820605800207101c420014085010d020b001404241e00142c60980070b051424502c1440c000b0c3414200010e0d00a80830810c0260114269806441c006004007011018580434001070d00040830a050803c026021c2818150008046050803c02601184300040840040010210045008308c01026050218000434300010f0c0800043110b1003000d182c0408980052600010ca8000830300010c140425000e1860e0b010c38300c3060e030c103c383030e020c0c2118c43844607310e100c04382040e800f0c100c040030403010024081400302030908030102460e1c242118083850301000208142600342c40301000b08140c042c002050b000c0c202c3830b00080c140c0600240918705080c0980033146202600091840d02050c00041430a0602050314383c3300a80860802050d00083030540070110140820403010f05140c04341440007050c201c20812034002150024045008580c7010e020c9038080c40f0e020c203038084080e310710381c0c3000e020c083028600020c2c08200020e0c083820e80030c24020f1c0008901c40302070c001420043808400020e07105038083000708480400084b308f30002160005502c083460d000b021007cc082c005f3240b0112020c002008001c303f3c6800214140c4a000850046078002171bcc5000240860508860207141c202b305000207140c08003840c020e0c5c0408382c00602000b0c24040e180050640010b101900300c40e0f07c00b0c181900082c404020c0c38c500a9185000c0f0ca80c0801185000b0d0c002c20b010246001518000830200080c0c08001440602050c0408001440002050c001404302050910002c305070b0c1c002c3030d2405101c303c903850009310d0e140c0420381450301082405140c06c4c0201460301310d051404c43c1440b0d2405100024c4341450503400d2a08182c1c3431208090014342040e400f01102500340c4070cc00e0f0d182405003c085070c0e40310f1900141c2040d0f16081039003c3040301c0050f08180c0555003c24902080301c0052408180815003d549024208030105402a0818503c20309400d0b10c00439015434242080301c0b13005081c1c1500c1543424208030140053108180c07001434206050d0f0810143490204140d080ecc340c043c002070301b30e0816541c2c3730e80100b030d1dcc143c2c40f0b09cd900c14202c68005030d0b16cc48203b3050d0c104020482c400050d081034302000e0f0110043c2c30a060e40000d031c281814c49020606030c0d12cc3900402c0c34707040c0a0e0d18043954084550540010c141c300038c43c60e46010f102c380c3c4110a0d0e10580827305070811cc001654081c67305080210382027 else 0x8201c0440f020c0c20041c305030801021400140f540804605032608011754400408404090102100014482008526010d0c082c3c0440e03800f021418043c2c40e0f0c0d54082c304020b0c00143d183450208070c2008200050b09070118001430241c0c60e0c0f07021400140820400050c090207182800181424081c70e00460f2a02182808301c404098602101c202c3110b020c40261808400040295071438000a541c5000d020c001e54084010f020c281834080c50a0e0f02101500303c0850005020f10003c083020c070c3102180840d070b0c2d02180840f0b010c34300c3060d030c10381c3c2c305d5020c0c40082c3000f070546312a1c38002ca83c091870980020f0c14a8383c2600091870980070d0b1654140426000d18705080c093180034620342600091858600010c1030043840116082c38201460e0c140d02180450e040d120c011838340d180450e020b0c303c0430001080c0c342c300010b0c000c2030008010c4a0118044035480080114140d0228085090f03c4020518142c0830a0602051000140c1c406080205100030083c4800b020f4405183c000830980020d0314000c083070c03000f140c0601280850503800f0214180c043c1450002058007143c0c143090f03024a0518243c08144800b010c30380430c010e0d002c043440c0340020e1814200f003004626010e0c14200f00043060c0d081c3038344000c0e0c10142c0440705090b400118144830309400302050c181c041430b05030c14042c305020c0d1000140c041c3070805010c101820041440805310c10101404304040380054a141c3000044070c5480440d18342c080c0004644070c12010018242c0a0004505020b8001140c04300014544050a000c143008206040205800715100c081c3000603090280050c1826000830145140944051228000830903028a00141500080c4054007031020070098140c60a0040070314150098084050801c003021804083c3000500030d0c000c24a00020c0c09280040200050c20041430a05020c240c043408146060716011058041430805020c0014080440805010c002c1c3440f05010c0434143050d0808383430e80020f01141c3000903450e020828181600081c600078005021400083430d05010c2434040944146090d0c031005182434081444007030d00300c340070b0c5c90082d0048047050801c00b031900a82c307240c0301000f1c1c30000c40301000b103050002c426030d0c481420300020dcc340c144120b010dcc34140c4160b010c34080c3020b010dce00080440d05030c2c00043020b00011000080c303010005102500041c142c60824050b101c0c14303160b0c209058082c50805030c200c1430a061480020718300800384070c800e03010f1c1c3000900c5070c1201001) else (if j<19 then 0xf1e10202c08c0aa007070c032a800d1a5610919898140c34c11808aa00d950d03660246242a80243cc310901c2e00348b0070d260300021e54981404c49118a81d983600c02c424262a1400080d070b09303cc31090480a0020831090ca4080307000b25443c903048c09a008710e24020c6aa60921a9c4082e982460f2412013026801c202c08c0aa0060d30242603022a8005240c041c92001460f0212012405308020381e902cc43002500c90d3024010780051e909800081450f03010e80051850909804a8c41e001490f02c42430078005209800081440f240c511412263080244b10900c081438c200907a4030c3100940b2004143a005c50580640e11c41592003850e640105801718580dc5903a00147050e800d102192003840d0e648005143d901600345160d640e800518001440261808608030109148a861c24074c38344a18700010e860d1400140426282c60a000605020f1818241c0640801628800050309910c18280018141c3460a060907840d120520001c14242c3060a00060504b502072028101808145200e908402051800164698240a28709070f91058a1810341c044d3030109200e861c2400421820580470416020c58082c303d30109200e861c0014302628086050c0f8a02140c082480162860005030986011820240e10500a18700051009020118143c1c2c04505010828180c0838802610149000509108602180c042420522a1870c0b081c04243a4434147080901901402861c1c042a407030c1421180c4a005011003081838082c3c410050108034618403a91181c340c70801100305143c082c3840a060701d10990200e052840200416800d187730fa4a00216031c282406443836187040c0d0d183c04304030c0d1100082c30208030c00141d540c50a0007550315000c083000605020d14140c2030a000c31020f011c30043c305310f0b031410043c2c40005030c44020f1c140c2030045260f010c140c20043050e0007011008300c30a0e000784031828380020045000603050f16542c0431208010c48343030d01080c1c042030d010b0c0c041501541c30700060501081444143430400040d0c13541c2c3000c0d0210c7542c084000d070b1028341c2c40a0608030214001407540c1c61009030210001404209808605010803021600002c0910146050008021018042030007080110281814200850a0006050255011c181420044000508021018082030700020c2c340c3240d0b0c0c1c3430005020b240d181404202c0c50b030d0c004008344020b030d11cc000c2040180030b0d142c0834300730b0110002c0430002030f11cc36000c0804602010b03000d181c200c300b3080111540c30355070b0c9015004809542c70a040508031414003c2c400050308260118281420980850e060d0702141 else 0x3c90b0701052430081c9300082c3c481404c354a400d0555a40b18341c200438082c903c912840b02030e081c3c0890042c1c58c0209401201030d055530203c08042c1c14c02080f02c4080b0716300d26cc3c904804c09a008712a01032664801dc40c0498aa00612712a640301268020a83590040c99c6008662605030d3024022a80283c3048209004c20080130080d070c24802034c0a899005092ac005010f263020140c04a8242063114260501242a66070d802ec048c4a8302c019080224080f30070b80203492cea8990060d011209081492a900983450301090d0814c02004a9005b1a40366012a401c36c0300490a900701092600300e0f020b2a28341c2c04243c6312a122403260d40201c980448a9003470c0d0326a4b1401c482c0c3691006000807310912240c0d2408300c243453002aa08244018341c980448aa91008b1012a6603a4401c34080c90a90060d03020131a4401c2c04c0480e91007000802d530090d070b242a2851544020342c09009024b0e08312a40159ac4a90041426094631070e000d2a281f1838c4243c671020b03246a00a620509030a848c09a0086a020c017100a61c08a8041c980190724030f1202a6308020c5c2919034981c0c0090026020c34c092cea899007092400aab30508013026280c041c242050d3024aa2640161c3c909824200c045880301160908149034c030a9006b103010c262a401c20043090a9006092408000c0e0f022a30283420303c38082c90a8903020c090f14081c34c090990070d1201072a40161c24001c0414209098c090207a42640142c041c24205aa2a260e300da624402434481c98aa91007b107030126a4401c0e980890a90062a090b0e02d512a6c024013030c448301d02900c794011240a40b18340414383c082c90a89070b26a44014081c9a910051430550d02058a248640092c2034c0a89900609c0022a050f26302008140ca82420630310f24080b0d40203e901c99003462a07a403010b26b14024c2902c4a98c500701070b090d143c08c090990060fa40c0d1240161c502490c4a8041c20140098c0c07b0a4b126401b4c0c300824206f32a1426b124300ea6402bcc0816c42c0502981cc0a1424260b2a07304022c7cc09102e981cc10092a02c0010705082630243c089b03102dcc341c58c0b0f07a40d12267340204804aa92c40c990080d0301a402a631402290c420482cc1007070cb1a40b26401c0ac292c41c990070d0f070830401a474c53109021540840384a190024eb1f30955a60540073026c424381d0014c07b1f31407a640301c142090a8c49900712a42a26400d1808980414342420705800e0d103d920034145030126800f1408202c0492003c70f0b0c0200a4031c1c300436003c60d3024020c800f1c3c1c02900850d0302240c80))) else (if j<23 then (if j<21 then 0x840107090210160090042c086800f05a4030218043c1c240c5240c800f010218143c0830400030f0208a40709203008001c401000b021200080c30f01078003145218001024380870d09020b1034242c084f30b0902101e90040034202c08249f30b000210521bcc204000240880002080c0a003830f012a400b141008340d003060440020b10240e103c0b19007016a800b11cc200dc600306020c800b103218042daa006310f00030c143c05c600305030c800211cc08202440c02080911cc1c202440b070809101e002c3730802800c1600300830280070cc4000c14405800e0c12000830309010508300e18c500242040f090b0d02300e1c340500243c531090700030c24050d240d0024344090f01d53000070b24052954903415002460f050c090700310e201500243c40924aa08b301300520243c90300820c03880d0f08020b240e1c3100243c4090108243005182490303b5700141c04c0a090d12a40514c41c482e91000c70d0f0708010b240e2154c03415002460902a40f3005182500382040b40090d12c458041c1500c070903010e4030051c380c0420c01460dc405030f30161d549020390024609030e4030051ac4581c1500c06054009081200143c300070b0c0f03a40e203836003c40f010709021434903a003c50830800e120038343050d30800e143414920038507080d030902183834c59000246314601240e070b050d8028349014203a002470fc424023080081e900c30201c2c24148a431050009143c90c20014501c00508300f18382000142c08c03c800050c07240d180400341cc0142c935498446000c08070e0d200092a816cc04c020824aa010d1614380090300814c03c80e0d050b02240f1c00041490c02061205c00f02a624d530243024340902900c70e0d0705010b240f200b00143cc0206002403010f0530082025003405541c20c08c00f03010530081f003f10201c58c034809400d070508553021cc0c360038206730f6401120d8008200c0600342050d0764080b01800f21cc1c2031900e003480d120c080f02036480241c221836003c60d0f07640301738008240c04205840d640803020c800f20340c041d920020773140d030c0f01070864802c340c043e002060f640801070b800d20343d9004480a00208730f6403010d8008203490380600c0207800205300f1434c0200c08143c7030124050f14500838049014c200807a40b0c0d03091c34c0900a0014600080205100c043c1440f24080107050d1c3f1090c00a0014708050209109031443a00c0207c42402050e30801c1e900c30342c24780050e0d1034159200385020b1201050f181c0420c038082c3c8020300050c07240d20003c08c0141c2c9354902840846070e0d1c3c902c1c0458c02081224080e0c02300f20344830389014082c else (if j<22 then 0xe1024343c9058080c70f0b022409031a10243c140c503640205103c082090382c60c010208090b181c200c242c50b0f0c020903182410201408524090d010e0b184555000a981c480424984090f0e0b14082d92000c5a4640307800b18082d9038424096400020b0e1e000058082c564a4090d0203051c1d9030240c00142c8731203090b15cc0c143730d640b0c12010309242c1c25900c3860bd10c09800e036421441c402c040c247730d090e0b159344481c2c2460d0764030c090b0521cc3441900c082600582ca730764030c5100090b052834241dcc0c1460316080190243430082c38864090d070103051dcc003414240a00382d90a0d09030510000c341440802000310082c04240c5070b0109031424301c043a00087800f090b080ea402203c08143200900c707a40b000f0c0d030924082c000c4030d0c0002142c1e0008408090b020e1406002c38085910007100b0c0403090e280408242c40809020b102024081440c020b09051402900c3020341c2c2490102000b1052900c32441c40002414a4600020e10480592000c510090f402601182c1c2100043460d080116103c30a9000858a1086090140021c40243c9900086800d020c499a000440d07668001145806000840c6a80021006000830d028001119a00083260f00010214303c0a0004510800d021048342c380030d0c42000c3440280030c2e000804410030d0b80011834400e000851107120b800118981c000440e03800502143a001404409010f0e0b14340cc4243051004090c02143f180c2c082438771730b0e090819c42c3024205730e0c0109081838302c242050109080e0b15cc0c2421c600383080209080e800b0c1c2421c61838505800f09030c1a01c430384b10b0308090c18c40e0030403800c0212c42c0c04203860e030c01090818380c3004202460c800e0c3c04a900085070c0d0340021824143ca9000860f02400c0714162a19000850d400b02134c241619000861601070580021848059200085050280071200081431680020510489006002c0860f0100030214903c06000850f000c021200143c08305160502800c14140a1a001c5120124800514143a0030409a40f0e02141c042c34240860910010f0e02181c1030340c240870d84090f0e02183c3008241c58a5504008609021e4554400218240870102800710200c1e0008564020e0c90240008381c6802405000b021820240e0038086734609800b000e02200b19901c24509640e021050243a000b19901c873010009460e021d9023cc2c082460309c6f39480021c5251902fce00271808973030100f34609022024000408381c6730009466480030e0226000c399008546080109020e1825180030083867314090f6405004602072918242e0014081c77314090d0500024607240424380 else 0x141408243c4440b03020f05183c242e0008141c70f44020510500026003c140c1c844090f020514160034240c0860501800b030218140c08243c584030580020f1a100c003c0850802090712102c0c083c1460e400c12011434203100045084001070c142100045840d070b4001142000381c04508400c021110381d000c50e0508c00c0318340700381f100c70e05c04a44021954082c243b101c0d009090e080c40011a0038303120e800c101e00043840e80010c1c2c3200045020301800c141e1048043832007040e0c8001143a2a00084010e800210340f283000086460e8007011404381e000c50380020d44380e003050180070c380e00144090d120501142440203414046070801090c143c2c14083050c0d0b07090118243c20580c30609100805021510200c141c50e0805010714343c040c581c60f16030c1039540a981c0f10248090d010511283804144014a050e102c312848042474a030c02099480012002502c5a004826100494a0204030c01091c3d282448041464a09000d0105183c0806101c30247070109000b84051d28040a00245a1030800070b014a098405203c10241d28041470009070b8005011d283c04240c0a101484a00840502090e0180120c2c3c1128240414600010f0510201c000440e0c800201142c26001f100860d01ca090580021c2c081601100c60d020c000f0b44010924382c0b10001c601ca0c800214381c2c3201100c70e80090102140c303a00080460b0c0d020309011e2808102c300040240490d0003051038040c241c50e08c4030214241600042c0860508020c1008202c043c1d10302491201800b02143a00083048009030c1228502c04080025101490b0d0740021410240d0008504090826400219103c1e000c5448a8002101e000430f0784800314103c0600085260d0200031600141c30e800507103c24201404507080901051424303c380858a5510040109021c202414084050102090d140438340840e0d050c0814243440102090d101c3458044090d0c020e14500026003414080480580090f01021834303c903808605020d0901140416001c34501000d02103008342440c01020d0514380600081451224038002144424202d000c624000b0211902c5c0c4070803400b1421000c5840f020c40031421002c0840140241703140500080c40940120501144629540810301c24480500b11090803400b19cc0e002c412800b0dcc1c2e000c5160b8003101d902c32000c60764800b11cc414408482d920080b80030c2c303c0804240c701aa0c8002143c1e9000085070b0f0c2480031c444a11180e0008751038002104a5592000c511738002100600482c47380010c582e000440b80010c45cc0a000451102800310480e0008145030180021200140830b000205100a00140c401058)) else (if j<25 then (if j<24 then 0x6044a800108162825543900980870509400e0214149a29000850b090d02100424200840b0280071110380e001c5440e8a8002142406002c5c1c6090e84800305071c3814d0200450705340108143814d0042050e0c340f021438140500d00860e053402081445ce00042050f01080dcc1c220004516088001103200083c473028001104600082040900020b0d14082c340c40d0b0903100c042c34401070908101c14340c242c60d03090b101c30243c4a60d020903140824203550c0d020f1201092100340a98384804248010309081014340c242c50d090c80020f18382e001e903460e070c80240f031c089030342c243c70e800d09030218382e0004340c08700050b0d0209031e000c342c40c8007030d145a002c0c345100301070d0b648020082c343090005950d020b640e24381c2c303c01903480e84340803141c200cd02c50e0803340b14381c30d1000c6044008021024381030481c04d10090e843403081438342d920014651731012800b181dce000c2051603800b101d902c300e003c7640b01070380081dcc343004481c2d920095110801208143c0c2420045100e26090114255500980850e2605094007021c98141d00085030109081040149824045160109081040389824085100c2a09021629541040082404710040e010902180c24200841005260902141426000c342c04780090f010214381e00303c0460210040b0c000f0120004210a8240867380020dcc1d9a000451173018002142438060014086050c0f02000e011c06003c2c41605800c0d1448142e00305050d86800f140e183834401090f02103024340840c090f02100420243c40308090d121824082040908050210901600202c0860f0107090316003e90200850e08800f0214242c0408203c14700c4030c07080d0920002014084730e0208091600082037309080711cc482006000860c80020811cc380600082060b80020811ce00082040b02080c3820081c2450207090c243d9030200c380880f0b640e021438082030b0502081058082030e030f020064081c1d9004340c2420710080209104834140840e0f050210383c08141c50e0d050210390014084050e8002103a000830e80050210041e000847346030d8002181e000830c46800211cc38051a000860b800d0211cd1a0008401090f0b10040c24344100409020b141cc4243c40e0d800c0f1438340e0030086056a800b105815c600305050b800c11c618142daa006090f050b0002030c0e242600082c38306710b03010f000e0c20380c30040034242c8100c01020e0071860924380a29002c508030c0e103a00303551004028a090b1d28040c242054a03010908143821280c343060209800e084a0b1e28003c042058a0103090816280c04242050d0b07090216455440100c24087440302090f else 0x2c38099082a0002050c640e1c2c38099042a090e0864070005201c202dc41600631090e0230080b070005280c3c242040003011808143c0c0414602060920054a01021b281424800850010040501ca090220380020983c086090e0f8a021424003c143808600260f8a0e02183008243c40302090f11988008243c566030e02090f18801c10162825000408907022001103a00201c0c3060e8020090801070c20141c0e003050501800c103c141c0c305090f0208010e0c1c3421283a000c3070e80020b103c14380c3050e0f020b10152a000c30502c6071201091929180c5c8024040883520ca0b840209012129180c0424086170001070ec68409232b181610802461735000e024a054684092b2b1814052918802480c02090810300c24204000203090e0818080c143c24206402005090f020c1c2c08801c4090f0b0d170c190080142c24040870940080b0502182e1880044802005090d070b1e008014241c34042c80c0b80021045cc38042e00087090d080e010b18048014243c0c1c70e0720031024383c90200c141c840200509030f0c07200c3830801c5090e0f080305071d543410250080162a1808a090e4008050218122a188008503b56402103408043c2c1c22408090e902005100d90083200e24093503021f47ccd4041f18824080920030e2435079005240b19901c0c246200e640903021880400b18241c0d9085146010309021a00801424311808773350f105180200509644602324190381c140c80248f335c6050320091dce41911838801c400c14d424cf37364c60512514620092b442408382c04801c1640a1064a4050703201e9190d414801c0c248090e20640805021ed40d90084a0050f240003021f47cc14041f188240809a405643510c6070320284291900c8014651730e1001468002200804242040108090210088004242050201050d0908195434243c2c500050d0c1008383c2c40e800b0d2a180c3440501800b102e001c3440e07800311103a00082050580070c3a00140c40912080c3424200440d0f260e01143c201c30409050f010e0c180c2404204090f010e0c143a00143c1c3004707010b090d1426983c1c380460005090f0c031824200830f090c0211003c15100c1c60f05080102145838043d2b100870e0f404a4402183a00143c0c30655c40b0f07010d03092426983c0c0b10387090f0c0e01144a00043c30501800d0f0c1432001c043c516800c0f01141e1048043c32007040f0c800114241e002c1404616000208090f0103840528382004308010e0c101c2d00380450e00050d07011900200830c05400755031b003c14200c5160ec007260d031c082d003840e01080e0014043160e0180051448112a0004206010d080d281e000420516800108101c2c043200346030c02018008182d281c34320) else (if j<26 then 0x992983c50d0b0c01246a081c1c202c903c043470f30d5640314c11090203c0c60d30030c246a081cc030341c3d902070e09054010343cc02601906090f0571100034c014243c60d0f090cc0143c2440f0509800e641a000c243415906090d08640e1400343cc0083990709000f080e641814099030f080e640980183420260040e0d300809801808902c3c201c0470f1612a602011ac4202c903c301c7080f24070b0d011f543c301cc0040c702304424080b070f032434c00c08902031a883003010d64260f07203c0e003598503806a66120020040dcc573800f301201036420c600084990c00c7317324013066806a2090060199a851208b1300b801ac5cc48c600c02c7000d642aa614c0a900369852a08030d10000c0598aa90607240c80a66a18581c2e01c69862a0708800b64181e01aa984800f0c076416003c92981c5730f0724260c801c3e989a01901c60d0207300b26801e0034c2981c5730d0730260b801dcc1cc299c49a007313024260c806a1dcca8081c309a019082a80070c0264183490983201a8600642aa610580d0036985310130b340a618a81c200c34503020724082a011ca859029840316400da614480459029852a801608030d185a000820480462403400d01aa1a90909aa900540030d02a614c4a8489004c1029882a03010d0240a41ecca8c0482c040d02909b32a07a426401aa80c3502985312403013040aa1c9005000ec5a862a0d03402401181cc2c4990050d260c240b016a1c98a900901c2c340484024016a02a618c4a8c00d0192987730d26053040183c301cc0040c60e40023044240b070f032808c090041c0c3900830030c2a0124401ecc08c0c41c99007310e3003268024020c6a28c5ccc00c060100a990981cb02050955070b401c2438084900146240140a66a14340ca9019298680030d09010f18482024043c5080f010d10581c9020043c60809010f103c92001c043468012050f2408020c203004241c3e900e0088a240f800501182406000c3458024050802aa0c1cc65491182408c2100e02a8b2405800801aa18203c0c344160908030d1420240c3440e0d3044248002030f260034c0481420082c82a0230240b090d120180283408c04a00140c70f8005030d160015a80c345168005030d14245a00140c3460e24090380010f1d2a00341420082c74a2a9546090224800d012816003ec40c5090e4408800f0b0721cc2600201c303479580070b0908020c203a003c2422181c70c09070811cc0030241c2060d0b09070815cc00082c241c20709240c0e80a6071c24582e00340a987314a2a0980300b2408020c2c3a001e99a85080e030d10c4a8003cc00c04399091280057110c4243c08c04a0014800070571102438c00800481472a09020e8064051c240838019014608000b710e14c4a800c0 else 0xb501030ed4d5900c40590200c142482404090520079035031c0a40142c1c800c7050e6403102438081c82401470e09200511900c208c4030c003817100c50e03c4401038140d00405030980010d0b1c2600000c04342c700050ec40316001c37100c50b0c0d038014243f10200c5550fc4031058140c307010d031008302c340c503090d640b140201900c4000212800b1400260049902c60b0c02a40316900c30082c5070ba4031031900c084120264031030340c0840080640710002e000840d0c010302141c0c3698385020764a60e145a000d92983860e80021605011834320091a81460e80400d6405183cc1900c440304424050e031cc4c0320091a8147311607300c40800e640529541424c1005800d09010f160024043c40e072408010f183c24160040f09050d80143c9038160050f05a40e8014243c9038160060e05800d10902038160053109952430050e8020249020143a0068009030d10380020240c3460d442403090e801cc00c243439920070d0905801024343c16005010f058010243a003420509081605801490042416003c695020d640e09801c20241600416081709801420382600408090e80102420160040b09070810582420160050f24050e80145834145e005319530240e09801c243c3816005020764a60f14580)))))
def g63H8 (j : Nat) : Nat := (if j<5 then (if j<2 then (if j<1 then 0x340000119700007af100000000000000000000634b000000000000312c00000000031980000000434821df00002ab4000000000000000000000000000000000000000039d9f2343802215361420000205e0000000000000000000000006b3c000079110000000000003167000000007a4e10958aad7a5d6b1e80002b4500000000000000000000712d0000000000000000000000114aa700002b8600000000000042068000000060160000000038b5000049abf1a28000000001d419cc535d0000125b52aad802e100000042035324800000000000511a80000000000022390000000000000000000000000000000000000000000000000000000f0000426700000000000000006b19609600001a15a23669e300000000134e800000007251c9931ac8f0ff000000007a3b6911da7b8000000000000000000000007245529700001ac000001336800000000000498638948000000079f6c9430000000000000000000042b5121600000000415c02590058800000000000000000000000000048df70f3d98e800000000000000000000000485c000000000000000003100b82800058918000000019db68ff800000000000603f000000000000000000000000682a0000000000000000535880000000000000000000000000005a0f800000000000000000000000000001fa8000000000000000000000000000000000001b50b94bd8f2887c800000005165225000006a6580000000000000000000000000000000000040fa800018220000000079ff800008e3eb3d9949800000000000236600000000000000000000000000004004ab1700000000000000000000395db2b7f9380000000000000000000000000000000000003919800029cf78cbd2c3800000006041c36d080d800031ac00000000429f8056000000003ae2208780001a7e80000000000000007918800000006b4cd985000069dd4367800023650000018839c80000736e0000000000000000000069e180001ade80000000000070b6e027800000000000000051ba0000000029a60000000000000000000000004a8041510000000048ef000000e400000000030400000000781d11b130cd000011a00401100210000301502380080846300020088e01046303029104a808c0208004008040004300000104010042100c4218c240004400860080000844628021084020802108408004a5210010880100004004400802001c430082400400004671082400c401814108c65000e01002321400081800040009041094e118c4400040001c20840020421000001800010000010011844208c000006120003308000004300c020040010000008840042208c203048201c6000c02000011040008c61008e00140008862000e238c06208009000010420008400144600c6000440000021040110c00 else 0xcab2d01996aa60800000000000000061348000000040c00000000000000000627e0000705d2b4c000000007ab180005a1ba98cbab3e29f0000530a23710000000000000000000031678000116f000000000000000000000000532d0000000000000000000000005aa10000212fb3160b205357ca7480000000000000005236800000001a68800000000000000040e5800000000000000000001090299a000000003973800000000000000000000000000049f100000a95f1aa5af441fe000000000000629cca7c8ad2000000000000000028038000121921c00000000000000000000012ef3014189c80000000000038ec000011c218058000000000000000000011ee11fb71ce800038980000000053818000000000000000000000000000534580001257681c800000000000308ad828106198e080002255000000000000000000005016800000000000000000000000000000000000000041190000000039078000000000000000000000000000000000006361000000000000014c12ce0000000000000000000000000000000000005b2a8000000000000000000038a25b1b000069b6c11c5a900b4d800000000000000000005864f321c86a800000002266226f60c9000060ba00000000000000004a6000000000000051ad00000000000000000000000000001359800002750000000040f500000000000001642ae5137c000060893853b38800000000721a000009a30000000000007885000000000000000071a880004b56800000006b3f0000000030810000000000004aa6800000000000587c000031680000000000000000000000000000000000007184000000000000797aea85a86a000000000000000018a97808000020f600000000000000004b5df93d405780000000000000000000000000000000000000002233e88000007ab5800000005a4c00002a7400000000000000000000000000001a2280000000000000000000483c89330b23d831000000000000597812c332bc0000000000002343000001ea91a0989680000000000000000000710e0000000000000000000000000000000051946a59a9b292c4b9778000093bab0680004ac50000000000006039605a80000000000000007856800000000000000038c0800000000000287880000000000680000000000000000000600000000000000000000000000000000000000000004b8400005b1b8000000011b40000000000000000000000000000000021d800000000000041c300004020800000000000000000000000000000000b2a00004316800002db8000000049279aac8000000000007a1e0000000019578000000000003210a8ab80000000000000000000000018598000000029e7000000000156800000000000000000000000000051a400000000123c8000000068) else (if j<3 then 0x4aa20b49a2fc8000000071adf80d72ae00006aed000000000000108700000000383b232b59258000000000006146800000000000115580000000000011c180000000000000000000000000000a798000000000004129800011c280000000000000000000705b000000000000000000000000000000000000000068dc0000516480006864137d800000002807123880000000000030610000513db23161c7595292000000213aa8f100002811daf3800060d8800029a9000000000000723d000000000000000048e791ff511280000000000000000000000000000000000010d40000097a00004b5e00006237800062fc0000000039a7b8e1d1f9800000000000592cba850000000000000821000023320000589380000000000000000000000012ed800000000000000000005205b2d1000071bb821d00004b8560400000000000007a2b000000000000000018f8000000000afb00000000108c800000000000522779478a4e800000000000000000000000615f0000000078d3b99f636b29255261c171800069e600000000000000005874800000005a056adac2d180006b6d800000000000000000000000000000000000000000004b89c00a9901810700007202322d0000000000000000000000005292930778e2800000007b400000626b000000000000000062cf800000002089800058270000120a00000000419a80974ac9690d0000000059958000000000000000000009dc937a800060ccb3698000000071a48000000041ec8000506b800000000000000000001afb8000000000000000000041d0000058d18000133309e3c9e2da3df15a0b76800001741aa4995200000a73800000001a0d996e8000000000000000000000003833000002fa000059f5e9a50000000000000000000059fa000000000000000049d100006374a82680000148517e0000287bab55a0668000000000000a6810cc000000004257e0a2b29089b032e400003847d886000049966a73000049c5000000000000000000001951e03e8000000000000000000030360000000053528000000021f30000000000000000000000000000736f800000000000118d000019eb8000000000000000000000000000000002c101e400000000609eb0a98a52b8ebf2abd93f00000000000000007ab8000000000000000000001a67d0458000000050ed800000000000707e80000000000000003b4a000000000000000000000000000000000000420d0000000000000000000059e030d272fe98b900000000000069370adf904a31ed800000004037409da3782b3558c5000051bd80000000716b81a6f3468000000000005ac8000000000000000000001b3fd18f0000000000001a5380005a35625da90b800000000000629600005360000000000000000000006b2f99 else (if j<4 then 0x52ec000000007b580000000000000000000000000000000000000000103800005169800060f46ac2000000000000000000000000000000000000488321b5e10100000000000000007313200ea14480000000000000000b0c0000586c81c08000000000006378800000005af780000000000032b00000000061f20000582c00000000000000006a98034d000032a380000000000050760104000021460000501a0000000000000a198000000000000a1f105900001170394e2a4a887f000000004a098000395d00001b540000135c000000007adc01d080006076800059cb8000000000000b590000008200004b1c80004312496600007aad8000035e800000001831f0be0000000029b70000000000002331000000000832f37a00005b2c800022f2000000000000000000000000000000000000000000000000305a000000000000493b0000000000003222000000000000004d00000000000000000000000029d3000000000000000000000000000000000000000000000000000071868301b191800000002334983a0000000029cf8000000000000ac180002276b9ab0000000078ce800000000000000000000000000061c100000000484e80000000000000000000000000000000504f00000000000043098000000000000000000000000000000000000000000000000000000021b8dac580000000708f80000000700900002058692a01e5e808800000000000000070dcd9b80000000042720000000000000000000000000000312480000000000022d38000000000000000000000000aea00000000000052a95813121caa4cd9b3800000000000000060420000000000000000000000ea4375000042775abc80000000000079a1800079202a250000399e00000a76000000000afd800000002adf00000000000000006a7c000000000000000000005b7f0000000031912b8200000000000000001b14000000000000000000000000000000000000437228ef80002213800021168000416c83388000000000002a209060800000006a55a95be92f5b4ae89400000000792d800000000000480c800011fceb011305000030858000000002d2c0dd000000000000390a000000000000011380004afd2a69c1f00000589172a611f080000000000000003981800000000000000061e93148bae70000000040622b30733e1b3a70b24288800000000000000009390000000000000000000040ce000048d70000093cc02a8000000000000000000000000000000000000000000000003a9aa8b4b8030b69782e800000000000000000af80000000000000000000232858b81a4680000000108f000000000000000000000000000000000000000000002b39800072f9000063708000385700003b6800005aee800000000000000000 else 0x318000000000000000000000000000000000000000000000007b4080000000000000002a5a8b7ea96d2a2e31542b66800000000000000000000141800061260000000000000000000000000000000022231a51081e00000000000000000000000000006b7f800000000000000000000000000042400000000000000000033b397200000000000000000000000000000a6caa08437b80006a43000000000000000000006910000000001133918a937c80002a399a8f80000000000000000000000000000000000079de0000583500000000000019bc0000000000000000000000000000000000000000595e8000000000000000086fd2f800000000000000000000000000000000000063765a2980000000000000000000623f800052d50000000000000000000000000000000000000000706d000002e00000000000000000421b08628000000040a800000000530bb89f000000000a840000787158cd80000000000000000000000000000000525480005a6a000000000000786629b4f0da00000000000000000000000000006150308d00000000000000000000000000000000000078720a0b00bd8000429d000008b58000000000000000000000005b6a012a800008ae000000000000000011890000000000000000000028c3000000005aa1b921800000000000000000000ab7193980000000000052a50000000079afb1400000000078a3611b430d000000000000000072530000000000000000000000000000000000000000000050c280000000000011d4800078a50000000000000000000000000000000000000000000010040000000000000000000030b70000000078ac00dd800072e97105000000000000000000003867a11f800031980000000040f080001175bb08403f80000000000000000000000000000000000000000000000000000000310efb1f80000000000000000000000000000000000000000000000000002acb800000002a8780a6c10c9241e8a383870000000000000000000019b50000000000000a6e80000000000048f3029b0000000058a40000000000000000000000000000000042cc000000007042d95ac052000000000000297c0000497480000000000000004065000062540000000059243a5a7b235007800000007b7e0000000000000000000000007a010000000059fdb9c5800010b421c68000000000004b1adaa02379800000000000328600006af61a0e80000000000061fc000000002809800079cb03620000000000000000000048f4da3e6a44800028aa00003143c0ac80004132aae842d080000000000000002a9a0000000000002a56b82f000000000000000000006a1800000000000062bd8000000000003973000000000000684939353a6a80004a7f8165c2291a090913000000000000000000))) else (if j<8 then (if j<6 then 0x75fa69781fc96289148000000000000000432d929880002ab60000633932e1800000005aff00000000609ac334000000000000000022f1f0a1800000002039c9a9c9bd7a582b8a0a9121b6000071600b6a80002aeb80000000000000004825c9598000400b885e800000000000321280000000428b8000000000006a2120c7e8e362b24b65e0e9800050779b8b0000213880000000783262d7000000000000000000000000507000000000000000000000000000000000000008838000000000000000000000000000790b00000000534880000000000000001884cb57000000007120800000002a2d80006a38797080000000000000000000000000000000689b0a44000000003b1a0000000022ce8000000000004136800059d5484ada8a00000000738341e9a834800000004224915e51555a1a8000000000007095234b80000000289bf0677abb6337d9d5e2d400000000000050ee00000000000000000000000000000000000000004b868000000000000000000000006afe00001063b9da0000536c09de80000000000000000000000000000000000000005122800000000000026d00004109800070e948ba800000000000702f800000000000000018f5800050db92f522e090c488728000000000007b268000000000000000000050063a96b966b2d98000000000000000000000000000000000000ac72aac49ae80004a49000000000000000031c40000000000000000000059580000284c0000000010d500000000789c32780000000021cc8000000021e8e07b0000222e8000000000000000082b800000000000000059378941000028c58000000000000000000000000000000000001a2f800028a000000000607aa87800000000000000000000504ba9f180001aae902e02ea800000000000000000000000000000000000000000003a460a7179d6000000000000300e40158000190600006a2c000048120893000072d4e92b8000000059c38000000061b18000000000005a92724780000000719c180100000000000000007a04000000004377eb5a80000000623280000000000000000000000071300000282b00000000000000000000599ee80a000000004aa580006102118f80000000000000000000000000007ab080000000000000001304ca3b80000000000071f8800000000000000000000000399780000000087d800000000000000000000000000000000000000063500000000078bd0000000041cd80000000095380000000000000006b150b270000722a4a1de9f800000000000061bc80000000327a800000000000000000002a6fa2178000000000005380000000005ac28000000000000000000000000000000000000000000000000000000000000000231880000000336ed35380000000491200000000000000001b else (if j<7 then 0x58f6800000000000222b80005ae68000000030d0528180000000000000000000000000003226000000000000000000001019d23000000000131d00004a04f27f000000000000000000000000424b8000303de9948a258000000000000000000021e08000000000000000000000000af28000125b8000000000005acd800000001a88000000001a31800050f200000000000000000000632900007ad8800031bee344c13c12ba9018000030b1000000000000232b8000000000000000000000000000000000000000000000007a200000000000000a15000000005998800000000000000048fb80000000000000000000799d0000000000000000537d00000000000000007817f9d8800000000000000000000000000008150000492100000000033d0000000022eb21178000484e28cabb5f8000000000003a8c3a4d8000000000000000000000000000424f935f0aa3290dcacb0264000000000000409f80000000000052bfdb5bc1ef394d800000000000314f800000000000000000000000117d000000000000399c8000000000000000000020bb00006b0c8000000000000000000000000000193e800000000000000000000000787500000000000000000000005b800000000000000000002ae580000000000000000122319380000000000062028000000000000000000040d99906800029838000188e00000000000060ad8000000000000000095c800000f07ad848d28000000011d919f28000691ba0d312ef80000000000079ce00004b60c145f14b000052ec800050e00000000000000000000000000000000078be800040828000000070484294000022d590b3000000000000000008fb713200000000000050a4ba8a800061f60000295fe092f2aa00000000000000005a278000000000000000000000000000000062ab3a8b0000000000000000000000000000000000007b6c800059b970f700003add000000003825000000004add80004b4e000000000000000000006306015b0000000000000000000000000000000001ee8000000000000000000070536844e1db80000000334700000000000000000000000000000000316900000000000049daf12b535a09713a7010c180006b4679508000000000000000000000000000000000000000000050e1000041c4e0d4800028dfdacd18f1ca891b3380000b000000207362078000000000000000000000004241000000000000000000000000000000000000000000000000000000004875800000003123000000000a9c0000000000000000000000004140c0fd997900000000000000007038800000004a8300000000000000006a5200000000000000006a9300000000000000000000405480d9000000000000000061928000000000000000000008f88000000000005a else 0xed0162000038108000000000003b440000607a00000000000000000000000072dc8000000000000142800000000000232f73078000000000000000000000000000000000540000000000007a2380005069000079fee30d8000285c92da00000000693093731a9e800008fe00000216800071362aaf80004013800000000000015480000000000000000000000012a8000000000000330e000068c80000000000000000081a80007a8d284b000000000000000000006a0f0000000000004a28414a9b63426e42e291b7800071d200007b35e04faabd000000007a7d00000000797880000000226158686869b18c00000000000000000000000000003823d826106da190800000003230800000000000521ee0c8800062e88000202400000000000031e10000000000007a955acf00000000000000000000681932e3800059a720cb1961e0c6000068e2000009632976800000003843908a62b1624d000000000000000041a3ca2a800000001944000000003a3a80000000103d506880000000199200000000230f80000172800002e100000000000000004b3a81d772f88000731e00000000000000000000000000000000494f1873e83b800042a7b10c113e0000425c5299ea70c8a7c11800000000000000000000000000000000000000000000000000000000000058e8e08eb8528000000029dc000000005379000010c6800000000000000000003a8f000000000000000000000000000000000000000000000000338a90d10000000010ee800000000000000000000000000000006332cb758000732c3ae300001022800038248000000000007a5f000000000000000000000000000000000000724f000000000000000069a8000000000000000000000000316f80000000000002ca800000000000000000000aa8800072ee00001353000000006af5830e800048ca028dd9310000236bb9c9a2f9800000005a4280000000722f00006221a0a880004b84ab3080000000000000000b73800000000000437b000000005ac400000000000072875a5fd8bc305f000010308000000000000000326bc18b8000228e000010c400000000000000000000000050b9dae9800000000000000000000000530300000000000000005a9b80000000417c8934116a8000000002c7aa34a0c38000000010fa0000401c00006077000000000000000060af00000000000000000000000021e7800000000000000000006b838000000000001a110000000000001b26000049e480000000631c000000005385b06f0000000039b222d3000079c79046800000000000000059d780000000597f000062170000000000000000000000000000000000003a8c8000285da9c8800000000000000000004927293180000000000000001126d1570000000000007ad6000078ab00)) else (if j<9 then 0x2036800061238af4800000001b71818889c600007108912e800000000000000000005b8900000000000000000000487d000000000314fb49520ce9ec180c1879000070500000000000000000000000000000000000000000703a828e800000000000000000000000000000000000000000000000000000000000000000000000338b800000006b0a8000000000000000000000000000202180000000000000bb800000000000000042f3519b80006851000000000000000000005207608800000000000000000000000000000000000000002048800000000000000000000000000078fd1b0b0000017500000000498a71e680000000000000000000000022be00002ae628a08000000000000000000000006a323897f18d80000000395900003029889e02d6b0daf8b880000000000000000000191a00004b36711dfa6c29a59a268000000000000250800000000000799d8000000000000000000000003b5c800000007b5100000000314d3b0f0000000000001a8280001b6400000000000000006030094c812900000000000000000114000030b0604d8000000000000000000033220000000000000000604c8000013580000000000000005ae780004af0800000000000511c80000000000000000354800078ec8000000000007a188084000000000000000000000000000063707981086e800000000000000000000000000000004899800000000000000000000000000038e680000000000060a58000000000000000000049bb00005b88800000000000000000004a80a9c942b9800009038000000000000000000000000000523a000020018000000000000000000000000000086b000000000000000000000000702d80000000000000000000308b601f00000000498700000000000032af0000000000000000000000000000000000000000000000002960800000000000000062b280000000000000000000000000000000000000000000000000000000000050b1a91700001310fac6000000002818800000000000711600000000000051f772c080000adb32b94b1d80004099000000004a120000000000003a0e0000000031aa800031bf00000000000000000000420b8000510800000b520000000000000000000000000000329e58fe80002b6f000058a700000000294e824380000000000070518000000000005b80c8e658288000000000004903000000003a3f00000000000080005aba20100000000008b080000000000058d5b91f000008ed491d00000000123c0000000002778000000000001a66800008db41f90000000030c75a140000000000000000000000000000685f91df80001aa998f78000697f80005a5880000000000041ea00000000014900000000000000001110800000000000000052e4ea6200007a334b05b9 else (if j<10 then 0x306e0000231f00000000000000000000007f8000001d8000624201471203a85580000000000000000000136280000000000000000000000000000000313a0000512880000000000070d800000a45e029000000000000701b0000000000000000000000000000000000000325a293800000004050f18e00000000000000002b12e1f50000310fe2130000017b8000000000000000000000007263800001ae09803228c1f380003a628000000000005b64fa4800004b27800000000b55000009808000000000003904800048bf2b438000615660f900000000280500004187800030ae891500000000091e7199800000000000000038b2800000000000000001e80000000000000000624a000000001a718000000000000000000000000000000000000000000000002a0a80000000000000000000700f8000000041688000000000000000502000000000000000000000000071ac80006b670000000000004b4200000000000000000000000000000311800000000000197d800070d60000227b0000000000000000000000006ab8800000000000000048e4e1d280000000000000002208fa1c2a868000224b4ad91b42b145538100000000000000000000000000000000000000000000693fc8798000000019af196d8000000000000000000000000acc80003043692e088c000062b4da631a650000000000000000000038a6000010e760c239ba8000000000007b22800000000000598b23418000596a00005086b80b00004afa800000006240ea790000121480000000383c000012c98000000061ca302d125c80004b1780000000030900000000000000000000000028fc710910740000099fc264e163a8d7800000000000000048cf8000000038718000000070f9f82c8000000000000000000060e5184091824979800000000000000000000000722400000000000000000000732e0000321f981b8000000000000000000000000000000022372247699b0000000000000000000041fd029d800061e25189800000006a9780000000000001d3cb20800070aa80001a8178eb78b780006abe8000000000000000000000000000000000000000000000000000000069bfb315ab24000000000000633b8000297eb9a2704700006b0880000000020180000000000061950000000000000000000000000000000000000b138000521028bc82ffdac68000000000000000000000000000238c0000000000000000000050ea888880000000000000000000000000003a8480000000000033210000000000000000000000000000000000000000000000fc800061e5689880000000000000000000000000007af772948000000021f4b0b3800070358000023ec368903e387e0000000000000000237700002090800000000000509a0000000072a0800000 else 0x6206310f11b3000052f0000079b9e01700000000000000000000708de1008000689d0000000000000000000038c100000000000000004814e8d0800000000000000000006b72800000000000000000005185a25e80006a78800000000000000000000000000000002161000011f7a2de000052bf000000000000000059efd8498000000039be33298000000000004177000000000000000011900000000000000000000038c980002ab6c2a4000000001b4f80000000034f000000005302f8de0000000000000000296b00000000000000000000000000000000729180000000000029dd80000000000000000000286c000000000000000000003a72f080d1a1000000004b0269fb800002ca000000004235800042d78000000000000000010580000000000000000000000000000000000000000000000000550000000000000000000000001a5600000000508191eb000000000000000010708000132500000000000059d6e3618000000000000065cab34b74000022f6898318bf800000000000711e80000000000000000000000000000351f3038000296e0000000062bb800000007115bb28f0b66a820000000000000000000000001976734100000000216c000000000000389200004b38000000000000292868452a488000000000000000000000001211800000000000000020378000510280000000000000002b3e8000000048e8000000000000000000000000000000000000000000000000000000000000697b331800004a5e08cf00000000220c000000006289800000006b63f3370000702300000000000000001b1178a100006249800041b08000000000000000735b000000000000000000004a995b56000000000000122c8000000000000000000000000000000000005184800059f40000000000000000000000000000000000001b2ef199000000000000000000000000000038600000000000007a6d800000000000195880000000394a00000000000028410000000000000982800061cd0000000000000846000000000000000000000000027a5a00bb3c800043008000000000000000000000003012b0de981e80000000000000003863000000000000000069d180000000000000000000388beb87ba838000000000007b47c83380000000000000000000000000000000000000000000000000000000000010ad0000590a8000000000000000000050d6baa28000000000002a7d80000000000000000000384400))))
def g63D9 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0xca10ff4ca10ff0ca10ff54210ffd0210ff50210ffcc210ff4c210ffc8210ff48210ff95110ff55110ff94d10ff54d10ffd0d10ff90d10ff50d10ff10d10ff94910ff54910ffd0910ff90910ff50910ff10910ffcc910ff8c910ff4c910ff0c910ff59410ff99010ff59010ff95010ff55010ff98c10ff58c10ff94c10ff54c10ffd0c10ff90c10ff50c10ff10c10ff98810ff58810ff94810ff54810ffd0810ff90810ff50810ff10810ffcc810ff8c810ff4c810ff0c810ff94410ff90410ff10410ff8c410ff0c410ff88410ff08410ff54010ffd0010ff50010ffcc010ff4c010ffc8010ff48010bf58e54bf98654bf98254bf58254bf98653bf98253bf58253bf18553bfd8153bf18153bf58b43bf98743bf98343bf58343bf58a43bf98643bf98243bf58243bfd8943bf18543bfd8143bf18143bf58843bf98443bf98043bf58043bf58e52bf98652bf98252bf58252bfd8d52bf18552bfd8152bf18152bf58f42ef50f42bf98742bf98342bf58342bf58e42bf98642bf98242bf58242bfd8d42efd0d42bf18542bfd8142bf18142bf58c42bf98442bf98042bf58042bf98732bf98332bf58332bf58e32bf98632bf98232bf58232dfd9532df19532bf18532bfd8132bf18132bf98432bf98032bf58032bf58e51bf98251bf58251bfd8d51bfd8151bf18151bf58f41bf58b41bf98341bf58341bf58e41ef10e41bf58a41efd0a41bf98241bf58241bfd8d41bfd8941bfd8141bf18141bf58c41ef90c41bf58841ef50841bf98041bf58041bf58b31bf98331bf58331bf58a31bf98231bf58231bfd8931bfd8131bf18131bf58831bf98431bf98031bf58031bf58f21bf98321bf58321bfd8e21bf58e21bf98221bf58221bfd8d21bfd8121bf18121bf58c21bf98421bf98021bf58021bf58e50bf98650bfd8d50bf18550bf58f40bf58b40ef50b40bf98740bf58e40bf58a40bf98640ef10640efd0240bfd8d40bfd8940efd0940bf18540bf58c40bf58840bf98440ef90440ef50040bf58b30bf98730bf58e30bf58a30bf98630f78c630f70c630f7cc230bfd8930bf18530f78c130bf58830bf98430f78c430bf98030f74c030bf58f20bf98720df99620df59620bfd8e20bf58e20bf58a20bf98620fb88620fb08620fbc8220bfd8d20bf58d20bf18520fb88120bf58c20bf98420fb88420bf98020fb48020bfd8f10bf58f10bfd8b10bf58b10bf58e10bf58a10bf98210fdc4210bfd8d10bfd8910df99410df59410bfd8c10bf58c10bfd8810bf58810bf98410fdc4010fd440109f59643e7d0e43ebd0a429fd95429fd95329f59432af99032af59032edd06419f59731f5cc631afd9131af19131af99321af593219fd9521f6cc2309f594309f59620af99020af590209fd9510afd9110af19110b7d8d10b718d10bbd8910bb189109f59410 else 0x1ff8c621ff0c621ffd8221ff98221ff58221ff18221ffd0d21ff90d21ff50d21ff10d21ffd0921ff50921ffcc921ff4c921ffd0c21ff90c21ff50c21ff10c21ff90421ff10421ff8c421ff0c421ff90e50ff50e50ff90650ff8c650ff0c650ff90d50ff50d50ff90550ff50550ffcc550ff8c550ff4c550ff0c550ffccb40ff8cb40ff4cb40ff0cb40ffcc740ff8c740ff4c740ff0c740ffc8740ff88740ff48740ff08740ff94e40ff54e40ff94a40ff54a40ffcca40ff8ca40ff4ca40ff0ca40ff94640ff8c640ff0c640ff88640ff08640ff54240ff94d40ff54d40ff94940ff54940ffcc940ff8c940ff4c940ff0c940ff94540ff54540ffcc540ff8c540ff4c540ff0c540ffc8540ff88540ff48540ff08540ff94140ffcc840ff8c840ff4c840ff0c840ff8c440ff0c440ff88440ff08440ff95330ff55330ff94b30ff54b30ffd0b30ff90b30ff50b30ff10b30ff94730ff54730ffd0730ff90730ff50730ff10730ffc8730ff88730ff48730ff08730ff94330ff90330ff10330ff59630ff99230ff59230ff95230ff55230ff98a30ff58a30ff94a30ff54a30ffd0a30ff90a30ff50a30ff10a30ff94630ff90630ff10630ff88630ff08630ff54230ffd0230ff50230ffd9530ffd9130ff19130ff95130ff55130ffd8930ff18930ff94930ff54930ffd0930ff90930ff50930ff10930ffd8530ff18530ff94530ff54530ffd0530ff90530ff50530ff10530ffc8530ff88530ff48530ff08530ff94130ff90130ff10130ff95030ff55030ff94830ff54830ffd0830ff90830ff50830ff10830ff94430ff90430ff10430ff88430ff08430ff54030ffd0030ff50030ffd0f20ff90f20ff50f20ff10f20ffd0720ff90720ff50720ff10720ffcc720ff8c720ff4c720ff0c720ff90320ff10320ff8c320ff0c320ff99220ff59220ff98e20ff58e20ffd0e20ff90e20ff50e20ff10e20ffd0a20ff50a20ffcca20ff4ca20ff90620ff10620ff8c620ff0c620ff88620ffd0220ff50220ffcc220ff4c220ffd9120ff19120ffd8d20ff18d20ffd0d20ff90d20ff50d20ff10d20ffd0920ff50920ffcc920ff4c920ffd8520ff18520ffd0520ff90520ff50520ff10520ffcc520ff8c520ff4c520ff0c520ff88520ff48520ff90120ff10120ff8c120ff0c120ff88120ffd0c20ff90c20ff50c20ff10c20ff90420ff10420ff8c420ff0c420ffd0020ff50020ffcc020ff4c020ff95310ff55310ff94f10ff54f10ffd0f10ff90f10ff50f10ff10f10ff94b10ff54b10ffd0b10ff90b10ff50b10ff10b10ffccb10ff8cb10ff4cb10ff0cb10ff94710ff90710ff10710ff8c710ff0c710ff88710ff08710ff95210ff55210ff94e10ff54e10ffd0e10ff90e10ff50e10ff10e10ff94a10ff54a10ffd0a10ff90a10ff50a10ff10a10ffcca10ff8) else (if j<3 then 0x6ba4667461445a54559451b44dd44ad445a440743ad4376432a42f342a74269420f41c34170411d40c34069400f3fca3f7e3f393eed3e933e323ddf3da13d6a3d2c3ce03c8d3c483c033bb73b803b343aef3a8e3a3b39da3995394238fd38aa3865381937cd377a371936b13657361935e235ab3558352134dc3497344433f13390333d32d532893252321b31c13167310630b33059300d2fb32f522ed52e742e282dea2da52d442cf12c892c3d2bf82bba2b7c2b292ad62a832a302a07208b0dfe203229c91d1429992954291d28ed28b62878284f281827d327952765272726e2269d265f262825f125c1259f256f253124ec11c724b52477242b23ed11c723b623862341231122da22b12273224a221321d521a52160212220eb20c2208b206220321fed1fb61f781f411efc1ecc1e951e731e431df71db21d741d3d1d141cdd1c9f1c681c1c1bd714b611c71b991b5b0dfe1b391afb1ad21a861a560fb51a1119d3198019570fb5191218e21896185f0dfe182117d50b3417ac1760172916d616831653161c15d015840b341546150814d814b61471142513e713a2135d133b130412c6127a0773123c11f711c71190114b111410d610a6106f102a0fe50fb50f9a0f780f410ef50ecc0e950e5e0e270dfe0ddc0dba0d750d3e0d000cc20c8b0c6201460c400bfb0bbd0b9b0b640b340b120adb035d0aa40a660a360a1409d609910953091508ec08d808bd0878083a07fc07da07a307730758072106ff06c1044e067c063005e4059805610319051504c204a00485044e040903c4037f035d033b03190278030502f102dd02c202ae02930278025d023b021901e901c0019e017c01610146012b0000011000f5001400cc00aa00810058003600140000ff90e52ff50e52ff90d52ff50d52ffd0b32ff50b32ffd9132ff19132ffd0932ff50932ffd8532ff18532ffd8132ff18132ff90e51ff50e51ff90d51ff50d51ffccb41ff8cb41ff4cb41ff0cb41ff94e41ff54e41ff94a41ff54a41ffcca41ff8ca41ff4ca41ff0ca41ff94641ff94d41ff54d41ff94941ff54941ffcc941ff8c941ff4c941ff0c941ffcc841ff8c841ff4c841ff0c841ff95331ff55331ff94b31ff54b31ffd0b31ff90b31ff50b31ff10b31ff59631ff99231ff59231ff95231ff55231ff98a31ff58a31ff94a31ff54a31ffd0a31ff90a31ff50a31ff10a31ff94631ff90631ff10631ff98231ff58231ff95131ff55131ff94931ff54931ffd0931ff90931ff50931ff10931ff95031ff55031ff94831ff54831ffd0831ff90831ff50831ff10831ff94431ff90431ff10431ffd0f21ff90f21ff50f21ff10f21ffd9221ff99221ff59221ff19221ffd8e21ff98e21ff58e21ff18e21ffd0e21ff90e21ff50e21ff10e21ffd0a21ff50a21ffcca21ff4ca21ff90621ff1062 else 0x8c4092a1030a281c2902088a201399401188041838010514080c0100c3911440206003080c003224020a041800e14a0e0020414003102c0ca104480414001260e50922508040c085260e00a284820a0c545830040a2228a9009cc3000420a224020a0dcc00e2820b0dcca15060081444510081b99528001082c3335400466980064020a0c2c1801c514081b98b0600812448040c085260e009225080414093000e48e281400818705002141c14008105042830410305448060c8860888a0c191081830010506548800c2730040a89ccad1200020c56890002852a2800610a80081842a00307cc8800c8800c18a001830010307cca1500105285400a139942a4000bcca1522005e650a8010a1500184001829c2c9bf59bc59b9c9b5e9b199af09ab29a6d9a2199e399ac9967992298f298ad987d9846981d97ed97af9771973a96fc96c5968e9657961295cd958f9566952f94f194c194989468942a93d793a09369933292df929a9263923a920a91da91a3916c912e90f790ce9097906e903090008fd08fa78f698f328ee68eaf8e558e1e8de08d868d2c8cf58cbe8c798c508c198be98ba48b748b288aea8aac8a7c8a3e8a0089c2898b8946890f88d8888c8855881e87e087a9876b871f86f686d4868f8643860c85ea85b3857c8545851c84e584a0845b842483df838c835582ed82af827f8256821881e881aa81738143810c80d58097806780227fdd7f9f7f457f077eb47e5a7e007db47d7d7d3f7d167ced7cc47c8d7c487c187bf67bcd7b887b5f7b287af17ac17a757a3e7a2379d779a07962791d78e678bd7871783a77fc77c5778e7750770b76bf767a765f761a75ea75ac757c755a752374d774a07477743973ed73a1736a733a731872e1728e7250720b71d47188715170fe70dc70a5706770146fcf6f986f764e4c6f3f6f086edf6ea86e786e416e116dcc6d9c6d6c6d4a6d286ce36cb36c7c6c3e6c0e6be56ba06b7e6b556b3a6b186aef6ac66a7a6a436a1a69ea69a56960690d68cf68756830680e67d067996754671d66fb66cb668d6664663465fd65bf658f6558652164ea64c16475643e63e463ad63766338630162df62af625c621761c4618d612c60d960786056602d60045fbf5f885f435efe5eb25e6d5e1a5dd55dac5d6e55a25d375cf95cd75cb55c855c4e5c105bbd5b945b565b0a5ada5a875a4259ef59b859735951591a58e3589e587554c65853583157ec5799575b571656d15685564755f455bd55a2554f551f54e854c654a4548254595430540053d0538b534d530152ca5285524751fb51c45178513a50fc50da50955050500b4fd44f734f274ee94eb94e904e674e4c4e004dd04da74d624d164cd14c8c4c554c174bd94ba24b644b2d4af64ac64a814a514a0c49c0496d491a48c04882482f47ea4797475946f84)) else (if j<6 then (if j<5 then 0x22880d4480a002800c16890282871450300081c88c0648a280031108341901a511080c00c280062210b032840a2818004a24038c268940019aca20101120034a201028228414081884a040070c500260e4450e500061e4450c1888a002000c1489414314080298194403104451400402080e1892200804945030e5021600065100c453225001009284160c511a600804945031050200051880a1c886080858a1831128402001e30512448048c2800c440100918a0a1ca00084030a44a0020201040c41120103001488020082140c38a280014a8c1081044304160850c288940041aca8c109222801095182142088a212a30400394002880614894004040a0c3912028300148802028a06188140010506223459228206e6445801c004141888e165082810500064030e54514080041004189082a8900c0061410010045030e281862025114185872031114500046bce8908c5110010551203a3142488a09ce8908c0081450004104430e282110c005140020e225030e5020a00047900c4111a4024a0c0072228010094c68f2818aa65020194540100c4940418595004051044a101054100144052828008505000c2c20f20400aa1188a148940040506041060f29880aa9820a188802028305083ca12525062a2c200204022228a100c542070030b1c50284002940010302175480a2400405545311831128008044d5410a29880aa98202143912010305005051054a070828311000841438a0522005225000414403071634a2810506203400e44a84143800620146942caf3281010a2018380165d12038a0500304141a8f3200072018a000954526221ca284820a0c2ca830040a08283001c1489420514080ca8020188224020a0c0061c5030010a0008185558c1c81250a84140010624208144451520139c60041120105150c3841424a0414541128c0081238a460021114402738c00714500040754806204111450a9008001062888a2010700281881450201a6380100c491201250600304000651420187a6448041128a000c4860008594202870c44814000828a20006081410a188900c3ca001438a282c30402007102488a2008304003071244806941000d445000ca0514004001a514161080e445002008206281c614003040a285224034a280020e50302160080a1c31120981001439120185001688a080041c10280100040e50506220829210506225000d1ca0414189000a40808085100c1c00b205040dce89000395202c180147052800400105022018a071648a081a8f3205001044583002060829311001c714103732200622406801020a0c445830038a080019420187222880410500062198a0418380185020c0040e40206142c18020a04140831200148124451008001140c4111450804e718010543020e0050c0021c18007cc20a0008a12 else 0xe2189400901810ccd5550a594000c3015420b05258940090203042aaa61c5b12800581aa90290c598a280038caa055400a90d6250002075550520a0048385870300685625941c012031819831aa14b66383c4482ca00aa0f9b1610029ecca0e0490080aac4294c598d48515000a43128302815490010c4a85280070d105b1480ca0e0ac06802c7154918a020a079b10058288c4a0e48243a62c20018c471548500051d994003418180155082818180182aa103b32901201001553110500022a0060a344105039048205c01c018311e633145000210320241a5140431508030180daa90b1450007091840e80c479650024063408680159aa10633289030380046800aa84185000d4810182143a0261e614003458180152082598a2834140549aaa428a0d040e0000aa841244a0f48040078098694507a40c0c64000158311063304422141e903c06035355359941e0920180002b1105b3480c6815400410344030414a0f1ca0d02215054800828387a410041050034a223e224103580e28140174468f482c60e282091b1120f045130e004b30034203022830e1050406045061c20766007a402185056220a2200801141828d10491001d204102c530624070f348b3000840c143a0241a5910440608022a0301a39255343848c205001cc4792cc02406286815418b082c00d063c08a0c58412006a4080c106149870f2c00d16045060a90412cc68a050032a0a92a9450682080c5000c384154c7a40246007001828d2c8d3003c82406318310c1441b4d9c4223c8240e1a0301a16a9d4d9941e092010c002b110631480c0aa6698010c422606095001d88c4c05524003b1665000302202c05498b060440580a930ea882404980f36200916a92034cc79b00049400900b310a82c06298b289000160cc2aa803531650024089838b1ec188e80a8d145003304986401a9189644a002028126aa31831550121c500260f1878e80c5514c552416313001d8aa04939a6003b1280120310059aa0b01318c4a24000d98802a82c04c63128012040c0c7821c9a02a3588a280058110160244c5b16650506015412a8099218c4a00040c40580a93154ca0048195010f006a662653545002406304306216026348d366a8a108890355001f9b1609a0234d9aa280120202202c06298d62546a406059aa0098a623130114a9200218958c9818208015134e20b624482406a93301a00da6a8aa48c09301e6c40174ca1588c55240c24126e62001d458d394a920b1898014c4a2406cc0aa00989629819404155002188a029950548008a6092015498a0e0ac40174e22454998b028382802e8b1a6a920b1850726005b1a7112065408a261c00b28003101428a280020824443100024a225030c54a0400225101a18909280101a5030e28251201800c50300200858a1e8940c00790) else (if j<7 then 0x42d21844a020a208404c0c90c0c00b10651142c901480080e1230b140018f108a4062398b040099490303180058e50180162140e145800631416aa8830a90010284102c0c514305a4280c6003c202165018ecc010082050e16404101850e163000e90303282c7009040c065058e008086618b031c8080c5818a0079048105024c3819428010101520b1c8b32016a8014307021690c0040208141418e90788242c8001f99448249000a4082020333061458e400030a207202058006310174460a12380800690b224120b18a808300491481230a1214802000cb1e41203180058e1888721112031220b00042cd22cc8240713988042c016465142a9018c12403001614d2800b0310603020070a1e30b000c5281440322ce02604485100e02a4c047280028806ce0260248a2814403230130124a0e003c2060701502285000a20582809809245994aa2800609001012c5140a201918098112280804c34514541044c3000120a8d034c300043d39408601a2980102930002214540010828126180008c3c206102870b1d98d040030e62308222aa822038004282c6163c4318c385620010b06187082188a0c2c089083800c2988b025000c19889082c18c14080461c5b31c086010cc400825891881818c1c404801658e880c614002c716300891c080318c4811c00608c410b071800e1ca0e880c600163b3283860104c630024504000828a400020a21100082883800f0a2c540041c9662800d0c1522a8d001162aa8054312400440a1c007c60b018872400f0a105068008392cea800a2920680083954c685001a0310e45367540052240340041cb04045078c9000ea80020e990880c6a4e61410b005910f4e300043532854302001c714001051050200144a600105129a4040028a29202281c5003c202281c622023732808666006900d1b9940449128007901c08390cc5140c006a48c3811452a9218907021c514003c2061cc43925000f0c282021c433295400a0a192020e50d2800305621c767548110a00a06041ca1a907828c50380239a412001460e508280800710a011424146001d21251205020878c0e0092a902061400a0e044941e0598600087225222406406890bcc00216694483620507cc582005150c479948c0011054314040038ccca060008528041001c282001c3231120524585940400a1a059860008666083000e28e1e1c2060b0150b2598a1a082050d0188c285550414004802c612387870816031551896228581080060ec4104160d5008c42a2a422031800590a810c02c63001d882082c1aa00148622820b020060ea880c02080051d544063000b198b32800181aaa82920c08610a828ccca0048055556214948180b028cc02a1a14a28003a40a2c8306354716cca00041463180386a42ca0004482d5602d8c01c90c281e305015588 else (if j<8 then 0x2238a8400a810e38205140078b1d98a0014206183481400284175460e2870008158c61e43315540040c304820e50a00101081450404204143800f09184820e49167540100c2c4820e51166008060420722401081000d21184b10e38e002c855041c70ccc0248c3410f5550c480851c02306aac438e38a801410355041c9665400a10192020e4802054406621c76654010221aa820e495041808914303801090b1c18a8400a810e2488721112032a1800b1a0841c548110dce3000441410141000e314480800814a0e2a90280042086650302001c62228700200aa872198614002021a38a5431255043111c1000a043c71c1030a000878ecc00a48181550e4530c4400d0e35366008900c0aa87247000e10305aaa8592cc0020a1aab11841114540022018284aa2c618380070b558aa8c4310a2c08a12103150030b6224705160c2020055546315440a0c6111240315002cc542428c02080156318a1a101c0151808f542050c2a0011840a083000116990160018a469c6000451c44683151808e46a900c00704142c90a105008c0460c0008810506000440a44281a640303002c914181801628506469808c04728340800ac438e10308140828c445558800805280c3943c20610281051e5000419129105890a4010006507081458a000c708141812202502206820818583143c2931030528080071c514040038b44484160c300052829438404150188c1c7041018540023081c10440149808e3840415013011c88e1a103a6800481c102880cc41c0184d5202818e63003a68850e041440a09013012530002190882c68c9404180248828c300011a201042070c0e008a2185810030614300011050008202b118391004020814180851850010105062c0470820316022911a2c0040e140904450010101b120146155480b14001b10e162140040a081588c1c2080c2808518200021441408208180008e4458d2048b09020c0442c50d2c2c9018800815188890a101000248a1a2c08400307121870110083800b10a04045074d1000f445142a2c0890c022052c501003041c0068180c438e00288181a0020640eaa0084408185400e0cb1c10305100604a044950e4130b000c7232800212882160e526003941a219860a08710195010a2b31a184512c04714504062c0462834784140870e504020c1408ccc55500102940404928344060414628cc0861a146280008510a0d0008414506090a1010002494041460002304024400a1c087283c10c020068520a06e614002199941a0010b2848c0218002a21492800b0110a0c1c0008a380020c503002c40e105800628a1890003148b32814401210150b28288021a02a163a4063000b143a40c0c00b18a100a200b3809819244a0510048404c0c9283879048105024d001965080510060241643314508d520315400 else 0x83418a8c046aa14404151808e1050d071808d54206042c51c3478a081a887208b3aa3430a081c092288240e0c51439a8f08403832088e6a3c8041418192459d56a405064808394352201f183b520451e691ac60e407a200735482c287204d1e651aa4411839024883141860d18880201828f08285921018a0c3068c280040a06a8c1c88e003438a002820c2018c2870020183d50640e00103051408410002051e2988c1c005083c30a02308001420f149808e0020515553011c00463543a60238a0018284aa0d88c24800140eab10e9a212001051412aa6024044c2878114005222820d1839114402050c346101400a0c2008c182801004522003a6aa046220029006c6a8c20502202c3d5800c688885800a44504100471438001aac438e1028c14213021c88e2a02204202aa870658e00103050356502248856600308043850ca8088142806618401185050018401187040c005021e38a00141061004766005040c0aa812088a0a00302103b324986831400404405831a38a202c18d1598020140d5542c80a04308542c60090803163460c4018b1a28020140b3aa981900080503553031c700209020aaa09303280100a06aa416391662800d2031555042d218001100b553031c89520181b31a2c82240589180451506006a4308891c4230b0428215000cc2890583200068e9048b060080d1c8b3001028a203c592145041e2c514140330c2018e28305002018c380240828126aa0c914002d5482c6662800d18a810baa90a22002051440403208800a0d9d54c0880a0c42a4c046220028367553012088a00141d54c04822380040755502208851618402023b314540110954101248800a0eaa6043910a019a61a047222530c04282150004a))))
def g63H9 (j : Nat) : Nat := (if j<5 then (if j<2 then (if j<1 then 0x971000000000b30979f080001836a0000000000000076a8214000000000000072c1800000000000000000000000ac000000007089c0000000053bb8000000000000041a8000289ba00000000000014b31e66400000000000000000a342e037400000000000000001ca8e00000000000000000000000000000000000000a2318000000000000938d00000000000000000000024bd2000000000000000000000a3419811c8c32652f00000000000000000000021b60000028a192d871837851fa4165024000008582e7c300002106c0000000000004a08400000000235f80000000121fa818a795cc40a86041d06db1acc0000000000005197400000000723e0000048ba0000935a410f44361c0ad000000000000000007332f968800000000618380002053c8703433cd9e4c000000009122800000000e843000040b6c000000000000000034012e0ec000000001c1e0472500000000283ae0000f04a8000000012322d449f1d940000671bf10b3998c0000c46400004804101380000c24518dbac062000040d000000c8520000b34b0000000000000c314c1f4407e2000000000000000000000700f0000107d40000301080000428600005245c98b400000000828f792ab869d82d70000682838ed103a5337cf202d893aa4ed941748cc24bbe47bed0ada97bc0001867a0000382680000c43321cfd82e80001e2b3a3ad4a2800001026a003900000000000000000000000000000000000000000000000304f79b8480c5c8006347f874c000000007324712380000038ee1a980000895e000000000000000000000000019dcfca8c000023f30200c0000000000000000000000000000000000000000000000683f74eacc0d1837400000000000000000584cc0000000001c4da1300000663d80cd800028afa40eab075800000001070070a248dcf0b74000013ad80000000122e3c04b8000001c20000100411060810c010204000104008200008b0001100441962c248108030c0002910870812cb0471080410c004d1002c80003411810c600078008200604038948300e2421012c21800c30050030870461820401c50450061430cb31b3c804620120128410504e34604118910319008304004004d0475800050402050c10010820810c00000c204000500000364e00300704008318704620600400814724008214010628f0c83031050004060420420421870400002c01850482010416033402803cb00c0032008ce00e0420c10c43c204268000d1000020071c921f0401010400831c308700300304048100100104000e0150410411cb1880450000c005b0401430411480400c00442810817420c000005200018000109b0440c80c060a0450820000441420480010870ca080a006802c91410410c20001c70c204108104004004300004228504a100002 else 0xa29000003108d02ef000070dd0865c0000a14fa1494000042bd444539fd800016864c40a00001850a000000000000000000000000048ce18507201c0000402fc0000450d0000306a40a5340a172aba2103c60d6809f1e280002cb04a1c2f33799c7143f32044e3e6c8516c7ef07cbd37200001427aa87853a2800000001470c0000000000000066c00000000000000000000000000000000000000000030e15886ef0822a2c9cf23c747f437800038228672662a991d3701c5608e000018ab80000000062999036180480000404c91e76c3680000000000001c6bb029800002211ec66645d9c030000000000832300006222c0001a27db04638cbd059a000000000000008b000000000000018a3a000052204042c000000007156f0b5800010796527160b880000c7ced150800000000000000000000000000000f1382063380aac585904880003067a411b00000000000000000b052800000000611f0000097c80000e39870d5106bc0a300000519a00001cb7d22f2000039588501e26460000000018f99001d242e00000c550000000000000000000000000000000000000000000605fc000000000000315fb48d2000000000000086628589036080002894800000000000000001818a0000000000001a8a8000018e6d8a000000000009ec40a5701c800000000041dfa6d7000000000000147211320621f7d084000000000824a8bc9e44b00003844a474c0000b35b0000000000000e3567067800000000004c0000043e0000000000000000000000a44100000000000000137c991ece780000c0a90000000000000934500000000000000000000000000c5cad21d6a151405220900000189b282dea6ea524a000000000000073aed20e4000185f6000000000000000000000000000001619af08c8000000002709e457f95a78b51e70e5217308c24825044600000000000000000b1ec59bac000060cb0000000014c088052000020f1fcbcc000081ce30250c50f84c6000008ead8d5a2674000000001c3c00000000000cb40000000000000000000010467000000000c8ece3b7000000000000000000000488ea50ea00001440791b40001038d000000000000000000000006fc83c2000030e070a9542b845fe0000283b80000c6ab000039a6c8378000022d7da0ce07100000932280000000047ea00004148b09200000000000000c79ca415834a800010316e57600000000000000000000000000000027945301404688d09472b41df91f1e49e986e7127e800000000e6c9b24a80000000000006127802d0ca0ac7320000000000001e3b80000611b2c66c64bc000028aa40001e5f500000000310c7a2f500006896f4a17e2e6521680003cc740000716ed1776074525d7736fd810e0913a89f12ed8000045e80000000000000000145b600003) else (if j<3 then 0xc7c0000a71202de000000001e53e00005186c113ce67e016f000018c2c000073980000000000000d15c60736c2fd65e3000018cf247880000934d714b80000e18f0000097dc0001c40c2009000000000e26771ad80002cb36416d000000001484327580000287fc0001416282cd00000ccbc0000000038b328a7382ee0000304e8000064efc2b1c12d1cdf6000030eaa0186c26200000000681c549960000e1ff80001cb2224f8111c800004f532861000029ae307fca6d253b021c9c00000000c0cc5091c00000000000000000000004e0a3e218b6644f6669d0000000028372000030610000000000000409000000000082100000715b400000000d19401e5cc90a00004067595868eaa0000000028fa000000000a0098000107ae000000007a2484eb20000000000000000000000000000000000000000000000189ea0000000070dc40000000000000000149b8000093a70000000000000000078d780613c6c800000000000000000f1868a188000000000000000000000000053628000003a8e4c4000048cc80001862b20df500800001a39600f200000000026200000000000001269f42f880000000005d1000000002c7ec0000000000001830c000014307090000000000f1b200003ccb20000d2d48000050e200000000387b6c14c00000000607dc00008410322d0111ec1da000043ef000000000c4fe00000000000000000815580003822600000000114100000a2990000000000000e7280000385650b0c0000303e0887c0000000060400000000000109507d98b2c000026dc0000402f88446000010dd198000001a7b600001142800016116411ff088a0b72000000000000000000000117f800020a9004ba000039e04ce20000000000000000014042b22de0562c358000041b000003c416000080a858a460e5f22ea000000001cc10000000004027c000060aa42aa88b81879e000000000000003036376000000001c05f04620000000004ff40000b3dd000000001a29c00000917800000000000051ea80000c7800000291200000869240e88000000008070f08a800000000000072f9982938f34000000000000000000000c1c2800038a640000e32208fd00001a2970000000000000a439000000000000000000000000038941a5310000515b800000000000070c7c0000a536835900003cfc04130000040948000000000000000020a6e04e700000000000000000f103000008e0c00000000580b8000000000015800030f6006cf0000104bec247e84b23d5800000000488f813299b40c4a60000e1233996d462c07ca924cd229c000000000000707a00000076263620000000000000e0d2000024862c55e000001e6c835dc01b125f0000000000000000030dfc000122af82ad800024abe00000000000010222608d0000000014f6a0 else (if j<4 then 0x8000058b0a898566a0000031590000140c73240686108e480000d2f511c7a4c78a79c41198000000016642443d000034e660000000018897c3fde5c3000051d9c068e6575e4330000149e400000000284314c2107d021068a19f458c0000b32600000000000000000389694e90a836b2e05a1cc00000000d1ae000000000a076000031daf82cd239d9195a0765d11204148402898308f7a021a424b00001c076c77b53198000143e80000c16fd06a38ab3c80ea0b508978c77427bbf0da800005022842f0004000008259246b000000000000000001002000008fe2000000003a1200001241d313200001c4a800000000000000b6364c7d1ba800000000a335000000000000000000148000000000e178607211b6dc2eaa33b0000000014265462f03fc999340000e419a00d10ff24f65c6caa0450000000000000605761dbb47bec077c2e680000112ac03900000000205db63e020c888600504e00000000786c50f8a00000000000008ad800000000000000001e351426f000000a920000000019a0800000000743e00000c90600000000000000000a720201800002c1894776d2ce800028785c23c000000000000144427173a1ce24f20c6b5729a800008d9c000000001893400000000e1808816ec9820000101439fd0ca36e58bd22b79fa5c5ee6014b2b5a0ce848dc67b30000000014b296670b24e5163000000000e080f1a1c000046f400000000007820000000049cb00000000000000000000000000000049a300001021c71448000000000000910390f69844200002176019880000e27a82aec9af4000000000000000014c26000000000000041f20000f44e708a800000000000021e8000000000000068c98000000003339996b047cac2825345800030c7200000000703c800000000000048b700000038300002915cc72600000000588500001c3840000000008faf651ca281904b78790e363a1d8f98140000a4551338a9600c1e7031c00001918786340000a2688000000000000c01380000000100c0e42880002c29dc2b40000087bec2dde5420000593544d61651a33c4000000000000072a700002c4220000f0e35054f90da0000a39f800000616000050839948f097a84e5c3d0800000b8e029500000a238000000000000000020f3e0000000040224000000000000711a80001c5b3f30c000000000611d23b68000000000000000079df1c4186479a22c800000000a36c338c8000284dd42e582cb000000000000000005086c0000a57b6203222640000000000001a01c000082be6212819ec0000000000001808bc8440000923d592e400016517507c6a13a83e600004025800000000405100000000000014205000018ba00000080a810ce8eb2054e000093d4315a800000000000030614000062b20000000000000287b000079 else 0x3d8f6e000080a48000000006751e01680000000000000000294e00000000072cf80000000000000448c9b1c000080a7c043800004be1e3d5e02700bf4000006d173eb00000000000000000622c24b14000000000000285400000f0f7213a4000000000000499a3472e000000000000000000000000000000000000000000000004e1161df000000000464a0000000009f07ccc3c377d07f80002096ec73b00003158000000000622480001cfa8e7e50000000000001c13f00007a10583560000b3bf0894400000000c195417400000014c003d80000000000000000181fc0000000050718143000000000d4427098c0001401f000028194000000000000000008c0c000000000000000000000000000000000084b53354000000000000000000051c0001a83b00006187e4511a850e349800000000c41ee27500002d06400000000000000000000000000000209180000d03648518000000000000012e0000000008232800000001887034348000050920000c373219e24aa40000000009bbc000000000000000000000a49a00000000000000000206e0000182680000916380000000000000000000028285054b000038fc0096c0000000000000000000000000389d4000107f5e02e0000000000140e01c0195e0719036d340d00003818a000000004979e08e400008074b16ac000148ad0000297818a2da1c94153099284e520000a0eea1b74c20040b90000000010813835781c3881a8000044dad3be800038a82000000000000106f4c39e520000000000000000000395d000000000000000002c976e3f800000000081ec000000007156800000000209511f180001e305945700002c52cc61400000000087ac85dc63988000286d00000f1f60000145f40066000010930000182f1d20280001c57600000000000000000000000000000211580000024982204000000000000000010c978342021fb928800000000511e800000c860000000009f60000148170258618f800000000206a5917d8b4c215aa2cc8000289b7a308a0650000000000000c2c70000000000000f37769b668f30000000000000000000000000051ee40001e6d6e2420000000000000703d50b680000000000000989987a6853bb1e659fb1cdd3407e000011c340000e3fbb379187f04a4344d9020219536c38fe81bc3c5806498327428c20e279b53cb8ba395b056000000000c885119038e53c28301e2000059788c0ba47e2d3a200001c7c6465c0000000004e2ac83cb162988ae089e0513000000000804ac61e53f1d2080000026690000000000000000000000000000000000a164000000000a56700000000386940000240c00003d1100000000028e18000061b300000000000000000640100000000001c100000000000002624000059e17d07f44cd000000000000084))) else (if j<7 then (if j<6 then 0x5090bc76a00000000000028ea00000000000000000000000000000000001c27f00000000350d60000000000000000065780000394540001483e0000219cb05a340fad040c039944520000000010fc800000000f03c00003507043d0d097396ec0000205000002a2a74fe0000091d9896cad130836f22bd0000245d3600080510000288860000b0c70000000000000f019596574a7b4680000000003894e0000739ee0b60000161970000000004993c8453238e0ebac2a867a6000000000000000000000710dd410be6f70000000000000042411fee9a24000000000000000008a1f02f38189589380000000052fc800000d22e204000008fbc0000000000006994acebcc250f1c780002cb9e0000244a019f40001a13c00000000000000000000000000000042d20000220180000435af1c500001c29e0000d29841672899f21eb000068f6611200000f39b80001ccc00000f35e6803acc2200000000000000904202600000000000000000000040826cf4f00030000388ec8e2d235200000000240e8e3eea0368000381ce000000000000000004778017b000000000c597000059e2800000000413b800034030a13bd3da00000000000000000000018b20000020a6b127b807fc0a871c800000000000000000000014ca740de0000000000000000050afc12b8000000000000282210fc2227e0000290e28b5ae38b000040e0400014630c2130000000000000a3a080001007c00000000619dc000060f50000000000001822800002985400000000000000001446200000000000000000000000000000000000000000000002475200000000185b0c8958172d3e4a8440000000000000000000001e84a0000000000000e8240000000000001e3aa218ae0f000078000052758000000000641412cd217c0000c2aaa120e11a000000000000059d300000000090aa80000000000000432800000000a05af18c506580aa200000000000000001069e0000000028e7c00006130000000000e7ef0000000000000a65100000000146330157000018210000000000000000000000000000000000000000000000000001879400000000393a00000a577c350d8c3ecd4a662a04063a15c000044f10446800000000000000007196bc0dc0000000000001c548000071db018d786f1672e514080002046f879272deb9e0d445fe53ca01b80001c1e8000000003035b8bf4241100007904d04b1e7d591b0f9bf70bb00000a22080002c09e000011850000280220000000000002cee200000000000000000e137000000000051600000000000000001e0c3939b00001cbd800000000000000001261d438a391cd48460000b3b27930c0000c1182340d174e4f81e06f8178085d84a8923bce376800010c140000000018b3c00000000a2c390d7c00000000b270e98 else 0xc000143a000001936000000000229f8000000000000401d000028ec2000023f27981d8500c349000070f34002d00b7307e01ef38cf80000000000000000000000000000000001a00d00001a28d0b6a00002003000024fbb66f6000078d330c160000000000000000163f3d378014a00000000000000000381fc00000000584e0000000006248c9e080001c78d11d3800000000000000006226c000000000000585ec000180cc632c6970802f40000816800003c16a000040fd800000000c42c000038b1000000000000019a900001847d0000011500000000032da7842800000000c039e98b85059285e0000000018bfa0000000000003c38a000052f40000000000000000000001002ee4d3e434000000000000040d96045c00000000000000003087600000000000014160000000000000302bc2825000000000cc4a647e82468000244400000715d489700000c7f863cf0000000000000a2a510d6184d7c579000038feb10566701e37e00002c1be00007400a1d7c1155c815744eb8be400000000e38100003104c00007151000000000000000006903d830781080000000028a0400000000581640000000091f498686505a000000001207c00000000536d681a2036f0274c0198000000000000421e0000000000000f0ba7138fc51400000000508794424a60141dcf21fc00006636c3a30843800000000000061c8e090c000002e30000044ae000090d2800000001a33e00000000385952302000051d8c00000000e3d680000000187ff0000000000001404652ed79748000023660000000030397080800003168040d600000000000018c68000000000000000000000000000000c4f1c2d3f23ff1a5ccffa0000c147000000df40000000000000000000000000304724dc00000000000000000107750000000000000000000005213742c6a812619bb96368ca1a655a09429adc00000000000000000000000000000000000001a77af38e8000050f20000236a800000000000091d80000000000000d36000002902d4339a2dfc9ae6c40562eb00002873c0000e18de08f000000000c09b0000186980a2325c90000000000000000000003072a8fdc0000000031e24000087da1139107aa47f2451291875989c80eb0135617f28769cfb600000000000028dd800000000000000000000000000000000016235c0bc800014cac0000606c800004fcfa81300000000000004069000000000000143e70000595fc00000000a07280000842f429a000031d700000000013a9a1a8a8191e5c1204e88499cae4000000000000000018874b22880003cdfc0000a03cf0a5388a421fda2a6000014ca9034b0000708d000000000000000000841e20e090e1c8bf0000141990000289b51045c4f3000020c4590888509000061cd700680000a4438812440bc000) else (if j<8 then 0x7a2af8c9224700000000000000000000000000000018740000000000000020d20000685ac0000000000000000082520000000079bc4000000000000000000000000061d9000028a9f4156000050ab0000000000000000034f5c84f6a1d180002ca200000000009b0c00000000000048d10000080450000015400001017d0000000000000000000000000089980000e1ea00000c4960000c200a049c000040f700000000000000000535320e46c205027902fc000000000634d000071604000000000000000004a0e0000e05580000000062b0115bf03a00000a1dbd138b12940000a8a4e16018733494d81b60000000000000000000007041400000000a26a61bfc000165c80000000000000853ac1dd80000068304770000000000000c6990000000020bfe00002347702cc87bd84f7000000002c3c6000000000000000000000000079b4c0000c5d60000384e40001426970f8800000000000040298000000000000000000000000000000000000000fa6000000007016087960000000031f64000184b10000494200107a4976170800000001a754000000000cc44a566000000000000127b80000018a1114ce4ff142e80002cb10000000000000000000000000000000000100b6000000000000000000000000000000000000000000000012506928c800000000e3700000000000000000000000000187878346e0eb0000048e8000000000000101e287420000218b24376000000000000348a00000618200000000145e5000000000000163f5917c0000000000000d34a00626112e00000000514ab43cc00000000689a00001636b94298000000000000000000002d0e4271300003187308352886044d000000000000000000000203cb62b152e6000000000000040338000186b20000000000001c9a5283de2ef000030d11a3a40000000030642000000000000202440000000012158483ea12b808180000000105270000292b000ae00000000000000000000000000000000000000f0d1016b80000821d61a7916a88a28463200001877800000000000000003050c000051f368a4c406a0000d2b40000000000000f254212624e8725fc0000592878bf600000000000000000000090ae80000067e0000843b800000000000013658000000008430612531060000000000000590d60ff667f7d3ca8000000000000922648ca48578000042d089300000000000000792cc0001a42000000000043200000543f01aecce44e2180000692b5c8ccc66db0150000343d80000000000000cffd8354028ff943b0347485b00001969484900000f2eac127e47a3822d51b4d867000000000000000003444c0195821a5151488f000007254800034956000061f11858000006244000038208000000000000313f0000120cd920bc0054cf58000000007890 else (if j<9 then 0x8f0c0000f35f00003c407c44593dfe02a40001e6090000000010ff9c3d2732f80001cba80000000000001c4aa0000000001ab8000000000000000000000c18700000000000000000b03e8000000000000000000000000140630000000000000000060e700000000180a300000000103a4000000003076000016453c36f000000000e859000020b0dcb6e000000000835c000145b860cf8000109a0000072f0a8890000101b8000000002c2f80000909220dc80001472a0000501000000463f6327409740001000f0000193e80000a2b9000010de483b9c3bd0000000010fe6000032b2800034291e0e1000000001cefe000070b4000034e960000000000002c2e600000000000030cec0000713b00001c27c000000007817fcae2838293abe900c000023dcb2628000000000000b31880000000000000000602c8000105ee51167a16bc2c80830d379c9dc800000000000000001475e0000000000001c1ab0365c0b4e9f2000000000000000001c7b7a2c963d10000000000000000070a74429564fb0000000030debe858e1a0388294f0e031700002002e45a9e58413821800400000000a180512fec9f2e7ed0000000000000000043430000000000000639d49a400000000043828000141760000000000000000000000000188000000a40b000000002049306a70000184180001a1adf117580140000a698000040c9f037a21a7422278190000046c6000068128c99c0000c3c20000000000000000000d580000000000000000088ea00000000000000001c7a3000000001cb3c0000e3374a0a4006c0000000000000000101f80000386200000e007d2d26193d042644d7e1bda0e6a4e17e4ee000000002d01a2666e408589580000603d00000000000010167000049cd0c72447e8000000003d03a000063c7800008e23c3139064f0988caada78c9026b808c0001c28dc371000000000e02cf37180002c546c8a55351a180d489d028482e5f95530d74848fa00140c0f056ba60e31b15139347c3032c92d3d11ef4910e76f712f99dd000000000d21380003826c282a0402210ac00000000000018d20cfbe45a3000029e3bc78c0000000070c6e832800000000518840000e121000000003cc7024c800000000000000000933380000000000000000509f38e94000000003a07b811600000000000000000c770000000000464940b1141438c418470034390f3800034015687604278000000000000000000001083906af4139b87d8000000000000000004d99445c00000000084640000c38c18a6c000105ced243a94980001840e740e00000000000000000000028e5b41518063000000001223e235880000000143a1a13300000000000000000388d810a400000000000000000c74f000000000000040b8444b1185c00002399000050258000102b6 else 0x30342096400000000308040000000092766821800000000000000000000182e4e086a87c800004492000040e000000000000000000189940000406d0000287d60000d2519a2880000240a000000002cceba86a000071fac4e2e0000129a320c582e000004446611800001c76c5047c8f27042a000000000000000000000d0c1000000001e3ed018eb101c00000000000068823486c0000000058a48000186cd0000681314d52e37d10b8d8b384c46066ab3f9000004ea5a52cc2be597d30a86000022b8014b40001a0cf03b3387d4087da83700000000101a6000072b781f3c000000000000000000001c402b31dc1de4c618455cc0e8497af881b469c81d42030707c860af0000000000000201900000000000000000000069c3fc7680000000031500421f45ed8273213c18e0e000000000000006a1e42aa441c07a400014177a41d000000001282363d7a8afc0001431e63b480002c33a000000000000350ab044d000019be10a0200000000513580001066bd39c888380001a6aa7240800028936000053d2589869068000093a4a9e6400000000000000000829600000000000000000282f00000000306f80000a092d824c00000000c458c85940001467fc1ee80002c9be62fb0000421b28a494432e30d00002cb24000070b0e0b54000000000000000000000246f0000000001032000061aa800000000000062c78000000012345431bf0d9c000160bc21d6a1a3400002593505e80000000000000000000000001e7d200000000000000000137280000c77c87dc000000df800000000a2ac000000001a7a50000000034d840000700600003))))
def g63D10 (j : Nat) : Nat := 0x45354a1852860935442911865444d044a18754419044a1935462911065464112841951912844551132861914d510a1864551062854551061114d528610645528610a544cc64462951104461932951334501884ca54444619111354a18645310029518744601528544654a10544600a54419110654a153284180cd15482841b3551407284180411cd520a106cd544644a100546191284cd51864532840331952112845461515444ca0061d15444d42861d154419428645518a00419154650a10645510600a18a544194cd11ca544190cd1008295106533450213295106cc044844a54450619344a544cc600844a544cd418744a544006191284546cd400844a1060335474532841940335494d1284546cc0221aa1620b9ff9f51ea9e01d89ce1c39ba9b31a89a119698c17e97416995d95494b94113812a91e9111068fc0f18e40db0cf0c30b88ae0a389908d07f87206485a04c84083602881c80d8003fca9fd54ff29ff54ffe87fe43fea1ff10ffca5fd52ffa17f90bfa85fc42ff997f8cbfa65fc32ff28ff547fe83fe41fea0ff107fe63fe31fe98ff0c7fe43fe21fe90ff087fca1fd50ffa07f903fa81fc40ff987f8c3fa61fc30ff907f883fa41fc20ff887f843fa21fc10
def g63H10 (j : Nat) : Nat := (if j<1 then 0xb132000000000000000074c00000000000a03c000324c00000000000000000008850000000000000000c0200000001e92c0000000e44de07244a229562ee00000000000407600000000000f53e000189e8000033600034d181c500000000000516500000003d070000000160804f40000d491e90c00020a4f18c00000003067b19760d000000000000000188300005026000000031808175870ed1b0000f2ff488800019b1000107058dc8000f1cf264854f62350000000049ac0a3000084a400000008524000087f80000000000310da0d972cc00024880000000000020b20000d2f983080000000c4880002908e8d7107aa1978d26190e40860e40000000000109d80ab687c60cc639800000f4f48482db8c700000000032745800000000295000058850001c05554db28ec0c045b58570000c32384e800038fc0000000000000000000000349971f503f643340000000000120000000000000000025041119000066940005221000088fc0000000b4b40000000000000000002c640000000009280000000000000000003225000000000000a49c127e88c000506cc0b00000000405500000000000000000000002d2739e900004650c2d61db44ce0003919e8d1b509c80447aea1f000000000000000000000000000000b530000184560d811654580c208000d4400003cb4017e30d3481cd02d1dc000141a2ce6897d00018730154800004adc8f400038870000000000050920000000187b0000234e0001101411d000027ffccaf26aa06347e14228000000000000000000000067d90a4019361fc842393bd9820000280000031d2000103480003a5c000107a8000000051940003142900aa1e000000001174a35c000189981bf227e000141f69c6000000030e20000000141ecc0ed91a000000004fa1a4700000002505f22c236a0000d20800000000000000208d928a67e4556c2b10001a1cb15a0000b0240001090e9eb000182240000000e19e01bc0000a860000a3e00000000000121400004848b037e9ad459f9d7000000000000000000000000000000000000039308000f021e9e0000000032f6000000000000000000000000000000600d02d800000000000ca01a5700000001872f27200000000000000044d800000000000000089e4000087df361a10800050590001a0508c78000000000000000000d18e222000030f30001a00400019e0d157e3c6c510000000000000000000213c000000061edc01a000000000000000000014400008282c29c0000000000165cc0005212754c000000008a60000a19000000a530d80185a0525600010118125080831192504400298a0104c0d8401180602804210da200800604642187739c4001c30468030011230d00100800802030006281e118461218305084058829004e1000430d4a104821 else (if j<2 then 0x89c00000000265a8f7a8270000a36d5507a30605e00ce13d00000001607e43f0000e5140189cce80000000000000000000000000000070ad00000003872307100010483c45f043000000000000000c284000000000000001835ac6a501a00000000000592f2415e5e80004807a4ba000000051cbb35e00000005152022d84140000a700000825a90d1809437d0628000587394b000000000000a0da000308f80000000000351d4926000029fc00000000001e2009078000000000000000000e21a00000000a2d0001a20c158000092e205c8000294b0258e1180000000000143a000071fab09a000000022090000a44d4e700000000000000018d0000000000000000426c000082b9245000048dc00000000000000000000007080000000022249318000000000000001461c00019f0245dc7c68f11876000000000000000000000000000000e2dc00000003a8b00000000000515c000080f00005127317800004ba80000001e87283a71ac0000c09400079b6f21de044000000030eb081b8a980000001a55241112520000000000049d5d19ce12400000005453a6a2047000000000000000399e0000000000052710001e4a00000000000161520fbf27d00004700d305280c31267f10878000f25c656a0b60000f2f20003c5fd1c89188897c00071ad0000845400000000000c34c87eba4f01f44618000422750c60000cf97100e298648980f69070001483000011b3b15840d8000000041620002084c0b5e4cb08a352c8000f48042ec8461978000000004cd0000e38f673c00000008566000000072031472ead800050e9000000000000000614003e7d578000305ce60c4308000e255a5c3cda00000000000000000000001867c0000000e00464440000a4d0000c38b5508000000006c800000000000000000001510000c65c000586e000000000000000217d094f915000000000000000485174d00000c4d0000f23c4635c2e000000000001070995e00e1c09000000000000000000070fb955746f7847d881816e2604000680e000000010797925c3a00017523204f0000408dcd100000001048c00009df42180001cf732510000612fc030000b513a95748500001139c862d159aa5d554000004249e65017e3a8000598b000000004e8800000012a084b180000001a3730a68000000000000000000e1b400000000000d2d6085c46a8000428de0e800019c2000000000004aa442d2c5a80a492a200000002906b15d0001c9bc0000000b06ac614850800080be2aa10b0923100000003898800084680003c4a883fe4f800024220000000000000001918000000000007038a1de0000000589f42c4000000000000000451309a129653320000134f0e363c3c0b3854800000d6617400000000000e0ab0ce0000000000000000 else 0x2d1d923c000046230a87176c1d80000000000000000000000000000000001ca3f958936e000000060deb13a89fac96800000000001804000000000001c98000024dde0a2c9d811400008858000121e8558000000061170000a8c9080980c73b102430d0a05e24f600034d0014f000000000000000000081280006a3800000000d5a8000000000000000000000000018a1a0df0001aa41c6ec96f00008556495800020ee000000029dde08e0000000000063fd630d4e4f11234c4e698000000000000003c8db1e70000000283f8a830001a2bc000704c00000002454000063e6000000000000000a8540007213c130000000000008528000084d800041720002c410000000000000000000705a00000005299617a429400000000001e3b94ef5a8c00000000076e924000004f00000000727c00024b3a103000000031080000221600000eb1a81904d20a40d4925093c80000d0ef852018a000000000005032000047000000000000000050f7509de6e9131aa9d0000000192f000000000002c0c4a93e26e0000000000000008864000000000004a440003aa30000000280b800080f000000007102f122e7f5d1f4030235788bc00000000000c79653211840000655f81580000000000000039e30000000000058c0d54e00018a50000000000000000000000000018afda5b40a60000000000070d561e4000329c24e7ea680000000937064101468998810cea3c00000000000033000041da723800004f60000915400000dd90eb0000aa1e14b80005394000000059d4000000000000000000100580000000000000024ec800011682ac9c5c403762b2256c0000000d4ebc9d24d552ae00000003c2b0000c12e000000029bc10640000000000000000000000426684da6538000387a2182000241080001272))
def g63D11 (j : Nat) : Nat := 0x1307f
def g63H11 (j : Nat) : Nat := 0x87c0000061e0000000013c00000000000214000000000030501500000000000000cb40000000000000000001688c18009100000000000000000000654000007130000011000000000000000e120000000000000000000000000000000000c1ce00082c000000000000020eb900000000021200000000000000000000000000000000000000000000001c6b01204300000001260000000058b000cbc140000000000000000000000000001a84007b10000038c800b1a000000000000000068100000052d23c4e000000000000000000000000000000001218000000000000000000000354e2b000000000000000000000000000000000000000000000000000078e0000021212c000e440022e00145c00000d2946c00798a18c1c0070082
def g63L : Nat → Packing
  | 5 => (35,6,5,0,0,0,0,g63D5)
  | 6 => (461,5,5,0,0,11,0,g63D6)
  | 7 => (1817,4,5,0,0,16,0,g63D7)
  | 8 => (2227,3,5,0,0,17,0,g63D8)
  | 9 => (695,2,5,0,0,16,0,g63D9)
  | 10 => (50,1,5,0,0,12,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 7 287 2 11 6 1 g63H6
  | 7 => lookupWord 92 929 5 14 9 1 g63H7
  | 8 => lookupWord 363 5458 5 16 11 1 g63H8
  | 9 => lookupWord 445 4461 6 17 12 1 g63H9
  | 10 => lookupWord 139 1397 5 15 10 1 g63H10
  | 11 => lookupWord 10 207 3 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 35=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 35=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 27=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_27 : block g63 6 27 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_75 : block g63 6 75 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_123 : block g63 6 123 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_171 : block g63 6 171 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_219 : block g63 6 219 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_267 : block g63 6 267 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_315 : block g63 6 315 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_363 : block g63 6 363 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_411 : block g63 6 411 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_459 : block g63 6 459 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 461=true := (@block_merge g63 6 0 219 242 (@block_merge g63 6 0 75 144 (@block_merge g63 6 0 27 48 g63P6_0 g63P6_27) (@block_merge g63 6 75 48 96 g63P6_75 (@block_merge g63 6 123 48 48 g63P6_123 g63P6_171))) (@block_merge g63 6 219 144 98 (@block_merge g63 6 219 48 96 g63P6_219 (@block_merge g63 6 267 48 48 g63P6_267 g63P6_315)) (@block_merge g63 6 363 48 50 g63P6_363 (@block_merge g63 6 411 48 2 g63P6_411 g63P6_459))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_48 : block g63 7 48 26=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_74 : block g63 7 74 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_122 : block g63 7 122 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_170 : block g63 7 170 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_218 : block g63 7 218 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_266 : block g63 7 266 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_314 : block g63 7 314 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_362 : block g63 7 362 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_410 : block g63 7 410 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_458 : block g63 7 458 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_506 : block g63 7 506 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_554 : block g63 7 554 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_602 : block g63 7 602 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_650 : block g63 7 650 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_698 : block g63 7 698 25=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_723 : block g63 7 723 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_771 : block g63 7 771 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_819 : block g63 7 819 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_867 : block g63 7 867 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_915 : block g63 7 915 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_963 : block g63 7 963 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1011 : block g63 7 1011 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1059 : block g63 7 1059 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1107 : block g63 7 1107 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1155 : block g63 7 1155 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1203 : block g63 7 1203 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1251 : block g63 7 1251 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1299 : block g63 7 1299 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1347 : block g63 7 1347 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1395 : block g63 7 1395 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1443 : block g63 7 1443 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1491 : block g63 7 1491 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1539 : block g63 7 1539 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1587 : block g63 7 1587 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1635 : block g63 7 1635 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1683 : block g63 7 1683 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1731 : block g63 7 1731 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1779 : block g63 7 1779 38=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 1817=true := (@block_merge g63 7 0 867 950 (@block_merge g63 7 0 410 457 (@block_merge g63 7 0 170 240 (@block_merge g63 7 0 74 96 (@block_merge g63 7 0 48 26 g63P7_0 g63P7_48) (@block_merge g63 7 74 48 48 g63P7_74 g63P7_122)) (@block_merge g63 7 170 96 144 (@block_merge g63 7 170 48 48 g63P7_170 g63P7_218) (@block_merge g63 7 266 48 96 g63P7_266 (@block_merge g63 7 314 48 48 g63P7_314 g63P7_362)))) (@block_merge g63 7 410 240 217 (@block_merge g63 7 410 96 144 (@block_merge g63 7 410 48 48 g63P7_410 g63P7_458) (@block_merge g63 7 506 48 96 g63P7_506 (@block_merge g63 7 554 48 48 g63P7_554 g63P7_602))) (@block_merge g63 7 650 73 144 (@block_merge g63 7 650 48 25 g63P7_650 g63P7_698) (@block_merge g63 7 723 48 96 g63P7_723 (@block_merge g63 7 771 48 48 g63P7_771 g63P7_819))))) (@block_merge g63 7 867 480 470 (@block_merge g63 7 867 240 240 (@block_merge g63 7 867 96 144 (@block_merge g63 7 867 48 48 g63P7_867 g63P7_915) (@block_merge g63 7 963 48 96 g63P7_963 (@block_merge g63 7 1011 48 48 g63P7_1011 g63P7_1059))) (@block_merge g63 7 1107 96 144 (@block_merge g63 7 1107 48 48 g63P7_1107 g63P7_1155) (@block_merge g63 7 1203 48 96 g63P7_1203 (@block_merge g63 7 1251 48 48 g63P7_1251 g63P7_1299)))) (@block_merge g63 7 1347 240 230 (@block_merge g63 7 1347 96 144 (@block_merge g63 7 1347 48 48 g63P7_1347 g63P7_1395) (@block_merge g63 7 1443 48 96 g63P7_1443 (@block_merge g63 7 1491 48 48 g63P7_1491 g63P7_1539))) (@block_merge g63 7 1587 96 134 (@block_merge g63 7 1587 48 48 g63P7_1587 g63P7_1635) (@block_merge g63 7 1683 48 86 g63P7_1683 (@block_merge g63 7 1731 48 38 g63P7_1731 g63P7_1779))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_8 : block g63 8 8 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_56 : block g63 8 56 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_104 : block g63 8 104 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_152 : block g63 8 152 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_200 : block g63 8 200 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_248 : block g63 8 248 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_296 : block g63 8 296 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_344 : block g63 8 344 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_392 : block g63 8 392 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_440 : block g63 8 440 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_488 : block g63 8 488 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_536 : block g63 8 536 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_584 : block g63 8 584 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_632 : block g63 8 632 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_680 : block g63 8 680 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_728 : block g63 8 728 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_776 : block g63 8 776 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_824 : block g63 8 824 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_872 : block g63 8 872 31=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_903 : block g63 8 903 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_951 : block g63 8 951 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_999 : block g63 8 999 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1047 : block g63 8 1047 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1095 : block g63 8 1095 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1143 : block g63 8 1143 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1191 : block g63 8 1191 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1239 : block g63 8 1239 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1287 : block g63 8 1287 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1335 : block g63 8 1335 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1383 : block g63 8 1383 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1431 : block g63 8 1431 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1479 : block g63 8 1479 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1527 : block g63 8 1527 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1575 : block g63 8 1575 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1623 : block g63 8 1623 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1671 : block g63 8 1671 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1719 : block g63 8 1719 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1767 : block g63 8 1767 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1815 : block g63 8 1815 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1863 : block g63 8 1863 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1911 : block g63 8 1911 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1959 : block g63 8 1959 22=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1981 : block g63 8 1981 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2029 : block g63 8 2029 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2077 : block g63 8 2077 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2125 : block g63 8 2125 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2173 : block g63 8 2173 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2221 : block g63 8 2221 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 2227=true := (@block_merge g63 8 0 1095 1132 (@block_merge g63 8 0 536 559 (@block_merge g63 8 0 248 288 (@block_merge g63 8 0 104 144 (@block_merge g63 8 0 8 96 g63P8_0 (@block_merge g63 8 8 48 48 g63P8_8 g63P8_56)) (@block_merge g63 8 104 48 96 g63P8_104 (@block_merge g63 8 152 48 48 g63P8_152 g63P8_200))) (@block_merge g63 8 248 144 144 (@block_merge g63 8 248 48 96 g63P8_248 (@block_merge g63 8 296 48 48 g63P8_296 g63P8_344)) (@block_merge g63 8 392 48 96 g63P8_392 (@block_merge g63 8 440 48 48 g63P8_440 g63P8_488)))) (@block_merge g63 8 536 288 271 (@block_merge g63 8 536 144 144 (@block_merge g63 8 536 48 96 g63P8_536 (@block_merge g63 8 584 48 48 g63P8_584 g63P8_632)) (@block_merge g63 8 680 48 96 g63P8_680 (@block_merge g63 8 728 48 48 g63P8_728 g63P8_776))) (@block_merge g63 8 824 127 144 (@block_merge g63 8 824 48 79 g63P8_824 (@block_merge g63 8 872 31 48 g63P8_872 g63P8_903)) (@block_merge g63 8 951 48 96 g63P8_951 (@block_merge g63 8 999 48 48 g63P8_999 g63P8_1047))))) (@block_merge g63 8 1095 576 556 (@block_merge g63 8 1095 288 288 (@block_merge g63 8 1095 144 144 (@block_merge g63 8 1095 48 96 g63P8_1095 (@block_merge g63 8 1143 48 48 g63P8_1143 g63P8_1191)) (@block_merge g63 8 1239 48 96 g63P8_1239 (@block_merge g63 8 1287 48 48 g63P8_1287 g63P8_1335))) (@block_merge g63 8 1383 144 144 (@block_merge g63 8 1383 48 96 g63P8_1383 (@block_merge g63 8 1431 48 48 g63P8_1431 g63P8_1479)) (@block_merge g63 8 1527 48 96 g63P8_1527 (@block_merge g63 8 1575 48 48 g63P8_1575 g63P8_1623)))) (@block_merge g63 8 1671 288 268 (@block_merge g63 8 1671 144 144 (@block_merge g63 8 1671 48 96 g63P8_1671 (@block_merge g63 8 1719 48 48 g63P8_1719 g63P8_1767)) (@block_merge g63 8 1815 48 96 g63P8_1815 (@block_merge g63 8 1863 48 48 g63P8_1863 g63P8_1911))) (@block_merge g63 8 1959 118 150 (@block_merge g63 8 1959 22 96 g63P8_1959 (@block_merge g63 8 1981 48 48 g63P8_1981 g63P8_2029)) (@block_merge g63 8 2077 96 54 (@block_merge g63 8 2077 48 48 g63P8_2077 g63P8_2125) (@block_merge g63 8 2173 48 6 g63P8_2173 g63P8_2221))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 29=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_29 : block g63 9 29 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_77 : block g63 9 77 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_125 : block g63 9 125 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_173 : block g63 9 173 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_221 : block g63 9 221 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_226 : block g63 9 226 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_274 : block g63 9 274 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_322 : block g63 9 322 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_370 : block g63 9 370 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_418 : block g63 9 418 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_466 : block g63 9 466 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_514 : block g63 9 514 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_562 : block g63 9 562 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_610 : block g63 9 610 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_658 : block g63 9 658 37=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 695=true := (@block_merge g63 9 0 322 373 (@block_merge g63 9 0 173 149 (@block_merge g63 9 0 77 96 (@block_merge g63 9 0 29 48 g63P9_0 g63P9_29) (@block_merge g63 9 77 48 48 g63P9_77 g63P9_125)) (@block_merge g63 9 173 53 96 (@block_merge g63 9 173 48 5 g63P9_173 g63P9_221) (@block_merge g63 9 226 48 48 g63P9_226 g63P9_274))) (@block_merge g63 9 322 192 181 (@block_merge g63 9 322 96 96 (@block_merge g63 9 322 48 48 g63P9_322 g63P9_370) (@block_merge g63 9 418 48 48 g63P9_418 g63P9_466)) (@block_merge g63 9 514 96 85 (@block_merge g63 9 514 48 48 g63P9_514 g63P9_562) (@block_merge g63 9 610 48 37 g63P9_610 g63P9_658))))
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
theorem g63G : graphValid g63 (boundsBefore K32815) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63R : Impossible true graph 11 sixInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=11) (i:=0) (before_sound K32815 V32815) g63G g63T (by decide) (by decide +kernel)

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241376 * 2 ^ 32 + 3939035264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [6, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_86881

open PEqualNP.Outside.L_meta_86881 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_86881 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 3939035264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 3939035264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
