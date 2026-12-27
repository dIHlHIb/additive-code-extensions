import Planes
namespace Planes
open Cycle
abbrev Index (q : Nat) := Fin q × Bool
abbrev Side (q : Nat) (F : Type) := Index q → F
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Mul F] (K : Field F) {q : Nat}
def unitVec (i : Index q) : Side q F := fun t => if i=t then 1 else 0
structure Form (q : Nat) (F : Type) [Add F] [Mul F] where
  val : Side q F → F
  add : ∀ x y, val (fun i => x i+y i) = val x + val y
  scale : ∀ a x, val (fun i => a*x i) = a*val x

-- Compare all included Part I functionals. Scalar multiples are harmless.
def Included (u j : Fin q) (a : Form q F) :=
  ∃ b, a.val (unitVec (u,b)) ≠ a.val (unitVec (j,b))
def Agreement (u j : Fin q) (X Y : Side q F) :=
  ∀ a : Form q F, Included u j a → (a.val X=0 ↔ a.val Y=0)

include K
def sumForm (a b : Form q F) (K : Field F) : Form q F where
  val := fun x => a.val x + b.val x
  add := by
    intro x y
    rw [a.add,b.add,K.aassoc,←K.aassoc (a.val y),K.acomm (a.val y),K.aassoc,K.aassoc]
  scale := by intro c x;rw [a.scale,b.scale,K.dist]
def test (i p : Index q) (c : F) (K : Field F) : Form q F where
  val := fun x => x i + c*x p
  add := by
    intro x y
    rw [K.dist,K.aassoc,←K.aassoc (y i),K.acomm (y i),K.aassoc,K.aassoc]
  scale := by intro d x;rw [K.dist,←K.assoc,←K.assoc,K.comm c d]

theorem proportional {u j : Fin q} (ne : u ≠ j) {X Y : Side q F}
    (nx : ∃ p, X p≠0) (ny : ∃ p, Y p≠0) (agree : Agreement u j X Y) :
    ∃ d : F, d≠0 ∧ ∀ i, Y i=d*X i := by
  obtain ⟨p,hp⟩ := nx
  have coeff (i : Index q) : ∃ c, X i + c*X p=0 := by
    obtain ⟨v,h⟩ := K.trans (X i) 0
    obtain ⟨c,hc⟩ := K.div _ v hp
    exact ⟨c,by rw [hc,h]⟩
  let b := !p.2
  have t : p≠(u,b) := fun e => (by cases p.2 <;> decide : p.2 ≠ !p.2) (congrArg Prod.snd e)
  have v : p≠(j,b) := fun e => (by cases p.2 <;> decide : p.2 ≠ !p.2) (congrArg Prod.snd e)
  obtain ⟨c,hc⟩ := coeff (u,b)
  let B := test (u,b) p c K
  have inc : Included u j B := by
    refine ⟨b,?_⟩
    simp only [B,test,unitVec,t.symm,v.symm,Prod.mk.injEq,ne.symm,if_true,if_false,false_and,
      (K.unit c).2.2.1,(K.unit 1).2.2.2.2.2,(K.unit 0).2.2.2.2.2]
    exact K.ne
  have by0 := (agree B inc).mp hc
  have all (a : Form q F) (ha : a.val X=0) : a.val Y=0 := by
    by_cases ok : Included u j a
    · exact (agree _ ok).mp ha
    obtain ⟨d,hd⟩ := inc
    have bad : a.val (unitVec (u,d))=a.val (unitVec (j,d)) :=
      Classical.byContradiction (fun e => ok ⟨d,e⟩)
    have good : Included u j (sumForm a B K) := by
      refine ⟨d,?_⟩
      change a.val _ + B.val _ ≠ a.val _ + B.val _
      rw [bad];exact fun h => hd (K.acancel _ _ _ h)
    have hy := (agree _ good).mp (show a.val X+B.val X=0 by
      rw [ha,(show B.val X=0 from hc),(K.unit 0).2.2.2.2.2])
    change a.val Y + B.val Y=0 at hy
    rw [by0,(K.unit _).2.2.2.2.2] at hy
    exact hy
  obtain ⟨d,hd⟩ := K.div _ (Y p) hp
  have prop (i) : Y i=d*X i := by
    obtain ⟨s,hs⟩ := coeff i
    have h : Y i+s*Y p=0 := all (test i p s K) hs
    have z : d*X i+s*Y p=0 := by
      rw [←hd,←K.assoc s,K.comm s d,K.assoc,←K.dist,hs,(K.unit d).2.2.1]
    exact K.acancel (s*Y p) _ _ (by rw [K.acomm _ (Y i),K.acomm _ (d*X i),h,z])
  refine ⟨d,?_,prop⟩
  obtain ⟨i,hi⟩ := ny
  intro e
  exact hi (by rw [prop,e,(K.unit _).2.2.2.1])

def block (X : Side q F) (i : Fin q) : W F := (X (i,false), X (i,true))
def shift (S : W F → W F) (u : Fin q) (n : Nat) (Y : Side q F) : Side q F :=
  fun i => if i.1=u then
    if i.2 then (step S n (block Y u)).2 else (step S n (block Y u)).1
  else Y i

-- Steps one and two suffice. No sparsity or weight assumption is needed.
theorem mixedSupport {S : W F → W F} (s : Singer q S) (hq : 3 ≤ q)
    {X Y : Side q F} (nx : ∃ p, X p≠0) (ny : ∃ p, Y p≠0)
    (u : Fin q) (hu : u.val=0)
    (agree : ∀ j : Fin q, j≠u → Agreement u j X (shift S u j.val Y)) :
    block Y u = o ∧ block X u = o ∧ ∃ c : F, c≠0 ∧ ∀ i, Y i=c*X i := by
  have atU (n) : block (shift S u n Y) u = step S n (block Y u) := by
    simp [block,shift]
  have live (n) : step S n (block Y u)=o → block Y u=o := by
    induction n with
    | zero => exact fun e => e
    | succ i ih => exact fun e => ih (s.inj _ _ (e.trans s.linear.zero.symm))
  have every (n) (lo : 0<n) (hi : n<q) :
      ∃ c : F, c≠0 ∧ ∀ i, shift S u n Y i=c*X i := by
    have nz : ∃ p, shift S u n Y p≠0 := by
      apply Classical.byContradiction;intro bad
      have zero (i) : shift S u n Y i=0 := Classical.byContradiction (fun h => bad ⟨i,h⟩)
      have z : block Y u = o := live n (by rw [←atU];exact Prod.ext (zero _) (zero _))
      obtain ⟨⟨i,b⟩,hh⟩ := ny
      apply hh
      by_cases ei : i=u
      · subst i;cases b
        · exact congrArg Prod.fst z
        · exact congrArg Prod.snd z
      simpa [shift,ei] using zero (i,b)
    exact proportional K (u:=u) (j:=⟨n,hi⟩) (by intro e;have a := congrArg Fin.val e;change u.val=n at a;omega)
      nx nz (agree _ (by intro e;have a := congrArg Fin.val e;change n=u.val at a;omega))
  obtain ⟨c,nc,hc⟩ := every 1 (by decide) (by omega)
  obtain ⟨d,nd,hd⟩ := every 2 (by decide) (by omega)
  have a : Ray (block X u) (S (block Y u)) :=
    ⟨c,nc,(atU 1).symm.trans (Prod.ext (hc _) (hc _))⟩
  have b : Ray (block X u) (S (S (block Y u))) :=
    ⟨d,nd,(atU 2).symm.trans (Prod.ext (hd _) (hd _))⟩
  have z : S (block Y u) = o := Classical.byContradiction (fun e =>
    s.free _ e ⟨1,by omega⟩ (by change (1:Nat)≠0;decide) (chain K (sym K a) b))
  have y := live 1 z
  obtain ⟨k,_,hk⟩ := sym K a
  rw [z] at hk
  have x : block X u=o := hk.trans (Prod.ext (K.unit k).2.2.1 (K.unit k).2.2.1)
  refine ⟨y,x,c,nc,?_⟩
  rintro ⟨i,t⟩
  rw [←hc]
  by_cases e : i=u
  · subst i;cases t
    · exact congrArg Prod.fst (y.trans (z.symm.trans (atU 1).symm))
    · exact congrArg Prod.snd (y.trans (z.symm.trans (atU 1).symm))
  simp [shift,e]
#print axioms proportional
#print axioms mixedSupport
end Planes
