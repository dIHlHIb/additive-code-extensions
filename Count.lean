import Reduced
namespace Planes
open Cycle
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Mul F]
  (K : Field F) {q : Nat} {S : W F → W F}
abbrev Parameter (F : Type) [Zero F] := Bool × {c : F // c≠0}

def Gives (S R : W F → W F) (p : Parameter F) :=
  ∀ x, (if p.1 then S (R x) else R x) = sm p.2.val x

def Works (q : Nat) (S R : W F → W F) :=
  Pass q S id (fun _ => id) (fun _ => R)

include K
theorem counted (hq : 2 ≤ q) (s : Singer q S) :
    (∀ p : Parameter F, ∃ R, Gives S R p ∧ Works q S R ∧ ∀ T, Gives S T p → T=R) ∧
    (∀ R, Works q S R → ∃ p, Gives S R p ∧ ∀ t, Gives S R t → t=p) := by
  have idl : Semi (id : F → F) (id : W F → W F) := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have nzsm (c : F) (nc : c≠0) : Inj (sm c) := by
    intro x y e
    exact Prod.ext (K.cancel _ _ c nc ((K.comm _ _).trans
      ((congrArg Prod.fst e).trans (K.comm _ _)))) (K.cancel _ _ c nc ((K.comm _ _).trans
      ((congrArg Prod.snd e).trans (K.comm _ _))))
  have lin (c : F) : Semi id (sm c) := by
    constructor
    · exact Prod.ext (K.unit c).2.2.1 (K.unit c).2.2.1
    · intro x y;exact Prod.ext (K.dist ..) (K.dist ..)
    · intro a x;rw [smsm K,smsm K,K.comm];rfl
  have valid (R : W F → W F) (l : Semi id R) (i : Inj R)
      (h : ∀ x, x≠o → Ray x (R x) ∨ Ray x (S (R x))) : Works q S R := by
    refine ⟨fun _ _ => idl,fun _ _ => l,fun _ _ _ _ _ e => e,
      fun _ _ _ x y ne e => ne (i x y e),?_⟩
    intro j lo hi x nx c nc eq
    have y : Ray (R x) (step S j x) := sym K ⟨c,nc,eq.symm⟩
    rcases h x nx with z|z
    · exact s.free x nx ⟨j,by omega⟩ (Nat.ne_of_gt lo) (chain K z y)
    · exact s.free x nx ⟨j+1,by omega⟩ (Nat.succ_ne_zero j)
        (chain K z (mapRay (fun _ e => e) s.linear y))
  constructor
  · rintro ⟨_|_,⟨c,nc⟩⟩
    · exact ⟨sm c,fun _ => rfl,valid _ (lin c) (nzsm c nc) (fun _ _ => .inl ⟨c,nc,rfl⟩),
        fun T h => funext h⟩
    have ontoS := planeOnto s.inj K
    let R := fun x => Classical.choose (ontoS (sm c x))
    have g (x) : S (R x) = sm c x := Classical.choose_spec (ontoS _)
    have l : Semi id R := by
      constructor
      · apply s.inj;rw [g,s.linear.zero,(lin c).zero]
      · intro x y;apply s.inj;rw [g,s.linear.add,g,g,(lin c).add]
      · intro a x;apply s.inj;rw [g,s.linear.scale,g,(lin c).scale];rfl
    have ri : Inj R := fun _ _ e => nzsm c nc _ _ (by rw [←g,←g,e])
    exact ⟨R,g,valid _ l ri (fun x _ => .inr ⟨c,nc,g x⟩),
      fun T h => funext (fun x => s.inj _ _ ((h x).trans (g x).symm))⟩
  intro R w
  obtain ⟨_,T,e,c,nc,h⟩ := normalize K hq s (fun _ _ a => a) rfl w
  have et : T=R := funext e
  subst T
  have ex : ∃ p, Gives S R p := by
    rcases h with l|l
    · exact ⟨(false,⟨c,nc⟩),l⟩
    · exact ⟨(true,⟨c,nc⟩),l⟩
  obtain ⟨p,hp⟩ := ex
  let x : W F := (1,0)
  have nx : x≠o := fun eq => K.ne (congrArg Prod.fst eq)
  have nr : R x≠o := fun eq => w.py 1 (by decide) hq x o nx
    (eq.trans (w.right 1 hq).zero.symm)
  have diff : Ray x (R x) → Ray x (S (R x)) → False := fun u v =>
    s.free (R x) nr ⟨1,by omega⟩ (by change (1:Nat) ≠ 0;decide) (chain K (sym K u) v)
  refine ⟨p,hp,?_⟩
  intro t ht
  have eq : t.1=p.1 := by
    by_cases a : t.1 = true
    · by_cases b : p.1 = true
      · exact a.trans b.symm
      exact False.elim (diff ⟨_,p.2.property,by simpa [b] using hp x⟩
        ⟨_,t.2.property,by simpa [a] using ht x⟩)
    by_cases b : p.1 = true
    · exact False.elim (diff ⟨_,t.2.property,by simpa [a] using ht x⟩
        ⟨_,p.2.property,by simpa [b] using hp x⟩)
    simp_all only [Bool.not_eq_true]
  apply Prod.ext eq
  apply Subtype.ext
  have a := ht x
  rw [eq,hp x] at a
  exact K.cancel _ _ 1 K.ne (congrArg Prod.fst a.symm)
#print axioms counted
end Planes
