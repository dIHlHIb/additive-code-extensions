import Planes
namespace Planes
open Cycle
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Mul F]
  (K : Field F) {q : Nat} {S R : W F → W F} {σ : F → F}

abbrev Blocks (F : Type) := Nat → W F → W F
-- On the second side the variables are the paper's Z. Use opposite
-- signs on the two terms of a cancellation, also in odd characteristic.
def Pure (q : Nat) (f : Blocks F) :=
  ∀ i, 0<i → i<q → ∀ x y, x≠y → f 0 x ≠ f i y
def Mixed (q : Nat) (S : W F → W F) (f g : Blocks F) :=
  ∀ i, 0<i → i<q → ∀ v, v≠o → ∀ c : F, c≠0 →
    f i (sm c (step S i v)) ≠ g i v
structure Pass (q : Nat) (S : W F → W F) (σ : F → F) (f g : Blocks F) : Prop where
  left : ∀ i, i<q → Semi id (f i)
  right : ∀ i, i<q → Semi σ (g i)
  px : Pure q f
  py : Pure q g
  mix : Mixed q S f g

include K
theorem force {f : Blocks F} (hq : 2 ≤ q) (lin : ∀ i, i<q → Semi σ (f i))
    (pure : Pure q f) :
    Inj (f 0) ∧ Onto (f 0) ∧ ∀ i, i<q → f i=f 0 := by
  have inj : Inj (f 0) := by
    intro x y eq
    obtain ⟨a,ha⟩ := K.trans x.1 y.1
    obtain ⟨b,hb⟩ := K.trans x.2 y.2
    have e : plus x (a,b) = y := Prod.ext ha hb
    have h := (lin 0 (by omega)).add x (a,b)
    rw [e,←eq] at h
    have z : f 0 (a,b) = o :=
      Prod.ext (K.acancel _ _ _ ((congrArg Prod.fst h).symm.trans
        (K.unit _).2.2.2.2.2.symm)) (K.acancel _ _ _ ((congrArg Prod.snd h).symm.trans
        (K.unit _).2.2.2.2.2.symm))
    by_cases ho : (a,b) = o
    · rw [ho] at e
      exact (Prod.ext (K.unit x.1).2.2.2.2.2.symm (K.unit x.2).2.2.2.2.2.symm).trans e
    exact False.elim (pure 1 (by decide) hq _ _ ho (z.trans (lin 1 hq).zero.symm))
  have sur := planeOnto inj K
  refine ⟨inj,sur,?_⟩
  intro i hi
  by_cases ht : i=0
  · rw [ht]
  funext y
  obtain ⟨x,h⟩ := sur (f i y)
  have : x=y := Classical.byContradiction (fun ne => pure i (by omega) hi x y ne h)
  exact h.symm.trans (congrArg _ this)

theorem alternatives (hq : 2 ≤ q) (s : Singer q S)
    (sj : Inj σ) (sz : σ 0=0) (r : Semi σ R) (ri : Inj R)
    (avoid : ∀ x, x ≠ o → ∀ i, 0 < i → i < q → ¬Ray (step S i x) (R x)) :
    (∀ a, σ a=a) ∧ ∃ c : F, c≠0 ∧
      ((∀ x, R x = sm c x) ∨ (∀ x, S (R x) = sm c x)) := by
  have pair (x) (nx : x ≠ o) : Ray x (R x) ∨ Ray x (S (R x)) := by
    obtain ⟨⟨i,hi⟩,h⟩ := s.reach x (R x) nx (fun e => nx (ri _ _ (e.trans r.zero.symm)))
    change Ray (step S i x) (R x) at h
    by_cases start : i=0
    · subst i; exact .inl h
    by_cases stop : i=q
    · subst i
      exact .inr (chain K (s.period x nx) (mapRay (fun _ e => e) s.linear h))
    exact False.elim (avoid x nx i (by omega) (by omega) h)
  by_cases existsFixed : ∃ x, x≠o ∧ Ray x (R x)
  · obtain ⟨x,nx,fx⟩ := existsFixed
    have all (i) : step S i x ≠ o ∧ Ray (step S i x) (R (step S i x)) := by
      induction i with
      | zero => exact ⟨nx,fx⟩
      | succ i ih =>
        let y := step S i x
        have ny : y ≠ o := ih.1
        have ns : S y ≠ o := fun e => ny (s.inj _ _ (e.trans s.linear.zero.symm))
        refine ⟨ns,?_⟩
        rcases pair (S y) ns with h|h
        · exact h
        have a := reflectRay (fun b => ⟨b,rfl⟩) rfl s.linear s.inj h
        have b := reflectRay (onto K.elems K.all K.distinct sj) sz r ri
          (chain K (sym K ih.2) a)
        exact False.elim (s.free y ny ⟨1,by omega⟩ (by change (1:Nat) ≠ 0; decide) b)
    have each (y) (ny : y≠o) : Ray y (R y) := by
      obtain ⟨i,l⟩ := s.reach x y nx ny
      exact chain K (sym K l) (chain K (all i.val).2
        (mapRay (fun a na e => na (sj _ _ (e.trans sz.symm))) r l))
    obtain ⟨c,hc,k,h⟩ := scalar K r each
    exact ⟨h,c,hc,.inl k⟩
  · have rs : Semi σ (S ∘ R) := by
      constructor
      · simp only [Function.comp_apply,r.zero,s.linear.zero]
      · intro x y; simp only [Function.comp_apply,r.add,s.linear.add]
      · intro a x; simp only [Function.comp_apply,r.scale,s.linear.scale,id]
    obtain ⟨c,hc,k,h⟩ := scalar K rs (fun x nx =>
      (pair x nx).resolve_left (fun h => existsFixed ⟨x,nx,h⟩))
    exact ⟨h,c,hc,.inr k⟩


theorem normalize (hq : 2 ≤ q) (s : Singer q S) (sj : Inj σ) (sz : σ 0=0)
    {f g : Blocks F} (p : Pass q S σ f g) :
    (∀ a, σ a=a) ∧ ∃ R : W F → W F, (∀ x, f 0 (R x)=g 0 x) ∧
      ∃ c : F, c≠0 ∧ ((∀ x, R x=sm c x) ∨ (∀ x, S (R x)=sm c x)) := by
  obtain ⟨fi,fo,ff⟩ := force K hq p.left p.px
  obtain ⟨gi,_,gg⟩ := force K hq p.right p.py
  let R := fun x => Classical.choose (fo (g 0 x))
  have e (x) : f 0 (R x) = g 0 x := Classical.choose_spec (fo (g 0 x))
  have l := p.left 0 (by omega)
  have t := p.right 0 (by omega)
  have r : Semi σ R := by
    constructor
    · apply fi;rw [e,t.zero,l.zero]
    · intro x y;apply fi;rw [e,l.add,t.add,e,e]
    · intro a x;apply fi;rw [e,l.scale,t.scale,e];rfl
  have ri : Inj R := fun x y h => gi _ _ (by rw [←e,←e,h])
  have av (x) (nx : x≠o) (i) (lo : 0<i) (hi : i<q) : ¬Ray (step S i x) (R x) := by
    rintro ⟨c,nc,ec⟩
    apply p.mix i lo hi x nx c nc
    rw [ff i hi,gg i hi,←ec,e]
  obtain ⟨h,w⟩ := alternatives K hq s sj sz r ri av
  exact ⟨h,R,e,w⟩

theorem extensionTests (hq : 2 ≤ q) (s : Singer q S) (sj : Inj σ) (sz : σ 0=0) :
    (∃ f g, Pass q S σ f g) ↔ ∀ a, σ a=a := by
  constructor
  · rintro ⟨f,g,p⟩;exact (normalize K hq s sj sz p).1
  intro h
  have : σ=id := funext h
  subst σ
  have l : Semi (id : F → F) (id : W F → W F) := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨fun _ => id,fun _ => id,fun _ _ => l,fun _ _ => l,
    fun _ _ _ _ _ ne => ne,fun _ _ _ _ _ ne => ne,?_⟩
  intro i lo hi x nx c nc eq
  exact s.free x nx ⟨i,by omega⟩ (Nat.ne_of_gt lo) (sym K ⟨c,nc,eq.symm⟩)
#print axioms force
#print axioms alternatives
#print axioms normalize
#print axioms extensionTests
end Planes
