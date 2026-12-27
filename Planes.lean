import Cycle
namespace Planes
open Cycle
variable {F : Type} [Zero F] [OfNat F 1] [Add F] [Mul F]
abbrev W (F : Type) := F × F
def o : W F := (0,0)
def sm (c : F) (v : W F) : W F := (c*v.1,c*v.2)
def plus (x y : W F) : W F := (x.1+y.1,x.2+y.2)

-- Only the finite-field laws used below.
structure Field (F : Type) [Zero F] [OfNat F 1] [Add F] [Mul F] where
  elems : List F
  all : ∀ a, a ∈ elems
  distinct : elems.Nodup
  ne : (1:F) ≠ 0
  unit : ∀ a : F, 1*a=a ∧ a*1=a ∧ a*0=0 ∧ 0*a=0 ∧ 0+a=a ∧ a+0=a
  acomm : ∀ a b : F, a+b=b+a
  aassoc : ∀ a b c : F, (a+b)+c=a+(b+c)
  acancel : ∀ a b c : F, a+b=a+c → b=c
  trans : ∀ a b : F, ∃ c, a+c=b
  assoc : ∀ a b c : F, (a*b)*c=a*(b*c)
  comm : ∀ a b : F, a*b=b*a
  dist : ∀ a b c : F, a*(b+c)=a*b+a*c
  cancel : ∀ a b c : F, c ≠ 0 → a*c=b*c → a=b
  nz : ∀ a b : F, a ≠ 0 → b ≠ 0 → a*b ≠ 0
  div : ∀ a b : F, a ≠ 0 → ∃ c, c*a=b

structure Semi (σ : F → F) (f : W F → W F) : Prop where
  zero : f o = o
  add : ∀ x y, f (plus x y) = plus (f x) (f y)
  scale : ∀ a x, f (sm a x) = sm (σ a) (f x)

def Inj {α : Type} (f : α → α) := ∀ x y, f x = f y → x=y
def Onto {α : Type} (f : α → α) := ∀ y, ∃ x, f x = y
def Ray (x y : W F) := ∃ c, c ≠ 0 ∧ y = sm c x

variable (K : Field F) {σ : F → F} {f g S : W F → W F}

structure Singer (q : Nat) (S : W F → W F) : Prop where
  linear : Semi id S
  inj : Inj S
  reach : ∀ x y, x ≠ o → y ≠ o → ∃ i : Fin (q+1), Ray (step S i.val x) y
  period : ∀ x, x ≠ o → Ray x (step S (q+1) x)
  free : ∀ x, x ≠ o → ∀ i : Fin (q+1), i.val ≠ 0 → ¬Ray x (step S i.val x)

theorem onto {α : Type} (l : List α) (all : ∀ x, x ∈ l)
    (nodup : l.Nodup) {f : α → α} (inj : Inj f) : Onto f := by
  classical
  have count (L R : List α) (h : L.Nodup) (sub : ∀ v ∈ L, f v ∈ R) :
      L.length ≤ R.length := by
    induction L generalizing R with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
      have he := List.length_erase_of_mem (sub a (by simp))
      have hn := List.length_pos_of_mem (sub a (by simp))
      have le := ih (R.erase (f a)) hl (by
        intro v hv
        have hh : f v ≠ f a := fun eq => ha ((inj v a eq) ▸ hv)
        exact (List.mem_erase_of_ne hh).mpr (sub v (by simp [hv])))
      simp only [List.length_cons];omega
  intro y
  apply Classical.byContradiction;intro bad
  have h := count l (l.erase y) nodup (fun v _ =>
    (List.mem_erase_of_ne (fun e => bad ⟨v,e⟩)).mpr (all _))
  have := List.length_pos_of_mem (all y)
  rw [List.length_erase_of_mem (all y)] at h;omega

-- Derive a finite enumeration of the plane without a cardinality assumption.
theorem planeOnto (inj : Inj f) (K : Field F) : Onto f := by
  classical
  let l := K.elems.flatMap fun a => K.elems.map (a,·)
  have all (v : W F) : v ∈ l := by
    obtain ⟨a,b⟩ := v
    exact List.mem_flatMap.mpr ⟨a,K.all a,List.mem_map.mpr ⟨b,K.all b,rfl⟩⟩
  have thin (L : List (W F)) : ∃ t : List (W F), t.Nodup ∧ ∀ x ∈ L, x ∈ t := by
    induction L with
    | nil => exact ⟨[], by simp⟩
    | cons a L ih =>
      obtain ⟨t,nt,st⟩ := ih
      by_cases ha : a ∈ t
      · refine ⟨t,nt,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | h
        · exact ha
        · exact st _ h
      · refine ⟨a::t,List.nodup_cons.mpr ⟨ha,nt⟩,?_⟩
        intro b hb
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right (st _))
  obtain ⟨t,nt,st⟩ := thin l
  exact onto t (fun v => st v (all v)) nt inj

include K
theorem reflRay (x : W F) : Ray x x :=
  ⟨1,K.ne,Prod.ext (K.unit _).1.symm (K.unit _).1.symm⟩
theorem smsm (a b : F) (v : W F) : sm a (sm b v) = sm (a*b) v :=
  Prod.ext (K.assoc ..).symm (K.assoc ..).symm

theorem chain {u v w : W F} (h : Ray u v) (l : Ray v w) : Ray u w := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := l
  exact ⟨b*a,K.nz _ _ hb ha,smsm K ..⟩

theorem sym {u v : W F} (h : Ray u v) : Ray v u := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb⟩ := K.div _ 1 ha
  have nz : b ≠ 0 := fun e => K.ne (hb.symm.trans (by rw [e,(K.unit a).2.2.2.1]))
  exact ⟨b,nz,by rw [smsm K,hb];exact Prod.ext (K.unit _).1.symm (K.unit _).1.symm⟩

omit K [OfNat F 1] in
theorem mapRay (σnz : ∀ a, a ≠ 0 → σ a ≠ 0) (h : Semi σ f) {x y} (p : Ray x y) :
    Ray (f x) (f y) := by
  obtain ⟨c,hc,rfl⟩ := p
  exact ⟨_,σnz _ hc,h.scale ..⟩

omit K [OfNat F 1] in
theorem reflectRay (sp : Onto σ) (sz : σ 0=0) (h : Semi σ f)
    (inj : Inj f) {x y} (p : Ray (f x) (f y)) : Ray x y := by
  obtain ⟨c,hc,e⟩ := p
  obtain ⟨b,rfl⟩ := sp c
  exact ⟨b,fun hb => hc (by rw [hb,sz]),inj _ _ (by rw [h.scale,e])⟩

theorem scalar (h : Semi σ f) (fixed : ∀ x, x ≠ o → Ray x (f x)) :
    ∃ c : F, c ≠ 0 ∧ (∀ x, f x = sm c x) ∧ ∀ a, σ a = a := by
  let u : W F := (1,0)
  let v : W F := (0,1)
  obtain ⟨c,nc,hc⟩ := fixed u (fun e => K.ne (congrArg Prod.fst e))
  obtain ⟨d,nd,hd⟩ := fixed v (fun e => K.ne (congrArg Prod.snd e))
  have hv (a : F) : f (1,a) = (c,σ a*d) := by
    have e : plus u (sm a v) = (1,a) := by
      simp [u,v,plus,sm,(K.unit a).2.2.1,(K.unit a).2.1,(K.unit 0).2.2.2.2.2,
        (K.unit 1).2.2.2.2.2,(K.unit a).2.2.2.2.1]
    rw [←e,h.add,h.scale,hc,hd]
    simp [u,v,plus,sm,(K.unit c).2.1,(K.unit c).2.2.1,(K.unit d).2.1,
      (K.unit d).2.2.1,(K.unit (σ a)).2.2.1,(K.unit c).2.2.2.2.2,
      (K.unit (σ a*d)).2.2.2.2.1]
  have same : c=d := by
    obtain ⟨r,_,hr⟩ := fixed (plus u v) (by
      intro e;have : (1:F)+0=0 := congrArg Prod.fst e
      exact K.ne ((K.unit _).2.2.2.2.2.symm.trans this))
    rw [h.add,hc,hd] at hr
    simp only [u,v,plus,sm,Prod.mk.injEq,(K.unit c).2.1,(K.unit d).2.1,
      (K.unit c).2.2.1,(K.unit d).2.2.1,(K.unit 1).2.2.2.2.2,
      (K.unit 1).2.2.2.2.1,(K.unit r).2.1,(K.unit c).2.2.2.2.2,(K.unit d).2.2.2.2.1] at hr
    exact hr.1.trans hr.2.symm
  subst d
  have sig (a) : σ a=a := by
    obtain ⟨r,_,hr⟩ := fixed (1,a) (fun e => K.ne (congrArg Prod.fst e))
    rw [hv] at hr
    simp only [sm,Prod.mk.injEq,(K.unit r).2.1] at hr
    exact K.cancel _ _ _ nc (hr.2.trans (by rw [←hr.1,K.comm]))
  refine ⟨c,nc,?_,sig⟩
  rintro ⟨a,b⟩
  have decomp : plus (sm a u) (sm b v) = (a,b) := by
    simp [plus,sm,u,v,(K.unit a).2.1,(K.unit a).2.2.1,(K.unit b).2.1,(K.unit b).2.2.1,
      (K.unit a).2.2.2.2.2,(K.unit b).2.2.2.2.1]
  rw [←decomp,h.add,h.scale,h.scale,hc,hd,sig,sig,smsm K,smsm K,K.comm a c,K.comm b c]
  exact Prod.ext (by dsimp [plus,sm];rw [K.dist,K.assoc,K.assoc])
    (by dsimp [plus,sm];rw [K.dist,K.assoc,K.assoc])
end Planes
