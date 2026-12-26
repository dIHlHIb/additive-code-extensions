import Rigidity
open Rigidity Rigidity.F
namespace Extension
set_option autoImplicit false

-- The second message is written with block i in the basis S^i.
-- A linear map on the twisted code is then semilinear on those inputs.
def S (v : W) : W := (v.2,v.1+w*v.2)
inductive J | first | second | third deriving DecidableEq
open J
instance : ∀ p : J → Prop, [DecidablePred p] → Decidable (∃ x, p x) :=
  fun p _ => decidable_of_iff (p first ∨ p second ∨ p third)
    ⟨by rintro (h|h|h); exact ⟨first,h⟩; exact ⟨second,h⟩; exact ⟨third,h⟩,
     by rintro ⟨x,h⟩; cases x; exact .inl h; exact .inr (.inl h); exact .inr (.inr h)⟩
def rotation (i : J) (v : W) := match i with
  | first => S v
  | second => S (S v)
  | third => S (S (S v))

def Linear (t : Bool) (f : W → W) :=
  f O = O ∧ ∀ a x y, f (ad (sm a x) y) = ad (sm (if t then bar a else a) (f x)) (f y)

abbrev Blocks := Option J → W → W
def Pure (f : Blocks) := ∀ (i : J) (x y : W), x ≠ y → f none x ≠ f (some i) y
def Mixed (f g : Blocks) := ∀ i c v, c ≠ (0:F) → v ≠ O →
  f (some i) (sm c (rotation i v)) ≠ g (some i) v

def Pass (t : Bool) (f g : Blocks) :=
  (∀ k, Linear false (f k)) ∧ (∀ k, Linear t (g k)) ∧ Pure f ∧ Pure g ∧ Mixed f g

def identity : Blocks := fun _ v => v
theorem success : Pass false identity identity := by
  have H : ∀ x y : F, (x,y) ≠ O → ∀ c : F, c ≠ 0 →
      sm c (rotation first (x,y)) ≠ (x,y) ∧
      sm c (rotation second (x,y)) ≠ (x,y) ∧
      sm c (rotation third (x,y)) ≠ (x,y) := by decide +kernel
  refine ⟨fun _ => ⟨rfl,fun _ _ _ => rfl⟩,fun _ => ⟨rfl,fun _ _ _ => rfl⟩,
          fun _ _ _ h => h,fun _ _ _ h => h,?_⟩
  rintro i c ⟨x,y⟩ hc hv
  have h := H x y hv c hc
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def Inj (f : W → W) := ∀ x y, f x = f y → x = y
def Onto (f : W → W) := ∀ y, ∃ x, f x = y

def allW := [z,e,w,b].flatMap fun x => [z,e,w,b].map fun y => (x,y)
theorem inj_onto {f : W → W} (hf : Inj f) : Onto f := by
  have count (L R : List W) (h : L.Nodup) (sub : ∀ v ∈ L, f v ∈ R) :
      L.length ≤ R.length := by
    induction L generalizing R with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
      have he := List.length_erase_of_mem (sub a (by simp))
      have hne : R ≠ [] := by
        have hm := sub a (by simp)
        intro hh; rw [hh] at hm; contradiction
      have hn := List.length_pos_iff.mpr hne
      have le := ih (R.erase (f a)) hl (by
        intro v hv
        have hh : f v ≠ f a := fun eq => ha ((hf v a eq) ▸ hv)
        exact (List.mem_erase_of_ne hh).mpr (sub v (by simp [hv])))
      simp only [List.length_cons]
      omega
  have full (u : W) : u ∈ allW := by
    rcases u with ⟨x,y⟩; cases x <;> cases y <;> decide
  intro y
  apply Classical.byContradiction
  intro bad
  have lt := count allW (allW.erase y) (by decide) (by
    intro v _
    exact (List.mem_erase_of_ne (fun h => bad ⟨v,h⟩)).mpr (full _))
  rw [List.length_erase_of_mem (full y)] at lt
  have hl : allW.length = 16 := by decide
  omega

theorem injective {f : Blocks} {t} (h : ∀ k, Linear t (f k)) (p : Pure f) :
    Inj (f none) := by
  intro x y eq
  have aux : ∀ a c : F, a+c=0 → a=c := by decide
  have az : ∀ a : F, a+a=0 := by decide
  have one : ∀ a : F, a*1=a ∧ 1*a=a := by decide
  have mul1 (v : W) : sm (if t then bar 1 else 1) v = v := by
    cases t <;> exact Prod.ext (one _).2 (one _).2
  have add1 (v : W) : sm 1 v = v := Prod.ext (one _).2 (one _).2
  have H := (h none).2 1 x y
  rw [mul1,add1,eq] at H
  have h0 : ad (f none y) (f none y) = O := Prod.ext (az _) (az _)
  rw [h0, ← (h (some first)).1] at H
  have hxy : ad x y = O := Classical.byContradiction fun hn => p first _ _ hn H
  exact Prod.ext (aux _ _ (congrArg Prod.fst hxy)) (aux _ _ (congrArg Prod.snd hxy))

theorem forced {f : Blocks} {t} (h : ∀ k, Linear t (f k)) (p : Pure f)
    (i : J) (v : W) : f (some i) v = f none v := by
  obtain ⟨x,he⟩ := inj_onto (injective h p) (f (some i) v)
  have hx : x = v := Classical.byContradiction fun hn => p i _ _ hn he
  subst x; exact he.symm

-- A genuine Frobenius twist must hit a forbidden projective direction
-- or vanish on a nonzero vector. Includes singular basis images.
def Hit (u v p : W) : Prop :=
  ∃ i : J, ∃ c : F, ad (sm (bar p.1) u) (sm (bar p.2) v) = sm c (rotation i p)
instance (u v p : W) : Decidable (Hit u v p) := by unfold Hit; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem hit (u v : W) : ∃ p : W, p ≠ O ∧ Hit u v p := by
  have H : ∀ a l d r : F,
      Hit (a,l) (d,r) (e,z) ∨ Hit (a,l) (d,r) (z,e) ∨
      Hit (a,l) (d,r) (e,e) ∨ Hit (a,l) (d,r) (e,w) ∨ Hit (a,l) (d,r) (e,b) := by
    decide +kernel
  rcases H u.1 u.2 v.1 v.2 with h|h|h|h|h
  · exact ⟨(e,z),by decide,h⟩
  · exact ⟨(z,e),by decide,h⟩
  · exact ⟨(e,e),by decide,h⟩
  · exact ⟨(e,w),by decide,h⟩
  · exact ⟨(e,b),by decide,h⟩

theorem lin_pair {f : W → W} {t : Bool} (h : Linear t f) (a c : F) (x y : W) :
    f (ad (sm a x) (sm c y)) =
      ad (sm (if t then bar a else a) (f x)) (sm (if t then bar c else c) (f y)) := by
  have az : ∀ l : F, l+0=l := by decide
  have h0 (v : W) : ad v O = v := Prod.ext (az _) (az _)
  have H := h.2 c y O
  rw [h.1,h0,h0] at H
  rw [h.2,H]

theorem failure (f g : Blocks) : ¬ Pass true f g := by
  rintro ⟨hf,hg,p,q,mix⟩
  have I := injective hf p
  obtain ⟨u,hu⟩ := inj_onto I (g none (e,z))
  obtain ⟨v,hv⟩ := inj_onto I (g none (z,e))
  obtain ⟨x,hx,j,c,hc⟩ := hit u v
  have decomp : ad (sm x.1 (e,z)) (sm x.2 (z,e)) = x := by
    rcases x with ⟨l,r⟩; cases l <;> cases r <;> rfl
  have E : f none (sm c (rotation j x)) = g none x := by
    have L := lin_pair (hg none) x.1 x.2 (e,z) (z,e)
    rw [decomp] at L
    rw [← hc,lin_pair (hf none),hu,hv]
    exact L.symm
  by_cases h : c = 0
  · subst c
    have zero : ∀ r : F, 0*r=0 := by decide
    have h0 : sm 0 (rotation j x) = O := Prod.ext (zero _) (zero _)
    rw [h0,(hf none).1,← (hg none).1] at E
    exact hx (injective hg q _ _ E.symm)
  · apply mix j c x h hx
    rw [forced hf p,forced hg q]
    exact E

theorem dichotomy (t : Bool) : (∃ f g, Pass t f g) ↔ t = false := by
  cases t
  · exact ⟨fun _ => rfl,fun _ => ⟨identity,identity,success⟩⟩
  · constructor
    · rintro ⟨f,g,h⟩; exact False.elim (failure _ _ h)
    · intro h; contradiction

#print axioms success
#print axioms failure
#print axioms dichotomy
end Extension
