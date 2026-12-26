import Std

/-! A four-coordinate counterexample. Coordinates 0, 1, w, vertical.
Projective points are represented by arbitrary nonzero vectors. -/
namespace Rigidity
set_option autoImplicit false
inductive F | z | e | w | b deriving DecidableEq, Repr
open F
def plus : F → F → F
  | z,x | x,z => x
  | e,e | w,w | b,b => z
  | e,w | w,e => b
  | e,b | b,e => w
  | w,b | b,w => e
def times : F → F → F
  | z,_ | _,z => z
  | e,x | x,e => x
  | w,w => b
  | w,b | b,w => e
  | b,b => w
def bar (a : F) := times a a
instance : Zero F := ⟨z⟩
instance : OfNat F 1 := ⟨e⟩
instance : Add F := ⟨plus⟩
instance : Mul F := ⟨times⟩
instance : ∀ p : F → Prop, [DecidablePred p] → Decidable (∀ x, p x) :=
  fun p _ => decidable_of_iff (p z ∧ p e ∧ p w ∧ p b)
    ⟨fun h x => by cases x; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2,
     fun h => ⟨h z,h e,h w,h b⟩⟩
instance : ∀ p : F → Prop, [DecidablePred p] → Decidable (∃ x, p x) :=
  fun p _ => decidable_of_iff (p z ∨ p e ∨ p w ∨ p b)
    ⟨by rintro (h|h|h|h); exact ⟨z,h⟩; exact ⟨e,h⟩; exact ⟨w,h⟩; exact ⟨b,h⟩,
     by rintro ⟨x,h⟩; cases x; exact .inl h; exact .inr (.inl h);
        exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h))⟩

-- b as a coordinate index denotes the vertical direction.
abbrev I := F
abbrev W := F × F
abbrev V := W × W
def O : W := (0,0)
def Z : V := (O,O)
def sm (a : F) (u : W) : W := (a*u.1,a*u.2)
def ad (u v : W) : W := (u.1+v.1,u.2+v.2)
def scale (a : F) (x : V) : V := (sm a x.1,sm a x.2)
def add (x y : V) : V := (ad x.1 y.1,ad x.2 y.2)
def flip (u : W) : W := (u.1, bar u.2)
def tau (x : V) : V := (flip x.1,flip x.2)
def code (t : Bool) (x : V) (i : I) : W :=
  if i = b then x.1 else ad x.2 (i*x.1.1, (if t then bar i else i)*x.1.2)

theorem field_checks :
    (0 : F) ≠ 1 ∧ (∀ a : F, a+0=a ∧ a+a=0 ∧ a*1=a ∧ a*0=0 ∧
      (a≠0 → a * bar a = 1) ∧ bar (bar a) = a) ∧
    (∀ a d : F, a+d=d+a ∧ a*d=d*a) ∧
    (∀ a d c : F, a+(d+c)=a+d+c ∧ a*(d*c)=a*d*c ∧ a*(d+c)=a*d+a*c) := by
  decide

theorem flip_twice (u : W) : flip (flip u) = u := by
  rcases u with ⟨a,d⟩; cases d <;> rfl
theorem tau_twice (x : V) : tau (tau x) = x :=
  Prod.ext (flip_twice x.1) (flip_twice x.2)
theorem equivalent (x : V) (i : I) : code true (tau x) i = flip (code false x i) := by
  have h : ∀ a c t : F, bar a + bar t * bar c = bar (a+t*c) := by decide
  unfold code
  split
  · rfl
  · exact Prod.ext rfl (h x.2.2 x.1.2 i)

theorem linear (t : Bool) (x y : V) (a : F) (i : I) :
    code t (add (scale a x) y) i = ad (sm a (code t x i)) (code t y i) := by
  have h : ∀ l m n r s u : F, (l*m+n)+u*(l*r+s) = l*(m+u*r)+(n+u*s) := by
    intro l m n r s u
    have A := field_checks.2.2.2
    have C := field_checks.2.2.1
    rw [(A u _ _).2.2, (A l _ _).2.2, (A u l r).2.1, (C u l).2, ← (A l u r).2.1]
    rw [← (A _ _ _).1, ← (A _ _ _).1, (A n _ _).1, (C n _).1, ← (A _ n _).1]
  unfold code
  split
  · rfl
  · exact Prod.ext (h _ _ _ _ _ _) (h _ _ _ _ _ _)

def dir (i : I) : W := if i = b then (0,1) else (1,i)
def tensor (d u : W) : V := (sm d.1 u, sm d.2 u)
def ray (i : I) (u : W) := tensor (dir i) u
theorem ray_kernel (i : I) (u : W) : code false (ray i u) i = O := by
  have h : ∀ j a : F, (dir j).2*a+j*((dir j).1*a) = 0 ∨ j = b := by decide
  by_cases hi : i = b
  · subst i; rcases u with ⟨a,d⟩; cases a <;> cases d <;> rfl
  · unfold code; rw [if_neg hi]
    exact Prod.ext ((h i u.1).resolve_right hi) ((h i u.2).resolve_right hi)
theorem ray_ne (i : I) (u : W) (hu : u ≠ O) : ray i u ≠ Z := by
  have hh : ∀ a : F, (1:F)*a=a := by decide
  have he : sm 1 u = u := Prod.ext (hh _) (hh _)
  intro h
  apply hu
  cases i
  · exact he.symm.trans (congrArg Prod.fst h)
  · exact he.symm.trans (congrArg Prod.fst h)
  · exact he.symm.trans (congrArg Prod.fst h)
  · exact he.symm.trans (congrArg Prod.snd h)

theorem param (i : I) (x : V) (hx : x ≠ Z) (h : code false x i = O) :
    ∃ u, u ≠ O ∧ x = ray i u := by
  have hh : ∀ a : F, (1:F)*a=a := by decide
  have he (u : W) : sm 1 u = u := Prod.ext (hh _) (hh _)
  by_cases hi : i = b
  · subst i
    have H : x.1 = O := h
    have h0 : ∀ a : F, 0*a=0 := by decide
    have hs : O = sm 0 x.2 := Prod.ext (h0 _).symm (h0 _).symm
    exact ⟨x.2,fun heq => hx (Prod.ext H heq),Prod.ext (H.trans hs) (he x.2).symm⟩
  · unfold code at h; rw [if_neg hi] at h
    have eq : ∀ a c : F, a+c=0 → a=c := by decide
    have H : x.2 = sm i x.1 := Prod.ext (eq _ _ (congrArg Prod.fst h))
                                          (eq _ _ (congrArg Prod.snd h))
    refine ⟨x.1,?_,?_⟩
    · intro h0
      apply hx
      rw [h0] at H
      have h1 : sm i O = O := by cases i <;> rfl
      exact Prod.ext h0 (H.trans h1)
    · unfold ray dir; rw [if_neg hi]; exact Prod.ext (he _).symm H

def InSpan (x y v : V) := ∃ a c, v = add (scale a x) (scale c y)
theorem ruled (i j k : I) (h : i ≠ j) (u : W) :
    InSpan (ray i u) (ray j u) (ray k u) := by
  have H : ∀ l m n : I, l ≠ m → ∃ a c : F, dir n = ad (sm a (dir l)) (sm c (dir m)) := by
    decide
  obtain ⟨a,c,hac⟩ := H i j k h
  refine ⟨a,c,?_⟩
  have aux : ∀ l m n r s : F, (l*m+n*r)*s=l*(m*s)+n*(r*s) := by
    intro l m n r s
    have A := field_checks.2.2.2
    have C := field_checks.2.2.1
    rw [(C _ s).2, (A s _ _).2.2, (C s _).2, (C s _).2, (A l m s).2.1, (A n r s).2.1]
  unfold ray; rw [hac]
  exact Prod.ext (Prod.ext (aux _ _ _ _ _) (aux _ _ _ _ _))
                 (Prod.ext (aux _ _ _ _ _) (aux _ _ _ _ _))

-- If a transversal through the chosen vertical point also meets K_0,
-- each further meeting puts a condition on the same pair (s,t).
theorem meeting (d s t i : F) (hi : i ≠ b) (v : V) (hv : v ≠ Z)
    (hk : code true v i = O) (hs : InSpan (O,(d,d)) ((s,t),O) v) :
    ∃ c : F, c ≠ 0 ∧ (s,t) ≠ O ∧ i * (c*s) = bar i * (c*t) := by
  obtain ⟨a,c,rfl⟩ := hs
  have norm : ∀ l m n : F, l*0+m*n=m*n ∧ m*n+l*0=m*n := by decide
  have E : add (scale a (O,(d,d))) (scale c ((s,t),O)) =
      ((c*s,c*t),(a*d,a*d)) :=
    Prod.ext (Prod.ext (norm a c s).1 (norm a c t).1)
             (Prod.ext (norm c a d).2 (norm c a d).2)
  rw [E] at hv hk
  unfold code at hk; rw [if_neg hi] at hk
  have eq : ∀ l m : F, l+m=0 → l=m := by decide
  have h1 : a*d = i*(c*s) := eq _ _ (congrArg Prod.fst hk)
  have h2 : a*d = bar i*(c*t) := eq _ _ (congrArg Prod.snd hk)
  have hn : (c*s,c*t) ≠ O := by
    intro H
    have H1 : c*s = 0 := congrArg Prod.fst H
    rw [H1, (field_checks.2.1 i).2.2.2.1] at h1
    exact hv (Prod.ext H (Prod.ext h1 h1))
  have h0 : ∀ l : F, 0*l=0 ∧ l*0=0 := by decide
  refine ⟨c,?_,?_,h1.symm.trans h2⟩
  · rintro rfl
    exact hn (Prod.ext (h0 _).1 (h0 _).1)
  · intro H
    have e1 : s = 0 := congrArg Prod.fst H
    have e2 : t = 0 := congrArg Prod.snd H
    rw [e1,e2] at hn
    exact hn (Prod.ext (h0 _).2 (h0 _).2)

-- Necessary properties of a lift of a projective collineation.
-- We only need one target point in its image, and forward incidences.
def Carries (f : V → V) (p : I → I) : Prop :=
  (∀ i, ∃ j, p j = i) ∧
  (∀ v, v ≠ Z → f v ≠ Z) ∧
  (∃ v d, v ≠ Z ∧ f v = (O,(d,d))) ∧
  (∀ v i, v ≠ Z → (code false v i = O ↔ code true (f v) (p i) = O)) ∧
  (∀ x y v, x ≠ Z → y ≠ Z → v ≠ Z → InSpan x y v → InSpan (f x) (f y) (f v))

theorem no_collineation (f : V → V) (p : I → I) : ¬ Carries f p := by
  rintro ⟨hp,hn,⟨x,d,hx,hd⟩,hk,hs⟩
  obtain ⟨i,hi⟩ := hp b
  obtain ⟨j,hj⟩ := hp z
  have hij : i ≠ j := by intro h; rw [h,hj] at hi; contradiction
  have hx0 := (hk x i hx).mpr (by rw [hd,hi]; rfl)
  obtain ⟨u,hu,rfl⟩ := param i x hx hx0
  have rayImage (k : I) : code true (f (ray k u)) (p k) = O :=
    (hk _ _ (ray_ne k u hu)).mp (ray_kernel k u)
  have hy := rayImage j
  rw [hj] at hy
  generalize hfy : f (ray j u) = y at hy
  rcases y with ⟨⟨s,t⟩,⟨l,m⟩⟩
  have red : ∀ r a : F, r+z*a=0 → r=0 := by decide
  have hl : l = 0 := red _ _ (congrArg Prod.fst hy)
  have hm : m = 0 := red _ _ (congrArg Prod.snd hy)
  rw [hl,hm] at hfy
  have meet (a : F) (ha : a ≠ b) :
      ∃ c : F, c ≠ 0 ∧ (s,t) ≠ O ∧ a * (c*s) = bar a * (c*t) := by
    obtain ⟨k,hk'⟩ := hp a
    have H := rayImage k
    rw [hk'] at H
    have T := hs _ _ _ hx (ray_ne j u hu) (ray_ne k u hu) (ruled i j k hij u)
    rw [hd,hfy] at T
    exact meeting d s t a ha _ (hn _ (ray_ne k u hu)) H T
  obtain ⟨c,hc,hu0,hc'⟩ := meet e (by decide)
  obtain ⟨r,hr,_,hr'⟩ := meet w (by decide)
  have cancel : ∀ a x y : F, a ≠ 0 → e*(a*x)=bar e*(a*y) → x=y := by decide
  have hst := cancel c s t hc hc'
  subst t
  have sep : ∀ a x : F, a ≠ 0 → w*(a*x)=bar w*(a*x) → x=0 := by decide
  exact hu0 (Prod.ext (sep r s hr hr') (sep r s hr hr'))


theorem faithful (t : Bool) (i : I) (u : W) : ∃ x, code t x i = u := by
  by_cases hi : i = b
  · exact ⟨(u,O),by rw [hi]; rfl⟩
  · have h : ∀ a c : F, c+a*0=c := by decide
    refine ⟨(O,u),?_⟩
    unfold code; rw [if_neg hi]; exact Prod.ext (h _ _) (h _ _)

-- Two coordinates determine each scalar pair separately.
def get (t : Bool) (a c i : F) := if i = b then a else c+(if t then bar i else i)*a
set_option maxHeartbeats 1500000 in
theorem recover (t : Bool) (i j : I) (h : i ≠ j) (x y : V)
    (hi : code t x i = code t y i) (hj : code t x j = code t y j) : x = y := by
  have det : ∀ (u : Bool) (k l a c r s : F), k ≠ l →
      get u a c k = get u r s k → get u a c l = get u r s l → a = r ∧ c = s := by
    decide +kernel
  have pair (v : V) (k : I) : code t v k =
      (get false v.1.1 v.2.1 k, get t v.1.2 v.2.2 k) := by
    unfold code get; split <;> rfl
  rw [pair,pair] at hi hj
  have h1 := det false i j x.1.1 x.2.1 y.1.1 y.2.1 h
    (congrArg Prod.fst hi) (congrArg Prod.fst hj)
  have h2 := det t i j x.1.2 x.2.2 y.1.2 y.2.2 h
    (congrArg Prod.snd hi) (congrArg Prod.snd hj)
  exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2 h2.2)

def distance (t : Bool) (x y : V) := ([z,e,w,b].filter fun i => code t x i != code t y i).length
theorem exact_three (t : Bool) :
    (∀ x y, x ≠ y → 3 ≤ distance t x y) ∧ ∃ x y, x ≠ y ∧ distance t x y = 3 := by
  constructor
  · intro x y h
    have H (i j : F) (hi : i ≠ j) (he : code t x i = code t y i)
        (hj : code t x j = code t y j) := h (recover t i j hi x y he hj)
    have aux (p : F → Bool) (hp : ∀ i j, i ≠ j → p i = false → p j = false → False) :
        3 ≤ ([z,e,w,b].filter p).length := by
      have A := hp z e (by decide)
      have B := hp z w (by decide)
      have C := hp z b (by decide)
      have D := hp e w (by decide)
      have E := hp e b (by decide)
      have G := hp w b (by decide)
      cases hz : p z <;> cases he : p e <;> cases hw : p w <;> cases hb : p b <;>
        simp_all [List.filter]
    apply aux
    intro i j hij
    change (code t x i != code t y i) = false → (code t x j != code t y j) = false → False
    simpa using H i j hij
  · refine ⟨Z,(O,(e,z)),by decide,?_⟩
    cases t <;> decide

#print axioms field_checks
#print axioms linear
#print axioms faithful
#print axioms exact_three
#print axioms equivalent
#print axioms tau_twice
#print axioms flip_twice
#print axioms no_collineation
end Rigidity
