import Rigidity

/-! Arbitrary scalar type. Only the identities used by the incidence
argument are required. Vectors are pairs of rows. -/
namespace General
set_option autoImplicit false
structure Laws (K : Type) [Zero K] [OfNat K 1] [Add K] [Mul K] : Prop where
  az : ∀ a : K, a + 0 = a
  za : ∀ a : K, 0 + a = a
  mz : ∀ a : K, a * 0 = 0
  zm : ∀ a : K, 0 * a = 0
  om : ∀ a : K, 1 * a = a
  dist : ∀ a c s : K, (a+c)*s = a*s+c*s
  assoc : ∀ a c s : K, (a*c)*s = a*(c*s)
  cancel : ∀ a x y : K, a ≠ 0 → a*x = a*y → x = y
  rcancel : ∀ a x y : K, a ≠ 0 → x*a = y*a → x = y

abbrev Row (K : Type) := K × K
abbrev Space (K : Type) := Row K × Row K
variable {K I : Type} [Zero K] [OfNat K 1] [Add K] [Mul K]
def o : Row K := (0,0)
def origin : Space K := (o,o)
def sm (a : K) (x : Row K) := (a*x.1,a*x.2)
def ad (x y : Row K) := (x.1+y.1,x.2+y.2)
def comb (a c : K) (x y : Row K) := ad (sm a x) (sm c y)
def line (x y v : Space K) := ∃ a c : K,
    v.1 = comb a c x.1 y.1 ∧ v.2 = comb a c x.2 y.2
def grid (d u : Row K) : Space K := (sm d.1 u, sm d.2 u)
def source (d : I → Row K) (i : I) (x : Space K) := ∃ u, x = grid (d i) u
def targetAt (s t : K) (x : Space K) := x.2 = (s*x.1.1,t*x.1.2)

-- A simple set of projective directions and four specified target flats.
structure Directions (d : I → Row K) : Prop where
  nz : ∀ i, d i ≠ o
  span : ∀ i j k, i ≠ j → ∃ a c : K, d k = comb a c (d i) (d j)
structure Four (T : I → Space K → Prop) (s t : K) (vertical horizontal one last : I) : Prop where
  distinct : vertical ≠ horizontal
  moved : s ≠ t
  atV : ∀ x, T vertical x ↔ x.1 = o
  atH : ∀ x, T horizontal x ↔ x.2 = o
  atOne : ∀ x, T one x ↔ targetAt 1 1 x
  atLast : ∀ x, T last x ↔ targetAt s t x

structure Carry (d : I → Row K) (T : I → Space K → Prop)
    (p : I → I) (f : Space K → Space K) : Prop where
  onto : ∀ i, ∃ j, p j = i
  nonzero : ∀ x, x ≠ origin → f x ≠ origin
  hits : ∃ x a, x ≠ origin ∧ f x = (o,(a,a))
  kernel : ∀ i x, x ≠ origin → (source d i x ↔ T (p i) (f x))
  lines : ∀ x y v, x ≠ origin → y ≠ origin → v ≠ origin →
    line x y v → line (f x) (f y) (f v)

theorem no_carry (L : Laws K) {d : I → Row K} {T : I → Space K → Prop}
    {s t : K} {V H A B : I} (D : Directions d) (P : Four T s t V H A B)
    (p : I → I) (f : Space K → Space K) : ¬ Carry d T p f := by
  intro C
  obtain ⟨x,a,hx,hfx⟩ := C.hits
  obtain ⟨i,hi⟩ := C.onto V
  obtain ⟨j,hj⟩ := C.onto H
  have ne : i ≠ j := fun h => P.distinct (hi.symm.trans ((congrArg p h).trans hj))
  have src := (C.kernel i x hx).mpr (by rw [hi,hfx]; exact (P.atV _).mpr rfl)
  obtain ⟨u,rfl⟩ := src
  have sm0 (r : K) : sm r o = o := Prod.ext (L.mz _) (L.mz _)
  have hu : u ≠ o := by
    intro h
    apply hx
    rw [h]
    exact Prod.ext (sm0 _) (sm0 _)
  have allne (k : I) : grid (d k) u ≠ origin := by
    have cancel (r : K) (h : sm r u = o) : r = 0 := by
      apply Classical.byContradiction
      intro hn
      exact hu (Prod.ext
        (L.cancel r _ _ hn ((congrArg Prod.fst h).trans (L.mz r).symm))
        (L.cancel r _ _ hn ((congrArg Prod.snd h).trans (L.mz r).symm)))
    intro h
    exact D.nz k (Prod.ext (cancel _ (congrArg Prod.fst h)) (cancel _ (congrArg Prod.snd h)))
  have inc (k : I) := (C.kernel k _ (allne k)).mp ⟨u,rfl⟩
  have horizontal := inc j
  rw [hj] at horizontal
  have hY := (P.atH _).mp horizontal
  let y := (f (grid (d j) u)).1
  have hy : y ≠ o := fun h => C.nonzero _ (allne j) (Prod.ext h hY)
  have combine (r l m n z : K) : (r*l+m*n)*z = r*(l*z)+m*(n*z) := by
    rw [L.dist,L.assoc,L.assoc]
  have meet (k : I) (r l : K) (h : targetAt r l (f (grid (d k) u))) :
      ∃ c : K, c ≠ 0 ∧ r*(c*y.1)=l*(c*y.2) := by
    obtain ⟨b,c,eq⟩ := D.span i j k ne
    have join : line (grid (d i) u) (grid (d j) u) (grid (d k) u) := by
      rw [eq]
      exact ⟨b,c,Prod.ext (combine _ _ _ _ _) (combine _ _ _ _ _),
        Prod.ext (combine _ _ _ _ _) (combine _ _ _ _ _)⟩
    obtain ⟨m,n,h1,h2⟩ := C.lines _ _ _ hx (allne j) (allne k) join
    rw [hfx] at h1 h2
    rw [hY] at h2
    have eq1 : (f (grid (d k) u)).1 = sm n y :=
      h1.trans (by unfold comb ad sm o; simp only [L.mz,L.za]; rfl)
    have eq2 : (f (grid (d k) u)).2 = (m*a,m*a) :=
      h2.trans (by unfold comb ad sm o; simp only [L.mz,L.az])
    unfold targetAt at h
    rw [eq1] at h
    refine ⟨n,?_,(congrArg Prod.fst (h.symm.trans eq2)).trans
      (congrArg Prod.snd (eq2.symm.trans h))⟩
    intro hn
    have hz : sm n y = o := by rw [hn]; exact Prod.ext (L.zm _) (L.zm _)
    rw [hz] at eq1 h
    exact C.nonzero _ (allne k) (Prod.ext eq1 (h.trans (Prod.ext (L.mz _) (L.mz _))))
  obtain ⟨k,hk⟩ := C.onto A
  obtain ⟨l,hl⟩ := C.onto B
  obtain ⟨c,hc,eq⟩ := meet k 1 1 ((P.atOne _).mp (hk ▸ inc k))
  obtain ⟨b,hb,eq'⟩ := meet l s t ((P.atLast _).mp (hl ▸ inc l))
  rw [L.om,L.om] at eq
  have he := L.cancel _ _ _ hc eq
  rw [he] at eq'
  have hn : b*y.2 ≠ 0 := fun h =>
    let hz := L.cancel _ _ _ hb (h.trans (L.mz b).symm)
    hy (Prod.ext (he.trans hz) hz)
  exact P.moved (L.rcancel _ _ _ hn eq')

-- Concrete instantiation of the structural hypotheses from Rigidity.lean.
open Rigidity.F
abbrev FourField := Rigidity.F
def target4 (i : FourField) (x : Space FourField) := Rigidity.code true x i = Rigidity.O
theorem sample : Laws FourField ∧ Directions Rigidity.dir ∧
    Four target4 w b b z e w := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide⟩,⟨by decide,by decide⟩,?_⟩
  have h (i : FourField) (hi : i ≠ b) (x : Space FourField) :
      target4 i x ↔ targetAt i (Rigidity.bar i) x := by
    have he : ∀ l m : FourField, (l+m=0 ↔ l=m) := by decide
    unfold target4 Rigidity.code targetAt
    rw [if_neg hi]
    exact ⟨fun H => Prod.ext ((he _ _).mp (congrArg Prod.fst H))
                              ((he _ _).mp (congrArg Prod.snd H)),
           fun H => Prod.ext ((he _ _).mpr (congrArg Prod.fst H))
                              ((he _ _).mpr (congrArg Prod.snd H))⟩
  refine ⟨by decide,by decide,fun _ => Iff.rfl,?_,h e (by decide),h w (by decide)⟩
  intro x
  have eq := h z (by decide) x
  have zero : ∀ a : FourField, z*a=z := by decide
  unfold targetAt at eq
  rw [show Rigidity.bar z = z by rfl,zero,zero] at eq
  exact eq

#print axioms no_carry
#print axioms sample
end General
