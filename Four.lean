import Count
import Support
import Rigidity
namespace Planes.Four
open Rigidity.F
abbrev A := Rigidity.F
def K : Field A where
  elems := [z,e,w,b]
  all := by decide
  distinct := by decide
  ne := by decide
  unit := by decide
  acomm := by decide
  aassoc := by decide
  acancel := by decide
  trans := by decide
  assoc := by decide
  comm := by decide
  dist := by decide
  cancel := by decide
  nz := by decide
  div := by decide

def S (x : W A) : W A := (x.2,x.1+w*x.2)
set_option maxHeartbeats 1000000
theorem cycle : Singer 4 S where
  linear := by
    constructor
    · rfl
    · rintro ⟨a,d⟩ ⟨c,t⟩;revert a d c t;decide +kernel
    · rintro a ⟨c,t⟩;revert a c t;decide +kernel
  inj := by rintro ⟨a,d⟩ ⟨c,t⟩;revert a d c t;decide +kernel
  reach := by
    rintro ⟨a,d⟩ ⟨c,t⟩;suffices h : ∀ a d c t : A, (a,d)≠o → (c,t)≠o →
        Ray (a,d) (c,t) ∨ Ray (S (a,d)) (c,t) ∨ Ray (Cycle.step S 2 (a,d)) (c,t) ∨
        Ray (Cycle.step S 3 (a,d)) (c,t) ∨ Ray (Cycle.step S 4 (a,d)) (c,t) by
      intro x y
      rcases h a d c t x y with l|l|l|l|l
      · exact ⟨0,l⟩
      · exact ⟨1,l⟩
      · exact ⟨2,l⟩
      · exact ⟨3,l⟩
      · exact ⟨4,l⟩
    clear a d c t; unfold Ray;decide +kernel
  period := by rintro ⟨a,d⟩;revert a d;unfold Ray;decide +kernel
  free := by rintro ⟨a,d⟩;revert a d;unfold Ray;decide +kernel

theorem sample : (∃ f g, Pass 4 S id f g) ∧ ¬∃ f g, Pass 4 S Rigidity.bar f g := by
  constructor
  · exact (extensionTests K (by decide) cycle (fun _ _ e => e) rfl).mpr (fun _ => rfl)
  intro p
  exact (by decide : Rigidity.bar w ≠ w)
    ((extensionTests K (by decide) cycle (by unfold Inj;decide : Inj Rigidity.bar) rfl).mp p w)
example := counted (q:=4) K (by decide) cycle
def single : Side 4 A := unitVec (1,false)
theorem agreement : ∀ j : Fin 4, j≠0 → Agreement 0 j single (shift S 0 j.val single) := by
  intro j _ l _
  have h (n) : Cycle.step S n (block single 0) = o := by
    induction n with
    | zero => rfl
    | succ i ih => rw [Cycle.step,ih,cycle.linear.zero]
  have e : shift S 0 j.val single = single := by
    funext i
    obtain ⟨i,t⟩ := i
    by_cases z : i=0
    · subst i;cases t <;> simp [shift,h,o] <;> rfl
    simp [shift,z]
  rw [e]
example := mixedSupport K cycle (by decide) (X:=single) (Y:=single)
  ⟨(1,false),K.ne⟩ ⟨(1,false),K.ne⟩ 0 rfl agreement
#print axioms cycle
#print axioms sample
end Planes.Four
