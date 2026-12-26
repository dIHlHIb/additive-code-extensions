import Std

/-! The orbit step of the normalized extension argument for every q.
The elements of P represent projective directions. -/
namespace Cycle
set_option autoImplicit false
variable {P : Type}
def step (s : P → P) : Nat → P → P
  | 0, x => x
  | n+1, x => s (step s n x)

structure Orbit (q : Nat) (s : P → P) : Prop where
  reach : ∀ x y, ∃ n, n ≤ q ∧ step s n x = y
  period : ∀ x, step s (q+1) x = x

theorem alternatives {q : Nat} {s : P → P} (h : Orbit q s) (r : P → P)
    (inj : ∀ x y, r x = r y → x = y)
    (avoid : ∀ x i, 0 < i → i < q → r x ≠ step s i x) :
    (∀ x, r x = x) ∨ (∀ x, s (r x) = x) := by
  have pair (x : P) : r x = x ∨ s (r x) = x := by
    obtain ⟨n,hn,e⟩ := h.reach x (r x)
    by_cases hz : n = 0
    · subst n; exact .inl e.symm
    by_cases ht : n = q
    · subst n; rw [← e]; exact .inr (h.period x)
    exact False.elim (avoid x n (by omega) (by omega) e.symm)
  classical
  by_cases fixed : ∃ x, r x = x
  · obtain ⟨a,ha⟩ := fixed
    have keep (n : Nat) : r (step s n a) = step s n a := by
      induction n with
      | zero => exact ha
      | succ n ih =>
        let z := step s n a
        change r (s z) = s z
        rcases pair (s z) with h1|h2
        · exact h1
        · have comm (m : Nat) (p : P) : step s m (s p) = s (step s m p) := by
            induction m with
            | zero => rfl
            | succ m hi => exact congrArg s hi
          have undo (p : P) : step s q (s p) = p := (comm q p).trans (h.period p)
          have e := (undo (r (s z))).symm.trans ((congrArg (step s q) h2).trans (undo z))
          have hz : s z = z := inj _ _ (e.trans ih.symm)
          exact e.trans hz.symm
    left
    intro x
    obtain ⟨n,_,hn⟩ := h.reach a x
    rw [← hn]
    exact keep n
  · exact .inr fun x => (pair x).resolve_left fun hx => fixed ⟨x,hx⟩

def rot (x : Fin 5) : Fin 5 := x+1
theorem sample : Orbit 4 rot ∧
    (∀ x y, (fun i : Fin 5 => i) x = (fun i : Fin 5 => i) y → x = y) ∧
    (∀ x i, 0 < i → i < 4 → x ≠ step rot i x) := by
  have h : ∀ x y : Fin 5, step rot 0 x = y ∨ step rot 1 x = y ∨ step rot 2 x = y ∨
      step rot 3 x = y ∨ step rot 4 x = y := by decide +kernel
  refine ⟨⟨?_,by decide⟩,fun _ _ e => e,?_⟩
  · intro x y
    rcases h x y with H|H|H|H|H
    · exact ⟨0,by decide,H⟩
    · exact ⟨1,by decide,H⟩
    · exact ⟨2,by decide,H⟩
    · exact ⟨3,by decide,H⟩
    · exact ⟨4,by decide,H⟩
  · intro x i hi hu
    have hw : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hw with H|H|H <;> subst i
    · exact (by decide : ∀ a, a ≠ step rot 1 a) x
    · exact (by decide : ∀ a, a ≠ step rot 2 a) x
    · exact (by decide : ∀ a, a ≠ step rot 3 a) x
#print axioms alternatives
#print axioms sample
end Cycle
