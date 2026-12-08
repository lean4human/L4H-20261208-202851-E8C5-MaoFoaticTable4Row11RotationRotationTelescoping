import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

open Equiv Equiv.Perm

/-- The initial label of a canonical cycle is its maximum. -/
def l4hMaoRow11CycleMax {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Perm (Fin n)) (x : Fin n) :
    Decidable (l4hMaoRow11CycleMax p x) := by
  unfold l4hMaoRow11CycleMax
  infer_instance

/-- Include fixed points as singleton cycles. -/
def l4hMaoRow11Cycle {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  if p x = x then [x] else p.toList x

/-- Concatenate the cycles in order of increasing maxima, starting each at its maximum. -/
def l4hMaoRow11FoataWord {n : ℕ} (p : Perm (Fin n)) : List (Fin n) :=
  ((Finset.univ.filter (l4hMaoRow11CycleMax p)).sort (· ≤ ·)).flatMap (l4hMaoRow11Cycle p)

/-- Reverse the positions and complement the values. -/
def l4hMaoRow11Rotation {n : ℕ} (p : Perm (Fin n)) : Perm (Fin n) :=
  (Fin.revPerm.trans p).trans Fin.revPerm

def l4hMaoRow11Exc {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => i < p i)).card

def l4hMaoRow11Wexc {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => i ≤ p i)).card

/-- The word equation specifies u = F⁻¹(Q²(F(p))). The outer action is Q²(u). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p u : Perm (Fin n)),
    l4hMaoRow11FoataWord u = (l4hMaoRow11FoataWord p).reverse.map Fin.rev →
    l4hMaoRow11Wexc p + l4hMaoRow11Exc p =
      l4hMaoRow11Exc p - l4hMaoRow11Exc (l4hMaoRow11Rotation u) + (n : ℤ)
