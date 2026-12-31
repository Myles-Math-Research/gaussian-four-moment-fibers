import Problem
set_option autoImplicit false
noncomputable section

/-! Concrete coordinate model. The transpose is algebraic, with no
conjugation. In particular there is no positive-definiteness condition. -/
namespace GFM
variable {K : Type} [Field K] {n : ℕ}
abbrev Vec (n : ℕ) (K : Type) := Fin n → K
def lin (a x : Vec n K) := ∑ j, a j * x j
def quad (A : Fin n → Fin n → K) (x : Vec n K) := ∑ i, ∑ j, A i j * x i * x j
def LinN (f : Vec n K → K) : Prop := ∃ a, f = lin a
def QuadN (f : Vec n K → K) : Prop := ∃ A, f = quad A

structure Component (n : ℕ) (K : Type) [Field K] where
  mean : Vec n K
  cov : Fin n → Fin n → K
  symm : ∀ i j, cov i j = cov j i

def conditional (c : Component n K) (x : Vec n K) := lin c.mean x ^ 2 + quad c.cov x

def Conversion (n : ℕ) (K : Type) [Field K] : Prop :=
  (∀ l g : Vec n K → K, LinN l ∧ QuadN g ↔
    ∃ c : Component n K, l = lin c.mean ∧ g = conditional c) ∧
  (∀ a b : Component n K, lin a.mean = lin b.mean → conditional a = conditional b → a = b)

end GFM
