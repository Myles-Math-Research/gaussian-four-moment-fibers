import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section

/-! Pointwise form of the four-moment question. For the application X = K^n
and Lin, Quad are the homogeneous forms of degrees one and two. The polynomial
identities are evaluated on every x. No choice of covariance cone is made. -/
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

structure ListData (I X K : Type) where
  w : I → K
  l : I → X → K
  g : I → X → K

def col (g : I → X → K) (x : X) : I → K := fun i => g i x

def pair (w a b : I → K) : K := ∑ i, w i * a i * b i

def mix (C : I → I → K) (b : I → K) : I → K := fun i => ∑ j, C i j * b j

def oneCol (I K : Type) [One K] : I → K := fun _ => 1

def Legal (Lin Quad : (X → K) → Prop) (p : ListData I X K) : Prop :=
  (∀ i, p.w i ≠ 0) ∧ (∑ i, p.w i) = 1 ∧ (∀ i, Lin (p.l i)) ∧ (∀ i, Quad (p.g i))

def m1 (p : ListData I X K) (x : X) := ∑ i, p.w i * p.l i x
def m2 (p : ListData I X K) (x : X) := ∑ i, p.w i * p.g i x
def m3 (p : ListData I X K) (x : X) :=
  ∑ i, p.w i * (3 * p.l i x * p.g i x - 2 * p.l i x ^ 3)
def m4 (p : ListData I X K) (x : X) :=
  ∑ i, p.w i * (3 * p.g i x ^ 2 - 2 * p.l i x ^ 4)
def Same (p q : ListData I X K) : Prop :=
  m1 p = m1 q ∧ m2 p = m2 q ∧ m3 p = m3 q ∧ m4 p = m4 q

def Isometry (w v : I → K) (C : I → I → K) : Prop :=
  ∀ a b, pair v (mix C a) (mix C b) = pair w a b

def Orbit (p q : ListData I X K) : Prop :=
  ∃ (e : Equiv.Perm I) (C : I → I → K),
    (∀ i, q.w (e i) = p.w i) ∧ (∀ i, q.l (e i) = p.l i) ∧
    Isometry p.w p.w C ∧ mix C (oneCol I K) = oneCol I K ∧
    (∀ x, mix C (col p.l x) = col p.l x) ∧
    (∀ x i, q.g (e i) x = mix C (col p.g x) i)

def Relabel (p q : ListData I X K) : Prop :=
  ∃ e : Equiv.Perm I, (∀ i, q.w (e i) = p.w i) ∧ (∀ i, q.l (e i) = p.l i) ∧
    (∀ i, q.g (e i) = p.g i)

def FiberClaim (Lin Quad : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∀ q, Legal Lin Quad q → (Same p q ↔ Orbit p q)

def TwoClaim (Lin Quad : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∃ r, Legal Lin Quad r ∧ Same p r ∧ ¬ Relabel p r ∧
    ∀ q, Legal Lin Quad q → Same p q → Relabel p q ∨ Relabel r q

end GFM
