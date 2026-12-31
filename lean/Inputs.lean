import Target
import Model
import Padding
import Line
import Rank
import Chart
set_option autoImplicit false
noncomputable section

/-! Interface with algebraic geometry and rank certificates. All the
geometric inputs concern one presentation, or one pure power sum. -/
namespace GFM
variable {I X K : Type} [Field K]

abbrev Param (I X : Type) := I ⊕ ((I × X) ⊕ (I × X))

def parameters (p : ListData I X K) : Param I X → K :=
  Sum.elim p.w (Sum.elim (fun t => p.l t.1 t.2) (fun t => p.g t.1 t.2))

def Realized (D : ListData I X K → Prop) (F : Jet.Test K (Param I X)) : Prop :=
  ∃ p, D p ∧ F.eval (parameters p) ≠ 0

def General (D P : ListData I X K → Prop) : Prop :=
  ∃ F : Jet.Test K (Param I X), Realized D F ∧
    ∀ p, D p → F.eval (parameters p) ≠ 0 → P p

variable [Fintype I]

-- Irreducibility of the source and the dense-open consequence of
-- constructibility for the observation map.
structure Geometry (D : ListData I X K → Prop) : Prop where
  meet : ∀ A B, Realized D A → Realized D B → Realized D (.mul A B)
  image : ∀ A, Realized D A →
    ∃ B : Jet.Test K (Obs X), (∃ p, D p ∧ B.eval (data p) ≠ 0) ∧
      ∀ q, D q → B.eval (data q) ≠ 0 → ∃ p, D p ∧ data p = data q ∧ A.eval (parameters p) ≠ 0

def Top (Lin Quad : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∃ u, Quad u ∧ Independent (aug p.g u) ∧ CubicRank Lin p ∧ Joint Lin Quad p u ∧
    (∀ v, Tangent (Legal Lin Quad) p v → DerivativeSpace Lin Quad p v)

def Minor (Lin Quad : (X → K) → Prop) (p : ListData I (K × X) K) : Prop :=
  ∃ (r j : ℕ) (A : Chart.Pivot (Fin r) (K × X) K)
    (B : Chart.Tests I (Fin j) (K × X) K),
    Chart.Evidence (FreeCone Lin Quad) p (LiftedQuad Lin Quad) (PureX Quad) A B

def Completed (Lin Quad : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∃ (d : ℕ) (s t : ListData (Fin d) (K × X) K),
    Closed Quad (I ⊕ Fin d) ∧ FreeCone Lin Quad s ∧ FreeCone Lin Quad t ∧
    Independent (Sum.elim (homog p).g (Sum.elim s.g t.g)) ∧
    Minor Lin Quad (cat (homog p) s) ∧ Minor Lin Quad (cat (homog p) t)

def Inputs (I : Type) [Fintype I] (Lin Quad : (X → K) → Prop) : Prop :=
  (General (I := I) (Legal Lin Quad) (Top Lin Quad) ∧
   General (I := I) (Legal Lin Quad) (PureUnique Lin)) ∨
  (General (I := I) (Legal Lin Quad) (Completed Lin Quad) ∧
   General (I := I) (Legal Lin Quad) (fun p => PureUnique (Monic Lin) (homog p)))

def FrameInputs (p : ListData I X K) : Prop :=
  Independent p.g ∧ Function.Injective p.l ∧ ∃ f, Axis p f

def Acceptance (I X K : Type) [Field K] [CharZero K] [Fintype I] [Nonempty X] : Prop :=
  ∀ Lin Quad : (X → K) → Prop, Closed Lin I → Closed Quad I →
    Geometry (I := I) (Legal Lin Quad) → Inputs I Lin Quad → OrbitTarget I Lin Quad

def PairAcceptance (n : ℕ) (X K : Type) [Field K] [CharZero K] [Nonempty X] : Prop :=
  ∀ Lin Quad : (X → K) → Prop, Closed Lin (Fin (n+2)) → Closed Quad (Fin (n+2)) →
    Geometry (I := Fin (n+2)) (Legal Lin Quad) → Inputs (Fin (n+2)) Lin Quad →
    General (I := Fin (n+2)) (Legal Lin Quad) FrameInputs → PairTarget n Lin Quad

def FourMoments (n k : ℕ) (K : Type) [Field K] : Prop :=
  Geometry (I := Fin k) (Legal (@LinN K _ n) QuadN) →
  Inputs (Fin k) (@LinN K _ n) QuadN → OrbitTarget (Fin k) (@LinN K _ n) QuadN

def TwoSolutions (n : ℕ) (K : Type) [Field K] : Prop :=
  Geometry (I := Fin (n+2)) (Legal (@LinN K _ n) QuadN) →
  Inputs (Fin (n+2)) (@LinN K _ n) QuadN →
  General (I := Fin (n+2)) (Legal (@LinN K _ n) QuadN) FrameInputs →
  PairTarget n (@LinN K _ n) QuadN

end GFM
