import Problem
import Jet
set_option autoImplicit false
noncomputable section

/-! Fixed statements about a principal open in observation space.
The distinguished presentation p can vary with the observations. Every other
presentation, without any regularity requirement, is tested in FiberClaim
and TwoClaim. -/
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

abbrev Obs (X : Type) := Fin 4 × X
def data (p : ListData I X K) : Obs X → K
  | (0,x) => m1 p x
  | (1,x) => m2 p x
  | (2,x) => m3 p x
  | (_,x) => m4 p x

def OnImage (D P : ListData I X K → Prop) : Prop :=
  ∃ B : Jet.Test K (Obs X),
    (∃ p, D p ∧ B.eval (data p) ≠ 0) ∧
    ∀ q, D q → B.eval (data q) ≠ 0 → ∃ p, D p ∧ Same p q ∧ P p

def OrbitTarget (I : Type) [Fintype I] (Lin Quad : (X → K) → Prop) : Prop :=
  OnImage (I := I) (Legal Lin Quad) (FiberClaim Lin Quad)

def PairTarget (n : ℕ) (Lin Quad : (X → K) → Prop) : Prop :=
  OnImage (I := Fin (n+2)) (Legal Lin Quad)
    (fun p => FiberClaim Lin Quad p ∧ TwoClaim Lin Quad p)

end GFM
