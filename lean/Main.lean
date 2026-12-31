import Inputs
import Coordinates
import Blocks
import Range
set_option autoImplicit false
noncomputable section

/-! Read Target.lean for the observation-space conclusions and Inputs.lean
for all external hypotheses. No assumptions are made on a rival presentation
beyond legality and equality of the observed data. -/
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

theorem data_iff (p q : ListData I X K) : data p = data q ↔ Same p q := by
  constructor
  · intro h
    exact ⟨funext (fun x => congrFun h (0,x)),funext (fun x => congrFun h (1,x)),
      funext (fun x => congrFun h (2,x)),funext (fun x => congrFun h (3,x))⟩
  · intro h
    funext ⟨j,x⟩
    match j with
    | 0 => exact congrFun h.1 x
    | 1 => exact congrFun h.2.1 x
    | 2 => exact congrFun h.2.2.1 x
    | 3 => exact congrFun h.2.2.2 x

variable {D P Q R : ListData I X K → Prop}

theorem combine (geo : Geometry D) (f : General D P) (g : General D Q)
    (proof : ∀ p, D p → P p → Q p → R p) : General D R := by
  obtain ⟨A,ha,a⟩ := f
  obtain ⟨B,hb,b⟩ := g
  refine ⟨.mul A B,geo.meet _ _ ha hb,?_⟩
  intro p hp h
  change A.eval (parameters p) * B.eval (parameters p) ≠ 0 at h
  exact proof p hp (a p hp (left_ne_zero_of_mul h)) (b p hp (right_ne_zero_of_mul h))

theorem transfer (geo : Geometry D) (f : General D P) : OnImage D P := by
  obtain ⟨A,ha,a⟩ := f
  obtain ⟨B,hb,b⟩ := geo.image A ha
  refine ⟨B,hb,?_⟩
  intro q hq h
  obtain ⟨p,hp,eq,ha'⟩ := b q hq h
  exact ⟨p,hp,(data_iff p q).mp eq,a p hp ha'⟩

variable [CharZero K] [Nonempty X] {Lin Quad : (X → K) → Prop}

omit [Nonempty X] in
theorem via_minor {p : ListData I (K × X) K} (cq : Closed Quad I)
    (hp : FreeCone Lin Quad p) (h : Minor Lin Quad p) :
    Colon (FreeCone Lin Quad) p (LiftedQuad Lin Quad) (PureX Quad) ∧
    Transverse (FreeCone Lin Quad) p (PureX Quad) := by
  obtain ⟨_,_,A,B,c⟩ := h
  apply Chart.contact _ _ _ _ A B (perturb_cone cq) hp _ c
  obtain ⟨q,rfl,hw,_⟩ := hp
  exact hw

theorem generic_orbit (cl : Closed Lin I) (cq : Closed Quad I)
    (geo : Geometry (I := I) (Legal Lin Quad)) (h : Inputs I Lin Quad) :
    General (I := I) (Legal Lin Quad) (FiberClaim Lin Quad) := by
  rcases h with ⟨rank,power⟩|⟨rank,power⟩
  · apply combine geo rank power
    rintro p hp ⟨u,hu,hi,cr,joint,reg⟩ pu
    exact large_fiber cl cq hp hu hi cr joint pu reg
  · apply combine geo rank power
    rintro p hp ⟨d,s,t,cq',hs,ht,hi,cs,ct⟩ pu
    have mem : FreeCone Lin Quad (homog p) := ⟨p,rfl,hp.1,hp.2.2⟩
    have one := via_minor cq' (cone_cat mem hs) cs
    have two := via_minor cq' (cone_cat mem ht) ct
    have both := padded_tests hs ht hi one.1 two.1 one.2
    exact homogeneous_fiber cq hp pu both.1 both.2

theorem accepted : Acceptance I X K := by
  intro Lin Quad cl cq geo h
  exact transfer geo (generic_orbit cl cq geo h)

theorem acceptedPair (n : ℕ) : PairAcceptance n X K := by
  intro Lin Quad cl cq geo h frame
  apply transfer geo
  apply combine geo (generic_orbit cl cq geo h) frame
  rintro p hp fiber ⟨ind,dist,f,hf⟩
  exact ⟨fiber,exactly_two cq hp ind dist hf fiber⟩

theorem four_moments (n k : ℕ) : FourMoments n k K :=
  accepted LinN QuadN closed_LinN closed_QuadN

theorem two_solutions (n : ℕ) : TwoSolutions n K :=
  acceptedPair n LinN QuadN closed_LinN closed_QuadN

#print axioms GFM.four_moments
#print axioms GFM.two_solutions
#print axioms GFM.accepted
#print axioms GFM.acceptedPair
end GFM
