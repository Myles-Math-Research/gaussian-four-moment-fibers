import Lower
import Jet
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

def SpanQ (g : I → X → K) (q : X → K) : Prop :=
  ∃ c : I → K, ∀ x, q x = ∑ i, c i * g i x

def Equation (D : ListData I X K → Prop) (F : Jet.Test K X) : Prop :=
  ∀ p, D p → F.eval (m4 p) = 0

def Tangent (D : ListData I X K → Prop) (p : ListData I X K) (r : X → K) : Prop :=
  ∀ F, Equation D F → F.diff (m4 p) r = 0

def Perturb (D : ListData I X K → Prop) (V : (X → K) → Prop) : Prop :=
  ∀ p, D p → ∀ u, V u → ∀ (d : I → K) (t : K),
    D {p with g := fun i x => p.g i x + t * d i * u x}

def Colon (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) : Prop :=
  ∀ q, Quad q → (∀ u, V u → Tangent D p (fun x => q x * u x)) → SpanQ p.g q

def Transverse (D : ListData I X K → Prop) (p : ListData I X K)
    (V : (X → K) → Prop) : Prop :=
  ∃ u, V u ∧ ¬ Tangent D p (fun x => u x ^ 2)

theorem legal_perturb {Lin Quad : (X → K) → Prop} (cq : Closed Quad I) :
    Perturb (I := I) (Legal Lin Quad) Quad := by
  intro p hp u hu d t
  refine ⟨hp.1,hp.2.1,hp.2.2.1,fun i => ?_⟩
  have h := cq.sub (p.g i) _ (hp.2.2.2 i) (cq.mul (-(t*d i)) u hu)
  simpa only [neg_mul,sub_neg_eq_add] using h

theorem off_square {D : ListData I X K → Prop} {p : ListData I X K}
    {Quad : (X → K) → Prop} {u : X → K} (hu : Quad u) (off : ¬ SpanQ p.g u)
    (test : ∀ q, Quad q → Tangent D p (fun x => q x * u x) → SpanQ p.g q) :
    Transverse D p Quad :=
  ⟨u,hu,fun h => off (test u hu (by simpa only [sq] using h))⟩

theorem vanishes {D : ListData I X K → Prop} {V : (X → K) → Prop}
    (hd : Perturb D V) {F : Jet.Test K X} (hf : Equation D F)
    {p : ListData I X K} (hp : D p) {u : X → K} (hu : V u) :
    Jet.Vanishes F p.w p.l p.g u := fun d t => hf _ (hd p hp u hu d t)

variable [CharZero K]
theorem all_contacts {D : ListData I X K → Prop} {V : (X → K) → Prop}
    (hd : Perturb D V) {p q : ListData I X K} (hq : D q) (hv : ∀ i, q.w i ≠ 0)
    (same : m4 p = m4 q) (i : I) (u : X → K) (hu : V u) :
    Tangent D p (fun x => q.g i x * u x) := by
  intro F hf
  rw [same]
  exact Jet.tangent_coord F q.w q.l q.g u (vanishes hd hf hq hu) i (hv i)

theorem recover_gram {D : ListData I X K → Prop} {Quad V : (X → K) → Prop}
    (hd : Perturb D V) {p q : ListData I X K} (hp : D p) (hq : D q)
    (hw : ∀ i, p.w i ≠ 0) (hv : ∀ i, q.w i ≠ 0) (hg : ∀ i, Quad (q.g i))
    (colTest : Colon D p Quad V) (trans : Transverse D p V)
    (same : m4 p = m4 q) :
    ∃ C, Frame p q C ∧ Isometry p.w q.w C := by
  classical
  have rows (i : I) : SpanQ p.g (q.g i) :=
    colTest _ (hg i) (all_contacts hd hq hv same i)
  let C := fun i => Classical.choose (rows i)
  have fr : Frame p q C := fun x => funext (fun i => Classical.choose_spec (rows i) x)
  obtain ⟨u,hu,off⟩ := trans
  have ex : ∃ F, Equation D F ∧ F.diff (m4 p) (fun x => u x ^ 2) ≠ 0 := by
    by_contra h
    apply off
    exact fun F hf => Classical.byContradiction (fun hz => h ⟨F,hf,hz⟩)
  obtain ⟨F,hf,normal⟩ := ex
  refine ⟨C,fr,gram_to_iso p.w q.w hw hv C ?_⟩
  intro b
  apply Jet.gram F p.w q.w p.l p.g q.l q.g u (congrFun same)
    (vanishes hd hf hp hu) (vanishes hd hf hq hu) normal (adj p.w q.w C b) b
  intro x
  change pair p.w (adj p.w q.w C b) (col p.g x) = pair q.w b (col q.g x)
  rw [fr, adj_pair _ _ hw]

theorem recovery {Lin Quad : (X → K) → Prop} {p : ListData I X K}
    (cl : Closed Lin I) (cq : Closed Quad I) (hp : Legal Lin Quad p)
    (ind : Independent p.g) (cr : CubicRank Lin p) (pu : PureUnique Lin p)
    (ct : Colon (Legal Lin Quad) p Quad Quad)
    (tr : Transverse (Legal Lin Quad) p Quad)
    {q : ListData I X K} (hq : Legal Lin Quad q)
    (b : m2 p = m2 q) (t : m3 p = m3 q) (f : m4 p = m4 q) : Orbit p q := by
  obtain ⟨C,fr,iso⟩ := recover_gram (legal_perturb cq) hp hq hp.1 hq.1 hq.2.2.2 ct tr f
  exact lower cl hp.1 hq.1 hp.2.2.1 hq.2.2.1 ind cr pu fr iso b t f

theorem acceptedFiber {Lin Quad : (X → K) → Prop} {p : ListData I X K}
    (cl : Closed Lin I) (cq : Closed Quad I) (hp : Legal Lin Quad p)
    (ind : Independent p.g) (cr : CubicRank Lin p) (pu : PureUnique Lin p)
    (ct : Colon (Legal Lin Quad) p Quad Quad)
    (tr : Transverse (Legal Lin Quad) p Quad) : FiberClaim Lin Quad p :=
  fun _ hq => ⟨fun h => recovery cl cq hp ind cr pu ct tr hq h.2.1 h.2.2.1 h.2.2.2, from_orbit⟩

#print axioms recover_gram
#print axioms acceptedFiber
end GFM
