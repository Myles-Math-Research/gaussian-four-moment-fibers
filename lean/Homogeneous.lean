import Recovery
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

def homog (p : ListData I X K) : ListData I (K × X) K :=
  ⟨p.w,fun i t => t.1 + p.l i t.2,fun i t => t.1^2 + 2*t.1*p.l i t.2 + p.g i t.2⟩

def FreeCone (Lin Quad : (X → K) → Prop) (r : ListData I (K × X) K) : Prop :=
  ∃ p : ListData I X K, r = homog p ∧ (∀ i, p.w i ≠ 0) ∧
    (∀ i, Lin (p.l i)) ∧ ∀ i, Quad (p.g i)

def PureX (Quad : (X → K) → Prop) (u : K × X → K) : Prop :=
  ∃ v, Quad v ∧ ∀ t, u t = v t.2

def LiftedQuad (Lin Quad : (X → K) → Prop) (u : K × X → K) : Prop :=
  ∃ (a : K) (l g : X → K), Lin l ∧ Quad g ∧
    ∀ t, u t = a * t.1^2 + 2*t.1*l t.2 + g t.2

def Monic (Lin : (X → K) → Prop) (l : K × X → K) : Prop :=
  ∃ a, Lin a ∧ ∀ t, l t = t.1 + a t.2

theorem perturb_cone {Lin Quad : (X → K) → Prop} (cq : Closed Quad I) :
    Perturb (I := I) (FreeCone Lin Quad) (PureX Quad) := by
  rintro r ⟨p,rfl,hw,hl,hg⟩ u ⟨v,hv,hu⟩ d t
  refine ⟨{p with g := fun i x => p.g i x + t*d i*v x},?_,hw,hl,fun i => ?_⟩
  · simp only [homog,hu,add_assoc]
  · have h := cq.sub _ _ (hg i) (cq.mul (-(t*d i)) v hv)
    simpa only [neg_mul,sub_neg_eq_add] using h

theorem encode (p : ListData I X K) (z : K) (x : X) :
    m4 (homog p) (z,x) =
    z^4 * (∑ i, p.w i) + 4*z^3 * m1 p x + 6*z^2 * m2 p x + 4*z * m3 p x + m4 p x := by
  simp only [m4,homog,m1,m2,m3,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem encode_same {Lin Quad : (X → K) → Prop} {p q : ListData I X K}
    (hp : Legal Lin Quad p) (hq : Legal Lin Quad q) (h : Same p q) :
    m4 (homog p) = m4 (homog q) := by
  funext ⟨z,x⟩
  rw [encode,encode,hp.2.1,hq.2.1,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem monic_eq [Nonempty X] {Lin : (X → K) → Prop} {p q : ListData I X K}
    (hv : ∀ i, q.w i ≠ 0) (hl : ∀ i, Lin (q.l i)) (pu : PureUnique (Monic Lin) (homog p))
    (pure : ∀ x, powerSum (homog p) 4 x = powerSum (homog q) 4 x) :
    ∃ e : Equiv.Perm I, (∀ i, q.w (e i) = p.w i) ∧ ∀ i, q.l (e i) = p.l i := by
  obtain ⟨e,s,ws,ls⟩ := pu q.w (homog q).l hv (fun i => ⟨q.l i,hl i,fun _ => rfl⟩) pure
  have h (i : I) (z : K) (x : X) : z + q.l (e i) x = s i * (z + p.l i x) := ls i (z,x)
  have hh (i : I) (x : X) : q.l (e i) x = s i * p.l i x := by simpa using h i 0 x
  have one (i : I) : s i = 1 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have t := h i 1 x
    rw [hh,mul_add,mul_one] at t
    exact (add_right_cancel t).symm
  exact ⟨e,fun i => by simpa [one,homog] using ws i,
    fun i => funext (fun x => by simpa [one] using hh i x)⟩

variable [CharZero K]
theorem read_frame [Nonempty X] {p q : ListData I X K} {C : I → I → K}
    (fr : Frame (homog p) (homog q) C) : Frame p q C ∧
    mix C (oneCol I K) = oneCol I K ∧ ∀ x, mix C (col p.l x) = col q.l x := by
  have h (x : X) (i : I) (z : K) :
      z^2 + 2*z*q.l i x + q.g i x = z^2 * mix C (oneCol I K) i +
        2*z*mix C (col p.l x) i + mix C (col p.g x) i := by
    have t := congrFun (fr (z,x)) i
    simp only [homog,col,mix] at t
    rw [t]
    simp only [mix,oneCol,col,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have base (x : X) (i : I) : q.g i x = mix C (col p.g x) i := by simpa using h x i 0
  have mid (x : X) (i : I) : mix C (col p.l x) i = q.l i x := by
    have t := congrArg₂ (fun a b : K => a - b) (h x i 1) (h x i (-1))
    apply mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
    calc
      _ = (1^2 * mix C (oneCol I K) i + 2*1*mix C (col p.l x) i + mix C (col p.g x) i) -
        ((-1)^2 * mix C (oneCol I K) i + 2*(-1)*mix C (col p.l x) i +
          mix C (col p.g x) i) := by ring
      _ = _ := by rw [← t];ring
  refine ⟨fun x => funext (base x), ?_,fun x => funext (mid x)⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  funext i
  have e := h x i 1
  rw [mid,base,one_pow,one_mul] at e
  exact (add_right_cancel (add_right_cancel e)).symm

theorem homogeneous_fiber [Nonempty X] {Lin Quad : (X → K) → Prop} {p : ListData I X K}
    (cq : Closed Quad I) (hp : Legal Lin Quad p) (pu : PureUnique (Monic Lin) (homog p))
    (ct : Colon (FreeCone Lin Quad) (homog p) (LiftedQuad Lin Quad) (PureX Quad))
    (tr : Transverse (FreeCone Lin Quad) (homog p) (PureX Quad)) : FiberClaim Lin Quad p := by
  intro q hq
  refine ⟨fun hs => ?_,from_orbit⟩
  have h := encode_same hp hq hs
  have pushed (r : ListData I X K) (hr : Legal Lin Quad r) : FreeCone Lin Quad (homog r) :=
    ⟨r,rfl,hr.1,hr.2.2.1,hr.2.2.2⟩
  have valid (i : I) : LiftedQuad Lin Quad ((homog q).g i) :=
    ⟨1,q.l i,q.g i,hq.2.2.1 i,hq.2.2.2 i,fun t => by simp [homog]⟩
  obtain ⟨C,fr,iso⟩ := recover_gram (perturb_cone cq) (pushed p hp) (pushed q hq)
    hp.1 hq.1 valid ct tr h
  obtain ⟨e,we,le⟩ := monic_eq hq.1 hq.2.2.1 pu (pure_eq fr iso h)
  obtain ⟨frame,co,hc⟩ := read_frame fr
  let B := fun i => C (e i)
  have be (z : I → K) (i : I) : mix B z i = mix C z (e i) := rfl
  change Isometry p.w q.w C at iso
  refine ⟨e,B,we,le,?_,?_,?_,?_⟩
  · intro x y
    rw [← iso x y]
    unfold pair
    rw [← Equiv.sum_comp e (fun i => q.w i * mix C x i * mix C y i)]
    simp only [be,we]
  · funext i
    rw [be,co]
    rfl
  · intro x
    funext i
    rw [be,hc]
    exact congrFun (le i) x
  · intro x i
    exact congrFun (frame x) (e i)

#print axioms homogeneous_fiber
end GFM
