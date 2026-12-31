import Recovery
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

def Perp (p : ListData I X K) (a : I → K) : Prop :=
  pair p.w a (oneCol I K) = 0 ∧ ∀ x, pair p.w a (col p.l x) = 0

structure Axis (p : ListData I X K) (f : I → K) : Prop where
  nz : pair p.w f f ≠ 0
  normal : Perp p f
  line : ∀ a, Perp p a → ∃ t : K, ∀ i, a i = t * f i

def refl (w f a : I → K) : I → K :=
  fun i => a i - (2 * pair w f a / pair w f f) * f i

theorem pair_scale (w a b : I → K) (c : K) :
    pair w (fun i => c * a i) b = c * pair w a b := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem refl_iso (w f : I → K) (nz : pair w f f ≠ 0) (a b : I → K) :
    pair w (refl w f a) (refl w f b) = pair w a b := by
  unfold refl
  rw [pair_sub, pair_scale, pair_comm w a, pair_sub, pair_scale,
      pair_comm w f (fun i => _ - _), pair_sub, pair_scale, pair_comm w b a, pair_comm w b f]
  field_simp
  ring

theorem refl_fix (w f a : I → K) (h : pair w f a = 0) : refl w f a = a := by
  funext i
  simp [refl,h]

theorem refl_matrix (w f : I → K) : ∃ R, ∀ a, mix R a = refl w f a := by
  classical
  let R := fun i j => (if j = i then (1:K) else 0) -
        2 * w j * f j / pair w f f * f i
  refine ⟨R,fun a => ?_⟩
  funext i
  simp only [mix,R,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Fintype.sum_ite_eq',
    refl,pair,div_eq_mul_inv]
  congr 1
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem fixed_zero {p : ListData I X K} {f : I → K} (hf : Axis p f)
    {a : I → K} (ha : Perp p a) (hz : pair p.w a f = 0) : a = fun _ => 0 := by
  obtain ⟨t,ht⟩ := hf.line a ha
  rw [funext ht, pair_scale] at hz
  have h := (mul_eq_zero.mp hz).resolve_right hf.nz
  funext i
  rw [ht,h,zero_mul]

theorem line_action {p : ListData I X K} {f : I → K} (hf : Axis p f)
    {C : I → I → K} (iso : Isometry p.w p.w C)
    (co : mix C (oneCol I K) = oneCol I K) (cl : ∀ x, mix C (col p.l x) = col p.l x) :
    (∀ a, mix C a = a) ∨ ∀ a, mix C a = refl p.w f a := by
  have fixed (a b : I → K) (h : mix C b = b) :
      pair p.w (mix C a) b = pair p.w a b := by
    have e := iso a b
    rw [h] at e
    exact e
  have normalC : Perp p (mix C f) :=
    ⟨(fixed f _ co).trans hf.normal.1, fun x => (fixed f _ (cl x)).trans (hf.normal.2 x)⟩
  obtain ⟨t,ht⟩ := hf.line _ normalC
  have sqt : t^2 = 1^2 := by
    have e := iso f f
    rw [funext ht,pair_scale,pair_comm,pair_scale] at e
    apply mul_right_cancel₀ hf.nz
    rw [sq,mul_assoc,e,one_pow,one_mul]
  have test (a : I → K) : pair p.w a f = t * pair p.w (mix C a) f := by
    have h := iso a f
    rw [funext ht,pair_comm,pair_scale,pair_comm p.w f] at h
    exact h.symm
  have equal (a b : I → K)
      (h1 : pair p.w b (oneCol I K) = pair p.w a (oneCol I K))
      (hl : ∀ x, pair p.w b (col p.l x) = pair p.w a (col p.l x))
      (ht' : pair p.w b f = pair p.w (mix C a) f) : mix C a = b := by
    have e := fixed_zero hf (a := fun i => mix C a i - b i)
      ⟨by rw [pair_sub,fixed _ _ co,h1,sub_self],
       fun x => by rw [pair_sub,fixed _ _ (cl x),hl,sub_self]⟩
      (by rw [pair_sub,ht',sub_self])
    exact funext (fun i => sub_eq_zero.mp (congrFun e i))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqt with h|h
  · left
    exact fun a => equal a a rfl (fun _ => rfl) (by simpa [h] using test a)
  · right
    intro a
    apply equal
    · unfold refl
      rw [pair_sub,pair_scale,hf.normal.1,mul_zero,sub_zero]
    · intro x
      unfold refl
      rw [pair_sub,pair_scale,hf.normal.2 x,mul_zero,sub_zero]
    · unfold refl
      rw [pair_sub,pair_scale,div_mul_cancel₀ _ hf.nz,pair_comm p.w f a,test a,h]
      ring


theorem reflection_neq [CharZero K] {p : ListData I X K} {f : I → K}
    (hf : Axis p f) (ind : Independent p.g) :
    ¬ ∀ x, refl p.w f (col p.g x) = col p.g x := by
  intro h
  have proj (x : X) : pair p.w f (col p.g x) = 0 := by
    have e := congrArg (fun a => pair p.w a f) (h x)
    change pair p.w (refl p.w f (col p.g x)) f = pair p.w (col p.g x) f at e
    unfold refl at e
    rw [pair_sub,pair_scale,div_mul_cancel₀ _ hf.nz] at e
    exact (mul_eq_zero.mp (sub_eq_self.mp e)).resolve_left (by norm_num)
  have z := ind (fun i => p.w i * f i) proj
  apply hf.nz
  exact Finset.sum_eq_zero (fun i _ => by rw [z i, zero_mul])

theorem exactly_two [CharZero K] {Lin Quad : (X → K) → Prop} {p : ListData I X K}
    {f : I → K} (cq : Closed Quad I) (hp : Legal Lin Quad p)
    (ind : Independent p.g) (dist : Function.Injective p.l) (hf : Axis p f)
    (fiber : FiberClaim Lin Quad p) : TwoClaim Lin Quad p := by
  obtain ⟨R,hr⟩ := refl_matrix p.w f
  let r : ListData I X K := {p with g := fun i x => mix R (col p.g x) i}
  have legal : Legal Lin Quad r :=
    ⟨hp.1,hp.2.1,hp.2.2.1,fun i => cq.sum (fun j x => R i j * p.g j x)
        (fun j => cq.mul _ _ (hp.2.2.2 j))⟩
  have orb : Orbit p r := by
    refine ⟨Equiv.refl I,R,fun _ => rfl,fun _ => rfl,?_,?_,?_,fun _ _ => rfl⟩
    · intro a b
      rw [hr,hr]
      exact refl_iso _ _ hf.nz a b
    · rw [hr]
      exact refl_fix _ _ _ hf.normal.1
    · intro x
      rw [hr]
      exact refl_fix _ _ _ (hf.normal.2 x)
  refine ⟨r,legal,from_orbit orb,?_,?_⟩
  · rintro ⟨e,_,hl,hg⟩
    apply reflection_neq hf ind
    intro x
    rw [← hr]
    funext i
    have he : e i = i := dist (hl i)
    have h := hg i
    rw [he] at h
    exact congrFun h x
  · intro q hq hs
    obtain ⟨e,C,we,le,isom,h1,hl,hg⟩ := (fiber q hq).mp hs
    rcases line_action hf isom h1 hl with act|act
    · exact .inl ⟨e,we,le,fun i => funext (fun x => by rw [hg,act];rfl)⟩
    · right
      refine ⟨e,we,le,fun i => funext (fun x => ?_)⟩
      change q.g (e i) x = mix R (col p.g x) i
      rw [hg,act,hr]

#print axioms line_action
#print axioms exactly_two
end GFM
