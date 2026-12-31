import Pair
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

structure Closed (P : (X → K) → Prop) (I : Type) [Fintype I] : Prop where
  sub : ∀ f g, P f → P g → P (fun x => f x - g x)
  mul : ∀ c f, P f → P (fun x => c * f x)
  sum : ∀ f : I → X → K, (∀ i, P (f i)) → P (fun x => ∑ i, f i x)

def Independent (g : I → X → K) : Prop :=
  ∀ a : I → K, (∀ x, (∑ i, a i * g i x) = 0) → ∀ i, a i = 0

def CubicRank (Lin : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∀ (d : I → X → K) (c : I → K), (∀ i, Lin (d i)) →
    (∀ x, (∑ i, d i x * p.g i x) = ∑ i, c i * p.l i x ^ 3) →
      (∀ i, c i = 0) ∧ ∀ i x, d i x = 0

def powerSum (p : ListData I X K) (n : ℕ) (x : X) := ∑ i, p.w i * p.l i x ^ n

-- The only Waring input concerns a pure form. It contains no quadrics.
def PureUnique (Lin : (X → K) → Prop) (p : ListData I X K) : Prop :=
  ∀ (v : I → K) (l : I → X → K), (∀ i, v i ≠ 0) → (∀ i, Lin (l i)) →
    (∀ x, powerSum p 4 x = ∑ i, v i * l i x ^ 4) →
    ∃ (e : Equiv.Perm I) (s : I → K),
      (∀ i, v (e i) * s i ^ 4 = p.w i) ∧ (∀ i x, l (e i) x = s i * p.l i x)

def Frame (p q : ListData I X K) (C : I → I → K) : Prop :=
  ∀ x, col q.g x = mix C (col p.g x)

theorem raw_conversion (l s : K) :
    (3*l*(l^2+s)-2*l^3 = l^3+3*l*s) ∧
    (3*(l^2+s)^2-2*l^4 = l^4+6*l^2*s+3*s^2) ∧
    (l^2+s-l^2 = s) := by constructor <;> first | ring1 | constructor <;> ring

theorem second_pair (p : ListData I X K) (x : X) :
    m2 p x = pair p.w (oneCol I K) (col p.g x) := by simp [m2,pair,oneCol,col]

theorem third_pair (p : ListData I X K) (x : X) :
    m3 p x = 3 * pair p.w (col p.l x) (col p.g x) - 2 * powerSum p 3 x := by
  unfold m3 pair powerSum col
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem fourth_pair (p : ListData I X K) (x : X) :
    m4 p x = 3 * pair p.w (col p.g x) (col p.g x) - 2 * powerSum p 4 x := by
  unfold m4 pair powerSum col
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem fix_of_pair {w v : I → K} (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {C : I → I → K} (iso : Isometry w v C) (a b : I → K)
    (h : ∀ d, pair w a d = pair v b (mix C d)) : mix C a = b := by
  apply sep v hv
  intro x
  obtain ⟨d,rfl⟩ := iso_onto w v hw _ (mix_lin C) iso x
  rw [iso, h]

theorem adj_closed {Lin : (X → K) → Prop} (cl : Closed Lin I)
    (w v : I → K) (C : I → I → K) (l : I → X → K) (hl : ∀ i, Lin (l i)) (i : I) :
    Lin (fun x => adj w v C (col l x) i) := by
  have ht := cl.sum (fun j x => (v j * C j i) * l j x) (fun j => cl.mul _ _ (hl j))
  have he : (fun x => adj w v C (col l x) i) =
      (fun x => (w i)⁻¹ * ∑ j, v j * C j i * l j x) := by
    funext x
    simp only [adj,col,div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  exact cl.mul _ _ ht

theorem lock_const {p q : ListData I X K} {C : I → I → K} (hw : ∀ i, p.w i ≠ 0)
    (hv : ∀ i, q.w i ≠ 0) (ind : Independent p.g) (iso : Isometry p.w q.w C)
    (fr : Frame p q C) (m : m2 p = m2 q) :
    mix C (oneCol I K) = oneCol I K := by
  let a := adj p.w q.w C (oneCol I K)
  have h : a = oneCol I K := by
    have t := ind (fun i => p.w i * (a i - 1)) (by
      intro x
      have z := congrFun m x
      rw [second_pair,second_pair,fr,← adj_pair _ _ hw] at z
      have u : pair p.w (fun i => a i - oneCol I K i) (col p.g x) = 0 :=
        by rw [pair_sub]; exact sub_eq_zero.mpr z.symm
      exact u)
    funext i
    exact sub_eq_zero.mp ((mul_eq_zero.mp (t i)).resolve_left (hw i))
  apply fix_of_pair hw hv iso
  intro d
  rw [← adj_pair _ _ hw]
  exact (congrArg (fun z => pair p.w z d) h).symm

theorem act_sum {p q : ListData I X K} (e : Equiv.Perm I)
    (we : ∀ i, q.w (e i) = p.w i) (le : ∀ i, q.l (e i) = p.l i) (n : ℕ) (x : X) :
    powerSum q n x = powerSum p n x := by
  unfold powerSum
  rw [← Equiv.sum_comp e (fun i => q.w i * q.l i x ^ n)]
  simp only [we,le]

theorem from_orbit {p q : ListData I X K} (h : Orbit p q) : Same p q := by
  obtain ⟨e,C,we,le,iso,f1,fl,fg⟩ := h
  have pairEq (a : I → K) (b : I → K) (ha : ∀ i, a (e i) = mix C b i) (x : X) :
      pair q.w a (col q.g x) = pair p.w b (col p.g x) := by
    rw [← iso b (col p.g x)]
    unfold pair col
    rw [← Equiv.sum_comp e (fun i => q.w i * a i * q.g i x)]
    exact Finset.sum_congr rfl (fun i _ => by rw [we,ha,fg];rfl)
  refine ⟨?_,?_,?_,?_⟩ <;> funext x
  · unfold m1
    rw [← Equiv.sum_comp e (fun i => q.w i * q.l i x)]
    simp only [we,le]
  · rw [second_pair,second_pair,pairEq _ (oneCol I K) (fun i => by rw [f1];rfl)]
  · rw [third_pair,third_pair,act_sum e we le,pairEq _ (col p.l x)
        (fun i => by rw [fl];simp only [col,le])]
  · rw [fourth_pair,fourth_pair,act_sum e we le,pairEq _ (col p.g x) (fg x)]


variable [CharZero K]
theorem pure_eq {p q : ListData I X K} {C : I → I → K} (fr : Frame p q C)
    (iso : Isometry p.w q.w C) (same : m4 p = m4 q) (x : X) :
    powerSum p 4 x = powerSum q 4 x := by
  have h := congrFun same x
  rw [fourth_pair,fourth_pair,fr,iso] at h
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (sub_right_inj.mp h)

theorem lock_means {Lin : (X → K) → Prop} (cl : Closed Lin I)
    {p q : ListData I X K} {C : I → I → K} (hw : ∀ i, p.w i ≠ 0) (hv : ∀ i, q.w i ≠ 0)
    (hl : ∀ i, Lin (p.l i)) (hm : ∀ i, Lin (q.l i))
    (cr : CubicRank Lin p) (pu : PureUnique Lin p)
    (fr : Frame p q C) (iso : Isometry p.w q.w C) (t : m3 p = m3 q) (f : m4 p = m4 q) :
    (∀ x, mix C (col p.l x) = col q.l x) ∧
    ∃ e : Equiv.Perm I, (∀ i, q.w (e i) = p.w i) ∧ (∀ i, q.l (e i) = p.l i) := by
  obtain ⟨e,s,ws,ls⟩ := pu q.w q.l hv hm (pure_eq fr iso f)
  let d := fun i x => 3 * p.w i * (p.l i x - adj p.w q.w C (col q.l x) i)
  let c := fun i => 2 * (p.w i - q.w (e i) * s i ^ 3)
  have ld : ∀ i, Lin (d i) := fun i =>
    cl.mul _ _ (cl.sub _ _ (hl i) (adj_closed cl p.w q.w C q.l hm i))
  have eq (x : X) : (∑ i, d i x * p.g i x) = ∑ i, c i * p.l i x ^ 3 := by
    have h := congrFun t x
    rw [third_pair,third_pair,fr,← adj_pair _ _ hw] at h
    calc
      _ = 3 * pair p.w (col p.l x) (col p.g x) -
          3 * pair p.w (adj p.w q.w C (col q.l x)) (col p.g x) := by
        unfold pair
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by dsimp only [d,col]; ring)
      _ = 2 * powerSum p 3 x - 2 * powerSum q 3 x := by
        rw [sub_eq_iff_eq_add.mp h]
        ring
      _ = _ := by
        unfold powerSum
        rw [← Equiv.sum_comp e (fun i => q.w i * q.l i x ^ 3)]
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [ls]; dsimp only [c]; ring)
  obtain ⟨hc,hd⟩ := cr d c ld eq
  have one (i : I) : s i = 1 := by
    have h3 : p.w i = q.w (e i) * s i ^ 3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hc i)).resolve_left (by norm_num))
    apply mul_left_cancel₀ (hw i)
    rw [mul_one]
    calc
      _ = (q.w (e i) * s i ^ 3) * s i := congrArg (fun z => z * s i) h3
      _ = q.w (e i) * s i ^ 4 := by ring
      _ = _ := ws i
  constructor
  · intro x
    have had : col p.l x = adj p.w q.w C (col q.l x) := by
      funext i
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hd i x)).resolve_left
        (mul_ne_zero (by norm_num) (hw i)))
    apply fix_of_pair hw hv iso
    intro b
    rw [had,adj_pair _ _ hw]
  · exact ⟨e, fun i => by simpa [one i] using ws i,
      fun i => funext (fun x => by simpa [one i] using ls i x)⟩

theorem lower {Lin : (X → K) → Prop} (cl : Closed Lin I)
    {p q : ListData I X K} {C : I → I → K} (hw : ∀ i, p.w i ≠ 0) (hv : ∀ i, q.w i ≠ 0)
    (hl : ∀ i, Lin (p.l i)) (hm : ∀ i, Lin (q.l i))
    (ind : Independent p.g) (cr : CubicRank Lin p) (pu : PureUnique Lin p)
    (fr : Frame p q C) (iso : Isometry p.w q.w C)
    (b : m2 p = m2 q) (t : m3 p = m3 q) (f : m4 p = m4 q) : Orbit p q := by
  obtain ⟨hc,e,we,le⟩ := lock_means cl hw hv hl hm cr pu fr iso t f
  have co := lock_const hw hv ind iso fr b
  let B := fun i => C (e i)
  have be (z : I → K) (i : I) : mix B z i = mix C z (e i) := rfl
  refine ⟨e, B, we, le, ?_, ?_, ?_, ?_⟩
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
    exact congrFun (fr x) (e i)

#print axioms from_orbit
#print axioms lower
end GFM
