import Model
import Lower
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I K : Type} [Fintype I] [Field K] {n : ℕ}

theorem closed_LinN : Closed (@LinN K _ n) I := by
  constructor
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨fun j => a j - b j,funext (fun x => by simp only [lin,sub_mul,Finset.sum_sub_distrib])⟩
  · rintro c _ ⟨a,rfl⟩
    exact ⟨fun j => c*a j,funext (fun x => by simp only [lin,Finset.mul_sum,mul_assoc])⟩
  · intro f h
    choose a ha using h
    refine ⟨fun j => ∑ i, a i j,funext (fun x => ?_)⟩
    simp only [ha,lin,Finset.sum_mul]
    exact Finset.sum_comm

theorem closed_QuadN : Closed (@QuadN K _ n) I := by
  constructor
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨fun i j => a i j - b i j, funext (fun x => by
      simp only [quad,sub_mul,Finset.sum_sub_distrib])⟩
  · rintro c _ ⟨a,rfl⟩
    exact ⟨fun i j => c*a i j,funext (fun x => by simp only [quad,Finset.mul_sum,mul_assoc])⟩
  · intro f h
    choose a ha using h
    refine ⟨fun j k => ∑ i, a i j k,funext (fun x => ?_)⟩
    simp only [ha,quad,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem squareN (a x : Vec n K) : lin a x ^ 2 = quad (fun i j => a i * a j) x := by
  simp only [sq,lin,quad,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem encodedN (c : Component n K) : QuadN (conditional c) := by
  refine ⟨fun i j => c.mean i * c.mean j + c.cov i j,funext (fun x => ?_)⟩
  simp only [conditional,squareN,quad,add_mul,Finset.sum_add_distrib]

variable [CharZero K]
theorem symmN {g : Vec n K → K} (hg : QuadN g) :
    ∃ A, g = quad A ∧ ∀ i j, A i j = A j i := by
  obtain ⟨A,rfl⟩ := hg
  refine ⟨fun i j => (A i j + A j i) / 2,?_,fun i j => by ring⟩
  funext x
  have h : (∑ i, ∑ j, A j i * x i * x j) = quad A x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
  rw [two_mul,← h]
  conv => lhs; lhs; rw [h]
  simp only [quad,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

def basisVec (i : Fin n) : Vec n K := fun j => if j = i then 1 else 0

omit [CharZero K] in
theorem read_mean (a : Vec n K) (i : Fin n) : lin a (basisVec i) = a i := by
  simp [lin,basisVec]

omit [CharZero K] in
theorem polarize (A : Fin n → Fin n → K) (i j : Fin n) :
    quad A (fun k => basisVec i k + basisVec j k) -
    quad A (basisVec i) - quad A (basisVec j) = A i j + A j i := by
  simp [quad,basisVec,mul_add,Finset.sum_add_distrib]
  ring

theorem acceptedConversion : Conversion n K := by
  constructor
  · intro l g
    constructor
    · rintro ⟨⟨a,rfl⟩,hg⟩
      have hd := (closed_QuadN (I := Fin 1)).sub g _ hg
        (show QuadN (fun x => lin a x ^ 2) from ⟨_,funext (squareN a)⟩)
      obtain ⟨A,hA,hs⟩ := symmN hd
      refine ⟨⟨a,A,hs⟩,rfl,funext (fun x => ?_)⟩
      change g x = lin a x ^ 2 + quad A x
      rw [← hA]
      ring
    · rintro ⟨c,rfl,rfl⟩
      exact ⟨⟨_,rfl⟩,encodedN c⟩
  · rintro ⟨a,A,ha⟩ ⟨b,B,hb⟩ means cond
    change lin a = lin b at means
    have eq : a = b := funext (fun i => by rw [← read_mean a i,means,read_mean])
    subst b
    have h (x : Vec n K) : quad A x = quad B x := add_left_cancel (congrFun cond x)
    have eqm : A = B := by
      funext i j
      have t := polarize A i j
      rw [h,h,h,polarize B,hb j i,ha j i,← two_mul,← two_mul] at t
      exact mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) t.symm
    subst B
    rfl

#print axioms acceptedConversion
end GFM
