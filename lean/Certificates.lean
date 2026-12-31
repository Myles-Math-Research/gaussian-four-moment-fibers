import Chart
import Homogeneous
set_option autoImplicit false
noncomputable section
namespace GFM.Cert

variable {K F I R J X : Type} [Field K] [Field F] [Fintype R] [Fintype J]

-- Split columns of a linear system into the selected minor and all
-- remaining columns. S lists known relations in this same coordinate order.
def readRows (M : R → R ⊕ J → K) (x : R ⊕ J → K) (i : R) :=
  ∑ j, M i j * x j

def generate (S : R ⊕ J → J → K) (c : J → K) (i : R ⊕ J) :=
  ∑ j, S i j * c j

def KernelClaim (K F R J : Type) [Field K] [Field F] [Fintype R] [Fintype J] : Prop :=
  ∀ (M : R → R ⊕ J → K) (S : R ⊕ J → J → K)
    (r : Chart.Reduction K F) (sample : R → R → F),
    (∀ i j, r.rel (M i (.inl j)) (sample i j)) →
    Chart.Full sample →
    (∀ c, (∀ i, generate S c i = 0) → ∀ j, c j = 0) →
    (∀ i j, readRows M (fun l => S l j) i = 0) →
    ∀ x, (∀ i, readRows M x i = 0) ↔ ∃ c, x = generate S c

theorem accepted : KernelClaim K F R J := by
  intro M S r sample red full ind rel
  have pivot : Chart.Full (fun i j => M i (.inl j)) :=
    (Chart.transfer r _ sample red full).1
  have known (c : J → K) (i : R) : readRows M (generate S c) i = 0 := by
    have h (j : J) : (∑ l, M i l * S l j) = 0 := rel i j
    simp only [readRows,generate,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,h,zero_mul,Finset.sum_const_zero]
  have zero (x : R ⊕ J → K) (hx : ∀ i, readRows M x i = 0)
      (hz : ∀ j, x (.inr j) = 0) : ∀ l, x l = 0 := by
    have z := pivot (fun j => x (.inl j)) (fun i => by
      simpa only [readRows,Fintype.sum_sum_type,hz,mul_zero,Finset.sum_const_zero,
        add_zero,mix] using hx i)
    exact fun l => Sum.rec (motive := fun i => x i = 0) z hz l
  let T : J → J → K := fun i j => S (.inr i) j
  have onto := op_onto _ (mix_lin T) (fun c hc => ind c (zero _ (known c) hc))
  intro x
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := onto (fun j => x (.inr j))
    have q := zero (fun i => x i - generate S c i) (fun i => by
      change (∑ l, M i l * (x l - generate S c l)) = 0
      simp only [mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hx i).trans (known c i).symm))
      (fun j => sub_eq_zero.mpr (congrFun hc j).symm)
    exact ⟨c,funext (fun i => sub_eq_zero.mp (q i))⟩
  · rintro ⟨c,rfl⟩
    exact known c

variable [Fintype I]

theorem free {g : I → X → K} (ind : Independent g) (C D : I → I → K)
    (same : ∀ x, mix C (col g x) = mix D (col g x)) : C = D := by
  funext i j
  apply sub_eq_zero.mp
  apply ind (fun h => C i h - D i h) _ j
  intro x
  simp only [sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun (same x) i)

theorem skew_relation [CharZero K] (A : I → I → K)
    (skew : ∀ i j, A i j = - A j i) (a : I → K) :
    (∑ i, a i * mix A a i) = 0 := by
  let s := ∑ i, a i * mix A a i
  have h : s = -s := by
    simp only [s,mix,Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [skew j i]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp h

theorem homogeneous_relation [CharZero K] (p : ListData I X K)
    (A : I → I → K) (skew : ∀ i j, A i j = -A j i)
    (const : ∀ i, mix A (oneCol I K) i = 0)
    (means : ∀ x i, mix A (col p.l x) i = 0)
    (z : K) (x : X) :
    (∑ i, (homog p).g i (z,x) * mix A (col p.g x) i) = 0 := by
  have e (i : I) : mix A (col (homog p).g (z,x)) i = mix A (col p.g x) i := by
    calc
      _ = z^2 * mix A (oneCol I K) i + 2*z * mix A (col p.l x) i + mix A (col p.g x) i := by
        simp only [mix,homog,oneCol,col,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [const,means,mul_zero,mul_zero,zero_add,zero_add]
  simpa only [e,col] using skew_relation A skew (col (homog p).g (z,x))

theorem no_duplicates {p q : ListData I X K} (dist : Function.Injective p.l)
    (h : Orbit p q) : Function.Injective q.l := by
  obtain ⟨e,_,_,l,_⟩ := h
  intro a b eq
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  rw [l,l] at eq
  exact congrArg e (dist eq)

#print axioms accepted
#print axioms free
#print axioms homogeneous_relation
#print axioms no_duplicates
end GFM.Cert
