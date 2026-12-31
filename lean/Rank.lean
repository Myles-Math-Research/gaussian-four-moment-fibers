import Recovery
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K] [Fintype I]

def aug {A : Type} (g : I → A) (u : A) : Option I → A := fun i => i.elim u g

-- P3 and P5 together. The skew part acts on all k+1 generators.
def Joint (Lin Quad : (X → K) → Prop) (p : ListData I X K) (u : X → K) : Prop :=
  ∀ (r : Option I → X → K) (m : I → X → K),
    (∀ i, Quad (r i)) → (∀ i, Lin (m i)) →
    (∀ x, (∑ i, aug p.g u i x * r i x) = ∑ i, p.l i x ^ 3 * m i x) →
    (∀ i x, m i x = 0) ∧
      ∃ A : Option I → Option I → K, (∀ i j, A i j = - A j i) ∧
         ∀ i x, r i x = ∑ j, A i j * aug p.g u j x

def DerivativeSpace (Lin Quad : (X → K) → Prop) (p : ListData I X K) (v : X → K) : Prop :=
  ∃ (r m : I → X → K), (∀ i, Quad (r i)) ∧ (∀ i, Lin (m i)) ∧
    ∀ x, v x = (∑ i, p.g i x * r i x) + ∑ i, p.l i x ^ 3 * m i x

theorem outside {g : I → X → K} {u : X → K} (hi : Independent (aug g u)) :
    ¬ SpanQ g u := by
  rintro ⟨c,h⟩
  have a := hi (aug (fun i => -c i) 1) (fun x => by
    rw [Fintype.sum_option]
    change 1 * u x + (∑ i, -c i * g i x) = 0
    simp only [one_mul, neg_mul, Finset.sum_neg_distrib, h, add_neg_cancel]) none
  exact (one_ne_zero : (1:K) ≠ 0) a

theorem retain_indep {g : I → X → K} {u : X → K} (hi : Independent (aug g u)) :
    Independent g := by
  intro c h i
  refine hi (aug c 0) ?_ (some i)
  intro x
  rw [Fintype.sum_option]
  change 0 * u x + (∑ i, c i * g i x) = 0
  rw [h,zero_mul,add_zero]

variable [CharZero K]

theorem quotient_test {Lin Quad : (X → K) → Prop} {p : ListData I X K}
    {u q : X → K} (cq : Closed Quad I) (ker : Joint Lin Quad p u)
    (hq : Quad q) (mem : DerivativeSpace Lin Quad p (fun x => q x * u x)) :
    SpanQ p.g q := by
  obtain ⟨r,m,hr,hm,h⟩ := mem
  let rr := aug (fun i x => -r i x) q
  have hrr (i : Option I) : Quad (rr i) := by
    cases i with
    | none => exact hq
    | some j =>
      change Quad (fun x => -r j x)
      simpa using cq.mul (-1) _ (hr j)
  have eq (x : X) : (∑ i, aug p.g u i x * rr i x) = ∑ i, p.l i x ^ 3 * m i x := by
    rw [Fintype.sum_option]
    change u x * q x + (∑ i, p.g i x * -r i x) = _
    simp only [mul_neg,Finset.sum_neg_distrib,mul_comm (u x) (q x)]
    dsimp only at h
    rw [h x]
    ring
  obtain ⟨_,A,skew,f⟩ := ker rr m hrr hm eq
  have z : A none none = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
    rw [two_mul,mul_zero,← sub_neg_eq_add,← skew,sub_self]
  refine ⟨fun i => A none (some i),fun x => ?_⟩
  have hx := f none x
  rw [Fintype.sum_option,z,zero_mul,zero_add] at hx
  exact hx

theorem large_fiber {Lin Quad : (X → K) → Prop} {p : ListData I X K} {u : X → K}
    (cl : Closed Lin I) (cq : Closed Quad I) (hp : Legal Lin Quad p)
    (hu : Quad u) (hi : Independent (aug p.g u)) (cr : CubicRank Lin p)
    (ker : Joint Lin Quad p u) (pu : PureUnique Lin p)
    (reg : ∀ v, Tangent (Legal Lin Quad) p v → DerivativeSpace Lin Quad p v) :
    FiberClaim Lin Quad p := by
  have test : ∀ q, Quad q → Tangent (Legal Lin Quad) p (fun x => q x * u x) → SpanQ p.g q :=
    fun q hq h => quotient_test cq ker hq (reg _ h)
  exact acceptedFiber cl cq hp (retain_indep hi) cr pu
    (fun q hq h => test q hq (h u hu)) (off_square hu (outside hi) test)

#print axioms large_fiber
end GFM
