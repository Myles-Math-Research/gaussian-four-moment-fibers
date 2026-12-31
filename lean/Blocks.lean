import Certificates
set_option autoImplicit false
noncomputable section
namespace GFM.Block
open GFM.Cert
variable {B K : Type} [Fintype B] [Field K]

/-! One block per exact support. The system may use different primes and
different ranks on every support. Pivot rows are selected independently.
A column can also meet a smaller support. Its contribution there must
vanish on the known generators, which are the skew relations in degree
four and the empty list in degree three. -/
structure Patch (K : Type) [Field K] where
  size : ℕ
  drop : ℕ
  M : Fin size → Fin size ⊕ Fin drop → K
  S : Fin size ⊕ Fin drop → Fin drop → K

abbrev Patch.C (p : Patch K) := Fin p.size ⊕ Fin p.drop

def Checked (p : Patch K) : Prop :=
  (∃ (F : Type) (_ : Field F) (r : Chart.Reduction K F)
     (N : Fin p.size → Fin p.size → F),
      (∀ i j, r.rel (p.M i (.inl j)) (N i j)) ∧ Chart.Full N) ∧
  (∀ c, (∀ i, generate p.S c i = 0) → ∀ j, c j = 0) ∧
  (∀ i j, readRows p.M (fun l => p.S l j) i = 0)

abbrev Cross (p : B → Patch K) :=
  ∀ b d, Fin (p b).size → (p d).C → K

def OffDiagonal (p : B → Patch K) (level : B → ℕ) (A : Cross p) : Prop :=
  (∀ b d, level b ≤ level d → ∀ i j, A b d i j = 0) ∧
  ∀ b d i j, (∑ l, A b d i l * (p d).S l j) = 0

def System (p : B → Patch K) (A : Cross p) (x : ∀ b, (p b).C → K) : Prop :=
  ∀ b i, readRows (p b).M (x b) i +
    (∑ d, ∑ j, A b d i j * x d j) = 0

def Claim (B K : Type) [Fintype B] [Field K] : Prop :=
  ∀ (p : B → Patch K) (level : B → ℕ) (A : Cross p),
    (∀ b, Checked (p b)) → OffDiagonal p level A →
    ∀ x, System p A x ↔ ∀ b, ∃ c, x b = generate (p b).S c

theorem local_kernel (p : Patch K) (h : Checked p) (x : p.C → K) :
    (∀ i, readRows p.M x i = 0) ↔ ∃ c, x = generate p.S c := by
  obtain ⟨⟨F,inst,r,N,rr,full⟩,ind,rel⟩ := h
  exact Cert.accepted p.M p.S r N rr full ind rel x

omit [Fintype B] in
theorem off_zero {p : B → Patch K} {level : B → ℕ} {A : Cross p}
    (h : OffDiagonal p level A) (b d : B) (i : Fin (p b).size)
    (x : (p d).C → K) (hx : ∃ c, x = generate (p d).S c) :
    (∑ j, A b d i j * x j) = 0 := by
  obtain ⟨c,rfl⟩ := hx
  simp only [generate,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h.2 b d i,zero_mul,Finset.sum_const_zero]

theorem accepted : Claim B K := by
  intro p level A cert h x
  constructor
  · intro sys b
    suffices aux : ∀ t : ℕ, ∀ a, level a ≤ t → ∃ c, x a = generate (p a).S c from
      aux _ b (le_refl _)
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro a ha
      apply (local_kernel (p a) (cert a) (x a)).mp
      intro i
      have z : (∑ d, ∑ j, A a d i j * x d j) = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        rcases le_or_gt (level a) (level d) with le|lt
        · simp only [h.1 a d le,zero_mul,Finset.sum_const_zero]
        · exact off_zero h a d i _ (ih _ (lt_of_lt_of_le lt ha) d (le_refl _))
      simpa only [z,add_zero] using sys a i
  · intro reps b i
    have diag := (local_kernel (p b) (cert b) (x b)).mpr (reps b) i
    rw [diag,zero_add]
    exact Finset.sum_eq_zero (fun d _ => off_zero h b d i _ (reps d))

#print axioms GFM.Block.accepted
end GFM.Block
