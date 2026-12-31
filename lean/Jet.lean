import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Implicit equations and quadratic jets of Gaussian fourth moments over a field
of characteristic zero. The ambient coordinates are evaluations indexed by X.
-/
namespace GFM.Jet

/-- Polynomial tests in the ambient coordinates. -/
inductive Test (K X : Type)
  | const (a : K)
  | coord (x : X)
  | add (A B : Test K X)
  | mul (A B : Test K X)

variable {K X I : Type} [Field K]

/-- Evaluate a polynomial test. -/
def Test.eval : Test K X → (X → K) → K
  | const a, _ => a
  | coord x, p => p x
  | add A B, p => A.eval p + B.eval p
  | mul A B, p => A.eval p * B.eval p

/-- Formal directional derivative at p along d. -/
def Test.diff : Test K X → (X → K) → (X → K) → K
  | const _, _, _ => 0
  | coord x, _, d => d x
  | add A B, p, d => A.diff p d + B.diff p d
  | mul A B, p, d => A.diff p d * B.eval p + A.eval p * B.diff p d

/-- A quadratic curve with initial point p, velocity r and quadratic term a s. -/
def curve (p r s : X → K) (a t : K) (x : X) : K :=
  p x + t * r x + t^2 * a * s x

variable [Fintype I]

/-- Homogeneous fourth moment in shifted coordinates g = mean^2 + covariance. -/
def fourth (w : I → K) (l g : I → X → K) (x : X) : K :=
  ∑ i, w i * (3 * g i x ^ 2 - 2 * l i x ^ 4)

/-- The polynomial equation holds under independent perturbations along u. -/
def Vanishes (F : Test K X) (w : I → K) (l g : I → X → K) (u : X → K) : Prop :=
  ∀ (d : I → K) (t : K), F.eval (fourth w l (fun i x => g i x + t * d i * u x)) = 0

/-- The target for the second order comparison, independent of its proof. -/
def GramClaim (K X I : Type) [Field K] [Fintype I] : Prop :=
  ∀ (F : Test K X) (w v : I → K) (l g m h : I → X → K) (u : X → K),
  (∀ x, fourth w l g x = fourth v m h x) →
  Vanishes F w l g u → Vanishes F v m h u →
  F.diff (fourth w l g) (fun x => u x ^ 2) ≠ 0 →
  ∀ (a b : I → K),
  (∀ x, ∑ i, w i * a i * g i x = ∑ i, v i * b i * h i x) →
  ∑ i, w i * (a i)^2 = ∑ i, v i * (b i)^2

/-- The target for the first order test, independent of its proof. -/
def TangentClaim (K X I : Type) [Field K] [Fintype I] : Prop :=
  ∀ (F : Test K X) (w : I → K) (l g : I → X → K) (u : X → K),
  Vanishes F w l g u →
  ∀ a : I → K, F.diff (fourth w l g) (fun x => (∑ i, w i * a i * g i x) * u x) = 0


/- An elementary polynomial identity principle. Each function used below has
   an iterated forward difference that vanishes. This lets us deduce the
   missing value at zero from all positive integer values. -/

private def delta (p : K → K) (t : K) : K := p (t + 1) - p t

private inductive FiniteDiff : (K → K) → Prop
  | zero : FiniteDiff (fun _ => 0)
  | step {p : K → K} (hp : FiniteDiff (delta p)) : FiniteDiff p

private theorem FiniteDiff.const (c : K) : FiniteDiff (fun _ => c) := by
  apply FiniteDiff.step
  unfold delta
  simp only [sub_self]
  exact FiniteDiff.zero

private theorem FiniteDiff.ident : FiniteDiff (fun t : K => t) := by
  apply FiniteDiff.step
  unfold delta
  simp only [add_sub_cancel_left]
  exact FiniteDiff.const 1

private theorem FiniteDiff.next {p : K → K} (hp : FiniteDiff p) :
    FiniteDiff (delta p) := by
  cases hp with
  | zero =>
    unfold delta
    simp only [sub_self]
    exact FiniteDiff.zero
  | step h => exact h

private theorem FiniteDiff.add {p q : K → K} (hp : FiniteDiff p) (hq : FiniteDiff q) :
    FiniteDiff (fun t => p t + q t) := by
  induction hp generalizing q with
  | zero => simpa using hq
  | @step p _ ih =>
    apply FiniteDiff.step
    rw [show delta (fun t => p t + q t) = fun t => delta p t + delta q t by
      funext t
      unfold delta
      ring]
    exact ih hq.next

private theorem FiniteDiff.mul {p q : K → K} (hp : FiniteDiff p) (hq : FiniteDiff q) :
    FiniteDiff (fun t => p t * q t) := by
  induction hp generalizing q with
  | zero => simpa only [zero_mul] using (FiniteDiff.zero (K := K))
  | @step p _ ih =>
    induction hq with
    | zero => simpa only [mul_zero] using (FiniteDiff.zero (K := K))
    | @step q hq jh =>
      apply FiniteDiff.step
      rw [show delta (fun t => p t * q t) =
        fun t => delta p t * q t + p t * delta q t + delta p t * delta q t by
        funext t
        unfold delta
        ring]
      exact ((ih (FiniteDiff.step hq)).add jh).add (ih hq)

private theorem FiniteDiff.at_zero {p : K → K} (hp : FiniteDiff p)
    (vanish : ∀ n : ℕ, p ((n : K) + 1) = 0) : p 0 = 0 := by
  induction hp with
  | zero => rfl
  | @step p _ ih =>
    have hz := ih (fun n => by
      unfold delta
      rw [vanish n, ← Nat.cast_succ, vanish (n+1), sub_self])
    unfold delta at hz
    have h1 : p 1 = 0 := by simpa using vanish 0
    simpa [h1] using hz

private theorem FiniteDiff.extend [CharZero K] {p : K → K} (hp : FiniteDiff p)
    (vanish : ∀ t, t ≠ 0 → p t = 0) : p 0 = 0 := by
  apply hp.at_zero
  intro n
  apply vanish
  rw [← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr n.succ_ne_zero


/-- A telescoping divided difference, specialized to equal endpoints by
    the ordinary product rule. -/
private def Test.secant : Test K X → (X → K) → (X → K) → (X → K) → K
  | const _, _, _, _ => 0
  | coord x, _, _, v => v x
  | add A B, p, q, v => A.secant p q v + B.secant p q v
  | mul A B, p, q, v => A.secant p q v * B.eval p + A.eval q * B.secant p q v

private theorem Test.secant_self (F : Test K X) (p v : X → K) :
    F.secant p p v = F.diff p v := by
  induction F <;> simp_all only [Test.secant, Test.diff]

private theorem Test.sub_eval (F : Test K X) (p q v : X → K) (c : K)
    (line : ∀ x, p x - q x = c * v x) :
    F.eval p - F.eval q = c * F.secant p q v := by
  induction F with
  | const _ => simp [Test.eval, Test.secant]
  | coord x => exact line x
  | add A B ia ib =>
    simp only [Test.eval, Test.secant, mul_add, ← ia, ← ib]
    ring
  | mul A B ia ib =>
    simp only [Test.eval, Test.secant]
    calc
      _ = (A.eval p - A.eval q) * B.eval p + A.eval q * (B.eval p - B.eval q) := by ring
      _ = _ := by rw [ia, ib]; ring

private theorem Test.poly_eval (F : Test K X) {p : K → X → K}
    (hp : ∀ x, FiniteDiff (fun t => p t x)) :
    FiniteDiff (fun t => F.eval (p t)) := by
  induction F with
  | const a => exact FiniteDiff.const a
  | coord x => exact hp x
  | add _ _ ia ib => exact ia.add ib
  | mul _ _ ia ib => exact ia.mul ib

private theorem Test.poly_secant (F : Test K X) {p q v : K → X → K}
    (hp : ∀ x, FiniteDiff (fun t => p t x))
    (hq : ∀ x, FiniteDiff (fun t => q t x))
    (hv : ∀ x, FiniteDiff (fun t => v t x)) :
    FiniteDiff (fun t => F.secant (p t) (q t) (v t)) := by
  induction F with
  | const _ => exact FiniteDiff.const 0
  | coord x => exact hv x
  | add _ _ ia ib => exact ia.add ib
  | mul A B ia ib => exact (ia.mul (B.poly_eval hp)).add ((A.poly_eval hq).mul ib)

private theorem poly_curve (p r s : X → K) (a : K) (x : X) :
    FiniteDiff (fun t => curve p r s a t x) := by
  simp only [curve, pow_two]
  exact ((FiniteDiff.const _).add (FiniteDiff.ident.mul (FiniteDiff.const _))).add
    (((FiniteDiff.ident.mul FiniteDiff.ident).mul (FiniteDiff.const a)).mul (FiniteDiff.const _))

private theorem curve_zero (p r s : X → K) (a : K) : curve p r s a 0 = p := by
  funext x
  simp [curve]

theorem Test.diff_smul (F : Test K X) (p v : X → K) (c : K) :
    F.diff p (fun x => c * v x) = c * F.diff p v := by
  induction F <;> simp_all only [Test.diff] <;> ring

theorem Test.diff_add (F : Test K X) (p v z : X → K) :
    F.diff p (fun x => v x + z x) = F.diff p v + F.diff p z := by
  induction F <;> simp_all only [Test.diff] <;> ring

/-- Exact curve of fourth moments after a common quadratic perturbation
    in the conditional second moments. -/
theorem fourth_curve (w : I → K) (l g : I → X → K) (u : X → K)
    (a : I → K) (t : K) :
    fourth w l (fun i x => g i x + t * a i * u x) =
      curve (fourth w l g) (fun x => 6 * ((∑ i, w i * a i * g i x) * u x))
        (fun x => u x ^ 2) (3 * ∑ i, w i * (a i)^2) t := by
  funext x
  simp only [curve, fourth, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


variable [CharZero K]

/-- If two quadratic curves agree to first order and lie in the same zero
    set, a transverse quadratic direction forces equal coefficients. -/
theorem compare_curves (F : Test K X) (p r s : X → K) (a b : K)
    (left : ∀ t, F.eval (curve p r s a t) = 0)
    (right : ∀ t, F.eval (curve p r s b t) = 0)
    (normal : F.diff p s ≠ 0) : a = b := by
  by_contra bad
  have poly := F.poly_secant (poly_curve p r s a) (poly_curve p r s b)
    (v := fun _ => s) (fun x => FiniteDiff.const _)
  have h := poly.extend (fun t ht => by
    have e := F.sub_eval (curve p r s a t) (curve p r s b t) s (t^2 * (a-b))
      (fun x => by unfold curve; ring)
    rw [left, right, sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (pow_ne_zero _ ht) (sub_ne_zero.mpr bad)))
  rw [curve_zero, curve_zero, Test.secant_self] at h
  exact normal h

/-- First order consequence for one quadratic curve. -/
theorem tangent_curve (F : Test K X) (p r s : X → K) (a : K)
    (vanish : ∀ t, F.eval (curve p r s a t) = 0) : F.diff p r = 0 := by
  let v := fun (t : K) (x : X) => r x + t * a * s x
  have poly := F.poly_secant (poly_curve p r s a)
    (q := fun _ => p) (fun x => FiniteDiff.const _) (v := v) (fun x =>
      (FiniteDiff.const _).add ((FiniteDiff.ident.mul (FiniteDiff.const _)).mul
        (FiniteDiff.const _)))
  have h0 := vanish 0
  rw [curve_zero] at h0
  have h := poly.extend (fun t ht => by
    have e := F.sub_eval (curve p r s a t) p (v t) t
      (fun x => by unfold curve v; ring)
    rw [vanish, h0, sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left ht)
  rw [curve_zero, show v 0 = r by funext x; simp [v], Test.secant_self] at h
  exact h



/-- The ambient equation vanishes to first order on all the stated
    fourth-moment perturbations. -/
theorem tangent (F : Test K X) (w : I → K) (l g : I → X → K) (u : X → K)
    (vanish : Vanishes F w l g u) (a : I → K) :
    F.diff (fourth w l g) (fun x => (∑ i, w i * a i * g i x) * u x) = 0 := by
  have h := tangent_curve F (fourth w l g)
    (fun x => 6 * ((∑ i, w i * a i * g i x) * u x)) (fun x => u x ^ 2)
    (3 * ∑ i, w i * (a i)^2) (fun t => by rw [← fourth_curve]; exact vanish a t)
  rw [Test.diff_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- In particular the product of each conditional second moment and u
    lies in the kernel of the derivative of the implicit equation. -/
theorem tangent_coord (F : Test K X) (w : I → K) (l g : I → X → K) (u : X → K)
    (vanish : Vanishes F w l g u) (i : I) (hw : w i ≠ 0) :
    F.diff (fourth w l g) (fun x => g i x * u x) = 0 := by
  classical
  have h := tangent F w l g u vanish (fun j => if j = i then (w i)⁻¹ else 0)
  simpa [mul_ite, ite_mul, hw] using h

/-- Paired equal first variations have equal weighted quadratic coefficients.
    The second presentation need not be generic. -/
theorem gram (F : Test K X) (w v : I → K) (l g m h : I → X → K) (u : X → K)
    (same : ∀ x, fourth w l g x = fourth v m h x)
    (left : Vanishes F w l g u) (right : Vanishes F v m h u)
    (normal : F.diff (fourth w l g) (fun x => u x ^ 2) ≠ 0)
    (a b : I → K)
    (common : ∀ x, ∑ i, w i * a i * g i x = ∑ i, v i * b i * h i x) :
    ∑ i, w i * (a i)^2 = ∑ i, v i * (b i)^2 := by
  apply mul_right_injective₀ (show (3 : K) ≠ 0 by norm_num)
  apply compare_curves F (fourth w l g)
    (fun x => 6 * ((∑ i, w i * a i * g i x) * u x)) (fun x => u x ^ 2)
    _ _ _ _ normal
  · intro t
    rw [← fourth_curve]
    exact left a t
  · intro t
    simp_rw [common]
    rw [funext same, ← fourth_curve]
    exact right b t

theorem acceptedGram : GramClaim K X I := gram
theorem acceptedTangent : TangentClaim K X I := tangent

#print axioms GFM.Jet.acceptedGram
#print axioms GFM.Jet.acceptedTangent

end GFM.Jet
