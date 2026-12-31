import Problem
set_option autoImplicit false
namespace GFM.Range

def width (n : ℕ) := (n-4)/10
def last (n : ℕ) := n-10*width n
def internalCount (s : ℕ) := if s ≤ 5 then s-2 else 2*s-8
def crossCount (s : ℕ) := if s ≤ 7 then 2*s-1 else 2*s-2
def capacity (t s : ℕ) := 9*t^2+3*t+crossCount s*t+internalCount s

def Cases (t s a c : ℕ) : Prop :=
  1 ≤ t ∧ 4 ≤ s ∧ s ≤ 13 ∧ 16 ≤ 10*t+s ∧
  a = internalCount s ∧ c = crossCount s

theorem canonical (n : ℕ) (hn : 16 ≤ n) :
    10*width n + last n = n ∧
    Cases (width n) (last n) (internalCount (last n)) (crossCount (last n)) := by
  unfold Cases last width
  omega

theorem counts (t s a c : ℕ) (h : Cases t s a c) :
    10*t+s+11 ≤ 9*t^2+3*t+c*t+a ∧
    2*(9*t^2+3*t+c*t+a) ≤ (10*t+s)*(10*t+s-1) ∧
    (49 ≤ 10*t+s → (10*t+s+3)*(10*t+s+4) < 12*(9*t^2+3*t+c*t+a)) := by
  unfold Cases internalCount crossCount at h
  obtain ⟨ht,hl,hu,hd,ha,hc⟩ := h
  have lb : s-2 ≤ a := by split at ha <;> omega
  have ub : a ≤ 2*s := by split at ha <;> omega
  have lc : 2*s-2 ≤ c := by split at hc <;> omega
  have uc : c ≤ 2*s := by split at hc <;> omega
  have ll : 2*s ≤ c+2 := by omega
  have pos : 0 < 10*t+s := by omega
  have ht2 : t ≤ t^2 := by nlinarith
  have hst : s ≤ s*t := Nat.le_mul_of_pos_right s ht
  have pl := Nat.mul_le_mul_right t ll
  have pu := Nat.mul_le_mul_right t uc
  refine ⟨?_,?_,?_⟩
  · by_cases h1 : t=1
    · subst t
      simp only [one_pow,mul_one]
      split at ha <;> split at hc <;> omega
    · have two : 2 ≤ t := by omega
      have h4 : 4*t ≤ s*t := Nat.mul_le_mul_right t hl
      have h2 : 2*t ≤ t^2 := by nlinarith only [two]
      linarith only [two,h4,h2,pl,show s ≤ a+2 by omega]
  · have hx : 10*t+s-1+1 = 10*t+s := by omega
    have eq := congrArg (fun y => (10*t+s)*y) hx
    linarith only [eq,pu,ub,hst,ht2,ht,hl,show 0 ≤ s^2 by omega]
  · intro hh
    have lowerA : s ≤ a + 2 := by omega
    by_cases h4 : t=4
    · subst t
      have hi : 9 ≤ s := by omega
      have hi2 : s^2 + 117 ≤ 22*s := by nlinarith only [hi,hu]
      have hi3 : 2*s ≤ a+8 := by split at ha <;> omega
      linarith only [hi,hi2,hi3,ll]
    have big : 5 ≤ t := by omega
    have sq : 10*t ≤ t^2 + 25 := by nlinarith only [big]
    have extra : 5*s + 4*t ≤ s*t+20 := by nlinarith only [big,hl]
    by_cases h7 : s ≤ 7
    · have : c+1=2*s := by rw [if_pos h7] at hc;omega
      have m := congrArg (fun y => y*t) this
      have u : s^2+28 ≤ 11*s := by nlinarith only [hl,h7]
      linarith only [big,sq,m,extra,u,hl,lowerA]
    · have h8 : 8 ≤ s := by omega
      have u : 2*s ≤ a+8 := by split at ha <;> omega
      have e : 5*s + 8*t ≤ s*t+40 := by nlinarith only [h8,big]
      have v : s^2+104 ≤ 21*s := by nlinarith only [h8,hu]
      linarith only [big,sq,h8,u,e,v,pl]

theorem coverage (n : ℕ) (hn : 16 ≤ n) :
    let r := capacity (width n) (last n)
    n+10 ≤ r-1 ∧ 2*r ≤ n*(n-1) ∧ (49 ≤ n → (n+3)*(n+4)/12 ≤ r-1) := by
  obtain ⟨eq,h⟩ := canonical n hn
  have c := counts _ _ _ _ h
  rw [eq] at c
  simp only [capacity]
  omega

theorem interval (n : ℕ) (hn : 7 ≤ n) :
    12*(n+2) ≤ (n+3)*(n+4) ∧
    2*(n+3)*(n+4) < (n+1)*(n+2)*(n+3) ∧
    2*(n+3)*(n+4) ≤ 6*(n+1)*(n+2) ∧
    (n+3)*(n+4) ≤ 6*n*(n-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 7+d-1=6+d by omega]
  have : 0 ≤ d^2 := Nat.zero_le _
  have : 0 ≤ d^3 := Nat.zero_le _
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem subgeneric (n k : ℕ) (hn : 7 ≤ n) (hk : 2*k ≤ n*(n-1)) :
    24*k < (n+1)*(n+2)*(n+3) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 7+d-1=6+d by omega] at hk
  have : 0 ≤ d^2 := Nat.zero_le _
  have : 0 ≤ d^3 := Nat.zero_le _
  nlinarith

#print axioms interval
#print axioms subgeneric
#print axioms GFM.Range.counts
#print axioms GFM.Range.coverage
end GFM.Range
