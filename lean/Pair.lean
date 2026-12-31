import Problem
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I X K : Type} [Field K]

def LinOp (A : (I → K) → I → K) : Prop :=
  ∀ (x y : I → K) (c : K) i, A (fun j => x j + c * y j) i = A x i + c * A y i

-- Coordinate elimination avoids any assumption on the second frame.
private theorem solve_square [DecidableEq I] (s t : Finset I) (ht : t.card = s.card)
    (A : (I → K) → I → K) (ha : LinOp A)
    (hk : ∀ x, (∀ i, i ∉ s → x i = 0) → (∀ j ∈ t, A x j = 0) → ∀ i, x i = 0)
    (y : I → K) : ∃ x, (∀ i, i ∉ s → x i = 0) ∧ ∀ j ∈ t, A x j = y j := by
  induction s using Finset.induction_on generalizing t A y with
  | empty =>
    have e : t = ∅ := Finset.card_eq_zero.mp (by simpa using ht)
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp [e]⟩
  | @insert a s h ih =>
    let e : I → K := fun i => if i = a then 1 else 0
    have es : ∀ i, i ∉ insert a s → e i = 0 := by
      intro i hi
      exact if_neg (fun he => hi (Finset.mem_insert.mpr (.inl he)))
    have hb : ∃ b ∈ t, A e b ≠ 0 := by
      by_contra neg
      have hz := hk e es (fun j hj => Classical.byContradiction (fun h' => neg ⟨j,hj,h'⟩)) a
      simp [e] at hz
    obtain ⟨b,bt,piv⟩ := hb
    let B : (I → K) → I → K := fun x j => A x j - A x b / A e b * A e j
    have hb' : LinOp B := by
      intro x z c i
      simp only [B, ha x z c, add_div, mul_div_assoc]
      ring
    have hz : ∀ x, (∀ i, i ∉ s → x i = 0) → (∀ j ∈ t.erase b, B x j = 0) → ∀ i, x i = 0 := by
      intro x hx hBx i
      have hs : ∀ j, x j + (-(A x b / A e b)) * e j = 0 := by
        apply hk
        · intro j hj
          rw [hx j (fun hj' => hj (Finset.mem_insert.mpr (.inr hj'))), es j hj, mul_zero, add_zero]
        · intro j hj
          rw [ha, neg_mul, ← sub_eq_add_neg]
          by_cases jb : j = b
          · rw [jb, div_mul_cancel₀ _ piv, sub_self]
          · exact hBx j (Finset.mem_erase.mpr ⟨jb,hj⟩)
      by_cases he : i = a
      · exact he.symm ▸ hx a h
      · simpa [e,he] using hs i
    have ht' : (t.erase b).card = s.card := by
      rw [Finset.card_erase_of_mem bt, ht, Finset.card_insert_of_notMem h, Nat.add_sub_cancel]
    obtain ⟨x,hx,hy⟩ := ih (t.erase b) ht' B hb' hz (fun j => y j - y b / A e b * A e j)
    refine ⟨fun i => x i + ((y b - A x b) / A e b) * e i, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [hx j (fun hj' => hj (Finset.mem_insert.mpr (.inr hj'))), es j hj, mul_zero, add_zero]
    · intro j hj
      rw [ha]
      by_cases jb : j = b
      · rw [jb, div_mul_cancel₀ _ piv]
        ring
      · have hy' : A x j - A x b / A e b * A e j = y j - y b / A e b * A e j :=
          hy j (Finset.mem_erase.mpr ⟨jb,hj⟩)
        rw [sub_div, sub_mul, ← add_sub_assoc, add_sub_right_comm, hy', sub_add_cancel]

variable [Fintype I]

theorem op_onto (A : (I → K) → I → K) (ha : LinOp A)
    (hk : ∀ x, (∀ j, A x j = 0) → ∀ i, x i = 0) : Function.Surjective A := by
  classical
  intro y
  obtain ⟨x,_,hy⟩ := solve_square Finset.univ Finset.univ rfl A ha
    (fun x _ h => hk x (fun j => h j (Finset.mem_univ _))) y
  exact ⟨x,funext (fun j => hy j (Finset.mem_univ _))⟩

theorem mix_lin (C : I → I → K) : LinOp (mix C) := by
  intro x y c i
  simp only [mix, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem pair_comm (w a b : I → K) : pair w a b = pair w b a :=
  Finset.sum_congr rfl (fun _ _ => by ring)

theorem pair_sub (w a b c : I → K) :
    pair w (fun i => a i - b i) c = pair w a c - pair w b c := by
  simp only [pair,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem sep (w : I → K) (hw : ∀ i, w i ≠ 0) (a b : I → K)
    (h : ∀ x, pair w a x = pair w b x) : a = b := by
  classical
  funext i
  have hh := h (fun j => if j = i then 1 else 0)
  simp only [pair, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] at hh
  exact mul_left_cancel₀ (hw i) hh

theorem iso_onto (w v : I → K) (hw : ∀ i, w i ≠ 0)
    (A : (I → K) → I → K) (ha : LinOp A)
    (isom : ∀ x y, pair v (A x) (A y) = pair w x y) : Function.Surjective A := by
  apply op_onto A ha
  intro x hx i
  have hh : x = fun _ => 0 := by
    apply sep w hw
    intro y
    rw [← isom]
    simp [pair,hx]
  exact congrFun hh i

def adj (w v : I → K) (C : I → I → K) (b : I → K) : I → K :=
  fun i => (∑ j, v j * b j * C j i) / w i

theorem adj_lin (w v : I → K) (C : I → I → K) : LinOp (adj w v C) := by
  intro x y c i
  simp only [adj, mul_add, add_mul, Finset.sum_add_distrib, add_div]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem adj_pair (w v : I → K) (hw : ∀ i, w i ≠ 0) (C : I → I → K)
    (b x : I → K) : pair w (adj w v C b) x = pair v b (mix C x) := by
  unfold adj pair mix
  simp only [mul_div_cancel₀ _ (hw _), Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem polar (w x y : I → K) :
    pair w (fun i => x i + y i) (fun i => x i + y i) =
    pair w x x + pair w y y + 2 * pair w x y := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem linear_square [CharZero K] (v w : I → K) (A : (I → K) → I → K)
    (ha : LinOp A) (h : ∀ b, pair w (A b) (A b) = pair v b b) :
    ∀ b d, pair w (A b) (A d) = pair v b d := by
  intro b d
  have he := h (fun i => b i + d i)
  have had : A (fun i => b i + d i) = fun i => A b i + A d i :=
    funext (fun i => by simpa using ha b d 1 i)
  rw [had,polar,polar,h,h] at he
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (add_left_cancel he)

theorem gram_to_iso [CharZero K] (w v : I → K) (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (C : I → I → K)
    (h : ∀ b, (∑ i, w i * (adj w v C b i)^2) = ∑ i, v i * (b i)^2) : Isometry w v C := by
  have he := linear_square v w _ (adj_lin w v C) (fun b => by
    simpa only [pair, sq, mul_assoc] using h b)
  have right : ∀ d, mix C (adj w v C d) = d := by
    intro d
    apply sep v hv
    intro b
    rw [pair_comm, ← adj_pair w v hw, he, pair_comm]
  have onto := iso_onto v w hv _ (adj_lin w v C) he
  intro x y
  obtain ⟨b,rfl⟩ := onto x
  rw [right, adj_pair w v hw]

#print axioms gram_to_iso
end GFM
