import Recovery

set_option autoImplicit false
noncomputable section

/-!
Finite contact tests in a chart of a tangent space.

R indexes a nonsingular minor of the tangent columns. I indexes the original
quadrics, and J the complementary quadratic coordinates. In the application
the multipliers are x-only quadrics, while the tested quadrics may involve z.
The geometric rank bound is an input. The full minors and the selected
nonzero normal value can be checked in a residue field. Theorem acceptedSample
lifts these witnesses to K. No assumption is made about a second presentation.
-/
namespace GFM.Chart

variable {I J R X K : Type} [Field K]

/-- A linear reading of an ambient vector, for instance a monomial
    coefficient expressed using interpolation at finitely many points. -/
structure Probe (X K : Type) [Field K] where
  read : (X → K) → K
  add : ∀ f g, read (fun x => f x + g x) = read f + read g
  scale : ∀ (a : K) f, read (fun x => a * f x) = a * read f

/-- Tangent columns, pivot readings, and the inverse of their square block. -/
structure Pivot (R X K : Type) [Field K] where
  column : R → X → K
  row : R → Probe X K
  inv : R → R → K

variable [Fintype R]

def Pivot.block (A : Pivot R X K) (i j : R) : K :=
  (A.row i).read (A.column j)

def Pivot.solve (A : Pivot R X K) (f : X → K) : R → K :=
  mix A.inv (fun i => (A.row i).read f)

/-- A normalized normal on the pivot chart. -/
def residual (A : Pivot R X K) (b : Probe X K) (f : X → K) : K :=
  b.read f - ∑ i, A.solve f i * b.read (A.column i)

def Upper (D : ListData I X K → Prop) [Fintype I] (p : ListData I X K)
    (R : Type) [Fintype R] : Prop :=
  ∀ f : Option R → X → K, (∀ i, Tangent D p (f i)) → ¬ Independent f

/-- The selected probes and multipliers give a square submatrix on
    the complementary quadratic monomials. -/
structure Tests (I J X K : Type) [Field K] where
  base : I → X → K
  extra : J → X → K
  top : I → I → K
  bottom : J → I → K
  probe : J → Probe X K
  mult : J → X → K
  probe0 : Probe X K
  u0 : X → K

def stack (A : Pivot R X K) (B : Tests I J X K) (i j : J) : K :=
  residual A (B.probe i) (fun x => B.extra j x * B.mult i x)

def Full {S : Type} [Fintype S] (M : S → S → K) : Prop :=
  ∀ a, (∀ i, mix M a i = 0) → ∀ j, a j = 0

variable [Fintype I] [Fintype J]

/-- Characteristic-zero geometric and coordinate data. -/
structure Background (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) (A : Pivot R X K) (B : Tests I J X K) : Prop where
  upper : Upper D p R
  tangents : ∀ i, Tangent D p (A.column i)
  quadrics : ∀ q, Quad q →
    ∃ (a : I → K) (b : J → K), ∀ x, q x =
      (∑ i, a i * B.base i x) + ∑ j, b j * B.extra j x
  columns : ∀ i x, p.g i x =
      (∑ r, B.top r i * B.base r x) + ∑ j, B.bottom j i * B.extra j x
  multipliers : ∀ j, V (B.mult j)
  allowed : V B.u0

/-- Inputs on the chosen chart, with no kernel-inclusion premise. -/
structure Evidence (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) (A : Pivot R X K) (B : Tests I J X K) : Prop
    extends Background D p Quad V A B where
  pivot : ∀ c, mix A.inv (mix A.block c) = c
  baseRank : Full B.top
  contactRank : Full (stack A B)
  detected : residual A B.probe0 (fun x => B.u0 x ^ 2) ≠ 0

/-- The fixed target includes all tested quadrics and a transverse square. -/
def Claim (K I J R X : Type) [Field K] [Fintype I] [Fintype J] [Fintype R] : Prop :=
  ∀ (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) (A : Pivot R X K) (B : Tests I J X K),
    Perturb D V → D p → (∀ i, p.w i ≠ 0) → Evidence D p Quad V A B →
    Colon D p Quad V ∧ Transverse D p V

theorem Probe.sum {S : Type} [Fintype S] (b : Probe X K)
    (a : S → K) (f : S → X → K) :
    b.read (fun x => ∑ i, a i * f i x) = ∑ i, a i * b.read (f i) := by
  classical
  have h (s : Finset S) :
      b.read (fun x => ∑ i ∈ s, a i * f i x) = ∑ i ∈ s, a i * b.read (f i) := by
    induction s using Finset.induction_on with
    | empty =>
      have zero := b.scale 0 (fun _ => 0)
      simpa using zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [b.add, b.scale, ih]
  exact h Finset.univ

theorem Pivot.solve_add (A : Pivot R X K) (f g : X → K) (i : R) :
    A.solve (fun x => f x + g x) i = A.solve f i + A.solve g i := by
  simp only [Pivot.solve, mix, Probe.add, mul_add, Finset.sum_add_distrib]

theorem Pivot.solve_scale (A : Pivot R X K) (c : K) (f : X → K) (i : R) :
    A.solve (fun x => c * f x) i = c * A.solve f i := by
  simp only [Pivot.solve, mix, Probe.scale, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def normal (A : Pivot R X K) (b : Probe X K) : Probe X K where
  read := residual A b
  add := by
    intro f g
    simp only [residual, b.add, A.solve_add, add_mul, Finset.sum_add_distrib]
    ring
  scale := by
    intro c f
    simp only [residual, b.scale, A.solve_scale, mul_assoc, mul_sub, Finset.mul_sum]

theorem Pivot.solve_on_columns (A : Pivot R X K)
    (pivot : ∀ c, mix A.inv (mix A.block c) = c) (c : R → K) :
    A.solve (fun x => ∑ i, c i * A.column i x) = c := by
  unfold Pivot.solve
  simp only [Probe.sum]
  have he : (fun i => ∑ j, c j * (A.row i).read (A.column j)) = mix A.block c := by
    funext i
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [he, pivot]

theorem Pivot.independent (A : Pivot R X K) (pivot : ∀ c, mix A.inv (mix A.block c) = c) :
    Independent A.column := by
  intro c hc i
  have eq := A.solve_on_columns pivot c
  have z := A.solve_on_columns pivot (fun _ => 0)
  simp only [hc] at eq
  simp only [zero_mul, Finset.sum_const_zero] at z
  exact congrFun (eq.symm.trans z) i

theorem Pivot.annihilate_span (A : Pivot R X K)
    (pivot : ∀ c, mix A.inv (mix A.block c) = c)
    (b : Probe X K) {f : X → K} (hf : SpanQ A.column f) :
    residual A b f = 0 := by
  obtain ⟨c,hc⟩ := hf
  unfold residual
  rw [funext hc, b.sum, A.solve_on_columns pivot, sub_self]

/-- The rank upper bound turns an invertible square block into a tangent basis. -/
theorem pivot_spans {D : ListData I X K → Prop} {p : ListData I X K}
    (A : Pivot R X K) (hu : Upper D p R) (ht : ∀ i, Tangent D p (A.column i))
    (pivot : ∀ c, mix A.inv (mix A.block c) = c)
    {f : X → K} (hf : Tangent D p f) : SpanQ A.column f := by
  classical
  let g : Option R → X → K := fun i => i.elim f A.column
  have tg : ∀ i, Tangent D p (g i) := by
    rintro (_ | i)
    · exact hf
    · exact ht i
  have dep : ∃ c : Option R → K, (∀ x, (∑ i, c i * g i x) = 0) ∧ ¬ ∀ i, c i = 0 := by
    by_contra bad
    apply hu g tg
    intro c hc
    by_contra hz
    exact bad ⟨c,hc,hz⟩
  obtain ⟨c,hc,nz⟩ := dep
  have eq (x : X) : c none * f x + ∑ i, c (some i) * A.column i x = 0 := by
    have h := hc x
    rw [Fintype.sum_option] at h
    exact h
  have hn : c none ≠ 0 := by
    intro zero
    have ha := A.independent pivot (fun i => c (some i)) (fun x => by
      simpa only [zero,zero_mul,zero_add] using eq x)
    apply nz
    rintro (_ | i)
    · exact zero
    · exact ha i
  refine ⟨fun i => -c (some i) / c none, fun x => ?_⟩
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  calc
    _ = -(∑ i, c (some i) * A.column i x) := eq_neg_of_add_eq_zero_left (eq x)
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)

theorem annihilate {D : ListData I X K → Prop} {p : ListData I X K}
    {Quad V : (X → K) → Prop} {A : Pivot R X K} {B : Tests I J X K}
    (ev : Evidence D p Quad V A B) (b : Probe X K)
    {f : X → K} (hf : Tangent D p f) : residual A b f = 0 :=
  A.annihilate_span ev.pivot b (pivot_spans A ev.upper ev.tangents ev.pivot hf)

private theorem switch_rows {S : Type} [Fintype S] (c : I → K)
    (M : S → I → K) (v : S → K) :
    (∑ i, c i * ∑ j, M j i * v j) = ∑ j, (∑ i, M j i * c i) * v j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- A pivot minor of the original quadrics supplies a monomial supplement. -/
theorem split_quad {D : ListData I X K → Prop} {p : ListData I X K}
    {Quad V : (X → K) → Prop} {A : Pivot R X K} {B : Tests I J X K}
    (ev : Evidence D p Quad V A B) {q : X → K} (hq : Quad q) :
    ∃ (c : I → K) (d : J → K), ∀ x, q x =
      (∑ i, c i * p.g i x) + ∑ j, d j * B.extra j x := by
  obtain ⟨a,b,expansion⟩ := ev.quadrics q hq
  obtain ⟨c,hc⟩ := op_onto _ (mix_lin B.top) ev.baseRank a
  refine ⟨c, fun j => b j - ∑ i, B.bottom j i * c i, fun x => ?_⟩
  have top (r : I) : (∑ i, B.top r i * c i) = a r := congrFun hc r
  rw [expansion x]
  simp_rw [ev.columns]
  simp only [mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib]
  rw [switch_rows c B.top (fun i => B.base i x),
      switch_rows c B.bottom (fun j => B.extra j x)]
  simp_rw [top]
  ring

private theorem multiplied_read (b : Probe X K) (u : X → K)
    {q : X → K} {a : I → K} {d : J → K} {g : I → X → K} {e : J → X → K}
    (eq : ∀ x, q x = (∑ i, a i * g i x) + ∑ j, d j * e j x) :
    b.read (fun x => q x * u x) =
      (∑ i, a i * b.read (fun x => g i x * u x)) +
      ∑ j, d j * b.read (fun x => e j x * u x) := by
  have expr : (fun x => q x * u x) = fun x =>
      (∑ i, a i * (g i x * u x)) + ∑ j, d j * (e j x * u x) := by
    funext x
    simp only [eq, add_mul, Finset.sum_mul, mul_assoc]
  rw [expr, b.add, b.sum a (fun i x => g i x * u x), b.sum d (fun j x => e j x * u x)]

section Reduction
variable {L : Type} [Field L]

/-- The graph of reduction on coefficients regular at the witness.
    Division in the elimination step requires a nonzero residue. -/
structure Reduction (K L : Type) [Field K] [Field L] where
  rel : K → L → Prop
  nz : ∀ {a x}, rel a x → x ≠ 0 → a ≠ 0
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {a b x y}, rel a x → rel b y → rel (a + b) (x + y)
  sub : ∀ {a b x y}, rel a x → rel b y → rel (a - b) (x - y)
  mul : ∀ {a b x y}, rel a x → rel b y → rel (a * b) (x * y)
  div : ∀ {a b x y}, rel a x → rel b y → y ≠ 0 → rel (a / b) (x / y)

section Coefficients
variable {C : Type} [CommRing C] (e : C →+* K) (f : C →+* L) (inj : Function.Injective e)

private def regular (u : K) (v : L) : Prop :=
  ∃ a b : C, f b ≠ 0 ∧ e a = u * e b ∧ f a = v * f b

include inj in
private theorem regular_nz {u : K} {v : L} (red : regular e f u v) (nz : v ≠ 0) : u ≠ 0 := by
  obtain ⟨a,b,hb,ha,fa⟩ := red
  intro hu
  have zero : a = 0 := inj (by rw [ha,hu,zero_mul,map_zero])
  exact (mul_ne_zero nz hb) (by rw [← fa,zero,map_zero])

/-- Actual reduction of fractions. For polynomial coefficients C use
    the generic embedding e and modular evaluation f. Only e must inject. -/
def specialization : Reduction K L where
  rel := regular e f
  nz := regular_nz e f inj
  zero := ⟨0,1,by simp,by simp,by simp⟩
  one := ⟨1,1,by simp,by simp,by simp⟩
  add := by
    rintro u v x y ⟨a,b,hb,ea,fa⟩ ⟨c,d,hd,ec,fc⟩
    exact ⟨a*d+c*b,b*d, by rw [map_mul]; exact mul_ne_zero hb hd,
      by simp only [map_add,map_mul,ea,ec]; ring,
      by simp only [map_add,map_mul,fa,fc]; ring⟩
  sub := by
    rintro u v x y ⟨a,b,hb,ea,fa⟩ ⟨c,d,hd,ec,fc⟩
    exact ⟨a*d-c*b,b*d, by rw [map_mul]; exact mul_ne_zero hb hd,
      by simp only [map_sub,map_mul,ea,ec]; ring,
      by simp only [map_sub,map_mul,fa,fc]; ring⟩
  mul := by
    rintro u v x y ⟨a,b,hb,ea,fa⟩ ⟨c,d,hd,ec,fc⟩
    exact ⟨a*c,b*d, by rw [map_mul]; exact mul_ne_zero hb hd,
      by simp only [map_mul,ea,ec]; ring,
      by simp only [map_mul,fa,fc]; ring⟩
  div := by
    intro u v x y left right ny
    have nv := regular_nz e f inj right ny
    obtain ⟨a,b,hb,ea,fa⟩ := left
    obtain ⟨c,d,hd,ec,fc⟩ := right
    exact ⟨a*d,b*c, by rw [map_mul,fc]; exact mul_ne_zero hb (mul_ne_zero ny hd),
      by simp only [map_mul,ea,ec]; field_simp,
      by simp only [map_mul,fa,fc]; field_simp⟩

theorem coefficient (a : C) : (specialization e f inj).rel (e a) (f a) :=
  ⟨a,1,by simp,by simp,by simp⟩

end Coefficients

theorem Reduction.step (r : Reduction K L) {a b c d x y z w}
    (ha : r.rel a x) (hb : r.rel b y) (hc : r.rel c z) (hd : r.rel d w) (nz : z ≠ 0) :
    r.rel (a - b / c * d) (x - y / z * w) :=
  r.sub ha (r.mul (r.div hb hc nz) hd)

theorem Reduction.sum (r : Reduction K L) {x : I → K} {y : I → L}
    (h : ∀ i, r.rel (x i) (y i)) : r.rel (∑ i, x i) (∑ i, y i) := by
  classical
  have aux (s : Finset I) : r.rel (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    induction s using Finset.induction_on with
    | empty => simpa using r.zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact r.add (h i) ih
  exact aux Finset.univ

private def Restricted (s : Finset I) (A : (I → K) → I → K) : Prop :=
  ∀ x, (∀ i, i ∉ s → x i = 0) → (∀ j, A x j = 0) → ∀ i, x i = 0

variable [DecidableEq I]

private def unitVec (a : I) (i : I) : K := if i = a then 1 else 0

private def pivotOut (A : (I → K) → I → K) (a b : I) (x : I → K) (j : I) :=
  A x j - A x b / A (unitVec a) b * A (unitVec a) j

omit [Fintype I] in
private theorem pivotOut_lin {A : (I → K) → I → K} (h : LinOp A) (a b : I) :
    LinOp (pivotOut A a b) := by
  intro x y c i
  simp only [pivotOut, h x y c, add_div, mul_div_assoc]
  ring

omit [Fintype I] in
private theorem pivotOut_iff {A : (I → K) → I → K} (h : LinOp A)
    {a b : I} {s : Finset I} (ha : a ∉ s) (nz : A (unitVec a) b ≠ 0) :
    Restricted (insert a s) A ↔ Restricted s (pivotOut A a b) := by
  have hs (i : I) (hi : i ∉ insert a s) : unitVec a i = (0 : K) :=
    if_neg (fun he => hi (Finset.mem_insert.mpr (.inl he)))
  constructor
  · intro full x hx he i
    have hz : ∀ j, x j + (-(A x b / A (unitVec a) b)) * unitVec a j = 0 := by
      apply full
      · intro j hj
        rw [hx j (fun hj' => hj (Finset.mem_insert.mpr (.inr hj'))), hs j hj, mul_zero, add_zero]
      · intro j
        rw [h, neg_mul, ← sub_eq_add_neg]
        exact he j
    by_cases hi : i = a
    · exact hi.symm ▸ hx a ha
    · simpa [unitVec,hi] using hz i
  · intro full x hx he i
    have hz : ∀ j, x j + (-x a) * unitVec a j = 0 := by
      apply full
      · intro j hj
        by_cases hja : j = a
        · simp [unitVec,hja]
        · simp [unitVec,hja,hx j (by simp [hja,hj])]
      · intro j
        simp only [pivotOut, h x (unitVec a) (-x a), he, zero_add, mul_div_cancel_right₀ _ nz,
          sub_self]
    have z : A (fun _ => 0) b = 0 := by
      have e := h (fun _ => 0) (fun _ => 0) 1 b
      simpa using e
    have eq := h x (unitVec a) (-x a) b
    rw [funext hz, z, he, zero_add] at eq
    have xa := neg_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right nz)
    simpa [xa] using hz i

private def Solves (r : Reduction K L) (s : Finset I)
    (A : (I → K) → I → K) (B : (I → L) → I → L) : Prop :=
  ∀ x y, (∀ i, i ∉ s → x i = 0) → (∀ i, i ∉ s → y i = 0) →
    (∀ i, r.rel (A x i) (B y i)) → ∀ i, r.rel (x i) (y i)

omit [Fintype I] in
private theorem pivotOut_shift (A : (I → K) → I → K) (h : LinOp A) (a b : I)
    (nz : A (unitVec a) b ≠ 0) (x : I → K) (j : I) :
    pivotOut A a b (fun i => x i + (-x a) * unitVec a i) j = pivotOut A a b x j := by
  simp only [pivotOut, h x (unitVec a), add_div, mul_div_cancel_right₀ _ nz]
  ring

omit [Fintype I] in
private theorem restricted_transfer (r : Reduction K L) (s : Finset I)
    (A : (I → K) → I → K) (B : (I → L) → I → L) (ha : LinOp A) (hb : LinOp B)
    (red : ∀ x y, (∀ i, r.rel (x i) (y i)) → ∀ j, r.rel (A x j) (B y j))
    (full : Restricted s B) : Restricted s A ∧ Solves r s A B := by
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    refine ⟨fun _ hx _ i => hx i (by simp), fun x y hx hy _ i => ?_⟩
    rw [hx i (by simp), hy i (by simp)]
    exact r.zero
  | @insert a s ha' ih =>
    have pivot : ∃ b, B (unitVec a) b ≠ 0 := by
      by_contra neg
      have hz := full (unitVec a) (fun i hi => if_neg (fun h =>
        hi (Finset.mem_insert.mpr (.inl h))))
        (fun j => Classical.byContradiction (fun h => neg ⟨j,h⟩)) a
      simp [unitVec] at hz
    obtain ⟨b,nz⟩ := pivot
    have col := red (unitVec a) (unitVec a) (by
      intro i
      unfold unitVec
      by_cases h : i = a
      · simp only [if_pos h]; exact r.one
      · simp only [if_neg h]; exact r.zero)
    have gnz := r.nz (col b) nz
    obtain ⟨inj,solve⟩ := ih _ _ (pivotOut_lin ha a b) (pivotOut_lin hb a b)
      (fun x y xy j => r.step (red x y xy j) (red x y xy b) (col b) (col j) nz)
      ((pivotOut_iff hb ha' nz).mp full)
    refine ⟨(pivotOut_iff ha ha' gnz).mpr inj, fun x y hx hy rhs i => ?_⟩
    have shrunk := solve (fun j => x j + (-x a) * unitVec a j)
      (fun j => y j + (-y a) * unitVec a j)
      (by
        intro j hj
        by_cases hja : j = a
        · simp [unitVec,hja]
        · simp [unitVec,hja,hx j (by simp [hja,hj])])
      (by
        intro j hj
        by_cases hja : j = a
        · simp [unitVec,hja]
        · simp [unitVec,hja,hy j (by simp [hja,hj])])
      (by
        intro j
        rw [pivotOut_shift A ha a b gnz, pivotOut_shift B hb a b nz]
        exact r.step (rhs j) (rhs b) (col b) (col j) nz)
    by_cases hia : i = a
    · subst i
      have recover := r.div (r.sub (rhs b) (red _ _ shrunk b)) (col b) nz
      rw [ha x (unitVec a), hb y (unitVec a)] at recover
      simpa only [sub_add_cancel_left, neg_mul, neg_neg,
        mul_div_cancel_right₀ _ nz, mul_div_cancel_right₀ _ gnz] using recover
    · simpa [unitVec,hia] using shrunk i

omit [DecidableEq I] in
/-- A full square minor over the residue field stays full at the generic
    point, and solutions with regular right hand side reduce to solutions.
    The proof follows the residue pivots, without determinants. -/
theorem transfer (r : Reduction K L) (M : I → I → K) (N : I → I → L)
    (red : ∀ i j, r.rel (M i j) (N i j)) (full : Full N) :
    Full M ∧ ∀ x y, (∀ i, r.rel (mix M x i) (mix N y i)) → ∀ i, r.rel (x i) (y i) := by
  classical
  obtain ⟨inj,solve⟩ := restricted_transfer r Finset.univ _ _ (mix_lin M) (mix_lin N)
    (fun _ _ xy i => r.sum (fun j => r.mul (red i j) (xy j))) (fun x _ hx => full x hx)
  exact ⟨fun x hx => inj x (by simp) hx, fun x y => solve x y (by simp) (by simp)⟩

end Reduction

section Sample
variable {Y L : Type} [Field L]

/-- Raw coefficient readings needed to compare two normalized normals.
    Neither inverse matrix nor any normalized entry occurs here. -/
def Reads (r : Reduction K L) (A : Pivot R X K) (b : Probe X K) (f : X → K)
    (S : Pivot R Y L) (d : Probe Y L) (g : Y → L) : Prop :=
  r.rel (b.read f) (d.read g) ∧
  (∀ i, r.rel ((A.row i).read f) ((S.row i).read g)) ∧
  (∀ i, r.rel (b.read (A.column i)) (d.read (S.column i)))

private theorem inject_mix {M : R → R → K} (h : Full M) (x y : R → K)
    (e : mix M x = mix M y) : x = y := by
  funext i
  apply sub_eq_zero.mp
  apply h (fun j => x j - y j) _ i
  intro j
  simp only [mix, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun e j)

private theorem invert {M : R → R → K} (h : Full M) :
    ∃ N : R → R → K, ∀ c, mix M (mix N c) = c := by
  classical
  have onto := op_onto _ (mix_lin M) h
  choose v hv using fun j : R => onto (unitVec j)
  refine ⟨fun i j => v j i, fun c => ?_⟩
  funext i
  have delta (j : R) : (∑ k, M i k * v j k) = unitVec j i := congrFun (hv j) i
  simp only [mix, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, delta]
  simp [unitVec]

/-- Regularity of normalized normals follows from the pivot chart.
    The special inverse is checked on the right, as is the generic one. -/
theorem residual_reduces {r : Reduction K L}
    {A : Pivot R X K} {S : Pivot R Y L}
    (red : ∀ i j, r.rel (A.block i j) (S.block i j))
    (full : Full S.block)
    (gen : ∀ c, mix A.block (mix A.inv c) = c)
    (finite : ∀ c, mix S.block (mix S.inv c) = c)
    {b : Probe X K} {d : Probe Y L} {f : X → K} {g : Y → L}
    (raw : Reads r A b f S d g) :
    r.rel (residual A b f) (residual S d g) := by
  have sol := (transfer r A.block S.block red full).2 (A.solve f) (S.solve g) (by
    intro i
    unfold Pivot.solve
    rw [gen,finite]
    exact raw.2.1 i)
  exact r.sub raw.1 (r.sum (fun i => r.mul (sol i) (raw.2.2 i)))

/-- The sample checks concern the residue field only. The comparison
    hypotheses are entrywise reductions before computing any inverse. -/
structure Sample (r : Reduction K L) (A : Pivot R X K) (B : Tests I J X K)
    (S : Pivot R Y L) (T : Tests I J Y L) : Prop where
  pivotRank : Full S.block
  inverse : ∀ c, mix S.block (mix S.inv c) = c
  independent : ∀ c, (∀ i, mix T.top c i = 0) →
    (∀ j, (∑ k, T.bottom j k * c k) = 0) → ∀ k, c k = 0
  kernel : ∀ i k,
    (∑ m, T.top m k * residual S (T.probe i) (fun y => T.base m y * T.mult i y)) +
    (∑ j, T.bottom j k * stack S T i j) = 0
  contactRank : Full (stack S T)
  detected : residual S T.probe0 (fun x => T.u0 x ^ 2) ≠ 0
  block : ∀ i j, r.rel (A.block i j) (S.block i j)
  top : ∀ i j, r.rel (B.top i j) (T.top i j)
  stackRead : ∀ i j, Reads r A (B.probe i) (fun x => B.extra j x * B.mult i x)
    S (T.probe i) (fun y => T.extra j y * T.mult i y)
  squareRead : Reads r A B.probe0 (fun x => B.u0 x ^ 2) S T.probe0 (fun y => T.u0 y ^ 2)

/-- Choose J as any pivot columns of the computed stack, and I as
    the remaining monomial coordinates. The corresponding block of the
    original quadrics is then invertible, with no second pivot choice. -/
theorem Sample.baseRank {r : Reduction K L} {A : Pivot R X K} {B : Tests I J X K}
    {S : Pivot R Y L} {T : Tests I J Y L} (sp : Sample r A B S T) : Full T.top := by
  intro c hc
  apply sp.independent c hc
  apply sp.contactRank (fun j => ∑ k, T.bottom j k * c k)
  intro i
  let row := fun m => residual S (T.probe i) (fun y => T.base m y * T.mult i y)
  have bottomZero : (∑ k, c k * ∑ j, T.bottom j k * stack S T i j) = 0 := by
    have killed (k : I) : (∑ j, T.bottom j k * stack S T i j) = -(∑ m, T.top m k * row m) :=
      eq_neg_of_add_eq_zero_right (sp.kernel i k)
    have z (m : I) : (∑ k, T.top m k * c k) = 0 := hc m
    simp_rw [killed, mul_neg, Finset.sum_neg_distrib]
    rw [switch_rows c T.top row]
    simp only [z, zero_mul, Finset.sum_const_zero, neg_zero]
  rw [switch_rows c T.bottom (stack S T i)] at bottomZero
  exact (Finset.sum_congr rfl (fun j _ => mul_comm (stack S T i j) _)).trans bottomZero

def SampleClaim (K L I J R X Y : Type) [Field K] [Field L]
    [Fintype I] [Fintype J] [Fintype R] : Prop :=
  ∀ (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) (A : Pivot R X K) (B : Tests I J X K)
    (r : Reduction K L) (S : Pivot R Y L) (T : Tests I J Y L),
    Perturb D V → D p → (∀ i, p.w i ≠ 0) → Background D p Quad V A B →
    Sample r A B S T → Colon D p Quad V ∧ Transverse D p V

/-- No inverse of the generic pivot block is needed as input. -/
theorem of_sample {D : ListData I X K → Prop} {p : ListData I X K}
    {Quad V : (X → K) → Prop} {A : Pivot R X K} {B : Tests I J X K}
    {r : Reduction K L} {S : Pivot R Y L} {T : Tests I J Y L}
    (bg : Background D p Quad V A B) (sp : Sample r A B S T) :
    ∃ M, Evidence D p Quad V {A with inv := M} B := by
  have full := (transfer r A.block S.block sp.block sp.pivotRank).1
  obtain ⟨M,right⟩ := invert full
  let A' : Pivot R X K := {A with inv := M}
  have lift := @residual_reduces R X K _ _ Y L _ r A' S sp.block sp.pivotRank right sp.inverse
  refine ⟨M, ⟨⟨bg.upper,bg.tangents,bg.quadrics,bg.columns,bg.multipliers,bg.allowed⟩,
    fun c => inject_mix full _ _ (right (mix A.block c)),
    (transfer r B.top T.top sp.top sp.baseRank).1, ?_, ?_⟩⟩
  · apply (transfer r (stack A' B) (stack S T) _ sp.contactRank).1
    exact fun i j => lift (sp.stackRead i j)
  · exact r.nz (lift sp.squareRead) sp.detected

end Sample

variable [CharZero K]

/-- The selected complementary minor suffices for every tested quadric.
    The same tangent chart detects a transverse square. -/
theorem contact (D : ListData I X K → Prop) (p : ListData I X K)
    (Quad V : (X → K) → Prop) (A : Pivot R X K) (B : Tests I J X K)
    (hd : Perturb D V) (hp : D p) (hw : ∀ i, p.w i ≠ 0) (ev : Evidence D p Quad V A B) :
    Colon D p Quad V ∧ Transverse D p V := by
  constructor
  · intro q hq ht
    obtain ⟨a,d,eq⟩ := split_quad ev hq
    have hd0 : ∀ r, mix (stack A B) d r = 0 := by
      intro r
      have left := annihilate ev (B.probe r) (ht _ (ev.multipliers r))
      have base (i : I) : residual A (B.probe r) (fun x => p.g i x * B.mult r x) = 0 :=
        annihilate ev (B.probe r) (all_contacts hd hp hw (rfl : m4 p = m4 p) i _ (ev.multipliers r))
      have link := multiplied_read (normal A (B.probe r)) (B.mult r) (g := p.g) (e := B.extra) eq
      simp only [normal, left, base, mul_zero, Finset.sum_const_zero, zero_add] at link
      calc
        _ = ∑ j, d j * stack A B r j := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
        _ = 0 := link.symm
    have dz := ev.contactRank d hd0
    refine ⟨a, fun x => ?_⟩
    simpa only [dz,zero_mul,Finset.sum_const_zero,add_zero] using eq x
  · exact ⟨B.u0,ev.allowed, fun h => ev.detected (annihilate ev B.probe0 h)⟩

theorem accepted : Claim K I J R X := contact

theorem acceptedSample {L Y : Type} [Field L] : SampleClaim K L I J R X Y := by
  intro D p Quad V A B r S T hd hp hw bg sp
  obtain ⟨M,ev⟩ := of_sample bg sp
  exact contact D p Quad V {A with inv := M} B hd hp hw ev

#print axioms GFM.Chart.specialization
#print axioms GFM.Chart.transfer
#print axioms GFM.Chart.residual_reduces
#print axioms GFM.Chart.Sample.baseRank
#print axioms GFM.Chart.of_sample
#print axioms GFM.Chart.acceptedSample
#print axioms GFM.Chart.annihilate
#print axioms GFM.Chart.split_quad
#print axioms GFM.Chart.accepted

end GFM.Chart
