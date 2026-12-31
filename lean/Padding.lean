import Homogeneous
set_option autoImplicit false
noncomputable section
namespace GFM
variable {I J X K : Type} [Field K]

def shiftTest (b : X → K) : Jet.Test K X → Jet.Test K X
  | .coord x => .add (.coord x) (.const (b x))
  | .const a => .const a
  | .add f g => .add (shiftTest b f) (shiftTest b g)
  | .mul f g => .mul (shiftTest b f) (shiftTest b g)

theorem shift_eval (b a : X → K) (F : Jet.Test K X) :
    (shiftTest b F).eval a = F.eval (fun x => a x + b x) := by
  induction F <;> simp_all only [shiftTest,Jet.Test.eval]

theorem shift_diff (b a v : X → K) (F : Jet.Test K X) :
    (shiftTest b F).diff a v = F.diff (fun x => a x + b x) v := by
  induction F <;> simp_all only [shiftTest,Jet.Test.diff,shift_eval,add_zero]

def cat (p : ListData I X K) (s : ListData J X K) : ListData (I ⊕ J) X K :=
  ⟨Sum.elim p.w s.w,Sum.elim p.l s.l,Sum.elim p.g s.g⟩

theorem cone_cat {Lin Quad : (X → K) → Prop} {p : ListData I (K × X) K}
    {s : ListData J (K × X) K} (hp : FreeCone Lin Quad p) (hs : FreeCone Lin Quad s) :
    FreeCone Lin Quad (cat p s) := by
  obtain ⟨q,rfl,h1,h2,h3⟩ := hp
  obtain ⟨r,rfl,g1,g2,g3⟩ := hs
  refine ⟨cat q r,?_,?_,?_,?_⟩
  · unfold cat homog
    simp only
    congr 1 <;> funext i <;> cases i <;> rfl
  · exact fun i => by cases i with | inl i => exact h1 i | inr i => exact g1 i
  · exact fun i => by cases i with | inl i => exact h2 i | inr i => exact g2 i
  · exact fun i => by cases i with | inl i => exact h3 i | inr i => exact g3 i

variable [Fintype I] [Fintype J]
theorem cat_fourth (p : ListData I X K) (s : ListData J X K) :
    m4 (cat p s) = fun x => m4 p x + m4 s x := by
  funext x
  simp only [m4,cat,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem pad_tangent {Lin Quad : (X → K) → Prop} {p : ListData I (K × X) K}
    {s : ListData J (K × X) K} (hs : FreeCone Lin Quad s) {v : K × X → K}
    (h : Tangent (FreeCone Lin Quad) p v) : Tangent (FreeCone Lin Quad) (cat p s) v := by
  intro F hf
  rw [cat_fourth,← shift_diff]
  apply h
  intro q hq
  rw [shift_eval,← cat_fourth]
  exact hf _ (cone_cat hq hs)

theorem meet {g : I → X → K} {a b : J → X → K} {q : X → K}
    (ind : Independent (Sum.elim g (Sum.elim a b)))
    (qa : SpanQ (Sum.elim g a) q) (qb : SpanQ (Sum.elim g b) q) : SpanQ g q := by
  obtain ⟨c,hc⟩ := qa
  obtain ⟨d,hd⟩ := qb
  let e : I ⊕ J ⊕ J → K := Sum.elim (fun i => c (.inl i) - d (.inl i))
    (Sum.elim (fun j => c (.inr j)) (fun j => - d (.inr j)))
  have ze : ∀ i, e i = 0 := by
    apply ind
    intro x
    have t := (hc x).symm.trans (hd x)
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at t
    simp only [Fintype.sum_sum_type,e,Sum.elim_inl,Sum.elim_inr,sub_mul,neg_mul,
      Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    have h := sub_eq_zero.mpr t
    exact Eq.trans (by ring) h
  refine ⟨fun i => c (.inl i),fun x => ?_⟩
  have z (j : J) : c (.inr j) = 0 := ze (.inr (.inl j))
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,z,zero_mul,
    Finset.sum_const_zero,add_zero] using hc x

theorem padded_tests {Lin Quad : (X → K) → Prop} {p : ListData I (K × X) K}
    {s t : ListData J (K × X) K} (hs : FreeCone Lin Quad s) (ht : FreeCone Lin Quad t)
    (ind : Independent (Sum.elim p.g (Sum.elim s.g t.g)))
    (cs : Colon (FreeCone Lin Quad) (cat p s) (LiftedQuad Lin Quad) (PureX Quad))
    (ct : Colon (FreeCone Lin Quad) (cat p t) (LiftedQuad Lin Quad) (PureX Quad))
    (tr : Transverse (FreeCone Lin Quad) (cat p s) (PureX Quad)) :
    Colon (FreeCone Lin Quad) p (LiftedQuad Lin Quad) (PureX Quad) ∧
    Transverse (FreeCone Lin Quad) p (PureX Quad) := by
  obtain ⟨u,hu,off⟩ := tr
  exact ⟨fun q hq h => meet ind (cs q hq (fun v hv => pad_tangent hs (h v hv)))
    (ct q hq (fun v hv => pad_tangent ht (h v hv))), ⟨u,hu,fun a => off (pad_tangent hs a)⟩⟩

#print axioms padded_tests
end GFM
