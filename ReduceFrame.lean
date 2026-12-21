module

public import FrameTrack
public import TrackRoots

@[expose] public section

/-! At degree at least two, sufficiently many labels force the
entire transition matrix to vanish at a common root. Dividing this
factor out three times gives a matrix of degree one. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

omit [Field K] in
theorem triple_fiber (f : I → K) (h : 2 * (Set.range f).ncard < Fintype.card I) :
    ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i = f j ∧ f i = f k := by
  classical
  let P := Finset.univ.image f
  have dim : P.card = (Set.range f).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [P]
  have ex : ∃ y : K, 3 ≤ ({i | f i = y} : Set I).ncard := by
    by_contra! hh
    have bad : (Finset.univ : Finset I).card ≤ 2 * P.card := by
      have maps : ∀ i ∈ (Finset.univ : Finset I), f i ∈ P :=
        fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      rw [Finset.card_eq_sum_card_fiberwise maps]
      calc
        _ ≤ ∑ _y ∈ P, 2 := by
          apply Finset.sum_le_sum
          intro y _
          have small := hh y
          rw [← Set.ncard_coe_finset]
          simpa using Nat.le_of_lt_succ small
        _ = _ := by simp [mul_comm]
    rw [Finset.card_univ,dim] at bad
    omega
  obtain ⟨y,hy⟩ := ex
  obtain ⟨i,hi,j,hj,k,hk,h1,h2,h3⟩ := three_labels _ hy
  exact ⟨i,j,k,h1,h2,h3,(show f i = y from hi).trans (show f j = y from hj).symm,
    (show f i = y from hi).trans (show f k = y from hk).symm⟩

omit [Fintype I] in
theorem killed_three (u : I → Three K) (h : triples u) (i j k : I)
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (A : Square3 K)
    (hi : A *ᵥ u i = 0) (hj : A *ᵥ u j = 0) (hk : A *ᵥ u k = 0) : A = 0 := by
  have hn := h _ _ _ h1 h2 h3
  have e := cols_map A (u i) (u j) (u k)
  have zero : cols (0 : Three K) 0 0 = 0 := by ext a b; fin_cases b <;> rfl
  rw [hi,hj,hk,zero] at e
  rw [← Matrix.mul_one A,← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    ← Matrix.mul_assoc,← e,Matrix.zero_mul]

variable {u v : I → Three K} {S : Set I} {n : ℕ} {T : K → Square3 K}

theorem pencil_root [IsAlgClosed K] (p : Pencil u v S n T)
    (h : triples u) (nz : ∀ i, u i ≠ 0) (hs : 27 ≤ S.ncard)
    (lo : 2 ≤ n) (high : n ≤ 4) : ∃ x, T x = 0 := by
  classical
  obtain ⟨A,ha,hd⟩ := p.top
  obtain ⟨W,hw,align⟩ := p.motion
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ha))
  have ex (i : S) : ∃ x, T x *ᵥ u i.val = 0 :=
    (hd.mulVec (u i.val)).has_root lo (fun he => nz _ (hi (he.trans (mulVec_zero A).symm)))
      _ (v i.val) (nz _) hw (fun t ht => align _ ht _ i.property)
  choose f hf using ex
  obtain ⟨d,bd,_,ev⟩ := hd.det
  have dn : d ≠ 0 := by
    intro e
    obtain ⟨c,hc,he⟩ := p.base
    have hz : (T 0).det = 0 := (ev 0).symm.trans (by rw [e,eval_zero])
    rw [he,det_smul,det_one,mul_one] at hz
    exact pow_ne_zero _ hc hz
  let R := Set.range f
  let _ : Fintype R := (Set.finite_range f).fintype
  have hzero (x : R) : d.eval x.val = 0 := by
    obtain ⟨i,hx⟩ := x.property
    rw [ev,← hx]
    by_contra hne
    have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hne))
    exact nz _ (inj ((hf i).trans (mulVec_zero (T (f i))).symm))
  have cap : (Set.range f).ncard ≤ n+n+n := by
    by_contra! bad
    exact dn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero d
      (show Function.Injective (fun x : R => x.val) from Subtype.val_injective) hzero
      (by rw [Set.fintypeCard_eq_ncard]; exact bd.trans_lt bad))
  obtain ⟨i,j,k,h1,h2,h3,e1,e2⟩ := triple_fiber f (by rw [Set.fintypeCard_eq_ncard]; omega)
  refine ⟨f i,killed_three u h i.val j.val k.val (fun e => h1 (Subtype.ext e))
    (fun e => h2 (Subtype.ext e)) (fun e => h3 (Subtype.ext e)) _ (hf i) ?_ ?_⟩
  · rw [e1]; exact hf j
  · rw [e2]; exact hf k

omit [Fintype I] in
theorem Pencil.reduce (p : Pencil u v S (n+1) T) (x : K) (hx : T x = 0) :
    ∃ G : K → Square3 K, Pencil u v S n G := by
  obtain ⟨A,ha,hd⟩ := p.top
  obtain ⟨G,hg,he⟩ := hd.divide x hx
  obtain ⟨c,hc,hb⟩ := p.base
  have hn : 0-x ≠ 0 := by
    intro h
    exact smul_ne_zero hc (one_ne_zero : (1 : Square3 K) ≠ 0)
      (hb.symm.trans (by rw [sub_eq_zero.mp h,hx]))
  obtain ⟨W,hw,hm⟩ := p.motion
  refine ⟨G,⟨A,ha,hg⟩,⟨(0-x)⁻¹*c,mul_ne_zero (inv_ne_zero hn) hc,?_⟩,
    W \ {x},hw.sdiff (Set.finite_singleton x),?_⟩
  · rw [mul_smul,← hb,he,inv_smul_smul₀ hn]
  · intro t ht i hi
    obtain ⟨r,hr⟩ := hm t ht.1 i hi
    rw [he,smul_mulVec] at hr
    exact ⟨(t-x)⁻¹*r,by rw [mul_smul,← hr,inv_smul_smul₀
      (sub_ne_zero.mpr (show t ≠ x from ht.2))]⟩

theorem linear_pencil [IsAlgClosed K] (p : Pencil u v S 4 T)
    (h : triples u) (nz : ∀ i, u i ≠ 0) (hs : 27 ≤ S.ncard) :
    ∃ G : K → Square3 K, Pencil u v S 1 G := by
  obtain ⟨x,hx⟩ := pencil_root p h nz hs (by decide) (by decide)
  obtain ⟨_,p3⟩ := p.reduce x hx
  obtain ⟨y,hy⟩ := pencil_root p3 h nz hs (by decide) (by decide)
  obtain ⟨_,p2⟩ := p3.reduce y hy
  obtain ⟨z,hz⟩ := pencil_root p2 h nz hs (by decide) (by decide)
  exact p2.reduce z hz

end
end Rank39
