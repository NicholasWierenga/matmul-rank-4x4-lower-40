module

public import PlaneComponents40
public import RegularPoly40
public import RegularSparse40

@[expose] public section

/-! A symmetric operator which maps a hyperplane to a line belongs to
a pencil of two squares. We record an incidence bound for the hyperplanes
where the second square belongs to a prescribed system. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {P : Submodule K (V K)} {L : Submodule K (Maps K)} {l y : V K}

abbrev sqForm (l : V K) := simple K (V K) l l

theorem sq_apply (l x : V K) : sqForm l x = (l ⬝ᵥ x) • l := rfl

theorem square_lower (n : ℕ) (size : n ≤ finrank K P) (all : ∀ f ∈ P, sqForm f ∈ L) :
    n*(n+1) ≤ 2 * finrank K L := by
  induction n generalizing P L with
  | zero => simp
  | succ n ih =>
    obtain ⟨f,hf,fn⟩ := P.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
    have fv : f ⬝ᵥ v = 1 := (dotProduct_comm _ _).trans hv
    let H := coordinateHyperplane v
    let W := L.map (LinearMap.applyₗ v)
    have sub : P ≤ W := by
      have inW (x : V K) (hx : x ∈ P) (nx : x ⬝ᵥ v ≠ 0) : x ∈ W :=
        (Submodule.smul_mem_iff _ nx).mp ⟨_,all x hx,rfl⟩
      intro x hx
      by_cases e : x ⬝ᵥ v = 0
      · have h := inW (f+x) (P.add_mem hf hx) (by rw [add_dotProduct,e,fv,add_zero];exact one_ne_zero)
        exact (W.add_mem_iff_right (inW f hf (fv.trans_ne one_ne_zero))).mp h
      exact inW x hx e
    have vn : v ≠ 0 := fun e => zero_ne_one (by rw [e,zero_dotProduct] at hv;exact hv)
    have dp : n ≤ finrank K (P ⊓ H : Submodule K (V K)) := by
      have cap := (P ⊔ H).finrank_le
      have s := Submodule.finrank_sup_add_finrank_inf_eq P H
      have d : finrank K H + 1 = 4 := hyper_dim _ vn
      rw [show finrank K (V K) = 4 by simp [V]] at cap
      exact (show ∀ p q r s : ℕ, n+1 ≤ p → q+1=4 → r ≤ 4 → r+s = p+q → n ≤ s by
        intros; omega) _ _ _ _ size d cap s
    have subrank := ih (L:=cutMaps L v) dp (by
      intro x hx
      refine ⟨all _ hx.1,?_⟩
      change sqForm x v = 0
      rw [sq_apply,dotProduct_comm,show v ⬝ᵥ x = 0 from hx.2,zero_smul])
    have hi := size.trans (Submodule.finrank_mono sub)
    have dim : finrank K W + finrank K (cutMaps L v) = finrank K L :=
      count_kernel (LinearMap.applyₗ v) L
    rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
    exact (show ∀ p q r : ℕ, n*(n+1) ≤ 2*q → n+1 ≤ p → p+q = r →
      n*(n+1)+2*(n+1) ≤ 2*r by intros; omega) _ _ _ subrank hi dim

theorem sq_sym (l x y : V K) : x ⬝ᵥ sqForm l y = y ⬝ᵥ sqForm l x := by
  rw [sq_apply,sq_apply,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x l,dotProduct_comm y l,smul_eq_mul,smul_eq_mul,mul_comm]

theorem sq_nonzero (ln : l ≠ 0) : sqForm l ≠ 0 := by
  intro e
  exact ln (simple_inj ln (e.trans (map_zero _).symm))

theorem sq_unique (sym : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x)
    (x : V K) (hx : x ∈ P) (lx : l ⬝ᵥ x ≠ 0)
    (sub : ∀ y ∈ P, F y ∈ Submodule.span K {l}) :
    ∃ t : K, ∀ y ∈ P, F y = (t • sqForm l) y := by
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (sub x hx)
  refine ⟨s / (l ⬝ᵥ x),?_⟩
  intro y hy
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (sub y hy)
  have e := sym x y
  rw [← hs,← ht,dotProduct_smul,dotProduct_smul,dotProduct_comm x l,dotProduct_comm y l,
    smul_eq_mul,smul_eq_mul] at e
  rw [← ht,LinearMap.smul_apply,sq_apply,smul_smul]
  congr 1
  rw [div_mul_eq_mul_div,eq_div_iff lx]
  exact e

theorem sq_kill (sym : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x)
    (fn : f ≠ 0) (kill : ∀ x, f ⬝ᵥ x = 0 → F x = 0) :
    F ∈ Submodule.span K {sqForm f} := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ fn
  have sub : ∀ y ∈ (⊤ : Submodule K (V K)), F y ∈ Submodule.span K {f} := by
    intro y _
    by_contra out
    obtain ⟨v,hv,off⟩ := separate_row _ _ out
    rw [dotProduct_comm,sym,kill _ (off _ (Submodule.subset_span (Set.mem_singleton _))),
      dotProduct_zero] at hv
    exact hv rfl
  obtain ⟨c,hc⟩ := sq_unique sym x (Submodule.mem_top) ((dotProduct_comm f x).trans_ne
    (hx.trans_ne one_ne_zero)) sub
  exact Submodule.mem_span_singleton.mpr ⟨c,LinearMap.ext fun y => (hc y trivial).symm⟩

theorem sq_restricted (sym : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x) (mem : F ∈ L)
    (ln : l ≠ 0) (out : sqForm f ∉ L ⊔ Submodule.span K {sqForm l})
    (sub : ∀ y, f ⬝ᵥ y = 0 → F y ∈ Submodule.span K {l}) :
    F ∈ Submodule.span K {sqForm l} := by
  have fn : f ≠ 0 := by
    rintro rfl
    exact out (by simp [sqForm])
  have lo : l ∉ Submodule.span K {f} := by
    intro h
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
    have tn : t ≠ 0 := fun e => ln (by rw [e,zero_smul])
    apply out
    apply Submodule.mem_sup_right
    have eq : sqForm (t • f) = (t*t) • sqForm f := by
      simp only [sqForm,map_smul,LinearMap.smul_apply,smul_smul]
    rw [eq]
    exact (Submodule.smul_mem_iff _ (mul_ne_zero tn tn)).mp
      (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,off⟩ := separate_row _ _ lo
  have xm : x ∈ coordinateHyperplane f := off _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c,hc⟩ := sq_unique sym x xm hx sub
  have diff : F - c • sqForm l ∈ Submodule.span K {sqForm f} := by
    apply sq_kill _ fn
    · intro y hy
      rw [LinearMap.sub_apply,hc y hy,sub_self]
    intro v w
    rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,sym,sq_sym]
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp diff
  have sm : c • sqForm l ∈ Submodule.span K {sqForm l} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  by_cases tn : t = 0
  · rw [tn,zero_smul,eq_comm,sub_eq_zero] at ht
    rwa [ht]
  exact False.elim (out ((Submodule.smul_mem_iff _ tn).mp
    (ht.symm ▸ Submodule.sub_mem _ (Submodule.mem_sup_left mem) (Submodule.mem_sup_right sm))))

theorem squares_open (L : Submodule K (Maps K)) :
    OpenLine K {f | sqForm f ∉ L} := by
  have ident : Algebraic (fun f : V K => f) := Algebraic.linear (LinearMap.id (R:=K) (M:=V K))
  have pair := Algebraic.pair ident ident (simple K (V K))
  have alg := Algebraic.map pair L.mkQ
  have op := Algebraic.outside alg
  have eq : {f | sqForm f ∉ L} = {f | L.mkQ (sqForm f) ≠ 0} := by
    ext f
    exact not_congr (Submodule.Quotient.mk_eq_zero L).symm
  rw [eq]
  exact op

end
end Length39.Three

/-! In variable cases the physical columns of all centers through a fixed
argument cannot land in one line. Apply this to simple first evaluations. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {r l : V K} {d : Rank344.D a η}

namespace Boundary
variable [Infinite K] (A : Boundary a η S)
include A

theorem all_fibres (fn : f ≠ 0) : 3 ≤ finrank K (atZ a η f) := by
  rw [← global_fibre]
  apply fibre_lower (globalDefect a η) _ fn
  intro U op ne
  obtain ⟨g,hg,e,_⟩ := A.tight U op ne
  exact ⟨g,hg,by rw [global_fibre,A.data.win.dim _ e]⟩

theorem special (var : finrank K (fullZ a η) ≤ 2) (rn : r ≠ 0)
    {U : Set (V K)} (op : OpenLine K U)
    (meet : (U ∩ (coordinateHyperplane r : Set (V K))).Nonempty)
    (W : Submodule K (V K))
    (sub : ∀ f ∈ U, f ⬝ᵥ r = 0 → ∀ z ∈ atZ a η f,
      ∀ y : V K, block a η z r *ᵥ y ∈ W)
    (nonzero : ∀ f ∈ U, f ≠ 0) : 2 ≤ finrank K W := by
  obtain ⟨f,hf,fr,p,fp,lp⟩ := avoid_labels A.data.win.prep op meet rn
  obtain ⟨g,hg,out,gr,gp⟩ := another_center op hf (nonzero _ hf) rn
    (live_nz A.data.size lp) fr fp
  let N := atZ a η f ⊔ atZ a η g
  let L := coordinateOrthogonal W
  have prod (w : V K) (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0) :
      ∀ z ∈ N, words a η w * z ∈ B0 a η := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    exact Submodule.add_mem _ ((atZ_iff _ _ _ _).mp hx w fw) ((atZ_iff _ _ _ _).mp hy w gw)
  have kill (z : I → K) (hz : z ∈ N) (x : V K) (hx : x ∈ L) :
      x ᵥ* block a η z r = 0 := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,LinearMap.add_apply,vecMul_add]
    exact (congrArg₂ (· + ·)
      (blocked_single fun _ => hx _ (sub _ hf fr u hu _))
      (blocked_single fun _ => hx _ (sub _ hg gr w hw _))).trans (zero_add _)
  have cap := occupied A.data.win.prep N rn lp (prod _ fr gr) (prod _ fp gp) L kill
  unfold L at cap
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at cap
  have low := Nat.add_le_add (A.all_fibres (nonzero _ hf)) (A.all_fibres (nonzero _ hg))
  have inter : atZ a η g ⊓ atZ a η f ≤ fullZ a η := by
    rw [← global_fibre,← global_fibre,← global_ker A.data.win.prep.hη]
    exact (fibre_inf _ g _ out _ (defect_core _ _) (by
      intro u hu z hz
      exact hz _ (hu _ (Submodule.subset_span (Set.mem_singleton _))))).le
  have dh := Submodule.finrank_sup_add_finrank_inf_eq (atZ a η f) (atZ a η g)
  rw [inf_comm] at dh
  have s := Submodule.finrank_mono inter
  change finrank K N + _ = _ at dh
  have hi : 4 ≤ finrank K N := by omega
  exact (show ∀ i : ℕ, 4 ≤ (4-(4-i))*3 → 2 ≤ i by intros; omega) _ (hi.trans cap)

theorem special_form (var : finrank K (fullZ a η) ≤ 2) (rn : r ≠ 0) (ln : l ≠ 0)
    (low : (Cubic.matrix a η d r).mulVecLin.range ≤ Submodule.span K {l}) :
    2 ≤ finrank K ((Submodule.span K {sqForm l}).comap (forms a η d)) := by
  let M := (forms a η d).range
  let D := M ⊔ Submodule.span K {sqForm l}
  have meet : ({f | sqForm f ∉ D} ∩ (coordinateHyperplane r : Set (V K))).Nonempty := by
    by_contra none
    have cnt := square_lower (P:=coordinateHyperplane r) (L:=D) 3
      ((show ∀ k : ℕ, k+1=4 → 3≤k by intros; omega) _ (hyper_dim _ rn)) (by
        intro g hg
        by_contra nm
        exact none ⟨g,nm,hg⟩)
    have size := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span K {sqForm l})
    rw [finrank_span_singleton (sq_nonzero ln)] at size
    have bound : finrank K M ≤ 4 :=
      (LinearMap.finrank_range_le _).trans (by simp [V])
    change finrank K D + _ = _ at size
    omega
  apply A.special var rn (squares_open D) meet
  · intro f hf fr z hz y
    apply sq_restricted (L:=M) (f:=f) (F:=forms a η d (block a η z r *ᵥ y))
      (forms_sym A.data.win.prep.hη d _) ⟨_,rfl⟩ ln hf
    intro x hx
    rw [forms_apply,mulVec_mulVec,Second.switch d hz x r hx fr,← mulVec_mulVec]
    exact low ⟨_,rfl⟩
  intro f hf e
  apply hf
  rw [e]
  simp [sqForm]

theorem special_square (var : finrank K (fullZ a η) ≤ 2) (dn : d ≠ 0)
    (rn : r ≠ 0) (ln : l ≠ 0) (high : 3 ≤ finrank K (rowSpace a η))
    (low : (Cubic.matrix a η d r).mulVecLin.range ≤ Submodule.span K {l}) :
    finrank K (rowSpace a η) = 3 ∧ sqForm l ∈ (forms a η d).range := by
  let W := Submodule.span K {sqForm l}
  let T := W.comap (forms a η d)
  have lo : 2 ≤ finrank K T := A.special_form var rn ln low
  have d1 := (forms a η d).finrank_range_add_finrank_ker
  rw [A.forms_dim dn,show finrank K (V K) = 4 by simp [V]] at d1
  have bound := count_kernel (forms a η d) T
  have incl : (forms a η d).ker ≤ T := by
    intro z hz
    change forms a η d z ∈ W
    rw [LinearMap.mem_ker.mp hz]
    exact W.zero_mem
  rw [inf_eq_right.mpr incl] at bound
  have sub : T.map (forms a η d) ≤ W := Submodule.map_le_iff_le_comap.mpr le_rfl
  have unit : finrank K W = 1 := finrank_span_singleton (sq_nonzero ln)
  have lim := (Submodule.finrank_mono sub).trans unit.le
  have eq : T.map (forms a η d) = W := Submodule.eq_of_le_of_finrank_le sub (unit.le.trans (by omega))
  refine ⟨by omega,?_⟩
  obtain ⟨y,_,hy⟩ : sqForm l ∈ T.map (forms a η d) := by
    rw [eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact ⟨y,hy⟩

end Boundary
end
end Length39.Three
#print axioms Length39.Three.Boundary.special_square

/-! A three-space of second words cannot evaluate into a fixed column
line on a plane. This works on a chart or in the ambient four-space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L P : Submodule K (V K)} {p : V K} {N : Submodule K (I → K)}

theorem line_limit [IsAlgClosed K] (prep : Prepared a η) (dim : finrank K N = 3)
    (sub : N ≤ atZ a η f) (live : Live a η p) (fp : f ⬝ᵥ p = 0)
    (inside : P ≤ coordinateHyperplane f) (dl : finrank K L = 1)
    (all : ∀ z ∈ N, ∀ y : V K, ∀ x ∈ P, block a η z x *ᵥ y ∈ L) :
    finrank K P ≤ 1 := by
  obtain ⟨l,hl,ln⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dl.ge)
  have line : Submodule.span K {l} = L := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hl)) (by rw [finrank_span_singleton ln,dl])
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ ln
  let strip (z : N) := (((vecMulBilin K K s).comp (block a η z.val)).domRestrict P)
  have mem (z : N) (x : P) : strip z x ∈ coordinateHyperplane η :=
    (mem_matricesInto _ _).mp (block_mem _ _ (sub z.property) (inside x.property)) ⟨s,rfl⟩
  let T : N →ₗ[K] P →ₗ[K] coordinateHyperplane η :=
    { toFun := fun z => (strip z).codRestrict _ (mem z)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change s ᵥ* block a η (z.val+w.val) x.val =
          s ᵥ* block a η z.val x.val + s ᵥ* block a η w.val x.val
        rw [map_add,LinearMap.add_apply,vecMul_add]
      map_smul' := by
        intro t z
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change s ᵥ* block a η (t • z.val) x.val = t • (s ᵥ* block a η z.val x.val)
        rw [map_smul,LinearMap.smul_apply,vecMul_smul] }
  let _ : Nontrivial N := Module.nontrivial_of_finrank_pos (show 0 < finrank K N by omega)
  apply finrank_right_le_one_of_nonsingular_bilinear
    (by rw [dim]; exact (Nat.add_right_cancel (hyper_dim η prep.hη)).symm) T
  intro z x h
  have zero : s ᵥ* block a η z.val x.val = 0 := congrArg Subtype.val h
  have kill : block a η z.val x.val = 0 := by
    apply Full.matrix_ext
    intro y
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (line.ge (all _ z.property y _ x.property))
    have eq : s ⬝ᵥ (t • l) = 0 := by
      rw [ht,dotProduct_mulVec,zero,zero_dotProduct]
    rw [dotProduct_smul,hs,smul_eq_mul,mul_one] at eq
    rw [← ht,eq,zero_smul,zero_mulVec]
  have e := (block_beta _ _ (sub z.property) (inside x.property)).symm
  rw [kill,map_zero] at e
  have eq : words a η x.val * (words a η p * z.val) = 0 := by rw [mul_left_comm,e,mul_zero]
  rcases prep.hnz _ (words_mem _ _ x.val) _ ((atZ_iff _ _ _ _).mp (sub z.property) p fp) eq
    with bad|bad
  · exact Or.inr (Subtype.ext (words_injective _ _ prep.hη (bad.trans (map_zero _).symm)))
  exact Or.inl (Subtype.ext (funext fun i => (mul_eq_zero.mp (congrFun bad i)).resolve_left (live i)))

theorem full_line_limit [IsAlgClosed K] (prep : Prepared a η) (dim : finrank K (fullZ a η) = 3)
    (dl : finrank K L = 1) (all : ∀ F ∈ fullMaps a η, ∀ x ∈ P, F x ∈ L) :
    finrank K P ≤ 1 := by
  obtain ⟨p,hp⟩ := unit_row prep
  have live : Live a η p := fun i => by rw [hp];exact one_ne_zero
  exact line_limit prep dim (to_atZ _ _ 0) live (zero_dotProduct _)
    (fun x _ => zero_dotProduct x) dl (fun _ hz y => all _ (full_in hz y))

end
end Length39.Three
#print axioms Length39.Three.full_line_limit
