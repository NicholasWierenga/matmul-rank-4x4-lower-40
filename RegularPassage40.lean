module

public import RegularFirst40

@[expose] public section

/-! Extending the commuting relations to every incident center in an open set. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


structure Passage (a : Square K I) (η f r s : V K) where
  base : ReadBasis a η f r s
  t : V K
  one : t ⬝ᵥ f = 1
  P : V K → End K (I → K)
  poly : Algebraic P
  start : P f = LinearMap.id

namespace Passage
variable (C : Passage a η f r s)

abbrev row (g x : V K) := rowProject C.t g x

theorem row_poly (x : V K) : Algebraic (fun g => C.row g x) :=
  (Algebraic.linear (rowProject C.t)).apply_map (Algebraic.const x)

theorem row_fix {x : V K} (hx : g ⬝ᵥ x = 0) : C.row g x = (C.t ⬝ᵥ g) • x := by
  change _ - (g ⬝ᵥ x) • C.t = _
  rw [hx,zero_smul,sub_zero];rfl

theorem row_mem (g x : V K) : g ⬝ᵥ C.row g x = 0 := by
  change g ⬝ᵥ ((C.t ⬝ᵥ g) • x - (g ⬝ᵥ x) • C.t) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm C.t g,mul_comm,sub_self]

def L (g : V K) : V K →ₗ[K] End K (V K) :=
  rightRead a η (C.row g r) ((C.P g).comp C.base.left) +
  rightRead a η (C.row g s) ((C.P g).comp C.base.right)

theorem L_poly : Algebraic C.L := by
  apply Algebraic.bundled
  intro x
  apply Algebraic.bundled
  intro y
  have one (p : V K) (z : I → K) : Algebraic (fun g =>
      C.row g p ᵥ* readD a η (C.P g z) x) :=
    (C.row_poly p).pair (((C.poly.apply_map (Algebraic.const z)).map (readD a η)).apply_map
      (Algebraic.const x)) (vecMulBilin K K)
  exact (one r (C.base.left y)).add (one s (C.base.right y))

def pivot (g : V K) : End K (V K) := C.L g (C.row g r)
abbrev scale (g : V K) := Algebraic.detAt C.pivot g
abbrev lift (g : V K) := Algebraic.adj C.pivot g

theorem pivot_poly : Algebraic C.pivot := C.L_poly.apply_map (C.row_poly r)

theorem startL : C.L f = C.base.op := by
  rw [L,C.row_fix C.base.fr,C.row_fix C.base.fs,C.start,C.one,one_smul,one_smul]
  rfl

theorem pivot_one : C.pivot f = LinearMap.id := by
  rw [pivot,C.startL,C.row_fix C.base.fr,C.one,one_smul]
  exact LinearMap.ext C.base.op_unit

def num (g : V K) : V K →ₗ[K] End K (V K) :=
  ((C.lift g).lcomp K (V K)).comp (C.L g)

theorem num_poly : Algebraic C.num := by
  apply Algebraic.bundled
  intro x
  apply Algebraic.bundled
  intro y
  exact (C.L_poly.apply_map (Algebraic.const x)).apply_map
    (C.pivot_poly.adjugate.apply_map (Algebraic.const y))

structure Ok (g : V K) : Prop where
  nt : C.t ⬝ᵥ g ≠ 0
  ns : C.scale g ≠ 0
  fits : ∀ d ∈ atD a η f, C.P g d ∈ atD a η g

def inverse (g : V K) := (C.scale g)⁻¹ • C.lift g

def adjusted (h : C.Ok g) : ReadBasis a η g (C.row g r) (C.row g s) where
  left := ((C.P g).comp C.base.left).comp (C.inverse g)
  right := ((C.P g).comp C.base.right).comp (C.inverse g)
  mem_left _ := h.fits _ (C.base.mem_left _)
  mem_right _ := h.fits _ (C.base.mem_right _)
  fr := C.row_mem _ _
  fs := C.row_mem _ _
  unit x := by
    change C.pivot g ((C.scale g)⁻¹ • C.lift g x) = x
    rw [map_smul,Algebraic.right,inv_smul_smul₀ h.ns]

theorem num_eq (h : C.Ok g) (x y : V K) :
    C.num g x y = C.scale g • (C.adjusted h).op x y := by
  change C.L g x (C.lift g y) = C.scale g • C.L g x ((C.scale g)⁻¹ • C.lift g y)
  rw [map_smul,smul_inv_smul₀ h.ns]

theorem startNum : C.num f = C.base.op := by
  have e := Algebraic.id_adj C.pivot f C.pivot_one
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change C.L f x (C.lift f y) = _
  rw [C.startL,lift,e,LinearMap.id_apply]

end Passage

theorem RegularCase.passage [Infinite K] (A : RegularCase a η S)
    (G : Regular (a.rescale c) η J R f) (B : ReadBasis a η f r s) :
    ∃ C : Passage a η f r s, C.base = B ∧
      ∃ U : Set (V K), OpenLine K U ∧ f ∈ U ∧ ∀ g ∈ U, C.Ok g := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ G.fn
  obtain ⟨W,op,fw,P,poly,id,hit⟩ := Algebraic.sections (wedge (firstOb a η) t) f
  let C : Passage a η f r s := ⟨B,t,ht,P,poly,id⟩
  have tn : t ⬝ᵥ f ≠ 0 := ht.trans_ne one_ne_zero
  have nz : C.scale f ≠ 0 := (Algebraic.id_det C.pivot f C.pivot_one).trans_ne one_ne_zero
  refine ⟨C,rfl,_,op.inter ((outside_open (coordinateHyperplane t)).inter
    C.pivot_poly.determinant.outside),⟨fw,tn,nz⟩,?_⟩
  rintro g ⟨hw,ng,dg⟩
  have gt : g ⬝ᵥ t ≠ 0 := fun e => ng ((dotProduct_comm _ _).trans e)
  have h := hit g hw
  rw [wedge_ker _ _ g gt,wedge_ker _ _ f ((dotProduct_comm _ _).trans_ne tn)] at h
  exact ⟨ng,dg,h (G.dims.le.trans (A.lower (fun e => gt (by rw [e,zero_dotProduct]))))⟩

namespace Passage
variable {U : Set (V K)} (C : Passage a η f r s)

theorem persist_commute [IsAlgClosed K] (A : RegularCase a η S)
    (op : OpenLine K U) (ne : U.Nonempty) (ok : ∀ g ∈ U, C.Ok g)
    (g x y : V K) (hx : g ⬝ᵥ x = 0) (hy : g ⬝ᵥ y = 0)
    (hg : g ∈ U) (z : V K) :
    C.num g x (C.num g y z) = C.num g y (C.num g x z) := by
  have poly (u v : V K) : Algebraic (fun h =>
      C.num h (C.row h u) (C.num h (C.row h v) z)) :=
    (C.num_poly.apply_map (C.row_poly u)).apply_map
      ((C.num_poly.apply_map (C.row_poly v)).apply_map (Algebraic.const z))
  have dense (W : Set (V K)) (ow : OpenLine K W) (wn : W.Nonempty) :
      ∃ h ∈ W, C.num h (C.row h x) (C.num h (C.row h y) z) =
        C.num h (C.row h y) (C.num h (C.row h x) z) := by
    obtain ⟨h,⟨⟨hw,hu⟩,_⟩,_,c,J,R,G⟩ := A.dense _ (ow.inter op) (meet_open _ _ ow op wn ne)
    refine ⟨h,hw,?_⟩
    have com := (C.adjusted (ok h hu)).commute G (C.row_mem h x) (C.row_mem h y) z
    simp only [C.num_eq (ok h hu),map_smul,com]
  have eq := Algebraic.persist dense (poly x y) (poly y x) g
  rw [C.row_fix hx,C.row_fix hy] at eq
  simp only [map_smul,LinearMap.smul_apply] at eq
  exact smul_right_injective _ (ok g hg).nt (smul_right_injective _ (ok g hg).nt eq)

def field (g : V K) : V K →ₗ[K] End K (V K) := ((C.t ⬝ᵥ g) / C.scale g) • C.num g

theorem field_start : C.field f = C.base.op := by
  have e : C.scale f = 1 := Algebraic.id_det C.pivot f C.pivot_one
  rw [field,C.one,e,div_one,one_smul,C.startNum]

theorem field_apply (h : C.Ok g) (x y : V K) :
    C.field g x y = (C.t ⬝ᵥ g) • (C.adjusted h).op x y := by
  rw [field,LinearMap.smul_apply,LinearMap.smul_apply,C.num_eq h,smul_smul,div_mul_cancel₀ _ h.ns]

theorem unit (h : C.Ok g) (hr : g ⬝ᵥ r = 0) (x : V K) : C.field g r x = x := by
  have e := (C.adjusted h).op_unit x
  rw [C.field_apply h]
  generalize (C.adjusted h).op = T at e ⊢
  rwa [C.row_fix hr,map_smul,LinearMap.smul_apply] at e

theorem on_pair (h : C.Ok g) (hr : g ⬝ᵥ r = 0) (hx : g ⬝ᵥ x = 0) :
    OnPair a η r x (C.field g x) := by
  intro z hz hz' y
  have mem : words a η (C.row g r) * z ∈ B0 a η := by
    rw [C.row_fix hr,map_smul,smul_mul_assoc]
    exact Submodule.smul_mem _ _ hz
  have e := (C.adjusted h).on_pair hx z mem hz' y
  rw [C.field_apply h,smul_vecMul]
  generalize (C.adjusted h).op = T at e ⊢
  rwa [C.row_fix hr,map_smul,vecMul_smul] at e

theorem commute [IsAlgClosed K] (A : RegularCase a η S)
    (op : OpenLine K U) (ne : U.Nonempty) (ok : ∀ g ∈ U, C.Ok g)
    (hg : g ∈ U) (hx : g ⬝ᵥ x = 0) (hy : g ⬝ᵥ y = 0) (z : V K) :
    C.field g x (C.field g y z) = C.field g y (C.field g x z) := by
  simp only [field,LinearMap.smul_apply,map_smul,C.persist_commute A op ne ok g x y hx hy hg z]

end Passage

end
end Length39.Three

#print axioms Length39.Three.Passage.commute

