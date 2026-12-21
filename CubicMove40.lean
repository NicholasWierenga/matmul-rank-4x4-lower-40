module

public import CubicFactor40

@[expose] public section

/-! A change of binary coordinates puts the quintic in a monic
chart. Each degree uses the same translation and reflection. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}


def mirror (n : ℕ) : K[X] →ₗ[K] K[X] where
  toFun := reflect n
  map_add' := fun x y => reflect_add _ _ _
  map_smul' := by
    intro c x
    rw [RingHom.id_apply,← C_mul',← C_mul',reflect_C_mul]

def forward (n : ℕ) (s : K) := (mirror n).comp (taylor s)
def backward (n : ℕ) (s : K) := (taylor (-s)).comp (mirror n)

theorem recover (n : ℕ) (s : K) (p : K[X]) : backward n s (forward n s p) = p := by
  change taylor (-s) (reflect n (reflect n (taylor s p))) = _
  rw [reflect_reflect,taylor_taylor,neg_add_cancel,taylor_zero]

theorem forward_mem {n : ℕ} (s : K) {p : K[X]} (hp : p ∈ H K n) :
    forward n s p ∈ H K n := by
  apply hom.mpr
  change (reflect n (taylor s p)).natDegree ≤ n
  exact natDegree_reflect_le.trans (max_le le_rfl (by rw [natDegree_taylor];exact hom.mp hp))

theorem backward_mem {n : ℕ} (s : K) {p : K[X]} (hp : p ∈ H K n) :
    backward n s p ∈ H K n := by
  apply hom.mpr
  change (taylor (-s) (reflect n p)).natDegree ≤ n
  rw [natDegree_taylor]
  exact natDegree_reflect_le.trans (max_le le_rfl (hom.mp hp))

def rotate (n : ℕ) (s : K) : J K n ≃ₗ[K] J K n :=
  LinearEquiv.ofInjectiveEndo
    (((forward n s).domRestrict (H K n)).codRestrict (H K n)
      (fun y => forward_mem s y.property)) (by
        intro p q e
        apply Subtype.ext
        have eq : forward n s p.val = forward n s q.val := congrArg Subtype.val e
        exact (recover n s p.val).symm.trans ((congrArg (backward n s) eq).trans (recover n s q.val)))

theorem backward_rotate (n : ℕ) (s : K) (p : J K n) :
    backward n s p.val = ((rotate n s).symm p).val := by
  obtain ⟨q,rfl⟩ := (rotate n s).surjective p
  rw [LinearEquiv.symm_apply_apply]
  exact recover n s q.val

theorem back_product (s : K) {m n : ℕ} {p q : K[X]} (hp : p ∈ H K m) (hq : q ∈ H K n) :
    backward (m+n) s (p*q) = backward m s p * backward n s q := by
  change taylor (-s) (reflect (m+n) (p*q)) = _
  rw [reflect_mul p q (hom.mp hp) (hom.mp hq),taylor_mul]
  rfl

theorem degree_five {s : K} {g : K[X]} (hg : g ∈ H K 5) (ne : eval s g ≠ 0) :
    (forward 5 s g).natDegree = 5 := by
  apply le_antisymm (hom.mp (forward_mem s hg))
  apply le_natDegree_of_ne_zero
  change (reflect 5 (taylor s g)).coeff 5 ≠ 0
  rw [coeff_reflect,show revAt 5 5 = 0 by decide,taylor_coeff_zero]
  exact ne

def reframe {E : Submodule K (M4 K)} (M : PolynomialModel E 2) (s : K) :
    PolynomialModel E 2 where
  P := M.P.trans (rotate 3 s)
  C := (rotate 4 s).symm.trans M.C
  L := M.L.comp (backward 7 s)
  read := by
    intro u h
    change u ᵥ* (M.C ((rotate 4 s).symm h)).val =
      M.L (backward 7 s (((rotate 3 s) (M.P u)).val * h.val))
    rw [M.read,back_product (m:=3) (n:=4) s ((rotate 3 s) (M.P u)).property h.property,
      backward_rotate,backward_rotate,LinearEquiv.symm_apply_apply]


end
end Length39.Small.Pin

namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

namespace Event
variable [IsAlgClosed K] (A : Event a η S)
include A


theorem monic_model :
    ∃ (B : Event a η S) (g : K[X]), g.Monic ∧ g.natDegree = 5 ∧ piece g 2 ≤ B.U := by
  obtain ⟨_,g,hg,gn,sub⟩ := A.quintic
  obtain ⟨s,hs⟩ : ∃ s, eval s g ≠ 0 := by
    by_contra! all
    exact gn (Polynomial.funext fun x => (all x).trans eval_zero.symm)
  let h := forward 5 s g
  let B : Event a η S := {A with model := reframe A.model s}
  have dh : h.natDegree = 5 := degree_five hg hs
  have hn : h ≠ 0 := fun e => by rw [e,natDegree_zero] at dh;contradiction
  have inc : piece h 2 ≤ B.U := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨?_,Forms.mul (n:=5) (m:=2) (hom.mpr dh.le) hw⟩
    change A.model.L (backward 7 s (h*w)) = 0
    rw [back_product (m:=5) (n:=2) s (hom.mpr dh.le) hw,show backward 5 s h = g from recover 5 s g]
    exact (sub ⟨_,backward_mem s hw,rfl⟩).1
  refine ⟨B,h*C h.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hn,
    (natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))).trans dh,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  refine inc ⟨h.leadingCoeff⁻¹ • w,(H K 2).smul_mem _ hw,?_⟩
  change h * (h.leadingCoeff⁻¹ • w) = h*C h.leadingCoeff⁻¹*w
  rw [mul_assoc,C_mul']


end Event

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Event.monic_model
