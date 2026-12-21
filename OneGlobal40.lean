module

public import OneDelta40
public import OneEquation40
public import HankelBudget40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

namespace Pencil
variable (P : Pencil a η S)

theorem at_t (w : P.coeff) (hw : w ∈ P.delta.ker) :
    ∃ C : M4 K, ∀ i : I, ∀ h : i ∉ P.erase,
      a.toCoefficients.gamma C i = words a η P.t i * w.val ⟨i,h⟩ := by
  have mem : P.step w ∈ P.outputs :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hw)
  obtain ⟨C,hC⟩ := mem
  exact ⟨C,fun i hi => congrFun hC ⟨i,hi⟩⟩

theorem extend_zero [IsAlgClosed K] (w : P.coeff) (hw : w ∈ P.delta.ker)
    (absent : ∀ u, ∀ i ∈ P.erase, a.toCoefficients.gamma (P.matrix w u) i = 0) : w = 0 := by
  obtain ⟨C,e⟩ := P.at_t w hw
  let y : I → K := fun i => if h : i ∈ P.erase then
    a.toCoefficients.gamma C i / words a η P.t i else w.val ⟨i,h⟩
  have top : words a η P.t * y = a.toCoefficients.gamma C := by
    funext i
    rw [Pi.mul_apply]
    by_cases h : i ∈ P.erase
    · unfold y
      rw [dite_eq_left h,mul_div_cancel₀ _ (P.weight_ne i h)]
    unfold y
    rw [dite_eq_right h,e i h]
  have along (u : P3 K) : P.m u * y = a.toCoefficients.gamma (P.matrix w u) := by
    funext i
    rw [Pi.mul_apply]
    by_cases h : i ∈ P.erase
    · rw [absent u i h,show P.m u i = 0 from h u,zero_mul]
    unfold y
    rw [dite_eq_right h,P.test_label w u i h]
  have mem : y ∈ Rank344.D a η := by
    apply mem_conductor.mpr
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨v,hv⟩ := hyperplaneInput_surjective η P.A.data.win.prep.hη ⟨B,hB⟩
    rw [← show (hyperplaneInput η v).val = B from congrArg Subtype.val hv]
    change words a η v * y ∈ a.toCoefficients.gamma.range
    obtain ⟨u,hu⟩ := P.decompose v
    rw [hu,map_add,map_smul,add_mul,smul_mul_assoc,← P.at_row,along,top]
    exact ⟨P.matrix w u + (P.p ⬝ᵥ v) • C,by rw [map_add,map_smul]⟩
  have zero : y = 0 := (Submodule.finrank_eq_zero.mp P.first_zero).le mem
  apply Subtype.ext
  funext i
  have z := congrFun zero i.val
  unfold y at z
  rw [dite_eq_right i.property] at z
  exact z

theorem vanished [Infinite K] (w : P.coeff) (hw : w ∈ P.delta.ker) (u : P3 K) :
    P.side (P.missing w u) = 0 ∧
      ((∀ i ∈ P.erase, ∀ j ∈ P.erase, a.U i = a.U j) ∨
        P.matrix w u *ᵥ P.s ∈ Submodule.span K {P.p}) := by
  obtain ⟨C,e⟩ := P.at_t w hw
  rw [P.weighted]
  apply equation P.A P.p P.s P.t P.pn P.sn P.ht P.erase P.same
    (fun i hi => (P.mask i).mp hi) P.mem C (P.J.vecMulLinear u) (P.image.le ⟨u,rfl⟩)
  intro i hi
  rw [P.test_label w u i hi,e i hi,← P.at_row,mul_left_comm]

theorem missing_inj [IsAlgClosed K] :
    Function.Injective (P.missing.domRestrict P.delta.ker) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply Subtype.ext
  apply P.extend_zero w.val w.property
  intro u i hi
  have z : words a η P.t i * a.toCoefficients.gamma (P.matrix w.val u) i = 0 :=
    congrFun (DFunLike.congr_fun hw u) ⟨i,hi⟩
  exact (mul_eq_zero.mp z).resolve_left (P.weight_ne i hi)

theorem missing_bound [IsAlgClosed K] : P.j + 3 * P.r ≤ 3 * P.k := by
  let F := P.missing.domRestrict P.delta.ker
  let T : (P3 K →ₗ[K] P.side.ker) →ₗ[K] P3 K →ₗ[K] P.Coefs :=
    P.side.ker.subtype.compRight K
  have inc : F.range ≤ T.range := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(P.missing w.val).codRestrict P.side.ker (fun u => (P.vanished _ w.property u).1),rfl⟩
  have h := (Submodule.finrank_mono inc).trans T.finrank_range_le
  rw [LinearMap.finrank_range_of_inj P.missing_inj,finrank_linearMap,
    show finrank K (P3 K) = 3 by simp [P3]] at h
  exact (show ∀ d k r b : ℕ, d ≤ 3*b → r+b=k → d+3*r ≤ 3*k by omega) _ _ _ _ h P.r_sum

theorem no_missing [IsAlgClosed K] (gen : Generic a η) (casesP : P.aligned ∨ 3 ≤ P.k) : P.j = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  apply P.extend_zero w hw
  intro u i hi
  obtain ⟨zero,other⟩ := P.vanished w hw u
  rw [P.weighted] at zero
  have mask := (P.mask i).mp hi
  by_cases same : ∀ j ∈ P.erase, a.U j = a.U i
  · exact MarkerPair.one_value P.A hi P.ht mask same zero
  have few := (Four.split P.same P.A.rect P.A.data.win.prep P.A.data.size i hi).resolve_left same
  have aligned := casesP.resolve_right (fun h => (by decide : ¬ (3:ℕ) ≤ 2) (h.trans few))
  have col := other.resolve_left (fun h => same (fun j hj => h j hj i hi))
  exact pair_zero P.A gen P.p P.s P.t P.pn P.sn P.ht P.erase P.same
    (fun k hk => (P.mask k).mp hk) (P.column_eq aligned) _ col zero i hi

/-- The lower bound on the punctured conductor is incompatible with the
residual estimate, including the strict equality case in dimension eighteen. -/
theorem count (a c d k l j r h : ℕ)
    (size : k ≤ 3) (positive : 1 ≤ k → 1 ≤ r) (sub : h ≤ r) (le : r ≤ k)
    (high : c ≤ 21) (dual : c = 21 → k ≤ 2 ∧ j = 0)
    (miss : j + 3 * r ≤ 3 * k) (three : 3 ≤ k → j = 0)
    (upper : a+d+k ≤ 23+l+j) (lower : 57+a+k ≤ 2*d+3*c)
    (wide : 18 ≤ a) (cap : l+18 ≤ 2*h+a)
    (strict : a = 18 → 1 ≤ h → h ≤ 2 → l < 2*h) : False := by
  by_cases zero : k = 0
  · omega
  have pos := positive (by omega)
  by_cases tight : c = 21
  · obtain ⟨two,z⟩ := dual tight
    have hit := strict (by omega) (by omega) (by omega)
    omega
  by_cases max : 3 ≤ k
  · have gone := three max
    omega
  omega

include P in
theorem impossible [IsAlgClosed K] (gen : Generic a η) : False := by
  obtain ⟨blk⟩ := canonical_blocks _ _ P.regular
  have fdim : finrank K (Second.F η) = 3 := Nat.add_right_cancel (hyper_dim _ P.A.data.win.prep.hη)
  have rank : P.r ≤ P.k := (Nat.le_add_right _ _).trans_eq P.r_sum
  have sm := P.side_le.trans (rank.trans P.few)
  obtain ⟨wide,cap,strict⟩ := Hankel.budget blk P.regular_rows P.big
    P.W P.residue.range P.footprint fdim sm P.onto P.pure
    (by rintro _ ⟨w,rfl⟩; exact ⟨P.step w,rfl⟩) P.residual_row
  rw [P.price_eq] at wide cap strict
  have missing := P.missing_bound
  have size := P.few
  have compare := P.compare
  have side := P.side_le
  have pos := P.r_pos
  have width := P.bounds
  have dual := P.dual_cut
  have last : 3 ≤ P.k → P.j = 0 := fun h => P.no_missing gen (Or.inr h)
  have bound : P.cost = 21 → P.k ≤ 2 ∧ P.j = 0 := fun h =>
    ⟨P.aligned_two (dual.2 h),P.no_missing gen (Or.inl (dual.2 h))⟩
  exact count P.price P.cost P.d P.k P.ℓ P.j P.r (finrank K P.footprint)
    size pos side rank dual.1 bound missing last compare width.2 wide cap strict

end Pencil

end
end Length39.Four.Relations.Global

namespace Length39.Four.Relations
open Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem no_rank_one [CharZero K] [IsAlgClosed K] [Uncountable K]
    (A : Narrow a η S) (gen : Global.Generic a η) : NoLine a η := by
  by_contra bad
  obtain ⟨P⟩ := Global.make A bad
  exact P.impossible gen

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.no_rank_one
