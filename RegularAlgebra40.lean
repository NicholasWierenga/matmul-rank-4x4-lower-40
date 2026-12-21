module

public import RegularSaturation40
public import NoDual27

@[expose] public section

/-! Full responses at the saturated pair give a commuting action on the whole row space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


theorem sparse_four [IsAlgClosed K] (G : Data a η S 3)
    (rect : RectBound K 3 33) (thin : ¬ PairRich a η)
    (charts : ∀ U, OpenLine K U → U.Nonempty → ∃ f ∈ U ∩ S, ∃ c J R,
      Ready (a.rescale c) η J R f ∧ finrank K (D3 (a.rescale c) η J) ≤ 3) :
    finrank K (fullZ a η) = 3 ∧ 4 ≤ finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨dz,sat⟩ := sparse_saturation G thin charts
  refine ⟨dz,?_⟩
  have pos : 0 < finrank K (planeValues a η) := by
    have size := LinearMap.finrank_le_finrank_of_injective (table_inj G.win.prep)
    rw [show finrank K (Table a η) = finrank K (planeValues a η) *
      finrank K (coordinateHyperplane η) from Module.finrank_linearMap K K (planeValues a η) (coordinateHyperplane η),dz] at size
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at size
    contradiction
  by_contra! small
  exact no_dual_27 G rect pos ((Nat.le_of_lt_succ small).trans_eq dz.symm) sat

structure FullAction (a : Square K I) (η r : V K) where
  rn : r ≠ 0
  P : V K →ₗ[K] End K (V K)
  unit : ∀ x, P r x = x
  commute : ∀ x y t, P x (P y t) = P y (P x t)
  act : ∀ x y, response a η r (P x y) = response a η x y
  inj : Function.Injective (response a η r)

theorem RegularField.action [Infinite K] (T : RegularField a η r S)
    (many : 4 ≤ finrank K (planeValues a η)) : Nonempty (FullAction a η r) := by
  have sees (f) (hf : Here S r f) (x) (fx : f ⬝ᵥ x = 0) (y) :
      response a η r (T.op f x y) = response a η x y := by
    apply LinearMap.ext
    intro z
    have mem := (fullZ_iff _ _ T.win.prep.hη _).mp z.property
    exact T.pair _ hf x fx _ (mem r) (mem x) y
  have sub : planeValues a η ≤ (response a η r).range := by
    apply iSup_le
    rintro x _ ⟨y,rfl⟩
    obtain ⟨f,g,v,w,hf,hg,fv,gw,e⟩ := T.split x
    refine ⟨T.op f v y + T.op g w y,?_⟩
    rw [map_add,sees f hf v fv,sees g hg w gw,← e,map_add,LinearMap.add_apply]
  have inj : Function.Injective (response a η r) := by
    have low := many.trans (Submodule.finrank_mono sub)
    have cost := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=FullOutput a η)
      (response a η r)
    rw [show finrank K (V K) = 4 by simp [V]] at cost
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
      ((show ∀ n m : ℕ, 4 ≤ n → n+m=4 → m=0 by omega) _ _ low cost))
  have same (f g) (hf : Here S r f) (hg : Here S r g)
      (x) (fx : f ⬝ᵥ x = 0) (gx : g ⬝ᵥ x = 0) : T.op f x = T.op g x :=
    LinearMap.ext (fun y => inj ((sees f hf x fx y).trans (sees g hg x gx y).symm))
  obtain ⟨P,hP⟩ := T.join T.op same
  obtain ⟨f,hf⟩ := T.meet
  refine ⟨⟨T.rn,P,fun x => by rw [hP _ hf _ hf.2,T.unit _ hf],?_,?_,inj⟩⟩
  · intro x y z
    apply T.bilinear_fill (fun i j => P i (P j z) = P j (P i z))
    · intro i j k h l; simp only [map_add,LinearMap.add_apply,h,l]
    · intro i j k h l; simp only [map_add,LinearMap.add_apply,h,l]
    intro g hg i j hi hj
    rw [hP _ hg _ hi,hP _ hg _ hj,T.commute _ hg i j hi hj]
  intro x y
  obtain ⟨h,g,v,w,hh,hg,hv,gw,e⟩ := T.split x
  rw [← e,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
    hP _ hh _ hv,hP _ hg _ gw,map_add,sees _ hh _ hv,sees _ hg _ gw]

theorem RegularCase.full_action [IsAlgClosed K] (A : RegularCase a η S)
    (rect : RectBound K 3 33) : finrank K (fullZ a η) = 3 ∧ ∃ r, Nonempty (FullAction a η r) := by
  have charts : ∀ U, OpenLine K U → U.Nonempty → ∃ f ∈ U ∩ S, ∃ c J R,
      Ready (a.rescale c) η J R f ∧ finrank K (D3 (a.rescale c) η J) ≤ 3 := by
    intro U op ne
    obtain ⟨f,hf,_,c,J,R,G⟩ := A.dense U op ne
    exact ⟨f,hf,c,J,R,G.rd,G.d.le⟩
  obtain ⟨dz,hi⟩ := sparse_four A.data rect A.no_rich charts
  obtain ⟨r,U,T,_⟩ := A.build
  exact ⟨dz,r,T.action hi⟩

end
end Length39.Three

#print axioms Length39.Three.RegularCase.full_action

