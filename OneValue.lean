module

public import ReadCap
public import BetaIndependent

@[expose] public section

/-! All saturated components would be active and contain at
most two labels, contrary to the length. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


theorem active_count (E : Submodule K (I → K)) (act : ∀ i, active E i)
    (small : ∀ i, (coordinateComponent E i).ncard ≤ 2) :
    Fintype.card I ≤ 2 * finrank K E := by
  classical
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite C
  let W := Σ c : C, ↥c.val
  let F : I → W := fun i => ⟨⟨_,i,rfl⟩,⟨i,mem_coordinateComponent_self E i⟩⟩
  have inj : Function.Injective F :=
    fun _ _ h => congrArg (fun w : W => w.2.val) h
  have le := Fintype.card_le_of_injective F inj
  unfold W at le
  rw [Fintype.card_sigma] at le
  have hi : (∑ c : C, Fintype.card ↥c.val) ≤
      ∑ c : C, 2 * finrank K (coordinateSection K E c.val) := by
    apply Finset.sum_le_sum
    rintro ⟨_,i,rfl⟩ _
    change Fintype.card ↥(coordinateComponent E i) ≤
      2 * finrank K (coordinateSection K E (coordinateComponent E i))
    have nz : coordinateSection K E (coordinateComponent E i) ≠ ⊥ := by
      obtain ⟨x,hx,xi⟩ := act i
      apply (Submodule.ne_bot_iff _).mpr
      refine ⟨coordinateProjection K (coordinateComponent E i) x,?_,?_⟩
      · rw [← coordinateProjection_map_eq_section E _ (coordinateComponent_stable E i)]
        exact ⟨_,hx,rfl⟩
      intro zero
      exact xi (by simpa [mem_coordinateComponent_self E i] using congrFun zero i)
    rw [Set.fintypeCard_eq_ncard]
    exact (small i).trans (Nat.mul_le_mul_left 2 (Submodule.one_le_finrank_iff.mpr nz))
  rw [← Finset.mul_sum,sum_finrank_coordinateComponents] at hi
  exact le.trans hi

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem two_labels (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (tr : Triples a η) (l : I) :
    (coordinateComponent (sat a η S v) l).ncard ≤ 2 := by
  classical
  by_contra! large
  let G := coordinateComponent (sat a η S v) l
  have same := (A.all_small hr varies tr l).split A.window.prep hr l
    (mem_coordinateComponent_self _ l)
  have eq := same.resolve_right large.not_ge
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp large
  let T := readThree K i j k
  have onto : (lifted a η S v).map T = ⊤ := by
    apply top_unique
    rintro ⟨x,y,z⟩ _
    let b : I → K := fun u => if u = i then x else if u = j then y else z
    obtain ⟨B,hB⟩ := beta_match a hr G (fun p hp q hq => (eq q hq).trans (eq p hp).symm) b
    obtain ⟨w,hw,wi,wj,wk⟩ := tr i j k B
    refine ⟨w,base_in hw,?_⟩
    change (w i,w j,w k) = (x,y,z)
    rw [wi,wj,wk,hB i hi,hB j hj,hB k hk]
    simp [b,ij.symm,ik.symm,jk.symm]
  have cap := A.read_cap hr varies tr l i j k hi hj hk
  rw [onto,finrank_top] at cap
  simp [finrank_prod] at cap

theorem constant (hr : Fintype.card I = 38) (tr : Triples a η) :
    finrank K (defects a η S v) = 1 := by
  by_contra varies
  have low := active_count _ (A.no_missing hr varies tr) (A.two_labels hr varies tr)
  have hi := (Submodule.finrank_mono
    (show sat a η S v ≤ lifted a η S v from sat_le)).trans A.upper
  have four := A.four
  omega

end Setting

theorem one_value [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T v, Maximal b θ ∧ Thin b θ ∧ Triples b θ ∧
      Setting b θ T v ∧ finrank K (defects b θ T v) = 1 := by
  obtain ⟨b,θ,T,v,mx,thin,tr,A⟩ := last_setup a hn hr
  exact ⟨b,θ,T,v,mx,thin,tr,A,A.constant hr tr⟩

end
end High39.Last
#print axioms High39.Last.Setting.constant
#print axioms High39.Last.one_value
