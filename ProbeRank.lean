module

public import PlaneTriples

@[expose] public section

/-! The three plane sections are independent for some functional.
If every probe were singular, a common line in the probe outputs
would identify two of the planes. -/
namespace Moving39
open Module MMRank Matrix Projection44 Square39
noncomputable section
variable {K : Type*} [Field K]
variable (A B C : Submodule K (V K))


theorem relation_nonzero (da : finrank K A = 2) (db : finrank K B = 2)
    (dc : finrank K C = 2) (ac : A ≠ C) (bc : B ≠ C)
    (dr : finrank K (Relations A B C) = 2) :
    (∃ p : Relations A B C, p.val.1.val ≠ 0) ∧ (∃ p : Relations A B C, p.val.2.val ≠ 0) := by
  let X := Relations A B C
  constructor
  · by_contra! h
    let T := (LinearMap.snd K A B).comp X.subtype
    have hi : Function.Injective T := fun x y e =>
      Subtype.ext (Prod.ext (Subtype.ext ((h x).trans (h y).symm)) e)
    have le : T.range.map B.subtype ≤ C := by
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      have mem : x.val.1.val + x.val.2.val ∈ C := x.property
      rw [h x,zero_add] at mem
      exact mem
    have sz : finrank K (T.range.map B.subtype) = 2 := by
      rw [Submodule.finrank_map_subtype_eq,LinearMap.finrank_range_of_inj hi]
      exact dr
    have eq := Submodule.eq_of_le_of_finrank_le le (by rw [dc,sz])
    exact bc ((Submodule.eq_of_le_of_finrank_le (show T.range.map B.subtype ≤ B from
      by rintro _ ⟨b,_,rfl⟩;exact b.property) (by rw [db,sz])).symm.trans eq)
  · by_contra! h
    let T := (LinearMap.fst K A B).comp X.subtype
    have hi : Function.Injective T := fun x y e =>
      Subtype.ext (Prod.ext e (Subtype.ext ((h x).trans (h y).symm)))
    have le : T.range.map A.subtype ≤ C := by
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      have mem : x.val.1.val + x.val.2.val ∈ C := x.property
      rw [h x,add_zero] at mem
      exact mem
    have sz : finrank K (T.range.map A.subtype) = 2 := by
      rw [Submodule.finrank_map_subtype_eq,LinearMap.finrank_range_of_inj hi]
      exact dr
    have eq := Submodule.eq_of_le_of_finrank_le le (by rw [dc,sz])
    exact ac ((Submodule.eq_of_le_of_finrank_le (show T.range.map A.subtype ≤ A from
      by rintro _ ⟨a,_,rfl⟩;exact a.property) (by rw [da,sz])).symm.trans eq)

theorem not_constant (da : finrank K A = 2) (db : finrank K B = 2)
    (dc : finrank K C = 2) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (full : (A ⊔ B) ⊔ C = ⊤) 
    (L : Submodule K (K × K)) (dl : finrank K L = 1)
    (sub : ∀ η, (probe A B C η).range ≤ L) : False := by
  have dr := relation_dim A B C da db dc full
  obtain ⟨⟨x,y⟩,hm,hn⟩ := L.ne_bot_iff.mp (by intro h;rw [h,finrank_bot] at dl;omega)
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (by rw [finrank_span_singleton hn,dl])
  have dep (d : Relations A B C) : y • d.val.1.val = x • d.val.2.val := by
    funext i
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (eq.ge (sub (Pi.single i 1) ⟨d,rfl⟩))
    have h1 : c*x = Pi.single i 1 ⬝ᵥ d.val.1.val := congrArg Prod.fst hc
    have h2 : c*y = Pi.single i 1 ⬝ᵥ d.val.2.val := congrArg Prod.snd hc
    simp only [single_dotProduct,one_mul] at h1 h2
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← h1,← h2]
    ring
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := relation_nonzero _ _ _ da db dc ac bc dr
  have xn : x ≠ 0 := by
    intro h
    have z := dep a
    rw [h,zero_smul] at z
    exact hn (Prod.ext h ((smul_eq_zero.mp z).resolve_right ha))
  have yn : y ≠ 0 := by
    intro h
    have z := (dep b).symm
    rw [h,zero_smul] at z
    exact hn (Prod.ext ((smul_eq_zero.mp z).resolve_right hb) h)
  let T := (LinearMap.fst K A B).comp (Relations A B C).subtype
  have ti : Function.Injective T := by
    intro p q e
    have h : p.val.1 = q.val.1 := e
    apply Subtype.ext
    apply Prod.ext h
    apply Subtype.ext
    apply smul_right_injective _ xn
    change x • p.val.2.val = x • q.val.2.val
    rw [← dep,← dep,h]
  have sur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj ti]
    exact dr.trans da.symm
  apply ab
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [da,db])
  intro z hz
  obtain ⟨p,hp⟩ := sur ⟨z,hz⟩
  have he : p.val.1.val = z := congrArg Subtype.val hp
  apply (Submodule.smul_mem_iff _ yn).mp
  rw [← he,dep]
  exact B.smul_mem _ p.val.2.property

theorem rank_two_probe {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (P : V K →ₗ[K] X →ₗ[K] K × K) (d : finrank K X = 2)
    (free : ∀ x : X, (∀ v, P v x = 0) → x = 0)
    (wide : ∀ L : Submodule K (K × K), finrank K L = 1 → (∀ η, (P η).range ≤ L) → False) :
    ∃ η : V K, Function.Injective (P η) := by
  by_contra! bad
  have small (η : V K) : finrank K (P η).range ≤ 1 := by
    have h := Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp (bad η))
    have ht := (P η).finrank_range_add_finrank_ker
    omega
  obtain ⟨L,dl,sub⟩ := rank_one_image P d.ge small free
  exact wide L dl sub

theorem some_probe (da : finrank K A = 2) (db : finrank K B = 2)
    (dc : finrank K C = 2) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (full : (A ⊔ B) ⊔ C = ⊤) :
    ∃ η : V K, Function.Injective (probe A B C η) := by
  let _ : AddCommGroup (Relations A B C) :=
    Submodule.addCommGroup (R:=K) (M:=↥A × ↥B) _
  exact rank_two_probe (X:=↥(Relations A B C)) (probe A B C) (relation_dim _ _ _ da db dc full)
    (probe_free A B C) (not_constant A B C da db dc ab ac bc full)

end
end Moving39
