module

public import Adjusted39

@[expose] public section

/-! The space of all tables with three free columns has at most
twelve dimensions. It contains the pure tables built from a
physical map and a normal in the distinguished hyperplane. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


def tables (η : V K) (D : Submodule K (Maps K)) : Submodule K (Table K) where
  carrier := {T | (∀ b, evaluate b T ∈ D) ∧ evaluate η T = 0}
  add_mem' := by
    intro x y hx hy
    exact ⟨fun b => by rw [map_add];exact D.add_mem (hx.1 b) (hy.1 b),
      by rw [map_add,hx.2,hy.2,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun b => by rw [map_smul];exact D.smul_mem _ (hx.1 b),
      by rw [map_smul,hx.2,smul_zero]⟩
  zero_mem' := ⟨fun b => by rw [map_zero];exact D.zero_mem,map_zero _⟩

omit [Fintype I] in
theorem tables_size (hn : η ≠ 0) (dim : finrank K D = 4) :
    finrank K (tables η D) ≤ 12 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨y,hy⟩ := High39.Last.outside_small (Submodule.span K {η}) (by rw [finrank_span_singleton hn];decide)
  obtain ⟨b,c,good⟩ := choose_columns hn hy
  have sep : Separating η y b c := by simpa using good 0 0
  let U := tables η D
  let _ : AddCommGroup U := Submodule.addCommGroup (R:=K) (M:=Table K) _
  let E (p : V K) := ((evaluate p).domRestrict U).codRestrict D (fun T => T.property.1 p)
  let T := (E y).prod ((E b).prod (E c))
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro W w
    have h : evaluate y W.val = 0 := congrArg Subtype.val (congrArg Prod.fst w)
    have l : evaluate b W.val = 0 := congrArg Subtype.val (congrArg (fun s => s.2.1) w)
    have r : evaluate c W.val = 0 := congrArg Subtype.val (congrArg (fun s => s.2.2) w)
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    exact sep (W.val u) (DFunLike.congr_fun W.property.2 u) (DFunLike.congr_fun h u)
      (DFunLike.congr_fun l u) (DFunLike.congr_fun r u)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    (by rw [Module.finrank_prod,Module.finrank_prod,dim])

def simpleTable (D : Submodule K (Maps K)) : V K →ₗ[K] D →ₗ[K] Table K where
  toFun h :=
    { toFun := fun d =>
        { toFun := fun u => vecMulVec (d.val u) h
          map_add' := by intro x y;rw [map_add,add_vecMulVec]
          map_smul' := by intro c x;rw [map_smul,smul_vecMulVec];rfl }
      map_add' := by
        intro d e
        apply LinearMap.ext
        intro u
        exact add_vecMulVec (d.val u) (e.val u) h
      map_smul' := by
        intro c d
        apply LinearMap.ext
        intro u
        exact smul_vecMulVec c (d.val u) h }
  map_add' := by
    intro h k
    apply LinearMap.ext
    intro d
    apply LinearMap.ext
    intro u
    exact vecMulVec_add (d.val u) h k
  map_smul' := by
    intro c h
    apply LinearMap.ext
    intro d
    apply LinearMap.ext
    intro u
    exact vecMulVec_smul c (d.val u) h

omit [Fintype I] in
theorem evaluate_simple (h : V K) (d : D) (b : V K) :
    evaluate b (simpleTable D h d) = (h ⬝ᵥ b) • d.val := by
  apply LinearMap.ext
  intro u
  change vecMulVec (d.val u) h *ᵥ b = (h ⬝ᵥ b) • d.val u
  rw [vecMulVec_mulVec,op_smul_eq_smul]

omit [Fintype I] in
theorem simple_in (h : coordinateHyperplane η) (d : D) :
    simpleTable D h.val d ∈ tables η D := by
  refine ⟨fun b => ?_,?_⟩
  · rw [evaluate_simple];exact D.smul_mem _ d.property
  rw [evaluate_simple,dotProduct_comm,show η ⬝ᵥ h.val = 0 from h.property,zero_smul]

end
end Length39.Section
